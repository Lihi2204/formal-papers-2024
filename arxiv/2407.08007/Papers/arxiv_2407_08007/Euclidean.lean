module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Van Hien, Nguyen Viet Quan, "On the
   Coderivative of the Projection Operator onto the Positive Cone in Hilbert spaces",
   arXiv:2407.08007, https://arxiv.org/abs/2407.08007. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import Papers.arxiv_2407_08007.Preliminaries

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Coderivatives of the Metric Projection onto the Nonnegative Orthant in $\mathbb{R}^n$

Formalizes Section 3 of Le Van Hien and Nguyen Viet Quan, "On the Coderivative of the Projection
Operator onto the Positive Cone in Hilbert spaces" (`arXiv:2407.08007`), computing the regular
and limiting (Mordukhovich) coderivatives of metric projection onto `ProperCone.nonnegOrthant`
in `EuclideanSpace ℝ (Fin n)`.

## Main declarations & Source correspondence

Anchored to `main.tex` (Section 3, lines 240--493):

- **Index sets, regions ($K^o$, $(-K)^o$, $\widehat{K}$, $\Delta\mathbb{R}^n$), and $b(x;\cdot)$**:
  `posIdx`, `negIdx`, `zeroIdx`, `euclSplitCone`, `euclDiagSet`, `orthantProjDeriv`,
  `mem_interior_neg_nonnegOrthant_iff`.
- **Properties (i)--(iii) (Lipschitzness, strict Fréchet and Gâteaux differentiability)**:
  `nonnegOrthant_proj_apply_ite`, `norm_proj_nonnegOrthant_sub_le`,
  `hasStrictFDerivAt_proj_nonnegOrthant_of_mem_interior`,
  `hasStrictFDerivAt_proj_nonnegOrthant_of_mem_interior_neg`,
  `hasStrictFDerivAt_proj_nonnegOrthant_of_mem_euclSplitCone`,
  `hasGateauxDirDerivAt_proj_nonnegOrthant`,
  `not_differentiableAt_proj_nonnegOrthant_of_mem_euclDiagSet`.
- **Theorem 3.1 (regular coderivative)**: `mem_innerRegularCoderivative_proj_nonnegOrthant_iff`,
  `innerRegularCoderivative_proj_nonnegOrthant`.
- **Corollary 3.2 (specializations and emptiness)**:
  `innerRegularCoderivative_proj_nonnegOrthant_of_mem_interior`,
  `innerRegularCoderivative_proj_nonnegOrthant_of_mem_interior_neg`,
  `innerRegularCoderivative_proj_nonnegOrthant_of_mem_euclSplitCone`,
  `innerRegularCoderivative_proj_nonnegOrthant_zero`,
  `smul_notMem_innerRegularCoderivative_proj_nonnegOrthant`,
  `zero_notMem_innerRegularCoderivative_proj_nonnegOrthant`,
  `innerRegularCoderivative_proj_nonnegOrthant_eq_empty`,
  `innerRegularCoderivative_proj_nonnegOrthant_self`,
  `innerRegularCoderivative_proj_nonnegOrthant_at_zero`.
- **Remark 3.3 (refutation of earlier boundary claims)**:
  `proj_nonnegOrthant_ne_zero_mem_self_witness`, `remark_refutes_nonzero_notMem_self`,
  `innerRegularCoderivative_proj_nonnegOrthant_self_nonempty_witness`,
  `remark_refutes_posIdx_nonempty_eq_empty`.
- **Theorem 3.4 (limiting coderivative and coincidence criterion)**:
  `mem_innerLimitingCoderivative_proj_nonnegOrthant_iff`,
  `innerLimitingCoderivative_proj_nonnegOrthant`,
  `innerLimitingCoderivative_proj_nonnegOrthant_eq_innerRegularCoderivative_iff`,
  `innerLimitingCoderivative_proj_nonnegOrthant_eq_innerRegularCoderivative`,
  `innerLimitingCoderivative_proj_nonnegOrthant_eq_innerRegularCoderivative_of_nonneg`,
  `limitingCoderivative_ne_regularCoderivative_fin1_witness`.
- **Example 3.5 & Example 3.6 (low-dimensional illustrations)**: `eucl2D_reg_pos_pos`,
  `eucl2D_lim_pos_pos`, `eucl2D_reg_neg_neg`, `eucl2D_lim_neg_neg`, `eucl2D_reg_pos_neg`,
  `eucl2D_lim_pos_neg`, `eucl2D_reg_neg_pos`, `eucl2D_lim_neg_pos`, `eucl2D_reg_pos_zero`,
  `eucl2D_lim_pos_zero`, `eucl2D_reg_zero_pos`, `eucl2D_lim_zero_pos`, `eucl2D_reg_neg_zero`,
  `eucl2D_lim_neg_zero`, `eucl2D_reg_zero_neg`, `eucl2D_lim_zero_neg`, `eucl2D_reg_zero_zero`,
  `eucl2D_lim_zero_zero`, and `eucl3D_*`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2407_08007

/-! ### Index Sets, Regions, and Piecewise Derivative -/

section IndexSetsAndCones

/-- Coordinates of `x : EuclideanSpace ℝ (Fin n)` where `0 < x.ofLp i`. -/
def posIdx {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Set (Fin n) := {i | 0 < x.ofLp i}

/-- Definitional unfolding of `posIdx`. -/
theorem posIdx_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    posIdx x = {i | 0 < x.ofLp i} := rfl

/-- Membership characterization for `posIdx`. -/
@[simp, grind =]
theorem mem_posIdx_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ posIdx x ↔ 0 < x.ofLp i := Iff.rfl

/-- Coordinates of `x : EuclideanSpace ℝ (Fin n)` where `x.ofLp i < 0`. -/
def negIdx {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Set (Fin n) := {i | x.ofLp i < 0}

/-- Definitional unfolding of `negIdx`. -/
theorem negIdx_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    negIdx x = {i | x.ofLp i < 0} := rfl

/-- Membership characterization for `negIdx`. -/
@[simp, grind =]
theorem mem_negIdx_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ negIdx x ↔ x.ofLp i < 0 := Iff.rfl

/-- Coordinates of `x : EuclideanSpace ℝ (Fin n)` where `x.ofLp i = 0`. -/
def zeroIdx {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Set (Fin n) := {i | x.ofLp i = 0}

/-- Definitional unfolding of `zeroIdx`. -/
theorem zeroIdx_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    zeroIdx x = {i | x.ofLp i = 0} := rfl

/-- Membership characterization for `zeroIdx`. -/
@[simp, grind =]
theorem mem_zeroIdx_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ zeroIdx x ↔ x.ofLp i = 0 := Iff.rfl

/-- A vector belongs to `ProperCone.nonnegOrthant (Fin n)` iff `negIdx x = ∅`. -/
theorem mem_nonnegOrthant_iff_negIdx_eq_empty {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ProperCone.nonnegOrthant (Fin n) ↔ negIdx x = ∅ := by
  rw [ProperCone.mem_nonnegOrthant_iff, Set.eq_empty_iff_forall_notMem]
  simp [not_lt]

/-- A vector belongs to `interior (ProperCone.nonnegOrthant (Fin n) : Set _)` iff both
`negIdx x` and `zeroIdx x` are empty. -/
theorem mem_interior_nonnegOrthant_iff_idx {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) ↔
      negIdx x = ∅ ∧ zeroIdx x = ∅ := by
  rw [ProperCone.mem_interior_nonnegOrthant_iff]
  simp only [Set.eq_empty_iff_forall_notMem, mem_negIdx_iff, mem_zeroIdx_iff, not_lt]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).le, fun i ↦ (h i).ne'⟩,
    fun ⟨h1, h2⟩ i ↦ lt_of_le_of_ne (h1 i) (Ne.symm (h2 i))⟩

/-- The interior of the negative orthant consists of vectors with all coordinates strictly
negative. -/
theorem mem_interior_neg_nonnegOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (-(ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) ↔
      ∀ i, x.ofLp i < 0 := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := Homeomorph.neg _
  have heq : (-(ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) =
      e ⁻¹' (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) := rfl
  rw [heq, ← e.preimage_interior, Set.mem_preimage, ProperCone.mem_interior_nonnegOrthant_iff]
  simp [e]

/-- A vector belongs to `interior (-(ProperCone.nonnegOrthant (Fin n) : Set _))` iff both
`posIdx x` and `zeroIdx x` are empty. -/
theorem mem_interior_neg_nonnegOrthant_iff_idx {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (-(ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) ↔
      posIdx x = ∅ ∧ zeroIdx x = ∅ := by
  rw [mem_interior_neg_nonnegOrthant_iff]
  simp only [Set.eq_empty_iff_forall_notMem, mem_posIdx_iff, mem_zeroIdx_iff, not_lt]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).le, fun i ↦ (h i).ne⟩,
    fun ⟨h1, h2⟩ i ↦ lt_of_le_of_ne (h1 i) (h2 i)⟩

/-- The split region of `EuclideanSpace ℝ (Fin n)` with nonempty positive and negative index sets
and no zero coordinates. -/
def euclSplitCone (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (posIdx x).Nonempty ∧ (negIdx x).Nonempty ∧ zeroIdx x = ∅}

/-- Definitional unfolding of `euclSplitCone`. -/
theorem euclSplitCone_def (n : ℕ) :
    euclSplitCone n = {x | (posIdx x).Nonempty ∧ (negIdx x).Nonempty ∧ zeroIdx x = ∅} := rfl

/-- Membership characterization for `euclSplitCone`. -/
@[simp, grind =]
theorem mem_euclSplitCone_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclSplitCone n ↔ (posIdx x).Nonempty ∧ (negIdx x).Nonempty ∧ zeroIdx x = ∅ := Iff.rfl

/-- The coordinate-hyperplane boundary set of `EuclideanSpace ℝ (Fin n)` consisting of vectors
with at least one zero coordinate. -/
def euclDiagSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | (zeroIdx x).Nonempty}

/-- Definitional unfolding of `euclDiagSet`. -/
theorem euclDiagSet_def (n : ℕ) :
    euclDiagSet n = {x | (zeroIdx x).Nonempty} := rfl

/-- Membership characterization for `euclDiagSet`. -/
@[simp, grind =]
theorem mem_euclDiagSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclDiagSet n ↔ (zeroIdx x).Nonempty := Iff.rfl

/-- Piecewise linear derivative operator at `x`, projecting coordinates onto `posIdx x`. -/
noncomputable def orthantProjDeriv {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ({ toFun := fun w ↦ WithLp.toLp 2 fun i ↦ if 0 < x.ofLp i then w.ofLp i else 0
     map_add' := fun w₁ w₂ ↦ by ext i; by_cases hi : 0 < x.ofLp i <;> simp [hi]
     map_smul' := fun c w ↦ by ext i; by_cases hi : 0 < x.ofLp i <;> simp [hi] } :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousLinearMap

/-- Definitional evaluation formula for `orthantProjDeriv`. -/
theorem orthantProjDeriv_def {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) :
    orthantProjDeriv x w = WithLp.toLp 2 fun i ↦ if 0 < x.ofLp i then w.ofLp i else 0 := rfl

/-- Coordinatewise evaluation of `orthantProjDeriv`. -/
@[simp, grind =]
theorem orthantProjDeriv_apply {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (orthantProjDeriv x w).ofLp i = if 0 < x.ofLp i then w.ofLp i else 0 := rfl

/-- `orthantProjDeriv x` is self-adjoint in `EuclideanSpace ℝ (Fin n)`. -/
@[simp]
theorem adjoint_orthantProjDeriv {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousLinearMap.adjoint (orthantProjDeriv x) = orthantProjDeriv x := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, orthantProjDeriv_apply, RCLike.inner_apply, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : 0 < x.ofLp i <;> simp [hi]

end IndexSetsAndCones

/-! ### Projection Properties and Differentiability -/

section ProjectionProperties

private lemma eventually_sign_preserved {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ u in 𝓝 x, ∀ i : Fin n,
      (0 < x.ofLp i → 0 < u.ofLp i) ∧ (x.ofLp i < 0 → u.ofLp i < 0) := by
  rw [Filter.eventually_all]
  intro i
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp i :=
    PiLp.continuous_apply 2 _ i
  refine Filter.eventually_and.2 ⟨?_, ?_⟩
  · by_cases hpos : 0 < x.ofLp i
    · exact (tendsto_const_nhds.eventually_lt (hcont.tendsto x) hpos).mono fun _ hu _ ↦ hu
    · exact Eventually.of_forall fun _ hpos' ↦ False.elim (hpos hpos')
  · by_cases hneg : x.ofLp i < 0
    · exact ((hcont.tendsto x).eventually_lt tendsto_const_nhds hneg).mono fun _ hu _ ↦ hu
    · exact Eventually.of_forall fun _ hneg' ↦ False.elim (hneg hneg')

/-- Piecewise coordinatewise formula for metric projection onto `ProperCone.nonnegOrthant`. -/
theorem nonnegOrthant_proj_apply_ite {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((ProperCone.nonnegOrthant (Fin n)).proj x).ofLp i =
      if 0 < x.ofLp i then x.ofLp i else 0 := by
  rw [ProperCone.nonnegOrthant_proj_apply]
  split_ifs with hi
  · exact max_eq_left hi.le
  · exact max_eq_right (not_lt.1 hi)

/-- Nonexpansiveness (`1`-Lipschitz continuity) of metric projection onto the nonnegative
orthant. -/
theorem norm_proj_nonnegOrthant_sub_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖(ProperCone.nonnegOrthant (Fin n)).proj x - (ProperCone.nonnegOrthant (Fin n)).proj y‖ ≤
      ‖x - y‖ := by
  simpa [dist_eq_norm] using
    (ProperCone.lipschitzWith_one_proj (ProperCone.nonnegOrthant (Fin n))).dist_le_mul x y

/-- Strict Fréchet differentiability of projection onto `ProperCone.nonnegOrthant (Fin n)` with
derivative `id` on the interior of the nonnegative orthant. -/
theorem hasStrictFDerivAt_proj_nonnegOrthant_of_mem_interior {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    HasStrictFDerivAt (ProperCone.nonnegOrthant (Fin n)).proj (ContinuousLinearMap.id ℝ _) x := by
  refine (hasStrictFDerivAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [mem_nhds_iff.2 ⟨interior _, interior_subset, isOpen_interior, hx⟩] with u hu
  exact (ProperCone.proj_of_mem hu).symm

/-- Strict Fréchet differentiability of projection onto `ProperCone.nonnegOrthant (Fin n)` with
derivative `0` on the interior of the negative orthant. -/
theorem hasStrictFDerivAt_proj_nonnegOrthant_of_mem_interior_neg {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ interior (-(ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))))) :
    HasStrictFDerivAt (ProperCone.nonnegOrthant (Fin n)).proj
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x := by
  refine (hasStrictFDerivAt_const (0 : EuclideanSpace ℝ (Fin n)) x).congr_of_eventuallyEq ?_
  filter_upwards [mem_nhds_iff.2 ⟨interior _, interior_subset, isOpen_interior, hx⟩] with u hu
  have hneg : ∀ i, u.ofLp i ≤ 0 := fun i ↦ by
    have hu' : -u ∈ ProperCone.nonnegOrthant (Fin n) := Set.mem_neg.1 hu
    simpa using (ProperCone.mem_nonnegOrthant_iff.1 hu') i
  ext i
  rw [ProperCone.nonnegOrthant_proj_apply, max_eq_right (hneg i)]
  rfl

private lemma eventually_proj_eq_orthantProjDeriv {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : zeroIdx x = ∅) :
    (ProperCone.nonnegOrthant (Fin n)).proj =ᶠ[𝓝 x] orthantProjDeriv x := by
  filter_upwards [eventually_sign_preserved x] with u hu
  ext i
  rw [nonnegOrthant_proj_apply_ite, orthantProjDeriv_apply]
  rcases lt_trichotomy (x.ofLp i) 0 with hneg | hzero | hpos
  · have huneg : ¬ 0 < u.ofLp i := not_lt.2 ((hu i).2 hneg).le
    have hxneg : ¬ 0 < x.ofLp i := not_lt.2 hneg.le
    simp [huneg, hxneg]
  · exact False.elim ((Set.eq_empty_iff_forall_notMem.1 hx i) hzero)
  · simp [hpos, (hu i).1 hpos]

/-- Strict Fréchet differentiability of projection onto `ProperCone.nonnegOrthant (Fin n)` with
derivative `orthantProjDeriv x` wherever `zeroIdx x = ∅`. -/
theorem hasStrictFDerivAt_proj_nonnegOrthant_of_zeroIdx_eq_empty {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : zeroIdx x = ∅) :
    HasStrictFDerivAt (ProperCone.nonnegOrthant (Fin n)).proj (orthantProjDeriv x) x :=
  (orthantProjDeriv x).hasStrictFDerivAt.congr_of_eventuallyEq
    (eventually_proj_eq_orthantProjDeriv hx).symm

/-- Strict Fréchet differentiability of projection onto `ProperCone.nonnegOrthant (Fin n)` with
derivative `orthantProjDeriv x` on `euclSplitCone n`. -/
theorem hasStrictFDerivAt_proj_nonnegOrthant_of_mem_euclSplitCone {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ euclSplitCone n) :
    HasStrictFDerivAt (ProperCone.nonnegOrthant (Fin n)).proj (orthantProjDeriv x) x :=
  hasStrictFDerivAt_proj_nonnegOrthant_of_zeroIdx_eq_empty hx.2.2

/-- Exact Gâteaux directional differentiability of the projection onto
`ProperCone.nonnegOrthant (Fin n)` at every point `x` and along every direction `w`. -/
theorem hasGateauxDirDerivAt_proj_nonnegOrthant {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) :
    HasGateauxDirDerivAt (ProperCone.nonnegOrthant (Fin n)).proj x w
      (WithLp.toLp 2 fun i ↦ if 0 < x.ofLp i ∨ (x.ofLp i = 0 ∧ 0 < w.ofLp i) then
        w.ofLp i else 0) := by
  rw [hasGateauxDirDerivAt_iff]
  let d : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ if 0 < x.ofLp i ∨ (x.ofLp i = 0 ∧ 0 < w.ofLp i) then w.ofLp i else 0
  have hcoord : ∀ i : Fin n, Tendsto
      (fun t : ℝ ↦ (t⁻¹ • ((ProperCone.nonnegOrthant (Fin n)).proj (x + t • w) -
        (ProperCone.nonnegOrthant (Fin n)).proj x)).ofLp i)
      (𝓝[>] 0) (𝓝 (d.ofLp i)) := fun i ↦ by
    rcases lt_trichotomy (x.ofLp i) 0 with hneg | hzero | hpos
    · have hcont : Continuous (fun t : ℝ ↦ x.ofLp i + t * w.ofLp i) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, x.ofLp i + t * w.ofLp i < 0 := nhdsWithin_le_nhds <|
        (hcont.tendsto 0).eventually_lt tendsto_const_nhds (by simpa using hneg)
      have h0 : d.ofLp i = 0 := by simp [d, not_lt.2 hneg.le, hneg.ne]
      rw [h0]
      refine tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ?_)
      simp [ProperCone.nonnegOrthant_proj_apply, max_eq_right ht.le, max_eq_right hneg.le]
    · have hval : d.ofLp i = if 0 < w.ofLp i then w.ofLp i else 0 := by simp [d, hzero]
      rw [hval]
      refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t (ht_pos : 0 < t) ↦ ?_)
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply,
        WithLp.ofLp_add, Pi.add_apply, ProperCone.nonnegOrthant_proj_apply, hzero, zero_add,
        max_self, sub_zero]
      by_cases hw : 0 < w.ofLp i
      · simp [hw, max_eq_left (mul_nonneg ht_pos.le hw.le)]
        field_simp [ht_pos.ne']
      · simp [hw, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht_pos.le (not_lt.1 hw))]
    · have hcont : Continuous (fun t : ℝ ↦ x.ofLp i + t * w.ofLp i) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < x.ofLp i + t * w.ofLp i := nhdsWithin_le_nhds <|
        tendsto_const_nhds.eventually_lt (hcont.tendsto 0) (by simpa using hpos)
      have hval : d.ofLp i = w.ofLp i := by simp [d, hpos]
      rw [hval]
      refine tendsto_const_nhds.congr'
        ((hev.and eventually_mem_nhdsWithin).mono fun t ⟨ht, (ht_pos : 0 < t)⟩ ↦ ?_)
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply,
        WithLp.ofLp_add, Pi.add_apply, ProperCone.nonnegOrthant_proj_apply, max_eq_left ht.le,
        max_eq_left hpos.le, add_sub_cancel_left]
      field_simp [ht_pos.ne']
  have hpi : Tendsto (fun t : ℝ ↦ (t⁻¹ • ((ProperCone.nonnegOrthant (Fin n)).proj (x + t • w) -
      (ProperCone.nonnegOrthant (Fin n)).proj x)).ofLp) (𝓝[>] 0) (𝓝 d.ofLp) :=
    tendsto_pi_nhds.2 hcoord
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp hpi).congr
    fun _ ↦ rfl

/-- The projection onto `ProperCone.nonnegOrthant (Fin n)` is not Fréchet differentiable at any
point of `euclDiagSet n`. -/
theorem not_differentiableAt_proj_nonnegOrthant_of_mem_euclDiagSet {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ euclDiagSet n) :
    ¬ DifferentiableAt ℝ (ProperCone.nonnegOrthant (Fin n)).proj x := by
  obtain ⟨i₀, hi₀⟩ := mem_euclDiagSet_iff.1 hx
  let w₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  let w₂ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (-1 : ℝ)
  have hw₁₂ : w₁ + w₂ = 0 := by ext i; by_cases hi : i = i₀ <;> simp [w₁, w₂, hi]
  have h₁ : HasGateauxDirDerivAt (ProperCone.nonnegOrthant (Fin n)).proj x w₁ w₁ := by
    convert hasGateauxDirDerivAt_proj_nonnegOrthant x w₁ using 2
    ext i; by_cases hi : i = i₀ <;> simp [w₁, hi, mem_zeroIdx_iff.1 hi₀]
  have h₂ : HasGateauxDirDerivAt (ProperCone.nonnegOrthant (Fin n)).proj x w₂ 0 := by
    convert hasGateauxDirDerivAt_proj_nonnegOrthant x w₂ using 2
    ext i; by_cases hi : i = i₀ <;> simp [w₂, hi, mem_zeroIdx_iff.1 hi₀]
  have h₁₂ : HasGateauxDirDerivAt (ProperCone.nonnegOrthant (Fin n)).proj x (w₁ + w₂) 0 := by
    rw [hw₁₂]
    convert hasGateauxDirDerivAt_proj_nonnegOrthant x 0 using 2
    ext i; simp
  refine not_differentiableAt_of_hasGateauxDirDerivAt_add_ne h₁ h₂ h₁₂ ?_
  intro hEq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i₀) hEq
  simp [w₁] at h0

end ProjectionProperties

/-! ### Regular Coderivative of the Nonnegative Orthant Projection -/

section RegularCoderivative

private lemma inner_proj_sub_single {n : ℕ} (xBar y : EuclideanSpace ℝ (Fin n))
    (i₀ : Fin n) (s : ℝ) :
    ⟪y, (ProperCone.nonnegOrthant (Fin n)).proj (xBar + EuclideanSpace.single i₀ s) -
      (ProperCone.nonnegOrthant (Fin n)).proj xBar⟫_ℝ =
      (max (xBar.ofLp i₀ + s) 0 - max (xBar.ofLp i₀) 0) * y.ofLp i₀ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i₀]
  · simp [ProperCone.nonnegOrthant_proj_apply]
  · intro i _ hne; simp [ProperCone.nonnegOrthant_proj_apply, hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))

private lemma single_ray_le_zero {n : ℕ} {xBar y z : EuclideanSpace ℝ (Fin n)}
    (h : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u, ‖u - xBar‖ < δ →
      ⟪z, u - xBar⟫_ℝ -
        ⟪y, (ProperCone.nonnegOrthant (Fin n)).proj u -
          (ProperCone.nonnegOrthant (Fin n)).proj xBar⟫_ℝ ≤ ε * ‖u - xBar‖)
    {i₀ : Fin n} {r t₀ c : ℝ} (ht₀ : 0 < t₀)
    (hc : ∀ t : ℝ, 0 < t → t < t₀ →
      r * z.ofLp i₀ * t -
        (max (xBar.ofLp i₀ + t * r) 0 - max (xBar.ofLp i₀) 0) * y.ofLp i₀ = c * t) :
    c ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨δ, hδ, hball⟩ := h (ε / (|r| + 1)) (div_pos hε (by positivity))
  let t : ℝ := min (t₀ / 2) (δ / (2 * (|r| + 1)))
  have ht_pos : 0 < t := lt_min (half_pos ht₀) (div_pos hδ (by positivity))
  have ht_lt : t < t₀ := (min_le_left _ _).trans_lt (half_lt_self ht₀)
  let u : EuclideanSpace ℝ (Fin n) := xBar + EuclideanSpace.single i₀ (t * r)
  have hsub : u - xBar = EuclideanSpace.single i₀ (t * r) := by dsimp [u]; abel
  have hu_norm : ‖u - xBar‖ = t * |r| := by
    rw [hsub, PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos]
  have hu_lt : ‖u - xBar‖ < δ := by
    rw [hu_norm]
    have hmul : t * |r| ≤ (δ / (2 * (|r| + 1))) * |r| :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg r)
    refine hmul.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg r]
  have hfst : ⟪z, u - xBar⟫_ℝ = r * z.ofLp i₀ * t := by
    rw [hsub, PiLp.inner_apply, Finset.sum_eq_single i₀]
    · simp only [PiLp.single_apply, ite_true, RCLike.inner_apply, RCLike.conj_to_real]; ring
    · intro i _ hne; simp [hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ i₀))
  have hineq := hball u hu_lt
  rw [hfst, inner_proj_sub_single xBar y i₀ (t * r), hc t ht_pos ht_lt, hu_norm] at hineq
  have hc_le : c ≤ ε / (|r| + 1) * |r| :=
    le_of_mul_le_mul_right (by linarith [show ε / (|r| + 1) * (t * |r|) =
      (ε / (|r| + 1) * |r|) * t by ring]) ht_pos
  refine hc_le.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg r]

/-- Exact coordinatewise membership characterization of the regular coderivative of metric
projection onto `ProperCone.nonnegOrthant (Fin n)`. -/
theorem mem_innerRegularCoderivative_proj_nonnegOrthant_iff {n : ℕ}
    (xBar y z : EuclideanSpace ℝ (Fin n)) :
    z ∈ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y ↔
      (∀ i ∈ posIdx xBar, z.ofLp i = y.ofLp i) ∧
      (∀ i ∈ negIdx xBar, z.ofLp i = 0) ∧
      (∀ i ∈ zeroIdx xBar, 0 ≤ z.ofLp i ∧ z.ofLp i ≤ y.ofLp i) := by
  rw [mem_innerRegularCoderivative_singleton_iff_forall_pos
    (ProperCone.lipschitzWith_one_proj (ProperCone.nonnegOrthant (Fin n)))]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hpos : 0 < xBar.ofLp i := mem_posIdx_iff.1 hi
      have h1 : z.ofLp i - y.ofLp i ≤ 0 :=
        single_ray_le_zero h (r := 1) (t₀ := xBar.ofLp i) hpos fun t ht _ ↦ by
          rw [mul_one, max_eq_left (by linarith), max_eq_left hpos.le]; ring
      have h2 : -(z.ofLp i - y.ofLp i) ≤ 0 :=
        single_ray_le_zero h (r := -1) (t₀ := xBar.ofLp i) hpos fun t _ htt ↦ by
          rw [mul_neg, mul_one, max_eq_left (by linarith), max_eq_left hpos.le]; ring
      linarith
    · have hneg : xBar.ofLp i < 0 := mem_negIdx_iff.1 hi
      have h1 : z.ofLp i ≤ 0 :=
        single_ray_le_zero h (r := 1) (t₀ := -xBar.ofLp i) (neg_pos.2 hneg) fun t _ htt ↦ by
          rw [mul_one, max_eq_right (by linarith), max_eq_right hneg.le]; ring
      have h2 : -z.ofLp i ≤ 0 :=
        single_ray_le_zero h (r := -1) (t₀ := -xBar.ofLp i) (neg_pos.2 hneg) fun t ht _ ↦ by
          rw [mul_neg, mul_one, max_eq_right (by linarith), max_eq_right hneg.le]; ring
      linarith
    · have hz0 : xBar.ofLp i = 0 := mem_zeroIdx_iff.1 hi
      have hle : z.ofLp i - y.ofLp i ≤ 0 :=
        single_ray_le_zero h (r := 1) (t₀ := 1) zero_lt_one fun t ht _ ↦ by
          rw [hz0, zero_add, mul_one, max_self, sub_zero, max_eq_left ht.le]; ring
      have hge : -z.ofLp i ≤ 0 :=
        single_ray_le_zero h (r := -1) (t₀ := 1) zero_lt_one fun t ht _ ↦ by
          rw [hz0, zero_add, mul_neg, mul_one, max_self, sub_zero,
            max_eq_right (neg_nonpos.2 ht.le)]; ring
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨hz_pos, hz_neg, hz_zero⟩ ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.nhds_basis_ball.eventually_iff.1 (eventually_sign_preserved xBar)
    refine ⟨δ, hδ, fun u hu ↦ ?_⟩
    have hu_mem : ∀ i : Fin n,
        (0 < xBar.ofLp i → 0 < u.ofLp i) ∧ (xBar.ofLp i < 0 → u.ofLp i < 0) :=
      hball (Metric.mem_ball.2 (by simpa [dist_eq_norm] using hu))
    have hnonpos : ⟪z, u - xBar⟫_ℝ -
        ⟪y, (ProperCone.nonnegOrthant (Fin n)).proj u -
          (ProperCone.nonnegOrthant (Fin n)).proj xBar⟫_ℝ ≤ 0 := by
      rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      simp only [WithLp.ofLp_sub, Pi.sub_apply, ProperCone.nonnegOrthant_proj_apply,
        RCLike.inner_apply, RCLike.conj_to_real]
      rcases lt_trichotomy (xBar.ofLp i) 0 with hneg | hzero | hpos
      · have hzi := hz_neg i (mem_negIdx_iff.2 hneg)
        have hui := (hu_mem i).2 hneg
        rw [hzi, mul_zero, max_eq_right hui.le, max_eq_right hneg.le, sub_self, zero_mul, sub_self]
      · have hzi := hz_zero i (mem_zeroIdx_iff.2 hzero)
        rw [hzero, sub_zero, max_self, sub_zero]
        by_cases hui : 0 ≤ u.ofLp i
        · rw [max_eq_left hui]; nlinarith
        · rw [max_eq_right (not_le.1 hui).le, zero_mul, sub_zero]; nlinarith [not_le.1 hui]
      · have hzi := hz_pos i (mem_posIdx_iff.2 hpos)
        have hui := (hu_mem i).1 hpos
        rw [hzi, max_eq_left hui.le, max_eq_left hpos.le, sub_self]
    exact hnonpos.trans (mul_nonneg hε.le (norm_nonneg _))

/-- Exact set formula for the regular coderivative of metric projection onto
`ProperCone.nonnegOrthant (Fin n)`. -/
theorem innerRegularCoderivative_proj_nonnegOrthant {n : ℕ}
    (xBar y : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y =
      {z | (∀ i ∈ posIdx xBar, z.ofLp i = y.ofLp i) ∧
           (∀ i ∈ negIdx xBar, z.ofLp i = 0) ∧
           (∀ i ∈ zeroIdx xBar, 0 ≤ z.ofLp i ∧ z.ofLp i ≤ y.ofLp i)} := by
  ext z
  exact mem_innerRegularCoderivative_proj_nonnegOrthant_iff xBar y z

/-- Regular coderivative of `ProperCone.nonnegOrthant` projection on the interior of the
nonnegative orthant. -/
theorem innerRegularCoderivative_proj_nonnegOrthant_of_mem_interior {n : ℕ}
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))))
    (y : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y = {y} := by
  rw [VariationalAnalysis.innerRegularCoderivative_singleton_eq_singleton_adjoint_of_hasFDerivAt
    (hasStrictFDerivAt_proj_nonnegOrthant_of_mem_interior hxBar).hasFDerivAt y,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

/-- Regular coderivative of `ProperCone.nonnegOrthant` projection on the interior of the
negative orthant. -/
theorem innerRegularCoderivative_proj_nonnegOrthant_of_mem_interior_neg {n : ℕ}
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar :
      xBar ∈ interior (-(ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))))
    (y : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y = {0} := by
  rw [VariationalAnalysis.innerRegularCoderivative_singleton_eq_singleton_adjoint_of_hasFDerivAt
    (hasStrictFDerivAt_proj_nonnegOrthant_of_mem_interior_neg hxBar).hasFDerivAt y,
    map_zero, zero_apply]

/-- Regular coderivative of `ProperCone.nonnegOrthant` projection on `euclSplitCone n`. -/
theorem innerRegularCoderivative_proj_nonnegOrthant_of_mem_euclSplitCone {n : ℕ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ euclSplitCone n)
    (y : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y = {orthantProjDeriv xBar y} := by
  rw [VariationalAnalysis.innerRegularCoderivative_singleton_eq_singleton_adjoint_of_hasFDerivAt
    (hasStrictFDerivAt_proj_nonnegOrthant_of_mem_euclSplitCone hxBar).hasFDerivAt y,
    adjoint_orthantProjDeriv]

/-- Regular coderivative of `ProperCone.nonnegOrthant` projection evaluated at `0`. -/
theorem innerRegularCoderivative_proj_nonnegOrthant_zero {n : ℕ}
    (xBar : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) 0 = {0} := by
  ext z; rw [mem_innerRegularCoderivative_proj_nonnegOrthant_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hp, hn, hz⟩ ↦ ?_, by rintro rfl; simp⟩
  ext i
  rcases lt_trichotomy (xBar.ofLp i) 0 with hneg | hzero | hpos
  · simpa using hn i (mem_negIdx_iff.2 hneg)
  · have h0 := hz i (mem_zeroIdx_iff.2 hzero)
    simp only [WithLp.ofLp_zero, Pi.zero_apply] at h0 ⊢; linarith
  · simpa using hp i (mem_posIdx_iff.2 hpos)

/-- No scalar multiple `l • y` with `l < 1` lies in the regular coderivative when
`(negIdx y ∩ zeroIdx xBar).Nonempty`. -/
theorem smul_notMem_innerRegularCoderivative_proj_nonnegOrthant {n : ℕ}
    {xBar y : EuclideanSpace ℝ (Fin n)} (h : (negIdx y ∩ zeroIdx xBar).Nonempty)
    {l : ℝ} (hl : l < 1) :
    l • y ∉ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y := by
  obtain ⟨i₀, hy0, hx0⟩ := h; intro hmem
  have hle := ((mem_innerRegularCoderivative_proj_nonnegOrthant_iff xBar y (l • y)).1 hmem).2.2
    i₀ hx0 |>.2
  have hyneg : y.ofLp i₀ < 0 := mem_negIdx_iff.1 hy0
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hle; nlinarith

/-- In particular, `0` is not in the regular coderivative when
`(negIdx y ∩ zeroIdx xBar).Nonempty`. -/
theorem zero_notMem_innerRegularCoderivative_proj_nonnegOrthant {n : ℕ}
    {xBar y : EuclideanSpace ℝ (Fin n)} (h : (negIdx y ∩ zeroIdx xBar).Nonempty) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y := by
  simpa using smul_notMem_innerRegularCoderivative_proj_nonnegOrthant h zero_lt_one

/-- The regular coderivative is empty whenever `(negIdx y ∩ zeroIdx xBar).Nonempty`. -/
theorem innerRegularCoderivative_proj_nonnegOrthant_eq_empty {n : ℕ}
    {xBar y : EuclideanSpace ℝ (Fin n)} (h : (negIdx y ∩ zeroIdx xBar).Nonempty) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; obtain ⟨i₀, hy0, hx0⟩ := h; intro z hz
  have h0 := ((mem_innerRegularCoderivative_proj_nonnegOrthant_iff xBar y z).1 hz).2.2 i₀ hx0
  have hyneg : y.ofLp i₀ < 0 := mem_negIdx_iff.1 hy0; linarith

/-- Evaluating the regular coderivative of projection at `y = xBar` yields the singleton
`{(ProperCone.nonnegOrthant (Fin n)).proj xBar}`. -/
theorem innerRegularCoderivative_proj_nonnegOrthant_self {n : ℕ}
    (xBar : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) xBar =
      {(ProperCone.nonnegOrthant (Fin n)).proj xBar} := by
  ext z; rw [mem_innerRegularCoderivative_proj_nonnegOrthant_iff, Set.mem_singleton_iff]
  constructor
  · intro ⟨hp, hn, hz⟩; ext i; rw [ProperCone.nonnegOrthant_proj_apply]
    rcases lt_trichotomy (xBar.ofLp i) 0 with hneg | hzero | hpos
    · rw [max_eq_right hneg.le]; exact hn i (mem_negIdx_iff.2 hneg)
    · rw [hzero, max_self]; have h0 := hz i (mem_zeroIdx_iff.2 hzero); linarith
    · rw [max_eq_left hpos.le]; exact hp i (mem_posIdx_iff.2 hpos)
  · rintro rfl
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [ProperCone.nonnegOrthant_proj_apply, max_eq_left (mem_posIdx_iff.1 hi).le]
    · rw [ProperCone.nonnegOrthant_proj_apply, max_eq_right (mem_negIdx_iff.1 hi).le]
    · rw [ProperCone.nonnegOrthant_proj_apply, mem_zeroIdx_iff.1 hi, max_self]
      exact ⟨le_rfl, le_rfl⟩

/-- Regular coderivative of `ProperCone.nonnegOrthant` projection at `xBar = 0`. -/
theorem innerRegularCoderivative_proj_nonnegOrthant_at_zero {n : ℕ}
    (y : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        (0 : EuclideanSpace ℝ (Fin n))
        ((ProperCone.nonnegOrthant (Fin n)).proj 0) y =
      {z | ∀ i : Fin n, z.ofLp i ∈ Set.Icc 0 (y.ofLp i)} := by
  ext z; rw [mem_innerRegularCoderivative_proj_nonnegOrthant_iff]
  simp [posIdx_def, negIdx_def, zeroIdx_def]

/-- Witness on `EuclideanSpace ℝ (Fin 2)` at `xBar = !₂[1, 0]` showing a nonzero vector in the
regular coderivative evaluated at `xBar`. -/
theorem proj_nonnegOrthant_ne_zero_mem_self_witness :
    let xBar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let p := (ProperCone.nonnegOrthant (Fin 2)).proj xBar
    xBar ∈ euclDiagSet 2 ∧ xBar ≠ 0 ∧ p ≠ 0 ∧
      p ∈ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u}) xBar p xBar := by
  intro xBar p
  refine ⟨⟨1, by simp [xBar]⟩, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; norm_num [xBar] at h0,
    fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      simp [p, xBar, ProperCone.nonnegOrthant_proj_apply] at h0, ?_⟩
  rw [innerRegularCoderivative_proj_nonnegOrthant_self]; exact Set.mem_singleton p

/-- Refutation of the claim that `z ≠ 0` implies `z ∉ D̂* P_K(x̄)(x̄)` for `x̄ ∈ Δℝ^n \ {0}`. -/
theorem remark_refutes_nonzero_notMem_self :
    ¬ (∀ (n : ℕ) (xBar : EuclideanSpace ℝ (Fin n)),
      xBar ∈ euclDiagSet n → xBar ≠ 0 → ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 →
        z ∉ VariationalAnalysis.innerRegularCoderivative
          (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
          xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) xBar) := by
  intro h
  obtain ⟨hx_diag, hx_ne, hp_ne, hp_mem⟩ := proj_nonnegOrthant_ne_zero_mem_self_witness
  exact h 2 !₂[1, 0] hx_diag hx_ne _ hp_ne hp_mem

/-- Witness on `EuclideanSpace ℝ (Fin 2)` at `xBar = !₂[1, 0]` showing `posIdx xBar` and the
regular coderivative evaluated at `xBar` are simultaneously nonempty. -/
theorem innerRegularCoderivative_proj_nonnegOrthant_self_nonempty_witness :
    let xBar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    xBar ∈ euclDiagSet 2 ∧ xBar ≠ 0 ∧ (posIdx xBar).Nonempty ∧
      (VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) xBar).Nonempty := by
  intro xBar
  obtain ⟨hx_diag, hx_ne, _, hp_mem⟩ := proj_nonnegOrthant_ne_zero_mem_self_witness
  exact ⟨hx_diag, hx_ne, ⟨0, by simp [xBar]⟩, ⟨_, hp_mem⟩⟩

/-- Refutation of the claim that `(posIdx x̄).Nonempty` implies `D̂* P_K(x̄)(x̄) = ∅` for
`x̄ ∈ Δℝ^n \ {0}`. -/
theorem remark_refutes_posIdx_nonempty_eq_empty :
    ¬ (∀ (n : ℕ) (xBar : EuclideanSpace ℝ (Fin n)),
      xBar ∈ euclDiagSet n → xBar ≠ 0 → (posIdx xBar).Nonempty →
        VariationalAnalysis.innerRegularCoderivative
          (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
          xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) xBar = ∅) := by
  intro h
  obtain ⟨hx_diag, hx_ne, hx_pos, hne⟩ :=
    innerRegularCoderivative_proj_nonnegOrthant_self_nonempty_witness
  rw [h 2 !₂[1, 0] hx_diag hx_ne hx_pos] at hne; exact Set.not_nonempty_empty hne

end RegularCoderivative

/-! ### Limiting (Mordukhovich) Coderivative of the Nonnegative Orthant Projection -/

section LimitingCoderivative

private lemma frequently_sign_trichotomy {n : ℕ} (xn : ℕ → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∃ᶠ k in atTop, 0 < (xn k).ofLp i) ∨ (∃ᶠ k in atTop, (xn k).ofLp i < 0) ∨
      (∃ᶠ k in atTop, (xn k).ofLp i = 0) := by
  by_contra h
  push Not at h
  obtain ⟨N₁, h₁⟩ := eventually_atTop.1 h.1
  obtain ⟨N₂, h₂⟩ := eventually_atTop.1 h.2.1
  obtain ⟨N₃, h₃⟩ := eventually_atTop.1 h.2.2
  let k : ℕ := max N₁ (max N₂ N₃)
  rcases lt_trichotomy ((xn k).ofLp i) 0 with hlt | heq | hgt
  · linarith [h₂ k ((le_max_left N₂ N₃).trans (le_max_right N₁ _))]
  · exact h₃ k ((le_max_right N₂ N₃).trans (le_max_right N₁ _)) heq
  · linarith [h₁ k (le_max_left _ _)]

private noncomputable def limWitnessCoord (xi yi zi : ℝ) (k : ℕ) : ℝ :=
  if xi = 0 then
    if 0 ≤ zi ∧ zi ≤ yi then 0
    else if zi = yi then (1 : ℝ) / ((k : ℝ) + 1)
    else -((1 : ℝ) / ((k : ℝ) + 1))
  else xi

private lemma tendsto_limWitnessCoord (xi yi zi : ℝ) :
    Tendsto (limWitnessCoord xi yi zi) atTop (𝓝 xi) := by
  by_cases hx0 : xi = 0
  · rw [hx0]; change Tendsto (fun k ↦ limWitnessCoord 0 yi zi k) atTop (𝓝 0)
    simp only [limWitnessCoord, ite_true]
    split_ifs
    · exact tendsto_const_nhds
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  · refine tendsto_const_nhds.congr fun k ↦ ?_; simp [limWitnessCoord, hx0]

private lemma limWitnessCoord_spec {xi yi zi : ℝ} {k : ℕ}
    (hp : 0 < xi → zi = yi) (hn : xi < 0 → zi = 0)
    (hz : xi = 0 → (0 ≤ zi ∧ zi ≤ yi) ∨ zi = 0 ∨ zi = yi) :
    (0 < limWitnessCoord xi yi zi k → zi = yi) ∧
      (limWitnessCoord xi yi zi k < 0 → zi = 0) ∧
      (limWitnessCoord xi yi zi k = 0 → 0 ≤ zi ∧ zi ≤ yi) := by
  have hpos_inv : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
  by_cases hx0 : xi = 0
  · have hz0 := hz hx0
    simp only [limWitnessCoord, hx0, ite_true]
    split_ifs with h1 h2
    · exact ⟨fun h ↦ False.elim (lt_irrefl 0 h), fun h ↦ False.elim (lt_irrefl 0 h), fun _ ↦ h1⟩
    · exact ⟨fun _ ↦ h2, fun h ↦ False.elim (h.not_gt hpos_inv),
        fun h ↦ False.elim (hpos_inv.ne' h)⟩
    · refine ⟨fun h ↦ False.elim (by linarith), fun _ ↦ ?_, fun h ↦ False.elim (by linarith)⟩
      rcases hz0 with h_icc | h_0 | h_y
      · exact False.elim (h1 h_icc)
      · exact h_0
      · exact False.elim (h2 h_y)
  · simp only [limWitnessCoord, hx0, ite_false]
    exact ⟨hp, hn, fun h ↦ False.elim h⟩

/-- Exact unconditional formula for the limiting (Mordukhovich) coderivative of metric projection
onto `ProperCone.nonnegOrthant (Fin n)`. -/
theorem mem_innerLimitingCoderivative_proj_nonnegOrthant_iff {n : ℕ}
    (xBar y z : EuclideanSpace ℝ (Fin n)) :
    z ∈ VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y ↔
      (∀ i ∈ posIdx xBar, z.ofLp i = y.ofLp i) ∧
      (∀ i ∈ negIdx xBar, z.ofLp i = 0) ∧
      (∀ i ∈ zeroIdx xBar, (0 ≤ z.ofLp i ∧ z.ofLp i ≤ y.ofLp i) ∨
        z.ofLp i = 0 ∨ z.ofLp i = y.ofLp i) := by
  constructor
  · intro hz
    rw [VariationalAnalysis.mem_innerLimitingCoderivative_iff_exists_seq] at hz
    rcases hz with ⟨xn, un, yn, dn, hmem, hx, _, hd, hu⟩
    have hreg : ∀ k, (∀ i ∈ posIdx (xn k), (un k).ofLp i = (dn k).ofLp i) ∧
        (∀ i ∈ negIdx (xn k), (un k).ofLp i = 0) ∧
        (∀ i ∈ zeroIdx (xn k), 0 ≤ (un k).ofLp i ∧ (un k).ofLp i ≤ (dn k).ofLp i) := fun k ↦ by
      have hyn : yn k = (ProperCone.nonnegOrthant (Fin n)).proj (xn k) := by
        by_contra hne
        have hemp := VariationalAnalysis.innerRegularCoderivative_of_notMem
          (F := fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
          (x := xn k) (y := yn k) hne (dn k)
        have hk := hmem k; rw [hemp] at hk; exact Set.notMem_empty _ hk
      exact (mem_innerRegularCoderivative_proj_nonnegOrthant_iff (xn k) (dn k) (un k)).1
        (hyn ▸ hmem k)
    have hx_c : ∀ i, Tendsto (fun k ↦ (xn k).ofLp i) atTop (𝓝 (xBar.ofLp i)) :=
      fun i ↦ ((PiLp.continuous_apply 2 _ i).tendsto xBar).comp hx
    have hu_c : ∀ i, Tendsto (fun k ↦ (un k).ofLp i) atTop (𝓝 (z.ofLp i)) :=
      fun i ↦ ((PiLp.continuous_apply 2 _ i).tendsto z).comp hu
    have hd_c : ∀ i, Tendsto (fun k ↦ (dn k).ofLp i) atTop (𝓝 (y.ofLp i)) :=
      fun i ↦ ((PiLp.continuous_apply 2 _ i).tendsto y).comp hd
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i _ ↦ ?_⟩
    · have hev : ∀ᶠ k in atTop, (un k).ofLp i = (dn k).ofLp i :=
        ((hx_c i).eventually (eventually_gt_nhds (mem_posIdx_iff.1 hi))).mono fun k hk ↦
          (hreg k).1 i (mem_posIdx_iff.2 hk)
      exact tendsto_nhds_unique (hu_c i) ((hd_c i).congr' (hev.mono fun _ h ↦ h.symm))
    · have hev : ∀ᶠ k in atTop, (un k).ofLp i = 0 :=
        ((hx_c i).eventually (eventually_lt_nhds (mem_negIdx_iff.1 hi))).mono fun k hk ↦
          (hreg k).2.1 i (mem_negIdx_iff.2 hk)
      exact tendsto_nhds_unique (hu_c i) (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    · rcases frequently_sign_trichotomy xn i with hpos | hneg | hzero
      · obtain ⟨φ, hφ, hφ_pos⟩ := extraction_of_frequently_atTop hpos
        have huφ := (hu_c i).comp hφ.tendsto_atTop
        rw [show ((fun k ↦ (un k).ofLp i) ∘ φ) = fun m ↦ (dn (φ m)).ofLp i from funext fun m ↦
          (hreg (φ m)).1 i (mem_posIdx_iff.2 (hφ_pos m))] at huφ
        exact Or.inr (Or.inr (tendsto_nhds_unique huφ ((hd_c i).comp hφ.tendsto_atTop)))
      · obtain ⟨φ, hφ, hφ_neg⟩ := extraction_of_frequently_atTop hneg
        have huφ := (hu_c i).comp hφ.tendsto_atTop
        rw [show ((fun k ↦ (un k).ofLp i) ∘ φ) = 0 from funext fun m ↦
          (hreg (φ m)).2.1 i (mem_negIdx_iff.2 (hφ_neg m))] at huφ
        exact Or.inr (Or.inl (tendsto_nhds_unique huφ tendsto_const_nhds))
      · obtain ⟨φ, hφ, hφ_zero⟩ := extraction_of_frequently_atTop hzero
        have hbd : ∀ m, 0 ≤ (un (φ m)).ofLp i ∧ (un (φ m)).ofLp i ≤ (dn (φ m)).ofLp i := fun m ↦
          (hreg (φ m)).2.2 i (mem_zeroIdx_iff.2 (hφ_zero m))
        exact Or.inl ⟨ge_of_tendsto ((hu_c i).comp hφ.tendsto_atTop)
            (Eventually.of_forall fun m ↦ (hbd m).1),
          le_of_tendsto_of_tendsto ((hu_c i).comp hφ.tendsto_atTop)
            ((hd_c i).comp hφ.tendsto_atTop) (Eventually.of_forall fun m ↦ (hbd m).2)⟩
  · rintro ⟨hz_pos, hz_neg, hz_zero⟩
    rw [VariationalAnalysis.mem_innerLimitingCoderivative_iff_exists_seq]
    let xn : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
      WithLp.toLp 2 fun i ↦ limWitnessCoord (xBar.ofLp i) (y.ofLp i) (z.ofLp i) k
    have hx : Tendsto xn atTop (𝓝 xBar) := by
      have hpi := tendsto_pi_nhds.2 fun i ↦
        tendsto_limWitnessCoord (xBar.ofLp i) (y.ofLp i) (z.ofLp i)
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp hpi).congr
        fun _ ↦ rfl
    refine ⟨xn, fun _ ↦ z, fun k ↦ (ProperCone.nonnegOrthant (Fin n)).proj (xn k), fun _ ↦ y,
      fun k ↦ ?_, hx,
      ((ProperCone.continuous_proj (ProperCone.nonnegOrthant (Fin n))).tendsto xBar).comp hx,
      tendsto_const_nhds, tendsto_const_nhds⟩
    rw [mem_innerRegularCoderivative_proj_nonnegOrthant_iff]
    refine ⟨fun i hi ↦ (limWitnessCoord_spec (hz_pos i) (hz_neg i) (hz_zero i)).1 hi,
      fun i hi ↦ (limWitnessCoord_spec (hz_pos i) (hz_neg i) (hz_zero i)).2.1 hi,
      fun i hi ↦ (limWitnessCoord_spec (hz_pos i) (hz_neg i) (hz_zero i)).2.2 hi⟩

/-- Exact unconditional set formula for the limiting (Mordukhovich) coderivative of metric
projection onto `ProperCone.nonnegOrthant (Fin n)`. -/
theorem innerLimitingCoderivative_proj_nonnegOrthant {n : ℕ}
    (xBar y : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y =
      {z | (∀ i ∈ posIdx xBar, z.ofLp i = y.ofLp i) ∧
           (∀ i ∈ negIdx xBar, z.ofLp i = 0) ∧
           (∀ i ∈ zeroIdx xBar, (0 ≤ z.ofLp i ∧ z.ofLp i ≤ y.ofLp i) ∨
             z.ofLp i = 0 ∨ z.ofLp i = y.ofLp i)} := by
  ext z; exact mem_innerLimitingCoderivative_proj_nonnegOrthant_iff xBar y z

/-- Exact characterization of coincidence between the limiting and regular coderivatives of
`ProperCone.nonnegOrthant` projection: they coincide iff `zeroIdx xBar ∩ negIdx y = ∅`. -/
theorem innerLimitingCoderivative_proj_nonnegOrthant_eq_innerRegularCoderivative_iff {n : ℕ}
    (xBar y : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.innerLimitingCoderivative
          (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
          xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y =
        VariationalAnalysis.innerRegularCoderivative
          (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
          xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y ↔
      zeroIdx xBar ∩ negIdx y = ∅ := by
  constructor
  · intro hEq; rw [Set.eq_empty_iff_forall_notMem]; intro i₀ ⟨hx0, hy0⟩
    let z : EuclideanSpace ℝ (Fin n) := orthantProjDeriv xBar y
    have hz_lim : z ∈ VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y := by
      rw [mem_innerLimitingCoderivative_proj_nonnegOrthant_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · simp [z, mem_posIdx_iff.1 hi]
      · simp [z, not_lt.2 (mem_negIdx_iff.1 hi).le]
      · exact Or.inr (Or.inl (by simp [z, mem_zeroIdx_iff.1 hi]))
    rw [hEq, mem_innerRegularCoderivative_proj_nonnegOrthant_iff] at hz_lim
    have hbd := hz_lim.2.2 i₀ hx0; have hyneg : y.ofLp i₀ < 0 := mem_negIdx_iff.1 hy0; linarith
  · intro hemp; ext z
    rw [mem_innerLimitingCoderivative_proj_nonnegOrthant_iff,
      mem_innerRegularCoderivative_proj_nonnegOrthant_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ ?_
    have hy0 : 0 ≤ y.ofLp i := by
      by_contra hlt; exact (Set.eq_empty_iff_forall_notMem.1 hemp i) ⟨hi, not_le.1 hlt⟩
    refine ⟨fun h ↦ ?_, Or.inl⟩
    rcases h with h | h | h
    · exact h
    · rw [h]; exact ⟨le_rfl, hy0⟩
    · rw [h]; exact ⟨hy0, le_rfl⟩

/-- Conditional coincidence of limiting and regular coderivatives when
`zeroIdx xBar ∩ negIdx y = ∅`. -/
theorem innerLimitingCoderivative_proj_nonnegOrthant_eq_innerRegularCoderivative {n : ℕ}
    {xBar y : EuclideanSpace ℝ (Fin n)} (h : zeroIdx xBar ∩ negIdx y = ∅) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y =
      VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y :=
  (innerLimitingCoderivative_proj_nonnegOrthant_eq_innerRegularCoderivative_iff xBar y).2 h

/-- Conditional coincidence of limiting and regular coderivatives when `0 ≤ y.ofLp i` for every
`i ∈ zeroIdx xBar`. -/
theorem innerLimitingCoderivative_proj_nonnegOrthant_eq_innerRegularCoderivative_of_nonneg
    {n : ℕ} {xBar y : EuclideanSpace ℝ (Fin n)}
    (h : ∀ i ∈ zeroIdx xBar, 0 ≤ y.ofLp i) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y =
      VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y := by
  refine innerLimitingCoderivative_proj_nonnegOrthant_eq_innerRegularCoderivative ?_
  rw [Set.eq_empty_iff_forall_notMem]; intro i ⟨hi0, hineg⟩
  exact not_lt.2 (h i hi0) (mem_negIdx_iff.1 hineg)

/-- One-dimensional counterexample separating the limiting and regular coderivatives when
`zeroIdx xBar ∩ negIdx y` is nonempty (`xBar = 0`, `y = -!₂[1]`). -/
theorem limitingCoderivative_ne_regularCoderivative_fin1_witness :
    let xBar : EuclideanSpace ℝ (Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1) := -!₂[1]
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 1)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 1)).proj xBar) y ∧
      y ∈ VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 1)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 1)).proj xBar) y ∧
      VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 1)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 1)).proj xBar) y = ∅ ∧
      VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 1)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 1)).proj xBar) y ≠
      VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 1)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 1)).proj xBar) y := by
  intro xBar y
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ VariationalAnalysis.innerLimitingCoderivative
      (fun u ↦ {(ProperCone.nonnegOrthant (Fin 1)).proj u})
      xBar ((ProperCone.nonnegOrthant (Fin 1)).proj xBar) y := by
    rw [mem_innerLimitingCoderivative_proj_nonnegOrthant_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun _ _ ↦ Or.inr (Or.inl rfl)⟩ <;> simp [xBar] at hi
  have hy : y ∈ VariationalAnalysis.innerLimitingCoderivative
      (fun u ↦ {(ProperCone.nonnegOrthant (Fin 1)).proj u})
      xBar ((ProperCone.nonnegOrthant (Fin 1)).proj xBar) y := by
    rw [mem_innerLimitingCoderivative_proj_nonnegOrthant_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun _ _ ↦ Or.inr (Or.inr rfl)⟩ <;> simp [xBar] at hi
  have hemp : VariationalAnalysis.innerRegularCoderivative
      (fun u ↦ {(ProperCone.nonnegOrthant (Fin 1)).proj u})
      xBar ((ProperCone.nonnegOrthant (Fin 1)).proj xBar) y = ∅ :=
    innerRegularCoderivative_proj_nonnegOrthant_eq_empty ⟨0, by simp [y], by simp [xBar]⟩
  exact ⟨h0, hy, hemp, fun hEq ↦ by rw [hEq, hemp] at h0; exact h0⟩

end LimitingCoderivative

/-! ### Low-Dimensional Examples -/

section Examples

private def coordCondReg (xi yi zi : ℝ) : Prop :=
  if 0 < xi then zi = yi else if xi < 0 then zi = 0 else 0 ≤ zi ∧ zi ≤ yi

private lemma mem_reg_iff_coordCondReg {n : ℕ} (xBar y z : EuclideanSpace ℝ (Fin n)) :
    z ∈ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin n)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin n)).proj xBar) y ↔
      ∀ i, coordCondReg (xBar.ofLp i) (y.ofLp i) (z.ofLp i) := by
  rw [mem_innerRegularCoderivative_proj_nonnegOrthant_iff]
  constructor
  · intro ⟨hp, hn, hz⟩ i
    dsimp [coordCondReg]
    split_ifs with h1 h2
    · exact hp i (mem_posIdx_iff.2 h1)
    · exact hn i (mem_negIdx_iff.2 h2)
    · exact hz i (mem_zeroIdx_iff.2 (le_antisymm (not_lt.1 h1) (not_lt.1 h2)))
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hc := h i; dsimp [coordCondReg] at hc
      simpa [mem_posIdx_iff.1 hi] using hc
    · have hneg := mem_negIdx_iff.1 hi
      have hc := h i; dsimp [coordCondReg] at hc
      simpa [hneg, not_lt.2 hneg.le] using hc
    · have hz0 := mem_zeroIdx_iff.1 hi
      have hc := h i; dsimp [coordCondReg] at hc
      simpa [hz0] using hc

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma eucl_eq_iff_fin2 {x y : EuclideanSpace ℝ (Fin 2)} :
    x = y ↔ x.ofLp 0 = y.ofLp 0 ∧ x.ofLp 1 = y.ofLp 1 := by
  rw [WithLp.ext_iff, funext_iff, Fin.forall_fin_two]

private lemma eucl_eq_iff_fin3 {x y : EuclideanSpace ℝ (Fin 3)} :
    x = y ↔ x.ofLp 0 = y.ofLp 0 ∧ x.ofLp 1 = y.ofLp 1 ∧ x.ofLp 2 = y.ofLp 2 := by
  rw [WithLp.ext_iff, funext_iff, forall_fin_three]

private lemma reg_fin2_iff (xBar y z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y ↔
      coordCondReg (xBar.ofLp 0) (y.ofLp 0) (z.ofLp 0) ∧
      coordCondReg (xBar.ofLp 1) (y.ofLp 1) (z.ofLp 1) := by
  rw [mem_reg_iff_coordCondReg, Fin.forall_fin_two]

private lemma reg_fin3_iff (xBar y z : EuclideanSpace ℝ (Fin 3)) :
    z ∈ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 3)).proj xBar) y ↔
      coordCondReg (xBar.ofLp 0) (y.ofLp 0) (z.ofLp 0) ∧
      coordCondReg (xBar.ofLp 1) (y.ofLp 1) (z.ofLp 1) ∧
      coordCondReg (xBar.ofLp 2) (y.ofLp 2) (z.ofLp 2) := by
  rw [mem_reg_iff_coordCondReg, forall_fin_three]

private lemma lim_eq_reg_fin2 {xBar y : EuclideanSpace ℝ (Fin 2)}
    (h0 : xBar.ofLp 0 = 0 → 0 ≤ y.ofLp 0) (h1 : xBar.ofLp 1 = 0 → 0 ≤ y.ofLp 1) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y =
      VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y := by
  refine innerLimitingCoderivative_proj_nonnegOrthant_eq_innerRegularCoderivative_of_nonneg ?_
  intro i hi; fin_cases i <;> [exact h0 hi; exact h1 hi]

private lemma lim_eq_reg_vec3 (a b c : ℝ) (y : EuclideanSpace ℝ (Fin 3))
    (ha : a = 0 → 0 ≤ y.ofLp 0) (hb : b = 0 → 0 ≤ y.ofLp 1) (hc : c = 0 → 0 ≤ y.ofLp 2) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, b, c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, b, c]) y =
      VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, b, c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, b, c]) y := by
  refine innerLimitingCoderivative_proj_nonnegOrthant_eq_innerRegularCoderivative_of_nonneg ?_
  intro i hi
  fin_cases i
  · exact ha (by simpa using hi)
  · exact hb (by simpa using hi)
  · exact hc (by simpa using hi)

/-! #### Two-Dimensional Cases -/

/-- Regular coderivative in `ℝ²` when `0 < xBar.ofLp 0` and `0 < xBar.ofLp 1`. -/
theorem eucl2D_reg_pos_pos {xBar : EuclideanSpace ℝ (Fin 2)}
    (h0 : 0 < xBar.ofLp 0) (h1 : 0 < xBar.ofLp 1) (y : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y = {y} := by
  ext z; rw [reg_fin2_iff, Set.mem_singleton_iff, eucl_eq_iff_fin2]; simp [coordCondReg, h0, h1]

/-- Limiting coderivative in `ℝ²` when `0 < xBar.ofLp 0` and `0 < xBar.ofLp 1`. -/
theorem eucl2D_lim_pos_pos {xBar : EuclideanSpace ℝ (Fin 2)}
    (h0 : 0 < xBar.ofLp 0) (h1 : 0 < xBar.ofLp 1) (y : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y = {y} := by
  rw [lim_eq_reg_fin2 (fun h ↦ False.elim (h0.ne' h)) (fun h ↦ False.elim (h1.ne' h)),
    eucl2D_reg_pos_pos h0 h1]

/-- Regular coderivative in `ℝ²` when `xBar.ofLp 0 < 0` and `xBar.ofLp 1 < 0`. -/
theorem eucl2D_reg_neg_neg {xBar : EuclideanSpace ℝ (Fin 2)}
    (h0 : xBar.ofLp 0 < 0) (h1 : xBar.ofLp 1 < 0) (y : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y = {0} := by
  ext z; rw [reg_fin2_iff, Set.mem_singleton_iff, eucl_eq_iff_fin2]
  simp [coordCondReg, h0, h1, not_lt.2 h0.le, not_lt.2 h1.le]

/-- Limiting coderivative in `ℝ²` when `xBar.ofLp 0 < 0` and `xBar.ofLp 1 < 0`. -/
theorem eucl2D_lim_neg_neg {xBar : EuclideanSpace ℝ (Fin 2)}
    (h0 : xBar.ofLp 0 < 0) (h1 : xBar.ofLp 1 < 0) (y : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y = {0} := by
  rw [lim_eq_reg_fin2 (fun h ↦ False.elim (h0.ne h)) (fun h ↦ False.elim (h1.ne h)),
    eucl2D_reg_neg_neg h0 h1]

/-- Regular coderivative in `ℝ²` when `0 < xBar.ofLp 0` and `xBar.ofLp 1 < 0`. -/
theorem eucl2D_reg_pos_neg {xBar : EuclideanSpace ℝ (Fin 2)}
    (h0 : 0 < xBar.ofLp 0) (h1 : xBar.ofLp 1 < 0) (y : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y = {!₂[y.ofLp 0, 0]} := by
  ext z; rw [reg_fin2_iff, Set.mem_singleton_iff, eucl_eq_iff_fin2]
  simp [coordCondReg, h0, h1, not_lt.2 h1.le]

/-- Limiting coderivative in `ℝ²` when `0 < xBar.ofLp 0` and `xBar.ofLp 1 < 0`. -/
theorem eucl2D_lim_pos_neg {xBar : EuclideanSpace ℝ (Fin 2)}
    (h0 : 0 < xBar.ofLp 0) (h1 : xBar.ofLp 1 < 0) (y : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y = {!₂[y.ofLp 0, 0]} := by
  rw [lim_eq_reg_fin2 (fun h ↦ False.elim (h0.ne' h)) (fun h ↦ False.elim (h1.ne h)),
    eucl2D_reg_pos_neg h0 h1]

/-- Regular coderivative in `ℝ²` when `xBar.ofLp 0 < 0` and `0 < xBar.ofLp 1`. -/
theorem eucl2D_reg_neg_pos {xBar : EuclideanSpace ℝ (Fin 2)}
    (h0 : xBar.ofLp 0 < 0) (h1 : 0 < xBar.ofLp 1) (y : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y = {!₂[0, y.ofLp 1]} := by
  ext z; rw [reg_fin2_iff, Set.mem_singleton_iff, eucl_eq_iff_fin2]
  simp [coordCondReg, h0, h1, not_lt.2 h0.le]

/-- Limiting coderivative in `ℝ²` when `xBar.ofLp 0 < 0` and `0 < xBar.ofLp 1`. -/
theorem eucl2D_lim_neg_pos {xBar : EuclideanSpace ℝ (Fin 2)}
    (h0 : xBar.ofLp 0 < 0) (h1 : 0 < xBar.ofLp 1) (y : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y = {!₂[0, y.ofLp 1]} := by
  rw [lim_eq_reg_fin2 (fun h ↦ False.elim (h0.ne h)) (fun h ↦ False.elim (h1.ne' h)),
    eucl2D_reg_neg_pos h0 h1]

/-- Regular coderivative in `ℝ²` when `0 < xBar.ofLp 0` and `xBar.ofLp 1 = 0`. -/
theorem eucl2D_reg_pos_zero {xBar : EuclideanSpace ℝ (Fin 2)}
    (h0 : 0 < xBar.ofLp 0) (h1 : xBar.ofLp 1 = 0) (y : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y =
      {z | z.ofLp 0 = y.ofLp 0 ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1)} := by
  ext z; rw [reg_fin2_iff]; simp [coordCondReg, h0, h1]

/-- Limiting coderivative in `ℝ²` when `0 < xBar.ofLp 0`, `xBar.ofLp 1 = 0`, `0 ≤ y.ofLp 1`. -/
theorem eucl2D_lim_pos_zero {xBar y : EuclideanSpace ℝ (Fin 2)}
    (h0 : 0 < xBar.ofLp 0) (h1 : xBar.ofLp 1 = 0) (hy1 : 0 ≤ y.ofLp 1) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y =
      {z | z.ofLp 0 = y.ofLp 0 ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1)} := by
  rw [lim_eq_reg_fin2 (fun h ↦ False.elim (h0.ne' h)) (fun _ ↦ hy1), eucl2D_reg_pos_zero h0 h1]

/-- Regular coderivative in `ℝ²` when `xBar.ofLp 0 = 0` and `0 < xBar.ofLp 1`. -/
theorem eucl2D_reg_zero_pos {xBar : EuclideanSpace ℝ (Fin 2)}
    (h0 : xBar.ofLp 0 = 0) (h1 : 0 < xBar.ofLp 1) (y : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y =
      {z | z.ofLp 0 ∈ Set.Icc 0 (y.ofLp 0) ∧ z.ofLp 1 = y.ofLp 1} := by
  ext z; rw [reg_fin2_iff]; simp [coordCondReg, h0, h1]

/-- Limiting coderivative in `ℝ²` when `xBar.ofLp 0 = 0`, `0 < xBar.ofLp 1`, `0 ≤ y.ofLp 0`. -/
theorem eucl2D_lim_zero_pos {xBar y : EuclideanSpace ℝ (Fin 2)}
    (h0 : xBar.ofLp 0 = 0) (h1 : 0 < xBar.ofLp 1) (hy0 : 0 ≤ y.ofLp 0) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y =
      {z | z.ofLp 0 ∈ Set.Icc 0 (y.ofLp 0) ∧ z.ofLp 1 = y.ofLp 1} := by
  rw [lim_eq_reg_fin2 (fun _ ↦ hy0) (fun h ↦ False.elim (h1.ne' h)), eucl2D_reg_zero_pos h0 h1]

/-- Regular coderivative in `ℝ²` when `xBar.ofLp 0 < 0` and `xBar.ofLp 1 = 0`. -/
theorem eucl2D_reg_neg_zero {xBar : EuclideanSpace ℝ (Fin 2)}
    (h0 : xBar.ofLp 0 < 0) (h1 : xBar.ofLp 1 = 0) (y : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y =
      {z | z.ofLp 0 = 0 ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1)} := by
  ext z; rw [reg_fin2_iff]; simp [coordCondReg, h0, h1, not_lt.2 h0.le]

/-- Limiting coderivative in `ℝ²` when `xBar.ofLp 0 < 0`, `xBar.ofLp 1 = 0`, `0 ≤ y.ofLp 1`. -/
theorem eucl2D_lim_neg_zero {xBar y : EuclideanSpace ℝ (Fin 2)}
    (h0 : xBar.ofLp 0 < 0) (h1 : xBar.ofLp 1 = 0) (hy1 : 0 ≤ y.ofLp 1) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y =
      {z | z.ofLp 0 = 0 ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1)} := by
  rw [lim_eq_reg_fin2 (fun h ↦ False.elim (h0.ne h)) (fun _ ↦ hy1), eucl2D_reg_neg_zero h0 h1]

/-- Regular coderivative in `ℝ²` when `xBar.ofLp 0 = 0` and `xBar.ofLp 1 < 0`. -/
theorem eucl2D_reg_zero_neg {xBar : EuclideanSpace ℝ (Fin 2)}
    (h0 : xBar.ofLp 0 = 0) (h1 : xBar.ofLp 1 < 0) (y : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y =
      {z | z.ofLp 0 ∈ Set.Icc 0 (y.ofLp 0) ∧ z.ofLp 1 = 0} := by
  ext z; rw [reg_fin2_iff]; simp [coordCondReg, h0, h1, not_lt.2 h1.le]

/-- Limiting coderivative in `ℝ²` when `xBar.ofLp 0 = 0`, `xBar.ofLp 1 < 0`, `0 ≤ y.ofLp 0`. -/
theorem eucl2D_lim_zero_neg {xBar y : EuclideanSpace ℝ (Fin 2)}
    (h0 : xBar.ofLp 0 = 0) (h1 : xBar.ofLp 1 < 0) (hy0 : 0 ≤ y.ofLp 0) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y =
      {z | z.ofLp 0 ∈ Set.Icc 0 (y.ofLp 0) ∧ z.ofLp 1 = 0} := by
  rw [lim_eq_reg_fin2 (fun _ ↦ hy0) (fun h ↦ False.elim (h1.ne h)), eucl2D_reg_zero_neg h0 h1]

/-- Regular coderivative in `ℝ²` when `xBar.ofLp 0 = 0` and `xBar.ofLp 1 = 0`. -/
theorem eucl2D_reg_zero_zero {xBar : EuclideanSpace ℝ (Fin 2)}
    (h0 : xBar.ofLp 0 = 0) (h1 : xBar.ofLp 1 = 0) (y : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y =
      {z | z.ofLp 0 ∈ Set.Icc 0 (y.ofLp 0) ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1)} := by
  ext z; rw [reg_fin2_iff]; simp [coordCondReg, h0, h1]

/-- Limiting coderivative in `ℝ²` when `xBar.ofLp 0 = 0`, `xBar.ofLp 1 = 0`, and
`0 ≤ y.ofLp 0`, `0 ≤ y.ofLp 1`. -/
theorem eucl2D_lim_zero_zero {xBar y : EuclideanSpace ℝ (Fin 2)}
    (h0 : xBar.ofLp 0 = 0) (h1 : xBar.ofLp 1 = 0) (hy0 : 0 ≤ y.ofLp 0) (hy1 : 0 ≤ y.ofLp 1) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y =
      {z | z.ofLp 0 ∈ Set.Icc 0 (y.ofLp 0) ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1)} := by
  rw [lim_eq_reg_fin2 (fun _ ↦ hy0) (fun _ ↦ hy1), eucl2D_reg_zero_zero h0 h1]

/-- Counterexample refuting the literal `(xBar.ofLp 0, 0)` formula in the `0 < xBar.ofLp 0`,
`xBar.ofLp 1 < 0` case in `ℝ²`. -/
theorem eucl2D_case3_literal_counterexample :
    let xBar : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[2, 3]
    !₂[y.ofLp 0, 0] ∈ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y ∧
      !₂[xBar.ofLp 0, 0] ∉ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y := by
  intro xBar y
  rw [eucl2D_reg_pos_neg (xBar := xBar) (by norm_num [xBar]) (by norm_num [xBar]) y]
  refine ⟨Set.mem_singleton _, fun hmem ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) (Set.mem_singleton_iff.1 hmem)
  norm_num [xBar, y] at h0

/-- Counterexample refuting the literal `(0, xBar.ofLp 1)` formula in the `xBar.ofLp 0 < 0`,
`0 < xBar.ofLp 1` case in `ℝ²`. -/
theorem eucl2D_case4_literal_counterexample :
    let xBar : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[3, 2]
    !₂[0, y.ofLp 1] ∈ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y ∧
      !₂[0, xBar.ofLp 1] ∉ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y := by
  intro xBar y
  rw [eucl2D_reg_neg_pos (xBar := xBar) (by norm_num [xBar]) (by norm_num [xBar]) y]
  refine ⟨Set.mem_singleton _, fun hmem ↦ ?_⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) (Set.mem_singleton_iff.1 hmem)
  norm_num [xBar, y] at h1

/-- Counterexample showing non-coincidence on a 2D boundary point when `y.ofLp 1 < 0`. -/
theorem eucl2D_boundary_neg_counterexample :
    let xBar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[2, -1]
    !₂[2, 0] ∈ VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y ∧
      !₂[2, -1] ∈ VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y ∧
      VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
        xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y = ∅ := by
  intro xBar y
  have hmem0 : !₂[(2 : ℝ), 0] ∈ VariationalAnalysis.innerLimitingCoderivative
      (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
      xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y := by
    rw [mem_innerLimitingCoderivative_proj_nonnegOrthant_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> simp_all [xBar, y]
    · fin_cases i <;> simp [xBar] at hi; norm_num at hi
    · fin_cases i
      · simp [xBar] at hi
      · exact Or.inr (Or.inl (by simp))
  have hmem1 : !₂[(2 : ℝ), -1] ∈ VariationalAnalysis.innerLimitingCoderivative
      (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
      xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y := by
    rw [mem_innerLimitingCoderivative_proj_nonnegOrthant_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> simp_all [xBar, y]
    · fin_cases i <;> simp [xBar] at hi; norm_num at hi
    · fin_cases i
      · simp [xBar] at hi
      · exact Or.inr (Or.inr (by simp [y]))
  have hemp : VariationalAnalysis.innerRegularCoderivative
      (fun u ↦ {(ProperCone.nonnegOrthant (Fin 2)).proj u})
      xBar ((ProperCone.nonnegOrthant (Fin 2)).proj xBar) y = ∅ :=
    innerRegularCoderivative_proj_nonnegOrthant_eq_empty ⟨1, by norm_num [y], by norm_num [xBar]⟩
  exact ⟨hmem0, hmem1, hemp⟩

/-! #### Three-Dimensional Cases -/

/-- Regular coderivative in `ℝ³` at `!₂[a, b, c]` with `0 < a`, `0 < b`, `0 < c`. -/
theorem eucl3D_reg_pos_pos_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, b, c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, b, c]) y = {y} := by
  ext z; rw [reg_fin3_iff, Set.mem_singleton_iff, eucl_eq_iff_fin3]; simp [coordCondReg, ha, hb, hc]

/-- Limiting coderivative in `ℝ³` at `!₂[a, b, c]` with `0 < a`, `0 < b`, `0 < c`. -/
theorem eucl3D_lim_pos_pos_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, b, c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, b, c]) y = {y} := by
  rw [lim_eq_reg_vec3 a b c y (fun h ↦ absurd h ha.ne') (fun h ↦ absurd h hb.ne')
    (fun h ↦ absurd h hc.ne'), eucl3D_reg_pos_pos_pos ha hb hc]

/-- Regular coderivative in `ℝ³` at `!₂[-a, -b, -c]` with `0 < a`, `0 < b`, `0 < c`. -/
theorem eucl3D_reg_neg_neg_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[-a, -b, -c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[-a, -b, -c]) y = {0} := by
  ext z; rw [reg_fin3_iff, Set.mem_singleton_iff, eucl_eq_iff_fin3]
  simp [coordCondReg, ha, hb, hc, not_lt.2 ha.le, not_lt.2 hb.le, not_lt.2 hc.le]

/-- Limiting coderivative in `ℝ³` at `!₂[-a, -b, -c]` with `0 < a`, `0 < b`, `0 < c`. -/
theorem eucl3D_lim_neg_neg_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[-a, -b, -c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[-a, -b, -c]) y = {0} := by
  rw [lim_eq_reg_vec3 (-a) (-b) (-c) y (fun h ↦ by linarith) (fun h ↦ by linarith)
    (fun h ↦ by linarith), eucl3D_reg_neg_neg_neg ha hb hc]

/-- Regular coderivative in `ℝ³` at `!₂[a, b, 0]` with `0 < a`, `0 < b`. -/
theorem eucl3D_reg_pos_pos_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, b, 0] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, b, 0]) y =
      {z | z.ofLp 0 = y.ofLp 0 ∧ z.ofLp 1 = y.ofLp 1 ∧ z.ofLp 2 ∈ Set.Icc 0 (y.ofLp 2)} := by
  ext z; rw [reg_fin3_iff]; simp [coordCondReg, ha, hb]

/-- Limiting coderivative in `ℝ³` at `!₂[a, b, 0]` with `0 < a`, `0 < b`, `0 ≤ y.ofLp 2`. -/
theorem eucl3D_lim_pos_pos_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {y : EuclideanSpace ℝ (Fin 3)} (hy2 : 0 ≤ y.ofLp 2) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, b, 0] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, b, 0]) y =
      {z | z.ofLp 0 = y.ofLp 0 ∧ z.ofLp 1 = y.ofLp 1 ∧ z.ofLp 2 ∈ Set.Icc 0 (y.ofLp 2)} := by
  rw [lim_eq_reg_vec3 a b 0 y (fun h ↦ absurd h ha.ne') (fun h ↦ absurd h hb.ne')
    (fun _ ↦ hy2), eucl3D_reg_pos_pos_zero ha hb]

/-- Regular coderivative in `ℝ³` at `!₂[a, b, -c]` with `0 < a`, `0 < b`, `0 < c`. -/
theorem eucl3D_reg_pos_pos_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, b, -c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, b, -c]) y =
      {!₂[y.ofLp 0, y.ofLp 1, 0]} := by
  ext z; rw [reg_fin3_iff, Set.mem_singleton_iff, eucl_eq_iff_fin3]
  simp [coordCondReg, ha, hb, hc, not_lt.2 hc.le]

/-- Limiting coderivative in `ℝ³` at `!₂[a, b, -c]` with `0 < a`, `0 < b`, `0 < c`. -/
theorem eucl3D_lim_pos_pos_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, b, -c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, b, -c]) y =
      {!₂[y.ofLp 0, y.ofLp 1, 0]} := by
  rw [lim_eq_reg_vec3 a b (-c) y (fun h ↦ absurd h ha.ne') (fun h ↦ absurd h hb.ne')
    (fun h ↦ by linarith), eucl3D_reg_pos_pos_neg ha hb hc]

/-- Regular coderivative in `ℝ³` at `!₂[a, -b, -c]` with `0 < a`, `0 < b`, `0 < c`. -/
theorem eucl3D_reg_pos_neg_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, -b, -c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, -b, -c]) y =
      {!₂[y.ofLp 0, 0, 0]} := by
  ext z; rw [reg_fin3_iff, Set.mem_singleton_iff, eucl_eq_iff_fin3]
  simp [coordCondReg, ha, hb, hc, not_lt.2 hb.le, not_lt.2 hc.le]

/-- Limiting coderivative in `ℝ³` at `!₂[a, -b, -c]` with `0 < a`, `0 < b`, `0 < c`. -/
theorem eucl3D_lim_pos_neg_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, -b, -c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, -b, -c]) y =
      {!₂[y.ofLp 0, 0, 0]} := by
  rw [lim_eq_reg_vec3 a (-b) (-c) y (fun h ↦ absurd h ha.ne') (fun h ↦ by linarith)
    (fun h ↦ by linarith), eucl3D_reg_pos_neg_neg ha hb hc]

/-- Regular coderivative in `ℝ³` at `!₂[0, -b, -c]` with `0 < b`, `0 < c`. -/
theorem eucl3D_reg_zero_neg_neg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[0, -b, -c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[0, -b, -c]) y =
      {z | z.ofLp 0 ∈ Set.Icc 0 (y.ofLp 0) ∧ z.ofLp 1 = 0 ∧ z.ofLp 2 = 0} := by
  ext z; rw [reg_fin3_iff]; simp [coordCondReg, hb, hc, not_lt.2 hb.le, not_lt.2 hc.le]

/-- Limiting coderivative in `ℝ³` at `!₂[0, -b, -c]` with `0 < b`, `0 < c`, `0 ≤ y.ofLp 0`. -/
theorem eucl3D_lim_zero_neg_neg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {y : EuclideanSpace ℝ (Fin 3)} (hy0 : 0 ≤ y.ofLp 0) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[0, -b, -c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[0, -b, -c]) y =
      {z | z.ofLp 0 ∈ Set.Icc 0 (y.ofLp 0) ∧ z.ofLp 1 = 0 ∧ z.ofLp 2 = 0} := by
  rw [lim_eq_reg_vec3 0 (-b) (-c) y (fun _ ↦ hy0) (fun h ↦ by linarith)
    (fun h ↦ by linarith), eucl3D_reg_zero_neg_neg hb hc]

/-- Regular coderivative in `ℝ³` at `!₂[a, 0, -c]` with `0 < a`, `0 < c`. -/
theorem eucl3D_reg_pos_zero_neg {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, 0, -c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, 0, -c]) y =
      {z | z.ofLp 0 = y.ofLp 0 ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1) ∧ z.ofLp 2 = 0} := by
  ext z; rw [reg_fin3_iff]; simp [coordCondReg, ha, hc, not_lt.2 hc.le]

/-- Limiting coderivative in `ℝ³` at `!₂[a, 0, -c]` with `0 < a`, `0 < c`, `0 ≤ y.ofLp 1`. -/
theorem eucl3D_lim_pos_zero_neg {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {y : EuclideanSpace ℝ (Fin 3)} (hy1 : 0 ≤ y.ofLp 1) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, 0, -c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, 0, -c]) y =
      {z | z.ofLp 0 = y.ofLp 0 ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1) ∧ z.ofLp 2 = 0} := by
  rw [lim_eq_reg_vec3 a 0 (-c) y (fun h ↦ absurd h ha.ne') (fun _ ↦ hy1)
    (fun h ↦ by linarith), eucl3D_reg_pos_zero_neg ha hc]

/-- Regular coderivative in `ℝ³` at `!₂[a, 0, 0]` with `0 < a`. -/
theorem eucl3D_reg_pos_zero_zero {a : ℝ} (ha : 0 < a) (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, 0, 0] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, 0, 0]) y =
      {z | z.ofLp 0 = y.ofLp 0 ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1) ∧
        z.ofLp 2 ∈ Set.Icc 0 (y.ofLp 2)} := by
  ext z; rw [reg_fin3_iff]; simp [coordCondReg, ha]

/-- Limiting coderivative in `ℝ³` at `!₂[a, 0, 0]` with `0 < a`, `0 ≤ y.ofLp 1`,
`0 ≤ y.ofLp 2`. -/
theorem eucl3D_lim_pos_zero_zero {a : ℝ} (ha : 0 < a) {y : EuclideanSpace ℝ (Fin 3)}
    (hy1 : 0 ≤ y.ofLp 1) (hy2 : 0 ≤ y.ofLp 2) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[a, 0, 0] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[a, 0, 0]) y =
      {z | z.ofLp 0 = y.ofLp 0 ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1) ∧
        z.ofLp 2 ∈ Set.Icc 0 (y.ofLp 2)} := by
  rw [lim_eq_reg_vec3 a 0 0 y (fun h ↦ absurd h ha.ne') (fun _ ↦ hy1) (fun _ ↦ hy2),
    eucl3D_reg_pos_zero_zero ha]

/-- Regular coderivative in `ℝ³` at `!₂[0, 0, -c]` with `0 < c`. -/
theorem eucl3D_reg_zero_zero_neg {c : ℝ} (hc : 0 < c) (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[0, 0, -c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[0, 0, -c]) y =
      {z | z.ofLp 0 ∈ Set.Icc 0 (y.ofLp 0) ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1) ∧
        z.ofLp 2 = 0} := by
  ext z; rw [reg_fin3_iff]; simp [coordCondReg, hc, not_lt.2 hc.le]

/-- Limiting coderivative in `ℝ³` at `!₂[0, 0, -c]` with `0 < c`, `0 ≤ y.ofLp 0`,
`0 ≤ y.ofLp 1`. -/
theorem eucl3D_lim_zero_zero_neg {c : ℝ} (hc : 0 < c) {y : EuclideanSpace ℝ (Fin 3)}
    (hy0 : 0 ≤ y.ofLp 0) (hy1 : 0 ≤ y.ofLp 1) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[0, 0, -c] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[0, 0, -c]) y =
      {z | z.ofLp 0 ∈ Set.Icc 0 (y.ofLp 0) ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1) ∧
        z.ofLp 2 = 0} := by
  rw [lim_eq_reg_vec3 0 0 (-c) y (fun _ ↦ hy0) (fun _ ↦ hy1) (fun h ↦ by linarith),
    eucl3D_reg_zero_zero_neg hc]

/-- Regular coderivative in `ℝ³` at `!₂[0, 0, 0]`. -/
theorem eucl3D_reg_zero_zero_zero (y : EuclideanSpace ℝ (Fin 3)) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[0, 0, 0] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[0, 0, 0]) y =
      {z | z.ofLp 0 ∈ Set.Icc 0 (y.ofLp 0) ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1) ∧
        z.ofLp 2 ∈ Set.Icc 0 (y.ofLp 2)} := by
  ext z; rw [reg_fin3_iff]; simp [coordCondReg]

/-- Limiting coderivative in `ℝ³` at `!₂[0, 0, 0]` when all coordinates of `y` are
nonnegative. -/
theorem eucl3D_lim_zero_zero_zero {y : EuclideanSpace ℝ (Fin 3)}
    (hy0 : 0 ≤ y.ofLp 0) (hy1 : 0 ≤ y.ofLp 1) (hy2 : 0 ≤ y.ofLp 2) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {(ProperCone.nonnegOrthant (Fin 3)).proj u})
        !₂[0, 0, 0] ((ProperCone.nonnegOrthant (Fin 3)).proj !₂[0, 0, 0]) y =
      {z | z.ofLp 0 ∈ Set.Icc 0 (y.ofLp 0) ∧ z.ofLp 1 ∈ Set.Icc 0 (y.ofLp 1) ∧
        z.ofLp 2 ∈ Set.Icc 0 (y.ofLp 2)} := by
  rw [lim_eq_reg_vec3 0 0 0 y (fun _ ↦ hy0) (fun _ ↦ hy1) (fun _ ↦ hy2),
    eucl3D_reg_zero_zero_zero]

end Examples

end Papers.arxiv_2407_08007
