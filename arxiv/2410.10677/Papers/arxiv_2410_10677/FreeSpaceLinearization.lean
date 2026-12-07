module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn and Arindam Mandal,
   "A generalization of Lipschitz mappings", arXiv:2410.10677 (v2),
   https://arxiv.org/abs/2410.10677v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Operator.Extend
public import Papers.arxiv_2410_10677.LipschitzComparison
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Extensively Bounded Free Spaces and Universal Linearization

Formalization of Section 4 and Subsection 4.1 of Anil Kumar Karn and Arindam Mandal,
*A generalization of Lipschitz mappings*, `arXiv:2410.10677v2` (`merge.tex`, lines 397–474): the
Dirac evaluation functional $\delta_x^e \in (M^e)^*$ and map $\delta_M^e : M \to (M^e)^*$, the
extensively bounded free space $F_e(M) = \overline{\mathrm{span}}\{\delta_x^e : x \in M\}$, the
universal linearization isometric isomorphism
$\Phi_M^Y : E(M, Y) \xrightarrow{\sim} L(F_e(M), Y)$ and dual identification
$M^e \cong F_e(M)^*$, the extensively bounded adjoint $T^e$ and double adjoint $T^{ee}$, the
barycenter contraction $\beta_X^e : F_e(X) \to X$, and the annihilator characterization of $X^*$
inside $X^e$. All results hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_10677.diracEval`, `Papers.arxiv_2410_10677.norm_diracEval`,
  `Papers.arxiv_2410_10677.norm_diracEval_sub_ge`, `Papers.arxiv_2410_10677.diracMap`:
  point evaluation functionals $\delta_x^e \in (M^e)^*$ with $\|\delta_x^e\| = d(x, o_M)$ and
  $\|\delta_x^e - \delta_y^e\| \ge d(x, y)$.
* `Papers.arxiv_2410_10677.FreeExtSpace`, `Papers.arxiv_2410_10677.diracFreeMap`: the
  extensively bounded free space $F_e(M)$ and universal non-linear map $\delta_M^e : M \to F_e(M)$.
* `Papers.arxiv_2410_10677.linearize`, `Papers.arxiv_2410_10677.linearizeIso`,
  `Papers.arxiv_2410_10677.dualFreeSpaceIso`: universal linearization isometric isomorphism
  $\Phi_M^Y : E(M, Y) \simeq_{\mathrm{li}} L(F_e(M), Y)$ and $M^e \simeq_{\mathrm{li}} F_e(M)^*$.
* `Papers.arxiv_2410_10677.extAdjoint`, `Papers.arxiv_2410_10677.extDoubleAdjoint`: extensively
  bounded adjoint $T^e : N^e \to M^e$ and double adjoint $T^{ee} : M^{ee} \to N^{ee}$.
* `Papers.arxiv_2410_10677.barycenterMap`,
  `Papers.arxiv_2410_10677.mem_range_clmToExtBounded_iff_ker_barycenterMap`,
  `Papers.arxiv_2410_10677.range_dualFreeSpaceIso_comp_clmToExtBounded`: barycenter contraction
  $\beta_X^e : F_e(X) \to X$ and identification of $X^*$ as the annihilator of $\ker(\beta_X^e)$.

## Source correspondence

* Proposition 4.1 (`\label{prop check}`, `merge.tex`, lines 399–409): `diracEval` through
  `diracMap`.
* Remark 4.2 (`merge.tex`, lines 410–412):
  `norm_diracEval_eq_clmToLipZero_eq_clmToExtBounded`.
* Extensively bounded free space $F_e(M)$ (`merge.tex`, line 413): `FreeExtSpace` through
  `topologicalClosure_span_range_diracFreeMap_eq_top`.
* Theorem 4.3 (`\label{lin}`, `merge.tex`, lines 414–433): `linearize` through `linearizeIso`.
* Remark 4.4 (`merge.tex`, lines 434–436): `dualFreeSpaceIso`, `dualFreeSpaceIso_apply`.
* Definition 4.5 (`\label{def e adjoint}`, `merge.tex`, lines 437–440): `extAdjoint` through
  `norm_extDoubleAdjoint_normed`.
* Lemma 4.6 (`\label{lem beta}`, `merge.tex`, lines 443–456): `barycenterMap` through
  `norm_barycenterMap`.
* Proposition 4.7 (`\label{prop rb duals}`, `merge.tex`, lines 457–471):
  `mem_range_clmToExtBounded_iff_ker_barycenterMap`.
* Corollary 4.8 (`merge.tex`, lines 472–474):
  `range_dualFreeSpaceIso_comp_clmToExtBounded`,
  `mem_range_dualFreeSpaceIso_comp_clmToExtBounded_iff`.

## Formalization Notes

* Lemma 4.6 (`\label{lem beta}`, `merge.tex`, lines 443–456), Proposition 4.7
  (`\label{prop rb duals}`, lines 457–471), and Corollary 4.8 (lines 472–474) are stated in the
  preprint for an arbitrary normed linear space $X$, but extending the barycenter contraction
  $\beta_X^e : F_e(X) \to X$ from the dense span $\mathrm{span}\{\delta_x^e : x \in X\}$ to
  $F_e(X)$ with $\beta_X^e \circ \delta_X^e = \mathrm{Id}_X$ requires $X$ to be complete
  (`[CompleteSpace X]`); see `README.md#formalization-notes` and
  `not_exists_barycenter_of_incomplete`.
-/

@[expose] public section

namespace Papers.arxiv_2410_10677

open Filter Metric Set
open scoped NNReal Topology

universe u v w

section DiracEvaluation

private def distFromBasepoint (M : Type u) [MetricSpace M] (o_M : M) :
    ExtBoundedMap M o_M ℝ (0 : ℝ) where
  toFun z := dist z o_M
  isExtBounded := ⟨1, zero_lt_one, fun z ↦ by simp⟩

private lemma distFromBasepoint_apply (M : Type u) [MetricSpace M] (o_M : M) (z : M) :
    distFromBasepoint M o_M z = dist z o_M := rfl

private lemma norm_distFromBasepoint_le (M : Type u) [MetricSpace M] (o_M : M) :
    ‖distFromBasepoint M o_M‖ ≤ 1 :=
  (ExtBoundedMap.norm_le_iff zero_le_one).mpr fun z ↦ by
    rw [distFromBasepoint_apply, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, one_mul]

section

variable {M : Type u} [MetricSpace M] {o_M : M}

/-- Point evaluation functional $\delta_x^e \in (M^e)^*$ sending $f \in E(M, \mathbb{R})$ to
$f(x)$. -/
noncomputable def diracEval (x : M) : StrongDual ℝ (ExtBoundedMap M o_M ℝ (0 : ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (dist x o_M)
    (fun f ↦ by
      rw [mul_comm]
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using f.norm_apply_le x)

@[simp] lemma diracEval_apply (x : M) (f : ExtBoundedMap M o_M ℝ (0 : ℝ)) :
    diracEval (o_M := o_M) x f = f x := rfl

/-- Evaluating at the basepoint `o_M` gives the zero functional on `ExtBoundedMap M o_M ℝ 0`. -/
@[simp] theorem diracEval_basepoint :
    diracEval (M := M) (o_M := o_M) o_M = 0 := by
  ext f; simp

/-- Upper bound `‖diracEval x‖ ≤ dist x o_M`. -/
theorem norm_diracEval_le (x : M) : ‖diracEval (o_M := o_M) x‖ ≤ dist x o_M :=
  LinearMap.mkContinuous_norm_le _ dist_nonneg _

/-- Exact dual norm formula `‖diracEval x‖ = dist x o_M` for every `x : M`. -/
@[simp] theorem norm_diracEval (x : M) : ‖diracEval (o_M := o_M) x‖ = dist x o_M := by
  refine le_antisymm (norm_diracEval_le x) ?_
  have heval := (diracEval (o_M := o_M) x).le_opNorm (distFromBasepoint M o_M)
  rw [diracEval_apply, distFromBasepoint_apply, Real.norm_eq_abs,
    abs_of_nonneg dist_nonneg] at heval
  calc dist x o_M
    _ ≤ ‖diracEval (o_M := o_M) x‖ * ‖distFromBasepoint M o_M‖ := heval
    _ ≤ ‖diracEval (o_M := o_M) x‖ * 1 :=
      mul_le_mul_of_nonneg_left (norm_distFromBasepoint_le M o_M) (norm_nonneg _)
    _ = ‖diracEval (o_M := o_M) x‖ := mul_one _

/-- Lower bound `dist x y ≤ ‖diracEval x - diracEval y‖` for all `x y : M`. -/
theorem norm_diracEval_sub_ge (x y : M) :
    dist x y ≤ ‖diracEval (o_M := o_M) x - diracEval (o_M := o_M) y‖ := by
  let g : ExtBoundedMap M o_M ℝ (0 : ℝ) :=
    { toFun := fun z ↦ dist y z - dist y o_M
      isExtBounded := ⟨1, zero_lt_one, fun z ↦ by
        have htri : |dist y z - dist y o_M| ≤ dist z o_M := by
          simpa only [dist_comm y] using abs_dist_sub_le z o_M y
        simpa only [Real.dist_eq, sub_zero, one_mul] using htri⟩ }
  have hg_apply : ∀ z : M, g z = dist y z - dist y o_M := fun _ ↦ rfl
  have hg_norm : ‖g‖ ≤ 1 :=
    (ExtBoundedMap.norm_le_iff zero_le_one).mpr fun z ↦ by
      rw [hg_apply, Real.norm_eq_abs, one_mul]
      simpa only [dist_comm y] using abs_dist_sub_le z o_M y
  have heval := (diracEval (o_M := o_M) x - diracEval (o_M := o_M) y).le_opNorm g
  have hdiff : (diracEval (o_M := o_M) x - diracEval (o_M := o_M) y) g = dist x y := by
    change g x - g y = dist x y
    rw [hg_apply x, hg_apply y, dist_self, zero_sub, sub_neg_eq_add, sub_add_cancel, dist_comm]
  rw [hdiff, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at heval
  calc dist x y
    _ ≤ ‖diracEval (o_M := o_M) x - diracEval (o_M := o_M) y‖ * ‖g‖ := heval
    _ ≤ ‖diracEval (o_M := o_M) x - diracEval (o_M := o_M) y‖ * 1 :=
      mul_le_mul_of_nonneg_left hg_norm (norm_nonneg _)
    _ = ‖diracEval (o_M := o_M) x - diracEval (o_M := o_M) y‖ := mul_one _

/-- The Dirac evaluation map `diracEval` is injective on `M`. -/
theorem diracEval_injective : Function.Injective (diracEval (M := M) (o_M := o_M)) := by
  intro x y hxy
  have hd : dist x y ≤ 0 := by
    have h := norm_diracEval_sub_ge (o_M := o_M) x y
    rwa [hxy, sub_self, norm_zero] at h
  exact dist_le_zero.mp hd

end

/-- The extensively bounded Dirac map $\delta_M^e : M \to (M^e)^*$ sending
$x \mapsto \delta_x^e$. -/
noncomputable def diracMap (M : Type u) [MetricSpace M] (o_M : M) :
    ExtBoundedMap M o_M (StrongDual ℝ (ExtBoundedMap M o_M ℝ (0 : ℝ))) 0 where
  toFun x := diracEval (o_M := o_M) x
  isExtBounded := ⟨1, zero_lt_one, fun x ↦ by simp [norm_diracEval]⟩

@[simp] lemma diracMap_apply {M : Type u} [MetricSpace M] {o_M : M} (x : M) :
    diracMap M o_M x = diracEval (o_M := o_M) x := rfl

/-- Norm equality `‖δ_x^e‖ = Lip(δ_x^e) = ‖δ_x^e‖_e` for every `x : M`. -/
theorem norm_diracEval_eq_clmToLipZero_eq_clmToExtBounded
    {M : Type u} [MetricSpace M] {o_M : M} (x : M) :
    ‖diracEval (o_M := o_M) x‖ = ‖clmToLipZero (diracEval (o_M := o_M) x)‖ ∧
      ‖clmToLipZero (diracEval (o_M := o_M) x)‖ =
        ‖clmToExtBounded (diracEval (o_M := o_M) x)‖ :=
  ⟨(norm_clmToLipZero _).symm, norm_clmToLipZero_eq_norm_clmToExtBounded _⟩

end DiracEvaluation

section FreeExtSpace

/-- The extensively bounded free space $F_e(M) = \overline{\mathrm{span}}\{\delta_x^e : x \in M\}$
as a closed Banach subspace of $(M^e)^*$. -/
noncomputable abbrev FreeExtSpace (M : Type u) [MetricSpace M] (o_M : M) :
    Submodule ℝ (StrongDual ℝ (ExtBoundedMap M o_M ℝ (0 : ℝ))) :=
  (Submodule.span ℝ (Set.range (diracEval (M := M) (o_M := o_M)))).topologicalClosure

/-- The canonical norm-preserving Dirac map $\delta_M^e : M \to F_e(M)$. -/
noncomputable def diracFreeMap (M : Type u) [MetricSpace M] (o_M : M) :
    ExtBoundedMap M o_M (FreeExtSpace M o_M) 0 where
  toFun x :=
    ⟨diracEval (o_M := o_M) x,
      Submodule.le_topologicalClosure _ (Submodule.mem_span_of_mem (Set.mem_range_self x))⟩
  isExtBounded := ⟨1, zero_lt_one, fun x ↦ by
    rw [dist_zero_right, one_mul]
    exact (norm_diracEval (o_M := o_M) x).le⟩

/-- Linear combination map `(M →₀ ℝ) →ₗ[ℝ] FreeExtSpace M o_M` sending `c ↦ ∑ x, c x • δ_x^e`. -/
noncomputable def diracLinearCombination (M : Type u) [MetricSpace M] (o_M : M) :
    (M →₀ ℝ) →ₗ[ℝ] FreeExtSpace M o_M :=
  Finsupp.linearCombination ℝ (fun x ↦ diracFreeMap M o_M x)

lemma diracLinearCombination_apply (M : Type u) [MetricSpace M] (o_M : M) (c : M →₀ ℝ) :
    diracLinearCombination M o_M c =
      Finsupp.linearCombination ℝ (fun x ↦ diracFreeMap M o_M x) c := rfl

section

variable {M : Type u} [MetricSpace M] {o_M : M}

@[simp] lemma coe_diracFreeMap_apply (x : M) :
    (diracFreeMap M o_M x : StrongDual ℝ (ExtBoundedMap M o_M ℝ (0 : ℝ))) =
      diracEval (o_M := o_M) x := rfl

@[simp] theorem norm_diracFreeMap_apply (x : M) :
    ‖diracFreeMap M o_M x‖ = dist x o_M :=
  norm_diracEval (o_M := o_M) x

theorem norm_diracFreeMap_sub_ge (x y : M) :
    dist x y ≤ ‖diracFreeMap M o_M x - diracFreeMap M o_M y‖ :=
  norm_diracEval_sub_ge (o_M := o_M) x y

theorem diracFreeMap_injective : Function.Injective (diracFreeMap M o_M) :=
  fun _ _ hxy ↦ diracEval_injective (congrArg Subtype.val hxy)

theorem denseRange_diracLinearCombination :
    DenseRange (diracLinearCombination M o_M) := by
  intro μ
  have hval : (μ : StrongDual ℝ (ExtBoundedMap M o_M ℝ (0 : ℝ))) ∈
      closure ((Submodule.span ℝ (Set.range (diracEval (M := M) (o_M := o_M))) :
        Submodule ℝ (StrongDual ℝ (ExtBoundedMap M o_M ℝ (0 : ℝ)))) : Set _) := μ.2
  have himg : Subtype.val '' Set.range (diracLinearCombination M o_M) =
      ((Submodule.span ℝ (Set.range (diracEval (M := M) (o_M := o_M))) :
        Submodule ℝ (StrongDual ℝ (ExtBoundedMap M o_M ℝ (0 : ℝ)))) : Set _) := by
    have hmap : (LinearMap.range (diracLinearCombination M o_M)).map (FreeExtSpace M o_M).subtype =
        Submodule.span ℝ (Set.range (diracEval (M := M) (o_M := o_M))) := by
      rw [diracLinearCombination, Finsupp.range_linearCombination, Submodule.map_span,
        ← Set.range_comp]
      rfl
    exact congrArg SetLike.coe hmap
  rw [Metric.mem_closure_iff] at hval ⊢
  intro ε hε
  obtain ⟨ψ, hψ, hdist⟩ := hval ε hε
  rw [← himg] at hψ
  rcases hψ with ⟨ν, hν, rfl⟩
  exact ⟨ν, hν, hdist⟩

/-- The span of `Set.range (diracFreeMap M o_M)` is dense in `FreeExtSpace M o_M`. -/
theorem topologicalClosure_span_range_diracFreeMap_eq_top :
    (Submodule.span ℝ (Set.range (diracFreeMap M o_M))).topologicalClosure = ⊤ := by
  ext μ
  simp only [Submodule.mem_top, iff_true]
  have hd : μ ∈ closure (Set.range (diracLinearCombination M o_M)) :=
    denseRange_diracLinearCombination μ
  rwa [diracLinearCombination, ← LinearMap.coe_range, Finsupp.range_linearCombination] at hd

end

end FreeExtSpace

section UniversalLinearization

section

variable {M : Type u} [MetricSpace M] {o_M : M}
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
private lemma norm_linearCombination_le
    (T : ExtBoundedMap M o_M Y (0 : Y)) (c : M →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ (fun x ↦ T x) c‖ ≤
      ‖T‖ * ‖diracLinearCombination M o_M c‖ := by
  obtain ⟨yStar, hyStar_norm, hyStar_eq⟩ :=
    exists_dual_vector'' ℝ (Finsupp.linearCombination ℝ (fun x ↦ T x) c)
  by_cases hT : ‖T‖ = 0
  · have hT0 : T = 0 := norm_eq_zero.mp hT
    rw [hT0]
    simp only [ExtBoundedMap.zero_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      smul_zero, Finset.sum_const_zero, norm_zero, zero_mul, le_rfl]
  · have hT_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT)
    have hbound : ∀ x : M, |‖T‖⁻¹ * yStar (T x)| ≤ 1 * dist x o_M := by
      intro x
      have hy_le : |yStar (T x)| ≤ ‖yStar‖ * ‖T x‖ := by
        simpa only [Real.norm_eq_abs] using yStar.le_opNorm (T x)
      calc |‖T‖⁻¹ * yStar (T x)|
        _ = ‖T‖⁻¹ * |yStar (T x)| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos.le)]
        _ ≤ ‖T‖⁻¹ * (‖yStar‖ * ‖T x‖) :=
          mul_le_mul_of_nonneg_left hy_le (inv_nonneg.mpr hT_pos.le)
        _ ≤ ‖T‖⁻¹ * (1 * (‖T‖ * dist x o_M)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hyStar_norm (T.norm_apply_le x) (norm_nonneg _) zero_le_one)
            (inv_nonneg.mpr hT_pos.le)
        _ = 1 * dist x o_M := by
          rw [one_mul, ← mul_assoc, inv_mul_cancel₀ hT, one_mul]
    let g : ExtBoundedMap M o_M ℝ (0 : ℝ) :=
      { toFun := fun x ↦ ‖T‖⁻¹ * yStar (T x)
        isExtBounded := ⟨1, zero_lt_one, fun x ↦ by
          simpa only [Real.dist_eq, sub_zero] using hbound x⟩ }
    have hg_apply : ∀ x : M, g x = ‖T‖⁻¹ * yStar (T x) := fun _ ↦ rfl
    have hg_norm : ‖g‖ ≤ 1 :=
      (ExtBoundedMap.norm_le_iff zero_le_one).mpr fun x ↦ by
        rw [hg_apply, Real.norm_eq_abs]
        exact hbound x
    have hpair : (diracLinearCombination M o_M c :
        StrongDual ℝ (ExtBoundedMap M o_M ℝ (0 : ℝ))) g =
        ‖T‖⁻¹ * ‖Finsupp.linearCombination ℝ (fun x ↦ T x) c‖ := by
      have hyStar_real : yStar (Finsupp.linearCombination ℝ (fun x ↦ T x) c) =
          ‖Finsupp.linearCombination ℝ (fun x ↦ T x) c‖ := hyStar_eq
      rw [← hyStar_real]
      simp only [diracLinearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
        Submodule.coe_sum, Submodule.coe_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, coe_diracFreeMap_apply, diracEval_apply,
        map_sum, map_smul, smul_eq_mul, hg_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    have heval := (diracLinearCombination M o_M c :
      StrongDual ℝ (ExtBoundedMap M o_M ℝ (0 : ℝ))).le_opNorm g
    rw [hpair, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos.le),
      abs_of_nonneg (norm_nonneg _)] at heval
    calc ‖Finsupp.linearCombination ℝ (fun x ↦ T x) c‖
      _ = ‖T‖ * (‖T‖⁻¹ * ‖Finsupp.linearCombination ℝ (fun x ↦ T x) c‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hT, one_mul]
      _ ≤ ‖T‖ * (‖diracLinearCombination M o_M c‖ * ‖g‖) :=
        mul_le_mul_of_nonneg_left heval hT_pos.le
      _ ≤ ‖T‖ * (‖diracLinearCombination M o_M c‖ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_norm (norm_nonneg _)) hT_pos.le
      _ = ‖T‖ * ‖diracLinearCombination M o_M c‖ := by rw [mul_one]

/-- Underlying continuous linear extension $\hat{T} : F_e(M) \to Y$ of
`T : ExtBoundedMap M o_M Y 0`. -/
noncomputable def linearizeCLM (T : ExtBoundedMap M o_M Y (0 : Y)) :
    FreeExtSpace M o_M →L[ℝ] Y :=
  (Finsupp.linearCombination ℝ (fun x ↦ T x)).extendOfNorm (diracLinearCombination M o_M)

/-- Evaluation of `linearizeCLM T` on $\delta_x^e$ recovers $T(x)$. -/
@[simp] theorem linearizeCLM_diracFreeMap (T : ExtBoundedMap M o_M Y (0 : Y)) (x : M) :
    linearizeCLM T (diracFreeMap M o_M x) = T x := by
  have hsingle : diracLinearCombination M o_M (Finsupp.single x 1) = diracFreeMap M o_M x := by
    simp [diracLinearCombination_apply]
  rw [← hsingle, linearizeCLM,
    LinearMap.extendOfNorm_eq denseRange_diracLinearCombination
      ⟨‖T‖, norm_linearCombination_le T⟩]
  simp

/-- Uniqueness of `linearizeCLM T` among continuous linear maps `FreeExtSpace M o_M →L[ℝ] Y`. -/
theorem linearizeCLM_unique {T : ExtBoundedMap M o_M Y (0 : Y)}
    {S : FreeExtSpace M o_M →L[ℝ] Y} (hS : ∀ x : M, S (diracFreeMap M o_M x) = T x) :
    S = linearizeCLM T := by
  refine (LinearMap.extendOfNorm_unique denseRange_diracLinearCombination ‖T‖
    (norm_linearCombination_le T) S ?_).symm
  ext x
  simp [diracLinearCombination_apply, hS x]

/-- Exact operator norm identity `‖linearizeCLM T‖ = ‖T‖_e`. -/
theorem norm_linearizeCLM (T : ExtBoundedMap M o_M Y (0 : Y)) :
    ‖linearizeCLM T‖ = ‖T‖ := by
  refine le_antisymm
    (LinearMap.opNorm_extendOfNorm_le denseRange_diracLinearCombination (norm_nonneg T)
      (norm_linearCombination_le T)) ?_
  refine (ExtBoundedMap.norm_le_iff (norm_nonneg (linearizeCLM T))).mpr fun x ↦ ?_
  calc ‖T x‖
    _ = ‖linearizeCLM T (diracFreeMap M o_M x)‖ := by rw [linearizeCLM_diracFreeMap]
    _ ≤ ‖linearizeCLM T‖ * ‖diracFreeMap M o_M x‖ := (linearizeCLM T).le_opNorm _
    _ = ‖linearizeCLM T‖ * dist x o_M := by rw [norm_diracFreeMap_apply]

/-- The universal linearization linear isometry
$\Phi_M^Y : E(M, Y) \to_{\mathrm{li}} L(F_e(M), Y)$ sending $T \mapsto \hat{T}$ with
$\hat{T} \circ \delta_M^e = T$ and $\|\hat{T}\| = \|T\|_e$. -/
noncomputable def linearize :
    ExtBoundedMap M o_M Y (0 : Y) →ₗᵢ[ℝ] (FreeExtSpace M o_M →L[ℝ] Y) where
  toFun := linearizeCLM
  map_add' T₁ T₂ := (linearizeCLM_unique fun x ↦ by simp).symm
  map_smul' r T := (linearizeCLM_unique fun x ↦ by simp).symm
  norm_map' := norm_linearizeCLM

@[simp] theorem linearize_diracFreeMap (T : ExtBoundedMap M o_M Y (0 : Y)) (x : M) :
    linearize T (diracFreeMap M o_M x) = T x :=
  linearizeCLM_diracFreeMap T x

theorem norm_linearize (T : ExtBoundedMap M o_M Y (0 : Y)) :
    ‖linearize T‖ = ‖T‖ :=
  norm_linearizeCLM T

/-- Uniqueness of the universal linearization $\hat{T} : F_e(M) \to Y$. -/
theorem linearize_unique {T : ExtBoundedMap M o_M Y (0 : Y)}
    {S : FreeExtSpace M o_M →L[ℝ] Y} (hS : ∀ x : M, S (diracFreeMap M o_M x) = T x) :
    S = linearize T :=
  linearizeCLM_unique hS

/-- Surjectivity of $\Phi_M^Y : E(M, Y) \to L(F_e(M), Y)$: every continuous linear map
$\xi : F_e(M) \to Y$ equals $\Phi_M^Y(\xi \circ \delta_M^e)$. -/
theorem linearize_surjective :
    Function.Surjective (linearize (M := M) (o_M := o_M) (Y := Y)) := by
  intro S
  refine ⟨(clmToExtBounded S).comp (diracFreeMap M o_M), ?_⟩
  exact (linearize_unique fun _ ↦ rfl).symm

/-- Universal linearization isometric isomorphism
$\Phi_M^Y : E(M, Y) \simeq_{\mathrm{li}} L(F_e(M), Y)$. -/
noncomputable def linearizeIso :
    ExtBoundedMap M o_M Y (0 : Y) ≃ₗᵢ[ℝ] (FreeExtSpace M o_M →L[ℝ] Y) :=
  LinearIsometryEquiv.ofSurjective linearize linearize_surjective

@[simp] lemma toLinearIsometry_linearizeIso :
    (linearizeIso (M := M) (o_M := o_M) (Y := Y)).toLinearIsometry = linearize := rfl

@[simp] theorem linearizeIso_diracFreeMap (T : ExtBoundedMap M o_M Y (0 : Y)) (x : M) :
    linearizeIso T (diracFreeMap M o_M x) = T x :=
  linearize_diracFreeMap T x

end

/-- Isometric identification $M^e \simeq_{\mathrm{li}} F_e(M)^*$ obtained by specializing
`linearizeIso` to $Y = \mathbb{R}$. -/
noncomputable def dualFreeSpaceIso (M : Type u) [MetricSpace M] (o_M : M) :
    ExtBoundedMap M o_M ℝ (0 : ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ (FreeExtSpace M o_M) :=
  linearizeIso

/-- Evaluation of `dualFreeSpaceIso M o_M T` at any $\mu \in F_e(M)$ agrees with the ambient dual
pairing $\mu(T)$. -/
@[simp] theorem dualFreeSpaceIso_apply {M : Type u} [MetricSpace M] {o_M : M}
    (T : ExtBoundedMap M o_M ℝ (0 : ℝ)) (μ : FreeExtSpace M o_M) :
    dualFreeSpaceIso M o_M T μ =
      (μ : StrongDual ℝ (ExtBoundedMap M o_M ℝ (0 : ℝ))) T := by
  let L₂ : StrongDual ℝ (FreeExtSpace M o_M) :=
    (ContinuousLinearMap.apply ℝ ℝ T).comp (FreeExtSpace M o_M).subtypeL
  have heq : linearize (M := M) (o_M := o_M) (Y := ℝ) T = L₂ :=
    (linearize_unique (M := M) (o_M := o_M) (Y := ℝ) fun _ ↦ by simp [L₂]).symm
  exact DFunLike.congr_fun heq μ

end UniversalLinearization

section ExtAdjoint

variable {M : Type u} [MetricSpace M] {o_M : M}
  {N : Type v} [MetricSpace N] {o_N : N}

/-- The extensively bounded adjoint $T^e : N^e \to M^e$ sending $f \mapsto f \circ T$. -/
noncomputable def extAdjoint (T : ExtBoundedMap M o_M N o_N) :
    ExtBoundedMap N o_N ℝ (0 : ℝ) →L[ℝ] ExtBoundedMap M o_M ℝ (0 : ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp T
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    (dist T (ExtBoundedMap.constBasepoint M o_M N o_N))
    (fun f ↦ by
      refine (ExtBoundedMap.norm_le_iff
        (mul_nonneg dist_nonneg (norm_nonneg f))).mpr fun x ↦ ?_
      have hT := ExtBoundedMap.dist_apply_le T (ExtBoundedMap.constBasepoint M o_M N o_N) x
      rw [ExtBoundedMap.constBasepoint_apply] at hT
      calc ‖(f.comp T) x‖
        _ ≤ ‖f‖ * dist (T x) o_N := f.norm_apply_le (T x)
        _ ≤ ‖f‖ * (dist T (ExtBoundedMap.constBasepoint M o_M N o_N) * dist x o_M) :=
          mul_le_mul_of_nonneg_left hT (norm_nonneg f)
        _ = dist T (ExtBoundedMap.constBasepoint M o_M N o_N) * ‖f‖ * dist x o_M := by ring)

@[simp] lemma extAdjoint_apply (T : ExtBoundedMap M o_M N o_N)
    (f : ExtBoundedMap N o_N ℝ (0 : ℝ)) :
    extAdjoint T f = f.comp T := rfl

/-- Exact operator norm identity `‖T^e‖ = d_e(T, constBasepoint)`. -/
@[simp] theorem norm_extAdjoint (T : ExtBoundedMap M o_M N o_N) :
    ‖extAdjoint T‖ = dist T (ExtBoundedMap.constBasepoint M o_M N o_N) := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ dist_nonneg _) ?_
  refine (ExtBoundedMap.dist_le_iff (norm_nonneg (extAdjoint T))).mpr fun x ↦ ?_
  rw [ExtBoundedMap.constBasepoint_apply]
  let hf := distFromBasepoint N o_N
  have h1 : dist (T x) o_N = ‖(extAdjoint T hf) x‖ := by
    rw [extAdjoint_apply, ExtBoundedMap.comp_apply, distFromBasepoint_apply,
      Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  rw [h1]
  calc ‖(extAdjoint T hf) x‖
    _ ≤ ‖extAdjoint T hf‖ * dist x o_M := (extAdjoint T hf).norm_apply_le x
    _ ≤ (‖extAdjoint T‖ * ‖hf‖) * dist x o_M :=
      mul_le_mul_of_nonneg_right ((extAdjoint T).le_opNorm hf) dist_nonneg
    _ ≤ (‖extAdjoint T‖ * 1) * dist x o_M :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_distFromBasepoint_le N o_N) (norm_nonneg _))
        dist_nonneg
    _ = ‖extAdjoint T‖ * dist x o_M := by rw [mul_one]

/-- When the codomain is a normed group `(Y, 0)`, `‖T^e‖ = ‖T‖_e`. -/
theorem norm_extAdjoint_normed {Y : Type v} [NormedAddCommGroup Y]
    (T : ExtBoundedMap M o_M Y (0 : Y)) :
    ‖extAdjoint T‖ = ‖T‖ := by
  rw [norm_extAdjoint, ExtBoundedMap.norm_def]
  rfl

/-- The extensively bounded double adjoint $T^{ee} : M^{ee} \to N^{ee}$ defined by
$T^{ee}(\phi) = \phi \circ T^e$. -/
noncomputable def extDoubleAdjoint (T : ExtBoundedMap M o_M N o_N) :
    ExtBoundedMap (ExtBoundedMap M o_M ℝ (0 : ℝ)) 0 ℝ (0 : ℝ) →L[ℝ]
      ExtBoundedMap (ExtBoundedMap N o_N ℝ (0 : ℝ)) 0 ℝ (0 : ℝ) :=
  extAdjoint (clmToExtBounded (extAdjoint T))

@[simp] lemma extDoubleAdjoint_apply (T : ExtBoundedMap M o_M N o_N)
    (φ : ExtBoundedMap (ExtBoundedMap M o_M ℝ (0 : ℝ)) 0 ℝ (0 : ℝ)) :
    extDoubleAdjoint T φ = φ.comp (clmToExtBounded (extAdjoint T)) := rfl

/-- $T^{ee}(\delta_x^e) = \delta_{T(x)}^e$ for every `x : M`. -/
theorem extDoubleAdjoint_dirac (T : ExtBoundedMap M o_M N o_N) (x : M) :
    extDoubleAdjoint T (clmToExtBounded (diracEval (o_M := o_M) x)) =
      clmToExtBounded (diracEval (o_M := o_N) (T x)) := by
  ext g; rfl

/-- Exact operator norm identity `‖T^{ee}‖ = d_e(T, constBasepoint)`. -/
@[simp] theorem norm_extDoubleAdjoint (T : ExtBoundedMap M o_M N o_N) :
    ‖extDoubleAdjoint T‖ = dist T (ExtBoundedMap.constBasepoint M o_M N o_N) := by
  rw [extDoubleAdjoint, norm_extAdjoint_normed, norm_clmToExtBounded, norm_extAdjoint]

/-- When the codomain is a normed group `(Y, 0)`, `‖T^{ee}‖ = ‖T‖_e`. -/
theorem norm_extDoubleAdjoint_normed {Y : Type v} [NormedAddCommGroup Y]
    (T : ExtBoundedMap M o_M Y (0 : Y)) :
    ‖extDoubleAdjoint T‖ = ‖T‖ := by
  rw [norm_extDoubleAdjoint, ExtBoundedMap.norm_def]
  rfl

end ExtAdjoint

section DualPosition

/-- The barycenter linear contraction $\beta_X^e : F_e(X) \to X$ extending $\delta_x^e \mapsto x$
for a real Banach space $X$. -/
noncomputable def barycenterMap (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] : FreeExtSpace X (0 : X) →L[ℝ] X :=
  linearize (ExtBoundedMap.id X (0 : X))

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

@[simp] theorem barycenterMap_dirac (x : X) :
    barycenterMap X (diracFreeMap X (0 : X) x) = x :=
  linearize_diracFreeMap (ExtBoundedMap.id X (0 : X)) x

/-- $\beta_X^e : F_e(X) \to X$ is a contraction (`‖β_X^e‖ ≤ 1`). -/
theorem norm_barycenterMap_le : ‖barycenterMap X‖ ≤ 1 := by
  rw [barycenterMap, norm_linearize]
  exact ExtBoundedMap.norm_id_le

/-- On any nontrivial real Banach space `X`, `‖β_X^e‖ = 1`. -/
@[simp] theorem norm_barycenterMap [Nontrivial X] : ‖barycenterMap X‖ = 1 := by
  rw [barycenterMap, norm_linearize]
  exact ExtBoundedMap.norm_id

/-- Characterization of $X^*$ inside $X^e$: an extensively bounded functional
$T \in E(X, \mathbb{R})$ belongs to $X^*$ if and only if $\mu(T) = 0$ for every
$\mu \in \ker(\beta_X^e)$. -/
theorem mem_range_clmToExtBounded_iff_ker_barycenterMap
    (T : ExtBoundedMap X (0 : X) ℝ (0 : ℝ)) :
    T ∈ Set.range (clmToExtBounded (X := X) (Y := ℝ)) ↔
      ∀ μ ∈ LinearMap.ker (barycenterMap X).toLinearMap,
        (μ : StrongDual ℝ (ExtBoundedMap X (0 : X) ℝ (0 : ℝ))) T = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩ μ hμ
    have heq : linearize (M := X) (o_M := (0 : X)) (Y := ℝ) (clmToExtBounded φ) =
        φ.comp (barycenterMap X) :=
      (linearize_unique (M := X) (o_M := (0 : X)) (Y := ℝ) fun _ ↦ by simp).symm
    have hval := DFunLike.congr_fun heq μ
    change dualFreeSpaceIso X (0 : X) (clmToExtBounded φ) μ =
      φ (barycenterMap X μ) at hval
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hμ
    rw [dualFreeSpaceIso_apply, hμ, map_zero] at hval
    exact hval
  · intro hker
    have hsmul : ∀ (r : ℝ) (x : X), T (r • x) = r * T x := by
      intro r x
      have hμ : r • diracFreeMap X (0 : X) x - diracFreeMap X (0 : X) (r • x) ∈
          LinearMap.ker (barycenterMap X).toLinearMap := by
        simp [LinearMap.mem_ker]
      have h0 := hker _ hμ
      rw [AddSubgroupClass.coe_sub, Submodule.coe_smul, sub_apply, smul_apply,
        coe_diracFreeMap_apply, coe_diracFreeMap_apply, diracEval_apply, diracEval_apply,
        smul_eq_mul] at h0
      linarith
    have hadd : ∀ x₁ x₂ : X, T (x₁ + x₂) = T x₁ + T x₂ := by
      intro x₁ x₂
      have hμ : diracFreeMap X (0 : X) x₁ + diracFreeMap X (0 : X) x₂ -
          diracFreeMap X (0 : X) (x₁ + x₂) ∈
          LinearMap.ker (barycenterMap X).toLinearMap := by
        simp [LinearMap.mem_ker]
      have h0 := hker _ hμ
      rw [AddSubgroupClass.coe_sub, Submodule.coe_add, sub_apply, add_apply,
        coe_diracFreeMap_apply, coe_diracFreeMap_apply, coe_diracFreeMap_apply,
        diracEval_apply, diracEval_apply, diracEval_apply] at h0
      linarith
    let φ : StrongDual ℝ X :=
      LinearMap.mkContinuous
        { toFun := T
          map_add' := hadd
          map_smul' := fun r x ↦ by simpa only [RingHom.id_apply, smul_eq_mul] using hsmul r x }
        ‖T‖
        (fun x ↦ by
          simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, mul_comm] using
            T.norm_apply_le_mul_norm x)
    exact ⟨φ, by ext x; rfl⟩

/-- Under `dualFreeSpaceIso X 0`, the image of `StrongDual ℝ X` inside
`StrongDual ℝ (FreeExtSpace X 0)` is precisely the annihilator of
`LinearMap.ker (barycenterMap X).toLinearMap`. -/
theorem mem_range_dualFreeSpaceIso_comp_clmToExtBounded_iff
    (ψ : StrongDual ℝ (FreeExtSpace X (0 : X))) :
    ψ ∈ Set.range (fun φ : StrongDual ℝ X ↦ dualFreeSpaceIso X (0 : X) (clmToExtBounded φ)) ↔
      ∀ μ ∈ LinearMap.ker (barycenterMap X).toLinearMap, ψ μ = 0 := by
  have hsymm : ψ ∈ Set.range
      (fun φ : StrongDual ℝ X ↦ dualFreeSpaceIso X (0 : X) (clmToExtBounded φ)) ↔
      (dualFreeSpaceIso X (0 : X)).symm ψ ∈ Set.range (clmToExtBounded (X := X) (Y := ℝ)) := by
    constructor
    · rintro ⟨φ, hφ⟩; refine ⟨φ, ?_⟩; dsimp only at hφ
      rw [← hφ, LinearIsometryEquiv.symm_apply_apply]
    · rintro ⟨φ, hφ⟩; refine ⟨φ, ?_⟩; dsimp only
      rw [hφ, LinearIsometryEquiv.apply_symm_apply]
  rw [hsymm, mem_range_clmToExtBounded_iff_ker_barycenterMap]
  refine forall₂_congr fun μ _ ↦ ?_
  rw [← dualFreeSpaceIso_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Set-equality form of Corollary 4.8: the image of $X^*$ inside $F_e(X)^*$ equals the
annihilator of $\ker(\beta_X^e)$. -/
theorem range_dualFreeSpaceIso_comp_clmToExtBounded :
    Set.range (fun φ : StrongDual ℝ X ↦ dualFreeSpaceIso X (0 : X) (clmToExtBounded φ)) =
      { ψ : StrongDual ℝ (FreeExtSpace X (0 : X)) |
          ∀ μ ∈ LinearMap.ker (barycenterMap X).toLinearMap, ψ μ = 0 } := by
  ext ψ
  exact mem_range_dualFreeSpaceIso_comp_clmToExtBounded_iff ψ

end
end DualPosition
end Papers.arxiv_2410_10677
