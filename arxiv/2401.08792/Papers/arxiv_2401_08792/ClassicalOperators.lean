module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "d-Operators in Banach Lattices", arXiv:2401.08792,
   https://arxiv.org/abs/2401.08792. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08792.Defs

/-!
# Section 1 Classical Operator Classes: Limited, Almost Limited, Andrews, and Almost Andrews

Formalization of Definition 2, operator inclusions, and
Remark 1(a)-(b) from Emelyanov, Erkurşun-Özcan, and Gorokhova,
*d-Operators in Banach Lattices* (`arXiv:2401.08792`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_08792.IsLimitedOperator`,
  `Papers.arxiv_2401_08792.IsAlmostLimitedOperator`,
  `Papers.arxiv_2401_08792.IsAndrewsOperator`,
  `Papers.arxiv_2401_08792.IsAlmostAndrewsOperator`
- `Papers.arxiv_2401_08792.isLimitedOperator_iff_tendsto_norm_precomp`,
  `Papers.arxiv_2401_08792.isAlmostLimitedOperator_iff_tendsto_norm_precomp`,
  `Papers.arxiv_2401_08792.isAndrewsOperator_iff_tendsto_norm_precomp`,
  `Papers.arxiv_2401_08792.isAlmostAndrewsOperator_iff_tendsto_norm_precomp`
- `Papers.arxiv_2401_08792.isAndrewsOperator_iff_precomp_isDunfordPettis`
- `isCompactOperator_iff_isLimitedOperator_of_surjective_inclusionInDoubleDual`

## Source correspondence (`main.tex`, Section 1)

- `\label{limited and Andr operators}`: `IsLimitedOperator`, `IsAlmostLimitedOperator`,
  `IsAndrewsOperator`, `IsAlmostAndrewsOperator`, dual norm-null characterizations
- `\label{Andrews operators}`: `isAndrewsOperator_iff_precomp_isDunfordPettis`,
  reflexive-codomain equivalences

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2401_08792

section OperatorDefs

variable {X Y F : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- A bounded operator `T : X →L[ℝ] Y` is *limited* if `T '' Metric.closedBall 0 1` is a limited
subset of `Y`. -/
def IsLimitedOperator (T : X →L[ℝ] Y) : Prop := IsLimitedSet (T '' Metric.closedBall 0 1)

lemma isLimitedOperator_def (T : X →L[ℝ] Y) :
    IsLimitedOperator T ↔ IsLimitedSet (T '' Metric.closedBall 0 1) := Iff.rfl

@[simp, grind =]
lemma isLimitedOperator_iff {T : X →L[ℝ] Y} :
    IsLimitedOperator T ↔ IsLimitedSet (T '' Metric.closedBall 0 1) := Iff.rfl

/-- A bounded operator `T : X →L[ℝ] F` into a normed Riesz space is *almost limited* if
`T '' Metric.closedBall 0 1` is an almost limited subset of `F`. -/
def IsAlmostLimitedOperator (T : X →L[ℝ] F) : Prop :=
  IsAlmostLimitedSet (T '' Metric.closedBall 0 1)

lemma isAlmostLimitedOperator_def (T : X →L[ℝ] F) :
    IsAlmostLimitedOperator T ↔ IsAlmostLimitedSet (T '' Metric.closedBall 0 1) := Iff.rfl

@[simp, grind =]
lemma isAlmostLimitedOperator_iff {T : X →L[ℝ] F} :
    IsAlmostLimitedOperator T ↔ IsAlmostLimitedSet (T '' Metric.closedBall 0 1) := Iff.rfl

/-- A bounded operator `T : X →L[ℝ] Y` is an *Andrews operator* if `T '' Metric.closedBall 0 1` is
a Dunford–Pettis subset of `Y`. -/
def IsAndrewsOperator (T : X →L[ℝ] Y) : Prop := IsDunfordPettisSet (T '' Metric.closedBall 0 1)

lemma isAndrewsOperator_def (T : X →L[ℝ] Y) :
    IsAndrewsOperator T ↔ IsDunfordPettisSet (T '' Metric.closedBall 0 1) := Iff.rfl

@[simp, grind =]
lemma isAndrewsOperator_iff {T : X →L[ℝ] Y} :
    IsAndrewsOperator T ↔ IsDunfordPettisSet (T '' Metric.closedBall 0 1) := Iff.rfl

/-- A bounded operator `T : X →L[ℝ] F` into a normed Riesz space is an *almost Andrews operator*
if `T '' Metric.closedBall 0 1` is an almost Dunford–Pettis subset of `F`. -/
def IsAlmostAndrewsOperator (T : X →L[ℝ] F) : Prop :=
  IsAlmostDunfordPettisSet (T '' Metric.closedBall 0 1)

lemma isAlmostAndrewsOperator_def (T : X →L[ℝ] F) :
    IsAlmostAndrewsOperator T ↔ IsAlmostDunfordPettisSet (T '' Metric.closedBall 0 1) := Iff.rfl

@[simp, grind =]
lemma isAlmostAndrewsOperator_iff {T : X →L[ℝ] F} :
    IsAlmostAndrewsOperator T ↔ IsAlmostDunfordPettisSet (T '' Metric.closedBall 0 1) := Iff.rfl

end OperatorDefs

section DualNormNull

private lemma isBounded_image_closedBall {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    Bornology.IsBounded (T '' Metric.closedBall 0 1) :=
  T.lipschitzWith.isBounded_image Metric.isBounded_closedBall

private lemma tendstoUniformlyZeroOn_image_closedBall_iff_tendsto_norm_precomp
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (g : ℕ → StrongDual ℝ Y) :
    TendstoUniformlyZeroOn (fun n y ↦ g n y) (T '' Metric.closedBall 0 1) ↔
      Filter.Tendsto (fun n ↦ ‖ContinuousLinearMap.precomp ℝ T (g n)‖)
        Filter.atTop (nhds 0) := by
  rw [tendstoUniformlyZeroOn_iff]
  constructor
  · intro hg; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := hg (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnorm : ‖ContinuousLinearMap.precomp ℝ T (g n)‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_
      by_cases hx0 : ‖x‖ = 0
      · exact ((ContinuousLinearMap.precomp ℝ T (g n)).le_opNorm x).trans_eq
          (by rw [hx0, mul_zero, mul_zero])
      · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx0
        let u : X := ‖x‖⁻¹ • x
        have hu : u ∈ Metric.closedBall 0 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hx0]
        have hgu : ‖g n (T u)‖ < ε / 2 := hN n hn _ (mem_image_of_mem T hu)
        calc ‖ContinuousLinearMap.precomp ℝ T (g n) x‖
            = ‖g n (T (‖x‖ • u))‖ := by simp [u, smul_smul, mul_inv_cancel₀ hx0]
          _ = ‖x‖ * ‖g n (T u)‖ := by
            rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hxpos]
          _ ≤ ε / 2 * ‖x‖ := (mul_le_mul_of_nonneg_left hgu.le hxpos.le).trans_eq (mul_comm _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact hnorm.trans_lt (half_lt_self hε)
  · intro h ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
    refine ⟨N, ?_⟩
    rintro n hn _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hnorm := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hnorm
    exact (((ContinuousLinearMap.precomp ℝ T (g n)).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_one _))).trans_lt hnorm

variable {X Y F : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- Dual norm-null characterization of limited operators. -/
theorem isLimitedOperator_iff_tendsto_norm_precomp (T : X →L[ℝ] Y) :
    IsLimitedOperator T ↔
      ∀ f : ℕ → StrongDual ℝ Y,
        Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun n ↦ ‖ContinuousLinearMap.precomp ℝ T (f n)‖)
            Filter.atTop (nhds 0) := by
  simp only [isLimitedOperator_iff, isLimitedSet_iff, isBounded_image_closedBall T, true_and,
    tendstoUniformlyZeroOn_image_closedBall_iff_tendsto_norm_precomp]

/-- Dual norm-null characterization of almost limited operators. -/
theorem isAlmostLimitedOperator_iff_tendsto_norm_precomp (T : X →L[ℝ] F) :
    IsAlmostLimitedOperator T ↔
      ∀ f : ℕ → OrderedDual F, IsDisjointSeq f →
        Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n)))
          Filter.atTop (nhds 0) →
        Filter.Tendsto
          (fun n ↦ ‖ContinuousLinearMap.precomp ℝ T (OrderedDual.ofOrderedDual (f n))‖)
          Filter.atTop (nhds 0) := by
  simp only [isAlmostLimitedOperator_iff, isAlmostLimitedSet_iff, isBounded_image_closedBall T,
    true_and, tendstoUniformlyZeroOn_image_closedBall_iff_tendsto_norm_precomp]

/-- Dual norm-null characterization of Andrews operators. -/
theorem isAndrewsOperator_iff_tendsto_norm_precomp (T : X →L[ℝ] Y) :
    IsAndrewsOperator T ↔
      ∀ f : ℕ → StrongDual ℝ Y,
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (f n)) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun n ↦ ‖ContinuousLinearMap.precomp ℝ T (f n)‖)
            Filter.atTop (nhds 0) := by
  simp only [isAndrewsOperator_iff, isDunfordPettisSet_iff, isBounded_image_closedBall T, true_and,
    tendstoUniformlyZeroOn_image_closedBall_iff_tendsto_norm_precomp]

/-- Dual norm-null characterization of almost Andrews operators. -/
theorem isAlmostAndrewsOperator_iff_tendsto_norm_precomp (T : X →L[ℝ] F) :
    IsAlmostAndrewsOperator T ↔
      ∀ f : ℕ → OrderedDual F, IsDisjointSeq f →
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual (f n)))
          Filter.atTop (nhds 0) →
        Filter.Tendsto
          (fun n ↦ ‖ContinuousLinearMap.precomp ℝ T (OrderedDual.ofOrderedDual (f n))‖)
          Filter.atTop (nhds 0) := by
  simp only [isAlmostAndrewsOperator_iff, isAlmostDunfordPettisSet_iff,
    isBounded_image_closedBall T, true_and,
    tendstoUniformlyZeroOn_image_closedBall_iff_tendsto_norm_precomp]

end DualNormNull

section OperatorRelations

variable {X Y F : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- Every compact operator into a Banach space is limited. -/
theorem isLimitedOperator_of_isCompactOperator [CompleteSpace Y] {T : X →L[ℝ] Y}
    (hT : IsCompactOperator T) : IsLimitedOperator T :=
  isLimitedSet_of_isCompact_closure
    ((isCompactOperator_iff_isCompact_closure_image_closedBall (T : X →ₗ[ℝ] Y) zero_lt_one).mp hT)

/-- Every compact operator is an Andrews operator. -/
theorem isAndrewsOperator_of_isCompactOperator {T : X →L[ℝ] Y} (hT : IsCompactOperator T) :
    IsAndrewsOperator T :=
  isDunfordPettisSet_of_isCompact_closure
    ((isCompactOperator_iff_isCompact_closure_image_closedBall (T : X →ₗ[ℝ] Y) zero_lt_one).mp hT)

/-- Every limited operator is an Andrews operator. -/
theorem IsLimitedOperator.isAndrewsOperator {T : X →L[ℝ] Y} (hT : IsLimitedOperator T) :
    IsAndrewsOperator T := IsLimitedSet.isDunfordPettisSet hT

/-- Every limited operator into a normed Riesz space is almost limited. -/
theorem IsLimitedOperator.isAlmostLimitedOperator {T : X →L[ℝ] F} (hT : IsLimitedOperator T) :
    IsAlmostLimitedOperator T := IsLimitedSet.isAlmostLimitedSet hT

/-- Every Andrews operator into a normed Riesz space is almost Andrews. -/
theorem IsAndrewsOperator.isAlmostAndrewsOperator {T : X →L[ℝ] F} (hT : IsAndrewsOperator T) :
    IsAlmostAndrewsOperator T := IsDunfordPettisSet.isAlmostDunfordPettisSet hT

/-- Every almost limited operator into a normed Riesz space is almost Andrews. -/
theorem IsAlmostLimitedOperator.isAlmostAndrewsOperator {T : X →L[ℝ] F}
    (hT : IsAlmostLimitedOperator T) : IsAlmostAndrewsOperator T :=
  IsAlmostLimitedSet.isAlmostDunfordPettisSet hT

/-- A bounded operator `T : X →L[ℝ] Y` is an Andrews operator if and only if its adjoint
`ContinuousLinearMap.precomp ℝ T` is a Dunford–Pettis operator. -/
theorem isAndrewsOperator_iff_precomp_isDunfordPettis (T : X →L[ℝ] Y) :
    IsAndrewsOperator T ↔
      (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).IsDunfordPettis := by
  rw [isAndrewsOperator_iff_tendsto_norm_precomp,
    ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero]
  refine forall₂_congr fun f _ ↦ ?_
  rw [← tendsto_zero_iff_norm_tendsto_zero]

/-- For an operator into a reflexive normed space, compactness is equivalent to being limited. -/
theorem isCompactOperator_iff_isLimitedOperator_of_surjective_inclusionInDoubleDual
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) (T : X →L[ℝ] Y) :
    IsCompactOperator T ↔ IsLimitedOperator T :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall (T : X →ₗ[ℝ] Y) zero_lt_one).trans <|
    (isLimitedSet_iff_isCompact_closure_of_surjective_inclusionInDoubleDual hY).symm.trans
      isLimitedOperator_iff.symm

/-- For an operator into a reflexive normed space, compactness is equivalent to being an Andrews
operator. -/
theorem isCompactOperator_iff_isAndrewsOperator_of_surjective_inclusionInDoubleDual
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) (T : X →L[ℝ] Y) :
    IsCompactOperator T ↔ IsAndrewsOperator T :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall (T : X →ₗ[ℝ] Y) zero_lt_one).trans <|
    (isDunfordPettisSet_iff_isCompact_closure_of_surjective_inclusionInDoubleDual hY).symm.trans
      isAndrewsOperator_iff.symm

end OperatorRelations

section OperatorIdeal

private lemma tendsto_norm_precomp_comp_clm {D X Y : Type*} [SeminormedAddCommGroup D]
    [NormedSpace ℝ D] [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : X →L[ℝ] Y} (S : D →L[ℝ] X)
    {f : ℕ → StrongDual ℝ Y}
    (hT : Filter.Tendsto (fun n ↦ ‖ContinuousLinearMap.precomp ℝ T (f n)‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ‖ContinuousLinearMap.precomp ℝ (T.comp S) (f n)‖)
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ContinuousLinearMap.opNorm_comp_le (ContinuousLinearMap.precomp ℝ T (f n)) S)
    (by simpa only [zero_mul] using hT.mul_const ‖S‖)

private lemma image_add_closedBall_sub {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T S : X →L[ℝ] Y) :
    (T + S) '' Metric.closedBall 0 1 ⊆
      T '' Metric.closedBall 0 1 + S '' Metric.closedBall 0 1 := by
  rintro _ ⟨x, hx, rfl⟩; exact ⟨T x, mem_image_of_mem _ hx, S x, mem_image_of_mem _ hx, rfl⟩

private lemma image_neg_closedBall_sub {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    (-T) '' Metric.closedBall 0 1 ⊆ -(T '' Metric.closedBall 0 1) := by
  rintro _ ⟨x, hx, rfl⟩; exact neg_mem_neg.mpr (mem_image_of_mem _ hx)

private lemma image_smul_closedBall_sub {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (c : ℝ) (T : X →L[ℝ] Y) :
    (c • T) '' Metric.closedBall 0 1 ⊆ c • (T '' Metric.closedBall 0 1) := by
  rintro _ ⟨x, hx, rfl⟩; exact ⟨T x, mem_image_of_mem _ hx, rfl⟩

variable {D X Y Z F : Type*}
  [SeminormedAddCommGroup D] [NormedSpace ℝ D] [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- The zero operator is limited. -/
theorem isLimitedOperator_zero : IsLimitedOperator (0 : X →L[ℝ] Y) :=
  (isLimitedOperator_iff_tendsto_norm_precomp _).mpr fun _ _ ↦ by
    simp [ContinuousLinearMap.precomp_apply]

/-- The sum of two limited operators is limited. -/
theorem IsLimitedOperator.add {T S : X →L[ℝ] Y} (hT : IsLimitedOperator T)
    (hS : IsLimitedOperator S) : IsLimitedOperator (T + S) :=
  isLimitedOperator_iff.mpr <|
    ((isLimitedOperator_iff.mp hT).add (isLimitedOperator_iff.mp hS)).subset
      (image_add_closedBall_sub T S)

/-- The negative of a limited operator is limited. -/
theorem IsLimitedOperator.neg {T : X →L[ℝ] Y} (hT : IsLimitedOperator T) :
    IsLimitedOperator (-T) :=
  isLimitedOperator_iff.mpr <| (isLimitedOperator_iff.mp hT).neg.subset (image_neg_closedBall_sub T)

/-- The difference of two limited operators is limited. -/
theorem IsLimitedOperator.sub {T S : X →L[ℝ] Y} (hT : IsLimitedOperator T)
    (hS : IsLimitedOperator S) : IsLimitedOperator (T - S) := by
  simpa only [sub_eq_add_neg] using hT.add hS.neg

/-- Scalar multiples of limited operators are limited. -/
theorem IsLimitedOperator.smul {T : X →L[ℝ] Y} (hT : IsLimitedOperator T) (c : ℝ) :
    IsLimitedOperator (c • T) :=
  isLimitedOperator_iff.mpr <|
    ((isLimitedOperator_iff.mp hT).smul c).subset (image_smul_closedBall_sub c T)

/-- Precomposing a limited operator with a bounded linear map gives a limited operator. -/
theorem IsLimitedOperator.comp_clm {T : X →L[ℝ] Y} (hT : IsLimitedOperator T) (S : D →L[ℝ] X) :
    IsLimitedOperator (T.comp S) :=
  (isLimitedOperator_iff_tendsto_norm_precomp _).mpr fun f hf ↦
    tendsto_norm_precomp_comp_clm S ((isLimitedOperator_iff_tendsto_norm_precomp T).mp hT f hf)

/-- Postcomposing a limited operator with a bounded linear map gives a limited operator. -/
theorem IsLimitedOperator.clm_comp {T : X →L[ℝ] Y} (hT : IsLimitedOperator T) (S : Y →L[ℝ] Z) :
    IsLimitedOperator (S.comp T) := by
  rw [isLimitedOperator_iff, ContinuousLinearMap.coe_comp, Set.image_comp]; exact hT.image_clm S

/-- The zero operator is almost limited. -/
theorem isAlmostLimitedOperator_zero : IsAlmostLimitedOperator (0 : X →L[ℝ] F) :=
  (isLimitedOperator_zero (X := X) (Y := F)).isAlmostLimitedOperator

/-- The sum of two almost limited operators is almost limited. -/
theorem IsAlmostLimitedOperator.add {T S : X →L[ℝ] F} (hT : IsAlmostLimitedOperator T)
    (hS : IsAlmostLimitedOperator S) : IsAlmostLimitedOperator (T + S) :=
  isAlmostLimitedOperator_iff.mpr <|
    ((isAlmostLimitedOperator_iff.mp hT).add (isAlmostLimitedOperator_iff.mp hS)).subset
      (image_add_closedBall_sub T S)

/-- The negative of an almost limited operator is almost limited. -/
theorem IsAlmostLimitedOperator.neg {T : X →L[ℝ] F} (hT : IsAlmostLimitedOperator T) :
    IsAlmostLimitedOperator (-T) :=
  isAlmostLimitedOperator_iff.mpr <|
    (isAlmostLimitedOperator_iff.mp hT).neg.subset (image_neg_closedBall_sub T)

/-- The difference of two almost limited operators is almost limited. -/
theorem IsAlmostLimitedOperator.sub {T S : X →L[ℝ] F} (hT : IsAlmostLimitedOperator T)
    (hS : IsAlmostLimitedOperator S) : IsAlmostLimitedOperator (T - S) := by
  simpa only [sub_eq_add_neg] using hT.add hS.neg

/-- Scalar multiples of almost limited operators are almost limited. -/
theorem IsAlmostLimitedOperator.smul {T : X →L[ℝ] F} (hT : IsAlmostLimitedOperator T) (c : ℝ) :
    IsAlmostLimitedOperator (c • T) :=
  isAlmostLimitedOperator_iff.mpr <|
    ((isAlmostLimitedOperator_iff.mp hT).smul c).subset (image_smul_closedBall_sub c T)

/-- Precomposing an almost limited operator with a bounded linear map gives an almost limited
operator. -/
theorem IsAlmostLimitedOperator.comp_clm {T : X →L[ℝ] F} (hT : IsAlmostLimitedOperator T)
    (S : D →L[ℝ] X) : IsAlmostLimitedOperator (T.comp S) :=
  (isAlmostLimitedOperator_iff_tendsto_norm_precomp _).mpr fun f hd hf ↦
    tendsto_norm_precomp_comp_clm S
      ((isAlmostLimitedOperator_iff_tendsto_norm_precomp T).mp hT f hd hf)

/-- The zero operator is an Andrews operator. -/
theorem isAndrewsOperator_zero : IsAndrewsOperator (0 : X →L[ℝ] Y) :=
  (isLimitedOperator_zero (X := X) (Y := Y)).isAndrewsOperator

/-- The sum of two Andrews operators is an Andrews operator. -/
theorem IsAndrewsOperator.add {T S : X →L[ℝ] Y} (hT : IsAndrewsOperator T)
    (hS : IsAndrewsOperator S) : IsAndrewsOperator (T + S) :=
  isAndrewsOperator_iff.mpr <|
    ((isAndrewsOperator_iff.mp hT).add (isAndrewsOperator_iff.mp hS)).subset
      (image_add_closedBall_sub T S)

/-- The negative of an Andrews operator is an Andrews operator. -/
theorem IsAndrewsOperator.neg {T : X →L[ℝ] Y} (hT : IsAndrewsOperator T) :
    IsAndrewsOperator (-T) :=
  isAndrewsOperator_iff.mpr <| (isAndrewsOperator_iff.mp hT).neg.subset (image_neg_closedBall_sub T)

/-- The difference of two Andrews operators is an Andrews operator. -/
theorem IsAndrewsOperator.sub {T S : X →L[ℝ] Y} (hT : IsAndrewsOperator T)
    (hS : IsAndrewsOperator S) : IsAndrewsOperator (T - S) := by
  simpa only [sub_eq_add_neg] using hT.add hS.neg

/-- Scalar multiples of Andrews operators are Andrews operators. -/
theorem IsAndrewsOperator.smul {T : X →L[ℝ] Y} (hT : IsAndrewsOperator T) (c : ℝ) :
    IsAndrewsOperator (c • T) :=
  isAndrewsOperator_iff.mpr <|
    ((isAndrewsOperator_iff.mp hT).smul c).subset (image_smul_closedBall_sub c T)

/-- Precomposing an Andrews operator with a bounded linear map gives an Andrews operator. -/
theorem IsAndrewsOperator.comp_clm {T : X →L[ℝ] Y} (hT : IsAndrewsOperator T) (S : D →L[ℝ] X) :
    IsAndrewsOperator (T.comp S) :=
  (isAndrewsOperator_iff_tendsto_norm_precomp _).mpr fun f hf ↦
    tendsto_norm_precomp_comp_clm S ((isAndrewsOperator_iff_tendsto_norm_precomp T).mp hT f hf)

/-- Postcomposing an Andrews operator with a bounded linear map gives an Andrews operator. -/
theorem IsAndrewsOperator.clm_comp {T : X →L[ℝ] Y} (hT : IsAndrewsOperator T) (S : Y →L[ℝ] Z) :
    IsAndrewsOperator (S.comp T) := by
  rw [isAndrewsOperator_iff, ContinuousLinearMap.coe_comp, Set.image_comp]; exact hT.image_clm S

/-- The zero operator is an almost Andrews operator. -/
theorem isAlmostAndrewsOperator_zero : IsAlmostAndrewsOperator (0 : X →L[ℝ] F) :=
  (isAndrewsOperator_zero (X := X) (Y := F)).isAlmostAndrewsOperator

/-- The sum of two almost Andrews operators is an almost Andrews operator. -/
theorem IsAlmostAndrewsOperator.add {T S : X →L[ℝ] F} (hT : IsAlmostAndrewsOperator T)
    (hS : IsAlmostAndrewsOperator S) : IsAlmostAndrewsOperator (T + S) :=
  isAlmostAndrewsOperator_iff.mpr <|
    ((isAlmostAndrewsOperator_iff.mp hT).add (isAlmostAndrewsOperator_iff.mp hS)).subset
      (image_add_closedBall_sub T S)

/-- The negative of an almost Andrews operator is an almost Andrews operator. -/
theorem IsAlmostAndrewsOperator.neg {T : X →L[ℝ] F} (hT : IsAlmostAndrewsOperator T) :
    IsAlmostAndrewsOperator (-T) :=
  isAlmostAndrewsOperator_iff.mpr <|
    (isAlmostAndrewsOperator_iff.mp hT).neg.subset (image_neg_closedBall_sub T)

/-- The difference of two almost Andrews operators is an almost Andrews operator. -/
theorem IsAlmostAndrewsOperator.sub {T S : X →L[ℝ] F} (hT : IsAlmostAndrewsOperator T)
    (hS : IsAlmostAndrewsOperator S) : IsAlmostAndrewsOperator (T - S) := by
  simpa only [sub_eq_add_neg] using hT.add hS.neg

/-- Scalar multiples of almost Andrews operators are almost Andrews operators. -/
theorem IsAlmostAndrewsOperator.smul {T : X →L[ℝ] F} (hT : IsAlmostAndrewsOperator T) (c : ℝ) :
    IsAlmostAndrewsOperator (c • T) :=
  isAlmostAndrewsOperator_iff.mpr <|
    ((isAlmostAndrewsOperator_iff.mp hT).smul c).subset (image_smul_closedBall_sub c T)

/-- Precomposing an almost Andrews operator with a bounded linear map gives an almost Andrews
operator. -/
theorem IsAlmostAndrewsOperator.comp_clm {T : X →L[ℝ] F} (hT : IsAlmostAndrewsOperator T)
    (S : D →L[ℝ] X) : IsAlmostAndrewsOperator (T.comp S) :=
  (isAlmostAndrewsOperator_iff_tendsto_norm_precomp _).mpr fun f hd hf ↦
    tendsto_norm_precomp_comp_clm S
      ((isAlmostAndrewsOperator_iff_tendsto_norm_precomp T).mp hT f hd hf)

end OperatorIdeal

section Witnesses

/-- Concrete witness: the identity operator on `ℝ` is limited. -/
theorem isLimitedOperator_id_real : IsLimitedOperator (ContinuousLinearMap.id ℝ ℝ) := by
  simpa [isLimitedOperator_iff] using isLimitedSet_closedBall_real

end Witnesses

end Papers.arxiv_2401_08792
