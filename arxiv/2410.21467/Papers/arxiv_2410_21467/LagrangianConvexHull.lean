module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Ivan Angulo Olivares, Burak Kocuk,
   Diego Moran Ramirez, "Generator Subadditive Functions for Mixed-Integer Programs",
   arXiv:2410.21467, https://arxiv.org/abs/2410.21467, DOI:
   https://doi.org/10.1007/s11590-025-02211-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21467.Defs

import Mathlib.Analysis.Convex.Combination

/-!
# Weak Lagrangian Duality, Convex Hull Faces, and Generator Bounds

Formalization of Section 2.1 of *Generator Subadditive Functions for Mixed-Integer Programs*
(`arXiv:2410.21467`):

1. **Weak Lagrangian duality**: `lagrangianVal_le_primalOptVal`
   and `lagrangianVal_sliceLe_le_primalOptVal`.
2. **Faces of convex sets and integer-hull sections**:
   `IsFaceOfConvexSet`, `convexHull_inter_face_eq`, `sectionFace_isFaceOfConvexHull`, and
   `convexHull_inter_face_eq_of_inter_eq`.
3. **Invariance of linear minimization over convexified slices and Geoffrion consequence**:
`inf_linear_convexHull_eq`, `inf_primalObj_convexHull_eq`,
   `inf_primalObj_convexHull_sliceLe_eq_primalOptVal`, and `lagrangianVal_eq_of_geoffrion`.
4. **Exact Lagrangian–generator identity and weak generator duality**:
   `lagrangianVal_sliceLe_eq_generatorFun`, `generatorFun_le_primalOptVal`, and
   `IsWellDefinedGenerator.generatorReal_le_primalOptVal`.

## Main declarations

- `lagrangianVal_le_primalOptVal`, `lagrangianVal_sliceLe_le_primalOptVal`.
- `IsFaceOfConvexSet`, `convexHull_inter_face_eq`, `sectionFace_isFaceOfConvexHull`,
  `convexHull_inter_face_eq_of_inter_eq`.
- `inf_linear_convexHull_eq`, `inf_primalObj_convexHull_eq`,
  `inf_primalObj_convexHull_sliceLe_eq_primalOptVal`, `lagrangianVal_eq_of_geoffrion`.
- `lagrangianVal_sliceLe_eq_generatorFun`, `generatorFun_le_primalOptVal`,
  `IsWellDefinedGenerator.generatorReal_le_primalOptVal`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2410.21467`, Section 2.1):
- `\label{eq:LagrangianWeakDuality}` (line 444): `lagrangianVal_le_primalOptVal`,
  `lagrangianVal_sliceLe_le_primalOptVal`.
- `\label{GeoffrionsTheoremHolds}` (lines 449–458): `lagrangianVal_eq_of_geoffrion`.
- `\label{lemFintegerhull}` (lines 468–475): `IsFaceOfConvexSet`, `convexHull_inter_face_eq`,
  `sectionFace_isFaceOfConvexHull`, `convexHull_inter_face_eq_of_inter_eq`.
- `\label{thm:opt_convX_equals_X}` (lines 480–514): `inf_linear_convexHull_eq`,
  `inf_primalObj_convexHull_eq`, `inf_primalObj_convexHull_sliceLe_eq_primalOptVal`.
- Section 2.1 Lagrangian–generator identity (lines 522–526):
  `lagrangianVal_sliceLe_eq_generatorFun`.
- `\label{eq:GenSadWeakDuality}` (line 540): `generatorFun_le_primalOptVal`,
  `IsWellDefinedGenerator.generatorReal_le_primalOptVal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_21467

open Matrix

/-! ### 1. Weak Lagrangian duality -/

section WeakLagrangian

variable {m n₁ n₂ : ℕ}

private lemma filter_sliceLe_eq_primalFeasible
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) :
    {p ∈ sliceLe A G M b | constraintMap A G p = b} = primalFeasible A G b M := by
  ext p
  simp only [mem_sliceLe_iff, mem_primalFeasible_iff]
  exact ⟨fun ⟨⟨hpM, _⟩, hpb⟩ ↦ ⟨hpM, hpb⟩, fun ⟨hpM, hpb⟩ ↦ ⟨⟨hpM, hpb.le⟩, hpb⟩⟩

/-- Weak Lagrangian duality: for any set `S` and multiplier
`α`, the Lagrangian relaxation value `lagrangianVal A G b c d S α` is a lower bound on the
infimum of `primalObj c d` over `{p ∈ S | constraintMap A G p = b}`. -/
theorem lagrangianVal_le_primalOptVal
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (S : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) (α : Fin m → ℝ) :
    lagrangianVal A G b c d S α ≤
      sInf ((fun p ↦ (primalObj c d p : EReal)) '' {p ∈ S | constraintMap A G p = b}) := by
  rw [lagrangianVal_def]
  refine sInf_le_sInf ?_
  rintro _ ⟨p, ⟨hpS, hpb⟩, rfl⟩
  exact ⟨p, hpS, by simp [hpb]⟩

/-- Specialization of weak Lagrangian duality to `S = sliceLe A G M b`, bounding the primal
optimal value `primalOptVal A G b c d M` from below. -/
theorem lagrangianVal_sliceLe_le_primalOptVal
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) (α : Fin m → ℝ) :
    lagrangianVal A G b c d (sliceLe A G M b) α ≤ primalOptVal A G b c d M := by
  rw [primalOptVal_def, ← filter_sliceLe_eq_primalFeasible]
  exact lagrangianVal_le_primalOptVal A G b c d (sliceLe A G M b) α

end WeakLagrangian

/-! ### 2. Faces of convex sets and Lemma 1 -/

section ConvexFaces

/-- A subset `T` of a convex set `X` in a real vector space is a *face* of `X` if `T` is convex
and whenever a strict convex combination `a • x + b • y` (`0 < a`, `0 < b`, `a + b = 1`) of
points `x, y ∈ X` lies in `T`, both `x` and `y` belong to `T`. -/
def IsFaceOfConvexSet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T X : Set E) : Prop :=
  T ⊆ X ∧ Convex ℝ T ∧
    ∀ x ∈ X, ∀ y ∈ X, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → a • x + b • y ∈ T →
      x ∈ T ∧ y ∈ T

lemma isFaceOfConvexSet_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (T X : Set E) :
    IsFaceOfConvexSet T X = (T ⊆ X ∧ Convex ℝ T ∧
      ∀ x ∈ X, ∀ y ∈ X, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → a • x + b • y ∈ T →
        x ∈ T ∧ y ∈ T) := by
  rfl

@[simp, grind =] lemma isFaceOfConvexSet_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {T X : Set E} :
    IsFaceOfConvexSet T X ↔ T ⊆ X ∧ Convex ℝ T ∧
      ∀ x ∈ X, ∀ y ∈ X, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → a • x + b • y ∈ T →
        x ∈ T ∧ y ∈ T := by
  rfl

private lemma mem_face_of_finset_sum_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T X : Set E} (hX : Convex ℝ X) (hT : IsFaceOfConvexSet T X) :
    ∀ (s : Finset E), s.Nonempty → ∀ {w : E → ℝ},
      (∀ x ∈ s, 0 < w x) → (∀ x ∈ s, x ∈ X) →
      (∑ x ∈ s, w x)⁻¹ • (∑ x ∈ s, w x • x) ∈ T → ∀ x ∈ s, x ∈ T := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    intro _ w hw hx hsum
    rw [isFaceOfConvexSet_iff] at hT
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · have hwa : w a ≠ 0 := (hw a (Finset.mem_singleton_self a)).ne'
      rw [Finset.sum_insert ha, Finset.sum_empty, add_zero,
        Finset.sum_insert ha, Finset.sum_empty, add_zero, inv_smul_smul₀ hwa] at hsum
      intro x hx'
      rcases Finset.mem_insert.mp hx' with rfl | hfalse
      · exact hsum
      · simp at hfalse
    · set W₁ : ℝ := w a
      set W₂ : ℝ := ∑ y ∈ s, w y
      have hW₁ : 0 < W₁ := hw a (Finset.mem_insert_self a s)
      have hW₂ : 0 < W₂ := Finset.sum_pos (fun y hy ↦ hw y (Finset.mem_insert_of_mem hy)) hs_ne
      have hW : 0 < W₁ + W₂ := add_pos hW₁ hW₂
      let v : E := W₂⁻¹ • ∑ y ∈ s, w y • y
      have hvX : v ∈ X := by
        have hsum_eq : v = ∑ y ∈ s, (W₂⁻¹ * w y) • y := by
          simp only [v, Finset.smul_sum, mul_smul]
        rw [hsum_eq]
        refine hX.sum_mem (fun y hy ↦ mul_nonneg (inv_nonneg.mpr hW₂.le)
            (hw y (Finset.mem_insert_of_mem hy)).le) ?_
          (fun y hy ↦ hx y (Finset.mem_insert_of_mem hy))
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ hW₂.ne'
      have ha_pos : 0 < W₁ / (W₁ + W₂) := div_pos hW₁ hW
      have hb_pos : 0 < W₂ / (W₁ + W₂) := div_pos hW₂ hW
      have hab : W₁ / (W₁ + W₂) + W₂ / (W₁ + W₂) = 1 := by rw [← add_div, div_self hW.ne']
      have hcomb : (W₁ / (W₁ + W₂)) • a + (W₂ / (W₁ + W₂)) • v ∈ T := by
        have hrew : (W₁ / (W₁ + W₂)) • a + (W₂ / (W₁ + W₂)) • v =
            (∑ y ∈ insert a s, w y)⁻¹ • (∑ y ∈ insert a s, w y • y) := by
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp only [v, W₁, W₂, div_eq_inv_mul, mul_smul, smul_add, smul_inv_smul₀ hW₂.ne']
        rwa [hrew]
      obtain ⟨haT, hvT⟩ := hT.2.2 a (hx a (Finset.mem_insert_self a s)) v hvX
        (W₁ / (W₁ + W₂)) (W₂ / (W₁ + W₂)) ha_pos hb_pos hab hcomb
      have ih_s := ih hs_ne (fun y hy ↦ hw y (Finset.mem_insert_of_mem hy))
        (fun y hy ↦ hx y (Finset.mem_insert_of_mem hy)) hvT
      intro x hx'
      rcases Finset.mem_insert.mp hx' with rfl | hxs
      · exact haT
      · exact ih_s x hxs

/-- Intersection of the convex hull of `X' ∩ M'` with a face `T'` of a convex set `X'` equals
the convex hull of `T' ∩ M'`. -/
theorem convexHull_inter_face_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M' : Set E) {X' T' : Set E} (hX' : Convex ℝ X') (hT' : IsFaceOfConvexSet T' X') :
    convexHull ℝ (X' ∩ M') ∩ T' = convexHull ℝ (T' ∩ M') := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hz_hull, hz_T⟩
    rw [convexHull_eq_union_convexHull_finite_subsets (R := ℝ) (s := X' ∩ M'),
      Set.mem_iUnion] at hz_hull
    obtain ⟨t, hz_hull⟩ := hz_hull
    rw [Set.mem_iUnion] at hz_hull
    obtain ⟨ht_sub, hz_t⟩ := hz_hull
    rw [Finset.mem_convexHull'] at hz_t
    obtain ⟨w, hw_nonneg, hw_sum, hw_comb⟩ := hz_t
    let s : Finset E := t.filter (fun y ↦ 0 < w y)
    have hws_sum : ∑ y ∈ s, w y = 1 := by
      have hfilt : ∑ y ∈ s, w y = ∑ y ∈ t, w y :=
        Finset.sum_filter_of_ne fun y hy hne ↦
          lt_of_le_of_ne (hw_nonneg y hy) (Ne.symm hne)
      rw [hfilt, hw_sum]
    have hws_comb : ∑ y ∈ s, w y • y = z := by
      have hfilt : ∑ y ∈ s, w y • y = ∑ y ∈ t, w y • y :=
        Finset.sum_filter_of_ne fun y hy hne ↦ by
          have hwy : w y ≠ 0 := fun h0 ↦ hne (by simp [h0])
          exact lt_of_le_of_ne (hw_nonneg y hy) (Ne.symm hwy)
      rw [hfilt, hw_comb]
    have hs_ne : s.Nonempty := by
      by_contra hs_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hs_empty
      simp [hs_empty] at hws_sum
    have hs_T : ∀ y ∈ s, y ∈ T' := by
      refine mem_face_of_finset_sum_mem hX' hT' s hs_ne
        (fun y hy ↦ (Finset.mem_filter.mp hy).2)
        (fun y hy ↦ (ht_sub (Finset.mem_filter.mp hy).1).1) ?_
      rw [hws_sum, inv_one, one_smul, hws_comb]
      exact hz_T
    rw [← hws_comb]
    refine (convex_convexHull ℝ (T' ∩ M')).sum_mem
      (fun y hy ↦ hw_nonneg y (Finset.mem_filter.mp hy).1) hws_sum ?_
    intro y hy
    exact subset_convexHull ℝ (T' ∩ M')
      ⟨hs_T y hy, (ht_sub (Finset.mem_filter.mp hy).1).2⟩
  · rw [isFaceOfConvexSet_iff] at hT'
    refine Set.subset_inter (convexHull_mono (Set.inter_subset_inter_left M' hT'.1)) ?_
    exact convexHull_min Set.inter_subset_left hT'.2.1

private lemma linearLe_convex {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (L : E →ₗ[ℝ] (Fin m → ℝ)) (b : Fin m → ℝ) :
    Convex ℝ {x : E | L x ≤ b} := by
  intro x hx y hy a b_c ha hb hab i
  simp only [Set.mem_ofPred_eq, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  calc a * L x i + b_c * L y i ≤ a * b i + b_c * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = (a + b_c) * b i := by ring
    _ = b i := by rw [hab, one_mul]

private lemma linearSectionFace_isFaceOfConvexHull {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {m : ℕ} (L : E →ₗ[ℝ] (Fin m → ℝ)) (b : Fin m → ℝ) {X : Set E}
    (hX : X ⊆ {x : E | L x ≤ b}) :
    IsFaceOfConvexSet {x ∈ convexHull ℝ X | L x = b} (convexHull ℝ X) := by
  have hle_hull : convexHull ℝ X ⊆ {x : E | L x ≤ b} :=
    convexHull_min hX (linearLe_convex L b)
  rw [isFaceOfConvexSet_iff]
  refine ⟨fun _ hx ↦ hx.1, ?_, ?_⟩
  · intro x hx y hy a b_c ha hb hab
    refine ⟨(convex_convexHull ℝ X) hx.1 hy.1 ha hb hab, ?_⟩
    rw [map_add, map_smul, map_smul, hx.2, hy.2, ← add_smul, hab, one_smul]
  · intro x hx y hy a b_c ha hb hab hcomb
    have hxb : L x ≤ b := hle_hull hx
    have hyb : L y ≤ b := hle_hull hy
    have heq : a • L x + b_c • L y = b := by simpa only [map_add, map_smul] using hcomb.2
    refine ⟨⟨hx, funext fun i ↦ ?_⟩, ⟨hy, funext fun i ↦ ?_⟩⟩
    · have hi : a * L x i + b_c * L y i = b i := congrFun heq i
      have hbi : a * b i + b_c * b i = b i := by linear_combination b i * hab
      refine le_antisymm (hxb i) (le_of_not_gt fun hlt ↦ ?_)
      linarith [mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_left (hyb i) hb.le]
    · have hi : a * L x i + b_c * L y i = b i := congrFun heq i
      have hbi : a * b i + b_c * b i = b i := by linear_combination b i * hab
      refine le_antisymm (hyb i) (le_of_not_gt fun hlt ↦ ?_)
      linarith [mul_le_mul_of_nonneg_left (hxb i) ha.le, mul_lt_mul_of_pos_left hlt hb]

private lemma linearSectionFace_inter_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (L : E →ₗ[ℝ] (Fin m → ℝ)) (b : Fin m → ℝ) {X M' : Set E}
    (hX : X ⊆ {x ∈ M' | L x ≤ b}) (hXM : convexHull ℝ X ∩ M' = X) :
    convexHull ℝ X ∩ {x ∈ convexHull ℝ X | L x = b} =
      convexHull ℝ ({x ∈ convexHull ℝ X | L x = b} ∩ M') := by
  have hface := linearSectionFace_isFaceOfConvexHull L b (fun _ hx ↦ (hX hx).2)
  have h1 : convexHull ℝ X ∩ {x ∈ convexHull ℝ X | L x = b} =
      convexHull ℝ (convexHull ℝ X ∩ M') ∩ {x ∈ convexHull ℝ X | L x = b} := by
    congr 1; rw [hXM]
  exact h1.trans (convexHull_inter_face_eq M' (convex_convexHull ℝ X) hface)

/-- For any `X ⊆ {x : Fin n → ℝ | M_mat *ᵥ x ≤ b}`, the equality slice
`{x ∈ convexHull ℝ X | M_mat *ᵥ x = b}` is a face of `convexHull ℝ X`. -/
theorem sectionFace_isFaceOfConvexHull {m n : ℕ}
    (M_mat : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {X : Set (Fin n → ℝ)}
    (hX : X ⊆ {x : Fin n → ℝ | M_mat *ᵥ x ≤ b}) :
    IsFaceOfConvexSet {x ∈ convexHull ℝ X | M_mat *ᵥ x = b} (convexHull ℝ X) :=
  linearSectionFace_isFaceOfConvexHull (Matrix.mulVecLin M_mat) b hX

/-- Lemma 1: if `X ⊆ {x ∈ M' | M_mat *ᵥ x ≤ b}` and
`convexHull ℝ X ∩ M' = X`, then for `T := {x ∈ convexHull ℝ X | M_mat *ᵥ x = b}`,
`convexHull ℝ X ∩ T = convexHull ℝ (T ∩ M')`. -/
theorem convexHull_inter_face_eq_of_inter_eq {m n : ℕ}
    (M_mat : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {X M' : Set (Fin n → ℝ)}
    (hX : X ⊆ {x ∈ M' | M_mat *ᵥ x ≤ b}) (hXM : convexHull ℝ X ∩ M' = X) :
    convexHull ℝ X ∩ {x ∈ convexHull ℝ X | M_mat *ᵥ x = b} =
      convexHull ℝ ({x ∈ convexHull ℝ X | M_mat *ᵥ x = b} ∩ M') :=
  linearSectionFace_inter_eq (Matrix.mulVecLin M_mat) b hX hXM

end ConvexFaces

/-! ### 3. Theorem 1: Linear optimization over convexified slices and Geoffrion consequence -/

section LinearOptConvexHull

/-- Minimizing an `ℝ`-linear functional over `convexHull ℝ Y` gives the same `EReal` infimum
as minimizing over `Y`. -/
theorem inf_linear_convexHull_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) (Y : Set E) :
    sInf ((fun z ↦ (f z : EReal)) '' convexHull ℝ Y) =
      sInf ((fun z ↦ (f z : EReal)) '' Y) := by
  refine le_antisymm (sInf_le_sInf (Set.image_mono (subset_convexHull ℝ Y))) (le_sInf ?_)
  generalize hm : sInf ((fun z ↦ (f z : EReal)) '' Y) = m
  have hconv : Convex ℝ {z : E | m ≤ (f z : EReal)} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    cases m using EReal.rec with
    | bot => exact bot_le
    | top => simp at hx
    | coe r =>
      rw [EReal.coe_le_coe_iff] at hx hy ⊢
      calc r = (a + b) * r := by rw [hab, one_mul]
        _ = a * r + b * r := add_mul a b r
        _ ≤ a * f x + b * f y :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hsub : convexHull ℝ Y ⊆ {z : E | m ≤ (f z : EReal)} :=
    convexHull_min (fun y hy ↦ hm ▸ (sInf_le (Set.mem_image_of_mem _ hy) :
      sInf ((fun z ↦ (f z : EReal)) '' Y) ≤ (f y : EReal))) hconv
  rintro _ ⟨z, hz, rfl⟩
  exact hsub hz

private def prodConstraintLin {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ) :
    (Fin n₁ → ℝ) × (Fin n₂ → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun z := A *ᵥ z.1 + G *ᵥ z.2
  map_add' z₁ z₂ := by simp only [Prod.fst_add, Prod.snd_add, mulVec_add]; abel
  map_smul' r z := by
    simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, smul_add, RingHom.id_apply]

private def prodObjLin {n₁ n₂ : ℕ} (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) :
    (Fin n₁ → ℝ) × (Fin n₂ → ℝ) →ₗ[ℝ] ℝ where
  toFun z := dotProduct c z.1 + dotProduct d z.2
  map_add' z₁ z₂ := by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
  map_smul' r z := by
    simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring

/-- Theorem 1: if `S ⊆ sliceLe A G M b` satisfies
`convexHull ℝ (embedPoint '' S) ∩ (embedPoint '' (M : Set _)) = embedPoint '' S`, then
minimizing `cᵀ x + dᵀ y` over `{z ∈ convexHull ℝ (embedPoint '' S) | A x + G y = b}` gives the
same optimal value as minimizing over `{p ∈ S | constraintMap A G p = b}`. -/
theorem inf_primalObj_convexHull_eq {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))
    {S : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} (hS : S ⊆ sliceLe A G M b)
    (hSM : convexHull ℝ (embedPoint '' S) ∩
      (embedPoint '' (M : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))) = embedPoint '' S) :
    sInf ((fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
        ((dotProduct c z.1 + dotProduct d z.2 : ℝ) : EReal)) ''
      {z ∈ convexHull ℝ (embedPoint '' S) | A *ᵥ z.1 + G *ᵥ z.2 = b}) =
      sInf ((fun p ↦ (primalObj c d p : EReal)) '' {p ∈ S | constraintMap A G p = b}) := by
  let X : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) := embedPoint '' S
  let M' : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
    embedPoint '' (M : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))
  let L := prodConstraintLin A G
  let T : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) := {z ∈ convexHull ℝ X | L z = b}
  have hX_sub : X ⊆ {z ∈ M' | L z ≤ b} := by
    rintro _ ⟨p, hpS, rfl⟩
    obtain ⟨hpM, hple⟩ := hS hpS
    refine ⟨⟨p, hpM, rfl⟩, ?_⟩
    simpa only [L, prodConstraintLin, LinearMap.coe_mk, AddHom.coe_mk,
      embedPoint_def, constraintMap_def] using hple
  have hface_eq : convexHull ℝ X ∩ T = convexHull ℝ (T ∩ M') :=
    linearSectionFace_inter_eq L b hX_sub hSM
  have hset_eq : {z ∈ convexHull ℝ X | A *ᵥ z.1 + G *ᵥ z.2 = b} = convexHull ℝ X ∩ T := by
    ext z; simp [T, L, prodConstraintLin]
  have hTM_eq : T ∩ M' = embedPoint '' {p ∈ S | constraintMap A G p = b} := by
    ext z
    constructor
    · rintro ⟨⟨hz_hull, hz_eq⟩, hz_M'⟩
      have hz_X : z ∈ embedPoint '' S := by rw [← hSM]; exact ⟨hz_hull, hz_M'⟩
      obtain ⟨p, hpS, rfl⟩ := hz_X
      refine ⟨p, ⟨hpS, ?_⟩, rfl⟩
      simpa only [L, prodConstraintLin, LinearMap.coe_mk, AddHom.coe_mk,
        embedPoint_def, constraintMap_def] using hz_eq
    · rintro ⟨p, ⟨hpS, hpb⟩, rfl⟩
      refine ⟨⟨subset_convexHull ℝ X ⟨p, hpS, rfl⟩, ?_⟩, ⟨p, (hS hpS).1, rfl⟩⟩
      simpa only [L, prodConstraintLin, LinearMap.coe_mk, AddHom.coe_mk,
        embedPoint_def, constraintMap_def] using hpb
  have hobj_eq :
      (fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
        ((dotProduct c z.1 + dotProduct d z.2 : ℝ) : EReal)) =
      fun z ↦ (prodObjLin c d z : EReal) := rfl
  rw [hobj_eq, hset_eq, hface_eq, inf_linear_convexHull_eq, hTM_eq, Set.image_image]
  congr 1

/-- Specialization of Theorem 1 to `S = sliceLe A G M b`, showing that linear minimization over
`{z ∈ convexHull ℝ (embedPoint '' sliceLe A G M b) | A x + G y = b}` equals `primalOptVal`. -/
theorem inf_primalObj_convexHull_sliceLe_eq_primalOptVal {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) :
    sInf ((fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
        ((dotProduct c z.1 + dotProduct d z.2 : ℝ) : EReal)) ''
      {z ∈ convexHull ℝ (embedPoint '' sliceLe A G M b) | A *ᵥ z.1 + G *ᵥ z.2 = b}) =
      primalOptVal A G b c d M := by
  have hSM : convexHull ℝ (embedPoint '' sliceLe A G M b) ∩
      (embedPoint '' (M : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))) =
      embedPoint '' sliceLe A G M b := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro z ⟨hz_hull, ⟨p, hpM, rfl⟩⟩
      have hsub : embedPoint '' sliceLe A G M b ⊆
          {w : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) | prodConstraintLin A G w ≤ b} := by
        rintro _ ⟨q, hq, rfl⟩
        simpa only [Set.mem_ofPred_eq, prodConstraintLin, LinearMap.coe_mk, AddHom.coe_mk,
          embedPoint_def, constraintMap_def] using hq.2
      have hle : prodConstraintLin A G (embedPoint p) ≤ b :=
        convexHull_min hsub (linearLe_convex (prodConstraintLin A G) b) hz_hull
      refine ⟨p, ⟨hpM, ?_⟩, rfl⟩
      simpa only [prodConstraintLin, LinearMap.coe_mk, AddHom.coe_mk,
        embedPoint_def, constraintMap_def] using hle
    · refine Set.subset_inter (subset_convexHull ℝ _) ?_
      exact Set.image_mono fun _ hp ↦ hp.1
  rw [inf_primalObj_convexHull_eq A G b c d M Set.Subset.rfl hSM,
    filter_sliceLe_eq_primalFeasible, primalOptVal_def]

/-- Geoffrion consequence (`\label{GeoffrionsTheoremHolds}`, `main.tex:449-458`): under the
hypotheses of Theorem 1, whenever `α` satisfies Geoffrion's convexified Lagrangian identity
`lagrangianVal A G b c d S α = inf { cᵀ x + dᵀ y : z ∈ conv(S), A x + G y = b }`, `α` achieves
zero Lagrangian duality gap against `{p ∈ S | constraintMap A G p = b}` and maximizes
`lagrangianVal` over all multipliers `α' : Fin m → ℝ`. -/
theorem lagrangianVal_eq_of_geoffrion {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))
    {S : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} (hS : S ⊆ sliceLe A G M b)
    (hSM : convexHull ℝ (embedPoint '' S) ∩
      (embedPoint '' (M : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))) = embedPoint '' S)
    {α : Fin m → ℝ}
    (hgeoff : lagrangianVal A G b c d S α =
      sInf ((fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
          ((dotProduct c z.1 + dotProduct d z.2 : ℝ) : EReal)) ''
        {z ∈ convexHull ℝ (embedPoint '' S) | A *ᵥ z.1 + G *ᵥ z.2 = b})) :
    lagrangianVal A G b c d S α =
        sInf ((fun p ↦ (primalObj c d p : EReal)) '' {p ∈ S | constraintMap A G p = b}) ∧
      lagrangianVal A G b c d S α = sSup (Set.range (lagrangianVal A G b c d S)) := by
  have heq : lagrangianVal A G b c d S α =
      sInf ((fun p ↦ (primalObj c d p : EReal)) '' {p ∈ S | constraintMap A G p = b}) :=
    hgeoff.trans (inf_primalObj_convexHull_eq A G b c d M hS hSM)
  refine ⟨heq, le_antisymm (le_sSup ⟨α, rfl⟩) ?_⟩
  refine sSup_le ?_
  rintro _ ⟨α', rfl⟩
  rw [heq]
  exact lagrangianVal_le_primalOptVal A G b c d S α'

end LinearOptConvexHull

/-! ### 4. Exact Lagrangian–generator identity and weak generator duality -/

section GeneratorWeakDuality

variable {m n₁ n₂ : ℕ}

/-- Inner maximization objective `(Aᵀ α - c)ᵀ x + (Gᵀ α - d)ᵀ y` in the generator function
`F_α(ω)`. -/
def genInnerObj (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (α : Fin m → ℝ)
    (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) : ℝ :=
  dotProduct (Aᵀ *ᵥ α - c) (intVec p.1) + dotProduct (Gᵀ *ᵥ α - d) p.2

lemma genInnerObj_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (α : Fin m → ℝ)
    (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    genInnerObj A G c d α p =
      dotProduct (Aᵀ *ᵥ α - c) (intVec p.1) + dotProduct (Gᵀ *ᵥ α - d) p.2 := by
  rfl

lemma genInnerObj_add (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (α : Fin m → ℝ)
    (p q : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    genInnerObj A G c d α (p + q) = genInnerObj A G c d α p + genInnerObj A G c d α q := by
  simp only [genInnerObj_def, Prod.fst_add, Prod.snd_add, intVec_add, dotProduct_add]; ring

lemma dotProduct_sub_genInnerObj_eq_primalObj
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (α : Fin m → ℝ)
    (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    dotProduct α (constraintMap A G p) - genInnerObj A G c d α p = primalObj c d p := by
  have hA : dotProduct α (A *ᵥ intVec p.1) = dotProduct (Aᵀ *ᵥ α) (intVec p.1) := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hG : dotProduct α (G *ᵥ p.2) = dotProduct (Gᵀ *ᵥ α) p.2 := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simp only [constraintMap_def, genInnerObj_def, primalObj_def, dotProduct_add,
    sub_dotProduct, hA, hG]
  ring

private lemma dotProduct_sub_genInnerObj_eq_lagrangianTerm
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (α : Fin m → ℝ)
    (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    dotProduct α b - genInnerObj A G c d α p =
      primalObj c d p + dotProduct α (b - constraintMap A G p) := by
  have h := dotProduct_sub_genInnerObj_eq_primalObj A G c d α p
  simp only [dotProduct_sub]; linarith

/-- Exact identity between the Lagrangian relaxation over `sliceLe A G M ω` and the generator
function `generatorFun A G c d M α ω` (`main.tex:522-526`). -/
theorem lagrangianVal_sliceLe_eq_generatorFun
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (ω : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) (α : Fin m → ℝ) :
    lagrangianVal A G ω c d (sliceLe A G M ω) α = generatorFun A G c d M α ω := by
  rw [lagrangianVal_def, generatorFun_def]
  set U := (fun p ↦ ((dotProduct (Aᵀ *ᵥ α - c) (intVec p.1) +
    dotProduct (Gᵀ *ᵥ α - d) p.2 : ℝ) : EReal)) '' sliceLe A G M ω
  refine le_antisymm ?_ ?_
  · cases hs : sSup U using EReal.rec with
    | bot =>
      have hemp : sliceLe A G M ω = ∅ := by
        ext p; simp only [Set.mem_empty_iff_false, iff_false]; intro hp
        have hle : ((genInnerObj A G c d α p : ℝ) : EReal) ≤ sSup U :=
          le_sSup ⟨p, hp, by rfl⟩
        rw [hs] at hle; exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
      rw [hemp, Set.image_empty, sInf_empty, EReal.sub_bot (EReal.coe_ne_bot _)]
    | top =>
      rw [EReal.sub_top]
      refine le_of_forall_gt_imp_ge_of_dense fun v hv ↦ ?_
      cases v using EReal.rec with
      | bot => exact (lt_irrefl ⊥ hv).elim
      | top => exact le_top
      | coe r =>
        have hlt : (((dotProduct α ω - r : ℝ)) : EReal) < sSup U := by
          rw [hs]; exact EReal.coe_lt_top _
        obtain ⟨_, ⟨p, hp, rfl⟩, hp_gt⟩ := (lt_sSup_iff).mp hlt
        rw [EReal.coe_lt_coe_iff] at hp_gt
        refine (sInf_le (Set.mem_image_of_mem _ hp)).trans ?_
        rw [EReal.coe_le_coe_iff, ← dotProduct_sub_genInnerObj_eq_lagrangianTerm, genInnerObj_def]
        linarith
    | coe s =>
      rw [← EReal.coe_sub]
      refine le_of_forall_gt_imp_ge_of_dense fun v hv ↦ ?_
      cases v using EReal.rec with
      | bot => exact absurd hv (not_lt_of_ge bot_le)
      | top => exact le_top
      | coe r =>
        rw [EReal.coe_lt_coe_iff] at hv
        have hlt : (((dotProduct α ω - r : ℝ)) : EReal) < sSup U := by
          rw [hs, EReal.coe_lt_coe_iff]; linarith
        obtain ⟨_, ⟨p, hp, rfl⟩, hp_gt⟩ := (lt_sSup_iff).mp hlt
        rw [EReal.coe_lt_coe_iff] at hp_gt
        refine (sInf_le (Set.mem_image_of_mem _ hp)).trans ?_
        rw [EReal.coe_le_coe_iff, ← dotProduct_sub_genInnerObj_eq_lagrangianTerm, genInnerObj_def]
        linarith
  · refine le_sInf ?_
    rintro _ ⟨p, hpS, rfl⟩
    have hle_sup : ((dotProduct (Aᵀ *ᵥ α - c) (intVec p.1) +
        dotProduct (Gᵀ *ᵥ α - d) p.2 : ℝ) : EReal) ≤ sSup U :=
      le_sSup (Set.mem_image_of_mem _ hpS)
    cases hs : sSup U using EReal.rec with
    | bot => rw [hs] at hle_sup; exact absurd hle_sup (not_le_of_gt (EReal.bot_lt_coe _))
    | top => rw [EReal.sub_top]; exact bot_le
    | coe r =>
      rw [hs, EReal.coe_le_coe_iff] at hle_sup
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff,
        ← dotProduct_sub_genInnerObj_eq_lagrangianTerm, genInnerObj_def]
      linarith

/-- Weak duality for generator subadditive functions: for any
`α : Fin m → ℝ`, `generatorFun A G c d M α b ≤ primalOptVal A G b c d M`. -/
theorem generatorFun_le_primalOptVal
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) (α : Fin m → ℝ) :
    generatorFun A G c d M α b ≤ primalOptVal A G b c d M := by
  rw [← lagrangianVal_sliceLe_eq_generatorFun]
  exact lagrangianVal_sliceLe_le_primalOptVal A G b c d M α

/-- Real-valued generator weak duality: if `IsWellDefinedGenerator A G c d M α`, then
`((generatorReal A G c d M α b : ℝ) : EReal) ≤ primalOptVal A G b c d M`. -/
theorem IsWellDefinedGenerator.generatorReal_le_primalOptVal
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {α : Fin m → ℝ}
    (hwd : IsWellDefinedGenerator A G c d M α) (b : Fin m → ℝ) :
    ((generatorReal A G c d M α b : ℝ) : EReal) ≤ primalOptVal A G b c d M := by
  by_cases hb : b ∈ OmegaLe A G M
  · rw [hwd.coe_generatorReal hb]
    exact generatorFun_le_primalOptVal A G b c d M α
  · have hemp : primalFeasible A G b M = ∅ := by
      ext p; simp only [mem_primalFeasible_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hpM, hpb⟩; exact hb ⟨p, hpM, hpb.le⟩
    rw [primalOptVal_def, hemp, Set.image_empty, sInf_empty]; exact le_top

end GeneratorWeakDuality

end Papers.arxiv_2410_21467
