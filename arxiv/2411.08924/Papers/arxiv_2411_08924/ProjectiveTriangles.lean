module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Maria Montanucci, Ferdinando
   Zullo, "The Geometry of Codes for Random Access in DNA Storage", arXiv:2411.08924 (v2),
   https://arxiv.org/abs/2411.08924v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2411_08924.BalancedQuasiArcs

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Projective Triangles and Existence of Balanced Quasi-Arcs

Formalization of projective triangles, Proposition 3.6, Corollary 3.7, Example 3.8, Corollary
3.10, and the unconditional prime-field infinite family from Section 3
(`main.tex:344-421`) of Gruica, Montanucci, and Zullo (`arXiv:2411.08924v2`).
-/

public section

namespace Papers.arxiv_2411_08924

section DivisionRingLemmas
variable {F : Type*} [DivisionRing F]

private lemma rep_mk_eq_zero_iff' {k : ℕ} (v : Fin k → F) (hv : v ≠ 0) (j : Fin k) :
    (Projectivization.mk F v hv).rep j = 0 ↔ v j = 0 := by
  have hEq := Projectivization.mk_rep (Projectivization.mk F v hv)
  rw [Projectivization.mk_eq_mk_iff] at hEq; rcases hEq with ⟨u, hu⟩
  rw [← hu, Pi.smul_apply, Units.smul_def, smul_eq_mul, mul_eq_zero, or_iff_right u.ne_zero]

theorem triangleSidePoint1_injective : Function.Injective (triangleSidePoint1 (F := F)) := by
  intro a b hab; rw [triangleSidePoint1_def, triangleSidePoint1_def,
    Projectivization.mk_eq_mk_iff'] at hab
  rcases hab with ⟨c, hc⟩; have h1 : c = 1 := by simpa using congr_fun hc 1
  subst h1; simpa using (congr_fun hc 2).symm
theorem triangleSidePoint2_injective : Function.Injective (triangleSidePoint2 (F := F)) := by
  intro a b hab; rw [triangleSidePoint2_def, triangleSidePoint2_def,
    Projectivization.mk_eq_mk_iff'] at hab
  rcases hab with ⟨c, hc⟩; have h2 : c = 1 := by simpa using congr_fun hc 2
  subst h2; simpa using (congr_fun hc 0).symm
theorem triangleSidePoint3_injective : Function.Injective (triangleSidePoint3 (F := F)) := by
  intro a b hab; rw [triangleSidePoint3_def, triangleSidePoint3_def,
    Projectivization.mk_eq_mk_iff'] at hab
  rcases hab with ⟨c, hc⟩; have h0 : c = 1 := by simpa using congr_fun hc 0
  subst h0; simpa using (congr_fun hc 1).symm

theorem triangleSidePoint1_mem_fundamentalLine23 (s₁ : F) :
    triangleSidePoint1 s₁ ∈ fundamentalLine23 F := by
  rw [mem_fundamentalLine23_iff, triangleSidePoint1_def, rep_mk_eq_zero_iff']; simp
theorem triangleSidePoint2_mem_fundamentalLine31 (s₂ : F) :
    triangleSidePoint2 s₂ ∈ fundamentalLine31 F := by
  rw [mem_fundamentalLine31_iff, triangleSidePoint2_def, rep_mk_eq_zero_iff']; simp
theorem triangleSidePoint3_mem_fundamentalLine12 (s₃ : F) :
    triangleSidePoint3 s₃ ∈ fundamentalLine12 F := by
  rw [mem_fundamentalLine12_iff, triangleSidePoint3_def, rep_mk_eq_zero_iff']; simp

theorem triangleSidePoint1_notMem_fundamentalPointSet {s₁ : F} (hs₁ : s₁ ≠ 0) :
    triangleSidePoint1 s₁ ∉ fundamentalPointSet F 3 := by
  rw [mem_fundamentalPointSet_three_iff, eq_fundamentalPoint_zero_iff,
    eq_fundamentalPoint_one_iff, eq_fundamentalPoint_two_iff, triangleSidePoint1_def]
  simp [rep_mk_eq_zero_iff', hs₁]
theorem triangleSidePoint2_notMem_fundamentalPointSet {s₂ : F} (hs₂ : s₂ ≠ 0) :
    triangleSidePoint2 s₂ ∉ fundamentalPointSet F 3 := by
  rw [mem_fundamentalPointSet_three_iff, eq_fundamentalPoint_zero_iff,
    eq_fundamentalPoint_one_iff, eq_fundamentalPoint_two_iff, triangleSidePoint2_def]
  simp [rep_mk_eq_zero_iff', hs₂]
theorem triangleSidePoint3_notMem_fundamentalPointSet {s₃ : F} (hs₃ : s₃ ≠ 0) :
    triangleSidePoint3 s₃ ∉ fundamentalPointSet F 3 := by
  rw [mem_fundamentalPointSet_three_iff, eq_fundamentalPoint_zero_iff,
    eq_fundamentalPoint_one_iff, eq_fundamentalPoint_two_iff, triangleSidePoint3_def]
  simp [rep_mk_eq_zero_iff', hs₃]
end DivisionRingLemmas

section CriterionAndSubgroups
variable {F : Type*} [Field F]

theorem det_triangleMatrix (s₁ s₂ s₃ : F) :
    Matrix.det (![![0, 1, -s₁], ![-s₂, 0, 1], ![1, -s₃, 0]] : Matrix (Fin 3) (Fin 3) F) =
      1 - s₁ * s₂ * s₃ := by
  let M : Matrix (Fin 3) (Fin 3) F := ![![0, 1, -s₁], ![-s₂, 0, 1], ![1, -s₃, 0]]
  change Matrix.det M = 1 - s₁ * s₂ * s₃
  rw [Matrix.det_fin_three]; simp [M]; ring

theorem projectiveSpan_triangleSidePoints_eq_univ_iff {s₁ s₂ s₃ : F} :
    projectiveSpan
        ({triangleSidePoint3 s₃, triangleSidePoint1 s₁, triangleSidePoint2 s₂} : Set (PG 3 F)) =
      Set.univ ↔ s₁ * s₂ * s₃ ≠ 1 := by
  refine ⟨mul_ne_one_of_projectiveSpan_triangleSidePoints_eq_univ, fun hmul ↦ ?_⟩
  have hdet : 1 - s₁ * s₂ * s₃ ≠ 0 := sub_ne_zero.mpr hmul.symm
  ext P; simp only [mem_projectiveSpan_iff, Set.mem_univ, iff_true]
  let d := 1 - s₁ * s₂ * s₃
  let c₁ := (P.rep 1 + s₃ * P.rep 0 + s₂ * s₃ * P.rep 2) / d
  let c₂ := (P.rep 2 + s₁ * P.rep 1 + s₁ * s₃ * P.rep 0) / d
  let c₃ := (P.rep 0 + s₂ * P.rep 2 + s₁ * s₂ * P.rep 1) / d
  have hcomb : P.rep = c₃ • (![1, -s₃, 0] : Fin 3 → F) +
      (c₁ • (![0, 1, -s₁] : Fin 3 → F) + c₂ • (![-s₂, 0, 1] : Fin 3 → F)) := by
    ext i; fin_cases i
    · change P.rep 0 = c₃ * 1 + (c₁ * 0 + c₂ * -s₂)
      rw [show c₃ * 1 + (c₁ * 0 + c₂ * -s₂) = P.rep 0 * d / d by
        dsimp [c₁, c₂, c₃, d]; ring, mul_div_cancel_right₀ _ hdet]
    · change P.rep 1 = c₃ * -s₃ + (c₁ * 1 + c₂ * 0)
      rw [show c₃ * -s₃ + (c₁ * 1 + c₂ * 0) = P.rep 1 * d / d by
        dsimp [c₁, c₂, c₃, d]; ring, mul_div_cancel_right₀ _ hdet]
    · change P.rep 2 = c₃ * 0 + (c₁ * -s₁ + c₂ * 1)
      rw [show c₃ * 0 + (c₁ * -s₁ + c₂ * 1) = P.rep 2 * d / d by
        dsimp [c₁, c₂, c₃, d]; ring, mul_div_cancel_right₀ _ hdet]
  rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
  have hmem {Q : PG 3 F} (hQ : Q ∈ ({triangleSidePoint3 s₃, triangleSidePoint1 s₁,
      triangleSidePoint2 s₂} : Set (PG 3 F))) :
      Q.submodule ≤ ⨆ R ∈ ({triangleSidePoint3 s₃, triangleSidePoint1 s₁,
        triangleSidePoint2 s₂} : Set (PG 3 F)), R.submodule := le_biSup _ hQ
  have h3 : (![1, -s₃, 0] : Fin 3 → F) ∈ _ := hmem (Or.inl rfl)
    (by rw [submodule_triangleSidePoint3]; exact Submodule.subset_span rfl)
  have h1 : (![0, 1, -s₁] : Fin 3 → F) ∈ _ := hmem (Or.inr (Or.inl rfl))
    (by rw [submodule_triangleSidePoint1]; exact Submodule.subset_span rfl)
  have h2 : (![-s₂, 0, 1] : Fin 3 → F) ∈ _ := hmem (Or.inr (Or.inr rfl))
    (by rw [submodule_triangleSidePoint2]; exact Submodule.subset_span rfl)
  exact hcomb ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ h3)
    (Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))

theorem isBalancedQuasiArcPartition_projectiveTriangle
    {S₁ S₂ S₃ : Finset F} {x : ℕ}
    (h0₁ : (0 : F) ∉ S₁) (h0₂ : (0 : F) ∉ S₂) (h0₃ : (0 : F) ∉ S₃)
    (hc₁ : S₁.card = x) (hc₂ : S₂.card = x) (hc₃ : S₃.card = x)
    (hmul : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, ∀ s₃ ∈ S₃, s₁ * s₂ * s₃ ≠ 1) [DecidableEq (PG 3 F)] :
    IsBalancedQuasiArcPartition (projectiveTriangle S₁ S₂ S₃)
      (S₃.image triangleSidePoint3) (S₁.image triangleSidePoint1)
      (S₂.image triangleSidePoint2) x := by
  refine isBalancedQuasiArcPartition_iff_span_eq_univ.mpr
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast [coe_projectiveTriangle]; ac_rfl
  · refine Set.disjoint_right.mpr fun P hP ↦ ?_
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hP) with ⟨s₃, hs₃, rfl⟩
    exact triangleSidePoint3_notMem_fundamentalPointSet (fun h ↦ h0₃ (h ▸ hs₃))
  · refine Set.disjoint_right.mpr fun P hP ↦ ?_
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hP) with ⟨s₁, hs₁, rfl⟩
    exact triangleSidePoint1_notMem_fundamentalPointSet (fun h ↦ h0₁ (h ▸ hs₁))
  · refine Set.disjoint_right.mpr fun P hP ↦ ?_
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hP) with ⟨s₂, hs₂, rfl⟩
    exact triangleSidePoint2_notMem_fundamentalPointSet (fun h ↦ h0₂ (h ▸ hs₂))
  · rw [Finset.card_image_of_injective _ triangleSidePoint3_injective, hc₃]
  · rw [Finset.card_image_of_injective _ triangleSidePoint1_injective, hc₁]
  · rw [Finset.card_image_of_injective _ triangleSidePoint2_injective, hc₂]
  · rw [Finset.coe_image]
    rintro _ ⟨s₃, _, rfl⟩; exact triangleSidePoint3_mem_fundamentalLine12 s₃
  · rw [Finset.coe_image]
    rintro _ ⟨s₁, _, rfl⟩; exact triangleSidePoint1_mem_fundamentalLine23 s₁
  · rw [Finset.coe_image]
    rintro _ ⟨s₂, _, rfl⟩; exact triangleSidePoint2_mem_fundamentalLine31 s₂
  · intro P₁ hP₁ P₂ hP₂ P₃ hP₃
    simp only [Finset.mem_image] at hP₁ hP₂ hP₃
    rcases hP₁ with ⟨s₃, hs₃, rfl⟩
    rcases hP₂ with ⟨s₁, hs₁, rfl⟩
    rcases hP₃ with ⟨s₂, hs₂, rfl⟩
    exact projectiveSpan_triangleSidePoints_eq_univ_iff.mpr (hmul s₁ hs₁ s₂ hs₂ s₃ hs₃)

theorem isBalancedQuasiArc_projectiveTriangle {S₁ S₂ S₃ : Finset F} {x : ℕ}
    (h0₁ : (0 : F) ∉ S₁) (h0₂ : (0 : F) ∉ S₂) (h0₃ : (0 : F) ∉ S₃)
    (hc₁ : S₁.card = x) (hc₂ : S₂.card = x) (hc₃ : S₃.card = x)
    (hmul : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, ∀ s₃ ∈ S₃, s₁ * s₂ * s₃ ≠ 1) :
    IsBalancedQuasiArc (projectiveTriangle S₁ S₂ S₃) x := by
  classical
  exact (isBalancedQuasiArc_def _ _).mpr ⟨_, _, _,
    isBalancedQuasiArcPartition_projectiveTriangle h0₁ h0₂ h0₃ hc₁ hc₂ hc₃ hmul⟩

/-- Finset of elements of a finite field belonging to a subgroup $H \le F^\times$. -/
noncomputable def subgroupFinset [Fintype F] (H : Subgroup Fˣ) : Finset F := by
  classical exact Finset.univ.filter (fun a : F ↦ ∃ u : Fˣ, (u : F) = a ∧ u ∈ H)
theorem subgroupFinset_def [Fintype F] (H : Subgroup Fˣ) [DecidablePred fun a : F ↦
    ∃ u : Fˣ, (u : F) = a ∧ u ∈ H] :
    subgroupFinset H = Finset.univ.filter (fun a : F ↦ ∃ u : Fˣ, (u : F) = a ∧ u ∈ H) := by
  unfold subgroupFinset; convert rfl
@[simp] theorem mem_subgroupFinset_iff [Fintype F] (H : Subgroup Fˣ) {a : F} :
    a ∈ subgroupFinset H ↔ ∃ u : Fˣ, (u : F) = a ∧ u ∈ H := by
  classical rw [subgroupFinset_def, Finset.mem_filter]; simp

/-- Finset of nonzero elements of a finite field not belonging to a subgroup $H \le F^\times$. -/
noncomputable def subgroupComplFinset [Fintype F] (H : Subgroup Fˣ) : Finset F := by
  classical exact Finset.univ.filter (fun a : F ↦ ∃ u : Fˣ, (u : F) = a ∧ u ∉ H)
theorem subgroupComplFinset_def [Fintype F] (H : Subgroup Fˣ) [DecidablePred fun a : F ↦
    ∃ u : Fˣ, (u : F) = a ∧ u ∉ H] :
    subgroupComplFinset H = Finset.univ.filter (fun a : F ↦ ∃ u : Fˣ, (u : F) = a ∧ u ∉ H) := by
  unfold subgroupComplFinset; convert rfl
@[simp] theorem mem_subgroupComplFinset_iff [Fintype F] (H : Subgroup Fˣ) {a : F} :
    a ∈ subgroupComplFinset H ↔ ∃ u : Fˣ, (u : F) = a ∧ u ∉ H := by
  classical rw [subgroupComplFinset_def, Finset.mem_filter]; simp

theorem isBalancedQuasiArc_projectiveTriangle_of_subgroup (H : Subgroup Fˣ)
    {S S' : Finset F} {x : ℕ}
    (hS : ∀ a ∈ S, ∃ u ∈ H, (u : F) = a)
    (hS' : ∀ b ∈ S', ∃ u : Fˣ, u ∉ H ∧ (u : F) = b)
    (hcS : S.card = x) (hcS' : S'.card = x) :
    IsBalancedQuasiArc (projectiveTriangle S S S') x := by
  refine isBalancedQuasiArc_projectiveTriangle ?_ ?_ ?_ hcS hcS hcS' ?_
  · intro h0; rcases hS 0 h0 with ⟨u, -, hu⟩; exact u.ne_zero hu
  · intro h0; rcases hS 0 h0 with ⟨u, -, hu⟩; exact u.ne_zero hu
  · intro h0; rcases hS' 0 h0 with ⟨u, -, hu⟩; exact u.ne_zero hu
  · intro s₁ hs₁ s₂ hs₂ s₃ hs₃ hmul
    rcases hS s₁ hs₁ with ⟨u₁, hu₁, rfl⟩
    rcases hS s₂ hs₂ with ⟨u₂, hu₂, rfl⟩
    rcases hS' s₃ hs₃ with ⟨u₃, hu₃, rfl⟩
    have hu : u₁ * u₂ * u₃ = 1 := Units.ext (by simpa using hmul)
    have hinv : u₃ = (u₁ * u₂)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hu)
    exact hu₃ (hinv ▸ H.inv_mem (H.mul_mem hu₁ hu₂))

theorem isBalancedQuasiArc_projectiveTriangle_subgroupFinset [Fintype F]
    (H : Subgroup Fˣ) {S' : Finset F} {x : ℕ}
    (hH : (subgroupFinset H).card = x) (hS'sub : S' ⊆ subgroupComplFinset H)
    (hcS' : S'.card = x) :
    IsBalancedQuasiArc (projectiveTriangle (subgroupFinset H) (subgroupFinset H) S') x :=
  isBalancedQuasiArc_projectiveTriangle_of_subgroup H
    (fun _ ha ↦ let ⟨u, hua, huH⟩ := (mem_subgroupFinset_iff H).mp ha; ⟨u, huH, hua⟩)
    (fun _ hb ↦ let ⟨u, hub, huH⟩ := (mem_subgroupComplFinset_iff H).mp (hS'sub hb)
      ⟨u, huH, hub⟩)
    hH hcS'

end CriterionAndSubgroups

section SquaresConstruction
variable (F : Type*)

/-- The subgroup of squares in the unit group $F^\times$. -/
def unitSquaresSubgroup [CommGroupWithZero F] : Subgroup Fˣ where
  carrier := {u | IsSquare u}
  mul_mem' := IsSquare.mul
  one_mem' := IsSquare.one
  inv_mem' := fun ⟨w, hw⟩ ↦ ⟨w⁻¹, by rw [hw, mul_inv_rev]⟩

@[simp] theorem mem_unitSquaresSubgroup_iff [CommGroupWithZero F] {u : Fˣ} :
    u ∈ unitSquaresSubgroup F ↔ IsSquare u := Iff.rfl

/-- The finset of nonzero squares in a finite field $F$. -/
noncomputable def nonzeroSquares [Field F] [Fintype F] : Finset F := by
  classical exact Finset.univ.filter (fun a : F ↦ a ≠ 0 ∧ IsSquare a)
theorem nonzeroSquares_def [Field F] [Fintype F]
    [DecidablePred fun a : F ↦ a ≠ 0 ∧ IsSquare a] :
    nonzeroSquares F = Finset.univ.filter (fun a : F ↦ a ≠ 0 ∧ IsSquare a) := by
  unfold nonzeroSquares; convert rfl
@[simp] theorem mem_nonzeroSquares_iff [Field F] [Fintype F] {a : F} :
    a ∈ nonzeroSquares F ↔ a ≠ 0 ∧ IsSquare a := by
  classical rw [nonzeroSquares_def, Finset.mem_filter]; simp

/-- The finset of non-squares in a finite field $F$ (necessarily nonzero). -/
noncomputable def nonSquares [Field F] [Fintype F] : Finset F := by
  classical exact Finset.univ.filter (fun a : F ↦ ¬IsSquare a)
theorem nonSquares_def [Field F] [Fintype F] [DecidablePred fun a : F ↦ ¬IsSquare a] :
    nonSquares F = Finset.univ.filter (fun a : F ↦ ¬IsSquare a) := by
  unfold nonSquares; convert rfl
@[simp] theorem mem_nonSquares_iff [Field F] [Fintype F] {a : F} :
    a ∈ nonSquares F ↔ ¬IsSquare a := by
  classical rw [nonSquares_def, Finset.mem_filter]; simp

variable {F}

private lemma isSquare_unit_iff_val [CommGroupWithZero F] {u : Fˣ} :
    IsSquare u ↔ IsSquare (u : F) := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, by simp [hw]⟩, fun ⟨r, hr⟩ ↦ ?_⟩
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  exact ⟨Units.mk0 r hr0, Units.ext (by simp [hr])⟩

theorem nonzeroSquares_eq_subgroupFinset [Field F] [Fintype F] :
    nonzeroSquares F = subgroupFinset (unitSquaresSubgroup F) := by
  ext a; simp only [mem_nonzeroSquares_iff, mem_subgroupFinset_iff, mem_unitSquaresSubgroup_iff]
  refine ⟨fun ⟨ha, hsq⟩ ↦ ⟨Units.mk0 a ha, rfl, isSquare_unit_iff_val.mpr hsq⟩,
    fun ⟨u, hua, hu⟩ ↦ hua ▸ ⟨u.ne_zero, isSquare_unit_iff_val.mp hu⟩⟩

theorem nonSquares_eq_subgroupComplFinset [Field F] [Fintype F] :
    nonSquares F = subgroupComplFinset (unitSquaresSubgroup F) := by
  ext a; simp only [mem_nonSquares_iff, mem_subgroupComplFinset_iff, mem_unitSquaresSubgroup_iff]
  refine ⟨fun hnot ↦ ?_, fun ⟨u, hua, hnot⟩ ↦ hua ▸ mt isSquare_unit_iff_val.mpr hnot⟩
  have ha : a ≠ 0 := by rintro rfl; exact hnot IsSquare.zero
  exact ⟨Units.mk0 a ha, rfl, mt isSquare_unit_iff_val.mp hnot⟩

private lemma ringChar_ne_two_of_odd_card [Field F] [Fintype F] (hodd : Odd (Fintype.card F)) :
    ringChar F ≠ 2 := by
  intro h2; have hev := FiniteField.even_card_of_char_two h2
  obtain ⟨k, hk⟩ := hodd; omega

private lemma isSquare_mul_nonsquare_of_odd [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {a b : F} (ha : ¬IsSquare a) (hb : ¬IsSquare b) :
    IsSquare (a * b) := by
  have hchar := ringChar_ne_two_of_odd_card hodd
  have ha0 : a ≠ 0 := by rintro rfl; exact ha IsSquare.zero
  have hb0 : b ≠ 0 := by rintro rfl; exact hb IsSquare.zero
  have hpa : a ^ (Fintype.card F / 2) = -1 :=
    (FiniteField.pow_dichotomy hchar ha0).resolve_left
      ((FiniteField.isSquare_iff hchar ha0).not.mp ha)
  have hpb : b ^ (Fintype.card F / 2) = -1 :=
    (FiniteField.pow_dichotomy hchar hb0).resolve_left
      ((FiniteField.isSquare_iff hchar hb0).not.mp hb)
  refine (FiniteField.isSquare_iff hchar (mul_ne_zero ha0 hb0)).mpr ?_
  rw [mul_pow, hpa, hpb, neg_one_mul, neg_neg]

theorem card_nonzeroSquares_eq_card_nonSquares [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : (nonzeroSquares F).card = (nonSquares F).card := by
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare (ringChar_ne_two_of_odd_card hodd)
  have hb0 : b ≠ 0 := by rintro rfl; exact hb IsSquare.zero
  refine Finset.card_bij (fun a _ ↦ b * a) ?_ ?_ ?_
  · intro a ha; rw [mem_nonzeroSquares_iff] at ha; rw [mem_nonSquares_iff]
    intro hsq; refine hb ?_
    have hinv : IsSquare (a⁻¹) := by rcases ha.2 with ⟨r, rfl⟩; exact ⟨r⁻¹, by ring⟩
    simpa [mul_assoc, mul_inv_cancel₀ ha.1] using hsq.mul hinv
  · intro _ _ _ _ hEq; exact mul_left_cancel₀ hb0 hEq
  · intro c hc; rw [mem_nonSquares_iff] at hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hc IsSquare.zero
    refine ⟨b⁻¹ * c, ?_, by rw [← mul_assoc, mul_inv_cancel₀ hb0, one_mul]⟩
    rw [mem_nonzeroSquares_iff]
    refine ⟨mul_ne_zero (inv_ne_zero hb0) hc0, ?_⟩
    have hbinv : ¬IsSquare (b⁻¹) := fun ⟨r, hr⟩ ↦ hb ⟨r⁻¹, by
      have h1 := congr_arg Inv.inv hr; simpa [inv_inv, mul_inv] using h1⟩
    exact isSquare_mul_nonsquare_of_odd hodd hbinv hc

theorem card_nonzeroSquares [Field F] [Fintype F] (hodd : Odd (Fintype.card F)) :
    (nonzeroSquares F).card = (Fintype.card F - 1) / 2 := by
  classical
  have hunion : nonzeroSquares F ∪ nonSquares F = Finset.univ.erase (0 : F) := by
    ext a; simp only [Finset.mem_union, mem_nonzeroSquares_iff, mem_nonSquares_iff,
      Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨?_, fun ha ↦ by by_cases hsq : IsSquare a <;> simp [ha, hsq]⟩
    rintro (⟨ha, _⟩ | hnot)
    · exact ha
    · rintro rfl; exact hnot IsSquare.zero
  have hdisj : Disjoint (nonzeroSquares F) (nonSquares F) :=
    Finset.disjoint_left.mpr fun a h1 h2 ↦
      (mem_nonSquares_iff F).mp h2 ((mem_nonzeroSquares_iff F).mp h1).2
  have hcard := congr_arg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, ← card_nonzeroSquares_eq_card_nonSquares hodd,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ] at hcard
  omega

theorem card_nonSquares [Field F] [Fintype F] (hodd : Odd (Fintype.card F)) :
    (nonSquares F).card = (Fintype.card F - 1) / 2 :=
  (card_nonzeroSquares_eq_card_nonSquares hodd).symm.trans (card_nonzeroSquares hodd)

theorem isBalancedQuasiArcPartition_projectiveTriangle_squares [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) [DecidableEq (PG 3 F)] :
    IsBalancedQuasiArcPartition
      (projectiveTriangle (nonzeroSquares F) (nonzeroSquares F) (nonSquares F))
      ((nonSquares F).image triangleSidePoint3)
      ((nonzeroSquares F).image triangleSidePoint1)
      ((nonzeroSquares F).image triangleSidePoint2)
      ((Fintype.card F - 1) / 2) := by
  refine isBalancedQuasiArcPartition_projectiveTriangle
    (fun h ↦ ((mem_nonzeroSquares_iff F).mp h).1 rfl)
    (fun h ↦ ((mem_nonzeroSquares_iff F).mp h).1 rfl)
    (fun h ↦ (mem_nonSquares_iff F).mp h IsSquare.zero)
    (card_nonzeroSquares hodd) (card_nonzeroSquares hodd) (card_nonSquares hodd)
    fun s₁ hs₁ s₂ hs₂ s₃ hs₃ hmul ↦ ?_
  have hs₁' := ((mem_nonzeroSquares_iff F).mp hs₁)
  have hs₂' := ((mem_nonzeroSquares_iff F).mp hs₂)
  have hs₃' := (mem_nonSquares_iff F).mp hs₃
  refine hs₃' ?_
  have hs3 : s₃ = (s₁ * s₂)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hmul)
  rcases hs₁'.2.mul hs₂'.2 with ⟨r, hr⟩
  exact hs3 ▸ ⟨r⁻¹, by rw [hr, mul_inv]⟩

theorem isBalancedQuasiArc_projectiveTriangle_squares [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) :
    IsBalancedQuasiArc
      (projectiveTriangle (nonzeroSquares F) (nonzeroSquares F) (nonSquares F))
      ((Fintype.card F - 1) / 2) := by
  classical
  exact (isBalancedQuasiArc_def _ _).mpr
    ⟨_, _, _, isBalancedQuasiArcPartition_projectiveTriangle_squares hodd⟩

end SquaresConstruction

section Examples
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Balanced quasi-arc of weight $2$ in $\mathrm{PG}(2, 5)$ from the squares/non-squares
projective triangle. -/
noncomputable def exampleQuasiArcQ5 : Finset (PG 3 (ZMod 5)) :=
  projectiveTriangle (nonzeroSquares (ZMod 5)) (nonzeroSquares (ZMod 5)) (nonSquares (ZMod 5))

theorem exampleQuasiArcQ5_def : exampleQuasiArcQ5 = projectiveTriangle
    (nonzeroSquares (ZMod 5)) (nonzeroSquares (ZMod 5)) (nonSquares (ZMod 5)) := by
  unfold exampleQuasiArcQ5; rfl

private lemma zmod5_cases (a : ZMod 5) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem nonzeroSquares_zmod_five : nonzeroSquares (ZMod 5) = {1, 4} := by
  ext a; simp only [mem_nonzeroSquares_iff, Finset.mem_insert, Finset.mem_singleton]
  have h1 : (1 : ZMod 5) ≠ 0 ∧ IsSquare (1 : ZMod 5) := ⟨by decide, ⟨1, by decide⟩⟩
  have h4 : (4 : ZMod 5) ≠ 0 ∧ IsSquare (4 : ZMod 5) := ⟨by decide, ⟨2, by decide⟩⟩
  have h2 : ¬IsSquare (2 : ZMod 5) := fun ⟨r, hr⟩ ↦ by fin_cases r <;> revert hr <;> decide
  have h3 : ¬IsSquare (3 : ZMod 5) := fun ⟨r, hr⟩ ↦ by fin_cases r <;> revert hr <;> decide
  rcases zmod5_cases a with (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨fun h ↦ (h.1 rfl).elim, by decide⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h1⟩
  · exact ⟨fun h ↦ (h2 h.2).elim, by decide⟩
  · exact ⟨fun h ↦ (h3 h.2).elim, by decide⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ h4⟩

theorem nonSquares_zmod_five : nonSquares (ZMod 5) = {2, 3} := by
  ext a; simp only [mem_nonSquares_iff, Finset.mem_insert, Finset.mem_singleton]
  have h2 : ¬IsSquare (2 : ZMod 5) := fun ⟨r, hr⟩ ↦ by fin_cases r <;> revert hr <;> decide
  have h3 : ¬IsSquare (3 : ZMod 5) := fun ⟨r, hr⟩ ↦ by fin_cases r <;> revert hr <;> decide
  rcases zmod5_cases a with (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨fun h ↦ (h IsSquare.zero).elim, by decide⟩
  · exact ⟨fun h ↦ (h ⟨1, by decide⟩).elim, by decide⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h2⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ h3⟩
  · exact ⟨fun h ↦ (h ⟨2, by decide⟩).elim, by decide⟩

theorem isBalancedQuasiArc_exampleQuasiArcQ5 : IsBalancedQuasiArc exampleQuasiArcQ5 2 := by
  rw [exampleQuasiArcQ5_def]
  have h := isBalancedQuasiArc_projectiveTriangle_squares (F := ZMod 5) (by decide)
  simpa using h

theorem image_triangleSidePoint1_nonzeroSquares_zmod_five :
    triangleSidePoint1 '' (nonzeroSquares (ZMod 5) : Set (ZMod 5)) =
      {Projectivization.mk (ZMod 5) ![0, 1, 4] (by intro h; simpa using congr_fun h 1),
       Projectivization.mk (ZMod 5) ![0, 1, 1] (by intro h; simpa using congr_fun h 1)} := by
  rw [nonzeroSquares_zmod_five, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, triangleSidePoint1_def, triangleSidePoint1_def]
  have h1 : Projectivization.mk (ZMod 5) ![0, 1, -(1 : ZMod 5)]
      (by intro h; simpa using congr_fun h 1) =
      Projectivization.mk (ZMod 5) ![0, 1, 4] (by intro h; simpa using congr_fun h 1) := by
    congr 1
  have h2 : Projectivization.mk (ZMod 5) ![0, 1, -(4 : ZMod 5)]
      (by intro h; simpa using congr_fun h 1) =
      Projectivization.mk (ZMod 5) ![0, 1, 1] (by intro h; simpa using congr_fun h 1) := by
    congr 1
  rw [h1, h2]

theorem image_triangleSidePoint2_nonzeroSquares_zmod_five :
    triangleSidePoint2 '' (nonzeroSquares (ZMod 5) : Set (ZMod 5)) =
      {Projectivization.mk (ZMod 5) ![4, 0, 1] (by intro h; simpa using congr_fun h 2),
       Projectivization.mk (ZMod 5) ![1, 0, 1] (by intro h; simpa using congr_fun h 2)} := by
  rw [nonzeroSquares_zmod_five, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, triangleSidePoint2_def, triangleSidePoint2_def]
  have h1 : Projectivization.mk (ZMod 5) ![-(1 : ZMod 5), 0, 1]
      (by intro h; simpa using congr_fun h 2) =
      Projectivization.mk (ZMod 5) ![4, 0, 1] (by intro h; simpa using congr_fun h 2) := by
    congr 1
  have h2 : Projectivization.mk (ZMod 5) ![-(4 : ZMod 5), 0, 1]
      (by intro h; simpa using congr_fun h 2) =
      Projectivization.mk (ZMod 5) ![1, 0, 1] (by intro h; simpa using congr_fun h 2) := by
    congr 1
  rw [h1, h2]

theorem image_triangleSidePoint3_nonSquares_zmod_five :
    triangleSidePoint3 '' (nonSquares (ZMod 5) : Set (ZMod 5)) =
      {Projectivization.mk (ZMod 5) ![1, 3, 0] (by intro h; simpa using congr_fun h 0),
       Projectivization.mk (ZMod 5) ![1, 2, 0] (by intro h; simpa using congr_fun h 0)} := by
  rw [nonSquares_zmod_five, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, triangleSidePoint3_def, triangleSidePoint3_def]
  have h1 : Projectivization.mk (ZMod 5) ![1, -(2 : ZMod 5), 0]
      (by intro h; simpa using congr_fun h 0) =
      Projectivization.mk (ZMod 5) ![1, 3, 0] (by intro h; simpa using congr_fun h 0) := by
    congr 1
  have h2 : Projectivization.mk (ZMod 5) ![1, -(3 : ZMod 5), 0]
      (by intro h; simpa using congr_fun h 0) =
      Projectivization.mk (ZMod 5) ![1, 2, 0] (by intro h; simpa using congr_fun h 0) := by
    congr 1
  rw [h1, h2]

theorem card_gf4 : Nat.card (GaloisField 2 2) = 4 := by
  have h := GaloisField.card 2 (n := 2) (by decide)
  norm_num at h; exact h

theorem exists_gf4Alpha :
    ∃ α : GaloisField 2 2, α ≠ 0 ∧ α ≠ 1 ∧ α ^ 2 + α + 1 = 0 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, card_gf4]
  have hlt : ({0, 1} : Finset (GaloisField 2 2)).card <
      (Finset.univ : Finset (GaloisField 2 2)).card := by
    rw [Finset.card_univ, hcard4]
    exact (Finset.card_insert_le _ _).trans_lt (by norm_num)
  obtain ⟨α, hmem⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
    absurd (Finset.card_le_card hsub) (not_le_of_gt hlt)
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
  rcases hmem with ⟨_, h0, h1⟩
  have hpow4 : α ^ 4 = α := by
    have h := FiniteField.pow_card α; rwa [hcard4] at h
  have hmul : (α - 1) * (α ^ 2 + α + 1) = 0 := by
    have h3 : α ^ 3 = 1 := mul_right_cancel₀ h0 (by simpa [pow_succ, one_mul] using hpow4)
    calc (α - 1) * (α ^ 2 + α + 1) = α ^ 3 - 1 := by ring
      _ = 0 := by rw [h3, sub_self]
  exact ⟨α, h0, h1, (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h1)⟩

/-- Chosen root $\alpha \in \mathbb{F}_4 \setminus \{0, 1\}$ of $X^2 + X + 1$ in
`GaloisField 2 2`. -/
noncomputable def gf4Alpha : GaloisField 2 2 := Classical.choose exists_gf4Alpha

theorem gf4Alpha_def : gf4Alpha = Classical.choose exists_gf4Alpha := by
  unfold gf4Alpha; rfl
theorem gf4Alpha_ne_zero : gf4Alpha ≠ 0 := by
  rw [gf4Alpha_def]; exact (Classical.choose_spec exists_gf4Alpha).1
theorem gf4Alpha_ne_one : gf4Alpha ≠ 1 := by
  rw [gf4Alpha_def]; exact (Classical.choose_spec exists_gf4Alpha).2.1
theorem gf4Alpha_sq_add_add_one : gf4Alpha ^ 2 + gf4Alpha + 1 = 0 := by
  rw [gf4Alpha_def]; exact (Classical.choose_spec exists_gf4Alpha).2.2

theorem gf4_univ :
    (Set.univ : Set (GaloisField 2 2)) = {0, 1, gf4Alpha, gf4Alpha + 1} := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, card_gf4]
  have hne : gf4Alpha + 1 ≠ 0 ∧ gf4Alpha + 1 ≠ 1 ∧ gf4Alpha + 1 ≠ gf4Alpha := by
    refine ⟨fun h ↦ gf4Alpha_ne_one ?_, fun h ↦ gf4Alpha_ne_zero ?_,
      fun h ↦ (one_ne_zero : (1 : GaloisField 2 2) ≠ 0) ?_⟩
    · simpa [CharTwo.add_eq_zero] using h
    · simpa using congr_arg (· + (1 : GaloisField 2 2)) h
    · simpa using congr_arg (· + gf4Alpha) h
  have hfin : (Finset.univ : Finset (GaloisField 2 2)) = {0, 1, gf4Alpha, gf4Alpha + 1} :=
    (Finset.eq_of_subset_of_card_le (fun _ _ ↦ Finset.mem_univ _) (by
      rw [Finset.card_univ, hcard4,
        Finset.card_insert_of_notMem (by simp [gf4Alpha_ne_zero.symm, hne.1.symm]),
        Finset.card_insert_of_notMem (by simp [gf4Alpha_ne_one.symm, hne.2.1.symm]),
        Finset.card_pair hne.2.2.symm])).symm
  simpa only [Finset.coe_univ, Finset.coe_insert, Finset.coe_singleton] using
    congr_arg (fun s : Finset (GaloisField 2 2) ↦ (s : Set (GaloisField 2 2))) hfin

/-- Balanced quasi-arc of weight $1$ in $\mathrm{PG}(2, 4)$ from Example 3.8(ii). -/
noncomputable def exampleQuasiArcQ4 : Finset (PG 3 (GaloisField 2 2)) :=
  projectiveTriangle ({1} : Finset (GaloisField 2 2)) ({1}) ({gf4Alpha})

theorem exampleQuasiArcQ4_def : exampleQuasiArcQ4 =
    projectiveTriangle ({1} : Finset (GaloisField 2 2)) ({1}) ({gf4Alpha}) := by
  unfold exampleQuasiArcQ4; rfl

theorem isBalancedQuasiArc_exampleQuasiArcQ4 : IsBalancedQuasiArc exampleQuasiArcQ4 1 := by
  rw [exampleQuasiArcQ4_def]
  refine isBalancedQuasiArc_projectiveTriangle_of_subgroup (⊥ : Subgroup (GaloisField 2 2)ˣ)
    (fun a ha ↦ ⟨1, Subgroup.one_mem _, by simpa using (Finset.mem_singleton.mp ha).symm⟩)
    (fun b hb ↦ ⟨Units.mk0 gf4Alpha gf4Alpha_ne_zero, fun h1 ↦ gf4Alpha_ne_one ?_,
      by simpa using (Finset.mem_singleton.mp hb).symm⟩)
    (Finset.card_singleton 1) (Finset.card_singleton gf4Alpha)
  simpa using congr_arg Units.val (Subgroup.mem_bot.mp h1)

theorem triangleSidePoint1_one_gf4 : triangleSidePoint1 (1 : GaloisField 2 2) =
    Projectivization.mk (GaloisField 2 2) ![0, 1, 1] (by intro h; simpa using congr_fun h 1) := by
  rw [triangleSidePoint1_def]; congr 1; ext i; fin_cases i <;> simp [CharTwo.neg_eq]
theorem triangleSidePoint2_one_gf4 : triangleSidePoint2 (1 : GaloisField 2 2) =
    Projectivization.mk (GaloisField 2 2) ![1, 0, 1] (by intro h; simpa using congr_fun h 2) := by
  rw [triangleSidePoint2_def]; congr 1; ext i; fin_cases i <;> simp [CharTwo.neg_eq]
theorem triangleSidePoint3_gf4Alpha : triangleSidePoint3 gf4Alpha =
    Projectivization.mk (GaloisField 2 2) ![1, gf4Alpha, 0]
      (by intro h; simpa using congr_fun h 0) := by
  rw [triangleSidePoint3_def]; congr 1; ext i; fin_cases i <;> simp [CharTwo.neg_eq]
end Examples

section SubsetExistence
variable {F : Type*} [Field F]

theorem exists_isBalancedQuasiArc_of_le [Fintype F]
    (hodd : Odd (Fintype.card F)) {x : ℕ} (hx : x ≤ (Fintype.card F - 1) / 2) :
    ∃ G : Finset (PG 3 F), IsBalancedQuasiArc G x :=
  let ⟨G', _, hG'⟩ := (isBalancedQuasiArc_projectiveTriangle_squares hodd).exists_subset_of_le hx
  ⟨G', hG'⟩

theorem exists_pos_isBalancedQuasiArc_of_le [Fintype F]
    (hodd : Odd (Fintype.card F)) {x : ℕ} (hxpos : 0 < x) (hx : x ≤ (Fintype.card F - 1) / 2) :
    ∃ G : Finset (PG 3 F), IsBalancedQuasiArc G x ∧ G.card = 3 * x + 3 ∧ 3 < G.card :=
  let ⟨G, hG⟩ := exists_isBalancedQuasiArc_of_le hodd hx
  ⟨G, hG, hG.card_eq, by rw [hG.card_eq]; omega⟩

end SubsetExistence

section CanonicalFamily
/-- Odd prime $p \ge 2x + 3$ such that $\mathbb{F}_p$ contains a balanced quasi-arc of weight
$x$. -/
noncomputable def oddPrimeForWeight (x : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes (2 * x + 3))

theorem oddPrimeForWeight_def (x : ℕ) :
    oddPrimeForWeight x = Classical.choose (Nat.exists_infinite_primes (2 * x + 3)) := by
  unfold oddPrimeForWeight; rfl

theorem le_oddPrimeForWeight (x : ℕ) : 2 * x + 3 ≤ oddPrimeForWeight x :=
  (Classical.choose_spec (Nat.exists_infinite_primes (2 * x + 3))).1

theorem prime_oddPrimeForWeight (x : ℕ) : Nat.Prime (oddPrimeForWeight x) :=
  (Classical.choose_spec (Nat.exists_infinite_primes (2 * x + 3))).2

scoped instance fact_prime_oddPrimeForWeight (x : ℕ) : Fact (Nat.Prime (oddPrimeForWeight x)) :=
  ⟨prime_oddPrimeForWeight x⟩

theorem odd_card_zmod_oddPrimeForWeight (x : ℕ) :
    Odd (Fintype.card (ZMod (oddPrimeForWeight x))) := by
  rw [ZMod.card]; have hp := prime_oddPrimeForWeight x; have hle := le_oddPrimeForWeight x
  exact hp.odd_of_ne_two (by omega)

theorem le_zmod_oddPrimeForWeight_sub_one_div_two (x : ℕ) :
    x ≤ (Fintype.card (ZMod (oddPrimeForWeight x)) - 1) / 2 := by
  rw [ZMod.card]; have hle := le_oddPrimeForWeight x; omega

theorem exists_canonicalBalancedQuasiArcPartition (x : ℕ) :
    ∃ G G₁ G₂ G₃ : Finset (PG 3 (ZMod (oddPrimeForWeight x))),
      IsBalancedQuasiArcPartition G G₁ G₂ G₃ x := by
  classical
  have hpart := (isBalancedQuasiArcPartition_projectiveTriangle_squares
    (F := ZMod (oddPrimeForWeight x)) (odd_card_zmod_oddPrimeForWeight x)).exists_subset_of_le
    (le_zmod_oddPrimeForWeight_sub_one_div_two x)
  rcases hpart with ⟨G', G₁', G₂', G₃', _, hp'⟩; exact ⟨G', G₁', G₂', G₃', hp'⟩

/-- Canonical balanced quasi-arc of weight $x$ over $\mathbb{F}_p$ ($p \ge 2x+3$ prime). -/
noncomputable def canonicalBalancedQuasiArc (x : ℕ) :
    Finset (PG 3 (ZMod (oddPrimeForWeight x))) :=
  Classical.choose (exists_canonicalBalancedQuasiArcPartition x)

theorem canonicalBalancedQuasiArc_def (x : ℕ) :
    canonicalBalancedQuasiArc x =
      Classical.choose (exists_canonicalBalancedQuasiArcPartition x) := by
  unfold canonicalBalancedQuasiArc; rfl

/-- First side part $\mathcal{G}_1$ of `canonicalBalancedQuasiArc x`. -/
noncomputable def canonicalBalancedQuasiArcPart1 (x : ℕ) :
    Finset (PG 3 (ZMod (oddPrimeForWeight x))) :=
  Classical.choose (Classical.choose_spec (exists_canonicalBalancedQuasiArcPartition x))

theorem canonicalBalancedQuasiArcPart1_def (x : ℕ) :
    canonicalBalancedQuasiArcPart1 x =
      Classical.choose (Classical.choose_spec (exists_canonicalBalancedQuasiArcPartition x)) := by
  unfold canonicalBalancedQuasiArcPart1; rfl

/-- Second side part $\mathcal{G}_2$ of `canonicalBalancedQuasiArc x`. -/
noncomputable def canonicalBalancedQuasiArcPart2 (x : ℕ) :
    Finset (PG 3 (ZMod (oddPrimeForWeight x))) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (exists_canonicalBalancedQuasiArcPartition x)))

theorem canonicalBalancedQuasiArcPart2_def (x : ℕ) :
    canonicalBalancedQuasiArcPart2 x = Classical.choose (Classical.choose_spec
      (Classical.choose_spec (exists_canonicalBalancedQuasiArcPartition x))) := by
  unfold canonicalBalancedQuasiArcPart2; rfl

/-- Third side part $\mathcal{G}_3$ of `canonicalBalancedQuasiArc x`. -/
noncomputable def canonicalBalancedQuasiArcPart3 (x : ℕ) :
    Finset (PG 3 (ZMod (oddPrimeForWeight x))) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_canonicalBalancedQuasiArcPartition x))))

theorem canonicalBalancedQuasiArcPart3_def (x : ℕ) :
    canonicalBalancedQuasiArcPart3 x =
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (exists_canonicalBalancedQuasiArcPartition x)))) := by
  unfold canonicalBalancedQuasiArcPart3; rfl

theorem canonicalBalancedQuasiArcPartition (x : ℕ) :
    IsBalancedQuasiArcPartition (canonicalBalancedQuasiArc x)
      (canonicalBalancedQuasiArcPart1 x) (canonicalBalancedQuasiArcPart2 x)
      (canonicalBalancedQuasiArcPart3 x) x :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_canonicalBalancedQuasiArcPartition x))))

theorem isBalancedQuasiArc_canonicalBalancedQuasiArc (x : ℕ) :
    IsBalancedQuasiArc (canonicalBalancedQuasiArc x) x :=
  (isBalancedQuasiArc_def _ _).mpr ⟨_, _, _, canonicalBalancedQuasiArcPartition x⟩

end CanonicalFamily
end Papers.arxiv_2411_08924
end
