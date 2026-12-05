module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs
public import Papers.arxiv_2410_02032.EquivalenceClasses

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrity, Otto Vaughn Osterman, "On
   the Factor Complexity Associated with a Family of Multidimensional Continued Fraction
   Algorithms", arXiv:2410.02032, https://arxiv.org/abs/2410.02032. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Dynamics of `T(e, 13, e)` and Hidden `ℝ²` TRIP Behavior

Formalization of Section 9.1 (`sec:e-13-e-dyn`) of Garrity–Osterman (`arXiv:2410.02032`),
proved under standard Lean axioms.

## Main declarations
* `tri2D`, `tri2DToProj`, `triMeasure`: 2D Lebesgue measure pushed forward to `△`.
* `gaussSubtriE13E`, `gaussIdxE13E`, `gaussMapE13EPiece`, `gaussMapE13E`,
  `gaussMatE13E_eq`, `gaussMatE13E_inv_eq`, `tripGaussMap_e13e_eq`, `gaussSeq_e13e_eq_orbit`,
  `CondI`, `CondII`, `CondI'`, `CondII'`: Gauss subtriangles, explicit `(e, 13, e)` Gauss map,
  orbit coding, and sequence conditions.
* `regionA_E13E`, `regionB_E13E`, `regionC_E13E`, `regionA_pos_E13E`, `regionB_pos_E13E`,
  `gaussMapE13E_mem_regionB_pos`, `gaussMapE13E_mem_regionA_pos`,
  `gaussMapE13E_preimage_regionC_subset`, `triMeasure_regionA_pos`, `triMeasure_regionB_pos`,
  `ConjE13EFullMeasure`: invariant dynamics on `A, B, C`, repaired Proposition, and full-measure
  conjecture `conj:e-13-e-full-measure`.
* `fMap`, `fMapK`, `fInterval`, `fCodingSeq`, `piA`, `piB`, `prop_e13e_R2_B`, `prop_e13e_R2_A`,
  `fareySeq_eq_of_piB_eq`, `fareySeq_eq_of_piA_eq`: `prop:e-13-e-R2` commutative diagram and
  fiber invariance.
* `baseConeR2`, `baseTriangleR2`, `tripSubstR2`, `fareySeqR2`, `codingLanguageR2`,
  `HasR2ComplexityAt`, `IsHiddenR2TripMap`, `hiddenListBaseTriples`, `ConjHiddenList`:
  hidden `ℝ²` TRIP map definition (`hiddenr2def`) and classification conjecture
  (`conj:hidden-list`).

## Formalization notes
1. The proposition introducing `A, B` omits the boundary conditions `y > 0` on `A` and `z > 0`
   on `B`: `![1/2, 0, 1/2] ∈ A` has `k₀ = 1 ≠ 0` (`counterexample_prop_e13e_ABC_boundary_A`)
   and `![0, 0, 1] ∈ A` maps to `![0, 1, 0]` (`counterexample_prop_e13e_ABC_vertex_A`).
2. `prop:e-13-e-R2` prints `F_k(γ) = k + 2 - γ` for `k + 2 - 1 / γ`
   (`counterexample_prop_e13e_R2_typo_Fk`), and omits avoiding the `x = k z` boundary lines and
   degenerate `x = 0` / `y = 0` / `z = 0` boundary (`counterexample_prop_e13e_R2_boundary`).
-/

public section

namespace Papers.arxiv_2410_02032

open scoped Matrix

private lemma vec3_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma perm_fin2_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  rcases fin2_cases (σ 0) with h0 | h0 <;> rcases fin2_cases (σ 1) with h1 | h1
  · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; ext i; fin_cases i <;> simp [h0, h1]
  · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

/-! ### 1. Lebesgue Measure on `△`, Gauss Subtriangles, and `T_G` for `(e, 13, e)` -/

/-- Two-dimensional coordinate simplex `{(x, y) ∈ ℝ² : x ≥ 0, y ≥ 0, x + y ≤ 1}`. -/
def tri2D : Set (Fin 2 → ℝ) := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}
theorem tri2D_def : tri2D = {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1} := by rfl
@[simp, grind =] theorem mem_tri2D_iff (p : Fin 2 → ℝ) :
    p ∈ tri2D ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1 := by exact Iff.rfl

/-- Canonical embedding `(x, y) ↦ (x, y, 1 - x - y)` into the projective triangle `△`. -/
def tri2DToProj (p : Fin 2 → ℝ) : Fin 3 → ℝ := ![p 0, p 1, 1 - p 0 - p 1]
theorem tri2DToProj_def (p : Fin 2 → ℝ) : tri2DToProj p = ![p 0, p 1, 1 - p 0 - p 1] := by rfl
@[simp, grind =] theorem tri2DToProj_apply (p : Fin 2 → ℝ) :
    tri2DToProj p = ![p 0, p 1, 1 - p 0 - p 1] := by rfl

/-- Two-dimensional Lebesgue measure pushed forward onto `projectiveTriangle ⊆ ℝ³`. -/
noncomputable def triMeasure : MeasureTheory.Measure (Fin 3 → ℝ) :=
  MeasureTheory.Measure.map tri2DToProj (MeasureTheory.volume.restrict tri2D)
theorem triMeasure_def : triMeasure =
    MeasureTheory.Measure.map tri2DToProj (MeasureTheory.volume.restrict tri2D) := by rfl

private lemma measurable_tri2DToProj : Measurable tri2DToProj := by
  refine Measurable.of_eval fun i ↦ ?_
  fin_cases i
  · exact measurable_pi_apply 0
  · exact measurable_pi_apply 1
  · exact (measurable_const.sub (measurable_pi_apply 0)).sub (measurable_pi_apply 1)

private lemma measurableSet_projectiveTriangle : MeasurableSet projectiveTriangle := by
  have h1 : MeasurableSet {p : Fin 3 → ℝ | ∀ j, 0 ≤ p j} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le measurable_const (measurable_pi_apply j)
  have h2 : MeasurableSet {p : Fin 3 → ℝ | ∑ j, p j = 1} :=
    measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
      measurable_const
  have h : projectiveTriangle = {p : Fin 3 → ℝ | ∀ j, 0 ≤ p j} ∩ {p | ∑ j, p j = 1} := by
    ext p; exact mem_projectiveTriangle_iff p
  rw [h]; exact h1.inter h2

/-- `tri2DToProj p` lies in `projectiveTriangle` iff `p ∈ tri2D`. -/
theorem tri2DToProj_mem_projectiveTriangle_iff (p : Fin 2 → ℝ) :
    tri2DToProj p ∈ projectiveTriangle ↔ p ∈ tri2D := by
  rw [mem_projectiveTriangle_iff, mem_tri2D_iff, tri2DToProj_apply]
  constructor
  · rintro ⟨h0, _⟩
    exact ⟨h0 0, h0 1, by have h2 := h0 2; rw [vec3_2] at h2; linarith⟩
  · rintro ⟨h0, h1, h01⟩
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [h0, h1]; linarith
    · rw [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2]; ring

/-- `triMeasure` is supported on `projectiveTriangle`. -/
theorem triMeasure_compl_projectiveTriangle : triMeasure projectiveTriangleᶜ = 0 := by
  rw [triMeasure_def, MeasureTheory.Measure.map_apply measurable_tri2DToProj
    measurableSet_projectiveTriangle.compl,
    MeasureTheory.Measure.restrict_apply
      (measurableSet_projectiveTriangle.compl.preimage measurable_tri2DToProj)]
  have hempty : tri2DToProj ⁻¹' projectiveTriangleᶜ ∩ tri2D = ∅ :=
    Set.eq_empty_of_forall_notMem fun p ⟨hp1, hp2⟩ ↦
      hp1 ((tri2DToProj_mem_projectiveTriangle_iff p).2 hp2)
  rw [hempty, MeasureTheory.measure_empty]

/-- The `k`-th Gauss subtriangle `△_k^G = {(x, y, z) ∈ △ : k z ≤ x < (k + 1) z}` for
`(e, 13, e)`. -/
def gaussSubtriE13E (k : ℕ) : Set (Fin 3 → ℝ) :=
  {p ∈ projectiveTriangle | (k : ℝ) * p 2 ≤ p 0 ∧ p 0 < ((k : ℝ) + 1) * p 2}
theorem gaussSubtriE13E_def (k : ℕ) : gaussSubtriE13E k =
    {p ∈ projectiveTriangle | (k : ℝ) * p 2 ≤ p 0 ∧ p 0 < ((k : ℝ) + 1) * p 2} := by rfl
@[simp, grind =] theorem mem_gaussSubtriE13E_iff (k : ℕ) (p : Fin 3 → ℝ) : p ∈ gaussSubtriE13E k ↔
    p ∈ projectiveTriangle ∧ (k : ℝ) * p 2 ≤ p 0 ∧ p 0 < ((k : ℝ) + 1) * p 2 := by
  exact Iff.rfl

/-- Index `k = ⌊x / z⌋₊` selecting the Gauss subtriangle `△_k^G` containing `(x, y, z)`. -/
noncomputable def gaussIdxE13E (p : Fin 3 → ℝ) : ℕ := Nat.floor (p 0 / p 2)
theorem gaussIdxE13E_def (p : Fin 3 → ℝ) : gaussIdxE13E p = Nat.floor (p 0 / p 2) := by rfl
@[simp, grind =] theorem gaussIdxE13E_apply (p : Fin 3 → ℝ) :
    gaussIdxE13E p = Nat.floor (p 0 / p 2) := by rfl

/-- When `p ∈ △` has `0 < p 2`, `p ∈ gaussSubtriE13E (gaussIdxE13E p)`. -/
theorem mem_gaussSubtriE13E_gaussIdxE13E {p : Fin 3 → ℝ} (hp : p ∈ projectiveTriangle)
    (hz : 0 < p 2) : p ∈ gaussSubtriE13E (gaussIdxE13E p) := by
  rw [mem_gaussSubtriE13E_iff]
  have hfl := (Nat.floor_eq_iff (div_nonneg (hp.1 0) hz.le)).1 rfl
  exact ⟨hp, (le_div_iff₀ hz).1 hfl.1, (div_lt_iff₀ hz).1 hfl.2⟩

/-- If `p ∈ gaussSubtriE13E k`, then `gaussIdxE13E p = k`. -/
theorem gaussIdxE13E_eq_of_mem {k : ℕ} {p : Fin 3 → ℝ} (hp : p ∈ gaussSubtriE13E k) :
    gaussIdxE13E p = k := by
  rw [mem_gaussSubtriE13E_iff] at hp
  have hz : 0 < p 2 := by
    by_contra! hle
    have hz0 : p 2 = 0 := le_antisymm hle (hp.1.1 2)
    rw [hz0, mul_zero] at hp; linarith [hp.2.1, hp.2.2]
  rw [gaussIdxE13E_apply, Nat.floor_eq_iff (div_nonneg (hp.1.1 0) hz.le)]
  exact ⟨(le_div_iff₀ hz).2 hp.2.1, (div_lt_iff₀ hz).2 hp.2.2⟩

/-- The union of all `gaussSubtriE13E k` equals `{p ∈ projectiveTriangle | 0 < p 2}`. -/
theorem iUnion_gaussSubtriE13E_eq :
    (⋃ k : ℕ, gaussSubtriE13E k) = {p ∈ projectiveTriangle | 0 < p 2} := by
  ext p
  simp only [Set.mem_iUnion, mem_gaussSubtriE13E_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, htri, hlo, hhi⟩
    refine ⟨htri, ?_⟩
    by_contra! hle
    have hz0 : p 2 = 0 := le_antisymm hle (htri.1 2)
    rw [hz0, mul_zero] at hlo hhi; linarith
  · rintro ⟨htri, hz⟩
    exact ⟨gaussIdxE13E p,
      (mem_gaussSubtriE13E_iff _ _).1 (mem_gaussSubtriE13E_gaussIdxE13E htri hz)⟩

/-- The Gauss subtriangles `gaussSubtriE13E k` are pairwise disjoint. -/
theorem pairwise_disjoint_gaussSubtriE13E :
    Pairwise fun j k ↦ Disjoint (gaussSubtriE13E j) (gaussSubtriE13E k) := fun _ _ hne ↦
  Set.disjoint_left.2 fun _ hpj hpk ↦
    hne ((gaussIdxE13E_eq_of_mem hpj).symm.trans (gaussIdxE13E_eq_of_mem hpk))

/-- Piece `T_k^G` of the `(e, 13, e)` Gauss map on `△_k^G`. -/
noncomputable def gaussMapE13EPiece (k : ℕ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(p 0 - (k : ℝ) * p 2) / (p 1 + p 2), (((k : ℝ) + 1) * p 2 - p 0) / (p 1 + p 2),
    p 1 / (p 1 + p 2)]
theorem gaussMapE13EPiece_def (k : ℕ) (p : Fin 3 → ℝ) : gaussMapE13EPiece k p =
    ![(p 0 - (k : ℝ) * p 2) / (p 1 + p 2), (((k : ℝ) + 1) * p 2 - p 0) / (p 1 + p 2),
      p 1 / (p 1 + p 2)] := by rfl
@[simp, grind =] theorem gaussMapE13EPiece_apply (k : ℕ) (p : Fin 3 → ℝ) : gaussMapE13EPiece k p =
    ![(p 0 - (k : ℝ) * p 2) / (p 1 + p 2), (((k : ℝ) + 1) * p 2 - p 0) / (p 1 + p 2),
      p 1 / (p 1 + p 2)] := by rfl

/-- The `(e, 13, e)` Gauss map `T_G(p) = T_{⌊p₀ / p₂⌋}^G(p)`. -/
noncomputable def gaussMapE13E (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  gaussMapE13EPiece (gaussIdxE13E p) p
theorem gaussMapE13E_def (p : Fin 3 → ℝ) :
    gaussMapE13E p = gaussMapE13EPiece (gaussIdxE13E p) p := by rfl
@[simp, grind =] theorem gaussMapE13E_apply (p : Fin 3 → ℝ) :
    gaussMapE13E p = gaussMapE13EPiece (gaussIdxE13E p) p := by rfl

theorem gaussMapE13E_eq_piece_of_mem {k : ℕ} {p : Fin 3 → ℝ} (hp : p ∈ gaussSubtriE13E k) :
    gaussMapE13E p = gaussMapE13EPiece k p := by
  rw [gaussMapE13E_apply, gaussIdxE13E_eq_of_mem hp]

/-- If `p ∈ projectiveTriangle` and `0 < p 2`, then `gaussMapE13E p ∈ projectiveTriangle`. -/
theorem gaussMapE13E_mem_projectiveTriangle {p : Fin 3 → ℝ} (hp : p ∈ projectiveTriangle)
    (hz : 0 < p 2) : gaussMapE13E p ∈ projectiveTriangle := by
  have hmem := (mem_gaussSubtriE13E_iff (gaussIdxE13E p) p).1
    (mem_gaussSubtriE13E_gaussIdxE13E hp hz)
  have hden : 0 < p 1 + p 2 := add_pos_of_nonneg_of_pos (hp.1 1) hz
  rw [mem_projectiveTriangle_iff, gaussMapE13E_apply, gaussMapE13EPiece_apply]
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> dsimp only
    · exact div_nonneg (sub_nonneg.2 hmem.2.1) hden.le
    · exact div_nonneg (sub_nonneg.2 hmem.2.2.le) hden.le
    · exact div_nonneg (hp.1 1) hden.le
  · rw [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2]
    field_simp [hden.ne']; ring

private lemma tripMatrix0_e13e_eq :
    tripMatrix0 1 perm13 1 = !![(1 : ℝ), 0, 0; 0, 0, 1; 1, 1, 0] := by
  rw [tripMatrix0_def, permMatrix_one, Matrix.one_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, perm13_def, Equiv.swap_apply_def]

private lemma tripMatrix1_e13e_eq : tripMatrix1 1 perm13 1 = fareyMatrix1 := by
  rw [tripMatrix1_def, permMatrix_one, Matrix.one_mul, Matrix.mul_one]

/-- Explicit matrix formula for `F₁(e, 13, e)^k F₀(e, 13, e)`. -/
theorem gaussMatE13E_eq (k : ℕ) :
    (tripMatrix1 1 perm13 1) ^ k * tripMatrix0 1 perm13 1 =
      !![(k : ℝ) + 1, (k : ℝ), 0; 0, 0, 1; 1, 1, 0] := by
  rw [tripMatrix1_e13e_eq, tripMatrix0_e13e_eq]
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Explicit inverse of `F₁(e, 13, e)^k F₀(e, 13, e)`. -/
theorem gaussMatE13E_inv_eq (k : ℕ) :
    ((tripMatrix1 1 perm13 1) ^ k * tripMatrix0 1 perm13 1)⁻¹ =
      !![1, 0, -(k : ℝ); -1, 0, (k : ℝ) + 1; 0, 1, 0] := by
  rw [gaussMatE13E_eq k]
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]; ring

private lemma mem_coneOfMatrix_gaussMatE13E_iff (k : ℕ) (x : Fin 3 → ℝ) :
    x ∈ coneOfMatrix ((tripMatrix1 1 perm13 1) ^ k * tripMatrix0 1 perm13 1) ↔
      (k : ℝ) * x 2 ≤ x 0 ∧ x 0 ≤ ((k : ℝ) + 1) * x 2 ∧ 0 ≤ x 1 := by
  have hmul : !![(k : ℝ) + 1, (k : ℝ), 0; 0, 0, 1; 1, 1, 0] *
      !![1, 0, -(k : ℝ); -1, 0, (k : ℝ) + 1; 0, 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hmul' : !![1, 0, -(k : ℝ); -1, 0, (k : ℝ) + 1; 0, 1, 0] *
      !![(k : ℝ) + 1, (k : ℝ), 0; 0, 0, 1; 1, 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [gaussMatE13E_eq k, mem_coneOfMatrix_iff]
  have heq : (∃ a : Fin 3 → ℝ, (∀ j, 0 ≤ a j) ∧
        x = !![(k : ℝ) + 1, (k : ℝ), 0; 0, 0, 1; 1, 1, 0] *ᵥ a) ↔
      ∀ j, 0 ≤ (!![1, 0, -(k : ℝ); -1, 0, (k : ℝ) + 1; 0, 1, 0] *ᵥ x) j :=
    ⟨fun ⟨a, ha, hx⟩ j ↦ by rw [hx, Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec]; exact ha j,
      fun hx ↦ ⟨_, hx, by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]⟩⟩
  rw [heq]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fin.sum_univ_three] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨_, _, _⟩ j
    fin_cases j <;>
      simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fin.sum_univ_three] <;> linarith

/-- Membership characterization of the `(e, 13, e)` Gauss subtriangles `△_k^G(e, 13, e)`. -/
theorem mem_tripGaussSubtriangle_e13e_iff (k : ℕ) (x : Fin 3 → ℝ) :
    x ∈ tripGaussSubtriangle 1 perm13 1 k ↔
      x ∈ projectiveTriangle ∧ (k : ℝ) * x 2 ≤ x 0 ∧ x 0 ≤ ((k : ℝ) + 1) * x 2 := by
  rw [mem_tripGaussSubtriangle_iff, mem_coneOfMatrix_gaussMatE13E_iff]
  exact ⟨fun ⟨h, htri⟩ ↦ ⟨htri, h.1, h.2.1⟩, fun ⟨htri, h1, h2⟩ ↦ ⟨⟨h1, h2, htri.1 1⟩, htri⟩⟩

/-- Algebraic equivalence between `tripGaussMap 1 perm13 1` and `gaussMapE13E` away from `z = 0`
and the boundary lines `x = k z` (`k ≥ 1`). -/
theorem tripGaussMap_e13e_eq {p : Fin 3 → ℝ} (hp : p ∈ projectiveTriangle) (hz : 0 < p 2)
    (havoid : ∀ k : ℕ, 1 ≤ k → p 0 ≠ (k : ℝ) * p 2) :
    tripGaussMap 1 perm13 1 p = gaussMapE13E p := by
  let k := gaussIdxE13E p
  have hmem := (mem_gaussSubtriE13E_iff k p).1 (mem_gaussSubtriE13E_gaussIdxE13E hp hz)
  have hcone : p ∈ coneOfMatrix ((tripMatrix1 1 perm13 1) ^ k * tripMatrix0 1 perm13 1) :=
    (mem_coneOfMatrix_gaussMatE13E_iff k p).2 ⟨hmem.2.1, hmem.2.2.le, hp.1 1⟩
  have hex : ∃ m, p ∈ coneOfMatrix ((tripMatrix1 1 perm13 1) ^ m * tripMatrix0 1 perm13 1) :=
    ⟨k, hcone⟩
  have hmin : ∀ j < k,
      p ∉ coneOfMatrix ((tripMatrix1 1 perm13 1) ^ j * tripMatrix0 1 perm13 1) := by
    intro j hj hcj
    rw [mem_coneOfMatrix_gaussMatE13E_iff] at hcj
    have hlt : (k : ℝ) * p 2 < p 0 := lt_of_le_of_ne hmem.2.1 (havoid k (by omega)).symm
    have hle : ((j : ℝ) + 1) * p 2 ≤ (k : ℝ) * p 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hz.le
    linarith [hcj.2.1]
  have hfind : @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex = k :=
    le_antisymm (@Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hex k hcone)
      (by by_contra! hlt
          exact hmin _ hlt (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex))
  have hy : ((tripMatrix1 1 perm13 1) ^ k * tripMatrix0 1 perm13 1)⁻¹ *ᵥ p =
      ![p 0 - (k : ℝ) * p 2, ((k : ℝ) + 1) * p 2 - p 0, p 1] := by
    rw [gaussMatE13E_inv_eq k]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fin.sum_univ_three] <;> ring
  rw [tripGaussMap_apply, dite_eq_left_of_eq_true (eq_true hex)]; dsimp only
  rw [hfind, hy, show (∑ j : Fin 3, ![p 0 - (k : ℝ) * p 2, ((k : ℝ) + 1) * p 2 - p 0, p 1] j) =
      p 1 + p 2 from by rw [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2]; ring]
  rw [gaussMapE13E_apply, show gaussIdxE13E p = k from rfl, gaussMapE13EPiece_apply]
  ext i; fin_cases i <;> simp [div_eq_inv_mul]

private lemma mem_tripCone0_e13e_iff (x : Fin 3 → ℝ) :
    x ∈ tripCone0 1 perm13 1 ↔ 0 ≤ x 0 ∧ x 0 ≤ x 2 ∧ 0 ≤ x 1 := by
  rw [tripCone0_def, show tripMatrix0 1 perm13 1 =
      (tripMatrix1 1 perm13 1) ^ 0 * tripMatrix0 1 perm13 1 by simp,
    mem_coneOfMatrix_gaussMatE13E_iff]
  simp

private lemma tripMap_e13e_smul {c : ℝ} (hc : 0 < c) (x : Fin 3 → ℝ) :
    tripMap 1 perm13 1 (c • x) = tripMap 1 perm13 1 x := by
  have hmem : c • x ∈ tripCone0 1 perm13 1 ↔ x ∈ tripCone0 1 perm13 1 := by
    rw [mem_tripCone0_e13e_iff, mem_tripCone0_e13e_iff]
    simp only [Pi.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left hc,
      mul_le_mul_iff_right₀ hc]
  have hcone : tripConeMap 1 perm13 1 (c • x) = c • tripConeMap 1 perm13 1 x := by
    rw [tripConeMap_apply, tripConeMap_apply, hmem]; split_ifs <;> rw [Matrix.mulVec_smul]
  rw [tripMap_apply, tripMap_apply]; dsimp only
  rw [hcone, show (∑ j, (c • tripConeMap 1 perm13 1 x) j) =
      c * ∑ j, tripConeMap 1 perm13 1 x j from by
        simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum],
    smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

private lemma tripMap_e13e_of_not_mem0 {x : Fin 3 → ℝ} (hx : x ∉ tripCone0 1 perm13 1) :
    tripMap 1 perm13 1 x = (x 0 - x 2 + x 1 + x 2)⁻¹ • ![x 0 - x 2, x 1, x 2] := by
  have hy : tripConeMap 1 perm13 1 x = ![x 0 - x 2, x 1, x 2] := by
    rw [tripConeMap_apply]
    simp only [hx, ↓reduceIte, tripMatrix1_e13e_eq]
    have h1inv : fareyMatrix1⁻¹ = !![(1 : ℝ), 0, -1; 0, 1, 0; 0, 0, 1] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    rw [h1inv]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fin.sum_univ_three]; ring
  rw [tripMap_apply]; dsimp only
  rw [hy, show (∑ j : Fin 3, ![x 0 - x 2, x 1, x 2] j) = x 0 - x 2 + x 1 + x 2 from by
    rw [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2]]

private lemma tripMap_e13e_of_mem0 {x : Fin 3 → ℝ} (hx : x ∈ tripCone0 1 perm13 1) :
    tripMap 1 perm13 1 x = (x 1 + x 2)⁻¹ • ![x 0, x 2 - x 0, x 1] := by
  have hy : tripConeMap 1 perm13 1 x = ![x 0, x 2 - x 0, x 1] := by
    rw [tripConeMap_apply]
    simp only [hx, ↓reduceIte]
    have h0inv : (tripMatrix0 1 perm13 1)⁻¹ = !![(1 : ℝ), 0, 0; -1, 0, 1; 0, 1, 0] := by
      simpa using gaussMatE13E_inv_eq 0
    rw [h0inv]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fin.sum_univ_three]; ring
  rw [tripMap_apply]; dsimp only
  rw [hy, show (∑ j : Fin 3, ![x 0, x 2 - x 0, x 1] j) = x 1 + x 2 from by
    rw [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2]; ring]

private lemma tripMap_e13e_block {x : Fin 3 → ℝ} (hx : x ∈ projectiveTriangle) (hz : 0 < x 2)
    (havoid : ∀ k : ℕ, 1 ≤ k → x 0 ≠ (k : ℝ) * x 2) :
    let k := gaussIdxE13E x
    (∀ j < k, (tripMap 1 perm13 1)^[j] x ∉ tripCone0 1 perm13 1) ∧
      (tripMap 1 perm13 1)^[k] x ∈ tripCone0 1 perm13 1 ∧
      (tripMap 1 perm13 1)^[k + 1] x = gaussMapE13E x := by
  intro k
  have hmem := (mem_gaussSubtriE13E_iff k x).1 (mem_gaussSubtriE13E_gaussIdxE13E hx hz)
  let rem : ℕ → Fin 3 → ℝ := fun j ↦ ![x 0 - (j : ℝ) * x 2, x 1, x 2]
  let den : ℕ → ℝ := fun j ↦ (x 0 - (j : ℝ) * x 2) + x 1 + x 2
  have hden_pos : ∀ j ≤ k, 0 < den j := fun j hj ↦ by
    have hle : (j : ℝ) * x 2 ≤ (k : ℝ) * x 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hz.le
    dsimp [den]; linarith [hmem.2.1, hx.1 1]
  have horb : ∀ j ≤ k, (tripMap 1 perm13 1)^[j] x = (den j)⁻¹ • rem j := fun j hj ↦ by
    induction j with
    | zero =>
      have hd0 : den 0 = 1 := by
        have hs := hx.2; rw [Fin.sum_univ_three] at hs
        dsimp [den]; rw [Nat.cast_zero, zero_mul, sub_zero]; exact hs
      rw [Function.iterate_zero_apply, hd0, inv_one, one_smul]
      ext i; fin_cases i <;> simp [rem]
    | succ j ih =>
      have hj_le : j ≤ k := Nat.le_of_succ_le hj
      have hstrict : (k : ℝ) * x 2 < x 0 := lt_of_le_of_ne hmem.2.1 (havoid k (by omega)).symm
      have hj_lt : ((j : ℝ) + 1) * x 2 < x 0 := by
        have hle : ((j : ℝ) + 1) * x 2 ≤ (k : ℝ) * x 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hz.le
        linarith
      have hnot0 : rem j ∉ tripCone0 1 perm13 1 := by
        rw [mem_tripCone0_e13e_iff]; rintro ⟨_, hle, _⟩
        change x 0 - (j : ℝ) * x 2 ≤ x 2 at hle; linarith
      rw [Function.iterate_succ_apply', ih hj_le,
        tripMap_e13e_smul (inv_pos.2 (hden_pos j hj_le)), tripMap_e13e_of_not_mem0 hnot0]
      simp only [rem, den, Nat.cast_succ, vec3_0, vec3_1, vec3_2]
      congr 1 <;> [ring; (ext i; fin_cases i <;> simp; ring)]
  refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
  · rw [horb j hj.le, mem_tripCone0_e13e_iff]
    have hstrict : (k : ℝ) * x 2 < x 0 := lt_of_le_of_ne hmem.2.1 (havoid k (by omega)).symm
    have hle : ((j : ℝ) + 1) * x 2 ≤ (k : ℝ) * x 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hz.le
    rintro ⟨_, h2, _⟩
    simp only [Pi.smul_apply, smul_eq_mul, rem, vec3_0, vec3_2] at h2
    have h2' := (mul_le_mul_iff_right₀ (inv_pos.2 (hden_pos j hj.le))).1 h2
    linarith
  · rw [horb k le_rfl, mem_tripCone0_e13e_iff]
    have hc := inv_pos.2 (hden_pos k le_rfl)
    refine ⟨mul_nonneg hc.le (sub_nonneg.2 hmem.2.1), ?_, mul_nonneg hc.le (hx.1 1)⟩
    simp only [Pi.smul_apply, smul_eq_mul, rem, vec3_0, vec3_2]
    exact mul_le_mul_of_nonneg_left (by linarith [hmem.2.2]) hc.le
  · have hmem0 : rem k ∈ tripCone0 1 perm13 1 := by
      rw [mem_tripCone0_e13e_iff]
      exact ⟨sub_nonneg.2 hmem.2.1, by change x 0 - (k : ℝ) * x 2 ≤ x 2; linarith [hmem.2.2],
        hx.1 1⟩
    rw [Function.iterate_succ_apply', horb k le_rfl,
      tripMap_e13e_smul (inv_pos.2 (hden_pos k le_rfl)), tripMap_e13e_of_mem0 hmem0,
      gaussMapE13E_apply, show gaussIdxE13E x = k from rfl, gaussMapE13EPiece_apply]
    ext i; fin_cases i
    · change (x 1 + x 2)⁻¹ * (x 0 - (k : ℝ) * x 2) = (x 0 - (k : ℝ) * x 2) / (x 1 + x 2); ring
    · change (x 1 + x 2)⁻¹ * (x 2 - (x 0 - (k : ℝ) * x 2)) =
        (((k : ℝ) + 1) * x 2 - x 0) / (x 1 + x 2); ring
    · change (x 1 + x 2)⁻¹ * x 1 = x 1 / (x 1 + x 2); ring

private noncomputable def zBlockStartE13E (p : Fin 3 → ℝ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => zBlockStartE13E p m + gaussIdxE13E (gaussMapE13E^[m] p) + 1

private noncomputable def zIdxE13E (p : Fin 3 → ℝ) (m : ℕ) : ℕ :=
  zBlockStartE13E p m + gaussIdxE13E (gaussMapE13E^[m] p)

private lemma zIdxE13E_strictMono (p : Fin 3 → ℝ) : StrictMono (zIdxE13E p) :=
  strictMono_nat_of_lt_succ fun m ↦ by dsimp [zIdxE13E, zBlockStartE13E]; omega

private lemma orbit_mem_projectiveTriangle {p : Fin 3 → ℝ} (hp : p ∈ projectiveTriangle)
    (hz : ∀ m, 0 < (gaussMapE13E^[m] p) 2) (m : ℕ) : gaussMapE13E^[m] p ∈ projectiveTriangle := by
  induction m with
  | zero => exact hp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact gaussMapE13E_mem_projectiveTriangle ih (hz m)

private lemma farey_zBlock_spec {p : Fin 3 → ℝ} (hp : p ∈ projectiveTriangle)
    (hz : ∀ m, 0 < (gaussMapE13E^[m] p) 2)
    (havoid : ∀ m (k : ℕ), 1 ≤ k → (gaussMapE13E^[m] p) 0 ≠ (k : ℝ) * (gaussMapE13E^[m] p) 2) :
    (∀ m, (tripMap 1 perm13 1)^[zBlockStartE13E p m] p = gaussMapE13E^[m] p) ∧
    (∀ r, fareySeq 1 perm13 1 p r = 0 ↔ ∃ m, r = zIdxE13E p m) := by
  have horb : ∀ m, (tripMap 1 perm13 1)^[zBlockStartE13E p m] p = gaussMapE13E^[m] p := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [zBlockStartE13E, show zBlockStartE13E p m + gaussIdxE13E (gaussMapE13E^[m] p) + 1 =
          (gaussIdxE13E (gaussMapE13E^[m] p) + 1) + zBlockStartE13E p m by omega,
        Function.iterate_add_apply, ih, Function.iterate_succ_apply' gaussMapE13E]
      exact (tripMap_e13e_block (orbit_mem_projectiveTriangle hp hz m) (hz m) (havoid m)).2.2
  refine ⟨horb, fun r ↦ ?_⟩
  have hcover : ∃ m, zBlockStartE13E p m ≤ r ∧ r < zBlockStartE13E p (m + 1) := by
    induction r with
    | zero => refine ⟨0, le_rfl, ?_⟩; dsimp [zBlockStartE13E]; omega
    | succ r ih =>
      rcases ih with ⟨m, hlo, hhi⟩
      by_cases hlt : r + 1 < zBlockStartE13E p (m + 1)
      · exact ⟨m, by omega, hlt⟩
      · have hreq : r + 1 = zBlockStartE13E p (m + 1) := by omega
        refine ⟨m + 1, hreq.ge, ?_⟩
        rw [hreq]; change zBlockStartE13E p (m + 1) < zBlockStartE13E p (m + 1) + _ + 1; omega
  constructor
  · intro hr
    rcases hcover with ⟨m, hlo, hhi⟩
    have hhi' : r - zBlockStartE13E p m ≤ gaussIdxE13E (gaussMapE13E^[m] p) := by
      dsimp [zBlockStartE13E] at hhi; omega
    rcases eq_or_lt_of_le hhi' with heq | hlt
    · exact ⟨m, by dsimp [zIdxE13E]; omega⟩
    · exfalso
      have hb := tripMap_e13e_block (orbit_mem_projectiveTriangle hp hz m) (hz m) (havoid m)
      have hnot : (tripMap 1 perm13 1)^[r] p ∉ tripCone0 1 perm13 1 := by
        rw [show r = (r - zBlockStartE13E p m) + zBlockStartE13E p m by omega,
          Function.iterate_add_apply, horb m]
        exact hb.1 _ hlt
      rw [fareySeq_apply] at hr
      simp only [hnot, ↓reduceIte] at hr
      exact one_ne_zero hr
  · rintro ⟨m, rfl⟩
    have hb := tripMap_e13e_block (orbit_mem_projectiveTriangle hp hz m) (hz m) (havoid m)
    have hmem0 := hb.2.1
    rw [fareySeq_apply, zIdxE13E, add_comm, Function.iterate_add_apply, horb m]
    simp only [hmem0, ↓reduceIte]

private lemma nth_eq_of_strictMono {f : ℕ → ℕ} {P : ℕ → Prop} (hf : StrictMono f)
    (hP : ∀ r, P r ↔ ∃ m, r = f m) (m : ℕ) : Nat.nth P m = f m := by
  classical
  have hinf : (Set.ofPred P).Infinite :=
    (Set.infinite_range_of_injective hf.injective).mono fun r hr ↦ by
      rcases hr with ⟨m, rfl⟩; exact (hP (f m)).2 ⟨m, rfl⟩
  have hst : StrictMono (Nat.nth P) := Nat.nth_strictMono hinf
  induction m with
  | zero =>
    obtain ⟨n, hn⟩ := (hP _).1 (Nat.nth_mem_of_infinite hinf 0)
    have hcnt := Nat.nth_count ((hP (f 0)).2 ⟨0, rfl⟩)
    exact le_antisymm (le_trans (hst.monotone (Nat.zero_le _)) hcnt.le)
      (hn ▸ hf.monotone (Nat.zero_le n))
  | succ m ih =>
    obtain ⟨n, hn⟩ := (hP _).1 (Nat.nth_mem_of_infinite hinf (m + 1))
    have hlt_n : m < n := hf.lt_iff_lt.1 (by rw [← ih, ← hn]; exact hst (Nat.lt_succ_self m))
    have hcnt := Nat.nth_count ((hP (f (m + 1))).2 ⟨m + 1, rfl⟩)
    have hlt_k : m < Nat.count P (f (m + 1)) :=
      hst.lt_iff_lt.1 (by rw [ih, hcnt]; exact hf (Nat.lt_succ_self m))
    exact le_antisymm (le_trans (hst.monotone hlt_k) hcnt.le) (hn ▸ hf.monotone hlt_n)

/-- If the `gaussMapE13E`-orbit stays away from `{z = 0}` and the lines `x = k z` (`k ≥ 1`),
then `fareySeq 1 perm13 1 p` has infinitely many zeros. -/
theorem hasInfinitelyManyZeros_fareySeq_e13e {p : Fin 3 → ℝ} (hp : p ∈ projectiveTriangle)
    (hz : ∀ m, 0 < (gaussMapE13E^[m] p) 2)
    (havoid : ∀ m (k : ℕ), 1 ≤ k → (gaussMapE13E^[m] p) 0 ≠ (k : ℝ) * (gaussMapE13E^[m] p) 2) :
    HasInfinitelyManyZeros (fareySeq 1 perm13 1 p) := fun N ↦
  ⟨zIdxE13E p N, (zIdxE13E_strictMono p).id_le N,
    ((farey_zBlock_spec hp hz havoid).2 _).2 ⟨N, rfl⟩⟩

/-- Orbit coding equivalence: `gaussSeq (fareySeq 1 perm13 1 p) m = gaussIdxE13E (T_G^m(p))`
along orbits avoiding `{z = 0}` and `{x = k z : k ≥ 1}`. -/
theorem gaussSeq_e13e_eq_orbit {p : Fin 3 → ℝ} (hp : p ∈ projectiveTriangle)
    (hz : ∀ m, 0 < (gaussMapE13E^[m] p) 2)
    (havoid : ∀ m (k : ℕ), 1 ≤ k → (gaussMapE13E^[m] p) 0 ≠ (k : ℝ) * (gaussMapE13E^[m] p) 2)
    (m : ℕ) :
    gaussSeq (fareySeq 1 perm13 1 p) m = gaussIdxE13E (gaussMapE13E^[m] p) := by
  have hnth : ∀ n, Nat.nth (fun r ↦ fareySeq 1 perm13 1 p r = 0) n = zIdxE13E p n :=
    nth_eq_of_strictMono (zIdxE13E_strictMono p) (farey_zBlock_spec hp hz havoid).2
  cases m with
  | zero => rw [gaussSeq_zero, hnth 0]; simp [zIdxE13E, zBlockStartE13E]
  | succ m => rw [gaussSeq_succ, hnth (m + 1), hnth m]; dsimp [zIdxE13E, zBlockStartE13E]; omega

/-- Two points with identical `gaussIdxE13E` orbit codings have identical `(e, 13, e)` Farey
sequences. -/
theorem fareySeq_e13e_orbit_eq {p q : Fin 3 → ℝ} (hp : p ∈ projectiveTriangle)
    (hq : q ∈ projectiveTriangle)
    (hzp : ∀ m, 0 < (gaussMapE13E^[m] p) 2) (hzq : ∀ m, 0 < (gaussMapE13E^[m] q) 2)
    (havp : ∀ m (k : ℕ), 1 ≤ k → (gaussMapE13E^[m] p) 0 ≠ (k : ℝ) * (gaussMapE13E^[m] p) 2)
    (havq : ∀ m (k : ℕ), 1 ≤ k → (gaussMapE13E^[m] q) 0 ≠ (k : ℝ) * (gaussMapE13E^[m] q) 2)
    (hidx : ∀ m, gaussIdxE13E (gaussMapE13E^[m] p) = gaussIdxE13E (gaussMapE13E^[m] q)) :
    fareySeq 1 perm13 1 p = fareySeq 1 perm13 1 q := by
  have hz_eq : ∀ m, zIdxE13E p m = zIdxE13E q m := fun m ↦ by
    have hbs : ∀ n, zBlockStartE13E p n = zBlockStartE13E q n := fun n ↦ by
      induction n with | zero => rfl | succ n ih => dsimp [zBlockStartE13E]; rw [ih, hidx n]
    dsimp [zIdxE13E]; rw [hbs m, hidx m]
  have hsp := (farey_zBlock_spec hp hzp havp).2
  have hsq := (farey_zBlock_spec hq hzq havq).2
  funext r
  have h0 : fareySeq 1 perm13 1 p r = 0 ↔ fareySeq 1 perm13 1 q r = 0 := by
    rw [hsp r, hsq r]
    constructor <;> rintro ⟨m, rfl⟩ <;> [exact ⟨m, hz_eq m⟩; exact ⟨m, (hz_eq m).symm⟩]
  rcases fin2_cases (fareySeq 1 perm13 1 p r) with hp0 | hp0 <;>
    rcases fin2_cases (fareySeq 1 perm13 1 q r) with hq0 | hq0
  · rw [hp0, hq0]
  · exfalso; have := h0.1 hp0; rw [hq0] at this; exact absurd this (by decide)
  · exfalso; have := h0.2 hq0; rw [hp0] at this; exact absurd this (by decide)
  · rw [hp0, hq0]

/-- Any strictly positive `gaussMapE13E`-orbit automatically stays off `z = 0` and avoids all
`x = k z` lines (`k ≥ 1`). -/
theorem orbit_avoid_boundary_of_pos {p : Fin 3 → ℝ}
    (hpos : ∀ m j, 0 < (gaussMapE13E^[m] p) j) :
    (∀ m, 0 < (gaussMapE13E^[m] p) 2) ∧
      (∀ m (k : ℕ), 1 ≤ k → (gaussMapE13E^[m] p) 0 ≠ (k : ℝ) * (gaussMapE13E^[m] p) 2) := by
  refine ⟨fun m ↦ hpos m 2, fun m k _ heq ↦ ?_⟩
  have hk_eq : gaussIdxE13E (gaussMapE13E^[m] p) = k := by
    rw [gaussIdxE13E_apply, heq, mul_div_cancel_right₀ _ (hpos m 2).ne', Nat.floor_natCast]
  have hzero : (gaussMapE13E^[m + 1] p) 0 = 0 := by
    rw [Function.iterate_succ_apply', gaussMapE13E_apply, gaussMapE13EPiece_apply, hk_eq, vec3_0,
      heq, sub_self, zero_div]
  linarith [hpos (m + 1) 0]

/-- Coding sequence condition `(I)`: `k_{2m} = 0` for all `m ≥ 0`. -/
def CondI (kseq : ℕ → ℕ) : Prop := ∀ m : ℕ, kseq (2 * m) = 0
theorem condI_def (kseq : ℕ → ℕ) : CondI kseq = ∀ m : ℕ, kseq (2 * m) = 0 := by rfl
@[simp, grind =] theorem condI_iff (kseq : ℕ → ℕ) :
    CondI kseq ↔ ∀ m : ℕ, kseq (2 * m) = 0 := by exact Iff.rfl

/-- Coding sequence condition `(II)`: `k_{2m+1} = 0` for all `m ≥ 0`. -/
def CondII (kseq : ℕ → ℕ) : Prop := ∀ m : ℕ, kseq (2 * m + 1) = 0
theorem condII_def (kseq : ℕ → ℕ) : CondII kseq = ∀ m : ℕ, kseq (2 * m + 1) = 0 := by rfl
@[simp, grind =] theorem condII_iff (kseq : ℕ → ℕ) :
    CondII kseq ↔ ∀ m : ℕ, kseq (2 * m + 1) = 0 := by exact Iff.rfl

/-- Coding sequence condition `(I')`: `k_{2m} = 0` for all sufficiently large `m`. -/
def CondI' (kseq : ℕ → ℕ) : Prop := ∃ M : ℕ, ∀ m ≥ M, kseq (2 * m) = 0
theorem condI'_def (kseq : ℕ → ℕ) : CondI' kseq = ∃ M : ℕ, ∀ m ≥ M, kseq (2 * m) = 0 := by rfl
@[simp, grind =] theorem condI'_iff (kseq : ℕ → ℕ) :
    CondI' kseq ↔ ∃ M : ℕ, ∀ m ≥ M, kseq (2 * m) = 0 := by exact Iff.rfl

/-- Coding sequence condition `(II')`: `k_{2m+1} = 0` for all sufficiently large `m`. -/
def CondII' (kseq : ℕ → ℕ) : Prop := ∃ M : ℕ, ∀ m ≥ M, kseq (2 * m + 1) = 0
theorem condII'_def (kseq : ℕ → ℕ) :
    CondII' kseq = ∃ M : ℕ, ∀ m ≥ M, kseq (2 * m + 1) = 0 := by rfl
@[simp, grind =] theorem condII'_iff (kseq : ℕ → ℕ) :
    CondII' kseq ↔ ∃ M : ℕ, ∀ m ≥ M, kseq (2 * m + 1) = 0 := by exact Iff.rfl

theorem CondI.condI' {kseq : ℕ → ℕ} (h : CondI kseq) : CondI' kseq := ⟨0, fun m _ ↦ h m⟩
theorem CondII.condII' {kseq : ℕ → ℕ} (h : CondII kseq) : CondII' kseq := ⟨0, fun m _ ↦ h m⟩

theorem condI'_iff_finite (kseq : ℕ → ℕ) : CondI' kseq ↔ {m : ℕ | kseq (2 * m) ≠ 0}.Finite :=
  ⟨fun ⟨M, hM⟩ ↦ (Set.finite_lt_nat M).subset fun m hm ↦ by
    by_contra hmem; exact hm (hM m (Nat.le_of_not_lt (by simpa using hmem))),
   fun hfin ↦ let ⟨M, hM⟩ := hfin.bddAbove
    ⟨M + 1, fun m hm ↦ by by_contra hne; have := hM hne; omega⟩⟩

theorem condII'_iff_finite (kseq : ℕ → ℕ) :
    CondII' kseq ↔ {m : ℕ | kseq (2 * m + 1) ≠ 0}.Finite :=
  ⟨fun ⟨M, hM⟩ ↦ (Set.finite_lt_nat M).subset fun m hm ↦ by
    by_contra hmem; exact hm (hM m (Nat.le_of_not_lt (by simpa using hmem))),
   fun hfin ↦ let ⟨M, hM⟩ := hfin.bddAbove
    ⟨M + 1, fun m hm ↦ by by_contra hne; have := hM hne; omega⟩⟩

/-! ### 2. Regions `A, B, C`, Repaired Proposition, and Full-Measure Conjecture -/

/-- Region `A = {(x, y, z) ∈ △ : x + y ≤ z}`. -/
def regionA_E13E : Set (Fin 3 → ℝ) := {p ∈ projectiveTriangle | p 0 + p 1 ≤ p 2}
theorem regionA_E13E_def : regionA_E13E = {p ∈ projectiveTriangle | p 0 + p 1 ≤ p 2} := by rfl
@[simp, grind =] theorem mem_regionA_E13E_iff (p : Fin 3 → ℝ) :
    p ∈ regionA_E13E ↔ p ∈ projectiveTriangle ∧ p 0 + p 1 ≤ p 2 := by exact Iff.rfl

/-- Region `B = {(x, y, z) ∈ △ : z ≤ y}`. -/
def regionB_E13E : Set (Fin 3 → ℝ) := {p ∈ projectiveTriangle | p 2 ≤ p 1}
theorem regionB_E13E_def : regionB_E13E = {p ∈ projectiveTriangle | p 2 ≤ p 1} := by rfl
@[simp, grind =] theorem mem_regionB_E13E_iff (p : Fin 3 → ℝ) :
    p ∈ regionB_E13E ↔ p ∈ projectiveTriangle ∧ p 2 ≤ p 1 := by exact Iff.rfl

/-- Region `C = △ \ (A ∪ B) = {(x, y, z) ∈ △ : y < z ∧ z < 1 / 2}`. -/
def regionC_E13E : Set (Fin 3 → ℝ) := {p ∈ projectiveTriangle | p 1 < p 2 ∧ p 2 < 1 / 2}
theorem regionC_E13E_def :
    regionC_E13E = {p ∈ projectiveTriangle | p 1 < p 2 ∧ p 2 < 1 / 2} := by rfl
@[simp, grind =] theorem mem_regionC_E13E_iff (p : Fin 3 → ℝ) :
    p ∈ regionC_E13E ↔ p ∈ projectiveTriangle ∧ p 1 < p 2 ∧ p 2 < 1 / 2 := by exact Iff.rfl

/-- `regionC_E13E` is the exact complement `△ \ (A ∪ B)`. -/
theorem regionC_E13E_eq_diff :
    regionC_E13E = projectiveTriangle \ (regionA_E13E ∪ regionB_E13E) := by
  ext p
  simp only [mem_regionC_E13E_iff, Set.mem_sdiff, Set.mem_union, mem_regionA_E13E_iff,
    mem_regionB_E13E_iff]
  constructor
  · rintro ⟨htri, hyz, hz2⟩
    have hsum := htri.2; rw [Fin.sum_univ_three] at hsum
    exact ⟨htri, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith⟩
  · rintro ⟨htri, hnot⟩
    have hsum := htri.2; rw [Fin.sum_univ_three] at hsum
    have hna : ¬ (p 0 + p 1 ≤ p 2) := fun h ↦ hnot (Or.inl ⟨htri, h⟩)
    have hnb : ¬ (p 2 ≤ p 1) := fun h ↦ hnot (Or.inr ⟨htri, h⟩)
    exact ⟨htri, lt_of_not_ge hnb, by linarith⟩

/-- Positive-boundary refinement `A⁺ = {p ∈ A : y > 0}`. -/
def regionA_pos_E13E : Set (Fin 3 → ℝ) := {p ∈ regionA_E13E | 0 < p 1}
theorem regionA_pos_E13E_def : regionA_pos_E13E = {p ∈ regionA_E13E | 0 < p 1} := by rfl
@[simp, grind =] theorem mem_regionA_pos_E13E_iff (p : Fin 3 → ℝ) :
    p ∈ regionA_pos_E13E ↔ p ∈ regionA_E13E ∧ 0 < p 1 := by exact Iff.rfl

/-- Positive-boundary refinement `B⁺ = {p ∈ B : z > 0}`. -/
def regionB_pos_E13E : Set (Fin 3 → ℝ) := {p ∈ regionB_E13E | 0 < p 2}
theorem regionB_pos_E13E_def : regionB_pos_E13E = {p ∈ regionB_E13E | 0 < p 2} := by rfl
@[simp, grind =] theorem mem_regionB_pos_E13E_iff (p : Fin 3 → ℝ) :
    p ∈ regionB_pos_E13E ↔ p ∈ regionB_E13E ∧ 0 < p 2 := by exact Iff.rfl

/-- `T_G` maps `A⁺` into `B⁺`, with `k = 0`. -/
theorem gaussMapE13E_mem_regionB_pos {p : Fin 3 → ℝ} (hp : p ∈ regionA_pos_E13E) :
    p ∈ gaussSubtriE13E 0 ∧ gaussIdxE13E p = 0 ∧ gaussMapE13E p ∈ regionB_pos_E13E := by
  rcases hp with ⟨⟨htri, hxy_le⟩, hy⟩
  have h0 : p ∈ gaussSubtriE13E 0 := by
    rw [mem_gaussSubtriE13E_iff]
    exact ⟨htri, by rw [Nat.cast_zero, zero_mul]; exact htri.1 0,
      by rw [Nat.cast_zero, zero_add, one_mul]; linarith⟩
  have hk : gaussIdxE13E p = 0 := gaussIdxE13E_eq_of_mem h0
  have hz : 0 < p 2 := by linarith [htri.1 0]
  have hden : 0 < p 1 + p 2 := add_pos hy hz
  refine ⟨h0, hk, ?_⟩
  rw [mem_regionB_pos_E13E_iff, mem_regionB_E13E_iff]
  refine ⟨⟨gaussMapE13E_mem_projectiveTriangle htri hz, ?_⟩, ?_⟩
  · rw [gaussMapE13E_apply, hk, gaussMapE13EPiece_apply, vec3_1, vec3_2, Nat.cast_zero, zero_add,
      one_mul]
    exact (div_le_div_iff_of_pos_right hden).2 (by linarith)
  · rw [gaussMapE13E_apply, hk, gaussMapE13EPiece_apply, vec3_2]; exact div_pos hy hden

/-- `T_G` maps `B⁺` into `A⁺`. -/
theorem gaussMapE13E_mem_regionA_pos {p : Fin 3 → ℝ} (hp : p ∈ regionB_pos_E13E) :
    p ∈ gaussSubtriE13E (gaussIdxE13E p) ∧ gaussMapE13E p ∈ regionA_pos_E13E := by
  rcases hp with ⟨⟨htri, hzy⟩, hz⟩
  have hmem := mem_gaussSubtriE13E_gaussIdxE13E htri hz
  have hmem_raw := (mem_gaussSubtriE13E_iff _ _).1 hmem
  have hden : 0 < p 1 + p 2 := add_pos (lt_of_lt_of_le hz hzy) hz
  refine ⟨hmem, ?_⟩
  rw [mem_regionA_pos_E13E_iff, mem_regionA_E13E_iff]
  refine ⟨⟨gaussMapE13E_mem_projectiveTriangle htri hz, ?_⟩, ?_⟩
  · rw [gaussMapE13E_apply, gaussMapE13EPiece_apply, vec3_0, vec3_1, vec3_2, ← add_div,
      div_le_div_iff_of_pos_right hden]
    linarith
  · rw [gaussMapE13E_apply, gaussMapE13EPiece_apply, vec3_1]
    exact div_pos (sub_pos.2 hmem_raw.2.2) hden

private lemma iterate_pingpong_E13E {p : Fin 3 → ℝ} :
    (p ∈ regionA_pos_E13E → ∀ m, gaussMapE13E^[2 * m] p ∈ regionA_pos_E13E ∧
        gaussMapE13E^[2 * m + 1] p ∈ regionB_pos_E13E) ∧
    (p ∈ regionB_pos_E13E → ∀ m, gaussMapE13E^[2 * m] p ∈ regionB_pos_E13E ∧
        gaussMapE13E^[2 * m + 1] p ∈ regionA_pos_E13E) := by
  have stepA : ∀ q, q ∈ regionA_pos_E13E → gaussMapE13E q ∈ regionB_pos_E13E :=
    fun _ hq ↦ (gaussMapE13E_mem_regionB_pos hq).2.2
  have stepB : ∀ q, q ∈ regionB_pos_E13E → gaussMapE13E q ∈ regionA_pos_E13E :=
    fun _ hq ↦ (gaussMapE13E_mem_regionA_pos hq).2
  constructor
  · intro hp m; induction m with
    | zero => exact ⟨hp, stepA _ hp⟩
    | succ m ih =>
      have h2 : gaussMapE13E^[2 * (m + 1)] p ∈ regionA_pos_E13E := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply']
        exact stepB _ ih.2
      exact ⟨h2, by rw [Function.iterate_succ_apply']; exact stepA _ h2⟩
  · intro hp m; induction m with
    | zero => exact ⟨hp, stepB _ hp⟩
    | succ m ih =>
      have h2 : gaussMapE13E^[2 * (m + 1)] p ∈ regionB_pos_E13E := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply']
        exact stepA _ ih.2
      exact ⟨h2, by rw [Function.iterate_succ_apply']; exact stepB _ h2⟩

/-- Every point in `A⁺` satisfies `(I)` along the `gaussMapE13E`-orbit. -/
theorem condI_of_mem_regionA_pos {p : Fin 3 → ℝ} (hp : p ∈ regionA_pos_E13E) :
    CondI (fun m ↦ gaussIdxE13E (gaussMapE13E^[m] p)) := fun m ↦
  (gaussMapE13E_mem_regionB_pos ((iterate_pingpong_E13E.1 hp) m).1).2.1

/-- Every point in `B⁺` satisfies `(II)` along the `gaussMapE13E`-orbit. -/
theorem condII_of_mem_regionB_pos {p : Fin 3 → ℝ} (hp : p ∈ regionB_pos_E13E) :
    CondII (fun m ↦ gaussIdxE13E (gaussMapE13E^[m] p)) := fun m ↦
  (gaussMapE13E_mem_regionB_pos ((iterate_pingpong_E13E.2 hp) m).2).2.1

/-- Every point in `T_G^{-2M}(A⁺)` satisfies `(I')` along the `gaussMapE13E`-orbit. -/
theorem condI'_of_iterate_mem_regionA_pos {p : Fin 3 → ℝ} {M : ℕ}
    (hp : gaussMapE13E^[2 * M] p ∈ regionA_pos_E13E) :
    CondI' (fun m ↦ gaussIdxE13E (gaussMapE13E^[m] p)) := by
  refine ⟨M, fun m hm ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  dsimp only
  rw [show 2 * (M + r) = 2 * r + 2 * M by omega, Function.iterate_add_apply]
  exact condI_of_mem_regionA_pos hp r

/-- Every point in `T_G^{-2M}(B⁺)` satisfies `(II')` along the `gaussMapE13E`-orbit. -/
theorem condII'_of_iterate_mem_regionB_pos {p : Fin 3 → ℝ} {M : ℕ}
    (hp : gaussMapE13E^[2 * M] p ∈ regionB_pos_E13E) :
    CondII' (fun m ↦ gaussIdxE13E (gaussMapE13E^[m] p)) := by
  refine ⟨M, fun m hm ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  dsimp only
  rw [show 2 * (M + r) + 1 = (2 * r + 1) + 2 * M by omega, Function.iterate_add_apply]
  exact condII_of_mem_regionB_pos hp r

/-- Version of `condI_of_mem_regionA_pos` for `gaussSeq (fareySeq 1 perm13 1 p)` off `x = k z`. -/
theorem condI_gaussSeq_of_mem_regionA_pos {p : Fin 3 → ℝ} (hp : p ∈ regionA_pos_E13E)
    (havoid : ∀ m (k : ℕ), 1 ≤ k → (gaussMapE13E^[m] p) 0 ≠ (k : ℝ) * (gaussMapE13E^[m] p) 2) :
    CondI (gaussSeq (fareySeq 1 perm13 1 p)) := by
  have hz : ∀ m, 0 < (gaussMapE13E^[m] p) 2 := fun m ↦ by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [← two_mul]
      have ha := ((iterate_pingpong_E13E.1 hp) r).1
      linarith [ha.1.1.1 0, ha.1.2, ha.2]
    · exact (((iterate_pingpong_E13E.1 hp) r).2).2
  intro m
  rw [gaussSeq_e13e_eq_orbit hp.1.1 hz havoid (2 * m)]
  exact condI_of_mem_regionA_pos hp m

/-- Version of `condII_of_mem_regionB_pos` for `gaussSeq (fareySeq 1 perm13 1 p)` off
`x = k z`. -/
theorem condII_gaussSeq_of_mem_regionB_pos {p : Fin 3 → ℝ} (hp : p ∈ regionB_pos_E13E)
    (havoid : ∀ m (k : ℕ), 1 ≤ k → (gaussMapE13E^[m] p) 0 ≠ (k : ℝ) * (gaussMapE13E^[m] p) 2) :
    CondII (gaussSeq (fareySeq 1 perm13 1 p)) := by
  have hz : ∀ m, 0 < (gaussMapE13E^[m] p) 2 := fun m ↦ by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [← two_mul]; exact (((iterate_pingpong_E13E.2 hp) r).1).2
    · have ha := ((iterate_pingpong_E13E.2 hp) r).2
      linarith [ha.1.1.1 0, ha.1.2, ha.2]
  intro m
  rw [gaussSeq_e13e_eq_orbit hp.1.1 hz havoid (2 * m + 1)]
  exact condII_of_mem_regionB_pos hp m

/-- Version of `condI'_of_iterate_mem_regionA_pos` for `gaussSeq (fareySeq 1 perm13 1 p)`. -/
theorem condI'_gaussSeq_of_iterate_mem_regionA_pos {p : Fin 3 → ℝ} {M : ℕ}
    (hp : p ∈ projectiveTriangle) (hz : ∀ m, 0 < (gaussMapE13E^[m] p) 2)
    (havoid : ∀ m (k : ℕ), 1 ≤ k → (gaussMapE13E^[m] p) 0 ≠ (k : ℝ) * (gaussMapE13E^[m] p) 2)
    (hM : gaussMapE13E^[2 * M] p ∈ regionA_pos_E13E) :
    CondI' (gaussSeq (fareySeq 1 perm13 1 p)) := by
  obtain ⟨K, hK⟩ := condI'_of_iterate_mem_regionA_pos hM
  refine ⟨K, fun m hm ↦ ?_⟩
  rw [gaussSeq_e13e_eq_orbit hp hz havoid (2 * m)]
  exact hK m hm

/-- Version of `condII'_of_iterate_mem_regionB_pos` for `gaussSeq (fareySeq 1 perm13 1 p)`. -/
theorem condII'_gaussSeq_of_iterate_mem_regionB_pos {p : Fin 3 → ℝ} {M : ℕ}
    (hp : p ∈ projectiveTriangle) (hz : ∀ m, 0 < (gaussMapE13E^[m] p) 2)
    (havoid : ∀ m (k : ℕ), 1 ≤ k → (gaussMapE13E^[m] p) 0 ≠ (k : ℝ) * (gaussMapE13E^[m] p) 2)
    (hM : gaussMapE13E^[2 * M] p ∈ regionB_pos_E13E) :
    CondII' (gaussSeq (fareySeq 1 perm13 1 p)) := by
  obtain ⟨K, hK⟩ := condII'_of_iterate_mem_regionB_pos hM
  refine ⟨K, fun m hm ↦ ?_⟩
  rw [gaussSeq_e13e_eq_orbit hp hz havoid (2 * m + 1)]
  exact hK m hm

/-- Backward invariance `T_G⁻¹(C) ⊆ C` on `{p ∈ △ : 0 < p 2}`. -/
theorem gaussMapE13E_preimage_regionC_subset {p : Fin 3 → ℝ} (hp : p ∈ projectiveTriangle)
    (hz : 0 < p 2) (hC : gaussMapE13E p ∈ regionC_E13E) : p ∈ regionC_E13E := by
  rw [regionC_E13E_eq_diff, Set.mem_sdiff, Set.mem_union]
  refine ⟨hp, ?_⟩
  rintro (hpA | hpB)
  · by_cases hy : 0 < p 1
    · have hB := (gaussMapE13E_mem_regionB_pos ⟨hpA, hy⟩).2.2
      rw [regionC_E13E_eq_diff] at hC; exact hC.2 (Or.inr hB.1)
    · have hy0 : p 1 = 0 := le_antisymm (not_lt.1 hy) (hp.1 1)
      have hz' : (gaussMapE13E p) 2 = 0 := by
        rw [gaussMapE13E_apply, gaussMapE13EPiece_apply, vec3_2, hy0, zero_div]
      linarith [hC.1.1 1, hC.2.1, hz']
  · have hA := (gaussMapE13E_mem_regionA_pos ⟨hpB, hz⟩).2
    rw [regionC_E13E_eq_diff] at hC; exact hC.2 (Or.inl hA.1)

/-- Any point avoiding `{z = 0}` whose `gaussMapE13E`-orbit satisfies neither `(I')` nor `(II')`
stays forever in `regionC_E13E`. -/
theorem not_condI'_condII'_subset_iInter_C {p : Fin 3 → ℝ} (hp : p ∈ projectiveTriangle)
    (hz : ∀ m, 0 < (gaussMapE13E^[m] p) 2)
    (h1 : ¬ CondI' (fun m ↦ gaussIdxE13E (gaussMapE13E^[m] p)))
    (h2 : ¬ CondII' (fun m ↦ gaussIdxE13E (gaussMapE13E^[m] p))) (m : ℕ) :
    gaussMapE13E^[m] p ∈ regionC_E13E := by
  by_contra hnotC
  have hqm := orbit_mem_projectiveTriangle hp hz m
  rw [regionC_E13E_eq_diff, Set.mem_sdiff, not_and, not_not, Set.mem_union] at hnotC
  rcases hnotC hqm with hmA | hmB
  · have hy : 0 < (gaussMapE13E^[m] p) 1 := by
      by_contra! hle
      have hy0 : (gaussMapE13E^[m] p) 1 = 0 := le_antisymm hle (hqm.1 1)
      have hz1 : (gaussMapE13E^[m + 1] p) 2 = 0 := by
        rw [Function.iterate_succ_apply', gaussMapE13E_apply, gaussMapE13EPiece_apply, vec3_2,
          hy0, zero_div]
      linarith [hz (m + 1)]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [← two_mul] at hmA hy; exact h1 (condI'_of_iterate_mem_regionA_pos ⟨hmA, hy⟩)
    · have hB := (gaussMapE13E_mem_regionB_pos ⟨hmA, hy⟩).2.2
      rw [← Function.iterate_succ_apply' gaussMapE13E, Nat.succ_eq_add_one,
        show (2 * r + 1) + 1 = 2 * (r + 1) by omega] at hB
      exact h2 (condII'_of_iterate_mem_regionB_pos hB)
  · rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [← two_mul] at hmB; exact h2 (condII'_of_iterate_mem_regionB_pos ⟨hmB, hz (2 * r)⟩)
    · have hA := (gaussMapE13E_mem_regionA_pos ⟨hmB, hz (2 * r + 1)⟩).2
      rw [← Function.iterate_succ_apply' gaussMapE13E, Nat.succ_eq_add_one,
        show (2 * r + 1) + 1 = 2 * (r + 1) by omega] at hA
      exact h1 (condI'_of_iterate_mem_regionA_pos hA)

private lemma triMeasure_box_pos {S : Set (Fin 3 → ℝ)} (hSm : MeasurableSet S)
    {a₀ b₀ a₁ b₁ : ℝ} (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀) (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁)
    (hb : b₀ + b₁ ≤ 1)
    (hsub : ∀ x y, a₀ < x → x < b₀ → a₁ < y → y < b₁ → ![x, y, 1 - x - y] ∈ S) :
    0 < triMeasure S := by
  let a : Fin 2 → ℝ := ![a₀, a₁]
  let b : Fin 2 → ℝ := ![b₀, b₁]
  let U : Set (Fin 2 → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)
  have hU_sub : U ⊆ tri2DToProj ⁻¹' S ∩ tri2D := fun p hp ↦ by
    simp only [U, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies] at hp
    have h0 := hp 0; have h1 := hp 1
    dsimp [a, b] at h0 h1
    exact ⟨hsub (p 0) (p 1) h0.1 h0.2 h1.1 h1.2, by linarith, by linarith, by linarith⟩
  have hvol : 0 < MeasureTheory.volume U := by
    dsimp [U]; rw [Real.volume_pi_Ioo, Fin.prod_univ_two]
    dsimp [a, b]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hab₀)).ne'
      (ENNReal.ofReal_pos.2 (sub_pos.2 hab₁)).ne'
  rw [triMeasure_def, MeasureTheory.Measure.map_apply measurable_tri2DToProj hSm,
    MeasureTheory.Measure.restrict_apply (hSm.preimage measurable_tri2DToProj)]
  exact lt_of_lt_of_le hvol (MeasureTheory.measure_mono hU_sub)

/-- Region `A` (in fact `A⁺`) has strictly positive 2D Lebesgue measure on `△`. -/
theorem triMeasure_regionA_pos : 0 < triMeasure regionA_E13E := by
  have hSm : MeasurableSet regionA_E13E := by
    have h : regionA_E13E = projectiveTriangle ∩ {p : Fin 3 → ℝ | p 0 + p 1 ≤ p 2} := by
      ext p; exact mem_regionA_E13E_iff p
    rw [h]; exact measurableSet_projectiveTriangle.inter
      (measurableSet_le ((measurable_pi_apply 0).add (measurable_pi_apply 1))
        (measurable_pi_apply 2))
  refine triMeasure_box_pos hSm (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) fun x y hx0 hxb hy0 hyb ↦ ?_
  have hp2d : ![x, y] ∈ tri2D := by
    rw [mem_tri2D_iff]; change 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1
    exact ⟨hx0.le, hy0.le, by linarith⟩
  exact ⟨(tri2DToProj_mem_projectiveTriangle_iff ![x, y]).2 hp2d,
    by rw [vec3_0, vec3_1, vec3_2]; linarith⟩

/-- Region `B` (in fact `B⁺`) has strictly positive 2D Lebesgue measure on `△`. -/
theorem triMeasure_regionB_pos : 0 < triMeasure regionB_E13E := by
  have hSm : MeasurableSet regionB_E13E := by
    have h : regionB_E13E = projectiveTriangle ∩ {p : Fin 3 → ℝ | p 2 ≤ p 1} := by
      ext p; exact mem_regionB_E13E_iff p
    rw [h]; exact measurableSet_projectiveTriangle.inter
      (measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 1))
  refine triMeasure_box_pos hSm (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1 / 4)
    (by norm_num) (by norm_num : (5 / 8 : ℝ) < 3 / 4) (by norm_num) fun x y hx0 hxb hy0 hyb ↦ ?_
  have hp2d : ![x, y] ∈ tri2D := by
    rw [mem_tri2D_iff]; change 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1
    exact ⟨by linarith, by linarith, by linarith⟩
  exact ⟨(tri2DToProj_mem_projectiveTriangle_iff ![x, y]).2 hp2d,
    by rw [vec3_1, vec3_2]; linarith⟩

/-- Conjecture `conj:e-13-e-full-measure`: `(I')` or `(II')` holds on a subset of `△` of full
2D Lebesgue measure (its complement in `△` has `triMeasure = 0`). -/
def ConjE13EFullMeasure : Prop :=
  triMeasure (projectiveTriangle \ {p ∈ projectiveTriangle |
    HasInfinitelyManyZeros (fareySeq 1 perm13 1 p) ∧
    (CondI' (gaussSeq (fareySeq 1 perm13 1 p)) ∨
      CondII' (gaussSeq (fareySeq 1 perm13 1 p)))}) = 0
theorem conjE13EFullMeasure_def : ConjE13EFullMeasure =
    (triMeasure (projectiveTriangle \ {p ∈ projectiveTriangle |
      HasInfinitelyManyZeros (fareySeq 1 perm13 1 p) ∧
      (CondI' (gaussSeq (fareySeq 1 perm13 1 p)) ∨
        CondII' (gaussSeq (fareySeq 1 perm13 1 p)))}) = 0) := by rfl
@[simp, grind =] theorem conjE13EFullMeasure_iff : ConjE13EFullMeasure ↔
    triMeasure (projectiveTriangle \ {p ∈ projectiveTriangle |
      HasInfinitelyManyZeros (fareySeq 1 perm13 1 p) ∧
      (CondI' (gaussSeq (fareySeq 1 perm13 1 p)) ∨
        CondII' (gaussSeq (fareySeq 1 perm13 1 p)))}) = 0 := by exact Iff.rfl

/-- Erratum counterexample (`A` boundary `y = 0`): `(1/2, 0, 1/2) ∈ A` has `k₀ = 1 ≠ 0` and
maps to `(0, 1, 0)`. -/
theorem counterexample_prop_e13e_ABC_boundary_A :
    let p : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
    p ∈ regionA_E13E ∧ gaussIdxE13E p = 1 ∧ gaussIdxE13E p ≠ 0 ∧
      gaussMapE13E p = ![0, 1, 0] := by
  intro p
  have htri : p ∈ projectiveTriangle := ⟨fun j ↦ by fin_cases j <;> norm_num [p],
    by rw [Fin.sum_univ_three]; norm_num [p]⟩
  have hk : gaussIdxE13E p = 1 := by rw [gaussIdxE13E_apply]; norm_num [p]
  have hmap : gaussMapE13E p = ![0, 1, 0] := by
    rw [gaussMapE13E_apply, hk, gaussMapE13EPiece_apply]
    ext i; fin_cases i <;> norm_num [p]
  exact ⟨⟨htri, by norm_num [p]⟩, hk, by omega, hmap⟩

/-- Erratum counterexample (`A` vertex `(0, 0, 1)`): `(0, 0, 1) ∈ A`, yet
`T_G(0, 0, 1) = (0, 1, 0)` lies outside `⋃ k, △_k^G`. -/
theorem counterexample_prop_e13e_ABC_vertex_A :
    let p : Fin 3 → ℝ := ![0, 0, 1]
    p ∈ regionA_E13E ∧ gaussMapE13E p = ![0, 1, 0] ∧
      ![(0 : ℝ), 1, 0] ∉ ⋃ k : ℕ, gaussSubtriE13E k := by
  intro p
  have htri : p ∈ projectiveTriangle := ⟨fun j ↦ by fin_cases j <;> norm_num [p],
    by rw [Fin.sum_univ_three]; norm_num [p]⟩
  have hk : gaussIdxE13E p = 0 := by rw [gaussIdxE13E_apply]; norm_num [p]
  have hmap : gaussMapE13E p = ![0, 1, 0] := by
    rw [gaussMapE13E_apply, hk, gaussMapE13EPiece_apply]
    ext i; fin_cases i <;> norm_num [p]
  have hnotin : ![(0 : ℝ), 1, 0] ∉ ⋃ k : ℕ, gaussSubtriE13E k := by
    rw [iUnion_gaussSubtriE13E_eq, Set.mem_ofPred_eq]; rintro ⟨_, h0⟩; norm_num at h0
  exact ⟨⟨htri, by norm_num [p]⟩, hmap, hnotin⟩

/-! ### 3. Hidden `ℝ²` Reduction `prop:e-13-e-R2` and Commutative Diagram -/

/-- Backward-continued-fraction-type 1D map `F(γ) = ⌈1 / γ⌉ - 1 / γ`. -/
noncomputable def fMap (γ : ℝ) : ℝ := (Nat.ceil (1 / γ) : ℝ) - 1 / γ
theorem fMap_def (γ : ℝ) : fMap γ = (Nat.ceil (1 / γ) : ℝ) - 1 / γ := by rfl
@[simp, grind =] theorem fMap_apply (γ : ℝ) :
    fMap γ = (Nat.ceil (1 / γ) : ℝ) - 1 / γ := by rfl

/-- Repaired `k`-th branch `F_k(γ) = k + 2 - 1 / γ` on `I_k = [1/(k+2), 1/(k+1))`. -/
noncomputable def fMapK (k : ℕ) (γ : ℝ) : ℝ := (k : ℝ) + 2 - 1 / γ
theorem fMapK_def (k : ℕ) (γ : ℝ) : fMapK k γ = (k : ℝ) + 2 - 1 / γ := by rfl
@[simp, grind =] theorem fMapK_apply (k : ℕ) (γ : ℝ) :
    fMapK k γ = (k : ℝ) + 2 - 1 / γ := by rfl

/-- Interval `I_k = [1 / (k + 2), 1 / (k + 1))`. -/
noncomputable def fInterval (k : ℕ) : Set ℝ := Set.Ico (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1))
theorem fInterval_def (k : ℕ) :
    fInterval k = Set.Ico (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1)) := by rfl
@[simp, grind =] theorem mem_fInterval_iff (k : ℕ) (γ : ℝ) :
    γ ∈ fInterval k ↔ 1 / ((k : ℝ) + 2) ≤ γ ∧ γ < 1 / ((k : ℝ) + 1) := by exact Iff.rfl

/-- `F(γ) = F_k(γ)` and `⌈1 / γ⌉₊ = k + 2` whenever `γ ∈ I_k`. -/
theorem fMap_eq_fMapK_of_mem_fInterval {k : ℕ} {γ : ℝ} (hγ : γ ∈ fInterval k) :
    Nat.ceil (1 / γ) = k + 2 ∧ fMap γ = fMapK k γ := by
  rw [mem_fInterval_iff] at hγ
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hγpos : 0 < γ := lt_of_lt_of_le (one_div_pos.2 hk2) hγ.1
  have hlo : (k : ℝ) + 1 < 1 / γ := (lt_one_div hγpos hk1).1 hγ.2
  have hhi : 1 / γ ≤ (k : ℝ) + 2 := (one_div_le hk2 hγpos).1 hγ.1
  have hceil : Nat.ceil (1 / γ) = k + 2 := by
    rw [Nat.ceil_eq_iff (by omega)]; push_cast; exact ⟨by linarith, by linarith⟩
  refine ⟨hceil, ?_⟩
  rw [fMap_apply, fMapK_apply, hceil]; push_cast; ring

/-- `F`-coding sequence `m ↦ ⌈1 / F^m(γ)⌉₊ - 2` of `γ ∈ (0, 1)`. -/
noncomputable def fCodingSeq (γ : ℝ) (m : ℕ) : ℕ := Nat.ceil (1 / (fMap^[m] γ)) - 2
theorem fCodingSeq_def (γ : ℝ) (m : ℕ) :
    fCodingSeq γ m = Nat.ceil (1 / (fMap^[m] γ)) - 2 := by rfl
@[simp, grind =] theorem fCodingSeq_apply (γ : ℝ) (m : ℕ) :
    fCodingSeq γ m = Nat.ceil (1 / (fMap^[m] γ)) - 2 := by rfl

/-- Whenever `F^m(γ) ∈ (0, 1)`, `F^m(γ) ∈ I_{fCodingSeq γ m}`. -/
theorem mem_fInterval_fCodingSeq_of_mem_Ioo {γ : ℝ} {m : ℕ} (h : fMap^[m] γ ∈ Set.Ioo 0 1) :
    fMap^[m] γ ∈ fInterval (fCodingSeq γ m) := by
  have hgt : 1 < 1 / fMap^[m] γ := one_lt_one_div h.1 h.2
  have hle : 1 / fMap^[m] γ ≤ (Nat.ceil (1 / fMap^[m] γ) : ℝ) := Nat.le_ceil _
  have h2 : 2 ≤ Nat.ceil (1 / fMap^[m] γ) := by
    by_contra! hlt
    have h1 : (Nat.ceil (1 / fMap^[m] γ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hlt
    linarith
  have hk_add : fCodingSeq γ m + 2 = Nat.ceil (1 / fMap^[m] γ) := by rw [fCodingSeq_apply]; omega
  have hceil := (Nat.ceil_eq_iff (by omega : Nat.ceil (1 / fMap^[m] γ) ≠ 0)).1 rfl
  rw [← hk_add] at hceil
  have hk1 : (0 : ℝ) < (fCodingSeq γ m : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (fCodingSeq γ m : ℝ) + 2 := by positivity
  rw [mem_fInterval_iff]
  refine ⟨(one_div_le h.1 hk2).1 ?_, (lt_one_div hk1 h.1).1 ?_⟩ <;>
    [push_cast at hceil; push_cast at hceil] <;> linarith [hceil.1, hceil.2]

/-- Projection `π_A(x, y, z) = y / (x + y)` on `A \ {(0, 0, 1)}`. -/
noncomputable def piA (p : Fin 3 → ℝ) : ℝ := p 1 / (p 0 + p 1)
theorem piA_def (p : Fin 3 → ℝ) : piA p = p 1 / (p 0 + p 1) := by rfl
@[simp, grind =] theorem piA_apply (p : Fin 3 → ℝ) : piA p = p 1 / (p 0 + p 1) := by rfl

/-- Projection `π_B(x, y, z) = z / (x + z)` on `B \ {(0, 1, 0)}`. -/
noncomputable def piB (p : Fin 3 → ℝ) : ℝ := p 2 / (p 0 + p 2)
theorem piB_def (p : Fin 3 → ℝ) : piB p = p 2 / (p 0 + p 2) := by rfl
@[simp, grind =] theorem piB_apply (p : Fin 3 → ℝ) : piB p = p 2 / (p 0 + p 2) := by rfl

/-- Commutative diagram identity `π_B ∘ T_0^G = π_A`. -/
theorem piB_gaussMapE13EPiece_zero {p : Fin 3 → ℝ} (h12 : 0 < p 1 + p 2) (h01 : 0 < p 0 + p 1) :
    piB (gaussMapE13EPiece 0 p) = piA p := by
  rw [piB_apply, piA_apply, gaussMapE13EPiece_apply, vec3_0, vec3_2, Nat.cast_zero, zero_mul,
    sub_zero]
  field_simp [h12.ne', h01.ne']

/-- Commutative diagram identity `π_A ∘ T_k^G = F_k ∘ π_B`. -/
theorem piA_gaussMapE13EPiece_eq_fMapK {k : ℕ} {p : Fin 3 → ℝ} (h12 : 0 < p 1 + p 2)
    (hz : 0 < p 2) (h02 : 0 < p 0 + p 2) :
    piA (gaussMapE13EPiece k p) = fMapK k (piB p) := by
  have hd : (p 0 - (k : ℝ) * p 2) / (p 1 + p 2) +
      (((k : ℝ) + 1) * p 2 - p 0) / (p 1 + p 2) = p 2 / (p 1 + p 2) := by
    rw [← add_div]; congr 1; ring
  have hpiB_inv : 1 / piB p = (p 0 + p 2) / p 2 := by
    rw [piB_apply, div_eq_iff (div_ne_zero hz.ne' h02.ne'), div_mul_div_comm,
      mul_comm (p 0 + p 2), div_self (mul_ne_zero hz.ne' h02.ne')]
  rw [piA_apply, fMapK_apply, hpiB_inv, gaussMapE13EPiece_apply, vec3_0, vec3_1, hd,
    div_div_eq_mul_div, div_mul_cancel₀ _ h12.ne', sub_div, mul_div_cancel_right₀ _ hz.ne',
    add_div, div_self hz.ne']
  ring

/-- `prop:e-13-e-R2` for `p ∈ B` whose `T_G`-orbit stays strictly positive: semi-conjugacy
`π_B ∘ T_G^{2m} = F^m ∘ π_B` and coding reduction `{k_0, 0, k_1, 0, ...}`. -/
theorem prop_e13e_R2_B {p : Fin 3 → ℝ} (hp : p ∈ regionB_E13E)
    (hpos : ∀ m j, 0 < (gaussMapE13E^[m] p) j) :
    piB p ∈ Set.Ioo 0 1 ∧
      (∀ m, fMap^[m] (piB p) ∈ Set.Ioo 0 1) ∧
      (∀ m, piB (gaussMapE13E^[2 * m] p) = fMap^[m] (piB p)) ∧
      (∀ m, piA (gaussMapE13E^[2 * m + 1] p) = fMap^[m + 1] (piB p)) ∧
      (∀ m, gaussIdxE13E (gaussMapE13E^[2 * m] p) = fCodingSeq (piB p) m) ∧
      (∀ m, gaussIdxE13E (gaussMapE13E^[2 * m + 1] p) = 0) ∧
      HasInfinitelyManyZeros (fareySeq 1 perm13 1 p) ∧
      (∀ m, gaussSeq (fareySeq 1 perm13 1 p) (2 * m) = fCodingSeq (piB p) m) ∧
      (∀ m, gaussSeq (fareySeq 1 perm13 1 p) (2 * m + 1) = 0) := by
  have hpB : p ∈ regionB_pos_E13E := ⟨hp, hpos 0 2⟩
  have hpiB0 : piB p ∈ Set.Ioo 0 1 := by
    rw [piB_apply, Set.mem_Ioo]
    exact ⟨div_pos (hpos 0 2) (add_pos (hpos 0 0) (hpos 0 2)),
      (div_lt_one (add_pos (hpos 0 0) (hpos 0 2))).2 (lt_add_of_pos_left _ (hpos 0 0))⟩
  have hstep : ∀ q, q ∈ regionB_pos_E13E → (∀ j, 0 < q j) → (∀ j, 0 < (gaussMapE13E q) j) →
      fMap (piB q) = piA (gaussMapE13E q) ∧ piB (gaussMapE13E^[2] q) = fMap (piB q) ∧
      gaussIdxE13E q = fCodingSeq (piB q) 0 ∧ fMap (piB q) ∈ Set.Ioo 0 1 :=
    fun q hqB hqpos hq1pos ↦ by
      let k := gaussIdxE13E q
      have hqmem :=
        (mem_gaussSubtriE13E_iff k q).1 (mem_gaussSubtriE13E_gaussIdxE13E hqB.1.1 hqB.2)
      have hden : 0 < q 1 + q 2 := add_pos (hqpos 1) (hqpos 2)
      have h02 : 0 < q 0 + q 2 := add_pos (hqpos 0) (hqpos 2)
      have hq_strict : (k : ℝ) * q 2 < q 0 := by
        have h0 := hq1pos 0
        rw [gaussMapE13E_apply, gaussMapE13EPiece_apply, vec3_0] at h0
        exact sub_pos.1 ((div_pos_iff_of_pos_right hden).1 h0)
      have hpi_Ico : piB q ∈ fInterval k := by
        rw [mem_fInterval_iff, piB_apply]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        exact ⟨(div_le_div_iff₀ hk2 h02).2 (by linarith [hqmem.2.2]),
          (div_lt_div_iff₀ h02 hk1).2 (by linarith)⟩
      have hf_eq := fMap_eq_fMapK_of_mem_fInterval hpi_Ico
      have hq1_idx : gaussIdxE13E (gaussMapE13E q) = 0 :=
        (gaussMapE13E_mem_regionB_pos (gaussMapE13E_mem_regionA_pos hqB).2).2.1
      have hpiA_eq : piA (gaussMapE13E q) = fMap (piB q) := by
        rw [gaussMapE13E_apply, piA_gaussMapE13EPiece_eq_fMapK hden (hqpos 2) h02, hf_eq.2]
      have hpiB2 : piB (gaussMapE13E^[2] q) = fMap (piB q) := by
        rw [Function.iterate_succ_apply', Function.iterate_one, gaussMapE13E_apply, hq1_idx,
          piB_gaussMapE13EPiece_zero (add_pos (hq1pos 1) (hq1pos 2))
            (add_pos (hq1pos 0) (hq1pos 1)),
          hpiA_eq]
      have hcod : k = fCodingSeq (piB q) 0 := by
        rw [fCodingSeq_apply, Function.iterate_zero_apply, hf_eq.1]; omega
      have hfIoo : fMap (piB q) ∈ Set.Ioo 0 1 := by
        rw [← hpiA_eq, piA_apply, Set.mem_Ioo]
        exact ⟨div_pos (hq1pos 1) (add_pos (hq1pos 0) (hq1pos 1)),
          (div_lt_one (add_pos (hq1pos 0) (hq1pos 1))).2 (lt_add_of_pos_left _ (hq1pos 0))⟩
      exact ⟨hpiA_eq.symm, hpiB2, hcod, hfIoo⟩
  have hmain : ∀ m, fMap^[m] (piB p) ∈ Set.Ioo 0 1 ∧
      piB (gaussMapE13E^[2 * m] p) = fMap^[m] (piB p) := fun m ↦ by
    induction m with
    | zero => exact ⟨hpiB0, rfl⟩
    | succ m ih =>
      have hs := hstep (gaussMapE13E^[2 * m] p) ((iterate_pingpong_E13E.2 hpB) m).1 (hpos (2 * m))
        (by simpa [← Function.iterate_succ_apply'] using hpos (2 * m + 1))
      have h2m2 : gaussMapE13E^[2 * (m + 1)] p = gaussMapE13E^[2] (gaussMapE13E^[2 * m] p) := by
        rw [show 2 * (m + 1) = 2 + 2 * m by omega, Function.iterate_add_apply]
      rw [Function.iterate_succ_apply', ← ih.2]
      exact ⟨hs.2.2.2, by rw [h2m2]; exact hs.2.1⟩
  have hs_at : ∀ m, fMap (piB (gaussMapE13E^[2 * m] p)) =
      piA (gaussMapE13E (gaussMapE13E^[2 * m] p)) ∧
      gaussIdxE13E (gaussMapE13E^[2 * m] p) = fCodingSeq (piB (gaussMapE13E^[2 * m] p)) 0 :=
    fun m ↦
      have h := hstep (gaussMapE13E^[2 * m] p) ((iterate_pingpong_E13E.2 hpB) m).1
        (hpos (2 * m)) (by simpa [← Function.iterate_succ_apply'] using hpos (2 * m + 1))
      ⟨h.1, h.2.2.1⟩
  have hidx_even : ∀ m, gaussIdxE13E (gaussMapE13E^[2 * m] p) = fCodingSeq (piB p) m := fun m ↦ by
    rw [(hs_at m).2, fCodingSeq_apply, fCodingSeq_apply, Function.iterate_zero_apply, (hmain m).2]
  have hpiA_odd : ∀ m, piA (gaussMapE13E^[2 * m + 1] p) = fMap^[m + 1] (piB p) := fun m ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← (hmain m).2]
    exact (hs_at m).1.symm
  have hidx_odd : ∀ m, gaussIdxE13E (gaussMapE13E^[2 * m + 1] p) = 0 :=
    fun m ↦ condII_of_mem_regionB_pos hpB m
  have hav := orbit_avoid_boundary_of_pos hpos
  refine ⟨hpiB0, fun m ↦ (hmain m).1, fun m ↦ (hmain m).2, hpiA_odd, hidx_even, hidx_odd,
    hasInfinitelyManyZeros_fareySeq_e13e hp.1 hav.1 hav.2, fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [gaussSeq_e13e_eq_orbit hp.1 hav.1 hav.2 (2 * m), hidx_even m]
  · rw [gaussSeq_e13e_eq_orbit hp.1 hav.1 hav.2 (2 * m + 1), hidx_odd m]

/-- `prop:e-13-e-R2` for `p ∈ A` whose `T_G`-orbit stays strictly positive: semi-conjugacy
`π_A ∘ T_G^{2m} = F^m ∘ π_A` and coding reduction `{0, k_0, 0, k_1, ...}`. -/
theorem prop_e13e_R2_A {p : Fin 3 → ℝ} (hp : p ∈ regionA_E13E)
    (hpos : ∀ m j, 0 < (gaussMapE13E^[m] p) j) :
    piA p ∈ Set.Ioo 0 1 ∧
      (∀ m, fMap^[m] (piA p) ∈ Set.Ioo 0 1) ∧
      (∀ m, piA (gaussMapE13E^[2 * m] p) = fMap^[m] (piA p)) ∧
      (∀ m, piB (gaussMapE13E^[2 * m + 1] p) = fMap^[m] (piA p)) ∧
      (∀ m, gaussIdxE13E (gaussMapE13E^[2 * m] p) = 0) ∧
      (∀ m, gaussIdxE13E (gaussMapE13E^[2 * m + 1] p) = fCodingSeq (piA p) m) ∧
      HasInfinitelyManyZeros (fareySeq 1 perm13 1 p) ∧
      (∀ m, gaussSeq (fareySeq 1 perm13 1 p) (2 * m) = 0) ∧
      (∀ m, gaussSeq (fareySeq 1 perm13 1 p) (2 * m + 1) = fCodingSeq (piA p) m) := by
  have hpA : p ∈ regionA_pos_E13E := ⟨hp, hpos 0 1⟩
  have h1 := gaussMapE13E_mem_regionB_pos hpA
  have hpos1 : ∀ m j, 0 < (gaussMapE13E^[m] (gaussMapE13E p)) j := fun m j ↦ by
    rw [← Function.iterate_succ_apply]; exact hpos (m + 1) j
  have hB := prop_e13e_R2_B h1.2.2.1 hpos1
  have h01 : 0 < p 0 + p 1 := add_pos (hpos 0 0) (hpos 0 1)
  have h12 : 0 < p 1 + p 2 := add_pos (hpos 0 1) (hpos 0 2)
  have hpiB1 : piB (gaussMapE13E p) = piA p := by
    rw [gaussMapE13E_apply, h1.2.1, piB_gaussMapE13EPiece_zero (p := p) h12 h01]
  rw [hpiB1] at hB
  have hshift : ∀ r, gaussMapE13E^[r + 1] p = gaussMapE13E^[r] (gaussMapE13E p) :=
    fun r ↦ Function.iterate_succ_apply _ _ _
  have hpiA_even : ∀ m, piA (gaussMapE13E^[2 * m] p) = fMap^[m] (piA p) := fun m ↦ by
    cases m with
    | zero => rfl
    | succ m =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, hshift (2 * m + 1)]
      exact hB.2.2.2.1 m
  have hav := orbit_avoid_boundary_of_pos hpos
  refine ⟨hB.1, hB.2.1, hpiA_even, fun m ↦ (hshift (2 * m)) ▸ hB.2.2.1 m,
    condI_of_mem_regionA_pos hpA, fun m ↦ (hshift (2 * m)) ▸ hB.2.2.2.2.1 m,
    hasInfinitelyManyZeros_fareySeq_e13e hp.1 hav.1 hav.2, fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [gaussSeq_e13e_eq_orbit hp.1 hav.1 hav.2 (2 * m)]
    exact condI_of_mem_regionA_pos hpA m
  · rw [gaussSeq_e13e_eq_orbit hp.1 hav.1 hav.2 (2 * m + 1), hshift (2 * m), hB.2.2.2.2.1 m]

/-- Fiber invariance (`fig:e-13-e-line-segments`): points on the same `π_B`-fiber in `B` with
positive orbits share the exact same `(e, 13, e)` Farey sequence. -/
theorem fareySeq_eq_of_piB_eq {p q : Fin 3 → ℝ} (hp : p ∈ regionB_E13E) (hq : q ∈ regionB_E13E)
    (hposp : ∀ m j, 0 < (gaussMapE13E^[m] p) j) (hposq : ∀ m j, 0 < (gaussMapE13E^[m] q) j)
    (hpi : piB p = piB q) : fareySeq 1 perm13 1 p = fareySeq 1 perm13 1 q := by
  have hpB := prop_e13e_R2_B hp hposp; have hqB := prop_e13e_R2_B hq hposq
  have havp := orbit_avoid_boundary_of_pos hposp
  have havq := orbit_avoid_boundary_of_pos hposq
  refine fareySeq_e13e_orbit_eq hp.1 hq.1 havp.1 havq.1 havp.2 havq.2 fun n ↦ ?_
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, hpB.2.2.2.2.1 m, hqB.2.2.2.2.1 m, hpi]
  · rw [hpB.2.2.2.2.2.1 m, hqB.2.2.2.2.2.1 m]

/-- Fiber invariance (`fig:e-13-e-line-segments`): points on the same `π_A`-fiber in `A` with
positive orbits share the exact same `(e, 13, e)` Farey sequence. -/
theorem fareySeq_eq_of_piA_eq {p q : Fin 3 → ℝ} (hp : p ∈ regionA_E13E) (hq : q ∈ regionA_E13E)
    (hposp : ∀ m j, 0 < (gaussMapE13E^[m] p) j) (hposq : ∀ m j, 0 < (gaussMapE13E^[m] q) j)
    (hpi : piA p = piA q) : fareySeq 1 perm13 1 p = fareySeq 1 perm13 1 q := by
  have hpA := prop_e13e_R2_A hp hposp; have hqA := prop_e13e_R2_A hq hposq
  have havp := orbit_avoid_boundary_of_pos hposp
  have havq := orbit_avoid_boundary_of_pos hposq
  refine fareySeq_e13e_orbit_eq hp.1 hq.1 havp.1 havq.1 havp.2 havq.2 fun n ↦ ?_
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, hpA.2.2.2.2.1 m, hqA.2.2.2.2.1 m]
  · rw [hpA.2.2.2.2.2.1 m, hqA.2.2.2.2.2.1 m, hpi]

/-- Erratum counterexample (`F_k` typo): at `γ = 1/2 ∈ I_0`, `F(1/2) = 0 ≠ 0 + 2 - 1/2`. -/
theorem counterexample_prop_e13e_R2_typo_Fk :
    (1 / 2 : ℝ) ∈ fInterval 0 ∧ fMap (1 / 2) = 0 ∧ fMap (1 / 2) ≠ (0 : ℝ) + 2 - 1 / 2 := by
  have hmem : (1 / 2 : ℝ) ∈ fInterval 0 := by rw [mem_fInterval_iff]; norm_num
  have hf : fMap (1 / 2) = 0 := by
    rw [(fMap_eq_fMapK_of_mem_fInterval hmem).2, fMapK_apply]; norm_num
  exact ⟨hmem, hf, by linarith⟩

/-- Erratum counterexample (`prop:e-13-e-R2` boundary `x = z`): `p = ![1/4, 1/2, 1/4] ∈ B` has
`fCodingSeq (π_B p) 0 = 0 ≠ 1 = gaussIdxE13E p` and `π_A(T_G(p)) = 1`. -/
theorem counterexample_prop_e13e_R2_boundary :
    let p : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
    p ∈ regionB_E13E ∧ p ≠ ![0, 1, 0] ∧ p ∈ gaussSubtriE13E 1 ∧ piB p = 1 / 2 ∧
      piB p ∈ fInterval 0 ∧ fCodingSeq (piB p) 0 = 0 ∧ gaussIdxE13E p = 1 ∧
      fCodingSeq (piB p) 0 ≠ gaussIdxE13E p ∧ piA (gaussMapE13E p) = 1 := by
  intro p
  have htri : p ∈ projectiveTriangle := ⟨fun j ↦ by fin_cases j <;> norm_num [p],
    by rw [Fin.sum_univ_three]; norm_num [p]⟩
  have hsub1 : p ∈ gaussSubtriE13E 1 := ⟨htri, by norm_num [p], by norm_num [p]⟩
  have hk : gaussIdxE13E p = 1 := gaussIdxE13E_eq_of_mem hsub1
  have hpiB : piB p = 1 / 2 := by rw [piB_apply]; norm_num [p]
  have hI0 : piB p ∈ fInterval 0 := by rw [hpiB, mem_fInterval_iff]; norm_num
  have hfc : fCodingSeq (piB p) 0 = 0 := by
    rw [fCodingSeq_apply, Function.iterate_zero_apply, (fMap_eq_fMapK_of_mem_fInterval hI0).1]
  have hpiA1 : piA (gaussMapE13E p) = 1 := by
    rw [gaussMapE13E_apply, hk, gaussMapE13EPiece_apply, piA_apply, vec3_0, vec3_1]; norm_num [p]
  exact ⟨⟨htri, by norm_num [p]⟩, fun h ↦ by have h0 := congrFun h 0; norm_num [p] at h0,
    hsub1, hpiB, hI0, hfc, hk, by omega, hpiA1⟩

/-! ### 4. Hidden `ℝ²` TRIP Maps and Classification Conjecture -/

/-- Base `ℝ²` cone spanned by columns of `baseMatrixR2 = !![0, 1; 1, 1]`. -/
def baseConeR2 : Set (Fin 2 → ℝ) :=
  {y | ∃ a : Fin 2 → ℝ, (∀ j, 0 ≤ a j) ∧ y = baseMatrixR2 *ᵥ a}
theorem baseConeR2_def : baseConeR2 =
    {y | ∃ a : Fin 2 → ℝ, (∀ j, 0 ≤ a j) ∧ y = baseMatrixR2 *ᵥ a} := by rfl
@[simp, grind =] theorem mem_baseConeR2_iff (y : Fin 2 → ℝ) :
    y ∈ baseConeR2 ↔ ∃ a : Fin 2 → ℝ, (∀ j, 0 ≤ a j) ∧ y = baseMatrixR2 *ᵥ a := by exact Iff.rfl

/-- Projective `ℝ²` base simplex `baseConeR2 ∩ {x₀ + x₁ = 1}`. -/
def baseTriangleR2 : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 0 + y 1 = 1}
theorem baseTriangleR2_def :
    baseTriangleR2 = {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 0 + y 1 = 1} := by rfl
@[simp, grind =] theorem mem_baseTriangleR2_iff (y : Fin 2 → ℝ) :
    y ∈ baseTriangleR2 ↔ 0 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 0 + y 1 = 1 := by exact Iff.rfl

/-- `baseTriangleR2` equals `baseConeR2 ∩ {y | ∑ j, y j = 1}`. -/
theorem baseTriangleR2_eq_baseConeR2_inter :
    baseTriangleR2 = {y : Fin 2 → ℝ | y ∈ baseConeR2 ∧ ∑ j, y j = 1} := by
  ext y; rw [mem_baseTriangleR2_iff, Set.mem_ofPred_eq, mem_baseConeR2_iff, Fin.sum_univ_two]
  constructor
  · rintro ⟨h0, h01, hsum⟩
    refine ⟨⟨![y 1 - y 0, y 0], fun j ↦ ?_, ?_⟩, hsum⟩
    · fin_cases j <;> simp <;> linarith
    · ext i; fin_cases i <;> simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
  · rintro ⟨⟨a, ha, rfl⟩, hsum⟩
    have hy0 : (baseMatrixR2 *ᵥ a) 0 = a 1 := by
      simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
    have hy1 : (baseMatrixR2 *ᵥ a) 1 = a 0 + a 1 := by
      simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
    rw [hy0, hy1] at hsum ⊢; exact ⟨ha 1, by linarith [ha 0], hsum⟩

/-- Permutation `σ ∈ S₂` viewed as a length-1 substitution on `Fin 2`. -/
def permSubstR2 (σ : Equiv.Perm (Fin 2)) : Substitution (Fin 2) := fun a ↦ [σ a]
theorem permSubstR2_def (σ : Equiv.Perm (Fin 2)) : permSubstR2 σ = fun a ↦ [σ a] := by rfl
@[simp, grind =] theorem permSubstR2_apply (σ : Equiv.Perm (Fin 2)) (a : Fin 2) :
    permSubstR2 σ a = [σ a] := by rfl

/-- Base `ℝ²` substitution `S₀(e, e, e) : 0 ↦ [1], 1 ↦ [0, 1]`. -/
def tripSubst0R2EEE (a : Fin 2) : List (Fin 2) := if a = 0 then [1] else [0, 1]
theorem tripSubst0R2EEE_def (a : Fin 2) :
    tripSubst0R2EEE a = if a = 0 then [1] else [0, 1] := by rfl
@[simp, grind =] theorem tripSubst0R2EEE_apply (a : Fin 2) :
    tripSubst0R2EEE a = if a = 0 then [1] else [0, 1] := by rfl

/-- Base `ℝ²` substitution `S₁(e, e, e) : 0 ↦ [0], 1 ↦ [0, 1]`. -/
def tripSubst1R2EEE (a : Fin 2) : List (Fin 2) := if a = 0 then [0] else [0, 1]
theorem tripSubst1R2EEE_def (a : Fin 2) :
    tripSubst1R2EEE a = if a = 0 then [0] else [0, 1] := by rfl
@[simp, grind =] theorem tripSubst1R2EEE_apply (a : Fin 2) :
    tripSubst1R2EEE a = if a = 0 then [0] else [0, 1] := by rfl

/-- `ℝ²` TRIP substitution family `S_i(σ, τ₀, τ₁)` for `i : Fin 2`. -/
def tripSubstR2 (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) (i : Fin 2) : Substitution (Fin 2) :=
  if i = 0 then compSubst (permSubstR2 σ) (compSubst tripSubst0R2EEE (permSubstR2 τ₀))
  else compSubst (permSubstR2 σ) (compSubst tripSubst1R2EEE (permSubstR2 τ₁))
theorem tripSubstR2_def (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) (i : Fin 2) : tripSubstR2 σ τ₀ τ₁ i =
    if i = 0 then compSubst (permSubstR2 σ) (compSubst tripSubst0R2EEE (permSubstR2 τ₀))
    else compSubst (permSubstR2 σ) (compSubst tripSubst1R2EEE (permSubstR2 τ₁)) := by rfl
@[simp, grind =] theorem tripSubstR2_zero (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) :
    tripSubstR2 σ τ₀ τ₁ 0 =
      compSubst (permSubstR2 σ) (compSubst tripSubst0R2EEE (permSubstR2 τ₀)) := by rfl
@[simp, grind =] theorem tripSubstR2_one (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) :
    tripSubstR2 σ τ₀ τ₁ 1 =
      compSubst (permSubstR2 σ) (compSubst tripSubst1R2EEE (permSubstR2 τ₁)) := by rfl

/-- Letter counts of `tripSubstR2 σ τ₀ τ₁ b a` match `tripMatrixR2 σ τ₀ τ₁ b i a`. -/
theorem count_tripSubstR2 (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) (b i a : Fin 2) :
    ((tripSubstR2 σ τ₀ τ₁ b a).count i : ℝ) = tripMatrixR2 σ τ₀ τ₁ b i a := by
  rcases perm_fin2_cases σ with rfl | rfl <;>
    rcases perm_fin2_cases τ₀ with rfl | rfl <;>
    rcases perm_fin2_cases τ₁ with rfl | rfl <;>
    fin_cases b <;> fin_cases i <;> fin_cases a <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Canonical Farey sequence of `y : Fin 2 → ℝ` under the `ℝ²` TRIP map `tripMapR2 σ τ₀ τ₁`. -/
noncomputable def fareySeqR2 (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ) (n : ℕ) : Fin 2 :=
  @ite _ (∃ a : Fin 2 → ℝ, (∀ j, 0 ≤ a j) ∧
    (tripMapR2 σ τ₀ τ₁)^[n] y = (baseMatrixR2 * tripMatrixR2 σ τ₀ τ₁ 0) *ᵥ a)
    (Classical.propDecidable _) 0 1
theorem fareySeqR2_def (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ) (n : ℕ) :
    fareySeqR2 σ τ₀ τ₁ y n = @ite _ (∃ a : Fin 2 → ℝ, (∀ j, 0 ≤ a j) ∧
      (tripMapR2 σ τ₀ τ₁)^[n] y = (baseMatrixR2 * tripMatrixR2 σ τ₀ τ₁ 0) *ᵥ a)
      (Classical.propDecidable _) 0 1 := by rfl
@[simp, grind =] theorem fareySeqR2_apply (σ τ₀ τ₁ : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ)
    (n : ℕ) : fareySeqR2 σ τ₀ τ₁ y n = @ite _ (∃ a : Fin 2 → ℝ, (∀ j, 0 ≤ a j) ∧
      (tripMapR2 σ τ₀ τ₁)^[n] y = (baseMatrixR2 * tripMatrixR2 σ τ₀ τ₁ 0) *ᵥ a)
      (Classical.propDecidable _) 0 1 := by rfl

/-- Factorial language `L(σ) ⊆ (Fin 2)*` associated to a 2-letter coding sequence `σ`. -/
def codingLanguageR2 (σ : ℕ → Substitution (Fin 2)) : Language (Fin 2) where
  carrier := {w | ∃ n c, w <:+: codingSubst σ n c}
  factor_closed x v y := by
    rintro ⟨n, c, hinf⟩
    have hv : v <:+: x ++ v ++ y := ⟨x, y, by simp⟩
    exact ⟨n, c, hv.trans hinf⟩
theorem codingLanguageR2_def (σ : ℕ → Substitution (Fin 2)) :
    (codingLanguageR2 σ : Set (List (Fin 2))) = {w | ∃ n c, w <:+: codingSubst σ n c} := by rfl
@[simp, grind =] theorem mem_codingLanguageR2_iff (σ : ℕ → Substitution (Fin 2))
    (w : List (Fin 2)) : w ∈ codingLanguageR2 σ ↔ ∃ n c, w <:+: codingSubst σ n c := by
  exact Iff.rfl

/-- At point `p`, `T(t)` has the eventual factor complexity (up to a constant offset) of an `ℝ²`
TRIP map `T(σ', τ₀', τ₁')` at `y ∈ baseTriangleR2`. -/
def HasR2ComplexityAt (t : TripTriple) (p : Fin 3 → ℝ) : Prop :=
  ∃ (σ' τ₀' τ₁' : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ) (N : ℕ) (c : ℤ),
    y ∈ baseTriangleR2 ∧ ∀ n ≥ N,
      (factorComplexity
        (codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (fareySeq t.1 t.2.1 t.2.2 p m)))
        n : ℤ) =
      (factorComplexity
        (codingLanguageR2 (fun m ↦ tripSubstR2 σ' τ₀' τ₁' (fareySeqR2 σ' τ₀' τ₁' y m)))
        n : ℤ) + c
theorem hasR2ComplexityAt_def (t : TripTriple) (p : Fin 3 → ℝ) : HasR2ComplexityAt t p =
    ∃ (σ' τ₀' τ₁' : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ) (N : ℕ) (c : ℤ),
      y ∈ baseTriangleR2 ∧ ∀ n ≥ N,
        (factorComplexity (codingLanguage
          (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (fareySeq t.1 t.2.1 t.2.2 p m))) n : ℤ) =
        (factorComplexity (codingLanguageR2
          (fun m ↦ tripSubstR2 σ' τ₀' τ₁' (fareySeqR2 σ' τ₀' τ₁' y m))) n : ℤ) + c := by rfl
@[simp, grind =] theorem hasR2ComplexityAt_iff (t : TripTriple) (p : Fin 3 → ℝ) :
    HasR2ComplexityAt t p ↔
      ∃ (σ' τ₀' τ₁' : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ) (N : ℕ) (c : ℤ),
        y ∈ baseTriangleR2 ∧ ∀ n ≥ N,
          (factorComplexity (codingLanguage
            (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (fareySeq t.1 t.2.1 t.2.2 p m))) n : ℤ) =
          (factorComplexity (codingLanguageR2
            (fun m ↦ tripSubstR2 σ' τ₀' τ₁' (fareySeqR2 σ' τ₀' τ₁' y m))) n : ℤ) + c := by
  exact Iff.rfl

/-- Definition `hiddenr2def`: `T(t)` is a hidden `ℝ²` TRIP map if it has `ℝ²` TRIP factor
complexity on a positive-measure subset of `△`, but not on all of `△`. -/
def IsHiddenR2TripMap (t : TripTriple) : Prop :=
  ∃ R : Set (Fin 3 → ℝ), R ⊆ projectiveTriangle ∧ 0 < triMeasure R ∧
    (∀ p ∈ R, HasR2ComplexityAt t p) ∧ ∃ p ∈ projectiveTriangle, ¬ HasR2ComplexityAt t p
theorem isHiddenR2TripMap_def (t : TripTriple) : IsHiddenR2TripMap t =
    (∃ R : Set (Fin 3 → ℝ), R ⊆ projectiveTriangle ∧ 0 < triMeasure R ∧
      (∀ p ∈ R, HasR2ComplexityAt t p) ∧
      ∃ p ∈ projectiveTriangle, ¬ HasR2ComplexityAt t p) := by rfl
@[simp, grind =] theorem isHiddenR2TripMap_iff (t : TripTriple) : IsHiddenR2TripMap t ↔
    ∃ R : Set (Fin 3 → ℝ), R ⊆ projectiveTriangle ∧ 0 < triMeasure R ∧
      (∀ p ∈ R, HasR2ComplexityAt t p) ∧
      ∃ p ∈ projectiveTriangle, ¬ HasR2ComplexityAt t p := by exact Iff.rfl

/-- The 12 base TRIP triples conjectured in `conj:hidden-list` to exhibit hidden `ℝ²` structure
(together with all their conjugates and twins). -/
def hiddenListBaseTriples : List TripTriple :=
  [(1, 1, perm12), (1, perm13, perm123), (1, perm132, perm12), (1, perm13, perm12),
   (1, perm12, perm12), (1, 1, perm123), (1, 1, perm13), (1, perm12, perm123),
   (1, perm13, perm13), (1, perm13, perm132), (1, perm13, 1), (1, perm123, perm12)]
theorem hiddenListBaseTriples_def : hiddenListBaseTriples =
    [(1, 1, perm12), (1, perm13, perm123), (1, perm132, perm12), (1, perm13, perm12),
     (1, perm12, perm12), (1, 1, perm123), (1, 1, perm13), (1, perm12, perm123),
     (1, perm13, perm13), (1, perm13, perm132), (1, perm13, 1), (1, perm123, perm12)] := by rfl
theorem length_hiddenListBaseTriples : hiddenListBaseTriples.length = 12 := by rfl

/-- Conjecture `conj:hidden-list`: the hidden `ℝ²` TRIP maps are precisely the conjugates and
twins of the 12 triples in `hiddenListBaseTriples`. -/
def ConjHiddenList : Prop :=
  ∀ t : TripTriple, IsHiddenR2TripMap t ↔ ∃ b ∈ hiddenListBaseTriples, TripEquiv b t
theorem conjHiddenList_def : ConjHiddenList =
    (∀ t : TripTriple, IsHiddenR2TripMap t ↔ ∃ b ∈ hiddenListBaseTriples, TripEquiv b t) := by
  rfl
@[simp, grind =] theorem conjHiddenList_iff : ConjHiddenList ↔
    ∀ t : TripTriple, IsHiddenR2TripMap t ↔ ∃ b ∈ hiddenListBaseTriples, TripEquiv b t := by
  exact Iff.rfl

end Papers.arxiv_2410_02032
