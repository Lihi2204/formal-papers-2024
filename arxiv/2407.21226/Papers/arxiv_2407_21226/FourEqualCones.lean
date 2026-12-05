module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matthias Beck, Mitsuki Hanada, Max Hlavacek,
John Lentfer, Andrés R. Vindas-Meléndez, and Katie Waddle, "Polyhedral geometry of refined
q,t-Catalan numbers", arXiv:2407.21226 (v1), https://arxiv.org/abs/2407.21226 (Journal of
Combinatorics 17 (2026), no. 2, 179-221). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2407.21226/README.md.
-/

public import PaperLib.Geometry.Convex.IntegerPointTransform.GeneratingFunction
public import Papers.arxiv_2407_21226.FourEqualBounce

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Simplicial Cones, Integer-Point Transforms, and Eight-Branch Partition

Polyhedral cone triangulation of `fourEqualValidSet`, fundamental-parallelepiped lattice points
$\Pi(C) \cap \mathbb{Z}^4$, unweighted rational integer-point transforms $\sigma_C$, and the
eight-branch pairwise disjoint partition from Section 4 of Beck, Hanada, Hlavacek, Lentfer,
Vindas-Meléndez, and Waddle (`arXiv:2407.21226v1`), proved under standard Lean axioms.

## Main declarations

* `fourGen₁`–`fourGen₈` (`fourGen₁_def`, `fourGen₂_def`, `fourGen₃_def`, `fourGen₄_def`,
  `fourGen₅_def`, `fourGen₆_def`, `fourGen₇_def`, `fourGen₈_def`): generators $v_1, \dots, v_8$.
* `fourCone11A`, `fourCone11B`, `fourCone12`, `fourCone21`, `fourCone31`, `fourCone31NegOne`,
  `fourCone22`, `fourCone32`, `fourCone23`, `fourCone33` (with `*_gens`, `parLatticePoints_*`,
  `latticePoints_*`): Section 4 half-open simplicial cones.
* `fourPart11Set`–`fourPart33Set`, `fourBranchFamily`, `fourBranchFamily_def`,
  `pairwiseDisjoint_fourBranchFamily`, `iUnion_fourBranchFamily`, `biUnion_fourBranchFamily`:
  eight-branch partition.
* `fourLatMon`, `fourLatMon_def`, `intPointTransform_fourCone11A`–`intPointTransform_fourCone33`,
  `intPointTransform_fourPart11Set`, `intPointTransform_fourPart31Set`,
  `prod_one_sub_mul_weightedIntPointSeries_fourPart31Set`: rational transforms $\sigma_C$.
* `erratum_sec4_cone31_par_witness`, `erratum_sec4_cone22_par_witness`: witnesses for two
  parallelepiped display typos in discarded $b$-parity terms (`paper_v1.tex` lines 1424, 1519).
-/

public section
namespace Papers.arxiv_2407_21226
open Combinatorics Convex

/-! ### 1. Ray generators and eight-branch domain sets -/

/-- Cone generator $v_1 = (1, 0, 2, 0)$. -/
def fourGen₁ : Fin 4 → ℤ := ![1, 0, 2, 0]
/-- Cone generator $v_2 = (1, 0, 0, 0)$. -/
def fourGen₂ : Fin 4 → ℤ := ![1, 0, 0, 0]
/-- Cone generator $v_3 = (1, 1, 0, 0)$. -/
def fourGen₃ : Fin 4 → ℤ := ![1, 1, 0, 0]
/-- Cone generator $v_4 = (1, 1, 1, 0)$. -/
def fourGen₄ : Fin 4 → ℤ := ![1, 1, 1, 0]
/-- Cone generator $v_5 = (1, 1, 1, 1)$. -/
def fourGen₅ : Fin 4 → ℤ := ![1, 1, 1, 1]
/-- Cone generator $v_6 = (1, 0, 2, 1)$. -/
def fourGen₆ : Fin 4 → ℤ := ![1, 0, 2, 1]
/-- Cone generator $v_7 = (1, 0, 0, 3)$. -/
def fourGen₇ : Fin 4 → ℤ := ![1, 0, 0, 3]
/-- Cone generator $v_8 = (1, 1, 0, 2)$. -/
def fourGen₈ : Fin 4 → ℤ := ![1, 1, 0, 2]
theorem fourGen₁_def : fourGen₁ = ![1, 0, 2, 0] := by rfl
theorem fourGen₂_def : fourGen₂ = ![1, 0, 0, 0] := by rfl
theorem fourGen₃_def : fourGen₃ = ![1, 1, 0, 0] := by rfl
theorem fourGen₄_def : fourGen₄ = ![1, 1, 1, 0] := by rfl
theorem fourGen₅_def : fourGen₅ = ![1, 1, 1, 1] := by rfl
theorem fourGen₆_def : fourGen₆ = ![1, 0, 2, 1] := by rfl
theorem fourGen₇_def : fourGen₇ = ![1, 0, 0, 3] := by rfl
theorem fourGen₈_def : fourGen₈ = ![1, 1, 0, 2] := by rfl

/-- Lattice points of Part 1, Case 1 ($b \ge 2k - 2a$ and $c \ge 4k - 2a - 2b$). -/
def fourPart11Set : Set (Fin 4 → ℤ) :=
  {p ∈ fourEqualValidSet | 2 * p 0 - 2 * p 1 ≤ p 2 ∧ 4 * p 0 - 2 * p 1 - 2 * p 2 ≤ p 3}
/-- Lattice points of Part 1, Case 2 ($b \ge 2k - 2a$ and $c < 4k - 2a - 2b$). -/
def fourPart12Set : Set (Fin 4 → ℤ) :=
  {p ∈ fourEqualValidSet | 2 * p 0 - 2 * p 1 ≤ p 2 ∧ p 3 < 4 * p 0 - 2 * p 1 - 2 * p 2}
/-- Lattice points of Part 2, Case 1 ($b < 2k - 2a$, $b$ even, $2c \ge 6k - 2a - 3b$). -/
def fourPart21Set : Set (Fin 4 → ℤ) := {p ∈ fourEqualValidSet |
  p 2 < 2 * p 0 - 2 * p 1 ∧ Even (p 2) ∧ 6 * p 0 - 2 * p 1 - 3 * p 2 ≤ 2 * p 3}
/-- Lattice points of Part 2, Case 2 ($b < 2k - 2a$, $b$ even, intermediate $2c$ range). -/
def fourPart22Set : Set (Fin 4 → ℤ) := {p ∈ fourEqualValidSet | p 2 < 2 * p 0 - 2 * p 1 ∧
  Even (p 2) ∧ 6 * p 0 - 6 * p 1 - 3 * p 2 ≤ 2 * p 3 ∧ 2 * p 3 < 6 * p 0 - 2 * p 1 - 3 * p 2}
/-- Lattice points of Part 2, Case 3 ($b < 2k - 2a$, $b$ even, $2c < 6k - 6a - 3b$). -/
def fourPart23Set : Set (Fin 4 → ℤ) := {p ∈ fourEqualValidSet |
  p 2 < 2 * p 0 - 2 * p 1 ∧ Even (p 2) ∧ 2 * p 3 < 6 * p 0 - 6 * p 1 - 3 * p 2}
/-- Lattice points of Part 3, Case 1 ($b < 2k - 2a$, $b$ odd, $2c \ge 6k - 2a - 3(b + 1) + 2$). -/
def fourPart31Set : Set (Fin 4 → ℤ) := {p ∈ fourEqualValidSet |
  p 2 < 2 * p 0 - 2 * p 1 ∧ Odd (p 2) ∧ 6 * p 0 - 2 * p 1 - 3 * (p 2 + 1) + 2 ≤ 2 * p 3}
/-- Lattice points of Part 3, Case 2 ($b < 2k - 2a$, $b$ odd, intermediate $2c$ range). -/
def fourPart32Set : Set (Fin 4 → ℤ) := {p ∈ fourEqualValidSet |
  p 2 < 2 * p 0 - 2 * p 1 ∧ Odd (p 2) ∧ 6 * p 0 - 6 * p 1 - 3 * (p 2 + 1) + 2 ≤ 2 * p 3 ∧
    2 * p 3 < 6 * p 0 - 2 * p 1 - 3 * (p 2 + 1) + 2}
/-- Lattice points of Part 3, Case 3 ($b < 2k - 2a$, $b$ odd, $2c < 6k - 6a - 3(b + 1) + 2$). -/
def fourPart33Set : Set (Fin 4 → ℤ) := {p ∈ fourEqualValidSet |
  p 2 < 2 * p 0 - 2 * p 1 ∧ Odd (p 2) ∧ 2 * p 3 < 6 * p 0 - 6 * p 1 - 3 * (p 2 + 1) + 2}
@[simp, grind =] theorem mem_fourPart11Set_iff {p : Fin 4 → ℤ} : p ∈ fourPart11Set ↔
    p ∈ fourEqualValidSet ∧ 2 * p 0 - 2 * p 1 ≤ p 2 ∧ 4 * p 0 - 2 * p 1 - 2 * p 2 ≤ p 3 := by rfl
@[simp, grind =] theorem mem_fourPart12Set_iff {p : Fin 4 → ℤ} : p ∈ fourPart12Set ↔
    p ∈ fourEqualValidSet ∧ 2 * p 0 - 2 * p 1 ≤ p 2 ∧ p 3 < 4 * p 0 - 2 * p 1 - 2 * p 2 := by rfl
@[simp, grind =] theorem mem_fourPart21Set_iff {p : Fin 4 → ℤ} : p ∈ fourPart21Set ↔
    p ∈ fourEqualValidSet ∧ p 2 < 2 * p 0 - 2 * p 1 ∧ Even (p 2) ∧
      6 * p 0 - 2 * p 1 - 3 * p 2 ≤ 2 * p 3 := by rfl
@[simp, grind =] theorem mem_fourPart22Set_iff {p : Fin 4 → ℤ} : p ∈ fourPart22Set ↔
    p ∈ fourEqualValidSet ∧ p 2 < 2 * p 0 - 2 * p 1 ∧ Even (p 2) ∧
      6 * p 0 - 6 * p 1 - 3 * p 2 ≤ 2 * p 3 ∧ 2 * p 3 < 6 * p 0 - 2 * p 1 - 3 * p 2 := by rfl
@[simp, grind =] theorem mem_fourPart23Set_iff {p : Fin 4 → ℤ} : p ∈ fourPart23Set ↔
    p ∈ fourEqualValidSet ∧ p 2 < 2 * p 0 - 2 * p 1 ∧ Even (p 2) ∧
      2 * p 3 < 6 * p 0 - 6 * p 1 - 3 * p 2 := by rfl
@[simp, grind =] theorem mem_fourPart31Set_iff {p : Fin 4 → ℤ} : p ∈ fourPart31Set ↔
    p ∈ fourEqualValidSet ∧ p 2 < 2 * p 0 - 2 * p 1 ∧ Odd (p 2) ∧
      6 * p 0 - 2 * p 1 - 3 * (p 2 + 1) + 2 ≤ 2 * p 3 := by rfl
@[simp, grind =] theorem mem_fourPart32Set_iff {p : Fin 4 → ℤ} : p ∈ fourPart32Set ↔
    p ∈ fourEqualValidSet ∧ p 2 < 2 * p 0 - 2 * p 1 ∧ Odd (p 2) ∧
      6 * p 0 - 6 * p 1 - 3 * (p 2 + 1) + 2 ≤ 2 * p 3 ∧
      2 * p 3 < 6 * p 0 - 2 * p 1 - 3 * (p 2 + 1) + 2 := by rfl
@[simp, grind =] theorem mem_fourPart33Set_iff {p : Fin 4 → ℤ} : p ∈ fourPart33Set ↔
    p ∈ fourEqualValidSet ∧ p 2 < 2 * p 0 - 2 * p 1 ∧ Odd (p 2) ∧
      2 * p 3 < 6 * p 0 - 6 * p 1 - 3 * (p 2 + 1) + 2 := by rfl

/-! ### 2. Private scaled-inverse matrix machinery for 4-dimensional simplicial cones -/

private lemma forall_fin4 {P : Fin 4 → Prop} : (∀ j : Fin 4, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ j ↦ by fin_cases j <;> assumption⟩
@[local simp] private lemma vec4_eq_iff {m : Fin 4 → ℤ} {a₀ a₁ a₂ a₃ : ℤ} :
    m = ![a₀, a₁, a₂, a₃] ↔ m 0 = a₀ ∧ m 1 = a₁ ∧ m 2 = a₂ ∧ m 3 = a₃ :=
  ⟨by rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ by ext i; fin_cases i <;> assumption⟩
private lemma nonneg_fin4_of_valid {p : Fin 4 → ℤ} (hp : p ∈ fourEqualValidSet) (i : Fin 4) :
    0 ≤ p i := by
  rw [mem_fourEqualValidSet_iff] at hp
  fin_cases i <;> [change 0 ≤ p 0; change 0 ≤ p 1; change 0 ≤ p 2; change 0 ≤ p 3] <;> omega
private lemma intMat_mulVec_cancel {A B : Matrix (Fin 4) (Fin 4) ℤ} {D : ℤ}
    (hAB : A * B = D • (1 : Matrix (Fin 4) (Fin 4) ℤ)) (v : Fin 4 → ℝ) :
    (A.map (Int.castRingHom ℝ)).mulVec ((B.map (Int.castRingHom ℝ)).mulVec v) = (D : ℝ) • v := by
  have h1 : A.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) =
      (D : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [← Matrix.map_mul, hAB]; ext i j
    dsimp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec]
private lemma linIndep_of_invMat (G : Fin 4 → Fin 4 → ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ) (D : ℤ)
    (hD : 0 < D := by decide)
    (hMG : M * Matrix.of (fun i j ↦ G j i) = D • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide) :
    LinearIndependent ℝ (fun j : Fin 4 ↦ fun i : Fin 4 ↦ (G j i : ℝ)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg k
  have hmv : ((Matrix.of fun i j ↦ G j i).map (Int.castRingHom ℝ)).mulVec g = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hg i
  have hD0 := intMat_mulVec_cancel hMG g; rw [hmv, Matrix.mulVec_zero] at hD0
  exact (mul_eq_zero.mp (congrFun hD0.symm k)).resolve_left (ne_of_gt (Int.cast_pos.mpr hD))
private def mkCone4 (apex : Fin 4 → ℝ) (gens : Fin 4 → Fin 4 → ℤ) (isOpen : Fin 4 → Bool)
    (M : Matrix (Fin 4) (Fin 4) ℤ) (D : ℤ) (hD : 0 < D := by decide)
    (hMG : M * Matrix.of (fun i j ↦ gens j i) = D • 1 := by decide) :
    HalfOpenSimplicialCone 4 4 := ⟨apex, gens, isOpen, linIndep_of_invMat gens M D hD hMG⟩
private structure Cone4Witness (C : HalfOpenSimplicialCone 4 4) where
  M : Matrix (Fin 4) (Fin 4) ℤ
  D : ℤ
  a : Fin 4 → ℤ := 0
  hD : 0 < D := by decide
  hMG : M * C.genMatrix = D • 1 := by rw [HalfOpenSimplicialCone.genMatrix_def]; decide
  hGM : C.genMatrix * M = D • 1 := by rw [HalfOpenSimplicialCone.genMatrix_def]; decide
  ha : ∀ i : Fin 4, C.apex i = (a i : ℝ) / (D : ℝ)
@[local simp] private def Cone4Witness.num {C : HalfOpenSimplicialCone 4 4} (W : Cone4Witness C)
    (m : Fin 4 → ℤ) (j : Fin 4) : ℤ :=
  W.M j 0 * (W.D * m 0 - W.a 0) + W.M j 1 * (W.D * m 1 - W.a 1) +
    W.M j 2 * (W.D * m 2 - W.a 2) + W.M j 3 * (W.D * m 3 - W.a 3)

private lemma Cone4Witness.iff {C : HalfOpenSimplicialCone 4 4} (W : Cone4Witness C)
    (m : Fin 4 → ℤ) :
    (m ∈ C.latticePoints ↔ ∀ j : Fin 4, if C.isOpen j then 0 < W.num m j else 0 ≤ W.num m j) ∧
    (m ∈ C.parLatticePoints ↔ ∀ j : Fin 4,
      if C.isOpen j then 0 < W.num m j ∧ W.num m j ≤ W.D * W.D
      else 0 ≤ W.num m j ∧ W.num m j < W.D * W.D) := by
  have hDR : (0 : ℝ) < (W.D : ℝ) := Int.cast_pos.mpr W.hD
  have hD2R : (0 : ℝ) < ((W.D * W.D : ℤ) : ℝ) := Int.cast_pos.mpr (mul_pos W.hD W.hD)
  let v : Fin 4 → ℝ := fun i ↦ ((W.D * m i - W.a i : ℤ) : ℝ)
  have hGR (lam : Fin 4 → ℝ) : (∑ j, lam j • C.genReal j) =
      (C.genMatrix.map (Int.castRingHom ℝ)).mulVec lam := by
    ext i; simp [HalfOpenSimplicialCone.genMatrix_apply, C.genReal_def, Matrix.mulVec, dotProduct,
      Finset.sum_apply, mul_comm]
  have hMR (k : Fin 4) : ((W.M.map (Int.castRingHom ℝ)).mulVec v) k = (W.num m k : ℝ) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, v]
  have hfwd (lam : Fin 4 → ℝ) (hm : intToReal m = C.apex + ∑ j, lam j • C.genReal j) (k : Fin 4) :
      lam k = (W.num m k : ℝ) / ((W.D * W.D : ℤ) : ℝ) := by
    have hv : (C.genMatrix.map (Int.castRingHom ℝ)).mulVec ((W.D : ℝ) • lam) = v := by
      rw [Matrix.mulVec_smul, ← hGR]; ext i
      have hi := congrFun hm i; simp only [intToReal_apply, Pi.add_apply, W.ha i] at hi
      have hi' : (∑ j, lam j • C.genReal j) i = (m i : ℝ) - (W.a i : ℝ) / (W.D : ℝ) := by linarith
      simp only [Pi.smul_apply, smul_eq_mul, v, hi']; push_cast; field_simp
    have hc := congrFun (intMat_mulVec_cancel W.hMG ((W.D : ℝ) • lam)) k
    rw [hv, hMR k] at hc; simp only [Pi.smul_apply, smul_eq_mul] at hc; rw [hc]; push_cast
    field_simp
  have hbwd : intToReal m = C.apex +
      ∑ j : Fin 4, ((W.num m j : ℝ) / ((W.D * W.D : ℤ) : ℝ)) • C.genReal j := by
    rw [hGR, show (fun j ↦ (W.num m j : ℝ) / ((W.D * W.D : ℤ) : ℝ)) =
        (((W.D * W.D : ℤ) : ℝ))⁻¹ • (W.M.map (Int.castRingHom ℝ)).mulVec v from by
      ext j; rw [Pi.smul_apply, smul_eq_mul, hMR j, div_eq_inv_mul],
      Matrix.mulVec_smul, intMat_mulVec_cancel W.hGM v]
    ext i; simp only [intToReal_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, W.ha i, v]
    push_cast; field_simp; ring
  have hdiv0 (z : ℤ) : (0 : ℝ) ≤ (z : ℝ) / ((W.D * W.D : ℤ) : ℝ) ↔ 0 ≤ z := by
    rw [le_div_iff₀ hD2R, zero_mul, Int.cast_nonneg_iff]
  have hdivPos (z : ℤ) : (0 : ℝ) < (z : ℝ) / ((W.D * W.D : ℤ) : ℝ) ↔ 0 < z := by
    rw [div_pos_iff_of_pos_right hD2R, Int.cast_pos]
  refine ⟨?_, ?_⟩
  · rw [C.mem_latticePoints_iff, C.mem_toSet_iff]
    refine ⟨fun ⟨lam, hlam, hm⟩ j ↦ ?_, fun h ↦ ⟨_, fun j ↦ ?_, hbwd⟩⟩
    · have hj := hlam j; rw [hfwd lam hm j] at hj
      split_ifs at hj ⊢; exacts [(hdivPos _).mp hj, (hdiv0 _).mp hj]
    · have hj := h j; split_ifs at hj ⊢; exacts [(hdivPos _).mpr hj, (hdiv0 _).mpr hj]
  · rw [C.mem_parLatticePoints_iff, C.mem_fundamentalParallelepiped_iff]
    refine ⟨fun ⟨lam, hlam, hm⟩ j ↦ ?_, fun h ↦ ⟨_, fun j ↦ ?_, hbwd⟩⟩
    · have hj := hlam j; rw [hfwd lam hm j] at hj; split_ifs at hj ⊢
      · exact ⟨(hdivPos _).mp hj.1, Int.cast_le.mp ((div_le_one hD2R).mp hj.2)⟩
      · exact ⟨(hdiv0 _).mp hj.1, Int.cast_lt.mp ((div_lt_one hD2R).mp hj.2)⟩
    · have hj := h j; split_ifs at hj ⊢
      · exact ⟨(hdivPos _).mpr hj.1, (div_le_one hD2R).mpr (Int.cast_le.mpr hj.2)⟩
      · exact ⟨(hdiv0 _).mpr hj.1, (div_lt_one hD2R).mpr (Int.cast_lt.mpr hj.2)⟩

/-! ### 3. Part 1 cones: `fourCone11A`, `fourCone11B`, and `fourCone12` -/

private def invMat11A : Matrix (Fin 4) (Fin 4) ℤ :=
  !![5, -3, -2, -1; -2, 2, 1, 0; -4, 2, 2, 1; 2, -1, -1, 0]
/-- Closed unimodular simplicial cone $C_{1.1A}$ (apex $0$, generators $v_1, v_4, v_6, v_8$). -/
def fourCone11A : HalfOpenSimplicialCone 4 4 :=
  mkCone4 0 ![fourGen₁, fourGen₄, fourGen₆, fourGen₈] ![false, false, false, false] invMat11A 1
theorem fourCone11A_gens : fourCone11A.gens = ![fourGen₁, fourGen₄, fourGen₆, fourGen₈] := by rfl
theorem isUnimodular_fourCone11A : fourCone11A.IsUnimodular := by
  rw [HalfOpenSimplicialCone.isUnimodular_iff, HalfOpenSimplicialCone.genMatrix_def]; decide
theorem parLatticePoints_fourCone11A : fourCone11A.parLatticePoints = {0} := by
  rw [fourCone11A.parLatticePoints_eq_singleton_of_isUnimodular isUnimodular_fourCone11A rfl]; rfl
private def w11A : Cone4Witness fourCone11A :=
  { M := invMat11A, D := 1, ha _ := by simp [fourCone11A, mkCone4] }
theorem latticePoints_fourCone11A :
    fourCone11A.latticePoints = {p ∈ fourPart11Set | p 3 ≤ 5 * p 0 - 3 * p 1 - 2 * p 2} := by
  ext m; rw [(w11A.iff m).1, forall_fin4]; simp [fourCone11A, mkCone4, w11A, invMat11A]; omega

private def invMat11B : Matrix (Fin 4) (Fin 4) ℤ :=
  !![3, -1, -1, -1; -5, 3, 2, 1; 1, -1, 0, 0; 2, -1, -1, 0]
/-- Half-open unimodular cone $C_{1.1B}$ ($v_4, v_5, v_6, v_8$, facet opp. $v_5$ open). -/
def fourCone11B : HalfOpenSimplicialCone 4 4 :=
  mkCone4 0 ![fourGen₄, fourGen₅, fourGen₆, fourGen₈] ![false, true, false, false] invMat11B 1
theorem fourCone11B_gens : fourCone11B.gens = ![fourGen₄, fourGen₅, fourGen₆, fourGen₈] := by rfl
theorem isUnimodular_fourCone11B : fourCone11B.IsUnimodular := by
  rw [HalfOpenSimplicialCone.isUnimodular_iff, HalfOpenSimplicialCone.genMatrix_def]; decide
theorem parLatticePoints_fourCone11B : fourCone11B.parLatticePoints = {![1, 1, 1, 1]} := by
  rw [fourCone11B.parLatticePoints_eq_singleton_of_isUnimodular isUnimodular_fourCone11B rfl]
  congr 1; rw [Fin.sum_univ_four]; simp [fourCone11B, mkCone4, fourGen₅]
private def w11B : Cone4Witness fourCone11B :=
  { M := invMat11B, D := 1, ha _ := by simp [fourCone11B, mkCone4] }
theorem latticePoints_fourCone11B :
    fourCone11B.latticePoints = {p ∈ fourPart11Set | 5 * p 0 - 3 * p 1 - 2 * p 2 < p 3} := by
  ext m; rw [(w11B.iff m).1, forall_fin4]; simp [fourCone11B, mkCone4, w11B, invMat11B]; omega
theorem disjoint_fourCone11A_fourCone11B :
    Disjoint fourCone11A.latticePoints fourCone11B.latticePoints := by
  rw [Set.disjoint_left, latticePoints_fourCone11A, latticePoints_fourCone11B]
  exact fun _ hpA hpB ↦ not_lt_of_ge hpA.2 hpB.2
theorem union_fourCone11A_fourCone11B :
    fourCone11A.latticePoints ∪ fourCone11B.latticePoints = fourPart11Set := by
  ext p; rw [Set.mem_union, latticePoints_fourCone11A, latticePoints_fourCone11B]
  simp only [Set.mem_ofPred]; exact ⟨fun h ↦ h.elim And.left And.left, fun hp ↦
    (le_or_gt (p 3) (5 * p 0 - 3 * p 1 - 2 * p 2)).imp (⟨hp, ·⟩) (⟨hp, ·⟩)⟩

private def invMat12 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -2, 0, 0; 4, -2, -2, -1; -4, 4, 2, 0; 0, 0, 0, 1]
/-- Half-open simplicial cone $C_{1.2}$ ($v_1, v_3, v_4, v_8$, facet opp. $v_3$ open). -/
def fourCone12 : HalfOpenSimplicialCone 4 4 :=
  mkCone4 0 ![fourGen₁, fourGen₃, fourGen₄, fourGen₈] ![false, true, false, false] invMat12 2
theorem fourCone12_gens : fourCone12.gens = ![fourGen₁, fourGen₃, fourGen₄, fourGen₈] := by rfl
theorem det_fourCone12 : fourCone12.genMatrix.det = 2 := by
  rw [HalfOpenSimplicialCone.genMatrix_def]; decide
private def w12 : Cone4Witness fourCone12 :=
  { M := invMat12, D := 2, ha _ := by simp [fourCone12, mkCone4] }
theorem parLatticePoints_fourCone12 :
    fourCone12.parLatticePoints = {![1, 1, 0, 0], ![1, 1, 0, 1]} := by
  ext m; rw [(w12.iff m).2, forall_fin4]; simp [fourCone12, mkCone4, w12, invMat12]; omega
theorem latticePoints_fourCone12 : fourCone12.latticePoints = fourPart12Set := by
  ext m; rw [(w12.iff m).1, forall_fin4]; simp [fourCone12, mkCone4, w12, invMat12]; omega

/-! ### 4. Part 2 & 3, Case 1 cones: `fourCone21`, `fourCone31`, and `fourCone31NegOne` -/

private def invMat21 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![6, -2, -2, -2; -6, 2, 3, 2; 2, -2, -1, 0; 0, 2, 0, 0]
/-- Half-open simplicial cone $C_{2.1}$ ($v_1, v_6, v_7, v_8$, facet opp. $v_7$ open). -/
def fourCone21 : HalfOpenSimplicialCone 4 4 :=
  mkCone4 0 ![fourGen₁, fourGen₆, fourGen₇, fourGen₈] ![false, false, true, false] invMat21 2
theorem fourCone21_gens : fourCone21.gens = ![fourGen₁, fourGen₆, fourGen₇, fourGen₈] := by rfl
private def w21 : Cone4Witness fourCone21 :=
  { M := invMat21, D := 2, ha _ := by simp [fourCone21, mkCone4] }
theorem parLatticePoints_fourCone21 :
    fourCone21.parLatticePoints = {![1, 0, 0, 3], ![1, 0, 1, 2]} := by
  ext m; rw [(w21.iff m).2, forall_fin4]; simp [fourCone21, mkCone4, w21, invMat21]; omega
theorem latticePoints_fourCone21 : fourCone21.latticePoints = {p ∈ fourEqualValidSet |
    p 2 < 2 * p 0 - 2 * p 1 ∧ 6 * p 0 - 2 * p 1 - 3 * p 2 ≤ 2 * p 3} := by
  ext m; rw [(w21.iff m).1, forall_fin4]; simp [fourCone21, mkCone4, w21, invMat21]; omega
theorem latticePoints_even_fourCone21 :
    {p ∈ fourCone21.latticePoints | Even (p 2)} = fourPart21Set := by
  ext p; simp only [Set.mem_ofPred, latticePoints_fourCone21, mem_fourPart21Set_iff]; tauto

/-- Shifted half-open cone $C_{3.1}$ (apex $(-1/2, 0, -1, -1/2)$, $v_1, v_6, v_7, v_8$). -/
noncomputable def fourCone31 : HalfOpenSimplicialCone 4 4 :=
  mkCone4 ![-1 / 2, 0, -1, -1 / 2] ![fourGen₁, fourGen₆, fourGen₇, fourGen₈]
    ![false, false, true, false] invMat21 2
theorem fourCone31_gens : fourCone31.gens = ![fourGen₁, fourGen₆, fourGen₇, fourGen₈] := by rfl
private def w31 : Cone4Witness fourCone31 :=
  { M := invMat21, D := 2, a := ![-1, 0, -2, -1],
    ha i := by fin_cases i <;> norm_num [fourCone31, mkCone4] }
theorem parLatticePoints_fourCone31 :
    fourCone31.parLatticePoints = {![0, 0, -1, 1], ![1, 0, 0, 3]} := by
  ext m; rw [(w31.iff m).2, forall_fin4]; simp [fourCone31, mkCone4, w31, invMat21]; omega
theorem latticePoints_fourCone31 : fourCone31.latticePoints = {p | 0 ≤ p 1 ∧
    p 3 ≤ 3 * p 0 - p 1 - p 2 ∧ p 2 < 2 * p 0 - 2 * p 1 ∧
      6 * p 0 - 2 * p 1 - 3 * (p 2 + 1) + 2 ≤ 2 * p 3} := by
  ext m; rw [(w31.iff m).1, forall_fin4]; simp [fourCone31, mkCone4, w31, invMat21]; omega

/-- Two-dimensional boundary cone parametrizing the $b = -1$ slice of `fourCone31`. -/
def fourCone31NegOne : HalfOpenSimplicialCone 4 2 :=
  ⟨![0, 0, -1, 1], ![fourGen₇, fourGen₈], ![false, false], by
    rw [Fintype.linearIndependent_iff]; intro g hg j
    have h0 : g 0 + g 1 = 0 := by simpa [Fin.sum_univ_two, fourGen₇, fourGen₈] using congrFun hg 0
    have h1 : g 1 = 0 := by simpa [Fin.sum_univ_two, fourGen₇, fourGen₈] using congrFun hg 1
    fin_cases j; · change g 0 = 0; linarith
    · exact h1⟩
theorem fourCone31NegOne_gens : fourCone31NegOne.gens = ![fourGen₇, fourGen₈] := by rfl
private lemma mem_fourCone31NegOne_coords {m : Fin 4 → ℤ} {lam : Fin 2 → ℝ}
    (hm : intToReal m = fourCone31NegOne.apex + ∑ j, lam j • fourCone31NegOne.genReal j) :
    lam 0 = (m 0 - m 1 : ℤ) ∧ lam 1 = (m 1 : ℤ) ∧ m 2 = -1 ∧ m 3 = 3 * m 0 - m 1 + 1 := by
  have h0 : (m 0 : ℝ) = lam 0 + lam 1 := by
    simpa [fourCone31NegOne, fourGen₇, fourGen₈, Fin.sum_univ_two] using congrFun hm 0
  have h1 : (m 1 : ℝ) = lam 1 := by
    simpa [fourCone31NegOne, fourGen₇, fourGen₈, Fin.sum_univ_two] using congrFun hm 1
  have h2 : (m 2 : ℝ) = -1 := by
    simpa [fourCone31NegOne, fourGen₇, fourGen₈, Fin.sum_univ_two] using congrFun hm 2
  have h3 : (m 3 : ℝ) = 1 + (3 * lam 0 + 2 * lam 1) := by
    simpa [fourCone31NegOne, fourGen₇, fourGen₈, Fin.sum_univ_two, mul_comm] using congrFun hm 3
  exact ⟨by push_cast; linarith, h1.symm, by exact_mod_cast h2,
    by exact_mod_cast (by linarith : (m 3 : ℝ) = 3 * (m 0 : ℝ) - m 1 + 1)⟩
theorem parLatticePoints_fourCone31NegOne :
    fourCone31NegOne.parLatticePoints = {![0, 0, -1, 1]} := by
  ext m; simp only [HalfOpenSimplicialCone.mem_parLatticePoints_iff,
    HalfOpenSimplicialCone.mem_fundamentalParallelepiped_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨lam, hlam, hm⟩ ↦ ?_, fun h ↦ h ▸ ⟨![0, 0],
    fun j ↦ by fin_cases j <;> simp [fourCone31NegOne],
    by ext i; fin_cases i <;> simp [fourCone31NegOne, Fin.sum_univ_two]⟩⟩
  obtain ⟨hl0, hl1, hm2, hm3⟩ := mem_fourCone31NegOne_coords hm
  have b0 : 0 ≤ lam 0 ∧ lam 0 < 1 := by simpa [fourCone31NegOne] using hlam 0
  have b1 : 0 ≤ lam 1 ∧ lam 1 < 1 := by simpa [fourCone31NegOne] using hlam 1
  rw [hl0] at b0; rw [hl1] at b1
  have : 0 ≤ m 0 - m 1 ∧ m 0 - m 1 < 1 := ⟨by exact_mod_cast b0.1, by exact_mod_cast b0.2⟩
  have : 0 ≤ m 1 ∧ m 1 < 1 := ⟨by exact_mod_cast b1.1, by exact_mod_cast b1.2⟩
  rw [vec4_eq_iff]; omega
theorem latticePoints_fourCone31NegOne :
    fourCone31NegOne.latticePoints = {p ∈ fourCone31.latticePoints | p 2 = -1} := by
  ext m; rw [HalfOpenSimplicialCone.mem_latticePoints_iff, HalfOpenSimplicialCone.mem_toSet_iff,
    Set.mem_ofPred, latticePoints_fourCone31, Set.mem_ofPred]
  refine ⟨fun ⟨lam, hlam, hm⟩ ↦ ?_, fun ⟨⟨hm1, hm3_le, _, hm3_ge⟩, hm2⟩ ↦ ?_⟩
  · obtain ⟨hl0, hl1, hm2, hm3⟩ := mem_fourCone31NegOne_coords hm
    have b0 : 0 ≤ lam 0 := by simpa [fourCone31NegOne] using hlam 0
    have b1 : 0 ≤ lam 1 := by simpa [fourCone31NegOne] using hlam 1
    rw [hl0] at b0; rw [hl1] at b1
    have : 0 ≤ m 0 - m 1 := by exact_mod_cast b0
    have : 0 ≤ m 1 := by exact_mod_cast b1
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, hm2⟩
  · have hm3_eq : m 3 = 3 * m 0 - m 1 + 1 := by omega
    refine ⟨![((m 0 - m 1 : ℤ) : ℝ), (m 1 : ℝ)], fun j ↦ ?_, ?_⟩
    · fin_cases j
      · simpa [fourCone31NegOne] using (by omega : 0 ≤ m 0 - m 1)
      · simpa [fourCone31NegOne] using hm1
    · ext i; fin_cases i <;> simp [fourCone31NegOne, fourGen₇, fourGen₈, Fin.sum_univ_two,
        hm2, hm3_eq]; ring
theorem sdiff_fourCone31_fourCone31NegOne :
    fourCone31.latticePoints \ fourCone31NegOne.latticePoints =
      {p ∈ fourCone31.latticePoints | 0 ≤ p 2} := by
  ext p; simp only [Set.mem_sdiff, latticePoints_fourCone31NegOne, Set.mem_ofPred,
    latticePoints_fourCone31]
  refine ⟨fun ⟨hp, hnot⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, _⟩ ↦ ⟨hp, fun ⟨_, hneg⟩ ↦ by omega⟩⟩
  have : p 2 ≠ -1 := fun h ↦ hnot ⟨hp, h⟩; omega
theorem sdiff_odd_fourCone31_eq_fourPart31Set :
    {p ∈ fourCone31.latticePoints | Odd (p 2)} \ fourCone31NegOne.latticePoints =
      fourPart31Set := by
  ext p; simp only [Set.mem_sdiff, latticePoints_fourCone31NegOne, Set.mem_ofPred,
    latticePoints_fourCone31, mem_fourPart31Set_iff, mem_fourEqualValidSet_iff]
  refine ⟨fun ⟨⟨⟨hp1, hp3, hp2, hp6⟩, hodd⟩, hne⟩ ↦ ⟨?_, hp2, hodd, hp6⟩,
    fun ⟨⟨hp1, _, _, _, _, hp3⟩, hp2, hodd, hp6⟩ ↦
      ⟨⟨⟨hp1, hp3, hp2, hp6⟩, hodd⟩, fun ⟨_, hneg⟩ ↦ by omega⟩⟩
  have : p 2 ≠ -1 := fun h ↦ hne ⟨⟨hp1, hp3, hp2, hp6⟩, h⟩
  exact ⟨hp1, by omega, by omega, by omega, by omega, hp3⟩
theorem fourCone31NegOne_subset_odd_fourCone31 :
    fourCone31NegOne.latticePoints ⊆ {p ∈ fourCone31.latticePoints | Odd (p 2)} := by
  intro p hp; rw [latticePoints_fourCone31NegOne] at hp; exact ⟨hp.1, hp.2 ▸ ⟨-1, by omega⟩⟩

/-! ### 5. Part 2 & 3, Case 2 cones: `fourCone22` and `fourCone32` -/

private def invMat22 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 2, 0; 6, -2, -3, -2; 4, -4, -2, 0; -6, 6, 3, 2]
/-- Half-open simplicial cone $C_{2.2}$ ($v_1, v_3, v_7, v_8$, facets opp. $v_3, v_7$ open). -/
def fourCone22 : HalfOpenSimplicialCone 4 4 :=
  mkCone4 0 ![fourGen₁, fourGen₃, fourGen₇, fourGen₈] ![false, true, true, false] invMat22 4
theorem fourCone22_gens : fourCone22.gens = ![fourGen₁, fourGen₃, fourGen₇, fourGen₈] := by rfl
private def w22 : Cone4Witness fourCone22 :=
  { M := invMat22, D := 4, ha _ := by simp [fourCone22, mkCone4] }
theorem parLatticePoints_fourCone22 : fourCone22.parLatticePoints =
    {![2, 1, 0, 3], ![2, 1, 0, 4], ![2, 1, 1, 2], ![2, 1, 1, 3]} := by
  ext m; rw [(w22.iff m).2, forall_fin4]; simp [fourCone22, mkCone4, w22, invMat22]; omega
theorem latticePoints_fourCone22 : fourCone22.latticePoints = {p ∈ fourEqualValidSet |
    p 2 < 2 * p 0 - 2 * p 1 ∧ 6 * p 0 - 6 * p 1 - 3 * p 2 ≤ 2 * p 3 ∧
      2 * p 3 < 6 * p 0 - 2 * p 1 - 3 * p 2} := by
  ext m; rw [(w22.iff m).1, forall_fin4]; simp [fourCone22, mkCone4, w22, invMat22]; omega
theorem latticePoints_even_fourCone22 :
    {p ∈ fourCone22.latticePoints | Even (p 2)} = fourPart22Set := by
  ext p; simp only [Set.mem_ofPred, latticePoints_fourCone22, mem_fourPart22Set_iff]; tauto

/-- Shifted half-open simplicial cone $C_{3.2}$ (apex $(0, 0, 0, -1/2)$, $v_1, v_3, v_7, v_8$). -/
noncomputable def fourCone32 : HalfOpenSimplicialCone 4 4 :=
  mkCone4 ![0, 0, 0, -1 / 2] ![fourGen₁, fourGen₃, fourGen₇, fourGen₈]
    ![false, true, true, false] invMat22 4
theorem fourCone32_gens : fourCone32.gens = ![fourGen₁, fourGen₃, fourGen₇, fourGen₈] := by rfl
private def w32 : Cone4Witness fourCone32 :=
  { M := invMat22, D := 4, a := ![0, 0, 0, -2],
    ha i := by fin_cases i <;> norm_num [fourCone32, mkCone4] }
theorem parLatticePoints_fourCone32 : fourCone32.parLatticePoints =
    {![2, 1, 1, 1], ![2, 1, 1, 2], ![2, 1, 0, 3], ![2, 1, 0, 4]} := by
  ext m; rw [(w32.iff m).2, forall_fin4]; simp [fourCone32, mkCone4, w32, invMat22]; omega
theorem latticePoints_fourCone32 : fourCone32.latticePoints =
    {p | 0 ≤ p 2 ∧ p 2 < 2 * p 0 - 2 * p 1 ∧ 6 * p 0 - 6 * p 1 - 3 * (p 2 + 1) + 2 ≤ 2 * p 3 ∧
      2 * p 3 < 6 * p 0 - 2 * p 1 - 3 * (p 2 + 1) + 2} := by
  ext m; rw [(w32.iff m).1, forall_fin4]; simp [fourCone32, mkCone4, w32, invMat22]; omega
theorem latticePoints_odd_fourCone32 :
    {p ∈ fourCone32.latticePoints | Odd (p 2)} = fourPart32Set := by
  ext p; simp only [Set.mem_ofPred, latticePoints_fourCone32, mem_fourPart32Set_iff,
    mem_fourEqualValidSet_iff]
  exact ⟨fun ⟨⟨hb, hlt, hc1, hc2⟩, hodd⟩ ↦ ⟨⟨by omega, by omega, hb, by omega, by omega,
    by omega⟩, hlt, hodd, hc1, hc2⟩,
    fun ⟨⟨_, _, hb, _, _, _⟩, hlt, hodd, hc1, hc2⟩ ↦ ⟨⟨hb, hlt, hc1, hc2⟩, hodd⟩⟩

/-! ### 6. Part 2 & 3, Case 3 cones: `fourCone23` and `fourCone33` -/

private def invMat23 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 3, 0; 6, -6, -3, -2; 0, 6, 0, 0; 0, 0, 0, 2]
/-- Half-open simplicial cone $C_{2.3}$ ($v_1, v_2, v_3, v_7$, facet opp. $v_2$ open). -/
def fourCone23 : HalfOpenSimplicialCone 4 4 :=
  mkCone4 0 ![fourGen₁, fourGen₂, fourGen₃, fourGen₇] ![false, true, false, false] invMat23 6
theorem fourCone23_gens : fourCone23.gens = ![fourGen₁, fourGen₂, fourGen₃, fourGen₇] := by rfl
private def w23 : Cone4Witness fourCone23 :=
  { M := invMat23, D := 6, ha _ := by simp [fourCone23, mkCone4] }
theorem parLatticePoints_fourCone23 : fourCone23.parLatticePoints =
    {![1, 0, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1],
      ![1, 0, 1, 1], ![1, 0, 0, 2], ![2, 0, 1, 2]} := by
  ext m; rw [(w23.iff m).2, forall_fin4]; simp [fourCone23, mkCone4, w23, invMat23]; omega
theorem latticePoints_fourCone23 : fourCone23.latticePoints = {p ∈ fourEqualValidSet |
    p 2 < 2 * p 0 - 2 * p 1 ∧ 2 * p 3 < 6 * p 0 - 6 * p 1 - 3 * p 2} := by
  ext m; rw [(w23.iff m).1, forall_fin4]; simp [fourCone23, mkCone4, w23, invMat23]; omega
theorem latticePoints_even_fourCone23 :
    {p ∈ fourCone23.latticePoints | Even (p 2)} = fourPart23Set := by
  ext p; simp only [Set.mem_ofPred, latticePoints_fourCone23, mem_fourPart23Set_iff]; tauto

/-- Shifted half-open simplicial cone $C_{3.3}$ (apex $(1/6, 0, 0, 0)$, $v_1, v_2, v_3, v_7$). -/
noncomputable def fourCone33 : HalfOpenSimplicialCone 4 4 :=
  mkCone4 ![1 / 6, 0, 0, 0] ![fourGen₁, fourGen₂, fourGen₃, fourGen₇]
    ![false, true, false, false] invMat23 6
theorem fourCone33_gens : fourCone33.gens = ![fourGen₁, fourGen₂, fourGen₃, fourGen₇] := by rfl
private def w33 : Cone4Witness fourCone33 :=
  { M := invMat23, D := 6, a := ![1, 0, 0, 0],
    ha i := by fin_cases i <;> norm_num [fourCone33, mkCone4] }
theorem parLatticePoints_fourCone33 : fourCone33.parLatticePoints =
    {![1, 0, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1],
      ![2, 0, 1, 1], ![1, 0, 0, 2], ![2, 0, 1, 2]} := by
  ext m; rw [(w33.iff m).2, forall_fin4]; simp [fourCone33, mkCone4, w33, invMat23]; omega
theorem latticePoints_fourCone33 : fourCone33.latticePoints = {p ∈ fourEqualValidSet |
    p 2 < 2 * p 0 - 2 * p 1 ∧ 2 * p 3 < 6 * p 0 - 6 * p 1 - 3 * (p 2 + 1) + 2} := by
  ext m; rw [(w33.iff m).1, forall_fin4]; simp [fourCone33, mkCone4, w33, invMat23]; omega
theorem latticePoints_odd_fourCone33 :
    {p ∈ fourCone33.latticePoints | Odd (p 2)} = fourPart33Set := by
  ext p; simp only [Set.mem_ofPred, latticePoints_fourCone33, mem_fourPart33Set_iff]; tauto

/-! ### 7. Eight-branch pairwise disjoint partition of `fourEqualValidSet` -/

/-- Indexed family of the eight bounce-branch subsets of `fourEqualValidSet`. -/
def fourBranchFamily : Fin 8 → Set (Fin 4 → ℤ) :=
  ![fourPart11Set, fourPart12Set, fourPart21Set, fourPart22Set,
    fourPart23Set, fourPart31Set, fourPart32Set, fourPart33Set]
theorem fourBranchFamily_def :
    fourBranchFamily = ![fourPart11Set, fourPart12Set, fourPart21Set, fourPart22Set,
      fourPart23Set, fourPart31Set, fourPart32Set, fourPart33Set] := by rfl
private def branchIdx (p : Fin 4 → ℤ) : Fin 8 :=
  if 2 * p 0 - 2 * p 1 ≤ p 2 then if 4 * p 0 - 2 * p 1 - 2 * p 2 ≤ p 3 then 0 else 1
  else if Even (p 2) then
    if 6 * p 0 - 2 * p 1 - 3 * p 2 ≤ 2 * p 3 then 2
    else if 6 * p 0 - 6 * p 1 - 3 * p 2 ≤ 2 * p 3 then 3 else 4
  else if 6 * p 0 - 2 * p 1 - 3 * (p 2 + 1) + 2 ≤ 2 * p 3 then 5
    else if 6 * p 0 - 6 * p 1 - 3 * (p 2 + 1) + 2 ≤ 2 * p 3 then 6 else 7
private lemma branchIdx_eq_of_mem {p : Fin 4 → ℤ} {i : Fin 8} (hi : p ∈ fourBranchFamily i) :
    branchIdx p = i := by
  rw [fourBranchFamily_def] at hi; fin_cases i
  · change p ∈ fourPart11Set at hi; simp only [branchIdx, hi.2.1, hi.2.2, ↓reduceIte]; rfl
  · change p ∈ fourPart12Set at hi
    simp only [branchIdx, hi.2.1, not_le_of_gt hi.2.2, ↓reduceIte]; rfl
  · change p ∈ fourPart21Set at hi
    simp only [branchIdx, not_le_of_gt hi.2.1, hi.2.2.1, hi.2.2.2, ↓reduceIte]; rfl
  · change p ∈ fourPart22Set at hi
    simp only [branchIdx, not_le_of_gt hi.2.1, hi.2.2.1, not_le_of_gt hi.2.2.2.2, hi.2.2.2.1,
      ↓reduceIte]; rfl
  · change p ∈ fourPart23Set at hi
    have h1 : ¬ (6 * p 0 - 2 * p 1 - 3 * p 2 ≤ 2 * p 3) := by
      have := (mem_fourEqualValidSet_iff.mp hi.1).1; have := hi.2.2.2; omega
    simp only [branchIdx, not_le_of_gt hi.2.1, hi.2.2.1, h1, not_le_of_gt hi.2.2.2, ↓reduceIte]
    rfl
  · change p ∈ fourPart31Set at hi
    simp only [branchIdx, not_le_of_gt hi.2.1, Int.not_even_iff_odd.mpr hi.2.2.1, hi.2.2.2,
      ↓reduceIte]; rfl
  · change p ∈ fourPart32Set at hi
    simp only [branchIdx, not_le_of_gt hi.2.1, Int.not_even_iff_odd.mpr hi.2.2.1,
      not_le_of_gt hi.2.2.2.2, hi.2.2.2.1, ↓reduceIte]; rfl
  · change p ∈ fourPart33Set at hi
    have h1 : ¬ (6 * p 0 - 2 * p 1 - 3 * (p 2 + 1) + 2 ≤ 2 * p 3) := by
      have := (mem_fourEqualValidSet_iff.mp hi.1).1; have := hi.2.2.2; omega
    simp only [branchIdx, not_le_of_gt hi.2.1, Int.not_even_iff_odd.mpr hi.2.2.1, h1,
      not_le_of_gt hi.2.2.2, ↓reduceIte]; rfl
theorem pairwiseDisjoint_fourBranchFamily :
    (Set.univ : Set (Fin 8)).PairwiseDisjoint fourBranchFamily := by
  intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro p hpi hpj
  exact hij ((branchIdx_eq_of_mem hpi).symm.trans (branchIdx_eq_of_mem hpj))
theorem iUnion_fourBranchFamily : (⋃ i : Fin 8, fourBranchFamily i) = fourEqualValidSet := by
  ext p; rw [Set.mem_iUnion]
  refine ⟨fun ⟨i, hi⟩ ↦ by rw [fourBranchFamily_def] at hi; fin_cases i <;> exact hi.1,
    fun hp ↦ ⟨branchIdx p, ?_⟩⟩
  rw [fourBranchFamily_def]; dsimp only [branchIdx]
  split_ifs with hb hc hev hc1 hc2 hc3 hc4
  exacts [⟨hp, hb, hc⟩, ⟨hp, hb, not_le.mp hc⟩, ⟨hp, not_le.mp hb, hev, hc1⟩,
    ⟨hp, not_le.mp hb, hev, hc2, not_le.mp hc1⟩, ⟨hp, not_le.mp hb, hev, not_le.mp hc2⟩,
    ⟨hp, not_le.mp hb, Int.not_even_iff_odd.mp hev, hc3⟩,
    ⟨hp, not_le.mp hb, Int.not_even_iff_odd.mp hev, hc4, not_le.mp hc3⟩,
    ⟨hp, not_le.mp hb, Int.not_even_iff_odd.mp hev, not_le.mp hc4⟩]
theorem biUnion_fourBranchFamily :
    (⋃ i ∈ (Finset.univ : Finset (Fin 8)), fourBranchFamily i) = fourEqualValidSet := by
  simpa using iUnion_fourBranchFamily

/-! ### 8. Unweighted integer-point transforms $\sigma_C(y, z_1, z_2, z_3)$ -/

/-- Four-variable lattice monomial $y^k z_1^a z_2^b z_3^c$ in `MvPowerSeries (Fin 4) R`. -/
noncomputable def fourLatMon (R : Type*) [CommRing R] (k a b c : ℕ) : MvPowerSeries (Fin 4) R :=
  MvPowerSeries.monomial (toExp ![k, a, b, c]) (1 : R)
theorem fourLatMon_def (R : Type*) [CommRing R] (k a b c : ℕ) :
    fourLatMon R k a b c = MvPowerSeries.monomial (toExp ![k, a, b, c]) (1 : R) := by rfl
private lemma fourLatMon_zero (R : Type*) [CommRing R] : fourLatMon R 0 0 0 0 = 1 := by
  rw [fourLatMon_def, show toExp (![0, 0, 0, 0] : Fin 4 → ℕ) = 0 from by
    rw [toExp_eq_zero_iff]; ext i; fin_cases i <;> rfl, MvPowerSeries.monomial_zero_eq_C, map_one]
private lemma fourLatMon_mul (R : Type*) [CommRing R] (k₁ a₁ b₁ c₁ k₂ a₂ b₂ c₂ : ℕ) :
    fourLatMon R k₁ a₁ b₁ c₁ * fourLatMon R k₂ a₂ b₂ c₂ =
      fourLatMon R (k₁ + k₂) (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  simp only [fourLatMon_def, MvPowerSeries.monomial_mul_monomial, mul_one, ← toExp_add]
  congr 2; ext i; fin_cases i <;> rfl
private lemma mon_toNat_eq_fourLatMon (R : Type*) [CommRing R] (p : Fin 4 → ℤ) :
    MvPowerSeries.monomial (toExp fun i ↦ (p i).toNat) (1 : R) =
      fourLatMon R (p 0).toNat (p 1).toNat (p 2).toNat (p 3).toNat := by
  rw [fourLatMon_def]; congr 2; ext i; fin_cases i <;> rfl
private lemma hasFiniteDegFibers_of_nonneg {S : Set (Fin 4 → ℤ)}
    (hS : ∀ p ∈ S, ∀ i, 0 ≤ p i) : HasFiniteDegFibers S (fun m i ↦ (m i).toNat) := by
  intro e; refine (Set.finite_singleton (fun i : Fin 4 ↦ (e i : ℤ))).subset fun p ⟨hp, hdeg⟩ ↦ ?_
  ext i; have hi : (p i).toNat = e i := congrFun hdeg i; have := hS p hp i; omega
private noncomputable def coneFactor4 (R : Type*) [CommRing R] (g : Fin 4 → ℤ) :
    MvPowerSeries (Fin 4) R := 1 - fourLatMon R (g 0).toNat (g 1).toNat (g 2).toNat (g 3).toNat
private lemma fourCone_ipt_eq_list (R : Type*) [CommRing R] (C : HalfOpenSimplicialCone 4 4)
    (L : List (Fin 4 → ℤ)) (hs : C.parLatticePoints = {p | p ∈ L})
    (hgen : ∀ j i, 0 ≤ C.gens j i := by decide) (hnd : L.Nodup := by decide)
    (hpar : ∀ p ∈ L, ∀ i, 0 ≤ p i := by decide) :
    coneFactor4 R (C.gens 0) * coneFactor4 R (C.gens 1) * coneFactor4 R (C.gens 2) *
      coneFactor4 R (C.gens 3) * (intPointTransform C.latticePoints : MvPowerSeries (Fin 4) R) =
    (L.map fun p ↦ fourLatMon R (p 0).toNat (p 1).toNat (p 2).toNat (p 3).toNat).sum := by
  let s := L.toFinset
  have hs' : C.parLatticePoints = (s : Set (Fin 4 → ℤ)) := by ext p; simp [hs, s]
  have h := C.prod_one_sub_mul_intPointTransform_cone (R := R)
    (fun p hp ↦ hpar p (by rw [hs] at hp; exact hp)) hgen
  rw [Fin.prod_univ_four, hs', intPointTransform_def (S := (s : Set (Fin 4 → ℤ))),
    weightedIntPointSeries_of_finite s.finite_toSet, Finset.finite_toSet_toFinset] at h
  simpa only [coneFactor4, s, List.sum_toFinset _ hnd, mon_toNat_eq_fourLatMon, map_one, one_mul,
    mul_assoc] using h

theorem intPointTransform_fourCone11A (R : Type*) [CommRing R] :
    (1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 1 1 0) * (1 - fourLatMon R 1 0 2 1) *
      (1 - fourLatMon R 1 1 0 2) *
      (intPointTransform fourCone11A.latticePoints : MvPowerSeries (Fin 4) R) = 1 := by
  simpa [coneFactor4, fourCone11A_gens, fourGen₁, fourGen₄, fourGen₆, fourGen₈, fourLatMon_zero]
    using fourCone_ipt_eq_list R fourCone11A [0] (by ext p; simp [parLatticePoints_fourCone11A])
theorem intPointTransform_fourCone11B (R : Type*) [CommRing R] :
    (1 - fourLatMon R 1 1 1 0) * (1 - fourLatMon R 1 1 1 1) * (1 - fourLatMon R 1 0 2 1) *
      (1 - fourLatMon R 1 1 0 2) *
      (intPointTransform fourCone11B.latticePoints : MvPowerSeries (Fin 4) R) =
    fourLatMon R 1 1 1 1 := by
  simpa [coneFactor4, fourCone11B_gens, fourGen₄, fourGen₅, fourGen₆, fourGen₈] using
    fourCone_ipt_eq_list R fourCone11B [![1, 1, 1, 1]]
      (by ext p; simp [parLatticePoints_fourCone11B])
theorem intPointTransform_fourPart11Set (R : Type*) [CommRing R] :
    (1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 1 1 0) * (1 - fourLatMon R 1 0 2 1) *
      (1 - fourLatMon R 1 1 0 2) * (1 - fourLatMon R 1 1 1 1) *
      (intPointTransform fourPart11Set : MvPowerSeries (Fin 4) R) = 1 - fourLatMon R 2 1 3 1 := by
  have hfinA := hasFiniteDegFibers_of_nonneg (S := fourCone11A.latticePoints) fun p hp ↦
    nonneg_fin4_of_valid (by rw [latticePoints_fourCone11A] at hp; exact hp.1.1)
  have hfinB := hasFiniteDegFibers_of_nonneg (S := fourCone11B.latticePoints) fun p hp ↦
    nonneg_fin4_of_valid (by rw [latticePoints_fourCone11B] at hp; exact hp.1.1)
  rw [← union_fourCone11A_fourCone11B, intPointTransform_def,
    weightedIntPointSeries_union_disjoint _ disjoint_fourCone11A_fourCone11B hfinA hfinB,
    ← intPointTransform_def, ← intPointTransform_def]
  calc _ = (1 - fourLatMon R 1 1 1 1) * ((1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 1 1 0) *
        (1 - fourLatMon R 1 0 2 1) * (1 - fourLatMon R 1 1 0 2) *
        intPointTransform fourCone11A.latticePoints) +
      (1 - fourLatMon R 1 0 2 0) * ((1 - fourLatMon R 1 1 1 0) * (1 - fourLatMon R 1 1 1 1) *
        (1 - fourLatMon R 1 0 2 1) * (1 - fourLatMon R 1 1 0 2) *
        intPointTransform fourCone11B.latticePoints) := by ring
    _ = 1 - fourLatMon R 2 1 3 1 := by
      rw [intPointTransform_fourCone11A, intPointTransform_fourCone11B, mul_one, sub_mul, one_mul,
        fourLatMon_mul]; ring
theorem intPointTransform_fourCone12 (R : Type*) [CommRing R] :
    (1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 1 0 0) * (1 - fourLatMon R 1 1 1 0) *
      (1 - fourLatMon R 1 1 0 2) *
      (intPointTransform fourCone12.latticePoints : MvPowerSeries (Fin 4) R) =
    fourLatMon R 1 1 0 0 + fourLatMon R 1 1 0 1 := by
  simpa [coneFactor4, fourCone12_gens, fourGen₁, fourGen₃, fourGen₄, fourGen₈] using
    fourCone_ipt_eq_list R fourCone12 [![1, 1, 0, 0], ![1, 1, 0, 1]]
      (by ext p; simp [parLatticePoints_fourCone12])
theorem intPointTransform_fourCone21 (R : Type*) [CommRing R] :
    (1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 0 2 1) * (1 - fourLatMon R 1 0 0 3) *
      (1 - fourLatMon R 1 1 0 2) *
      (intPointTransform fourCone21.latticePoints : MvPowerSeries (Fin 4) R) =
    fourLatMon R 1 0 0 3 + fourLatMon R 1 0 1 2 := by
  simpa [coneFactor4, fourCone21_gens, fourGen₁, fourGen₆, fourGen₇, fourGen₈] using
    fourCone_ipt_eq_list R fourCone21 [![1, 0, 0, 3], ![1, 0, 1, 2]]
      (by ext p; simp [parLatticePoints_fourCone21])
theorem intPointTransform_fourCone22 (R : Type*) [CommRing R] :
    (1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 1 0 0) * (1 - fourLatMon R 1 0 0 3) *
      (1 - fourLatMon R 1 1 0 2) *
      (intPointTransform fourCone22.latticePoints : MvPowerSeries (Fin 4) R) =
    fourLatMon R 2 1 0 3 + fourLatMon R 2 1 0 4 +
      fourLatMon R 2 1 1 2 + fourLatMon R 2 1 1 3 := by
  simpa [coneFactor4, fourCone22_gens, fourGen₁, fourGen₃, fourGen₇, fourGen₈, add_assoc] using
    fourCone_ipt_eq_list R fourCone22 [![2, 1, 0, 3], ![2, 1, 0, 4], ![2, 1, 1, 2], ![2, 1, 1, 3]]
      (by ext p; simp [parLatticePoints_fourCone22])
theorem intPointTransform_fourCone32 (R : Type*) [CommRing R] :
    (1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 1 0 0) * (1 - fourLatMon R 1 0 0 3) *
      (1 - fourLatMon R 1 1 0 2) *
      (intPointTransform fourCone32.latticePoints : MvPowerSeries (Fin 4) R) =
    fourLatMon R 2 1 1 1 + fourLatMon R 2 1 1 2 +
      fourLatMon R 2 1 0 3 + fourLatMon R 2 1 0 4 := by
  simpa [coneFactor4, fourCone32_gens, fourGen₁, fourGen₃, fourGen₇, fourGen₈, add_assoc] using
    fourCone_ipt_eq_list R fourCone32 [![2, 1, 1, 1], ![2, 1, 1, 2], ![2, 1, 0, 3], ![2, 1, 0, 4]]
      (by ext p; simp [parLatticePoints_fourCone32])
theorem intPointTransform_fourCone23 (R : Type*) [CommRing R] :
    (1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 0 0 0) * (1 - fourLatMon R 1 1 0 0) *
      (1 - fourLatMon R 1 0 0 3) *
      (intPointTransform fourCone23.latticePoints : MvPowerSeries (Fin 4) R) =
    fourLatMon R 1 0 0 0 + fourLatMon R 1 0 1 0 + fourLatMon R 1 0 0 1 +
      fourLatMon R 1 0 1 1 + fourLatMon R 1 0 0 2 + fourLatMon R 2 0 1 2 := by
  simpa [coneFactor4, fourCone23_gens, fourGen₁, fourGen₂, fourGen₃, fourGen₇, add_assoc] using
    fourCone_ipt_eq_list R fourCone23
      [![1, 0, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![1, 0, 1, 1], ![1, 0, 0, 2], ![2, 0, 1, 2]]
      (by ext p; simp [parLatticePoints_fourCone23])
theorem intPointTransform_fourCone33 (R : Type*) [CommRing R] :
    (1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 0 0 0) * (1 - fourLatMon R 1 1 0 0) *
      (1 - fourLatMon R 1 0 0 3) *
      (intPointTransform fourCone33.latticePoints : MvPowerSeries (Fin 4) R) =
    fourLatMon R 1 0 0 0 + fourLatMon R 1 0 1 0 + fourLatMon R 1 0 0 1 +
      fourLatMon R 2 0 1 1 + fourLatMon R 1 0 0 2 + fourLatMon R 2 0 1 2 := by
  simpa [coneFactor4, fourCone33_gens, fourGen₁, fourGen₂, fourGen₃, fourGen₇, add_assoc] using
    fourCone_ipt_eq_list R fourCone33
      [![1, 0, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![2, 0, 1, 1], ![1, 0, 0, 2], ![2, 0, 1, 2]]
      (by ext p; simp [parLatticePoints_fourCone33])

/-- General weighted rational generating-function identity for `fourPart31Set` obtained by
subtracting `fourCone31NegOne` from the odd-$b$ points of `fourCone31`. -/
theorem prod_one_sub_mul_weightedIntPointSeries_fourPart31Set {r : ℕ} {R : Type*} [CommRing R]
    {deg : (Fin 4 → ℤ) → (Fin r → ℕ)} {wt : (Fin 4 → ℤ) → R}
    {stepDeg : Fin 4 → Fin r → ℕ} {stepWt : Fin 4 → R} (hstep : ∀ j, stepDeg j ≠ 0)
    (hdeg : ∀ n : Fin 4 → ℕ, deg (![0, 0, -1, 1] + ∑ j, (n j : ℤ) • fourCone31.gens j) =
      deg ![0, 0, -1, 1] + ∑ j, n j • stepDeg j)
    (hwt : ∀ n : Fin 4 → ℕ, wt (![0, 0, -1, 1] + ∑ j, (n j : ℤ) • fourCone31.gens j) =
      wt ![0, 0, -1, 1] * ∏ j, stepWt j ^ n j) :
    (∏ j : Fin 4,
        (1 - MvPowerSeries.C (stepWt j) * MvPowerSeries.monomial (toExp (stepDeg j)) 1)) *
      weightedIntPointSeries fourPart31Set deg wt =
    (1 - (1 - MvPowerSeries.C (stepWt 0) * MvPowerSeries.monomial (toExp (stepDeg 0)) 1) *
        (1 - MvPowerSeries.C (stepWt 1) * MvPowerSeries.monomial (toExp (stepDeg 1)) 1)) *
      (MvPowerSeries.C (wt ![0, 0, -1, 1]) *
        MvPowerSeries.monomial (toExp (deg ![0, 0, -1, 1])) 1) := by
  have hev : ∀ j : Fin 4, Even (fourCone31.gens j 2) := fun j ↦ by
    fin_cases j <;> simp [fourCone31_gens, fourGen₁, fourGen₆, fourGen₇, fourGen₈]
  have hP : {p ∈ fourCone31.parLatticePoints | Odd (p 2)} = {![0, 0, -1, 1]} := by
    ext p; simp only [Set.mem_ofPred, parLatticePoints_fourCone31, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h, ho⟩ ↦ h.elim id fun h' ↦ (Int.not_even_iff_odd.mpr ho (h' ▸ ⟨0, rfl⟩)).elim,
      by rintro rfl; exact ⟨Or.inl rfl, ⟨-1, by decide⟩⟩⟩
  have hsub : ({![0, 0, -1, 1]} : Set (Fin 4 → ℤ)) ⊆ fourCone31.parLatticePoints := by
    rw [parLatticePoints_fourCone31]; simp
  have htiled : {p ∈ fourCone31.latticePoints | Odd (p 2)} =
      fourCone31.tiledSet {![0, 0, -1, 1]} := by
    rw [fourCone31.latticePoints_odd_eq_tiledSet hev, hP]
  have hodd := fourCone31.prod_one_sub_mul_weightedIntPointSeries_tiledSet hsub
    (Set.finite_singleton _) hstep (by rintro _ rfl n; exact hdeg n)
    (by rintro _ rfl n; exact hwt n)
  rw [← htiled, Set.Finite.toFinset_singleton, Finset.sum_singleton] at hodd
  have hn_emb (n : Fin 2 → ℕ) : (∑ j : Fin 2, (n j : ℤ) • fourCone31NegOne.gens j) =
      ∑ j : Fin 4, (![0, 0, n 0, n 1] j : ℤ) • fourCone31.gens j := by
    rw [Fin.sum_univ_two, Fin.sum_univ_four, fourCone31NegOne_gens, fourCone31_gens]; simp
  have hneg := fourCone31NegOne.prod_one_sub_mul_weightedIntPointSeries_cone
    (deg := deg) (wt := wt) (stepDeg := fun j ↦ stepDeg (![2, 3] j))
    (stepWt := fun j ↦ stepWt (![2, 3] j)) (fun j ↦ by fin_cases j <;> exact hstep _)
    (by rw [parLatticePoints_fourCone31NegOne]; rintro _ rfl n
        rw [hn_emb n, hdeg ![0, 0, n 0, n 1], Fin.sum_univ_four, Fin.sum_univ_two]; simp)
    (by rw [parLatticePoints_fourCone31NegOne]; rintro _ rfl n
        rw [hn_emb n, hwt ![0, 0, n 0, n 1], Fin.prod_univ_four, Fin.prod_univ_two]; simp)
  rw [show fourCone31NegOne.parLatticeFinset = {![0, 0, -1, 1]} from by
    ext p; simp [parLatticePoints_fourCone31NegOne], Finset.sum_singleton, Fin.prod_univ_two]
      at hneg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hneg
  have hfin : HasFiniteDegFibers {p ∈ fourCone31.latticePoints | Odd (p 2)} deg :=
    htiled ▸ fourCone31.hasFiniteDegFibers_tiledSet hsub hstep (by rintro _ rfl n; exact hdeg n)
  have hsdiff := weightedIntPointSeries_sdiff wt fourCone31NegOne_subset_odd_fourCone31 hfin
  rw [sdiff_odd_fourCone31_eq_fourPart31Set] at hsdiff
  rw [hsdiff, mul_sub, hodd, Fin.prod_univ_four]
  let m₀ := MvPowerSeries.C (wt ![0, 0, -1, 1]) *
    MvPowerSeries.monomial (toExp (deg ![0, 0, -1, 1])) 1
  calc m₀ - _ = m₀ -
      (1 - MvPowerSeries.C (stepWt 0) * MvPowerSeries.monomial (toExp (stepDeg 0)) 1) *
      (1 - MvPowerSeries.C (stepWt 1) * MvPowerSeries.monomial (toExp (stepDeg 1)) 1) *
      ((1 - MvPowerSeries.C (stepWt 2) * MvPowerSeries.monomial (toExp (stepDeg 2)) 1) *
        (1 - MvPowerSeries.C (stepWt 3) * MvPowerSeries.monomial (toExp (stepDeg 3)) 1) *
        weightedIntPointSeries fourCone31NegOne.latticePoints deg wt) := by ring
    _ = _ := by rw [hneg]; ring

private def degShift31 (p : Fin 4 → ℤ) : Fin 4 → ℕ :=
  fun i ↦ (p i + (![0, 0, 1, 0] : Fin 4 → ℤ) i).toNat
private lemma weighted_degShift31_eq_mul (R : Type*) [CommRing R] {S : Set (Fin 4 → ℤ)}
    (hnn : ∀ p ∈ S, ∀ i, 0 ≤ p i) :
    weightedIntPointSeries S degShift31 (fun _ ↦ (1 : R)) =
      fourLatMon R 0 0 1 0 * intPointTransform S := by
  have hdeg : ∀ p ∈ S, degShift31 p = ![0, 0, 1, 0] + fun i ↦ (p i).toNat := fun p hp ↦ by
    ext i; have he : 0 ≤ (![0, 0, 1, 0] : Fin 4 → ℤ) i := by fin_cases i <;> decide
    have hto : ((![0, 0, 1, 0] : Fin 4 → ℤ) i).toNat = (![0, 0, 1, 0] : Fin 4 → ℕ) i := by
      fin_cases i <;> rfl
    simp only [degShift31, Pi.add_apply, Int.toNat_add (hnn p hp i) he, hto, add_comm]
  ext d; rw [fourLatMon_def, MvPowerSeries.coeff_monomial_mul, intPointTransform_def]
  change (∑ᶠ m ∈ {m ∈ S | degShift31 m = fun i ↦ d i}, (1 : R)) =
    if toExp ![0, 0, 1, 0] ≤ d then
      1 * ∑ᶠ m ∈ {m ∈ S | (fun i ↦ (m i).toNat) = fun i ↦ (d - toExp ![0, 0, 1, 0]) i}, (1 : R)
    else 0
  split_ifs with hle
  · rw [one_mul, show {m ∈ S | degShift31 m = fun i ↦ d i} =
        {m ∈ S | (fun i ↦ (m i).toNat) = fun i ↦ (d - toExp ![0, 0, 1, 0]) i} from by
      ext m; simp only [Set.mem_ofPred]; refine and_congr_right fun hm ↦ ?_
      rw [hdeg m hm]; constructor <;> intro h <;> ext i <;>
        (have hi := congrFun h i; have hlei := hle i
         simp only [Pi.add_apply, Finsupp.tsub_apply, toExp_apply] at hi hlei ⊢; omega)]
  · rw [show {m ∈ S | degShift31 m = fun i ↦ d i} = ∅ from by
      ext m; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
      intro hm heq; apply hle; intro i
      have hi := congrFun (hdeg m hm |>.symm.trans heq) i
      simp only [Pi.add_apply, toExp_apply] at hi ⊢; omega, finsum_mem_empty]

theorem intPointTransform_fourPart31Set (R : Type*) [CommRing R] :
    (1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 0 2 1) * (1 - fourLatMon R 1 0 0 3) *
      (1 - fourLatMon R 1 1 0 2) *
      (intPointTransform fourPart31Set : MvPowerSeries (Fin 4) R) =
    fourLatMon R 1 0 1 1 + fourLatMon R 1 0 1 2 - fourLatMon R 2 0 3 2 := by
  have hmain := prod_one_sub_mul_weightedIntPointSeries_fourPart31Set
    (deg := degShift31) (wt := fun _ ↦ (1 : R))
    (stepDeg := fun j i ↦ (fourCone31.gens j i).toNat) (stepWt := fun _ ↦ (1 : R))
    (fun j h0 ↦ by
      have := congrFun h0 0
      fin_cases j <;> simp [fourCone31_gens, fourGen₁, fourGen₆, fourGen₇, fourGen₈] at this)
    (fun n ↦ by
      ext i; refine Nat.cast_injective (R := ℤ) ?_
      have hG : ∀ j, 0 ≤ fourCone31.gens j i := by decide +revert
      have hp : 0 ≤ (![0, 0, -1, 1] : Fin 4 → ℤ) i + (![0, 0, 1, 0] : Fin 4 → ℤ) i := by
        fin_cases i <;> decide
      have hsn : 0 ≤ ∑ j : Fin 4, (n j : ℤ) * fourCone31.gens j i :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hG j)
      simp only [degShift31, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
      rw [show (![0, 0, -1, 1] : Fin 4 → ℤ) i + (∑ j, (n j : ℤ) * fourCone31.gens j i) +
          (![0, 0, 1, 0] : Fin 4 → ℤ) i = ((![0, 0, -1, 1] : Fin 4 → ℤ) i +
            (![0, 0, 1, 0] : Fin 4 → ℤ) i) + ∑ j, (n j : ℤ) * fourCone31.gens j i by ring,
        Int.toNat_of_nonneg (add_nonneg hp hsn), Int.toNat_of_nonneg hp]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Int.toNat_of_nonneg (hG j)])
    (fun _ ↦ by simp)
  rw [Fin.prod_univ_four, weighted_degShift31_eq_mul R
    (fun _ hp ↦ nonneg_fin4_of_valid (mem_fourPart31Set_iff.mp hp).1),
    show degShift31 ![0, 0, -1, 1] = ![0, 0, 0, 1] from by ext i; fin_cases i <;> rfl] at hmain
  simp only [map_one, one_mul, mon_toNat_eq_fourLatMon, ← fourLatMon_def, fourCone31_gens,
    fourGen₁, fourGen₆, fourGen₇, fourGen₈, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hmain
  change (1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 0 2 1) * (1 - fourLatMon R 1 0 0 3) *
      (1 - fourLatMon R 1 1 0 2) * (fourLatMon R 0 0 1 0 * intPointTransform fourPart31Set) =
    (1 - (1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 0 2 1)) * fourLatMon R 0 0 0 1 at hmain
  have hmul : fourLatMon R 0 0 1 0 * ((1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 0 2 1) *
      (1 - fourLatMon R 1 0 0 3) * (1 - fourLatMon R 1 1 0 2) * intPointTransform fourPart31Set) =
      fourLatMon R 0 0 1 0 *
        (fourLatMon R 1 0 1 1 + fourLatMon R 1 0 1 2 - fourLatMon R 2 0 3 2) := by
    calc _ = (1 - fourLatMon R 1 0 2 0) * (1 - fourLatMon R 1 0 2 1) *
            (1 - fourLatMon R 1 0 0 3) * (1 - fourLatMon R 1 1 0 2) *
            (fourLatMon R 0 0 1 0 * intPointTransform fourPart31Set) := by ring
      _ = fourLatMon R 1 0 2 0 * fourLatMon R 0 0 0 1 +
            fourLatMon R 1 0 2 1 * fourLatMon R 0 0 0 1 -
            fourLatMon R 1 0 2 0 * (fourLatMon R 1 0 2 1 * fourLatMon R 0 0 0 1) := by
            rw [hmain]; ring
      _ = _ := by simp only [fourLatMon_mul, mul_sub, mul_add]
  ext d; have hd := congrArg (MvPowerSeries.coeff (toExp ![0, 0, 1, 0] + d)) hmul
  simpa [fourLatMon_def, MvPowerSeries.coeff_monomial_mul] using hd

/-! ### 9. Witnesses for intermediate parallelepiped display discrepancies -/

theorem erratum_sec4_cone31_par_witness :
    ![1, 0, 0, 2] ∉ fourCone31.latticePoints ∧ ![1, 0, 0, 3] ∈ fourCone31.parLatticePoints ∧
      Even ((![1, 0, 0, 3] : Fin 4 → ℤ) 2) := by
  rw [latticePoints_fourCone31, parLatticePoints_fourCone31]; exact ⟨by simp, by simp, ⟨0, rfl⟩⟩
theorem erratum_sec4_cone22_par_witness :
    ![2, 1, 1, 1] ∉ fourCone22.latticePoints ∧ ![2, 1, 1, 3] ∈ fourCone22.parLatticePoints ∧
      Odd ((![2, 1, 1, 3] : Fin 4 → ℤ) 2) := by
  rw [latticePoints_fourCone22, parLatticePoints_fourCone22]; exact ⟨by simp, by simp, ⟨0, rfl⟩⟩

end Papers.arxiv_2407_21226
