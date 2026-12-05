module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Abreu, Javier Bracho, "Harmonic
   curves and the beauty of Projective Geometry", arXiv:2410.16667 (v1),
   https://arxiv.org/abs/2410.16667. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16667.CoordinatePappus
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.NoncommRing

/-!
# Commutative Field Models and Quaternion Counterexample to Pappus' Theorem

This module proves that Pappus' Theorem (`PappusHolds`) holds in `(ProjPoint K, ProjLine K)` over
every commutative field `K` (in particular `ℚ` and `ℝ`), and fails in `(ProjPoint (Quaternion ℝ),
ProjLine (Quaternion ℝ))` because `i * j ≠ j * i` (`not_pappus_quaternion`), demonstrating the
necessity of the Equipal / Pappus axiom in Section 6 of Abreu and Bracho (`arXiv:2410.16667v1`,
lines 516–518).

## Main declarations

- `Papers.«arxiv-2410.16667».projSpace_pappus_of_field`, `projSpace_pappus_rat`,
  `projSpace_pappus_real`, `not_collinear_quaternion_pappus`, `not_pappus_quaternion`
-/

public section

namespace Papers.arxiv_2410_16667

section FieldPappus

private lemma field_triple_linearIndependent {K : Type*} [Field K]
    {a₀ b₀ : ProjLine K} {O A₁ B₁ : ProjPoint K}
    (hOa : O ∈ a₀) (hOb : O ∈ b₀) (hAb : A₁ ∈ b₀) (hAna : A₁ ∉ a₀)
    (hBa : B₁ ∈ a₀) (hBnb : B₁ ∉ b₀) :
    ∀ c₀ c₁ c₂ : K, c₀ • O.rep + c₁ • A₁.rep + c₂ • B₁.rep = 0 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hAO : A₁ ≠ O := fun h ↦ hAna (h ▸ hOa)
  have hBO : B₁ ≠ O := fun h ↦ hBnb (h ▸ hOb)
  have hb₀_eq : b₀ = projLineOfPoints hAO := projLine_unique_of_mem hAO hAb hOb
  have ha₀_eq : a₀ = projLineOfPoints hBO := projLine_unique_of_mem hBO hBa hOa
  intro c₀ c₁ c₂ hlin
  have hc₂ : c₂ = 0 := by
    by_contra hc₂0
    have hmem_b₀ : B₁ ∈ b₀ := by
      rw [hb₀_eq, mem_projLineOfPoints_iff, ← B₁.mk_rep,
        ← Projectivization.Subspace.mem_submodule_iff _ B₁.rep_ne_zero,
        Projectivization.submodule_joinLine, Projectivization.submodule_eq,
        Projectivization.submodule_eq]
      have hvec : B₁.rep = (-c₂⁻¹ * c₁) • A₁.rep + (-c₂⁻¹ * c₀) • O.rep := by
        have h1 : c₂ • B₁.rep = (-c₁) • A₁.rep + (-c₀) • O.rep := by
          calc c₂ • B₁.rep = (c₀ • O.rep + c₁ • A₁.rep + c₂ • B₁.rep) -
                c₀ • O.rep - c₁ • A₁.rep := by module
          _ = (-c₁) • A₁.rep + (-c₀) • O.rep := by rw [hlin]; module
        calc B₁.rep = c₂⁻¹ • (c₂ • B₁.rep) := (inv_smul_smul₀ hc₂0 B₁.rep).symm
        _ = (-c₂⁻¹ * c₁) • A₁.rep + (-c₂⁻¹ * c₀) • O.rep := by rw [h1]; module
      rw [hvec]
      exact Submodule.add_mem_sup
        (Submodule.mem_span_singleton.mpr ⟨-c₂⁻¹ * c₁, rfl⟩)
        (Submodule.mem_span_singleton.mpr ⟨-c₂⁻¹ * c₀, rfl⟩)
    exact hBnb hmem_b₀
  rw [hc₂, zero_smul, add_zero] at hlin
  have hc₁ : c₁ = 0 := by
    by_contra hc₁0
    have hAO' : A₁ = O := by
      rw [← A₁.mk_rep, ← O.mk_rep]
      refine (Projectivization.mk_eq_mk_iff' K A₁.rep O.rep A₁.rep_ne_zero O.rep_ne_zero).mpr
        ⟨-c₁⁻¹ * c₀, ?_⟩
      have h1 : c₁ • A₁.rep = (-c₀) • O.rep := by
        calc c₁ • A₁.rep = (c₀ • O.rep + c₁ • A₁.rep) - c₀ • O.rep := by module
        _ = (-c₀) • O.rep := by rw [hlin]; module
      calc (-c₁⁻¹ * c₀) • O.rep = c₁⁻¹ • ((-c₀) • O.rep) := by module
      _ = c₁⁻¹ • (c₁ • A₁.rep) := by rw [h1]
      _ = A₁.rep := inv_smul_smul₀ hc₁0 A₁.rep
    exact hAO hAO'
  rw [hc₁, zero_smul, add_zero] at hlin
  have hc₀ : c₀ = 0 := (smul_eq_zero.mp hlin).resolve_right O.rep_ne_zero
  exact ⟨hc₀, hc₁, hc₂⟩

private lemma field_point_coord_on_line {K : Type*} [Field K]
    {l₁ l₂ : ProjLine K} {O P₁ X : ProjPoint K}
    (hOl₁ : O ∈ l₁) (hOl₂ : O ∈ l₂) (hP₁l₁ : P₁ ∈ l₁) (hP₁nl₂ : P₁ ∉ l₂)
    (hXl₁ : X ∈ l₁) (hXnl₂ : X ∉ l₂) :
    ∃ (α : K) (hv : α • O.rep + P₁.rep ≠ 0),
      Projectivization.mk K (α • O.rep + P₁.rep) hv = X := by
  have hP₁O : P₁ ≠ O := fun h ↦ hP₁nl₂ (h ▸ hOl₂)
  have hl₁_eq : l₁ = projLineOfPoints hP₁O := projLine_unique_of_mem hP₁O hP₁l₁ hOl₁
  have hXrep : X.rep ∈ (K ∙ P₁.rep) ⊔ (K ∙ O.rep) := by
    have h1 : X ∈ projLineOfPoints hP₁O := hl₁_eq ▸ hXl₁
    rw [mem_projLineOfPoints_iff, ← X.mk_rep,
      ← Projectivization.Subspace.mem_submodule_iff _ X.rep_ne_zero,
      Projectivization.submodule_joinLine, Projectivization.submodule_eq,
      Projectivization.submodule_eq] at h1
    exact h1
  obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp hXrep
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨γ, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hβ : β ≠ 0 := by
    intro hβ0
    rw [hβ0, zero_smul, zero_add] at hsum
    have hXO : X = O := by
      rw [← X.mk_rep, ← O.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' K X.rep O.rep X.rep_ne_zero O.rep_ne_zero).mpr
        ⟨γ, hsum⟩
    exact hXnl₂ (hXO ▸ hOl₂)
  have hv : (β⁻¹ * γ) • O.rep + P₁.rep ≠ 0 := by
    intro hv0
    apply X.rep_ne_zero
    calc X.rep = β • ((β⁻¹ * γ) • O.rep + P₁.rep) := by
          rw [← hsum]
          have h1 : β * (β⁻¹ * γ) = γ := by rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
          calc β • P₁.rep + γ • O.rep = (β * (β⁻¹ * γ)) • O.rep + β • P₁.rep := by rw [h1, add_comm]
          _ = β • ((β⁻¹ * γ) • O.rep + P₁.rep) := by module
    _ = 0 := by rw [hv0, smul_zero]
  refine ⟨β⁻¹ * γ, hv, ?_⟩
  conv_rhs => rw [← X.mk_rep]
  refine (Projectivization.mk_eq_mk_iff' K _ X.rep hv X.rep_ne_zero).mpr ⟨β⁻¹, ?_⟩
  rw [← hsum]
  calc β⁻¹ • (β • P₁.rep + γ • O.rep)
      = (β⁻¹ * γ) • O.rep + (β⁻¹ * β) • P₁.rep := by module
  _ = (β⁻¹ * γ) • O.rep + P₁.rep := by rw [inv_mul_cancel₀ hβ, one_smul]

private lemma field_pappus_meet_rep {K : Type*} [Field K]
    {a₀ b₀ ljk lkj : ProjLine K} {O A₁ B₁ Aj Ak Bj Bk P : ProjPoint K}
    (hOa : O ∈ a₀) (hOb : O ∈ b₀) (hAb : A₁ ∈ b₀) (hAna : A₁ ∉ a₀)
    (hBa : B₁ ∈ a₀) (hBnb : B₁ ∉ b₀)
    (hAjb : Aj ∈ b₀) (hAkb : Ak ∈ b₀) (hAjk : Aj ≠ Ak)
    (hBjnb : Bj ∉ b₀) (hBknb : Bk ∉ b₀) (hBjk : Bj ≠ Bk)
    {aj ak bj bk : K}
    {hAj_v : aj • O.rep + A₁.rep ≠ 0}
    (hAj_mk : Projectivization.mk K (aj • O.rep + A₁.rep) hAj_v = Aj)
    {hAk_v : ak • O.rep + A₁.rep ≠ 0}
    (hAk_mk : Projectivization.mk K (ak • O.rep + A₁.rep) hAk_v = Ak)
    {hBj_v : bj • O.rep + B₁.rep ≠ 0}
    (hBj_mk : Projectivization.mk K (bj • O.rep + B₁.rep) hBj_v = Bj)
    {hBk_v : bk • O.rep + B₁.rep ≠ 0}
    (hBk_mk : Projectivization.mk K (bk • O.rep + B₁.rep) hBk_v = Bk)
    (hAj_ljk : Aj ∈ ljk) (hBk_ljk : Bk ∈ ljk)
    (hAk_lkj : Ak ∈ lkj) (hBj_lkj : Bj ∈ lkj)
    (hP_ljk : P ∈ ljk) (hP_lkj : P ∈ lkj) :
    ∃ hw : (aj * bj - ak * bk) • O.rep + (bj - bk) • A₁.rep + (aj - ak) • B₁.rep ≠ 0,
      P = Projectivization.mk K
        ((aj * bj - ak * bk) • O.rep + (bj - bk) • A₁.rep + (aj - ak) • B₁.rep) hw := by
  have hlin := field_triple_linearIndependent hOa hOb hAb hAna hBa hBnb
  have hbj_ne_bk : bj ≠ bk := by
    rintro rfl
    apply hBjk
    rw [← hBj_mk, ← hBk_mk]
  have hw : (aj * bj - ak * bk) • O.rep + (bj - bk) • A₁.rep + (aj - ak) • B₁.rep ≠ 0 := by
    intro hw0
    have ⟨_, h1, _⟩ := hlin (aj * bj - ak * bk) (bj - bk) (aj - ak) hw0
    exact hbj_ne_bk (sub_eq_zero.mp h1)
  let Q := Projectivization.mk K
    ((aj * bj - ak * bk) • O.rep + (bj - bk) • A₁.rep + (aj - ak) • B₁.rep) hw
  have hAjBk : Aj ≠ Bk := fun h ↦ hBknb (h ▸ hAjb)
  have hAkBj : Ak ≠ Bj := fun h ↦ hBjnb (h ▸ hAkb)
  have hljk_eq : ljk = projLineOfPoints hAjBk := projLine_unique_of_mem hAjBk hAj_ljk hBk_ljk
  have hlkj_eq : lkj = projLineOfPoints hAkBj := projLine_unique_of_mem hAkBj hAk_lkj hBj_lkj
  have hQ_ljk : Q ∈ ljk := by
    rw [hljk_eq, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hw,
      Projectivization.submodule_joinLine, ← hAj_mk, ← hBk_mk,
      Projectivization.submodule_mk, Projectivization.submodule_mk]
    have hvec : (aj * bj - ak * bk) • O.rep + (bj - bk) • A₁.rep + (aj - ak) • B₁.rep =
        (bj - bk) • (aj • O.rep + A₁.rep) + (aj - ak) • (bk • O.rep + B₁.rep) := by
      have hsc : aj * bj - ak * bk = (bj - bk) * aj + (aj - ak) * bk := by ring
      rw [hsc]
      module
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨bj - bk, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨aj - ak, rfl⟩)
  have hQ_lkj : Q ∈ lkj := by
    rw [hlkj_eq, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hw,
      Projectivization.submodule_joinLine, ← hAk_mk, ← hBj_mk,
      Projectivization.submodule_mk, Projectivization.submodule_mk]
    have hvec : (aj * bj - ak * bk) • O.rep + (bj - bk) • A₁.rep + (aj - ak) • B₁.rep =
        (bj - bk) • (ak • O.rep + A₁.rep) + (aj - ak) • (bj • O.rep + B₁.rep) := by
      have hsc : aj * bj - ak * bk = (bj - bk) * ak + (aj - ak) * bj := by ring
      rw [hsc]
      module
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨bj - bk, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨aj - ak, rfl⟩)
  have hlines_ne : ljk ≠ lkj := by
    intro heq
    have hAk_ljk : Ak ∈ ljk := heq ▸ hAk_lkj
    have hljk_b₀ : ljk = b₀ :=
      (projLine_unique_of_mem hAjk hAj_ljk hAk_ljk).trans
        (projLine_unique_of_mem hAjk hAjb hAkb).symm
    exact hBknb (hljk_b₀ ▸ hBk_ljk)
  refine ⟨hw, ?_⟩
  rcases Configuration.PartialLinear.eq_or_eq (P := ProjPoint K) (L := ProjLine K)
      hP_ljk hQ_ljk hP_lkj hQ_lkj with hPQ | hll
  · exact hPQ
  · exact absurd hll hlines_ne

/-- Over any commutative field `K`, Pappus' Theorem holds in the coordinate projective 3-space
`(ProjPoint K, ProjLine K)`. -/
theorem projSpace_pappus_of_field (K : Type*) [Field K] :
    PappusHolds (ProjPoint K) (ProjLine K) := by
  intro π a₀ b₀ ha₀ hb₀ hab₀ B₁ B₂ B₃ A₁ A₂ A₃
    hB₁a hB₂a hB₃a hB₁nb hB₂nb hB₃nb hB₁₂ hB₁₃ hB₂₃
    hA₁b hA₂b hA₃b hA₁na hA₂na hA₃na hA₁₂ hA₁₃ hA₂₃
    l₂₃ l₃₂ l₃₁ l₁₃ l₁₂ l₂₁
    hA₂_23 hB₃_23 hA₃_32 hB₂_32 hA₃_31 hB₁_31 hA₁_13 hB₃_13 hA₁_12 hB₂_12 hA₂_21 hB₁_21
    P₁ P₂ P₃ hP₁_23 hP₁_32 hP₂_31 hP₂_13 hP₃_12 hP₃_21
  have hm_ab : LinesMeet a₀ b₀ := Plane.lines_meet ha₀ hb₀
  let O := meetPoint hab₀ hm_ab
  have hOa : O ∈ a₀ := meetPoint_mem_left hab₀ hm_ab
  have hOb : O ∈ b₀ := meetPoint_mem_right hab₀ hm_ab
  obtain ⟨a₁, ha₁_v, ha₁_mk⟩ := field_point_coord_on_line hOb hOa hA₁b hA₁na hA₁b hA₁na
  obtain ⟨a₂, ha₂_v, ha₂_mk⟩ := field_point_coord_on_line hOb hOa hA₁b hA₁na hA₂b hA₂na
  obtain ⟨a₃, ha₃_v, ha₃_mk⟩ := field_point_coord_on_line hOb hOa hA₁b hA₁na hA₃b hA₃na
  obtain ⟨b₁, hb₁_v, hb₁_mk⟩ := field_point_coord_on_line hOa hOb hB₁a hB₁nb hB₁a hB₁nb
  obtain ⟨b₂, hb₂_v, hb₂_mk⟩ := field_point_coord_on_line hOa hOb hB₁a hB₁nb hB₂a hB₂nb
  obtain ⟨b₃, hb₃_v, hb₃_mk⟩ := field_point_coord_on_line hOa hOb hB₁a hB₁nb hB₃a hB₃nb
  obtain ⟨hw₁, hP₁_eq⟩ := field_pappus_meet_rep hOa hOb hA₁b hA₁na hB₁a hB₁nb
    hA₂b hA₃b hA₂₃ hB₂nb hB₃nb hB₂₃
    ha₂_mk ha₃_mk hb₂_mk hb₃_mk hA₂_23 hB₃_23 hA₃_32 hB₂_32 hP₁_23 hP₁_32
  obtain ⟨hw₂, hP₂_eq⟩ := field_pappus_meet_rep hOa hOb hA₁b hA₁na hB₁a hB₁nb
    hA₃b hA₁b hA₁₃.symm hB₃nb hB₁nb hB₁₃.symm
    ha₃_mk ha₁_mk hb₃_mk hb₁_mk hA₃_31 hB₁_31 hA₁_13 hB₃_13 hP₂_31 hP₂_13
  obtain ⟨hw₃, hP₃_eq⟩ := field_pappus_meet_rep hOa hOb hA₁b hA₁na hB₁a hB₁nb
    hA₁b hA₂b hA₁₂ hB₁nb hB₂nb hB₁₂
    ha₁_mk ha₂_mk hb₁_mk hb₂_mk hA₁_12 hB₂_12 hA₂_21 hB₁_21 hP₃_12 hP₃_21
  by_cases hP₁₂ : P₁ = P₂
  · rw [hP₁₂]
    by_cases hP₂₃ : P₂ = P₃
    · rw [hP₂₃]
      obtain ⟨l₀, _⟩ := ProjectiveSpace.exists_skew_lines (P := ProjPoint K) (L := ProjLine K)
      obtain ⟨Q, _, hQP₃⟩ := exists_point_on_line_ne (P := ProjPoint K) l₀ P₃
      exact ⟨join hQP₃, mem_join_right hQP₃, mem_join_right hQP₃, mem_join_right hQP₃⟩
    · exact ⟨join hP₂₃, mem_join_left hP₂₃, mem_join_left hP₂₃, mem_join_right hP₂₃⟩
  · refine ⟨join (L := ProjLine K) hP₁₂, mem_join_left hP₁₂, mem_join_right hP₁₂, ?_⟩
    rw [hP₃_eq, join_eq_projLineOfPoints hP₁₂, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hw₃,
      Projectivization.submodule_joinLine, hP₁_eq, hP₂_eq,
      Projectivization.submodule_mk, Projectivization.submodule_mk]
    have hsum :
        ((a₁ * b₁ - a₂ * b₂) • O.rep + (b₁ - b₂) • A₁.rep + (a₁ - a₂) • B₁.rep) =
          (-1 : K) • ((a₂ * b₂ - a₃ * b₃) • O.rep + (b₂ - b₃) • A₁.rep + (a₂ - a₃) • B₁.rep) +
          (-1 : K) • ((a₃ * b₃ - a₁ * b₁) • O.rep + (b₃ - b₁) • A₁.rep + (a₃ - a₁) • B₁.rep) := by
      have hc₀ : a₁ * b₁ - a₂ * b₂ = (-1) * (a₂ * b₂ - a₃ * b₃) + (-1) * (a₃ * b₃ - a₁ * b₁) := by
        ring
      have hc₁ : b₁ - b₂ = (-1) * (b₂ - b₃) + (-1) * (b₃ - b₁) := by ring
      have hc₂ : a₁ - a₂ = (-1) * (a₂ - a₃) + (-1) * (a₃ - a₁) := by ring
      rw [hc₀, hc₁, hc₂]
      module
    rw [hsum]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨-1, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨-1, rfl⟩)

/-- Pappus' Theorem holds in the rational projective 3-space `(ProjPoint ℚ, ProjLine ℚ)`. -/
theorem projSpace_pappus_rat : PappusHolds (ProjPoint ℚ) (ProjLine ℚ) :=
  projSpace_pappus_of_field ℚ

/-- Pappus' Theorem holds in the real projective 3-space `(ProjPoint ℝ, ProjLine ℝ)`. -/
theorem projSpace_pappus_real : PappusHolds (ProjPoint ℝ) (ProjLine ℝ) :=
  projSpace_pappus_of_field ℝ

end FieldPappus

section QuaternionCounterexample

/-- The quaternion imaginary unit `i = (0, 1, 0, 0) ∈ Quaternion ℝ`. -/
def quaternionUnitI : Quaternion ℝ := ⟨0, 1, 0, 0⟩

/-- The quaternion imaginary unit `j = (0, 0, 1, 0) ∈ Quaternion ℝ`. -/
def quaternionUnitJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

/-- The quaternion units `i` and `j` do not commute (`i * j ≠ j * i`). -/
theorem quaternionUnitI_mul_quaternionUnitJ_ne :
    quaternionUnitI * quaternionUnitJ ≠ quaternionUnitJ * quaternionUnitI := by
  intro h
  have hk := congr_arg QuaternionAlgebra.imK h
  simp [quaternionUnitI, quaternionUnitJ] at hk
  norm_num at hk

private lemma quaternionUnitI_ne_zero : quaternionUnitI ≠ 0 := by
  intro h
  have hi := congr_arg QuaternionAlgebra.imI h
  simp [quaternionUnitI] at hi

private lemma quaternionUnitJ_ne_zero : quaternionUnitJ ≠ 0 := by
  intro h
  have hj := congr_arg QuaternionAlgebra.imJ h
  simp [quaternionUnitJ] at hj

private lemma quaternionUnitI_ne_one : quaternionUnitI ≠ 1 := by
  intro h
  have hi := congr_arg QuaternionAlgebra.imI h
  simp [quaternionUnitI] at hi

private lemma quaternionUnitJ_ne_one : quaternionUnitJ ≠ 1 := by
  intro h
  have hj := congr_arg QuaternionAlgebra.imJ h
  simp [quaternionUnitJ] at hj

/-- In the quaternion projective 3-space `ProjPoint (Quaternion ℝ)`, the three Pappus intersection
points associated to `a = i` and `b = j` in the coordinate plane `x₃ = 0` are not collinear. -/
theorem not_collinear_quaternion_pappus :
    ¬ Collinear (L := ProjLine (Quaternion ℝ))
      (coordPlanePoint (pappusP₁ quaternionUnitI quaternionUnitJ))
      (coordPlanePoint (pappusP₂ quaternionUnitI quaternionUnitJ))
      (coordPlanePoint (pappusP₃ (Quaternion ℝ))) :=
  (coordPappus_collinear_iff_comm
    (a := quaternionUnitI) (b := quaternionUnitJ)
    quaternionUnitJ_ne_zero quaternionUnitI_ne_one quaternionUnitJ_ne_one).not.mpr
    quaternionUnitI_mul_quaternionUnitJ_ne

/-- Pappus' Theorem fails in `(ProjPoint (Quaternion ℝ), ProjLine (Quaternion ℝ))` over the real
quaternions. -/
theorem not_pappus_quaternion :
    ¬ PappusHolds (ProjPoint (Quaternion ℝ)) (ProjLine (Quaternion ℝ)) := by
  intro hpappus
  let B₁ : ProjPoint (Quaternion ℝ) := coordPlanePoint (pappusB₁ (Quaternion ℝ))
  let B₂ : ProjPoint (Quaternion ℝ) := coordPlanePoint (pappusB₂ (Quaternion ℝ))
  let B₃ : ProjPoint (Quaternion ℝ) := coordPlanePoint (pappusB₃ quaternionUnitI)
  let A₁ : ProjPoint (Quaternion ℝ) := coordPlanePoint (pappusA₁ (Quaternion ℝ))
  let A₂ : ProjPoint (Quaternion ℝ) := coordPlanePoint (pappusA₂ (Quaternion ℝ))
  let A₃ : ProjPoint (Quaternion ℝ) := coordPlanePoint (pappusA₃ quaternionUnitJ)
  let P₁ : ProjPoint (Quaternion ℝ) := coordPlanePoint (pappusP₁ quaternionUnitI quaternionUnitJ)
  let P₂ : ProjPoint (Quaternion ℝ) := coordPlanePoint (pappusP₂ quaternionUnitI quaternionUnitJ)
  let P₃ : ProjPoint (Quaternion ℝ) := coordPlanePoint (pappusP₃ (Quaternion ℝ))
  have hB₁₂ : B₁ ≠ B₂ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (Quaternion ℝ) _ _ _ _).mp
      (coordPlanePoint_injective (Quaternion ℝ) h)
    exact one_ne_zero ((congr_fun hc 0).symm.trans (congr_fun hc 2))
  have hB₁₃ : B₁ ≠ B₃ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (Quaternion ℝ) _ _ _ _).mp
      (coordPlanePoint_injective (Quaternion ℝ) h)
    have h0 : c = 1 := by simpa using congr_fun hc 0
    exact quaternionUnitI_ne_zero (by simpa [h0] using congr_fun hc 2)
  have hB₂₃ : B₂ ≠ B₃ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (Quaternion ℝ) _ _ _ _).mp
      (coordPlanePoint_injective (Quaternion ℝ) h)
    have h0 : c = 1 := by simpa using congr_fun hc 0
    exact quaternionUnitI_ne_one (by simpa [h0] using congr_fun hc 2)
  have hA₁₂ : A₁ ≠ A₂ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (Quaternion ℝ) _ _ _ _).mp
      (coordPlanePoint_injective (Quaternion ℝ) h)
    exact one_ne_zero ((congr_fun hc 1).symm.trans (congr_fun hc 2))
  have hA₁₃ : A₁ ≠ A₃ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (Quaternion ℝ) _ _ _ _).mp
      (coordPlanePoint_injective (Quaternion ℝ) h)
    have h1 : c = 1 := by simpa using congr_fun hc 1
    exact quaternionUnitJ_ne_zero (by simpa [h1] using congr_fun hc 2)
  have hA₂₃ : A₂ ≠ A₃ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (Quaternion ℝ) _ _ _ _).mp
      (coordPlanePoint_injective (Quaternion ℝ) h)
    have h1 : c = 1 := by simpa using congr_fun hc 1
    exact quaternionUnitJ_ne_one (by simpa [h1] using congr_fun hc 2)
  let a₀ : ProjLine (Quaternion ℝ) := join (L := ProjLine (Quaternion ℝ)) hB₁₂
  let b₀ : ProjLine (Quaternion ℝ) := join (L := ProjLine (Quaternion ℝ)) hA₁₂
  have hB₁_a₀ : B₁ ∈ a₀ := mem_join_left hB₁₂
  have hB₂_a₀ : B₂ ∈ a₀ := mem_join_right hB₁₂
  have hB₃_a₀ : B₃ ∈ a₀ := by
    change B₃ ∈ join (L := ProjLine (Quaternion ℝ)) hB₁₂
    rw [join_eq_projLineOfPoints hB₁₂, mem_projLineOfPoints_iff]
    dsimp only [B₃, B₁, B₂]
    rw [pappusB₃_def, pappusB₁_def, pappusB₂_def]
    simp only [coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val]
    rw [← Projectivization.Subspace.mem_submodule_iff _ _,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : (![1, 0, quaternionUnitI, 0] : Fin 4 → Quaternion ℝ) =
        (1 - quaternionUnitI) • ![1, 0, 0, 0] +
        quaternionUnitI • ![1, 0, 1, 0] := by
      funext k; fin_cases k <;> simp
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨1 - quaternionUnitI, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨quaternionUnitI, rfl⟩)
  have hA₁_b₀ : A₁ ∈ b₀ := mem_join_left hA₁₂
  have hA₂_b₀ : A₂ ∈ b₀ := mem_join_right hA₁₂
  have hA₃_b₀ : A₃ ∈ b₀ := by
    change A₃ ∈ join (L := ProjLine (Quaternion ℝ)) hA₁₂
    rw [join_eq_projLineOfPoints hA₁₂, mem_projLineOfPoints_iff]
    dsimp only [A₃, A₁, A₂]
    rw [pappusA₃_def, pappusA₁_def, pappusA₂_def]
    simp only [coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val]
    rw [← Projectivization.Subspace.mem_submodule_iff _ _,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : (![0, 1, quaternionUnitJ, 0] : Fin 4 → Quaternion ℝ) =
        (1 - quaternionUnitJ) • ![0, 1, 0, 0] +
        quaternionUnitJ • ![0, 1, 1, 0] := by
      funext k; fin_cases k <;> simp
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨1 - quaternionUnitJ, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨quaternionUnitJ, rfl⟩)
  have fin4_vec_ne_zero_of_zero :
      ∀ {x y z w : Quaternion ℝ}, x ≠ 0 → (![x, y, z, w] : Fin 4 → Quaternion ℝ) ≠ 0 :=
    fun hx h ↦ hx (congr_fun h 0)
  have fin4_vec_ne_zero_of_one :
      ∀ {x y z w : Quaternion ℝ}, y ≠ 0 → (![x, y, z, w] : Fin 4 → Quaternion ℝ) ≠ 0 :=
    fun hy h ↦ hy (congr_fun h 1)
  have hnot_b₀ : ∀ z : Quaternion ℝ,
      Projectivization.mk (Quaternion ℝ) ![1, 0, z, 0]
        (fin4_vec_ne_zero_of_zero one_ne_zero) ∉ b₀ := by
    intro z hmem
    change Projectivization.mk (Quaternion ℝ) ![1, 0, z, 0]
      (fin4_vec_ne_zero_of_zero one_ne_zero) ∈ join (L := ProjLine (Quaternion ℝ)) hA₁₂ at hmem
    rw [join_eq_projLineOfPoints hA₁₂, mem_projLineOfPoints_iff] at hmem
    dsimp only [A₁, A₂] at hmem
    rw [pappusA₁_def, pappusA₂_def] at hmem
    simp only [coordPlanePoint_mk, coordPlaneMap_apply] at hmem
    rw [← Projectivization.Subspace.mem_submodule_iff _ (fin4_vec_ne_zero_of_zero one_ne_zero),
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk] at hmem
    obtain ⟨u, hu, w, hw, heq⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have h0 := congr_fun heq 0
    simp at h0
  have hnot_a₀ : ∀ z : Quaternion ℝ,
      Projectivization.mk (Quaternion ℝ) ![0, 1, z, 0]
        (fin4_vec_ne_zero_of_one one_ne_zero) ∉ a₀ := by
    intro z hmem
    change Projectivization.mk (Quaternion ℝ) ![0, 1, z, 0]
      (fin4_vec_ne_zero_of_one one_ne_zero) ∈ join (L := ProjLine (Quaternion ℝ)) hB₁₂ at hmem
    rw [join_eq_projLineOfPoints hB₁₂, mem_projLineOfPoints_iff] at hmem
    dsimp only [B₁, B₂] at hmem
    rw [pappusB₁_def, pappusB₂_def] at hmem
    simp only [coordPlanePoint_mk, coordPlaneMap_apply] at hmem
    rw [← Projectivization.Subspace.mem_submodule_iff _ (fin4_vec_ne_zero_of_one one_ne_zero),
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk] at hmem
    obtain ⟨u, hu, w, hw, heq⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have h1 := congr_fun heq 1
    simp at h1
  have hB₁_nb₀ : B₁ ∉ b₀ := hnot_b₀ 0
  have hB₂_nb₀ : B₂ ∉ b₀ := hnot_b₀ 1
  have hB₃_nb₀ : B₃ ∉ b₀ := hnot_b₀ quaternionUnitI
  have hA₁_na₀ : A₁ ∉ a₀ := hnot_a₀ 0
  have hA₂_na₀ : A₂ ∉ a₀ := hnot_a₀ 1
  have hA₃_na₀ : A₃ ∉ a₀ := hnot_a₀ quaternionUnitJ
  have hab₀ : a₀ ≠ b₀ := fun h ↦ hB₁_nb₀ (h ▸ hB₁_a₀)
  have ha₀_plane : LineInPlane a₀ (coordPlane (Quaternion ℝ)) :=
    Plane.join_mem (coordPlanePoint_mem_coordPlane (pappusB₁ (Quaternion ℝ)))
      (coordPlanePoint_mem_coordPlane (pappusB₂ (Quaternion ℝ))) hB₁₂
  have hb₀_plane : LineInPlane b₀ (coordPlane (Quaternion ℝ)) :=
    Plane.join_mem (coordPlanePoint_mem_coordPlane (pappusA₁ (Quaternion ℝ)))
      (coordPlanePoint_mem_coordPlane (pappusA₂ (Quaternion ℝ))) hA₁₂
  have hA₂B₃ : A₂ ≠ B₃ := fun h ↦ hB₃_nb₀ (h ▸ hA₂_b₀)
  have hA₃B₂ : A₃ ≠ B₂ := fun h ↦ hB₂_nb₀ (h ▸ hA₃_b₀)
  have hA₃B₁ : A₃ ≠ B₁ := fun h ↦ hB₁_nb₀ (h ▸ hA₃_b₀)
  have hA₁B₃ : A₁ ≠ B₃ := fun h ↦ hB₃_nb₀ (h ▸ hA₁_b₀)
  have hA₁B₂ : A₁ ≠ B₂ := fun h ↦ hB₂_nb₀ (h ▸ hA₁_b₀)
  have hA₂B₁ : A₂ ≠ B₁ := fun h ↦ hB₁_nb₀ (h ▸ hA₂_b₀)
  have hcol := hpappus (coordPlane (Quaternion ℝ)) a₀ b₀ ha₀_plane hb₀_plane hab₀
    B₁ B₂ B₃ A₁ A₂ A₃
    hB₁_a₀ hB₂_a₀ hB₃_a₀ hB₁_nb₀ hB₂_nb₀ hB₃_nb₀ hB₁₂ hB₁₃ hB₂₃
    hA₁_b₀ hA₂_b₀ hA₃_b₀ hA₁_na₀ hA₂_na₀ hA₃_na₀ hA₁₂ hA₁₃ hA₂₃
    (mem_join_left hA₂B₃) (mem_join_right hA₂B₃)
    (mem_join_left hA₃B₂) (mem_join_right hA₃B₂)
    (mem_join_left hA₃B₁) (mem_join_right hA₃B₁)
    (mem_join_left hA₁B₃) (mem_join_right hA₁B₃)
    (mem_join_left hA₁B₂) (mem_join_right hA₁B₂)
    (mem_join_left hA₂B₁) (mem_join_right hA₂B₁)
    P₁ P₂ P₃
    (coordPlanePoint_mem_join_of_mem_joinLine hA₂B₃
      (pappusP₁_mem_joinLines quaternionUnitJ_ne_one).1)
    (coordPlanePoint_mem_join_of_mem_joinLine hA₃B₂
      (pappusP₁_mem_joinLines quaternionUnitJ_ne_one).2)
    (coordPlanePoint_mem_join_of_mem_joinLine hA₃B₁
      (pappusP₂_mem_joinLines quaternionUnitJ_ne_zero).1)
    (coordPlanePoint_mem_join_of_mem_joinLine hA₁B₃
      (pappusP₂_mem_joinLines quaternionUnitJ_ne_zero).2)
    (coordPlanePoint_mem_join_of_mem_joinLine hA₁B₂
      (pappusP₃_mem_joinLines (Quaternion ℝ)).1)
    (coordPlanePoint_mem_join_of_mem_joinLine hA₂B₁
      (pappusP₃_mem_joinLines (Quaternion ℝ)).2)
  exact not_collinear_quaternion_pappus hcol

end QuaternionCounterexample


end Papers.arxiv_2410_16667
