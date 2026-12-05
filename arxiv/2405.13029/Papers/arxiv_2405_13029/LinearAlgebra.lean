module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "Equations of motion
   for general nonholonomic systems from the d'Alembert principle via an algebraic method",
   arXiv:2405.13029 (v1), https://arxiv.org/abs/2405.13029. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Linear-Algebraic Structure of d'Alembert Principle and Virtual Displacements

This module formalizes the linear-algebraic core of Section 2 (`§§2.1–2.3`) of Federico
Talamucci's paper *Equations of motion for general nonholonomic systems from the d'Alembert
principle via an algebraic method* (`arXiv:2405.13029v1`), establishing the multiplier equations
for displacement classes `(A)` and `(B)` and their equivalence in the case `A = C`.

## Main declarations

- `Papers.arxiv_2405_13029.rowSpan`: Submodule of `EuclideanSpace ℝ (Fin m)` spanned by the
  rows of a `κ × m` constraint matrix `A`.
- `Papers.arxiv_2405_13029.virtualSubspace`: Orthogonal complement `(rowSpan A)ᗮ` of virtual
  displacements `δr` satisfying `A *ᵥ δr = 0`.
- `Papers.arxiv_2405_13029.finrank_virtualSubspace`: Dimension `m - κ` of `virtualSubspace A`
  when the rows of `A` are linearly independent (`main.tex:274`).
- `Papers.arxiv_2405_13029.dAlembert_caseA_iff` and
  `Papers.arxiv_2405_13029.dAlembert_caseA_unique_multipliers`: Equivalence of d'Alembert's
  principle under `(delta1)` with the multiplier equations `(eq1)` (`main.tex:270–281`).
- `Papers.arxiv_2405_13029.dAlembert_caseB_iff`: Instantaneous algebraic equivalence for
  class `(B)` (`(eq2a)` and `(wdr)`, `main.tex:284–294`).
- `Papers.arxiv_2405_13029.prop1_y1_zero_valid`, `Papers.arxiv_2405_13029.prop1_existence_rho`,
  and `Papers.arxiv_2405_13029.prop1_eq1_eq2_equiv`: Proposition 1 (`\label{y=0}`,
  `main.tex:364–398`), proving `y₁ = 0` satisfies `(y1)` and equations `(eq1)` and `(eq2)` are
  equivalent when `A = C` and both `(delta1)` and `(delta2)` hold.
- `Papers.arxiv_2405_13029.prop2_zero1_iff_zero2`: Proposition 2 (`\label{zero1,zero2}`,
  `main.tex:400–421`).
- `Papers.arxiv_2405_13029.cor1_commutation_implies_zero2` and
  `Papers.arxiv_2405_13029.cor1_converse_false`: Corollary 1 (`main.tex:423–426`), proving
  `(zero2)` is necessary for `d/dt(δr) = δ(dr/dt)` and constructing a counterexample to the
  converse.

## Source correspondence

- `main.tex:238–281`: `rowSpan`,
  `virtualSubspace`, `finrank_virtualSubspace`, `dAlembert_caseA_iff`,
  `dAlembert_caseA_unique_multipliers`.
- `main.tex:284–337`:
  `dAlembert_caseB_iff`, `caseB_reduce_to_caseA_when_C_zero`.
- `main.tex:364–398` (Proposition 1): `prop1_y1_zero_valid`,
  `prop1_existence_rho`, `prop1_eq1_eq2_equiv`.
- `main.tex:400–426` (Proposition 2, Corollary 1):
  `prop2_zero1_iff_zero2`, `cor1_commutation_implies_zero2`, `cor1_converse_false`.

## Formalization Notes

- `main.tex:274` prints the dimension of the virtual displacement space as `n - κ` before `n = 3N`
  is introduced in Section 2.4; formalized with `m - κ` for `A : Matrix (Fin κ) (Fin m) ℝ`.
- `main.tex:294` refers to the row vectors `B_ν, C_ν` of the `κ × 3N` matrices `B, C` as columns;
  formalized using matrix rows `B ν` and `C ν`.
-/

public section

namespace Papers.arxiv_2405_13029

open Matrix Submodule

section Subspaces

variable {κ m : ℕ}

/-- The row subspace `⟨A₁, …, A_κ⟩ ≤ EuclideanSpace ℝ (Fin m)` spanned by the rows of a
`κ × m` constraint matrix `A`. -/
noncomputable def rowSpan (A : Matrix (Fin κ) (Fin m) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℝ (Set.range fun ν : Fin κ ↦ WithLp.toLp 2 (A ν))

/-- The virtual displacement subspace `W = ⟨A₁, …, A_κ⟩ᗮ ≤ EuclideanSpace ℝ (Fin m)` consisting of
displacements `δr` satisfying `A *ᵥ δr = 0`. -/
noncomputable def virtualSubspace (A : Matrix (Fin κ) (Fin m) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  (rowSpan A)ᗮ

/-- Membership in `rowSpan A` is equivalent to being a linear combination of the rows of `A`. -/
lemma mem_rowSpan_iff (A : Matrix (Fin κ) (Fin m) ℝ) (v : Fin m → ℝ) :
    WithLp.toLp 2 v ∈ rowSpan A ↔ ∃ l : Fin κ → ℝ, ∑ ν : Fin κ, l ν • A ν = v := by
  rw [rowSpan, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    have h := congr_arg WithLp.ofLp hl
    simpa using h
  · rintro ⟨l, rfl⟩
    refine ⟨l, ?_⟩
    ext i
    simp

/-- A displacement `δr` lies in `virtualSubspace A` if and only if `A *ᵥ δr = 0` (`(delta1)`). -/
lemma mem_virtualSubspace_iff (A : Matrix (Fin κ) (Fin m) ℝ) (δr : Fin m → ℝ) :
    WithLp.toLp 2 δr ∈ virtualSubspace A ↔ A *ᵥ δr = 0 := by
  rw [virtualSubspace, Submodule.mem_orthogonal]
  constructor
  · intro h
    ext ν
    have hν := h (WithLp.toLp 2 (A ν)) (Submodule.subset_span ⟨ν, rfl⟩)
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at hν
    simpa [Matrix.mulVec] using hν
  · intro h u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨ν, rfl⟩
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      have hν := congr_fun h ν
      simpa [Matrix.mulVec] using hν
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro a x _ hx
      rw [inner_smul_left, hx, mul_zero]

/-- A vector `v` annihilates every `δr` with `A *ᵥ δr = 0` if and only if `v` lies in the row
span of `A`. -/
lemma dotProduct_eq_zero_of_mulVec_eq_zero_iff (A : Matrix (Fin κ) (Fin m) ℝ) (v : Fin m → ℝ) :
    (∀ δr : Fin m → ℝ, A *ᵥ δr = 0 → dotProduct v δr = 0) ↔
      ∃ l : Fin κ → ℝ, ∑ ν : Fin κ, l ν • A ν = v := by
  rw [← mem_rowSpan_iff, ← Submodule.orthogonal_orthogonal (rowSpan A), Submodule.mem_orthogonal]
  constructor
  · intro h δr hδr
    have hδr' : WithLp.toLp 2 δr.ofLp ∈ virtualSubspace A := hδr
    rw [mem_virtualSubspace_iff] at hδr'
    have h0 := h δr.ofLp hδr'
    rw [← WithLp.toLp_ofLp (p := 2) δr, EuclideanSpace.inner_toLp_toLp, star_trivial]
    exact h0
  · intro h δr hδr
    have hmem : WithLp.toLp 2 δr ∈ (rowSpan A)ᗮ := (mem_virtualSubspace_iff A δr).2 hδr
    have h0 := h (WithLp.toLp 2 δr) hmem
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at h0
    rw [dotProduct_comm] at h0
    exact h0

/-- When the `κ` rows of `A` are linearly independent (full row rank `κ`), the virtual
displacement subspace `W = ⟨A₁, …, A_κ⟩ᗮ` has dimension `m - κ` (`main.tex:274`). -/
theorem finrank_virtualSubspace (A : Matrix (Fin κ) (Fin m) ℝ)
    (hA : LinearIndependent ℝ (fun ν : Fin κ ↦ A ν)) :
    Module.finrank ℝ (virtualSubspace A) = m - κ := by
  have hli : LinearIndependent ℝ (fun ν : Fin κ ↦ WithLp.toLp 2 (A ν)) := by
    rw [Fintype.linearIndependent_iff] at hA ⊢
    intro g hg
    apply hA g
    have h := congr_arg WithLp.ofLp hg
    simpa using h
  have hspan : Module.finrank ℝ (rowSpan A) = κ := by
    rw [rowSpan, finrank_span_eq_card hli, Fintype.card_fin]
  have horth := Submodule.finrank_add_finrank_orthogonal (rowSpan A)
  rw [hspan, finrank_euclideanSpace_fin] at horth
  exact Nat.eq_sub_of_add_eq' horth

end Subspaces

section CaseAAndB

variable {κ m : ℕ}

/-- **Case `(A)` multiplier equivalence (`main.tex:270–281`, `(dap)` + `(delta1)` ↔ `(eq1)`)**:
D'Alembert's principle `(Q̇ - F) · δr = 0` holds for every virtual displacement `δr` satisfying
`A *ᵥ δr = 0` if and only if there exist multipliers `λ : Fin κ → ℝ` such that
`Q̇ = F + ∑ ν, λ ν • A ν`. -/
theorem dAlembert_caseA_iff (A : Matrix (Fin κ) (Fin m) ℝ) (Qdot F : Fin m → ℝ) :
    (∀ δr : Fin m → ℝ, A *ᵥ δr = 0 → dotProduct (Qdot - F) δr = 0) ↔
      ∃ l : Fin κ → ℝ, Qdot = F + ∑ ν : Fin κ, l ν • A ν := by
  rw [dotProduct_eq_zero_of_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, eq_add_of_sub_eq' hl.symm⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l, (add_sub_cancel_left F _).symm⟩

/-- **Uniqueness of multipliers in Case `(A)` (`main.tex:274–281`)**:
When the rows `A₁, …, A_κ` have full rank `κ` (are linearly independent), the multipliers `λ` in
`(eq1)` are uniquely determined by `Q̇ - F`. -/
theorem dAlembert_caseA_unique_multipliers (A : Matrix (Fin κ) (Fin m) ℝ)
    (hA : LinearIndependent ℝ (fun ν : Fin κ ↦ A ν)) (Qdot F : Fin m → ℝ)
    {l₁ l₂ : Fin κ → ℝ}
    (h₁ : Qdot = F + ∑ ν : Fin κ, l₁ ν • A ν)
    (h₂ : Qdot = F + ∑ ν : Fin κ, l₂ ν • A ν) :
    l₁ = l₂ := by
  have hsum : ∑ ν : Fin κ, (l₁ ν - l₂ ν) • A ν = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact add_left_cancel (h₁.symm.trans h₂)
  rw [Fintype.linearIndependent_iff] at hA
  ext ν
  exact sub_eq_zero.mp (hA (l₁ - l₂) hsum ν)

/-- **Case `(B)` instantaneous decomposition (`main.tex:284–294`, `(eq2a)` and `(wdr)`)**:
For any multipliers `μ : Fin κ → ℝ` and any pair `(δr, δrdot)` satisfying `B *ᵥ δr + C *ᵥ δrdot = 0`
(`(delta2)`), d'Alembert's principle `(Q̇ - F) · δr = 0` is equivalent to decomposing
`Q̇ - F = ∑ ν, μ ν • B ν + y` with `y · δr = ∑ ν, μ ν * (C ν · δrdot)`. -/
theorem dAlembert_caseB_iff (B C : Matrix (Fin κ) (Fin m) ℝ) (Qdot F : Fin m → ℝ)
    (μ : Fin κ → ℝ) (δr δrdot : Fin m → ℝ)
    (hB : B *ᵥ δr + C *ᵥ δrdot = 0) :
    dotProduct (Qdot - F) δr = 0 ↔
      ∃ y : Fin m → ℝ,
        Qdot - F = (∑ ν : Fin κ, μ ν • B ν) + y ∧
        dotProduct y δr = ∑ ν : Fin κ, μ ν * dotProduct (C ν) δrdot := by
  have hBC : ∑ ν : Fin κ, μ ν * dotProduct (B ν) δr +
      ∑ ν : Fin κ, μ ν * dotProduct (C ν) δrdot = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    rw [← mul_add]
    have hν := congr_fun hB ν
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec] at hν
    rw [hν, mul_zero]
  constructor
  · intro hdap
    refine ⟨(Qdot - F) - ∑ ν : Fin κ, μ ν • B ν, (add_sub_cancel _ _).symm, ?_⟩
    rw [sub_dotProduct, hdap, zero_sub, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    linarith
  · rintro ⟨y, hy_eq, hy_dot⟩
    rw [hy_eq, add_dotProduct, hy_dot, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    exact hBC

/-- **Reduction `C = 0` (`main.tex:337`)**:
When `C = 0`, `A = B`, `y₁ = 0`, and `μ = λ`, equation `(eq2)` coincides with `(eq1)`. -/
theorem caseB_reduce_to_caseA_when_C_zero (A : Matrix (Fin κ) (Fin m) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (Qdot F : Fin m → ℝ) (l ldot : Fin κ → ℝ) :
    (Qdot - F = ∑ ν : Fin κ,
        (l ν • A ν - (ldot ν • (0 : Fin κ → Fin m → ℝ) ν + l ν • (0 : Fin m → ℝ)) +
          l ν • (Wᵀ *ᵥ (0 : Fin m → ℝ))) + 0) ↔
      Qdot = F + ∑ ν : Fin κ, l ν • A ν := by
  simp only [Pi.zero_apply, smul_zero, add_zero, sub_zero, Matrix.mulVec_zero]
  exact ⟨fun h ↦ eq_add_of_sub_eq' h, fun h ↦ sub_eq_iff_eq_add'.mpr h⟩

end CaseAAndB

section Proposition1And2

variable {κ m : ℕ}

/-- **Proposition 1, Part 1 (`main.tex:364–376`)**:
Assume `A(t) = C(t)` and the virtual displacement curve `δr(t)` satisfies `A(t) *ᵥ δr(t) = 0`
identically in `t`. Then `y₁ = 0` satisfies `(y1)`:
`y₁ · δr(t) = d/dt (∑ ν, μ_ν(t) * (C_ν(t) · δr(t)))`. -/
theorem prop1_y1_zero_valid
    (A C : ℝ → Matrix (Fin κ) (Fin m) ℝ) (μ : ℝ → Fin κ → ℝ) (δr : ℝ → Fin m → ℝ)
    (hAC : ∀ t, A t = C t) (hdelta1 : ∀ t, A t *ᵥ δr t = 0) (t : ℝ) :
    dotProduct (0 : Fin m → ℝ) (δr t) =
      deriv (fun s ↦ ∑ ν : Fin κ, μ s ν * dotProduct (C s ν) (δr s)) t := by
  have hzero : (fun s ↦ ∑ ν : Fin κ, μ s ν * dotProduct (C s ν) (δr s)) = fun _ ↦ 0 := by
    ext s
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    have hν := congr_fun (hdelta1 s) ν
    rw [hAC s] at hν
    simp only [Pi.zero_apply, Matrix.mulVec] at hν
    rw [hν, mul_zero]
  rw [zero_dotProduct, hzero, deriv_const]

/-- **Proposition 1, Part 2 (`main.tex:377–391`)**:
In the case `A = C`, if for every `δr` with `A *ᵥ δr = 0` there exist `δrdot` and `dδr`
satisfying `(delta2)` (`B *ᵥ δr + C *ᵥ δrdot = 0`), the non-commutation relation `(w)`
(`δrdot - dδr = W *ᵥ δr`), and the reduced transpositional relation `(transpgen1)`
(`A_ν · (δrdot - dδr) + (B_ν - Adot_ν) · δr = 0`), then for each `ν` there exist coefficients
`ρ_{ν,σ}` such that `B_ν - Cdot_ν + Wᵀ *ᵥ C_ν = ∑ σ, ρ_{ν,σ} • A_σ`. -/
theorem prop1_existence_rho
    (A B C Adot Cdot : Matrix (Fin κ) (Fin m) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (hAC : A = C) (hAdot : Adot = Cdot)
    (htransp : ∀ δr : Fin m → ℝ, A *ᵥ δr = 0 →
      ∃ δrdot dδr : Fin m → ℝ,
        δrdot - dδr = W *ᵥ δr ∧
        ∀ ν : Fin κ,
          dotProduct (A ν) (δrdot - dδr) + dotProduct (B ν - Adot ν) δr = 0) :
    ∃ ρ : Matrix (Fin κ) (Fin κ) ℝ,
      ∀ ν : Fin κ, B ν - Cdot ν + Wᵀ *ᵥ C ν = ∑ σ : Fin κ, ρ ν σ • A σ := by
  have hrow : ∀ ν : Fin κ, ∃ r : Fin κ → ℝ,
      ∑ σ : Fin κ, r σ • A σ = B ν - Cdot ν + Wᵀ *ᵥ C ν := by
    intro ν
    rw [← dotProduct_eq_zero_of_mulVec_eq_zero_iff]
    intro δr hδr
    rcases htransp δr hδr with ⟨δrdot, dδr, hw, ht⟩
    have hν := ht ν
    rw [hw, hAC, hAdot] at hν
    have hadj : dotProduct (C ν) (W *ᵥ δr) = dotProduct (Wᵀ *ᵥ C ν) δr := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
    rw [hadj] at hν
    rw [add_dotProduct]
    linarith
  choose ρ hρ using hrow
  exact ⟨Matrix.of ρ, fun ν ↦ (hρ ν).symm⟩

/-- **Proposition 1, Part 3 (`main.tex:371, 392–398`, equivalence of `(eq1)` and `(eq2)`)**:
Under `A = C`, `y₁ = 0`, and `B_ν - Cdot_ν + Wᵀ *ᵥ C_ν = ∑ σ, ρ_{ν,σ} • A_σ`, equations `(eq2)`
and `(eq1)` are equivalent:
1. Every solution `(μ, μdot)` of `(eq2)` (with `y₁ = 0`) satisfies `(eq1)` with multipliers
   `λ_σ = ∑ ν, μ_ν * ρ_{ν,σ} - μdot_σ`.
2. Conversely, every solution `λ` of `(eq1)` satisfies `(eq2)` (with `y₁ = 0`) via `(μ, μdot) =
   (0, -λ)`. -/
theorem prop1_eq1_eq2_equiv
    (A B C Cdot : Matrix (Fin κ) (Fin m) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (ρ : Matrix (Fin κ) (Fin κ) ℝ) (Qdot F : Fin m → ℝ)
    (hAC : A = C)
    (hρ : ∀ ν : Fin κ, B ν - Cdot ν + Wᵀ *ᵥ C ν = ∑ σ : Fin κ, ρ ν σ • A σ) :
    (∀ μ μdot : Fin κ → ℝ,
      Qdot - F =
        ∑ ν : Fin κ, μ ν • (B ν - Cdot ν + Wᵀ *ᵥ C ν) - ∑ ν : Fin κ, μdot ν • C ν + 0 →
      Qdot = F + ∑ σ : Fin κ, ((∑ ν : Fin κ, μ ν * ρ ν σ) - μdot σ) • A σ) ∧
    (∀ l : Fin κ → ℝ,
      Qdot = F + ∑ σ : Fin κ, l σ • A σ →
      ∃ μ μdot : Fin κ → ℝ,
        Qdot - F =
          ∑ ν : Fin κ, μ ν • (B ν - Cdot ν + Wᵀ *ᵥ C ν) - ∑ ν : Fin κ, μdot ν • C ν + 0) := by
  constructor
  · intro μ μdot heq2
    simp only [hρ] at heq2
    simp only [← hAC, add_zero] at heq2
    have hswap : (∑ ν : Fin κ, μ ν • ∑ σ : Fin κ, ρ ν σ • A σ) - ∑ ν : Fin κ, μdot ν • A ν =
        ∑ σ : Fin κ, ((∑ ν : Fin κ, μ ν * ρ ν σ) - μdot σ) • A σ := by
      simp only [Finset.smul_sum, smul_smul, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [Finset.sum_comm]
    rw [hswap] at heq2
    exact eq_add_of_sub_eq' heq2
  · intro l heq1
    refine ⟨0, -l, ?_⟩
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_sub, Pi.neg_apply, neg_smul,
      Finset.sum_neg_distrib, neg_neg, add_zero, ← hAC]
    exact sub_eq_iff_eq_add'.mpr heq1

/-- **Proposition 2 (`main.tex:400–421`)**:
In the case `A = C`, assume `(delta1)` and `(delta2)` hold simultaneously so that the reduced
transpositional relation `A_ν · (δrdot - dδr) + (B_ν - Adot_ν) · δr = 0` holds for every
`δr` with `A *ᵥ δr = 0`. Then for each `ν : Fin κ`,
`C_ν · (δrdot - dδr) = 0` for all admissible variations if and only if there exist coefficients
`ϱ_{ν,1}, …, ϱ_{ν,κ} ∈ ℝ` such that `B_ν - Adot_ν = ∑ σ, ϱ_{ν,σ} • A_σ`. -/
theorem prop2_zero1_iff_zero2
    (A B C Adot : Matrix (Fin κ) (Fin m) ℝ)
    (hAC : A = C)
    (htransp : ∀ δr : Fin m → ℝ, A *ᵥ δr = 0 →
      ∃ δrdot dδr : Fin m → ℝ,
        ∀ ν : Fin κ,
          dotProduct (A ν) (δrdot - dδr) + dotProduct (B ν - Adot ν) δr = 0)
    (ν : Fin κ) :
    (∀ δr δrdot dδr : Fin m → ℝ,
      A *ᵥ δr = 0 →
      dotProduct (A ν) (δrdot - dδr) + dotProduct (B ν - Adot ν) δr = 0 →
      dotProduct (C ν) (δrdot - dδr) = 0) ↔
    ∃ ϱ : Fin κ → ℝ, B ν - Adot ν = ∑ σ : Fin κ, ϱ σ • A σ := by
  constructor
  · intro hzero1
    have horth : ∀ δr : Fin m → ℝ, A *ᵥ δr = 0 → dotProduct (B ν - Adot ν) δr = 0 := by
      intro δr hδr
      rcases htransp δr hδr with ⟨δrdot, dδr, ht⟩
      have h1 := hzero1 δr δrdot dδr hδr (ht ν)
      rw [← hAC] at h1
      have h2 := ht ν
      linarith
    rcases (dotProduct_eq_zero_of_mulVec_eq_zero_iff A (B ν - Adot ν)).1 horth with ⟨ϱ, hϱ⟩
    exact ⟨ϱ, hϱ.symm⟩
  · rintro ⟨ϱ, hϱ⟩ δr δrdot dδr hδr ht
    have hadot : dotProduct (B ν - Adot ν) δr = 0 := by
      rw [hϱ, sum_dotProduct]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hσ := congr_fun hδr σ
      simp only [Pi.zero_apply, Matrix.mulVec] at hσ
      rw [smul_dotProduct, smul_eq_mul, hσ, mul_zero]
    rw [← hAC]
    linarith

/-- **Corollary 1, forward implication (`main.tex:423–425`)**:
A necessary condition for the commutation rule `d/dt(δr) = δ(dr/dt)` (`(dtdelta)`) is the
equality `(zero2)`. -/
theorem cor1_commutation_implies_zero2
    (A B Adot : Matrix (Fin κ) (Fin m) ℝ)
    (htransp : ∀ δr : Fin m → ℝ, A *ᵥ δr = 0 →
      ∃ δrdot dδr : Fin m → ℝ,
        δrdot = dδr ∧
        ∀ μ : Fin κ,
          dotProduct (A μ) (δrdot - dδr) + dotProduct (B μ - Adot μ) δr = 0)
    (ν : Fin κ) :
    ∃ ϱ : Fin κ → ℝ, B ν - Adot ν = ∑ σ : Fin κ, ϱ σ • A σ := by
  have horth : ∀ δr : Fin m → ℝ, A *ᵥ δr = 0 → dotProduct (B ν - Adot ν) δr = 0 := by
    intro δr hδr
    rcases htransp δr hδr with ⟨δrdot, dδr, hcomm, ht⟩
    have hν := ht ν
    rw [hcomm, sub_self, dotProduct_zero, zero_add] at hν
    exact hν
  rcases (dotProduct_eq_zero_of_mulVec_eq_zero_iff A (B ν - Adot ν)).1 horth with ⟨ϱ, hϱ⟩
  exact ⟨ϱ, hϱ.symm⟩

/-- **Corollary 1, failure of the converse (`main.tex:426`)**:
Even when `(zero2)` holds, the commutation rule `d/dt(δr) = δ(dr/dt)` need not hold: any
non-zero discrepancy `δrdot - dδr ∈ virtualSubspace A` satisfies `(zero1)` and `(transpgen1)`
with `B = Adot = 0` (`ϱ = 0`) while `δrdot ≠ dδr`. -/
theorem cor1_converse_false :
    ∃ (A B C Adot : Matrix (Fin 1) (Fin 3) ℝ) (δr δrdot dδr : Fin 3 → ℝ),
      A = C ∧
      A *ᵥ δr = 0 ∧
      B *ᵥ δr + C *ᵥ δrdot = 0 ∧
      (∀ ν : Fin 1,
        dotProduct (A ν) (δrdot - dδr) + dotProduct (B ν - Adot ν) δr = 0) ∧
      (∀ ν : Fin 1, ∃ ϱ : Fin 1 → ℝ, B ν - Adot ν = ∑ σ : Fin 1, ϱ σ • A σ) ∧
      δrdot ≠ dδr := by
  let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 0, 0]]
  let δr : Fin 3 → ℝ := ![0, 1, 0]
  let δrdot : Fin 3 → ℝ := ![0, 0, 1]
  let dδr : Fin 3 → ℝ := ![0, 0, 0]
  refine ⟨A, 0, A, 0, δr, δrdot, dδr, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · ext ν
    fin_cases ν
    simp [A, δr, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext ν
    fin_cases ν
    simp [A, δr, δrdot]
  · intro ν
    fin_cases ν
    simp [A, δr, δrdot, dδr, dotProduct, Fin.sum_univ_three]
  · intro ν
    refine ⟨0, ?_⟩
    simp
  · intro h
    have h2 := congr_fun h 2
    simp [δrdot, dδr] at h2

end Proposition1And2

end Papers.arxiv_2405_13029
