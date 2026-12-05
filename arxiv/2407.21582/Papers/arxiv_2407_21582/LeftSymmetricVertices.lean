module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma, Sushil Singla, "Non-linear
   classification of finite-dimensional simple $C^*$-algebras", arXiv:2407.21582,
   https://arxiv.org/abs/2407.21582. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21582.UnitaryVertices
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Left-Symmetric Vertices in Ortho-Digraphs (Section 3: Lemma 3.7, Left Symmetry)

This module formalizes the left-symmetry analysis of **Lemma 3.7** (`\label{lem:unitary}`,
`main.tex:357` and `main.tex:394-399`) of Bojan Kuzma and Sushil Singla, *Non-linear classification
of finite-dimensional simple $C^*$-algebras* (`arXiv:2407.21582`), proved under standard Lean
axioms across all three ortho-digraphs (`Γ₀`, `Γ`, `Γ̂₀`) and all four simple matrix $C^*$-algebra
models (`M_n(ℝ)` over `ℝ`, `M_n(ℂ)` over `ℂ`, `M_n(ℂ)` over `ℝ`, and `M_n(ℍ)` over `ℝ`):

- **Counterexample at `n = 1`** (`lemma_3_7_leftSymmetric_counterexample_n_eq_one` and
  `lemma_3_7_leftSymmetric_counterexample_n_eq_one_projective_and_reduced`): in all four simple
  matrix $C^*$-algebra models at `n = 1` — including `M_1(ℂ)` over `ℝ` (real dimension `2 > 1`) and
  the non-abelian `M_1(ℍ)` over `ℝ` (real dimension `4 > 1`) — every loopless vertex in `Γ₀`, `Γ`,
  and `Γ̂₀` is left-symmetric, and loopless vertices exist (`lemma_3_7_counterexample_nonvacuous`).
- **Sharp repaired theorem for `n ≥ 2`** (`lemma_3_7_no_loopless_leftSymmetric_rclike`,
  `lemma_3_7_no_loopless_leftSymmetric_complex_real`, `lemma_3_7_no_loopless_leftSymmetric_quat`):
  when `2 ≤ n`, there are no loopless left-symmetric vertices in `Γ₀`, `Γ`, or `Γ̂₀`.

## Formalization Notes

In Lemma 3.7 (`main.tex:357`), the closing sentence states that there are no loopless
left-symmetric vertices in `Γ(𝔄)`. Its proof (`main.tex:394-399`) constructs two orthogonal unit
vectors `e_1, e_2` and therefore requires matrix size `n ≥ 2`; at `n = 1` (even when
`dim Γ(𝔄) > 1`, such as `M_1(ℂ)` or `M_1(ℍ)` over `ℝ`), every loopless vertex is left-symmetric.
Both the `n = 1` disproof and the sharp `n ≥ 2` theorem are proved here; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21582

open Quaternion
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Matrix

/-! ### Section 1: Left-symmetry transport and explicit rank-2 real test matrix -/

section Helpers

private theorem isLeftSymmetric_projective_mk_iff {𝔽 E : Type*}
    [NormedDivisionRing 𝔽] [NormedAddCommGroup E] [Module 𝔽 E] [NormSMulClass 𝔽 E]
    {x : E} (hx : x ≠ 0) :
    (NormedSpace.projectiveOrthoDigraph 𝔽 E).IsLeftSymmetricVertex
        (Projectivization.mk 𝔽 x hx) ↔
      (NormedSpace.spatialOrthoDigraph 𝔽 E).IsLeftSymmetricVertex x := by
  simp only [Digraph.isLeftSymmetricVertex_iff, NormedSpace.spatialOrthoDigraph_adj]
  constructor
  · intro h y hxy
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · exact (NormedSpace.projectiveOrthoDigraph_adj_mk hy hx).mp
        (h (Projectivization.mk 𝔽 y hy)
          ((NormedSpace.projectiveOrthoDigraph_adj_mk hx hy).mpr hxy))
  · intro h q hxq
    induction q using Projectivization.ind with | h y hy =>
    exact (NormedSpace.projectiveOrthoDigraph_adj_mk hy hx).mpr
      (h y ((NormedSpace.projectiveOrthoDigraph_adj_mk hx hy).mp hxq))

private theorem isLeftSymmetric_reduced_mk_iff {𝔽 E : Type*}
    [Semiring 𝔽] [SeminormedAddCommGroup E] [Module 𝔽 E] (x : E) :
    (NormedSpace.reducedOrthoDigraph 𝔽 E).IsLeftSymmetricVertex ⟦x⟧ ↔
      (NormedSpace.spatialOrthoDigraph 𝔽 E).IsLeftSymmetricVertex x := by
  simp only [Digraph.isLeftSymmetricVertex_iff, NormedSpace.spatialOrthoDigraph_adj]
  exact ⟨fun h y hxy ↦ (NormedSpace.reducedOrthoDigraph_adj_mk y x).mp
      (h ⟦y⟧ ((NormedSpace.reducedOrthoDigraph_adj_mk x y).mpr hxy)),
    fun h q hxq ↦ Quotient.inductionOn' q (fun y hxy ↦
      (NormedSpace.reducedOrthoDigraph_adj_mk y x).mpr
        (h y ((NormedSpace.reducedOrthoDigraph_adj_mk x y).mp hxy))) hxq⟩

/-- Real rank-2 test matrix `B = w₁ w₁ᵀ - (1/3) w₂ w₂ᵀ` from `main.tex:399` for `n ≥ 2`, showing
that `s₀ e₀ e₀ᵀ` (`s₀ > 0`) is orthogonal to `B` at `e₀`, while `B` is not orthogonal to
`s₀ e₀ e₀ᵀ`. -/
private theorem exists_real_rank1_not_leftSymmetric {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      B 0 0 = 0 ∧
      (∀ x : Fin n → ℝ, ∑ i : Fin n, (B *ᵥ x) i ^ 2 ≤ ∑ i : Fin n, x i ^ 2) ∧
      (∃ u : Fin n → ℝ, ∑ i : Fin n, u i ^ 2 = 1 ∧ ∑ i : Fin n, (B *ᵥ u) i ^ 2 = 1) ∧
      (∀ x : Fin n → ℝ, ∑ i : Fin n, (B *ᵥ x) i ^ 2 = ∑ i : Fin n, x i ^ 2 →
        (B *ᵥ x) 0 * x 0 = (1 / 4 : ℝ) * ∑ i : Fin n, x i ^ 2) := by
  let e₁ : Fin n := ⟨1, hn2⟩
  have he01 : (0 : Fin n) ≠ e₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [e₁] at hv
  obtain ⟨c, sn, rfl, hcs_sq, hc3s⟩ :
      ∃ c sn : ℝ, c = -1 / 2 ∧ c ^ 2 + sn ^ 2 = 1 ∧ c ^ 2 - (1 / 3 : ℝ) * sn ^ 2 = 0 := by
    refine ⟨-1 / 2, Real.sqrt 3 / 2, rfl, ?_, ?_⟩
    · rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let w₁' : Fin n → ℝ := fun i ↦ if i = 0 then (-1 / 2 : ℝ) else if i = e₁ then sn else 0
  let w₂ : Fin n → ℝ := fun i ↦ if i = 0 then -sn else if i = e₁ then (-1 / 2 : ℝ) else 0
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r l ↦ w₁' r * w₁' l - (1 / 3 : ℝ) * (w₂ r * w₂ l)
  have hBe00 : B 0 0 = 0 := by
    simp only [B, Matrix.of_apply, w₁', w₂, ↓reduceIte]
    linear_combination hc3s
  have hB_mulVec : ∀ x : Fin n → ℝ, ∀ r : Fin n,
      (B *ᵥ x) r = w₁' r * ((-1 / 2 : ℝ) * x 0 + sn * x e₁) -
        (1 / 3 : ℝ) * w₂ r * (-sn * x 0 + (-1 / 2 : ℝ) * x e₁) := by
    intro x r
    simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [← Finset.sum_subset (s₁ := {0, e₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair he01]
        by_cases hr0 : r = 0 <;> by_cases hr1 : r = e₁ <;>
          simp [w₁', hr0, hr1, he01.symm] <;> ring
      · intro l _ hl
        rw [Finset.mem_insert, Finset.mem_singleton] at hl
        push Not at hl; simp [w₁', hl.1, hl.2]
    · rw [← Finset.sum_subset (s₁ := {0, e₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair he01]
        by_cases hr0 : r = 0 <;> by_cases hr1 : r = e₁ <;>
          simp [w₂, hr0, hr1, he01.symm] <;> ring
      · intro l _ hl
        rw [Finset.mem_insert, Finset.mem_singleton] at hl
        push Not at hl; simp [w₂, hl.1, hl.2]
  have hB_norm_sq : ∀ x : Fin n → ℝ,
      ∑ r : Fin n, (B *ᵥ x) r ^ 2 =
        ((-1 / 2 : ℝ) * x 0 + sn * x e₁) ^ 2 +
          (1 / 9 : ℝ) * (-sn * x 0 + (-1 / 2 : ℝ) * x e₁) ^ 2 := by
    intro x
    rw [← Finset.sum_subset (s₁ := {0, e₁}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair he01, hB_mulVec x 0, hB_mulVec x e₁]
      simp only [w₁', w₂, ↓reduceIte, he01.symm]
      set α : ℝ := (-1 / 2 : ℝ) * x 0 + sn * x e₁
      set β : ℝ := -sn * x 0 + (-1 / 2 : ℝ) * x e₁
      have h1 : ((-1 / 2 : ℝ) * α - 1 / 3 * -sn * β) ^ 2 +
          (sn * α - 1 / 3 * (-1 / 2 : ℝ) * β) ^ 2 =
          ((-1 / 2 : ℝ) ^ 2 + sn ^ 2) * (α ^ 2 + (1 / 9 : ℝ) * β ^ 2) := by ring
      rw [h1, hcs_sq, one_mul]
    · intro r _ hr
      rw [Finset.mem_insert, Finset.mem_singleton] at hr
      push Not at hr
      rw [hB_mulVec x r]; simp [w₁', w₂, hr.1, hr.2]
  have hrot_sq : ∀ x : Fin n → ℝ,
      ((-1 / 2 : ℝ) * x 0 + sn * x e₁) ^ 2 + (-sn * x 0 + (-1 / 2 : ℝ) * x e₁) ^ 2 =
        x 0 ^ 2 + x e₁ ^ 2 := fun x ↦
    calc ((-1 / 2 : ℝ) * x 0 + sn * x e₁) ^ 2 + (-sn * x 0 + (-1 / 2 : ℝ) * x e₁) ^ 2
        = ((-1 / 2 : ℝ) ^ 2 + sn ^ 2) * (x 0 ^ 2 + x e₁ ^ 2) := by ring
      _ = x 0 ^ 2 + x e₁ ^ 2 := by rw [hcs_sq, one_mul]
  have hpair_le : ∀ x : Fin n → ℝ, x 0 ^ 2 + x e₁ ^ 2 ≤ ∑ i : Fin n, x i ^ 2 := fun x ↦ by
    have hp : ∑ i ∈ ({0, e₁} : Finset (Fin n)), x i ^ 2 = x 0 ^ 2 + x e₁ ^ 2 :=
      Finset.sum_pair he01
    rw [← hp]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (x i)
  refine ⟨B, hBe00, ?_, ?_, ?_⟩
  · intro x
    rw [hB_norm_sq x]
    have hle1 : ((-1 / 2 : ℝ) * x 0 + sn * x e₁) ^ 2 +
        (1 / 9 : ℝ) * (-sn * x 0 + (-1 / 2 : ℝ) * x e₁) ^ 2 ≤ x 0 ^ 2 + x e₁ ^ 2 := by
      rw [← hrot_sq x]; linarith [sq_nonneg (-sn * x 0 + (-1 / 2 : ℝ) * x e₁)]
    exact hle1.trans (hpair_le x)
  · refine ⟨w₁', ?_, ?_⟩
    · rw [← Finset.sum_subset (s₁ := {0, e₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair he01]; simp only [w₁', ↓reduceIte, he01.symm]; exact hcs_sq
      · intro r _ hr
        rw [Finset.mem_insert, Finset.mem_singleton] at hr
        push Not at hr; simp [w₁', hr.1, hr.2]
    · rw [hB_norm_sq w₁']
      simp only [w₁', ↓reduceIte, he01.symm]
      have hα1 : (-1 / 2 : ℝ) * (-1 / 2 : ℝ) + sn * sn = (-1 / 2 : ℝ) ^ 2 + sn ^ 2 := by ring
      have hβ0 : -sn * (-1 / 2 : ℝ) + (-1 / 2 : ℝ) * sn = 0 := by ring
      rw [hα1, hβ0, hcs_sq]; norm_num
  · intro x hEq
    rw [hB_norm_sq x] at hEq
    have hple := hpair_le x
    have hrot := hrot_sq x
    have hβ_sq : (-sn * x 0 + (-1 / 2 : ℝ) * x e₁) ^ 2 = 0 := by
      linarith [sq_nonneg (-sn * x 0 + (-1 / 2 : ℝ) * x e₁)]
    have hβ : -sn * x 0 + (-1 / 2 : ℝ) * x e₁ = 0 := sq_eq_zero_iff.mp hβ_sq
    have hrest : x 0 ^ 2 + x e₁ ^ 2 = ∑ i : Fin n, x i ^ 2 := by linarith
    have hxe₀ : x 0 = (-1 / 2 : ℝ) * ((-1 / 2 : ℝ) * x 0 + sn * x e₁) := by
      calc x 0 = ((-1 / 2 : ℝ) ^ 2 + sn ^ 2) * x 0 := by rw [hcs_sq, one_mul]
        _ = (-1 / 2 : ℝ) * ((-1 / 2 : ℝ) * x 0 + sn * x e₁) -
            sn * (-sn * x 0 + (-1 / 2 : ℝ) * x e₁) := by ring
        _ = (-1 / 2 : ℝ) * ((-1 / 2 : ℝ) * x 0 + sn * x e₁) := by rw [hβ, mul_zero, sub_zero]
    rw [hB_mulVec x 0, hβ, mul_zero, sub_zero]
    simp only [w₁', ↓reduceIte]
    rw [← hrest, ← hrot, hβ_sq, add_zero]
    set α : ℝ := (-1 / 2 : ℝ) * x 0 + sn * x e₁
    have hxα : x 0 = (-1 / 2 : ℝ) * α := hxe₀
    rw [hxα]
    ring

end Helpers

/-! ### Section 2: Counterexample at `n = 1` (`main.tex:357`) -/

section CounterexampleN1

/-- **Counterexample to Lemma 3.7's closing claim at `n = 1`** (`main.tex:357`): in all four simple
matrix $C^*$-algebra models at `n = 1` — including `M_1(ℂ)` over `ℝ` (real dimension `2 > 1`) and
`M_1(ℍ)` over `ℝ` (real dimension `4 > 1`) — every loopless vertex in `Γ₀` is left-symmetric. -/
theorem lemma_3_7_leftSymmetric_counterexample_n_eq_one :
    (∀ (𝕜 : Type*) [RCLike 𝕜] (A : Matrix (Fin 1) (Fin 1) 𝕜), A ≠ 0 →
      (open scoped Matrix.Norms.L2Operator in
        (NormedSpace.spatialOrthoDigraph 𝕜
          (Matrix (Fin 1) (Fin 1) 𝕜)).IsLeftSymmetricVertex A)) ∧
    (∀ (A : Matrix (Fin 1) (Fin 1) ℂ), A ≠ 0 →
      (open scoped Matrix.Norms.L2Operator in
        (NormedSpace.spatialOrthoDigraph ℝ
          (Matrix (Fin 1) (Fin 1) ℂ)).IsLeftSymmetricVertex A)) ∧
    (∀ (A : Matrix (Fin 1) (Fin 1) ℍ[ℝ]), A ≠ 0 →
      (open scoped Matrix.Norms.QuatL2Operator in
        (NormedSpace.spatialOrthoDigraph ℝ
          (Matrix (Fin 1) (Fin 1) ℍ[ℝ])).IsLeftSymmetricVertex A)) := by
  refine ⟨?_, ?_, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    intro 𝕜 _ A hA
    rw [Digraph.isLeftSymmetricVertex_iff]
    intro B hAB
    rw [NormedSpace.spatialOrthoDigraph_adj] at hAB ⊢
    obtain ⟨u, hu_norm, _, hker⟩ := (proposition_3_2_rclike A B).mp hAB
    have hu0 : u.ofLp 0 ≠ 0 := fun h0 ↦ by
      have hu_eq : u = 0 := PiLp.ext fun i ↦ by fin_cases i; exact h0
      rw [hu_eq, norm_zero] at hu_norm; exact zero_ne_one hu_norm
    have hA00 : A 0 0 ≠ 0 := fun h0 ↦
      hA (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; exact h0)
    have hXu : ∀ X : Matrix (Fin 1) (Fin 1) 𝕜,
        (Matrix.toEuclideanLin X u).ofLp 0 = X 0 0 * u.ofLp 0 := fun X ↦ by
      change (X *ᵥ u.ofLp) 0 = _; simp [Matrix.mulVec, dotProduct]
    rw [matrixFunctional_apply, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
      hXu A, hXu B] at hker
    have hconj_ne : starRingEnd 𝕜 (A 0 0 * u.ofLp 0) ≠ 0 := by
      simpa using mul_ne_zero hA00 hu0
    have hBu0 : B 0 0 * u.ofLp 0 = 0 := (mul_eq_zero.mp hker).resolve_right hconj_ne
    have hB00 : B 0 0 = 0 := (mul_eq_zero.mp hBu0).resolve_right hu0
    have hB0 : B = 0 := Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; exact hB00
    rw [hB0]; exact NormedSpace.isBirkhoffOrthogonal_zero_left A
  · open scoped Matrix.Norms.L2Operator in
    intro A _
    rw [Digraph.isLeftSymmetricVertex_iff]
    intro B hAB
    rw [NormedSpace.spatialOrthoDigraph_adj] at hAB ⊢
    obtain ⟨u, hu_norm, _, hker⟩ := (proposition_3_2_complex_real A B).mp hAB
    rw [proposition_3_2_complex_real B A]
    refine ⟨u, hu_norm, ?_, ?_⟩
    · have hBu : ‖Matrix.toEuclideanLin B u‖ = ‖B 0 0‖ * ‖u‖ := by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_one, Fin.sum_univ_one]
        simp [Matrix.mulVec, dotProduct, mul_pow,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      have hB_norm : ‖B‖ = ‖B 0 0‖ := by
        refine le_antisymm ?_ ?_
        · rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
          change ‖Matrix.toEuclideanLin B x‖ ≤ ‖B 0 0‖ * ‖x‖
          rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_one, Fin.sum_univ_one]
          simp [Matrix.mulVec, dotProduct, mul_pow,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        · have hle : ‖Matrix.toEuclideanLin B u‖ ≤ ‖B‖ * ‖u‖ := by
            simpa [Matrix.l2_opNorm_def] using
              (Matrix.toEuclideanLin B).toContinuousLinearMap.le_opNorm u
          rwa [hBu, hu_norm, mul_one, mul_one] at hle
      rw [mem_normAttainingSet_iff, hBu, hB_norm]
    · rw [complexMatrixRealFunctional_apply] at hker ⊢
      rw [← Complex.conj_re, inner_conj_symm]; exact hker
  · open scoped Matrix.Norms.QuatL2Operator in
    intro A _
    rw [Digraph.isLeftSymmetricVertex_iff]
    intro B hAB
    rw [NormedSpace.spatialOrthoDigraph_adj] at hAB ⊢
    obtain ⟨u, hu_norm, _, hker⟩ := (proposition_3_2_quat A B).mp hAB
    rw [proposition_3_2_quat B A]
    refine ⟨u, hu_norm, ?_, ?_⟩
    · have hBu : ∀ x : PiLp 2 fun _ : Fin 1 ↦ ℍ[ℝ],
          ‖WithLp.toLp 2 (B *ᵥ x.ofLp)‖ = ‖B 0 0‖ * ‖x‖ := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
        rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
          Fin.sum_univ_one]
        change ‖(B *ᵥ x.ofLp) 0‖ ^ 2 = _
        simp [Matrix.mulVec, dotProduct, norm_mul, mul_pow]
      have hB_norm : ‖B‖ = ‖B 0 0‖ := by
        refine le_antisymm ?_ ?_
        · rw [Matrix.quatL2OpNorm_le_iff B (norm_nonneg _)]
          intro x hx; rw [hBu x, hx, mul_one]
        · exact Matrix.norm_apply_le_quatL2OpNorm B 0 0
      rw [mem_quatNormAttainingSet_iff, hBu u, hB_norm]
    · rw [quatMatrixRealFunctional_eq_inner] at hker ⊢
      rw [real_inner_comm]; exact hker

/-- Projective (`Γ`) and reduced (`Γ̂₀`) versions of the `n = 1` left-symmetry counterexample
(`main.tex:357`) on `M_1(ℍ)` over `ℝ` (a non-abelian finite-dimensional simple real $C^*$-algebra of
real dimension `4 > 1`): every loopless vertex in `Γ(M_1(ℍ))` and `Γ̂₀(M_1(ℍ))` is
left-symmetric. -/
theorem lemma_3_7_leftSymmetric_counterexample_n_eq_one_projective_and_reduced :
    open scoped Matrix.Norms.QuatL2Operator in
    (∀ p : ℙ ℝ (Matrix (Fin 1) (Fin 1) ℍ[ℝ]),
      (NormedSpace.projectiveOrthoDigraph ℝ
        (Matrix (Fin 1) (Fin 1) ℍ[ℝ])).IsLeftSymmetricVertex p) ∧
    (∀ q : (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin 1) (Fin 1) ℍ[ℝ])).TwinClass,
      ¬ (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin 1) (Fin 1) ℍ[ℝ])).Adj q q →
      (NormedSpace.reducedOrthoDigraph ℝ
        (Matrix (Fin 1) (Fin 1) ℍ[ℝ])).IsLeftSymmetricVertex q) := by
  open scoped Matrix.Norms.QuatL2Operator in
  refine ⟨fun p ↦ ?_, fun q hq ↦ ?_⟩
  · rw [← Projectivization.mk_rep p, isLeftSymmetric_projective_mk_iff p.rep_ne_zero]
    exact lemma_3_7_leftSymmetric_counterexample_n_eq_one.{0}.2.2 p.rep p.rep_ne_zero
  · refine Quotient.inductionOn' q (fun A hAl ↦ ?_) hq
    rw [isLeftSymmetric_reduced_mk_iff]
    exact lemma_3_7_leftSymmetric_counterexample_n_eq_one.{0}.2.2 A
      ((NormedSpace.reducedOrthoDigraph_adj_self_mk_iff A).not.mp hAl)

/-- Non-vacuity witness for `lemma_3_7_leftSymmetric_counterexample_n_eq_one`: `1 ∈ M_1(ℍ)` is a
loopless left-symmetric vertex in `Γ₀(M_1(ℍ))` (and `Γ(M_1(ℍ))`, `Γ̂₀(M_1(ℍ))`), on a simple real
$C^*$-algebra with `dim_ℝ M_1(ℍ) = 4 > 1`. -/
theorem lemma_3_7_counterexample_nonvacuous :
    open scoped Matrix.Norms.QuatL2Operator in
    Module.finrank ℝ (Matrix (Fin 1) (Fin 1) ℍ[ℝ]) = 4 ∧
    ∃ p : ℙ ℝ (Matrix (Fin 1) (Fin 1) ℍ[ℝ]),
      ¬ (NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin 1) (Fin 1) ℍ[ℝ])).Adj p p ∧
      (NormedSpace.projectiveOrthoDigraph ℝ
        (Matrix (Fin 1) (Fin 1) ℍ[ℝ])).IsLeftSymmetricVertex p := by
  open scoped Matrix.Norms.QuatL2Operator in
  refine ⟨?_, ?_⟩
  · rw [Module.finrank_matrix, Fintype.card_fin, QuaternionAlgebra.finrank_eq_four]
  · have h1 : (1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) ≠ 0 := one_ne_zero
    let p : ℙ ℝ (Matrix (Fin 1) (Fin 1) ℍ[ℝ]) := Projectivization.mk ℝ 1 h1
    exact ⟨p, NormedSpace.projectiveOrthoDigraph_adj_self p,
      lemma_3_7_leftSymmetric_counterexample_n_eq_one_projective_and_reduced.1 p⟩

end CounterexampleN1

/-! ### Section 3: Sharp repaired theorem for `n ≥ 2` (`main.tex:357`, `main.tex:394-399`) -/

section SharpNoLeftSymmetric

section RCLikeNoLeftSymmetric

open scoped Matrix.Norms.L2Operator

private theorem not_isLeftSymmetric_rclike_or_real {𝕜 𝔽 : Type*} [RCLike 𝕜] [RCLike 𝔽] {n : ℕ}
    (hn2 : 2 ≤ n) [NormedSpace 𝔽 (Matrix (Fin n) (Fin n) 𝕜)]
    (hsmul_mul : ∀ (c : 𝔽) (X Y : Matrix (Fin n) (Fin n) 𝕜),
      c • (X * Y) = X * (c • Y) ∧ (c • X) * Y = c • (X * Y))
    (horth_of_inner : ∀ (X Y : Matrix (Fin n) (Fin n) 𝕜) (u : EuclideanSpace 𝕜 (Fin n)),
      ‖u‖ = 1 → u ∈ normAttainingSet X →
      ⟪Matrix.toEuclideanLin X u, Matrix.toEuclideanLin Y u⟫_𝕜 = 0 →
      NormedSpace.IsBirkhoffOrthogonal 𝔽 X Y)
    (hre_zero_of_orth : ∀ (X Y : Matrix (Fin n) (Fin n) 𝕜),
      NormedSpace.IsBirkhoffOrthogonal 𝔽 X Y →
      ∃ u : EuclideanSpace 𝕜 (Fin n), ‖u‖ = 1 ∧ u ∈ normAttainingSet X ∧
        RCLike.re ⟪Matrix.toEuclideanLin X u, Matrix.toEuclideanLin Y u⟫_𝕜 = 0)
    (A : Matrix (Fin n) (Fin n) 𝕜) (hA : A ≠ 0) :
    ¬ (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).IsLeftSymmetricVertex A := by
  have : NeZero n := ⟨by omega⟩
  intro hlsym
  obtain ⟨U, V, hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  let s : Fin n → ℝ := fun i ↦ (Matrix.toEuclideanLin A).singularValues i
  have hs_anti : Antitone s := fun i j hij ↦
    LinearMap.singularValues_antitone (Matrix.toEuclideanLin A) hij
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦
    LinearMap.singularValues_nonneg (Matrix.toEuclideanLin A) i
  let e := unitaryBiMulLinearIsometryRCLike (𝕜 := 𝕜) (𝔽 := 𝔽) hsmul_mul
    (star U) V
  let D_mat : Matrix (Fin n) (Fin n) 𝕜 := Matrix.diagonal fun i ↦ (s i : 𝕜)
  have hD_eq : e A = D_mat := by
    change (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * A * (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ = D_mat
    rw [hUV]
    have hUU : U.1ᴴ * U.1 = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
    have hVV : V.1 * V.1ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact V.2.2
    calc U.1ᴴ * (U.1 * D_mat * V.1) * V.1ᴴ
        = (U.1ᴴ * U.1) * D_mat * (V.1 * V.1ᴴ) := by simp only [Matrix.mul_assoc]
      _ = D_mat := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
  have hD_lsym : (NormedSpace.spatialOrthoDigraph 𝔽
      (Matrix (Fin n) (Fin n) 𝕜)).IsLeftSymmetricVertex D_mat := by
    rw [← hD_eq, ← e.toSpatialOrthoDigraphIso_apply]
    exact (e.toSpatialOrthoDigraphIso.isLeftSymmetricVertex_iff A).mpr hlsym
  have hD_norm : ‖D_mat‖ = ‖A‖ := by rw [← hD_eq, e.norm_map]
  let e₁ : Fin n := ⟨1, hn2⟩
  have he01 : (0 : Fin n) ≠ e₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [e₁] at hv
  have hs0_eq : s 0 = ‖D_mat‖ := by
    refine le_antisymm ?_ ?_
    · let v0 : EuclideanSpace 𝕜 (Fin n) := EuclideanSpace.single 0 1
      have h1 : ‖Matrix.toEuclideanLin D_mat v0‖ = s 0 := by
        have hmv : Matrix.toEuclideanLin D_mat v0 = (s 0 : 𝕜) • v0 := by
          ext i
          change (D_mat *ᵥ v0.ofLp) i = (s 0 : 𝕜) * v0.ofLp i
          rcases eq_or_ne i 0 with rfl | hi
          · simp [D_mat, v0, Matrix.mulVec_diagonal]
          · simp [D_mat, v0, Matrix.mulVec_diagonal, hi]
        rw [hmv, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hs_nonneg 0)]; simp [v0]
      have h2 : ‖Matrix.toEuclideanLin D_mat v0‖ ≤ ‖D_mat‖ * ‖v0‖ := by
        simpa [Matrix.l2_opNorm_def] using
          (Matrix.toEuclideanLin D_mat).toContinuousLinearMap.le_opNorm v0
      simpa [h1, v0] using h2
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (hs_nonneg 0) fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hs_nonneg 0) (norm_nonneg x))).1 ?_
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖(D_mat *ᵥ x.ofLp) i‖ ^ 2 ≤ s 0 ^ 2 * ‖x.ofLp i‖ ^ 2
      rw [Matrix.mulVec_diagonal, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hs_nonneg i),
        mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hs_nonneg i) (hs_anti (Fin.zero_le i)) 2) (sq_nonneg _)
  have hs0_pos : 0 < s 0 := hs0_eq.symm ▸ hD_norm.symm ▸ norm_pos_iff.mpr hA
  let v0 : EuclideanSpace 𝕜 (Fin n) := EuclideanSpace.single 0 1
  have hv0_att : v0 ∈ normAttainingSet D_mat := by
    have hmv : Matrix.toEuclideanLin D_mat v0 = (s 0 : 𝕜) • v0 := by
      ext i
      change (D_mat *ᵥ v0.ofLp) i = (s 0 : 𝕜) * v0.ofLp i
      rcases eq_or_ne i 0 with rfl | hi
      · simp [D_mat, v0, Matrix.mulVec_diagonal]
      · simp [D_mat, v0, Matrix.mulVec_diagonal, hi]
    rw [mem_normAttainingSet_iff, ← hs0_eq, hmv, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (hs_nonneg 0)]
  let B₁ : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun r c ↦ if r = e₁ ∧ c = e₁ then 1 else 0
  have hD_orth_B₁ : NormedSpace.IsBirkhoffOrthogonal 𝔽 D_mat B₁ := by
    refine horth_of_inner D_mat B₁ v0 (by simp [v0]) hv0_att ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : (Matrix.toEuclideanLin B₁ v0).ofLp i = 0 := by
      change (B₁ *ᵥ v0.ofLp) i = 0
      by_cases hi : i = e₁
      · subst hi
        have hv01 : v0.ofLp e₁ = 0 := Pi.single_eq_of_ne he01.symm 1
        simp [B₁, Matrix.mulVec, dotProduct, hv01]
      · simp [B₁, Matrix.mulVec, dotProduct, hi]
    rw [h0, inner_zero_right]
  have hB₁_norm : ‖B₁‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      change ‖Matrix.toEuclideanLin B₁ x‖ ≤ ‖x‖
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [PiLp.norm_sq_eq_of_L2]
      have hmv : ∑ i : Fin n, ‖(Matrix.toEuclideanLin B₁ x).ofLp i‖ ^ 2 = ‖x.ofLp e₁‖ ^ 2 := by
        rw [Finset.sum_eq_single e₁]
        · change ‖(B₁ *ᵥ x.ofLp) e₁‖ ^ 2 = _; simp [B₁, Matrix.mulVec, dotProduct]
        · intro i _ hi; change ‖(B₁ *ᵥ x.ofLp) i‖ ^ 2 = 0
          simp [B₁, Matrix.mulVec, dotProduct, hi]
        · intro h; exact absurd (Finset.mem_univ e₁) h
      rw [hmv, PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun i ↦ ‖x.ofLp i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ e₁)
    · let v1 : EuclideanSpace 𝕜 (Fin n) := EuclideanSpace.single e₁ 1
      have hle : ‖Matrix.toEuclideanLin B₁ v1‖ ≤ ‖B₁‖ * ‖v1‖ := by
        simpa [Matrix.l2_opNorm_def] using
          (Matrix.toEuclideanLin B₁).toContinuousLinearMap.le_opNorm v1
      have hmv : Matrix.toEuclideanLin B₁ v1 = v1 := by
        ext i; change (B₁ *ᵥ v1.ofLp) i = _
        by_cases hi : i = e₁ <;> simp [B₁, v1, hi, Matrix.mulVec, dotProduct]
      simpa [hmv, v1] using hle
  have hs1_zero : s e₁ = 0 := by
    obtain ⟨u, hu_norm, hu_att, hu_ker⟩ :=
      hre_zero_of_orth B₁ D_mat
        ((NormedSpace.spatialOrthoDigraph_adj (𝕜 := 𝔽) _ _).mp
          (Digraph.isLeftSymmetricVertex_iff.mp hD_lsym B₁
            ((NormedSpace.spatialOrthoDigraph_adj (𝕜 := 𝔽) _ _).mpr hD_orth_B₁)))
    have hu_e1 : ‖u.ofLp e₁‖ = 1 := by
      have h1 := mem_normAttainingSet_iff.mp hu_att
      rw [hB₁_norm, hu_norm, mul_one] at h1
      have hsq := congrArg (· ^ 2) h1
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single e₁] at hsq
      · change ‖(B₁ *ᵥ u.ofLp) e₁‖ ^ 2 = 1 ^ 2 at hsq
        simp only [B₁, Matrix.mulVec, dotProduct, Matrix.of_apply, true_and, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsq
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
      · intro i _ hi; change ‖(B₁ *ᵥ u.ofLp) i‖ ^ 2 = 0
        simp [B₁, Matrix.mulVec, dotProduct, hi]
      · intro h; exact absurd (Finset.mem_univ e₁) h
    rw [PiLp.inner_apply, map_sum, Finset.sum_eq_single e₁] at hu_ker
    · have h1 : (Matrix.toEuclideanLin B₁ u).ofLp e₁ = u.ofLp e₁ := by
        change (B₁ *ᵥ u.ofLp) e₁ = _; simp [B₁, Matrix.mulVec, dotProduct]
      have h2 : (Matrix.toEuclideanLin D_mat u).ofLp e₁ = (s e₁ : 𝕜) * u.ofLp e₁ := by
        change (D_mat *ᵥ u.ofLp) e₁ = _; simp [D_mat, Matrix.mulVec_diagonal]
      simpa [RCLike.inner_apply, h1, h2, mul_assoc, RCLike.mul_conj, hu_e1] using hu_ker
    · intro i _ hi
      have h0 : (Matrix.toEuclideanLin B₁ u).ofLp i = 0 := by
        change (B₁ *ᵥ u.ofLp) i = 0; simp [B₁, Matrix.mulVec, dotProduct, hi]
      rw [h0, inner_zero_left, map_zero]
    · intro h; exact absurd (Finset.mem_univ e₁) h
  have hs_zero_ge1 : ∀ i : Fin n, i ≠ 0 → s i = 0 := fun i hi ↦
    le_antisymm (hs1_zero ▸ hs_anti (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi))))
      (hs_nonneg i)
  obtain ⟨B₂_r, hB₂_00, hB₂_le, ⟨w_r, hw_unit, hB₂w_unit⟩, hB₂_att_eq⟩ :=
    exists_real_rank1_not_leftSymmetric hn2
  let B₂ : Matrix (Fin n) (Fin n) 𝕜 := B₂_r.map (algebraMap ℝ 𝕜)
  have hD_orth_B₂ : NormedSpace.IsBirkhoffOrthogonal 𝔽 D_mat B₂ := by
    refine horth_of_inner D_mat B₂ v0 (by simp [v0]) hv0_att ?_
    rw [PiLp.inner_apply, Finset.sum_eq_single 0]
    · have hB₂0 : (Matrix.toEuclideanLin B₂ v0).ofLp 0 = 0 := by
        change (B₂ *ᵥ v0.ofLp) 0 = 0
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
        · simp [B₂, v0, hB₂_00]
        · intro j _ hj
          have hv0j : v0.ofLp j = 0 := Pi.single_eq_of_ne hj 1
          rw [hv0j, mul_zero]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [hB₂0, inner_zero_right]
    · intro i _ hi
      have h0 : (Matrix.toEuclideanLin D_mat v0).ofLp i = 0 := by
        change (D_mat *ᵥ v0.ofLp) i = 0; simp [D_mat, v0, Matrix.mulVec_diagonal, hi]
      rw [h0, inner_zero_left]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hB₂_norm : ‖B₂‖ = 1 := by
    refine le_antisymm (map_real_matrix_norm_le_one_rclike hB₂_le) ?_
    let w : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 fun i ↦ (w_r i : 𝕜)
    have hw_norm : ‖w‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [PiLp.norm_sq_eq_of_L2]; simpa [w, RCLike.norm_ofReal, sq_abs] using hw_unit
    have hB₂w_norm : ‖Matrix.toEuclideanLin B₂ w‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [PiLp.norm_sq_eq_of_L2]
      have hmv : ∀ i, (Matrix.toEuclideanLin B₂ w).ofLp i = ((B₂_r *ᵥ w_r) i : 𝕜) := fun i ↦ by
        simp [B₂, w, Matrix.mulVec, dotProduct, RCLike.algebraMap_eq_ofReal]
      simp_rw [hmv, RCLike.norm_ofReal, sq_abs]; simpa using hB₂w_unit
    have hle : ‖Matrix.toEuclideanLin B₂ w‖ ≤ ‖B₂‖ * ‖w‖ := by
      simpa [Matrix.l2_opNorm_def] using
        (Matrix.toEuclideanLin B₂).toContinuousLinearMap.le_opNorm w
    rwa [hB₂w_norm, hw_norm, mul_one] at hle
  obtain ⟨u, hu_norm, hu_att, hu_ker⟩ :=
    hre_zero_of_orth B₂ D_mat
      ((NormedSpace.spatialOrthoDigraph_adj (𝕜 := 𝔽) _ _).mp
        (Digraph.isLeftSymmetricVertex_iff.mp hD_lsym B₂
          ((NormedSpace.spatialOrthoDigraph_adj (𝕜 := 𝔽) _ _).mpr hD_orth_B₂)))
  let ur : Fin n → ℝ := fun i ↦ RCLike.re (u.ofLp i)
  let ui : Fin n → ℝ := fun i ↦ RCLike.im (u.ofLp i)
  have hsum_norm : (∑ i : Fin n, ur i ^ 2) + ∑ i : Fin n, ui i ^ 2 = 1 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin n, ur i ^ 2 + ui i ^ 2 = ‖u.ofLp i‖ ^ 2 := fun i ↦ by
      rw [← RCLike.normSq_eq_def', RCLike.normSq_apply]; ring
    simp_rw [h1]; rw [← PiLp.norm_sq_eq_of_L2, hu_norm, one_pow]
  have hB₂u_sq : (∑ i : Fin n, (B₂_r *ᵥ ur) i ^ 2) + ∑ i : Fin n, (B₂_r *ᵥ ui) i ^ 2 = 1 := by
    have h1 := mem_normAttainingSet_iff.mp hu_att
    rw [hB₂_norm, hu_norm, mul_one] at h1
    have hsq := congrArg (· ^ 2) h1
    rw [PiLp.norm_sq_eq_of_L2, one_pow] at hsq
    rw [← hsq, ← Finset.sum_add_distrib]
    symm; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmv : (Matrix.toEuclideanLin B₂ u).ofLp i =
        (((B₂_r *ᵥ ur) i : ℝ) : 𝕜) + (((B₂_r *ᵥ ui) i : ℝ) : 𝕜) * RCLike.I := by
      change ((B₂_r.map (algebraMap ℝ 𝕜)) *ᵥ u.ofLp) i = _
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, RCLike.algebraMap_eq_ofReal]
      have hz_sum : ∑ j : Fin n, (B₂_r i j : 𝕜) * u.ofLp j =
          ∑ j : Fin n, ((B₂_r i j * ur j : ℝ) : 𝕜) +
            (∑ j : Fin n, ((B₂_r i j * ui j : ℝ) : 𝕜)) * (RCLike.I : 𝕜) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        conv_lhs => rw [← RCLike.re_add_im (u.ofLp j)]
        push_cast; ring
      rw [hz_sum]; push_cast; rfl
    rw [hmv]
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | himI
    · have hBu_im : (B₂_r *ᵥ ui) i = 0 := by
        have : ui = 0 := funext fun j ↦ rclike_im_eq_zero_of_I_zero hI (u.ofLp j)
        simp [this]
      rw [hI, mul_zero, add_zero, hBu_im, RCLike.norm_ofReal, sq_abs]; ring
    · rw [← RCLike.normSq_eq_def', RCLike.normSq_apply]; simp [himI]; ring
  have hur_eq : ∑ i : Fin n, (B₂_r *ᵥ ur) i ^ 2 = ∑ i : Fin n, ur i ^ 2 := by
    linarith [hB₂_le ur, hB₂_le ui]
  have hui_eq : ∑ i : Fin n, (B₂_r *ᵥ ui) i ^ 2 = ∑ i : Fin n, ui i ^ 2 := by
    linarith [hB₂_le ur, hB₂_le ui]
  have hre_val : RCLike.re ⟪Matrix.toEuclideanLin B₂ u, Matrix.toEuclideanLin D_mat u⟫_𝕜 =
      s 0 * ((B₂_r *ᵥ ur) 0 * ur 0 + (B₂_r *ᵥ ui) 0 * ui 0) := by
    rw [PiLp.inner_apply, map_sum, Finset.sum_eq_single 0]
    · have hD0 : (Matrix.toEuclideanLin D_mat u).ofLp 0 = (s 0 : 𝕜) * u.ofLp 0 := by
        change (D_mat *ᵥ u.ofLp) 0 = _; simp [D_mat, Matrix.mulVec_diagonal]
      have hB₂0 : (Matrix.toEuclideanLin B₂ u).ofLp 0 =
          (((B₂_r *ᵥ ur) 0 : ℝ) : 𝕜) + (((B₂_r *ᵥ ui) 0 : ℝ) : 𝕜) * RCLike.I := by
        change ((B₂_r.map (algebraMap ℝ 𝕜)) *ᵥ u.ofLp) 0 = _
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, RCLike.algebraMap_eq_ofReal]
        have hz_sum : ∑ j : Fin n, (B₂_r 0 j : 𝕜) * u.ofLp j =
            ∑ j : Fin n, ((B₂_r 0 j * ur j : ℝ) : 𝕜) +
              (∑ j : Fin n, ((B₂_r 0 j * ui j : ℝ) : 𝕜)) * (RCLike.I : 𝕜) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_lhs => rw [← RCLike.re_add_im (u.ofLp j)]
          push_cast; ring
        rw [hz_sum]; push_cast; rfl
      rw [RCLike.inner_apply, hD0, hB₂0]
      rcases RCLike.I_mul_I_ax (K := 𝕜) with hI | hI
      · have hui0 : ui 0 = 0 := rclike_im_eq_zero_of_I_zero hI (u.ofLp 0)
        have hu_re : u.ofLp 0 = (ur 0 : 𝕜) := by
          have := (RCLike.re_add_im (u.ofLp 0)).symm; rwa [hI, mul_zero, add_zero] at this
        rw [hu_re, hI, mul_zero, add_zero, hui0]; simp; ring
      · conv_lhs => rw [← RCLike.re_add_im (u.ofLp 0)]
        simp only [map_add, map_mul, RCLike.conj_ofReal, RCLike.conj_I]
        have hexp : ((s 0 : 𝕜) * ((ur 0 : 𝕜) + (ui 0 : 𝕜) * RCLike.I)) *
            (((B₂_r *ᵥ ur) 0 : 𝕜) + ((B₂_r *ᵥ ui) 0 : 𝕜) * -RCLike.I) =
            ((s 0 * ((B₂_r *ᵥ ur) 0 * ur 0 + (B₂_r *ᵥ ui) 0 * ui 0) : ℝ) : 𝕜) +
            ((s 0 * (ui 0 * (B₂_r *ᵥ ur) 0 - ur 0 * (B₂_r *ᵥ ui) 0) : ℝ) : 𝕜) *
              RCLike.I := by
          push_cast
          linear_combination -((s 0 : 𝕜) * (ui 0 : 𝕜) * ((B₂_r *ᵥ ui) 0 : 𝕜)) * hI
        rw [hexp, map_add, RCLike.ofReal_re, RCLike.re_ofReal_mul, RCLike.I_re, mul_zero, add_zero]
    · intro i _ hi
      have hDi : (Matrix.toEuclideanLin D_mat u).ofLp i = 0 := by
        change (D_mat *ᵥ u.ofLp) i = 0; simp [D_mat, Matrix.mulVec_diagonal, hs_zero_ge1 i hi]
      rw [hDi, inner_zero_right, map_zero]
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [hu_ker, hB₂_att_eq ur hur_eq, hB₂_att_eq ui hui_eq, ← mul_add, hsum_norm] at hre_val
  linarith [hs0_pos]

/-- **Sharp repaired Lemma 3.7 left-symmetry theorem** (`main.tex:357`): for `n ≥ 2`, there are no
loopless left-symmetric vertices in `Γ₀`, `Γ`, or `Γ̂₀` of `M_n(𝕜)` over `[RCLike 𝕜]`. -/
theorem lemma_3_7_no_loopless_leftSymmetric_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn2 : 2 ≤ n) :
    (∀ A : Matrix (Fin n) (Fin n) 𝕜, A ≠ 0 →
      ¬ (NormedSpace.spatialOrthoDigraph 𝕜
          (Matrix (Fin n) (Fin n) 𝕜)).IsLeftSymmetricVertex A) ∧
    (∀ p : ℙ 𝕜 (Matrix (Fin n) (Fin n) 𝕜),
      ¬ (NormedSpace.projectiveOrthoDigraph 𝕜
          (Matrix (Fin n) (Fin n) 𝕜)).IsLeftSymmetricVertex p) ∧
    (∀ q : (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).TwinClass,
      ¬ (NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).Adj q q →
      ¬ (NormedSpace.reducedOrthoDigraph 𝕜
          (Matrix (Fin n) (Fin n) 𝕜)).IsLeftSymmetricVertex q) := by
  have : NeZero n := ⟨by omega⟩
  have hsp : ∀ A : Matrix (Fin n) (Fin n) 𝕜, A ≠ 0 →
      ¬ (NormedSpace.spatialOrthoDigraph 𝕜
          (Matrix (Fin n) (Fin n) 𝕜)).IsLeftSymmetricVertex A :=
    not_isLeftSymmetric_rclike_or_real hn2
      (fun c X Y ↦ ⟨(Matrix.mul_smul X c Y).symm, Matrix.smul_mul c X Y⟩)
      (fun X Y u hu hatt h0 ↦ (proposition_3_2_rclike X Y).mpr
        ⟨u, hu, hatt, by rw [matrixFunctional_apply]; exact h0⟩)
      (fun X Y hXY ↦ by
        obtain ⟨u, hu, hatt, h0⟩ := (proposition_3_2_rclike X Y).mp hXY
        rw [matrixFunctional_apply] at h0
        exact ⟨u, hu, hatt, by simp [h0]⟩)
  refine ⟨hsp, fun p ↦ ?_, fun q hq ↦ ?_⟩
  · rw [← Projectivization.mk_rep p, isLeftSymmetric_projective_mk_iff p.rep_ne_zero]
    exact hsp p.rep p.rep_ne_zero
  · refine Quotient.inductionOn' q (fun A hAl ↦ ?_) hq
    rw [isLeftSymmetric_reduced_mk_iff]
    exact hsp A ((NormedSpace.reducedOrthoDigraph_adj_self_mk_iff A).not.mp hAl)

/-- **Sharp repaired Lemma 3.7 left-symmetry theorem** (`main.tex:357`) for `M_n(ℂ)` viewed over
`ℝ` (`n ≥ 2`): there are no loopless left-symmetric vertices in `Γ₀`, `Γ`, or `Γ̂₀`. -/
theorem lemma_3_7_no_loopless_leftSymmetric_complex_real {n : ℕ} (hn2 : 2 ≤ n) :
    (∀ A : Matrix (Fin n) (Fin n) ℂ, A ≠ 0 →
      ¬ (NormedSpace.spatialOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℂ)).IsLeftSymmetricVertex A) ∧
    (∀ p : ℙ ℝ (Matrix (Fin n) (Fin n) ℂ),
      ¬ (NormedSpace.projectiveOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℂ)).IsLeftSymmetricVertex p) ∧
    (∀ q : (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).TwinClass,
      ¬ (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).Adj q q →
      ¬ (NormedSpace.reducedOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℂ)).IsLeftSymmetricVertex q) := by
  have : NeZero n := ⟨by omega⟩
  have hsp : ∀ A : Matrix (Fin n) (Fin n) ℂ, A ≠ 0 →
      ¬ (NormedSpace.spatialOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℂ)).IsLeftSymmetricVertex A :=
    not_isLeftSymmetric_rclike_or_real hn2
      (fun r X Y ↦ by
        simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        exact ⟨(Matrix.mul_smul X (r : ℂ) Y).symm, Matrix.smul_mul (r : ℂ) X Y⟩)
      (fun X Y u hu hatt h0 ↦ (proposition_3_2_complex_real X Y).mpr
        ⟨u, hu, hatt, by rw [complexMatrixRealFunctional_apply, h0]; rfl⟩)
      (fun X Y hXY ↦ by
        obtain ⟨u, hu, hatt, h0⟩ := (proposition_3_2_complex_real X Y).mp hXY
        rw [complexMatrixRealFunctional_apply] at h0
        exact ⟨u, hu, hatt, h0⟩)
  refine ⟨hsp, fun p ↦ ?_, fun q hq ↦ ?_⟩
  · rw [← Projectivization.mk_rep p, isLeftSymmetric_projective_mk_iff p.rep_ne_zero]
    exact hsp p.rep p.rep_ne_zero
  · refine Quotient.inductionOn' q (fun A hAl ↦ ?_) hq
    rw [isLeftSymmetric_reduced_mk_iff]
    exact hsp A ((NormedSpace.reducedOrthoDigraph_adj_self_mk_iff A).not.mp hAl)

end RCLikeNoLeftSymmetric

section QuatNoLeftSymmetric

open scoped Matrix.Norms.QuatL2Operator

/-- **Sharp repaired Lemma 3.7 left-symmetry theorem** (`main.tex:357`) for `M_n(ℍ)` over `ℝ`
(`n ≥ 2`): there are no loopless left-symmetric vertices in `Γ₀`, `Γ`, or `Γ̂₀`. -/
theorem lemma_3_7_no_loopless_leftSymmetric_quat {n : ℕ} (hn2 : 2 ≤ n) :
    (∀ A : Matrix (Fin n) (Fin n) ℍ[ℝ], A ≠ 0 →
      ¬ (NormedSpace.spatialOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsLeftSymmetricVertex A) ∧
    (∀ p : ℙ ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]),
      ¬ (NormedSpace.projectiveOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsLeftSymmetricVertex p) ∧
    (∀ q : (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).TwinClass,
      ¬ (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).Adj q q →
      ¬ (NormedSpace.reducedOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsLeftSymmetricVertex q) := by
  have : NeZero n := ⟨by omega⟩
  have hsp : ∀ A : Matrix (Fin n) (Fin n) ℍ[ℝ], A ≠ 0 →
      ¬ (NormedSpace.spatialOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsLeftSymmetricVertex A := by
    intro A hA hlsym
    let e₁ : Fin n := ⟨1, hn2⟩
    have he01 : (0 : Fin n) ≠ e₁ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [e₁] at hv
    obtain ⟨U, V, s, hs_anti, hs_nonneg, hSVD⟩ :=
      Matrix.exists_unitary_mul_diagonal_mul_conjTranspose_unitary_quaternion A
    let e := unitaryBiMulLinearIsometryQuat (star U) (star V)
    let D_mat : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal fun i ↦ (s i : ℍ[ℝ])
    have hD_eq : e A = D_mat := by
      change U.1ᴴ * A * (V.1ᴴ)ᴴ = D_mat
      rw [Matrix.conjTranspose_conjTranspose, hSVD]
      have hUU : U.1ᴴ * U.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
      have hVV : V.1ᴴ * V.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V.2.1
      calc U.1ᴴ * (U.1 * D_mat * V.1ᴴ) * V.1
          = (U.1ᴴ * U.1) * D_mat * (V.1ᴴ * V.1) := by simp only [Matrix.mul_assoc]
        _ = D_mat := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
    have hD_lsym : (NormedSpace.spatialOrthoDigraph ℝ
        (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsLeftSymmetricVertex D_mat := by
      rw [← hD_eq, ← e.toSpatialOrthoDigraphIso_apply]
      exact (e.toSpatialOrthoDigraphIso.isLeftSymmetricVertex_iff A).mpr hlsym
    have hs0_eq : s 0 = ‖A‖ :=
      (Matrix.quatL2OpNorm_eq_svd_zero (U := U) (V := star V) hs_anti hs_nonneg hSVD).symm
    have hD_norm : ‖D_mat‖ = s 0 := by rw [← hD_eq, e.norm_map, hs0_eq]
    have hs0_pos : 0 < s 0 := hs0_eq ▸ norm_pos_iff.mpr hA
    let v0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := WithLp.toLp 2 (Pi.single 0 1)
    have hv0_norm : ‖v0‖ = 1 := by simp [v0]
    have hv0_att : v0 ∈ quatNormAttainingSet D_mat := by
      rw [mem_quatNormAttainingSet_iff, hD_norm, hv0_norm, mul_one]
      refine (sq_eq_sq₀ (norm_nonneg _) (hs_nonneg 0)).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single 0]
      · change ‖(D_mat *ᵥ v0.ofLp) 0‖ ^ 2 = s 0 ^ 2
        simp [D_mat, v0, Matrix.mulVec_diagonal, abs_of_nonneg (hs_nonneg 0)]
      · intro i _ hi; change ‖(D_mat *ᵥ v0.ofLp) i‖ ^ 2 = 0
        have hv0i : v0.ofLp i = 0 := Pi.single_eq_of_ne hi 1
        simp [D_mat, Matrix.mulVec_diagonal, hv0i]
      · intro h; exact absurd (Finset.mem_univ 0) h
    let B₁ : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.of fun r c ↦ if r = e₁ ∧ c = e₁ then 1 else 0
    have hD_orth_B₁ : NormedSpace.IsBirkhoffOrthogonal ℝ D_mat B₁ := by
      rw [proposition_3_2_quat D_mat B₁]
      refine ⟨v0, hv0_norm, hv0_att, ?_⟩
      rw [quatMatrixRealFunctional_apply, dotProduct]
      have h0 : B₁ *ᵥ v0.ofLp = 0 := by
        funext i
        by_cases hi : i = e₁
        · subst hi
          have hv01 : v0.ofLp e₁ = 0 := Pi.single_eq_of_ne he01.symm 1
          simp [B₁, Matrix.mulVec, dotProduct, hv01]
        · simp [B₁, Matrix.mulVec, dotProduct, hi]
      simp [h0]
    have hB₁_norm : ‖B₁‖ = 1 := by
      refine le_antisymm ?_ (by simpa [B₁] using Matrix.norm_apply_le_quatL2OpNorm B₁ e₁ e₁)
      rw [Matrix.quatL2OpNorm_le_iff B₁ zero_le_one]
      intro x hx
      have hx_sq : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
      refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single e₁]
      · change ‖(B₁ *ᵥ x.ofLp) e₁‖ ^ 2 ≤ 1 ^ 2
        have h1 : (B₁ *ᵥ x.ofLp) e₁ = x.ofLp e₁ := by simp [B₁, Matrix.mulVec, dotProduct]
        rw [h1, one_pow, ← hx_sq, PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum (f := fun i ↦ ‖x.ofLp i‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ e₁)
      · intro i _ hi; change ‖(B₁ *ᵥ x.ofLp) i‖ ^ 2 = 0
        simp [B₁, Matrix.mulVec, dotProduct, hi]
      · intro h; exact absurd (Finset.mem_univ e₁) h
    have hs1_zero : s e₁ = 0 := by
      obtain ⟨u, hu_norm, hu_att, hu_ker⟩ :=
        (proposition_3_2_quat B₁ D_mat).mp
          ((NormedSpace.spatialOrthoDigraph_adj (𝕜 := ℝ) _ _).mp
            (Digraph.isLeftSymmetricVertex_iff.mp hD_lsym B₁
              ((NormedSpace.spatialOrthoDigraph_adj (𝕜 := ℝ) _ _).mpr hD_orth_B₁)))
      have hu_e1 : ‖u.ofLp e₁‖ = 1 := by
        have h1 := mem_quatNormAttainingSet_iff.mp hu_att
        rw [hB₁_norm, hu_norm, mul_one] at h1
        have hsq := congrArg (· ^ 2) h1
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single e₁] at hsq
        · change ‖(B₁ *ᵥ u.ofLp) e₁‖ ^ 2 = 1 ^ 2 at hsq
          have : (B₁ *ᵥ u.ofLp) e₁ = u.ofLp e₁ := by simp [B₁, Matrix.mulVec, dotProduct]
          rw [this] at hsq
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
        · intro i _ hi; change ‖(B₁ *ᵥ u.ofLp) i‖ ^ 2 = 0
          simp [B₁, Matrix.mulVec, dotProduct, hi]
        · intro h; exact absurd (Finset.mem_univ e₁) h
      rw [quatMatrixRealFunctional_apply] at hu_ker
      simp only [dotProduct, Pi.star_apply, quat_re_sum] at hu_ker
      rw [Finset.sum_eq_single e₁] at hu_ker
      · have h1 : (B₁ *ᵥ u.ofLp) e₁ = u.ofLp e₁ := by simp [B₁, Matrix.mulVec, dotProduct]
        have h2 : (D_mat *ᵥ u.ofLp) e₁ = (s e₁ : ℍ[ℝ]) * u.ofLp e₁ := by
          simp [D_mat, Matrix.mulVec_diagonal]
        rw [h1, h2, Quaternion.coe_mul_eq_smul, mul_smul_comm, Quaternion.star_mul_self,
          Quaternion.normSq_eq_norm_mul_self, ← sq, hu_e1, one_pow] at hu_ker
        simpa using hu_ker
      · intro i _ hi
        have h0 : (B₁ *ᵥ u.ofLp) i = 0 := by simp [B₁, Matrix.mulVec, dotProduct, hi]
        rw [h0, star_zero, zero_mul, Quaternion.re_zero]
      · intro h; exact absurd (Finset.mem_univ e₁) h
    have hs_zero_ge1 : ∀ i : Fin n, i ≠ 0 → s i = 0 := fun i hi ↦
      le_antisymm (hs1_zero ▸ hs_anti (Nat.succ_le_of_lt (Nat.pos_of_ne_zero
        (Fin.val_ne_of_ne hi)))) (hs_nonneg i)
    obtain ⟨B₂_r, hB₂_00, hB₂_le, ⟨w_r, hw_unit, hB₂w_unit⟩, hB₂_att_eq⟩ :=
      exists_real_rank1_not_leftSymmetric hn2
    let B₂ : Matrix (Fin n) (Fin n) ℍ[ℝ] := B₂_r.map (algebraMap ℝ ℍ[ℝ])
    have hD_orth_B₂ : NormedSpace.IsBirkhoffOrthogonal ℝ D_mat B₂ := by
      rw [proposition_3_2_quat D_mat B₂]
      refine ⟨v0, hv0_norm, hv0_att, ?_⟩
      rw [quatMatrixRealFunctional_apply]
      simp only [dotProduct, Pi.star_apply, quat_re_sum]
      rw [Finset.sum_eq_single 0]
      · have hB₂0 : (B₂ *ᵥ v0.ofLp) 0 = 0 := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
          · simp [B₂, v0, hB₂_00]
          · intro j _ hj
            have hv0j : v0.ofLp j = 0 := Pi.single_eq_of_ne hj 1
            rw [hv0j, mul_zero]
          · intro h; exact absurd (Finset.mem_univ 0) h
        rw [hB₂0, mul_zero, Quaternion.re_zero]
      · intro i _ hi
        have hDi : (D_mat *ᵥ v0.ofLp) i = 0 := by
          have hv0i : v0.ofLp i = 0 := Pi.single_eq_of_ne hi 1
          simp [D_mat, Matrix.mulVec_diagonal, hv0i]
        rw [hDi, star_zero, zero_mul, Quaternion.re_zero]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hB₂_norm : ‖B₂‖ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [Matrix.quatL2OpNorm_le_iff B₂ zero_le_one]
        intro x hx
        refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [PiLp.norm_sq_eq_of_L2, map_real_matrix_quat_mulVec_norm_sq]
        have hx1 : (∑ j : Fin n, (x.ofLp j).re ^ 2) + (∑ j : Fin n, (x.ofLp j).imI ^ 2) +
            (∑ j : Fin n, (x.ofLp j).imJ ^ 2) + (∑ j : Fin n, (x.ofLp j).imK ^ 2) = 1 := by
          have h1 : ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 = 1 := by rw [← PiLp.norm_sq_eq_of_L2, hx, one_pow]
          refine Eq.trans ?_ h1
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          symm
          rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        linarith [hB₂_le fun j ↦ (x.ofLp j).re, hB₂_le fun j ↦ (x.ofLp j).imI,
          hB₂_le fun j ↦ (x.ofLp j).imJ, hB₂_le fun j ↦ (x.ofLp j).imK]
      · let w : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := WithLp.toLp 2 fun i ↦ (w_r i : ℍ[ℝ])
        have hw_norm : ‖w‖ = 1 := by
          refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
          rw [PiLp.norm_sq_eq_of_L2]
          simpa [w, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs] using hw_unit
        have hB₂w_norm : ‖WithLp.toLp 2 (B₂ *ᵥ w.ofLp)‖ = 1 := by
          refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
          rw [PiLp.norm_sq_eq_of_L2, map_real_matrix_quat_mulVec_norm_sq]
          have hre : (fun j : Fin n ↦ (w.ofLp j).re) = w_r := funext fun j ↦ by simp [w]
          have hI : (fun j : Fin n ↦ (w.ofLp j).imI) = 0 := funext fun j ↦ by simp [w]
          have hJ : (fun j : Fin n ↦ (w.ofLp j).imJ) = 0 := funext fun j ↦ by simp [w]
          have hK : (fun j : Fin n ↦ (w.ofLp j).imK) = 0 := funext fun j ↦ by simp [w]
          rw [hre, hI, hJ, hK, Matrix.mulVec_zero]; simp [hB₂w_unit]
        have hle := Matrix.quatL2OpNorm_mulVec B₂ w
        rwa [hB₂w_norm, hw_norm, mul_one] at hle
    obtain ⟨u, hu_norm, hu_att, hu_ker⟩ :=
      (proposition_3_2_quat B₂ D_mat).mp
        ((NormedSpace.spatialOrthoDigraph_adj (𝕜 := ℝ) _ _).mp
          (Digraph.isLeftSymmetricVertex_iff.mp hD_lsym B₂
            ((NormedSpace.spatialOrthoDigraph_adj (𝕜 := ℝ) _ _).mpr hD_orth_B₂)))
    let c0 : Fin n → ℝ := fun i ↦ (u.ofLp i).re
    let c1 : Fin n → ℝ := fun i ↦ (u.ofLp i).imI
    let c2 : Fin n → ℝ := fun i ↦ (u.ofLp i).imJ
    let c3 : Fin n → ℝ := fun i ↦ (u.ofLp i).imK
    have hnorm_sum : (∑ i : Fin n, c0 i ^ 2) + (∑ i : Fin n, c1 i ^ 2) +
        (∑ i : Fin n, c2 i ^ 2) + (∑ i : Fin n, c3 i ^ 2) = 1 := by
      have hu1 : ∑ i : Fin n, ‖u.ofLp i‖ ^ 2 = 1 := by
        rw [← PiLp.norm_sq_eq_of_L2, hu_norm, one_pow]
      refine Eq.trans ?_ hu1
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      symm
      dsimp [c0, c1, c2, c3]
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    have hB₂u_sq : (∑ i : Fin n, (B₂_r *ᵥ c0) i ^ 2) + (∑ i : Fin n, (B₂_r *ᵥ c1) i ^ 2) +
        (∑ i : Fin n, (B₂_r *ᵥ c2) i ^ 2) + (∑ i : Fin n, (B₂_r *ᵥ c3) i ^ 2) = 1 := by
      have h1 := mem_quatNormAttainingSet_iff.mp hu_att
      rw [hB₂_norm, hu_norm, mul_one] at h1
      have hsq := congrArg (· ^ 2) h1
      rw [PiLp.norm_sq_eq_of_L2, map_real_matrix_quat_mulVec_norm_sq] at hsq
      simpa [c0, c1, c2, c3] using hsq
    have hc0_eq : ∑ i : Fin n, (B₂_r *ᵥ c0) i ^ 2 = ∑ i : Fin n, c0 i ^ 2 := by
      linarith [hB₂_le c0, hB₂_le c1, hB₂_le c2, hB₂_le c3]
    have hc1_eq : ∑ i : Fin n, (B₂_r *ᵥ c1) i ^ 2 = ∑ i : Fin n, c1 i ^ 2 := by
      linarith [hB₂_le c0, hB₂_le c1, hB₂_le c2, hB₂_le c3]
    have hc2_eq : ∑ i : Fin n, (B₂_r *ᵥ c2) i ^ 2 = ∑ i : Fin n, c2 i ^ 2 := by
      linarith [hB₂_le c0, hB₂_le c1, hB₂_le c2, hB₂_le c3]
    have hc3_eq : ∑ i : Fin n, (B₂_r *ᵥ c3) i ^ 2 = ∑ i : Fin n, c3 i ^ 2 := by
      linarith [hB₂_le c0, hB₂_le c1, hB₂_le c2, hB₂_le c3]
    have hre_val : quatMatrixRealFunctional u (WithLp.toLp 2 (B₂ *ᵥ u.ofLp)) D_mat =
        s 0 * ((B₂_r *ᵥ c0) 0 * c0 0 + (B₂_r *ᵥ c1) 0 * c1 0 +
          (B₂_r *ᵥ c2) 0 * c2 0 + (B₂_r *ᵥ c3) 0 * c3 0) := by
      rw [quatMatrixRealFunctional_apply]
      simp only [dotProduct, Pi.star_apply, quat_re_sum]
      rw [Finset.sum_eq_single 0]
      · have hB₂0 : (B₂ *ᵥ u.ofLp) 0 =
            ⟨(B₂_r *ᵥ c0) 0, (B₂_r *ᵥ c1) 0, (B₂_r *ᵥ c2) 0, (B₂_r *ᵥ c3) 0⟩ := by
          ext <;> simp [B₂, c0, c1, c2, c3, Matrix.mulVec, dotProduct, quat_re_sum,
            quat_imI_sum, quat_imJ_sum, quat_imK_sum]
        have hD0 : (D_mat *ᵥ u.ofLp) 0 = (s 0 : ℍ[ℝ]) * u.ofLp 0 := by
          simp [D_mat, Matrix.mulVec_diagonal]
        rw [hB₂0, hD0]
        simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
          Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imI_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
          Quaternion.imK_coe]
        dsimp [c0, c1, c2, c3]; ring
      · intro i _ hi
        have : (D_mat *ᵥ u.ofLp) i = 0 := by simp [D_mat, Matrix.mulVec_diagonal, hs_zero_ge1 i hi]
        rw [this, mul_zero, Quaternion.re_zero]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hu_ker, hB₂_att_eq c0 hc0_eq, hB₂_att_eq c1 hc1_eq, hB₂_att_eq c2 hc2_eq,
      hB₂_att_eq c3 hc3_eq] at hre_val
    have h1 : (1 / 4 : ℝ) * (∑ i : Fin n, c0 i ^ 2) + (1 / 4 : ℝ) * (∑ i : Fin n, c1 i ^ 2) +
        (1 / 4 : ℝ) * (∑ i : Fin n, c2 i ^ 2) + (1 / 4 : ℝ) * (∑ i : Fin n, c3 i ^ 2) =
        (1 / 4 : ℝ) := by linear_combination (1 / 4 : ℝ) * hnorm_sum
    rw [h1] at hre_val
    linarith [hs0_pos]
  refine ⟨hsp, fun p ↦ ?_, fun q hq ↦ ?_⟩
  · rw [← Projectivization.mk_rep p, isLeftSymmetric_projective_mk_iff p.rep_ne_zero]
    exact hsp p.rep p.rep_ne_zero
  · refine Quotient.inductionOn' q (fun A hAl ↦ ?_) hq
    rw [isLeftSymmetric_reduced_mk_iff]
    exact hsp A ((NormedSpace.reducedOrthoDigraph_adj_self_mk_iff A).not.mp hAl)

end QuatNoLeftSymmetric

end SharpNoLeftSymmetric

end Papers.arxiv_2407_21582
