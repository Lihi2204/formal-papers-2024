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

public import Papers.arxiv_2407_21582.SimultaneousSVD
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Diagonal Refinements of Lemma 3.8, Concluding Remarks 4(A)–4(B), and Penultimate Extensions

This module formalizes the diagonal analysis of **Lemma 3.8** (`\label{lem7}`, Part 2),
**Concluding Remark 4(A)** (`main.tex:447-449`), **Concluding Remark 4(B)** (`main.tex:450`), and
the graphological penultimate-chain extension cardinality invariant distinguishing `(M_n(ℝ), ℝ)`
from `(M_n(ℂ), ℂ)` in the proof of **Theorem 2.1** (`main.tex:440-441`) of Bojan Kuzma and Sushil
Singla, *Non-linear classification of finite-dimensional simple $C^*$-algebras*
(`arXiv:2407.21582`), proved under standard Lean axioms:

- **Counterexample & sharp standard-frame repair for Lemma 3.8 Part 2** (`main.tex:406-409`):
  - `lemma_3_8_diagonal_counterexample_n_eq_two` and
    `lemma_3_8_diagonal_counterexample_nonvacuous`: `A_0 = [[1/2, 1/2], [1/2, 1/2]]` and `A_1 = 1`
    form a maximal chain of loopless vertices in `Γ₀(M_2(𝕜))` with `A_1` diagonal and `A_0`
    non-diagonal.
  - `lemma_3_8_penultimate_isDiag_of_both_isDiag_rclike`: if `A_{n-1}` is diagonal and
    `M_0(A_{n-2})` is spanned by `n - 1` standard basis vectors, then `A_{n-2}` is diagonal.
- **Concluding Remark 4(A)** (`remark_4A_no_simultaneous_svd`): explicit `4 × 4` maximal loopless
  chain whose nonzero scalar multiples admit no simultaneous SVD.
- **Penultimate extension invariant & Concluding Remark 4(B)**
  (`penultimate_extensions_real_ncard_eq_two`, `remark_4B_complex_infinite`):
  for `n ≥ 2` and any maximal loopless chain `(A_1, ..., A_n)` in `D ∈ {Γ₀, Γ, Γ̂₀}`, the set
  `{X^⊥ | ¬ D.Adj X X ∧ A_{n-1}^⊥ ⊂ X^⊥}` has cardinality `2` in `(M_n(ℝ), ℝ)` and is infinite in
  `(M_n(ℂ), ℂ)` (and `{X | A_{n-1}^⊥ ⊆ X^⊥}` is infinite in `(M_n(ℂ), ℂ)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21582

open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Matrix

/-! ### Section 1: Lemma 3.8 Part 2 — Counterexample and Standard-Frame Repair -/

section Lemma38Diagonal

open scoped Matrix.Norms.L2Operator

/-- **Counterexample to Lemma 3.8's second sentence** (`main.tex:406-409`) at `n = 2`: over
`[RCLike 𝕜]` (`ℝ` or `ℂ`), `A₀ = [[1/2, 1/2], [1/2, 1/2]]` and `A₁ = 1` form a maximal chain of
loopless vertices in `Γ₀(M_2(𝕜))` such that `A₁` is diagonal (`A₁.IsDiag`) while `A₀` is not
diagonal (`¬ A₀.IsDiag`). -/
theorem lemma_3_8_diagonal_counterexample_n_eq_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜,
      (∀ i, A i ≠ 0) ∧
      (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin 2) (Fin 2) 𝕜)).IsMaximalOrthoChain
        (Set.range A) ∧
      (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin 2) (Fin 2) 𝕜)).outNeighborSet (A 0) ⊂
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin 2) (Fin 2) 𝕜)).outNeighborSet (A 1) ∧
      (A 1).IsDiag ∧ ¬ (A 0).IsDiag := by
  let A₀ : Matrix (Fin 2) (Fin 2) 𝕜 := fun _ _ ↦ (1 / 2 : 𝕜)
  let A₁ : Matrix (Fin 2) (Fin 2) 𝕜 := 1
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜 := ![A₀, A₁]
  have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0
    simp [A₀] at this
  have hA₁_ne : A₁ ≠ 0 := one_ne_zero
  have hA_ne : ∀ i : Fin 2, A i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  let w : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : 𝕜)
  have hw_norm_sq : ‖w‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [w]; norm_num
  have hA₀_mulVec : ∀ x : EuclideanSpace 𝕜 (Fin 2),
      Matrix.toEuclideanLin A₀ x = ((x.ofLp 0 + x.ofLp 1) / 2 : 𝕜) • w := fun x ↦ by
    ext i
    change (A₀ *ᵥ x.ofLp) i = ((x.ofLp 0 + x.ofLp 1) / 2) * 1
    simp [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hA₀_le : ∀ x : EuclideanSpace 𝕜 (Fin 2),
      ‖Matrix.toEuclideanLin A₀ x‖ ≤ ‖x‖ := fun x ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [hA₀_mulVec x, norm_smul, mul_pow, hw_norm_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have htri : ‖(x.ofLp 0 + x.ofLp 1) / 2‖ ≤ (‖x.ofLp 0‖ + ‖x.ofLp 1‖) / 2 := by
      rw [norm_div, RCLike.norm_ofNat]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    have hsq1 : ‖(x.ofLp 0 + x.ofLp 1) / 2‖ ^ 2 ≤ ((‖x.ofLp 0‖ + ‖x.ofLp 1‖) / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖x.ofLp 0‖ - ‖x.ofLp 1‖)]
  have hr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let u₀ : EuclideanSpace 𝕜 (Fin 2) := ((Real.sqrt 2)⁻¹ : ℝ) • w
  have hu₀_norm : ‖u₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_smul, mul_pow, hw_norm_sq, Real.norm_of_nonneg (inv_nonneg.mpr hr2_pos.le),
      inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hA₀_u₀ : Matrix.toEuclideanLin A₀ u₀ = u₀ := by
    ext i
    change (A₀ *ᵥ u₀.ofLp) i = u₀.ofLp i
    simp [A₀, u₀, w, Matrix.mulVec, dotProduct,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hA₀_norm : ‖A₀‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]; exact hA₀_le x
    · have hle : ‖Matrix.toEuclideanLin A₀ u₀‖ ≤ ‖A₀‖ * ‖u₀‖ := by
        simpa [Matrix.l2_opNorm_def] using
          (Matrix.toEuclideanLin A₀).toContinuousLinearMap.le_opNorm u₀
      rwa [hA₀_u₀, hu₀_norm, mul_one] at hle
  have hA₀_act_att : ∀ x ∈ normAttainingSet A₀,
      Matrix.toEuclideanLin A₀ x = Matrix.toEuclideanLin A₁ x := by
    intro x hx
    rw [mem_normAttainingSet_iff, hA₀_norm, one_mul] at hx
    have hsq := congrArg (· ^ 2) hx
    rw [hA₀_mulVec x, norm_smul, mul_pow, hw_norm_sq, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two] at hsq
    have hdiff_zero : x.ofLp 0 - x.ofLp 1 = 0 := by
      have hpar : ‖x.ofLp 0 + x.ofLp 1‖ ^ 2 + ‖x.ofLp 0 - x.ofLp 1‖ ^ 2 =
          2 * (‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2) := by
        have hp := parallelogram_law_with_norm (𝕜 := 𝕜) (x.ofLp 0) (x.ofLp 1)
        nlinarith [norm_nonneg (x.ofLp 0 + x.ofLp 1), norm_nonneg (x.ofLp 0 - x.ofLp 1),
          norm_nonneg (x.ofLp 0), norm_nonneg (x.ofLp 1)]
      have hsum_sq : ‖x.ofLp 0 + x.ofLp 1‖ ^ 2 = 2 * (‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2) := by
        rw [norm_div, RCLike.norm_ofNat, div_pow] at hsq; linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hx01 : x.ofLp 0 = x.ofLp 1 := sub_eq_zero.mp hdiff_zero
    ext i
    change (A₀ *ᵥ x.ofLp) i = (1 *ᵥ x.ofLp) i
    rw [Matrix.one_mulVec]
    fin_cases i <;> simp [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx01] <;> ring
  have hM₁_top : normAttainingSubmodule A₁ = ⊤ :=
    (isNonzeroScalarUnitary_rclike_iff_normAttainingSubmodule_eq_top hA₁_ne).mp
      (isNonzeroScalarUnitary_iff.mpr ⟨1, 1, one_ne_zero, (one_smul _ _).symm⟩)
  have hss01 : (NormedSpace.spatialOrthoDigraph 𝕜
      (Matrix (Fin 2) (Fin 2) 𝕜)).outNeighborSet A₀ ⊂
    (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin 2) (Fin 2) 𝕜)).outNeighborSet A₁ := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨(lemma_3_3_rclike_spatial hA₀_ne hA₁_ne).mpr ?_, ?_⟩
    · refine ⟨fun x _ ↦ by rw [← coe_normAttainingSubmodule, hM₁_top]; trivial,
        1, one_ne_zero, fun x hx ↦ by rw [one_smul]; exact hA₀_act_att x hx⟩
    · intro hEq
      have hM_eq := ((corollary_3_4_rclike_spatial hA₀_ne hA₁_ne).mp hEq).1
      let e0 : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
      have he0_in1 : e0 ∈ normAttainingSet A₁ := by
        rw [← coe_normAttainingSubmodule, hM₁_top]; trivial
      have he0_in0 : e0 ∈ normAttainingSet A₀ := hM_eq.symm ▸ he0_in1
      have heq0 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v.ofLp 1) (hA₀_act_att e0 he0_in0)
      change (A₀ *ᵥ e0.ofLp) 1 = (1 *ᵥ e0.ofLp) 1 at heq0
      simp [A₀, e0, Matrix.mulVec, dotProduct] at heq0
  have hchain_set : (NormedSpace.spatialOrthoDigraph 𝕜
      (Matrix (Fin 2) (Fin 2) 𝕜)).IsOrthoChain (Set.range A) := by
    rw [Digraph.isOrthoChain_iff]
    refine ⟨fun X hX ↦ ?_, fun X hX Y hY hXY ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := hX
      rw [NormedSpace.spatialOrthoDigraph_adj_self_iff]; exact hA_ne i
    · obtain ⟨i, rfl⟩ := hX; obtain ⟨j, rfl⟩ := hY
      fin_cases i <;> fin_cases j
      · exact absurd rfl hXY
      · exact Or.inl hss01
      · exact Or.inr hss01
      · exact absurd rfl hXY
  have hmax : (NormedSpace.spatialOrthoDigraph 𝕜
      (Matrix (Fin 2) (Fin 2) 𝕜)).IsMaximalOrthoChain (Set.range A) := by
    obtain ⟨C, hsub, hC_max⟩ := (corollary_3_6_rclike (𝕜 := 𝕜) 2).1 hchain_set
    obtain ⟨hC_fin, hC_card⟩ := (corollary_3_6_rclike (𝕜 := 𝕜) 2).2.1 hC_max
    have hA_inj : Function.Injective A := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; exact hss01.ne (congrArg _ hij)
      · exfalso; exact hss01.ne (congrArg _ hij.symm)
      · rfl
    have hcard_range : (Set.range A).ncard = 2 := by
      rw [Set.ncard_range_of_injective hA_inj, Nat.card_fin]
    have hEq_C : Set.range A = C :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hC_card, hcard_range]) hC_fin
    rwa [hEq_C]
  refine ⟨A, hA_ne, hmax, hss01, Matrix.isDiag_one, fun hdiag ↦ ?_⟩
  have h01 := hdiag (by decide : (0 : Fin 2) ≠ 1)
  simp [A, A₀] at h01

/-- Non-vacuity witness for `lemma_3_8_diagonal_counterexample_n_eq_two` on `M_2(ℝ)`. -/
theorem lemma_3_8_diagonal_counterexample_nonvacuous :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin 2) (Fin 2) ℝ)).IsMaximalOrthoChain
        (Set.range A) ∧
      (A 1).IsDiag ∧ ¬ (A 0).IsDiag := by
  obtain ⟨A, _, hmax, _, h1, h0⟩ := lemma_3_8_diagonal_counterexample_n_eq_two ℝ
  exact ⟨A, hmax, h1, h0⟩

/-- **Sharp standard-frame repair of Lemma 3.8's second sentence** (`main.tex:407-408`,
`main.tex:428`): in `M_n(𝕜)` (`2 ≤ n`), if `(A_0, ..., A_{n-1})` is a maximal loopless chain such
that `A_{n-1}` is diagonal AND `M_0(A_{n-2})` is spanned by `n - 1` standard basis vectors
(equivalently, `A_{n-2}^⊥ = B_{n-2}^⊥` for some nonzero diagonal matrix `B_{n-2}`), then
`A_{n-2}` is also diagonal (`(A ⟨n - 2, _⟩).IsDiag`). -/
theorem lemma_3_8_penultimate_isDiag_of_both_isDiag_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn2 : 2 ≤ n) (A : Fin n → Matrix (Fin n) (Fin n) 𝕜) (hA : ∀ i, A i ≠ 0)
    (hchain : ∀ i j : Fin n, i < j →
      (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i) ⊂
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j))
    (hAn_diag : (A ⟨n - 1, by omega⟩).IsDiag)
    (i_miss : Fin n)
    (hM_std : ∀ k : Fin n, k ≠ i_miss →
      EuclideanSpace.single k (1 : 𝕜) ∈ normAttainingSubmodule (A ⟨n - 2, by omega⟩)) :
    (A ⟨n - 2, by omega⟩).IsDiag := by
  have : NeZero n := ⟨by omega⟩
  let pen : Fin n := ⟨n - 2, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hpen_lt : pen < last := Fin.mk_lt_mk.mpr (by omega)
  obtain ⟨_, α, hα, hprop⟩ :=
    (lemma_3_3_rclike_spatial (hA pen) (hA last)).mp (hchain pen last hpen_lt).subset
  intro r c hrc
  by_cases hc : c ≠ i_miss
  · have hc_set : EuclideanSpace.single c (1 : 𝕜) ∈ normAttainingSet (A pen) := by
      rw [← coe_normAttainingSubmodule]; exact hM_std c hc
    have hcol := congrArg (fun v : EuclideanSpace 𝕜 (Fin n) ↦ v.ofLp r)
      (hprop (EuclideanSpace.single c 1) hc_set)
    change (A pen *ᵥ (Pi.single c 1 : Fin n → 𝕜)) r =
      α * (A last *ᵥ (Pi.single c 1 : Fin n → 𝕜)) r at hcol
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at hcol
    rw [hAn_diag hrc, mul_zero] at hcol
    exact hcol
  · push Not at hc; subst hc
    have hr_ne : r ≠ c := hrc
    have hr_set : EuclideanSpace.single r (1 : 𝕜) ∈ normAttainingSet (A pen) := by
      rw [← coe_normAttainingSubmodule]; exact hM_std r hr_ne
    have hker : Matrix.toEuclideanLin ((A pen)ᴴ * A pen) (EuclideanSpace.single r 1) =
        ((‖A pen‖ ^ 2 : ℝ) : 𝕜) • EuclideanSpace.single r 1 := by
      have hx := hr_set
      rw [lemma_3_1_rclike, SetLike.mem_coe, LinearMap.mem_ker, map_sub, LinearMap.sub_apply,
        sub_eq_zero] at hx
      simpa using hx
    have hadj_ip : ⟪Matrix.toEuclideanLin (A pen) (EuclideanSpace.single r 1),
        Matrix.toEuclideanLin (A pen) (EuclideanSpace.single c 1)⟫_𝕜 =
        ⟪Matrix.toEuclideanLin ((A pen)ᴴ * A pen) (EuclideanSpace.single r 1),
          EuclideanSpace.single c 1⟫_𝕜 := by
      let T := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n)
      have hcomp : T ((A pen)ᴴ * A pen) (EuclideanSpace.single r 1) =
          T (star (A pen)) (T (A pen) (EuclideanSpace.single r 1)) := by
        rw [Matrix.star_eq_conjTranspose, map_mul]; rfl
      change ⟪T (A pen) _, T (A pen) _⟫_𝕜 = ⟪T ((A pen)ᴴ * A pen) _, _⟫_𝕜
      rw [hcomp, map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    have hip0 : ⟪Matrix.toEuclideanLin (A pen) (EuclideanSpace.single r 1),
        Matrix.toEuclideanLin (A pen) (EuclideanSpace.single c 1)⟫_𝕜 = 0 := by
      rw [hadj_ip, hker, inner_smul_left]
      have horth_rc : ⟪EuclideanSpace.single r (1 : 𝕜), EuclideanSpace.single c 1⟫_𝕜 = 0 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [RCLike.inner_apply]
        by_cases hlr : l = r
        · subst hlr
          have hc0 : (EuclideanSpace.single c (1 : 𝕜)).ofLp l = 0 := Pi.single_eq_of_ne hr_ne 1
          rw [hc0, zero_mul]
        · have hr0 : (EuclideanSpace.single r (1 : 𝕜)).ofLp l = 0 := Pi.single_eq_of_ne hlr 1
          rw [hr0, map_zero, mul_zero]
      rw [horth_rc, mul_zero]
    have hcol_r : Matrix.toEuclideanLin (A pen) (EuclideanSpace.single r 1) =
        (α * A last r r) • EuclideanSpace.single r 1 := by
      rw [hprop _ hr_set]
      ext l
      change α * (A last *ᵥ (Pi.single r 1 : Fin n → 𝕜)) l =
        (α * A last r r) * (Pi.single r 1 : Fin n → 𝕜) l
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
      by_cases hlr : l = r
      · subst hlr; simp
      · rw [hAn_diag hlr]; simp [Pi.single_eq_of_ne hlr]
    have hArr_ne : A last r r ≠ 0 := fun h0 ↦ by
      have hlast_top : normAttainingSubmodule (A last) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [(lemma_3_5_rclike A hA hchain).2 rfl last, finrank_euclideanSpace_fin]
          simp only [last]; omega)
      have hr_att : EuclideanSpace.single r (1 : 𝕜) ∈ normAttainingSubmodule (A last) := by
        rw [hlast_top]; trivial
      have hnorm_eq := (mem_normAttainingSubmodule_iff (A := A last)).mp hr_att
      have hzero_vec : Matrix.toEuclideanLin (A last) (EuclideanSpace.single r 1) = 0 := by
        ext l; change (A last *ᵥ (Pi.single r 1 : Fin n → 𝕜)) l = 0
        simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
        by_cases hlr : l = r
        · subst hlr; exact h0
        · exact hAn_diag hlr
      rw [hzero_vec] at hnorm_eq
      simp only [norm_zero, PiLp.norm_single, norm_one, mul_one] at hnorm_eq
      exact hA last (norm_eq_zero.mp hnorm_eq.symm)
    rw [hcol_r, inner_smul_left, PiLp.inner_apply, Finset.sum_eq_single r] at hip0
    · rw [RCLike.inner_apply] at hip0
      change starRingEnd 𝕜 (α * A last r r) *
        ((A pen *ᵥ (Pi.single c 1 : Fin n → 𝕜)) r *
          starRingEnd 𝕜 ((Pi.single r 1 : Fin n → 𝕜) r)) = 0 at hip0
      simp only [Pi.single_eq_same, map_one, mul_one, Matrix.mulVec_single, MulOpposite.op_one,
        one_smul, Matrix.col_apply] at hip0
      have hc_ne : starRingEnd 𝕜 (α * A last r r) ≠ 0 := by
        simpa using mul_ne_zero hα hArr_ne
      exact (mul_eq_zero.mp hip0).resolve_left hc_ne
    · intro l _ hlr
      rw [RCLike.inner_apply]
      have hr0 : (EuclideanSpace.single r (1 : 𝕜)).ofLp l = 0 := Pi.single_eq_of_ne hlr 1
      rw [hr0, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h

end Lemma38Diagonal

/-! ### Section 2: Concluding Remark 4(A) (`main.tex:447-449`) -/

section Remark4A

open scoped Matrix.Norms.L2Operator

/-- **Concluding Remark 4(A)** (`main.tex:447-449`): the explicit `4 × 4` chain `(M₀, M₁, M₂, M₃)`
in `M_4(𝕜)` (`[RCLike 𝕜]`) is a maximal chain of loopless vertices in `Γ₀(M_4(𝕜))`, yet for every
choice of nonzero scalars `c : Fin 4 → 𝕜`, `{c 0 • M₀, c 1 • M₁, c 2 • M₂, c 3 • M₃}` has no
simultaneous singular value decomposition (and hence the corresponding maximal chain in `Γ` has
`¬ HasProjectiveSimultaneousSVD`). -/
theorem remark_4A_no_simultaneous_svd (𝕜 : Type*) [RCLike 𝕜] :
    ∃ M : Fin 4 → Matrix (Fin 4) (Fin 4) 𝕜,
      (∀ i, M i ≠ 0) ∧
      (∀ i j : Fin 4, i < j →
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin 4) (Fin 4) 𝕜)).outNeighborSet (M i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin 4) (Fin 4) 𝕜)).outNeighborSet (M j)) ∧
      (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin 4) (Fin 4) 𝕜)).IsMaximalOrthoChain
        (Set.range M) ∧
      (∀ c : Fin 4 → 𝕜, (∀ i, c i ≠ 0) →
        ¬ HasSimultaneousSVD (Set.range fun i : Fin 4 ↦ c i • M i)) ∧
      (∃ hne : ∀ i, M i ≠ 0,
        ¬ HasProjectiveSimultaneousSVD 𝕜
          (Set.range fun i : Fin 4 ↦ Projectivization.mk 𝕜 (M i) (hne i))) := by
  let M₀ : Matrix (Fin 4) (Fin 4) 𝕜 := Matrix.diagonal fun i : Fin 4 ↦ if i.1 < 1 then 1 else 0
  let M₁ : Matrix (Fin 4) (Fin 4) 𝕜 :=
    Matrix.of fun i j : Fin 4 ↦
      if i.1 < 2 ∧ i = j then (1 : 𝕜)
      else if (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2) then (1 / 2 : 𝕜)
      else 0
  let M₂ : Matrix (Fin 4) (Fin 4) 𝕜 := Matrix.diagonal fun i : Fin 4 ↦ if i.1 < 3 then 1 else 0
  let M₃ : Matrix (Fin 4) (Fin 4) 𝕜 := 1
  let M : Fin 4 → Matrix (Fin 4) (Fin 4) 𝕜 := ![M₀, M₁, M₂, M₃]
  have hprefix_M0 : ∀ (m : ℕ), 1 ≤ m → m ≤ 4 →
      let D : Matrix (Fin 4) (Fin 4) 𝕜 := Matrix.diagonal fun i : Fin 4 ↦ if i.1 < m then 1 else 0
      ‖D‖ = 1 ∧
      normAttainingSet D = {x : EuclideanSpace 𝕜 (Fin 4) | ∀ i : Fin 4, m ≤ i.1 → x.ofLp i = 0} ∧
      ∀ x ∈ normAttainingSet D, Matrix.toEuclideanLin D x = x := by
    intro m hm1 _ D
    have hD_norm : ‖D‖ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
        rw [one_mul]
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        change ‖(D *ᵥ x.ofLp) i‖ ^ 2 ≤ ‖x.ofLp i‖ ^ 2
        rw [Matrix.mulVec_diagonal]; by_cases hi : i.1 < m <;> simp [hi]
      · let e0 : EuclideanSpace 𝕜 (Fin 4) := EuclideanSpace.single 0 1
        have hle : ‖Matrix.toEuclideanLin D e0‖ ≤ ‖D‖ * ‖e0‖ := by
          simpa [Matrix.l2_opNorm_def] using
            (Matrix.toEuclideanLin D).toContinuousLinearMap.le_opNorm e0
        have hmv : Matrix.toEuclideanLin D e0 = e0 := by
          ext i; change (D *ᵥ e0.ofLp) i = e0.ofLp i
          rw [Matrix.mulVec_diagonal]
          by_cases hi : i = 0
          · subst hi; simp [e0, show (0 : ℕ) < m by omega]
          · simp [e0, hi]
        simpa [hmv, e0] using hle
    have hD_set : normAttainingSet D =
        {x : EuclideanSpace 𝕜 (Fin 4) | ∀ i : Fin 4, m ≤ i.1 → x.ofLp i = 0} := by
      ext x
      rw [mem_normAttainingSet_iff, hD_norm, one_mul]
      constructor
      · intro hx i hi
        have hsq := congrArg (· ^ 2) hx
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
        change ∑ l : Fin 4, ‖(D *ᵥ x.ofLp) l‖ ^ 2 = ∑ l : Fin 4, ‖x.ofLp l‖ ^ 2 at hsq
        have hdiff : ∑ l : Fin 4, (‖x.ofLp l‖ ^ 2 - ‖(D *ᵥ x.ofLp) l‖ ^ 2) = 0 := by
          rw [Finset.sum_sub_distrib, hsq, sub_self]
        have hnn : ∀ l ∈ (Finset.univ : Finset (Fin 4)),
            0 ≤ ‖x.ofLp l‖ ^ 2 - ‖(D *ᵥ x.ofLp) l‖ ^ 2 := fun l _ ↦ by
          rw [Matrix.mulVec_diagonal]; by_cases hl : l.1 < m <;> simp [hl]
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff i (Finset.mem_univ i)
        rw [Matrix.mulVec_diagonal] at hi0
        simp only [not_lt.mpr hi, ↓reduceIte, zero_mul, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hi0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
      · intro hzero
        have hDx : Matrix.toEuclideanLin D x = x := by
          ext i; change (D *ᵥ x.ofLp) i = x.ofLp i
          rw [Matrix.mulVec_diagonal]
          by_cases hi : i.1 < m
          · simp [hi]
          · simp [hi, hzero i (not_lt.mp hi)]
        rw [hDx]
    refine ⟨hD_norm, hD_set, fun x hx ↦ ?_⟩
    rw [hD_set] at hx
    ext i; change (D *ᵥ x.ofLp) i = x.ofLp i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i.1 < m
    · simp [hi]
    · simp [hi, hx i (not_lt.mp hi)]
  have hM₁_mulVec : ∀ x : EuclideanSpace 𝕜 (Fin 4),
      ‖Matrix.toEuclideanLin M₁ x‖ ^ 2 =
        ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 +
          (1 / 4 : ℝ) * ‖x.ofLp 3‖ ^ 2 + (1 / 4 : ℝ) * ‖x.ofLp 2‖ ^ 2 := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    have h0 : (Matrix.toEuclideanLin M₁ x).ofLp 0 = x.ofLp 0 := by
      change (M₁ *ᵥ x.ofLp) 0 = _; simp [M₁, Matrix.mulVec, dotProduct]
    have h1 : (Matrix.toEuclideanLin M₁ x).ofLp 1 = x.ofLp 1 := by
      change (M₁ *ᵥ x.ofLp) 1 = _; simp [M₁, Matrix.mulVec, dotProduct]
    have h2 : (Matrix.toEuclideanLin M₁ x).ofLp 2 = (1 / 2 : 𝕜) * x.ofLp 3 := by
      change (M₁ *ᵥ x.ofLp) 2 = _; simp [M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h3 : (Matrix.toEuclideanLin M₁ x).ofLp 3 = (1 / 2 : 𝕜) * x.ofLp 2 := by
      change (M₁ *ᵥ x.ofLp) 3 = _; simp [M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [h0, h1, h2, h3, norm_mul, norm_mul]
    have hhalf : ‖(1 / 2 : 𝕜)‖ = (1 / 2 : ℝ) := by simp
    rw [hhalf]; ring
  have hM₁_norm : ‖M₁‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      change ‖Matrix.toEuclideanLin M₁ x‖ ^ 2 ≤ ‖x‖ ^ 2
      rw [hM₁_mulVec x, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
      nlinarith [sq_nonneg ‖x.ofLp 2‖, sq_nonneg ‖x.ofLp 3‖]
    · let e0 : EuclideanSpace 𝕜 (Fin 4) := EuclideanSpace.single 0 1
      have hle : ‖Matrix.toEuclideanLin M₁ e0‖ ≤ ‖M₁‖ * ‖e0‖ := by
        simpa [Matrix.l2_opNorm_def] using
          (Matrix.toEuclideanLin M₁).toContinuousLinearMap.le_opNorm e0
      have h1 : ‖Matrix.toEuclideanLin M₁ e0‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [hM₁_mulVec e0]; simp [e0]
      simpa [h1, e0] using hle
  have hM₁_set : normAttainingSet M₁ =
      {x : EuclideanSpace 𝕜 (Fin 4) | ∀ i : Fin 4, 2 ≤ i.1 → x.ofLp i = 0} := by
    ext x
    rw [mem_normAttainingSet_iff, hM₁_norm, one_mul]
    constructor
    · intro hx i hi
      have hsq := congrArg (· ^ 2) hx
      rw [hM₁_mulVec x, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four] at hsq
      have hx2 : ‖x.ofLp 2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.ofLp 2‖, sq_nonneg ‖x.ofLp 3‖]
      have hx3 : ‖x.ofLp 3‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.ofLp 2‖, sq_nonneg ‖x.ofLp 3‖]
      fin_cases i
      · simp at hi
      · simp at hi
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx2)
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx3)
    · intro hzero
      have h20 : x.ofLp 2 = 0 := hzero 2 (by decide)
      have h30 : x.ofLp 3 = 0 := hzero 3 (by decide)
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [hM₁_mulVec x, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, h20, h30, norm_zero]
      ring
  have hM₁_act : ∀ x ∈ normAttainingSet M₁, Matrix.toEuclideanLin M₁ x = x := by
    intro x hx
    rw [hM₁_set] at hx
    have h20 : x.ofLp 2 = 0 := hx 2 (by decide)
    have h30 : x.ofLp 3 = 0 := hx 3 (by decide)
    ext i; change (M₁ *ᵥ x.ofLp) i = x.ofLp i
    fin_cases i <;> simp [M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h20, h30]
  have hM₃_eq : M₃ = Matrix.diagonal fun i : Fin 4 ↦ if i.1 < 4 then (1 : 𝕜) else 0 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [M₃]
    · simp [M₃, hij]
  obtain ⟨hM₀_norm, hM₀_set, hM₀_act⟩ := hprefix_M0 1 (by decide) (by decide)
  obtain ⟨hM₂_norm, hM₂_set, hM₂_act⟩ := hprefix_M0 3 (by decide) (by decide)
  obtain ⟨hM₃_norm', hM₃_set', hM₃_act'⟩ := hprefix_M0 4 (by decide) (by decide)
  rw [← hM₃_eq] at hM₃_norm' hM₃_set' hM₃_act'
  have hM_ne : ∀ i : Fin 4, M i ≠ 0 := fun i h0 ↦ by
    fin_cases i
    · change M₀ = 0 at h0; change ‖M₀‖ = 1 at hM₀_norm
      rw [h0, norm_zero] at hM₀_norm; exact zero_ne_one hM₀_norm
    · change M₁ = 0 at h0; rw [h0, norm_zero] at hM₁_norm; exact zero_ne_one hM₁_norm
    · change M₂ = 0 at h0; change ‖M₂‖ = 1 at hM₂_norm
      rw [h0, norm_zero] at hM₂_norm; exact zero_ne_one hM₂_norm
    · change M₃ = 0 at h0; rw [h0, norm_zero] at hM₃_norm'; exact zero_ne_one hM₃_norm'
  have hM_info : ∀ i : Fin 4,
      normAttainingSet (M i) =
        {x : EuclideanSpace 𝕜 (Fin 4) | ∀ l : Fin 4, i.1 + 1 ≤ l.1 → x.ofLp l = 0} ∧
      ∀ x ∈ normAttainingSet (M i), Matrix.toEuclideanLin (M i) x = x := fun i ↦ by
    fin_cases i
    · exact ⟨hM₀_set, hM₀_act⟩
    · exact ⟨hM₁_set, hM₁_act⟩
    · exact ⟨hM₂_set, hM₂_act⟩
    · exact ⟨hM₃_set', hM₃_act'⟩
  have hchain : ∀ i j : Fin 4, i < j →
      (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin 4) (Fin 4) 𝕜)).outNeighborSet (M i) ⊂
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin 4) (Fin 4) 𝕜)).outNeighborSet (M j) := by
    intro i j hij
    refine Set.ssubset_iff_subset_ne.mpr
      ⟨(lemma_3_3_rclike_spatial (hM_ne i) (hM_ne j)).mpr ?_, fun hEq ↦ ?_⟩
    · refine ⟨fun x hx ↦ ?_, 1, one_ne_zero, fun x hx ↦ ?_⟩
      · rw [(hM_info i).1] at hx; rw [(hM_info j).1]
        intro l hl; exact hx l (by omega)
      · have hx_j : x ∈ normAttainingSet (M j) := by
          rw [(hM_info i).1] at hx; rw [(hM_info j).1]; intro l hl; exact hx l (by omega)
        rw [one_smul, (hM_info i).2 x hx, (hM_info j).2 x hx_j]
    · have hM_eq := ((corollary_3_4_rclike_spatial (hM_ne i) (hM_ne j)).mp hEq).1
      let ej : EuclideanSpace 𝕜 (Fin 4) := EuclideanSpace.single j 1
      have hej_in_j : ej ∈ normAttainingSet (M j) := by
        rw [(hM_info j).1]; intro l hl
        have hlj : l ≠ j := Fin.ne_of_gt (Fin.mk_lt_mk.mpr hl)
        exact Pi.single_eq_of_ne hlj 1
      have hej_in_i : ej ∈ normAttainingSet (M i) := hM_eq.symm ▸ hej_in_j
      rw [(hM_info i).1] at hej_in_i
      have := hej_in_i j (Nat.succ_le_of_lt hij)
      simp [ej] at this
  have h_ortho : (NormedSpace.spatialOrthoDigraph 𝕜
      (Matrix (Fin 4) (Fin 4) 𝕜)).IsOrthoChain (Set.range M) := by
    rw [Digraph.isOrthoChain_iff]
    refine ⟨fun X hX ↦ ?_, fun X hX Y hY hXY ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := hX
      rw [NormedSpace.spatialOrthoDigraph_adj_self_iff]; exact hM_ne i
    · obtain ⟨i, rfl⟩ := hX; obtain ⟨j, rfl⟩ := hY
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Or.inl (hchain i j hlt)
      · exact absurd rfl hXY
      · exact Or.inr (hchain j i hgt)
  have hmax : (NormedSpace.spatialOrthoDigraph 𝕜
      (Matrix (Fin 4) (Fin 4) 𝕜)).IsMaximalOrthoChain (Set.range M) := by
    obtain ⟨C, hsub, hC_max⟩ := (corollary_3_6_rclike (𝕜 := 𝕜) 4).1 h_ortho
    obtain ⟨hC_fin, hC_card⟩ := (corollary_3_6_rclike (𝕜 := 𝕜) 4).2.1 hC_max
    have hM_inj : Function.Injective M := fun i j hij ↦ by
      rcases lt_trichotomy i j with hlt | hEq | hgt
      · exact absurd (congrArg _ hij) (hchain i j hlt).ne
      · exact hEq
      · exact absurd (congrArg _ hij.symm) (hchain j i hgt).ne
    have hEq_C : Set.range M = C :=
      Set.eq_of_subset_of_ncard_le hsub
        (by rw [hC_card, Set.ncard_range_of_injective hM_inj, Nat.card_fin]) hC_fin
    rwa [hEq_C]
  have hno_svd : ∀ c : Fin 4 → 𝕜, (∀ i, c i ≠ 0) →
      ¬ HasSimultaneousSVD (Set.range fun i : Fin 4 ↦ c i • M i) := by
    intro c hc hSVD_all
    obtain ⟨U, V, hSVD⟩ := hasSimultaneousSVD_iff.mp hSVD_all
    obtain ⟨d₁, _, hd₁⟩ := hSVD (c 1 • M 1) ⟨1, rfl⟩
    obtain ⟨d₂, _, hd₂⟩ := hSVD (c 2 • M 2) ⟨2, rfl⟩
    let X : Matrix (Fin 4) (Fin 4) 𝕜 := c 1 • M₁
    let Y : Matrix (Fin 4) (Fin 4) 𝕜 := c 2 • M₂
    have hX_svd : U.1 * X * V.1ᴴ = Matrix.diagonal fun i ↦ (d₁ i : 𝕜) := by
      simpa [X, M, RCLike.algebraMap_eq_ofReal] using hd₁
    have hY_svd : U.1 * Y * V.1ᴴ = Matrix.diagonal fun i ↦ (d₂ i : 𝕜) := by
      simpa [Y, M, RCLike.algebraMap_eq_ofReal] using hd₂
    have hVV : V.1ᴴ * V.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V.2.1
    have hUU : U.1ᴴ * U.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
    let D₁ : Matrix (Fin 4) (Fin 4) 𝕜 := Matrix.diagonal fun i ↦ (d₁ i : 𝕜)
    let D₂ : Matrix (Fin 4) (Fin 4) 𝕜 := Matrix.diagonal fun i ↦ (d₂ i : 𝕜)
    have hD_herm : (D₁ * D₂ᴴ)ᴴ = D₁ * D₂ᴴ := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D₁, D₂]
      · simp [D₁, D₂, hij, Ne.symm hij]
    have hprod_conj : U.1 * (X * Yᴴ) * U.1ᴴ = D₁ * D₂ᴴ := by
      have hY_conj : V.1 * Yᴴ * U.1ᴴ = D₂ᴴ := by
        have h := congrArg Matrix.conjTranspose hY_svd
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          at h
        simpa only [Matrix.mul_assoc] using h
      calc U.1 * (X * Yᴴ) * U.1ᴴ
          = U.1 * X * (V.1ᴴ * V.1) * Yᴴ * U.1ᴴ := by
            rw [hVV, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = (U.1 * X * V.1ᴴ) * (V.1 * Yᴴ * U.1ᴴ) := by simp only [Matrix.mul_assoc]
        _ = D₁ * D₂ᴴ := by rw [hX_svd, hY_conj]
    have hXY_eq : X * Yᴴ = U.1ᴴ * (D₁ * D₂ᴴ) * U.1 := by
      calc X * Yᴴ = (U.1ᴴ * U.1) * (X * Yᴴ) * (U.1ᴴ * U.1) := by
            rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = U.1ᴴ * (U.1 * (X * Yᴴ) * U.1ᴴ) * U.1 := by simp only [Matrix.mul_assoc]
        _ = U.1ᴴ * (D₁ * D₂ᴴ) * U.1 := by rw [hprod_conj]
    have hXY_herm : (X * Yᴴ)ᴴ = X * Yᴴ := by
      rw [hXY_eq]
      calc (U.1ᴴ * (D₁ * D₂ᴴ) * U.1)ᴴ
          = U.1ᴴ * ((D₁ * D₂ᴴ)ᴴ * U.1) := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = U.1ᴴ * (D₁ * D₂ᴴ) * U.1 := by rw [hD_herm]; simp only [Matrix.mul_assoc]
    have h32 : (X * Yᴴ) 3 2 = c 1 * starRingEnd 𝕜 (c 2) * (1 / 2 : 𝕜) := by
      simp [X, Y, M₁, M₂, Matrix.mul_apply, Fin.sum_univ_four]; ring
    have h23 : (X * Yᴴ) 2 3 = 0 := by
      simp [X, Y, M₁, M₂, Matrix.mul_apply, Fin.sum_univ_four]
    have heq_entry := congrFun (congrFun hXY_herm 3) 2
    rw [Matrix.conjTranspose_apply, h23, star_zero, h32] at heq_entry
    have hne : c 1 * starRingEnd 𝕜 (c 2) * (1 / 2 : 𝕜) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hc 1) (by simpa using hc 2)) (by norm_num)
    exact hne heq_entry.symm
  refine ⟨M, hM_ne, hchain, hmax, hno_svd, hM_ne, ?_⟩
  intro hproj_svd
  obtain ⟨rep, hrep_mk, hSVD⟩ := hasProjectiveSimultaneousSVD_iff.mp hproj_svd
  have hex_c : ∀ i : Fin 4, ∃ ci : 𝕜, ci ≠ 0 ∧
      rep ⟨Projectivization.mk 𝕜 (M i) (hM_ne i), ⟨i, rfl⟩⟩ = ci • M i := by
    intro i
    obtain ⟨hp, hmk⟩ := hrep_mk ⟨Projectivization.mk 𝕜 (M i) (hM_ne i), ⟨i, rfl⟩⟩
    obtain ⟨ci, hci⟩ := (Projectivization.mk_eq_mk_iff' 𝕜
      (rep ⟨Projectivization.mk 𝕜 (M i) (hM_ne i), ⟨i, rfl⟩⟩) (M i) hp (hM_ne i)).mp hmk
    have hci_ne : ci ≠ 0 := fun h0 ↦ hp (by rw [← hci, h0, zero_smul])
    exact ⟨ci, hci_ne, hci.symm⟩
  choose c hc_ne hc_eq using hex_c
  refine hno_svd c hc_ne ?_
  obtain ⟨U, V, hUV⟩ := hasSimultaneousSVD_iff.mp hSVD
  refine hasSimultaneousSVD_iff.mpr ⟨U, V, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [← hc_eq i]
  exact hUV _ ⟨⟨Projectivization.mk 𝕜 (M i) (hM_ne i), ⟨i, rfl⟩⟩, rfl⟩

end Remark4A

/-! ### Section 3: Penultimate-Chain Extensions and Concluding Remark 4(B) -/

section PenultimateExtensions

open scoped Matrix.Norms.L2Operator

private lemma image_ssubset_image {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {s t : Set α} (h : s ⊂ t) : f '' s ⊂ f '' t :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨Set.image_mono h.subset, fun hEq ↦ h.ne ((Set.image_eq_image hf).mp hEq)⟩

/-- Core characterization of loopless out-neighborhoods strictly containing the penultimate
out-neighborhood of any maximal loopless chain in `M_n(𝕜)` (`2 ≤ n`, `[RCLike 𝕜]`): they are in
bijection with the unit sphere `{ω : 𝕜 | ‖ω‖ = 1}`. -/
private theorem exists_bijection_unit_sphere_penultimate_spatial {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn2 : 2 ≤ n) (A : Fin n → Matrix (Fin n) (Fin n) 𝕜) (hA : ∀ i, A i ≠ 0)
    (hchain : ∀ i j : Fin n, i < j →
      (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i) ⊂
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j)) :
    let pen : Fin n := ⟨n - 2, by omega⟩
    let D := NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)
    ∃ Φ : 𝕜 → Matrix (Fin n) (Fin n) 𝕜,
      (∀ ω : 𝕜, ‖ω‖ = 1 → Φ ω ≠ 0 ∧ D.outNeighborSet (A pen) ⊂ D.outNeighborSet (Φ ω)) ∧
      Set.InjOn (fun ω ↦ D.outNeighborSet (Φ ω)) {ω : 𝕜 | ‖ω‖ = 1} ∧
      {S : Set (Matrix (Fin n) (Fin n) 𝕜) |
          ∃ X : Matrix (Fin n) (Fin n) 𝕜, X ≠ 0 ∧
            D.outNeighborSet (A pen) ⊂ D.outNeighborSet X ∧ S = D.outNeighborSet X} =
        (fun ω ↦ D.outNeighborSet (Φ ω)) '' {ω : 𝕜 | ‖ω‖ = 1} := by
  have : NeZero n := ⟨by omega⟩
  intro pen D
  let last : Fin n := ⟨n - 1, by omega⟩
  have hpen_lt : pen < last := Fin.mk_lt_mk.mpr (by omega)
  obtain ⟨_, U, V, _, _, _, _, hpen_info⟩ := lemma_3_8_rclike A hA hchain
  obtain ⟨_, β, μ, hβ_ne, hμ_lt, hApen_diag⟩ := hpen_info hn2
  let e := unitaryBiMulLinearIsometryRCLike (𝕜 := 𝕜) (𝔽 := 𝕜)
    (fun c X Y ↦ ⟨(Matrix.mul_smul X c Y).symm, Matrix.smul_mul c X Y⟩) U V
  let P : Matrix (Fin n) (Fin n) 𝕜 :=
    Matrix.diagonal fun k : Fin n ↦ if k ≤ pen then 1 else μ
  have he_Apen : e (A pen) = β • P := hApen_diag
  let Q : 𝕜 → Matrix (Fin n) (Fin n) 𝕜 := fun ω ↦
    Matrix.diagonal fun k : Fin n ↦ if k ≤ pen then 1 else ω
  let Φ : 𝕜 → Matrix (Fin n) (Fin n) 𝕜 := fun ω ↦ e.symm (Q ω)
  have hP_norm : ‖P‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      change ‖(P *ᵥ x.ofLp) k‖ ^ 2 ≤ ‖x.ofLp k‖ ^ 2
      rw [Matrix.mulVec_diagonal]
      by_cases hk : k ≤ pen
      · simp [hk]
      · simp only [hk, ↓reduceIte, norm_mul, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (by nlinarith [norm_nonneg μ, hμ_lt])
    · let e0 : EuclideanSpace 𝕜 (Fin n) := EuclideanSpace.single 0 1
      have hle : ‖Matrix.toEuclideanLin P e0‖ ≤ ‖P‖ * ‖e0‖ := by
        simpa [Matrix.l2_opNorm_def] using
          (Matrix.toEuclideanLin P).toContinuousLinearMap.le_opNorm e0
      have hmv : Matrix.toEuclideanLin P e0 = e0 := by
        ext k; change (P *ᵥ e0.ofLp) k = e0.ofLp k
        by_cases hk : k = 0 <;> simp [P, e0, hk, Matrix.mulVec_diagonal]
      simpa [hmv, e0] using hle
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hP_norm; exact zero_ne_one hP_norm
  have hP_M0 : normAttainingSet P = {x : EuclideanSpace 𝕜 (Fin n) | x.ofLp last = 0} := by
    ext x
    rw [mem_normAttainingSet_iff, hP_norm, one_mul]
    constructor
    · intro hx
      have hsq := congrArg (· ^ 2) hx
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
      change ∑ k : Fin n, ‖(P *ᵥ x.ofLp) k‖ ^ 2 = ∑ k : Fin n, ‖x.ofLp k‖ ^ 2 at hsq
      have hdiff : ∑ k : Fin n, (‖x.ofLp k‖ ^ 2 - ‖(P *ᵥ x.ofLp) k‖ ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, hsq, sub_self]
      have hnn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ ‖x.ofLp k‖ ^ 2 - ‖(P *ᵥ x.ofLp) k‖ ^ 2 := fun k _ ↦ by
        rw [Matrix.mulVec_diagonal]
        by_cases hk : k ≤ pen
        · simp [hk]
        · simp only [hk, ↓reduceIte, norm_mul, mul_pow]
          exact sub_nonneg.mpr
            (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg μ, hμ_lt]))
      have hlast0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff last (Finset.mem_univ last)
      rw [Matrix.mulVec_diagonal] at hlast0
      simp only [not_le.mpr hpen_lt, ↓reduceIte, norm_mul,
        mul_pow] at hlast0
      have h1μ : 0 < 1 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ, hμ_lt]
      have hprod : (1 - ‖μ‖ ^ 2) * ‖x.ofLp last‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_left h1μ.ne'))
    · intro hx_last
      have hPx : Matrix.toEuclideanLin P x = x := by
        ext k; change (P *ᵥ x.ofLp) k = x.ofLp k
        rw [Matrix.mulVec_diagonal]
        by_cases hk : k ≤ pen
        · simp [hk]
        · have hk_last : k = last := Fin.ext (by
            have := k.2; simp only [pen, last, Fin.le_def] at hk ⊢; omega)
          subst hk_last; simp [hk, Set.mem_ofPred.mp hx_last]
      rw [hPx]
  have hP_act : ∀ x ∈ normAttainingSet P, Matrix.toEuclideanLin P x = x := by
    intro x hx
    rw [hP_M0] at hx
    ext k; change (P *ᵥ x.ofLp) k = x.ofLp k
    rw [Matrix.mulVec_diagonal]
    by_cases hk : k ≤ pen
    · simp [hk]
    · have hk_last : k = last := Fin.ext (by
        have := k.2; simp only [pen, last, Fin.le_def] at hk ⊢; omega)
      subst hk_last; simp [hk, Set.mem_ofPred.mp hx]
  have hQ_unit : ∀ ω : 𝕜, ‖ω‖ = 1 → Q ω ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) := fun ω hω ↦ by
    have hleft : star (Q ω) * Q ω = 1 := by
      rw [Matrix.star_eq_conjTranspose]
      ext r c
      by_cases hrc : r = c
      · subst hrc
        simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
          Matrix.one_apply, ↓reduceIte]
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte]
          split_ifs with hr
          · simp
          · rw [RCLike.star_def, RCLike.conj_mul, hω]; simp
        · intro l _ hlr; simp [hlr]
        · intro h; exact absurd (Finset.mem_univ r) h
      · simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
          Matrix.one_apply, hrc, ↓reduceIte]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hlr : l = r
        · subst hlr; simp [hrc]
        · simp [hlr]
    exact Unitary.mem_iff.mpr ⟨hleft, mul_eq_one_comm.mp hleft⟩
  have hQ_ext : ∀ ω : 𝕜, ‖ω‖ = 1 → Q ω ≠ 0 ∧ D.outNeighborSet P ⊂ D.outNeighborSet (Q ω) := by
    intro ω hω
    have hQu := hQ_unit ω hω
    have hQ_norm : ‖Q ω‖ = 1 := CStarRing.norm_coe_unitary ⟨Q ω, hQu⟩
    have hQ_ne : Q ω ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hQ_norm; exact zero_ne_one hQ_norm
    have hQ_top : normAttainingSubmodule (Q ω) = ⊤ :=
      (isNonzeroScalarUnitary_rclike_iff_normAttainingSubmodule_eq_top hQ_ne).mp
        (isNonzeroScalarUnitary_iff.mpr ⟨1, ⟨Q ω, hQu⟩, one_ne_zero, (one_smul _ _).symm⟩)
    refine ⟨hQ_ne, Set.ssubset_iff_subset_ne.mpr
      ⟨(lemma_3_3_rclike_spatial hP_ne hQ_ne).mpr ?_, fun hEq ↦ ?_⟩⟩
    · refine ⟨fun x _ ↦ by rw [← coe_normAttainingSubmodule, hQ_top]; trivial,
        1, one_ne_zero, fun x hx ↦ ?_⟩
      rw [one_smul, hP_act x hx]
      rw [hP_M0] at hx
      ext k; change x.ofLp k = (Q ω *ᵥ x.ofLp) k
      rw [Matrix.mulVec_diagonal]
      by_cases hk : k ≤ pen
      · simp [hk]
      · have hk_last : k = last := Fin.ext (by
          have := k.2; simp only [pen, last, Fin.le_def] at hk ⊢; omega)
        subst hk_last; simp [hk, Set.mem_ofPred.mp hx]
    · have hM_eq := ((corollary_3_4_rclike_spatial hP_ne hQ_ne).mp hEq).1
      have hlast_in_Q : EuclideanSpace.single last (1 : 𝕜) ∈ normAttainingSet (Q ω) := by
        rw [← coe_normAttainingSubmodule, hQ_top]; trivial
      have hlast_in_P : EuclideanSpace.single last (1 : 𝕜) ∈ normAttainingSet P :=
        hM_eq.symm ▸ hlast_in_Q
      rw [hP_M0] at hlast_in_P
      simp at hlast_in_P
  have hQ_inj : Set.InjOn (fun ω ↦ D.outNeighborSet (Q ω)) {ω : 𝕜 | ‖ω‖ = 1} := by
    intro ω₁ hω₁ ω₂ hω₂ hEq
    obtain ⟨hQ₁_ne, _⟩ := hQ_ext ω₁ hω₁
    obtain ⟨hQ₂_ne, _⟩ := hQ_ext ω₂ hω₂
    obtain ⟨_, α, _, hprop⟩ := (corollary_3_4_rclike_spatial hQ₁_ne hQ₂_ne).mp hEq
    have hQ₁_top : normAttainingSubmodule (Q ω₁) = ⊤ :=
      (isNonzeroScalarUnitary_rclike_iff_normAttainingSubmodule_eq_top hQ₁_ne).mp
        (isNonzeroScalarUnitary_iff.mpr
          ⟨1, ⟨Q ω₁, hQ_unit ω₁ hω₁⟩, one_ne_zero, (one_smul _ _).symm⟩)
    have hall_top : ∀ x : EuclideanSpace 𝕜 (Fin n), x ∈ normAttainingSet (Q ω₁) := fun x ↦ by
      rw [← coe_normAttainingSubmodule, hQ₁_top]; trivial
    have h0_le : (0 : Fin n) ≤ pen := Fin.zero_le pen
    have he0 := congrArg (fun v : EuclideanSpace 𝕜 (Fin n) ↦ v.ofLp 0)
      (hprop (EuclideanSpace.single 0 1) (hall_top _))
    change (Q ω₁ *ᵥ (Pi.single 0 1 : Fin n → 𝕜)) 0 =
      α * (Q ω₂ *ᵥ (Pi.single 0 1 : Fin n → 𝕜)) 0 at he0
    simp only [Q, Matrix.mulVec_diagonal, Pi.single_eq_same, ↓reduceIte, h0_le,
      mul_one] at he0
    have hα1 : α = 1 := he0.symm
    have helast := congrArg (fun v : EuclideanSpace 𝕜 (Fin n) ↦ v.ofLp last)
      (hprop (EuclideanSpace.single last 1) (hall_top _))
    change (Q ω₁ *ᵥ (Pi.single last 1 : Fin n → 𝕜)) last =
      α * (Q ω₂ *ᵥ (Pi.single last 1 : Fin n → 𝕜)) last at helast
    simpa [Q, Matrix.mulVec_diagonal, not_le.mpr hpen_lt, hα1] using helast
  have hQ_surj : ∀ Y : Matrix (Fin n) (Fin n) 𝕜, Y ≠ 0 →
      D.outNeighborSet P ⊂ D.outNeighborSet Y →
      ∃ ω : 𝕜, ‖ω‖ = 1 ∧ D.outNeighborSet Y = D.outNeighborSet (Q ω) := by
    intro Y hY hss
    have hP_dim : Module.finrank 𝕜 (normAttainingSubmodule P) = n - 1 := by
      let f_last : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] 𝕜 :=
        { toFun := fun x ↦ x.ofLp last
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hker_eq : normAttainingSubmodule P = LinearMap.ker f_last := by
        ext x
        rw [← SetLike.mem_coe, coe_normAttainingSubmodule, hP_M0, LinearMap.mem_ker]
        rfl
      have hsurj_f : Function.Surjective f_last := fun c ↦
        ⟨c • EuclideanSpace.single last 1, by
          change c * (Pi.single last 1 : Fin n → 𝕜) last = c; simp⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker f_last
      rw [LinearMap.range_eq_top.mpr hsurj_f, finrank_top, Module.finrank_self,
        finrank_euclideanSpace_fin, ← hker_eq] at hrn
      omega
    have hlt_M := ssubset_normAttainingSubmodule_of_rclike hP_ne hY hss
    have hY_dim_gt : n - 1 < Module.finrank 𝕜 (normAttainingSubmodule Y) :=
      hP_dim ▸ Submodule.finrank_lt_finrank_of_lt hlt_M
    have hY_dim_le : Module.finrank 𝕜 (normAttainingSubmodule Y) ≤ n :=
      (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n))
    have hY_top : normAttainingSubmodule Y = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_euclideanSpace_fin]; omega)
    obtain ⟨_, α, hα, hprop⟩ := (lemma_3_3_rclike_spatial hP_ne hY).mp hss.subset
    let U_Y : Matrix (Fin n) (Fin n) 𝕜 := α • Y
    have hUY_col_le : ∀ k : Fin n, k ≤ pen →
        Matrix.toEuclideanLin U_Y (EuclideanSpace.single k 1) = EuclideanSpace.single k 1 :=
      fun k hk ↦ by
        have hk_ne : k ≠ last := ne_of_lt (lt_of_le_of_lt hk hpen_lt)
        have hk_in_P : EuclideanSpace.single k (1 : 𝕜) ∈ normAttainingSet P := by
          rw [hP_M0]; exact Pi.single_eq_of_ne hk_ne.symm 1
        have h1 := hprop (EuclideanSpace.single k 1) hk_in_P
        rw [hP_act _ hk_in_P] at h1
        simpa [U_Y, map_smul] using h1.symm
    have hUY_norm : ‖U_Y‖ = 1 := by
      have h0_in_Y : EuclideanSpace.single 0 (1 : 𝕜) ∈ normAttainingSubmodule Y := by
        rw [hY_top]; trivial
      have h1 : ‖Matrix.toEuclideanLin Y (EuclideanSpace.single 0 1)‖ = ‖Y‖ := by
        have := (mem_normAttainingSubmodule_iff (A := Y)).mp h0_in_Y
        simpa using this
      have h2 := congrArg norm (hUY_col_le 0 (Fin.zero_le pen))
      dsimp [U_Y] at h2 ⊢
      rw [map_smul, LinearMap.smul_apply, norm_smul, h1] at h2
      have h3 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace 𝕜 (Fin n))‖ = 1 := by simp
      rw [h3] at h2
      rwa [norm_smul]
    have hUY_ne : U_Y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hUY_norm; exact zero_ne_one hUY_norm
    have hUY_top : normAttainingSubmodule U_Y = ⊤ := by
      ext x
      simp only [Submodule.mem_top, mem_normAttainingSubmodule_iff, U_Y, map_smul,
        LinearMap.smul_apply, norm_smul]
      have hxY : ‖Matrix.toEuclideanLin Y x‖ = ‖Y‖ * ‖x‖ :=
        (mem_normAttainingSubmodule_iff (A := Y)).mp (by rw [hY_top]; trivial)
      rw [hxY, mul_assoc]; simp
    obtain ⟨c_u, W_Y, _, hUY_eq_cW⟩ := isNonzeroScalarUnitary_iff.mp
      ((isNonzeroScalarUnitary_rclike_iff_normAttainingSubmodule_eq_top hUY_ne).mpr hUY_top)
    have hc_u_norm : ‖c_u‖ = 1 := by
      have := congrArg norm hUY_eq_cW
      rw [hUY_norm, norm_smul, CStarRing.norm_coe_unitary W_Y, mul_one] at this
      exact this.symm
    have hUY_unit : U_Y ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) := by
      rw [hUY_eq_cW]
      have hleft : star (c_u • W_Y.1) * (c_u • W_Y.1) = 1 := by
        rw [StarModule.star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          RCLike.star_def, RCLike.conj_mul, hc_u_norm, RCLike.ofReal_one, one_pow, one_smul,
          W_Y.2.1]
      exact Unitary.mem_iff.mpr ⟨hleft, mul_eq_one_comm.mp hleft⟩
    let v_last : EuclideanSpace 𝕜 (Fin n) :=
      Matrix.toEuclideanLin U_Y (EuclideanSpace.single last 1)
    have hv_last_orth : ∀ k : Fin n, k ≤ pen → v_last.ofLp k = 0 := fun k hk ↦ by
      have hk_ne : k ≠ last := ne_of_lt (lt_of_le_of_lt hk hpen_lt)
      let T := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n)
      have hUU_Y : U_Yᴴ * U_Y = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hUY_unit.1
      have hcomp : T U_Yᴴ (T U_Y (EuclideanSpace.single last (1 : 𝕜))) =
          EuclideanSpace.single last (1 : 𝕜) := by
        have hmul_T : T (U_Yᴴ * U_Y) = T U_Yᴴ * T U_Y := map_mul T U_Yᴴ U_Y
        change (T U_Yᴴ * T U_Y) (EuclideanSpace.single last (1 : 𝕜)) = _
        rw [← hmul_T, hUU_Y, map_one]; rfl
      have hip : ⟪T U_Y (EuclideanSpace.single k (1 : 𝕜)), v_last⟫_𝕜 =
          ⟪EuclideanSpace.single k (1 : 𝕜), EuclideanSpace.single last (1 : 𝕜)⟫_𝕜 := by
        dsimp [v_last]
        change ⟪T U_Y _, T U_Y _⟫_𝕜 = _
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, Matrix.star_eq_conjTranspose, hcomp]
      have horth_kl : ⟪EuclideanSpace.single k (1 : 𝕜), EuclideanSpace.single last 1⟫_𝕜 = 0 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [RCLike.inner_apply]
        by_cases hlk : l = k
        · subst hlk
          have h0 : (EuclideanSpace.single last (1 : 𝕜)).ofLp l = 0 := Pi.single_eq_of_ne hk_ne 1
          rw [h0, zero_mul]
        · have h0 : (EuclideanSpace.single k (1 : 𝕜)).ofLp l = 0 := Pi.single_eq_of_ne hlk 1
          rw [h0, map_zero, mul_zero]
      change ⟪Matrix.toEuclideanLin U_Y (EuclideanSpace.single k 1), v_last⟫_𝕜 = _ at hip
      rw [hUY_col_le k hk, horth_kl, PiLp.inner_apply, Finset.sum_eq_single k] at hip
      · rw [RCLike.inner_apply] at hip
        change v_last.ofLp k * starRingEnd 𝕜 ((Pi.single k 1 : Fin n → 𝕜) k) = 0 at hip
        simpa using hip
      · intro l _ hlk
        rw [RCLike.inner_apply]
        have h0 : (EuclideanSpace.single k (1 : 𝕜)).ofLp l = 0 := Pi.single_eq_of_ne hlk 1
        rw [h0, map_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    let ω : 𝕜 := v_last.ofLp last
    have hv_last_norm : ‖v_last‖ = 1 := by
      simpa [v_last] using
        unitary_mul_toEuclideanLin_norm' ⟨U_Y, hUY_unit⟩ (EuclideanSpace.single last 1)
    have hω_norm : ‖ω‖ = 1 := by
      have hsq := congrArg (· ^ 2) hv_last_norm
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single last] at hsq
      · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
      · intro k _ hk_ne
        have hk_le : k ≤ pen := Fin.le_iff_val_le_val.mpr (by
          have := k.2
          have hne_val : k.1 ≠ last.1 := Fin.val_ne_of_ne hk_ne
          simp only [pen, last] at hne_val ⊢; omega)
        simp [hv_last_orth k hk_le]
      · intro h; exact absurd (Finset.mem_univ last) h
    have hUY_eq_Q : U_Y = Q ω := by
      apply Matrix.toEuclideanLin.injective
      refine LinearMap.ext fun x ↦ ?_
      have hx_sum : x = ∑ k : Fin n, x.ofLp k • EuclideanSpace.single k 1 := by
        ext k
        let ev : EuclideanSpace 𝕜 (Fin n) →+ 𝕜 := ⟨⟨fun z ↦ z.ofLp k, rfl⟩, fun _ _ ↦ rfl⟩
        change ev x = ev (∑ l : Fin n, x.ofLp l • EuclideanSpace.single l 1)
        rw [map_sum]
        change x.ofLp k = ∑ l : Fin n, x.ofLp l * (Pi.single l 1 : Fin n → 𝕜) k
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [Pi.single_eq_of_ne (Ne.symm hlk)]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hx_sum, map_sum (Matrix.toEuclideanLin U_Y), map_sum (Matrix.toEuclideanLin (Q ω))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(Matrix.toEuclideanLin U_Y).map_smul, (Matrix.toEuclideanLin (Q ω)).map_smul]
      congr 1
      by_cases hk : k ≤ pen
      · rw [hUY_col_le k hk]
        ext l; change (Pi.single k 1 : Fin n → 𝕜) l = (Q ω *ᵥ (Pi.single k 1 : Fin n → 𝕜)) l
        simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
        by_cases hlk : l = k
        · subst hlk; simp [Q, hk]
        · simp [Q, hlk]
      · have hk_last : k = last := Fin.ext (by
          have := k.2; simp only [pen, last, Fin.le_def] at hk ⊢; omega)
        subst hk_last
        ext l; change v_last.ofLp l = (Q ω *ᵥ (Pi.single last 1 : Fin n → 𝕜)) l
        simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
        by_cases hll : l = last
        · subst hll; simp [Q, not_le.mpr hpen_lt, ω]
        · have hl_le : l ≤ pen := Fin.le_iff_val_le_val.mpr (by
            have := l.2
            have hne_val : l.1 ≠ last.1 := Fin.val_ne_of_ne hll
            simp only [pen, last] at hne_val ⊢; omega)
          rw [hv_last_orth l hl_le]; simp [Q, hll]
    refine ⟨ω, hω_norm, ?_⟩
    rw [← hUY_eq_Q]
    ext Z; simp [U_Y, D, Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
      NormedSpace.isBirkhoffOrthogonal_smul_left_iff hα]
  have he_out : ∀ X : Matrix (Fin n) (Fin n) 𝕜,
      D.outNeighborSet (e.symm X) = e.symm '' D.outNeighborSet X := fun X ↦ by
    ext Z
    simp only [D, Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
      Set.mem_image]
    constructor
    · intro hXZ
      refine ⟨e Z, ?_, e.symm_apply_apply Z⟩
      simpa [e.apply_symm_apply] using e.isBirkhoffOrthogonal_iff.mpr hXZ
    · rintro ⟨W, hXW, rfl⟩
      exact e.symm.isBirkhoffOrthogonal_iff.mpr hXW
  have hApen_eq_esymm : D.outNeighborSet (A pen) = D.outNeighborSet (e.symm P) := by
    have hβP : D.outNeighborSet (β • P) = D.outNeighborSet P := by
      ext Z; simp [D, Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
        NormedSpace.isBirkhoffOrthogonal_smul_left_iff hβ_ne]
    rw [← e.symm_apply_apply (A pen), he_Apen, he_out (β • P), hβP, ← he_out P]
  have hss_esymm_iff : ∀ X Y : Matrix (Fin n) (Fin n) 𝕜,
      D.outNeighborSet (e.symm X) ⊂ D.outNeighborSet (e.symm Y) ↔
        D.outNeighborSet X ⊂ D.outNeighborSet Y := fun X Y ↦ by
    rw [he_out X, he_out Y]
    exact ⟨fun h ↦ Set.ssubset_iff_subset_ne.mpr
        ⟨(Set.image_subset_image_iff e.symm.injective).mp h.subset,
          fun hEq ↦ h.ne (congrArg _ hEq)⟩,
      fun h ↦ image_ssubset_image e.symm.injective h⟩
  refine ⟨Φ, fun ω hω ↦ ?_, ?_, ?_⟩
  · obtain ⟨hQ_ne, hQ_ss⟩ := hQ_ext ω hω
    refine ⟨(LinearEquiv.map_ne_zero_iff e.symm.toLinearEquiv).mpr hQ_ne, ?_⟩
    rw [hApen_eq_esymm]
    exact (hss_esymm_iff P (Q ω)).mpr hQ_ss
  · intro ω₁ hω₁ ω₂ hω₂ hEq
    dsimp [Φ] at hEq
    rw [he_out, he_out, Set.image_eq_image e.symm.injective] at hEq
    exact hQ_inj hω₁ hω₂ hEq
  · ext S
    constructor
    · rintro ⟨X, hX, hss, rfl⟩
      have hX_rec : X = e.symm (e X) := (e.symm_apply_apply X).symm
      rw [hApen_eq_esymm, hX_rec, hss_esymm_iff] at hss
      have heX_ne : e X ≠ 0 := (LinearEquiv.map_ne_zero_iff e.toLinearEquiv).mpr hX
      obtain ⟨ω, hω, hout_eq⟩ := hQ_surj (e X) heX_ne hss
      refine ⟨ω, hω, ?_⟩
      dsimp [Φ]; rw [hX_rec, he_out, he_out, hout_eq]
    · rintro ⟨ω, hω, rfl⟩
      obtain ⟨hQ_ne, hQ_ss⟩ := hQ_ext ω hω
      refine ⟨Φ ω, (LinearEquiv.map_ne_zero_iff e.symm.toLinearEquiv).mpr hQ_ne, ?_, rfl⟩
      rw [hApen_eq_esymm]; exact (hss_esymm_iff P (Q ω)).mpr hQ_ss

private theorem penultimate_extensions_transport_projective_and_reduced {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} (hn2 : 2 ≤ n) :
    let pen_idx (c : ℕ) (hc : c = n) : Fin c := ⟨c - 2, by omega⟩
    (∀ (C : Set (ℙ 𝕜 (Matrix (Fin n) (Fin n) 𝕜)))
        (hC : (NormedSpace.projectiveOrthoDigraph 𝕜
          (Matrix (Fin n) (Fin n) 𝕜)).IsMaximalOrthoChain C),
      let hc := ((@corollary_3_6_rclike 𝕜 _ n ⟨by omega⟩).2.2.1 hC).2
      ∀ (f : Fin C.ncard → ℙ 𝕜 (Matrix (Fin n) (Fin n) 𝕜)),
        (∀ i j, i < j →
          (NormedSpace.projectiveOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (f i) ⊂
            (NormedSpace.projectiveOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (f j)) →
        let Dp := NormedSpace.projectiveOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)
        ∃ Ψ : 𝕜 → Set (ℙ 𝕜 (Matrix (Fin n) (Fin n) 𝕜)),
          Set.InjOn Ψ {ω : 𝕜 | ‖ω‖ = 1} ∧
          {S | ∃ x, ¬ Dp.Adj x x ∧
              Dp.outNeighborSet (f (pen_idx C.ncard hc)) ⊂ Dp.outNeighborSet x ∧
              S = Dp.outNeighborSet x} =
            Ψ '' {ω : 𝕜 | ‖ω‖ = 1}) ∧
    (∀ (C : Set (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).TwinClass)
        (hC : (NormedSpace.reducedOrthoDigraph 𝕜
          (Matrix (Fin n) (Fin n) 𝕜)).IsMaximalOrthoChain C),
      let hc := ((@corollary_3_6_rclike 𝕜 _ n ⟨by omega⟩).2.2.2 hC).2
      ∀ (f : Fin C.ncard → (NormedSpace.spatialOrthoDigraph 𝕜
          (Matrix (Fin n) (Fin n) 𝕜)).TwinClass),
        Set.range f = C →
        (∀ i j, i < j →
          (NormedSpace.reducedOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (f i) ⊂
            (NormedSpace.reducedOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (f j)) →
        let Dr := NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)
        ∃ Ψ : 𝕜 → Set (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).TwinClass,
          Set.InjOn Ψ {ω : 𝕜 | ‖ω‖ = 1} ∧
          {S | ∃ x, ¬ Dr.Adj x x ∧
              Dr.outNeighborSet (f (pen_idx C.ncard hc)) ⊂ Dr.outNeighborSet x ∧
              S = Dr.outNeighborSet x} =
            Ψ '' {ω : 𝕜 | ‖ω‖ = 1}) := by
  have : NeZero n := ⟨by omega⟩
  intro pen_idx
  constructor
  · intro C hC hc f hf_mono Dp
    let eIdx : Fin n ≃ Fin C.ncard := (finCongr hc).symm
    let A : Fin n → Matrix (Fin n) (Fin n) 𝕜 := fun i ↦ (f (eIdx i)).rep
    have hA_ne : ∀ i, A i ≠ 0 := fun i ↦ (f (eIdx i)).rep_ne_zero
    have hA_chain : ∀ i j : Fin n, i < j →
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j) := by
      intro i j hij
      rw [← NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_ssubset_iff (hA_ne i) (hA_ne j)]
      simp only [A, Projectivization.mk_rep]
      exact hf_mono (eIdx i) (eIdx j) (by simpa [eIdx] using hij)
    obtain ⟨Φ, hΦ_ext, hΦ_inj, hΦ_eq⟩ :=
      exists_bijection_unit_sphere_penultimate_spatial hn2 A hA_ne hA_chain
    let pen : Fin n := ⟨n - 2, by omega⟩
    have heIdx_pen : eIdx pen = pen_idx C.ncard hc := by
      ext; dsimp [eIdx, pen, pen_idx]; omega
    let Ψ : 𝕜 → Set (ℙ 𝕜 (Matrix (Fin n) (Fin n) 𝕜)) := fun ω ↦
      if h : Φ ω ≠ 0 then Dp.outNeighborSet (Projectivization.mk 𝕜 (Φ ω) h) else ∅
    refine ⟨Ψ, ?_, ?_⟩
    · intro ω₁ hω₁ ω₂ hω₂ hEq
      have h1 := (hΦ_ext ω₁ hω₁).1
      have h2 := (hΦ_ext ω₂ hω₂).1
      dsimp only [Ψ, Dp] at hEq
      rw [dite_eq_left h1, dite_eq_left h2,
        NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_eq_iff h1 h2] at hEq
      exact hΦ_inj hω₁ hω₂ hEq
    · ext S
      constructor
      · rintro ⟨x, _, hss, rfl⟩
        have hx_ne : x.rep ≠ 0 := x.rep_ne_zero
        rw [← heIdx_pen, ← Projectivization.mk_rep (f (eIdx pen)), ← Projectivization.mk_rep x,
          NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_ssubset_iff
            (hA_ne pen) hx_ne] at hss
        have hmem_sp : (NormedSpace.spatialOrthoDigraph 𝕜 _).outNeighborSet x.rep ∈
            (fun ω ↦ (NormedSpace.spatialOrthoDigraph 𝕜 _).outNeighborSet (Φ ω)) ''
              {ω : 𝕜 | ‖ω‖ = 1} := by
          rw [← hΦ_eq]; exact ⟨x.rep, hx_ne, hss, rfl⟩
        obtain ⟨ω, hω, hout_eq⟩ := hmem_sp
        have hΦ_ne := (hΦ_ext ω hω).1
        refine ⟨ω, hω, ?_⟩
        dsimp only [Ψ, Dp]
        rw [dite_eq_left hΦ_ne, ← Projectivization.mk_rep x,
          NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_eq_iff hΦ_ne hx_ne]
        exact hout_eq
      · rintro ⟨ω, hω, rfl⟩
        obtain ⟨hΦ_ne, hΦ_ss⟩ := hΦ_ext ω hω
        dsimp only [Ψ]
        rw [dite_eq_left hΦ_ne]
        refine ⟨Projectivization.mk 𝕜 (Φ ω) hΦ_ne,
          NormedSpace.projectiveOrthoDigraph_adj_self _, ?_, rfl⟩
        rw [← heIdx_pen, ← Projectivization.mk_rep (f (eIdx pen))]
        exact (NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_ssubset_iff
          (hA_ne pen) hΦ_ne).mpr hΦ_ss
  · intro C hC hc f hf_range hf_mono Dr
    let eIdx : Fin n ≃ Fin C.ncard := (finCongr hc).symm
    let A : Fin n → Matrix (Fin n) (Fin n) 𝕜 := fun i ↦ (f (eIdx i)).out
    have hA_ne : ∀ i, A i ≠ 0 := fun i ↦ by
      have hmem : f (eIdx i) ∈ C := hf_range.subset (Set.mem_range_self (eIdx i))
      have hloop := hC.isOrthoChain.not_adj_self hmem
      rw [← Quotient.out_eq (f (eIdx i)), NormedSpace.reducedOrthoDigraph_adj_self_mk_iff] at hloop
      exact hloop
    have hA_chain : ∀ i j : Fin n, i < j →
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j) := by
      intro i j hij
      rw [← NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_ssubset_iff]
      simp only [A, Quotient.out_eq]
      exact hf_mono (eIdx i) (eIdx j) (by simpa [eIdx] using hij)
    obtain ⟨Φ, hΦ_ext, hΦ_inj, hΦ_eq⟩ :=
      exists_bijection_unit_sphere_penultimate_spatial hn2 A hA_ne hA_chain
    let pen : Fin n := ⟨n - 2, by omega⟩
    have heIdx_pen : eIdx pen = pen_idx C.ncard hc := by
      ext; dsimp [eIdx, pen, pen_idx]; omega
    let Ψ : 𝕜 → Set (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).TwinClass :=
      fun ω ↦ Dr.outNeighborSet ⟦Φ ω⟧
    refine ⟨Ψ, ?_, ?_⟩
    · intro ω₁ hω₁ ω₂ hω₂ hEq
      dsimp [Ψ, Dr] at hEq
      rw [NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_eq_iff] at hEq
      exact hΦ_inj hω₁ hω₂ hEq
    · ext S
      constructor
      · rintro ⟨x, hx_loop, hss, rfl⟩
        have hx_ne : x.out ≠ 0 := by
          rw [← Quotient.out_eq x, NormedSpace.reducedOrthoDigraph_adj_self_mk_iff] at hx_loop
          exact hx_loop
        rw [← heIdx_pen, ← Quotient.out_eq (f (eIdx pen)), ← Quotient.out_eq x,
          NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_ssubset_iff] at hss
        have hmem_sp : (NormedSpace.spatialOrthoDigraph 𝕜 _).outNeighborSet x.out ∈
            (fun ω ↦ (NormedSpace.spatialOrthoDigraph 𝕜 _).outNeighborSet (Φ ω)) ''
              {ω : 𝕜 | ‖ω‖ = 1} := by
          rw [← hΦ_eq]; exact ⟨x.out, hx_ne, hss, rfl⟩
        obtain ⟨ω, hω, hout_eq⟩ := hmem_sp
        refine ⟨ω, hω, ?_⟩
        dsimp [Ψ, Dr]
        rw [← Quotient.out_eq x, NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_eq_iff]
        exact hout_eq
      · rintro ⟨ω, hω, rfl⟩
        obtain ⟨hΦ_ne, hΦ_ss⟩ := hΦ_ext ω hω
        refine ⟨⟦Φ ω⟧, (NormedSpace.reducedOrthoDigraph_adj_self_mk_iff _).not.mpr hΦ_ne, ?_, rfl⟩
        rw [← heIdx_pen, ← Quotient.out_eq (f (eIdx pen)),
          NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_ssubset_iff]
        exact hΦ_ss

/-- **Penultimate extension invariant for `(M_n(ℝ), ℝ)`** (`n ≥ 2`, `main.tex:190-193` and
`main.tex:440-441`): for every maximal chain `(A_0, ..., A_{n-1})` of loopless vertices in
`D ∈ {Γ₀(M_n(ℝ)), Γ(M_n(ℝ)), Γ̂₀(M_n(ℝ))}`, the set `{X^⊥ | ¬ D.Adj X X ∧ A_{n-2}^⊥ ⊂ X^⊥}` is
finite of cardinality `2`. -/
theorem penultimate_extensions_real_ncard_eq_two {n : ℕ} (hn2 : 2 ≤ n) :
    (∀ (A : Fin n → Matrix (Fin n) (Fin n) ℝ) (_ : ∀ i, A i ≠ 0),
      (∀ i j : Fin n, i < j →
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℝ)).outNeighborSet (A i) ⊂
          (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℝ)).outNeighborSet (A j)) →
      let D := NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℝ)
      let S := {T | ∃ X, ¬ D.Adj X X ∧ D.outNeighborSet (A ⟨n - 2, by omega⟩) ⊂ D.outNeighborSet X ∧
        T = D.outNeighborSet X}
      S.Finite ∧ S.ncard = 2) ∧
    (∀ (C : Set (ℙ ℝ (Matrix (Fin n) (Fin n) ℝ)))
        (hC : (NormedSpace.projectiveOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℝ)).IsMaximalOrthoChain C)
        (f : Fin C.ncard → ℙ ℝ (Matrix (Fin n) (Fin n) ℝ)),
      Set.range f = C →
      (∀ i j, i < j →
        (NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℝ)).outNeighborSet (f i) ⊂
          (NormedSpace.projectiveOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℝ)).outNeighborSet (f j)) →
      let D := NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℝ)
      let hc := ((@corollary_3_6_rclike ℝ _ n ⟨by omega⟩).2.2.1 hC).2
      let S := {T | ∃ x, ¬ D.Adj x x ∧
        D.outNeighborSet (f ⟨C.ncard - 2, by rw [hc]; omega⟩) ⊂ D.outNeighborSet x ∧
        T = D.outNeighborSet x}
      S.Finite ∧ S.ncard = 2) ∧
    (∀ (C : Set (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℝ)).TwinClass)
        (hC : (NormedSpace.reducedOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℝ)).IsMaximalOrthoChain C)
        (f : Fin C.ncard → (NormedSpace.spatialOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℝ)).TwinClass),
      Set.range f = C →
      (∀ i j, i < j →
        (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℝ)).outNeighborSet (f i) ⊂
          (NormedSpace.reducedOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℝ)).outNeighborSet (f j)) →
      let D := NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℝ)
      let hc := ((@corollary_3_6_rclike ℝ _ n ⟨by omega⟩).2.2.2 hC).2
      let S := {T | ∃ x, ¬ D.Adj x x ∧
        D.outNeighborSet (f ⟨C.ncard - 2, by rw [hc]; omega⟩) ⊂ D.outNeighborSet x ∧
        T = D.outNeighborSet x}
      S.Finite ∧ S.ncard = 2) := by
  have unit_real : ({ω : ℝ | ‖ω‖ = 1} : Set ℝ) = {1, -1} := by
    ext ω; simp [Real.norm_eq_abs, abs_eq (zero_le_one' ℝ)]
  have hcard_img : ∀ {α : Type} (Ψ : ℝ → α),
      Set.InjOn Ψ {ω : ℝ | ‖ω‖ = 1} →
      (Ψ '' {ω : ℝ | ‖ω‖ = 1}).Finite ∧ (Ψ '' {ω : ℝ | ‖ω‖ = 1}).ncard = 2 := by
    intro α Ψ hinj
    have hne : Ψ 1 ≠ Ψ (-1) := fun hEq ↦ by
      have h1 : (1 : ℝ) ∈ {ω : ℝ | ‖ω‖ = 1} := by simp
      have h2 : (-1 : ℝ) ∈ {ω : ℝ | ‖ω‖ = 1} := by simp
      have := hinj h1 h2 hEq
      norm_num at this
    rw [unit_real, Set.image_insert_eq, Set.image_singleton]
    exact ⟨Set.Finite.insert _ (Set.finite_singleton _), Set.ncard_pair hne⟩
  obtain ⟨htr_p, htr_r⟩ := penultimate_extensions_transport_projective_and_reduced (𝕜 := ℝ) hn2
  refine ⟨fun A hA hchain ↦ ?_, fun C hC f _ hf_mono ↦ ?_, fun C hC f hf_range hf_mono ↦ ?_⟩
  · obtain ⟨Φ, _, hΦ_inj, hΦ_eq⟩ :=
      exists_bijection_unit_sphere_penultimate_spatial hn2 A hA hchain
    simp only [NormedSpace.spatialOrthoDigraph_adj_self_iff]
    rw [hΦ_eq]
    exact hcard_img (fun ω ↦ (NormedSpace.spatialOrthoDigraph ℝ _).outNeighborSet (Φ ω)) hΦ_inj
  · obtain ⟨Ψ, hΨ_inj, hΨ_eq⟩ := htr_p C hC f hf_mono
    dsimp only; rw [hΨ_eq]; exact hcard_img Ψ hΨ_inj
  · obtain ⟨Ψ, hΨ_inj, hΨ_eq⟩ := htr_r C hC f hf_range hf_mono
    dsimp only; rw [hΨ_eq]; exact hcard_img Ψ hΨ_inj

private theorem complex_unit_sphere_infinite : ({ω : ℂ | ‖ω‖ = 1} : Set ℂ).Infinite := by
  let g : ℕ → ℂ := fun k ↦
    ((((k + 1 : ℝ) ^ 2 - 1) / ((k + 1 : ℝ) ^ 2 + 1) : ℝ) : ℂ) +
      (((2 * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ 2 + 1) : ℝ) : ℂ) * Complex.I
  have hg_mem : ∀ k : ℕ, g k ∈ {ω : ℂ | ‖ω‖ = 1} := fun k ↦ by
    have hden_pos : 0 < (k + 1 : ℝ) ^ 2 + 1 := by positivity
    have hre : (g k).re = ((k + 1 : ℝ) ^ 2 - 1) / ((k + 1 : ℝ) ^ 2 + 1) := by
      simp only [g, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    have him : (g k).im = (2 * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ 2 + 1) := by
      simp only [g, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, one_pow]
    field_simp [hden_pos.ne']
    ring
  have hg_inj : Function.Injective g := fun k₁ k₂ hEq ↦ by
    have hre_eq := congrArg Complex.re hEq
    simp only [g, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hre_eq
    have hd1 : 0 < (k₁ + 1 : ℝ) ^ 2 + 1 := by positivity
    have hd2 : 0 < (k₂ + 1 : ℝ) ^ 2 + 1 := by positivity
    rw [div_eq_div_iff hd1.ne' hd2.ne'] at hre_eq
    have hsq_eq : (k₁ + 1 : ℝ) ^ 2 = (k₂ + 1 : ℝ) ^ 2 := by linarith
    have hk_eq : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq_eq
    have hk_cast : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
    exact Nat.cast_injective hk_cast
  exact Set.infinite_of_injective_forall_mem hg_inj hg_mem

/-- **Concluding Remark 4(B) & Theorem 2.1(iv) invariant** (`main.tex:450` and `main.tex:440-441`):
for `(M_n(ℂ), ℂ)` with `2 ≤ n` and any maximal loopless chain `(A_0, ..., A_{n-1})` in
`D ∈ {Γ₀, Γ, Γ̂₀}`, both `{X^⊥ | ¬ D.Adj X X ∧ A_{n-2}^⊥ ⊂ X^⊥}` and `{X | A_{n-2}^⊥ ⊆ X^⊥}` are
infinite. -/
theorem remark_4B_complex_infinite {n : ℕ} (hn2 : 2 ≤ n) :
    (∀ (A : Fin n → Matrix (Fin n) (Fin n) ℂ) (_ : ∀ i, A i ≠ 0),
      (∀ i j : Fin n, i < j →
        (NormedSpace.spatialOrthoDigraph ℂ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (A i) ⊂
          (NormedSpace.spatialOrthoDigraph ℂ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (A j)) →
      let D := NormedSpace.spatialOrthoDigraph ℂ (Matrix (Fin n) (Fin n) ℂ)
      {T | ∃ X, ¬ D.Adj X X ∧ D.outNeighborSet (A ⟨n - 2, by omega⟩) ⊂ D.outNeighborSet X ∧
        T = D.outNeighborSet X}.Infinite ∧
      {X | D.outNeighborSet (A ⟨n - 2, by omega⟩) ⊆ D.outNeighborSet X}.Infinite) ∧
    (∀ (C : Set (ℙ ℂ (Matrix (Fin n) (Fin n) ℂ)))
        (hC : (NormedSpace.projectiveOrthoDigraph ℂ
          (Matrix (Fin n) (Fin n) ℂ)).IsMaximalOrthoChain C)
        (f : Fin C.ncard → ℙ ℂ (Matrix (Fin n) (Fin n) ℂ)),
      Set.range f = C →
      (∀ i j, i < j →
        (NormedSpace.projectiveOrthoDigraph ℂ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (f i) ⊂
          (NormedSpace.projectiveOrthoDigraph ℂ
            (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (f j)) →
      let D := NormedSpace.projectiveOrthoDigraph ℂ (Matrix (Fin n) (Fin n) ℂ)
      let hc := ((@corollary_3_6_rclike ℂ _ n ⟨by omega⟩).2.2.1 hC).2
      {T | ∃ x, ¬ D.Adj x x ∧
        D.outNeighborSet (f ⟨C.ncard - 2, by rw [hc]; omega⟩) ⊂ D.outNeighborSet x ∧
        T = D.outNeighborSet x}.Infinite ∧
      {x | D.outNeighborSet (f ⟨C.ncard - 2, by rw [hc]; omega⟩) ⊆ D.outNeighborSet x}.Infinite) ∧
    (∀ (C : Set (NormedSpace.spatialOrthoDigraph ℂ (Matrix (Fin n) (Fin n) ℂ)).TwinClass)
        (hC : (NormedSpace.reducedOrthoDigraph ℂ
          (Matrix (Fin n) (Fin n) ℂ)).IsMaximalOrthoChain C)
        (f : Fin C.ncard → (NormedSpace.spatialOrthoDigraph ℂ
          (Matrix (Fin n) (Fin n) ℂ)).TwinClass),
      Set.range f = C →
      (∀ i j, i < j →
        (NormedSpace.reducedOrthoDigraph ℂ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (f i) ⊂
          (NormedSpace.reducedOrthoDigraph ℂ
            (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (f j)) →
      let D := NormedSpace.reducedOrthoDigraph ℂ (Matrix (Fin n) (Fin n) ℂ)
      let hc := ((@corollary_3_6_rclike ℂ _ n ⟨by omega⟩).2.2.2 hC).2
      {T | ∃ x, ¬ D.Adj x x ∧
        D.outNeighborSet (f ⟨C.ncard - 2, by rw [hc]; omega⟩) ⊂ D.outNeighborSet x ∧
        T = D.outNeighborSet x}.Infinite ∧
      {x | D.outNeighborSet (f ⟨C.ncard - 2, by rw [hc]; omega⟩) ⊆
        D.outNeighborSet x}.Infinite) := by
  have hinf_sup : ∀ {V : Type} (D : Digraph V) (v₀ : V),
      {T | ∃ x, ¬ D.Adj x x ∧ D.outNeighborSet v₀ ⊂ D.outNeighborSet x ∧
        T = D.outNeighborSet x}.Infinite →
      {x | D.outNeighborSet v₀ ⊆ D.outNeighborSet x}.Infinite := by
    intro V D v₀ hinf hfin
    refine hinf ((hfin.image D.outNeighborSet).subset ?_)
    rintro _ ⟨x, _, hss, rfl⟩
    exact ⟨x, hss.subset, rfl⟩
  obtain ⟨htr_p, htr_r⟩ := penultimate_extensions_transport_projective_and_reduced (𝕜 := ℂ) hn2
  refine ⟨fun A hA hchain ↦ ?_, fun C hC f _ hf_mono ↦ ?_, fun C hC f hf_range hf_mono ↦ ?_⟩
  · obtain ⟨Φ, _, hΦ_inj, hΦ_eq⟩ :=
      exists_bijection_unit_sphere_penultimate_spatial hn2 A hA hchain
    have h1 : {T | ∃ X,
        ¬ (NormedSpace.spatialOrthoDigraph ℂ (Matrix (Fin n) (Fin n) ℂ)).Adj X X ∧
        (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (A ⟨n - 2, by omega⟩) ⊂
          (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet X ∧
        T = (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet X}.Infinite := by
      simp only [NormedSpace.spatialOrthoDigraph_adj_self_iff]
      rw [hΦ_eq]
      exact complex_unit_sphere_infinite.image hΦ_inj
    exact ⟨h1, hinf_sup _ _ h1⟩
  · obtain ⟨Ψ, hΨ_inj, hΨ_eq⟩ := htr_p C hC f hf_mono
    dsimp only
    have hc := ((@corollary_3_6_rclike ℂ _ n ⟨by omega⟩).2.2.1 hC).2
    have h1 : {T | ∃ x,
        ¬ (NormedSpace.projectiveOrthoDigraph ℂ (Matrix (Fin n) (Fin n) ℂ)).Adj x x ∧
        (NormedSpace.projectiveOrthoDigraph ℂ _).outNeighborSet (f ⟨C.ncard - 2, by omega⟩) ⊂
          (NormedSpace.projectiveOrthoDigraph ℂ _).outNeighborSet x ∧
        T = (NormedSpace.projectiveOrthoDigraph ℂ _).outNeighborSet x}.Infinite := by
      rw [hΨ_eq]; exact complex_unit_sphere_infinite.image hΨ_inj
    exact ⟨h1, hinf_sup _ _ h1⟩
  · obtain ⟨Ψ, hΨ_inj, hΨ_eq⟩ := htr_r C hC f hf_range hf_mono
    dsimp only
    have hc := ((@corollary_3_6_rclike ℂ _ n ⟨by omega⟩).2.2.2 hC).2
    have h1 : {T | ∃ x,
        ¬ (NormedSpace.reducedOrthoDigraph ℂ (Matrix (Fin n) (Fin n) ℂ)).Adj x x ∧
        (NormedSpace.reducedOrthoDigraph ℂ _).outNeighborSet (f ⟨C.ncard - 2, by omega⟩) ⊂
          (NormedSpace.reducedOrthoDigraph ℂ _).outNeighborSet x ∧
        T = (NormedSpace.reducedOrthoDigraph ℂ _).outNeighborSet x}.Infinite := by
      rw [hΨ_eq]; exact complex_unit_sphere_infinite.image hΨ_inj
    exact ⟨h1, hinf_sup _ _ h1⟩

end PenultimateExtensions

end Papers.arxiv_2407_21582
