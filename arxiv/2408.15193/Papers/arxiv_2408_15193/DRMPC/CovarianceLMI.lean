module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Das, Siddhartha Ganguly, Ashwin
   Aravind, Debasish Chatterjee, "Data-driven distributionally robust MPC for systems with
   multiplicative noise: A semi-infinite semi-definite programming approach", arXiv:2408.15193,
   https://arxiv.org/abs/2408.15193. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15193.DRMPC.StochasticSystem

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Ambiguity Sets, Assumption 2, and Schur-Complement Covariance/Moment LMIs

Formalizes the data-driven moment ambiguity set, Assumption `\ref{assum:ab_st}`, and the linear
matrix inequality (LMI) reformulations from Section 3.1–3.2 (`Main_Results.tex`) of Das, Ganguly,
Aravind, and Chatterjee (`arXiv:2408.15193`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Schur-complement and block-diagonal matrix helpers**:
   `posDef_fromBlocks₂₂`, `posDef_fromBlocks_diag`, `posDef_blockDiagonal_iff`,
   `inv_blockDiagonal`, and `posSemidef_congruence`.
2. **Data-driven ambiguity set (`\eqref{eq:ambg_set}`) and Assumption `\ref{assum:ab_st}`**:
   `AmbiguitySet`, compact diagonal variance box `AmbiguityCovSet`, strictly positive variance
   set `AmbiguityPosCovSet` (`\eqref{eq:parameter_set}`), `RealizableEmpiricalCovSet`,
   `AssumptionABST`, and constructive finite-discrete zero-mean probability measure realization
   (`exists_zeroMean_measure_with_variances`, `realizableEmpiricalCovSet_eq_nonneg`,
   `assumptionABST_nonempty`).
3. **Repaired covariance update and initialization LMIs**:
   `covUpdateLMI` (`\eqref{eq:st_cov_m1}`) and `covInitLMI` (`\eqref{eq:st_cov_m2}`), exact
   Schur-complement equivalences `posDef_covUpdateLMI_iff` and `posDef_covInitLMI_iff` matching
   `\eqref{eq:st_cov}`, together with compiling `d = 1, q = 2` counterexamples
   (`literal_covUpdateLMI_not_equiv_cov_update` and `literal_covInitLMI_not_equiv_cov_init`)
   refuting the collapsed/unstacked block formulas printed in `\eqref{eq:st_cov_m1}` and
   `\eqref{eq:st_cov_m2}`.
4. **Stage and terminal second-moment LMIs (`\eqref{eq:const_1}`)**:
   `stageMomentLMI` and `terminalMomentLMI`, with Schur-complement equivalences
   `posSemidef_stageMomentLMI_of_posDef`, `posSemidef_stageMomentLMI_zero`, and
   `posSemidef_terminalMomentLMI_iff` bounding `𝔼[h_t h_tᵀ]` and `𝔼[x_N x_Nᵀ]`.

## Source correspondence

- `Main_Results.tex`, Section 3.1–3.2 (`\label{sec:main_results}`): equations
  `\eqref{eq:ambg_set}`, `\eqref{eq:st_cov_m1}`, `\eqref{eq:st_cov_m2}`, `\eqref{eq:const_1}`,
  `\eqref{eq:parameter_set}`, and Assumption `\ref{assum:ab_st}`.
-/

@[expose] public section

namespace Papers.arxiv_2408_15193

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

/-! ### Schur-Complement and Block-Matrix Helpers -/

section BlockHelpers

/-- Strict positive-definiteness Schur complement equivalence for symmetric block matrices:
`fromBlocks A B Bᵀ D ≻ 0 ↔ A - B * D⁻¹ * Bᵀ ≻ 0` whenever `D ≻ 0`. -/
theorem posDef_fromBlocks₂₂ {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ}
    (hD : D.PosDef) [Invertible D] :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  classical
  let _ := Fintype.ofFinite m
  have hBH : Bᴴ = Bᵀ := rfl
  have hHerm : (Matrix.fromBlocks A B Bᵀ D).IsHermitian ↔ (A - B * D⁻¹ * Bᵀ).IsHermitian := by
    simpa only [hBH] using Matrix.IsHermitian.fromBlocks₂₂ A B hD.1
  constructor
  · intro hM
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hHerm.mp hM.1) fun x hx ↦ ?_
    let y : n → ℝ := -((D⁻¹ * Bᵀ) *ᵥ x)
    have hxy : x ⊕ᵥ y ≠ 0 := fun h0 ↦ hx (funext fun i ↦ congrFun h0 (Sum.inl i))
    have hpos : 0 < (x ⊕ᵥ y) ⬝ᵥ ((Matrix.fromBlocks A B Bᵀ D) *ᵥ (x ⊕ᵥ y)) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hxy
    have hschur := Matrix.schur_complement_eq₂₂ A B x y hD.1
    simp_rw [star_trivial, hBH, ← Matrix.dotProduct_mulVec] at hschur
    have hy0 : (D⁻¹ * Bᵀ) *ᵥ x + y = 0 := add_neg_cancel _
    have hzero : ((D⁻¹ * Bᵀ) *ᵥ x + y) ⬝ᵥ (D *ᵥ ((D⁻¹ * Bᵀ) *ᵥ x + y)) = 0 := by
      rw [hy0, zero_dotProduct]
    rw [hzero, zero_add] at hschur
    rw [hschur] at hpos
    simpa only [star_trivial] using hpos
  · intro hS
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hHerm.mpr hS.1) fun z hz ↦ ?_
    rw [← Sum.elim_comp_inl_inr z]
    set x : m → ℝ := z ∘ Sum.inl
    set y : n → ℝ := z ∘ Sum.inr
    have hschur := Matrix.schur_complement_eq₂₂ A B x y hD.1
    simp_rw [star_trivial, hBH, ← Matrix.dotProduct_mulVec] at hschur
    have h1 : 0 ≤ ((D⁻¹ * Bᵀ) *ᵥ x + y) ⬝ᵥ (D *ᵥ ((D⁻¹ * Bᵀ) *ᵥ x + y)) := by
      simpa only [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg _
    have h2 : 0 ≤ x ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ x) := by
      simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial]
    rw [hschur]
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy0
        apply hz
        ext s
        rcases s with i | j
        · exact congrFun hx i
        · exact congrFun hy0 j
      have hw : (D⁻¹ * Bᵀ) *ᵥ x + y ≠ 0 := by simpa [hx] using hy
      have h1pos : 0 < ((D⁻¹ * Bᵀ) *ᵥ x + y) ⬝ᵥ (D *ᵥ ((D⁻¹ * Bᵀ) *ᵥ x + y)) := by
        simpa only [star_trivial] using hD.dotProduct_mulVec_pos hw
      linarith
    · have h2pos : 0 < x ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ x) := by
        simpa only [star_trivial] using hS.dotProduct_mulVec_pos hx
      linarith

/-- Block-diagonal positive definiteness equivalence for two blocks `fromBlocks A 0 0 D`. -/
theorem posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} :
    (Matrix.fromBlocks A 0 0 D).PosDef ↔ A.PosDef ∧ D.PosDef := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  have hHerm : (Matrix.fromBlocks A 0 0 D).IsHermitian ↔ A.IsHermitian ∧ D.IsHermitian := by
    rw [Matrix.isHermitian_fromBlocks_iff]
    simp
  constructor
  · intro hM
    obtain ⟨hA, hD⟩ := hHerm.mp hM.1
    refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hA fun x hx ↦ ?_,
      Matrix.PosDef.of_dotProduct_mulVec_pos hD fun y hy ↦ ?_⟩
    · have hxy : x ⊕ᵥ (0 : n → ℝ) ≠ 0 :=
        fun h0 ↦ hx (funext fun i ↦ congrFun h0 (Sum.inl i))
      have hp := hM.dotProduct_mulVec_pos hxy
      simpa [Matrix.fromBlocks_mulVec] using hp
    · have hxy : (0 : m → ℝ) ⊕ᵥ y ≠ 0 :=
        fun h0 ↦ hy (funext fun j ↦ congrFun h0 (Sum.inr j))
      have hp := hM.dotProduct_mulVec_pos hxy
      simpa [Matrix.fromBlocks_mulVec] using hp
  · rintro ⟨hA, hD⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hHerm.mpr ⟨hA.1, hD.1⟩) fun z hz ↦ ?_
    rw [← Sum.elim_comp_inl_inr z]
    set x : m → ℝ := z ∘ Sum.inl
    set y : n → ℝ := z ∘ Sum.inr
    have hsplit : star (x ⊕ᵥ y) ⬝ᵥ ((Matrix.fromBlocks A 0 0 D) *ᵥ (x ⊕ᵥ y)) =
        x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (D *ᵥ y) := by
      simp [Matrix.fromBlocks_mulVec]
    rw [hsplit]
    have hA0 : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x
    have hD0 : 0 ≤ y ⬝ᵥ (D *ᵥ y) := by
      simpa only [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg y
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy0 ↦ hz <| funext fun s ↦ match s with
        | Sum.inl i => congrFun hx i
        | Sum.inr j => congrFun hy0 j
      have hp : 0 < y ⬝ᵥ (D *ᵥ y) := by
        simpa only [star_trivial] using hD.dotProduct_mulVec_pos hy
      linarith
    · have hp : 0 < x ⬝ᵥ (A *ᵥ x) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx
      linarith

/-- Positive definiteness of `Matrix.blockDiagonal M` holds iff each diagonal block `M k` is
positive definite. -/
theorem posDef_blockDiagonal_iff {m o : Type*} [Finite m] [Finite o] [DecidableEq o]
    (M : o → Matrix m m ℝ) :
    (Matrix.blockDiagonal M).PosDef ↔ ∀ k, (M k).PosDef := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite o
  have hHerm : (Matrix.blockDiagonal M).IsHermitian ↔ ∀ k, (M k).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    simp_rw [Matrix.isHermitian_iff_isSymm]
    refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
    · ext i j
      have hij := congrFun (congrFun h (j, k)) (i, k)
      simpa [Matrix.transpose_apply, Matrix.blockDiagonal_apply_eq] using hij.symm
    · ext ⟨i, k⟩ ⟨j, k'⟩
      simp only [Matrix.transpose_apply, Matrix.blockDiagonal_apply]
      rcases eq_or_ne k k' with rfl | hne
      · simp only [↓reduceIte]
        exact (congrFun (congrFun (h k) j) i).symm
      · simp [hne, hne.symm]
  constructor
  · intro hBD k
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hHerm.mp hBD.1 k) fun x hx ↦ ?_
    let z : m × o → ℝ := fun p ↦ if p.2 = k then x p.1 else 0
    have hz : z ≠ 0 := by
      intro hz0
      apply hx
      ext i
      have hi := congrFun hz0 (i, k)
      simpa [z] using hi
    have hp := hBD.dotProduct_mulVec_pos hz
    have hquad : star z ⬝ᵥ ((Matrix.blockDiagonal M) *ᵥ z) = star x ⬝ᵥ (M k *ᵥ x) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply, z]
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_ite, mul_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'; simp [hk']
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      · intro k' _ hk'
        simp [hk']
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    rwa [hquad] at hp
  · intro hall
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hHerm.mpr fun k ↦ (hall k).1) fun z hz ↦ ?_
    have hex : ∃ k : o, (fun i : m ↦ z (i, k)) ≠ 0 := by
      by_contra! hall0
      apply hz
      ext ⟨i, k⟩
      exact congrFun (hall0 k) i
    obtain ⟨k₀, hk₀⟩ := hex
    have hquad : star z ⬝ᵥ ((Matrix.blockDiagonal M) *ᵥ z) =
        ∑ k : o, (fun i : m ↦ z (i, k)) ⬝ᵥ (M k *ᵥ fun i : m ↦ z (i, k)) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        simp [Ne.symm hk']
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    rw [hquad]
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · simpa only [star_trivial] using (hall k).posSemidef.dotProduct_mulVec_nonneg _
    · simpa only [star_trivial] using (hall k₀).dotProduct_mulVec_pos hk₀

/-- Matrix inverse of `Matrix.blockDiagonal M` when every block `M k` is nonsingular. -/
theorem inv_blockDiagonal {m o : Type*} [Fintype m] [DecidableEq m]
    [Fintype o] [DecidableEq o] (M : o → Matrix m m ℝ) (hM : ∀ k, IsUnit (M k).det) :
    (Matrix.blockDiagonal M)⁻¹ = Matrix.blockDiagonal fun k ↦ (M k)⁻¹ := by
  have hmul : Matrix.blockDiagonal M * Matrix.blockDiagonal (fun k ↦ (M k)⁻¹) = 1 := by
    rw [← Matrix.blockDiagonal_mul]
    have heq : (fun k ↦ M k * (M k)⁻¹) = 1 := by
      ext k i j
      simp [Matrix.mul_nonsing_inv (M k) (hM k)]
    rw [heq, Matrix.blockDiagonal_one]
  exact Matrix.inv_eq_right_inv hmul

/-- Congruence preservation of positive semidefiniteness over `ℝ`:
`S.PosSemidef → (M * S * Mᵀ).PosSemidef`. -/
theorem posSemidef_congruence {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    (M * S * Mᵀ).PosSemidef := by
  let _ := Fintype.ofFinite m
  have hHerm : (M * S * Mᵀ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    dsimp only [Matrix.IsSymm]
    have hSsym : Sᵀ = S := hS.1.eq
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hSsym, ← Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  have hquad : star x ⬝ᵥ ((M * S * Mᵀ) *ᵥ x) = star (Mᵀ *ᵥ x) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ x)) := by
    calc star x ⬝ᵥ ((M * S * Mᵀ) *ᵥ x)
      _ = x ⬝ᵥ (M *ᵥ (S *ᵥ (Mᵀ *ᵥ x))) := by
          simp only [star_trivial, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (x ᵥ* M) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ x)) := by
          rw [Matrix.dotProduct_mulVec]
      _ = (Mᵀ *ᵥ x) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ x)) := by
          rw [Matrix.mulVec_transpose]
      _ = star (Mᵀ *ᵥ x) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ x)) := by simp
  rw [hquad]
  exact hS.dotProduct_mulVec_nonneg (Mᵀ *ᵥ x)

end BlockHelpers

/-! ### Data-Driven Moment Ambiguity Set and Assumption 2 (`\ref{assum:ab_st}`) -/

section AmbiguityAndAssumption

/-- Data-driven moment ambiguity set `\mathcal{P}_{N_s}` (`\eqref{eq:ambg_set}`):
Borel probability measures on `ℝ^q` whose coordinate variables are square-integrable,
zero-mean, uncorrelated, and satisfy `Cov(w) ⪯ γ * diag(sigmaHatW)`. -/
def AmbiguitySet (q : ℕ) (sigmaHatW : Fin q → ℝ) (gamma : ℝ) :
    Set (Measure (Fin q → ℝ)) :=
  {μ | IsProbabilityMeasure μ ∧
    (∀ j : Fin q, MemLp (fun w : Fin q → ℝ ↦ w j) 2 μ) ∧
    (∀ j : Fin q, ∫ w : Fin q → ℝ, w j ∂μ = 0) ∧
    (∀ j l : Fin q, j ≠ l → ∫ w : Fin q → ℝ, w j * w l ∂μ = 0) ∧
    (gamma • Matrix.diagonal sigmaHatW -
      Matrix.diagonal (fun j : Fin q ↦ ∫ w : Fin q → ℝ, (w j) ^ 2 ∂μ)).PosSemidef}

/-- Definitional characterization of `AmbiguitySet`. -/
lemma ambiguitySet_def (q : ℕ) (sigmaHatW : Fin q → ℝ) (gamma : ℝ) :
    AmbiguitySet q sigmaHatW gamma =
      {μ | IsProbabilityMeasure μ ∧
        (∀ j : Fin q, MemLp (fun w : Fin q → ℝ ↦ w j) 2 μ) ∧
        (∀ j : Fin q, ∫ w : Fin q → ℝ, w j ∂μ = 0) ∧
        (∀ j l : Fin q, j ≠ l → ∫ w : Fin q → ℝ, w j * w l ∂μ = 0) ∧
        (gamma • Matrix.diagonal sigmaHatW -
          Matrix.diagonal (fun j : Fin q ↦ ∫ w : Fin q → ℝ, (w j) ^ 2 ∂μ)).PosSemidef} :=
  rfl

/-- Coordinatewise characterization of `AmbiguitySet`. -/
@[simp, grind =] theorem mem_ambiguitySet_iff (q : ℕ) (sigmaHatW : Fin q → ℝ)
    (gamma : ℝ) (μ : Measure (Fin q → ℝ)) :
    μ ∈ AmbiguitySet q sigmaHatW gamma ↔
      IsProbabilityMeasure μ ∧
      (∀ j : Fin q, MemLp (fun w : Fin q → ℝ ↦ w j) 2 μ) ∧
      (∀ j : Fin q, ∫ w : Fin q → ℝ, w j ∂μ = 0) ∧
      (∀ j l : Fin q, j ≠ l → ∫ w : Fin q → ℝ, w j * w l ∂μ = 0) ∧
      (∀ j : Fin q, ∫ w : Fin q → ℝ, (w j) ^ 2 ∂μ ≤ gamma * sigmaHatW j) := by
  rw [ambiguitySet_def, Set.mem_ofPred_eq]
  have hdiag : (gamma • Matrix.diagonal sigmaHatW -
      Matrix.diagonal (fun j : Fin q ↦ ∫ w : Fin q → ℝ, (w j) ^ 2 ∂μ)) =
      Matrix.diagonal (fun j : Fin q ↦ gamma * sigmaHatW j - ∫ w : Fin q → ℝ, (w j) ^ 2 ∂μ) := by
    ext i j
    simp [Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  simp_rw [sub_nonneg]

/-- Compact convex diagonal variance parameter set
`{ σ_w ∈ ℝ^q | 0 ≤ σ_{w,j} ≤ γ \hat{σ}_{w,j} }`. -/
def AmbiguityCovSet (q : ℕ) (sigmaHatW : Fin q → ℝ) (gamma : ℝ) : Set (Fin q → ℝ) :=
  {σw | (∀ j : Fin q, 0 ≤ σw j) ∧ ∀ j : Fin q, σw j ≤ gamma * sigmaHatW j}

/-- Strictly positive diagonal variance parameter set (`\eqref{eq:parameter_set}`):
`{ σ_w ∈ ℝ^q | 0 < σ_{w,j} ≤ γ \hat{σ}_{w,j} }`. -/
def AmbiguityPosCovSet (q : ℕ) (sigmaHatW : Fin q → ℝ) (gamma : ℝ) : Set (Fin q → ℝ) :=
  {σw | (∀ j : Fin q, 0 < σw j) ∧ ∀ j : Fin q, σw j ≤ gamma * sigmaHatW j}

@[simp, grind =] theorem mem_ambiguityCovSet_iff (q : ℕ) (sigmaHatW : Fin q → ℝ)
    (gamma : ℝ) (σw : Fin q → ℝ) :
    σw ∈ AmbiguityCovSet q sigmaHatW gamma ↔
      (∀ j : Fin q, 0 ≤ σw j) ∧ ∀ j : Fin q, σw j ≤ gamma * sigmaHatW j :=
  .rfl

@[simp, grind =] theorem mem_ambiguityPosCovSet_iff (q : ℕ) (sigmaHatW : Fin q → ℝ)
    (gamma : ℝ) (σw : Fin q → ℝ) :
    σw ∈ AmbiguityPosCovSet q sigmaHatW gamma ↔
      (∀ j : Fin q, 0 < σw j) ∧ ∀ j : Fin q, σw j ≤ gamma * sigmaHatW j :=
  .rfl

/-- `AmbiguityPosCovSet` is a subset of `AmbiguityCovSet`. -/
theorem ambiguityPosCovSet_subset_ambiguityCovSet (q : ℕ) (sigmaHatW : Fin q → ℝ)
    (gamma : ℝ) :
    AmbiguityPosCovSet q sigmaHatW gamma ⊆ AmbiguityCovSet q sigmaHatW gamma :=
  fun _ h ↦ ⟨fun j ↦ (h.1 j).le, h.2⟩

/-- `AmbiguityCovSet q sigmaHatW gamma` is compact in `Fin q → ℝ`. -/
theorem isCompact_ambiguityCovSet (q : ℕ) (sigmaHatW : Fin q → ℝ) (gamma : ℝ) :
    IsCompact (AmbiguityCovSet q sigmaHatW gamma) := by
  have heq : AmbiguityCovSet q sigmaHatW gamma =
      Set.pi Set.univ fun j : Fin q ↦ Set.Icc 0 (gamma * sigmaHatW j) := by
    ext σw
    simp [AmbiguityCovSet, Pi.le_def]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `AmbiguityCovSet q sigmaHatW gamma` is convex in `Fin q → ℝ`. -/
theorem convex_ambiguityCovSet (q : ℕ) (sigmaHatW : Fin q → ℝ) (gamma : ℝ) :
    Convex ℝ (AmbiguityCovSet q sigmaHatW gamma) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), fun j ↦ ?_⟩
  calc a * x j + b * y j
    _ ≤ a * (gamma * sigmaHatW j) + b * (gamma * sigmaHatW j) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 j) ha)
          (mul_le_mul_of_nonneg_left (hy.2 j) hb)
    _ = (a + b) * (gamma * sigmaHatW j) := by ring
    _ = gamma * sigmaHatW j := by rw [hab, one_mul]

/-- `AmbiguityCovSet` is nonempty whenever `0 ≤ gamma` and `∀ j, 0 ≤ sigmaHatW j`. -/
theorem ambiguityCovSet_nonempty {q : ℕ} {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (hγ : 0 ≤ gamma) (hσ : ∀ j, 0 ≤ sigmaHatW j) :
    (AmbiguityCovSet q sigmaHatW gamma).Nonempty :=
  ⟨0, fun _ ↦ le_rfl, fun j ↦ mul_nonneg hγ (hσ j)⟩

/-- `AmbiguityPosCovSet` is nonempty whenever `0 < gamma` and `∀ j, 0 < sigmaHatW j`. -/
theorem ambiguityPosCovSet_nonempty {q : ℕ} {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (hγ : 0 < gamma) (hσ : ∀ j, 0 < sigmaHatW j) :
    (AmbiguityPosCovSet q sigmaHatW gamma).Nonempty :=
  ⟨fun j ↦ gamma * sigmaHatW j, fun j ↦ mul_pos hγ (hσ j), fun _ ↦ le_rfl⟩

/-- Set of empirical diagonal variance matrices `\hat{\Sigma}_w \succeq 0` satisfying
Assumption `\ref{assum:ab_st}`: every `0 \preceq \Sigma_w \preceq \gamma \hat{\Sigma}_w` is
realized as the second-moment matrix `\mathbb{E}_{\mathbb{P}_w}[w w^\top]` of some probability
distribution `\mathbb{P}_w` on `\mathbb{R}^q`. -/
def RealizableEmpiricalCovSet (q : ℕ) (gamma : ℝ) : Set (Fin q → ℝ) :=
  {sigmaHatW | (Matrix.diagonal sigmaHatW).PosSemidef ∧
    ∀ σw : Fin q → ℝ, (∀ j, 0 ≤ σw j) →
      (gamma • Matrix.diagonal sigmaHatW - Matrix.diagonal σw).PosSemidef →
      ∃ μ : Measure (Fin q → ℝ), IsProbabilityMeasure μ ∧
        (∀ j : Fin q, MemLp (fun w : Fin q → ℝ ↦ w j) 2 μ) ∧
        (∀ j : Fin q, ∫ w : Fin q → ℝ, w j ∂μ = 0) ∧
        (∀ j l : Fin q, j ≠ l → ∫ w : Fin q → ℝ, w j * w l ∂μ = 0) ∧
        (∀ j : Fin q, ∫ w : Fin q → ℝ, (w j) ^ 2 ∂μ = σw j)}

/-- Assumption 2 (`\ref{assum:ab_st}`): nonemptiness of `RealizableEmpiricalCovSet q gamma`. -/
def AssumptionABST (q : ℕ) (gamma : ℝ) : Prop :=
  (RealizableEmpiricalCovSet q gamma).Nonempty

lemma assumptionABST_def (q : ℕ) (gamma : ℝ) :
    AssumptionABST q gamma ↔ (RealizableEmpiricalCovSet q gamma).Nonempty := .rfl

private lemma integrable_sum_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (p : ι → α) (f : α → ℝ) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine Integrable.add_measure ?_ (ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne

private lemma integral_sum_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (p : ι → α) (f : α → ℝ) :
    (∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (p i))) =
      ∑ i ∈ s, c i * f (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : Integrable f (ENNReal.ofReal (c a) • Measure.dirac (p a)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    have h2 : Integrable f (∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (p i)) :=
      integrable_sum_dirac s c (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)) p f
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (hc a (Finset.mem_insert_self a s)), smul_eq_mul,
      ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)]

/-- Constructive discrete realization of any nonnegative diagonal variance vector `σw : Fin q → ℝ`
by a zero-mean uncorrelated Borel probability measure on `Fin q → ℝ`. -/
theorem exists_zeroMean_measure_with_variances (q : ℕ) (σw : Fin q → ℝ)
    (hσ : ∀ j, 0 ≤ σw j) :
    ∃ μ : Measure (Fin q → ℝ), IsProbabilityMeasure μ ∧
      (∀ j : Fin q, MemLp (fun w : Fin q → ℝ ↦ w j) 2 μ) ∧
      (∀ j : Fin q, ∫ w : Fin q → ℝ, w j ∂μ = 0) ∧
      (∀ j l : Fin q, j ≠ l → ∫ w : Fin q → ℝ, w j * w l ∂μ = 0) ∧
      (∀ j : Fin q, ∫ w : Fin q → ℝ, (w j) ^ 2 ∂μ = σw j) := by
  rcases q with _ | q
  · refine ⟨Measure.dirac 0, inferInstance, ?_, ?_, ?_, ?_⟩ <;> intro j <;> exact j.elim0
  · let n : ℕ := q + 1
    let wgt : ℝ := 1 / (2 * n : ℝ)
    have hwgt_nonneg : 0 ≤ wgt := by positivity
    let pts : Fin n × Bool → (Fin n → ℝ) := fun jb k ↦
      if k = jb.1 then (if jb.2 then Real.sqrt (n * σw jb.1) else -Real.sqrt (n * σw jb.1))
      else 0
    let μ : Measure (Fin n → ℝ) :=
      ∑ jb : Fin n × Bool, ENNReal.ofReal wgt • Measure.dirac (pts jb)
    have hprob : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      have huniv : μ Set.univ = ∑ _jb : Fin n × Bool, ENNReal.ofReal wgt := by
        simp [μ]
      rw [huniv, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
        ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (n : ℝ) * 2 * wgt = 1 := by
        dsimp only [wgt]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
        field_simp
      rw [h1, ENNReal.ofReal_one]
    have hL2 : ∀ j : Fin n, MemLp (fun w : Fin n → ℝ ↦ w j) 2 μ := by
      intro j
      have hmeas : Measurable (fun w : Fin n → ℝ ↦ w j) := measurable_pi_apply j
      rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
      exact integrable_sum_dirac Finset.univ (fun _ ↦ wgt) (fun _ _ ↦ hwgt_nonneg) pts
        (fun w ↦ (w j) ^ 2)
    have hmean : ∀ j : Fin n, ∫ w : Fin n → ℝ, w j ∂μ = 0 := by
      intro j
      rw [integral_sum_dirac Finset.univ (fun _ ↦ wgt) (fun _ _ ↦ hwgt_nonneg) pts _]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp [pts]
      · intro k _ hkj
        simp [pts, hkj.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have huncorr : ∀ j l : Fin n, j ≠ l → ∫ w : Fin n → ℝ, w j * w l ∂μ = 0 := by
      intro j l hjl
      rw [integral_sum_dirac Finset.univ (fun _ ↦ wgt) (fun _ _ ↦ hwgt_nonneg) pts _]
      refine Finset.sum_eq_zero fun ⟨k, b⟩ _ ↦ ?_
      dsimp only [pts]
      by_cases hjk : j = k
      · subst hjk
        simp [hjl.symm]
      · simp [hjk]
    have hvar : ∀ j : Fin n, ∫ w : Fin n → ℝ, (w j) ^ 2 ∂μ = σw j := by
      intro j
      rw [integral_sum_dirac Finset.univ (fun _ ↦ wgt) (fun _ _ ↦ hwgt_nonneg) pts _]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp only [pts, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true, even_two, Even.neg_pow]
        rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (hσ j))]
        dsimp only [wgt]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
        field_simp
        ring
      · intro k _ hkj
        simp [pts, hkj.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    exact ⟨μ, hprob, hL2, hmean, huncorr, hvar⟩

/-- Every nonnegative diagonal covariance vector `sigmaHatW : Fin q → ℝ` belongs to
`RealizableEmpiricalCovSet q gamma`. -/
theorem realizableEmpiricalCovSet_eq_nonneg (q : ℕ) (gamma : ℝ) :
    RealizableEmpiricalCovSet q gamma = {sigmaHatW | ∀ j : Fin q, 0 ≤ sigmaHatW j} := by
  ext sigmaHatW
  rw [RealizableEmpiricalCovSet, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    Matrix.posSemidef_diagonal_iff]
  refine ⟨fun h ↦ h.1, fun h0 ↦ ⟨h0, fun σw hσ _ ↦ ?_⟩⟩
  exact exists_zeroMean_measure_with_variances q σw hσ

/-- Assumption `\ref{assum:ab_st}` holds unconditionally for all `q : ℕ` and `gamma : ℝ`
(witnessed by `sigmaHatW = 1`, which also satisfies `diag(sigmaHatW) ≻ 0`). -/
theorem assumptionABST_nonempty (q : ℕ) (gamma : ℝ) : AssumptionABST q gamma := by
  rw [assumptionABST_def, realizableEmpiricalCovSet_eq_nonneg]
  exact ⟨fun _ ↦ 1, fun _ ↦ zero_le_one⟩

end AmbiguityAndAssumption

/-! ### Repaired Covariance LMIs (`\eqref{eq:st_cov_m1}`–`\eqref{eq:st_cov_m2}`) and Errata -/

section CovarianceLMIs

/-- Tail block index type `(Fin d × (Unit ⊕ Fin q)) ⊕ Fin q` for the repaired covariance update
LMI `\eqref{eq:st_cov_m1}`: one `Fin d` block for `A Σ_t^x + B U_t`, `q` blocks of size `Fin d`
for `√(σ_{w,j}) (C_j Σ_t^x + D_j U_t)`, and `q` scalar blocks `1` for
`√(σ_{w,j}) (C_j μ_{x_t} + D_j \bar{u}_t)`. -/
abbrev CovUpdateTailIdx (d q : ℕ) : Type := Fin d × (Unit ⊕ Fin q) ⊕ Fin q

/-- Top-right off-diagonal block `B_t` of the repaired covariance update LMI
`\eqref{eq:st_cov_m1}`. -/
noncomputable def covUpdateTopRight {d m q : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (Sx : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin m) (Fin d) ℝ)
    (mu : Fin d → ℝ) (uBar : Fin m → ℝ) (σw : Fin q → ℝ) :
    Matrix (Fin d) (CovUpdateTailIdx d q) ℝ :=
  Matrix.of fun i idx ↦ match idx with
    | Sum.inl (r, Sum.inl ()) => (dyn.A * Sx + dyn.B * U) i r
    | Sum.inl (r, Sum.inr j) => Real.sqrt (σw j) * (dyn.C j * Sx + dyn.D j * U) i r
    | Sum.inr j => Real.sqrt (σw j) * (dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar) i

/-- Bottom-right block-diagonal matrix `diag(Σ_t^x, (Σ_t^x)_{j=1}^q, I_q)` of the repaired
covariance update LMI `\eqref{eq:st_cov_m1}`. -/
def covUpdateDiag {d q : ℕ} (Sx : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (CovUpdateTailIdx d q) (CovUpdateTailIdx d q) ℝ :=
  Matrix.fromBlocks (Matrix.blockDiagonal (fun _ : Unit ⊕ Fin q ↦ Sx)) 0 0 1

/-- Repaired symmetric block LMI `\eqref{eq:st_cov_m1}` for the state covariance recursion at
step `t ≥ 1`. -/
noncomputable def covUpdateLMI {d m q : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (Snext Sx : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin m) (Fin d) ℝ)
    (mu : Fin d → ℝ) (uBar : Fin m → ℝ) (σw : Fin q → ℝ) :
    Matrix (Fin d ⊕ CovUpdateTailIdx d q) (Fin d ⊕ CovUpdateTailIdx d q) ℝ :=
  let B := covUpdateTopRight dyn Sx U mu uBar σw
  Matrix.fromBlocks Snext B Bᵀ (covUpdateDiag Sx)

lemma covUpdateLMI_def {d m q : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (Snext Sx : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin m) (Fin d) ℝ)
    (mu : Fin d → ℝ) (uBar : Fin m → ℝ) (σw : Fin q → ℝ) :
    covUpdateLMI dyn Snext Sx U mu uBar σw =
      let B := covUpdateTopRight dyn Sx U mu uBar σw
      Matrix.fromBlocks Snext B Bᵀ (covUpdateDiag Sx) := rfl

/-- Exact Schur-complement equivalence for the repaired covariance update LMI
`\eqref{eq:st_cov_m1}`: `covUpdateLMI dyn Snext Sx U mu uBar σw ≻ 0` holds iff `Sx ≻ 0` and
`Snext - ((A + B K) Sx (A + B K)ᵀ + ∑ j, σ_{w,j} Cbar_j Sx⁻¹ Cbar_jᵀ + ∑ j, σ_{w,j} dbar_j dbar_jᵀ)`
is positive definite. -/
theorem posDef_covUpdateLMI_iff {d m q : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    {Snext Sx : Matrix (Fin d) (Fin d) ℝ} (hSxSymm : Sx.IsSymm)
    (U : Matrix (Fin m) (Fin d) ℝ) (mu : Fin d → ℝ) (uBar : Fin m → ℝ)
    {σw : Fin q → ℝ} (hσ : ∀ j, 0 ≤ σw j) :
    (covUpdateLMI dyn Snext Sx U mu uBar σw).PosDef ↔
      Sx.PosDef ∧
      let K := U * Sx⁻¹
      let Abar := dyn.A + dyn.B * K
      let Cbar := fun j ↦ dyn.C j * Sx + dyn.D j * U
      let Dbar := fun j ↦ dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar
      (Snext - (Abar * Sx * Abarᵀ +
        (∑ j : Fin q, σw j • (Cbar j * Sx⁻¹ * (Cbar j)ᵀ)) +
        ∑ j : Fin q, σw j • Matrix.vecMulVec (Dbar j) (Dbar j))).PosDef := by
  dsimp only [covUpdateLMI]
  set B := covUpdateTopRight dyn Sx U mu uBar σw
  by_cases hSxPD : Sx.PosDef
  · have hD11 : (Matrix.blockDiagonal (fun _ : Unit ⊕ Fin q ↦ Sx)).PosDef :=
      (posDef_blockDiagonal_iff _).mpr fun _ ↦ hSxPD
    have hD22 : (1 : Matrix (Fin q) (Fin q) ℝ).PosDef := Matrix.PosDef.one
    have hDiag : (covUpdateDiag (q := q) Sx).PosDef :=
      posDef_fromBlocks_diag.mpr ⟨hD11, hD22⟩
    have hDiagUnit : IsUnit (covUpdateDiag (q := q) Sx) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hDiag.det_pos.ne'.isUnit
    let _ : Invertible (covUpdateDiag (q := q) Sx) := hDiagUnit.invertible
    rw [posDef_fromBlocks₂₂ Snext B hDiag]
    have hSxUnit : IsUnit Sx.det := hSxPD.det_pos.ne'.isUnit
    have hD11Unit : IsUnit (Matrix.blockDiagonal (fun _ : Unit ⊕ Fin q ↦ Sx)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hD11.det_pos.ne'.isUnit
    have hD22Unit : IsUnit (1 : Matrix (Fin q) (Fin q) ℝ) := isUnit_one
    have hinvD : (covUpdateDiag (q := q) Sx)⁻¹ =
        Matrix.fromBlocks (Matrix.blockDiagonal (fun _ : Unit ⊕ Fin q ↦ Sx⁻¹)) 0 0 1 := by
      dsimp only [covUpdateDiag]
      rw [Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff
          (Matrix.blockDiagonal (fun _ : Unit ⊕ Fin q ↦ Sx)) 0 (1 : Matrix (Fin q) (Fin q) ℝ)
          (iff_of_true hD11Unit hD22Unit),
        inv_blockDiagonal _ (fun _ ↦ hSxUnit), inv_one, Matrix.mul_zero, Matrix.zero_mul,
        neg_zero]
    have hK_mul : U * Sx⁻¹ * Sx = U := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Sx hSxUnit, Matrix.mul_one]
    have hM0 : dyn.A * Sx + dyn.B * U = (dyn.A + dyn.B * (U * Sx⁻¹)) * Sx := by
      rw [Matrix.add_mul, Matrix.mul_assoc, hK_mul]
    have hA_term : (dyn.A * Sx + dyn.B * U) * Sx⁻¹ * (dyn.A * Sx + dyn.B * U)ᵀ =
        (dyn.A + dyn.B * (U * Sx⁻¹)) * Sx * (dyn.A + dyn.B * (U * Sx⁻¹))ᵀ := by
      rw [hM0, Matrix.transpose_mul, hSxSymm]
      calc ((dyn.A + dyn.B * (U * Sx⁻¹)) * Sx) * Sx⁻¹ *
            (Sx * (dyn.A + dyn.B * (U * Sx⁻¹))ᵀ)
        _ = (dyn.A + dyn.B * (U * Sx⁻¹)) * (Sx * Sx⁻¹) *
              (Sx * (dyn.A + dyn.B * (U * Sx⁻¹))ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = (dyn.A + dyn.B * (U * Sx⁻¹)) * (Sx * (dyn.A + dyn.B * (U * Sx⁻¹))ᵀ) := by
            rw [Matrix.mul_nonsing_inv Sx hSxUnit, Matrix.mul_one]
        _ = (dyn.A + dyn.B * (U * Sx⁻¹)) * Sx * (dyn.A + dyn.B * (U * Sx⁻¹))ᵀ := by
            rw [Matrix.mul_assoc]
    have hschur : B * (covUpdateDiag (q := q) Sx)⁻¹ * Bᵀ =
        (dyn.A + dyn.B * (U * Sx⁻¹)) * Sx * (dyn.A + dyn.B * (U * Sx⁻¹))ᵀ +
        (∑ j : Fin q, σw j • ((dyn.C j * Sx + dyn.D j * U) * Sx⁻¹ *
          (dyn.C j * Sx + dyn.D j * U)ᵀ)) +
        ∑ j : Fin q, σw j • Matrix.vecMulVec (dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar)
          (dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar) := by
      rw [Matrix.mul_assoc]
      ext i k
      rw [hinvD]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Fintype.sum_sum_type]
      have hleft_sum : ∑ x : Fin d × (Unit ⊕ Fin q), B i (Sum.inl x) *
          ∑ y : CovUpdateTailIdx d q,
            (Matrix.fromBlocks (Matrix.blockDiagonal (fun _ : Unit ⊕ Fin q ↦ Sx⁻¹)) 0 0
              (1 : Matrix (Fin q) (Fin q) ℝ)) (Sum.inl x) y * B k y =
          ((dyn.A + dyn.B * (U * Sx⁻¹)) * Sx * (dyn.A + dyn.B * (U * Sx⁻¹))ᵀ) i k +
          ∑ j : Fin q, σw j * ((dyn.C j * Sx + dyn.D j * U) * Sx⁻¹ *
            (dyn.C j * Sx + dyn.D j * U)ᵀ) i k := by
        simp_rw [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Fintype.sum_prod_type_right]
        simp_rw [Fintype.sum_prod_type_right]
        rw [Fintype.sum_sum_type, Fintype.sum_unique]
        congr 1
        · rw [← hA_term]
          simp only [B, covUpdateTopRight, Matrix.of_apply, Matrix.blockDiagonal_apply,
            Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fintype.sum_unique,
            ↓reduceIte, reduceCtorEq, zero_mul, Finset.sum_const_zero, add_zero]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hleft_j : ∑ r : Fin d,
              Real.sqrt (σw j) * (dyn.C j * Sx + dyn.D j * U) i r *
                ∑ y : Unit ⊕ Fin q, ∑ s : Fin d,
                  (if (Sum.inr j : Unit ⊕ Fin q) = y then Sx⁻¹ r s else 0) *
                    B k (Sum.inl (s, y)) =
              ∑ r : Fin d, ∑ s : Fin d,
                σw j * ((dyn.C j * Sx + dyn.D j * U) i r * Sx⁻¹ r s *
                  (dyn.C j * Sx + dyn.D j * U) k s) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Fintype.sum_sum_type]
            simp only [reduceCtorEq, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
            rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte, Finset.mul_sum, B, covUpdateTopRight, Matrix.of_apply]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              have hsq : Real.sqrt (σw j) * Real.sqrt (σw j) = σw j :=
                Real.mul_self_sqrt (hσ j)
              calc Real.sqrt (σw j) * (dyn.C j * Sx + dyn.D j * U) i r *
                    (Sx⁻¹ r s * (Real.sqrt (σw j) * (dyn.C j * Sx + dyn.D j * U) k s))
                _ = (Real.sqrt (σw j) * Real.sqrt (σw j)) *
                      ((dyn.C j * Sx + dyn.D j * U) i r * Sx⁻¹ r s *
                        (dyn.C j * Sx + dyn.D j * U) k s) := by ring
                _ = σw j * ((dyn.C j * Sx + dyn.D j * U) i r * Sx⁻¹ r s *
                      (dyn.C j * Sx + dyn.D j * U) k s) := by rw [hsq]
            · intro j' _ hj'
              simp [hj'.symm]
            · intro hj; exact False.elim (hj (Finset.mem_univ j))
          have hBi : ∀ r : Fin d, B i (Sum.inl (r, Sum.inr j)) =
              Real.sqrt (σw j) * (dyn.C j * Sx + dyn.D j * U) i r := fun _ ↦ rfl
          have hblk : ∀ (r s : Fin d) (y : Unit ⊕ Fin q),
              (Matrix.blockDiagonal (fun _ : Unit ⊕ Fin q ↦ Sx⁻¹)) (r, Sum.inr j) (s, y) =
                if (Sum.inr j : Unit ⊕ Fin q) = y then Sx⁻¹ r s else 0 := by
            intro r s y
            simp only [Matrix.blockDiagonal_apply]
          conv_lhs =>
            arg 2; ext r
            rw [hBi r]
            arg 2; arg 2; ext y; arg 2; ext s
            rw [hblk r s y]
          rw [hleft_j]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
      have hright_sum : ∑ x : Fin q, B i (Sum.inr x) *
          ∑ y : CovUpdateTailIdx d q,
            (Matrix.fromBlocks (Matrix.blockDiagonal (fun _ : Unit ⊕ Fin q ↦ Sx⁻¹)) 0 0
              (1 : Matrix (Fin q) (Fin q) ℝ)) (Sum.inr x) y * B k y =
          ∑ j : Fin q, σw j * ((dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar) i *
            (dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar) k) := by
        simp_rw [Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp only [Matrix.one_apply_eq, one_mul, B, covUpdateTopRight, Matrix.of_apply]
          have hsq : Real.sqrt (σw j) * Real.sqrt (σw j) = σw j :=
            Real.mul_self_sqrt (hσ j)
          calc Real.sqrt (σw j) * (dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar) i *
                (Real.sqrt (σw j) * (dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar) k)
            _ = (Real.sqrt (σw j) * Real.sqrt (σw j)) *
                  ((dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar) i *
                    (dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar) k) := by ring
            _ = σw j * ((dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar) i *
                  (dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar) k) := by rw [hsq]
        · intro j' _ hj'
          simp [Matrix.one_apply_ne hj'.symm]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      rw [hleft_sum, hright_sum]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply]
    rw [hschur]
    exact ⟨fun h ↦ ⟨hSxPD, h⟩, fun h ↦ h.2⟩
  · refine ⟨fun hFull ↦ False.elim (hSxPD ?_), fun h ↦ False.elim (hSxPD h.1)⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hSxSymm) fun x hx ↦ ?_
    let u : Fin d × (Unit ⊕ Fin q) → ℝ :=
      fun p ↦ if p.2 = Sum.inl () then x p.1 else 0
    let w : CovUpdateTailIdx d q → ℝ := u ⊕ᵥ 0
    let z : Fin d ⊕ CovUpdateTailIdx d q → ℝ := 0 ⊕ᵥ w
    have hz : z ≠ 0 := by
      intro hz0
      apply hx
      ext i
      have hi := congrFun hz0 (Sum.inr (Sum.inl (i, Sum.inl ())))
      simpa [z, w, u] using hi
    have hp := hFull.dotProduct_mulVec_pos hz
    have hquad : star z ⬝ᵥ ((Matrix.fromBlocks Snext B Bᵀ (covUpdateDiag Sx)) *ᵥ z) =
        star x ⬝ᵥ (Sx *ᵥ x) := by
      have hz_mul : (Matrix.fromBlocks Snext B Bᵀ (covUpdateDiag Sx)) *ᵥ z =
          (B *ᵥ w) ⊕ᵥ (covUpdateDiag Sx *ᵥ w) := by
        simp [z, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
      have hw_mul : covUpdateDiag Sx *ᵥ w =
          (Matrix.blockDiagonal (fun _ : Unit ⊕ Fin q ↦ Sx) *ᵥ u) ⊕ᵥ (0 : Fin q → ℝ) := by
        simp [w, covUpdateDiag, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
      simp only [star_trivial] at hp ⊢
      rw [hz_mul]
      simp only [z, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      rw [hw_mul]
      simp only [w, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
      simp only [dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply, u]
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (Sum.inl ())]
      · simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (Sum.inl ())]
        · simp
        · intro a _ ha
          simp [ha]
        · intro ha; exact False.elim (ha (Finset.mem_univ _))
      · intro a _ ha
        simp [ha]
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    rwa [hquad] at hp

/-- Top-right off-diagonal block of the repaired initial covariance LMI `\eqref{eq:st_cov_m2}`:
`[\sqrt{\sigma_{w,j}} (C_j x_0 + D_j u_0)]_{j=1}^q \in \mathbb{R}^{d \times q}`. -/
noncomputable def covInitTopRight {d m q : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (x₀ : Fin d → ℝ) (u₀ : Fin m → ℝ) (σw : Fin q → ℝ) :
    Matrix (Fin d) (Fin q) ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (σw j) * (dyn.C j *ᵥ x₀ + dyn.D j *ᵥ u₀) i

/-- Repaired symmetric block LMI `\eqref{eq:st_cov_m2}` for `t = 0`:
`fromBlocks Σ_1^x B_0 B_0ᵀ I_q ≻ 0`. -/
noncomputable def covInitLMI {d m q : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (S1 : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (u₀ : Fin m → ℝ)
    (σw : Fin q → ℝ) :
    Matrix (Fin d ⊕ Fin q) (Fin d ⊕ Fin q) ℝ :=
  let B := covInitTopRight dyn x₀ u₀ σw
  Matrix.fromBlocks S1 B Bᵀ 1

lemma covInitLMI_def {d m q : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (S1 : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (u₀ : Fin m → ℝ)
    (σw : Fin q → ℝ) :
    covInitLMI dyn S1 x₀ u₀ σw =
      let B := covInitTopRight dyn x₀ u₀ σw
      Matrix.fromBlocks S1 B Bᵀ 1 := rfl

/-- Exact Schur-complement equivalence for `\eqref{eq:st_cov_m2}`:
`covInitLMI dyn S1 x₀ u₀ σw ≻ 0` holds iff
`S1 ≻ ∑ j : Fin q, σ_{w,j} • vecMulVec (C_j x₀ + D_j u₀) (C_j x₀ + D_j u₀)`. -/
theorem posDef_covInitLMI_iff {d m q : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (S1 : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (u₀ : Fin m → ℝ)
    {σw : Fin q → ℝ} (hσ : ∀ j, 0 ≤ σw j) :
    (covInitLMI dyn S1 x₀ u₀ σw).PosDef ↔
      let Dbar := fun j ↦ dyn.C j *ᵥ x₀ + dyn.D j *ᵥ u₀
      (S1 - ∑ j : Fin q, σw j • Matrix.vecMulVec (Dbar j) (Dbar j)).PosDef := by
  dsimp only [covInitLMI]
  set B := covInitTopRight dyn x₀ u₀ σw
  have hOne : (1 : Matrix (Fin q) (Fin q) ℝ).PosDef := Matrix.PosDef.one
  let _ : Invertible (1 : Matrix (Fin q) (Fin q) ℝ) := invertibleOne
  rw [posDef_fromBlocks₂₂ S1 B hOne]
  suffices hschur : B * (1 : Matrix (Fin q) (Fin q) ℝ)⁻¹ * Bᵀ =
      ∑ j : Fin q, σw j • Matrix.vecMulVec (dyn.C j *ᵥ x₀ + dyn.D j *ᵥ u₀)
        (dyn.C j *ᵥ x₀ + dyn.D j *ᵥ u₀) by
    rw [hschur]
  ext i k
  rw [inv_one, Matrix.mul_one]
  simp only [B, covInitTopRight, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : Real.sqrt (σw j) * Real.sqrt (σw j) = σw j := Real.mul_self_sqrt (hσ j)
  calc Real.sqrt (σw j) * (dyn.C j *ᵥ x₀ + dyn.D j *ᵥ u₀) i *
        (Real.sqrt (σw j) * (dyn.C j *ᵥ x₀ + dyn.D j *ᵥ u₀) k)
    _ = (Real.sqrt (σw j) * Real.sqrt (σw j)) *
          ((dyn.C j *ᵥ x₀ + dyn.D j *ᵥ u₀) i * (dyn.C j *ᵥ x₀ + dyn.D j *ᵥ u₀) k) := by ring
    _ = σw j * ((dyn.C j *ᵥ x₀ + dyn.D j *ᵥ u₀) i *
          (dyn.C j *ᵥ x₀ + dyn.D j *ᵥ u₀) k) := by rw [hsq]

/-- Literal 4-block matrix printed in `\eqref{eq:st_cov_m1}` (`Main_Results.tex`, lines 90–97) in
the scalar state dimension `d = 1` (where `\bar{d}_{j,t} \in \mathbb{R}^1` has `1 × 1` matrix
shape), collapsing the `q` sum terms into a single `d × d` block and placing `\bar{A}_t^\top` in
block `(2, 1)`. -/
noncomputable def literalCovUpdateLMI1D {m q : ℕ} (dyn : MultiplicativeNoiseDynamics 1 m q)
    (Snext Sx : Matrix (Fin 1) (Fin 1) ℝ) (K : Matrix (Fin m) (Fin 1) ℝ)
    (U : Matrix (Fin m) (Fin 1) ℝ) (mu : Fin 1 → ℝ) (uBar : Fin m → ℝ)
    (σw : Fin q → ℝ) :
    Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  let Abar := dyn.A + dyn.B * K
  let Csum : Matrix (Fin 1) (Fin 1) ℝ :=
    ∑ j : Fin q, Real.sqrt (σw j) • (dyn.C j * Sx + dyn.D j * U)
  let Dsum : Matrix (Fin 1) (Fin 1) ℝ :=
    Matrix.of fun _ _ ↦ ∑ j : Fin q, Real.sqrt (σw j) * (dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar) 0
  Matrix.fromBlocks
    (Matrix.fromBlocks Snext Abar Abarᵀ Sx)
    (Matrix.fromBlocks Csum Dsum 0 0)
    (Matrix.fromBlocks Csumᵀ 0 Dsumᵀ 0)
    (Matrix.fromBlocks Sx 0 0 Sx)

/-- **Erratum Counterexample for `\eqref{eq:st_cov_m1}` (`Main_Results.tex`, lines 90–97)**:
On a `d = 1, m = 1, q = 2` multiplicative-noise system with `A = 1, B = 0, C₀ = 1, C₁ = -1,
D = 0, σw = (1, 1), Sx = 2, Snext = 2, K = 0, U = 0, mu = 0, uBar = 0`, the literal collapsed
block matrix `literalCovUpdateLMI1D` is positive definite (because `Abarᵀ = 1` gives `2 - 1/2 > 0`
and `√1 C₀ Sx + √1 C₁ Sx = 2 - 2 = 0`), whereas the true covariance update `\eqref{eq:st_cov}`
yields `Σ_{t+1}^x = 1·2·1 + 1·4·(1/2) + 1·4·(1/2) = 6 > 2 = Snext`, so `Snext - Σ_{t+1}^x` is
negative definite (`-4 < 0`) and `covUpdateLMI` is NOT positive definite. -/
theorem literal_covUpdateLMI_not_equiv_cov_update :
    let dyn : MultiplicativeNoiseDynamics 1 1 2 :=
      { A := 1, B := 0, C := fun j ↦ if j = 0 then 1 else -1, D := fun _ ↦ 0 }
    let Sx : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let Snext : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let σw : Fin 2 → ℝ := fun _ ↦ 1
    (literalCovUpdateLMI1D dyn Snext Sx 0 0 0 0 σw).PosDef ∧
      ¬ (covUpdateLMI dyn Snext Sx 0 0 0 σw).PosDef := by
  intro dyn Sx Snext σw
  have hSxSymm : Sx.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  refine ⟨?_, ?_⟩
  · have hHerm : (literalCovUpdateLMI1D dyn Snext Sx 0 0 0 0 σw).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext i j
      rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
        fin_cases i <;> fin_cases j <;>
        simp [literalCovUpdateLMI1D, dyn, Sx, Snext, σw, Fin.sum_univ_two]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun z hz ↦ ?_
    set x₀ : ℝ := z (Sum.inl (Sum.inl 0))
    set x₁ : ℝ := z (Sum.inl (Sum.inr 0))
    set x₂ : ℝ := z (Sum.inr (Sum.inl 0))
    set x₃ : ℝ := z (Sum.inr (Sum.inr 0))
    have hne : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0 := by
      by_contra! hall
      apply hz
      ext p
      rcases p with (i | i) | (i | i) <;> fin_cases i <;> tauto
    have hquad : star z ⬝ᵥ ((literalCovUpdateLMI1D dyn Snext Sx 0 0 0 0 σw) *ᵥ z) =
        2 * x₀ ^ 2 + 2 * x₀ * x₁ + 2 * x₁ ^ 2 + 2 * x₂ ^ 2 + 2 * x₃ ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one]
      simp [literalCovUpdateLMI1D, dyn, Sx, Snext, σw, x₀, x₁, x₂, x₃, Fin.sum_univ_two]
      ring
    rw [hquad]
    have hpos : 0 < (x₀ + x₁) ^ 2 + x₀ ^ 2 + x₁ ^ 2 + 2 * x₂ ^ 2 + 2 * x₃ ^ 2 := by
      rcases hne with h | h | h | h
      · positivity
      · positivity
      · positivity
      · positivity
    linarith
  · rw [posDef_covUpdateLMI_iff dyn hSxSymm 0 0 0 (fun _ ↦ zero_le_one)]
    rintro ⟨_, hSchur⟩
    have h00 := hSchur.diag_pos (i := (0 : Fin 1))
    have hSxInv : Sx⁻¹ 0 0 = (1 / 2 : ℝ) := by
      have h1 : (Sx * Sx⁻¹) 0 0 = 1 := by
        rw [Matrix.mul_nonsing_inv Sx (by simp [Sx])]
        rfl
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Sx, Matrix.of_apply] at h1
      linarith
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_one, Fin.sum_univ_two, dyn, Sx, Snext, Matrix.of_apply,
      Matrix.one_apply_eq, Matrix.mulVec_zero, add_zero, zero_mul,
      mul_zero, mul_one, one_mul, ↓reduceIte] at h00
    rw [hSxInv] at h00
    norm_num at h00

/-- **Erratum Counterexample for `\eqref{eq:st_cov_m2}` (`Main_Results.tex`, lines 100–105)**:
In `\eqref{eq:st_cov_m2}`, leaving the noise channel index `j` unstacked over `I_d` fails to
capture all `q` multiplicative noise terms when `q = 2, d = 1`: checking only the `j = 0` block
allows `S1 = 1/2 > 0`, whereas the true initial covariance
`∑ j, σ_{w,j} \bar{d}_{j,0} \bar{d}_{j,0}ᵀ` equals `1`, violating `covInitLMI ≻ 0`. -/
theorem literal_covInitLMI_not_equiv_cov_init :
    let dyn : MultiplicativeNoiseDynamics 1 1 2 :=
      { A := 1, B := 0, C := fun j ↦ if j = 0 then 0 else 1, D := fun _ ↦ 0 }
    let S1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    let σw : Fin 2 → ℝ := fun _ ↦ 1
    (Matrix.fromBlocks S1
      (Matrix.of fun i (_ : Fin 1) ↦ Real.sqrt (σw 0) * (dyn.C 0 *ᵥ x₀ + dyn.D 0 *ᵥ 0) i)
      (Matrix.of fun i (_ : Fin 1) ↦ Real.sqrt (σw 0) * (dyn.C 0 *ᵥ x₀ + dyn.D 0 *ᵥ 0) i)ᵀ
      (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ∧
    ¬ (covInitLMI dyn S1 x₀ 0 σw).PosDef := by
  intro dyn S1 x₀ σw
  refine ⟨?_, ?_⟩
  · have hOne : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
    let _ : Invertible (1 : Matrix (Fin 1) (Fin 1) ℝ) := invertibleOne
    rw [posDef_fromBlocks₂₂ S1 _ hOne]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl))
      fun v hv ↦ ?_
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, inv_one, Fin.sum_univ_one,
      dyn, S1, x₀, σw, Matrix.of_apply, Matrix.zero_apply, Matrix.mulVec_zero, add_zero,
      ↓reduceIte, mul_zero, zero_mul, sub_zero]
    have hsq : 0 < v 0 * (1 / 2 * v 0) := by nlinarith [mul_self_pos.mpr hv0]
    exact hsq
  · rw [posDef_covInitLMI_iff dyn S1 x₀ 0 (fun _ ↦ zero_le_one)]
    intro hPD
    have h00 := hPD.diag_pos (i := (0 : Fin 1))
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    have hval : (S1 - ∑ j : Fin 2, σw j • Matrix.vecMulVec
        (dyn.C j *ᵥ x₀ + dyn.D j *ᵥ 0) (dyn.C j *ᵥ x₀ + dyn.D j *ᵥ 0)) 0 0 = -1 / 2 := by
      simp only [Matrix.sub_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.vecMulVec_apply, dyn, S1, x₀, σw, Matrix.of_apply,
        Matrix.mulVec_zero, add_zero, Matrix.mulVec_apply, Matrix.row_apply, dotProduct,
        Fin.sum_univ_one, ↓reduceIte, h10]
      norm_num
    dsimp only [σw] at h00
    linarith

end CovarianceLMIs

/-! ### Stage and Terminal Second-Moment LMIs (`\eqref{eq:const_1}`) -/

section MomentLMIs

/-- Expected second-moment upper bound matrix
`fromBlocks (S_x + μ μᵀ) (S_x Kᵀ + μ \bar{u}ᵀ) (K S_x + \bar{u} μᵀ) (K S_x Kᵀ + \bar{u} \bar{u}ᵀ)`
in block form on `Fin d ⊕ Fin m`. -/
def expectedStateActionUpper {d m : ℕ} (Sx : Matrix (Fin d) (Fin d) ℝ)
    (K : Matrix (Fin m) (Fin d) ℝ) (mu : Fin d → ℝ) (uBar : Fin m → ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks
    (Sx + Matrix.vecMulVec mu mu)
    (Sx * Kᵀ + Matrix.vecMulVec mu uBar)
    (K * Sx + Matrix.vecMulVec uBar mu)
    (K * Sx * Kᵀ + Matrix.vecMulVec uBar uBar)

lemma expectedStateActionUpper_def {d m : ℕ} (Sx : Matrix (Fin d) (Fin d) ℝ)
    (K : Matrix (Fin m) (Fin d) ℝ) (mu : Fin d → ℝ) (uBar : Fin m → ℝ) :
    expectedStateActionUpper Sx K mu uBar =
      Matrix.fromBlocks
        (Sx + Matrix.vecMulVec mu mu)
        (Sx * Kᵀ + Matrix.vecMulVec mu uBar)
        (K * Sx + Matrix.vecMulVec uBar mu)
        (K * Sx * Kᵀ + Matrix.vecMulVec uBar uBar) := rfl

/-- Top-right off-diagonal block of the stage second-moment LMI `\eqref{eq:const_1}`:
`fromBlocks S_x μ U \bar{u}`. -/
def stageMomentTopRight (d m : ℕ) (Sx : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) (mu : Fin d → ℝ) (uBar : Fin m → ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks Sx (Matrix.of fun i _ ↦ mu i) U (Matrix.of fun i _ ↦ uBar i)

/-- Bottom-right diagonal block `fromBlocks S_x 0 0 1` of the stage second-moment LMI
`\eqref{eq:const_1}`. -/
def stageMomentDiag (d : ℕ) (Sx : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks Sx 0 0 1

/-- Stage second-moment LMI `\eqref{eq:const_1}` (`Main_Results.tex`, lines 116–128):
`fromBlocks P B Bᵀ (fromBlocks Sx 0 0 1) ⪰ 0`. -/
def stageMomentLMI (d m : ℕ) (P : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ)
    (Sx : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin m) (Fin d) ℝ)
    (mu : Fin d → ℝ) (uBar : Fin m → ℝ) :
    Matrix ((Fin d ⊕ Fin m) ⊕ (Fin d ⊕ Unit)) ((Fin d ⊕ Fin m) ⊕ (Fin d ⊕ Unit)) ℝ :=
  let B := stageMomentTopRight d m Sx U mu uBar
  Matrix.fromBlocks P B Bᵀ (stageMomentDiag d Sx)

lemma stageMomentLMI_def (d m : ℕ) (P : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ)
    (Sx : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin m) (Fin d) ℝ)
    (mu : Fin d → ℝ) (uBar : Fin m → ℝ) :
    stageMomentLMI d m P Sx U mu uBar =
      let B := stageMomentTopRight d m Sx U mu uBar
      Matrix.fromBlocks P B Bᵀ (stageMomentDiag d Sx) := rfl

/-- Exact Schur-complement equivalence for `\eqref{eq:const_1}` when `Sx ≻ 0`:
`stageMomentLMI d m P Sx U mu uBar ⪰ 0 ↔ P ⪰ expectedStateActionUpper Sx (U * Sx⁻¹) mu uBar`. -/
theorem posSemidef_stageMomentLMI_of_posDef {d m : ℕ}
    (P : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ)
    {Sx : Matrix (Fin d) (Fin d) ℝ} (hSxSymm : Sx.IsSymm) (hSxPD : Sx.PosDef)
    (U : Matrix (Fin m) (Fin d) ℝ) (mu : Fin d → ℝ) (uBar : Fin m → ℝ) :
    (stageMomentLMI d m P Sx U mu uBar).PosSemidef ↔
      (P - expectedStateActionUpper Sx (U * Sx⁻¹) mu uBar).PosSemidef := by
  dsimp only [stageMomentLMI]
  set B := stageMomentTopRight d m Sx U mu uBar
  have hOne : (1 : Matrix Unit Unit ℝ).PosDef := Matrix.PosDef.one
  have hDiag : (stageMomentDiag d Sx).PosDef :=
    posDef_fromBlocks_diag.mpr ⟨hSxPD, hOne⟩
  have hDiagUnit : IsUnit (stageMomentDiag d Sx) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hDiag.det_pos.ne'.isUnit
  let _ : Invertible (stageMomentDiag d Sx) := hDiagUnit.invertible
  have hBH : Bᴴ = Bᵀ := rfl
  have hschur_psd := Matrix.PosDef.fromBlocks₂₂ P B hDiag
  rw [hBH] at hschur_psd
  rw [hschur_psd]
  suffices heq : B * (stageMomentDiag d Sx)⁻¹ * Bᵀ =
      expectedStateActionUpper Sx (U * Sx⁻¹) mu uBar by
    rw [heq]
  have hSxUnit : IsUnit Sx.det := hSxPD.det_pos.ne'.isUnit
  have hSxMatUnit : IsUnit Sx := (Matrix.isUnit_iff_isUnit_det _).mpr hSxUnit
  have hOneUnit : IsUnit (1 : Matrix Unit Unit ℝ) := isUnit_one
  have hinvD : (stageMomentDiag d Sx)⁻¹ = Matrix.fromBlocks Sx⁻¹ 0 0 1 := by
    rw [stageMomentDiag,
      Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff Sx 0 1 (iff_of_true hSxMatUnit hOneUnit),
      inv_one, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  have hK_mul : U * Sx⁻¹ * Sx = U := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Sx hSxUnit, Matrix.mul_one]
  have hSx_KT : Sx * (U * Sx⁻¹)ᵀ = Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSxSymm.eq,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Sx hSxUnit, Matrix.one_mul]
  have hKSxKT : (U * Sx⁻¹) * Sx * (U * Sx⁻¹)ᵀ = U * Sx⁻¹ * Uᵀ := by
    rw [hK_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSxSymm.eq,
      ← Matrix.mul_assoc]
  rw [hinvD]
  dsimp only [B, stageMomentTopRight, expectedStateActionUpper]
  set muV : Matrix (Fin d) Unit ℝ := Matrix.of fun i _ ↦ mu i
  set uV : Matrix (Fin m) Unit ℝ := Matrix.of fun i _ ↦ uBar i
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
    rw [hSxSymm.eq, Matrix.mul_nonsing_inv Sx hSxUnit, Matrix.one_mul]
    ext i j
    simp [muV, Matrix.mul_apply, Matrix.vecMulVec_apply]
  · simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
    rw [Matrix.mul_nonsing_inv Sx hSxUnit, Matrix.one_mul, ← hSx_KT]
    ext i j
    simp [muV, uV, Matrix.mul_apply, Matrix.vecMulVec_apply]
  · simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
    rw [hSxSymm.eq, Matrix.mul_assoc, Matrix.nonsing_inv_mul Sx hSxUnit, Matrix.mul_one]
    ext i j
    simp [uV, muV, Matrix.mul_apply, Matrix.vecMulVec_apply]
  · simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
    rw [← hKSxKT]
    ext i j
    simp [uV, Matrix.mul_apply, Matrix.vecMulVec_apply]

private lemma elim_dotProduct_elim {α β : Type*} [Fintype α] [Fintype β]
    (u u' : α → ℝ) (v v' : β → ℝ) :
    (u ⊕ᵥ v) ⬝ᵥ (u' ⊕ᵥ v') = u ⬝ᵥ u' + v ⬝ᵥ v' := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma elim_add_elim {α β : Type*} (u₁ u₂ : α → ℝ) (v₁ v₂ : β → ℝ) :
    (u₁ ⊕ᵥ v₁) + (u₂ ⊕ᵥ v₂) = (u₁ + u₂) ⊕ᵥ (v₁ + v₂) := by
  ext x; rcases x with _ | _ <;> rfl

/-- Initial-stage (`t = 0`) equivalence for `\eqref{eq:const_1}` when `Σ_0^x = 0` and `U_0 = 0`:
`stageMomentLMI d m P 0 0 mu uBar ⪰ 0 ↔ P ⪰ expectedStateActionUpper 0 0 mu uBar`. -/
theorem posSemidef_stageMomentLMI_zero {d m : ℕ}
    (P : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ)
    (mu : Fin d → ℝ) (uBar : Fin m → ℝ) :
    (stageMomentLMI d m P 0 0 mu uBar).PosSemidef ↔
      (P - expectedStateActionUpper 0 0 mu uBar).PosSemidef := by
  let v : (Fin d ⊕ Fin m) → ℝ := Sum.elim mu uBar
  let B₁ : Matrix (Fin d ⊕ Fin m) Unit ℝ := Matrix.of fun i _ ↦ v i
  have hOne : (1 : Matrix Unit Unit ℝ).PosDef := Matrix.PosDef.one
  let _ : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  have h1 : (Matrix.fromBlocks P B₁ B₁ᵀ 1).PosSemidef ↔
      (P - B₁ * (1 : Matrix Unit Unit ℝ)⁻¹ * B₁ᵀ).PosSemidef :=
    Matrix.PosDef.fromBlocks₂₂ P B₁ hOne
  have hB₁_eq : B₁ * (1 : Matrix Unit Unit ℝ)⁻¹ * B₁ᵀ = expectedStateActionUpper 0 0 mu uBar := by
    rw [inv_one, Matrix.mul_one]
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    rcases i with i | i <;> rcases j with j | j
    · change v (Sum.inl i) * v (Sum.inl j) =
        (0 + Matrix.vecMulVec mu mu) i j
      simp [v, Matrix.vecMulVec_apply]
    · change v (Sum.inl i) * v (Sum.inr j) =
        ((0 : Matrix (Fin d) (Fin d) ℝ) * (0 : Matrix (Fin m) (Fin d) ℝ)ᵀ +
          Matrix.vecMulVec mu uBar) i j
      simp [v, Matrix.vecMulVec_apply]
    · change v (Sum.inr i) * v (Sum.inl j) =
        ((0 : Matrix (Fin m) (Fin d) ℝ) * (0 : Matrix (Fin d) (Fin d) ℝ) +
          Matrix.vecMulVec uBar mu) i j
      simp [v, Matrix.vecMulVec_apply]
    · change v (Sum.inr i) * v (Sum.inr j) =
        ((0 : Matrix (Fin m) (Fin d) ℝ) * (0 : Matrix (Fin d) (Fin d) ℝ) *
          (0 : Matrix (Fin m) (Fin d) ℝ)ᵀ + Matrix.vecMulVec uBar uBar) i j
      simp [v, Matrix.vecMulVec_apply]
  rw [hB₁_eq] at h1
  refine Iff.trans ?_ h1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (stageMomentLMI d m P 0 0 mu uBar).IsHermitian ↔
      (Matrix.fromBlocks P B₁ B₁ᵀ 1).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.isHermitian_iff_isSymm]
    dsimp only [stageMomentLMI, stageMomentTopRight, stageMomentDiag]
    rw [Matrix.isSymm_fromBlocks_iff, Matrix.isSymm_fromBlocks_iff, Matrix.isSymm_fromBlocks_iff]
    simp [Matrix.isSymm_zero, Matrix.isSymm_one]
  rw [hHerm]
  have hquad : ∀ (a : Fin d ⊕ Fin m → ℝ) (b : Fin d → ℝ) (c : Unit → ℝ),
      star (a ⊕ᵥ (b ⊕ᵥ c)) ⬝ᵥ ((stageMomentLMI d m P 0 0 mu uBar) *ᵥ (a ⊕ᵥ (b ⊕ᵥ c))) =
        star (a ⊕ᵥ c) ⬝ᵥ ((Matrix.fromBlocks P B₁ B₁ᵀ 1) *ᵥ (a ⊕ᵥ c)) := by
    intro a b c
    dsimp only [stageMomentLMI, stageMomentTopRight, stageMomentDiag]
    have htop : (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) (Matrix.of fun i _ ↦ mu i)
        (0 : Matrix (Fin m) (Fin d) ℝ) (Matrix.of fun i _ ↦ uBar i)) *ᵥ (b ⊕ᵥ c) =
        B₁ *ᵥ c := by
      rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add, zero_add]
      ext x
      rcases x with i | i <;> simp [B₁, v, Matrix.mulVec, dotProduct]
    have hbot : (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) (Matrix.of fun i _ ↦ mu i)
        (0 : Matrix (Fin m) (Fin d) ℝ) (Matrix.of fun i _ ↦ uBar i))ᵀ *ᵥ a =
        (0 : Fin d → ℝ) ⊕ᵥ (B₁ᵀ *ᵥ a) := by
      simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_mulVec,
        Matrix.zero_mulVec, add_zero]
      ext x
      rcases x with i | u
      · rfl
      · cases u
        simp only [Sum.elim_inr, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, B₁, v]
        rfl
    have hdiag : (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0
        (1 : Matrix Unit Unit ℝ)) *ᵥ (b ⊕ᵥ c) = (0 : Fin d → ℝ) ⊕ᵥ (1 *ᵥ c) := by
      rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.zero_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add, zero_add]
    have hmul_lhs : (Matrix.fromBlocks P
        (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) (Matrix.of fun i _ ↦ mu i)
          (0 : Matrix (Fin m) (Fin d) ℝ) (Matrix.of fun i _ ↦ uBar i))
        (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) (Matrix.of fun i _ ↦ mu i)
          (0 : Matrix (Fin m) (Fin d) ℝ) (Matrix.of fun i _ ↦ uBar i))ᵀ
        (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0
          (1 : Matrix Unit Unit ℝ))) *ᵥ (a ⊕ᵥ (b ⊕ᵥ c)) =
        (P *ᵥ a + B₁ *ᵥ c) ⊕ᵥ ((0 : Fin d → ℝ) ⊕ᵥ (B₁ᵀ *ᵥ a + 1 *ᵥ c)) := by
      rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        htop, hbot, hdiag]
      congr 1
      rw [elim_add_elim, zero_add]
    have hmul_rhs : (Matrix.fromBlocks P B₁ B₁ᵀ 1) *ᵥ (a ⊕ᵥ c) =
        (P *ᵥ a + B₁ *ᵥ c) ⊕ᵥ (B₁ᵀ *ᵥ a + 1 *ᵥ c) := by
      rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [hmul_lhs, hmul_rhs]
    simp only [star_trivial]
    rw [elim_dotProduct_elim, elim_dotProduct_elim, elim_dotProduct_elim, dotProduct_zero, zero_add]
  refine and_congr_right fun _ ↦ ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · set a : Fin d ⊕ Fin m → ℝ := z ∘ Sum.inl
    set c : Unit → ℝ := z ∘ Sum.inr
    have hz_eq : z = a ⊕ᵥ c := (Sum.elim_comp_inl_inr z).symm
    rw [hz_eq, ← hquad a 0 c]
    exact h (a ⊕ᵥ ((0 : Fin d → ℝ) ⊕ᵥ c))
  · set a : Fin d ⊕ Fin m → ℝ := z ∘ Sum.inl
    set b : Fin d → ℝ := (z ∘ Sum.inr) ∘ Sum.inl
    set c : Unit → ℝ := (z ∘ Sum.inr) ∘ Sum.inr
    have hz_eq : z = a ⊕ᵥ (b ⊕ᵥ c) := by
      ext s
      rcases s with i | (j | u) <;> rfl
    rw [hz_eq, hquad a b c]
    exact h (a ⊕ᵥ c)

/-- Terminal second-moment LMI `\eqref{eq:const_1}` (`Main_Results.tex`, lines 128–131):
`fromBlocks (P_N^x - Σ_N^x) μ_N μ_Nᵀ 1 ⪰ 0`. -/
def terminalMomentLMI (d : ℕ) (PNx SNx : Matrix (Fin d) (Fin d) ℝ) (muN : Fin d → ℝ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  let B : Matrix (Fin d) Unit ℝ := Matrix.of fun i _ ↦ muN i
  Matrix.fromBlocks (PNx - SNx) B Bᵀ 1

lemma terminalMomentLMI_def (d : ℕ) (PNx SNx : Matrix (Fin d) (Fin d) ℝ) (muN : Fin d → ℝ) :
    terminalMomentLMI d PNx SNx muN =
      let B : Matrix (Fin d) Unit ℝ := Matrix.of fun i _ ↦ muN i
      Matrix.fromBlocks (PNx - SNx) B Bᵀ 1 := rfl

/-- Exact Schur-complement equivalence for the terminal second-moment LMI `\eqref{eq:const_1}`:
`terminalMomentLMI d PNx SNx muN ⪰ 0 ↔ PNx ⪰ SNx + vecMulVec muN muN`. -/
theorem posSemidef_terminalMomentLMI_iff {d : ℕ}
    (PNx SNx : Matrix (Fin d) (Fin d) ℝ) (muN : Fin d → ℝ) :
    (terminalMomentLMI d PNx SNx muN).PosSemidef ↔
      (PNx - (SNx + Matrix.vecMulVec muN muN)).PosSemidef := by
  dsimp only [terminalMomentLMI]
  set B : Matrix (Fin d) Unit ℝ := Matrix.of fun i _ ↦ muN i
  have hOne : (1 : Matrix Unit Unit ℝ).PosDef := Matrix.PosDef.one
  let _ : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  have hschur := Matrix.PosDef.fromBlocks₂₂ (PNx - SNx) B hOne
  have hBH : Bᴴ = Bᵀ := rfl
  rw [hBH] at hschur
  rw [hschur]
  suffices heq : PNx - SNx - B * (1 : Matrix Unit Unit ℝ)⁻¹ * Bᵀ =
      PNx - (SNx + Matrix.vecMulVec muN muN) by
    rw [heq]
  rw [inv_one, Matrix.mul_one]
  ext i j
  simp [B, Matrix.mul_apply, Matrix.vecMulVec_apply]
  ring

end MomentLMIs

end Papers.arxiv_2408_15193
