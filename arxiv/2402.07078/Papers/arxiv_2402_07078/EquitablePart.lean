module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiranmoy Pal, Sarojini Mohapatra, "Quantum
   pair state transfer on isomorphic branches", arXiv:2402.07078,
   https://arxiv.org/abs/2402.07078, DOI: https://doi.org/10.1016/j.laa.2026.03.026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2402_07078.Basic

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Equitable Partitions and Symmetrized Quotient Intertwining

This module formalizes normalized characteristic matrices of equitable partitions on weighted
graphs, the quantum walk intertwining identity `U_A(t) C = C U_{A_\Pi}(t)`, eigenvector lifting,
agreement with the unsigned quotient formula `\sqrt{c_{jk} c_{kj}}` for nonnegative weights, and
a negative-weight counterexample to the unsigned formula from Section 2.2 of
Hiranmoy Pal and Sarojini Mohapatra, *Quantum pair state transfer on isomorphic branches*
(`arXiv:2402.07078`), proved under standard Lean axioms.

## Main declarations

- **Characteristic matrix**: `equitableCharMatrix`, `equitableCharMatrix_def`,
  `equitableCharMatrix_apply`, `equitableCharMatrix_mulVec_apply`,
  `transpose_equitableCharMatrix_mul_self`.
- **Quotient intertwining & eigenvectors**: `mul_equitableCharMatrix`,
  `quantumWalk_mul_equitableCharMatrix`, `equitableQuotient_eigenvector_iff`.
- **Nonnegative agreement & negative-weight counterexample**:
  `symmetrizedEquitableQuotient_eq_sqrt_mul_of_nonneg`,
  `ep1_unsigned_quotient_counterexample`.

## Source correspondence

Corresponds to `QPST_on_isomrphic_branches.tex`, Section 2.2
(`\label{ep1}`, Proposition 2, lines 183–194):
- `equitableCharMatrix` and `transpose_equitableCharMatrix_mul_self` formalize the normalized
  characteristic matrix `\mathcal{C}` and `\mathcal{C}^T \mathcal{C} = I`.
- `mul_equitableCharMatrix`, `quantumWalk_mul_equitableCharMatrix`, and
  `equitableQuotient_eigenvector_iff` formalize Proposition 2.
- `symmetrizedEquitableQuotient_eq_sqrt_mul_of_nonneg` and
  `ep1_unsigned_quotient_counterexample` formalize the exact nonnegative equivalence and
  negative-weight counterexample to `(A_\Pi)_{j,k} = \sqrt{c_{jk} c_{kj}}`.

## Formalization notes

In Section 2.2 (`\label{ep1}`, lines 186–190), defining `(A_\Pi)_{j,k} = \sqrt{c_{jk} c_{kj}}`
for general real symmetric weights drops signs on negative weights and refutes `A C = C A_\Pi`
(`ep1_unsigned_quotient_counterexample`). Using `Matrix.symmetrizedEquitableQuotient`
establishes `mul_equitableCharMatrix` for all real weights and matches `\sqrt{c_{jk} c_{kj}}` for
nonnegative quotient entries (`symmetrizedEquitableQuotient_eq_sqrt_mul_of_nonneg`). See
`Papers/arxiv_2402_07078/README.md` (`## Formalization Notes`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2402_07078

/-! ### Equitable Partitions, Characteristic Matrix Intertwining, and Counterexample Witness -/

section EquitablePartition

variable {V K : Type*} [Fintype V] [DecidableEq K]

/-- Normalized characteristic matrix `\mathcal{C}` of a vertex partition `π : V → K`. -/
noncomputable def equitableCharMatrix (π : V → K) : Matrix V K ℝ :=
  Matrix.of fun u j ↦
    if π u = j then 1 / Real.sqrt ((Finset.univ.filter (fun v : V ↦ π v = j)).card : ℝ) else 0

theorem equitableCharMatrix_def (π : V → K) :
    equitableCharMatrix π = Matrix.of fun u j ↦
      if π u = j then 1 / Real.sqrt ((Finset.univ.filter (fun v : V ↦ π v = j)).card : ℝ)
      else 0 := by rfl

@[simp, grind =]
theorem equitableCharMatrix_apply (π : V → K) (u : V) (j : K) :
    equitableCharMatrix π u j =
      if π u = j then 1 / Real.sqrt ((Finset.univ.filter (fun v : V ↦ π v = j)).card : ℝ)
      else 0 := by rfl

@[simp]
theorem equitableCharMatrix_mulVec_apply [Fintype K] (π : V → K) (v : K → ℝ) (u : V) :
    (equitableCharMatrix π *ᵥ v) u =
      v (π u) / Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = π u)).card : ℝ) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (π u)]
  · simp [inv_mul_eq_div]
  · intro j _ hj; simp [Ne.symm hj]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Orthonormality `(equitableCharMatrix π)ᵀ * equitableCharMatrix π = 1` for surjective `π`. -/
theorem transpose_equitableCharMatrix_mul_self {π : V → K} (hπ : Function.Surjective π) :
    (equitableCharMatrix π)ᵀ * equitableCharMatrix π = 1 := by
  ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hjk : j = k
  · subst hjk; obtain ⟨u₀, rfl⟩ := hπ j
    let c : ℝ := ((Finset.univ.filter (fun v : V ↦ π v = π u₀)).card : ℝ)
    have hc_pos : 0 < c := Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, rfl⟩⟩)
    have hterm (u : V) : (equitableCharMatrix π)ᵀ (π u₀) u * equitableCharMatrix π u (π u₀) =
        if π u = π u₀ then (1 / Real.sqrt c) ^ 2 else 0 := by
      simp only [Matrix.transpose_apply, equitableCharMatrix_apply]
      by_cases hu : π u = π u₀
      · simp only [hu, ↓reduceIte]; change (1 / Real.sqrt c) * (1 / Real.sqrt c) = _; ring
      · simp [hu]
    simp only [↓reduceIte, hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change c * (1 / Real.sqrt c) ^ 2 = 1
    rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt hc_pos), mul_inv_cancel₀ hc_pos.ne']
  · simp only [hjk, ↓reduceIte]; refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp only [Matrix.transpose_apply, equitableCharMatrix_apply]
    by_cases huj : π u = j <;> simp [huj, hjk]

/-- Equitable partition characteristic matrix intertwining `A * C = C * A_\Pi`. -/
theorem mul_equitableCharMatrix [Fintype K] {π : V → K} (hπ : Function.Surjective π)
    {M : Matrix K K ℝ} {A : Matrix V V ℝ} (h : Matrix.IsEquitablePartition π M A) :
    A * equitableCharMatrix π =
      equitableCharMatrix π * Matrix.symmetrizedEquitableQuotient π M := by
  ext u k
  let c : K → ℝ := fun j ↦ ((Finset.univ.filter (fun v : V ↦ π v = j)).card : ℝ)
  have hc_pos (j : K) : 0 < c j := let ⟨v, hv⟩ := hπ j
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩)
  have hlhs : (A * equitableCharMatrix π) u k = M (π u) k / Real.sqrt (c k) := by
    rw [Matrix.mul_apply]
    have hterm (v : V) : A u v * equitableCharMatrix π v k =
        if π v = k then A u v * (1 / Real.sqrt (c k)) else 0 := by
      simp only [equitableCharMatrix_apply]
      by_cases hv : π v = k <;> simp only [hv, ↓reduceIte, mul_zero]; rfl
    simp_rw [hterm, ← Finset.sum_filter, ← Finset.sum_mul, h u k, mul_one_div]
  have hrhs : (equitableCharMatrix π * Matrix.symmetrizedEquitableQuotient π M) u k =
      M (π u) k / Real.sqrt (c k) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π u)]
    · simp only [equitableCharMatrix_apply, ↓reduceIte, Matrix.symmetrizedEquitableQuotient_apply]
      change (1 / Real.sqrt (c (π u))) * (Real.sqrt (c (π u)) * M (π u) k / Real.sqrt (c k)) = _
      have hs : Real.sqrt (c (π u)) ≠ 0 := (Real.sqrt_pos.mpr (hc_pos (π u))).ne'
      field_simp [hs]
    · intro j _ hj; simp [equitableCharMatrix_apply, Ne.symm hj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hlhs, hrhs]

/-- Quantum walk intertwining
`A.quantumWalk t * C = C * (Matrix.symmetrizedEquitableQuotient π M).quantumWalk t` along
surjective equitable `π`. -/
theorem quantumWalk_mul_equitableCharMatrix [DecidableEq V] [Fintype K] {π : V → K}
    (hπ : Function.Surjective π) {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) (t : ℝ) :
    A.quantumWalk t * (equitableCharMatrix π).map Complex.ofRealHom =
      (equitableCharMatrix π).map Complex.ofRealHom *
        (Matrix.symmetrizedEquitableQuotient π M).quantumWalk t := by
  rw [Matrix.quantumWalk_def, Matrix.quantumWalk_def]
  let C : Matrix V K ℂ := (equitableCharMatrix π).map Complex.ofRealHom
  let B₁ : Matrix V V ℂ := (Complex.I * (t : ℂ)) • A.map Complex.ofRealHom
  let B₂ : Matrix K K ℂ :=
    (Complex.I * (t : ℂ)) • (Matrix.symmetrizedEquitableQuotient π M).map Complex.ofRealHom
  have hbase : B₁ * C = C * B₂ := by
    have hm := congrArg (Matrix.map · Complex.ofRealHom) (mul_equitableCharMatrix hπ h)
    rw [Matrix.map_mul, Matrix.map_mul] at hm
    simp only [B₁, B₂, C, Matrix.smul_mul, Matrix.mul_smul, hm]
  have hpow (n : ℕ) : B₁ ^ n * C = C * B₂ ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, hbase, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  open scoped Matrix.Norms.Operator in
  have hs₁ : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • B₁ ^ n) (NormedSpace.exp B₁) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B₁
  open scoped Matrix.Norms.Operator in
  have hs₂ : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • B₂ ^ n) (NormedSpace.exp B₂) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B₂
  let f₁ : Matrix V V ℂ →+ Matrix V K ℂ :=
    { toFun := (· * C), map_zero' := Matrix.zero_mul C, map_add' := fun X Y ↦ Matrix.add_mul X Y C }
  let f₂ : Matrix K K ℂ →+ Matrix V K ℂ :=
    { toFun := (C * ·), map_zero' := Matrix.mul_zero C, map_add' := Matrix.mul_add C }
  have hm₁ := hs₁.map f₁ (Continuous.matrix_mul continuous_id continuous_const)
  have hm₂ := hs₂.map f₂ (Continuous.matrix_mul continuous_const continuous_id)
  have hfn : (f₁ ∘ fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • B₁ ^ n) =
      (f₂ ∘ fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • B₂ ^ n) := funext fun n ↦ by
    change (((n.factorial : ℂ)⁻¹) • B₁ ^ n) * C = C * (((n.factorial : ℂ)⁻¹) • B₂ ^ n)
    rw [Matrix.smul_mul, Matrix.mul_smul, hpow n]
  rw [hfn] at hm₁; exact hm₁.unique hm₂

/-- Equitable quotient eigenvector correspondence for surjective `π`. -/
theorem equitableQuotient_eigenvector_iff [Fintype K] {π : V → K} (hπ : Function.Surjective π)
    {M : Matrix K K ℝ} {A : Matrix V V ℝ} (h : Matrix.IsEquitablePartition π M A)
    (v : K → ℝ) (μ : ℝ) :
    (v ≠ 0 ∧ Matrix.symmetrizedEquitableQuotient π M *ᵥ v = μ • v) ↔
      (equitableCharMatrix π *ᵥ v ≠ 0 ∧
        A *ᵥ (equitableCharMatrix π *ᵥ v) = μ • (equitableCharMatrix π *ᵥ v)) := by
  have hinj : Function.Injective (equitableCharMatrix π *ᵥ ·) := fun x y hxy ↦ by
    have hmul := congrArg ((equitableCharMatrix π)ᵀ *ᵥ ·) hxy
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, transpose_equitableCharMatrix_mul_self hπ,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  refine and_congr ⟨fun hv h0 ↦ hv (hinj (by simpa using h0)), fun hCv hv ↦ hCv (by simp [hv])⟩
    ⟨fun heig ↦ ?_, fun heig ↦ hinj ?_⟩
  · rw [Matrix.mulVec_mulVec, mul_equitableCharMatrix hπ h, ← Matrix.mulVec_mulVec, heig,
      Matrix.mulVec_smul]
  · dsimp only
    rw [Matrix.mulVec_smul, ← heig, Matrix.mulVec_mulVec, ← mul_equitableCharMatrix hπ h,
      Matrix.mulVec_mulVec]

/-- Agreement `Matrix.symmetrizedEquitableQuotient π M j k = √(M j k * M k j)` when `A` is
symmetric, `π` is surjective, and `M` is entrywise nonnegative. -/
theorem symmetrizedEquitableQuotient_eq_sqrt_mul_of_nonneg {π : V → K}
    (hπ : Function.Surjective π) {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) (hA : A.IsSymm) (hM : ∀ j k : K, 0 ≤ M j k)
    (j k : K) : Matrix.symmetrizedEquitableQuotient π M j k = Real.sqrt (M j k * M k j) := by
  let cj : ℝ := ((Finset.univ.filter (fun v : V ↦ π v = j)).card : ℝ)
  let ck : ℝ := ((Finset.univ.filter (fun v : V ↦ π v = k)).card : ℝ)
  obtain ⟨uj, huj⟩ := hπ j; obtain ⟨uk, huk⟩ := hπ k
  have hcj_pos : 0 < cj := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨uj, Finset.mem_filter.mpr ⟨Finset.mem_univ uj, huj⟩⟩)
  have hck_pos : 0 < ck := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨uk, Finset.mem_filter.mpr ⟨Finset.mem_univ uk, huk⟩⟩)
  have hbal : cj * M j k = ck * M k j := by
    have hsum (x y : K) :
        ∑ u ∈ Finset.univ.filter (fun v : V ↦ π v = x),
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = y), A u v =
          ((Finset.univ.filter (fun v : V ↦ π v = x)).card : ℝ) * M x y := by
      rw [Finset.sum_congr rfl fun u hu ↦ by rw [h u y, (Finset.mem_filter.mp hu).2],
        Finset.sum_const, nsmul_eq_mul]
    change _ * M j k = _ * M k j
    rw [← hsum j k, Finset.sum_comm (f := fun u v ↦ A u v),
      Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ hA.apply v u, hsum k j]
  rw [Matrix.symmetrizedEquitableQuotient_apply]
  change Real.sqrt cj * M j k / Real.sqrt ck = Real.sqrt (M j k * M k j)
  have hlhs_nn : 0 ≤ Real.sqrt cj * M j k / Real.sqrt ck :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg cj) (hM j k)) (Real.sqrt_nonneg ck)
  rw [← sq_eq_sq₀ hlhs_nn (Real.sqrt_nonneg _), div_pow, mul_pow, Real.sq_sqrt (le_of_lt hcj_pos),
    Real.sq_sqrt (le_of_lt hck_pos), Real.sq_sqrt (mul_nonneg (hM j k) (hM k j))]
  calc cj * M j k ^ 2 / ck = (cj * M j k) * M j k / ck := by ring
    _ = (ck * M k j) * M j k / ck := by rw [hbal]
    _ = M j k * M k j := by field_simp [hck_pos.ne']

/-- Negative-weight counterexample showing that `\sqrt{M_{jk} M_{kj}}` fails `A * C = C * A_\Pi`
on a `2 × 2` real symmetric matrix with edge weight `-1`. -/
theorem ep1_unsigned_quotient_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1
    A.IsSymm ∧ Matrix.IsEquitablePartition (id : Fin 2 → Fin 2) A A ∧
      Function.Surjective (id : Fin 2 → Fin 2) ∧
      A * equitableCharMatrix (id : Fin 2 → Fin 2) ≠
        equitableCharMatrix (id : Fin 2 → Fin 2) *
          Matrix.of (fun j k : Fin 2 ↦ Real.sqrt (A j k * A k j)) := by
  intro A; refine ⟨?_, ?_, Function.surjective_id, ?_⟩
  · ext i j; by_cases hij : i = j <;> simp [A, hij, eq_comm]
  · intro i b
    have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ id j = b) = {b} := by ext j; simp
    rw [hfilt, Finset.sum_singleton]; rfl
  · intro heq
    have hC : equitableCharMatrix (id : Fin 2 → Fin 2) = 1 := by
      ext u j
      have hfilt : Finset.univ.filter (fun v : Fin 2 ↦ v = j) = {j} := by ext v; simp
      by_cases huj : u = j <;> simp [equitableCharMatrix_apply, Matrix.one_apply, hfilt, huj]
    rw [hC, Matrix.mul_one, Matrix.one_mul] at heq
    have h01 := congrFun (congrFun heq 0) 1; simp [A] at h01; norm_num at h01

end EquitablePartition

end Papers.arxiv_2402_07078
