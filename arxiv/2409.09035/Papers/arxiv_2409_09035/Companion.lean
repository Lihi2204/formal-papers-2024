module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oskar Kędzierski, "The Reverse Order Law and the Riccati Equation", arXiv:2409.09035 (v1),
https://arxiv.org/abs/2409.09035. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2409.09035/README.md. -/

public import PaperLib.Analysis.Matrix.PseudoinverseProjectors

/-!
# Riccati Companion Matrix, Periodicity, and Diagonalizability

Formalizes Sections 1 and 3 (first part) of Oskar Kędzierski, *The Reverse Order Law and the
Riccati Equation* (`arXiv:2409.09035v1`, <https://arxiv.org/abs/2409.09035>):

1. **Riccati companion block matrix and power periodicity** (`introduction.tex:11-12`):
   `riccatiCompanion`, `riccatiCompanion_def`, `riccatiCompanion_apply`,
   `riccatiCompanion_mulVec`, and `riccati_pow_periodicity` showing
   `(X * W) ^ N * Wᴴ * (W * X) ^ N = Wᴴ` for every `N : ℕ`.
2. **Nonzero eigenpairs of the Riccati companion matrix** (`prelim.tex:1-14`):
   `riccatiCompanion_nonzero_eigenpair_sq` and `riccatiCompanion_nonzero_eigenpair`.
3. **Kernel and diagonalizability** (`\label{lem:diagonalizability}`, `prelim.tex:50-58`):
   `ker_riccatiCompanion_eq`, `riccatiCompanionEigenvec`, `riccatiCompanionEigenbasis`, and
   `iSup_eigenspace_riccatiCompanion_eq_top`.

## Source correspondence

- `introduction.tex`:
  - `introduction.tex:11-12`: `riccati_pow_periodicity`.
- `prelim.tex`:
  - `prelim.tex:1-14`: `riccatiCompanion`, `riccatiCompanion_nonzero_eigenpair_sq`,
    `riccatiCompanion_nonzero_eigenpair`.
  - `\label{lem:diagonalizability}` (`prelim.tex:50-58`): `ker_riccatiCompanion_eq`,
    `riccatiCompanionEigenbasis`, `iSup_eigenspace_riccatiCompanion_eq_top`.
-/

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace Papers.arxiv_2409_09035

/-! ### 1. Riccati Companion Matrix and Power Periodicity -/

section CompanionAndPeriodicity

variable {𝕜 m n : Type*} [Semiring 𝕜] [Star 𝕜] [Fintype m] [Fintype n]

/-- The `(m + n) × (m + n)` block companion matrix `[[0, W * Wᴴ * W], [Wᴴ, 0]]` associated with
`W : Matrix m n 𝕜`. -/
def riccatiCompanion (W : Matrix m n 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
  Matrix.fromBlocks 0 (W * Wᴴ * W) Wᴴ 0

/-- Definitional expansion of `Matrix.riccatiCompanion`. -/
theorem riccatiCompanion_def (W : Matrix m n 𝕜) :
    (riccatiCompanion W) = Matrix.fromBlocks 0 (W * Wᴴ * W) Wᴴ 0 := rfl

/-- Entrywise evaluation of `Matrix.riccatiCompanion`. -/
@[simp, grind =]
theorem riccatiCompanion_apply (W : Matrix m n 𝕜) (i j : m ⊕ n) :
    (riccatiCompanion W) i j =
      Matrix.fromBlocks (0 : Matrix m m 𝕜) (W * Wᴴ * W) Wᴴ (0 : Matrix n n 𝕜) i j := rfl

/-- Block action of `(riccatiCompanion W)` on a split vector `w : m ⊕ n → 𝕜`. -/
theorem riccatiCompanion_mulVec (W : Matrix m n 𝕜) (w : m ⊕ n → 𝕜) :
    (riccatiCompanion W) *ᵥ w =
      Sum.elim ((W * Wᴴ * W) *ᵥ fun j ↦ w (Sum.inr j)) (Wᴴ *ᵥ fun i ↦ w (Sum.inl i)) := by
  rw [riccatiCompanion_def, fromBlocks_mulVec, zero_mulVec, zero_add, zero_mulVec, add_zero]
  rfl

/-- Iterated power periodicity for any solution `X` of the algebraic Riccati equation
`X * W * Wᴴ * W * X = Wᴴ`: `(X * W) ^ N * Wᴴ * (W * X) ^ N = Wᴴ` for every `N : ℕ`. -/
theorem riccati_pow_periodicity [DecidableEq m] [DecidableEq n]
    {W : Matrix m n 𝕜} {X : Matrix n m 𝕜} (hric : X * W * Wᴴ * W * X = Wᴴ) :
    ∀ N : ℕ, (X * W) ^ N * Wᴴ * (W * X) ^ N = Wᴴ := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      calc (X * W) ^ (N + 1) * Wᴴ * (W * X) ^ (N + 1)
          = ((X * W) ^ N * (X * W)) * Wᴴ * ((W * X) * (W * X) ^ N) := by
              rw [pow_succ, pow_succ']
        _ = (X * W) ^ N * (X * W * Wᴴ * W * X) * (W * X) ^ N := by simp only [Matrix.mul_assoc]
        _ = (X * W) ^ N * Wᴴ * (W * X) ^ N := by rw [hric]
        _ = Wᴴ := ih

end CompanionAndPeriodicity

/-! ### 2. Nonzero Eigenpairs of `riccatiCompanion` -/

section NonzeroEigenpairs

/-- Any nonzero eigenpair `(μ, w)` of `(riccatiCompanion W)` with `μ ≠ 0` splits as `w = [u; w₂]`
satisfying `(W * Wᴴ * W) *ᵥ w₂ = μ • u`, `Wᴴ *ᵥ u = μ • w₂`, `u ≠ 0`, and
`(W * Wᴴ) *ᵥ ((W * Wᴴ) *ᵥ u) = (μ ^ 2) • u`. -/
theorem riccatiCompanion_nonzero_eigenpair_sq {𝕜 m n : Type*} [Field 𝕜] [Star 𝕜]
    [Fintype m] [Fintype n] {W : Matrix m n 𝕜} {w : m ⊕ n → 𝕜} {μ : 𝕜}
    (hw : (riccatiCompanion W) *ᵥ w = μ • w) (hw0 : w ≠ 0) (hμ : μ ≠ 0) :
    let u : m → 𝕜 := fun i ↦ w (Sum.inl i)
    let w₂ : n → 𝕜 := fun j ↦ w (Sum.inr j)
    (W * Wᴴ * W) *ᵥ w₂ = μ • u ∧
      Wᴴ *ᵥ u = μ • w₂ ∧
      u ≠ 0 ∧
      (W * Wᴴ) *ᵥ ((W * Wᴴ) *ᵥ u) = (μ ^ 2) • u := by
  intro u w₂
  have hblk : Sum.elim ((W * Wᴴ * W) *ᵥ w₂) (Wᴴ *ᵥ u) = Sum.elim (μ • u) (μ • w₂) := by
    rw [← riccatiCompanion_mulVec, hw]; ext (i | j) <;> rfl
  have h1 : (W * Wᴴ * W) *ᵥ w₂ = μ • u := by ext i; exact congrFun hblk (Sum.inl i)
  have h2 : Wᴴ *ᵥ u = μ • w₂ := by ext j; exact congrFun hblk (Sum.inr j)
  have hu0 : u ≠ 0 := fun hu ↦ by
    have hw2 : w₂ = 0 := (smul_eq_zero.mp (by rw [← h2, hu, mulVec_zero])).resolve_left hμ
    exact hw0 (by ext (i | j) <;> [exact congrFun hu i; exact congrFun hw2 j])
  have hsq : (W * Wᴴ) *ᵥ ((W * Wᴴ) *ᵥ u) = (μ ^ 2) • u := by
    calc (W * Wᴴ) *ᵥ ((W * Wᴴ) *ᵥ u)
        = (W * Wᴴ) *ᵥ (W *ᵥ (Wᴴ *ᵥ u)) := by rw [← mulVec_mulVec u W Wᴴ]
      _ = (W * Wᴴ) *ᵥ (W *ᵥ (μ • w₂)) := by rw [h2]
      _ = μ • ((W * Wᴴ * W) *ᵥ w₂) := by rw [mulVec_smul, mulVec_smul, mulVec_mulVec]
      _ = (μ ^ 2) • u := by rw [h1, smul_smul, sq]
  exact ⟨h1, h2, hu0, hsq⟩

/-- Any nonzero eigenpair `(μ, w)` of `(riccatiCompanion W)` with `μ ≠ 0` has eigenvalue `± σ_i ^ 2`
for some strictly positive singular value `D.σ i > 0`, with singular vector pair
`u = fun i ↦ w (Sum.inl i)` and `v = (μ / D.σ i) • (fun j ↦ w (Sum.inr j))`. -/
theorem riccatiCompanion_nonzero_eigenpair {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    {w : Fin m ⊕ Fin n → 𝕜} {μ : 𝕜}
    (hw : (riccatiCompanion W) *ᵥ w = μ • w) (hw0 : w ≠ 0) (hμ : μ ≠ 0) :
    let u : Fin m → 𝕜 := fun i ↦ w (Sum.inl i)
    let w₂ : Fin n → 𝕜 := fun j ↦ w (Sum.inr j)
    ∃ i : Fin (min m n), 0 < D.σ i ∧
      (μ = ((D.σ i ^ 2 : ℝ) : 𝕜) ∨ μ = -((D.σ i ^ 2 : ℝ) : 𝕜)) ∧
      (W * Wᴴ) *ᵥ u = ((D.σ i ^ 2 : ℝ) : 𝕜) • u ∧
      (Wᴴ * W) *ᵥ ((μ / (D.σ i : 𝕜)) • w₂) =
        ((D.σ i ^ 2 : ℝ) : 𝕜) • ((μ / (D.σ i : 𝕜)) • w₂) ∧
      Wᴴ *ᵥ u = (D.σ i : 𝕜) • ((μ / (D.σ i : 𝕜)) • w₂) ∧
      W *ᵥ ((μ / (D.σ i : 𝕜)) • w₂) = (D.σ i : 𝕜) • u := by
  classical
  intro u w₂
  obtain ⟨_, h2, hu0, hsq⟩ := riccatiCompanion_nonzero_eigenpair_sq hw hw0 hμ
  let dℝ : Fin m → ℝ := fun k ↦ if hk : k.1 < min m n then D.σ ⟨k.1, hk⟩ ^ 2 else 0
  let d : Fin m → 𝕜 := fun k ↦ (dℝ k : 𝕜)
  have hdℝ_nonneg : ∀ k, 0 ≤ dℝ k := fun k ↦ by dsimp only [dℝ]; split_ifs <;> positivity
  have hWW : W * Wᴴ = D.U * diagonal d * D.Uᴴ := by
    rw [hD.mul_conjTranspose_eq, D.sigmaMatrix_mul_conjTranspose_self]
    congr 1; congr 1; ext a b
    rw [diagonal_apply, diagonal_apply]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases ha : a.1 < min m n
      · dsimp only [d, dℝ]; rw [dite_eq_left ha, dite_eq_left ha]
      · dsimp only [d, dℝ]; rw [dite_eq_right ha, dite_eq_right ha, RCLike.ofReal_zero]
    · simp [hab]
  let y : Fin m → 𝕜 := D.Uᴴ *ᵥ u
  have hUy : D.U *ᵥ y = u := by rw [mulVec_mulVec, hD.mul_conjTranspose_left, one_mulVec]
  have hy0 : y ≠ 0 := fun hy ↦ hu0 (by change u = 0; rw [← hUy, hy, mulVec_zero])
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin m, y k₀ ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hy0 (funext hnone)
  have hWW_y : (W * Wᴴ) *ᵥ u = D.U *ᵥ (diagonal d *ᵥ y) := by
    rw [hWW, ← mulVec_mulVec, ← mulVec_mulVec]
  have hsq_diag : diagonal d *ᵥ (diagonal d *ᵥ y) = (μ ^ 2) • y := by
    have hUinj : Function.Injective (D.U *ᵥ ·) := fun x₁ x₂ hx ↦ by
      have := congrArg (D.Uᴴ *ᵥ ·) hx
      simpa only [mulVec_mulVec, hD.conjTranspose_mul_left, one_mulVec] using this
    apply hUinj
    calc D.U *ᵥ (diagonal d *ᵥ (diagonal d *ᵥ y))
        = D.U *ᵥ (diagonal d *ᵥ ((D.Uᴴ * D.U) *ᵥ (diagonal d *ᵥ y))) := by
            rw [hD.conjTranspose_mul_left, one_mulVec]
      _ = (D.U * diagonal d * D.Uᴴ) *ᵥ (D.U *ᵥ (diagonal d *ᵥ y)) := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (W * Wᴴ) *ᵥ ((W * Wᴴ) *ᵥ u) := by rw [← hWW, ← hWW_y]
      _ = (μ ^ 2) • (D.U *ᵥ y) := by rw [hsq, hUy]
      _ = D.U *ᵥ ((μ ^ 2) • y) := (D.U.mulVec_smul _ _).symm
  have hdk_sq : ∀ k : Fin m, y k ≠ 0 → d k ^ 2 = μ ^ 2 := fun k hk ↦ by
    have hcoord := congrFun hsq_diag k
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hcoord :
      (d k ^ 2 - μ ^ 2) * y k = 0)).resolve_right hk)
  have hk₀_sq : d k₀ ^ 2 = μ ^ 2 := hdk_sq k₀ hk₀
  have hdk₀_ne : d k₀ ≠ 0 := fun hd0 ↦
    hμ (eq_zero_of_pow_eq_zero (by rw [← hk₀_sq, hd0]; simp))
  have hk₀_min : k₀.1 < min m n := by
    by_contra hge
    exact hdk₀_ne (by dsimp only [d, dℝ]; rw [dite_eq_right hge, RCLike.ofReal_zero])
  let i : Fin (min m n) := ⟨k₀.1, hk₀_min⟩
  have hdi_eq : d k₀ = ((D.σ i ^ 2 : ℝ) : 𝕜) := by
    dsimp only [d, dℝ]; rw [dite_eq_left hk₀_min]
  have hσi_pos : 0 < D.σ i := lt_of_le_of_ne (hD.nonneg i) fun h0 ↦
    hdk₀_ne (by rw [hdi_eq, ← h0]; simp)
  have hμ_pm : μ = ((D.σ i ^ 2 : ℝ) : 𝕜) ∨ μ = -((D.σ i ^ 2 : ℝ) : 𝕜) := by
    rw [hdi_eq] at hk₀_sq; exact sq_eq_sq_iff_eq_or_eq_neg.mp hk₀_sq.symm
  have hdiag_y : diagonal d *ᵥ y = ((D.σ i ^ 2 : ℝ) : 𝕜) • y := by
    ext k; rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hyk : y k = 0
    · simp [hyk]
    · have hreal_sq : dℝ k ^ 2 = dℝ k₀ ^ 2 := RCLike.ofReal_injective (K := 𝕜)
        (by simpa [d, RCLike.ofReal_pow] using (hdk_sq k hyk).trans hk₀_sq.symm)
      have hreal_eq : dℝ k = dℝ k₀ := (sq_eq_sq₀ (hdℝ_nonneg k) (hdℝ_nonneg k₀)).mp hreal_sq
      rw [show d k = ((D.σ i ^ 2 : ℝ) : 𝕜) from
        (congrArg (fun r : ℝ ↦ (r : 𝕜)) hreal_eq).trans hdi_eq]
  have hWW_u : (W * Wᴴ) *ᵥ u = ((D.σ i ^ 2 : ℝ) : 𝕜) • u := by
    rw [hWW_y, hdiag_y, D.U.mulVec_smul, hUy]
  let σᵢ : 𝕜 := (D.σ i : 𝕜)
  have hσᵢ_ne : σᵢ ≠ 0 := by
    simpa only [σᵢ, ne_eq, RCLike.ofReal_eq_zero] using hσi_pos.ne'
  let v : Fin n → 𝕜 := (μ / σᵢ) • w₂
  have hWh_u : Wᴴ *ᵥ u = σᵢ • v := by
    rw [h2]; dsimp only [v]; rw [smul_smul, mul_div_cancel₀ _ hσᵢ_ne]
  have hW_v : W *ᵥ v = σᵢ • u := smul_right_injective (Fin m → 𝕜) hσᵢ_ne (by
    calc σᵢ • (W *ᵥ v) = (W * Wᴴ) *ᵥ u := by rw [← W.mulVec_smul, ← hWh_u, mulVec_mulVec]
      _ = σᵢ • (σᵢ • u) := by rw [hWW_u, smul_smul, ← sq, ← RCLike.ofReal_pow])
  have hWhW_v : (Wᴴ * W) *ᵥ v = ((D.σ i ^ 2 : ℝ) : 𝕜) • v := by
    calc (Wᴴ * W) *ᵥ v = σᵢ • (Wᴴ *ᵥ u) := by rw [← mulVec_mulVec, hW_v, Wᴴ.mulVec_smul]
      _ = ((D.σ i ^ 2 : ℝ) : 𝕜) • v := by rw [hWh_u, smul_smul, ← sq, ← RCLike.ofReal_pow]
  exact ⟨i, hσi_pos, hμ_pm, hWW_u, hWhW_v, hWh_u, hW_v⟩

end NonzeroEigenpairs

/-! ### 3. Kernel, Eigenbasis, and Diagonalizability of `riccatiCompanion` -/

section Diagonalizability

/-- Characterization of the kernel of `(riccatiCompanion W)`:
`w ∈ ker (riccatiCompanion W).mulVecLin` if and only if its upper block lies in `ker Wᴴ.mulVecLin`
and its lower block lies in `ker W.mulVecLin`. -/
theorem ker_riccatiCompanion_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (W : Matrix m n 𝕜) (w : m ⊕ n → 𝕜) :
    w ∈ LinearMap.ker (riccatiCompanion W).mulVecLin ↔
      (fun i ↦ w (Sum.inl i)) ∈ LinearMap.ker Wᴴ.mulVecLin ∧
        (fun j ↦ w (Sum.inr j)) ∈ LinearMap.ker W.mulVecLin := by
  let u : m → 𝕜 := fun i ↦ w (Sum.inl i)
  let w₂ : n → 𝕜 := fun j ↦ w (Sum.inr j)
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker,
    mulVecLin_apply, mulVecLin_apply, mulVecLin_apply, riccatiCompanion_mulVec]
  constructor
  · intro hw
    have hu : Wᴴ *ᵥ u = 0 := by ext j; exact congrFun hw (Sum.inr j)
    have h3 : (W * Wᴴ * W) *ᵥ w₂ = 0 := by ext i; exact congrFun hw (Sum.inl i)
    have hWhW : Wᴴ *ᵥ (W *ᵥ w₂) = 0 := dotProduct_star_self_eq_zero.mp (by
      calc star (Wᴴ *ᵥ (W *ᵥ w₂)) ⬝ᵥ (Wᴴ *ᵥ (W *ᵥ w₂))
          = (star (W *ᵥ w₂) ᵥ* W) ⬝ᵥ (Wᴴ *ᵥ (W *ᵥ w₂)) := by simp [star_mulVec]
        _ = star (W *ᵥ w₂) ⬝ᵥ ((W * Wᴴ * W) *ᵥ w₂) := by
              rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
        _ = 0 := by rw [h3, dotProduct_zero])
    have hW : W *ᵥ w₂ = 0 := dotProduct_star_self_eq_zero.mp (by
      calc star (W *ᵥ w₂) ⬝ᵥ (W *ᵥ w₂)
          = (star w₂ ᵥ* Wᴴ) ⬝ᵥ (W *ᵥ w₂) := by simp [star_mulVec]
        _ = star w₂ ⬝ᵥ (Wᴴ *ᵥ (W *ᵥ w₂)) := (dotProduct_mulVec _ _ _).symm
        _ = 0 := by rw [hWhW, dotProduct_zero])
    exact ⟨hu, hW⟩
  · rintro ⟨hu, hW⟩
    have h3 : (W * Wᴴ * W) *ᵥ w₂ = 0 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hW, mulVec_zero, mulVec_zero]
    rw [h3, hu]; ext (i | j) <;> rfl

/-- Candidate eigenvector family indexed by `Fin m ⊕ Fin n` for `(riccatiCompanion W)` relative to
a unitary SVD `D` of `W`:
- `Sum.inl i` with `i.1 < W.rank`: `(u_i, (D.σ i)⁻¹ • v_i)`;
- `Sum.inl i` with `W.rank ≤ i.1`: `(u_i, 0)`;
- `Sum.inr j` with `j.1 < W.rank`: `(u_j, -(D.σ j)⁻¹ • v_j)`;
- `Sum.inr j` with `W.rank ≤ j.1`: `(0, v_j)`. -/
noncomputable def riccatiCompanionEigenvec {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (D : UnitarySVD 𝕜 m n) (W : Matrix (Fin m) (Fin n) 𝕜) (k : Fin m ⊕ Fin n) :
    Fin m ⊕ Fin n → 𝕜 :=
  have hr : W.rank ≤ min m n :=
    le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
  match k with
  | Sum.inl i =>
      if hi : i.1 < W.rank then
        have hmin : i.1 < min m n := lt_of_lt_of_le hi hr
        Sum.elim (fun a ↦ D.U a i)
          (((D.σ ⟨i.1, hmin⟩ : 𝕜)⁻¹) •
            fun b ↦ D.V b (Fin.castLE (min_le_right m n) ⟨i.1, hmin⟩))
      else Sum.elim (fun a ↦ D.U a i) 0
  | Sum.inr j =>
      if hj : j.1 < W.rank then
        have hmin : j.1 < min m n := lt_of_lt_of_le hj hr
        Sum.elim (fun a ↦ D.U a (Fin.castLE (min_le_left m n) ⟨j.1, hmin⟩))
          (-(((D.σ ⟨j.1, hmin⟩ : 𝕜)⁻¹) • fun b ↦ D.V b j))
      else Sum.elim 0 (fun b ↦ D.V b j)

/-- Left-block evaluation of `Matrix.riccatiCompanionEigenvec`. -/
@[simp]
theorem riccatiCompanionEigenvec_inl {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (D : UnitarySVD 𝕜 m n) (W : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) :
    riccatiCompanionEigenvec D W (Sum.inl i) =
      if hi : i.1 < W.rank then
        have hr : W.rank ≤ min m n :=
          le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
            (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
        have hmin : i.1 < min m n := lt_of_lt_of_le hi hr
        Sum.elim (fun a ↦ D.U a i)
          (((D.σ ⟨i.1, hmin⟩ : 𝕜)⁻¹) •
            fun b ↦ D.V b (Fin.castLE (min_le_right m n) ⟨i.1, hmin⟩))
      else Sum.elim (fun a ↦ D.U a i) 0 := rfl

/-- Right-block evaluation of `Matrix.riccatiCompanionEigenvec`. -/
@[simp]
theorem riccatiCompanionEigenvec_inr {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (D : UnitarySVD 𝕜 m n) (W : Matrix (Fin m) (Fin n) 𝕜) (j : Fin n) :
    riccatiCompanionEigenvec D W (Sum.inr j) =
      if hj : j.1 < W.rank then
        have hr : W.rank ≤ min m n :=
          le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
            (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
        have hmin : j.1 < min m n := lt_of_lt_of_le hj hr
        Sum.elim (fun a ↦ D.U a (Fin.castLE (min_le_left m n) ⟨j.1, hmin⟩))
          (-(((D.σ ⟨j.1, hmin⟩ : 𝕜)⁻¹) • fun b ↦ D.V b j))
      else Sum.elim 0 (fun b ↦ D.V b j) := rfl

private lemma conjTranspose_mulVec_col_U_eq {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD W) (i : Fin m) :
    D.Uᴴ *ᵥ (fun a ↦ D.U a i) = Pi.single i 1 := by
  ext l
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
    eq_comm] using congrFun (congrFun hD.conjTranspose_mul_left l) i

private lemma conjTranspose_mulVec_col_V_eq {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD W) (j : Fin n) :
    D.Vᴴ *ᵥ (fun b ↦ D.V b j) = Pi.single j 1 := by
  ext l
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
    eq_comm] using congrFun (congrFun hD.conjTranspose_mul_right l) j

private lemma conjTranspose_mulVec_col_U_of_le {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD W) {i : Fin m} (hi : W.rank ≤ i.1) :
    Wᴴ *ᵥ (fun a ↦ D.U a i) = 0 := by
  have hWh : Wᴴ = D.V * D.sigmaMatrixᴴ * D.Uᴴ := by
    rw [hD.eq_eval, UnitarySVD.eval_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hWh, ← mulVec_mulVec, ← mulVec_mulVec, conjTranspose_mulVec_col_U_eq hD i]
  have hsig : D.sigmaMatrixᴴ *ᵥ Pi.single i (1 : 𝕜) = 0 := by
    ext j; rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.conjTranspose_apply,
      UnitarySVD.sigmaMatrix_apply]
    by_cases hij : i.1 = j.1
    · have hmin : i.1 < min m n := Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩
      have hσ0 : D.σ ⟨i.1, hmin⟩ = 0 := (hD.sigma_eq_zero_iff ⟨i.1, hmin⟩).mpr hi
      have hσeq : D.σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ = D.σ ⟨i.1, hmin⟩ := rfl
      rw [dite_eq_left hij, hσeq, hσ0]; simp
    · rw [dite_eq_right hij, star_zero]; rfl
  rw [hsig, mulVec_zero]

private lemma mulVec_col_V_of_le {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD W) {j : Fin n} (hj : W.rank ≤ j.1) :
    W *ᵥ (fun b ↦ D.V b j) = 0 := by
  rw [hD.eq_eval, UnitarySVD.eval_def, ← mulVec_mulVec, ← mulVec_mulVec,
    conjTranspose_mulVec_col_V_eq hD j]
  have hsig : D.sigmaMatrix *ᵥ Pi.single j (1 : 𝕜) = 0 := by
    ext i; rw [Matrix.mulVec_single_one, Matrix.col_apply, UnitarySVD.sigmaMatrix_apply]
    by_cases hij : i.1 = j.1
    · have hmin : i.1 < min m n := Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩
      have hσ0 : D.σ ⟨i.1, hmin⟩ = 0 := (hD.sigma_eq_zero_iff ⟨i.1, hmin⟩).mpr (hij ▸ hj)
      have hσeq : D.σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ = D.σ ⟨i.1, hmin⟩ := rfl
      rw [dite_eq_left hij, hσeq, hσ0]; simp
    · rw [dite_eq_right hij]; rfl
  rw [hsig, mulVec_zero]

private lemma sum_mul_single_castLE {𝕜 : Type*} [Field 𝕜] {p q r : ℕ}
    (hrp : r ≤ p) (hrq : r ≤ q) (f : Fin p → 𝕜) (g : ∀ x : Fin p, x.1 < r → 𝕜) (a : Fin q) :
    (∑ x : Fin p, f x * (if hx : x.1 < r then
      (g x hx • Pi.single (⟨x.1, lt_of_lt_of_le hx hrq⟩ : Fin q) (1 : 𝕜)) else 0) a) =
      if ha : a.1 < r then f ⟨a.1, lt_of_lt_of_le ha hrp⟩ * g ⟨a.1, lt_of_lt_of_le ha hrp⟩ ha
      else 0 := by
  by_cases ha : a.1 < r
  · rw [dite_eq_left ha, Finset.sum_eq_single ⟨a.1, lt_of_lt_of_le ha hrp⟩]
    · simp [ha]
    · intro x _ hx; by_cases hxr : x.1 < r
      · have hne : a ≠ ⟨x.1, lt_of_lt_of_le hxr hrq⟩ :=
          fun h ↦ hx (Fin.ext (congrArg Fin.val h).symm)
        rw [dite_eq_left hxr, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, mul_zero]
      · simp [hxr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right ha]
    exact Finset.sum_eq_zero fun x _ ↦ by
      by_cases hxr : x.1 < r
      · have hne : a ≠ ⟨x.1, lt_of_lt_of_le hxr hrq⟩ := fun h ↦ ha (h ▸ hxr)
        rw [dite_eq_left hxr, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, mul_zero]
      · simp [hxr]

/-- Linear independence of the `m + n` companion candidate eigenvectors
`Matrix.riccatiCompanionEigenvec`. -/
theorem linearIndependent_riccatiCompanionEigenvec
    {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} {D : UnitarySVD 𝕜 m n}
    {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W) :
    LinearIndependent 𝕜 (riccatiCompanionEigenvec D W) := by
  classical
  have hr : W.rank ≤ min m n :=
    le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
  have hrm : W.rank ≤ m := le_trans hr (min_le_left m n)
  have hrn : W.rank ≤ n := le_trans hr (min_le_right m n)
  rw [Fintype.linearIndependent_iff]; intro c hc
  let b := riccatiCompanionEigenvec D W
  have hc_inl : (fun a : Fin m ↦ (∑ k, c k • b k) (Sum.inl a)) = 0 :=
    funext fun a ↦ congrFun hc (Sum.inl a)
  have hc_inr : (fun b' : Fin n ↦ (∑ k, c k • b k) (Sum.inr b')) = 0 :=
    funext fun b' ↦ congrFun hc (Sum.inr b')
  have hU_inl : ∀ i : Fin m, D.Uᴴ *ᵥ (fun a ↦ b (Sum.inl i) (Sum.inl a)) = Pi.single i 1 :=
    fun i ↦ by
      have hbi : (fun a ↦ b (Sum.inl i) (Sum.inl a)) = fun a ↦ D.U a i := by
        dsimp only [b]; rw [riccatiCompanionEigenvec_inl]; split_ifs <;> rfl
      rw [hbi, conjTranspose_mulVec_col_U_eq hD]
  have hU_inr : ∀ j : Fin n, D.Uᴴ *ᵥ (fun a ↦ b (Sum.inr j) (Sum.inl a)) =
      if hj : j.1 < W.rank then Pi.single (⟨j.1, lt_of_lt_of_le hj hrm⟩ : Fin m) 1 else 0 :=
    fun j ↦ by
      dsimp only [b]; rw [riccatiCompanionEigenvec_inr]
      by_cases hj : j.1 < W.rank
      · rw [dite_eq_left hj, dite_eq_left hj]
        change D.Uᴴ *ᵥ (fun a ↦ D.U a ⟨j.1, lt_of_lt_of_le hj hrm⟩) = _
        rw [conjTranspose_mulVec_col_U_eq hD]
      · rw [dite_eq_right hj, dite_eq_right hj]; exact mulVec_zero D.Uᴴ
  have hV_inl : ∀ i : Fin m, D.Vᴴ *ᵥ (fun b' ↦ b (Sum.inl i) (Sum.inr b')) =
      if hi : i.1 < W.rank then ((D.σ ⟨i.1, lt_of_lt_of_le hi hr⟩ : 𝕜)⁻¹) •
        Pi.single (⟨i.1, lt_of_lt_of_le hi hrn⟩ : Fin n) 1 else 0 := fun i ↦ by
    dsimp only [b]; rw [riccatiCompanionEigenvec_inl]
    by_cases hi : i.1 < W.rank
    · rw [dite_eq_left hi, dite_eq_left hi]
      change D.Vᴴ *ᵥ (((D.σ ⟨i.1, lt_of_lt_of_le hi hr⟩ : 𝕜)⁻¹) •
        fun b' ↦ D.V b' ⟨i.1, lt_of_lt_of_le hi hrn⟩) = _
      rw [mulVec_smul, conjTranspose_mulVec_col_V_eq hD]
    · rw [dite_eq_right hi, dite_eq_right hi]; exact mulVec_zero D.Vᴴ
  have hV_inr : ∀ j : Fin n, D.Vᴴ *ᵥ (fun b' ↦ b (Sum.inr j) (Sum.inr b')) =
      if hj : j.1 < W.rank then (-((D.σ ⟨j.1, lt_of_lt_of_le hj hr⟩ : 𝕜)⁻¹)) • Pi.single j 1
      else Pi.single j 1 := fun j ↦ by
    dsimp only [b]; rw [riccatiCompanionEigenvec_inr]
    by_cases hj : j.1 < W.rank
    · rw [dite_eq_left hj, dite_eq_left hj]
      have hsub : (fun b' ↦ (Sum.elim
          (fun a ↦ D.U a (Fin.castLE (min_le_left m n) ⟨j.1, lt_of_lt_of_le hj hr⟩))
          (-(((D.σ ⟨j.1, lt_of_lt_of_le hj hr⟩ : 𝕜)⁻¹) • fun b' ↦ D.V b' j))) (Sum.inr b')) =
          (-((D.σ ⟨j.1, lt_of_lt_of_le hj hr⟩ : 𝕜)⁻¹)) • fun b' ↦ D.V b' j := by ext b'; simp
      rw [hsub, mulVec_smul, conjTranspose_mulVec_col_V_eq hD]
    · rw [dite_eq_right hj, dite_eq_right hj]
      change D.Vᴴ *ᵥ (fun b' ↦ D.V b' j) = _; rw [conjTranspose_mulVec_col_V_eq hD]
  have hU_eq : ∀ a : Fin m, c (Sum.inl a) +
      (if ha : a.1 < W.rank then c (Sum.inr ⟨a.1, lt_of_lt_of_le ha hrn⟩) else 0) = 0 := by
    intro a
    have hev := congrFun (congrArg (D.Uᴴ *ᵥ ·) hc_inl) a
    have hsp : (fun a' ↦ (∑ k, c k • b k) (Sum.inl a')) = ∑ k, c k • fun a' ↦ b k (Sum.inl a') := by
      ext a'; simp [Finset.sum_apply, Pi.smul_apply]
    rw [mulVec_zero, Pi.zero_apply, hsp, mulVec_sum, Finset.sum_apply, Fintype.sum_sum_type] at hev
    simp_rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, hU_inl, hU_inr] at hev
    have h1 : (∑ x : Fin m, c (Sum.inl x) * (Pi.single x (1 : 𝕜) : Fin m → 𝕜) a) =
        c (Sum.inl a) := by
      rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx.symm])
        (fun h ↦ absurd (Finset.mem_univ a) h)]; simp
    have h2 := sum_mul_single_castLE hrn hrm (fun j ↦ c (Sum.inr j)) (fun _ _ ↦ (1 : 𝕜)) a
    simp only [one_smul, mul_one] at h2
    rwa [h1, h2] at hev
  have hV_eq : ∀ b₀ : Fin n, (if hb : b₀.1 < W.rank then
      c (Sum.inl ⟨b₀.1, lt_of_lt_of_le hb hrm⟩) - c (Sum.inr b₀) else c (Sum.inr b₀)) = 0 := by
    intro b₀
    have hev := congrFun (congrArg (D.Vᴴ *ᵥ ·) hc_inr) b₀
    have hsp : (fun b' ↦ (∑ k, c k • b k) (Sum.inr b')) = ∑ k, c k • fun b' ↦ b k (Sum.inr b') := by
      ext b'; simp [Finset.sum_apply, Pi.smul_apply]
    rw [mulVec_zero, Pi.zero_apply, hsp, mulVec_sum, Finset.sum_apply, Fintype.sum_sum_type] at hev
    simp_rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, hV_inl, hV_inr] at hev
    have h1 := sum_mul_single_castLE hrm hrn (fun i ↦ c (Sum.inl i))
      (fun i hi ↦ (D.σ ⟨i.1, lt_of_lt_of_le hi hr⟩ : 𝕜)⁻¹) b₀
    have h2 : (∑ x : Fin n, c (Sum.inr x) * (if hx : x.1 < W.rank then
        (-((D.σ ⟨x.1, lt_of_lt_of_le hx hr⟩ : 𝕜)⁻¹)) • Pi.single x (1 : 𝕜)
        else Pi.single x 1) b₀) = c (Sum.inr b₀) * (if hb : b₀.1 < W.rank then
          -((D.σ ⟨b₀.1, lt_of_lt_of_le hb hr⟩ : 𝕜)⁻¹) else 1) := by
      rw [Finset.sum_eq_single b₀ (fun x _ hxne ↦ by split_ifs <;> simp [hxne.symm])
        (fun h ↦ absurd (Finset.mem_univ b₀) h)]
      split_ifs <;> simp
    change (∑ x : Fin m, c (Sum.inl x) * (if hx : x.1 < W.rank then
      ((D.σ ⟨x.1, lt_of_lt_of_le hx hr⟩ : 𝕜)⁻¹) •
        Pi.single (⟨x.1, lt_of_lt_of_le hx hrn⟩ : Fin n) (1 : 𝕜) else 0) b₀) +
      (∑ x : Fin n, c (Sum.inr x) * (if hx : x.1 < W.rank then
        (-((D.σ ⟨x.1, lt_of_lt_of_le hx hr⟩ : 𝕜)⁻¹)) • Pi.single x (1 : 𝕜)
        else Pi.single x 1) b₀) = 0 at hev
    rw [h1, h2] at hev
    by_cases hb : b₀.1 < W.rank
    · simp only [dite_eq_left hb] at hev ⊢
      have hpos : 0 < D.σ ⟨b₀.1, lt_of_lt_of_le hb hr⟩ := (hD.sigma_pos_iff_lt_rank _).mpr hb
      have hinv : ((D.σ ⟨b₀.1, lt_of_lt_of_le hb hr⟩ : 𝕜)⁻¹) ≠ 0 :=
        inv_ne_zero (by simpa only [ne_eq, RCLike.ofReal_eq_zero] using hpos.ne')
      exact (mul_eq_zero.mp (by linear_combination hev :
        (c (Sum.inl ⟨b₀.1, lt_of_lt_of_le hb hrm⟩) - c (Sum.inr b₀)) *
          (D.σ ⟨b₀.1, lt_of_lt_of_le hb hr⟩ : 𝕜)⁻¹ = 0)).resolve_right hinv
    · simp only [dite_eq_right hb, zero_add, mul_one] at hev ⊢; exact hev
  intro k; cases k with
  | inl a =>
      have h1 := hU_eq a
      by_cases ha : a.1 < W.rank
      · rw [dite_eq_left ha] at h1
        have h2 := hV_eq ⟨a.1, lt_of_lt_of_le ha hrn⟩
        rw [dite_eq_left ha, show (⟨a.1, lt_of_lt_of_le ha hrm⟩ : Fin m) = a from Fin.ext rfl]
          at h2
        exact (mul_eq_zero.mp (by linear_combination h1 + h2 :
          (2 : 𝕜) * c (Sum.inl a) = 0)).resolve_left two_ne_zero
      · simpa [ha] using h1
  | inr b₀ =>
      have h2 := hV_eq b₀
      by_cases hb : b₀.1 < W.rank
      · rw [dite_eq_left hb] at h2
        have h1 := hU_eq ⟨b₀.1, lt_of_lt_of_le hb hrm⟩
        rw [dite_eq_left hb, show (⟨b₀.1, lt_of_lt_of_le hb hrn⟩ : Fin n) = b₀ from Fin.ext rfl]
          at h1
        exact (mul_eq_zero.mp (by linear_combination h1 - h2 :
          (2 : 𝕜) * c (Sum.inr b₀) = 0)).resolve_left two_ne_zero
      · simpa [hb] using h2

/-- Eigenvector basis of `Fin m ⊕ Fin n → 𝕜` for `(riccatiCompanion W)` constructed from any
unitary SVD `D` of `W`. -/
noncomputable def riccatiCompanionEigenbasis {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W) :
    Module.Basis (Fin m ⊕ Fin n) 𝕜 (Fin m ⊕ Fin n → 𝕜) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (riccatiCompanionEigenvec D W)
    (linearIndependent_riccatiCompanionEigenvec hD)
    (by rw [Module.finrank_fintype_fun_eq_card])

/-- Evaluation of `Matrix.riccatiCompanionEigenbasis`. -/
@[simp]
theorem riccatiCompanionEigenbasis_apply {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    (k : Fin m ⊕ Fin n) :
    riccatiCompanionEigenbasis hD k = riccatiCompanionEigenvec D W k := by
  rw [riccatiCompanionEigenbasis, coe_basisOfLinearIndependentOfCardEqFinrank']

private lemma mul_conjTranspose_mul_mulVec_col_V {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    (k' : Fin (min m n)) (c : 𝕜) :
    let u := fun a ↦ D.U a (Fin.castLE (min_le_left m n) k')
    let v := fun b ↦ D.V b (Fin.castLE (min_le_right m n) k')
    (W * Wᴴ * W) *ᵥ (c • v) = (c * ((D.σ k' ^ 2 : ℝ) : 𝕜) * (D.σ k' : 𝕜)) • u := by
  intro u v
  have hWu : Wᴴ *ᵥ u = (D.σ k' : 𝕜) • v := hD.conjTranspose_mulVec_col_U k'
  have hWv : W *ᵥ v = (D.σ k' : 𝕜) • u := hD.mulVec_col_V k'
  calc (W * Wᴴ * W) *ᵥ (c • v)
      = c • (W *ᵥ (Wᴴ *ᵥ (W *ᵥ v))) := by rw [mulVec_smul, ← mulVec_mulVec, ← mulVec_mulVec]
    _ = (c * (D.σ k' : 𝕜)) • ((D.σ k' : 𝕜) • ((D.σ k' : 𝕜) • u)) := by
          rw [hWv, Wᴴ.mulVec_smul, W.mulVec_smul, hWu, W.mulVec_smul, hWv, smul_smul]
    _ = (c * ((D.σ k' ^ 2 : ℝ) : 𝕜) * (D.σ k' : 𝕜)) • u := by
          rw [smul_smul, smul_smul]; exact congrArg (· • u) (by rw [sq, RCLike.ofReal_mul]; ring)

/-- Action of `(riccatiCompanion W)` on the left-indexed basis vectors `k = Sum.inl i`:
eigenvalue `((D.σ i ^ 2 : ℝ) : 𝕜)` for `i.1 < W.rank`, and `0` for `W.rank ≤ i.1`. -/
theorem mulVec_riccatiCompanionEigenbasis_inl {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    (i : Fin m) :
    (riccatiCompanion W) *ᵥ riccatiCompanionEigenbasis hD (Sum.inl i) =
      (if hi : i.1 < W.rank then
        ((D.σ ⟨i.1, lt_of_lt_of_le hi (le_min
          (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
          (by simpa only [Fintype.card_fin] using W.rank_le_card_width))⟩ ^ 2 : ℝ) : 𝕜)
      else 0) • riccatiCompanionEigenbasis hD (Sum.inl i) := by
  have hr : W.rank ≤ min m n :=
    le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
  rw [riccatiCompanionEigenbasis_apply hD, riccatiCompanionEigenvec_inl]
  by_cases hi : i.1 < W.rank
  · let k' : Fin (min m n) := ⟨i.1, lt_of_lt_of_le hi hr⟩
    let uᵢ : Fin m → 𝕜 := fun a ↦ D.U a i
    let vᵢ : Fin n → 𝕜 := fun b ↦ D.V b (Fin.castLE (min_le_right m n) k')
    have hσ_ne : (D.σ k' : 𝕜) ≠ 0 := by
      simpa only [ne_eq, RCLike.ofReal_eq_zero] using ((hD.sigma_pos_iff_lt_rank k').mpr hi).ne'
    have hWu : Wᴴ *ᵥ uᵢ = (D.σ k' : 𝕜) • vᵢ := by
      simpa only [uᵢ, vᵢ, show Fin.castLE (min_le_left m n) k' = i from Fin.ext rfl] using
        hD.conjTranspose_mulVec_col_U k'
    rw [dite_eq_left hi, dite_eq_left hi, riccatiCompanion_mulVec]
    change Sum.elim ((W * Wᴴ * W) *ᵥ ((D.σ k' : 𝕜)⁻¹ • vᵢ)) (Wᴴ *ᵥ uᵢ) =
      ((D.σ k' ^ 2 : ℝ) : 𝕜) • Sum.elim uᵢ (((D.σ k' : 𝕜)⁻¹) • vᵢ)
    have htop : (W * Wᴴ * W) *ᵥ ((D.σ k' : 𝕜)⁻¹ • vᵢ) = ((D.σ k' ^ 2 : ℝ) : 𝕜) • uᵢ := by
      have hraw := mul_conjTranspose_mul_mulVec_col_V hD k' (D.σ k' : 𝕜)⁻¹
      dsimp only at hraw; rw [show Fin.castLE (min_le_left m n) k' = i from Fin.ext rfl] at hraw
      rw [hraw, show (D.σ k' : 𝕜)⁻¹ * ((D.σ k' ^ 2 : ℝ) : 𝕜) * (D.σ k' : 𝕜) =
        ((D.σ k' ^ 2 : ℝ) : 𝕜) from by field_simp [hσ_ne]]
    have hbot : Wᴴ *ᵥ uᵢ = ((D.σ k' ^ 2 : ℝ) : 𝕜) • (((D.σ k' : 𝕜)⁻¹) • vᵢ) := by
      rw [hWu, smul_smul, RCLike.ofReal_pow, sq, mul_assoc, mul_inv_cancel₀ hσ_ne, mul_one]
    rw [htop, hbot]; ext (a | b) <;> rfl
  · rw [dite_eq_right hi, dite_eq_right hi, zero_smul, riccatiCompanion_mulVec]
    have hWh0 := conjTranspose_mulVec_col_U_of_le hD (not_lt.mp hi)
    change Sum.elim ((W * Wᴴ * W) *ᵥ 0) (Wᴴ *ᵥ fun a ↦ D.U a i) = 0
    rw [mulVec_zero, hWh0]; ext (a | b) <;> rfl

/-- Action of `(riccatiCompanion W)` on the right-indexed basis vectors `k = Sum.inr j`:
eigenvalue `-((D.σ j ^ 2 : ℝ) : 𝕜)` for `j.1 < W.rank`, and `0` for `W.rank ≤ j.1`. -/
theorem mulVec_riccatiCompanionEigenbasis_inr {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    (j : Fin n) :
    (riccatiCompanion W) *ᵥ riccatiCompanionEigenbasis hD (Sum.inr j) =
      (if hj : j.1 < W.rank then
        -((D.σ ⟨j.1, lt_of_lt_of_le hj (le_min
          (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
          (by simpa only [Fintype.card_fin] using W.rank_le_card_width))⟩ ^ 2 : ℝ) : 𝕜)
      else 0) • riccatiCompanionEigenbasis hD (Sum.inr j) := by
  have hr : W.rank ≤ min m n :=
    le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
  rw [riccatiCompanionEigenbasis_apply hD, riccatiCompanionEigenvec_inr]
  by_cases hj : j.1 < W.rank
  · let k' : Fin (min m n) := ⟨j.1, lt_of_lt_of_le hj hr⟩
    let uⱼ : Fin m → 𝕜 := fun a ↦ D.U a (Fin.castLE (min_le_left m n) k')
    let vⱼ : Fin n → 𝕜 := fun b ↦ D.V b j
    have hσ_ne : (D.σ k' : 𝕜) ≠ 0 := by
      simpa only [ne_eq, RCLike.ofReal_eq_zero] using ((hD.sigma_pos_iff_lt_rank k').mpr hj).ne'
    have hWu : Wᴴ *ᵥ uⱼ = (D.σ k' : 𝕜) • vⱼ := by
      simpa only [uⱼ, vⱼ, show Fin.castLE (min_le_right m n) k' = j from Fin.ext rfl] using
        hD.conjTranspose_mulVec_col_U k'
    rw [dite_eq_left hj, dite_eq_left hj, riccatiCompanion_mulVec]
    change Sum.elim ((W * Wᴴ * W) *ᵥ (-(((D.σ k' : 𝕜)⁻¹) • vⱼ))) (Wᴴ *ᵥ uⱼ) =
      (-((D.σ k' ^ 2 : ℝ) : 𝕜)) • Sum.elim uⱼ (-(((D.σ k' : 𝕜)⁻¹) • vⱼ))
    have htop : (W * Wᴴ * W) *ᵥ (-(((D.σ k' : 𝕜)⁻¹) • vⱼ)) = (-((D.σ k' ^ 2 : ℝ) : 𝕜)) • uⱼ := by
      have hraw := mul_conjTranspose_mul_mulVec_col_V hD k' (-(D.σ k' : 𝕜)⁻¹)
      dsimp only at hraw
      rw [show Fin.castLE (min_le_right m n) k' = j from Fin.ext rfl, neg_smul] at hraw
      rw [hraw, show -(D.σ k' : 𝕜)⁻¹ * ((D.σ k' ^ 2 : ℝ) : 𝕜) * (D.σ k' : 𝕜) =
        -((D.σ k' ^ 2 : ℝ) : 𝕜) from by field_simp [hσ_ne]]
    have hbot : Wᴴ *ᵥ uⱼ = (-((D.σ k' ^ 2 : ℝ) : 𝕜)) • (-(((D.σ k' : 𝕜)⁻¹) • vⱼ)) := by
      rw [neg_smul, smul_neg, neg_neg, hWu, smul_smul, RCLike.ofReal_pow, sq, mul_assoc,
        mul_inv_cancel₀ hσ_ne, mul_one]
    rw [htop, hbot]; ext (a | b) <;> rfl
  · rw [dite_eq_right hj, dite_eq_right hj, zero_smul, riccatiCompanion_mulVec]
    have h3 : (W * Wᴴ * W) *ᵥ (fun b ↦ D.V b j) = 0 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_col_V_of_le hD (not_lt.mp hj),
        mulVec_zero, mulVec_zero]
    change Sum.elim ((W * Wᴴ * W) *ᵥ fun b ↦ D.V b j) (Wᴴ *ᵥ 0) = 0
    rw [h3, mulVec_zero]; ext (a | b) <;> rfl

/-- Every vector of `Matrix.riccatiCompanionEigenbasis` lies in an
eigenspace of `(riccatiCompanion W).mulVecLin`. -/
theorem riccatiCompanionEigenbasis_mem_eigenspace {𝕜 : Type*}
    [RCLike 𝕜] {m n : ℕ} {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD W) (k : Fin m ⊕ Fin n) :
    ∃ μ : 𝕜, riccatiCompanionEigenbasis hD k ∈
      Module.End.eigenspace (riccatiCompanion W).mulVecLin μ := by
  cases k with
  | inl i => exact ⟨_, Module.End.mem_eigenspace_iff.mpr
      (by simpa only [mulVecLin_apply] using mulVec_riccatiCompanionEigenbasis_inl hD i)⟩
  | inr j => exact ⟨_, Module.End.mem_eigenspace_iff.mpr
      (by simpa only [mulVecLin_apply] using mulVec_riccatiCompanionEigenbasis_inr hD j)⟩

/-- `(riccatiCompanion W)` is diagonalizable over any `[RCLike 𝕜]`: its eigenspaces span the full
ambient space `m ⊕ n → 𝕜`. -/
theorem iSup_eigenspace_riccatiCompanion_eq_top {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] (W : Matrix m n 𝕜) :
    ⨆ μ : 𝕜, Module.End.eigenspace (riccatiCompanion W).mulVecLin μ = ⊤ := by
  classical
  let e₁ : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let e₂ : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let e : m ⊕ n ≃ Fin (Fintype.card m) ⊕ Fin (Fintype.card n) := Equiv.sumCongr e₁ e₂
  let W' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) 𝕜 := reindex e₁ e₂ W
  obtain ⟨D, hD⟩ := exists_unitarySVD W'
  have htop' : ⨆ μ : 𝕜, Module.End.eigenspace (riccatiCompanion W').mulVecLin μ = ⊤ :=
    (Submodule.eq_top_iff_forall_basis_mem (riccatiCompanionEigenbasis hD)).mpr fun k ↦
      let ⟨μ, hμ⟩ := riccatiCompanionEigenbasis_mem_eigenspace hD k
      Submodule.mem_iSup_of_mem μ hμ
  have hre : (riccatiCompanion W') = reindex e e (riccatiCompanion W) := by
    have hmul : W' * W'ᴴ * W' = reindex e₁ e₂ (W * Wᴴ * W) := by
      dsimp only [W']; rw [conjTranspose_reindex]; simp only [reindex_apply, submatrix_mul_equiv]
    rw [riccatiCompanion_def, riccatiCompanion_def, hmul]; ext (i | j) (i' | j') <;> simp [W', e]
  let φ : (Fin (Fintype.card m) ⊕ Fin (Fintype.card n) → 𝕜) ≃ₗ[𝕜] (m ⊕ n → 𝕜) :=
    LinearEquiv.funCongrLeft 𝕜 𝕜 e
  have hconj : ∀ (μ : 𝕜) (v : Fin (Fintype.card m) ⊕ Fin (Fintype.card n) → 𝕜),
      v ∈ Module.End.eigenspace (riccatiCompanion W').mulVecLin μ →
        φ v ∈ Module.End.eigenspace (riccatiCompanion W).mulVecLin μ := by
    intro μ v hv
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hv ⊢
    ext a
    have ha := congrFun hv (e a)
    have hmul : ((riccatiCompanion W') *ᵥ v) (e a) = ((riccatiCompanion W) *ᵥ φ v) a := by
      rw [hre]
      change ∑ i, (riccatiCompanion W) (e.symm (e a)) (e.symm i) * v i =
        ∑ i, (riccatiCompanion W) a i * v (e i)
      simp only [Equiv.symm_apply_apply]
      simpa only [Equiv.apply_symm_apply] using
        Equiv.sum_comp e.symm (fun y ↦ (riccatiCompanion W) a y * v (e y))
    rw [hmul] at ha; simpa [φ] using ha
  rw [eq_top_iff]; intro x _
  have hx' : x ∘ e.symm ∈ ⨆ μ : 𝕜, Module.End.eigenspace (riccatiCompanion W').mulVecLin μ := by
    rw [htop']; trivial
  have hx_map := Submodule.mem_map_of_mem (f := φ.toLinearMap) hx'
  have hx_eq : φ.toLinearMap (x ∘ e.symm) = x := by ext a; simp [φ]
  rw [hx_eq, Submodule.map_iSup] at hx_map
  have hle : (⨆ μ, Submodule.map φ.toLinearMap
      (Module.End.eigenspace (riccatiCompanion W').mulVecLin μ)) ≤
      ⨆ μ, Module.End.eigenspace (riccatiCompanion W).mulVecLin μ := by
    refine iSup_mono fun μ _ hvx ↦ ?_
    rcases hvx with ⟨v, hv, rfl⟩
    exact hconj μ v hv
  exact hle hx_map

end Diagonalizability

end Papers.arxiv_2409_09035
