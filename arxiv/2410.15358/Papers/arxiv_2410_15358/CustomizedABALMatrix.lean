module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiageng Wu, Bo Jiang, Xinxin Li, Ya-Feng
   Liu, Jianhua Yuan, "A New Adaptive Balanced Augmented Lagrangian Method with Application to
   ISAC Beamforming Design", arXiv:2410.15358 (v1), https://arxiv.org/abs/2410.15358. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15358.AdaptiveBAL
public import Papers.arxiv_2410_15358.BeamformingFormulation
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Vectorization and Block Constraint Operators for ISAC Beamforming ABAL

Formalizes the column-major matrix vectorization maps, inner-product isometries, stacked channel
matrix `H`, and explicit linear-constraint block matrices `A`, `B`, `D = [A, B]`, and `b` from
Section III-B and Appendix B (`\label{appendix:customized}`, `\eqref{eq:blockA}`,
`\eqref{eq:blockB}`, `\eqref{equ:transform}`) of Wu et al. (`arXiv:2410.15358v1`) under standard
Lean axioms.

## Main declarations

* Vectorization & isometries: `matIdxEquiv`, `wBlockIdxEquiv`, `primalIdxEquiv`, `dualIdxEquiv`,
  `vecMat`, `matOfVec`, `vecW`, `unvecW`, `vecPrimal`, `unvecPrimalW`, `unvecPrimalZ`, `vecDual`,
  `unvecDualMu`, `unvecDualLam`, `inner_vecMat_complex`, `inner_vecMat_real`, `norm_vecMat_sq`,
  `inner_vecW_real`, `norm_vecW_sq`, `inner_vecPrimal_real`, `norm_vecPrimal_sq`,
  `norm_vecDual_sq`, `sum_star_vecMat_mul_vecMat`.
* Block operators `D = [A, B]` & channel matrix `H`: `channelStack`,
  `channelStack_mul_diagonal_mul_conjTranspose`, `channelStack_conjTranspose_mul_mul_diag`,
  `blockA1`, `blockA2`, `blockA`, `blockB1`, `blockB2`, `blockB`, `blockD`, `blockRHS`,
  `matVec_blockD_vecPrimal`, `matAdjVec_blockD_vecDual_W`, `matAdjVec_blockD_vecDual_Z`.
-/

public section

namespace Papers.arxiv_2410_15358

open Matrix Complex
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace

variable {N K : ℕ}

/-! ### Section 1: Column-Major Vectorization, Matricization, and Inner-Product Isometries -/

/-- Column-major bijection `(Fin N × Fin N) ≃ Fin (N * N)` matching `vec(·)` stacking columns. -/
def matIdxEquiv (N : ℕ) : (Fin N × Fin N) ≃ Fin (N * N) :=
  (Equiv.prodComm (Fin N) (Fin N)).trans finProdFinEquiv
theorem matIdxEquiv_apply (N : ℕ) (p : Fin N × Fin N) :
    matIdxEquiv N p = finProdFinEquiv (p.2, p.1) := by rfl

/-- Block column-major bijection `(Fin (K + 1) × (Fin N × Fin N)) ≃ Fin ((K + 1) * (N * N))`. -/
def wBlockIdxEquiv (N K : ℕ) : (Fin (K + 1) × (Fin N × Fin N)) ≃ Fin ((K + 1) * (N * N)) :=
  (Equiv.prodCongr (Equiv.refl (Fin (K + 1))) (matIdxEquiv N)).trans finProdFinEquiv
theorem wBlockIdxEquiv_apply (N K : ℕ) (k : Fin (K + 1)) (p : Fin N × Fin N) :
    wBlockIdxEquiv N K (k, p) = finProdFinEquiv (k, matIdxEquiv N p) := by rfl

/-- Primal index bijection `(Fin ((K + 1) * (N * N)) ⊕ Fin (N * N)) ≃ Fin ((K + 2) * (N * N))`. -/
def primalIdxEquiv (N K : ℕ) :
    (Fin ((K + 1) * (N * N)) ⊕ Fin (N * N)) ≃ Fin ((K + 2) * (N * N)) :=
  finSumFinEquiv.trans (finCongr (by ring))

/-- Dual index bijection `(Fin K ⊕ Fin (N * N)) ≃ Fin (K + N * N)` splitting `λ = [μ; vec(Λ)]`. -/
def dualIdxEquiv (N K : ℕ) : (Fin K ⊕ Fin (N * N)) ≃ Fin (K + N * N) := finSumFinEquiv

section Vectorization

variable (W W₁ W₂ : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (μ μ₁ μ₂ : Fin K → ℂ)
variable (A B M Z Z₁ Z₂ Λ Λ₁ Λ₂ : Matrix (Fin N) (Fin N) ℂ)

/-- Column-major vectorization `vec(M) ∈ ℂ^{N^2}` of an `N × N` complex matrix `M`. -/
noncomputable def vecMat : EuclideanSpace ℂ (Fin (N * N)) :=
  WithLp.toLp 2 (fun α ↦ let p := (matIdxEquiv N).symm α; M p.1 p.2)
theorem vecMat_def :
    vecMat M = WithLp.toLp 2 (fun α ↦ let p := (matIdxEquiv N).symm α; M p.1 p.2) := by rfl
@[simp, grind =] theorem vecMat_ofLp_matIdxEquiv (i j : Fin N) :
    (vecMat M).ofLp (matIdxEquiv N (i, j)) = M i j := by
  rw [vecMat_def]; simp only [Equiv.symm_apply_apply]

/-- Inverse matricization `mat(v) ∈ ℂ^{N × N}` of a vector `v ∈ ℂ^{N^2}`. -/
def matOfVec (v : EuclideanSpace ℂ (Fin (N * N))) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ v.ofLp (matIdxEquiv N (i, j))
@[simp, grind =] theorem matOfVec_apply (v : EuclideanSpace ℂ (Fin (N * N))) (i j : Fin N) :
    matOfVec v i j = v.ofLp (matIdxEquiv N (i, j)) := by rfl
@[simp, grind =] theorem matOfVec_vecMat : matOfVec (vecMat M) = M := by ext i j; simp
@[simp, grind =] theorem vecMat_matOfVec (v : EuclideanSpace ℂ (Fin (N * N))) :
    vecMat (matOfVec v) = v := by
  ext α; rw [vecMat_def]; simp only [matOfVec_apply, Prod.mk.eta, Equiv.apply_symm_apply]
theorem vecMat_eq_iff : vecMat A = vecMat B ↔ A = B :=
  ⟨fun h ↦ by simpa using congrArg matOfVec h, fun h ↦ by rw [h]⟩

@[simp] theorem vecMat_zero : vecMat (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  ext α; simp [vecMat_def]
@[simp] theorem vecMat_add : vecMat (A + B) = vecMat A + vecMat B := by ext α; simp [vecMat_def]
@[simp] theorem vecMat_sub : vecMat (A - B) = vecMat A - vecMat B := by ext α; simp [vecMat_def]
@[simp] theorem vecMat_smul_complex (c : ℂ) : vecMat (c • A) = c • vecMat A := by
  ext α; simp [vecMat_def]
@[simp] theorem vecMat_smul (c : ℝ) : vecMat (c • A) = c • vecMat A := by
  ext α; simp [vecMat_def]
theorem vecMat_sum {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin N) (Fin N) ℂ) :
    vecMat (∑ i ∈ s, F i) = ∑ i ∈ s, vecMat (F i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, vecMat_add, ih, Finset.sum_cons]

/-- Stacked vectorization `x = [vec(W_1); ...; vec(W_{K+1})] ∈ ℂ^{(K+1) N^2}`. -/
noncomputable def vecW : EuclideanSpace ℂ (Fin ((K + 1) * (N * N))) :=
  WithLp.toLp 2 (fun idx ↦ let q := finProdFinEquiv.symm idx; (vecMat (W q.1)).ofLp q.2)
@[simp, grind =] theorem vecW_ofLp_finProdFinEquiv (k : Fin (K + 1)) (α : Fin (N * N)) :
    (vecW W).ofLp (finProdFinEquiv (k, α)) = (vecMat (W k)).ofLp α := by
  change (vecMat (W (finProdFinEquiv.symm (finProdFinEquiv (k, α))).1)).ofLp _ = _
  simp only [Equiv.symm_apply_apply]

/-- Inverse matricization unpacking `x ∈ ℂ^{(K+1) N^2}` into `K + 1` matrices of size `N × N`. -/
def unvecW (x : EuclideanSpace ℂ (Fin ((K + 1) * (N * N)))) :
    Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ :=
  fun k ↦ matOfVec (WithLp.toLp 2 (fun α ↦ x.ofLp (finProdFinEquiv (k, α))))
@[simp, grind =] theorem unvecW_apply (x : EuclideanSpace ℂ (Fin ((K + 1) * (N * N))))
    (k : Fin (K + 1)) (i j : Fin N) :
    unvecW x k i j = x.ofLp (wBlockIdxEquiv N K (k, (i, j))) := by rfl
@[simp, grind =] theorem unvecW_vecW : unvecW (vecW W) = W := by
  ext k i j
  rw [unvecW_apply, wBlockIdxEquiv_apply, vecW_ofLp_finProdFinEquiv, vecMat_ofLp_matIdxEquiv]
@[simp, grind =] theorem vecW_unvecW (x : EuclideanSpace ℂ (Fin ((K + 1) * (N * N)))) :
    vecW (unvecW x) = x := by
  ext idx; rcases finProdFinEquiv.surjective idx with ⟨⟨k, α⟩, rfl⟩
  rw [vecW_ofLp_finProdFinEquiv]
  change (vecMat (matOfVec (WithLp.toLp 2 fun β ↦ x.ofLp (finProdFinEquiv (k, β))))).ofLp α = _
  rw [vecMat_matOfVec]
theorem vecW_eq_iff : vecW W₁ = vecW W₂ ↔ W₁ = W₂ :=
  ⟨fun h ↦ by simpa using congrArg unvecW h, fun h ↦ by rw [h]⟩

@[simp] theorem vecW_zero : vecW (0 : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) = 0 := by
  ext idx; rcases finProdFinEquiv.surjective idx with ⟨⟨k, α⟩, rfl⟩; simp
@[simp] theorem vecW_add : vecW (W₁ + W₂) = vecW W₁ + vecW W₂ := by
  ext idx; rcases finProdFinEquiv.surjective idx with ⟨⟨k, α⟩, rfl⟩; simp
@[simp] theorem vecW_sub : vecW (W₁ - W₂) = vecW W₁ - vecW W₂ := by
  ext idx; rcases finProdFinEquiv.surjective idx with ⟨⟨k, α⟩, rfl⟩; simp
@[simp] theorem vecW_smul (c : ℝ) : vecW (c • W) = c • vecW W := by
  ext idx; rcases finProdFinEquiv.surjective idx with ⟨⟨k, α⟩, rfl⟩; simp

/-- Full primal vectorization `u = [vec(W_1); ...; vec(W_{K+1}); vec(Z)] ∈ ℂ^{(K+2) N^2}`. -/
noncomputable def vecPrimal : EuclideanSpace ℂ (Fin ((K + 2) * (N * N))) :=
  WithLp.toLp 2 (fun idx ↦
    Sum.elim (vecW W).ofLp (vecMat Z).ofLp ((primalIdxEquiv N K).symm idx))
@[simp, grind =] theorem vecPrimal_ofLp_inl (idx : Fin ((K + 1) * (N * N))) :
    (vecPrimal W Z).ofLp (primalIdxEquiv N K (Sum.inl idx)) = (vecW W).ofLp idx := by
  change Sum.elim (vecW W).ofLp (vecMat Z).ofLp
    ((primalIdxEquiv N K).symm (primalIdxEquiv N K (Sum.inl idx))) = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inl]
@[simp, grind =] theorem vecPrimal_ofLp_inr (α : Fin (N * N)) :
    (vecPrimal W Z).ofLp (primalIdxEquiv N K (Sum.inr α)) = (vecMat Z).ofLp α := by
  change Sum.elim (vecW W).ofLp (vecMat Z).ofLp
    ((primalIdxEquiv N K).symm (primalIdxEquiv N K (Sum.inr α))) = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inr]

/-- `W`-block projection of a primal vector `u ∈ ℂ^{(K+2) N^2}`. -/
def unvecPrimalW (u : EuclideanSpace ℂ (Fin ((K + 2) * (N * N)))) :
    Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ :=
  unvecW (WithLp.toLp 2 (fun idx ↦ u.ofLp (primalIdxEquiv N K (Sum.inl idx))))
/-- `Z`-block projection of a primal vector `u ∈ ℂ^{(K+2) N^2}`. -/
def unvecPrimalZ (u : EuclideanSpace ℂ (Fin ((K + 2) * (N * N)))) : Matrix (Fin N) (Fin N) ℂ :=
  matOfVec (WithLp.toLp 2 (fun α ↦ u.ofLp (primalIdxEquiv N K (Sum.inr α))))

@[simp, grind =] theorem unvecPrimalW_apply (u : EuclideanSpace ℂ (Fin ((K + 2) * (N * N))))
    (k : Fin (K + 1)) (i j : Fin N) :
    unvecPrimalW u k i j = u.ofLp (primalIdxEquiv N K (Sum.inl (wBlockIdxEquiv N K (k, (i, j))))) :=
  by rfl
@[simp, grind =] theorem unvecPrimalZ_apply (u : EuclideanSpace ℂ (Fin ((K + 2) * (N * N))))
    (i j : Fin N) :
    unvecPrimalZ u i j = u.ofLp (primalIdxEquiv N K (Sum.inr (matIdxEquiv N (i, j)))) := by rfl
@[simp, grind =] theorem unvecPrimalW_vecPrimal : unvecPrimalW (vecPrimal W Z) = W := by
  ext k i j; rw [unvecPrimalW_apply, wBlockIdxEquiv_apply]; simp
@[simp, grind =] theorem unvecPrimalZ_vecPrimal : unvecPrimalZ (vecPrimal W Z) = Z := by
  ext i j; simp
theorem unvecPrimal_vecPrimal :
    (unvecPrimalW (vecPrimal W Z), unvecPrimalZ (vecPrimal W Z)) = (W, Z) := by simp
@[simp, grind =] theorem vecPrimal_unvecPrimal (u : EuclideanSpace ℂ (Fin ((K + 2) * (N * N)))) :
    vecPrimal (unvecPrimalW u) (unvecPrimalZ u) = u := by
  ext idx; rcases (primalIdxEquiv N K).surjective idx with ⟨i | α, rfl⟩
  · rw [vecPrimal_ofLp_inl]
    change (vecW (unvecW (WithLp.toLp 2 fun j ↦ u.ofLp (primalIdxEquiv N K (Sum.inl j))))).ofLp i
      = _
    rw [vecW_unvecW]
  · rw [vecPrimal_ofLp_inr]
    change (vecMat (matOfVec (WithLp.toLp 2 fun β ↦ u.ofLp (primalIdxEquiv N K (Sum.inr β))))).ofLp
      α = _
    rw [vecMat_matOfVec]
theorem vecPrimal_eq_iff : vecPrimal W₁ Z₁ = vecPrimal W₂ Z₂ ↔ W₁ = W₂ ∧ Z₁ = Z₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg unvecPrimalW h, by simpa using congrArg unvecPrimalZ h⟩,
   fun ⟨hW, hZ⟩ ↦ by rw [hW, hZ]⟩

@[simp] theorem vecPrimal_zero :
    vecPrimal (0 : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  ext idx; rcases (primalIdxEquiv N K).surjective idx with ⟨i | α, rfl⟩ <;> simp
@[simp] theorem vecPrimal_add :
    vecPrimal (W₁ + W₂) (Z₁ + Z₂) = vecPrimal W₁ Z₁ + vecPrimal W₂ Z₂ := by
  ext idx; rcases (primalIdxEquiv N K).surjective idx with ⟨i | α, rfl⟩ <;> simp
@[simp] theorem vecPrimal_sub :
    vecPrimal (W₁ - W₂) (Z₁ - Z₂) = vecPrimal W₁ Z₁ - vecPrimal W₂ Z₂ := by
  ext idx; rcases (primalIdxEquiv N K).surjective idx with ⟨i | α, rfl⟩ <;> simp
@[simp] theorem vecPrimal_smul (c : ℝ) : vecPrimal (c • W) (c • Z) = c • vecPrimal W Z := by
  ext idx; rcases (primalIdxEquiv N K).surjective idx with ⟨i | α, rfl⟩ <;> simp

/-- Dual vectorization `λ = [μ; vec(Λ)] ∈ ℂ^{K + N^2}` matching `\eqref{equ:transform}`. -/
noncomputable def vecDual : EuclideanSpace ℂ (Fin (K + N * N)) :=
  WithLp.toLp 2 (fun idx ↦ Sum.elim μ (vecMat Λ).ofLp ((dualIdxEquiv N K).symm idx))
@[simp, grind =] theorem vecDual_ofLp_inl (k : Fin K) :
    (vecDual μ Λ).ofLp (dualIdxEquiv N K (Sum.inl k)) = μ k := by
  change Sum.elim μ (vecMat Λ).ofLp ((dualIdxEquiv N K).symm (dualIdxEquiv N K (Sum.inl k))) = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inl]
@[simp, grind =] theorem vecDual_ofLp_inr (α : Fin (N * N)) :
    (vecDual μ Λ).ofLp (dualIdxEquiv N K (Sum.inr α)) = (vecMat Λ).ofLp α := by
  change Sum.elim μ (vecMat Λ).ofLp ((dualIdxEquiv N K).symm (dualIdxEquiv N K (Sum.inr α))) = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inr]

/-- `μ`-component projection of a dual vector `λ ∈ ℂ^{K + N^2}`. -/
def unvecDualMu (lam : EuclideanSpace ℂ (Fin (K + N * N))) : Fin K → ℂ :=
  fun k ↦ lam.ofLp (dualIdxEquiv N K (Sum.inl k))
@[simp, grind =] theorem unvecDualMu_apply (lam : EuclideanSpace ℂ (Fin (K + N * N))) (k : Fin K) :
    unvecDualMu lam k = lam.ofLp (dualIdxEquiv N K (Sum.inl k)) := by rfl

/-- `Λ`-matrix projection of a dual vector `λ ∈ ℂ^{K + N^2}`. -/
def unvecDualLam (lam : EuclideanSpace ℂ (Fin (K + N * N))) : Matrix (Fin N) (Fin N) ℂ :=
  matOfVec (WithLp.toLp 2 (fun α ↦ lam.ofLp (dualIdxEquiv N K (Sum.inr α))))
@[simp, grind =] theorem unvecDualLam_apply (lam : EuclideanSpace ℂ (Fin (K + N * N)))
    (i j : Fin N) :
    unvecDualLam lam i j = lam.ofLp (dualIdxEquiv N K (Sum.inr (matIdxEquiv N (i, j)))) := by rfl

@[simp, grind =] theorem unvecDualMu_vecDual : unvecDualMu (vecDual μ Λ) = μ := by ext k; simp
@[simp, grind =] theorem unvecDualLam_vecDual : unvecDualLam (vecDual μ Λ) = Λ := by
  ext i j; simp
theorem unvecDual_vecDual : (unvecDualMu (vecDual μ Λ), unvecDualLam (vecDual μ Λ)) = (μ, Λ) := by
  simp
@[simp, grind =] theorem vecDual_unvecDual (lam : EuclideanSpace ℂ (Fin (K + N * N))) :
    vecDual (unvecDualMu lam) (unvecDualLam lam) = lam := by
  ext idx; rcases (dualIdxEquiv N K).surjective idx with ⟨k | α, rfl⟩
  · rw [vecDual_ofLp_inl, unvecDualMu_apply]
  · rw [vecDual_ofLp_inr]
    change (vecMat (matOfVec (WithLp.toLp 2 fun β ↦ lam.ofLp (dualIdxEquiv N K (Sum.inr β))))).ofLp
      α = _
    rw [vecMat_matOfVec]
theorem vecDual_eq_iff : vecDual μ₁ Λ₁ = vecDual μ₂ Λ₂ ↔ μ₁ = μ₂ ∧ Λ₁ = Λ₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg unvecDualMu h, by simpa using congrArg unvecDualLam h⟩,
   fun ⟨hμ, hΛ⟩ ↦ by rw [hμ, hΛ]⟩

@[simp] theorem vecDual_zero : vecDual (0 : Fin K → ℂ) (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  ext idx; rcases (dualIdxEquiv N K).surjective idx with ⟨k | α, rfl⟩ <;> simp
@[simp] theorem vecDual_add : vecDual (μ₁ + μ₂) (Λ₁ + Λ₂) = vecDual μ₁ Λ₁ + vecDual μ₂ Λ₂ := by
  ext idx; rcases (dualIdxEquiv N K).surjective idx with ⟨k | α, rfl⟩ <;> simp
@[simp] theorem vecDual_sub : vecDual (μ₁ - μ₂) (Λ₁ - Λ₂) = vecDual μ₁ Λ₁ - vecDual μ₂ Λ₂ := by
  ext idx; rcases (dualIdxEquiv N K).surjective idx with ⟨k | α, rfl⟩ <;> simp
@[simp] theorem vecDual_smul_complex (c : ℂ) : vecDual (c • μ) (c • Λ) = c • vecDual μ Λ := by
  ext idx; rcases (dualIdxEquiv N K).surjective idx with ⟨k | α, rfl⟩ <;> simp
@[simp] theorem vecDual_smul (c : ℝ) : vecDual (c • μ) (c • Λ) = c • vecDual μ Λ := by
  ext idx; rcases (dualIdxEquiv N K).surjective idx with ⟨k | α, rfl⟩ <;> simp

/-- Complex inner-product isometry `⟪vec(A), vec(B)⟫_ℂ = tr(Aᴴ B)`. -/
theorem inner_vecMat_complex : ⟪vecMat A, vecMat B⟫_ℂ = (Aᴴ * B).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Equiv.sum_comp (matIdxEquiv N)]
  simp only [Pi.star_apply, vecMat_ofLp_matIdxEquiv, Fintype.sum_prod_type_right,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Coordinate form of the complex inner-product isometry
`∑ α, star ((vecMat A).ofLp α) * (vecMat B).ofLp α = tr(Aᴴ B)`. -/
theorem sum_star_vecMat_mul_vecMat :
    (∑ α : Fin (N * N), star ((vecMat A).ofLp α) * (vecMat B).ofLp α) = (Aᴴ * B).trace := by
  rw [← inner_vecMat_complex, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

/-- Real inner-product isometry `⟪vec(A), vec(B)⟫_ℝ = Re(tr(Aᴴ B)) = hermInner A B`. -/
theorem inner_vecMat_real : ⟪vecMat A, vecMat B⟫_ℝ = hermInner A B := by
  have hre : ⟪vecMat A, vecMat B⟫_ℝ = (⟪vecMat A, vecMat B⟫_ℂ).re := by
    simp [PiLp.inner_apply, Complex.inner]
  rw [hre, inner_vecMat_complex, hermInner_def]

/-- Squared Euclidean norm of `vec(A)` equals the squared Frobenius norm `hermInner A A`. -/
theorem norm_vecMat_sq : ‖vecMat A‖ ^ 2 = hermInner A A := by
  rw [← real_inner_self_eq_norm_sq, inner_vecMat_real]

/-- Real inner product on stacked `W`-blocks equals the sum of matrix trace inner products. -/
theorem inner_vecW_real : ⟪vecW W₁, vecW W₂⟫_ℝ = ∑ k : Fin (K + 1), hermInner (W₁ k) (W₂ k) := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [vecW_ofLp_finProdFinEquiv]
  rw [← PiLp.inner_apply (x := vecMat (W₁ k)) (y := vecMat (W₂ k)), inner_vecMat_real]

/-- Squared Euclidean norm of `vecW W` equals `∑_k ‖W_k‖_F^2`. -/
theorem norm_vecW_sq : ‖vecW W‖ ^ 2 = ∑ k : Fin (K + 1), hermInner (W k) (W k) := by
  rw [← real_inner_self_eq_norm_sq, inner_vecW_real]

/-- Real inner product on vectorized primal variables `(W, Z)` splits orthogonally. -/
theorem inner_vecPrimal_real :
    ⟪vecPrimal W₁ Z₁, vecPrimal W₂ Z₂⟫_ℝ =
      (∑ k : Fin (K + 1), hermInner (W₁ k) (W₂ k)) + hermInner Z₁ Z₂ := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp (primalIdxEquiv N K), Fintype.sum_sum_type]
  simp only [vecPrimal_ofLp_inl, vecPrimal_ofLp_inr]
  rw [← PiLp.inner_apply (x := vecW W₁) (y := vecW W₂),
    ← PiLp.inner_apply (x := vecMat Z₁) (y := vecMat Z₂), inner_vecW_real, inner_vecMat_real]

/-- Squared Euclidean norm of `vecPrimal W Z` equals `∑_k ‖W_k‖_F^2 + ‖Z‖_F^2`. -/
theorem norm_vecPrimal_sq :
    ‖vecPrimal W Z‖ ^ 2 = (∑ k : Fin (K + 1), hermInner (W k) (W k)) + hermInner Z Z := by
  rw [← real_inner_self_eq_norm_sq, inner_vecPrimal_real]

/-- Squared Euclidean norm of `vecDual μ Λ` equals `∑_k ‖μ_k‖^2 + ‖Λ‖_F^2`. -/
theorem norm_vecDual_sq : ‖vecDual μ Λ‖ ^ 2 = (∑ k : Fin K, ‖μ k‖ ^ 2) + hermInner Λ Λ := by
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (dualIdxEquiv N K), Fintype.sum_sum_type]
  simp only [vecDual_ofLp_inl, vecDual_ofLp_inr, ← EuclideanSpace.norm_sq_eq (vecMat Λ),
    norm_vecMat_sq]

end Vectorization

/-! ### Section 2: Explicit Block Matrices `A`, `B`, `D = [A, B]` and Forward/Adjoint Actions -/

section BlockOperators

variable (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)

/-- Stacked channel matrix `H = [h_1, ..., h_K] ∈ ℂ^{N × K}` with `k`-th column `h_k`. -/
def channelStack : Matrix (Fin N) (Fin K) ℂ := Matrix.of fun i k ↦ (h k).ofLp i
@[simp, grind =] theorem channelStack_apply (i : Fin N) (k : Fin K) :
    channelStack h i k = (h k).ofLp i := by rfl

/-- Weighted rank-one sum identity `H Diag(μ) Hᴴ = ∑_k μ_k Q_k`. -/
theorem channelStack_mul_diagonal_mul_conjTranspose (μ : Fin K → ℂ) :
    channelStack h * Matrix.diagonal μ * (channelStack h)ᴴ =
      ∑ k : Fin K, μ k • channelMat (h k) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    channelStack_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, channelMat_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]; ring
  · intro l _ hlk; simp [hlk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Diagonal entries of `Hᴴ R H` equal the channel quadratic forms `h_kᴴ R h_k = tr(Q_kᴴ R)`. -/
theorem channelStack_conjTranspose_mul_mul_diag (R : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    ((channelStack h)ᴴ * R * channelStack h) k k = ((channelMat (h k))ᴴ * R).trace := by
  rw [trace_conjTranspose_channelMat_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, channelStack_apply,
    dotProduct, mulVec, Pi.star_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Upper block `A_1 ∈ ℂ^{K × (K+1) N^2}` of `A` from `\eqref{eq:blockA}`. -/
noncomputable def blockA1 : Matrix (Fin K) (Fin ((K + 1) * (N * N))) ℂ :=
  Matrix.of fun k c ↦ let q := finProdFinEquiv.symm c
    if q.1 = k.castSucc then
      ((sinrFactor (Γ k) : ℝ) : ℂ) * star ((vecMat (channelMat (h k))).ofLp q.2)
    else 0
@[simp, grind =] theorem blockA1_apply_finProd (k : Fin K) (j : Fin (K + 1)) (α : Fin (N * N)) :
    blockA1 h Γ k (finProdFinEquiv (j, α)) =
      if j = k.castSucc then
        ((sinrFactor (Γ k) : ℝ) : ℂ) * star ((vecMat (channelMat (h k))).ofLp α)
      else 0 := by
  change (let q := finProdFinEquiv.symm (finProdFinEquiv (j, α))
    if q.1 = k.castSucc then _ else 0) = _
  simp only [Equiv.symm_apply_apply]

/-- Lower block `A_2 = [I_{N^2}, ..., I_{N^2}] ∈ ℂ^{N^2 × (K+1) N^2}` from `\eqref{eq:blockA}`. -/
def blockA2 (N K : ℕ) : Matrix (Fin (N * N)) (Fin ((K + 1) * (N * N))) ℂ :=
  Matrix.of fun α c ↦ if α = (finProdFinEquiv.symm c).2 then 1 else 0
@[simp, grind =] theorem blockA2_apply_finProd (N K : ℕ) (α : Fin (N * N)) (j : Fin (K + 1))
    (β : Fin (N * N)) : blockA2 N K α (finProdFinEquiv (j, β)) = if α = β then 1 else 0 := by
  change (if α = (finProdFinEquiv.symm (finProdFinEquiv (j, β))).2 then 1 else 0) = _
  simp only [Equiv.symm_apply_apply]

/-- Stacked `W`-coefficient matrix `A = [A_1; A_2]` from `\eqref{eq:blockA}`. -/
noncomputable def blockA : Matrix (Fin (K + N * N)) (Fin ((K + 1) * (N * N))) ℂ :=
  Matrix.of fun r c ↦
    Sum.elim (fun k ↦ blockA1 h Γ k c) (fun α ↦ blockA2 N K α c) ((dualIdxEquiv N K).symm r)
@[simp, grind =] theorem blockA_apply_inl (k : Fin K) (c : Fin ((K + 1) * (N * N))) :
    blockA h Γ (dualIdxEquiv N K (Sum.inl k)) c = blockA1 h Γ k c := by
  change Sum.elim _ _ ((dualIdxEquiv N K).symm (dualIdxEquiv N K (Sum.inl k))) = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inl]
@[simp, grind =] theorem blockA_apply_inr (α : Fin (N * N)) (c : Fin ((K + 1) * (N * N))) :
    blockA h Γ (dualIdxEquiv N K (Sum.inr α)) c = blockA2 N K α c := by
  change Sum.elim _ _ ((dualIdxEquiv N K).symm (dualIdxEquiv N K (Sum.inr α))) = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inr]

/-- Upper block `B_1 ∈ ℂ^{K × N^2}` of `B` from `\eqref{eq:blockB}` with rows `-vec(Q_k)ᴴ`. -/
noncomputable def blockB1 : Matrix (Fin K) (Fin (N * N)) ℂ :=
  Matrix.of fun k α ↦ -star ((vecMat (channelMat (h k))).ofLp α)
@[simp, grind =] theorem blockB1_apply (k : Fin K) (α : Fin (N * N)) :
    blockB1 h k α = -star ((vecMat (channelMat (h k))).ofLp α) := by rfl

/-- Lower block `B_2 = -I_{N^2} ∈ ℂ^{N^2 × N^2}` of `B` from `\eqref{eq:blockB}`. -/
def blockB2 (N : ℕ) : Matrix (Fin (N * N)) (Fin (N * N)) ℂ :=
  -(1 : Matrix (Fin (N * N)) (Fin (N * N)) ℂ)
theorem blockB2_def (N : ℕ) : blockB2 N = -(1 : Matrix (Fin (N * N)) (Fin (N * N)) ℂ) := by rfl
@[simp, grind =] theorem blockB2_apply (N : ℕ) (α β : Fin (N * N)) :
    blockB2 N α β = if α = β then (-1 : ℂ) else 0 := by
  by_cases h0 : α = β <;> simp [blockB2_def, h0]

/-- Stacked `Z`-coefficient matrix `B = [B_1; B_2]` from `\eqref{eq:blockB}`. -/
noncomputable def blockB : Matrix (Fin (K + N * N)) (Fin (N * N)) ℂ :=
  Matrix.of fun r α ↦
    Sum.elim (fun k ↦ blockB1 h k α) (fun β ↦ blockB2 N β α) ((dualIdxEquiv N K).symm r)
@[simp, grind =] theorem blockB_apply_inl (k : Fin K) (α : Fin (N * N)) :
    blockB h (dualIdxEquiv N K (Sum.inl k)) α = blockB1 h k α := by
  change Sum.elim _ _ ((dualIdxEquiv N K).symm (dualIdxEquiv N K (Sum.inl k))) = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inl]
@[simp, grind =] theorem blockB_apply_inr (β α : Fin (N * N)) :
    blockB h (dualIdxEquiv N K (Sum.inr β)) α = blockB2 N β α := by
  change Sum.elim _ _ ((dualIdxEquiv N K).symm (dualIdxEquiv N K (Sum.inr β))) = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inr]

/-- Full linear-constraint matrix `D = [A, B] ∈ ℂ^{(K + N^2) × (K + 2) N^2}` from Appendix B. -/
noncomputable def blockD : Matrix (Fin (K + N * N)) (Fin ((K + 2) * (N * N))) ℂ :=
  Matrix.of fun r c ↦
    Sum.elim (fun cA ↦ blockA h Γ r cA) (fun cB ↦ blockB h r cB) ((primalIdxEquiv N K).symm c)
@[simp, grind =] theorem blockD_apply_inl (r : Fin (K + N * N)) (cA : Fin ((K + 1) * (N * N))) :
    blockD h Γ r (primalIdxEquiv N K (Sum.inl cA)) = blockA h Γ r cA := by
  change Sum.elim _ _ ((primalIdxEquiv N K).symm (primalIdxEquiv N K (Sum.inl cA))) = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inl]
@[simp, grind =] theorem blockD_apply_inr (r : Fin (K + N * N)) (cB : Fin (N * N)) :
    blockD h Γ r (primalIdxEquiv N K (Sum.inr cB)) = blockB h r cB := by
  change Sum.elim _ _ ((primalIdxEquiv N K).symm (primalIdxEquiv N K (Sum.inr cB))) = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inr]

/-- Right-hand side vector `b = [σ_C^2 1_K; 0_{N^2}] ∈ ℂ^{K + N^2}` from Appendix B. -/
noncomputable def blockRHS (N K : ℕ) (σC2 : ℝ) : EuclideanSpace ℂ (Fin (K + N * N)) :=
  vecDual (fun _ : Fin K ↦ (σC2 : ℂ)) (0 : Matrix (Fin N) (Fin N) ℂ)
theorem blockRHS_def (N K : ℕ) (σC2 : ℝ) :
    blockRHS N K σC2 = vecDual (fun _ : Fin K ↦ (σC2 : ℂ)) (0 : Matrix (Fin N) (Fin N) ℂ) := by rfl

private lemma ofLp_sum_apply {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ (Fin n)) (α : Fin n) :
    (∑ i ∈ s, f i).ofLp α = ∑ i ∈ s, (f i).ofLp α := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

private lemma blockA1_mulVec_vecW (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    (blockA1 h Γ *ᵥ (vecW W).ofLp) k =
      ((sinrFactor (Γ k) : ℝ) : ℂ) * ((channelMat (h k))ᴴ * W k.castSucc).trace := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [blockA1_apply_finProd, vecW_ofLp_finProdFinEquiv, ite_mul, zero_mul]
  rw [Finset.sum_eq_single k.castSucc]
  · simp only [↓reduceIte, mul_assoc, ← Finset.mul_sum, sum_star_vecMat_mul_vecMat]
  · intro j _ hj; simp [hj]
  · intro hk; exact (hk (Finset.mem_univ _)).elim

private lemma blockA2_mulVec_vecW (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (α : Fin (N * N)) :
    (blockA2 N K *ᵥ (vecW W).ofLp) α = (vecMat (totalCov W)).ofLp α := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [blockA2_apply_finProd, vecW_ofLp_finProdFinEquiv, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [totalCov_def, vecMat_sum, ofLp_sum_apply]

/-- Exact forward action of `blockD h Γ` on Hermitian `(W, Z)`:
`D [vec(W); vec(Z)] - b = [𝒜(W, Z) - σ_C^2 1; vec(ℬ(W, Z))]`. -/
theorem matVec_blockD_vecPrimal (σC2 : ℝ) {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}
    {Z : Matrix (Fin N) (Fin N) ℂ} (hW : ∀ k : Fin (K + 1), (W k).IsHermitian)
    (hZ : Z.IsHermitian) :
    matVec (blockD h Γ) (vecPrimal W Z) - blockRHS N K σC2 =
      vecDual (fun k ↦ ((opA h Γ W Z k - σC2 : ℝ) : ℂ)) (opB W Z) := by
  ext r; rcases (dualIdxEquiv N K).surjective r with ⟨k | α, rfl⟩
  · simp only [PiLp.sub_apply, matVec_apply, blockRHS_def, vecDual_ofLp_inl]
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (primalIdxEquiv N K), Fintype.sum_sum_type]
    simp only [blockD_apply_inl, blockD_apply_inr, vecPrimal_ofLp_inl, vecPrimal_ofLp_inr,
      blockA_apply_inl, blockB_apply_inl]
    have hB1 : (blockB1 h *ᵥ (vecMat Z).ofLp) k = -((channelMat (h k))ᴴ * Z).trace := by
      rw [Matrix.mulVec, dotProduct, ← sum_star_vecMat_mul_vecMat]
      simp [blockB1_apply, Finset.sum_neg_distrib]
    change (blockA1 h Γ *ᵥ (vecW W).ofLp) k + (blockB1 h *ᵥ (vecMat Z).ofLp) k - (σC2 : ℂ) = _
    rw [blockA1_mulVec_vecW, hB1,
      ← ofReal_hermInner_of_isHermitian (isHermitian_channelMat (h k)) (hW k.castSucc),
      ← ofReal_hermInner_of_isHermitian (isHermitian_channelMat (h k)) hZ, opA_def]
    push_cast; ring
  · simp only [PiLp.sub_apply, matVec_apply, blockRHS_def, vecDual_ofLp_inr, vecMat_zero,
      PiLp.zero_apply, sub_zero]
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (primalIdxEquiv N K), Fintype.sum_sum_type]
    simp only [blockD_apply_inl, blockD_apply_inr, vecPrimal_ofLp_inl, vecPrimal_ofLp_inr,
      blockA_apply_inr, blockB_apply_inr]
    change (blockA2 N K *ᵥ (vecW W).ofLp) α + (blockB2 N *ᵥ (vecMat Z).ofLp) α = _
    rw [blockA2_mulVec_vecW, blockB2_def, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply,
      opB_def, vecMat_sub]
    simp [sub_eq_add_neg]

/-- Exact adjoint action of `blockD h Γ` on the `W`-blocks:
`(Dᴴ [μ; vec(Λ)])_{W_j} = ρ_j μ_j Q_j + Λ` for `j < K` and `Λ` for `j = K`. -/
theorem matAdjVec_blockD_vecDual_W (μ : Fin K → ℂ) (Λ : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin (K + 1)) :
    unvecPrimalW (matAdjVec (blockD h Γ) (vecDual μ Λ)) k =
      Fin.lastCases Λ (fun j ↦ (((sinrFactor (Γ j) : ℝ) : ℂ) * μ j) • channelMat (h j) + Λ) k := by
  ext i j; rw [unvecPrimalW_apply, wBlockIdxEquiv_apply, matAdjVec_apply, Matrix.mulVec,
    dotProduct, ← Equiv.sum_comp (dualIdxEquiv N K), Fintype.sum_sum_type]
  simp only [Matrix.conjTranspose_apply, blockD_apply_inl, blockA_apply_inl, blockA_apply_inr,
    blockA1_apply_finProd, blockA2_apply_finProd, vecDual_ofLp_inl, vecDual_ofLp_inr]
  have hA2 : (∑ β : Fin (N * N),
      star (if β = matIdxEquiv N (i, j) then (1 : ℂ) else 0) * (vecMat Λ).ofLp β) = Λ i j := by
    rw [Finset.sum_eq_single (matIdxEquiv N (i, j))]
    · simp
    · intro β _ hβ; simp [hβ]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hA2]; refine k.lastCases ?_ fun m ↦ ?_
  · rw [Fin.lastCases_last, Finset.sum_eq_zero (fun l _ ↦ by simp [(Fin.castSucc_lt_last l).ne']),
      zero_add]
  · rw [Fin.lastCases_castSucc]
    have hA1 : (∑ l : Fin K,
        star (if m.castSucc = l.castSucc then
          ((sinrFactor (Γ l) : ℝ) : ℂ) * star ((vecMat (channelMat (h l))).ofLp
            (matIdxEquiv N (i, j)))
        else 0) * μ l) = (((sinrFactor (Γ m) : ℝ) : ℂ) * μ m) * channelMat (h m) i j := by
      rw [Finset.sum_eq_single m]
      · rw [ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim), star_mul', star_star,
          vecMat_ofLp_matIdxEquiv, Complex.star_def, Complex.conj_ofReal]; ring
      · intro l _ hlm
        simp [show m.castSucc ≠ l.castSucc from fun hc ↦ hlm (Fin.castSucc_injective K hc).symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hA1]; simp

/-- Exact adjoint action of `blockD h Γ` on the `Z`-block:
`(Dᴴ [μ; vec(Λ)])_Z = -(H Diag(μ) Hᴴ + Λ) = -(∑_k μ_k Q_k + Λ)`. -/
theorem matAdjVec_blockD_vecDual_Z (μ : Fin K → ℂ) (Λ : Matrix (Fin N) (Fin N) ℂ) :
    unvecPrimalZ (matAdjVec (blockD h Γ) (vecDual μ Λ)) =
      -(channelStack h * Matrix.diagonal μ * (channelStack h)ᴴ + Λ) := by
  rw [channelStack_mul_diagonal_mul_conjTranspose]
  ext i j; rw [unvecPrimalZ_apply, matAdjVec_apply, Matrix.mulVec, dotProduct,
    ← Equiv.sum_comp (dualIdxEquiv N K), Fintype.sum_sum_type]
  simp only [Matrix.conjTranspose_apply, blockD_apply_inr, blockB_apply_inl, blockB_apply_inr,
    blockB1_apply, blockB2_apply, vecDual_ofLp_inl, vecDual_ofLp_inr,
    vecMat_ofLp_matIdxEquiv, star_neg, star_star]
  have hB2 : (∑ β : Fin (N * N),
      star (if β = matIdxEquiv N (i, j) then (-1 : ℂ) else 0) * (vecMat Λ).ofLp β) = -Λ i j := by
    rw [Finset.sum_eq_single (matIdxEquiv N (i, j))]
    · simp
    · intro β _ hβ; simp [hβ]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hB2]; simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, neg_add, neg_mul, Finset.sum_neg_distrib]
  congr 1; congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

end BlockOperators

end Papers.arxiv_2410_15358
