module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Camps, Thomas Mach, Raf Vandebril,
   David S. Watkins, "The RQR algorithm", arXiv:2411.17671, https://arxiv.org/abs/2411.17671.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2411_17671.CoreChain
public import Papers.arxiv_2411_17671.Pencils

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type II Adjacent Pole-Swapping Transformations

This module formalizes under standard Lean axioms the Type II adjacent pole-swapping
transformations of the rational QR (RQR) and RQZ algorithms of Camps, Mach, Vandebril, and Watkins
(`arXiv:2411.17671`), operating on `(n + 2) × (n + 2)` unitary Hessenberg pencils
`(A, U.toMatrix)` with `U : DescendingCores (n + 1) 𝕜` over any `RCLike` scalar field `𝕜`.

## Main declarations

* `Papers.arxiv_2411_17671.poleSubblock`: the `2 × 2` pole submatrix extracting rows
  `{k.succ.castSucc, k.succ.succ}` and columns `{k.castSucc.castSucc, k.succ.castSucc}` at swap
  index `k : Fin n`, together with its closed-form formula on `DescendingCores.toMatrix`,
  two-sided `coreBlock` equivariance, single-bulge upper Hessenberg characterization at
  `(k.succ.succ, k.castSucc.castSucc)`, and locality of all non-adjacent subdiagonal poles.
* `Papers.arxiv_2411_17671.exists_scaling_of_upperTriangular_swap`,
  `Papers.arxiv_2411_17671.upperTriangular_pencil_swap`: reusable `2 × 2` upper-triangular
  pencil swap theorem over any field establishing preservation of pole regularity and exact
  transposition of finite, infinite, and homogeneous diagonal poles.
* `Papers.arxiv_2411_17671.TypeTwoSwapResult`,
  `Papers.arxiv_2411_17671.subpencilH_ZFirst`,
  `Papers.arxiv_2411_17671.typeTwoSwapZFirst`: the `Z`-first Type II pole-swapping move for
  `|λ₂| ≤ |λ₁|` via `elimRightLeft` and `DescendingCores.applyRightCore`.
* `Papers.arxiv_2411_17671.subpencilH_QFirst`,
  `Papers.arxiv_2411_17671.typeTwoSwapQFirst`: the dual `Q`-first Type II pole-swapping move for
  `|λ₁| < |λ₂|` via `elimLeftBottom` and `DescendingCores.applyLeftCore`.
* `Papers.arxiv_2411_17671.poleGe`, `Papers.arxiv_2411_17671.typeTwoSwap`: division-free
  projective pole-magnitude dispatch and the unified Type II pole-swapping move permuting the
  projective and finite subdiagonal poles of any regular upper Hessenberg pencil `(A, U.toMatrix)`
  by the adjacent transposition `Equiv.swap k.castSucc k.succ`.

## Source correspondence

* `rqr.tex`, Section 2:
  * Equation `(2.2)` and lines 202–269 (equation `(2.3)`): `poleSubblock`,
    `poleSubblock_toMatrix`, equivariance, single-bulge position `(j + 1, j - 1)`, and
    non-adjacent subdiagonal locality.
  * Lines 273–388 (`|λ₁| ≥ |λ₂|`, `Z`-first turnover): `subpencilH_ZFirst`, `typeTwoSwapZFirst`,
    and its structural and pole-swapping theorems.
  * Lines 389–501 (`|λ₁| < |λ₂|`, `Q`-first turnover): `subpencilH_QFirst`, `typeTwoSwapQFirst`,
    and its structural and pole-swapping theorems.
  * Lines 270–275 and 389 (magnitude-based variant selection): `poleGe`, `typeTwoSwap`,
    `typeTwoSwap_projPole`, and `typeTwoSwap_subdiagPole`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2411_17671

/-! ### 1. The `2 × 2` Pole Subpencil, Equivariance, Bulge Characterization, and Locality -/

section PoleSubblock

/-- The `2 × 2` pole submatrix of an `(n + 2) × (n + 2)` matrix `M` at swap index `k : Fin n`,
extracting rows `![k.succ.castSucc, k.succ.succ]` and columns
`![k.castSucc.castSucc, k.succ.castSucc]`. -/
def poleSubblock {n : ℕ} {R : Type*} (k : Fin n)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) : Matrix (Fin 2) (Fin 2) R :=
  M.submatrix ![k.succ.castSucc, k.succ.succ] ![k.castSucc.castSucc, k.succ.castSucc]

/-- Definitional formula for `poleSubblock`. -/
theorem poleSubblock_def {n : ℕ} {R : Type*} (k : Fin n)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    poleSubblock k M =
      M.submatrix ![k.succ.castSucc, k.succ.succ] ![k.castSucc.castSucc, k.succ.castSucc] := by
  rfl

/-- The `(0, 0)` entry of `poleSubblock k M` is `M k.succ.castSucc k.castSucc.castSucc`. -/
@[simp, grind =]
theorem poleSubblock_apply_zero_zero {n : ℕ} {R : Type*} (k : Fin n)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    poleSubblock k M 0 0 = M k.succ.castSucc k.castSucc.castSucc := by rfl

/-- The `(0, 1)` entry of `poleSubblock k M` is `M k.succ.castSucc k.succ.castSucc`. -/
@[simp, grind =]
theorem poleSubblock_apply_zero_one {n : ℕ} {R : Type*} (k : Fin n)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    poleSubblock k M 0 1 = M k.succ.castSucc k.succ.castSucc := by rfl

/-- The `(1, 0)` entry of `poleSubblock k M` is `M k.succ.succ k.castSucc.castSucc`. -/
@[simp, grind =]
theorem poleSubblock_apply_one_zero {n : ℕ} {R : Type*} (k : Fin n)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    poleSubblock k M 1 0 = M k.succ.succ k.castSucc.castSucc := by rfl

/-- The `(1, 1)` entry of `poleSubblock k M` is `M k.succ.succ k.succ.castSucc`. -/
@[simp, grind =]
theorem poleSubblock_apply_one_one {n : ℕ} {R : Type*} (k : Fin n)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    poleSubblock k M 1 1 = M k.succ.succ k.succ.castSucc := by rfl

/-- The `(0, 0)` entry of `poleSubblock k M` equals `M k.castSucc.succ k.castSucc.castSucc`. -/
theorem poleSubblock_zero_zero_eq_subdiag {n : ℕ} {R : Type*} (k : Fin n)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    poleSubblock k M 0 0 = M k.castSucc.succ k.castSucc.castSucc := by
  rw [poleSubblock_apply_zero_zero, Fin.succ_castSucc]

/-- Pencil evaluation `evalPencil` commutes with `poleSubblock`. -/
@[simp, grind =]
theorem poleSubblock_evalPencil {n : ℕ} {R : Type*} [Ring R] (k : Fin n)
    (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (μ : R) :
    poleSubblock k (evalPencil A B μ) = evalPencil (poleSubblock k A) (poleSubblock k B) μ := by
  rw [poleSubblock_def, poleSubblock_def, poleSubblock_def, submatrix_evalPencil]

/-- For an upper Hessenberg matrix `A`, the `(1, 0)` bulge entry of `poleSubblock k A` vanishes. -/
theorem poleSubblock_one_zero_of_isUpperHessenberg {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) R} (hA : A.IsUpperHessenberg) (k : Fin n) :
    poleSubblock k A 1 0 = 0 := by
  rw [poleSubblock_apply_one_zero]
  exact (Matrix.isUpperHessenberg_fin_iff.mp hA) k.succ.succ k.castSucc.castSucc (by simp)

/-- Closed-form `2 × 2` pole submatrix of `U.toMatrix` for `U : DescendingCores (n + 1) 𝕜`:
`[[U.s k.castSucc, star (U.c k.castSucc) * U.c k.succ], [0, U.s k.succ]]`. -/
theorem poleSubblock_toMatrix {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    poleSubblock k U.toMatrix =
      Matrix.of ![![U.s k.castSucc, star (U.c k.castSucc) * U.c k.succ], ![0, U.s k.succ]] := by
  obtain ⟨h00, h01, h10, h11⟩ := U.poleSubpencil_entries k
  ext i j; fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- Left equivariance of `poleSubblock k` under `(coreMatrix k.succ cQ sQ)ᴴ`. -/
theorem poleSubblock_conjTranspose_coreMatrix_mul {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (k : Fin n) (cQ sQ : 𝕜) (M : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) :
    poleSubblock k ((coreMatrix k.succ cQ sQ)ᴴ * M) = (coreBlock cQ sQ)ᴴ * poleSubblock k M := by
  have hQ := isCoreAt_coreMatrix k.succ (star cQ) (-sQ)
  rw [conjTranspose_coreMatrix, conjTranspose_coreBlock]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, poleSubblock_apply_zero_zero, poleSubblock_apply_zero_one,
      poleSubblock_apply_one_zero, poleSubblock_apply_one_one, hQ.mul_apply_castSucc,
      hQ.mul_apply_succ, coreMatrix_apply_castSucc_castSucc, coreMatrix_apply_castSucc_succ,
      coreMatrix_apply_succ_castSucc, coreMatrix_apply_succ_succ, Matrix.mul_apply,
      Fin.sum_univ_two, coreBlock_apply_zero_zero, coreBlock_apply_zero_one,
      coreBlock_apply_one_zero, coreBlock_apply_one_one]

/-- Right equivariance of `poleSubblock k` under `coreMatrix k.castSucc cZ sZ`. -/
theorem poleSubblock_mul_coreMatrix {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (k : Fin n) (M : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (cZ sZ : 𝕜) :
    poleSubblock k (M * coreMatrix k.castSucc cZ sZ) = poleSubblock k M * coreBlock cZ sZ := by
  have hZ := isCoreAt_coreMatrix k.castSucc cZ sZ
  have hcs : k.succ.castSucc = k.castSucc.succ := (Fin.succ_castSucc k).symm
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, poleSubblock_apply_zero_zero, poleSubblock_apply_zero_one,
      poleSubblock_apply_one_zero, poleSubblock_apply_one_one, hcs, hZ.apply_mul_castSucc,
      hZ.apply_mul_succ, coreMatrix_apply_castSucc_castSucc, coreMatrix_apply_castSucc_succ,
      coreMatrix_apply_succ_castSucc, coreMatrix_apply_succ_succ, Matrix.mul_apply,
      Fin.sum_univ_two, coreBlock_apply_zero_zero, coreBlock_apply_zero_one,
      coreBlock_apply_one_zero, coreBlock_apply_one_one]

/-- Two-sided equivariance of `poleSubblock k` under `(coreMatrix k.succ cQ sQ)ᴴ` and
`coreMatrix k.castSucc cZ sZ`. -/
theorem poleSubblock_conjTranspose_coreMatrix_mul_coreMatrix {n : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] (k : Fin n) (cQ sQ cZ sZ : 𝕜)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) :
    poleSubblock k ((coreMatrix k.succ cQ sQ)ᴴ * M * coreMatrix k.castSucc cZ sZ) =
      (coreBlock cQ sQ)ᴴ * poleSubblock k M * coreBlock cZ sZ := by
  rw [poleSubblock_mul_coreMatrix, poleSubblock_conjTranspose_coreMatrix_mul]

/-- Right multiplication of an upper Hessenberg matrix `A` by `coreMatrix k.castSucc cZ sZ`
vanishes strictly below the subdiagonal except possibly at `(k.succ.succ, k.castSucc.castSucc)`. -/
theorem mul_coreMatrix_castSucc_eq_zero_of_ne_bulge {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (k : Fin n) {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (cZ sZ : 𝕜) {r c : Fin (n + 2)} (hrc : (c : ℕ) + 1 < (r : ℕ))
    (hbulge : (r, c) ≠ (k.succ.succ, k.castSucc.castSucc)) :
    (A * coreMatrix k.castSucc cZ sZ) r c = 0 := by
  refine (isCoreAt_coreMatrix k.castSucc cZ sZ).right_mul_below_subdiag_eq_zero hA hrc ?_
  rintro ⟨hr, hc⟩
  exact hbulge (Prod.ext (Fin.ext (by simpa [Fin.val_succ, Fin.val_castSucc] using hr))
    (Fin.ext (by simpa [Fin.val_castSucc] using hc)))

/-- Left multiplication of an upper Hessenberg matrix `A` by `(coreMatrix k.succ cQ sQ)ᴴ`
vanishes strictly below the subdiagonal except possibly at `(k.succ.succ, k.castSucc.castSucc)`. -/
theorem conjTranspose_coreMatrix_succ_mul_eq_zero_of_ne_bulge {n : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] (k : Fin n) {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    (hA : A.IsUpperHessenberg) (cQ sQ : 𝕜) {r c : Fin (n + 2)} (hrc : (c : ℕ) + 1 < (r : ℕ))
    (hbulge : (r, c) ≠ (k.succ.succ, k.castSucc.castSucc)) :
    ((coreMatrix k.succ cQ sQ)ᴴ * A) r c = 0 := by
  rw [conjTranspose_coreMatrix]
  refine (isCoreAt_coreMatrix k.succ (star cQ) (-sQ)).left_mul_below_subdiag_eq_zero hA hrc ?_
  rintro ⟨hr, hc⟩
  refine hbulge (Prod.ext (Fin.ext (by simpa [Fin.val_succ] using hr)) (Fin.ext ?_))
  simp only [Fin.val_succ] at hc; simp only [Fin.val_castSucc]; omega

/-- Two-sided multiplication `(coreMatrix k.succ cQ sQ)ᴴ * A * coreMatrix k.castSucc cZ sZ` of an
upper Hessenberg matrix `A` vanishes strictly below the subdiagonal away from
`(k.succ.succ, k.castSucc.castSucc)`. -/
theorem conjTranspose_coreMatrix_mul_coreMatrix_eq_zero_of_ne_bulge {n : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] (k : Fin n) {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    (hA : A.IsUpperHessenberg) (cQ sQ cZ sZ : 𝕜) {r c : Fin (n + 2)}
    (hrc : (c : ℕ) + 1 < (r : ℕ)) (hbulge : (r, c) ≠ (k.succ.succ, k.castSucc.castSucc)) :
    ((coreMatrix k.succ cQ sQ)ᴴ * A * coreMatrix k.castSucc cZ sZ) r c = 0 := by
  rw [Matrix.mul_assoc, conjTranspose_coreMatrix]
  set B : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜 := A * coreMatrix k.castSucc cZ sZ
  have hQ := isCoreAt_coreMatrix k.succ (star cQ) (-sQ)
  have hB : ∀ i j : Fin (n + 2), (j : ℕ) + 1 < (i : ℕ) →
      (i, j) ≠ (k.succ.succ, k.castSucc.castSucc) → B i j = 0 :=
    fun i j hij hne ↦ mul_coreMatrix_castSucc_eq_zero_of_ne_bulge k hA cZ sZ hij hne
  by_cases hr1 : r = k.succ.castSucc
  · subst hr1
    have hck : (c : ℕ) < (k : ℕ) := by simp only [Fin.val_castSucc, Fin.val_succ] at hrc; omega
    rw [hQ.mul_apply_castSucc, hB k.succ.castSucc c hrc
        (fun h ↦ by have := congrArg (Fin.val ∘ Prod.fst) h; simp at this),
      hB k.succ.succ c (by simp; omega)
        (fun h ↦ by have := congrArg (Fin.val ∘ Prod.snd) h; simp at this; omega)]
    simp only [mul_zero, add_zero]
  · by_cases hr2 : r = k.succ.succ
    · subst hr2
      have hne_c : c ≠ k.castSucc.castSucc := fun hc ↦ hbulge (Prod.ext rfl hc)
      have hck : (c : ℕ) < (k : ℕ) := by
        have hv : (c : ℕ) ≠ (k : ℕ) := fun hv ↦ hne_c (Fin.ext (by simpa using hv))
        simp only [Fin.val_succ] at hrc; omega
      rw [hQ.mul_apply_succ, hB k.succ.castSucc c (by simp; omega)
          (fun h ↦ by have := congrArg (Fin.val ∘ Prod.fst) h; simp at this),
        hB k.succ.succ c hrc hbulge]
      simp only [mul_zero, add_zero]
    · rw [hQ.mul_apply_of_ne B hr1 hr2 c, hB r c hrc hbulge]

/-- Bulge-equivalence theorem: for upper Hessenberg `A`,
`(coreMatrix k.succ cQ sQ)ᴴ * A * coreMatrix k.castSucc cZ sZ` is upper Hessenberg iff the `(1, 0)`
entry of its `2 × 2` pole submatrix vanishes. -/
theorem isUpperHessenberg_conjTranspose_coreMatrix_mul_coreMatrix_iff {n : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] (k : Fin n) {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    (hA : A.IsUpperHessenberg) (cQ sQ cZ sZ : 𝕜) :
    ((coreMatrix k.succ cQ sQ)ᴴ * A * coreMatrix k.castSucc cZ sZ).IsUpperHessenberg ↔
      poleSubblock k ((coreMatrix k.succ cQ sQ)ᴴ * A * coreMatrix k.castSucc cZ sZ) 1 0 = 0 := by
  refine ⟨fun h ↦ poleSubblock_one_zero_of_isUpperHessenberg h k, fun h0 ↦ ?_⟩
  rw [Matrix.isUpperHessenberg_fin_iff]
  intro r c hrc
  by_cases hbulge : (r, c) = (k.succ.succ, k.castSucc.castSucc)
  · rcases Prod.mk.inj hbulge with ⟨rfl, rfl⟩
    exact (poleSubblock_apply_one_zero k _).symm.trans h0
  · exact conjTranspose_coreMatrix_mul_coreMatrix_eq_zero_of_ne_bulge k hA cQ sQ cZ sZ hrc hbulge

/-- Locality of non-adjacent subdiagonal entries: for every `p : Fin (n + 1)` with
`p ≠ k.castSucc` and `p ≠ k.succ`, the `(p.succ, p.castSucc)` entry is unchanged by
`(coreMatrix k.succ cQ sQ)ᴴ * · * coreMatrix k.castSucc cZ sZ`. -/
theorem conjTranspose_coreMatrix_mul_coreMatrix_subdiag_of_ne {n : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] (k : Fin n) (cQ sQ cZ sZ : 𝕜)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) {p : Fin (n + 1)}
    (hp₁ : p ≠ k.castSucc) (hp₂ : p ≠ k.succ) :
    ((coreMatrix k.succ cQ sQ)ᴴ * M * coreMatrix k.castSucc cZ sZ) p.succ p.castSucc =
      M p.succ p.castSucc := by
  have hcol₁ : p.castSucc ≠ k.castSucc.castSucc := Fin.castSucc_inj.not.mpr hp₁
  have hcol₂ : p.castSucc ≠ k.castSucc.succ := by
    rw [Fin.succ_castSucc]; exact Fin.castSucc_inj.not.mpr hp₂
  have hrow₁ : p.succ ≠ k.succ.castSucc := by
    rw [← Fin.succ_castSucc]; exact Fin.succ_inj.not.mpr hp₁
  have hrow₂ : p.succ ≠ k.succ.succ := Fin.succ_inj.not.mpr hp₂
  rw [(isCoreAt_coreMatrix k.castSucc cZ sZ).apply_mul_of_ne _ p.succ hcol₁ hcol₂,
    conjTranspose_coreMatrix,
    (isCoreAt_coreMatrix k.succ (star cQ) (-sQ)).mul_apply_of_ne M hrow₁ hrow₂ p.castSucc]

/-- Non-adjacent subdiagonal regularity `HasRegularSubdiag` is invariant under
`(coreMatrix k.succ cQ sQ)ᴴ * · * coreMatrix k.castSucc cZ sZ`. -/
theorem hasRegularSubdiag_conjTranspose_coreMatrix_mul_coreMatrix_iff {n : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] (k : Fin n) (cQ sQ cZ sZ : 𝕜)
    (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) {p : Fin (n + 1)}
    (hp₁ : p ≠ k.castSucc) (hp₂ : p ≠ k.succ) :
    HasRegularSubdiag ((coreMatrix k.succ cQ sQ)ᴴ * A * coreMatrix k.castSucc cZ sZ)
        ((coreMatrix k.succ cQ sQ)ᴴ * B * coreMatrix k.castSucc cZ sZ) p ↔
      HasRegularSubdiag A B p := by
  rw [hasRegularSubdiag_iff, hasRegularSubdiag_iff,
    conjTranspose_coreMatrix_mul_coreMatrix_subdiag_of_ne k cQ sQ cZ sZ A hp₁ hp₂,
    conjTranspose_coreMatrix_mul_coreMatrix_subdiag_of_ne k cQ sQ cZ sZ B hp₁ hp₂]

/-- Non-adjacent homogeneous poles `HasHomogPole` are invariant under
`(coreMatrix k.succ cQ sQ)ᴴ * · * coreMatrix k.castSucc cZ sZ`. -/
theorem hasHomogPole_conjTranspose_coreMatrix_mul_coreMatrix_iff {n : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] (k : Fin n) (cQ sQ cZ sZ : 𝕜)
    (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) {p : Fin (n + 1)}
    (hp₁ : p ≠ k.castSucc) (hp₂ : p ≠ k.succ) (α β : 𝕜) :
    HasHomogPole ((coreMatrix k.succ cQ sQ)ᴴ * A * coreMatrix k.castSucc cZ sZ)
        ((coreMatrix k.succ cQ sQ)ᴴ * B * coreMatrix k.castSucc cZ sZ) p α β ↔
      HasHomogPole A B p α β := by
  rw [hasHomogPole_iff, hasHomogPole_iff,
    conjTranspose_coreMatrix_mul_coreMatrix_subdiag_of_ne k cQ sQ cZ sZ A hp₁ hp₂,
    conjTranspose_coreMatrix_mul_coreMatrix_subdiag_of_ne k cQ sQ cZ sZ B hp₁ hp₂]

/-- Non-adjacent finite subdiagonal poles `subdiagPole` are unchanged by
`(coreMatrix k.succ cQ sQ)ᴴ * · * coreMatrix k.castSucc cZ sZ`. -/
theorem subdiagPole_conjTranspose_coreMatrix_mul_coreMatrix_of_ne {n : ℕ} {𝕜 : Type*}
    [Field 𝕜] [StarRing 𝕜] (k : Fin n) (cQ sQ cZ sZ : 𝕜)
    (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) {p : Fin (n + 1)}
    (hp₁ : p ≠ k.castSucc) (hp₂ : p ≠ k.succ) :
    subdiagPole ((coreMatrix k.succ cQ sQ)ᴴ * A * coreMatrix k.castSucc cZ sZ)
        ((coreMatrix k.succ cQ sQ)ᴴ * B * coreMatrix k.castSucc cZ sZ) p =
      subdiagPole A B p := by
  rw [subdiagPole_def, subdiagPole_def,
    conjTranspose_coreMatrix_mul_coreMatrix_subdiag_of_ne k cQ sQ cZ sZ A hp₁ hp₂,
    conjTranspose_coreMatrix_mul_coreMatrix_subdiag_of_ne k cQ sQ cZ sZ B hp₁ hp₂]

/-- Non-adjacent projective subdiagonal poles `projPole` are unchanged by
`(coreMatrix k.succ cQ sQ)ᴴ * · * coreMatrix k.castSucc cZ sZ`. -/
theorem projPole_conjTranspose_coreMatrix_mul_coreMatrix_of_ne {n : ℕ} {𝕜 : Type*}
    [Field 𝕜] [StarRing 𝕜] (k : Fin n) (cQ sQ cZ sZ : 𝕜)
    (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) {p : Fin (n + 1)}
    (hp₁ : p ≠ k.castSucc) (hp₂ : p ≠ k.succ) :
    projPole ((coreMatrix k.succ cQ sQ)ᴴ * A * coreMatrix k.castSucc cZ sZ)
        ((coreMatrix k.succ cQ sQ)ᴴ * B * coreMatrix k.castSucc cZ sZ) p =
      projPole A B p := by
  have hB_eq := conjTranspose_coreMatrix_mul_coreMatrix_subdiag_of_ne k cQ sQ cZ sZ B hp₁ hp₂
  by_cases hb : B p.succ p.castSucc = 0
  · rw [projPole_of_eq_zero (hB_eq.trans hb), projPole_of_eq_zero hb]
  · rw [projPole_of_ne_zero (fun h ↦ hb (hB_eq.symm.trans h)), projPole_of_ne_zero hb,
      subdiagPole_conjTranspose_coreMatrix_mul_coreMatrix_of_ne k cQ sQ cZ sZ A B hp₁ hp₂]

end PoleSubblock

/-! ### 2. Reusable `2 × 2` Upper-Triangular Pencil Swap Lemma -/

section TwoByTwoSwap

/-- Homogeneous `2 × 2` determinant invariance under `Q₂ᴴ * · * Z₂` when `det Q₂ = 1` and
`det Z₂ = 1`. -/
theorem det_homog_two_by_two_of_det_one {R : Type*} [CommRing R] [StarRing R]
    {Q₂ Z₂ : Matrix (Fin 2) (Fin 2) R} (hQ₂ : Q₂.det = 1) (hZ₂ : Z₂.det = 1)
    (A₂ U₂ : Matrix (Fin 2) (Fin 2) R) (α β : R) :
    (β • (Q₂ᴴ * A₂ * Z₂) - α • (Q₂ᴴ * U₂ * Z₂)).det = (β • A₂ - α • U₂).det := by
  have hpen : β • (Q₂ᴴ * A₂ * Z₂) - α • (Q₂ᴴ * U₂ * Z₂) = Q₂ᴴ * (β • A₂ - α • U₂) * Z₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hpen, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hQ₂, hZ₂, star_one,
    one_mul, mul_one]

private lemma pair_swap_of_first_ne {𝔽 : Type*} [Field 𝔽] (x₁ y₁ x₂ y₂ x₁' y₁' x₂' y₂' : 𝔽)
    (hE1 : x₁' * x₂' = x₁ * x₂) (hE3 : x₁' * y₂' + y₁' * x₂' = x₁ * y₂ + y₁ * x₂)
    (hreg₁ : x₁ ≠ 0 ∨ y₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hrel : y₂ * x₁' = x₂ * y₁') :
    ∃ γ : 𝔽, γ ≠ 0 ∧ x₁' = γ * x₂ ∧ y₁' = γ * y₂ ∧ x₂' = γ⁻¹ * x₁ ∧ y₂' = γ⁻¹ * y₁ := by
  let γ : 𝔽 := x₁' / x₂
  have hx₁' : x₁' = γ * x₂ := (div_mul_cancel₀ x₁' hx₂).symm
  have hy₁' : y₁' = γ * y₂ := mul_left_cancel₀ hx₂ <| by linear_combination -hrel + y₂ * hx₁'
  have hγx₂' : γ * x₂' = x₁ := mul_left_cancel₀ hx₂ <| by linear_combination -x₂' * hx₁' + hE1
  have hγy₂' : γ * y₂' = y₁ := mul_left_cancel₀ hx₂ <| by
    linear_combination hE3 - y₂' * hx₁' - x₂' * hy₁' - y₂ * hγx₂'
  have hγ : γ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hγx₂' hγy₂'
    exact hreg₁.elim (fun h ↦ h hγx₂'.symm) (fun h ↦ h hγy₂'.symm)
  exact ⟨γ, hγ, hx₁', hy₁', by rw [← hγx₂', inv_mul_cancel_left₀ hγ],
    by rw [← hγy₂', inv_mul_cancel_left₀ hγ]⟩

private lemma pair_swap_case_one {𝔽 : Type*} [Field 𝔽] {x₁ y₁ x₂ y₂ x₁' y₁' x₂' y₂' : 𝔽}
    (hquad : ∀ α β : 𝔽,
      (β * x₁' - α * y₁') * (β * x₂' - α * y₂') = (β * x₁ - α * y₁) * (β * x₂ - α * y₂))
    (hreg₁ : x₁ ≠ 0 ∨ y₁ ≠ 0) (hreg₂ : x₂ ≠ 0 ∨ y₂ ≠ 0) (hrel : y₂ * x₁' = x₂ * y₁') :
    ∃ γ : 𝔽, γ ≠ 0 ∧ x₁' = γ * x₂ ∧ y₁' = γ * y₂ ∧ x₂' = γ⁻¹ * x₁ ∧ y₂' = γ⁻¹ * y₁ := by
  have hE1 : x₁' * x₂' = x₁ * x₂ := by simpa using hquad 0 1
  have hE2 : y₁' * y₂' = y₁ * y₂ := by simpa using hquad (-1) 0
  have hE3 : x₁' * y₂' + y₁' * x₂' = x₁ * y₂ + y₁ * x₂ := by
    have hsum : (x₁' + y₁') * (x₂' + y₂') = (x₁ + y₁) * (x₂ + y₂) := by simpa using hquad (-1) 1
    linear_combination hsum - hE1 - hE2
  rcases hreg₂ with hx₂ | hy₂
  · exact pair_swap_of_first_ne x₁ y₁ x₂ y₂ x₁' y₁' x₂' y₂' hE1 hE3 hreg₁ hx₂ hrel
  · obtain ⟨γ, hγ, hy₁', hx₁', hy₂', hx₂'⟩ := pair_swap_of_first_ne y₁ x₁ y₂ x₂ y₁' x₁' y₂' x₂'
      hE2 (by linear_combination hE3) hreg₁.symm hy₂ hrel.symm
    exact ⟨γ, hγ, hx₁', hy₁', hx₂', hy₂'⟩

/-- Simultaneous projective scaling theorem for `2 × 2` upper-triangular pencil swaps over any
field `𝔽`: if `A₂, U₂, A₂', U₂'` are upper triangular with identical homogeneous determinants,
regular diagonal pairs `(A₂ 0 0, U₂ 0 0)` and `(A₂ 1 1, U₂ 1 1)`, and either
`U₂ 1 1 * A₂' 0 0 = A₂ 1 1 * U₂' 0 0` or `U₂ 0 0 * A₂' 1 1 = A₂ 0 0 * U₂' 1 1`, then there exists
`γ ≠ 0` such that `(A₂' 0 0, U₂' 0 0) = γ • (A₂ 1 1, U₂ 1 1)` and
`(A₂' 1 1, U₂' 1 1) = γ⁻¹ • (A₂ 0 0, U₂ 0 0)`. -/
theorem exists_scaling_of_upperTriangular_swap {𝔽 : Type*} [Field 𝔽]
    {A₂ U₂ A₂' U₂' : Matrix (Fin 2) (Fin 2) 𝔽}
    (hA₂ : A₂ 1 0 = 0) (hU₂ : U₂ 1 0 = 0) (hA₂' : A₂' 1 0 = 0) (hU₂' : U₂' 1 0 = 0)
    (hdet : ∀ α β : 𝔽, (β • A₂' - α • U₂').det = (β • A₂ - α • U₂).det)
    (hreg₀ : A₂ 0 0 ≠ 0 ∨ U₂ 0 0 ≠ 0) (hreg₁ : A₂ 1 1 ≠ 0 ∨ U₂ 1 1 ≠ 0)
    (hswap : U₂ 1 1 * A₂' 0 0 = A₂ 1 1 * U₂' 0 0 ∨ U₂ 0 0 * A₂' 1 1 = A₂ 0 0 * U₂' 1 1) :
    ∃ γ : 𝔽, γ ≠ 0 ∧
      A₂' 0 0 = γ * A₂ 1 1 ∧ U₂' 0 0 = γ * U₂ 1 1 ∧
      A₂' 1 1 = γ⁻¹ * A₂ 0 0 ∧ U₂' 1 1 = γ⁻¹ * U₂ 0 0 := by
  have hquad : ∀ α β : 𝔽,
      (β * A₂' 0 0 - α * U₂' 0 0) * (β * A₂' 1 1 - α * U₂' 1 1) =
        (β * A₂ 0 0 - α * U₂ 0 0) * (β * A₂ 1 1 - α * U₂ 1 1) := by
    intro α β; have hd := hdet α β
    rw [Matrix.det_fin_two, Matrix.det_fin_two] at hd
    simpa [hA₂, hU₂, hA₂', hU₂'] using hd
  rcases hswap with h₁ | h₂
  · exact pair_swap_case_one hquad hreg₀ hreg₁ h₁
  · have hquad_symm : ∀ α β : 𝔽,
        (β * A₂' 1 1 - α * U₂' 1 1) * (β * A₂' 0 0 - α * U₂' 0 0) =
          (β * A₂ 1 1 - α * U₂ 1 1) * (β * A₂ 0 0 - α * U₂ 0 0) := fun α β ↦ by
      rw [mul_comm (β * A₂' 1 1 - α * U₂' 1 1), mul_comm (β * A₂ 1 1 - α * U₂ 1 1)]
      exact hquad α β
    obtain ⟨δ, hδ, hx₂', hy₂', hx₁', hy₁'⟩ := pair_swap_case_one hquad_symm hreg₁ hreg₀ h₂
    refine ⟨δ⁻¹, inv_ne_zero hδ, hx₁', hy₁', ?_, ?_⟩ <;> simp [hx₂', hy₂']

/-- Complete `2 × 2` upper-triangular pencil swap theorem over any field `𝔽`: regularity of both
diagonal pole pairs is preserved, zero-ness of the `U₂` diagonal entries is transposed, the
diagonal ratios `A₂' i i / U₂' i i` are transposed, and all homogeneous diagonal pole relations
are transposed. -/
theorem upperTriangular_pencil_swap {𝔽 : Type*} [Field 𝔽]
    {A₂ U₂ A₂' U₂' : Matrix (Fin 2) (Fin 2) 𝔽}
    (hA₂ : A₂ 1 0 = 0) (hU₂ : U₂ 1 0 = 0) (hA₂' : A₂' 1 0 = 0) (hU₂' : U₂' 1 0 = 0)
    (hdet : ∀ α β : 𝔽, (β • A₂' - α • U₂').det = (β • A₂ - α • U₂).det)
    (hreg₀ : A₂ 0 0 ≠ 0 ∨ U₂ 0 0 ≠ 0) (hreg₁ : A₂ 1 1 ≠ 0 ∨ U₂ 1 1 ≠ 0)
    (hswap : U₂ 1 1 * A₂' 0 0 = A₂ 1 1 * U₂' 0 0 ∨ U₂ 0 0 * A₂' 1 1 = A₂ 0 0 * U₂' 1 1) :
    ((A₂' 0 0 ≠ 0 ∨ U₂' 0 0 ≠ 0) ∧ (A₂' 1 1 ≠ 0 ∨ U₂' 1 1 ≠ 0)) ∧
      ((U₂' 0 0 = 0 ↔ U₂ 1 1 = 0) ∧ (U₂' 1 1 = 0 ↔ U₂ 0 0 = 0)) ∧
      (A₂' 0 0 / U₂' 0 0 = A₂ 1 1 / U₂ 1 1 ∧ A₂' 1 1 / U₂' 1 1 = A₂ 0 0 / U₂ 0 0) ∧
      ((∀ α β : 𝔽, β * A₂' 0 0 = α * U₂' 0 0 ↔ β * A₂ 1 1 = α * U₂ 1 1) ∧
        (∀ α β : 𝔽, β * A₂' 1 1 = α * U₂' 1 1 ↔ β * A₂ 0 0 = α * U₂ 0 0)) := by
  obtain ⟨γ, hγ, ha₀, hu₀, ha₁, hu₁⟩ :=
    exists_scaling_of_upperTriangular_swap hA₂ hU₂ hA₂' hU₂' hdet hreg₀ hreg₁ hswap
  have hγinv : γ⁻¹ ≠ 0 := inv_ne_zero hγ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact hreg₁.elim (fun h ↦ Or.inl (ha₀ ▸ mul_ne_zero hγ h))
      (fun h ↦ Or.inr (hu₀ ▸ mul_ne_zero hγ h))
  · exact hreg₀.elim (fun h ↦ Or.inl (ha₁ ▸ mul_ne_zero hγinv h))
      (fun h ↦ Or.inr (hu₁ ▸ mul_ne_zero hγinv h))
  · rw [hu₀, mul_eq_zero]; exact ⟨fun h ↦ h.resolve_left hγ, Or.inr⟩
  · rw [hu₁, mul_eq_zero]; exact ⟨fun h ↦ h.resolve_left hγinv, Or.inr⟩
  · rw [ha₀, hu₀, mul_div_mul_left _ _ hγ]
  · rw [ha₁, hu₁, mul_div_mul_left _ _ hγinv]
  · intro α β; rw [ha₀, hu₀, mul_left_comm β γ, mul_left_comm α γ]; exact mul_right_inj' hγ
  · intro α β; rw [ha₁, hu₁, mul_left_comm β γ⁻¹, mul_left_comm α γ⁻¹]
    exact mul_right_inj' hγinv

private def SwapsAdjacentPoles {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    (A B A' B' : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝔽) (k : Fin n) : Prop :=
  (HasRegularSubdiag A' B' k.castSucc ∧ HasRegularSubdiag A' B' k.succ) ∧
    (subdiagPole A' B' k.castSucc = subdiagPole A B k.succ ∧
      subdiagPole A' B' k.succ = subdiagPole A B k.castSucc) ∧
    (projPole A' B' k.castSucc = projPole A B k.succ ∧
      projPole A' B' k.succ = projPole A B k.castSucc) ∧
    ((∀ α β : 𝔽, HasHomogPole A' B' k.castSucc α β ↔ HasHomogPole A B k.succ α β) ∧
      (∀ α β : 𝔽, HasHomogPole A' B' k.succ α β ↔ HasHomogPole A B k.castSucc α β))

private lemma poleSubblock_swap_bridge {n : ℕ} {𝔽 : Type*} [Field 𝔽] (k : Fin n)
    {A B A' B' : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝔽}
    (hA₂ : poleSubblock k A 1 0 = 0) (hB₂ : poleSubblock k B 1 0 = 0)
    (hA₂' : poleSubblock k A' 1 0 = 0) (hB₂' : poleSubblock k B' 1 0 = 0)
    (hdet : ∀ α β : 𝔽,
      (β • poleSubblock k A' - α • poleSubblock k B').det =
        (β • poleSubblock k A - α • poleSubblock k B).det)
    (hreg₁ : HasRegularSubdiag A B k.castSucc) (hreg₂ : HasRegularSubdiag A B k.succ)
    (hswap :
      poleSubblock k B 1 1 * poleSubblock k A' 0 0 =
          poleSubblock k A 1 1 * poleSubblock k B' 0 0 ∨
        poleSubblock k B 0 0 * poleSubblock k A' 1 1 =
          poleSubblock k A 0 0 * poleSubblock k B' 1 1) :
    SwapsAdjacentPoles A B A' B' k := by
  have hcs : k.castSucc.succ = k.succ.castSucc := Fin.succ_castSucc k
  have hreg₀' : poleSubblock k A 0 0 ≠ 0 ∨ poleSubblock k B 0 0 ≠ 0 := by
    rw [poleSubblock_apply_zero_zero, poleSubblock_apply_zero_zero, ← hcs]
    exact hasRegularSubdiag_iff.mp hreg₁
  have hreg₁' : poleSubblock k A 1 1 ≠ 0 ∨ poleSubblock k B 1 1 ≠ 0 := by
    rw [poleSubblock_apply_one_one, poleSubblock_apply_one_one]
    exact hasRegularSubdiag_iff.mp hreg₂
  obtain ⟨⟨hr₀, hr₁⟩, ⟨hz₀, hz₁⟩, ⟨hd₀, hd₁⟩, ⟨hh₀, hh₁⟩⟩ :=
    upperTriangular_pencil_swap hA₂ hB₂ hA₂' hB₂' hdet hreg₀' hreg₁' hswap
  rw [poleSubblock_apply_zero_zero, poleSubblock_apply_zero_zero, ← hcs] at hr₀
  rw [poleSubblock_apply_one_one, poleSubblock_apply_one_one] at hr₁
  rw [poleSubblock_apply_zero_zero, poleSubblock_apply_one_one, ← hcs] at hz₀
  rw [poleSubblock_apply_one_one, poleSubblock_apply_zero_zero, ← hcs] at hz₁
  have hsd₀ : subdiagPole A' B' k.castSucc = subdiagPole A B k.succ := by
    rw [subdiagPole_def, subdiagPole_def, hcs]; exact hd₀
  have hsd₁ : subdiagPole A' B' k.succ = subdiagPole A B k.castSucc := by
    rw [subdiagPole_def, subdiagPole_def, hcs]; exact hd₁
  refine ⟨⟨hasRegularSubdiag_iff.mpr hr₀, hasRegularSubdiag_iff.mpr hr₁⟩, ⟨hsd₀, hsd₁⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_cases hb : B k.succ.succ k.succ.castSucc = 0
    · rw [projPole_of_eq_zero (hz₀.mpr hb), projPole_of_eq_zero hb]
    · rw [projPole_of_ne_zero (fun h ↦ hb (hz₀.mp h)), projPole_of_ne_zero hb, hsd₀]
  · by_cases hb : B k.castSucc.succ k.castSucc.castSucc = 0
    · rw [projPole_of_eq_zero (hz₁.mpr hb), projPole_of_eq_zero hb]
    · rw [projPole_of_ne_zero (fun h ↦ hb (hz₁.mp h)), projPole_of_ne_zero hb, hsd₁]
  · intro α β; rw [hasHomogPole_iff, hasHomogPole_iff, hcs]; exact hh₀ α β
  · intro α β; rw [hasHomogPole_iff, hasHomogPole_iff, hcs]; exact hh₁ α β

end TwoByTwoSwap

/-! ### 3. Result Bundle and Case 1: `Z`-First Swap (`|λ₂| ≤ |λ₁|`, `typeTwoSwapZFirst`) -/

section TypeTwoSwapZFirst

/-- Output of an adjacent Type II pole-swapping move on an `(n + 2) × (n + 2)` pencil
`(A, U.toMatrix)` at swap index `k : Fin n`. -/
structure TypeTwoSwapResult (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] where
  /-- Transformed matrix `A' = (coreMatrix k.succ cQ sQ)ᴴ * A * coreMatrix k.castSucc cZ sZ`. -/
  A' : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜
  /-- Updated compact descending core chain representing `Qᴴ * U.toMatrix * Z`. -/
  U' : DescendingCores (n + 1) 𝕜
  /-- Cosine parameter of the left core transformation `Q = coreMatrix k.succ cQ sQ`. -/
  cQ : 𝕜
  /-- Sine parameter of the left core transformation `Q = coreMatrix k.succ cQ sQ`. -/
  sQ : 𝕜
  /-- Cosine parameter of the right core transformation `Z = coreMatrix k.castSucc cZ sZ`. -/
  cZ : 𝕜
  /-- Sine parameter of the right core transformation `Z = coreMatrix k.castSucc cZ sZ`. -/
  sZ : 𝕜

private lemma swapsAdjacentPoles_of_result {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) (res : TypeTwoSwapResult n 𝕜)
    (hA'_eq : res.A' = (coreMatrix k.succ res.cQ res.sQ)ᴴ * A * coreMatrix k.castSucc res.cZ res.sZ)
    (hU'_eq : res.U'.toMatrix =
      (coreMatrix k.succ res.cQ res.sQ)ᴴ * U.toMatrix * coreMatrix k.castSucc res.cZ res.sZ)
    (hQ : res.cQ * star res.cQ + res.sQ * star res.sQ = 1)
    (hZ : res.cZ * star res.cZ + res.sZ * star res.sZ = 1)
    (hA' : res.A'.IsUpperHessenberg)
    (hreg₁ : HasRegularSubdiag A U.toMatrix k.castSucc)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ)
    (hswap :
      poleSubblock k U.toMatrix 1 1 * poleSubblock k res.A' 0 0 =
          poleSubblock k A 1 1 * poleSubblock k res.U'.toMatrix 0 0 ∨
        poleSubblock k U.toMatrix 0 0 * poleSubblock k res.A' 1 1 =
          poleSubblock k A 0 0 * poleSubblock k res.U'.toMatrix 1 1) :
    SwapsAdjacentPoles A U.toMatrix res.A' res.U'.toMatrix k := by
  have hQ_det : (coreBlock res.cQ res.sQ).det = 1 := by rw [det_coreBlock, hQ]
  have hZ_det : (coreBlock res.cZ res.sZ).det = 1 := by rw [det_coreBlock, hZ]
  have hdet : ∀ α β : 𝕜,
      (β • poleSubblock k res.A' - α • poleSubblock k res.U'.toMatrix).det =
        (β • poleSubblock k A - α • poleSubblock k U.toMatrix).det := fun α β ↦ by
    rw [hA'_eq, hU'_eq, poleSubblock_conjTranspose_coreMatrix_mul_coreMatrix,
      poleSubblock_conjTranspose_coreMatrix_mul_coreMatrix]
    exact det_homog_two_by_two_of_det_one hQ_det hZ_det _ _ α β
  exact poleSubblock_swap_bridge k
    (poleSubblock_one_zero_of_isUpperHessenberg hA k)
    (poleSubblock_one_zero_of_isUpperHessenberg U.isUpperHessenberg k)
    (poleSubblock_one_zero_of_isUpperHessenberg hA' k)
    (poleSubblock_one_zero_of_isUpperHessenberg res.U'.isUpperHessenberg k)
    hdet hreg₁ hreg₂ hswap

/-- Top-row entries `(h₀₀, h₀₁)` of the shifted `2 × 2` pole subpencil
`H = U.s k.succ • A₂ - A k.succ.succ k.succ.castSucc • U₂` in the `Z`-first Type II pole swap. -/
def subpencilH_ZFirst {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    𝕜 × 𝕜 :=
  (U.s k.succ * A k.succ.castSucc k.castSucc.castSucc -
      A k.succ.succ k.succ.castSucc * U.s k.castSucc,
   U.s k.succ * A k.succ.castSucc k.succ.castSucc -
      A k.succ.succ k.succ.castSucc * (star (U.c k.castSucc) * U.c k.succ))

/-- Definitional formula for `subpencilH_ZFirst`. -/
theorem subpencilH_ZFirst_def {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    subpencilH_ZFirst A U k =
      (U.s k.succ * A k.succ.castSucc k.castSucc.castSucc -
          A k.succ.succ k.succ.castSucc * U.s k.castSucc,
       U.s k.succ * A k.succ.castSucc k.succ.castSucc -
          A k.succ.succ k.succ.castSucc * (star (U.c k.castSucc) * U.c k.succ)) := by rfl

/-- First component `h₀₀` of `subpencilH_ZFirst A U k`. -/
@[simp, grind =]
theorem subpencilH_ZFirst_fst {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (subpencilH_ZFirst A U k).1 =
      U.s k.succ * A k.succ.castSucc k.castSucc.castSucc -
        A k.succ.succ k.succ.castSucc * U.s k.castSucc := by rfl

/-- Second component `h₀₁` of `subpencilH_ZFirst A U k`. -/
@[simp, grind =]
theorem subpencilH_ZFirst_snd {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (subpencilH_ZFirst A U k).2 =
      U.s k.succ * A k.succ.castSucc k.succ.castSucc -
        A k.succ.succ k.succ.castSucc * (star (U.c k.castSucc) * U.c k.succ) := by rfl

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Case 1 (`Z`-first) Type II pole-swapping move at swap index `k : Fin n`:
annihilates `(subpencilH_ZFirst A U k).1` on the right via `elimRightLeft`, shifts `Z` across `U`
via `DescendingCores.applyRightCore` to extract `Q`, and returns `A' = Qᴴ * A * Z` with `U'`. -/
noncomputable def typeTwoSwapZFirst
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    TypeTwoSwapResult n 𝕜 :=
  let h := subpencilH_ZFirst A U k
  let pZ := elimRightLeft h.1 h.2
  have hZ : pZ.1 * star pZ.1 + pZ.2 * star pZ.2 = 1 :=
    coreUnitary_iff_norm_sq.mpr (norm_sq_elimRightLeft h.1 h.2)
  let res := U.applyRightCore k pZ.1 pZ.2 hZ
  { A' := (coreMatrix k.succ res.1 res.2.1)ᴴ * A * coreMatrix k.castSucc pZ.1 pZ.2
    U' := res.2.2, cQ := res.1, sQ := res.2.1, cZ := pZ.1, sZ := pZ.2 }

/-- Formula for the transformed matrix `(typeTwoSwapZFirst A U k).A'`. -/
theorem typeTwoSwapZFirst_A'
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (typeTwoSwapZFirst A U k).A' =
      (coreMatrix k.succ (typeTwoSwapZFirst A U k).cQ (typeTwoSwapZFirst A U k).sQ)ᴴ * A *
        coreMatrix k.castSucc (typeTwoSwapZFirst A U k).cZ (typeTwoSwapZFirst A U k).sZ := by rfl

/-- Unit-norm identity for `(cQ, sQ)` in `typeTwoSwapZFirst`. -/
theorem typeTwoSwapZFirst_unitaryQ
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (typeTwoSwapZFirst A U k).cQ * star (typeTwoSwapZFirst A U k).cQ +
      (typeTwoSwapZFirst A U k).sQ * star (typeTwoSwapZFirst A U k).sQ = 1 :=
  U.applyRightCore_out_unitary k
    (coreUnitary_iff_norm_sq.mpr
      (norm_sq_elimRightLeft (subpencilH_ZFirst A U k).1 (subpencilH_ZFirst A U k).2))

/-- Unit-norm identity for `(cZ, sZ)` in `typeTwoSwapZFirst`. -/
theorem typeTwoSwapZFirst_unitaryZ
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (typeTwoSwapZFirst A U k).cZ * star (typeTwoSwapZFirst A U k).cZ +
      (typeTwoSwapZFirst A U k).sZ * star (typeTwoSwapZFirst A U k).sZ = 1 :=
  coreUnitary_iff_norm_sq.mpr
    (norm_sq_elimRightLeft (subpencilH_ZFirst A U k).1 (subpencilH_ZFirst A U k).2)

/-- Non-overlapping core cosine parameters of `U` are unchanged by `typeTwoSwapZFirst`. -/
theorem typeTwoSwapZFirst_c_of_ne
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {j : Fin (n + 1)} (hj₁ : j ≠ k.castSucc) (hj₂ : j ≠ k.succ) :
    (typeTwoSwapZFirst A U k).U'.c j = U.c j :=
  U.applyRightCore_c_of_ne k (typeTwoSwapZFirst_unitaryZ A U k) hj₁ hj₂

/-- Non-overlapping core sine parameters of `U` are unchanged by `typeTwoSwapZFirst`. -/
theorem typeTwoSwapZFirst_s_of_ne
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {j : Fin (n + 1)} (hj₁ : j ≠ k.castSucc) (hj₂ : j ≠ k.succ) :
    (typeTwoSwapZFirst A U k).U'.s j = U.s j :=
  U.applyRightCore_s_of_ne k (typeTwoSwapZFirst_unitaryZ A U k) hj₁ hj₂

/-- Exact descending-core matrix update identity for `typeTwoSwapZFirst`. -/
theorem typeTwoSwapZFirst_toMatrix
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (typeTwoSwapZFirst A U k).U'.toMatrix =
      (coreMatrix k.succ (typeTwoSwapZFirst A U k).cQ (typeTwoSwapZFirst A U k).sQ)ᴴ *
        U.toMatrix *
        coreMatrix k.castSucc (typeTwoSwapZFirst A U k).cZ (typeTwoSwapZFirst A U k).sZ := by
  let res := typeTwoSwapZFirst A U k
  have hTurn : U.toMatrix * coreMatrix k.castSucc res.cZ res.sZ =
      coreMatrix k.succ res.cQ res.sQ * res.U'.toMatrix :=
    U.applyRightCore_eq k (typeTwoSwapZFirst_unitaryZ A U k)
  calc
    res.U'.toMatrix =
        ((coreMatrix k.succ res.cQ res.sQ)ᴴ * coreMatrix k.succ res.cQ res.sQ) *
          res.U'.toMatrix := by
      rw [conjTranspose_coreMatrix_mul_self k.succ (typeTwoSwapZFirst_unitaryQ A U k),
        Matrix.one_mul]
    _ = (coreMatrix k.succ res.cQ res.sQ)ᴴ *
          (coreMatrix k.succ res.cQ res.sQ * res.U'.toMatrix) := Matrix.mul_assoc _ _ _
    _ = (coreMatrix k.succ res.cQ res.sQ)ᴴ * U.toMatrix * coreMatrix k.castSucc res.cZ res.sZ := by
      rw [← hTurn, Matrix.mul_assoc]

/-- `typeTwoSwapZFirst` produces a pencil unitarily equivalent to `(A, U.toMatrix)`. -/
theorem typeTwoSwapZFirst_areUnitarilyEquiv
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    AreUnitarilyEquiv A U.toMatrix
      (typeTwoSwapZFirst A U k).A' (typeTwoSwapZFirst A U k).U'.toMatrix := by
  rw [typeTwoSwapZFirst_A', typeTwoSwapZFirst_toMatrix]
  exact areUnitarilyEquiv_conjTranspose_mul_mul A U.toMatrix
    (coreMatrix_mem_unitaryGroup k.succ (typeTwoSwapZFirst_unitaryQ A U k))
    (coreMatrix_mem_unitaryGroup k.castSucc (typeTwoSwapZFirst_unitaryZ A U k))

private lemma zFirst_col_zero_eq_zero
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    U.s k.succ * poleSubblock k (typeTwoSwapZFirst A U k).A' 0 0 =
        A k.succ.succ k.succ.castSucc *
          poleSubblock k (typeTwoSwapZFirst A U k).U'.toMatrix 0 0 ∧
      U.s k.succ * poleSubblock k (typeTwoSwapZFirst A U k).A' 1 0 = 0 := by
  let res := typeTwoSwapZFirst A U k
  let A₂ := poleSubblock k A
  let U₂ := poleSubblock k U.toMatrix
  let Q₂ := coreBlock res.cQ res.sQ
  let Z₂ := coreBlock res.cZ res.sZ
  let H : Matrix (Fin 2) (Fin 2) 𝕜 := U.s k.succ • A₂ - A₂ 1 1 • U₂
  have hA₂_10 : A₂ 1 0 = 0 := poleSubblock_one_zero_of_isUpperHessenberg hA k
  obtain ⟨hu00, hu01, hu10, hu11⟩ := U.poleSubpencil_entries k
  have hH00 : H 0 0 = (subpencilH_ZFirst A U k).1 := by
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, A₂, U₂,
      poleSubblock_apply_zero_zero, poleSubblock_apply_one_one, hu00, subpencilH_ZFirst_fst]
  have hH01 : H 0 1 = (subpencilH_ZFirst A U k).2 := by
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, A₂, U₂,
      poleSubblock_apply_zero_one, poleSubblock_apply_one_one, hu01, subpencilH_ZFirst_snd]
  have hH10 : H 1 0 = 0 := by
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hA₂_10, U₂,
      poleSubblock_apply_one_zero, hu10, mul_zero, sub_zero]
  have hH11 : H 1 1 = 0 := by
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, U₂,
      poleSubblock_apply_one_one, hu11]; ring
  have hHZ_00 : (H * Z₂) 0 0 = 0 := by
    have hvec : (![H 0 0, H 0 1] ᵥ* Z₂) 0 = 0 := by
      rw [hH00, hH01]
      change (![(subpencilH_ZFirst A U k).1, (subpencilH_ZFirst A U k).2] ᵥ*
        coreBlock (elimRightLeft (subpencilH_ZFirst A U k).1 (subpencilH_ZFirst A U k).2).1
          (elimRightLeft (subpencilH_ZFirst A U k).1 (subpencilH_ZFirst A U k).2).2) 0 = 0
      rw [vecMul_coreBlock_elimRightLeft]; rfl
    simpa only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.mul_apply] using hvec
  have hHZ_10 : (H * Z₂) 1 0 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hH10, hH11, zero_mul, add_zero]
  have hQHZ_col0 : ∀ i : Fin 2, (Q₂ᴴ * H * Z₂) i 0 = 0 := fun i ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hHZ_00, hHZ_10,
      mul_zero, mul_zero, add_zero]
  have hQHZ_eq : Q₂ᴴ * H * Z₂ =
      U.s k.succ • poleSubblock k res.A' - A₂ 1 1 • poleSubblock k res.U'.toMatrix := by
    dsimp only [res]
    rw [typeTwoSwapZFirst_A', typeTwoSwapZFirst_toMatrix,
      poleSubblock_conjTranspose_coreMatrix_mul_coreMatrix,
      poleSubblock_conjTranspose_coreMatrix_mul_coreMatrix]
    simp only [H, A₂, U₂, Q₂, Z₂, res, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  have hU'_10 : poleSubblock k res.U'.toMatrix 1 0 = 0 :=
    poleSubblock_one_zero_of_isUpperHessenberg res.U'.isUpperHessenberg k
  refine ⟨?_, ?_⟩
  · have h0 := hQHZ_col0 0
    rw [hQHZ_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, sub_eq_zero] at h0
    exact h0
  · have h1 := hQHZ_col0 1
    rw [hQHZ_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, hU'_10, mul_zero, sub_zero] at h1
    exact h1

private lemma coreMatrix_fin3_diag_col_zero (cA cB cZ : 𝕜) :
    (coreMatrix (0 : Fin 2) cA 0 * coreMatrix (1 : Fin 2) cB 0 *
        coreMatrix (0 : Fin 2) cZ 0) 1 0 = 0 ∧
      (coreMatrix (0 : Fin 2) cA 0 * coreMatrix (1 : Fin 2) cB 0 *
        coreMatrix (0 : Fin 2) cZ 0) 2 0 = 0 := by
  have h0 : ∀ (c : 𝕜) (i : Fin 3), i ≠ 0 → coreMatrix (0 : Fin 2) c 0 i 0 = 0 := by
    intro c i hi; fin_cases i
    · exact absurd rfl hi
    · exact coreMatrix_apply_succ_castSucc (0 : Fin 2) c 0
    · rw [coreMatrix_apply_of_ne_row (by decide) (by decide)]; rfl
  have hB : ∀ i : Fin 3, i ≠ 0 → coreMatrix (1 : Fin 2) cB 0 i 0 = 0 := fun i hi ↦ by
    rw [coreMatrix_apply_of_ne_col (by decide) (by decide)]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have hAB : ∀ i : Fin 3, i ≠ 0 →
      (coreMatrix (0 : Fin 2) cA 0 * coreMatrix (1 : Fin 2) cB 0) i 0 = 0 := fun i hi ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [h0 cA i hi, zero_mul]
    · intro l _ hl0; rw [hB l hl0, mul_zero]
    · exact fun hm ↦ absurd (Finset.mem_univ 0) hm
  have hABZ : ∀ i : Fin 3, i ≠ 0 →
      (coreMatrix (0 : Fin 2) cA 0 * coreMatrix (1 : Fin 2) cB 0 *
        coreMatrix (0 : Fin 2) cZ 0) i 0 = 0 := fun i hi ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [hAB i hi, zero_mul]
    · intro l _ hl0; rw [h0 cZ l hl0, mul_zero]
    · exact fun hm ↦ absurd (Finset.mem_univ 0) hm
  exact ⟨hABZ 1 (by decide), hABZ 2 (by decide)⟩

private lemma applyRightCore_sOut_eq_zero_of_s_eq_zero
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) {cZ sZ : 𝕜}
    (hZ : cZ * star cZ + sZ * star sZ = 1)
    (hs₁ : U.s k.castSucc = 0) (hs₂ : U.s k.succ = 0) (hsZ : sZ = 0) :
    (U.applyRightCore k cZ sZ hZ).2.1 = 0 := by
  let M : Matrix (Fin 3) (Fin 3) 𝕜 :=
    coreMatrix (0 : Fin 2) (U.c k.castSucc) (U.s k.castSucc) *
      coreMatrix (1 : Fin 2) (U.c k.succ) (U.s k.succ) * coreMatrix (0 : Fin 2) cZ sZ
  have hdef : (U.applyRightCore k cZ sZ hZ).2.1 = (elimLeftBottom (M 1 0) (M 2 0)).2 := rfl
  have hM : M 1 0 = 0 ∧ M 2 0 = 0 := by
    dsimp only [M]; rw [hs₁, hs₂, hsZ]
    exact coreMatrix_fin3_diag_col_zero (U.c k.castSucc) (U.c k.succ) cZ
  rw [hdef, hM.1, hM.2, elimLeftBottom_def]; simp

/-- Bulge annihilation for `typeTwoSwapZFirst`: when `A` is upper Hessenberg and either
`U.s k.succ ≠ 0` or `U.s k.castSucc = 0`, `(typeTwoSwapZFirst A U k).A'` is upper Hessenberg. -/
theorem typeTwoSwapZFirst_isUpperHessenberg
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) (hs : U.s k.succ ≠ 0 ∨ U.s k.castSucc = 0) :
    (typeTwoSwapZFirst A U k).A'.IsUpperHessenberg := by
  rw [typeTwoSwapZFirst_A',
    isUpperHessenberg_conjTranspose_coreMatrix_mul_coreMatrix_iff k hA]
  by_cases hs₂ : U.s k.succ = 0
  · have hs₁ : U.s k.castSucc = 0 := hs.resolve_left (not_not.mpr hs₂)
    have hh₀₀ : (subpencilH_ZFirst A U k).1 = 0 := by
      rw [subpencilH_ZFirst_fst, hs₁, hs₂, zero_mul, mul_zero, sub_zero]
    have hsZ : (typeTwoSwapZFirst A U k).sZ = 0 := by
      change (elimRightLeft (subpencilH_ZFirst A U k).1 (subpencilH_ZFirst A U k).2).2 = 0
      rw [hh₀₀, elimRightLeft_def]; split_ifs <;> simp
    have hsQ : (typeTwoSwapZFirst A U k).sQ = 0 :=
      applyRightCore_sOut_eq_zero_of_s_eq_zero U k
        (typeTwoSwapZFirst_unitaryZ A U k) hs₁ hs₂ hsZ
    have hA₂_10 : poleSubblock k A 1 0 = 0 := poleSubblock_one_zero_of_isUpperHessenberg hA k
    rw [poleSubblock_conjTranspose_coreMatrix_mul_coreMatrix, hsQ, hsZ]
    simp only [conjTranspose_coreBlock, neg_zero, Matrix.mul_apply, Fin.sum_univ_two,
      coreBlock_apply_zero_zero, coreBlock_apply_one_zero, coreBlock_apply_one_one, hA₂_10,
      mul_zero, zero_mul, add_zero]
  · exact (mul_eq_zero.mp (zFirst_col_zero_eq_zero hA U k).2).resolve_left hs₂

/-- When `A` is upper Hessenberg and `U.s k.succ ≠ 0 ∨ U.s k.castSucc = 0`,
`typeTwoSwapZFirst` produces a unitary Hessenberg pencil. -/
theorem typeTwoSwapZFirst_isUnitaryHessenbergPencil
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) (hs : U.s k.succ ≠ 0 ∨ U.s k.castSucc = 0) :
    IsUnitaryHessenbergPencil
      (typeTwoSwapZFirst A U k).A' (typeTwoSwapZFirst A U k).U'.toMatrix := by
  rw [isUnitaryHessenbergPencil_iff]
  exact ⟨typeTwoSwapZFirst_isUpperHessenberg hA U k hs,
    (typeTwoSwapZFirst A U k).U'.isUpperHessenberg,
    (typeTwoSwapZFirst A U k).U'.mem_unitaryGroup⟩

private lemma zFirst_swap_all
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) (hs : U.s k.succ ≠ 0 ∨ U.s k.castSucc = 0)
    (hreg₁ : HasRegularSubdiag A U.toMatrix k.castSucc)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) :
    SwapsAdjacentPoles A U.toMatrix
      (typeTwoSwapZFirst A U k).A' (typeTwoSwapZFirst A U k).U'.toMatrix k := by
  refine swapsAdjacentPoles_of_result hA U k (typeTwoSwapZFirst A U k)
    (typeTwoSwapZFirst_A' A U k) (typeTwoSwapZFirst_toMatrix A U k)
    (typeTwoSwapZFirst_unitaryQ A U k) (typeTwoSwapZFirst_unitaryZ A U k)
    (typeTwoSwapZFirst_isUpperHessenberg hA U k hs) hreg₁ hreg₂ (Or.inl ?_)
  rw [poleSubblock_apply_one_one, poleSubblock_apply_one_one, (U.poleSubpencil_entries k).2.2.2]
  exact (zFirst_col_zero_eq_zero hA U k).1

/-- `typeTwoSwapZFirst` preserves subdiagonal regularity at both `k.castSucc` and `k.succ`. -/
theorem typeTwoSwapZFirst_hasRegularSubdiag
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) (hs : U.s k.succ ≠ 0 ∨ U.s k.castSucc = 0)
    (hreg₁ : HasRegularSubdiag A U.toMatrix k.castSucc)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) :
    HasRegularSubdiag (typeTwoSwapZFirst A U k).A' (typeTwoSwapZFirst A U k).U'.toMatrix
        k.castSucc ∧
      HasRegularSubdiag (typeTwoSwapZFirst A U k).A' (typeTwoSwapZFirst A U k).U'.toMatrix
        k.succ :=
  (zFirst_swap_all hA U k hs hreg₁ hreg₂).1

/-- `typeTwoSwapZFirst` swaps the projective poles `projPole` at `k.castSucc` and `k.succ`. -/
theorem typeTwoSwapZFirst_projPole_swap
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) (hs : U.s k.succ ≠ 0 ∨ U.s k.castSucc = 0)
    (hreg₁ : HasRegularSubdiag A U.toMatrix k.castSucc)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) :
    projPole (typeTwoSwapZFirst A U k).A' (typeTwoSwapZFirst A U k).U'.toMatrix k.castSucc =
        projPole A U.toMatrix k.succ ∧
      projPole (typeTwoSwapZFirst A U k).A' (typeTwoSwapZFirst A U k).U'.toMatrix k.succ =
        projPole A U.toMatrix k.castSucc :=
  (zFirst_swap_all hA U k hs hreg₁ hreg₂).2.2.1

/-- `typeTwoSwapZFirst` swaps the finite subdiagonal ratios `subdiagPole` at `k.castSucc` and
`k.succ`. -/
theorem typeTwoSwapZFirst_subdiagPole_swap
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) (hs : U.s k.succ ≠ 0 ∨ U.s k.castSucc = 0)
    (hreg₁ : HasRegularSubdiag A U.toMatrix k.castSucc)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) :
    subdiagPole (typeTwoSwapZFirst A U k).A' (typeTwoSwapZFirst A U k).U'.toMatrix k.castSucc =
        subdiagPole A U.toMatrix k.succ ∧
      subdiagPole (typeTwoSwapZFirst A U k).A' (typeTwoSwapZFirst A U k).U'.toMatrix k.succ =
        subdiagPole A U.toMatrix k.castSucc :=
  (zFirst_swap_all hA U k hs hreg₁ hreg₂).2.1

/-- Non-adjacent projective and finite poles `p ∉ {k.castSucc, k.succ}` are unchanged by
`typeTwoSwapZFirst`. -/
theorem typeTwoSwapZFirst_poles_of_ne
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {p : Fin (n + 1)} (hp₁ : p ≠ k.castSucc) (hp₂ : p ≠ k.succ) :
    projPole (typeTwoSwapZFirst A U k).A' (typeTwoSwapZFirst A U k).U'.toMatrix p =
        projPole A U.toMatrix p ∧
      subdiagPole (typeTwoSwapZFirst A U k).A' (typeTwoSwapZFirst A U k).U'.toMatrix p =
        subdiagPole A U.toMatrix p ∧
      (HasRegularSubdiag (typeTwoSwapZFirst A U k).A' (typeTwoSwapZFirst A U k).U'.toMatrix p ↔
        HasRegularSubdiag A U.toMatrix p) := by
  rw [typeTwoSwapZFirst_A', typeTwoSwapZFirst_toMatrix]
  exact ⟨projPole_conjTranspose_coreMatrix_mul_coreMatrix_of_ne k _ _ _ _ A U.toMatrix hp₁ hp₂,
    subdiagPole_conjTranspose_coreMatrix_mul_coreMatrix_of_ne k _ _ _ _ A U.toMatrix hp₁ hp₂,
    hasRegularSubdiag_conjTranspose_coreMatrix_mul_coreMatrix_iff k _ _ _ _ A U.toMatrix hp₁ hp₂⟩

end TypeTwoSwapZFirst

/-! ### 4. Case 2: `Q`-First Swap (`|λ₁| < |λ₂|`, `typeTwoSwapQFirst`) -/

section TypeTwoSwapQFirst

/-- Second-column entries `(h₀₁, h₁₁)` of the shifted `2 × 2` pole subpencil
`H = U.s k.castSucc • A₂ - A k.succ.castSucc k.castSucc.castSucc • U₂` in the `Q`-first Type II
pole swap. -/
def subpencilH_QFirst {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    𝕜 × 𝕜 :=
  (U.s k.castSucc * A k.succ.castSucc k.succ.castSucc -
      A k.succ.castSucc k.castSucc.castSucc * (star (U.c k.castSucc) * U.c k.succ),
   U.s k.castSucc * A k.succ.succ k.succ.castSucc -
      A k.succ.castSucc k.castSucc.castSucc * U.s k.succ)

/-- Definitional formula for `subpencilH_QFirst`. -/
theorem subpencilH_QFirst_def {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    subpencilH_QFirst A U k =
      (U.s k.castSucc * A k.succ.castSucc k.succ.castSucc -
          A k.succ.castSucc k.castSucc.castSucc * (star (U.c k.castSucc) * U.c k.succ),
       U.s k.castSucc * A k.succ.succ k.succ.castSucc -
          A k.succ.castSucc k.castSucc.castSucc * U.s k.succ) := by rfl

/-- First component `h₀₁` of `subpencilH_QFirst A U k`. -/
@[simp, grind =]
theorem subpencilH_QFirst_fst {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (subpencilH_QFirst A U k).1 =
      U.s k.castSucc * A k.succ.castSucc k.succ.castSucc -
        A k.succ.castSucc k.castSucc.castSucc * (star (U.c k.castSucc) * U.c k.succ) := by rfl

/-- Second component `h₁₁` of `subpencilH_QFirst A U k`. -/
@[simp, grind =]
theorem subpencilH_QFirst_snd {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (subpencilH_QFirst A U k).2 =
      U.s k.castSucc * A k.succ.succ k.succ.castSucc -
        A k.succ.castSucc k.castSucc.castSucc * U.s k.succ := by rfl

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

private lemma unitary_conj {c s : 𝕜} (h : c * star c + s * star s = 1) :
    star c * star (star c) + (-s) * star (-s) = 1 := by
  simp only [star_star, star_neg, neg_mul_neg]; linear_combination h

/-- Case 2 (`Q`-first) Type II pole-swapping move at swap index `k : Fin n`:
annihilates `(subpencilH_QFirst A U k).2` on the left via `elimLeftBottom`, passes `Qᴴ`
left-to-right across `U` via `DescendingCores.applyLeftCore` to extract `Zᴴ`, sets `Z = (Zᴴ)ᴴ`,
and returns `A' = Qᴴ * A * Z` with `U'`. -/
noncomputable def typeTwoSwapQFirst
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    TypeTwoSwapResult n 𝕜 :=
  let h := subpencilH_QFirst A U k
  let pQ := elimLeftBottom h.1 h.2
  have hQ : pQ.1 * star pQ.1 + pQ.2 * star pQ.2 = 1 :=
    coreUnitary_iff_norm_sq.mpr (norm_sq_elimLeftBottom h.1 h.2)
  let res := U.applyLeftCore k (star pQ.1) (-pQ.2) (unitary_conj hQ)
  { A' := (coreMatrix k.succ pQ.1 pQ.2)ᴴ * A * coreMatrix k.castSucc (star res.1) (-res.2.1)
    U' := res.2.2, cQ := pQ.1, sQ := pQ.2, cZ := star res.1, sZ := -res.2.1 }

/-- Formula for the transformed matrix `(typeTwoSwapQFirst A U k).A'`. -/
theorem typeTwoSwapQFirst_A'
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (typeTwoSwapQFirst A U k).A' =
      (coreMatrix k.succ (typeTwoSwapQFirst A U k).cQ (typeTwoSwapQFirst A U k).sQ)ᴴ * A *
        coreMatrix k.castSucc (typeTwoSwapQFirst A U k).cZ (typeTwoSwapQFirst A U k).sZ := by rfl

/-- Unit-norm identity for `(cQ, sQ)` in `typeTwoSwapQFirst`. -/
theorem typeTwoSwapQFirst_unitaryQ
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (typeTwoSwapQFirst A U k).cQ * star (typeTwoSwapQFirst A U k).cQ +
      (typeTwoSwapQFirst A U k).sQ * star (typeTwoSwapQFirst A U k).sQ = 1 :=
  coreUnitary_iff_norm_sq.mpr
    (norm_sq_elimLeftBottom (subpencilH_QFirst A U k).1 (subpencilH_QFirst A U k).2)

/-- Unit-norm identity for `(cZ, sZ)` in `typeTwoSwapQFirst`. -/
theorem typeTwoSwapQFirst_unitaryZ
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (typeTwoSwapQFirst A U k).cZ * star (typeTwoSwapQFirst A U k).cZ +
      (typeTwoSwapQFirst A U k).sZ * star (typeTwoSwapQFirst A U k).sZ = 1 :=
  unitary_conj (U.applyLeftCore_out_unitary k (unitary_conj (typeTwoSwapQFirst_unitaryQ A U k)))

/-- Non-overlapping core cosine parameters of `U` are unchanged by `typeTwoSwapQFirst`. -/
theorem typeTwoSwapQFirst_c_of_ne
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {j : Fin (n + 1)} (hj₁ : j ≠ k.castSucc) (hj₂ : j ≠ k.succ) :
    (typeTwoSwapQFirst A U k).U'.c j = U.c j :=
  U.applyLeftCore_c_of_ne k (unitary_conj (typeTwoSwapQFirst_unitaryQ A U k)) hj₁ hj₂

/-- Non-overlapping core sine parameters of `U` are unchanged by `typeTwoSwapQFirst`. -/
theorem typeTwoSwapQFirst_s_of_ne
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {j : Fin (n + 1)} (hj₁ : j ≠ k.castSucc) (hj₂ : j ≠ k.succ) :
    (typeTwoSwapQFirst A U k).U'.s j = U.s j :=
  U.applyLeftCore_s_of_ne k (unitary_conj (typeTwoSwapQFirst_unitaryQ A U k)) hj₁ hj₂

/-- Exact descending-core matrix update identity for `typeTwoSwapQFirst`. -/
theorem typeTwoSwapQFirst_toMatrix
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (typeTwoSwapQFirst A U k).U'.toMatrix =
      (coreMatrix k.succ (typeTwoSwapQFirst A U k).cQ (typeTwoSwapQFirst A U k).sQ)ᴴ *
        U.toMatrix *
        coreMatrix k.castSucc (typeTwoSwapQFirst A U k).cZ (typeTwoSwapQFirst A U k).sZ := by
  let pQ := elimLeftBottom (subpencilH_QFirst A U k).1 (subpencilH_QFirst A U k).2
  have hQ : pQ.1 * star pQ.1 + pQ.2 * star pQ.2 = 1 :=
    coreUnitary_iff_norm_sq.mpr (norm_sq_elimLeftBottom _ _)
  have hQ_adj := unitary_conj hQ
  let turn := U.applyLeftCore k (star pQ.1) (-pQ.2) hQ_adj
  have hTurn : coreMatrix k.succ (star pQ.1) (-pQ.2) * U.toMatrix =
      turn.2.2.toMatrix * coreMatrix k.castSucc turn.1 turn.2.1 := U.applyLeftCore_eq k hQ_adj
  have hout : turn.1 * star turn.1 + turn.2.1 * star turn.2.1 = 1 :=
    U.applyLeftCore_out_unitary k hQ_adj
  dsimp only [typeTwoSwapQFirst]
  calc
    turn.2.2.toMatrix =
        turn.2.2.toMatrix *
          (coreMatrix k.castSucc turn.1 turn.2.1 * (coreMatrix k.castSucc turn.1 turn.2.1)ᴴ) := by
      rw [coreMatrix_mul_conjTranspose_self k.castSucc hout, Matrix.mul_one]
    _ = (turn.2.2.toMatrix * coreMatrix k.castSucc turn.1 turn.2.1) *
          coreMatrix k.castSucc (star turn.1) (-turn.2.1) := by
      rw [← Matrix.mul_assoc, conjTranspose_coreMatrix]
    _ = (coreMatrix k.succ pQ.1 pQ.2)ᴴ * U.toMatrix *
          coreMatrix k.castSucc (star turn.1) (-turn.2.1) := by
      rw [← hTurn, conjTranspose_coreMatrix]

/-- `typeTwoSwapQFirst` produces a pencil unitarily equivalent to `(A, U.toMatrix)`. -/
theorem typeTwoSwapQFirst_areUnitarilyEquiv
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    AreUnitarilyEquiv A U.toMatrix
      (typeTwoSwapQFirst A U k).A' (typeTwoSwapQFirst A U k).U'.toMatrix := by
  rw [typeTwoSwapQFirst_A', typeTwoSwapQFirst_toMatrix]
  exact areUnitarilyEquiv_conjTranspose_mul_mul A U.toMatrix
    (coreMatrix_mem_unitaryGroup k.succ (typeTwoSwapQFirst_unitaryQ A U k))
    (coreMatrix_mem_unitaryGroup k.castSucc (typeTwoSwapQFirst_unitaryZ A U k))

private lemma qFirst_row_one_eq_zero
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    U.s k.castSucc * poleSubblock k (typeTwoSwapQFirst A U k).A' 1 0 = 0 ∧
      U.s k.castSucc * poleSubblock k (typeTwoSwapQFirst A U k).A' 1 1 =
        A k.succ.castSucc k.castSucc.castSucc *
          poleSubblock k (typeTwoSwapQFirst A U k).U'.toMatrix 1 1 := by
  let res := typeTwoSwapQFirst A U k
  let A₂ := poleSubblock k A
  let U₂ := poleSubblock k U.toMatrix
  let Q₂ := coreBlock res.cQ res.sQ
  let Z₂ := coreBlock res.cZ res.sZ
  let H : Matrix (Fin 2) (Fin 2) 𝕜 := U.s k.castSucc • A₂ - A₂ 0 0 • U₂
  have hA₂_10 : A₂ 1 0 = 0 := poleSubblock_one_zero_of_isUpperHessenberg hA k
  obtain ⟨hu00, hu01, hu10, hu11⟩ := U.poleSubpencil_entries k
  have hH00 : H 0 0 = 0 := by
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, U₂,
      poleSubblock_apply_zero_zero, hu00]; ring
  have hH10 : H 1 0 = 0 := by
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hA₂_10, U₂,
      poleSubblock_apply_one_zero, hu10, mul_zero, sub_zero]
  have hH01 : H 0 1 = (subpencilH_QFirst A U k).1 := by
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, A₂, U₂,
      poleSubblock_apply_zero_zero, poleSubblock_apply_zero_one, hu01, subpencilH_QFirst_fst]
  have hH11 : H 1 1 = (subpencilH_QFirst A U k).2 := by
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, A₂, U₂,
      poleSubblock_apply_zero_zero, poleSubblock_apply_one_one, hu11, subpencilH_QFirst_snd]
  have hQH_10 : (Q₂ᴴ * H) 1 0 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hH00, hH10, mul_zero, add_zero]
  have hQH_11 : (Q₂ᴴ * H) 1 1 = 0 := by
    have hvec : (Q₂ᴴ *ᵥ ![H 0 1, H 1 1]) 1 = 0 := by
      rw [hH01, hH11]
      change ((coreBlock
        (elimLeftBottom (subpencilH_QFirst A U k).1 (subpencilH_QFirst A U k).2).1
        (elimLeftBottom (subpencilH_QFirst A U k).1 (subpencilH_QFirst A U k).2).2)ᴴ *ᵥ
          ![(subpencilH_QFirst A U k).1, (subpencilH_QFirst A U k).2]) 1 = 0
      rw [conjTranspose_coreBlock_elimLeftBottom_mulVec]; rfl
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.mul_apply] using hvec
  have hQHZ_row1 : ∀ j : Fin 2, (Q₂ᴴ * H * Z₂) 1 j = 0 := fun j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two, hQH_10, hQH_11, zero_mul, zero_mul, add_zero]
  have hQHZ_eq : Q₂ᴴ * H * Z₂ =
      U.s k.castSucc • poleSubblock k res.A' - A₂ 0 0 • poleSubblock k res.U'.toMatrix := by
    dsimp only [res]
    rw [typeTwoSwapQFirst_A', typeTwoSwapQFirst_toMatrix,
      poleSubblock_conjTranspose_coreMatrix_mul_coreMatrix,
      poleSubblock_conjTranspose_coreMatrix_mul_coreMatrix]
    simp only [H, A₂, U₂, Q₂, Z₂, res, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  have hU'_10 : poleSubblock k res.U'.toMatrix 1 0 = 0 :=
    poleSubblock_one_zero_of_isUpperHessenberg res.U'.isUpperHessenberg k
  refine ⟨?_, ?_⟩
  · have h0 := hQHZ_row1 0
    rw [hQHZ_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, hU'_10, mul_zero, sub_zero] at h0
    exact h0
  · have h1 := hQHZ_row1 1
    rw [hQHZ_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, sub_eq_zero] at h1
    exact h1

/-- Bulge annihilation for `typeTwoSwapQFirst`: when `A` is upper Hessenberg and
`U.s k.castSucc ≠ 0`, `(typeTwoSwapQFirst A U k).A'` remains upper Hessenberg. -/
theorem typeTwoSwapQFirst_isUpperHessenberg
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) (hs₁ : U.s k.castSucc ≠ 0) :
    (typeTwoSwapQFirst A U k).A'.IsUpperHessenberg := by
  rw [typeTwoSwapQFirst_A',
    isUpperHessenberg_conjTranspose_coreMatrix_mul_coreMatrix_iff k hA]
  exact (mul_eq_zero.mp (qFirst_row_one_eq_zero hA U k).1).resolve_left hs₁

/-- When `A` is upper Hessenberg and `U.s k.castSucc ≠ 0`, `typeTwoSwapQFirst` produces a unitary
Hessenberg pencil. -/
theorem typeTwoSwapQFirst_isUnitaryHessenbergPencil
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) (hs₁ : U.s k.castSucc ≠ 0) :
    IsUnitaryHessenbergPencil
      (typeTwoSwapQFirst A U k).A' (typeTwoSwapQFirst A U k).U'.toMatrix := by
  rw [isUnitaryHessenbergPencil_iff]
  exact ⟨typeTwoSwapQFirst_isUpperHessenberg hA U k hs₁,
    (typeTwoSwapQFirst A U k).U'.isUpperHessenberg,
    (typeTwoSwapQFirst A U k).U'.mem_unitaryGroup⟩

private lemma qFirst_swap_all
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) (hs₁ : U.s k.castSucc ≠ 0)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) :
    SwapsAdjacentPoles A U.toMatrix
      (typeTwoSwapQFirst A U k).A' (typeTwoSwapQFirst A U k).U'.toMatrix k := by
  have hreg₁ : HasRegularSubdiag A U.toMatrix k.castSucc := by
    rw [hasRegularSubdiag_iff, U.toMatrix_subdiag]; exact Or.inr hs₁
  refine swapsAdjacentPoles_of_result hA U k (typeTwoSwapQFirst A U k)
    (typeTwoSwapQFirst_A' A U k) (typeTwoSwapQFirst_toMatrix A U k)
    (typeTwoSwapQFirst_unitaryQ A U k) (typeTwoSwapQFirst_unitaryZ A U k)
    (typeTwoSwapQFirst_isUpperHessenberg hA U k hs₁) hreg₁ hreg₂ (Or.inr ?_)
  rw [poleSubblock_apply_zero_zero, poleSubblock_apply_zero_zero, (U.poleSubpencil_entries k).1]
  exact (qFirst_row_one_eq_zero hA U k).2

/-- `typeTwoSwapQFirst` preserves subdiagonal regularity at both `k.castSucc` and `k.succ`. -/
theorem typeTwoSwapQFirst_hasRegularSubdiag
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) (hs₁ : U.s k.castSucc ≠ 0)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) :
    HasRegularSubdiag (typeTwoSwapQFirst A U k).A' (typeTwoSwapQFirst A U k).U'.toMatrix
        k.castSucc ∧
      HasRegularSubdiag (typeTwoSwapQFirst A U k).A' (typeTwoSwapQFirst A U k).U'.toMatrix
        k.succ :=
  (qFirst_swap_all hA U k hs₁ hreg₂).1

/-- `typeTwoSwapQFirst` swaps the projective poles `projPole` at `k.castSucc` and `k.succ`. -/
theorem typeTwoSwapQFirst_projPole_swap
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) (hs₁ : U.s k.castSucc ≠ 0)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) :
    projPole (typeTwoSwapQFirst A U k).A' (typeTwoSwapQFirst A U k).U'.toMatrix k.castSucc =
        projPole A U.toMatrix k.succ ∧
      projPole (typeTwoSwapQFirst A U k).A' (typeTwoSwapQFirst A U k).U'.toMatrix k.succ =
        projPole A U.toMatrix k.castSucc :=
  (qFirst_swap_all hA U k hs₁ hreg₂).2.2.1

/-- `typeTwoSwapQFirst` swaps the finite subdiagonal ratios `subdiagPole` at `k.castSucc` and
`k.succ`. -/
theorem typeTwoSwapQFirst_subdiagPole_swap
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n) (hs₁ : U.s k.castSucc ≠ 0)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) :
    subdiagPole (typeTwoSwapQFirst A U k).A' (typeTwoSwapQFirst A U k).U'.toMatrix k.castSucc =
        subdiagPole A U.toMatrix k.succ ∧
      subdiagPole (typeTwoSwapQFirst A U k).A' (typeTwoSwapQFirst A U k).U'.toMatrix k.succ =
        subdiagPole A U.toMatrix k.castSucc :=
  (qFirst_swap_all hA U k hs₁ hreg₂).2.1

/-- Non-adjacent projective and finite poles `p ∉ {k.castSucc, k.succ}` are unchanged by
`typeTwoSwapQFirst`. -/
theorem typeTwoSwapQFirst_poles_of_ne
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {p : Fin (n + 1)} (hp₁ : p ≠ k.castSucc) (hp₂ : p ≠ k.succ) :
    projPole (typeTwoSwapQFirst A U k).A' (typeTwoSwapQFirst A U k).U'.toMatrix p =
        projPole A U.toMatrix p ∧
      subdiagPole (typeTwoSwapQFirst A U k).A' (typeTwoSwapQFirst A U k).U'.toMatrix p =
        subdiagPole A U.toMatrix p ∧
      (HasRegularSubdiag (typeTwoSwapQFirst A U k).A' (typeTwoSwapQFirst A U k).U'.toMatrix p ↔
        HasRegularSubdiag A U.toMatrix p) := by
  rw [typeTwoSwapQFirst_A', typeTwoSwapQFirst_toMatrix]
  exact ⟨projPole_conjTranspose_coreMatrix_mul_coreMatrix_of_ne k _ _ _ _ A U.toMatrix hp₁ hp₂,
    subdiagPole_conjTranspose_coreMatrix_mul_coreMatrix_of_ne k _ _ _ _ A U.toMatrix hp₁ hp₂,
    hasRegularSubdiag_conjTranspose_coreMatrix_mul_coreMatrix_iff k _ _ _ _ A U.toMatrix hp₁ hp₂⟩

end TypeTwoSwapQFirst

/-! ### 5. Unified Pole-Magnitude Dispatch (`poleGe`, `typeTwoSwap`) and Master Swap Theorem -/

section MasterTypeTwoSwap

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Division-free projective pole-magnitude comparison `|λ₂| ≤ |λ₁|` at swap index `k : Fin n`:
`‖A k.succ.succ k.succ.castSucc‖ * ‖U.s k.castSucc‖ ≤
 ‖A k.succ.castSucc k.castSucc.castSucc‖ * ‖U.s k.succ‖`. -/
def poleGe (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜)
    (k : Fin n) : Prop :=
  ‖A k.succ.succ k.succ.castSucc‖ * ‖U.s k.castSucc‖ ≤
    ‖A k.succ.castSucc k.castSucc.castSucc‖ * ‖U.s k.succ‖

/-- Definitional characterization of `poleGe`. -/
theorem poleGe_def (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜)
    (k : Fin n) :
    poleGe A U k ↔
      ‖A k.succ.succ k.succ.castSucc‖ * ‖U.s k.castSucc‖ ≤
        ‖A k.succ.castSucc k.castSucc.castSucc‖ * ‖U.s k.succ‖ := by rfl

/-- When both poles `k.castSucc` and `k.succ` are finite (`U.s k.castSucc ≠ 0` and
`U.s k.succ ≠ 0`), `poleGe A U k` is equivalent to
`‖subdiagPole A U.toMatrix k.succ‖ ≤ ‖subdiagPole A U.toMatrix k.castSucc‖` (`|λ₂| ≤ |λ₁|`). -/
theorem poleGe_iff_norm_subdiagPole_le
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜)
    {k : Fin n} (hs₁ : U.s k.castSucc ≠ 0) (hs₂ : U.s k.succ ≠ 0) :
    poleGe A U k ↔
      ‖subdiagPole A U.toMatrix k.succ‖ ≤ ‖subdiagPole A U.toMatrix k.castSucc‖ := by
  have hcs : k.castSucc.succ = k.succ.castSucc := Fin.succ_castSucc k
  rw [poleGe_def, subdiagPole_def, subdiagPole_def, U.toMatrix_subdiag, U.toMatrix_subdiag, hcs,
    norm_div, norm_div, div_le_div_iff₀ (norm_pos_iff.mpr hs₂) (norm_pos_iff.mpr hs₁)]

/-- When `k.castSucc` is finite (`U.s k.castSucc ≠ 0`) and `k.succ` is regular and infinite
(`U.s k.succ = 0` and `A k.succ.succ k.succ.castSucc ≠ 0`), `¬ poleGe A U k` holds (`|λ₁| < |∞|`),
dispatching to `typeTwoSwapQFirst`. -/
theorem not_poleGe_of_succ_eq_zero
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} {U : DescendingCores (n + 1) 𝕜}
    {k : Fin n} (hs₁ : U.s k.castSucc ≠ 0) (hs₂ : U.s k.succ = 0)
    (ha₂ : A k.succ.succ k.succ.castSucc ≠ 0) : ¬ poleGe A U k := by
  rw [poleGe_def, hs₂, norm_zero, mul_zero, not_le]
  exact mul_pos (norm_pos_iff.mpr ha₂) (norm_pos_iff.mpr hs₁)

/-- When `k.castSucc` is infinite (`U.s k.castSucc = 0`), `poleGe A U k` holds unconditionally,
dispatching to `typeTwoSwapZFirst`. -/
theorem poleGe_of_castSucc_eq_zero
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) {U : DescendingCores (n + 1) 𝕜}
    {k : Fin n} (hs₁ : U.s k.castSucc = 0) : poleGe A U k := by
  rw [poleGe_def, hs₁, norm_zero, mul_zero]; positivity

/-- Unified Type II adjacent pole-swapping move on `(A, U.toMatrix)` at index `k : Fin n`,
selecting `typeTwoSwapZFirst` when `poleGe A U k` (`|λ₂| ≤ |λ₁|`) and `typeTwoSwapQFirst` when
`¬ poleGe A U k` (`|λ₁| < |λ₂|`). -/
noncomputable def typeTwoSwap
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    TypeTwoSwapResult n 𝕜 := by
  classical
  exact if poleGe A U k then typeTwoSwapZFirst A U k else typeTwoSwapQFirst A U k

/-- When `poleGe A U k` holds, `typeTwoSwap A U k` equals `typeTwoSwapZFirst A U k`. -/
theorem typeTwoSwap_of_poleGe
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} {U : DescendingCores (n + 1) 𝕜}
    {k : Fin n} (h : poleGe A U k) : typeTwoSwap A U k = typeTwoSwapZFirst A U k := by
  classical
  rw [typeTwoSwap, ite_eq_left_iff]; exact fun hn ↦ absurd h hn

/-- When `¬ poleGe A U k` holds, `typeTwoSwap A U k` equals `typeTwoSwapQFirst A U k`. -/
theorem typeTwoSwap_of_not_poleGe
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} {U : DescendingCores (n + 1) 𝕜}
    {k : Fin n} (h : ¬ poleGe A U k) : typeTwoSwap A U k = typeTwoSwapQFirst A U k := by
  classical
  rw [typeTwoSwap, ite_eq_right_iff]; exact fun hp ↦ absurd hp h

/-- Unconditional matrix formula for `(typeTwoSwap A U k).A'`. -/
theorem typeTwoSwap_A'
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (typeTwoSwap A U k).A' =
      (coreMatrix k.succ (typeTwoSwap A U k).cQ (typeTwoSwap A U k).sQ)ᴴ * A *
        coreMatrix k.castSucc (typeTwoSwap A U k).cZ (typeTwoSwap A U k).sZ := by
  classical
  by_cases h : poleGe A U k
  · rw [typeTwoSwap_of_poleGe h, typeTwoSwapZFirst_A']
  · rw [typeTwoSwap_of_not_poleGe h, typeTwoSwapQFirst_A']

/-- Unconditional unit-norm identity for `(cQ, sQ)` in `typeTwoSwap`. -/
theorem typeTwoSwap_unitaryQ
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (typeTwoSwap A U k).cQ * star (typeTwoSwap A U k).cQ +
      (typeTwoSwap A U k).sQ * star (typeTwoSwap A U k).sQ = 1 := by
  classical
  by_cases h : poleGe A U k
  · rw [typeTwoSwap_of_poleGe h]; exact typeTwoSwapZFirst_unitaryQ A U k
  · rw [typeTwoSwap_of_not_poleGe h]; exact typeTwoSwapQFirst_unitaryQ A U k

/-- Unconditional unit-norm identity for `(cZ, sZ)` in `typeTwoSwap`. -/
theorem typeTwoSwap_unitaryZ
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (typeTwoSwap A U k).cZ * star (typeTwoSwap A U k).cZ +
      (typeTwoSwap A U k).sZ * star (typeTwoSwap A U k).sZ = 1 := by
  classical
  by_cases h : poleGe A U k
  · rw [typeTwoSwap_of_poleGe h]; exact typeTwoSwapZFirst_unitaryZ A U k
  · rw [typeTwoSwap_of_not_poleGe h]; exact typeTwoSwapQFirst_unitaryZ A U k

/-- Non-overlapping core cosine parameters of `U` are unconditionally preserved by
`typeTwoSwap`. -/
theorem typeTwoSwap_c_of_ne
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {j : Fin (n + 1)} (hj₁ : j ≠ k.castSucc) (hj₂ : j ≠ k.succ) :
    (typeTwoSwap A U k).U'.c j = U.c j := by
  classical
  by_cases h : poleGe A U k
  · rw [typeTwoSwap_of_poleGe h]; exact typeTwoSwapZFirst_c_of_ne A U k hj₁ hj₂
  · rw [typeTwoSwap_of_not_poleGe h]; exact typeTwoSwapQFirst_c_of_ne A U k hj₁ hj₂

/-- Non-overlapping core sine parameters of `U` are unconditionally preserved by
`typeTwoSwap`. -/
theorem typeTwoSwap_s_of_ne
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {j : Fin (n + 1)} (hj₁ : j ≠ k.castSucc) (hj₂ : j ≠ k.succ) :
    (typeTwoSwap A U k).U'.s j = U.s j := by
  classical
  by_cases h : poleGe A U k
  · rw [typeTwoSwap_of_poleGe h]; exact typeTwoSwapZFirst_s_of_ne A U k hj₁ hj₂
  · rw [typeTwoSwap_of_not_poleGe h]; exact typeTwoSwapQFirst_s_of_ne A U k hj₁ hj₂

/-- Unconditional descending-core matrix update identity for `typeTwoSwap`. -/
theorem typeTwoSwap_toMatrix
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    (typeTwoSwap A U k).U'.toMatrix =
      (coreMatrix k.succ (typeTwoSwap A U k).cQ (typeTwoSwap A U k).sQ)ᴴ * U.toMatrix *
        coreMatrix k.castSucc (typeTwoSwap A U k).cZ (typeTwoSwap A U k).sZ := by
  classical
  by_cases h : poleGe A U k
  · rw [typeTwoSwap_of_poleGe h]; exact typeTwoSwapZFirst_toMatrix A U k
  · rw [typeTwoSwap_of_not_poleGe h]; exact typeTwoSwapQFirst_toMatrix A U k

/-- Unconditional unitary pencil equivalence for `typeTwoSwap`. -/
theorem typeTwoSwap_areUnitarilyEquiv
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    AreUnitarilyEquiv A U.toMatrix
      (typeTwoSwap A U k).A' (typeTwoSwap A U k).U'.toMatrix := by
  classical
  by_cases h : poleGe A U k
  · rw [typeTwoSwap_of_poleGe h]; exact typeTwoSwapZFirst_areUnitarilyEquiv A U k
  · rw [typeTwoSwap_of_not_poleGe h]; exact typeTwoSwapQFirst_areUnitarilyEquiv A U k

/-- `typeTwoSwap` preserves finite generalized eigenvalues unconditionally. -/
theorem typeTwoSwap_isGenEigenvalue_iff
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {μ : 𝕜} :
    IsGenEigenvalue (typeTwoSwap A U k).A' (typeTwoSwap A U k).U'.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  (typeTwoSwap_areUnitarilyEquiv A U k).symm.isGenEigenvalue_iff

/-- `typeTwoSwap` preserves homogeneous/projective generalized eigenvalues unconditionally. -/
theorem typeTwoSwap_isHomogEigenvalue_iff
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {α β : 𝕜} :
    IsHomogEigenvalue (typeTwoSwap A U k).A' (typeTwoSwap A U k).U'.toMatrix α β ↔
      IsHomogEigenvalue A U.toMatrix α β :=
  (typeTwoSwap_areUnitarilyEquiv A U k).symm.isHomogEigenvalue_iff

private lemma zFirst_cond_of_poleGe
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} {U : DescendingCores (n + 1) 𝕜}
    {k : Fin n} (hge : poleGe A U k) (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) :
    U.s k.succ ≠ 0 ∨ U.s k.castSucc = 0 := by
  by_cases hs₂ : U.s k.succ = 0
  · refine Or.inr ?_
    rw [hasRegularSubdiag_iff, U.toMatrix_subdiag] at hreg₂
    have ha₂ : A k.succ.succ k.succ.castSucc ≠ 0 := hreg₂.resolve_right (not_not.mpr hs₂)
    rw [poleGe_def, hs₂, norm_zero, mul_zero] at hge
    have hmul0 : ‖A k.succ.succ k.succ.castSucc‖ * ‖U.s k.castSucc‖ = 0 :=
      le_antisymm hge (by positivity)
    exact norm_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (norm_ne_zero_iff.mpr ha₂))
  · exact Or.inl hs₂

private lemma qFirst_cond_of_not_poleGe
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} {U : DescendingCores (n + 1) 𝕜}
    {k : Fin n} (hnge : ¬ poleGe A U k) : U.s k.castSucc ≠ 0 :=
  fun hs₁ ↦ hnge (poleGe_of_castSucc_eq_zero A hs₁)

/-- For any upper Hessenberg `A` whose pole `k.succ` is regular, `(typeTwoSwap A U k).A'`
remains upper Hessenberg. -/
theorem typeTwoSwap_isUpperHessenberg
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) :
    (typeTwoSwap A U k).A'.IsUpperHessenberg := by
  classical
  by_cases h : poleGe A U k
  · rw [typeTwoSwap_of_poleGe h]
    exact typeTwoSwapZFirst_isUpperHessenberg hA U k (zFirst_cond_of_poleGe h hreg₂)
  · rw [typeTwoSwap_of_not_poleGe h]
    exact typeTwoSwapQFirst_isUpperHessenberg hA U k (qFirst_cond_of_not_poleGe h)

/-- For any upper Hessenberg `A` whose pole `k.succ` is regular, `typeTwoSwap A U k` preserves the
unitary Hessenberg pencil state space `IsUnitaryHessenbergPencil`. -/
theorem typeTwoSwap_isUnitaryHessenbergPencil
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) :
    IsUnitaryHessenbergPencil
      (typeTwoSwap A U k).A' (typeTwoSwap A U k).U'.toMatrix := by
  rw [isUnitaryHessenbergPencil_iff]
  exact ⟨typeTwoSwap_isUpperHessenberg hA U k hreg₂,
    (typeTwoSwap A U k).U'.isUpperHessenberg,
    (typeTwoSwap A U k).U'.mem_unitaryGroup⟩

private lemma typeTwoSwap_swap_all
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    (hreg₁ : HasRegularSubdiag A U.toMatrix k.castSucc)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) :
    SwapsAdjacentPoles A U.toMatrix
      (typeTwoSwap A U k).A' (typeTwoSwap A U k).U'.toMatrix k := by
  classical
  by_cases h : poleGe A U k
  · rw [typeTwoSwap_of_poleGe h]
    exact zFirst_swap_all hA U k (zFirst_cond_of_poleGe h hreg₂) hreg₁ hreg₂
  · rw [typeTwoSwap_of_not_poleGe h]
    exact qFirst_swap_all hA U k (qFirst_cond_of_not_poleGe h) hreg₂

/-- `typeTwoSwap` permutes subdiagonal regularity across all `p : Fin (n + 1)` by the adjacent
transposition `Equiv.swap k.castSucc k.succ`. -/
theorem typeTwoSwap_hasRegularSubdiag_iff
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    (hreg₁ : HasRegularSubdiag A U.toMatrix k.castSucc)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) (p : Fin (n + 1)) :
    HasRegularSubdiag (typeTwoSwap A U k).A' (typeTwoSwap A U k).U'.toMatrix p ↔
      HasRegularSubdiag A U.toMatrix (Equiv.swap k.castSucc k.succ p) := by
  obtain ⟨⟨hr₁, hr₂⟩, -, -, -⟩ := typeTwoSwap_swap_all hA U k hreg₁ hreg₂
  by_cases hp₁ : p = k.castSucc
  · subst hp₁; rw [Equiv.swap_apply_left]; exact ⟨fun _ ↦ hreg₂, fun _ ↦ hr₁⟩
  · by_cases hp₂ : p = k.succ
    · subst hp₂; rw [Equiv.swap_apply_right]; exact ⟨fun _ ↦ hreg₁, fun _ ↦ hr₂⟩
    · rw [Equiv.swap_apply_of_ne_of_ne hp₁ hp₂, typeTwoSwap_A', typeTwoSwap_toMatrix]
      exact hasRegularSubdiag_conjTranspose_coreMatrix_mul_coreMatrix_iff k _ _ _ _ A U.toMatrix
        hp₁ hp₂

/-- Forward subdiagonal-regularity transport under `typeTwoSwap` along
`Equiv.swap k.castSucc k.succ`. -/
theorem typeTwoSwap_hasRegularSubdiag_swap
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    (hreg₁ : HasRegularSubdiag A U.toMatrix k.castSucc)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) (p : Fin (n + 1))
    (hp : HasRegularSubdiag A U.toMatrix p) :
    HasRegularSubdiag (typeTwoSwap A U k).A' (typeTwoSwap A U k).U'.toMatrix
      (Equiv.swap k.castSucc k.succ p) := by
  rw [typeTwoSwap_hasRegularSubdiag_iff hA U k hreg₁ hreg₂, Equiv.swap_apply_self]
  exact hp

/-- `typeTwoSwap` permutes homogeneous subdiagonal poles `HasHomogPole` across all
`p : Fin (n + 1)` by `Equiv.swap k.castSucc k.succ`. -/
theorem typeTwoSwap_hasHomogPole_iff
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    (hreg₁ : HasRegularSubdiag A U.toMatrix k.castSucc)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) (p : Fin (n + 1)) (α β : 𝕜) :
    HasHomogPole (typeTwoSwap A U k).A' (typeTwoSwap A U k).U'.toMatrix p α β ↔
      HasHomogPole A U.toMatrix (Equiv.swap k.castSucc k.succ p) α β := by
  obtain ⟨-, -, -, ⟨hh₁, hh₂⟩⟩ := typeTwoSwap_swap_all hA U k hreg₁ hreg₂
  by_cases hp₁ : p = k.castSucc
  · subst hp₁; rw [Equiv.swap_apply_left]; exact hh₁ α β
  · by_cases hp₂ : p = k.succ
    · subst hp₂; rw [Equiv.swap_apply_right]; exact hh₂ α β
    · rw [Equiv.swap_apply_of_ne_of_ne hp₁ hp₂, typeTwoSwap_A', typeTwoSwap_toMatrix]
      exact hasHomogPole_conjTranspose_coreMatrix_mul_coreMatrix_iff k _ _ _ _ A U.toMatrix
        hp₁ hp₂ α β

/-- Master Type II projective pole-permutation theorem: for any upper Hessenberg `A` with regular
adjacent poles at `k.castSucc` and `k.succ`, `typeTwoSwap A U k` permutes all projective poles
`projPole` by the adjacent transposition `Equiv.swap k.castSucc k.succ`. -/
theorem typeTwoSwap_projPole
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    (hreg₁ : HasRegularSubdiag A U.toMatrix k.castSucc)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) (p : Fin (n + 1)) :
    projPole (typeTwoSwap A U k).A' (typeTwoSwap A U k).U'.toMatrix p =
      projPole A U.toMatrix (Equiv.swap k.castSucc k.succ p) := by
  obtain ⟨-, -, ⟨hp_cs, hp_s⟩, -⟩ := typeTwoSwap_swap_all hA U k hreg₁ hreg₂
  by_cases hp₁ : p = k.castSucc
  · subst hp₁; rw [Equiv.swap_apply_left]; exact hp_cs
  · by_cases hp₂ : p = k.succ
    · subst hp₂; rw [Equiv.swap_apply_right]; exact hp_s
    · rw [Equiv.swap_apply_of_ne_of_ne hp₁ hp₂, typeTwoSwap_A', typeTwoSwap_toMatrix]
      exact projPole_conjTranspose_coreMatrix_mul_coreMatrix_of_ne k _ _ _ _ A U.toMatrix hp₁ hp₂

/-- Master Type II finite subdiagonal pole-permutation theorem: for any upper Hessenberg `A` with
regular adjacent poles at `k.castSucc` and `k.succ`, `typeTwoSwap A U k` permutes all finite
subdiagonal ratios `subdiagPole` by the adjacent transposition `Equiv.swap k.castSucc k.succ`. -/
theorem typeTwoSwap_subdiagPole
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    (hreg₁ : HasRegularSubdiag A U.toMatrix k.castSucc)
    (hreg₂ : HasRegularSubdiag A U.toMatrix k.succ) (p : Fin (n + 1)) :
    subdiagPole (typeTwoSwap A U k).A' (typeTwoSwap A U k).U'.toMatrix p =
      subdiagPole A U.toMatrix (Equiv.swap k.castSucc k.succ p) := by
  obtain ⟨-, ⟨hsd_cs, hsd_s⟩, -, -⟩ := typeTwoSwap_swap_all hA U k hreg₁ hreg₂
  by_cases hp₁ : p = k.castSucc
  · subst hp₁; rw [Equiv.swap_apply_left]; exact hsd_cs
  · by_cases hp₂ : p = k.succ
    · subst hp₂; rw [Equiv.swap_apply_right]; exact hsd_s
    · rw [Equiv.swap_apply_of_ne_of_ne hp₁ hp₂, typeTwoSwap_A', typeTwoSwap_toMatrix]
      exact subdiagPole_conjTranspose_coreMatrix_mul_coreMatrix_of_ne k _ _ _ _ A U.toMatrix
        hp₁ hp₂

end MasterTypeTwoSwap

end Papers.arxiv_2411_17671
