module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Meerbergen, Zhijun Wang, "The
   shift-and-invert Arnoldi method for singular matrix pencils", arXiv:2411.02895,
   https://arxiv.org/abs/2411.02895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2411_02895.PencilDefs

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Kronecker Linearizations for Double Eigenvalues and Rational NEPv (Sections 6.2 & 6.3)

Formalizes the algebraic Kronecker-product singular and rectangular linearizations from Sections 6.2
and 6.3 of Meerbergen & Wang (`arXiv:2411.02895`), omitting the purely empirical FEM/Octave
experiments:

1. **Double-eigenvalue Kronecker pencil (Section 6.2, lines 2191--2203)**:
   - `doubleEig_kronecker_elim`, `doubleEig_kronecker_elim_mu`: parameter elimination from
     $(A + \mu B)x = \lambda x$, $(A + \mu B)y = \lambda y$ to the Kronecker pencil
     $(A \otimes B - B \otimes A) - \lambda (I \otimes B - B \otimes I)$ acting on $x \otimes y$
     (noting that the $\mu$-eliminated form keeps $\lambda$, whereas
     $(A \otimes I - I \otimes A) + \mu (B \otimes I - I \otimes B)$ eliminates $\lambda$).
   - `kronecker_commutator_rank_le`, `doubleEig_evalPencil_rank_le`, `doubleEig_normalRank_le`,
     `doubleEig_not_isRegularPencil`: characteristic-free sharp rank bound
     $\mathrm{rank}(C \otimes B - B \otimes C) \le m^2 - m$ via restriction of
     $X \mapsto B X C^T - C X B^T$ to symmetric matrices (diagonal entries vanish identically even
     in characteristic $2$), proving $\mathrm{nrank} \le m^2 - m$ and singularity for $m \ge 1$
     (repairing line 2203's $k = n^2 - n$).
2. **Rational NEPv Kronecker linearization & symmetric compression (Section 6.3, lines
2404--2443)**:
   - `nepMat0`, `nepMat1`, `nepMat2`, `nepKronA`, `nepKronB`: repaired $(\ell + 1) \times \ell$
     two-parameter matrices (with $-s^T$ in `nepMat2` and $[B; 0]$ in `nepKronB`; see Erratum 5)
     and exact biconditionals `nep_twoParam_iff` and `nep_kron_iff` whenever $s^T x \ne 0$.
   - `SymPair`, `symCompressMat`, `symVec`, `nep_symCompress_iff`: symmetric compression
     reducing the column dimension from $\ell^2$ to $\ell(\ell + 1)/2$ while preserving the exact
     eigenpair characterization.

## Source correspondence

* `main.tex` (`arXiv:2411.02895`, 2026-05-18):
  - Section 6.2 (`\label{sec:double}`, lines 2191--2203).
  - Section 6.3 (`\label{sec:nonlinear}`, lines 2404--2443).

## Formalization Notes

* Erratum 5 (`README.md#formalization-notes`):
  - Line 2203 prints normal rank `k = n^2 - n` with `n = m^2`; `doubleEig_normalRank_le` proves
    `normalRank ≤ m^2 - m` (i.e. `n - m` rather than `n^2 - n`).
  - Lines 2417, 2432, and 2438 print `+ s^T` in the third two-parameter block and `[B; r^T]`
    inside `nepKronB`; `nepMat2` uses `-s^T` and `nepKronB` uses `[B; 0]`. See
    `ExamplesAndErrata.lean` for compiling counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2411_02895

open Matrix
open scoped Kronecker Polynomial

section SymPairs

/-- Upper-triangular index pairs `(i, j)` with `i ≤ j` in `Fin m × Fin m`, of cardinality
`m * (m + 1) / 2`. -/
abbrev SymPair (m : ℕ) : Type := {p : Fin m × Fin m // p.1 ≤ p.2}

/-- Strictly upper-triangular index pairs `(i, j)` with `i < j` in `Fin m × Fin m`, of
cardinality `m * (m - 1) / 2`. -/
abbrev StrictPair (m : ℕ) : Type := {p : Fin m × Fin m // p.1 < p.2}

private def prodSplitSymEquiv (m : ℕ) : Fin m × Fin m ≃ SymPair m ⊕ StrictPair m where
  toFun p := if h : p.1 ≤ p.2 then Sum.inl ⟨p, h⟩ else Sum.inr ⟨(p.2, p.1), lt_of_not_ge h⟩
  invFun := Sum.elim Subtype.val fun q ↦ (q.1.2, q.1.1)
  left_inv p := by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h]
  right_inv := by
    rintro (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)
    · simp [hij]
    · simp [not_le_of_gt hij]

private def symPairSplitStrictEquiv (m : ℕ) : SymPair m ≃ StrictPair m ⊕ Fin m where
  toFun p := if h : p.1.1 < p.1.2 then Sum.inl ⟨p.1, h⟩ else Sum.inr p.1.1
  invFun := Sum.elim (fun q ↦ ⟨q.1, le_of_lt q.2⟩) fun i ↦ ⟨(i, i), le_rfl⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    by_cases h : i < j
    · simp [h]
    · have heq : i = j := le_antisymm hij (le_of_not_gt h)
      subst heq
      simp
  right_inv := by
    rintro (⟨⟨i, j⟩, hij⟩ | i)
    · simp [hij]
    · simp

/-- `|SymPair m| + |StrictPair m| = m * m`. -/
theorem card_symPair_add_strictPair (m : ℕ) :
    Fintype.card (SymPair m) + Fintype.card (StrictPair m) = m * m := by
  have h := Fintype.card_congr (prodSplitSymEquiv m)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at h
  exact h.symm

/-- `|SymPair m| = |StrictPair m| + m`. -/
theorem card_symPair_eq_strictPair_add (m : ℕ) :
    Fintype.card (SymPair m) = Fintype.card (StrictPair m) + m := by
  have h := Fintype.card_congr (symPairSplitStrictEquiv m)
  rw [Fintype.card_sum, Fintype.card_fin] at h
  exact h

/-- `2 * Fintype.card (SymPair m) = m * (m + 1)`. -/
theorem two_mul_card_symPair (m : ℕ) :
    2 * Fintype.card (SymPair m) = m * (m + 1) := by
  have h1 := card_symPair_add_strictPair m
  have h2 := card_symPair_eq_strictPair_add m
  nlinarith

/-- `Fintype.card (SymPair m) = m * (m + 1) / 2`. -/
theorem card_symPair (m : ℕ) : Fintype.card (SymPair m) = m * (m + 1) / 2 := by
  have h := two_mul_card_symPair m
  omega

/-- `Fintype.card (SymPair m) - Fintype.card (StrictPair m) = m`. -/
theorem card_symPair_sub_strictPair (m : ℕ) :
    Fintype.card (SymPair m) - Fintype.card (StrictPair m) = m := by
  have h2 := card_symPair_eq_strictPair_add m
  omega

end SymPairs

section DoubleEigenvalue

/-- **Double-eigenvalue Kronecker elimination (Section 6.2, lines 2194--2200)**:
if `(A + μ • B) *ᵥ x = lam • x` and `(A + μ • B) *ᵥ y = lam • y`, then `x ⊗ y` is a nullvector
of `(A ⊗ₖ B - B ⊗ₖ A) - lam • (1 ⊗ₖ B - B ⊗ₖ 1)`. -/
theorem doubleEig_kronecker_elim {m : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (A B : Matrix (Fin m) (Fin m) 𝕜) (μ lam : 𝕜) {x y : Fin m → 𝕜}
    (hx : (A + μ • B) *ᵥ x = lam • x) (hy : (A + μ • B) *ᵥ y = lam • y) :
    evalPencil (A ⊗ₖ B - B ⊗ₖ A) ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ B - B ⊗ₖ 1) lam *ᵥ
        (fun ij ↦ x ij.1 * y ij.2) = 0 := by
  have hC : evalPencil (A ⊗ₖ B - B ⊗ₖ A) ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ B - B ⊗ₖ 1) lam =
      (A - lam • 1) ⊗ₖ B - B ⊗ₖ (A - lam • 1) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [evalPencil_apply, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hAx : A *ᵥ x = lam • x - μ • (B *ᵥ x) :=
    eq_sub_of_add_eq (by simpa [add_mulVec, smul_mulVec] using hx)
  have hAy : A *ᵥ y = lam • y - μ • (B *ᵥ y) :=
    eq_sub_of_add_eq (by simpa [add_mulVec, smul_mulVec] using hy)
  have hx' : (A - lam • (1 : Matrix (Fin m) (Fin m) 𝕜)) *ᵥ x = -(μ • (B *ᵥ x)) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hAx]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hy' : (A - lam • (1 : Matrix (Fin m) (Fin m) 𝕜)) *ᵥ y = -(μ • (B *ᵥ y)) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hAy]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [hC, sub_mulVec, kronecker_mulVec_mul, kronecker_mulVec_mul, hx', hy']
  ext ij
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  ring

/-- Companion elimination of `λ` from `(A + μ • B) *ᵥ x = lam • x` and
`(A + μ • B) *ᵥ y = lam • y`: `((A ⊗ₖ 1 - 1 ⊗ₖ A) + μ • (B ⊗ₖ 1 - 1 ⊗ₖ B)) *ᵥ (x ⊗ y) = 0`. -/
theorem doubleEig_kronecker_elim_mu {m : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (A B : Matrix (Fin m) (Fin m) 𝕜) (μ lam : 𝕜) {x y : Fin m → 𝕜}
    (hx : (A + μ • B) *ᵥ x = lam • x) (hy : (A + μ • B) *ᵥ y = lam • y) :
    ((A ⊗ₖ (1 : Matrix (Fin m) (Fin m) 𝕜) - 1 ⊗ₖ A) +
        μ • (B ⊗ₖ (1 : Matrix (Fin m) (Fin m) 𝕜) - 1 ⊗ₖ B)) *ᵥ
        (fun ij ↦ x ij.1 * y ij.2) = 0 := by
  have hM : (A ⊗ₖ (1 : Matrix (Fin m) (Fin m) 𝕜) - 1 ⊗ₖ A) +
        μ • (B ⊗ₖ (1 : Matrix (Fin m) (Fin m) 𝕜) - 1 ⊗ₖ B) =
      (A + μ • B) ⊗ₖ 1 - 1 ⊗ₖ (A + μ • B) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kronecker_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hM, sub_mulVec, kronecker_mulVec_mul, kronecker_mulVec_mul, one_mulVec, one_mulVec, hx, hy]
  ext ij
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  ring

private def doubleCommOp {m : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (C B : Matrix (Fin m) (Fin m) 𝕜) :
    Matrix (Fin m) (Fin m) 𝕜 →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜 where
  toFun X := B * X * Cᵀ - C * X * Bᵀ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' r X := by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

private lemma conj_vecLinearEquiv_doubleCommOp {m : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (C B : Matrix (Fin m) (Fin m) 𝕜) :
    (Matrix.vecLinearEquiv 𝕜 (Fin m) (Fin m)).conj (doubleCommOp C B) =
      (C ⊗ₖ B - B ⊗ₖ C).mulVecLin := by
  apply LinearMap.ext
  intro v
  let X := (Matrix.vecLinearEquiv 𝕜 (Fin m) (Fin m)).symm v
  have hXv : X.vec = v := by
    rw [← Matrix.coe_vecLinearEquiv (R := 𝕜) (m := Fin m) (n := Fin m)]
    exact (Matrix.vecLinearEquiv 𝕜 (Fin m) (Fin m)).apply_symm_apply v
  rw [LinearEquiv.conj_apply_apply, Matrix.coe_vecLinearEquiv, Matrix.mulVecLin_apply]
  change (B * X * Cᵀ - C * X * Bᵀ).vec = (C ⊗ₖ B - B ⊗ₖ C) *ᵥ v
  rw [Matrix.vec_sub, Matrix.sub_mulVec, ← hXv, Matrix.kronecker_mulVec_vec,
    Matrix.kronecker_mulVec_vec]

private def symMatOfVec (m : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    (SymPair m → 𝕜) →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜 where
  toFun v := Matrix.of fun i j ↦
    if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩
  map_add' u v := by ext i j; by_cases h : i ≤ j <;> simp [h]
  map_smul' c v := by ext i j; by_cases h : i ≤ j <;> simp [h]

private lemma symMatOfVec_injective (m : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    Function.Injective (symMatOfVec m 𝕜) := by
  intro u v huv
  ext ⟨⟨i, j⟩, hij⟩
  have hij_eq := congrFun (congrFun huv i) j
  simpa [symMatOfVec, hij] using hij_eq

private lemma symMatOfVec_isSymm (m : ℕ) (𝕜 : Type*) [CommRing 𝕜] (v : SymPair m → 𝕜) :
    (symMatOfVec m 𝕜 v)ᵀ = symMatOfVec m 𝕜 v := by
  ext i j
  simp only [Matrix.transpose_apply, symMatOfVec]
  by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
  · obtain rfl := le_antisymm h1 h2
    simp
  · simp [h1, h2]
  · simp [h1, h2]
  · exfalso; exact h1 (le_of_not_ge h2)

private lemma doubleCommOp_symm_props {m : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (C B X : Matrix (Fin m) (Fin m) 𝕜) (hX : Xᵀ = X) :
    (doubleCommOp C B X)ᵀ = -(doubleCommOp C B X) ∧
      ∀ i : Fin m, doubleCommOp C B X i i = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [doubleCommOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_transpose, hX, Matrix.mul_assoc]
    abel
  · intro i
    simp only [doubleCommOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    have hsum : ∑ k : Fin m, (∑ l : Fin m, B i l * X l k) * C i k =
        ∑ k : Fin m, (∑ l : Fin m, C i l * X l k) * B i k := by
      calc ∑ k : Fin m, (∑ l : Fin m, B i l * X l k) * C i k
          = ∑ k : Fin m, ∑ l : Fin m, B i l * X l k * C i k :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
        _ = ∑ l : Fin m, ∑ k : Fin m, B i l * X l k * C i k := Finset.sum_comm
        _ = ∑ l : Fin m, ∑ k : Fin m, C i k * X k l * B i l := by
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            have hXlk : X l k = X k l := congrFun (congrFun hX k) l
            rw [hXlk]
            ring
        _ = ∑ l : Fin m, (∑ k : Fin m, C i k * X k l) * B i l :=
            Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
    exact sub_eq_zero.mpr hsum

private def strictDiagDrop (m : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    Matrix (Fin m) (Fin m) 𝕜 →ₗ[𝕜] (StrictPair m → 𝕜) where
  toFun Y := fun p ↦ Y p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Characteristic-free sharp rank bound for Kronecker commutators**:
over any field `𝕜`, `(C ⊗ₖ B - B ⊗ₖ C).rank ≤ m * m - m`. -/
theorem kronecker_commutator_rank_le {m : ℕ} {𝕜 : Type*} [Field 𝕜]
    (C B : Matrix (Fin m) (Fin m) 𝕜) :
    (C ⊗ₖ B - B ⊗ₖ C).rank ≤ m * m - m := by
  let Φ := doubleCommOp C B
  let Ψ : (SymPair m → 𝕜) →ₗ[𝕜] (StrictPair m → 𝕜) :=
    (strictDiagDrop m 𝕜).comp (Φ.comp (symMatOfVec m 𝕜))
  have hker_sub : LinearMap.ker Ψ ≤ LinearMap.ker (Φ.comp (symMatOfVec m 𝕜)) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change Φ (symMatOfVec m 𝕜 v) = 0
    set Y := Φ (symMatOfVec m 𝕜 v)
    obtain ⟨hYskew, hYdiag⟩ := doubleCommOp_symm_props C B (symMatOfVec m 𝕜 v)
      (symMatOfVec_isSymm m 𝕜 v)
    ext i j
    simp only [Matrix.zero_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact congrFun hv ⟨(i, j), hij⟩
    · exact hYdiag i
    · have hij0 : Y j i = 0 := congrFun hv ⟨(j, i), hji⟩
      have hskew : Y i j = -Y j i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hYskew j) i
      rw [hskew, hij0, neg_zero]
  have hker_le : Module.finrank 𝕜 (LinearMap.ker Ψ) ≤ Module.finrank 𝕜 (LinearMap.ker Φ) := by
    have h1 : Module.finrank 𝕜 (LinearMap.ker Ψ) ≤
        Module.finrank 𝕜 (LinearMap.ker (Φ.comp (symMatOfVec m 𝕜))) :=
      Submodule.finrank_mono hker_sub
    have h2 : Submodule.map (symMatOfVec m 𝕜) (LinearMap.ker (Φ.comp (symMatOfVec m 𝕜))) ≤
        LinearMap.ker Φ := by
      rintro _ ⟨v, hv, rfl⟩
      exact hv
    have hinj : Function.Injective (symMatOfVec m 𝕜) := symMatOfVec_injective m 𝕜
    have hmap : Module.finrank 𝕜
        (Submodule.map (symMatOfVec m 𝕜) (LinearMap.ker (Φ.comp (symMatOfVec m 𝕜)))) =
        Module.finrank 𝕜 (LinearMap.ker (Φ.comp (symMatOfVec m 𝕜))) :=
      ((LinearMap.ker (Φ.comp (symMatOfVec m 𝕜))).equivMapOfInjective
        (symMatOfVec m 𝕜) hinj).finrank_eq.symm
    exact h1.trans (hmap ▸ Submodule.finrank_mono h2)
  have hrn_Ψ := Ψ.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card 𝕜] at hrn_Ψ
  have hrange_Ψ : Module.finrank 𝕜 (LinearMap.range Ψ) ≤ Fintype.card (StrictPair m) := by
    calc Module.finrank 𝕜 (LinearMap.range Ψ)
        ≤ Module.finrank 𝕜 (StrictPair m → 𝕜) := Submodule.finrank_le _
      _ = Fintype.card (StrictPair m) := Module.finrank_fintype_fun_eq_card 𝕜
  have hm_le_ker : m ≤ Module.finrank 𝕜 (LinearMap.ker Φ) := by
    have hdiff := card_symPair_sub_strictPair m
    omega
  have hrank_eq : (C ⊗ₖ B - B ⊗ₖ C).rank = Module.finrank 𝕜 (LinearMap.range Φ) := by
    let e := Matrix.vecLinearEquiv 𝕜 (Fin m) (Fin m)
    have hconj : e.conj Φ = (C ⊗ₖ B - B ⊗ₖ C).mulVecLin := conj_vecLinearEquiv_doubleCommOp C B
    have hrange : LinearMap.range (C ⊗ₖ B - B ⊗ₖ C).mulVecLin =
        Submodule.map e.toLinearMap (LinearMap.range Φ) := by
      rw [← hconj]
      ext w
      simp only [LinearMap.mem_range, LinearEquiv.conj_apply_apply, Submodule.mem_map,
        LinearEquiv.coe_coe]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨Φ (e.symm y), ⟨e.symm y, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨e x, by simp⟩
    rw [Matrix.rank, hrange]
    exact ((LinearMap.range Φ).equivMapOfInjective e.toLinearMap e.injective).finrank_eq.symm
  have hrn_Φ := Φ.finrank_range_add_finrank_ker
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hrn_Φ
  omega

/-- Pointwise rank bound for the double-eigenvalue Kronecker pencil: for every `lam : 𝕜`,
`rank (evalPencil (A ⊗ₖ B - B ⊗ₖ A) (1 ⊗ₖ B - B ⊗ₖ 1) lam) ≤ m^2 - m`. -/
theorem doubleEig_evalPencil_rank_le {m : ℕ} {𝕜 : Type*} [Field 𝕜]
    (A B : Matrix (Fin m) (Fin m) 𝕜) (lam : 𝕜) :
    (evalPencil (A ⊗ₖ B - B ⊗ₖ A)
        ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ B - B ⊗ₖ 1) lam).rank ≤ m * m - m := by
  have heq : evalPencil (A ⊗ₖ B - B ⊗ₖ A)
        ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ B - B ⊗ₖ 1) lam =
      (A - lam • 1) ⊗ₖ B - B ⊗ₖ (A - lam • 1) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [evalPencil_apply, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [heq]
  exact kronecker_commutator_rank_le (A - lam • 1) B

/-- **Sharp normal-rank bound for the double-eigenvalue pencil (Section 6.2, line 2203 repair)**:
`normalRank (A ⊗ₖ B - B ⊗ₖ A) (1 ⊗ₖ B - B ⊗ₖ 1) ≤ m^2 - m` over any field `𝕜`. -/
theorem doubleEig_normalRank_le {m : ℕ} {𝕜 : Type*} [Field 𝕜]
    (A B : Matrix (Fin m) (Fin m) 𝕜) :
    normalRank (A ⊗ₖ B - B ⊗ₖ A) ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ B - B ⊗ₖ 1) ≤ m * m - m := by
  rw [normalRank_def]
  refine csSup_le ⟨0, ⟨0, 0, by simp⟩⟩ ?_
  rintro r ⟨α, β, rfl⟩
  have heq : α • (A ⊗ₖ B - B ⊗ₖ A) - β • ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ B - B ⊗ₖ 1) =
      (α • A - β • 1) ⊗ₖ B - B ⊗ₖ (α • A - β • 1) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kronecker_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [heq]
  exact kronecker_commutator_rank_le (α • A - β • 1) B

/-- For any `m ≥ 1` and any matrices `A, B : Matrix (Fin m) (Fin m) 𝕜` over any field `𝕜`, the
double-eigenvalue Kronecker pencil `(A ⊗ₖ B - B ⊗ₖ A) - λ (1 ⊗ₖ B - B ⊗ₖ 1)` is singular. -/
theorem doubleEig_not_isRegularPencil {m : ℕ} {𝕜 : Type*} [Field 𝕜] (hm : 1 ≤ m)
    (A B : Matrix (Fin m) (Fin m) 𝕜) :
    ¬ IsRegularPencil (A ⊗ₖ B - B ⊗ₖ A) ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ B - B ⊗ₖ 1) := by
  intro hreg
  let φ : 𝕜[X] →+* RatFunc 𝕜 := algebraMap 𝕜[X] (RatFunc 𝕜)
  have hdet0 : ((pencilPolyMat (A ⊗ₖ B - B ⊗ₖ A)
      ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ B - B ⊗ₖ 1)).map φ).det = 0 := by
    have hlt : ((pencilPolyMat (A ⊗ₖ B - B ⊗ₖ A)
        ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ B - B ⊗ₖ 1)).map φ).rank < m * m := by
      let A' : Matrix (Fin m) (Fin m) (RatFunc 𝕜) := A.map (φ.comp Polynomial.C)
      let B' : Matrix (Fin m) (Fin m) (RatFunc 𝕜) := B.map (φ.comp Polynomial.C)
      let lam : RatFunc 𝕜 := φ Polynomial.X
      have hmap : (pencilPolyMat (A ⊗ₖ B - B ⊗ₖ A)
          ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ B - B ⊗ₖ 1)).map φ =
          (A' - lam • 1) ⊗ₖ B' - B' ⊗ₖ (A' - lam • 1) := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp only [Matrix.map_apply, pencilPolyMat_apply, Matrix.sub_apply, Matrix.kronecker_apply,
          Matrix.one_apply, map_sub, map_mul, RingHom.coe_comp, Function.comp_apply,
          A', B', lam, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> simp <;> ring
      rw [hmap]
      have hle := kronecker_commutator_rank_le (A' - lam • 1) B'
      have hlt_mm : m * m - m < m * m := by
        have hpos : 0 < m * m := Nat.mul_pos hm hm
        omega
      exact lt_of_le_of_lt hle hlt_mm
    by_contra hne
    have hfull := Matrix.rank_of_det_ne_zero hne
    rw [Fintype.card_prod, Fintype.card_fin] at hfull
    omega
  have hdet_map : ((pencilPolyMat (A ⊗ₖ B - B ⊗ₖ A)
      ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ B - B ⊗ₖ 1)).map φ).det =
      φ (pencilDetPoly (A ⊗ₖ B - B ⊗ₖ A)
        ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ B - B ⊗ₖ 1)) := by
    change (φ.mapMatrix _).det = _
    rw [← RingHom.map_det, pencilDetPoly_def]
  rw [hdet_map] at hdet0
  have hpoly0 : pencilDetPoly (A ⊗ₖ B - B ⊗ₖ A)
      ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ B - B ⊗ₖ 1) = 0 :=
    IsFractionRing.injective 𝕜[X] (RatFunc 𝕜) (by rw [hdet0, map_zero])
  exact hreg hpoly0

end DoubleEigenvalue

section RationalNEPv

/-- First block matrix `[A; rᵀ] : Matrix (Fin ℓ ⊕ Fin 1) (Fin ℓ) 𝕜` of the two-parameter
reformulation in Section 6.3. -/
def nepMat0 {ℓ : ℕ} {𝕜 : Type*} (A : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (r : Fin ℓ → 𝕜) :
    Matrix (Fin ℓ ⊕ Fin 1) (Fin ℓ) 𝕜 :=
  fromRows A (Matrix.of fun (_ : Fin 1) j ↦ r j)

/-- Definitional expansion of `nepMat0`. -/
theorem nepMat0_def {ℓ : ℕ} {𝕜 : Type*} (A : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (r : Fin ℓ → 𝕜) :
    nepMat0 A r = fromRows A (Matrix.of fun (_ : Fin 1) j ↦ r j) :=
  rfl

/-- Second block matrix `[B; 0] : Matrix (Fin ℓ ⊕ Fin 1) (Fin ℓ) 𝕜` of the two-parameter
reformulation in Section 6.3. -/
def nepMat1 {ℓ : ℕ} {𝕜 : Type*} [Zero 𝕜] (B : Matrix (Fin ℓ) (Fin ℓ) 𝕜) :
    Matrix (Fin ℓ ⊕ Fin 1) (Fin ℓ) 𝕜 :=
  fromRows B 0

/-- Definitional expansion of `nepMat1`. -/
theorem nepMat1_def {ℓ : ℕ} {𝕜 : Type*} [Zero 𝕜] (B : Matrix (Fin ℓ) (Fin ℓ) 𝕜) :
    nepMat1 B = fromRows B 0 :=
  rfl

/-- Repaired third block matrix `[C; -sᵀ] : Matrix (Fin ℓ ⊕ Fin 1) (Fin ℓ) 𝕜` of the two-parameter
reformulation in Section 6.3 (repairing line 2417's `+sᵀ`). -/
def nepMat2 {ℓ : ℕ} {𝕜 : Type*} [Neg 𝕜] (C : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (s : Fin ℓ → 𝕜) :
    Matrix (Fin ℓ ⊕ Fin 1) (Fin ℓ) 𝕜 :=
  fromRows C (Matrix.of fun (_ : Fin 1) j ↦ -(s j))

/-- Definitional expansion of `nepMat2`. -/
theorem nepMat2_def {ℓ : ℕ} {𝕜 : Type*} [Neg 𝕜] (C : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (s : Fin ℓ → 𝕜) :
    nepMat2 C s = fromRows C (Matrix.of fun (_ : Fin 1) j ↦ -(s j)) :=
  rfl

/-- Kronecker pencil matrix `A_K := [A; rᵀ] ⊗ [C; -sᵀ] - [C; -sᵀ] ⊗ [A; rᵀ]` of size
`(ℓ + 1)^2 × ℓ^2` in `\eqref{eq:pde-right}`. -/
def nepKronA {ℓ : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (A C : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (r s : Fin ℓ → 𝕜) :
    Matrix ((Fin ℓ ⊕ Fin 1) × (Fin ℓ ⊕ Fin 1)) (Fin ℓ × Fin ℓ) 𝕜 :=
  nepMat0 A r ⊗ₖ nepMat2 C s - nepMat2 C s ⊗ₖ nepMat0 A r

/-- Definitional expansion of `nepKronA`. -/
theorem nepKronA_def {ℓ : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (A C : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (r s : Fin ℓ → 𝕜) :
    nepKronA A C r s = nepMat0 A r ⊗ₖ nepMat2 C s - nepMat2 C s ⊗ₖ nepMat0 A r :=
  rfl

/-- Repaired Kronecker pencil matrix `B_K := [B; 0] ⊗ [C; -sᵀ] - [C; -sᵀ] ⊗ [B; 0]` of size
`(ℓ + 1)^2 × ℓ^2` in `\eqref{eq:pde-right}` (repairing lines 2432/2438's `[B; rᵀ]`). -/
def nepKronB {ℓ : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (B C : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (s : Fin ℓ → 𝕜) :
    Matrix ((Fin ℓ ⊕ Fin 1) × (Fin ℓ ⊕ Fin 1)) (Fin ℓ × Fin ℓ) 𝕜 :=
  nepMat1 B ⊗ₖ nepMat2 C s - nepMat2 C s ⊗ₖ nepMat1 B

/-- Definitional expansion of `nepKronB`. -/
theorem nepKronB_def {ℓ : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (B C : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (s : Fin ℓ → 𝕜) :
    nepKronB B C s = nepMat1 B ⊗ₖ nepMat2 C s - nepMat2 C s ⊗ₖ nepMat1 B :=
  rfl

private lemma nepMat0_mulVec {ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (A : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (r x : Fin ℓ → 𝕜) :
    nepMat0 A r *ᵥ x = Sum.elim (A *ᵥ x) (fun _ ↦ r ⬝ᵥ x) := by
  ext i
  rcases i with i | j <;> simp [nepMat0, Matrix.mulVec, dotProduct]

private lemma nepMat1_mulVec {ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (B : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (x : Fin ℓ → 𝕜) :
    nepMat1 B *ᵥ x = Sum.elim (B *ᵥ x) 0 := by
  ext i
  rcases i with i | j <;> simp [nepMat1, Matrix.mulVec, dotProduct]

private lemma nepMat2_mulVec {ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (C : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (s x : Fin ℓ → 𝕜) :
    nepMat2 C s *ᵥ x = Sum.elim (C *ᵥ x) (fun _ ↦ -(s ⬝ᵥ x)) := by
  ext i
  rcases i with i | j <;> simp [nepMat2, Matrix.mulVec, dotProduct]

/-- **Section 6.3 two-parameter equivalence**: when `s ⬝ᵥ x ≠ 0`, `x` solves the rational
eigenvalue problem `A x - λ B x + ((rᵀ x)/(sᵀ x)) C x = 0` iff there exists `μ` with
`(nepMat0 A r - λ nepMat1 B + μ nepMat2 C s) x = 0`. -/
theorem nep_twoParam_iff {ℓ : ℕ} {𝕜 : Type*} [Field 𝕜]
    (A B C : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (r s x : Fin ℓ → 𝕜) (lam : 𝕜) (hsx : s ⬝ᵥ x ≠ 0) :
    (∃ μ : 𝕜, (nepMat0 A r - lam • nepMat1 B + μ • nepMat2 C s) *ᵥ x = 0) ↔
      A *ᵥ x - lam • (B *ᵥ x) + ((r ⬝ᵥ x) / (s ⬝ᵥ x)) • (C *ᵥ x) = 0 := by
  constructor
  · rintro ⟨μ, hμ⟩
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      nepMat0_mulVec, nepMat1_mulVec, nepMat2_mulVec] at hμ
    have htop : A *ᵥ x - lam • (B *ᵥ x) + μ • (C *ᵥ x) = 0 := by
      ext i
      simpa using congr_fun hμ (Sum.inl i)
    have hbot : r ⬝ᵥ x - μ * (s ⬝ᵥ x) = 0 := by
      simpa [sub_eq_add_neg] using congr_fun hμ (Sum.inr 0)
    have hμ_eq : μ = (r ⬝ᵥ x) / (s ⬝ᵥ x) := by
      field_simp [hsx]
      exact (sub_eq_zero.mp hbot).symm
    rwa [← hμ_eq]
  · intro h
    refine ⟨(r ⬝ᵥ x) / (s ⬝ᵥ x), ?_⟩
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      nepMat0_mulVec, nepMat1_mulVec, nepMat2_mulVec]
    ext i
    rcases i with i | j
    · simpa using congr_fun h i
    · have hbot : r ⬝ᵥ x + ((r ⬝ᵥ x) / (s ⬝ᵥ x)) * -(s ⬝ᵥ x) = 0 := by
        field_simp [hsx]
        ring
      simpa using hbot

/-- **Section 6.3 Kronecker elimination equivalence (`\eqref{eq:pde-right}`, repaired)**:
when `s ⬝ᵥ x ≠ 0`, `(nepKronA A C r s - lam • nepKronB B C s) *ᵥ (x ⊗ x) = 0` holds iff
`A x - λ B x + ((rᵀ x)/(sᵀ x)) C x = 0`. -/
theorem nep_kron_iff {ℓ : ℕ} {𝕜 : Type*} [Field 𝕜]
    (A B C : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (r s x : Fin ℓ → 𝕜) (lam : 𝕜) (hsx : s ⬝ᵥ x ≠ 0) :
    evalPencil (nepKronA A C r s) (nepKronB B C s) lam *ᵥ (fun ij ↦ x ij.1 * x ij.2) = 0 ↔
      A *ᵥ x - lam • (B *ᵥ x) + ((r ⬝ᵥ x) / (s ⬝ᵥ x)) • (C *ᵥ x) = 0 := by
  let M₀ := nepMat0 A r
  let M₁ := nepMat1 B
  let M₂ := nepMat2 C s
  have hP : evalPencil (nepKronA A C r s) (nepKronB B C s) lam =
      (M₀ - lam • M₁) ⊗ₖ M₂ - M₂ ⊗ₖ (M₀ - lam • M₁) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [evalPencil_apply, nepKronA, nepKronB, Matrix.sub_apply, Matrix.kronecker_apply,
      Matrix.smul_apply, smul_eq_mul, M₀, M₁, M₂]
    ring
  have hmv : evalPencil (nepKronA A C r s) (nepKronB B C s) lam *ᵥ (fun ij ↦ x ij.1 * x ij.2) =
      fun p ↦ ((M₀ - lam • M₁) *ᵥ x) p.1 * (M₂ *ᵥ x) p.2 -
        (M₂ *ᵥ x) p.1 * ((M₀ - lam • M₁) *ᵥ x) p.2 := by
    rw [hP, Matrix.sub_mulVec, Matrix.kronecker_mulVec_mul, Matrix.kronecker_mulVec_mul]
    rfl
  rw [hmv, ← nep_twoParam_iff A B C r s x lam hsx]
  constructor
  · intro h
    refine ⟨(r ⬝ᵥ x) / (s ⬝ᵥ x), ?_⟩
    rw [Matrix.add_mulVec, Matrix.smul_mulVec]
    ext p
    have hp := congr_fun h (p, Sum.inr 0)
    have hM2_bot : (M₂ *ᵥ x) (Sum.inr 0) = -(s ⬝ᵥ x) := by
      simp [M₂, nepMat2_mulVec]
    have hM01_bot : ((M₀ - lam • M₁) *ᵥ x) (Sum.inr 0) = r ⬝ᵥ x := by
      simp [M₀, M₁, Matrix.sub_mulVec, Matrix.smul_mulVec, nepMat0_mulVec, nepMat1_mulVec]
    rw [hM2_bot, hM01_bot] at hp
    have hlin : ((M₀ - lam • M₁) *ᵥ x) p * (-(s ⬝ᵥ x)) = (M₂ *ᵥ x) p * (r ⬝ᵥ x) :=
      sub_eq_zero.mp hp
    have hneg : -(s ⬝ᵥ x) ≠ 0 := neg_ne_zero.mpr hsx
    have hmul0 : (((M₀ - lam • M₁) *ᵥ x) p + ((r ⬝ᵥ x) / (s ⬝ᵥ x)) * (M₂ *ᵥ x) p) *
        (-(s ⬝ᵥ x)) = 0 := by
      calc (((M₀ - lam • M₁) *ᵥ x) p + ((r ⬝ᵥ x) / (s ⬝ᵥ x)) * (M₂ *ᵥ x) p) * (-(s ⬝ᵥ x))
          = ((M₀ - lam • M₁) *ᵥ x) p * (-(s ⬝ᵥ x)) +
              (M₂ *ᵥ x) p * (((r ⬝ᵥ x) / (s ⬝ᵥ x)) * (-(s ⬝ᵥ x))) := by ring
        _ = ((M₀ - lam • M₁) *ᵥ x) p * (-(s ⬝ᵥ x)) - (M₂ *ᵥ x) p * (r ⬝ᵥ x) := by
            simp only [mul_neg, div_mul_cancel₀ _ hsx]; ring
        _ = 0 := sub_eq_zero.mpr hlin
    exact (mul_eq_zero.mp hmul0).resolve_right hneg
  · rintro ⟨μ, hμ⟩
    ext ⟨p₁, p₂⟩
    have hp₁ := congr_fun hμ p₁
    have hp₂ := congr_fun hμ p₂
    rw [Matrix.add_mulVec, Matrix.smul_mulVec] at hp₁ hp₂
    have e₁ : ((M₀ - lam • M₁) *ᵥ x) p₁ = -(μ * (M₂ *ᵥ x) p₁) := eq_neg_of_add_eq_zero_left hp₁
    have e₂ : ((M₀ - lam • M₁) *ᵥ x) p₂ = -(μ * (M₂ *ᵥ x) p₂) := eq_neg_of_add_eq_zero_left hp₂
    simp only [Pi.zero_apply]
    rw [e₁, e₂]
    ring

/-- Column symmetric compression `Matrix R (Fin ℓ × Fin ℓ) 𝕜 →ₗ[𝕜] Matrix R (SymPair ℓ) 𝕜`
combining symmetric off-diagonal column pairs `(i, j)` and `(j, i)` (`i < j`) into one column
(Section 6.3, lines 2442--2443). -/
def symCompressMat {R : Type*} {ℓ : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (M : Matrix R (Fin ℓ × Fin ℓ) 𝕜) : Matrix R (SymPair ℓ) 𝕜 :=
  Matrix.of fun a p ↦ if p.1.1 = p.1.2 then M a p.1 else M a p.1 + M a p.1.swap

/-- Symmetric Kronecker vector `symVec x ⟨(i, j), _⟩ = x i * x j` of length `ℓ * (ℓ + 1) / 2`. -/
def symVec {ℓ : ℕ} {𝕜 : Type*} [Mul 𝕜] (x : Fin ℓ → 𝕜) : SymPair ℓ → 𝕜 :=
  fun p ↦ x p.1.1 * x p.1.2

@[simp]
theorem evalPencil_symCompressMat {R : Type*} {ℓ : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (A B : Matrix R (Fin ℓ × Fin ℓ) 𝕜) (lam : 𝕜) :
    evalPencil (symCompressMat A) (symCompressMat B) lam =
      symCompressMat (evalPencil A B lam) := by
  ext a p
  by_cases h : p.1.1 = p.1.2
  · simp only [evalPencil_apply, symCompressMat, Matrix.of_apply, h, ite_true]
  · simp only [evalPencil_apply, symCompressMat, Matrix.of_apply, h, ite_false]
    noncomm_ring

/-- Applying `symCompressMat M` to `symVec x` equals `M *ᵥ (fun ij ↦ x ij.1 * x ij.2)` for any
matrix `M`. -/
theorem symCompressMat_mulVec_symVec {R : Type*} {ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (M : Matrix R (Fin ℓ × Fin ℓ) 𝕜) (x : Fin ℓ → 𝕜) :
    symCompressMat M *ᵥ symVec x = M *ᵥ (fun ij ↦ x ij.1 * x ij.2) := by
  ext a
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (prodSplitSymEquiv ℓ).symm, Fintype.sum_sum_type]
  have hsym : ∑ p : SymPair ℓ, M a p.1 * (x p.1.1 * x p.1.2) +
        ∑ q : StrictPair ℓ, M a (q.1.2, q.1.1) * (x q.1.2 * x q.1.1) =
      ∑ p : SymPair ℓ, symCompressMat M a p * symVec x p := by
    let f : SymPair ℓ → 𝕜 := fun p ↦
      if p.1.1 < p.1.2 then M a p.1.swap * (x p.1.1 * x p.1.2) else 0
    have hsplit : ∑ p : SymPair ℓ, symCompressMat M a p * symVec x p =
        ∑ p : SymPair ℓ, (M a p.1 * (x p.1.1 * x p.1.2) + f p) := by
      refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
      by_cases heq : i = j
      · subst heq; simp [symCompressMat, symVec, f]
      · have hlt : i < j := lt_of_le_of_ne hij heq
        simp [symCompressMat, symVec, f, hlt.ne, hlt]
        ring
    have hstrict : ∑ p : SymPair ℓ, f p =
        ∑ q : StrictPair ℓ, M a (q.1.2, q.1.1) * (x q.1.2 * x q.1.1) := by
      rw [← Equiv.sum_comp (symPairSplitStrictEquiv ℓ).symm, Fintype.sum_sum_type]
      have hdiag : ∑ i : Fin ℓ, f ((symPairSplitStrictEquiv ℓ).symm (Sum.inr i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [f, symPairSplitStrictEquiv]
      rw [hdiag, add_zero]
      refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
      simp [f, symPairSplitStrictEquiv, hij, mul_comm (x j) (x i)]
    rw [hsplit, Finset.sum_add_distrib, hstrict]
  rw [← hsym]
  simp [prodSplitSymEquiv]

/-- Over a domain, `symVec x ≠ 0 ↔ x ≠ 0`. -/
theorem symVec_ne_zero_iff {ℓ : ℕ} {𝕜 : Type*} [Ring 𝕜] [IsDomain 𝕜] (x : Fin ℓ → 𝕜) :
    symVec x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    apply h; subst hx; ext p; simp [symVec]
  · intro hx h0
    apply hx
    ext i
    have hi := congr_fun h0 ⟨(i, i), le_rfl⟩
    simp only [symVec, Pi.zero_apply, mul_self_eq_zero] at hi
    exact hi

/-- **Section 6.3 compressed rectangular equivalence (`(ℓ + 1)^2 × (ℓ*(ℓ+1)/2)`)**:
when `s ⬝ᵥ x ≠ 0`, `evalPencil (symCompressMat (nepKronA A C r s))
(symCompressMat (nepKronB B C s)) lam *ᵥ symVec x = 0` iff
`A x - λ B x + ((rᵀ x)/(sᵀ x)) C x = 0`. -/
theorem nep_symCompress_iff {ℓ : ℕ} {𝕜 : Type*} [Field 𝕜]
    (A B C : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (r s x : Fin ℓ → 𝕜) (lam : 𝕜) (hsx : s ⬝ᵥ x ≠ 0) :
    evalPencil (symCompressMat (nepKronA A C r s)) (symCompressMat (nepKronB B C s)) lam *ᵥ
        symVec x = 0 ↔
      A *ᵥ x - lam • (B *ᵥ x) + ((r ⬝ᵥ x) / (s ⬝ᵥ x)) • (C *ᵥ x) = 0 := by
  rw [evalPencil_symCompressMat, symCompressMat_mulVec_symVec,
    nep_kron_iff A B C r s x lam hsx]

/-- Row and column dimensions of the compressed rectangular NEPv pencil in Section 6.3:
`(ℓ + 1)^2` rows and `ℓ * (ℓ + 1) / 2` columns (`10201 × 5050` for `ℓ = 100`). -/
theorem nep_symCompress_dims (ℓ : ℕ) :
    Fintype.card ((Fin ℓ ⊕ Fin 1) × (Fin ℓ ⊕ Fin 1)) = (ℓ + 1) ^ 2 ∧
      Fintype.card (SymPair ℓ) = ℓ * (ℓ + 1) / 2 :=
  ⟨by simp [pow_two], card_symPair ℓ⟩

end RationalNEPv

end Papers.arxiv_2411_02895
