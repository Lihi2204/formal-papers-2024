module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Alessio Caminata, Irene
   Villa, "A new multivariate primitive from CCZ equivalence", arXiv:2405.20968,
   https://arxiv.org/abs/2405.20968. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2405_20968.Pesto

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Key Sizes, Reduced `A₁` Key Spaces, and Computational Cost of `Pesto`

This module formalizes Section 4.2–4.3 (`\label{prop:pestokeysize}`, and Proposition 2) of
Calderini, Caminata, and Villa,
*A new multivariate primitive from CCZ equivalence* (`arXiv:2405.20968`):

- Proposition 1: exact `Module.finrank` of the public key space
  $m \binom{n+4}{4}$ and secret key space
  $m^2 + m + n^2 + n + t\binom{n-t+2}{2} + (m-t)\binom{t+s+2}{2} + (m-t)(n-t-s)(t+s+1)$.
- Remark `\label{rmk:A1 reduced}` and Table 1: reduced block-triangular
  $A_1$ key spaces, degree-$\le 2$ preservation of the first $t$ public equations, exact
  `Module.finrank` formulas, and verification of all three rows of Table 1.
- Proposition 2 (Section 4.3, unlabeled) & Remark on encryption cost: exact direct-evaluation
  multiplication and addition counts $\mathfrak{m}_1, \mathfrak{m}_2, \mathfrak{m}_4$,
  verification cost $m \mathfrak{m}_4(n)$, and signing cost analysis comparing the paper's
  additive step formula with exact sequential and simultaneous OV evaluation (documenting the
  omitted vinegar–vinegar and vinegar–oil cross-term multiplications).
-/

public section

namespace Papers.arxiv_2405_20968

open MvPolynomial

section KeySizes

/-- Linear equivalence decomposing `((Fin d → K) →ᵃ[K] (Fin d → K))` into its linear part and
constant term. -/
noncomputable def affineMapDecompEquiv (K : Type*) [Field K] (d : ℕ) :
    ((Fin d → K) →ᵃ[K] (Fin d → K)) ≃ₗ[K]
      ((Fin d → K) →ₗ[K] (Fin d → K)) × (Fin d → K) where
  toFun A := (A.linear, A 0)
  invFun p := p.1.toAffineMap + AffineMap.const K (Fin d → K) p.2
  map_add' A B := rfl
  map_smul' c A := rfl
  left_inv A := by
    ext x i
    have h := congrFun (A.map_vadd (0 : Fin d → K) x) i
    simpa [vadd_eq_add] using h.symm
  right_inv p := by
    refine Prod.ext ?_ ?_
    · ext x i
      simp
    · ext i
      simp

/-- Dimension of the space of affine maps `K^d →ᵃ[K] K^d` is `d^2 + d`. -/
theorem finrank_affineMap_fin (K : Type*) [Field K] (d : ℕ) :
    Module.finrank K ((Fin d → K) →ᵃ[K] (Fin d → K)) = d ^ 2 + d := by
  have eMat : Matrix (Fin d) (Fin d) K ≃ₗ[K] (Fin d × Fin d → K) :=
    { toFun := fun M p ↦ M p.1 p.2
      invFun := fun f i j ↦ f (i, j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [(affineMapDecompEquiv K d).finrank_eq, Module.finrank_prod,
    (LinearMap.toMatrix' (R := K) (m := Fin d) (n := Fin d)).finrank_eq,
    eMat.finrank_eq, Module.finrank_pi, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, sq]

/-- The public key coefficient space of a `Pesto` scheme: `m` polynomials in `n` variables of
total degree at most `4` (Proposition 1). -/
abbrev PestoPublicKeySpace (K : Type*) [Field K] (n m : ℕ) : Type _ :=
  Fin m → MvPolynomial.restrictTotalDegree (Fin n) K 4

/-- The secret key parameter space of a `Pesto` scheme: `(A₁, A₂, q, U)`
(Proposition 1). -/
abbrev PestoSecretKeySpace (K : Type*) [Field K] (n m t s : ℕ) : Type _ :=
  ((Fin m → K) →ᵃ[K] (Fin m → K)) ×
  ((Fin n → K) →ᵃ[K] (Fin n → K)) ×
  (Fin t → MvPolynomial.restrictTotalDegree (Fin (n - t)) K 2) ×
  (Fin (m - t) → ovPolySubmodule K n (t + s))

/-- Proposition 1 (`\label{prop:pestokeysize}`, part 1): The public key space of a `Pesto` scheme
has dimension `m * C(n + 4, 4)` over `K`. -/
theorem finrank_pestoPublicKeySpace (K : Type*) [Field K] (n m : ℕ) :
    Module.finrank K (PestoPublicKeySpace K n m) = m * (n + 4).choose 4 := by
  have : Module.Finite K (MvPolynomial.restrictTotalDegree (Fin n) K 4) :=
    Module.finite_of_finrank_pos (by
      rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
      exact Nat.choose_pos (by omega))
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, add_comm,
    Nat.choose_symm_add]

/-- Proposition 1 (`\label{prop:pestokeysize}`, part 2): The secret key space of a `Pesto` scheme
has dimension `m^2 + m + n^2 + n + t * C(n - t + 2, 2) + (m - t) * C(t + s + 2, 2) +
(m - t) * (n - t - s) * (t + s + 1)` over `K`. -/
theorem finrank_pestoSecretKeySpace (K : Type*) [Field K] {n m t s : ℕ}
    (hs : t + s ≤ n) :
    Module.finrank K (PestoSecretKeySpace K n m t s) =
      m ^ 2 + m + n ^ 2 + n + t * (n - t + 2).choose 2 +
        (m - t) * (t + s + 2).choose 2 + (m - t) * (n - t - s) * (t + s + 1) := by
  have : Module.Finite K ((Fin m → K) →ᵃ[K] (Fin m → K)) :=
    Module.Finite.equiv (affineMapDecompEquiv K m).symm
  have : Module.Finite K ((Fin n → K) →ᵃ[K] (Fin n → K)) :=
    Module.Finite.equiv (affineMapDecompEquiv K n).symm
  have : Module.Finite K (MvPolynomial.restrictTotalDegree (Fin (n - t)) K 2) :=
    Module.finite_of_finrank_pos (by
      rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
      exact Nat.choose_pos (by omega))
  have : Module.Finite K (ovPolySubmodule K n (t + s)) :=
    Module.finite_of_finrank_pos (by
      rw [finrank_ovPolySubmodule K hs]
      have hpos : 0 < (t + s + 2).choose 2 := Nat.choose_pos (by omega)
      omega)
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    finrank_affineMap_fin, finrank_affineMap_fin,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, add_comm 2 (n - t),
    Nat.choose_symm_add, finrank_ovPolySubmodule K hs]
  have hsub : n - (t + s) = n - t - s := (Nat.sub_sub n t s).symm
  rw [hsub]
  ring

/-- Submodule of affine maps `A₁ : K^m →ᵃ[K] K^m` whose linear part has a zero `t × (m - t)`
upper-right block, as proposed in Remark `\label{rmk:A1 reduced}`. -/
noncomputable def blockLowerAffineSubmodule (K : Type*) [Field K] (m t : ℕ) :
    Submodule K ((Fin m → K) →ᵃ[K] (Fin m → K)) where
  carrier := { A | ∀ (i j : Fin m), i.1 < t → t ≤ j.1 → LinearMap.toMatrix' A.linear i j = 0 }
  add_mem' := by
    intro A B hA hB i j hi hj
    have hlin : (A + B).linear = A.linear + B.linear := rfl
    rw [hlin, map_add, Matrix.add_apply, hA i j hi hj, hB i j hi hj, add_zero]
  zero_mem' := by
    intro i j _ _
    have hlin : (0 : (Fin m → K) →ᵃ[K] (Fin m → K)).linear = 0 := rfl
    rw [hlin, map_zero, Matrix.zero_apply]
  smul_mem' := by
    intro c A hA i j hi hj
    have hlin : (c • A).linear = c • A.linear := rfl
    rw [hlin, map_smul, Matrix.smul_apply, hA i j hi hj, smul_zero]

/-- Remark `\label{rmk:A1 reduced}`: When `A₁` has a zero `t × (m - t)` upper-right block, the
first `t` public polynomials of `Pesto` have total degree at most `2`. -/
theorem PestoScheme.publicPoly_head_mem_restrictTotalDegree_two
    {K : Type*} [Field K] {n m t s : ℕ} {htn : t ≤ n} {htm : t ≤ m} {hs : t + s ≤ n}
    (S : PestoScheme K n m t s htn htm hs)
    (hA₁ : S.A₁.toAffineMap ∈ blockLowerAffineSubmodule K m t)
    (i : Fin m) (hi : i.1 < t) :
    S.publicPoly i ∈ MvPolynomial.restrictTotalDegree (Fin n) K 2 := by
  rw [MvPolynomial.mem_restrictTotalDegree, PestoScheme.publicPoly_eq]
  have hinner :
      (MvPolynomial.aeval S.twistedPoly (affinePoly S.A₁.toAffineMap i)).totalDegree ≤ 2 := by
    rw [affinePoly_eq, map_add, map_sum]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · simp [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
    · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ ↦ ?_)
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      by_cases hj : j.1 < t
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
        exact S.twistedPoly_head_totalDegree_le_two j hj
      · have hzero : S.A₁.toAffineMap.linear (Pi.single j 1) i = 0 := by
          have hmat := hA₁ i j hi (by omega)
          simpa [LinearMap.toMatrix'_apply] using hmat
        rw [hzero, map_zero, zero_mul, MvPolynomial.totalDegree_zero]
        exact Nat.zero_le 2
  calc
    (MvPolynomial.aeval (affinePoly S.A₂.toAffineMap)
        (MvPolynomial.aeval S.twistedPoly (affinePoly S.A₁.toAffineMap i))).totalDegree
        ≤ (MvPolynomial.aeval S.twistedPoly (affinePoly S.A₁.toAffineMap i)).totalDegree * 1 :=
          totalDegree_aeval_le _ _ 1 (totalDegree_affinePoly_le_one S.A₂.toAffineMap)
    _ ≤ 2 * 1 := Nat.mul_le_mul_right 1 hinner
    _ = 2 := Nat.mul_one 2

/-- Reduced public key space under Remark `\label{rmk:A1 reduced}`: `t` quadratic polynomials and
`m - t` quartic polynomials. -/
abbrev ReducedPublicKeySpace (K : Type*) [Field K] (n m t : ℕ) : Type _ :=
  (Fin t → MvPolynomial.restrictTotalDegree (Fin n) K 2) ×
  (Fin (m - t) → MvPolynomial.restrictTotalDegree (Fin n) K 4)

/-- Reduced secret key space under Remark `\label{rmk:A1 reduced}` with block-triangular `A₁`. -/
abbrev ReducedSecretKeySpace (K : Type*) [Field K] (n m t s : ℕ) : Type _ :=
  blockLowerAffineSubmodule K m t ×
  ((Fin n → K) →ᵃ[K] (Fin n → K)) ×
  (Fin t → MvPolynomial.restrictTotalDegree (Fin (n - t)) K 2) ×
  (Fin (m - t) → ovPolySubmodule K n (t + s))

/-- Exact `Module.finrank` of `blockLowerAffineSubmodule K m t`: equals `m^2 - t*(m - t) + m`. -/
theorem finrank_blockLowerAffineSubmodule (K : Type*) [Field K] {m t : ℕ} (htm : t ≤ m) :
    Module.finrank K (blockLowerAffineSubmodule K m t) = m ^ 2 - t * (m - t) + m := by
  classical
  let idx : Type := { p : Fin m × Fin m // ¬ (p.1.1 < t ∧ t ≤ p.2.1) }
  let e : blockLowerAffineSubmodule K m t ≃ₗ[K] (idx → K) × (Fin m → K) :=
    { toFun := fun ⟨A, _⟩ ↦ (fun ⟨p, _⟩ ↦ LinearMap.toMatrix' A.linear p.1 p.2, A 0)
      invFun := fun ⟨M, c⟩ ↦
        let mat : Matrix (Fin m) (Fin m) K :=
          Matrix.of fun i j ↦ if h : ¬ (i.1 < t ∧ t ≤ j.1) then M ⟨(i, j), h⟩ else 0
        ⟨(Matrix.toLin' mat).toAffineMap + AffineMap.const K _ c, by
          intro i j hi hj
          have hlin : ((Matrix.toLin' mat).toAffineMap + AffineMap.const K (Fin m → K) c).linear =
              Matrix.toLin' mat := by
            ext x k; simp
          rw [hlin, LinearMap.toMatrix'_toLin']
          have hnot : ¬ ¬ (i.1 < t ∧ t ≤ j.1) := not_not.mpr ⟨hi, hj⟩
          simp only [mat, Matrix.of_apply, hnot, ↓reduceDIte]⟩
      map_add' := fun ⟨A, _⟩ ⟨B, _⟩ ↦ by
        refine Prod.ext (funext fun ⟨p, _⟩ ↦ ?_) (funext fun _ ↦ rfl)
        have hlin : (A + B).linear = A.linear + B.linear := rfl
        simp [hlin]
      map_smul' := fun r ⟨A, _⟩ ↦ by
        refine Prod.ext (funext fun ⟨p, _⟩ ↦ ?_) (funext fun _ ↦ rfl)
        have hlin : (r • A).linear = r • A.linear := rfl
        simp [hlin]
      left_inv := fun ⟨A, hA⟩ ↦ by
        apply Subtype.ext
        ext x k
        have hlin : A x = A.linear x + A 0 := by simpa using A.map_vadd (0 : Fin m → K) x
        let mat : Matrix (Fin m) (Fin m) K :=
          Matrix.of fun i j ↦
            if _h : ¬ (i.1 < t ∧ t ≤ j.1) then LinearMap.toMatrix' A.linear i j else 0
        have hmat : mat = LinearMap.toMatrix' A.linear := by
          ext i j
          simp only [mat, Matrix.of_apply]
          by_cases h : i.1 < t ∧ t ≤ j.1
          · split_ifs
            exact (hA i j h.1 h.2).symm
          · split_ifs
            rfl
        change (Matrix.toLin' mat x + A 0) k = A x k
        rw [hmat, Matrix.toLin'_toMatrix', hlin]
      right_inv := fun ⟨M, c⟩ ↦ by
        refine Prod.ext (funext fun ⟨⟨i, j⟩, hij⟩ ↦ ?_) (funext fun k ↦ by simp)
        dsimp only at hij ⊢
        have hlin : ((Matrix.toLin' (Matrix.of fun i j ↦
            if h : ¬ (i.1 < t ∧ t ≤ j.1) then M ⟨(i, j), h⟩ else 0)).toAffineMap +
            AffineMap.const K (Fin m → K) c).linear =
            Matrix.toLin' (Matrix.of fun i j ↦
              if h : ¬ (i.1 < t ∧ t ≤ j.1) then M ⟨(i, j), h⟩ else 0) := by
          ext x k; simp
        rw [hlin, LinearMap.toMatrix'_toLin', Matrix.of_apply]
        split_ifs
        rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin]
  congr 1
  have hcard : Fintype.card idx + t * (m - t) = m ^ 2 := by
    let bad : Type := { p : Fin m × Fin m // p.1.1 < t ∧ t ≤ p.2.1 }
    have hbad : Fintype.card bad = t * (m - t) := by
      let eb : Fin t × Fin (m - t) ≃ bad :=
        { toFun := fun ⟨i, j⟩ ↦
            ⟨(⟨i.1, Nat.lt_of_lt_of_le i.2 htm⟩, ⟨t + j.1, by omega⟩),
             ⟨i.2, by dsimp only; omega⟩⟩
          invFun := fun ⟨⟨i, j⟩, ⟨hi, hj⟩⟩ ↦ (⟨i.1, hi⟩, ⟨j.1 - t, by omega⟩)
          left_inv := fun ⟨i, j⟩ ↦
            Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
          right_inv := fun p ↦ by
            rcases p with ⟨⟨i, j⟩, hi, hj⟩
            dsimp only at hi hj
            exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))) }
      rw [← Fintype.card_congr eb, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [← hbad, Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, sq]
    have hle : Fintype.card bad ≤ m * m := by
      have := Fintype.card_subtype_le (p := fun p : Fin m × Fin m ↦ p.1.1 < t ∧ t ≤ p.2.1)
      simpa [Fintype.card_prod, Fintype.card_fin] using this
    rw [Nat.sub_add_cancel hle]
  omega

/-- Remark `\label{rmk:A1 reduced}` (public key size): `(m - t) * C(n + 4, 4) + t * C(n + 2, 2)`.
-/
theorem finrank_reducedPublicKeySpace (K : Type*) [Field K] (n m t : ℕ) :
    Module.finrank K (ReducedPublicKeySpace K n m t) =
      (m - t) * (n + 4).choose 4 + t * (n + 2).choose 2 := by
  have : Module.Finite K (MvPolynomial.restrictTotalDegree (Fin n) K 2) :=
    Module.finite_of_finrank_pos (by
      rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
      exact Nat.choose_pos (by omega))
  have : Module.Finite K (MvPolynomial.restrictTotalDegree (Fin n) K 4) :=
    Module.finite_of_finrank_pos (by
      rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
      exact Nat.choose_pos (by omega))
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    TauCeti.finrank_restrictTotalDegree, TauCeti.finrank_restrictTotalDegree,
    Fintype.card_fin, add_comm 2 n, add_comm 4 n, Nat.choose_symm_add, Nat.choose_symm_add,
    add_comm]

/-- Remark `\label{rmk:A1 reduced}` (secret key size):
`m^2 - t*(m - t) + m + n^2 + n + t*C(n - t + 2, 2) + (m - t)*C(t + s + 2, 2) +
(m - t)*(n - t - s)*(t + s + 1)`. -/
theorem finrank_reducedSecretKeySpace (K : Type*) [Field K] {n m t s : ℕ}
    (htm : t ≤ m) (hs : t + s ≤ n) :
    Module.finrank K (ReducedSecretKeySpace K n m t s) =
      m ^ 2 - t * (m - t) + m + n ^ 2 + n + t * (n - t + 2).choose 2 +
        (m - t) * (t + s + 2).choose 2 + (m - t) * (n - t - s) * (t + s + 1) := by
  have : Module.Finite K ((Fin m → K) →ᵃ[K] (Fin m → K)) :=
    Module.Finite.equiv (affineMapDecompEquiv K m).symm
  have : Module.Finite K ((Fin n → K) →ᵃ[K] (Fin n → K)) :=
    Module.Finite.equiv (affineMapDecompEquiv K n).symm
  have : Module.Finite K (MvPolynomial.restrictTotalDegree (Fin (n - t)) K 2) :=
    Module.finite_of_finrank_pos (by
      rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
      exact Nat.choose_pos (by omega))
  have : Module.Finite K (ovPolySubmodule K n (t + s)) :=
    Module.finite_of_finrank_pos (by
      rw [finrank_ovPolySubmodule K hs]
      have hpos : 0 < (t + s + 2).choose 2 := Nat.choose_pos (by omega)
      omega)
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    finrank_blockLowerAffineSubmodule K htm, finrank_affineMap_fin,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, add_comm 2 (n - t),
    Nat.choose_symm_add, finrank_ovPolySubmodule K hs]
  have hsub : n - (t + s) = n - t - s := (Nat.sub_sub n t s).symm
  rw [hsub, mul_add, ← mul_assoc]
  ring

/-- Table 1: Exact verification of all three parameter rows
`(27, 25, 10, 2)`, `(40, 38, 14, 2)`, and `(57, 55, 20, 2)`. -/
theorem table1_keySizes_verified (K : Type*) [Field K] :
    (Module.finrank K (PestoPublicKeySpace K 27 25) = 786625 ∧
     Module.finrank K (PestoSecretKeySpace K 27 25 10 2) = 7406 ∧
     Module.finrank K (ReducedPublicKeySpace K 27 25 10) = 476035 ∧
     Module.finrank K (ReducedSecretKeySpace K 27 25 10 2) = 7256) ∧
    (Module.finrank K (PestoPublicKeySpace K 40 38) = 5158538 ∧
     Module.finrank K (PestoSecretKeySpace K 40 38 14 2) = 21878 ∧
     Module.finrank K (ReducedPublicKeySpace K 40 38 14) = 3270078 ∧
     Module.finrank K (ReducedSecretKeySpace K 40 38 14 2) = 21542) ∧
    (Module.finrank K (PestoPublicKeySpace K 57 55) = 28702025 ∧
     Module.finrank K (PestoSecretKeySpace K 57 55 20 2) = 59041 ∧
     Module.finrank K (ReducedPublicKeySpace K 57 55 20) = 18299145 ∧
     Module.finrank K (ReducedSecretKeySpace K 57 55 20 2) = 58341) := by
  simp only [finrank_pestoPublicKeySpace,
    finrank_pestoSecretKeySpace K (by omega : 10 + 2 ≤ 27),
    finrank_pestoSecretKeySpace K (by omega : 14 + 2 ≤ 40),
    finrank_pestoSecretKeySpace K (by omega : 20 + 2 ≤ 57),
    finrank_reducedPublicKeySpace,
    finrank_reducedSecretKeySpace K (by omega : 10 ≤ 25) (by omega : 10 + 2 ≤ 27),
    finrank_reducedSecretKeySpace K (by omega : 14 ≤ 38) (by omega : 14 + 2 ≤ 40),
    finrank_reducedSecretKeySpace K (by omega : 20 ≤ 55) (by omega : 20 + 2 ≤ 57)]
  decide

end KeySizes

section ComputationalCost

/-- Direct evaluation multiplication cost $\mathfrak{m}_d(n) = 2\binom{n+d}{d} - n - 2$ for a
polynomial of degree $d \ge 1$ in $n$ variables (Section 4.3): $0$ multiplications for the
constant term, $1$ per linear term, and $2$ per monomial of degree $\ge 2$. -/
def directEvalMuls (d n : ℕ) : ℕ :=
  2 * (n + d).choose d - n - 2

/-- Direct evaluation addition cost $\binom{n+d}{d} - 1$ for summing all monomials of degree
$\le d$ in $n$ variables (Section 4.3). -/
def directEvalAdds (d n : ℕ) : ℕ :=
  (n + d).choose d - 1

/-- Exact derivation of $\mathfrak{m}_d(n) = 2\binom{n+d}{d} - n - 2$ from counting monomials of
degree `0` (cost `0`), degree `1` (cost `1`), and degree `2 ≤ deg ≤ d` (cost `2`). -/
theorem directEvalMuls_eq_monomial_cost {d n : ℕ} (hd : 1 ≤ d) :
    let m0 := Nat.card { s : Fin n →₀ ℕ // s.degree = 0 }
    let m1 := Nat.card { s : Fin n →₀ ℕ // s.degree = 1 }
    let mge2 := Nat.card { s : Fin n →₀ ℕ // 2 ≤ s.degree ∧ s.degree ≤ d }
    0 * m0 + 1 * m1 + 2 * mge2 = directEvalMuls d n := by
  intro m0 m1 mge2
  have hcard_le : ∀ r : ℕ, Nat.card { s : Fin n →₀ ℕ // s.degree ≤ r } = (n + r).choose r := by
    intro r
    have h1 := TauCeti.finrank_restrictTotalDegree (Fin n) ℚ r
    have h2 : Module.finrank ℚ (MvPolynomial.restrictTotalDegree (Fin n) ℚ r) =
        Nat.card { s : Fin n →₀ ℕ // s.degree ≤ r } := by
      rw [MvPolynomial.restrictTotalDegree_eq_restrictSupport, MvPolynomial.finrank_restrictSupport]
      rfl
    rw [← h2, h1, Fintype.card_fin, add_comm, Nat.choose_symm_add]
  have : Finite { s : Fin n →₀ ℕ // s.degree ≤ 1 } := by
    have _ : Module.Finite ℚ (MvPolynomial.restrictTotalDegree (Fin n) ℚ 1) :=
      Module.finite_of_finrank_pos (by
        rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
        exact Nat.choose_pos (by omega))
    exact Module.Finite.finite_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) ℚ 1)
  have : Finite { s : Fin n →₀ ℕ // s.degree ≤ d } := by
    have _ : Module.Finite ℚ (MvPolynomial.restrictTotalDegree (Fin n) ℚ d) :=
      Module.finite_of_finrank_pos (by
        rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
        exact Nat.choose_pos (by omega))
    exact Module.Finite.finite_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) ℚ d)
  have : Finite { s : Fin n →₀ ℕ // s.degree = 0 } :=
    Finite.of_injective
      (fun x ↦ (⟨x.1, by have := x.2; omega⟩ : { s : Fin n →₀ ℕ // s.degree ≤ 1 }))
      (fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
  have : Finite { s : Fin n →₀ ℕ // s.degree = 1 } :=
    Finite.of_injective
      (fun x ↦ (⟨x.1, by have := x.2; omega⟩ : { s : Fin n →₀ ℕ // s.degree ≤ 1 }))
      (fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
  have : Finite { s : Fin n →₀ ℕ // 2 ≤ s.degree ∧ s.degree ≤ d } :=
    Finite.of_injective (fun x ↦ (⟨x.1, x.2.2⟩ : { s : Fin n →₀ ℕ // s.degree ≤ d }))
      (fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
  have hm0 : m0 = 1 := by
    let e0 : { s : Fin n →₀ ℕ // s.degree = 0 } ≃ { s : Fin n →₀ ℕ // s.degree ≤ 0 } :=
      { toFun := fun ⟨s, hs⟩ ↦ ⟨s, by omega⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨s, by omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa [m0, Nat.choose_zero_right] using (Nat.card_congr e0).trans (hcard_le 0)
  have hm1 : m1 = n := by
    let e1 : { s : Fin n →₀ ℕ // s.degree ≤ 1 } ≃
        ({ s : Fin n →₀ ℕ // s.degree = 0 } ⊕ { s : Fin n →₀ ℕ // s.degree = 1 }) :=
      { toFun := fun ⟨s, hs⟩ ↦
          if h0 : s.degree = 0 then Sum.inl ⟨s, h0⟩ else Sum.inr ⟨s, by omega⟩
        invFun := Sum.elim (fun ⟨s, hs⟩ ↦ ⟨s, by omega⟩) (fun ⟨s, hs⟩ ↦ ⟨s, by omega⟩)
        left_inv := fun ⟨s, hs⟩ ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun u ↦ by
          cases u with
          | inl x => rcases x with ⟨s, hs⟩; simp [hs]
          | inr y =>
            rcases y with ⟨s, hs⟩
            have hn : s.degree ≠ 0 := by omega
            simp [hn] }
    have h := Nat.card_congr e1
    rw [Nat.card_sum, hcard_le 1, Nat.choose_one_right] at h
    change n + 1 = m0 + m1 at h
    omega
  have hpart : { s : Fin n →₀ ℕ // s.degree ≤ d } ≃
      ({ s : Fin n →₀ ℕ // s.degree ≤ 1 } ⊕ { s : Fin n →₀ ℕ // 2 ≤ s.degree ∧ s.degree ≤ d }) :=
    { toFun := fun ⟨s, hs⟩ ↦
        if h1 : s.degree ≤ 1 then Sum.inl ⟨s, h1⟩ else Sum.inr ⟨s, ⟨by omega, hs⟩⟩
      invFun := Sum.elim (fun ⟨s, hs⟩ ↦ ⟨s, le_trans hs hd⟩) (fun ⟨s, hs⟩ ↦ ⟨s, hs.2⟩)
      left_inv := fun ⟨s, hs⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun u ↦ by
        cases u with
        | inl x => rcases x with ⟨s, hs⟩; simp [hs]
        | inr y =>
          rcases y with ⟨s, ⟨h2, _⟩⟩
          have hn : ¬ (s.degree ≤ 1) := by omega
          simp [hn] }
  have hsum_card : (n + d).choose d = (n + 1) + mge2 := by
    have h := Nat.card_congr hpart
    rw [Nat.card_sum, hcard_le d, hcard_le 1, Nat.choose_one_right] at h
    exact h
  unfold directEvalMuls
  rw [hm0, hm1, hsum_card]
  omega

/-- Section 4.3: $\mathfrak{m}_1(n) = n$. -/
theorem directEvalMuls_one (n : ℕ) : directEvalMuls 1 n = n := by
  unfold directEvalMuls
  rw [Nat.choose_one_right]
  omega

/-- Section 4.3: $\binom{n+1}{1} - 1 = n$. -/
theorem directEvalAdds_one (n : ℕ) : directEvalAdds 1 n = n := by
  unfold directEvalAdds
  rw [Nat.choose_one_right]
  omega

/-- Section 4.3: $\mathfrak{m}_2(n) = n(n + 2)$. -/
theorem directEvalMuls_two (n : ℕ) : directEvalMuls 2 n = n * (n + 2) := by
  unfold directEvalMuls
  have h2 : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ (n + 2) * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
    simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' heven
  rw [h2]
  have hlin : (n + 2) * (n + 1) = n * (n + 2) + (n + 2) := by ring
  omega

/-- Proposition 2 (Section 4.3, verification cost): Evaluating $G_{\mathrm{pub}}$ ($m$ quartic
polynomials in $n$ variables) takes $m \cdot \mathfrak{m}_4(n)$ multiplications. -/
def pestoVerifyMuls (m n : ℕ) : ℕ :=
  m * directEvalMuls 4 n

/-- Expanded formula for `pestoVerifyMuls`. -/
theorem pestoVerifyMuls_eq (m n : ℕ) :
    pestoVerifyMuls m n = m * (2 * (n + 4).choose 4 - n - 2) := by
  rfl

/-- Proposition 2 (Section 4.3, paper's additive step formula):
$m \mathfrak{m}_1(m) + t \mathfrak{m}_2(n - t) + n \mathfrak{m}_1(n) +
(m - t)(\mathfrak{m}_2(t) + \mathfrak{m}_2(s)) + \mathfrak{M}(m - t, n - t - s)$.
This formula counts evaluating separated quadratic blocks in $x$ and $(y_1, \dots, y_s)$ without
$x$–$y$ or vinegar–oil cross terms. -/
def pestoSignMulsPaper (n m t s : ℕ) (linSolve : ℕ → ℕ → ℕ) : ℕ :=
  m * directEvalMuls 1 m + t * directEvalMuls 2 (n - t) + n * directEvalMuls 1 n +
    (m - t) * (directEvalMuls 2 t + directEvalMuls 2 s) + linSolve (m - t) (n - t - s)

/-- Exact sequential partial-evaluation multiplication count for signing in a general `Pesto` OV
system: substituting `x = w'_T` into `U` requires `m_2(t)` muls for the `x`-quadratic part plus
`(n - t) * m_1(t)` muls for the `x`-`y` cross terms per equation; substituting `y_1, ..., y_s`
then requires `m_2(s)` muls plus `(n - t - s) * m_1(s)` muls for the `y_vin`-`y_oil` cross terms
per equation. -/
def pestoSignMulsSequential (n m t s : ℕ) (linSolve : ℕ → ℕ → ℕ) : ℕ :=
  m * directEvalMuls 1 m + t * directEvalMuls 2 (n - t) + n * directEvalMuls 1 n +
    (m - t) * (directEvalMuls 2 t + (n - t) * directEvalMuls 1 t +
      directEvalMuls 2 s + (n - t - s) * directEvalMuls 1 s) +
    linSolve (m - t) (n - t - s)

/-- Exact simultaneous direct-evaluation multiplication count for signing in a general `Pesto` OV
system: directly evaluating the `(t + s)`-variable vinegar quadratic (`m_2(t + s)` muls) and the
`(n - t - s)` affine oil coefficients (`(n - t - s) * m_1(t + s)` muls) per equation of `U`. -/
def pestoSignMulsSimultaneous (n m t s : ℕ) (linSolve : ℕ → ℕ → ℕ) : ℕ :=
  m * directEvalMuls 1 m + t * directEvalMuls 2 (n - t) + n * directEvalMuls 1 n +
    (m - t) * (directEvalMuls 2 (t + s) + (n - t - s) * directEvalMuls 1 (t + s)) +
    linSolve (m - t) (n - t - s)

/-- Expanded form of Proposition 2's additive step formula using $\mathfrak{m}_1(k) = k$ and
$\mathfrak{m}_2(k) = k(k + 2)$. -/
theorem pestoSignMulsPaper_eq (n m t s : ℕ) (linSolve : ℕ → ℕ → ℕ) :
    pestoSignMulsPaper n m t s linSolve =
      m ^ 2 + t * (n - t) * (n - t + 2) + n ^ 2 +
        (m - t) * (t * (t + 2) + s * (s + 2)) + linSolve (m - t) (n - t - s) := by
  simp only [pestoSignMulsPaper, directEvalMuls_one, directEvalMuls_two]
  ring

/-- Formalization note on Proposition 2 (Section 4.3): exact accounting of the vinegar–vinegar
and vinegar–oil cross terms in Equation `(4)` shows that sequential partial
evaluation exceeds the paper's formula by `(m - t) * (t * s + (n - t - s) * (t + s))`, and
simultaneous direct evaluation exceeds it by `(m - t) * (2 * t * s + (n - t - s) * (t + s))`. -/
theorem pestoSignMuls_crossTerm_gap {n m t s : ℕ} (hs : t + s ≤ n) (linSolve : ℕ → ℕ → ℕ) :
    pestoSignMulsSequential n m t s linSolve =
      pestoSignMulsPaper n m t s linSolve + (m - t) * (t * s + (n - t - s) * (t + s)) ∧
    pestoSignMulsSimultaneous n m t s linSolve =
      pestoSignMulsPaper n m t s linSolve + (m - t) * (2 * t * s + (n - t - s) * (t + s)) := by
  simp only [pestoSignMulsSequential, pestoSignMulsSimultaneous, pestoSignMulsPaper,
    directEvalMuls_one, directEvalMuls_two]
  set r := n - t - s
  have hnt : n - t = s + r := by omega
  constructor
  · rw [hnt]; ring
  · ring

/-- Concrete witness on the Toy Example parameters `(n = 5, m = 4, t = 2, s = 1)`: both exact OV
signing costs strictly exceed Proposition 2's formula (by `16` and `20` multiplications). -/
theorem pestoSignMuls_toyExample_strict_gap (linSolve : ℕ → ℕ → ℕ) :
    pestoSignMulsPaper 5 4 2 1 linSolve + 16 = pestoSignMulsSequential 5 4 2 1 linSolve ∧
    pestoSignMulsPaper 5 4 2 1 linSolve + 20 = pestoSignMulsSimultaneous 5 4 2 1 linSolve := by
  obtain ⟨h1, h2⟩ := pestoSignMuls_crossTerm_gap (n := 5) (m := 4) (t := 2) (s := 1)
    (by omega) linSolve
  omega

/-- Remark (Section 4.3, encryption/decryption cost): Decrypting a ciphertext over $\mathbb{F}_q$
evaluates all $q^s$ assignments to $y_1, \dots, y_s$ and solves $q^s$ linear systems of size
$(m - t) \times (n - t - s)$. -/
def pestoDecryptMuls (q n m t s : ℕ) (linSolve : ℕ → ℕ → ℕ) : ℕ :=
  m * directEvalMuls 1 m +
    (m - t) * (directEvalMuls 2 t + (n - t) * directEvalMuls 1 t) +
    q ^ s * ((m - t) * (directEvalMuls 2 s + (n - t - s) * directEvalMuls 1 s) +
      linSolve (m - t) (n - t - s)) +
    t * directEvalMuls 2 (n - t) + n * directEvalMuls 1 n

end ComputationalCost

end Papers.arxiv_2405_20968
