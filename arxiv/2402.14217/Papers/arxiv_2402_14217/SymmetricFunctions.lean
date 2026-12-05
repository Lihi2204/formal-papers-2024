module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Nazar Korniichuk,
   Kostiantyn Molokanov, Severyn Khomych, "The diagonal derivative of a skew Schur polynomial",
   arXiv:2402.14217, https://arxiv.org/abs/2402.14217v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Papers.arxiv_2402_14217.Determinants

import Mathlib.Algebra.Polynomial.Basic

/-!
# Infinite-Variable Lift $\nabla_q$ on the Ring of Symmetric Functions

Formalization of Section 7 (Final Remark 2 and Theorem 7.1) of Grinberg,
Korniichuk, Molokanov, and Khomych (`arXiv:2402.14217v1`) on the canonical symmetric function ring
`TauCeti.SymmetricFunction k`:

1. **Integer-indexed complete homogeneous and skew Schur functions**: `stableHsymmInt k n`
   ($h_n \in \Lambda_k$ for all $n \in \mathbb{Z}$, vanishing for $n < 0$ and equal to $1$ at
   $n = 0$), `ofStableSkewSchur k inner outer` (the skew Schur function
   $s_{\mathrm{outer}/\mathrm{inner}} \in \Lambda_k$), and the stable skew Jacobi–Trudi identity
   `ofStableSkewSchur_eq_det_stableHsymmInt`.
2. **Parameterized derivation $\nabla_q$ on $\Lambda_k$**: using polynomial freedom of $\Lambda_k$
   in the complete homogeneous generators (`TauCeti.SymmetricFunction.hsymmAlgEquiv`), we
   construct the unique $k$-derivation `stableDiagDeriv k q` satisfying
   $\nabla_q(h_n) = (n + q - 1) h_{n - 1}$ for all $n > 0$ (and hence all $n \in \mathbb{Z}$), and
   prove that for $q = N \in \mathbb{N}$ it lifts the finite-variable diagonal derivation
   $\nabla$: $\nabla \circ \pi_N = \pi_N \circ \nabla_N$.
3. **Infinite-variable skew Schur derivative formula (`thm.3`)**: for any commutative ring `k`,
   scalars $a, b, q \in k$ with $a + b = q - 1$, and partitions (Young diagrams) $\lambda, \mu$,
   $$\nabla_q(s_{\lambda/\mu})
     = \sum_{c \in \mathrm{corners}(\lambda)} (\mathrm{content}(c) + a)\,
         s_{(\lambda \setminus c)/\mu}
     + \sum_{c \in \mathrm{addables}(\mu)} (b + 1 - \mathrm{content}(c))\,
         s_{\lambda/(\mu \cup \{c\})},$$
   together with its row-index formulation matching $\lambda - e_i$ / $\mu + e_i$, the
   infinite-variable box-shift symmetry, and the universal $\mathbf{k} = \mathbb{Z}[q]$
   specialization.

## Main declarations

- `Papers.arxiv_2402_14217.stableHsymmInt`, `Papers.arxiv_2402_14217.ofStableSkewSchur`,
  `Papers.arxiv_2402_14217.ofStableSkewSchur_eq_det_stableHsymmInt`: integer-indexed complete
  homogeneous functions, graded skew Schur functions, and the stable skew Jacobi–Trudi identity.
- `Papers.arxiv_2402_14217.stableDiagDeriv`,
  `Papers.arxiv_2402_14217.stableDiagDeriv_stableHsymm_succ`,
  `Papers.arxiv_2402_14217.stableDiagDeriv_stableHsymmInt`,
  `Papers.arxiv_2402_14217.eq_stableDiagDeriv_of_apply_stableHsymm`,
  `Papers.arxiv_2402_14217.diagDeriv_specialization_eq_specialization_stableDiagDeriv`:
  construction, characterization, uniqueness, and finite-variable lifting of $\nabla_q$.
- `Papers.arxiv_2402_14217.stableDiagDeriv_ofStableSkewSchur`,
  `Papers.arxiv_2402_14217.stableDiagDeriv_ofStableSkewSchur_rowIndex`,
  `Papers.arxiv_2402_14217.sum_ofStableSkewSchur_corners_eq_addables`,
  `Papers.arxiv_2402_14217.stableDiagDeriv_ofStableSkewSchur_poly`: Theorem 7.1 (`thm.3`) in
  Young-diagram and row-index forms, its infinite-variable corollary, and its $\mathbb{Z}[q]$
  instantiation.

## Source correspondence

Source file: `main.tex` (`arXiv:2402.14217v1`, Section 7, Final
Remark 2, lines 959–1016)

- Construction, uniqueness, and lifting of $\nabla_q : \Lambda \to \Lambda$ (lines 969–990):
  `stableHsymmInt`, `stableDiagDeriv`, `stableDiagDeriv_stableHsymm_succ`,
  `stableDiagDeriv_stableHsymmInt`, `eq_stableDiagDeriv_of_apply_stableHsymm`,
  `diagDeriv_specialization_eq_specialization_stableDiagDeriv`.
- `\label{thm.3}` (lines 992–1015): `ofStableSkewSchur`, `ofStableSkewSchur_eq_det_stableHsymmInt`,
  `stableDiagDeriv_ofStableSkewSchur`, `stableDiagDeriv_ofStableSkewSchur_rowIndex`,
  `sum_ofStableSkewSchur_corners_eq_addables`, `stableDiagDeriv_ofStableSkewSchur_poly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_14217

open Finset MvPolynomial TauCeti

/-! ### Integer-Indexed Complete Homogeneous and Skew Schur Symmetric Functions -/

section StableObjects

/-- The `n`-th complete homogeneous symmetric function `h_n` in `TauCeti.SymmetricFunction k`
extended to all `n : ℤ` by setting `h_n = 0` for `n < 0`. -/
noncomputable def stableHsymmInt (k : Type*) [CommSemiring k] (n : ℤ) : SymmetricFunction k :=
  if 0 ≤ n then DirectSum.of (fun m ↦ stableSymmetricSubmodule k m) n.toNat (stableHsymm k n.toNat)
  else 0

/-- Definitional unfolding of `stableHsymmInt`. -/
theorem stableHsymmInt_def (k : Type*) [CommSemiring k] (n : ℤ) :
    stableHsymmInt k n =
      if 0 ≤ n then
        DirectSum.of (fun m ↦ stableSymmetricSubmodule k m) n.toNat (stableHsymm k n.toNat)
      else 0 :=
  (rfl)

/-- For negative integers `n < 0`, `stableHsymmInt k n = 0`. -/
@[simp]
theorem stableHsymmInt_of_neg (k : Type*) [CommSemiring k] {n : ℤ} (hn : n < 0) :
    stableHsymmInt k n = 0 := by
  simp [stableHsymmInt_def, not_le.mpr hn]

/-- For natural numbers `n : ℕ`, `stableHsymmInt k n` is the graded embedding of
`TauCeti.stableHsymm k n`. -/
@[simp]
theorem stableHsymmInt_natCast (k : Type*) [CommSemiring k] (n : ℕ) :
    stableHsymmInt k (n : ℤ) =
      DirectSum.of (fun m ↦ stableSymmetricSubmodule k m) n (stableHsymm k n) := by
  simp [stableHsymmInt_def]

/-- At `n = 0`, `stableHsymmInt k 0 = 1`. -/
@[simp]
theorem stableHsymmInt_zero (k : Type*) [CommSemiring k] :
    stableHsymmInt k 0 = 1 := by
  rw [← Nat.cast_zero, stableHsymmInt_natCast, stableHsymm_zero,
    SymmetricFunction.of_stableSymmetricOne]

/-- Specializing `stableHsymmInt k n` to `d` variables yields `TauCeti.hsymmInt (Fin d) k n`. -/
@[simp]
theorem specialization_stableHsymmInt (k : Type*) [CommSemiring k] (d : ℕ) (n : ℤ) :
    SymmetricFunction.specialization k d (stableHsymmInt k n) = hsymmInt (Fin d) k n := by
  by_cases hn : 0 ≤ n
  · rw [stableHsymmInt_def, ite_eq_left hn, SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stableHsymm, hsymmInt_of_nonneg hn]
  · rw [stableHsymmInt_of_neg k (not_le.mp hn), map_zero, hsymmInt_of_neg (not_le.mp hn)]

/-- The skew Schur function $s_{\mathrm{outer}/\mathrm{inner}}$ as an element of
`TauCeti.SymmetricFunction k`. -/
noncomputable def ofStableSkewSchur (k : Type*) [CommSemiring k] (inner outer : YoungDiagram) :
    SymmetricFunction k :=
  DirectSum.of (fun m ↦ stableSymmetricSubmodule k m) (outer.card - inner.card)
    (stableSkewSchur k inner outer)

/-- Definitional unfolding of `ofStableSkewSchur`. -/
theorem ofStableSkewSchur_def (k : Type*) [CommSemiring k] (inner outer : YoungDiagram) :
    ofStableSkewSchur k inner outer =
      DirectSum.of (fun m ↦ stableSymmetricSubmodule k m) (outer.card - inner.card)
        (stableSkewSchur k inner outer) :=
  (rfl)

/-- Specializing `ofStableSkewSchur k inner outer` to `d` variables yields
`TauCeti.skewSchurPoly d k inner outer`. -/
@[simp]
theorem specialization_ofStableSkewSchur (k : Type*) [CommSemiring k] (d : ℕ)
    (inner outer : YoungDiagram) :
    SymmetricFunction.specialization k d (ofStableSkewSchur k inner outer) =
      skewSchurPoly d k inner outer :=
  SymmetricFunction.specialization_of_stableSkewSchur d inner outer

/-- When `inner ≤ outer` fails, `ofStableSkewSchur k inner outer = 0`. -/
theorem ofStableSkewSchur_eq_zero_of_not_le (k : Type*) [CommSemiring k]
    {inner outer : YoungDiagram} (h : ¬ inner ≤ outer) :
    ofStableSkewSchur k inner outer = 0 :=
  SymmetricFunction.of_stableSkewSchur_eq_zero_of_not_le h

/-- **Stable skew Jacobi–Trudi identity in `TauCeti.SymmetricFunction k`**: for any Young
diagrams `inner, outer` and any `r : ℕ` with `inner.colLen 0 ≤ r` and `outer.colLen 0 ≤ r`,
$$s_{\mathrm{outer}/\mathrm{inner}}
  = \det\bigl(h_{\mathrm{outer}_i - i - (\mathrm{inner}_j - j)}\bigr)_{0 \le i, j < r}.$$ -/
theorem ofStableSkewSchur_eq_det_stableHsymmInt (k : Type*) [CommRing k]
    (inner outer : YoungDiagram) {r : ℕ} (hinner : inner.colLen 0 ≤ r)
    (houter : outer.colLen 0 ≤ r) :
    ofStableSkewSchur k inner outer =
      (Matrix.of fun i j : Fin r ↦
        stableHsymmInt k
          ((outer.rowLen i : ℤ) - (i : ℕ) - ((inner.rowLen j : ℤ) - (j : ℕ)))).det := by
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [specialization_ofStableSkewSchur, AlgHom.map_det,
    skewSchurPoly_eq_det_hsymmInt d k inner outer hinner houter]
  congr 1
  ext i j : 1
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    specialization_stableHsymmInt]

end StableObjects

/-! ### The Parameterized Derivation $\nabla_q$ on `TauCeti.SymmetricFunction k` -/

section StableDiagDeriv

/-- Auxiliary derivation on the free polynomial ring `MvPolynomial ℕ k` modeling
`X r ↦ (r + 1 + q - 1) • X (r - 1)` (with `X 0 ↦ q • 1`). -/
private noncomputable def freeDiagDeriv (k : Type*) [CommRing k] (q : k) :
    Derivation k (MvPolynomial ℕ k) (MvPolynomial ℕ k) :=
  MvPolynomial.mkDerivation k fun r : ℕ ↦
    (((r + 1 : ℕ) : k) + q - 1) • (if r = 0 then (1 : MvPolynomial ℕ k) else MvPolynomial.X (r - 1))

private theorem freeDiagDeriv_X (k : Type*) [CommRing k] (q : k) (r : ℕ) :
    freeDiagDeriv k q (MvPolynomial.X r) =
      (((r + 1 : ℕ) : k) + q - 1) •
        (if r = 0 then (1 : MvPolynomial ℕ k) else MvPolynomial.X (r - 1)) := by
  rw [freeDiagDeriv, MvPolynomial.mkDerivation_X]

/-- Transporting a `k`-derivation along an `AlgEquiv` `e : A ≃ₐ[k] B`. -/
private noncomputable def transportDerivation {k A B : Type*} [CommSemiring k] [CommSemiring A]
    [CommSemiring B] [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (D : Derivation k A A) :
    Derivation k B B where
  toLinearMap := e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by
    change e (D (e.symm 1)) = 0
    rw [map_one, D.map_one_eq_zero, map_zero]
  leibniz' x y := by
    change e (D (e.symm (x * y))) = x • e (D (e.symm y)) + y • e (D (e.symm x))
    rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul]

private theorem transportDerivation_apply {k A B : Type*} [CommSemiring k] [CommSemiring A]
    [CommSemiring B] [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (D : Derivation k A A) (x : B) :
    transportDerivation e D x = e (D (e.symm x)) :=
  rfl

/-- The **parameterized diagonal derivation** $\nabla_q : \Lambda_k \to \Lambda_k$ on the ring of
symmetric functions, uniquely determined by $\nabla_q(h_n) = (n + q - 1) h_{n - 1}$ for all
$n > 0$. -/
noncomputable def stableDiagDeriv (k : Type*) [CommRing k] (q : k) :
    Derivation k (SymmetricFunction k) (SymmetricFunction k) :=
  transportDerivation (SymmetricFunction.hsymmAlgEquiv k) (freeDiagDeriv k q)

/-- Action of `stableDiagDeriv k q` on `h_{n + 1}` for every `n : ℕ`:
$\nabla_q(h_{n + 1}) = ((n + 1) + q - 1) h_n$. -/
@[simp]
theorem stableDiagDeriv_stableHsymm_succ (k : Type*) [CommRing k] (q : k) (n : ℕ) :
    stableDiagDeriv k q
        (DirectSum.of (fun m ↦ stableSymmetricSubmodule k m) (n + 1) (stableHsymm k (n + 1))) =
      (((n + 1 : ℕ) : k) + q - 1) •
        DirectSum.of (fun m ↦ stableSymmetricSubmodule k m) n (stableHsymm k n) := by
  rw [stableDiagDeriv, transportDerivation_apply,
    SymmetricFunction.hsymmAlgEquiv_symm_of_stableHsymm, freeDiagDeriv_X, map_smul]
  congr 1
  cases n with
  | zero =>
    simp [stableHsymm_zero, SymmetricFunction.of_stableSymmetricOne]
  | succ m =>
    simp [SymmetricFunction.hsymmAlgEquiv_apply, SymmetricFunction.hsymmAlgHom_X]

/-- Action of `stableDiagDeriv k q` on `stableHsymmInt k n` for every integer `n : ℤ`:
$\nabla_q(h_n) = (n + q - 1) h_{n - 1}$. -/
theorem stableDiagDeriv_stableHsymmInt (k : Type*) [CommRing k] (q : k) (n : ℤ) :
    stableDiagDeriv k q (stableHsymmInt k n) = ((n : k) + q - 1) • stableHsymmInt k (n - 1) := by
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · rw [stableHsymmInt_of_neg k hneg, map_zero, stableHsymmInt_of_neg k (by omega), smul_zero]
  · rw [stableHsymmInt_zero, (stableDiagDeriv k q).map_one_eq_zero,
      stableHsymmInt_of_neg k (by omega), smul_zero]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
    rw [stableHsymmInt_natCast, stableDiagDeriv_stableHsymm_succ,
      show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega, stableHsymmInt_natCast]
    simp

/-- **Uniqueness of $\nabla_q$**: any $k$-derivation `D` on `TauCeti.SymmetricFunction k`
satisfying `D (h_n) = (n + q - 1) • h_{n - 1}` for all `n > 0` equals `stableDiagDeriv k q`. -/
theorem eq_stableDiagDeriv_of_apply_stableHsymm {k : Type*} [CommRing k] {q : k}
    (D : Derivation k (SymmetricFunction k) (SymmetricFunction k))
    (hD : ∀ n : ℕ, 0 < n →
      D (DirectSum.of (fun m ↦ stableSymmetricSubmodule k m) n (stableHsymm k n)) =
        ((n : k) + q - 1) •
          DirectSum.of (fun m ↦ stableSymmetricSubmodule k m) (n - 1) (stableHsymm k (n - 1))) :
    D = stableDiagDeriv k q := by
  let e := SymmetricFunction.hsymmAlgEquiv k
  have hpull : transportDerivation e.symm D = freeDiagDeriv k q := by
    refine MvPolynomial.derivation_ext fun r ↦ ?_
    rw [transportDerivation_apply, AlgEquiv.symm_symm]
    rw [show e (MvPolynomial.X r) =
        DirectSum.of (fun m ↦ stableSymmetricSubmodule k m) (r + 1) (stableHsymm k (r + 1)) from by
      simp [e, SymmetricFunction.hsymmAlgEquiv_apply, SymmetricFunction.hsymmAlgHom_X]]
    rw [hD (r + 1) (Nat.succ_pos r), Nat.add_sub_cancel, map_smul, freeDiagDeriv_X]
    congr 1
    cases r with
    | zero =>
      simp [e, stableHsymm_zero, SymmetricFunction.of_stableSymmetricOne]
    | succ m =>
      simp [e, SymmetricFunction.hsymmAlgEquiv_symm_of_stableHsymm]
  refine Derivation.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := e.surjective x
  have hp := DFunLike.congr_fun hpull p
  have h := congrArg e hp
  simpa only [e, transportDerivation_apply, stableDiagDeriv, AlgEquiv.symm_symm,
    AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply] using h

/-- **Lifting property ($\nabla \circ \pi_N = \pi_N \circ \nabla_N$)**: for every `N : ℕ`,
specializing `stableDiagDeriv k (N : k)` to `N` variables intertwines with `TauCeti.diagDeriv`. -/
theorem diagDeriv_specialization_eq_specialization_stableDiagDeriv (k : Type*) [CommRing k]
    (N : ℕ) (f : SymmetricFunction k) :
    diagDeriv (Fin N) k (SymmetricFunction.specialization k N f) =
      SymmetricFunction.specialization k N (stableDiagDeriv k (N : k) f) := by
  let e := SymmetricFunction.hsymmAlgEquiv k
  obtain ⟨p, rfl⟩ := e.surjective f
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : e (MvPolynomial.C c) = algebraMap k (SymmetricFunction k) c := e.commutes c
    rw [hc, AlgHom.commutes, (stableDiagDeriv k (N : k)).map_algebraMap, map_zero,
      (diagDeriv (Fin N) k).map_algebraMap]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, map_add, map_add, map_add, map_add, hp₁, hp₂]
  | mul_X p r hp =>
    rw [map_mul, map_mul, (diagDeriv (Fin N) k).leibniz, (stableDiagDeriv k (N : k)).leibniz,
      map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    have hXr : e (MvPolynomial.X r) =
        DirectSum.of (fun m ↦ stableSymmetricSubmodule k m) (r + 1) (stableHsymm k (r + 1)) := by
      simp [e, SymmetricFunction.hsymmAlgEquiv_apply, SymmetricFunction.hsymmAlgHom_X]
    have hspecX :
        diagDeriv (Fin N) k (SymmetricFunction.specialization k N (e (MvPolynomial.X r))) =
          SymmetricFunction.specialization k N
            (stableDiagDeriv k (N : k) (e (MvPolynomial.X r))) := by
      rw [hXr, stableDiagDeriv_stableHsymm_succ, map_smul, SymmetricFunction.specialization_of,
        SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableHsymm,
        coe_stableSymmetricProj_stableHsymm, ← hsymmInt_natCast, diagDeriv_hsymmInt,
        show (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) by omega, hsymmInt_natCast]
      simp
    rw [hspecX]

end StableDiagDeriv

/-! ### Theorem 7.1 (`thm.3`) on `TauCeti.SymmetricFunction k` -/

section InfiniteTheorem

/-- **Diagonal derivative of a skew Schur function in infinitely many variables**: for any
commutative ring `k`, scalars `q, a, b : k` with `a + b = q - 1`, and partitions (Young diagrams)
`lam, mu`,
$$\nabla_q(s_{\lambda/\mu})
  = \sum_{c \in \mathrm{corners}(\lambda)} (\mathrm{content}(c) + a)\,
      s_{(\lambda \setminus c)/\mu}
  + \sum_{c \in \mathrm{addables}(\mu)} (b + 1 - \mathrm{content}(c))\,
      s_{\lambda/(\mu \cup \{c\})}.$$ -/
theorem stableDiagDeriv_ofStableSkewSchur (k : Type*) [CommRing k] {q a b : k}
    (hab : a + b = q - 1) (lam mu : YoungDiagram) :
    stableDiagDeriv k q (ofStableSkewSchur k mu lam) =
      (∑ c ∈ lam.corners,
        ((YoungDiagram.cellContent c : k) + a) •
          ofStableSkewSchur k mu (lam.erase c)) +
      (∑ c ∈ mu.addables,
        (b + 1 - (YoungDiagram.cellContent c : k)) •
          ofStableSkewSchur k (mu.addCell c) lam) := by
  let r : ℕ := max (lam.colLen 0) (mu.colLen 0) + 1
  have hlam_col : lam.colLen 0 ≤ r := Nat.le_succ_of_le (le_max_left _ _)
  have hmu_col : mu.colLen 0 ≤ r := Nat.le_succ_of_le (le_max_right _ _)
  let lamT : Fin r → ℤ := fun i ↦ (lam.rowLen i : ℤ)
  let muT : Fin r → ℤ := fun i ↦ (mu.rowLen i : ℤ)
  have hlamT : IsBoundedPartTuple lamT :=
    isBoundedPartTuple_iff.mpr
      ⟨fun _ _ hij ↦ Nat.cast_le.mpr (lam.rowLen_anti _ _ hij), fun _ ↦ Nat.cast_nonneg _⟩
  have hmuT : IsBoundedPartTuple muT :=
    isBoundedPartTuple_iff.mpr
      ⟨fun _ _ hij ↦ Nat.cast_le.mpr (mu.rowLen_anti _ _ hij), fun _ ↦ Nat.cast_nonneg _⟩
  have hlam_yd : hlamT.toYoungDiagram = lam := by
    rw [toYoungDiagram_def]
    simpa [lamT] using YoungDiagram.ofRowLensFin_rowLen lam hlam_col
  have hmu_yd : hmuT.toYoungDiagram = mu := by
    rw [toYoungDiagram_def]
    simpa [muT] using YoungDiagram.ofRowLensFin_rowLen mu hmu_col
  have hdet_eq : ∀ {a' b' : Fin r → ℤ} (ha' : IsBoundedPartTuple a') (hb' : IsBoundedPartTuple b'),
      (Matrix.of fun i j : Fin r ↦
          stableHsymmInt k (shiftedPartTuple a' i - shiftedPartTuple b' j)).det =
        ofStableSkewSchur k hb'.toYoungDiagram ha'.toYoungDiagram := by
    intro a' b' ha' hb'
    rw [ofStableSkewSchur_eq_det_stableHsymmInt k hb'.toYoungDiagram ha'.toYoungDiagram
      (colLen_zero_toYoungDiagram_le hb') (colLen_zero_toYoungDiagram_le ha')]
    congr 1
    ext i j : 1
    simp only [Matrix.of_apply, shiftedPartTuple_sub_shiftedPartTuple, rowLen_toYoungDiagram_int]
    congr 1
    ring
  have hstart : ofStableSkewSchur k mu lam =
      (Matrix.of fun i j : Fin r ↦
        stableHsymmInt k (shiftedPartTuple lamT i - shiftedPartTuple muT j)).det := by
    rw [hdet_eq hlamT hmuT, hlam_yd, hmu_yd]
  rw [hstart, derivation_det_seq (stableDiagDeriv k q) (H := stableHsymmInt k) (q := q)
    (fun _ hn ↦ stableHsymmInt_of_neg k hn) (stableDiagDeriv_stableHsymmInt k q) hab hlamT hmuT]
  congr 1
  · refine Finset.sum_bij (fun i _ ↦ ((i : ℕ), (lamT i).toNat - 1)) ?_ ?_ ?_ ?_
    · intro i hi
      have hbi : IsBoundedPartTuple (lamT - Pi.single i 1) := (Finset.mem_filter.mp hi).2
      rw [← hlam_yd]
      exact ((isBoundedPartTuple_sub_single_iff_corner hlamT i).mp hbi).2
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg Prod.fst heq)
    · intro c hc
      have hcor : lam.IsCorner c := YoungDiagram.mem_corners.mp hc
      have hc1 : c.1 < r := hcor.fst_lt_colLen_zero.trans_le hlam_col
      let i : Fin r := ⟨c.1, hc1⟩
      have hrow : lam.rowLen c.1 = c.2 + 1 := hcor.rowLen_eq_snd_add_one
      have hpos : 0 < lamT i := by simp [lamT, i, hrow]
      have hcell : ((i : ℕ), (lamT i).toNat - 1) = c := by
        ext
        · rfl
        · simp [lamT, i, hrow]
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hcell⟩
      rw [isBoundedPartTuple_sub_single_iff_corner hlamT i, hlam_yd, hcell]
      exact ⟨hpos, hc⟩
    · intro i hi
      have hbi : IsBoundedPartTuple (lamT - Pi.single i 1) := (Finset.mem_filter.mp hi).2
      have hpos : 0 < lamT i := ((isBoundedPartTuple_sub_single_iff_corner hlamT i).mp hbi).1
      rw [hdet_eq hbi hmuT, toYoungDiagram_sub_single hlamT hbi, hlam_yd, hmu_yd]
      congr 1
      have hcont : YoungDiagram.cellContent ((i : ℕ), (lamT i).toNat - 1) =
          shiftedPartTuple lamT i := by
        rw [YoungDiagram.cellContent_def, shiftedPartTuple_apply]
        omega
      rw [hcont]
  · refine Finset.sum_bij (fun i _ ↦ ((i : ℕ), (muT i).toNat)) ?_ ?_ ?_ ?_
    · intro i hi
      have hbi : IsBoundedPartTuple (muT + Pi.single i 1) := (Finset.mem_filter.mp hi).2
      rw [← hmu_yd]
      exact (isBoundedPartTuple_add_single_iff_addable hmuT i).mp hbi
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg Prod.fst heq)
    · intro c hc
      have hadd : mu.IsAddable c := YoungDiagram.mem_addables.mp hc
      have hc1 : c.1 < r := by
        have hcol : c.1 ≤ mu.colLen 0 := by
          rw [hadd.fst_eq_colLen]
          exact mu.colLen_anti 0 c.2 (Nat.zero_le _)
        exact Nat.lt_succ_of_le (hcol.trans (le_max_right _ _))
      let i : Fin r := ⟨c.1, hc1⟩
      have hcell : ((i : ℕ), (muT i).toNat) = c := by
        ext
        · rfl
        · simp [muT, i, hadd.snd_eq_rowLen]
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hcell⟩
      rw [isBoundedPartTuple_add_single_iff_addable hmuT i, hmu_yd, hcell]
      exact hc
    · intro i hi
      have hbi : IsBoundedPartTuple (muT + Pi.single i 1) := (Finset.mem_filter.mp hi).2
      rw [hdet_eq hlamT hbi, toYoungDiagram_add_single hmuT hbi, hlam_yd, hmu_yd]
      congr 1
      have hcont : YoungDiagram.cellContent ((i : ℕ), (muT i).toNat) =
          shiftedPartTuple muT i + 1 := by
        rw [YoungDiagram.cellContent_def, shiftedPartTuple_apply]
        have hnn := hmuT.nonneg i
        omega
      rw [hcont]
      push_cast
      ring

/-- **Row-index form of the infinite-variable diagonal-derivative formula**: for any `N` strictly
greater than the lengths of `lam` and `mu`, `stableDiagDeriv k q (ofStableSkewSchur k mu lam)`
expands over the row indices `i : Fin N` with `lamT - e_i ∈ P_N` and `muT + e_i ∈ P_N`, weighted
by `ℓ_i + a` and `b - m_i`. -/
theorem stableDiagDeriv_ofStableSkewSchur_rowIndex (k : Type*) [CommRing k] {q a b : k}
    (hab : a + b = q - 1) (lam mu : YoungDiagram) {N : ℕ}
    (hlamN : lam.colLen 0 < N) (hmuN : mu.colLen 0 < N) :
    let lamT : Fin N → ℤ := fun i ↦ (lam.rowLen i : ℤ)
    let muT : Fin N → ℤ := fun i ↦ (mu.rowLen i : ℤ)
    stableDiagDeriv k q (ofStableSkewSchur k mu lam) =
      (∑ i : Fin N with IsBoundedPartTuple (lamT - Pi.single i 1),
        ((shiftedPartTuple lamT i : k) + a) •
          ofStableSkewSchur k mu (lam.erase ((i : ℕ), lam.rowLen i - 1))) +
      (∑ i : Fin N with IsBoundedPartTuple (muT + Pi.single i 1),
        (b - (shiftedPartTuple muT i : k)) •
          ofStableSkewSchur k (mu.addCell ((i : ℕ), mu.rowLen i)) lam) := by
  intro lamT muT
  have hlamT : IsBoundedPartTuple lamT :=
    isBoundedPartTuple_iff.mpr
      ⟨fun _ _ hij ↦ Nat.cast_le.mpr (lam.rowLen_anti _ _ hij), fun _ ↦ Nat.cast_nonneg _⟩
  have hmuT : IsBoundedPartTuple muT :=
    isBoundedPartTuple_iff.mpr
      ⟨fun _ _ hij ↦ Nat.cast_le.mpr (mu.rowLen_anti _ _ hij), fun _ ↦ Nat.cast_nonneg _⟩
  have hlam_yd : hlamT.toYoungDiagram = lam := by
    rw [toYoungDiagram_def]
    simpa [lamT] using YoungDiagram.ofRowLensFin_rowLen lam hlamN.le
  have hmu_yd : hmuT.toYoungDiagram = mu := by
    rw [toYoungDiagram_def]
    simpa [muT] using YoungDiagram.ofRowLensFin_rowLen mu hmuN.le
  rw [stableDiagDeriv_ofStableSkewSchur k hab lam mu]
  congr 1
  · symm
    refine Finset.sum_bij (fun i _ ↦ ((i : ℕ), lam.rowLen i - 1)) ?_ ?_ ?_ ?_
    · intro i hi
      have hbi := (Finset.mem_filter.mp hi).2
      have hc := ((isBoundedPartTuple_sub_single_iff_corner hlamT i).mp hbi).2
      simpa [hlam_yd, lamT] using hc
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg Prod.fst heq)
    · intro c hc
      have hcor : lam.IsCorner c := YoungDiagram.mem_corners.mp hc
      have hc1 : c.1 < N := hcor.fst_lt_colLen_zero.trans hlamN
      let i : Fin N := ⟨c.1, hc1⟩
      have hrow : lam.rowLen c.1 = c.2 + 1 := hcor.rowLen_eq_snd_add_one
      have hcell : ((i : ℕ), lam.rowLen i - 1) = c := by ext <;> simp [i, hrow]
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hcell⟩
      rw [isBoundedPartTuple_sub_single_iff_corner hlamT i, hlam_yd]
      refine ⟨by simp [lamT, i, hrow], ?_⟩
      simpa [lamT, hcell] using hc
    · intro i hi
      have hbi := (Finset.mem_filter.mp hi).2
      have hpos : 0 < lamT i := ((isBoundedPartTuple_sub_single_iff_corner hlamT i).mp hbi).1
      congr 1
      have hcont : YoungDiagram.cellContent ((i : ℕ), lam.rowLen i - 1) =
          shiftedPartTuple lamT i := by
        rw [YoungDiagram.cellContent_def, shiftedPartTuple_apply]
        simp only [lamT] at hpos ⊢
        omega
      rw [hcont]
  · symm
    refine Finset.sum_bij (fun i _ ↦ ((i : ℕ), mu.rowLen i)) ?_ ?_ ?_ ?_
    · intro i hi
      have hbi := (Finset.mem_filter.mp hi).2
      have ha := (isBoundedPartTuple_add_single_iff_addable hmuT i).mp hbi
      simpa [hmu_yd, muT] using ha
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg Prod.fst heq)
    · intro c hc
      have hadd : mu.IsAddable c := YoungDiagram.mem_addables.mp hc
      have hc1 : c.1 < N := by
        have hcol : c.1 ≤ mu.colLen 0 := by
          rw [hadd.fst_eq_colLen]
          exact mu.colLen_anti 0 c.2 (Nat.zero_le _)
        exact hcol.trans_lt hmuN
      let i : Fin N := ⟨c.1, hc1⟩
      have hcell : ((i : ℕ), mu.rowLen i) = c := by ext <;> simp [i, hadd.snd_eq_rowLen]
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hcell⟩
      rw [isBoundedPartTuple_add_single_iff_addable hmuT i, hmu_yd]
      simpa [muT, hcell] using hc
    · intro i _
      congr 1
      have hcont : YoungDiagram.cellContent ((i : ℕ), mu.rowLen i) =
          shiftedPartTuple muT i + 1 := by
        rw [YoungDiagram.cellContent_def, shiftedPartTuple_apply]
        simp only [muT]
        omega
      rw [hcont]
      push_cast
      ring

/-- **Infinite-variable skew Schur box-shift symmetry**: in `TauCeti.SymmetricFunction k`,
$$\sum_{c \in \mathrm{corners}(\lambda)} s_{(\lambda \setminus c)/\mu}
  = \sum_{c \in \mathrm{addables}(\mu)} s_{\lambda/(\mu \cup \{c\})}.$$ -/
theorem sum_ofStableSkewSchur_corners_eq_addables (k : Type*) [CommRing k]
    (lam mu : YoungDiagram) :
    (∑ c ∈ lam.corners, ofStableSkewSchur k mu (lam.erase c)) =
      ∑ c ∈ mu.addables, ofStableSkewSchur k (mu.addCell c) lam := by
  have h1 := stableDiagDeriv_ofStableSkewSchur k (q := (1 : k)) (a := 0) (b := 0) (by ring) lam mu
  have h2 := stableDiagDeriv_ofStableSkewSchur k (q := (1 : k)) (a := 1) (b := -1) (by ring) lam mu
  have hdiff :
      ((∑ c ∈ lam.corners, ((YoungDiagram.cellContent c : k) + 0) •
          ofStableSkewSchur k mu (lam.erase c)) +
        (∑ c ∈ mu.addables, ((0 : k) + 1 - (YoungDiagram.cellContent c : k)) •
          ofStableSkewSchur k (mu.addCell c) lam)) -
      ((∑ c ∈ lam.corners, ((YoungDiagram.cellContent c : k) + 1) •
          ofStableSkewSchur k mu (lam.erase c)) +
        (∑ c ∈ mu.addables, ((-1 : k) + 1 - (YoungDiagram.cellContent c : k)) •
          ofStableSkewSchur k (mu.addCell c) lam)) = 0 := by
    rw [← h1, ← h2, sub_self]
  have hleft :
      (∑ c ∈ lam.corners, ((YoungDiagram.cellContent c : k) + 0) •
          ofStableSkewSchur k mu (lam.erase c)) -
        (∑ c ∈ lam.corners, ((YoungDiagram.cellContent c : k) + 1) •
          ofStableSkewSchur k mu (lam.erase c)) =
      -(∑ c ∈ lam.corners, ofStableSkewSchur k mu (lam.erase c)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← sub_smul, show ((YoungDiagram.cellContent c : k) + 0) -
        ((YoungDiagram.cellContent c : k) + 1) = -1 by ring, neg_one_smul]
  have hright :
      (∑ c ∈ mu.addables, ((0 : k) + 1 - (YoungDiagram.cellContent c : k)) •
          ofStableSkewSchur k (mu.addCell c) lam) -
        (∑ c ∈ mu.addables, ((-1 : k) + 1 - (YoungDiagram.cellContent c : k)) •
          ofStableSkewSchur k (mu.addCell c) lam) =
      ∑ c ∈ mu.addables, ofStableSkewSchur k (mu.addCell c) lam := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← sub_smul, show ((0 : k) + 1 - (YoungDiagram.cellContent c : k)) -
        ((-1 : k) + 1 - (YoungDiagram.cellContent c : k)) = 1 by ring, one_smul]
  have hcombine :
      -(∑ c ∈ lam.corners, ofStableSkewSchur k mu (lam.erase c)) +
        (∑ c ∈ mu.addables, ofStableSkewSchur k (mu.addCell c) lam) = 0 := by
    rw [← hleft, ← hright]
    convert hdiff using 1
    abel
  exact (sub_eq_zero.mp (by rw [sub_eq_add_neg, add_comm]; exact hcombine)).symm

/-- **Universal $\mathbb{Z}[q]$ instantiation of `stableDiagDeriv_ofStableSkewSchur`**: taking
$\mathbf{k} = \mathbb{Z}[q]$ with `q = Polynomial.X`, `a = Polynomial.X`, and `b = -1`. -/
theorem stableDiagDeriv_ofStableSkewSchur_poly (lam mu : YoungDiagram) :
    stableDiagDeriv (Polynomial ℤ) Polynomial.X (ofStableSkewSchur (Polynomial ℤ) mu lam) =
      (∑ c ∈ lam.corners,
        ((YoungDiagram.cellContent c : Polynomial ℤ) + Polynomial.X) •
          ofStableSkewSchur (Polynomial ℤ) mu (lam.erase c)) +
      (∑ c ∈ mu.addables,
        (-(YoungDiagram.cellContent c : Polynomial ℤ)) •
          ofStableSkewSchur (Polynomial ℤ) (mu.addCell c) lam) := by
  have h := stableDiagDeriv_ofStableSkewSchur (Polynomial ℤ)
    (q := Polynomial.X) (a := Polynomial.X) (b := -1) (by ring) lam mu
  simpa only [neg_add_cancel, zero_sub] using h

end InfiniteTheorem

end Papers.arxiv_2402_14217
