/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2405_07254.BorderedMinors

/-!
# $U$-Invariant Arrow Polynomials and Triangular Transformation Lemmas

This module formalizes the four families of $U$-invariant polynomials attached to incident quiver
arrows and their triangular transformation properties following A. N. Panov, *Equidimensional quiver
representations and their $U$-invariants* (`arXiv:2405.07254`, Section 3):

1. **Invariant Arrow Polynomials (`polyP`, `polyRMinus`, `polyRPlus`)**:
   - Case 1 / Case 3: $P_{ik}(X, Y) = \sum_{i' \le j \le k} M_{ij}(X) N_{jk}(Y)$ for $i' < k$,
     two-sided $\mathrm{UT}(n)^3$-invariance `polyP_conj_upperUnitriangularGroup`, and
     specializations $P_{ik}(X, S^-) = M_{ik}(X) D_k(S^-)$ on $\mathcal{S}^-(n)$ and
     $P_{ik}(S^+, X) = D_i(S^+) N_{i', k}(X)$ on $\mathcal{S}^+(n)$.
   - Case 2: $R^-_{ik}(X, Y) = \det \binom{X_{ik}}{Y_{ik}}$ for $i' < k$, two-sided
     $\mathrm{UT}(n)^3$-invariance `polyRMinus_conj_upperUnitriangularGroup`, and specialization
     $R^-_{ik}(X, S^+) = (-1)^{(n - i)(k - i')} M_I^J(X) D_{n - (k - i')}(S^+)$
     on $\mathcal{S}^+(n)$.
   - Case 4: $R^+_{ik}(Z, X) = \det(Z_{ik} \mid X_{ik})$ for $k < i'$, two-sided
     $\mathrm{UT}(n)^3$-invariance `polyRPlus_conj_upperUnitriangularGroup`, and specialization
     $R^+_{ik}(S^-, X) = (-1)^{(k + 1)(i' - k)} D_{i + k + 1}(S^-) N_I^J(X)$ on $\mathcal{S}^-(n)$.
2. **Triangular Entry Decompositions (Lemmas 3.1–3.4 and $D_k$)**:
   pointwise triangular entry decomposition `IsTriangularEntry` and verification for
   $D_k$ (`isTriangularEntry_lowerLeftMinor`), $M_{ij}$ (`isTriangularEntry_minorM`),
   $N_{jk}$ (`isTriangularEntry_minorN`), $M_I^J$ (`isTriangularEntry_minorBlockM`), and
   $N_I^J$ (`isTriangularEntry_minorBlockN`).

## Main declarations

- `polyP`, `polyP_map`, `polyP_conj_upperUnitriangularGroup`, `polyP_of_isLowerAntiTriangular`,
  `polyP_of_isUpperAntiTriangular`.
- `submatrixRMinus`, `polyRMinus`, `polyRMinus_map`, `polyRMinus_conj_upperUnitriangularGroup`,
  `submatrixBlockM`, `minorBlockM`, `polyRMinus_of_isUpperAntiTriangular`.
- `submatrixRPlus`, `polyRPlus`, `polyRPlus_map`, `polyRPlus_conj_upperUnitriangularGroup`,
  `submatrixBlockN`, `minorBlockN`, `polyRPlus_of_isLowerAntiTriangular`.
- `IsTriangularEntry`, `IsTriangularEntry.map`, `IsTriangularEntry.smul_of_ne_zero`,
  `isTriangularEntry_lowerLeftMinor`, `isTriangularEntry_minorM`, `isTriangularEntry_minorN`,
  `isTriangularEntry_minorBlockM`, `isTriangularEntry_minorBlockN`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.07254`):
- Section 3, Case 1, lines 234–240 (equation `(\ref{PXY})` and $\mathrm{UT}(n)$-invariance of
  $P_{ik}(X, Y)$): `polyP`, `polyP_conj_upperUnitriangularGroup`.
- Section 3, Lemma 3.1 (`\label{lem-one}`, lines 241–256, triangularity of $P_{ik}(X, Y)$ and
  specialization $P_{ik}(X, S^-) = M_{ik}(X) D_k(S^-)$):
  `polyP_of_isLowerAntiTriangular`, `isTriangularEntry_minorM`.
- Section 3, Case 2 & Lemma 3.2 (`\label{lem-two}`, lines 320–369, $\mathrm{UT}(n)$-invariance of
  $R^-_{ik}(X, Y)$, triangularity, and specialization
  $R^-_{ik}(X, S^+) = \pm M_I^J(X) D_{k' + i'}(S^+)$):
  `polyRMinus`, `polyRMinus_conj_upperUnitriangularGroup`, `minorBlockM`,
  `polyRMinus_of_isUpperAntiTriangular`, `isTriangularEntry_minorBlockM`.
- Section 3, Case 3 & Lemma 3.3 (`\label{lem-three}`, lines 452–469, triangularity of
  $P_{ik}(Z, X)$ in $x_{i', k'}$ and specialization $P_{ik}(S^+, X) = D_i(S^+) N_{i', k}(X)$):
  `polyP_of_isUpperAntiTriangular`, `isTriangularEntry_minorN`.
- Section 3, Case 4 & Lemma 3.4 (`\label{lem-four}`, lines 526–572, $\mathrm{UT}(n)$-invariance of
  $R^+_{ik}(Z, X)$, triangularity, and specialization
  $R^+_{ik}(S^-, X) = \pm D_{i + k}(S^-) N_I^J(X)$):
  `polyRPlus`, `polyRPlus_conj_upperUnitriangularGroup`, `minorBlockN`,
  `polyRPlus_of_isLowerAntiTriangular`, `isTriangularEntry_minorBlockN`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_07254.Matrix

/-! ### 1. Invariant Arrow Polynomials $P_{ik}, R^-_{ik}, R^+_{ik}$ and $U$-Invariance -/

section ArrowPolynomials

/-- The Case 1 / Case 3 invariant polynomial
$P_{ik}(X, Y) = \sum_{i' \le j \le k} M_{ij}(X) N_{jk}(Y)$ for `i.rev < k`. -/
def polyP {n : ℕ} {R : Type*} [CommRing R] (i k : Fin n) (_hik : i.rev < k)
    (X Y : Matrix (Fin n) (Fin n) R) : R :=
  ∑ j : Fin n, if h : i.rev ≤ j ∧ j ≤ k then minorM i j h.1 X * minorN j k h.2 Y else 0

/-- Definitional expansion of `polyP`. -/
theorem polyP_def {n : ℕ} {R : Type*} [CommRing R] (i k : Fin n) (hik : i.rev < k)
    (X Y : Matrix (Fin n) (Fin n) R) :
    polyP i k hik X Y =
      ∑ j : Fin n, if h : i.rev ≤ j ∧ j ≤ k then minorM i j h.1 X * minorN j k h.2 Y else 0 :=
  rfl

/-- Ring homomorphisms commute with `polyP`. -/
theorem polyP_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (i k : Fin n) (hik : i.rev < k) (X Y : Matrix (Fin n) (Fin n) R) :
    f (polyP i k hik X Y) = polyP i k hik (X.map f) (Y.map f) := by
  rw [polyP_def, polyP_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rw [map_mul, minorM_map, minorN_map]
  · rw [map_zero]

/-- Two-sided $\mathrm{UT}(n)^3$-invariance of `polyP`:
$P_{ik}(g_1 X g_2^{-1}, g_2 Y g_3^{-1}) = P_{ik}(X, Y)$. -/
theorem polyP_conj_upperUnitriangularGroup {n : ℕ} {R : Type*} [CommRing R]
    (g₁ g₂ g₃ : TauCeti.upperUnitriangularGroup (Fin n) R) (i k : Fin n) (hik : i.rev < k)
    (X Y : Matrix (Fin n) (Fin n) R) :
    polyP i k hik
        (((g₁ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * X *
          (((g₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
            Matrix (Fin n) (Fin n) R))
        (((g₂ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * Y *
          (((g₃⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
            Matrix (Fin n) (Fin n) R)) =
      polyP i k hik X Y := by
  let U₁ : Matrix (Fin n) (Fin n) R := (g₁ : GL (Fin n) R)
  let V₂ : Matrix (Fin n) (Fin n) R :=
    ((g₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R)
  let U₂ : Matrix (Fin n) (Fin n) R := (g₂ : GL (Fin n) R)
  let U₃ : Matrix (Fin n) (Fin n) R :=
    ((g₃⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R)
  have hU₁ : U₁.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g₁
  have hV₂ : V₂.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g₂⁻¹
  have hU₂ : U₂.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g₂
  have hU₃ : U₃.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g₃⁻¹
  have hVU : V₂ * U₂ = 1 := by
    change ↑((g₂⁻¹ * g₂ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) =
      (1 : Matrix (Fin n) (Fin n) R)
    rw [inv_mul_cancel, OneMemClass.coe_one, Units.val_one]
  change polyP i k hik (U₁ * X * V₂) (U₂ * Y * U₃) = polyP i k hik X Y
  rw [polyP_def, polyP_def]
  have hterm : ∀ j : Fin n,
      (if h : i.rev ≤ j ∧ j ≤ k then
        minorM i j h.1 (U₁ * X * V₂) * minorN j k h.2 (U₂ * Y * U₃) else 0) =
      ∑ r : Fin n, ∑ s : Fin n,
        if hr : i.rev ≤ r then if hs : s ≤ k then
          if hmid : r ≤ j ∧ j ≤ s then
            (minorM i r hr X * minorN s k hs Y) * (V₂ r j * U₂ j s)
          else 0
        else 0 else 0 := by
    intro j
    by_cases hj : i.rev ≤ j ∧ j ≤ k
    · rw [dite_eq_left hj, minorM_mul_right_of_isUpperUnitriangular_expand hV₂,
        minorN_mul_right_of_isUpperUnitriangular hU₃,
        minorN_mul_left_of_isUpperUnitriangular_expand hU₂]
      simp_rw [minorM_mul_left_of_isUpperUnitriangular hU₁]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases h1 : i.rev ≤ r ∧ r ≤ j
      · by_cases h2 : j ≤ s ∧ s ≤ k
        · rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h1.1,
            dite_eq_left h2.2, dite_eq_left (show r ≤ j ∧ j ≤ s from ⟨h1.2, h2.1⟩)]
          ring
        · rw [dite_eq_left h1, dite_eq_right h2, mul_zero]
          by_cases hs : s ≤ k
          · rw [dite_eq_left h1.1, dite_eq_left hs,
              dite_eq_right (fun hm : r ≤ j ∧ j ≤ s ↦ h2 ⟨hm.2, hs⟩)]
          · rw [dite_eq_left h1.1, dite_eq_right hs]
      · rw [dite_eq_right h1, zero_mul]
        by_cases hr : i.rev ≤ r
        · by_cases hs : s ≤ k
          · rw [dite_eq_left hr, dite_eq_left hs,
              dite_eq_right (fun hm : r ≤ j ∧ j ≤ s ↦ h1 ⟨hr, hm.1⟩)]
          · rw [dite_eq_left hr, dite_eq_right hs]
        · rw [dite_eq_right hr]
    · rw [dite_eq_right hj]
      symm
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      split_ifs with hr hs hmid
      · exact False.elim (hj ⟨hr.trans hmid.1, hmid.2.trans hs⟩)
      · rfl
      · rfl
      · rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext r; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : i.rev ≤ r
  · have hinner : (∑ s : Fin n, ∑ j : Fin n,
        if hr' : i.rev ≤ r then if hs : s ≤ k then
          if hmid : r ≤ j ∧ j ≤ s then
            (minorM i r hr' X * minorN s k hs Y) * (V₂ r j * U₂ j s)
          else 0
        else 0 else 0) =
      if h : i.rev ≤ r ∧ r ≤ k then minorM i r h.1 X * minorN r k h.2 Y else 0 := by
      have hsum_s : ∀ s : Fin n,
          (∑ j : Fin n,
            if hr' : i.rev ≤ r then if hs : s ≤ k then
              if hmid : r ≤ j ∧ j ≤ s then
                (minorM i r hr' X * minorN s k hs Y) * (V₂ r j * U₂ j s)
              else 0
            else 0 else 0) =
          if hs : s ≤ k then
            (minorM i r hr X * minorN s k hs Y) * (V₂ * U₂) r s
          else 0 := by
        intro s
        by_cases hs : s ≤ k
        · rw [dite_eq_left hs, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dite_eq_left hr, dite_eq_left hs]
          by_cases hmid : r ≤ j ∧ j ≤ s
          · rw [dite_eq_left hmid]
          · rw [dite_eq_right hmid]
            by_cases hrj : r ≤ j
            · have hslt : s < j := not_le.mp (fun hjs ↦ hmid ⟨hrj, hjs⟩)
              rw [hU₂.isUpperTriangular hslt, mul_zero, mul_zero]
            · rw [hV₂.isUpperTriangular (not_le.mp hrj), zero_mul, mul_zero]
        · rw [dite_eq_right hs]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [dite_eq_left hr, dite_eq_right hs]
      simp_rw [hsum_s]
      by_cases hrk : r ≤ k
      · rw [dite_eq_left (show i.rev ≤ r ∧ r ≤ k from ⟨hr, hrk⟩), Finset.sum_eq_single r]
        · rw [dite_eq_left hrk, hVU, Matrix.one_apply_eq, mul_one]
        · intro s _ hsr
          by_cases hs : s ≤ k
          · rw [dite_eq_left hs, hVU, Matrix.one_apply, ite_eq_right hsr.symm, mul_zero]
          · rw [dite_eq_right hs]
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      · rw [dite_eq_right (fun h : i.rev ≤ r ∧ r ≤ k ↦ hrk h.2)]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hs : s ≤ k
        · have hrs : r ≠ s := fun heq ↦ hrk (heq ▸ hs)
          rw [dite_eq_left hs, hVU, Matrix.one_apply, ite_eq_right hrs, mul_zero]
        · rw [dite_eq_right hs]
    exact hinner
  · rw [dite_eq_right (fun h : i.rev ≤ r ∧ r ≤ k ↦ hr h.1)]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [dite_eq_right hr]

/-- Specialization of `polyP` when `Y` is lower anti-triangular (`Y ∈ 𝒮⁻(n)`, Lemma 3.1):
$P_{ik}(X, Y) = M_{ik}(X) D_k(Y)$. -/
theorem polyP_of_isLowerAntiTriangular {n : ℕ} {R : Type*} [CommRing R]
    {X Y : Matrix (Fin n) (Fin n) R} (hY : IsLowerAntiTriangular Y) (i k : Fin n)
    (hik : i.rev < k) :
    polyP i k hik X Y = minorM i k hik.le X * lowerLeftMinor k Y := by
  rw [polyP_def, Finset.sum_eq_single k]
  · rw [dite_eq_left (show i.rev ≤ k ∧ k ≤ k from ⟨hik.le, le_rfl⟩), minorN_self]
  · intro j _ hjk
    by_cases hj : i.rev ≤ j ∧ j ≤ k
    · rw [dite_eq_left hj, minorN_eq_zero_of_isLowerAntiTriangular hY (lt_of_le_of_ne hj.2 hjk),
        mul_zero]
    · rw [dite_eq_right hj]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Specialization of `polyP` when `Z` is upper anti-triangular (`Z ∈ 𝒮⁺(n)`, Lemma 3.3):
$P_{ik}(Z, X) = D_i(Z) N_{i', k}(X)$. -/
theorem polyP_of_isUpperAntiTriangular {n : ℕ} {R : Type*} [CommRing R]
    {Z X : Matrix (Fin n) (Fin n) R} (hZ : IsUpperAntiTriangular Z) (i k : Fin n)
    (hik : i.rev < k) :
    polyP i k hik Z X = lowerLeftMinor i Z * minorN i.rev k hik.le X := by
  rw [polyP_def, Finset.sum_eq_single i.rev]
  · rw [dite_eq_left (show i.rev ≤ i.rev ∧ i.rev ≤ k from ⟨le_rfl, hik.le⟩), minorM_self]
  · intro j _ hji
    by_cases hj : i.rev ≤ j ∧ j ≤ k
    · rw [dite_eq_left hj,
        minorM_eq_zero_of_isUpperAntiTriangular hZ (lt_of_le_of_ne hj.1 hji.symm), zero_mul]
    · rw [dite_eq_right hj]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- The `(k + 1) × (k + 1)` stacked left-lower block matrix $\binom{X_{ik}}{Y_{ik}}$ for Case 2
(`i.rev < k`). -/
def submatrixRMinus {n : ℕ} {R : Type*} (i k : Fin n) (_hik : i.rev < k)
    (X Y : Matrix (Fin n) (Fin n) R) : Matrix (Fin (k.1 + 1)) (Fin (k.1 + 1)) R :=
  fun r c ↦
    if hr : r.1 < n - i.1 then
      X ⟨i.1 + r.1, by omega⟩ ⟨c.1, by omega⟩
    else
      Y ⟨n - (k.1 + 1) + r.1, by omega⟩ ⟨c.1, by omega⟩

/-- Definitional expansion of `submatrixRMinus`. -/
theorem submatrixRMinus_def {n : ℕ} {R : Type*} (i k : Fin n) (hik : i.rev < k)
    (X Y : Matrix (Fin n) (Fin n) R) :
    submatrixRMinus i k hik X Y = fun r c ↦
      if hr : r.1 < n - i.1 then
        X ⟨i.1 + r.1, by omega⟩ ⟨c.1, by omega⟩
      else
        Y ⟨n - (k.1 + 1) + r.1, by omega⟩ ⟨c.1, by omega⟩ :=
  rfl

/-- The Case 2 invariant polynomial $R^-_{ik}(X, Y) = \det \binom{X_{ik}}{Y_{ik}}$ for `i.rev < k`.
-/
def polyRMinus {n : ℕ} {R : Type*} [CommRing R] (i k : Fin n) (hik : i.rev < k)
    (X Y : Matrix (Fin n) (Fin n) R) : R :=
  (submatrixRMinus i k hik X Y).det

/-- Definitional expansion of `polyRMinus`. -/
theorem polyRMinus_def {n : ℕ} {R : Type*} [CommRing R] (i k : Fin n) (hik : i.rev < k)
    (X Y : Matrix (Fin n) (Fin n) R) :
    polyRMinus i k hik X Y = (submatrixRMinus i k hik X Y).det :=
  rfl

/-- Ring homomorphisms commute with `polyRMinus`. -/
theorem polyRMinus_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (i k : Fin n) (hik : i.rev < k) (X Y : Matrix (Fin n) (Fin n) R) :
    f (polyRMinus i k hik X Y) = polyRMinus i k hik (X.map f) (Y.map f) := by
  rw [polyRMinus_def, polyRMinus_def, RingHom.map_det]
  congr 1
  ext r c
  change f (submatrixRMinus i k hik X Y r c) = submatrixRMinus i k hik (X.map f) (Y.map f) r c
  simp only [submatrixRMinus_def, Matrix.map_apply]
  split_ifs <;> rfl

/-- Two-sided $\mathrm{UT}(n)^3$-invariance of `polyRMinus`:
$R^-_{ik}(g_1 X g_2^{-1}, g_3 Y g_2^{-1}) = R^-_{ik}(X, Y)$. -/
theorem polyRMinus_conj_upperUnitriangularGroup {n : ℕ} {R : Type*} [CommRing R]
    (g₁ g₂ g₃ : TauCeti.upperUnitriangularGroup (Fin n) R) (i k : Fin n) (hik : i.rev < k)
    (X Y : Matrix (Fin n) (Fin n) R) :
    polyRMinus i k hik
        (((g₁ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * X *
          (((g₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
            Matrix (Fin n) (Fin n) R))
        (((g₃ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * Y *
          (((g₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
            Matrix (Fin n) (Fin n) R)) =
      polyRMinus i k hik X Y := by
  let U₁ : Matrix (Fin n) (Fin n) R := (g₁ : GL (Fin n) R)
  let V₂ : Matrix (Fin n) (Fin n) R :=
    ((g₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R)
  let U₃ : Matrix (Fin n) (Fin n) R := (g₃ : GL (Fin n) R)
  have hU₁ : U₁.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g₁
  have hV₂ : V₂.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g₂⁻¹
  have hU₃ : U₃.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g₃
  let a : ℕ := n - i.1
  let b : ℕ := k.1 - i.rev.1
  have hab : a + b = k.1 + 1 := by
    have hi : i.1 < n := i.isLt
    have hk : k.1 < n := k.isLt
    have hlt : i.rev.1 < k.1 := hik
    dsimp only [a, b]
    simp only [Fin.val_rev] at hlt ⊢
    omega
  let e : Fin a ⊕ Fin b ≃ Fin (k.1 + 1) := finSumFinEquiv.trans (finCongr hab)
  let embA : Fin a → Fin n := fun r ↦ ⟨i.1 + r.1, by omega⟩
  let embB : Fin b → Fin n := fun r ↦ ⟨n - b + r.1, by omega⟩
  let embK : Fin (k.1 + 1) → Fin n := fun c ↦ ⟨c.1, by omega⟩
  have hMonoA : StrictMono embA := fun x y hxy ↦ by simp only [Fin.lt_def, embA]; omega
  have hMonoB : StrictMono embB := fun x y hxy ↦ by simp only [Fin.lt_def, embB]; omega
  have hMonoK : StrictMono embK := fun x y hxy ↦ hxy
  let L : Matrix (Fin (k.1 + 1)) (Fin (k.1 + 1)) R :=
    (Matrix.fromBlocks (U₁.submatrix embA embA) 0 0 (U₃.submatrix embB embB)).submatrix
      e.symm e.symm
  let Rmat : Matrix (Fin (k.1 + 1)) (Fin (k.1 + 1)) R := V₂.submatrix embK embK
  have hLdet : L.det = 1 := by
    rw [Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fromBlocks_zero₁₂,
      (hU₁.submatrix hMonoA).det_eq_one, (hU₃.submatrix hMonoB).det_eq_one, one_mul]
  have hRdet : Rmat.det = 1 := (hV₂.submatrix hMonoK).det_eq_one
  have hmul : submatrixRMinus i k hik (U₁ * X * V₂) (U₃ * Y * V₂) =
      L * submatrixRMinus i k hik X Y * Rmat := by
    ext r c
    rw [Matrix.mul_apply]
    conv_rhs => arg 2; ext m; rw [Matrix.mul_apply]
    simp only [submatrixRMinus_def]
    by_cases hr : r.1 < a
    · have her : e.symm r = Sum.inl ⟨r.1, hr⟩ := by
        apply e.injective
        simp [e, finCongr_apply, finSumFinEquiv_apply_left]
      have hL_row : ∀ m : Fin (k.1 + 1), L r m =
          if hm : m.1 < a then U₁ (embA ⟨r.1, hr⟩) (embA ⟨m.1, hm⟩) else 0 := by
        intro m
        by_cases hm : m.1 < a
        · have hem : e.symm m = Sum.inl ⟨m.1, hm⟩ := by
            apply e.injective
            simp [e, finCongr_apply, finSumFinEquiv_apply_left]
          simp [L, her, hem, hm]
        · have hem : e.symm m = Sum.inr ⟨m.1 - a, by omega⟩ := by
            apply e.injective
            ext
            simp [e, finCongr_apply, finSumFinEquiv_apply_right]
            omega
          simp [L, her, hem, hm]
      have hr' : r.1 < n - i.1 := hr
      simp only [hr', ↓reduceDIte]
      have hleft : (∑ m : Fin (k.1 + 1),
          (∑ l : Fin (k.1 + 1), L r l *
            if hl : l.1 < a then X ⟨i.1 + l.1, by omega⟩ ⟨m.1, by omega⟩
            else Y ⟨n - (k.1 + 1) + l.1, by omega⟩ ⟨m.1, by omega⟩) * Rmat m c) =
          ∑ m : Fin (k.1 + 1),
            (U₁ * X) ⟨i.1 + r.1, by omega⟩ ⟨m.1, by omega⟩ *
              V₂ ⟨m.1, by omega⟩ ⟨c.1, by omega⟩ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1
        rw [Matrix.mul_apply]
        let embAK : Fin a → Fin (k.1 + 1) := fun x ↦ ⟨x.1, by omega⟩
        have hinjAK : Function.Injective embAK :=
          fun _ _ hxy ↦ Fin.ext (congrArg (Fin.val : Fin (k.1 + 1) → ℕ) hxy)
        have h1 : (∑ l : Fin (k.1 + 1), L r l *
            if hl : l.1 < a then X ⟨i.1 + l.1, by omega⟩ ⟨m.1, by omega⟩
            else Y ⟨n - (k.1 + 1) + l.1, by omega⟩ ⟨m.1, by omega⟩) =
            ∑ x : Fin a, U₁ (embA ⟨r.1, hr⟩) (embA x) * X (embA x) ⟨m.1, by omega⟩ := by
          symm
          refine Fintype.sum_of_injective embAK hinjAK _ _ ?_ (fun x ↦ ?_)
          · intro l hl
            have hla : ¬ l.1 < a := fun hlt ↦ hl ⟨⟨l.1, hlt⟩, rfl⟩
            rw [hL_row l, dite_eq_right hla, zero_mul]
          · simp only [embAK, hL_row, dite_eq_left x.isLt, embA]
        have h2 : (∑ j : Fin n, U₁ ⟨i.1 + r.1, by omega⟩ j * X j ⟨m.1, by omega⟩) =
            ∑ x : Fin a, U₁ (embA ⟨r.1, hr⟩) (embA x) * X (embA x) ⟨m.1, by omega⟩ := by
          symm
          refine Fintype.sum_of_injective embA hMonoA.injective _ _ ?_ (fun _ ↦ rfl)
          intro x hx
          have hxi : x.1 < i.1 := by
            by_contra hge
            exact hx ⟨⟨x.1 - i.1, by omega⟩, by ext; simp [embA]; omega⟩
          have hlt : x < ⟨i.1 + r.1, by omega⟩ := by simp only [Fin.lt_def]; omega
          rw [hU₁.isUpperTriangular hlt, zero_mul]
        rw [h1, h2]
      rw [hleft]
      symm
      refine Fintype.sum_of_injective embK hMonoK.injective _ _ ?_ (fun _ ↦ rfl)
      intro x hx
      have hxk : k.1 + 1 ≤ x.1 := by
        by_contra hlt
        exact hx ⟨⟨x.1, by omega⟩, by ext; rfl⟩
      have hlt : (⟨c.1, by omega⟩ : Fin n) < x := by simp only [Fin.lt_def]; omega
      dsimp only
      rw [hV₂.isUpperTriangular hlt, mul_zero]
    · have her : e.symm r = Sum.inr ⟨r.1 - a, by omega⟩ := by
        apply e.injective
        ext
        simp [e, finCongr_apply, finSumFinEquiv_apply_right]
        omega
      have hL_row : ∀ m : Fin (k.1 + 1), L r m =
          if hm : m.1 < a then 0 else U₃ (embB ⟨r.1 - a, by omega⟩) (embB ⟨m.1 - a, by omega⟩) := by
        intro m
        by_cases hm : m.1 < a
        · have hem : e.symm m = Sum.inl ⟨m.1, hm⟩ := by
            apply e.injective
            simp [e, finCongr_apply, finSumFinEquiv_apply_left]
          simp [L, her, hem, hm]
        · have hem : e.symm m = Sum.inr ⟨m.1 - a, by omega⟩ := by
            apply e.injective
            ext
            simp [e, finCongr_apply, finSumFinEquiv_apply_right]
            omega
          simp [L, her, hem, hm]
      have hr' : ¬ r.1 < n - i.1 := hr
      simp only [hr', ↓reduceDIte]
      have hleft : (∑ m : Fin (k.1 + 1),
          (∑ l : Fin (k.1 + 1), L r l *
            if hl : l.1 < a then X ⟨i.1 + l.1, by omega⟩ ⟨m.1, by omega⟩
            else Y ⟨n - (k.1 + 1) + l.1, by omega⟩ ⟨m.1, by omega⟩) * Rmat m c) =
          ∑ m : Fin (k.1 + 1),
            (U₃ * Y) ⟨n - (k.1 + 1) + r.1, by omega⟩ ⟨m.1, by omega⟩ *
              V₂ ⟨m.1, by omega⟩ ⟨c.1, by omega⟩ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1
        rw [Matrix.mul_apply]
        let embBK : Fin b → Fin (k.1 + 1) := fun x ↦ ⟨a + x.1, by omega⟩
        have hinjBK : Function.Injective embBK := fun x y hxy ↦ by
          ext; have := congrArg Fin.val hxy; simp [embBK] at this; omega
        have h1 : (∑ l : Fin (k.1 + 1), L r l *
            if hl : l.1 < a then X ⟨i.1 + l.1, by omega⟩ ⟨m.1, by omega⟩
            else Y ⟨n - (k.1 + 1) + l.1, by omega⟩ ⟨m.1, by omega⟩) =
            ∑ x : Fin b, U₃ (embB ⟨r.1 - a, by omega⟩) (embB x) * Y (embB x) ⟨m.1, by omega⟩ := by
          symm
          refine Fintype.sum_of_injective embBK hinjBK _ _ ?_ (fun x ↦ ?_)
          · intro l hl
            have hla : l.1 < a := by
              by_contra hge
              exact hl ⟨⟨l.1 - a, by omega⟩, by ext; simp [embBK]; omega⟩
            rw [hL_row l, dite_eq_left hla, zero_mul]
          · have hnot : ¬ (a + x.1) < a := by omega
            have hL_eq : L r (embBK x) = U₃ (embB ⟨r.1 - a, by omega⟩) (embB x) := by
              rw [hL_row (embBK x), dite_eq_right hnot]
              congr 2
              ext
              simp [embBK]
            simp only [embBK] at hL_eq ⊢
            rw [hL_eq, dite_eq_right hnot]
            congr 2
            ext
            simp [embB]
            omega
        have h2 : (∑ j : Fin n, U₃ ⟨n - (k.1 + 1) + r.1, by omega⟩ j * Y j ⟨m.1, by omega⟩) =
            ∑ x : Fin b, U₃ (embB ⟨r.1 - a, by omega⟩) (embB x) * Y (embB x) ⟨m.1, by omega⟩ := by
          symm
          refine Fintype.sum_of_injective embB hMonoB.injective _ _ ?_ (fun _ ↦ ?_)
          · intro x hx
            have hxb : x.1 < n - b := by
              by_contra hge
              exact hx ⟨⟨x.1 - (n - b), by omega⟩, by ext; simp [embB]; omega⟩
            have hlt : x < ⟨n - (k.1 + 1) + r.1, by omega⟩ := by
              simp only [Fin.lt_def]
              omega
            rw [hU₃.isUpperTriangular hlt, zero_mul]
          · congr 2
            ext
            simp [embB]
            omega
        rw [h1, h2]
      rw [hleft]
      symm
      refine Fintype.sum_of_injective embK hMonoK.injective _ _ ?_ (fun _ ↦ rfl)
      intro x hx
      have hxk : k.1 + 1 ≤ x.1 := by
        by_contra hlt
        exact hx ⟨⟨x.1, by omega⟩, by ext; rfl⟩
      have hlt : (⟨c.1, by omega⟩ : Fin n) < x := by simp only [Fin.lt_def]; omega
      dsimp only
      rw [hV₂.isUpperTriangular hlt, mul_zero]
  rw [polyRMinus_def, polyRMinus_def, hmul, Matrix.det_mul, Matrix.det_mul, hLdet, one_mul,
    hRdet, mul_one]

/-- The `(n - i) × (n - i)` submatrix of `X` with rows $I = [i, n - 1]$ and columns
$J = [k - i', k]$ appearing in Lemma 3.2. -/
def submatrixBlockM {n : ℕ} {R : Type*} (i k : Fin n) (hik : i.rev < k)
    (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n - i.1)) (Fin (n - i.1)) R :=
  X.submatrix (fun r ↦ ⟨i.1 + r.1, by omega⟩)
    (fun c ↦ ⟨k.1 - i.rev.1 + c.1, by
      have hi : i.1 < n := i.isLt
      have hk : k.1 < n := k.isLt
      have hlt : i.rev.1 < k.1 := hik
      simp only [Fin.val_rev] at hlt ⊢
      omega⟩)

@[simp, grind =]
theorem submatrixBlockM_apply {n : ℕ} {R : Type*} (i k : Fin n) (hik : i.rev < k)
    (X : Matrix (Fin n) (Fin n) R) (r c : Fin (n - i.1)) :
    submatrixBlockM i k hik X r c =
      X ⟨i.1 + r.1, by omega⟩ ⟨k.1 - i.rev.1 + c.1, by
        have hi : i.1 < n := i.isLt
        have hlt : i.rev.1 < k.1 := hik
        simp only [Fin.val_rev] at hlt ⊢
        omega⟩ :=
  rfl

/-- The `(n - i) × (n - i)` minor $M_I^J(X)$ with rows $I = [i, n - 1]$ and columns
$J = [k - i', k]$ appearing in Lemma 3.2. -/
def minorBlockM {n : ℕ} {R : Type*} [CommRing R] (i k : Fin n) (hik : i.rev < k)
    (X : Matrix (Fin n) (Fin n) R) : R :=
  (submatrixBlockM i k hik X).det

/-- Definitional expansion of `minorBlockM`. -/
theorem minorBlockM_def {n : ℕ} {R : Type*} [CommRing R] (i k : Fin n) (hik : i.rev < k)
    (X : Matrix (Fin n) (Fin n) R) :
    minorBlockM i k hik X = (submatrixBlockM i k hik X).det :=
  rfl

/-- Specialization of `polyRMinus` when `Y` is upper anti-triangular (`Y ∈ 𝒮⁺(n)`, Lemma 3.2):
$R^-_{ik}(X, Y) = (-1)^{(n - i)(k - i')} M_I^J(X) D_{n - (k - i')}(Y)$. -/
theorem polyRMinus_of_isUpperAntiTriangular {n : ℕ} {R : Type*} [CommRing R]
    {X Y : Matrix (Fin n) (Fin n) R} (hY : IsUpperAntiTriangular Y) (i k : Fin n)
    (hik : i.rev < k) :
    polyRMinus i k hik X Y =
      (-1 : R) ^ ((n - i.1) * (k.1 - i.rev.1)) * minorBlockM i k hik X *
        lowerLeftMinor ⟨n - (k.1 - i.rev.1), by
          have hi : i.1 < n := i.isLt
          have hlt : i.rev.1 < k.1 := hik
          simp only [Fin.val_rev] at hlt ⊢
          omega⟩ Y := by
  let a : ℕ := n - i.1
  let b : ℕ := k.1 - i.rev.1
  have hab : a + b = k.1 + 1 := by
    have hi : i.1 < n := i.isLt
    have hk : k.1 < n := k.isLt
    have hlt : i.rev.1 < k.1 := hik
    dsimp only [a, b]
    simp only [Fin.val_rev] at hlt ⊢
    omega
  let e : Fin (a + b) ≃ Fin (k.1 + 1) := finCongr hab
  let M : Matrix (Fin (a + b)) (Fin (a + b)) R := (submatrixRMinus i k hik X Y).submatrix e e
  have hMdet : M.det = polyRMinus i k hik X Y := Matrix.det_submatrix_equiv_self e _
  have hzero : ∀ (r : Fin b) (col : Fin a), M ⟨a + r.1, by omega⟩ ⟨b + col.1, by omega⟩ = 0 := by
    intro r col
    have hnot : ¬ (e ⟨a + r.1, by omega⟩).1 < n - i.1 := by simp [e]; omega
    dsimp only [M]
    rw [Matrix.submatrix_apply, submatrixRMinus_def]
    dsimp only
    rw [dite_eq_right hnot]
    refine hY ⟨n - (k.1 + 1) + (e ⟨a + r.1, by omega⟩).1, by omega⟩
      ⟨(e ⟨b + col.1, by omega⟩).1, by omega⟩ ?_
    simp only [Fin.lt_def, Fin.val_rev, e, finCongr_apply, Fin.val_cast]
    omega
  rw [← hMdet, det_of_lowerRight_zero M hzero]
  congr 1
  · congr 1
    rw [minorBlockM_def]
    congr 1
    ext r col
    have hr : (e ⟨r.1, by omega⟩).1 < n - i.1 := by simp [e]; omega
    dsimp only [M]
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, submatrixRMinus_def]
    dsimp only
    rw [dite_eq_left hr, submatrixBlockM_apply]
    refine congrArg₂ X ?_ ?_ <;> (ext; simp [e, b])
  · let idxY : Fin n := ⟨n - (k.1 - i.rev.1), by
      have hi : i.1 < n := i.isLt
      have hlt : i.rev.1 < k.1 := hik
      simp only [Fin.val_rev] at hlt ⊢
      omega⟩
    have hb_eq : b = n - idxY.1 := by
      dsimp only [b, idxY]
      have hi : i.1 < n := i.isLt
      have hk : k.1 < n := k.isLt
      have hlt : i.rev.1 < k.1 := hik
      simp only [Fin.val_rev] at hlt ⊢
      omega
    let eY : Fin b ≃ Fin (n - idxY.1) := finCongr hb_eq
    rw [lowerLeftMinor_def, ← Matrix.det_submatrix_equiv_self eY, lowerLeftSubmatrix_def]
    refine congrArg Matrix.det ?_
    ext r col
    have hnot : ¬ (e ⟨a + r.1, by omega⟩).1 < n - i.1 := by simp [e]; omega
    dsimp only [M]
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, submatrixRMinus_def]
    dsimp only
    rw [dite_eq_right hnot]
    refine congrArg₂ Y ?_ ?_
    · ext
      dsimp only [a]
      simp only [Fin.val_rev, e, eY, idxY, finCongr_apply, Fin.val_cast]
      omega
    · ext
      simp only [e, eY, idxY, finCongr_apply, Fin.val_cast]

/-- The `(n - i) × (n - i)` concatenated left-lower block matrix $(Z_{ik} \mid X_{ik})$ for Case 4
(`k < i.rev`). -/
def submatrixRPlus {n : ℕ} {R : Type*} (i k : Fin n) (_hik : k < i.rev)
    (Z X : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n - i.1)) (Fin (n - i.1)) R :=
  fun r c ↦
    if hc : c.1 < i.rev.1 - k.1 then
      Z ⟨i.1 + r.1, by omega⟩ ⟨c.1, by omega⟩
    else
      X ⟨i.1 + r.1, by omega⟩ ⟨c.1 - (i.rev.1 - k.1), by omega⟩

/-- Definitional expansion of `submatrixRPlus`. -/
theorem submatrixRPlus_def {n : ℕ} {R : Type*} (i k : Fin n) (hik : k < i.rev)
    (Z X : Matrix (Fin n) (Fin n) R) :
    submatrixRPlus i k hik Z X = fun r c ↦
      if hc : c.1 < i.rev.1 - k.1 then
        Z ⟨i.1 + r.1, by omega⟩ ⟨c.1, by omega⟩
      else
        X ⟨i.1 + r.1, by omega⟩ ⟨c.1 - (i.rev.1 - k.1), by omega⟩ :=
  rfl

/-- The Case 4 invariant polynomial $R^+_{ik}(Z, X) = \det(Z_{ik} \mid X_{ik})$ for `k < i.rev`.
-/
def polyRPlus {n : ℕ} {R : Type*} [CommRing R] (i k : Fin n) (hik : k < i.rev)
    (Z X : Matrix (Fin n) (Fin n) R) : R :=
  (submatrixRPlus i k hik Z X).det

/-- Definitional expansion of `polyRPlus`. -/
theorem polyRPlus_def {n : ℕ} {R : Type*} [CommRing R] (i k : Fin n) (hik : k < i.rev)
    (Z X : Matrix (Fin n) (Fin n) R) :
    polyRPlus i k hik Z X = (submatrixRPlus i k hik Z X).det :=
  rfl

/-- Ring homomorphisms commute with `polyRPlus`. -/
theorem polyRPlus_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (i k : Fin n) (hik : k < i.rev) (Z X : Matrix (Fin n) (Fin n) R) :
    f (polyRPlus i k hik Z X) = polyRPlus i k hik (Z.map f) (X.map f) := by
  rw [polyRPlus_def, polyRPlus_def, RingHom.map_det]
  congr 1
  ext r c
  change f (submatrixRPlus i k hik Z X r c) = submatrixRPlus i k hik (Z.map f) (X.map f) r c
  simp only [submatrixRPlus_def, Matrix.map_apply]
  split_ifs <;> rfl

/-- Two-sided $\mathrm{UT}(n)^3$-invariance of `polyRPlus`:
$R^+_{ik}(g_1 Z g_3^{-1}, g_1 X g_2^{-1}) = R^+_{ik}(Z, X)$. -/
theorem polyRPlus_conj_upperUnitriangularGroup {n : ℕ} {R : Type*} [CommRing R]
    (g₁ g₂ g₃ : TauCeti.upperUnitriangularGroup (Fin n) R) (i k : Fin n) (hik : k < i.rev)
    (Z X : Matrix (Fin n) (Fin n) R) :
    polyRPlus i k hik
        (((g₁ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * Z *
          (((g₃⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
            Matrix (Fin n) (Fin n) R))
        (((g₁ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * X *
          (((g₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
            Matrix (Fin n) (Fin n) R)) =
      polyRPlus i k hik Z X := by
  let U₁ : Matrix (Fin n) (Fin n) R := (g₁ : GL (Fin n) R)
  let V₂ : Matrix (Fin n) (Fin n) R :=
    ((g₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R)
  let V₃ : Matrix (Fin n) (Fin n) R :=
    ((g₃⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R)
  have hU₁ : U₁.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g₁
  have hV₂ : V₂.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g₂⁻¹
  have hV₃ : V₃.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g₃⁻¹
  let a : ℕ := n - i.1
  let b : ℕ := i.rev.1 - k.1
  let c : ℕ := k.1 + 1
  have hbc : b + c = a := by
    have hi : i.1 < n := i.isLt
    have hlt : k.1 < i.rev.1 := hik
    dsimp only [a, b, c]
    simp only [Fin.val_rev] at hlt ⊢
    omega
  let e : Fin b ⊕ Fin c ≃ Fin a := finSumFinEquiv.trans (finCongr hbc)
  let embA : Fin a → Fin n := fun r ↦ ⟨i.1 + r.1, by omega⟩
  let embB : Fin b → Fin n := fun col ↦ ⟨col.1, by omega⟩
  let embC : Fin c → Fin n := fun col ↦ ⟨col.1, by omega⟩
  have hMonoA : StrictMono embA := fun x y hxy ↦ by simp only [Fin.lt_def, embA]; omega
  have hMonoB : StrictMono embB := fun x y hxy ↦ hxy
  have hMonoC : StrictMono embC := fun x y hxy ↦ hxy
  let L : Matrix (Fin a) (Fin a) R := U₁.submatrix embA embA
  let Rmat : Matrix (Fin a) (Fin a) R :=
    (Matrix.fromBlocks (V₃.submatrix embB embB) 0 0 (V₂.submatrix embC embC)).submatrix
      e.symm e.symm
  have hLdet : L.det = 1 := (hU₁.submatrix hMonoA).det_eq_one
  have hRdet : Rmat.det = 1 := by
    rw [Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fromBlocks_zero₁₂,
      (hV₃.submatrix hMonoB).det_eq_one, (hV₂.submatrix hMonoC).det_eq_one, one_mul]
  have hmul : submatrixRPlus i k hik (U₁ * Z * V₃) (U₁ * X * V₂) =
      L * submatrixRPlus i k hik Z X * Rmat := by
    ext r col
    rw [Matrix.mul_apply]
    conv_rhs => arg 2; ext m; rw [Matrix.mul_apply]
    simp only [submatrixRPlus_def]
    by_cases hcol : col.1 < b
    · have hecol : e.symm col = Sum.inl ⟨col.1, hcol⟩ := by
        apply e.injective
        simp [e, finCongr_apply, finSumFinEquiv_apply_left]
      have hR_col : ∀ m : Fin a, Rmat m col =
          if hm : m.1 < b then V₃ (embB ⟨m.1, hm⟩) (embB ⟨col.1, hcol⟩) else 0 := by
        intro m
        by_cases hm : m.1 < b
        · have hem : e.symm m = Sum.inl ⟨m.1, hm⟩ := by
            apply e.injective
            simp [e, finCongr_apply, finSumFinEquiv_apply_left]
          simp [Rmat, hecol, hem, hm]
        · have hem : e.symm m = Sum.inr ⟨m.1 - b, by omega⟩ := by
            apply e.injective
            ext
            simp [e, finCongr_apply, finSumFinEquiv_apply_right]
            omega
          simp [Rmat, hecol, hem, hm]
      rw [dite_eq_left hcol]
      have hleft : ∀ m : Fin b,
          (∑ l : Fin a, L r l *
            if hm : m.1 < b then Z ⟨i.1 + l.1, by omega⟩ ⟨m.1, by omega⟩
            else X ⟨i.1 + l.1, by omega⟩ ⟨m.1 - b, by omega⟩) =
          (U₁ * Z) ⟨i.1 + r.1, by omega⟩ ⟨m.1, by omega⟩ := by
        intro m
        rw [Matrix.mul_apply]
        refine Fintype.sum_of_injective embA hMonoA.injective _
          (fun x ↦ U₁ ⟨i.1 + r.1, by omega⟩ x * Z x ⟨m.1, by omega⟩) ?_ (fun x ↦ ?_)
        · intro x hx
          have hxi : x.1 < i.1 := by
            by_contra hge
            exact hx ⟨⟨x.1 - i.1, by omega⟩, by ext; simp [embA]; omega⟩
          have hlt : x < (⟨i.1 + r.1, by omega⟩ : Fin n) := by simp only [Fin.lt_def]; omega
          rw [hU₁.isUpperTriangular hlt, zero_mul]
        · rw [dite_eq_left m.isLt]
          rfl
      have hsum_m : (∑ m : Fin a,
          (∑ l : Fin a, L r l *
            if hm : m.1 < b then Z ⟨i.1 + l.1, by omega⟩ ⟨m.1, by omega⟩
            else X ⟨i.1 + l.1, by omega⟩ ⟨m.1 - b, by omega⟩) * Rmat m col) =
          ∑ m : Fin b,
            (U₁ * Z) ⟨i.1 + r.1, by omega⟩ ⟨m.1, by omega⟩ *
              V₃ ⟨m.1, by omega⟩ ⟨col.1, by omega⟩ := by
        symm
        let embBA : Fin b → Fin a := fun m ↦ ⟨m.1, by omega⟩
        have hinjBA : Function.Injective embBA :=
          fun _ _ hxy ↦ Fin.ext (congrArg (Fin.val : Fin a → ℕ) hxy)
        refine Fintype.sum_of_injective embBA hinjBA _ _ ?_ (fun m ↦ ?_)
        · intro m hm
          have hmb : ¬ m.1 < b := fun hlt ↦ hm ⟨⟨m.1, hlt⟩, rfl⟩
          rw [hR_col m, dite_eq_right hmb, mul_zero]
        · rw [hR_col (embBA m), dite_eq_left m.isLt, hleft m]
      rw [hsum_m]
      symm
      refine Fintype.sum_of_injective embB hMonoB.injective _
        (fun x ↦ (∑ j : Fin n, U₁ ⟨i.1 + r.1, by omega⟩ j * Z j x) *
          V₃ x ⟨col.1, by omega⟩) ?_ (fun _ ↦ rfl)
      intro x hx
      have hxb : b ≤ x.1 := by
        by_contra hlt
        exact hx ⟨⟨x.1, by omega⟩, rfl⟩
      have hlt : (⟨col.1, by omega⟩ : Fin n) < x := by simp only [Fin.lt_def]; omega
      rw [hV₃.isUpperTriangular hlt, mul_zero]
    · have hecol : e.symm col = Sum.inr ⟨col.1 - b, by omega⟩ := by
        apply e.injective
        ext
        simp [e, finCongr_apply, finSumFinEquiv_apply_right]
        omega
      have hR_col : ∀ m : Fin a, Rmat m col =
          if hm : m.1 < b then 0
          else V₂ (embC ⟨m.1 - b, by omega⟩) (embC ⟨col.1 - b, by omega⟩) := by
        intro m
        by_cases hm : m.1 < b
        · have hem : e.symm m = Sum.inl ⟨m.1, hm⟩ := by
            apply e.injective
            simp [e, finCongr_apply, finSumFinEquiv_apply_left]
          simp [Rmat, hecol, hem, hm]
        · have hem : e.symm m = Sum.inr ⟨m.1 - b, by omega⟩ := by
            apply e.injective
            ext
            simp [e, finCongr_apply, finSumFinEquiv_apply_right]
            omega
          simp [Rmat, hecol, hem, hm]
      rw [dite_eq_right hcol]
      have hleft : ∀ m : Fin c,
          (∑ l : Fin a, L r l *
            if hm : (b + m.1) < b then Z ⟨i.1 + l.1, by omega⟩ ⟨b + m.1, by omega⟩
            else X ⟨i.1 + l.1, by omega⟩ ⟨(b + m.1) - b, by omega⟩) =
          (U₁ * X) ⟨i.1 + r.1, by omega⟩ ⟨m.1, by omega⟩ := by
        intro m
        rw [Matrix.mul_apply]
        refine Fintype.sum_of_injective embA hMonoA.injective _
          (fun x ↦ U₁ ⟨i.1 + r.1, by omega⟩ x * X x ⟨m.1, by omega⟩) ?_ (fun x ↦ ?_)
        · intro x hx
          have hxi : x.1 < i.1 := by
            by_contra hge
            exact hx ⟨⟨x.1 - i.1, by omega⟩, by ext; simp [embA]; omega⟩
          have hlt : x < (⟨i.1 + r.1, by omega⟩ : Fin n) := by simp only [Fin.lt_def]; omega
          rw [hU₁.isUpperTriangular hlt, zero_mul]
        · have hnot : ¬ (b + m.1) < b := by omega
          rw [dite_eq_right hnot]
          congr 2
          ext
          simp
      have hsum_m : (∑ m : Fin a,
          (∑ l : Fin a, L r l *
            if hm : m.1 < b then Z ⟨i.1 + l.1, by omega⟩ ⟨m.1, by omega⟩
            else X ⟨i.1 + l.1, by omega⟩ ⟨m.1 - b, by omega⟩) * Rmat m col) =
          ∑ m : Fin c, (U₁ * X) ⟨i.1 + r.1, by omega⟩ ⟨m.1, by omega⟩ *
            V₂ ⟨m.1, by omega⟩ ⟨col.1 - b, by omega⟩ := by
        symm
        let embCA : Fin c → Fin a := fun m ↦ ⟨b + m.1, by omega⟩
        have hinjCA : Function.Injective embCA := fun x y hxy ↦ by
          ext; have := congrArg Fin.val hxy; simp [embCA] at this; omega
        refine Fintype.sum_of_injective embCA hinjCA _ _ ?_ (fun m ↦ ?_)
        · intro m hm
          have hmb : m.1 < b := by
            by_contra hge
            exact hm ⟨⟨m.1 - b, by omega⟩, by ext; simp [embCA]; omega⟩
          rw [hR_col m, dite_eq_left hmb, mul_zero]
        · have hnot : ¬ (b + m.1) < b := by omega
          rw [hR_col (embCA m), dite_eq_right hnot, hleft m]
          congr 2; ext; simp [embC, embCA]
      rw [hsum_m]
      symm
      refine Fintype.sum_of_injective embC hMonoC.injective _
        (fun x ↦ (∑ j : Fin n, U₁ ⟨i.1 + r.1, by omega⟩ j * X j x) *
          V₂ x ⟨col.1 - b, by omega⟩) ?_ (fun _ ↦ rfl)
      intro x hx
      have hxc : c ≤ x.1 := by
        by_contra hlt
        exact hx ⟨⟨x.1, by omega⟩, rfl⟩
      have hlt : (⟨col.1 - b, by omega⟩ : Fin n) < x := by simp only [Fin.lt_def]; omega
      rw [hV₂.isUpperTriangular hlt, mul_zero]
  rw [polyRPlus_def, polyRPlus_def, hmul, Matrix.det_mul, Matrix.det_mul, hLdet, one_mul,
    hRdet, mul_one]

/-- The `(k + 1) × (k + 1)` submatrix of `X` with rows $I = [i, i + k]$ and columns
$J = [0, k]$ appearing in Lemma 3.4. -/
def submatrixBlockN {n : ℕ} {R : Type*} (i k : Fin n) (hik : k < i.rev)
    (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin (k.1 + 1)) (Fin (k.1 + 1)) R :=
  X.submatrix
    (fun r ↦ ⟨i.1 + r.1, by
      have hlt : k.1 < i.rev.1 := hik
      simp only [Fin.val_rev] at hlt
      omega⟩)
    (fun col ↦ ⟨col.1, by
      have hk : k.1 < n := k.isLt
      omega⟩)

@[simp, grind =]
theorem submatrixBlockN_apply {n : ℕ} {R : Type*} (i k : Fin n) (hik : k < i.rev)
    (X : Matrix (Fin n) (Fin n) R) (r col : Fin (k.1 + 1)) :
    submatrixBlockN i k hik X r col =
      X ⟨i.1 + r.1, by
          have hlt : k.1 < i.rev.1 := hik
          simp only [Fin.val_rev] at hlt
          omega⟩
        ⟨col.1, by omega⟩ :=
  rfl

/-- The `(k + 1) × (k + 1)` minor $N_I^J(X)$ with rows $I = [i, i + k]$ and columns
$J = [0, k]$ appearing in Lemma 3.4. -/
def minorBlockN {n : ℕ} {R : Type*} [CommRing R] (i k : Fin n) (hik : k < i.rev)
    (X : Matrix (Fin n) (Fin n) R) : R :=
  (submatrixBlockN i k hik X).det

/-- Definitional expansion of `minorBlockN`. -/
theorem minorBlockN_def {n : ℕ} {R : Type*} [CommRing R] (i k : Fin n) (hik : k < i.rev)
    (X : Matrix (Fin n) (Fin n) R) :
    minorBlockN i k hik X = (submatrixBlockN i k hik X).det :=
  rfl

/-- Specialization of `polyRPlus` when `Z` is lower anti-triangular (`Z ∈ 𝒮⁻(n)`, Lemma 3.4):
$R^+_{ik}(Z, X) = (-1)^{(k + 1)(i' - k)} D_{i + k + 1}(Z) N_I^J(X)$. -/
theorem polyRPlus_of_isLowerAntiTriangular {n : ℕ} {R : Type*} [CommRing R]
    {Z X : Matrix (Fin n) (Fin n) R} (hZ : IsLowerAntiTriangular Z) (i k : Fin n)
    (hik : k < i.rev) :
    polyRPlus i k hik Z X =
      (-1 : R) ^ ((k.1 + 1) * (i.rev.1 - k.1)) *
        lowerLeftMinor ⟨i.1 + k.1 + 1, by
          have hi : i.1 < n := i.isLt
          have hlt : k.1 < i.rev.1 := hik
          simp only [Fin.val_rev] at hlt ⊢
          omega⟩ Z * minorBlockN i k hik X := by
  let c : ℕ := k.1 + 1
  let b : ℕ := i.rev.1 - k.1
  have hcb : c + b = n - i.1 := by
    have hi : i.1 < n := i.isLt
    have hlt : k.1 < i.rev.1 := hik
    dsimp only [c, b]
    simp only [Fin.val_rev] at hlt ⊢
    omega
  let e : Fin (c + b) ≃ Fin (n - i.1) := finCongr hcb
  let M : Matrix (Fin (c + b)) (Fin (c + b)) R := (submatrixRPlus i k hik Z X).submatrix e e
  have hMdet : M.det = polyRPlus i k hik Z X := Matrix.det_submatrix_equiv_self e _
  have hzero : ∀ (r : Fin c) (col : Fin b), M ⟨r.1, by omega⟩ ⟨col.1, by omega⟩ = 0 := by
    intro r col
    have hlt : (e ⟨col.1, by omega⟩).1 < i.rev.1 - k.1 := by simp [e]; omega
    dsimp only [M]
    rw [Matrix.submatrix_apply, submatrixRPlus_def]
    dsimp only
    rw [dite_eq_left hlt]
    refine hZ ⟨i.1 + (e ⟨r.1, by omega⟩).1, by omega⟩ ⟨(e ⟨col.1, by omega⟩).1, by omega⟩ ?_
    simp only [Fin.lt_def, Fin.val_rev, e, finCongr_apply, Fin.val_cast]
    omega
  rw [← hMdet, det_of_upperLeft_zero M hzero]
  have hB : (M.submatrix (fun r : Fin c ↦ (⟨r.1, by omega⟩ : Fin (c + b)))
      (fun col : Fin c ↦ (⟨b + col.1, by omega⟩ : Fin (c + b)))).det = minorBlockN i k hik X := by
    rw [minorBlockN_def]
    congr 1
    ext r col
    have hnot : ¬ (e ⟨b + col.1, by omega⟩).1 < i.rev.1 - k.1 := by simp [e]; omega
    dsimp only [M]
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, submatrixRPlus_def]
    dsimp only
    rw [dite_eq_right hnot, submatrixBlockN_apply]
    refine congrArg₂ X ?_ ?_ <;> (ext; simp [e, b])
  let idxZ : Fin n := ⟨i.1 + k.1 + 1, by
    have hi : i.1 < n := i.isLt
    have hlt : k.1 < i.rev.1 := hik
    simp only [Fin.val_rev] at hlt ⊢
    omega⟩
  have hb_eq : b = n - idxZ.1 := by
    dsimp only [b, idxZ]
    have hi : i.1 < n := i.isLt
    have hlt : k.1 < i.rev.1 := hik
    simp only [Fin.val_rev] at hlt ⊢
    omega
  let eZ : Fin b ≃ Fin (n - idxZ.1) := finCongr hb_eq
  have hC : (M.submatrix (fun r : Fin b ↦ (⟨c + r.1, by omega⟩ : Fin (c + b)))
      (fun col : Fin b ↦ (⟨col.1, by omega⟩ : Fin (c + b)))).det =
      lowerLeftMinor idxZ Z := by
    rw [lowerLeftMinor_def, ← Matrix.det_submatrix_equiv_self eZ, lowerLeftSubmatrix_def]
    refine congrArg Matrix.det ?_
    ext r col
    have hlt : (e ⟨col.1, by omega⟩).1 < i.rev.1 - k.1 := by simp [e]; omega
    dsimp only [M]
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, submatrixRPlus_def]
    dsimp only
    rw [dite_eq_left hlt]
    refine congrArg₂ Z ?_ ?_
    · ext; simp [e, eZ, idxZ, c]; omega
    · ext; simp [e, eZ, idxZ, c]
  rw [hB, hC]
  ring

end ArrowPolynomials

/-! ### 2. Triangular Transformation Properties (Lemmas 3.1–3.4 and $D_k$) -/

section TriangularEntries

/-- Pointwise triangular decomposition of an element `val : A` with respect to entry `p` of a
matrix `M : Matrix (Fin n) (Fin n) A` over a field `K`:
`val = M p.1 p.2 * aeval _ S + aeval _ R` where `S, R` depend only on entries `q ≺ p` and
`aeval _ S ≠ 0`. -/
def IsTriangularEntry (K : Type*) {A : Type*} [Field K] [CommRing A] [Algebra K A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (p : Fin n × Fin n) (val : A) : Prop :=
  ∃ S R : MvPolynomial {q : Fin n × Fin n // EntryPrec q p} K,
    MvPolynomial.aeval (fun q ↦ M q.1.1 q.1.2) S ≠ 0 ∧
      val = M p.1 p.2 * MvPolynomial.aeval (fun q ↦ M q.1.1 q.1.2) S +
        MvPolynomial.aeval (fun q ↦ M q.1.1 q.1.2) R

/-- Definitional expansion of `IsTriangularEntry`. -/
theorem isTriangularEntry_def (K : Type*) {A : Type*} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (p : Fin n × Fin n) (val : A) :
    IsTriangularEntry K M p val ↔
      ∃ S R : MvPolynomial {q : Fin n × Fin n // EntryPrec q p} K,
        MvPolynomial.aeval (fun q ↦ M q.1.1 q.1.2) S ≠ 0 ∧
          val = M p.1 p.2 * MvPolynomial.aeval (fun q ↦ M q.1.1 q.1.2) S +
            MvPolynomial.aeval (fun q ↦ M q.1.1 q.1.2) R :=
  Iff.rfl

private lemma aeval_map_algHom {K A B ι : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (f : ι → A) (P : MvPolynomial ι K) :
    φ (MvPolynomial.aeval f P) = MvPolynomial.aeval (fun q ↦ φ (f q)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X P₁ q h₁ => simp [map_mul, h₁]

/-- Pushing `IsTriangularEntry` forward along a `K`-algebra homomorphism `φ` when the leading
multiplier image remains nonzero. -/
theorem IsTriangularEntry.map {K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {n : ℕ} {M : Matrix (Fin n) (Fin n) A} {p : Fin n × Fin n}
    {val : A} (h : IsTriangularEntry K M p val) (φ : A →ₐ[K] B)
    (hS_ne : ∀ S : MvPolynomial {q : Fin n × Fin n // EntryPrec q p} K,
      MvPolynomial.aeval (fun q ↦ M q.1.1 q.1.2) S ≠ 0 →
      MvPolynomial.aeval (fun q ↦ φ (M q.1.1 q.1.2)) S ≠ 0) :
    IsTriangularEntry K (M.map φ) p (φ val) := by
  obtain ⟨S, R, hS0, hval⟩ := h
  refine ⟨S, R, hS_ne S hS0, ?_⟩
  apply_fun φ at hval
  simpa [map_add, map_mul, aeval_map_algHom] using hval

/-- Scaling by a nonzero scalar `c : K` preserves `IsTriangularEntry`. -/
theorem IsTriangularEntry.smul_of_ne_zero {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] {n : ℕ} {M : Matrix (Fin n) (Fin n) A} {p : Fin n × Fin n} {val : A}
    (h : IsTriangularEntry K M p val) {c : K} (hc : c ≠ 0) :
    IsTriangularEntry K M p (c • val) := by
  obtain ⟨S, R, hS0, hval⟩ := h
  refine ⟨MvPolynomial.C c * S, MvPolynomial.C c * R, ?_, ?_⟩
  · rw [map_mul, MvPolynomial.aeval_C]
    intro hmul
    apply hS0
    have hinv := congrArg (fun x ↦ algebraMap K A c⁻¹ * x) hmul
    rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at hinv
    exact hinv
  · rw [hval, Algebra.smul_def, mul_add]
    simp only [map_mul, MvPolynomial.aeval_C]
    ring

private lemma det_mem_range_aeval_prec {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {n m : ℕ} (M : Matrix (Fin n) (Fin n) A) (p : Fin n × Fin n)
    (B : Matrix (Fin m) (Fin m) A)
    (hB : ∀ r c : Fin m, B r c = 0 ∨ ∃ q : Fin n × Fin n, EntryPrec q p ∧ B r c = M q.1 q.2) :
    ∃ P : MvPolynomial {q : Fin n × Fin n // EntryPrec q p} K,
      MvPolynomial.aeval (fun q ↦ M q.1.1 q.1.2) P = B.det := by
  classical
  have hentry : ∀ r c : Fin m,
      ∃ P : MvPolynomial {q : Fin n × Fin n // EntryPrec q p} K,
        MvPolynomial.aeval (fun q ↦ M q.1.1 q.1.2) P = B r c := by
    intro r c
    rcases hB r c with h0 | ⟨q, hqp, hq⟩
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨MvPolynomial.X ⟨q, hqp⟩, by simp [hq]⟩
  choose P hP using hentry
  let Pmat : Matrix (Fin m) (Fin m) (MvPolynomial {q : Fin n × Fin n // EntryPrec q p} K) := P
  refine ⟨Pmat.det, ?_⟩
  let φ : MvPolynomial {q : Fin n × Fin n // EntryPrec q p} K →+* A :=
    (MvPolynomial.aeval (fun q ↦ M q.1.1 q.1.2)).toRingHom
  have hmap : φ.mapMatrix Pmat = B := by
    ext r c
    exact hP r c
  change φ Pmat.det = B.det
  rw [RingHom.map_det, hmap]

private lemma isTriangularEntry_of_submatrix_topRight {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] {n m : ℕ} (M : Matrix (Fin n) (Fin n) A) (p : Fin n × Fin n)
    (rowIdx : Fin (m + 1) → Fin n) (colIdx : Fin (m + 1) → Fin n)
    (htop : rowIdx 0 = p.1 ∧ colIdx (Fin.last m) = p.2)
    (hprec : ∀ (r c : Fin (m + 1)), (r, c) ≠ (0, Fin.last m) →
      EntryPrec (rowIdx r, colIdx c) p)
    (hcof : ((M.submatrix rowIdx colIdx).submatrix
      (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove).det ≠ 0) :
    IsTriangularEntry K M p (M.submatrix rowIdx colIdx).det := by
  classical
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) A := M.submatrix rowIdx colIdx
  let r₀ : Fin (m + 1) := 0
  let c₀ : Fin (m + 1) := Fin.last m
  let B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) A :=
    Matrix.of fun r c ↦ if r = r₀ ∧ c = c₀ then 0 else B r c
  let Cof : Matrix (Fin m) (Fin m) A := B.submatrix r₀.succAbove c₀.succAbove
  obtain ⟨S₀, hS₀⟩ := det_mem_range_aeval_prec (K := K) M p Cof fun r c ↦ by
    right
    refine ⟨(rowIdx (r₀.succAbove r), colIdx (c₀.succAbove c)), hprec _ _ ?_, rfl⟩
    intro heq
    exact r₀.succAbove_ne r (Prod.mk.inj heq).1
  obtain ⟨R, hR⟩ := det_mem_range_aeval_prec (K := K) M p B₀ fun r c ↦ by
    by_cases hrc : r = r₀ ∧ c = c₀
    · left; simp [B₀, hrc]
    · right
      refine ⟨(rowIdx r, colIdx c), hprec r c ?_, ?_⟩
      · intro heq
        exact hrc (Prod.mk.inj heq)
      · simp [B₀, hrc, B]
  let signK : K := (-1 : K) ^ (r₀.1 + c₀.1)
  have hsign_ne : signK ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  refine ⟨MvPolynomial.C signK * S₀, R, ?_, ?_⟩
  · rw [map_mul, MvPolynomial.aeval_C, hS₀]
    intro hmul
    apply hcof
    have hinv := congrArg (fun x ↦ algebraMap K A signK⁻¹ * x) hmul
    rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hsign_ne, map_one, one_mul] at hinv
    exact hinv
  · have hlap := det_eq_cofactor_add_zeroEntry B r₀ c₀
    have hBr₀c₀ : B r₀ c₀ = M p.1 p.2 := by
      simp [B, r₀, c₀, htop.1, htop.2]
    rw [hlap, hBr₀c₀, map_mul, MvPolynomial.aeval_C, hS₀, hR]
    have hsign_eq : algebraMap K A signK = (-1 : A) ^ (r₀.1 + c₀.1) := by
      simp [signK]
    rw [hsign_eq]
    ring

private lemma cofactor_topRight_det_ne_zero_of_map_eq_antiDiagOne {K A : Type*} [Field K]
    [CommRing A] [Algebra K A] {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) A)
    (ev : A →ₐ[K] K) (hev : B.map ev = antiDiagOne K (m + 1)) :
    (B.submatrix (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove).det ≠ 0 := by
  intro h0
  let Cof : Matrix (Fin m) (Fin m) A :=
    B.submatrix (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove
  have hmap : ev.toRingHom.mapMatrix Cof = antiDiagOne K m := by
    ext r c
    change ev (Cof r c) = antiDiagOne K m r c
    simp only [Cof, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last]
    have hent := congrFun (congrFun hev r.succ) c.castSucc
    simp only [Matrix.map_apply, antiDiagOne_apply] at hent ⊢
    rw [hent]
    by_cases hc : c = r.rev
    · subst hc
      have heq : r.rev.castSucc = r.succ.rev := by
        ext
        simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ]
        omega
      simp [heq]
    · have hne : c.castSucc ≠ r.succ.rev := by
        intro heq
        apply hc
        ext
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ] at hv ⊢
        omega
      simp [hc, hne]
  have hev_det : ev.toRingHom Cof.det = 0 := by
    rw [h0, map_zero]
  rw [RingHom.map_det, hmap] at hev_det
  have hsq : antiDiagOne K m * antiDiagOne K m = 1 := by
    classical
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single c.rev]
    · simp only [antiDiagOne_apply, Fin.rev_rev, ↓reduceIte, mul_one, Matrix.one_apply]
      split_ifs with hrc hcr hcr
      · rfl
      · exact False.elim (hcr (Fin.rev_injective hrc.symm))
      · exact False.elim (hrc (congrArg Fin.rev hcr.symm))
      · rfl
    · intro l _ hl
      have hne : c ≠ l.rev := fun h ↦ hl (by rw [h, Fin.rev_rev])
      simp [hne]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  have hdet_sq := congrArg Matrix.det hsq
  rw [Matrix.det_mul, hev_det, mul_zero, Matrix.det_one] at hdet_sq
  exact zero_ne_one hdet_sq

/-- Triangular decomposition of `lowerLeftMinor i M` at `(i, i.rev)` whenever
`lowerLeftMinor m M ≠ 0` for all `i < m`. -/
theorem isTriangularEntry_lowerLeftMinor {K A : Type*} [Field K] [CommRing A] [Nontrivial A]
    [Algebra K A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i : Fin n)
    (hD : ∀ m : Fin n, i < m → lowerLeftMinor m M ≠ 0) :
    IsTriangularEntry K M (i, i.rev) (lowerLeftMinor i M) := by
  have hi : i.1 < n := i.isLt
  let m : ℕ := n - 1 - i.1
  have hm : m + 1 = n - i.1 := by omega
  let e : Fin (m + 1) ≃ Fin (n - i.1) := finCongr hm
  let rowIdx : Fin (m + 1) → Fin n := fun r ↦ ⟨i.1 + r.1, by omega⟩
  let colIdx : Fin (m + 1) → Fin n := fun c ↦ ⟨c.1, by omega⟩
  have hsub : (lowerLeftSubmatrix i M).submatrix e e = M.submatrix rowIdx colIdx := by
    ext r c
    rfl
  rw [lowerLeftMinor_def, ← Matrix.det_submatrix_equiv_self e, hsub]
  refine isTriangularEntry_of_submatrix_topRight M (i, i.rev) rowIdx colIdx
    ⟨by ext; simp [rowIdx], by ext; simp [colIdx, Fin.val_rev, m]; omega⟩
    (fun r c hne ↦ ?_) ?_
  · rw [entryPrec_iff]
    by_cases hc : c = Fin.last m
    · right
      have hr : r ≠ 0 := fun hr0 ↦ hne (Prod.ext hr0 hc)
      refine ⟨by ext; simp [colIdx, hc, Fin.val_rev, m]; omega, ?_⟩
      simp only [Fin.lt_def, rowIdx]
      have hrpos : 0 < r.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr)
      omega
    · left
      simp only [Fin.lt_def, colIdx, Fin.val_rev]
      have hclt : c.1 < m := Nat.lt_of_le_of_ne (Fin.le_last c) (Fin.val_ne_of_ne hc)
      omega
  · by_cases hm0 : m = 0
    · let em0 : Fin 0 ≃ Fin m := finCongr hm0.symm
      rw [← Matrix.det_submatrix_equiv_self em0, Matrix.det_apply]
      simp
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      let em : Fin (d + 1) ≃ Fin m := finCongr hd.symm
      rw [← Matrix.det_submatrix_equiv_self em]
      let i' : Fin n := ⟨i.1 + 1, by omega⟩
      have hi'_gt : i < i' := by simp [Fin.lt_def, i']
      let e' : Fin (d + 1) ≃ Fin (n - i'.1) := finCongr (by simp [i', m] at hm hd ⊢; omega)
      have hcof_eq : (((M.submatrix rowIdx colIdx).submatrix
          (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove).submatrix em em) =
          (lowerLeftSubmatrix i' M).submatrix e' e' := by
        ext r c
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
          lowerLeftSubmatrix_apply, rowIdx, colIdx, em, e', i']
        refine congrArg₂ M ?_ ?_
        · ext; simp; omega
        · ext; simp
      rw [hcof_eq, Matrix.det_submatrix_equiv_self e', ← lowerLeftMinor_def]
      exact hD i' hi'_gt

/-- Triangular decomposition of `minorM i j hij M` at `(i, j)` whenever `lowerLeftMinor m M ≠ 0`
for all `i < m` (Lemma 3.1(1)). -/
theorem isTriangularEntry_minorM {K A : Type*} [Field K] [CommRing A] [Nontrivial A] [Algebra K A]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i j : Fin n) (hij : i.rev ≤ j)
    (hD : ∀ m : Fin n, i < m → lowerLeftMinor m M ≠ 0) :
    IsTriangularEntry K M (i, j) (minorM i j hij M) := by
  have hi : i.1 < n := i.isLt
  have hj : j.1 < n := j.isLt
  have hij' : i.rev.1 ≤ j.1 := hij
  simp only [Fin.val_rev] at hij'
  let m : ℕ := n - 1 - i.1
  have hm : m + 1 = n - i.1 := by omega
  let e : Fin (m + 1) ≃ Fin (n - i.1) := finCongr hm
  let rowIdx : Fin (m + 1) → Fin n := fun r ↦ ⟨i.1 + r.1, by omega⟩
  let colIdx : Fin (m + 1) → Fin n := fun c ↦ if c.1 < i.rev.1 then ⟨c.1, by omega⟩ else j
  have hsub : (submatrixM i j hij M).submatrix e e = M.submatrix rowIdx colIdx := by
    ext r c
    rfl
  rw [minorM_def, ← Matrix.det_submatrix_equiv_self e, hsub]
  refine isTriangularEntry_of_submatrix_topRight M (i, j) rowIdx colIdx
    ⟨by ext; simp [rowIdx], by
      have hnot : ¬ (Fin.last m).1 < i.rev.1 := by simp [Fin.val_rev, m]; omega
      simp only [colIdx]
      rw [ite_eq_right hnot]⟩
    (fun r c hne ↦ ?_) ?_
  · rw [entryPrec_iff]
    by_cases hc : c = Fin.last m
    · right
      have hr : r ≠ 0 := fun hr0 ↦ hne (Prod.ext hr0 hc)
      have hnot : ¬ (Fin.last m).1 < i.rev.1 := by simp [Fin.val_rev, m]; omega
      refine ⟨by subst hc; simp only [colIdx]; rw [ite_eq_right hnot], ?_⟩
      simp only [Fin.lt_def, rowIdx]
      have hrpos : 0 < r.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr)
      omega
    · left
      have hclt : c.1 < m := Nat.lt_of_le_of_ne (Fin.le_last c) (Fin.val_ne_of_ne hc)
      have hc_lt_rev : c.1 < i.rev.1 := by
        simp only [Fin.val_rev]
        omega
      simp only [colIdx]
      rw [ite_eq_left hc_lt_rev]
      simp only [Fin.lt_def]
      omega
  · by_cases hm0 : m = 0
    · let em0 : Fin 0 ≃ Fin m := finCongr hm0.symm
      rw [← Matrix.det_submatrix_equiv_self em0, Matrix.det_apply]
      simp
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      let em : Fin (d + 1) ≃ Fin m := finCongr hd.symm
      rw [← Matrix.det_submatrix_equiv_self em]
      let i' : Fin n := ⟨i.1 + 1, by omega⟩
      have hi'_gt : i < i' := by simp [Fin.lt_def, i']
      let e' : Fin (d + 1) ≃ Fin (n - i'.1) := finCongr (by simp [i', m] at hm hd ⊢; omega)
      have hcof_eq : (((M.submatrix rowIdx colIdx).submatrix
          (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove).submatrix em em) =
          (lowerLeftSubmatrix i' M).submatrix e' e' := by
        ext r c
        have hclt : (em c).castSucc.1 < i.rev.1 := by
          simp only [Fin.val_castSucc, Fin.val_rev, em, finCongr_apply, Fin.val_cast]
          omega
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
          lowerLeftSubmatrix_apply, rowIdx, colIdx, ite_eq_left hclt, em, e', i']
        refine congrArg₂ M ?_ ?_
        · ext; simp; omega
        · ext; simp
      rw [hcof_eq, Matrix.det_submatrix_equiv_self e', ← lowerLeftMinor_def]
      exact hD i' hi'_gt

/-- Triangular decomposition of `minorN j k hjk M` at `(j, k.rev)` whenever `lowerLeftMinor m M ≠ 0`
for all `k < m` (Lemma 3.3(1)). -/
theorem isTriangularEntry_minorN {K A : Type*} [Field K] [CommRing A] [Nontrivial A] [Algebra K A]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (j k : Fin n) (hjk : j ≤ k)
    (hD : ∀ m : Fin n, k < m → lowerLeftMinor m M ≠ 0) :
    IsTriangularEntry K M (j, k.rev) (minorN j k hjk M) := by
  have hk : k.1 < n := k.isLt
  have hjk' : j.1 ≤ k.1 := hjk
  let m : ℕ := n - 1 - k.1
  have hm : m + 1 = n - k.1 := by omega
  let e : Fin (m + 1) ≃ Fin (n - k.1) := finCongr hm
  let rowIdx : Fin (m + 1) → Fin n := fun r ↦ if r.1 = 0 then j else ⟨k.1 + r.1, by omega⟩
  let colIdx : Fin (m + 1) → Fin n := fun c ↦ ⟨c.1, by omega⟩
  have hsub : (submatrixN j k hjk M).submatrix e e = M.submatrix rowIdx colIdx := by
    ext r c
    rfl
  rw [minorN_def, ← Matrix.det_submatrix_equiv_self e, hsub]
  refine isTriangularEntry_of_submatrix_topRight M (j, k.rev) rowIdx colIdx
    ⟨by simp [rowIdx], by ext; simp [colIdx, Fin.val_rev, m]; omega⟩
    (fun r c hne ↦ ?_) ?_
  · rw [entryPrec_iff]
    by_cases hc : c = Fin.last m
    · right
      have hr : r ≠ 0 := fun hr0 ↦ hne (Prod.ext hr0 hc)
      have hr0 : r.1 ≠ 0 := Fin.val_ne_of_ne hr
      refine ⟨by ext; simp [colIdx, hc, Fin.val_rev, m]; omega, ?_⟩
      simp only [rowIdx]
      rw [ite_eq_right hr0]
      simp only [Fin.lt_def]
      have hrpos : 0 < r.1 := Nat.pos_of_ne_zero hr0
      omega
    · left
      have hclt : c.1 < m := Nat.lt_of_le_of_ne (Fin.le_last c) (Fin.val_ne_of_ne hc)
      simp only [Fin.lt_def, colIdx, Fin.val_rev, m] at hclt ⊢
      omega
  · by_cases hm0 : m = 0
    · let em0 : Fin 0 ≃ Fin m := finCongr hm0.symm
      rw [← Matrix.det_submatrix_equiv_self em0, Matrix.det_apply]
      simp
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      let em : Fin (d + 1) ≃ Fin m := finCongr hd.symm
      rw [← Matrix.det_submatrix_equiv_self em]
      let k' : Fin n := ⟨k.1 + 1, by omega⟩
      have hk'_gt : k < k' := by simp [Fin.lt_def, k']
      let e' : Fin (d + 1) ≃ Fin (n - k'.1) := finCongr (by simp [k', m] at hm hd ⊢; omega)
      have hcof_eq : (((M.submatrix rowIdx colIdx).submatrix
          (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove).submatrix em em) =
          (lowerLeftSubmatrix k' M).submatrix e' e' := by
        ext r c
        have hr0 : (em r).succ.1 ≠ 0 := Nat.succ_ne_zero (em r).1
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
          lowerLeftSubmatrix_apply, rowIdx, ite_eq_right hr0, colIdx, em, e', k']
        refine congrArg₂ M ?_ ?_
        · ext; simp; omega
        · ext; simp
      rw [hcof_eq, Matrix.det_submatrix_equiv_self e', ← lowerLeftMinor_def]
      exact hD k' hk'_gt

/-- Triangular decomposition of `minorBlockM i k hik M` at `(i, k)` whenever `submatrixBlockM`
admits a `K`-algebra specialization to `antiDiagOne` (Lemma 3.2). -/
theorem isTriangularEntry_minorBlockM {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i k : Fin n) (hik : i.rev < k)
    (hev : ∃ ev : A →ₐ[K] K, (submatrixBlockM i k hik M).map ev = antiDiagOne K (n - i.1)) :
    IsTriangularEntry K M (i, k) (minorBlockM i k hik M) := by
  have hi : i.1 < n := i.isLt
  have hk : k.1 < n := k.isLt
  have hik' : i.rev.1 < k.1 := hik
  simp only [Fin.val_rev] at hik'
  let m : ℕ := n - 1 - i.1
  have hm : m + 1 = n - i.1 := by omega
  let e : Fin (m + 1) ≃ Fin (n - i.1) := finCongr hm
  let rowIdx : Fin (m + 1) → Fin n := fun r ↦ ⟨i.1 + r.1, by omega⟩
  let colIdx : Fin (m + 1) → Fin n := fun c ↦ ⟨k.1 - i.rev.1 + c.1, by
    simp only [Fin.val_rev]; omega⟩
  have hsub : (submatrixBlockM i k hik M).submatrix e e = M.submatrix rowIdx colIdx := by
    ext r c
    simp only [Matrix.submatrix_apply, submatrixBlockM_apply, rowIdx, colIdx]
    refine congrArg₂ M ?_ ?_ <;> (ext; simp [e])
  rw [minorBlockM_def, ← Matrix.det_submatrix_equiv_self e, hsub]
  refine isTriangularEntry_of_submatrix_topRight M (i, k) rowIdx colIdx
    ⟨by ext; simp [rowIdx], by ext; simp [colIdx, Fin.val_rev, m]; omega⟩
    (fun r c hne ↦ ?_) ?_
  · rw [entryPrec_iff]
    by_cases hc : c = Fin.last m
    · right
      have hr : r ≠ 0 := fun hr0 ↦ hne (Prod.ext hr0 hc)
      refine ⟨by ext; simp [colIdx, hc, Fin.val_rev, m]; omega, ?_⟩
      simp only [Fin.lt_def, rowIdx]
      have hrpos : 0 < r.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr)
      omega
    · left
      have hclt : c.1 < m := Nat.lt_of_le_of_ne (Fin.le_last c) (Fin.val_ne_of_ne hc)
      simp only [Fin.lt_def, colIdx, Fin.val_rev, m] at hclt ⊢
      omega
  · obtain ⟨ev, hev_eq⟩ := hev
    refine cofactor_topRight_det_ne_zero_of_map_eq_antiDiagOne (M.submatrix rowIdx colIdx) ev ?_
    rw [← hsub]
    ext r c
    simp only [Matrix.map_apply, Matrix.submatrix_apply, antiDiagOne_apply]
    have hent := congrFun (congrFun hev_eq (e r)) (e c)
    simp only [Matrix.map_apply, antiDiagOne_apply] at hent
    rw [hent]
    congr 1
    refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext
      have hv := congrArg Fin.val h
      dsimp only [m] at hv
      simp only [Fin.val_rev, e, finCongr_apply, Fin.val_cast] at hv ⊢
      omega
    · subst h
      ext
      dsimp only [m]
      simp only [Fin.val_rev, e, finCongr_apply, Fin.val_cast]
      omega

/-- Triangular decomposition of `minorBlockN i k hik M` at `(i, k)` whenever `submatrixBlockN`
admits a `K`-algebra specialization to `antiDiagOne` (Lemma 3.4). -/
theorem isTriangularEntry_minorBlockN {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i k : Fin n) (hik : k < i.rev)
    (hev : ∃ ev : A →ₐ[K] K, (submatrixBlockN i k hik M).map ev = antiDiagOne K (k.1 + 1)) :
    IsTriangularEntry K M (i, k) (minorBlockN i k hik M) := by
  have hi : i.1 < n := i.isLt
  have hlt : k.1 < i.rev.1 := hik
  simp only [Fin.val_rev] at hlt
  let rowIdx : Fin (k.1 + 1) → Fin n := fun r ↦ ⟨i.1 + r.1, by omega⟩
  let colIdx : Fin (k.1 + 1) → Fin n := fun c ↦ ⟨c.1, by omega⟩
  have hsub : submatrixBlockN i k hik M = M.submatrix rowIdx colIdx := by
    ext r c
    exact submatrixBlockN_apply i k hik M r c
  rw [minorBlockN_def, hsub]
  refine isTriangularEntry_of_submatrix_topRight M (i, k) rowIdx colIdx
    ⟨by ext; simp [rowIdx], by ext; simp [colIdx]⟩
    (fun r c hne ↦ ?_) ?_
  · rw [entryPrec_iff]
    by_cases hc : c = Fin.last k.1
    · right
      have hr : r ≠ 0 := fun hr0 ↦ hne (Prod.ext hr0 hc)
      refine ⟨by ext; simp [colIdx, hc], ?_⟩
      simp only [Fin.lt_def, rowIdx]
      have hrpos : 0 < r.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr)
      omega
    · left
      have hclt : c.1 < k.1 := Nat.lt_of_le_of_ne (Fin.le_last c) (Fin.val_ne_of_ne hc)
      simp only [Fin.lt_def, colIdx]
      exact hclt
  · obtain ⟨ev, hev_eq⟩ := hev
    refine cofactor_topRight_det_ne_zero_of_map_eq_antiDiagOne (M.submatrix rowIdx colIdx) ev ?_
    rwa [← hsub]

end TriangularEntries

end Papers.arxiv_2405_07254.Matrix
