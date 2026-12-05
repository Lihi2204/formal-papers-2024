module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Irina A. Kogan, "Equi-affine
   minimal-degree moving frames for polynomial curves", arXiv:2402.06610 (v2),
   https://arxiv.org/abs/2402.06610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2402_06610.Defs
public import Papers.arxiv_2402_06610.SylvesterMatrix

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Outer Products, μ-Bases, and the Sylvester μ-Basis Theorem

Formalization of outer products (`def-outer`), `μ`-bases and syzygy modules (`def-mu`, `rem-mu`),
leading-vector linear independence and degree optimality of `μ`-bases, and the Sylvester
construction of degree-ordered `μ`-bases (`Appendix 6.4: thm-mu`, `[hhk2017]` Theorem 27) under
standard Lean axioms only.

## Main declarations

- `outerSubmatrix`, `outerProd`, `adjoinCol`: `(n - 1)`-ary polynomial outer product (`def-outer`)
  and adjoining a vector as column `0` (`det_adjoinCol_eq_vecDot_outerProd`).
- `syzSubmodule`, `IsMuBasis`, `IsNormalizedMuBasis`, `normalizeMuBasis`: syzygy module and
  `μ`-basis predicates (`def-mu`, `rem-mu`).
- `leadingVec`, `linearIndependent_leadingVec_of_isMuBasis`,
  `vecDeg_linearComb_eq_sup_of_isMuBasis`: column-wise leading-vector independence and
  degree-optimality of any `μ`-basis.
- `sylvesterMuIdx`, `sylvesterMuVec`, `sylvesterMuBasis`, `thm_mu`, `exists_normalized_muBasis`:
  explicit construction of a degree-ordered `μ`-basis from the Sylvester-type matrix (`thm-mu`).

## Source correspondence

Corresponds to `arXiv:2402.06610v2` (`arXiv-2024-07-11.tex`), `\label{def-outer}`,
`\label{def-mu}`, `\label{rem-mu}`, and Appendix 6.4 (`\label{ssect-mu}`, `\label{thm-mu}`).

-/

public section

namespace Papers.arxiv_2402_06610

open Polynomial Matrix

noncomputable section

section GenericOuterHelpers

private def outerSubmatrixGen {R : Type*} {n : ℕ} (u : Fin (n - 1) → Fin n → R)
    (i : Fin n) : Matrix (Fin (n - 1)) (Fin (n - 1)) R :=
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel i.pos)
  fun r j ↦ u j (e ((e.symm i).succAbove r))

private def outerProdGen {R : Type*} [CommRing R] {n : ℕ}
    (u : Fin (n - 1) → Fin n → R) : Fin n → R :=
  fun i ↦ (-1 : R) ^ i.1 * (outerSubmatrixGen u i).det

private def adjoinColGen {R : Type*} {n : ℕ} (v : Fin n → R)
    (u : Fin (n - 1) → Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i k ↦ if _ : k.1 = 0 then v i else u ⟨k.1 - 1, by have := k.2; omega⟩ i

private lemma adjoinColGen_zero {R : Type*} {n : ℕ} [NeZero n] (v : Fin n → R)
    (u : Fin (n - 1) → Fin n → R) (i : Fin n) :
    adjoinColGen v u i 0 = v i := by
  simp [adjoinColGen]

private lemma adjoinColGen_succ {R : Type*} {n : ℕ} (v : Fin n → R)
    (u : Fin (n - 1) → Fin n → R) (i : Fin n) (j : Fin (n - 1)) (hj : j.1 + 1 < n) :
    adjoinColGen v u i ⟨j.1 + 1, hj⟩ = u j i := by
  rw [adjoinColGen, dite_eq_right fun h ↦ absurd h (Nat.succ_ne_zero j.1)]
  congr 2

private lemma det_adjoinColGen_eq_dotProduct {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (v : Fin n → R) (u : Fin (n - 1) → Fin n → R) :
    (adjoinColGen v u).det = dotProduct v (outerProdGen u) := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel (NeZero.pos n))
  let A : Matrix (Fin ((n - 1) + 1)) (Fin ((n - 1) + 1)) R := (adjoinColGen v u).submatrix e e
  have hdet : (adjoinColGen v u).det = A.det := (Matrix.det_submatrix_equiv_self e _).symm
  rw [hdet, Matrix.det_succ_column_zero A, dotProduct, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he0 : e 0 = (0 : Fin n) := Fin.ext rfl
  have hei : (e.symm i : ℕ) = i.1 := rfl
  have hA0 : A (e.symm i) 0 = v i := by
    simp [A, Matrix.submatrix_apply, he0, adjoinColGen_zero]
  have hsub : A.submatrix (e.symm i).succAbove Fin.succ = outerSubmatrixGen u i := by
    funext r j
    have hj : (e j.succ).1 = j.1 + 1 := rfl
    have hsucc_lt : j.1 + 1 < n := (e j.succ).2
    have hfin : e j.succ = ⟨j.1 + 1, hsucc_lt⟩ := Fin.ext hj
    simp only [A, Matrix.submatrix_apply, hfin, adjoinColGen_succ, outerSubmatrixGen]
    rfl
  rw [hei, hA0, hsub]
  dsimp [outerProdGen]
  ring

private lemma map_outerProdGen {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (u : Fin (n - 1) → Fin n → R) (i : Fin n) :
    f (outerProdGen u i) = outerProdGen (fun j r ↦ f (u j r)) i := by
  simp only [outerProdGen, map_mul, map_pow, map_neg, map_one]
  congr 1
  change f (outerSubmatrixGen u i).det = (f.mapMatrix (outerSubmatrixGen u i)).det
  exact RingHom.map_det f (outerSubmatrixGen u i)

end GenericOuterHelpers

section OuterProduct

variable {K : Type*} [Field K]

/-- Submatrix `U_{\hat{i}}` of size `(n - 1) × (n - 1)` formed by deleting row `i` from the
`n × (n - 1)` matrix with columns `u 0, ..., u (n - 2)` (`def-outer`). -/
def outerSubmatrix {n : ℕ} (u : Fin (n - 1) → Fin n → K[X]) (i : Fin n) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) K[X] :=
  outerSubmatrixGen u i

theorem outerSubmatrix_def {n : ℕ} (u : Fin (n - 1) → Fin n → K[X]) (i : Fin n) :
    outerSubmatrix u i =
      let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel i.pos)
      fun r j ↦ u j (e ((e.symm i).succAbove r)) := by
  unfold outerSubmatrix outerSubmatrixGen
  rfl

@[simp]
lemma outerSubmatrix_apply {n : ℕ} (u : Fin (n - 1) → Fin n → K[X]) (i : Fin n)
    (r j : Fin (n - 1)) :
    outerSubmatrix u i r j =
      u j (finCongr (Nat.sub_add_cancel i.pos)
        (((finCongr (Nat.sub_add_cancel i.pos)).symm i).succAbove r)) := by
  rw [outerSubmatrix_def]

/-- Outer product `u_0 ∧ ⋯ ∧ u_{n-2}` of an `(n - 1)`-tuple of polynomial vectors (`def-outer`). -/
def outerProd {n : ℕ} (u : Fin (n - 1) → Fin n → K[X]) : Fin n → K[X] :=
  outerProdGen u

theorem outerProd_def {n : ℕ} (u : Fin (n - 1) → Fin n → K[X]) :
    outerProd u = fun i ↦ (-1 : K[X]) ^ i.1 * (outerSubmatrix u i).det := by
  unfold outerProd outerProdGen outerSubmatrix
  rfl

@[simp]
lemma outerProd_apply {n : ℕ} (u : Fin (n - 1) → Fin n → K[X]) (i : Fin n) :
    outerProd u i = (-1 : K[X]) ^ i.1 * (outerSubmatrix u i).det := by
  rw [outerProd_def]

/-- Square `n × n` matrix `[v, u_0, ..., u_{n-2}]` obtained by adjoining `v` as column `0`. -/
def adjoinCol {n : ℕ} (v : Fin n → K[X]) (u : Fin (n - 1) → Fin n → K[X]) :
    Matrix (Fin n) (Fin n) K[X] :=
  adjoinColGen v u

theorem adjoinCol_def {n : ℕ} (v : Fin n → K[X]) (u : Fin (n - 1) → Fin n → K[X]) :
    adjoinCol v u = fun i k ↦
      if _ : k.1 = 0 then v i else u ⟨k.1 - 1, by have := k.2; omega⟩ i := by
  unfold adjoinCol adjoinColGen
  rfl

@[simp]
lemma adjoinCol_zero {n : ℕ} [NeZero n] (v : Fin n → K[X]) (u : Fin (n - 1) → Fin n → K[X])
    (i : Fin n) : adjoinCol v u i 0 = v i :=
  adjoinColGen_zero v u i

@[simp]
lemma adjoinCol_succ {n : ℕ} (v : Fin n → K[X]) (u : Fin (n - 1) → Fin n → K[X])
    (i : Fin n) (j : Fin (n - 1)) (hj : j.1 + 1 < n) :
    adjoinCol v u i ⟨j.1 + 1, hj⟩ = u j i :=
  adjoinColGen_succ v u i j hj

lemma adjoinCol_col_zero {n : ℕ} [NeZero n] (v : Fin n → K[X])
    (u : Fin (n - 1) → Fin n → K[X]) :
    (fun i ↦ adjoinCol v u i 0) = v :=
  funext fun i ↦ adjoinCol_zero v u i

lemma adjoinCol_col_succ {n : ℕ} (v : Fin n → K[X])
    (u : Fin (n - 1) → Fin n → K[X]) (j : Fin (n - 1)) (hj : j.1 + 1 < n) :
    (fun i ↦ adjoinCol v u i ⟨j.1 + 1, hj⟩) = u j :=
  funext fun i ↦ adjoinCol_succ v u i j hj

theorem det_adjoinCol_eq_vecDot_outerProd {n : ℕ} [NeZero n] (v : Fin n → K[X])
    (u : Fin (n - 1) → Fin n → K[X]) :
    (adjoinCol v u).det = vecDot v (outerProd u) := by
  rw [vecDot_def]
  exact det_adjoinColGen_eq_dotProduct v u

theorem vecDot_outerProd_self_eq_zero {n : ℕ} (u : Fin (n - 1) → Fin n → K[X])
    (k : Fin (n - 1)) :
    vecDot (u k) (outerProd u) = 0 := by
  have : NeZero n := ⟨by have := k.2; omega⟩
  rw [← det_adjoinCol_eq_vecDot_outerProd]
  have hk : k.1 + 1 < n := by have := k.2; have := NeZero.pos n; omega
  have hne : (0 : Fin n) ≠ ⟨k.1 + 1, hk⟩ := fun h ↦
    Nat.succ_ne_zero k.1 (congrArg Fin.val h).symm
  refine Matrix.det_zero_of_column_eq hne fun i ↦ ?_
  rw [adjoinCol_zero, adjoinCol_succ]

theorem vecDot_outerProd_self_left_eq_zero {n : ℕ} (u : Fin (n - 1) → Fin n → K[X])
    (k : Fin (n - 1)) :
    vecDot (outerProd u) (u k) = 0 := by
  rw [vecDot_comm]
  exact vecDot_outerProd_self_eq_zero u k

private lemma natDegree_neg_one_pow_mul (p : K[X]) (k : ℕ) :
    ((-1 : K[X]) ^ k * p).natDegree = p.natDegree := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (-1 : K[X]) ^ (m + m) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [h1, one_mul]
  · have h1 : (-1 : K[X]) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [h1, neg_one_mul, natDegree_neg]

private lemma natDegree_sign_zsmul_le {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : K[X]) :
    (Equiv.Perm.sign σ • p).natDegree ≤ p.natDegree := by
  rw [Units.smul_def, zsmul_eq_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma natDegree_outerSubmatrix_le {n : ℕ} (u : Fin (n - 1) → Fin n → K[X])
    (i : Fin n) (r j : Fin (n - 1)) :
    (outerSubmatrix u i r j).natDegree ≤ vecDeg (u j) := by
  rw [outerSubmatrix_apply]
  exact natDegree_le_vecDeg (u j) _

theorem vecDeg_outerProd_le {n : ℕ} (u : Fin (n - 1) → Fin n → K[X]) :
    vecDeg (outerProd u) ≤ ∑ j : Fin (n - 1), vecDeg (u j) := by
  rw [vecDeg_le_iff]
  intro i
  rw [outerProd_apply, natDegree_neg_one_pow_mul, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine le_trans (natDegree_sign_zsmul_le σ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  exact Finset.sum_le_sum fun j _ ↦ natDegree_outerSubmatrix_le u i (σ j) j

lemma outerProd_update_smul {n : ℕ} (u : Fin (n - 1) → Fin n → K[X]) (k : Fin (n - 1))
    (p : K[X]) :
    outerProd (Function.update u k (p • u k)) = p • outerProd u := by
  funext i
  simp only [outerProd_apply, Pi.smul_apply, smul_eq_mul]
  have hmat : outerSubmatrix (Function.update u k (p • u k)) i =
      (outerSubmatrix u i).updateCol k (p • fun r ↦ outerSubmatrix u i r k) := by
    refine Matrix.ext fun r j ↦ ?_
    rw [outerSubmatrix_apply, Matrix.updateCol_apply]
    by_cases hj : j = k
    · subst hj
      rw [ite_eq_left rfl, Function.update_self]
      simp only [Pi.smul_apply, outerSubmatrix_apply]
    · rw [ite_eq_right hj, Function.update_of_ne hj, outerSubmatrix_apply]
  have hdet : (outerSubmatrix (Function.update u k (p • u k)) i).det =
      p * (outerSubmatrix u i).det := by
    rw [hmat, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
  rw [hdet]
  ring

lemma outerProd_scale_col {n : ℕ} (u : Fin (n - 1) → Fin n → K[X]) (k : Fin (n - 1))
    (c : K) :
    outerProd (Function.update u k (c • u k)) = fun i ↦ C c * outerProd u i := by
  have hsmul : (c • u k : Fin n → K[X]) = C c • u k := by
    funext i
    simp [Polynomial.smul_eq_C_mul]
  rw [hsmul, outerProd_update_smul]
  funext i
  simp

lemma outerProd_smul_last {n : ℕ} (hn : 1 < n) (u : Fin (n - 1) → Fin n → K[X]) (c : K) :
    outerProd (Function.update u ⟨n - 2, by omega⟩ (c • u ⟨n - 2, by omega⟩)) =
      fun i ↦ C c * outerProd u i :=
  outerProd_scale_col u ⟨n - 2, by omega⟩ c

lemma outerProd_update_add_sum {n : ℕ} (u : Fin (n - 1) → Fin n → K[X]) (j₀ : Fin (n - 1))
    (f : Fin (n - 1) → K[X]) :
    outerProd (Function.update u j₀
      (u j₀ + ∑ j ∈ Finset.univ.erase j₀, f j • u j)) = outerProd u := by
  funext i
  simp only [outerProd_apply]
  congr 1
  let c : Fin (n - 1) → K[X] := fun j ↦ if j = j₀ then 1 else f j
  have hsum_col : (fun r ↦ (u j₀ + ∑ j ∈ Finset.univ.erase j₀, f j • u j)
      (finCongr (Nat.sub_add_cancel i.pos)
        (((finCongr (Nat.sub_add_cancel i.pos)).symm i).succAbove r))) =
      fun r ↦ ∑ j : Fin (n - 1), c j • outerSubmatrix u i r j := by
    funext r
    rw [Pi.add_apply, Finset.sum_apply]
    have h1 : c j₀ • outerSubmatrix u i r j₀ =
        u j₀ (finCongr (Nat.sub_add_cancel i.pos)
          (((finCongr (Nat.sub_add_cancel i.pos)).symm i).succAbove r)) := by
      simp [c, outerSubmatrix_apply]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c j • outerSubmatrix u i r j)
      (Finset.mem_univ j₀), h1]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    simp [c, hne, outerSubmatrix_apply]
  have hmat : outerSubmatrix
      (Function.update u j₀ (u j₀ + ∑ j ∈ Finset.univ.erase j₀, f j • u j)) i =
      (outerSubmatrix u i).updateCol j₀
        (fun r ↦ ∑ j : Fin (n - 1), c j • outerSubmatrix u i r j) := by
    funext r j
    rw [Matrix.updateCol_apply]
    by_cases hj : j = j₀
    · subst hj
      rw [ite_eq_left rfl, outerSubmatrix_apply, Function.update_self]
      exact congrFun hsum_col r
    · rw [ite_eq_right hj, outerSubmatrix_apply, Function.update_of_ne hj, outerSubmatrix_apply]
  rw [hmat, Matrix.det_updateCol_sum]
  simp [c]

lemma outerProd_eq_zero_of_col_eq_zero {n : ℕ} (u : Fin (n - 1) → Fin n → K[X])
    {k : Fin (n - 1)} (hk : u k = 0) :
    outerProd u = 0 := by
  funext i
  rw [outerProd_apply, Pi.zero_apply]
  have hdet : (outerSubmatrix u i).det = 0 := by
    refine Matrix.det_eq_zero_of_column_eq_zero k fun r ↦ ?_
    rw [outerSubmatrix_apply, hk, Pi.zero_apply]
  rw [hdet, mul_zero]

theorem matDeg_adjoinCol {n : ℕ} [NeZero n] (v : Fin n → K[X])
    (u : Fin (n - 1) → Fin n → K[X]) :
    matDeg (adjoinCol v u) = vecDeg v + ∑ j : Fin (n - 1), vecDeg (u j) := by
  rw [matDeg_def]
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel (NeZero.pos n))
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  congr 1

end OuterProduct

section MuBasisAndSyzygy

variable {K : Type*} [Field K]

private lemma vecDot_add_right {n : ℕ} (w a b : Fin n → K[X]) :
    vecDot w (a + b) = vecDot w a + vecDot w b := by
  simp only [vecDot_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma vecDot_zero_right {n : ℕ} (w : Fin n → K[X]) :
    vecDot w 0 = 0 := by
  simp only [vecDot_def, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private lemma vecDot_smul_right {n : ℕ} (w : Fin n → K[X]) (p : K[X]) (a : Fin n → K[X]) :
    vecDot w (p • a) = p * vecDot w a := by
  simp only [vecDot_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma vecDot_C_smul_right {n : ℕ} (w : Fin n → K[X]) (c : K) (a : Fin n → K[X]) :
    vecDot w (fun i ↦ C c * a i) = C c * vecDot w a :=
  vecDot_smul_right w (C c) a

/-- Syzygy `K[t]`-submodule `{ h ∈ K[t]^n | ⟨w, h⟩ = 0 }` (`rem-mu`). -/
def syzSubmodule {n : ℕ} (w : Fin n → K[X]) : Submodule K[X] (Fin n → K[X]) where
  carrier := { h : Fin n → K[X] | vecDot w h = 0 }
  add_mem' ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [vecDot_add_right, ha, hb, add_zero]
  zero_mem' := vecDot_zero_right w
  smul_mem' p _ ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    rw [vecDot_smul_right, ha, mul_zero]

@[simp]
lemma mem_syzSubmodule {n : ℕ} (w h : Fin n → K[X]) :
    h ∈ syzSubmodule w ↔ vecDot w h = 0 :=
  Iff.rfl

/-- An `(n - 1)`-tuple `u` is a `μ`-basis of `w : Fin n → K[X]` (`def-mu`) if `1 < n`,
`vecGcd w = 1`, `∑ j, vecDeg (u j) = vecDeg w`, and `outerProd u = lam • w` for some
nonzero scalar `lam ∈ K`. -/
def IsMuBasis {n : ℕ} (w : Fin n → K[X]) (u : Fin (n - 1) → Fin n → K[X]) : Prop :=
  1 < n ∧ vecGcd w = 1 ∧ (∑ j : Fin (n - 1), vecDeg (u j) = vecDeg w) ∧
    ∃ lam : K, lam ≠ 0 ∧ outerProd u = fun i ↦ C lam * w i

theorem isMuBasis_def {n : ℕ} (w : Fin n → K[X]) (u : Fin (n - 1) → Fin n → K[X]) :
    IsMuBasis w u ↔
      1 < n ∧ vecGcd w = 1 ∧ (∑ j : Fin (n - 1), vecDeg (u j) = vecDeg w) ∧
        ∃ lam : K, lam ≠ 0 ∧ outerProd u = fun i ↦ C lam * w i := Iff.rfl

lemma IsMuBasis.one_lt {n : ℕ} {w : Fin n → K[X]} {u : Fin (n - 1) → Fin n → K[X]}
    (hu : IsMuBasis w u) : 1 < n :=
  ((isMuBasis_def w u).mp hu).1

lemma IsMuBasis.vecGcd_eq_one {n : ℕ} {w : Fin n → K[X]} {u : Fin (n - 1) → Fin n → K[X]}
    (hu : IsMuBasis w u) : vecGcd w = 1 :=
  ((isMuBasis_def w u).mp hu).2.1

lemma IsMuBasis.sum_vecDeg {n : ℕ} {w : Fin n → K[X]} {u : Fin (n - 1) → Fin n → K[X]}
    (hu : IsMuBasis w u) : ∑ j : Fin (n - 1), vecDeg (u j) = vecDeg w :=
  ((isMuBasis_def w u).mp hu).2.2.1

lemma IsMuBasis.exists_outerProd_eq {n : ℕ} {w : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hu : IsMuBasis w u) :
    ∃ lam : K, lam ≠ 0 ∧ outerProd u = fun i ↦ C lam * w i :=
  ((isMuBasis_def w u).mp hu).2.2.2

/-- An `(n - 1)`-tuple `u` is a normalized `μ`-basis of `w` (`def-mu`) if `IsMuBasis w u`
with `lam = 1`, i.e., `outerProd u = w`. -/
def IsNormalizedMuBasis {n : ℕ} (w : Fin n → K[X])
    (u : Fin (n - 1) → Fin n → K[X]) : Prop :=
  1 < n ∧ vecGcd w = 1 ∧ (∑ j : Fin (n - 1), vecDeg (u j) = vecDeg w) ∧ outerProd u = w

theorem isNormalizedMuBasis_def {n : ℕ} (w : Fin n → K[X])
    (u : Fin (n - 1) → Fin n → K[X]) :
    IsNormalizedMuBasis w u ↔
      1 < n ∧ vecGcd w = 1 ∧ (∑ j : Fin (n - 1), vecDeg (u j) = vecDeg w) ∧
        outerProd u = w := Iff.rfl

lemma IsNormalizedMuBasis.isMuBasis {n : ℕ} {w : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hu : IsNormalizedMuBasis w u) :
    IsMuBasis w u := by
  rw [isNormalizedMuBasis_def] at hu
  rw [isMuBasis_def]
  exact ⟨hu.1, hu.2.1, hu.2.2.1, 1, one_ne_zero, by simp [hu.2.2.2]⟩

private lemma vecDeg_C_smul {n : ℕ} {c : K} (hc : c ≠ 0) (v : Fin n → K[X]) :
    vecDeg (c • v) = vecDeg v := by
  simp only [vecDeg_def, Pi.smul_apply, Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hc]

/-- Normalization of a `μ`-basis `u` by scaling its last element by `lam⁻¹` (`def-mu`). -/
def normalizeMuBasis {n : ℕ} {w : Fin n → K[X]} {u : Fin (n - 1) → Fin n → K[X]}
    (hu : IsMuBasis w u) : Fin (n - 1) → Fin n → K[X] :=
  Function.update u ⟨n - 2, by have := hu.one_lt; omega⟩
    ((Classical.choose hu.exists_outerProd_eq)⁻¹ • u ⟨n - 2, by have := hu.one_lt; omega⟩)

theorem normalizeMuBasis_def {n : ℕ} {w : Fin n → K[X]} {u : Fin (n - 1) → Fin n → K[X]}
    (hu : IsMuBasis w u) :
    normalizeMuBasis hu =
      Function.update u ⟨n - 2, by have := hu.one_lt; omega⟩
        ((Classical.choose hu.exists_outerProd_eq)⁻¹ •
          u ⟨n - 2, by have := hu.one_lt; omega⟩) := by
  unfold normalizeMuBasis
  rfl

lemma vecDeg_normalizeMuBasis {n : ℕ} {w : Fin n → K[X]} {u : Fin (n - 1) → Fin n → K[X]}
    (hu : IsMuBasis w u) (j : Fin (n - 1)) :
    vecDeg (normalizeMuBasis hu j) = vecDeg (u j) := by
  rw [normalizeMuBasis_def]
  have hlam : Classical.choose hu.exists_outerProd_eq ≠ 0 :=
    (Classical.choose_spec hu.exists_outerProd_eq).1
  by_cases hj : j = ⟨n - 2, by have := hu.one_lt; omega⟩
  · subst hj
    rw [Function.update_self, vecDeg_C_smul (inv_ne_zero hlam)]
  · rw [Function.update_of_ne hj]

theorem isNormalizedMuBasis_normalizeMuBasis {n : ℕ} {w : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hu : IsMuBasis w u) :
    IsNormalizedMuBasis w (normalizeMuBasis hu) := by
  have hspec := Classical.choose_spec hu.exists_outerProd_eq
  have hlam : Classical.choose hu.exists_outerProd_eq ≠ 0 := hspec.1
  have houter : outerProd u = fun i ↦ C (Classical.choose hu.exists_outerProd_eq) * w i := hspec.2
  rw [isNormalizedMuBasis_def]
  refine ⟨hu.one_lt, hu.vecGcd_eq_one, ?_, ?_⟩
  · simp only [vecDeg_normalizeMuBasis]
    exact hu.sum_vecDeg
  · rw [normalizeMuBasis_def, outerProd_smul_last hu.one_lt]
    funext i
    rw [congrFun houter i, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hlam, C_1, one_mul]

/-- Every element of a `μ`-basis of `w` belongs to `syzSubmodule w` (`rem-mu`). -/
theorem mem_syzSubmodule_of_isMuBasis {n : ℕ} {w : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hu : IsMuBasis w u) (j : Fin (n - 1)) :
    u j ∈ syzSubmodule w := by
  rcases hu.exists_outerProd_eq with ⟨lam, hlam, houter⟩
  rw [mem_syzSubmodule, vecDot_comm]
  have hzero : vecDot (u j) (outerProd u) = 0 := vecDot_outerProd_self_eq_zero u j
  rw [houter, vecDot_C_smul_right] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (Polynomial.C_ne_zero.mpr hlam)

/-- Leading coefficient vector of `p : Fin n → K[X]` at degree `vecDeg p`. -/
def leadingVec {n : ℕ} (p : Fin n → K[X]) : Fin n → K :=
  fun i ↦ (p i).coeff (vecDeg p)

theorem leadingVec_def {n : ℕ} (p : Fin n → K[X]) :
    leadingVec p = fun i ↦ (p i).coeff (vecDeg p) := by
  unfold leadingVec
  rfl

@[simp]
lemma leadingVec_apply {n : ℕ} (p : Fin n → K[X]) (i : Fin n) :
    leadingVec p i = (p i).coeff (vecDeg p) := by
  rw [leadingVec_def]

private lemma outerProd_ne_zero_of_isMuBasis {n : ℕ} {w : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hu : IsMuBasis w u) :
    outerProd u ≠ 0 := by
  rcases hu.exists_outerProd_eq with ⟨lam, hlam, houter⟩
  intro h0
  rw [h0] at houter
  have hw : w = 0 := by
    funext i
    have hCi := congrFun houter i
    simp only [Pi.zero_apply] at hCi
    exact (mul_eq_zero.mp hCi.symm).resolve_left (Polynomial.C_ne_zero.mpr hlam)
  exact zero_ne_one (((vecGcd_eq_zero_iff w).mpr hw).symm.trans hu.vecGcd_eq_one)

/-- The leading vectors of any `μ`-basis are `K`-linearly independent. -/
theorem linearIndependent_leadingVec_of_isMuBasis {n : ℕ} {w : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hu : IsMuBasis w u) :
    LinearIndependent K (fun j ↦ leadingVec (u j)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j_ex
  by_contra hcj
  let S : Finset (Fin (n - 1)) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hS : S.Nonempty := ⟨j_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ j_ex, hcj⟩⟩
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image S (fun j ↦ vecDeg (u j)) hS
  have hc₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
  let d₀ : ℕ := vecDeg (u j₀)
  let f : Fin (n - 1) → K[X] := fun j ↦ C (c j / c j₀) * X ^ (d₀ - vecDeg (u j))
  let u' : Fin (n - 1) → Fin n → K[X] :=
    Function.update u j₀ (u j₀ + ∑ j ∈ Finset.univ.erase j₀, f j • u j)
  have houter' : outerProd u' = outerProd u := outerProd_update_add_sum u j₀ f
  have hcoeff_d₀ : ∀ i : Fin n, (u' j₀ i).coeff d₀ = 0 := by
    intro i
    have hu'j₀ : u' j₀ = u j₀ + ∑ j ∈ Finset.univ.erase j₀, f j • u j := by simp [u']
    rw [hu'j₀, Pi.add_apply, coeff_add, Finset.sum_apply, Polynomial.finsetSum_coeff]
    have hsum_eq : ∑ j ∈ Finset.univ.erase j₀, ((f j • u j) i).coeff d₀ =
        ∑ j ∈ Finset.univ.erase j₀, (c j / c j₀) * leadingVec (u j) i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (f j * u j i).coeff d₀ = _
      by_cases hcj0 : c j = 0
      · simp [f, hcj0]
      · have hle : vecDeg (u j) ≤ d₀ := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj0⟩)
        have hsub_le : d₀ - vecDeg (u j) ≤ d₀ := Nat.sub_le d₀ _
        have hmul : f j * u j i = C (c j / c j₀) * (u j i * X ^ (d₀ - vecDeg (u j))) := by
          dsimp [f]; ring
        rw [hmul, coeff_C_mul, Polynomial.coeff_mul_X_pow', ite_eq_left hsub_le,
          show d₀ - (d₀ - vecDeg (u j)) = vecDeg (u j) by omega, leadingVec_apply]
    rw [hsum_eq]
    have htot := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      leadingVec_apply] at htot
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c j * (u j i).coeff (vecDeg (u j)))
      (Finset.mem_univ j₀)] at htot
    have hsum_c : ∑ j ∈ Finset.univ.erase j₀, c j * (u j i).coeff (vecDeg (u j)) =
        -(c j₀ * (u j₀ i).coeff d₀) := eq_neg_of_add_eq_zero_right htot
    calc
      (u j₀ i).coeff d₀ + ∑ j ∈ Finset.univ.erase j₀, (c j / c j₀) * leadingVec (u j) i
          = (u j₀ i).coeff d₀ + (c j₀)⁻¹ *
              ∑ j ∈ Finset.univ.erase j₀, c j * (u j i).coeff (vecDeg (u j)) := by
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [div_eq_mul_inv, leadingVec_apply]; ring
      _ = (u j₀ i).coeff d₀ + (c j₀)⁻¹ * (-(c j₀ * (u j₀ i).coeff d₀)) := by rw [hsum_c]
      _ = 0 := by rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hc₀, one_mul, add_neg_cancel]
  have hdeg_le_d₀ : ∀ i : Fin n, (u' j₀ i).natDegree ≤ d₀ := by
    intro i
    have hu'j₀ : u' j₀ = u j₀ + ∑ j ∈ Finset.univ.erase j₀, f j • u j := by simp [u']
    rw [hu'j₀, Pi.add_apply, Finset.sum_apply]
    refine le_trans (natDegree_add_le _ _) (max_le (natDegree_le_vecDeg (u j₀) i) ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    change (f j * u j i).natDegree ≤ d₀
    by_cases hcj0 : c j = 0
    · simp [f, hcj0]
    · have hle : vecDeg (u j) ≤ d₀ := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj0⟩)
      refine le_trans natDegree_mul_le ?_
      have hfdeg : (f j).natDegree ≤ d₀ - vecDeg (u j) := by
        dsimp [f]
        refine le_trans natDegree_mul_le ?_
        rw [natDegree_C, zero_add]
        exact natDegree_X_pow_le _
      have hudeg : (u j i).natDegree ≤ vecDeg (u j) := natDegree_le_vecDeg (u j) i
      omega
  by_cases hd₀ : d₀ = 0
  · have hu'0 : u' j₀ = 0 := by
      funext i
      have hnat0 : (u' j₀ i).natDegree = 0 := Nat.le_zero.mp (hd₀ ▸ hdeg_le_d₀ i)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hnat0, ← hd₀, hcoeff_d₀ i, C_0, Pi.zero_apply]
    exact outerProd_ne_zero_of_isMuBasis hu (houter' ▸ outerProd_eq_zero_of_col_eq_zero u' hu'0)
  · have hpos : 0 < d₀ := Nat.pos_of_ne_zero hd₀
    have hlt_d₀ : vecDeg (u' j₀) < d₀ := by
      rw [vecDeg_def, Finset.sup_lt_iff hpos]
      intro i _
      by_cases hi0 : u' j₀ i = 0
      · simpa [hi0]
      · have hne : (u' j₀ i).natDegree ≠ d₀ := fun heq ↦
          Polynomial.leadingCoeff_ne_zero.mpr hi0
            (by rw [Polynomial.leadingCoeff, heq]; exact hcoeff_d₀ i)
        exact Nat.lt_of_le_of_ne (hdeg_le_d₀ i) hne
    have hsum_lt : ∑ j : Fin (n - 1), vecDeg (u' j) < ∑ j : Fin (n - 1), vecDeg (u j) := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, hlt_d₀⟩
      by_cases hj : j = j₀
      · subst hj; exact le_of_lt hlt_d₀
      · dsimp [u']; rw [Function.update_of_ne hj]
    have hdeg_outer : vecDeg (outerProd u') = vecDeg w := by
      rcases hu.exists_outerProd_eq with ⟨lam, hlam, houter⟩
      have hsm : (fun i ↦ C lam * w i) = lam • w := by
        funext i; exact (Polynomial.smul_eq_C_mul lam).symm
      rw [houter', houter, hsm, vecDeg_C_smul hlam w]
    have hle := vecDeg_outerProd_le u'
    rw [hdeg_outer, ← hu.sum_vecDeg] at hle
    omega

private lemma coeff_mul_add_of_natDegree_le (p q : K[X]) {d₁ d₂ : ℕ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    (p * q).coeff (d₁ + d₂) = p.coeff d₁ * q.coeff d₂ := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
  · intro ab hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases h1 : d₁ < ab.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : d₂ < ab.2 := by
        by_contra hle2
        exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · simp

private lemma coeff_sum_linearComb_top {n : ℕ} {w : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hu : IsMuBasis w u) (f : Fin (n - 1) → K[X]) {M : ℕ}
    (hM_le : ∀ k : Fin (n - 1), f k ≠ 0 → (f k).natDegree + vecDeg (u k) ≤ M)
    (hM_eq : ∃ k₀ : Fin (n - 1), f k₀ ≠ 0 ∧ (f k₀).natDegree + vecDeg (u k₀) = M) :
    (fun i : Fin n ↦ ((∑ k : Fin (n - 1), f k • u k) i).coeff M) ≠ 0 := by
  classical
  intro hzero
  let T : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun k ↦ f k ≠ 0 ∧ (f k).natDegree + vecDeg (u k) = M
  have hvec : (∑ k ∈ T, (f k).leadingCoeff • leadingVec (u k)) = 0 := by
    funext i
    have hi := congrFun hzero i
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Polynomial.finsetSum_coeff] at hi ⊢
    rw [← hi]
    have hterm : ∀ k : Fin (n - 1), (f k * u k i).coeff M =
        if k ∈ T then (f k).leadingCoeff * leadingVec (u k) i else 0 := by
      intro k
      by_cases hkT : k ∈ T
      · have hkT' := Finset.mem_filter.mp hkT
        rw [ite_eq_left hkT, ← hkT'.2.2,
          coeff_mul_add_of_natDegree_le (f k) (u k i) le_rfl (natDegree_le_vecDeg (u k) i),
          Polynomial.leadingCoeff, leadingVec_apply]
      · rw [ite_eq_right hkT]
        by_cases hfk0 : f k = 0
        · simp [hfk0]
        · have hneM : (f k).natDegree + vecDeg (u k) ≠ M := fun h ↦
            hkT (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hfk0, h⟩)
          have hleM : (f k).natDegree + vecDeg (u k) ≤ M := hM_le k hfk0
          have hltM : (f k * u k i).natDegree < M := by
            refine lt_of_le_of_lt natDegree_mul_le ?_
            have hudeg : (u k i).natDegree ≤ vecDeg (u k) := natDegree_le_vecDeg (u k) i
            omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hltM
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  have hli := linearIndependent_leadingVec_of_isMuBasis hu
  let g : Fin (n - 1) → K := fun k ↦ if k ∈ T then (f k).leadingCoeff else 0
  have hsum_g : ∑ k : Fin (n - 1), g k • leadingVec (u k) = 0 := by
    rw [← hvec]
    simp only [g, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
  rcases hM_eq with ⟨k₀, hk₀_ne, hk₀_eq⟩
  have hk₀T : k₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀_ne, hk₀_eq⟩
  have hg0 : g k₀ = 0 := (Fintype.linearIndependent_iff.mp hli) g hsum_g k₀
  dsimp [g] at hg0
  rw [ite_eq_left hk₀T] at hg0
  exact Polynomial.leadingCoeff_ne_zero.mpr hk₀_ne hg0

private lemma unbotD_degree_add_ne_zero {p : K[X]} (hp : p ≠ 0) (d : ℕ) :
    (p.degree + (d : WithBot ℕ)).unbotD 0 = p.natDegree + d := by
  rw [Polynomial.degree_eq_natDegree hp, ← Nat.cast_add, Nat.cast_withBot, WithBot.unbotD_coe]

/-- Degree optimality for any `μ`-basis (`vecDeg` of any `K[t]`-linear combination equals the
maximum of `(f k).natDegree + vecDeg (u k)` over nonzero coefficients `f k ≠ 0`). -/
theorem vecDeg_linearComb_eq_sup_of_isMuBasis {n : ℕ} {w : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hu : IsMuBasis w u) (f : Fin (n - 1) → K[X]) :
    vecDeg (∑ k : Fin (n - 1), f k • u k) =
      Finset.univ.sup fun k ↦ ((f k).degree + (vecDeg (u k) : WithBot ℕ)).unbotD 0 := by
  classical
  by_cases hne : ∃ k : Fin (n - 1), f k ≠ 0
  · let S : Finset (Fin (n - 1)) := Finset.univ.filter fun k ↦ f k ≠ 0
    have hS : S.Nonempty := by
      rcases hne with ⟨k, hk⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let M : ℕ := S.sup fun k ↦ (f k).natDegree + vecDeg (u k)
    have hM_le : ∀ k : Fin (n - 1), f k ≠ 0 → (f k).natDegree + vecDeg (u k) ≤ M := fun k hk ↦
      Finset.le_sup (f := fun k ↦ (f k).natDegree + vecDeg (u k))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_sup S hS
      (fun k ↦ (f k).natDegree + vecDeg (u k))
    have hsup_eq :
        (Finset.univ.sup fun k ↦ ((f k).degree + (vecDeg (u k) : WithBot ℕ)).unbotD 0) = M := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun k _ ↦ ?_
        by_cases hk0 : f k = 0
        · simp [hk0]
        · rw [unbotD_degree_add_ne_zero hk0]; exact hM_le k hk0
      · dsimp [M]
        rw [hk₀_eq]
        have hk0 : f k₀ ≠ 0 := (Finset.mem_filter.mp hk₀).2
        have hle := Finset.le_sup (s := Finset.univ)
          (f := fun k ↦ ((f k).degree + (vecDeg (u k) : WithBot ℕ)).unbotD 0)
          (Finset.mem_univ k₀)
        simpa [unbotD_degree_add_ne_zero hk0] using hle
    rw [hsup_eq]
    refine le_antisymm ?_ ?_
    · rw [vecDeg_le_iff]
      intro i
      rw [Finset.sum_apply]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
      change (f k * u k i).natDegree ≤ M
      by_cases hk0 : f k = 0
      · simp [hk0]
      · have hleM : (f k).natDegree + vecDeg (u k) ≤ M := hM_le k hk0
        refine le_trans natDegree_mul_le ?_
        have hudeg : (u k i).natDegree ≤ vecDeg (u k) := natDegree_le_vecDeg (u k) i
        omega
    · have hnonzero := coeff_sum_linearComb_top hu f hM_le
        ⟨k₀, (Finset.mem_filter.mp hk₀).2, hk₀_eq.symm⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hnonzero
      exact le_trans (Polynomial.le_natDegree_of_ne_zero hi)
        (natDegree_le_vecDeg (∑ k : Fin (n - 1), f k • u k) i)
  · push Not at hne
    have hzero : (∑ k : Fin (n - 1), f k • u k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hne k, zero_smul]
    rw [hzero, vecDeg_zero]
    symm
    apply Nat.le_zero.mp
    refine Finset.sup_le fun k _ ↦ ?_
    simp [hne k]

theorem le_vecDeg_linearComb_of_isMuBasis {n : ℕ} {w : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hu : IsMuBasis w u) (f : Fin (n - 1) → K[X])
    {j : Fin (n - 1)} (hj : f j ≠ 0) :
    (f j).natDegree + vecDeg (u j) ≤ vecDeg (∑ k : Fin (n - 1), f k • u k) := by
  rw [vecDeg_linearComb_eq_sup_of_isMuBasis hu f]
  have hle := Finset.le_sup (s := Finset.univ)
    (f := fun k ↦ ((f k).degree + (vecDeg (u k) : WithBot ℕ)).unbotD 0) (Finset.mem_univ j)
  simpa [unbotD_degree_add_ne_zero hj] using hle

theorem vecDeg_linearComb_le_iff_of_isMuBasis {n : ℕ} {w : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hu : IsMuBasis w u) (f : Fin (n - 1) → K[X])
    (d : ℕ) :
    vecDeg (∑ k : Fin (n - 1), f k • u k) ≤ d ↔
      ∀ k : Fin (n - 1), f k ≠ 0 → (f k).natDegree + vecDeg (u k) ≤ d := by
  classical
  rw [vecDeg_linearComb_eq_sup_of_isMuBasis hu f, Finset.sup_le_iff]
  constructor
  · intro h k hk
    have hk' := h k (Finset.mem_univ k)
    simpa [unbotD_degree_add_ne_zero hk] using hk'
  · intro h k _
    by_cases hk : f k = 0
    · simp [hk]
    · rw [unbotD_degree_add_ne_zero hk]; exact h k hk

/-- Every `μ`-basis is `K[t]`-linearly independent. -/
theorem linearIndependent_of_isMuBasis {n : ℕ} {w : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hu : IsMuBasis w u) :
    LinearIndependent K[X] u := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hf j
  by_contra hfj
  let S : Finset (Fin (n - 1)) := Finset.univ.filter fun k ↦ f k ≠ 0
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩⟩
  obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_sup S hS
    (fun k ↦ (f k).natDegree + vecDeg (u k))
  have hnonzero := coeff_sum_linearComb_top hu f
    (fun k hk ↦ Finset.le_sup (f := fun k ↦ (f k).natDegree + vecDeg (u k))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
    ⟨k₀, (Finset.mem_filter.mp hk₀).2, hk₀_eq.symm⟩
  apply hnonzero
  funext i
  rw [hf]
  simp

end MuBasisAndSyzygy

section SylvesterMuBasis

variable {K : Type*} [Field K]

/-- Increasing order embedding of `Fin (n - 1)` onto `basicNonPivotalIndices (sylvesterMatrix v d)`
given the cardinality proof `hcard`. -/
def sylvesterMuIdx {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ)
    (hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1) :
    Fin (n - 1) ↪o Fin (n * (d + 1)) :=
  (basicNonPivotalIndices (sylvesterMatrix v d)).orderEmbOfFin hcard

theorem sylvesterMuIdx_def {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ)
    (hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1) :
    sylvesterMuIdx v d hcard =
      (basicNonPivotalIndices (sylvesterMatrix v d)).orderEmbOfFin hcard := by
  unfold sylvesterMuIdx
  rfl

lemma sylvesterMuIdx_mem {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ)
    (hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1) (i : Fin (n - 1)) :
    sylvesterMuIdx v d hcard i ∈ basicNonPivotalIndices (sylvesterMatrix v d) :=
  Finset.orderEmbOfFin_mem _ hcard i

/-- Coefficient vector `u_i ∈ K^{n(d+1)}` attached to the `i`-th basic non-pivotal column of
`sylvesterMatrix v d` (`thm-mu`). -/
def sylvesterMuVec {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ) (i : Fin (n - 1)) :
    Fin (n * (d + 1)) → K :=
  if hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1 then
    let A := sylvesterMatrix v d
    let qi := sylvesterMuIdx v d hcard i
    let hqi : qi ∈ nonPivotalIndices A :=
      (mem_basicNonPivotalIndices A qi).mp (sylvesterMuIdx_mem v d hcard i) |>.1
    let α := Classical.choose (exists_linearComb_pivotal_of_nonPivotal A hqi)
    fun j ↦
      if j = qi then 1
      else if j ∈ pivotalIndices A ∧ j < qi then -α j
      else 0
  else 0

theorem sylvesterMuVec_def {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ) (i : Fin (n - 1)) :
    sylvesterMuVec v d i =
      if hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1 then
        let A := sylvesterMatrix v d
        let qi := sylvesterMuIdx v d hcard i
        let hqi : qi ∈ nonPivotalIndices A :=
          (mem_basicNonPivotalIndices A qi).mp (sylvesterMuIdx_mem v d hcard i) |>.1
        let α := Classical.choose (exists_linearComb_pivotal_of_nonPivotal A hqi)
        fun j ↦
          if j = qi then 1
          else if j ∈ pivotalIndices A ∧ j < qi then -α j
          else 0
      else 0 := by
  unfold sylvesterMuVec
  rfl

/-- Polynomial vector `u_i = (sylvesterMuVec v d i)^♭` constructed in `thm-mu`. -/
def sylvesterMuBasis {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ) (i : Fin (n - 1)) :
    Fin n → K[X] :=
  flatVec d (sylvesterMuVec v d i)

theorem sylvesterMuBasis_def {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ) (i : Fin (n - 1)) :
    sylvesterMuBasis v d i = flatVec d (sylvesterMuVec v d i) := by
  unfold sylvesterMuBasis
  rfl

private lemma sylvesterMuVec_self {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ)
    (hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1) (i : Fin (n - 1)) :
    sylvesterMuVec v d i (sylvesterMuIdx v d hcard i) = 1 := by
  rw [sylvesterMuVec_def, dite_eq_left hcard]
  simp

private lemma sylvesterMuVec_eq_zero_of_lt {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ)
    (hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1) (i : Fin (n - 1))
    {j : Fin (n * (d + 1))} (hj : sylvesterMuIdx v d hcard i < j) :
    sylvesterMuVec v d i j = 0 := by
  rw [sylvesterMuVec_def, dite_eq_left hcard]
  have hne : j ≠ sylvesterMuIdx v d hcard i := ne_of_gt hj
  have hnlt : ¬ j < sylvesterMuIdx v d hcard i := not_lt_of_gt hj
  rw [ite_eq_right hne, ite_eq_right fun h ↦ hnlt h.2]

private lemma sylvesterMatrix_mulVec_sylvesterMuVec {n : ℕ} [NeZero n] (v : Fin n → K[X])
    (d : ℕ) (hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1)
    (i : Fin (n - 1)) :
    sylvesterMatrix v d *ᵥ sylvesterMuVec v d i = 0 := by
  let A := sylvesterMatrix v d
  let qi := sylvesterMuIdx v d hcard i
  have hqi : qi ∈ nonPivotalIndices A :=
    (mem_basicNonPivotalIndices A qi).mp (sylvesterMuIdx_mem v d hcard i) |>.1
  have hspec := Classical.choose_spec (exists_linearComb_pivotal_of_nonPivotal A hqi)
  let α := Classical.choose (exists_linearComb_pivotal_of_nonPivotal A hqi)
  have hcomb : A.col qi = ∑ m ∈ (pivotalIndices A).filter (· < qi), α m • A.col m := hspec.2
  have hmul : A *ᵥ sylvesterMuVec v d i =
      ∑ j : Fin (n * (d + 1)), sylvesterMuVec v d i j • A.col j := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, mul_comm]
  rw [hmul, ← Finset.add_sum_erase Finset.univ
    (fun j ↦ sylvesterMuVec v d i j • A.col j) (Finset.mem_univ qi),
    sylvesterMuVec_self v d hcard i, one_smul]
  have hsum_erase : ∑ j ∈ Finset.univ.erase qi, sylvesterMuVec v d i j • A.col j =
      - ∑ m ∈ (pivotalIndices A).filter (· < qi), α m • A.col m := by
    rw [← Finset.sum_neg_distrib]
    have heq_sub : ∑ j ∈ Finset.univ.erase qi, sylvesterMuVec v d i j • A.col j =
        ∑ j ∈ (pivotalIndices A).filter (· < qi), sylvesterMuVec v d i j • A.col j := by
      refine (Finset.sum_subset (f := fun j ↦ sylvesterMuVec v d i j • A.col j) ?_ ?_).symm
      · intro j hj
        exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hj).2, Finset.mem_univ j⟩
      · intro j hj hn
        have hnot : ¬ (j ∈ pivotalIndices A ∧ j < qi) := fun h ↦ hn (Finset.mem_filter.mpr h)
        have h0 : sylvesterMuVec v d i j = 0 := by
          rw [sylvesterMuVec_def, dite_eq_left hcard]
          rw [ite_eq_right (Finset.mem_erase.mp hj).1, ite_eq_right hnot]
        rw [h0, zero_smul]
    rw [heq_sub]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_filter.mp hm
    have hval : sylvesterMuVec v d i m = -α m := by
      rw [sylvesterMuVec_def, dite_eq_left hcard]
      rw [ite_eq_right (ne_of_lt hm'.2), ite_eq_left hm']
    rw [hval, neg_smul]
  rw [hsum_erase, ← hcomb, add_neg_cancel]

lemma vecDeg_sylvesterMuBasis {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ)
    (hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1)
    (i : Fin (n - 1)) :
    vecDeg (sylvesterMuBasis v d i) = (sylvesterMuIdx v d hcard i).1 / n := by
  rw [sylvesterMuBasis_def]
  refine le_antisymm ?_ ?_
  · refine vecDeg_flatVec_le_of_forall (sylvesterMuVec v d i) fun j hj ↦ ?_
    have hle : j ≤ sylvesterMuIdx v d hcard i := by
      by_contra hgt
      exact hj (sylvesterMuVec_eq_zero_of_lt v d hcard i (lt_of_not_ge hgt))
    exact Nat.div_le_div_right hle
  · refine div_le_vecDeg_flatVec_of_ne_zero d ?_
    rw [sylvesterMuVec_self v d hcard i]
    exact one_ne_zero

lemma monotone_vecDeg_sylvesterMuBasis {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ)
    (hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1) :
    Monotone (fun i ↦ vecDeg (sylvesterMuBasis v d i)) := by
  intro i₁ i₂ hle
  dsimp only
  rw [vecDeg_sylvesterMuBasis v d hcard i₁, vecDeg_sylvesterMuBasis v d hcard i₂]
  exact Nat.div_le_div_right ((sylvesterMuIdx v d hcard).monotone hle)

private lemma mod_ne_of_sylvesterMuIdx_ne {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ)
    (hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1)
    {i₁ i₂ : Fin (n - 1)} (hne : i₁ ≠ i₂) :
    (sylvesterMuIdx v d hcard i₁).1 % n ≠ (sylvesterMuIdx v d hcard i₂).1 % n := by
  intro hmod
  have h1 := (mem_basicNonPivotalIndices_iff_min v (sylvesterMuIdx v d hcard i₁)).mp
    (sylvesterMuIdx_mem v d hcard i₁)
  have h2 := (mem_basicNonPivotalIndices_iff_min v (sylvesterMuIdx v d hcard i₂)).mp
    (sylvesterMuIdx_mem v d hcard i₂)
  exact hne ((sylvesterMuIdx v d hcard).injective (le_antisymm (h1.2 _ h2.1 hmod.symm)
    (h2.2 _ h1.1 hmod)))

private lemma sum_vecDeg_sylvesterMuBasis {n d : ℕ} [NeZero n] (hn : 1 < n)
    {v : Fin n → K[X]} (hdeg : vecDeg v = d) (hgcd : vecGcd v = 1) :
    ∑ i : Fin (n - 1), vecDeg (sylvesterMuBasis v d i) = d := by
  have hv0 : v ≠ 0 := fun h0 ↦ zero_ne_one (((vecGcd_eq_zero_iff v).mpr h0).symm.trans hgcd)
  have hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1 :=
    lem_card hv0 (le_of_eq hdeg)
  let A := sylvesterMatrix v d
  let qtilde := sylvesterMuIdx v d hcard
  have hdeg_eq : ∑ i : Fin (n - 1), vecDeg (sylvesterMuBasis v d i) =
      ∑ i : Fin (n - 1), (qtilde i).1 / n :=
    Finset.sum_congr rfl fun i _ ↦ vecDeg_sylvesterMuBasis v d hcard i
  rw [hdeg_eq]
  have hcard_np1 : (nonPivotalIndices A).card + (2 * d + 1) = n * (d + 1) := by
    have hrank : (pivotalIndices A).card = 2 * d + 1 := by
      rw [← rank_eq_card_pivotalIndices A]; exact lem_rank hdeg hgcd
    have hdisj : Disjoint (pivotalIndices A) (nonPivotalIndices A) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [mem_pivotalIndices] at hj1
      rw [mem_nonPivotalIndices] at hj2
      exact hj2 hj1
    have hunion : pivotalIndices A ∪ nonPivotalIndices A = Finset.univ := by
      ext j; simp [mem_pivotalIndices, mem_nonPivotalIndices, em]
    have hsum : (pivotalIndices A).card + (nonPivotalIndices A).card = n * (d + 1) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hbij : (nonPivotalIndices A).card =
      Fintype.card (Σ i : Fin (n - 1), Fin (d + 1 - (qtilde i).1 / n)) := by
    rw [← Fintype.card_coe (nonPivotalIndices A)]
    symm
    have hlt_mul : ∀ p : (Σ i : Fin (n - 1), Fin (d + 1 - (qtilde i).1 / n)),
        (qtilde p.1).1 + p.2.1 * n < n * (d + 1) := by
      intro ⟨i, k⟩
      have hdiv_lt : (qtilde i).1 / n < d + 1 := div_lt_of_lt_mul (qtilde i).2
      have hmod_lt : (qtilde i).1 % n < n := mod_lt_of_lt_mul (qtilde i).2
      have hk : (qtilde i).1 / n + k.1 < d + 1 := by have := k.2; omega
      have hdiv_add : (qtilde i).1 = ((qtilde i).1 / n) * n + (qtilde i).1 % n := by
        have h := Nat.div_add_mod (qtilde i).1 n
        linarith
      have h_eq : (qtilde i).1 + k.1 * n = ((qtilde i).1 / n + k.1) * n + (qtilde i).1 % n := by
        linarith [hdiv_add]
      exact h_eq ▸ mul_add_lt_mul hk hmod_lt
    refine Fintype.card_of_bijective (α := Σ i : Fin (n - 1), Fin (d + 1 - (qtilde i).1 / n))
      (β := nonPivotalIndices A)
      (f := fun p ↦ ⟨⟨(qtilde p.1).1 + p.2.1 * n, hlt_mul p⟩,
        lem_periodic v ((mem_basicNonPivotalIndices A (qtilde p.1)).mp
          (sylvesterMuIdx_mem v d hcard p.1)).1 (hlt_mul p)⟩) ⟨?_, ?_⟩
    · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
      have hval : (qtilde i₁).1 + k₁.1 * n = (qtilde i₂).1 + k₂.1 * n :=
        congrArg (fun x ↦ x.1.1) heq
      have hmod : (qtilde i₁).1 % n = (qtilde i₂).1 % n := by
        have h1 := Nat.add_mul_mod_self_right (qtilde i₁).1 k₁.1 n
        have h2 := Nat.add_mul_mod_self_right (qtilde i₂).1 k₂.1 n
        rw [← h1, hval, h2]
      have hi : i₁ = i₂ := by
        by_contra hne
        exact mod_ne_of_sylvesterMuIdx_ne v d hcard hne hmod
      subst hi
      have hk_eq : k₁.1 = k₂.1 :=
        Nat.eq_of_mul_eq_mul_right (NeZero.pos n) (Nat.add_left_cancel hval)
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hk_eq))
    · rintro ⟨j₀, hj₀⟩
      obtain ⟨q, ⟨hq_basic, hq_mod⟩, _⟩ := existsUnique_basicNonPivotal_of_mod_eq v hj₀
      have hq_range : q ∈ Set.range qtilde := by
        dsimp only [qtilde]
        rw [sylvesterMuIdx_def, Finset.range_orderEmbOfFin]
        exact hq_basic
      rcases hq_range with ⟨i, rfl⟩
      have hq_min := (mem_basicNonPivotalIndices_iff_min v (qtilde i)).mp hq_basic
      have hdiv_le : (qtilde i).1 / n ≤ j₀.1 / n :=
        Nat.div_le_div_right (hq_min.2 j₀ hj₀ hq_mod.symm)
      have hj₀_div_lt : j₀.1 / n < d + 1 := div_lt_of_lt_mul j₀.2
      refine ⟨⟨i, ⟨j₀.1 / n - (qtilde i).1 / n, by omega⟩⟩, Subtype.ext (Fin.ext ?_)⟩
      have h1 : (qtilde i).1 = ((qtilde i).1 / n) * n + (qtilde i).1 % n := by
        have h := Nat.div_add_mod (qtilde i).1 n; linarith
      have h2 : j₀.1 = (j₀.1 / n) * n + j₀.1 % n := by
        have h := Nat.div_add_mod j₀.1 n; linarith
      dsimp
      have hmul : (qtilde i).1 / n * n + (j₀.1 / n - (qtilde i).1 / n) * n = j₀.1 / n * n := by
        rw [← add_mul, Nat.add_sub_of_le hdiv_le]
      linarith
  rw [Fintype.card_sigma] at hbij
  simp only [Fintype.card_fin] at hbij
  have hcard_np2 : (nonPivotalIndices A).card + ∑ i : Fin (n - 1), (qtilde i).1 / n =
      (n - 1) * (d + 1) := by
    rw [hbij, ← Finset.sum_add_distrib]
    have hconst : ∑ i : Fin (n - 1), (d + 1 - (qtilde i).1 / n + (qtilde i).1 / n) =
        ∑ _i : Fin (n - 1), (d + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiv_le : (qtilde i).1 / n ≤ d + 1 := Nat.le_of_lt (div_lt_of_lt_mul (qtilde i).2)
      omega
    rw [hconst, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hmul_split : (n - 1) * (d + 1) + (d + 1) = n * (d + 1) := by
    calc (n - 1) * (d + 1) + (d + 1) = ((n - 1) + 1) * (d + 1) := by ring
      _ = n * (d + 1) := by rw [Nat.sub_add_cancel (Nat.le_of_lt hn)]
  omega

private lemma linearIndependent_sylvesterMuBasis {n d : ℕ} [NeZero n] {v : Fin n → K[X]}
    (hv0 : v ≠ 0) (hv : vecDeg v ≤ d) :
    LinearIndependent K[X] (sylvesterMuBasis v d) := by
  classical
  have hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1 := lem_card hv0 hv
  let qtilde := sylvesterMuIdx v d hcard
  rw [Fintype.linearIndependent_iff]
  intro f hf i_ex
  by_contra hfi
  let S : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦ f i ≠ 0
  have hS : S.Nonempty := ⟨i_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ i_ex, hfi⟩⟩
  let weight : Fin (n - 1) → ℕ := fun i ↦
    ((f i).natDegree + (qtilde i).1 / n) * n + (qtilde i).1 % n
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image S weight hS
  have hi₀_ne : f i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
  let μ₀ : ℕ := (qtilde i₀).1 / n
  let r₀ : Fin n := ⟨(qtilde i₀).1 % n, mod_lt_of_lt_mul (qtilde i₀).2⟩
  let d₀ : ℕ := (f i₀).natDegree + μ₀
  have hcoeff : ((∑ i : Fin (n - 1), f i • sylvesterMuBasis v d i) r₀).coeff d₀ =
      (f i₀).leadingCoeff := by
    rw [Finset.sum_apply, Polynomial.finsetSum_coeff,
      ← Finset.add_sum_erase Finset.univ (fun i ↦ ((f i • sylvesterMuBasis v d i) r₀).coeff d₀)
        (Finset.mem_univ i₀)]
    have hself : ((f i₀ • sylvesterMuBasis v d i₀) r₀).coeff d₀ = (f i₀).leadingCoeff := by
      change (f i₀ * sylvesterMuBasis v d i₀ r₀).coeff d₀ = (f i₀).leadingCoeff
      have hdeg_le : (sylvesterMuBasis v d i₀ r₀).natDegree ≤ μ₀ := by
        refine le_trans (natDegree_le_vecDeg (sylvesterMuBasis v d i₀) r₀) ?_
        rw [vecDeg_sylvesterMuBasis v d hcard i₀]
      have hcoeff_μ₀ : (sylvesterMuBasis v d i₀ r₀).coeff μ₀ = 1 := by
        rw [sylvesterMuBasis_def, coeff_flatVec]
        have hμ₀ : μ₀ ≤ d := Nat.le_of_lt_succ (div_lt_of_lt_mul (qtilde i₀).2)
        rw [dite_eq_left hμ₀]
        have hq : (⟨μ₀ * n + r₀.1, mul_add_lt_mul (Nat.lt_succ_of_le hμ₀) r₀.2⟩ :
            Fin (n * (d + 1))) = qtilde i₀ := by
          ext; dsimp [μ₀, r₀]; rw [mul_comm ((qtilde i₀).1 / n) n, Nat.div_add_mod]
        rw [hq]
        exact sylvesterMuVec_self v d hcard i₀
      dsimp [d₀]
      rw [coeff_mul_add_of_natDegree_le (f i₀) (sylvesterMuBasis v d i₀ r₀) le_rfl hdeg_le,
        hcoeff_μ₀, mul_one, Polynomial.leadingCoeff]
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀, ((f i • sylvesterMuBasis v d i) r₀).coeff d₀ = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      change (f i * sylvesterMuBasis v d i r₀).coeff d₀ = 0
      by_cases hfi0 : f i = 0
      · simp [hfi0]
      · have hle_w : weight i ≤ weight i₀ :=
          hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi0⟩)
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hr_ne : (qtilde i).1 % n ≠ r₀.1 := mod_ne_of_sylvesterMuIdx_ne v d hcard hne
        have hr0_lt : r₀.1 < n := r₀.2
        have hsum_le : (f i).natDegree + (qtilde i).1 / n ≤ d₀ := by
          by_contra hgt
          have h1 : d₀ + 1 ≤ (f i).natDegree + (qtilde i).1 / n := Nat.lt_of_not_ge hgt
          have hcmp : weight i₀ < weight i := by
            calc weight i₀ = d₀ * n + r₀.1 := rfl
              _ < d₀ * n + n := Nat.add_lt_add_left hr0_lt _
              _ = (d₀ + 1) * n := by ring
              _ ≤ ((f i).natDegree + (qtilde i).1 / n) * n := Nat.mul_le_mul_right n h1
              _ ≤ weight i := Nat.le_add_right _ _
          exact Nat.not_lt_of_ge hle_w hcmp
        rcases Nat.lt_or_eq_of_le hsum_le with hlt | heq
        · refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le ?_)
          have hudeg : (sylvesterMuBasis v d i r₀).natDegree ≤ (qtilde i).1 / n := by
            refine le_trans (natDegree_le_vecDeg (sylvesterMuBasis v d i) r₀) ?_
            rw [vecDeg_sylvesterMuBasis v d hcard i]
          omega
        · have hr_lt' : (qtilde i).1 % n < r₀.1 := by
            have hcmp : ((f i).natDegree + (qtilde i).1 / n) * n + (qtilde i).1 % n ≤
                d₀ * n + r₀.1 := hle_w
            rw [heq] at hcmp; omega
          have hq_zero : ∀ b : ℕ, (qtilde i).1 / n ≤ b →
              (sylvesterMuBasis v d i r₀).coeff b = 0 := by
            intro b hb
            rw [sylvesterMuBasis_def, coeff_flatVec]
            split_ifs with hbd
            · have hlt_j : qtilde i < ⟨b * n + r₀.1,
                  mul_add_lt_mul (Nat.lt_succ_of_le hbd) r₀.2⟩ := by
                change (qtilde i).1 < b * n + r₀.1
                have hdiv_add : (qtilde i).1 = ((qtilde i).1 / n) * n + (qtilde i).1 % n := by
                  rw [mul_comm ((qtilde i).1 / n) n, Nat.div_add_mod]
                have hmul_le : (qtilde i).1 / n * n ≤ b * n := Nat.mul_le_mul_right n hb
                omega
              exact sylvesterMuVec_eq_zero_of_lt v d hcard i hlt_j
            · rfl
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab ↦ ?_
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha : (f i).natDegree < ab.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha, zero_mul]
          · exact (hq_zero ab.2 (by omega)).symm ▸ (mul_zero _)
    rw [hself, hrest, add_zero]
  have h0 : ((∑ i : Fin (n - 1), f i • sylvesterMuBasis v d i) r₀).coeff d₀ = 0 := by
    rw [hf]; simp
  rw [h0] at hcoeff
  exact Polynomial.leadingCoeff_ne_zero.mpr hi₀_ne hcoeff.symm

private lemma linearIndependent_fractionRing_of_linearIndependent {n : ℕ}
    (u : Fin (n - 1) → Fin n → K[X]) (hu : LinearIndependent K[X] u) :
    LinearIndependent (FractionRing K[X])
      (fun j i ↦ algebraMap K[X] (FractionRing K[X]) (u j i)) := by
  let F := FractionRing K[X]
  let φ : K[X] →+* F := algebraMap K[X] F
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) c
  choose g hg using hD
  have hcomb : ∑ k : Fin (n - 1), g k • u k = 0 := by
    funext i
    apply IsFractionRing.injective K[X] F
    rw [Pi.zero_apply, map_zero, Finset.sum_apply, map_sum]
    have hci := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
    calc
      ∑ k : Fin (n - 1), φ (g k • u k i)
          = ∑ k : Fin (n - 1), (φ (D : K[X]) * c k) * φ (u k i) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [smul_eq_mul, map_mul]
            rw [hg k, Algebra.smul_def]
      _ = φ (D : K[X]) * ∑ k : Fin (n - 1), c k * φ (u k i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [hci, mul_zero]
  have hg0 : g j = 0 := (Fintype.linearIndependent_iff.mp hu) g hcomb j
  have hmul0 : φ (D : K[X]) * c j = 0 := by
    have h := hg j; rw [hg0, map_zero, Algebra.smul_def] at h; exact h.symm
  have hD_ne : φ (D : K[X]) ≠ 0 := fun h0 ↦ nonZeroDivisors.coe_ne_zero D
    (IsFractionRing.injective K[X] F (h0.trans (map_zero φ).symm))
  exact (mul_eq_zero.mp hmul0).resolve_left hD_ne

private lemma outerProd_sylvesterMuBasis {n d : ℕ} [NeZero n] (hn : 1 < n)
    {v : Fin n → K[X]} (hdeg : vecDeg v = d) (hgcd : vecGcd v = 1) :
    ∃ lam : K, lam ≠ 0 ∧ outerProd (sylvesterMuBasis v d) = fun i ↦ C lam * v i := by
  classical
  have hv0 : v ≠ 0 := fun h0 ↦ zero_ne_one (((vecGcd_eq_zero_iff v).mpr h0).symm.trans hgcd)
  have hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1 :=
    lem_card hv0 (le_of_eq hdeg)
  let u := sylvesterMuBasis v d
  have hdot_v : ∀ j : Fin (n - 1), vecDot v (u j) = 0 := by
    intro j
    rw [vecDot_def, ← vecDot_def, show u j = flatVec d (sylvesterMuVec v d j) from rfl,
      lem_aA_flat (le_of_eq hdeg), sylvesterMatrix_mulVec_sylvesterMuVec v d hcard j]
    simp [flatScalar_def]
  have hli_K : LinearIndependent K[X] u := linearIndependent_sylvesterMuBasis hv0 (le_of_eq hdeg)
  let F := FractionRing K[X]
  let φ : K[X] →+* F := algebraMap K[X] F
  let uF : Fin (n - 1) → Fin n → F := fun j i ↦ φ (u j i)
  let vF : Fin n → F := fun i ↦ φ (v i)
  let wF : Fin n → F := fun i ↦ φ (outerProd u i)
  have hli_F : LinearIndependent F uF := linearIndependent_fractionRing_of_linearIndependent u hli_K
  let U : Matrix (Fin (n - 1)) (Fin n) F := Matrix.of uF
  have hU_rank : U.rank = n - 1 := by
    have hrow : U.row = uF := rfl
    rw [LinearIndependent.rank_matrix (hrow ▸ hli_F), Fintype.card_fin]
  have hker_dim : Module.finrank F (LinearMap.ker U.mulVecLin) = 1 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
    have hrange : Module.finrank F (LinearMap.range U.mulVecLin) = n - 1 := hU_rank
    have hdom : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
    rw [hrange, hdom] at hnull
    omega
  have hv_ker : vF ∈ LinearMap.ker U.mulVecLin := by
    rw [LinearMap.mem_ker]
    funext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, U, Matrix.of_apply, uF, vF,
      Pi.zero_apply]
    have hdv := hdot_v j
    rw [vecDot_def] at hdv
    calc ∑ i : Fin n, φ (u j i) * φ (v i) = φ (∑ i : Fin n, v i * u j i) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_comm]
      _ = 0 := by rw [hdv, map_zero]
  have hw_ker : wF ∈ LinearMap.ker U.mulVecLin := by
    rw [LinearMap.mem_ker]
    funext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, U, Matrix.of_apply, uF, wF,
      Pi.zero_apply]
    have hdu := vecDot_outerProd_self_eq_zero u j
    rw [vecDot_def] at hdu
    calc ∑ i : Fin n, φ (u j i) * φ (outerProd u i)
          = φ (∑ i : Fin n, u j i * outerProd u i) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ (map_mul φ _ _).symm
      _ = 0 := by rw [hdu, map_zero]
  have hv_ne : vF ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    exact fun h0 ↦ hi (IsFractionRing.injective K[X] F ((congrFun h0 i).trans (map_zero φ).symm))
  have hw_ne : wF ≠ 0 := by
    intro hw0
    have hspan_ne_top : Submodule.span F (Set.range uF) ≠ ⊤ := by
      intro htop
      have hfin : Module.finrank F (Submodule.span F (Set.range uF)) =
          Module.finrank F (⊤ : Submodule F (Fin n → F)) := by rw [htop]
      rw [finrank_span_eq_card hli_F, Fintype.card_fin, finrank_top,
        Module.finrank_fin_fun] at hfin
      omega
    have hex : ∃ e : Fin n → F, e ∉ Submodule.span F (Set.range uF) := by
      by_contra hall
      push Not at hall
      exact hspan_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
    rcases hex with ⟨e, he⟩
    let M : Matrix (Fin n) (Fin n) F := adjoinColGen e uF
    have hM_li : LinearIndependent F M.col := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      let eIdx : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel (NeZero.pos n))
      have hsplit : c 0 • e + ∑ j : Fin (n - 1), c (eIdx j.succ) • uF j = 0 := by
        rw [← hc, ← Equiv.sum_comp eIdx, Fin.sum_univ_succ]; congr 1
      have hc0 : c 0 = 0 := by
        by_contra hc0_ne
        apply he
        have he_eq : e = ∑ j : Fin (n - 1), (-(c 0)⁻¹ * c (eIdx j.succ)) • uF j := by
          have hneg := eq_neg_of_add_eq_zero_left hsplit
          rw [← one_smul F e, ← inv_mul_cancel₀ hc0_ne, mul_smul, hneg, smul_neg,
            Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← neg_smul, neg_mul]
        rw [he_eq]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hcj0 : ∀ j : Fin (n - 1), c (eIdx j.succ) = 0 :=
        (Fintype.linearIndependent_iff.mp hli_F) _ (by rwa [hc0, zero_smul, zero_add] at hsplit)
      by_cases hk0 : k = 0
      · rwa [hk0]
      · have hk_pos : 0 < k.1 := Fin.pos_iff_ne_zero.mpr hk0
        let j : Fin (n - 1) := ⟨k.1 - 1, by have := k.2; omega⟩
        exact (show k = eIdx j.succ from
          Fin.ext (by change k.1 = k.1 - 1 + 1; omega)) ▸ hcj0 j
    have hM_det : M.det ≠ 0 := by
      intro hdet
      obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hx_lin : ∑ j : Fin n, x j • M.col j = 0 := by
        funext r
        simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hMx r
      exact hx0 (funext fun j ↦ (Fintype.linearIndependent_iff.mp hM_li) x hx_lin j)
    have hM_dot : M.det = dotProduct e wF := by
      rw [det_adjoinColGen_eq_dotProduct]
      exact congrArg (dotProduct e) (funext fun i ↦ (map_outerProdGen φ u i).symm)
    rw [hM_dot, hw0, dotProduct_zero] at hM_det
    exact hM_det rfl
  have hspan_eq : LinearMap.ker U.mulVecLin = F ∙ vF :=
    eq_span_singleton_of_mem_of_finrank_eq_one hker_dim hv_ker hv_ne
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_eq ▸ hw_ker)
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors K[X]) c
  have hb0 : (b : K[X]) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hpoly_eq : ∀ i : Fin n, (b : K[X]) * outerProd u i = a * v i := by
    intro i
    apply IsFractionRing.injective K[X] F
    have hci := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul] at hci
    calc φ ((b : K[X]) * outerProd u i) = φ (b : K[X]) * wF i := map_mul φ _ _
      _ = φ (b : K[X]) * (c * vF i) := by rw [← hci]
      _ = (c * φ (b : K[X])) * φ (v i) := by ring
      _ = φ (a * v i) := by rw [hab, map_mul]
  let g := EuclideanDomain.gcd a (b : K[X])
  have hg_ne : g ≠ 0 := fun h0 ↦ hb0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right a b))
  obtain ⟨a', ha'⟩ := EuclideanDomain.gcd_dvd_left a (b : K[X])
  obtain ⟨b', hb'⟩ := EuclideanDomain.gcd_dvd_right a (b : K[X])
  have hpoly_eq' : ∀ i : Fin n, b' * outerProd u i = a' * v i := fun i ↦
    mul_left_cancel₀ hg_ne (by rw [← mul_assoc, ← hb', ← mul_assoc, ← ha']; exact hpoly_eq i)
  have hb'_dvd_a' : b' ∣ a' := by
    have h1 : (1 : K[X]) ∈ Ideal.span (Set.range v) :=
      (vecGcd_eq_one_iff_span_eq_top v).mp hgcd ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
    refine ⟨∑ i : Fin n, q i * outerProd u i, ?_⟩
    calc a' = a' * ∑ i : Fin n, q i * v i := by rw [hq, mul_one]
      _ = ∑ i : Fin n, q i * (a' * v i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin n, q i * (b' * outerProd u i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hpoly_eq' i]
      _ = b' * ∑ i : Fin n, q i * outerProd u i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hb'_dvd_one : b' ∣ 1 := by
    have hgb_a : g * b' ∣ a := ha' ▸ mul_dvd_mul_left g hb'_dvd_a'
    have hgb_b : g * b' ∣ (b : K[X]) := ⟨1, by rw [hb', mul_one]⟩
    obtain ⟨q, hq⟩ := EuclideanDomain.dvd_gcd hgb_a hgb_b
    change g = g * b' * q at hq
    exact ⟨q, mul_left_cancel₀ hg_ne (by rw [mul_one, ← mul_assoc]; exact hq)⟩
  rcases hb'_dvd_one with ⟨uinv, huinv⟩
  let p : K[X] := uinv * a'
  have hp_eq : ∀ i : Fin n, outerProd u i = p * v i := fun i ↦ by
    calc outerProd u i = (b' * uinv) * outerProd u i := by rw [← huinv, one_mul]
      _ = uinv * (b' * outerProd u i) := by ring
      _ = p * v i := by rw [hpoly_eq' i]; dsimp [p]; ring
  have hp0 : p ≠ 0 := fun hpz ↦ hw_ne (funext fun i ↦ by
    dsimp [wF]; rw [hp_eq i, hpz, zero_mul, map_zero])
  have houter_deg : vecDeg (outerProd u) ≤ d :=
    (vecDeg_outerProd_le u).trans_eq (sum_vecDeg_sylvesterMuBasis hn hdeg hgcd)
  have hex_i₀ : ∃ i₀ : Fin n, v i₀ ≠ 0 ∧ (v i₀).natDegree = vecDeg v := by
    by_cases hvdeg : vecDeg v = 0
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
      exact ⟨i₀, hi₀, by have hle := natDegree_le_vecDeg v i₀; omega⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i ↦ (v i).natDegree)
      have hdeg_i₀ : (v i₀).natDegree = vecDeg v := by rw [vecDeg_def, hi₀]
      exact ⟨i₀, fun hz ↦ hvdeg (by rw [← hdeg_i₀, hz, natDegree_zero]), hdeg_i₀⟩
  rcases hex_i₀ with ⟨i₀, hi₀_ne, hi₀_deg⟩
  have hp_deg0 : p.natDegree = 0 := by
    have hmul_deg : (outerProd u i₀).natDegree = p.natDegree + (v i₀).natDegree := by
      rw [hp_eq i₀, Polynomial.natDegree_mul hp0 hi₀_ne]
    have hle_d : (outerProd u i₀).natDegree ≤ d :=
      le_trans (natDegree_le_vecDeg (outerProd u) i₀) houter_deg
    rw [hi₀_deg, hdeg] at hmul_deg
    omega
  have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp_deg0
  have hlam0 : p.coeff 0 ≠ 0 := fun h0 ↦ hp0 (by rw [hpC, h0, C_0])
  refine ⟨p.coeff 0, hlam0, funext fun i ↦ ?_⟩
  rw [hp_eq i, ← hpC]

/-- Appendix `thm-mu` (`[hhk2017]` Theorem 27): the polynomial vectors `sylvesterMuBasis v d`
built from the basic non-pivotal columns of `sylvesterMatrix v d` form a degree-ordered
`μ`-basis of `v`. -/
theorem thm_mu {n d : ℕ} [NeZero n] (hn : 1 < n) {v : Fin n → K[X]}
    (hdeg : vecDeg v = d) (hgcd : vecGcd v = 1) :
    IsMuBasis v (sylvesterMuBasis v d) ∧
      Monotone (fun i ↦ vecDeg (sylvesterMuBasis v d i)) := by
  have hv0 : v ≠ 0 := fun h0 ↦ zero_ne_one (((vecGcd_eq_zero_iff v).mpr h0).symm.trans hgcd)
  have hcard : (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1 :=
    lem_card hv0 (le_of_eq hdeg)
  refine ⟨?_, monotone_vecDeg_sylvesterMuBasis v d hcard⟩
  rw [isMuBasis_def]
  refine ⟨hn, hgcd, ?_, outerProd_sylvesterMuBasis hn hdeg hgcd⟩
  rw [sum_vecDeg_sylvesterMuBasis hn hdeg hgcd, hdeg]

theorem exists_muBasis {n : ℕ} (hn : 1 < n) {v : Fin n → K[X]} (hgcd : vecGcd v = 1) :
    ∃ u : Fin (n - 1) → Fin n → K[X],
      IsMuBasis v u ∧ Monotone (fun i ↦ vecDeg (u i)) := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨sylvesterMuBasis v (vecDeg v), thm_mu hn rfl hgcd⟩

theorem exists_normalized_muBasis {n : ℕ} (hn : 1 < n) {v : Fin n → K[X]}
    (hgcd : vecGcd v = 1) :
    ∃ u : Fin (n - 1) → Fin n → K[X],
      IsNormalizedMuBasis v u ∧ Monotone (fun i ↦ vecDeg (u i)) := by
  obtain ⟨u, hu, hmono⟩ := exists_muBasis hn hgcd
  refine ⟨normalizeMuBasis hu, isNormalizedMuBasis_normalizeMuBasis hu, ?_⟩
  intro i₁ i₂ hle
  dsimp only
  rw [vecDeg_normalizeMuBasis hu i₁, vecDeg_normalizeMuBasis hu i₂]
  exact hmono hle

end SylvesterMuBasis

end

end Papers.arxiv_2402_06610
