module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12205.Defs
public import Papers.arxiv_2407_12205.VandermondeTimeDerivAux

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Vandermonde Iterated Time-Derivative Regularity and PDE Differentiation

Using the iterated time integral `timeInt` and Vandermonde Taylor decomposition from
`Papers.«arxiv-2407.12205».VandermondeTimeDerivAux`, proves intermediate `C^{1,2}` regularity,
mixed partial commutation between `iteratedTimeDeriv` and `dx`/`dxx`, time differentiability of
`dx` and `dxx`, and termwise time differentiation and zero-initial-value corollaries for
homogeneous and inhomogeneous evolution PDEs.

## Main declarations

* `Papers.«arxiv-2407.12205».vandermonde_timeDeriv_properties`: intermediate `C^{1,2}`
  regularity, mixed partial commutation, and time differentiability of `dx` and `dxx`.
* `Papers.«arxiv-2407.12205».iteratedTimeDeriv_dxx_eq`,
  `Papers.«arxiv-2407.12205».contDiffOn_dxx_t`: commutation and time smoothness for `dxx`.
* `Papers.«arxiv-2407.12205».advectionEvolution_iteratedTimeDeriv`,
  `scalarEvolutionOp_iteratedTimeDeriv`, `iteratedTimeDeriv_zero_of_scalarEvolutionOp`,
  `advection_iteratedTimeDeriv`, `iteratedTimeDeriv_zero_of_advection`,
  `scalarEvolutionOp_inhomog_iteratedTimeDeriv`: PDE differentiation and zero-initial-value
  corollaries.

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`, Section 1, lines 532–562,
  621–661; Section 3, lines 1134–1172):
  - `(mobik)` intermediate regularity and mixed partial commutation:
    `vandermonde_timeDeriv_properties`.
  - Termwise time differentiation of `L_P` and vanishing of `∂_t^j u(0, ·)` under zero initial
    data: `scalarEvolutionOp_iteratedTimeDeriv`, `iteratedTimeDeriv_zero_of_scalarEvolutionOp`,
    `advection_iteratedTimeDeriv`, `iteratedTimeDeriv_zero_of_advection`,
    `scalarEvolutionOp_inhomog_iteratedTimeDeriv`.

## Formalization notes

In `main.tex` (`arXiv:2407.12205v1`), the literal hypotheses of
`Moon1` and `Moon3` (`u, ∂_t^m u ∈ C^{1,2}`, `u(0, ·) = 0`, and homogeneous evolution PDE with
`σ ≠ 0`) force `∂_t^j u(0, ·) = 0` for all `j ≤ m` and `∂_t^m ∂_x u(0, 0) = 0`, proved here in
`iteratedTimeDeriv_zero_of_scalarEvolutionOp` and `iteratedTimeDeriv_zero_of_advection`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Set Topology
open scoped ContDiff

/-! ### 1. Intermediate Regularity and Mixed Partial Commutation -/

section Vandermonde

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma spatial_op_finsetSum {T ℓ : ℝ} (D : (ℝ → ℝ → E) → (ℝ → ℝ → E))
    (hD_zero : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, D 0 t x = 0)
    (hD_add : ∀ u v, IsC12On T ℓ u → IsC12On T ℓ v →
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, D (u + v) t x = D u t x + D v t x)
    (hT : 0 < T) (hℓ : 0 < ℓ) {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ → E}
    (hf : ∀ i ∈ s, IsC12On T ℓ (f i)) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    D (∑ i ∈ s, f i) t x = ∑ i ∈ s, D (f i) t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hD_zero t ht x hx
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        hD_add (f a) (∑ i ∈ s, f i) (hf a (Finset.mem_insert_self a s))
          (isC12On_finsetSum hT hℓ s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) t ht x hx,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

section Complete

variable [CompleteSpace E]

private lemma spatial_commute_core {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {m : ℕ}
    {u : ℝ → ℝ → E}
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u))
    (D : (ℝ → ℝ → E) → (ℝ → ℝ → E))
    (D0 : (ℝ → E) → (ℝ → E))
    (hD_cont : ∀ w, IsC12On T ℓ w → ContinuousOn (Function.uncurry (D w)) (Icc 0 T ×ˢ Icc 0 ℓ))
    (hD_congr : ∀ w₁ w₂, (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, w₁ t x = w₂ t x) →
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, D w₁ t x = D w₂ t x)
    (hD_zero : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, D 0 t x = 0)
    (hD_add : ∀ w₁ w₂, IsC12On T ℓ w₁ → IsC12On T ℓ w₂ →
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, D (w₁ + w₂) t x = D w₁ t x + D w₂ t x)
    (hD_timeInt : ∀ w, IsC12On T ℓ w → ∀ k,
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, D (timeInt k w) t x = timeInt k (D w) t x)
    (hD_constTime : ∀ b, ContDiffOn ℝ 2 b (Icc 0 ℓ) →
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, D (fun _ y ↦ b y) t x = D0 b x)
    (hD0_cont : ∀ b, ContDiffOn ℝ 2 b (Icc 0 ℓ) → ContinuousOn (D0 b) (Icc 0 ℓ))
    (hb : ∀ k < m, ContDiffOn ℝ 2 (fun x ↦ iteratedTimeDeriv T k u 0 x) (Icc 0 ℓ))
    (hu_eq : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, u t x =
      timeInt m (iteratedTimeDeriv T m u) t x +
        ∑ k : Fin m, timeInt k.1 (fun _ y ↦ iteratedTimeDeriv T k.1 u 0 y) t x) :
    (∀ j ≤ m, IsC12On T ℓ (iteratedTimeDeriv T j u)) ∧
    (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun τ ↦ D u τ x) (Icc 0 T)) ∧
    (∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      iteratedTimeDeriv T j (D u) t x = D (iteratedTimeDeriv T j u) t x) ∧
    (∀ j < m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun τ ↦ D (iteratedTimeDeriv T j u) τ x)
        (D (iteratedTimeDeriv T (j + 1) u) t x) (Icc 0 T) t) := by
  let v := iteratedTimeDeriv T m u
  let b : Fin m → ℝ → E := fun k y ↦ iteratedTimeDeriv T k.1 u 0 y
  let fTerm : Fin m → ℝ → ℝ → E := fun k ↦ timeInt k.1 (fun _ y ↦ b k y)
  let gTerm : ℕ → Fin m → ℝ → ℝ → E := fun j k ↦
    if j ≤ k.1 then timeInt (k.1 - j) (fun _ y ↦ b k y) else 0
  have hfTerm_c12 : ∀ k : Fin m, IsC12On T ℓ (fTerm k) := fun k ↦
    (isC12On_constTime hℓ (hb k.1 k.2)).timeInt hT hℓ k.1
  have hgTerm_c12 : ∀ j : ℕ, ∀ k : Fin m, IsC12On T ℓ (gTerm j k) := fun j k ↦ by
    by_cases hjk : j ≤ k.1
    · simpa only [gTerm, hjk, ↓reduceIte] using
        (isC12On_constTime hℓ (hb k.1 k.2)).timeInt hT hℓ (k.1 - j)
    · simpa only [gTerm, hjk, ↓reduceIte] using IsC12On.zero T ℓ
  have hvm_c12 : IsC12On T ℓ (timeInt m v) := hum.timeInt hT hℓ m
  have hS_c12 : IsC12On T ℓ (∑ k : Fin m, fTerm k) :=
    isC12On_finsetSum hT hℓ Finset.univ fun k _ ↦ hfTerm_c12 k
  let uApprox : ℝ → ℝ → E := timeInt m v + ∑ k : Fin m, fTerm k
  have hu_approx : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, u t x = uApprox t x := fun t ht x hx ↦ by
    simpa [uApprox, fTerm, b, Finset.sum_apply] using hu_eq t ht x hx
  have huv_cd : ∀ j ≤ m, ∀ x ∈ Icc 0 ℓ,
      ContDiffOn ℝ j (fun t ↦ timeInt m v t x) (Icc 0 T) := fun j hj x hx ↦
    (contDiffOn_timeInt hT hum.continuousOn m hx).of_le (Nat.cast_le.mpr hj)
  have hf_cd : ∀ k : Fin m, ∀ j : ℕ, ∀ x ∈ Icc 0 ℓ,
      ContDiffOn ℝ j (fun t ↦ fTerm k t x) (Icc 0 T) := fun k j x _ ↦
    contDiffOn_timeInt_constTime T (b k) k.1 j x
  have hiter_eq : ∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      iteratedTimeDeriv T j u t x = timeInt (m - j) v t x + ∑ k : Fin m, gTerm j k t x := by
    intro j hj t ht x hx
    rw [iteratedTimeDeriv_congr_Icc hu_approx j ht hx, iteratedTimeDeriv_eq_iteratedDerivWithin]
    have heq_add : (fun τ ↦ uApprox τ x) =
        (fun τ ↦ timeInt m v τ x) + (fun τ ↦ ∑ k : Fin m, fTerm k τ x) := by
      ext τ; simp [uApprox, Finset.sum_apply]
    rw [heq_add, iteratedDerivWithin_add ht (uniqueDiffOn_Icc hT) ((huv_cd j hj x hx) t ht)
      ((ContDiffOn.sum fun k _ ↦ hf_cd k j x hx) t ht)]
    have h1 : iteratedDerivWithin j (fun τ ↦ timeInt m v τ x) (Icc 0 T) t =
        timeInt (m - j) v t x := by
      rw [← iteratedTimeDeriv_eq_iteratedDerivWithin]
      exact iteratedTimeDeriv_timeInt hT hum.continuousOn hj ht hx
    have h2 : iteratedDerivWithin j (fun τ ↦ ∑ k : Fin m, fTerm k τ x) (Icc 0 T) t =
        ∑ k : Fin m, gTerm j k t x := by
      rw [iteratedDerivWithin_fun_sum ht (uniqueDiffOn_Icc hT) fun k _ ↦ hf_cd k j x hx t ht]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← iteratedTimeDeriv_eq_iteratedDerivWithin]
      have h := iteratedTimeDeriv_timeInt_constTime hT (hb k.1 k.2).continuousOn k.1 j ht hx
      simpa only [gTerm, fTerm, b] using h.trans (by split_ifs <;> simp)
    rw [h1, h2]
  have h_isC12 : ∀ j ≤ m, IsC12On T ℓ (iteratedTimeDeriv T j u) := fun j hj ↦ by
    have hrhs : IsC12On T ℓ (timeInt (m - j) v + ∑ k : Fin m, gTerm j k) :=
      (hum.timeInt hT hℓ (m - j)).add hT hℓ
        (isC12On_finsetSum hT hℓ Finset.univ fun k _ ↦ hgTerm_c12 j k)
    exact hrhs.of_eqOn fun t ht x hx ↦ by
      simpa [Finset.sum_apply] using (hiter_eq j hj t ht x hx).symm
  have hD_approx : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, D u t x =
      timeInt m (D v) t x + ∑ k : Fin m, timeInt k.1 (fun _ y ↦ D0 (b k) y) t x := by
    intro t ht x hx
    rw [hD_congr u uApprox hu_approx t ht x hx,
      hD_add (timeInt m v) (∑ k : Fin m, fTerm k) hvm_c12 hS_c12 t ht x hx,
      hD_timeInt v hum m t ht x hx,
      spatial_op_finsetSum D hD_zero hD_add hT hℓ Finset.univ (fun k _ ↦ hfTerm_c12 k) ht hx]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hD_timeInt (fun _ y ↦ b k y) (isC12On_constTime hℓ (hb k.1 k.2)) k.1 t ht x hx]
    exact timeInt_congr_Icc (fun τ hτ y hy ↦ hD_constTime (b k) (hb k.1 k.2) τ hτ y hy) k.1 ht hx
  have hD_cd : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun τ ↦ D u τ x) (Icc 0 T) := fun x hx ↦
    ((contDiffOn_timeInt hT (hD_cont v hum) m hx).add
      (ContDiffOn.sum fun k _ ↦ contDiffOn_timeInt_constTime T (D0 (b k)) k.1 m x)).congr
      fun τ hτ ↦ hD_approx τ hτ x hx
  have hD_comm : ∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      iteratedTimeDeriv T j (D u) t x = D (iteratedTimeDeriv T j u) t x := by
    intro j hj t ht x hx
    have hlhs : iteratedTimeDeriv T j (D u) t x = timeInt (m - j) (D v) t x +
        ∑ k : Fin m, if j ≤ k.1 then timeInt (k.1 - j) (fun _ y ↦ D0 (b k) y) t x else 0 := by
      rw [iteratedTimeDeriv_congr_Icc hD_approx j ht hx, iteratedTimeDeriv_eq_iteratedDerivWithin]
      have h1 : ContDiffOn ℝ j (fun τ ↦ timeInt m (D v) τ x) (Icc 0 T) :=
        (contDiffOn_timeInt hT (hD_cont v hum) m hx).of_le (Nat.cast_le.mpr hj)
      have h2 : ∀ k : Fin m, ContDiffOn ℝ j
          (fun τ ↦ timeInt k.1 (fun _ y ↦ D0 (b k) y) τ x) (Icc 0 T) := fun k ↦
        contDiffOn_timeInt_constTime T (D0 (b k)) k.1 j x
      rw [show (fun τ ↦ timeInt m (D v) τ x +
            ∑ k : Fin m, timeInt k.1 (fun _ y ↦ D0 (b k) y) τ x) =
          (fun τ ↦ timeInt m (D v) τ x) +
            (fun τ ↦ ∑ k : Fin m, timeInt k.1 (fun _ y ↦ D0 (b k) y) τ x) from rfl,
        iteratedDerivWithin_add ht (uniqueDiffOn_Icc hT) (h1 t ht)
          ((ContDiffOn.sum fun k _ ↦ h2 k) t ht)]
      have hl1 : iteratedDerivWithin j (fun τ ↦ timeInt m (D v) τ x) (Icc 0 T) t =
          timeInt (m - j) (D v) t x := by
        rw [← iteratedTimeDeriv_eq_iteratedDerivWithin]
        exact iteratedTimeDeriv_timeInt hT (hD_cont v hum) hj ht hx
      have hl2 : iteratedDerivWithin j
            (fun τ ↦ ∑ k : Fin m, timeInt k.1 (fun _ y ↦ D0 (b k) y) τ x) (Icc 0 T) t =
          ∑ k : Fin m, if j ≤ k.1 then timeInt (k.1 - j) (fun _ y ↦ D0 (b k) y) t x else 0 := by
        rw [iteratedDerivWithin_fun_sum ht (uniqueDiffOn_Icc hT) fun k _ ↦ h2 k t ht]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← iteratedTimeDeriv_eq_iteratedDerivWithin]
        exact iteratedTimeDeriv_timeInt_constTime hT (hD0_cont (b k) (hb k.1 k.2)) k.1 j ht hx
      rw [hl1, hl2]
    have hrhs : D (iteratedTimeDeriv T j u) t x = timeInt (m - j) (D v) t x +
        ∑ k : Fin m, if j ≤ k.1 then timeInt (k.1 - j) (fun _ y ↦ D0 (b k) y) t x else 0 := by
      have heq : ∀ τ ∈ Icc 0 T, ∀ y ∈ Icc 0 ℓ,
          iteratedTimeDeriv T j u τ y =
            (timeInt (m - j) v + ∑ k : Fin m, gTerm j k) τ y := fun τ hτ y hy ↦ by
        simpa [Finset.sum_apply] using hiter_eq j hj τ hτ y hy
      rw [hD_congr (iteratedTimeDeriv T j u) _ heq t ht x hx,
        hD_add (timeInt (m - j) v) (∑ k : Fin m, gTerm j k) (hum.timeInt hT hℓ (m - j))
          (isC12On_finsetSum hT hℓ Finset.univ fun k _ ↦ hgTerm_c12 j k) t ht x hx,
        hD_timeInt v hum (m - j) t ht x hx,
        spatial_op_finsetSum D hD_zero hD_add hT hℓ Finset.univ (fun k _ ↦ hgTerm_c12 j k) ht hx]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : j ≤ k.1
      · simp only [gTerm, hjk, ↓reduceIte]
        rw [hD_timeInt (fun _ y ↦ b k y) (isC12On_constTime hℓ (hb k.1 k.2)) (k.1 - j) t ht x hx]
        exact timeInt_congr_Icc
          (fun τ hτ y hy ↦ hD_constTime (b k) (hb k.1 k.2) τ hτ y hy) (k.1 - j) ht hx
      · simp only [gTerm, hjk, ↓reduceIte]; exact hD_zero t ht x hx
    exact hlhs.trans hrhs.symm
  have hD_deriv : ∀ j < m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun τ ↦ D (iteratedTimeDeriv T j u) τ x)
        (D (iteratedTimeDeriv T (j + 1) u) t x) (Icc 0 T) t := by
    intro j hj t ht x hx
    have hd := ((hD_cd x hx).differentiableOn_iteratedDerivWithin
      (Nat.cast_lt.mpr hj) (uniqueDiffOn_Icc hT) t ht).hasDerivWithinAt
    rw [← iteratedDerivWithin_succ, ← iteratedTimeDeriv_eq_iteratedDerivWithin] at hd
    have hcongr_fn : ∀ τ ∈ Icc 0 T,
        D (iteratedTimeDeriv T j u) τ x =
          iteratedDerivWithin j (fun s ↦ D u s x) (Icc 0 T) τ := fun τ hτ ↦ by
      rw [← hD_comm j hj.le τ hτ x hx, iteratedTimeDeriv_eq_iteratedDerivWithin]
    rw [← hD_comm (j + 1) hj t ht x hx]
    exact hd.congr (fun τ hτ ↦ hcongr_fn τ hτ) (hcongr_fn t ht)
  exact ⟨h_isC12, hD_cd, hD_comm, hD_deriv⟩

private lemma vandermonde_dx_core {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {m : ℕ}
    {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    (hut : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T))
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u)) :
    (∀ j ≤ m, IsC12On T ℓ (iteratedTimeDeriv T j u)) ∧
    (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun τ ↦ dx ℓ u τ x) (Icc 0 T)) ∧
    (∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      iteratedTimeDeriv T j (dx ℓ u) t x = dx ℓ (iteratedTimeDeriv T j u) t x) ∧
    (∀ j < m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun τ ↦ dx ℓ (iteratedTimeDeriv T j u) τ x)
        (dx ℓ (iteratedTimeDeriv T (j + 1) u) t x) (Icc 0 T) t) := by
  obtain ⟨hb, hu_eq⟩ := vandermonde_decompose hT hℓ hu hut hum
  have hudiff := uniqueDiffOn_Icc hℓ
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  exact spatial_commute_core hT hℓ hum (dx ℓ) (fun b ↦ derivWithin b (Icc 0 ℓ))
    (fun _ hw ↦ hw.continuousOn_dx) (fun _ _ h t ht x hx ↦ dx_congr_Icc h ht hx)
    (fun _ _ _ _ ↦ dx_zero _ _ _) (fun _ _ hw₁ hw₂ t ht x hx ↦ hw₁.dx_add hℓ hw₂ ht hx)
    (fun _ hw k t ht x hx ↦ dx_timeInt hT hℓ hw k ht hx)
    (fun _ _ _ _ _ _ ↦ by rw [dx_def])
    (fun b hbc ↦ ((contDiffOn_succ_iff_derivWithin hudiff).mp (h2 ▸ hbc)).2.2.continuousOn)
    hb hu_eq

private lemma vandermonde_dxx_core {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {m : ℕ}
    {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    (hut : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T))
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u)) :
    (∀ j ≤ m, IsC12On T ℓ (iteratedTimeDeriv T j u)) ∧
    (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun τ ↦ dxx ℓ u τ x) (Icc 0 T)) ∧
    (∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      iteratedTimeDeriv T j (dxx ℓ u) t x = dxx ℓ (iteratedTimeDeriv T j u) t x) ∧
    (∀ j < m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun τ ↦ dxx ℓ (iteratedTimeDeriv T j u) τ x)
        (dxx ℓ (iteratedTimeDeriv T (j + 1) u) t x) (Icc 0 T) t) := by
  obtain ⟨hb, hu_eq⟩ := vandermonde_decompose hT hℓ hu hut hum
  have hudiff := uniqueDiffOn_Icc hℓ
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  exact spatial_commute_core hT hℓ hum (dxx ℓ)
    (fun b ↦ derivWithin (derivWithin b (Icc 0 ℓ)) (Icc 0 ℓ))
    (fun _ hw ↦ hw.continuousOn_dxx) (fun _ _ h t ht x hx ↦ dxx_congr_Icc h ht hx)
    (fun _ _ _ _ ↦ dxx_zero _ _ _) (fun _ _ hw₁ hw₂ t ht x hx ↦ hw₁.dxx_add hℓ hw₂ ht hx)
    (fun _ hw k t ht x hx ↦ dxx_timeInt hT hℓ hw k ht hx)
    (fun _ _ _ _ _ _ ↦ by
      rw [dxx_def]; exact derivWithin_congr (fun _ _ ↦ by rw [dx_def]) (by rw [dx_def]))
    (fun b hbc ↦ ((contDiffOn_one_iff_derivWithin hudiff).mp
      ((contDiffOn_succ_iff_derivWithin hudiff).mp (h2 ▸ hbc)).2.2).2)
    hb hu_eq

/-- Vandermonde iterated time-derivative regularity and mixed partial commutation:
under `u ∈ C^{1,2}`, `t ↦ u(t, x) ∈ C^m`, and `∂_t^m u ∈ C^{1,2}`, every intermediate
`∂_t^j u` (`j ≤ m`) is `C^{1,2}`, `∂_t^j` commutes with `∂_x`, `t ↦ ∂_x u(t, x) ∈ C^m`, and
both `∂_x(∂_t^j u)` and `∂_x^2(∂_t^j u)` are time-differentiable for `j < m`. -/
theorem vandermonde_timeDeriv_properties {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {m : ℕ}
    {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    (hut : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T))
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u)) :
    (∀ j ≤ m, IsC12On T ℓ (iteratedTimeDeriv T j u)) ∧
    (∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      iteratedTimeDeriv T j (dx ℓ u) t x = dx ℓ (iteratedTimeDeriv T j u) t x) ∧
    (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun τ ↦ dx ℓ u τ x) (Icc 0 T)) ∧
    (∀ j < m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun τ ↦ dx ℓ (iteratedTimeDeriv T j u) τ x)
        (dx ℓ (iteratedTimeDeriv T (j + 1) u) t x) (Icc 0 T) t) ∧
    (∀ j < m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun τ ↦ dxx ℓ (iteratedTimeDeriv T j u) τ x)
        (dxx ℓ (iteratedTimeDeriv T (j + 1) u) t x) (Icc 0 T) t) :=
  let hdx := vandermonde_dx_core hT hℓ hu hut hum
  let hdxx := vandermonde_dxx_core hT hℓ hu hut hum
  ⟨hdx.1, hdx.2.2.1, hdx.2.1, hdx.2.2.2, hdxx.2.2.2⟩

/-- Commutation of `iteratedTimeDeriv T j` and `dxx ℓ` for `j ≤ m` under the Vandermonde
regularity hypotheses. -/
theorem iteratedTimeDeriv_dxx_eq {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {m : ℕ}
    {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    (hut : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T))
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u))
    {j : ℕ} (hj : j ≤ m) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    iteratedTimeDeriv T j (dxx ℓ u) t x = dxx ℓ (iteratedTimeDeriv T j u) t x :=
  (vandermonde_dxx_core hT hℓ hu hut hum).2.2.1 j hj t ht x hx

/-- Under the Vandermonde regularity hypotheses, `t ↦ dxx ℓ u t x` is `C^m([0, T]; E)`. -/
theorem contDiffOn_dxx_t {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {m : ℕ}
    {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    (hut : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T))
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u))
    {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    ContDiffOn ℝ m (fun τ ↦ dxx ℓ u τ x) (Icc 0 T) :=
  (vandermonde_dxx_core hT hℓ hu hut hum).2.1 x hx

end Complete

end Vandermonde

/-! ### 2. PDE Differentiation Corollaries and Initial-Value Vanishing -/

section PDEDifferentiation

private lemma iteratedTimeDeriv_zero_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (j : ℕ) (t x : ℝ) : iteratedTimeDeriv T j (0 : ℝ → ℝ → E) t x = 0 := by
  rw [iteratedTimeDeriv_eq_iteratedDerivWithin]
  exact iteratedDerivWithin_const_zero

private lemma hasDerivWithinAt_iteratedTimeDeriv_of_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) {m : ℕ}
    {f : ℝ → ℝ → E} {x : ℝ} (hf : ContDiffOn ℝ m (fun τ ↦ f τ x) (Icc 0 T))
    {j : ℕ} (hj : j < m) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ iteratedTimeDeriv T j f τ x)
      (iteratedTimeDeriv T (j + 1) f t x) (Icc 0 T) t := by
  have hd := (hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hj)
    (uniqueDiffOn_Icc hT) t ht).hasDerivWithinAt
  rw [← iteratedDerivWithin_succ, ← iteratedTimeDeriv_eq_iteratedDerivWithin] at hd
  exact hd.congr (fun τ _ ↦ iteratedTimeDeriv_eq_iteratedDerivWithin T j f τ x)
    (iteratedTimeDeriv_eq_iteratedDerivWithin T j f t x)

/-- Termwise time differentiation of `σ ∂_t u - ∂_x^2 u + r(x) ∂_x u + P(x) u = f(t, x)`
for all orders `j ≤ m` on `[0, T] × [0, ℓ]`. -/
theorem advectionEvolution_iteratedTimeDeriv {σ : ℂ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {m : ℕ} {r P : ℝ → ℂ} {u f : ℝ → ℝ → ℂ}
    (hu : IsC12On T ℓ u)
    (hut : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T))
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u))
    (hft : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ f t x) (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      σ * dt T u t x - dxx ℓ u t x + r x * dx ℓ u t x + P x * u t x = f t x) :
    ∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      σ * dt T (iteratedTimeDeriv T j u) t x -
        dxx ℓ (iteratedTimeDeriv T j u) t x +
        r x * dx ℓ (iteratedTimeDeriv T j u) t x +
        P x * iteratedTimeDeriv T j u t x = iteratedTimeDeriv T j f t x := by
  obtain ⟨h_c12, _, _, hdx_deriv, hdxx_deriv⟩ :=
    vandermonde_timeDeriv_properties hT hℓ hu hut hum
  intro j
  induction j with
  | zero => intro _ t ht x hx; simpa using hsol t ht x hx
  | succ j ih =>
      intro hj1 t ht x hx
      have hj : j < m := hj1
      have hIH : ∀ τ ∈ Icc 0 T,
          σ * dt T (iteratedTimeDeriv T j u) τ x -
            dxx ℓ (iteratedTimeDeriv T j u) τ x +
            r x * dx ℓ (iteratedTimeDeriv T j u) τ x +
            P x * iteratedTimeDeriv T j u τ x = iteratedTimeDeriv T j f τ x :=
        fun τ hτ ↦ ih hj.le τ hτ x hx
      have h1 : HasDerivWithinAt (fun τ ↦ dt T (iteratedTimeDeriv T j u) τ x)
          (dt T (iteratedTimeDeriv T (j + 1) u) t x) (Icc 0 T) t := by
        simpa only [iteratedTimeDeriv_succ] using (h_c12 (j + 1) hj1).hasDerivWithinAt_t ht hx
      have h2 := hdxx_deriv j hj t ht x hx
      have h3 := hdx_deriv j hj t ht x hx
      have h4 : HasDerivWithinAt (fun τ ↦ iteratedTimeDeriv T j u τ x)
          (iteratedTimeDeriv T (j + 1) u t x) (Icc 0 T) t := by
        simpa only [iteratedTimeDeriv_succ] using (h_c12 j hj.le).hasDerivWithinAt_t ht hx
      have hLHS : HasDerivWithinAt (fun τ ↦
            σ * dt T (iteratedTimeDeriv T j u) τ x -
              dxx ℓ (iteratedTimeDeriv T j u) τ x +
              r x * dx ℓ (iteratedTimeDeriv T j u) τ x +
              P x * iteratedTimeDeriv T j u τ x)
          (σ * dt T (iteratedTimeDeriv T (j + 1) u) t x -
            dxx ℓ (iteratedTimeDeriv T (j + 1) u) t x +
            r x * dx ℓ (iteratedTimeDeriv T (j + 1) u) t x +
            P x * iteratedTimeDeriv T (j + 1) u t x) (Icc 0 T) t :=
        (((h1.const_mul σ).sub h2).add (h3.const_mul (r x))).add (h4.const_mul (P x))
      have hRHS := hasDerivWithinAt_iteratedTimeDeriv_of_contDiffOn hT (hft x hx) hj ht
      exact ((hLHS.congr (fun τ hτ ↦ (hIH τ hτ).symm) (hIH t ht).symm).derivWithin
        (uniqueDiffOn_Icc hT t ht)).symm.trans (hRHS.derivWithin (uniqueDiffOn_Icc hT t ht))

private lemma eq_zero_Icc_of_Ioo_x {T ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ → ℂ}
    (hu : IsC12On T ℓ u) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hinit : ∀ x ∈ Ioo 0 ℓ, u t x = 0) :
    ∀ x ∈ Icc 0 ℓ, u t x = 0 :=
  Set.EqOn.of_subset_closure hinit
    (hu.continuousOn.comp (Continuous.continuousOn (Continuous.prodMk_right t))
      (fun x hx ↦ ⟨ht, hx⟩))
    continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hℓ.ne])

private lemma dx_eq_zero_at_slice {ℓ : ℝ} {v : ℝ → ℝ → ℂ} {t : ℝ}
    (hv : ∀ y ∈ Icc 0 ℓ, v t y = 0) {x : ℝ} (hx : x ∈ Icc 0 ℓ) : dx ℓ v t x = 0 := by
  rw [dx_def, derivWithin_congr (fun z hz ↦ hv z hz) (hv x hx)]; simp

private lemma dxx_eq_zero_at_slice {ℓ : ℝ} {v : ℝ → ℝ → ℂ} {t : ℝ}
    (hv : ∀ y ∈ Icc 0 ℓ, v t y = 0) {x : ℝ} (hx : x ∈ Icc 0 ℓ) : dxx ℓ v t x = 0 := by
  rw [dxx_def, derivWithin_congr (fun y hy ↦ dx_eq_zero_at_slice hv hy)
    (dx_eq_zero_at_slice hv hx)]
  simp

private lemma iteratedTimeDeriv_zero_of_advection_Icc {σ : ℂ} (hσ : σ ≠ 0) {T ℓ : ℝ}
    (hT : 0 < T) {m : ℕ} {r P : ℝ → ℂ} {u : ℝ → ℝ → ℂ}
    (hsol : ∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      σ * dt T (iteratedTimeDeriv T j u) t x -
        dxx ℓ (iteratedTimeDeriv T j u) t x +
        r x * dx ℓ (iteratedTimeDeriv T j u) t x +
        P x * iteratedTimeDeriv T j u t x = 0)
    (hinit : ∀ x ∈ Icc 0 ℓ, u 0 x = 0) :
    ∀ j ≤ m, ∀ x ∈ Icc 0 ℓ, iteratedTimeDeriv T j u 0 x = 0 := by
  intro j
  induction j with
  | zero => intro _ x hx; simpa using hinit x hx
  | succ j ih =>
      intro hj1 x hx
      have hj := ih (Nat.le_of_succ_le hj1)
      have hpde := hsol j (Nat.le_of_succ_le hj1) 0 (left_mem_Icc.mpr hT.le) x hx
      rw [dxx_eq_zero_at_slice hj hx, dx_eq_zero_at_slice hj hx, hj x hx,
        mul_zero, mul_zero, sub_zero, add_zero, add_zero] at hpde
      simpa only [iteratedTimeDeriv_succ] using mul_eq_zero.mp hpde |>.resolve_left hσ

/-- Differentiating `scalarEvolutionOp σ T ℓ P u = 0` gives `scalarEvolutionOp` vanishing for
all `iteratedTimeDeriv T j u` with `j ≤ m` on `[0, T] × [0, ℓ]`. -/
theorem scalarEvolutionOp_iteratedTimeDeriv {σ : ℂ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {m : ℕ} {P : ℝ → ℂ} (hP : ContinuousOn P (Icc 0 ℓ)) {u : ℝ → ℝ → ℂ}
    (hu : IsC12On T ℓ u)
    (hut : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T))
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u))
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp σ T ℓ P u t x = 0) :
    ∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      scalarEvolutionOp σ T ℓ P (iteratedTimeDeriv T j u) t x = 0 := by
  have hIcc := scalarEvolutionOp_eqOn_Icc_of_Ioo hT hℓ hP hu hsol
  have hres := advectionEvolution_iteratedTimeDeriv hT hℓ hu hut hum (r := 0) (f := 0)
    (fun _ _ ↦ contDiffOn_const) fun t ht x hx ↦ by
      simpa [scalarEvolutionOp_def] using hIcc t ht x hx
  intro j hj t ht x hx
  have h := hres j hj t ht x hx
  rw [iteratedTimeDeriv_zero_fun] at h
  simpa [scalarEvolutionOp_def] using h

/-- Under the literal `C^{1,2}` and `m`-fold time-regularity assumptions on a homogeneous
`scalarEvolutionOp` solution with zero initial data `u(0, ·) = 0`, all `iteratedTimeDeriv T j u`
(`j ≤ m`) vanish identically at `t = 0`, and `iteratedTimeDeriv T j (dx ℓ u) 0 0 = 0`. -/
theorem iteratedTimeDeriv_zero_of_scalarEvolutionOp {σ : ℂ} (hσ : σ ≠ 0)
    {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {m : ℕ} {P : ℝ → ℂ}
    (hP : ContinuousOn P (Icc 0 ℓ)) {u : ℝ → ℝ → ℂ}
    (hu : IsC12On T ℓ u)
    (hut : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T))
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u))
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp σ T ℓ P u t x = 0)
    (hinit : ∀ x ∈ Ioo 0 ℓ, u 0 x = 0) :
    (∀ j ≤ m, ∀ x ∈ Icc 0 ℓ, iteratedTimeDeriv T j u 0 x = 0) ∧
    (∀ j ≤ m, iteratedTimeDeriv T j (dx ℓ u) 0 0 = 0) := by
  have hpde := scalarEvolutionOp_iteratedTimeDeriv hT hℓ hP hu hut hum hsol
  have hzero := iteratedTimeDeriv_zero_of_advection_Icc hσ hT (r := 0)
    (fun j hj t ht x hx ↦ by
      have h := hpde j hj t ht x hx
      rw [scalarEvolutionOp_def] at h
      simpa only [Pi.zero_apply, zero_mul, add_zero] using h)
    (eq_zero_Icc_of_Ioo_x hℓ hu (left_mem_Icc.mpr hT.le) hinit)
  refine ⟨hzero, fun j hj ↦ ?_⟩
  rw [(vandermonde_timeDeriv_properties hT hℓ hu hut hum).2.1 j hj 0
    (left_mem_Icc.mpr hT.le) 0 (left_mem_Icc.mpr hℓ.le)]
  exact dx_eq_zero_at_slice (hzero j hj) (left_mem_Icc.mpr hℓ.le)

/-- Differentiating the homogeneous advection evolution equation
`σ ∂_t u - ∂_x^2 u + r(x) ∂_x u + P(x) u = 0` yields the same PDE for `iteratedTimeDeriv T j u`
for all `j ≤ m` on `[0, T] × [0, ℓ]`. -/
theorem advection_iteratedTimeDeriv {σ : ℂ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {m : ℕ} {r P : ℝ → ℂ} (hr : ContinuousOn r (Icc 0 ℓ)) (hP : ContinuousOn P (Icc 0 ℓ))
    {u : ℝ → ℝ → ℂ} (hu : IsC12On T ℓ u)
    (hut : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T))
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u))
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      σ * dt T u t x - dxx ℓ u t x + r x * dx ℓ u t x + P x * u t x = 0) :
    ∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      σ * dt T (iteratedTimeDeriv T j u) t x -
        dxx ℓ (iteratedTimeDeriv T j u) t x +
        r x * dx ℓ (iteratedTimeDeriv T j u) t x +
        P x * iteratedTimeDeriv T j u t x = 0 := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      σ * dt T u p.1 p.2 - dxx ℓ u p.1 p.2 + r p.2 * dx ℓ u p.1 p.2 + P p.2 * u p.1 p.2)
      (Icc 0 T ×ˢ Icc 0 ℓ) :=
    (((continuousOn_const.mul hu.continuousOn_dt).sub hu.continuousOn_dxx).add
      ((hr.comp continuous_snd.continuousOn (fun _ (hp : _ ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦ hp.2)).mul
        hu.continuousOn_dx)).add
      ((hP.comp continuous_snd.continuousOn (fun _ (hp : _ ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦ hp.2)).mul
        hu.continuousOn)
  have hsub : EqOn (fun p : ℝ × ℝ ↦
        σ * dt T u p.1 p.2 - dxx ℓ u p.1 p.2 + r p.2 * dx ℓ u p.1 p.2 + P p.2 * u p.1 p.2)
      0 (Ioo 0 T ×ˢ Ioo 0 ℓ) := fun p hp ↦ hsol p.1 hp.1 p.2 hp.2
  have hIcc := hsub.of_subset_closure hcont continuousOn_const
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    (by rw [closure_prod_eq, closure_Ioo hT.ne, closure_Ioo hℓ.ne])
  have hres := advectionEvolution_iteratedTimeDeriv hT hℓ hu hut hum (f := 0)
    (fun _ _ ↦ contDiffOn_const) fun t ht x hx ↦ hIcc (mk_mem_prod ht hx)
  intro j hj t ht x hx
  exact (hres j hj t ht x hx).trans (iteratedTimeDeriv_zero_fun T j t x)

/-- Under the literal `C^{1,2}` and `m`-fold time-regularity assumptions on a homogeneous
advection-diffusion solution with zero initial data `u(0, ·) = 0`, all `iteratedTimeDeriv T j u`
(`j ≤ m`) vanish identically at `t = 0`, and `iteratedTimeDeriv T j (dx ℓ u) 0 0 = 0`. -/
theorem iteratedTimeDeriv_zero_of_advection {σ : ℂ} (hσ : σ ≠ 0)
    {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {m : ℕ} {r P : ℝ → ℂ}
    (hr : ContinuousOn r (Icc 0 ℓ)) (hP : ContinuousOn P (Icc 0 ℓ)) {u : ℝ → ℝ → ℂ}
    (hu : IsC12On T ℓ u)
    (hut : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T))
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u))
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      σ * dt T u t x - dxx ℓ u t x + r x * dx ℓ u t x + P x * u t x = 0)
    (hinit : ∀ x ∈ Ioo 0 ℓ, u 0 x = 0) :
    (∀ j ≤ m, ∀ x ∈ Icc 0 ℓ, iteratedTimeDeriv T j u 0 x = 0) ∧
    (∀ j ≤ m, iteratedTimeDeriv T j (dx ℓ u) 0 0 = 0) := by
  have hpde := advection_iteratedTimeDeriv hT hℓ hr hP hu hut hum hsol
  have hzero := iteratedTimeDeriv_zero_of_advection_Icc hσ hT hpde
    (eq_zero_Icc_of_Ioo_x hℓ hu (left_mem_Icc.mpr hT.le) hinit)
  refine ⟨hzero, fun j hj ↦ ?_⟩
  rw [(vandermonde_timeDeriv_properties hT hℓ hu hut hum).2.1 j hj 0
    (left_mem_Icc.mpr hT.le) 0 (left_mem_Icc.mpr hℓ.le)]
  exact dx_eq_zero_at_slice (hzero j hj) (left_mem_Icc.mpr hℓ.le)

/-- Differentiating an inhomogeneous evolution equation
`scalarEvolutionOp σ T ℓ Q w t x = -R t * g x` up to order `m`, together with vanishing of
`∂_t^j w(0, ·)` when `w(0, ·) = 0` and `∂_t^j R(0) = 0` for `j < m`. -/
theorem scalarEvolutionOp_inhomog_iteratedTimeDeriv {σ : ℂ} (hσ : σ ≠ 0)
    {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {m : ℕ} {Q g R : ℝ → ℂ}
    (hQ : ContinuousOn Q (Icc 0 ℓ)) (hg : ContinuousOn g (Icc 0 ℓ))
    (hR : ContDiffOn ℝ m R (Icc 0 T)) {w : ℝ → ℝ → ℂ}
    (hw : IsC12On T ℓ w)
    (hwt : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ w t x) (Icc 0 T))
    (hwm : IsC12On T ℓ (iteratedTimeDeriv T m w))
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      scalarEvolutionOp σ T ℓ Q w t x = -R t * g x)
    (hinit_w : ∀ x ∈ Ioo 0 ℓ, w 0 x = 0)
    (hinit_R : ∀ j < m, iteratedDerivWithin j R (Icc 0 T) 0 = 0) :
    (∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      scalarEvolutionOp σ T ℓ Q (iteratedTimeDeriv T j w) t x =
        -(iteratedDerivWithin j R (Icc 0 T) t) * g x) ∧
    (∀ j ≤ m, ∀ x ∈ Icc 0 ℓ, iteratedTimeDeriv T j w 0 x = 0) := by
  let f : ℝ → ℝ → ℂ := fun t x ↦ -R t * g x
  have hf_cont : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    (hR.continuousOn.neg.comp continuous_fst.continuousOn
      (fun _ (hp : _ ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦ hp.1)).mul
      (hg.comp continuous_snd.continuousOn (fun _ (hp : _ ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦ hp.2))
  have hLHS : ContinuousOn (Function.uncurry (scalarEvolutionOp σ T ℓ Q w))
      (Icc 0 T ×ˢ Icc 0 ℓ) := by
    have hQp : ContinuousOn (fun p : ℝ × ℝ ↦ Q p.2) (Icc 0 T ×ˢ Icc 0 ℓ) :=
      hQ.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    refine (((continuousOn_const (c := σ)).mul hw.continuousOn_dt).sub
      hw.continuousOn_dxx).add (hQp.mul hw.continuousOn) |>.congr fun p _ ↦ ?_
    simp only [Function.uncurry, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, scalarEvolutionOp_def]
  have hsub : EqOn (fun p : ℝ × ℝ ↦ scalarEvolutionOp σ T ℓ Q w p.1 p.2 - f p.1 p.2)
      0 (Ioo 0 T ×ˢ Ioo 0 ℓ) := fun p hp ↦ sub_eq_zero.mpr (hsol p.1 hp.1 p.2 hp.2)
  have hIcc_diff := hsub.of_subset_closure (hLHS.sub hf_cont) continuousOn_const
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    (by rw [closure_prod_eq, closure_Ioo hT.ne, closure_Ioo hℓ.ne])
  have hf_deriv : ∀ j : ℕ, ∀ t x : ℝ,
      iteratedTimeDeriv T j f t x = -(iteratedDerivWithin j R (Icc 0 T) t) * g x := by
    intro j t x
    rw [iteratedTimeDeriv_eq_iteratedDerivWithin,
      show (fun τ ↦ f τ x) = fun τ ↦ (-R τ) * g x from rfl,
      iteratedDerivWithin_mul_const_field, iteratedDerivWithin_fun_neg]
  have hres := advectionEvolution_iteratedTimeDeriv hT hℓ hw hwt hwm (r := 0) (P := Q) (f := f)
    (fun x _ ↦ hR.neg.mul contDiffOn_const)
    fun t ht x hx ↦ by
      simpa [scalarEvolutionOp_def, f] using sub_eq_zero.mp (hIcc_diff (mk_mem_prod ht hx))
  have hpde : ∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      scalarEvolutionOp σ T ℓ Q (iteratedTimeDeriv T j w) t x =
        -(iteratedDerivWithin j R (Icc 0 T) t) * g x := fun j hj t ht x hx ↦ by
    have h := hres j hj t ht x hx
    rw [hf_deriv] at h
    simpa [scalarEvolutionOp_def] using h
  refine ⟨hpde, ?_⟩
  have hinit_Icc := eq_zero_Icc_of_Ioo_x hℓ hw (left_mem_Icc.mpr hT.le) hinit_w
  intro j
  induction j with
  | zero => intro _ x hx; simpa using hinit_Icc x hx
  | succ j ih =>
      intro hj1 x hx
      have hj := ih (Nat.le_of_succ_le hj1)
      have heq := hpde j (Nat.le_of_succ_le hj1) 0 (left_mem_Icc.mpr hT.le) x hx
      rw [scalarEvolutionOp_def, dxx_eq_zero_at_slice hj hx, hj x hx,
        hinit_R j hj1] at heq
      simp only [sub_zero, mul_zero, add_zero, neg_zero, zero_mul] at heq
      simpa only [iteratedTimeDeriv_succ] using mul_eq_zero.mp heq |>.resolve_left hσ

end PDEDifferentiation

end Papers.arxiv_2407_12205
