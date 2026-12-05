module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Bobadilla Osses, Mauricio Godoy
   Molina, "Left-invariant distributions and metric Hamiltonians on ${\rm SL}(n,{\mathbb R})$
   induced by its Killing form", arXiv:2410.15478, https://arxiv.org/abs/2410.15478. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.HorizontalDistribution
public import Papers.arxiv_2410_15478.CommutingHamiltonians
public import Papers.arxiv_2410_15478.MetricHamiltonian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Coordinate Hamiltonian Flows, Determinant Invariance, and Horizontality (`SL(n, ℝ)`)

Formalization of Corollary 4.2 (`\eqref{eq:Hamsys}`) of Section 4 of Abraham
Bobadilla Osses and Mauricio Godoy Molina, *Left-invariant distributions and metric Hamiltonians on
$\mathrm{SL}(n, \mathbb{R})$ induced by its Killing form* (`arXiv:2410.15478v1`), under standard
Lean axioms:

1. **Velocity factorization in `D_I`**: for any `(a, Λ)`, the matrix partial derivative
   `partialMatLambda (coordHamiltonian n I) a Λ` factors as `a * (hamVelocity n hn I a Λ : Mat)`,
   with `hamVelocity n hn I a Λ ∈ subspaceCI n hn I` (traceless and in the distribution subspace).
2. **Determinant conservation and lift to `SL(n, ℝ)`**: along any solution `(a, Λ)` of
   `coordHamiltonianSystem n I a Λ A₀.1 Λ₀` starting at `A₀ ∈ SL(n, ℝ)`, Jacobi's adjugate formula
   gives `d/dt det(a t) = trace(adjugate (a t) * a t * hamVelocity ...) = 0`, so `(a t).det = 1`
   for all `t : ℝ`, yielding a smooth lift `slLiftCurve : ℝ → SL(n, ℝ)` that is a horizontal curve
   for `slDistribution n hn I`.
3. **Line-456 initial-point erratum witness**: `corollary42_line456_initial_point_erratum_witness`
   witnesses that `1 ∈ SL(n, ℝ)` does not belong to `sl (Fin n) ℝ` (`2 ≤ n`), whereas
   `0 ∈ sl (Fin n) ℝ` does not belong to `SL(n, ℝ)`.

## Main declarations

* `Papers.arxiv_2410_15478.hamVelocity`, `hamVelocity_mem_subspaceCI`
* `Papers.arxiv_2410_15478.partialMatLambda_coordHamiltonian_eq_mul`
* `Papers.arxiv_2410_15478.det_eq_one_of_coordHamiltonianSystem`
* `Papers.arxiv_2410_15478.slLiftCurve`,
  `Papers.arxiv_2410_15478.isHorizontalCurve_of_coordHamiltonianSystem`
* `Papers.arxiv_2410_15478.corollary42_line456_initial_point_erratum_witness`

## Source correspondence

* `main.tex` (`arXiv:2410.15478v1`), Section `\label{sec:ham}`:
  Corollary 4.2 (`\eqref{eq:Hamsys}`, lines 453–462).

## Formalization Notes

* Line 456 of `main.tex` writes `(a_{i,j}^0) \in \mathfrak{g}` and `\lambda = (\lambda_{i,j}^0) \in
  \mathfrak{g}^*` in place of `a^0 \in G = \mathrm{SL}(n, \mathbb{R})` and `\lambda^0 \in T_{a^0}^*
  G` (`corollary42_line456_initial_point_erratum_witness`).
-/

public section

namespace Papers.arxiv_2410_15478

open LieAlgebra.SpecialLinear Matrix Matrix.SpecialLinearGroup Manifold TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ## 1. Velocity factorization in `subspaceCI` -/

section VelocityFactorization

private lemma coe_sum_sl {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → sl (Fin n) ℝ) :
    ((∑ k ∈ s, f k : sl (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      ∑ k ∈ s, (f k : Matrix (Fin n) (Fin n) ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ZeroMemClass.coe_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, AddMemClass.coe_add, ih]

/-- Empty-set velocity `V_∅(a, Λ) ∈ sl (Fin n) ℝ` such that `∂ℋ_∅ / ∂Λ = a * V_∅(a, Λ)`. -/
noncomputable def hamVelocityEmpty (n : ℕ) (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    sl (Fin n) ℝ :=
  ∑ r : Fin (n * (n - 1) / 2),
    ((∑ i : Fin n, a i (lexUpperTriEquiv n r).1.2 * Λ i (lexUpperTriEquiv n r).1.1) • eOne r +
      (∑ i : Fin n, a i (lexUpperTriEquiv n r).1.1 * Λ i (lexUpperTriEquiv n r).1.2) • eTwo r)

theorem hamVelocityEmpty_def (n : ℕ) (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    hamVelocityEmpty n a Λ =
      ∑ r : Fin (n * (n - 1) / 2),
        ((∑ i : Fin n,
            a i (lexUpperTriEquiv n r).1.2 * Λ i (lexUpperTriEquiv n r).1.1) • eOne r +
          (∑ i : Fin n,
            a i (lexUpperTriEquiv n r).1.1 * Λ i (lexUpperTriEquiv n r).1.2) • eTwo r) := by
  rfl

private lemma hamVelocityEmpty_mem_subspaceCI {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) : hamVelocityEmpty n a Λ ∈ subspaceCI n hn I := by
  refine Submodule.sum_mem _ fun r _ ↦ Submodule.add_mem _ ?_ ?_
  · have he1 : eOne r = (1 / 2 : ℝ) • (vecX r + vecY r) := by
      apply Subtype.ext; ext i j
      simp only [SetLike.val_smul, AddMemClass.coe_add, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sub_apply, val_vecX, val_vecY, smul_eq_mul]; ring
    rw [he1]; refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_))
    · rw [subspaceCI_def]
      exact Submodule.subset_span ⟨.inl r, familyCI_inl hn I r⟩
    · rw [subspaceCI_def]
      exact Submodule.subset_span ⟨.inr (.inl r), familyCI_inr_inl hn I r⟩
  · have he2 : eTwo r = (1 / 2 : ℝ) • (vecX r - vecY r) := by
      apply Subtype.ext; ext i j
      simp only [SetLike.val_smul, AddSubgroupClass.coe_sub, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.add_apply, val_vecX, val_vecY, smul_eq_mul]; ring
    rw [he2]; refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_))
    · rw [subspaceCI_def]
      exact Submodule.subset_span ⟨.inl r, familyCI_inl hn I r⟩
    · rw [subspaceCI_def]
      exact Submodule.subset_span ⟨.inr (.inl r), familyCI_inr_inl hn I r⟩

private lemma hamVelocityEmpty_val (n : ℕ) (a Λ : Matrix (Fin n) (Fin n) ℝ) (k t : Fin n) :
    (hamVelocityEmpty n a Λ : Matrix (Fin n) (Fin n) ℝ) k t =
      if k = t then 0 else ∑ i : Fin n, a i t * Λ i k := by
  rw [hamVelocityEmpty_def, coe_sum_sl, Matrix.sum_apply]
  have hterm : ∀ r : Fin (n * (n - 1) / 2),
      (((∑ i : Fin n, a i (lexUpperTriEquiv n r).1.2 * Λ i (lexUpperTriEquiv n r).1.1) •
            eOne r +
          (∑ i : Fin n, a i (lexUpperTriEquiv n r).1.1 * Λ i (lexUpperTriEquiv n r).1.2) •
            eTwo r : sl (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) k t =
        (if (lexUpperTriEquiv n r).1 = (k, t) then ∑ i : Fin n, a i t * Λ i k else 0) +
          (if (lexUpperTriEquiv n r).1 = (t, k) then ∑ i : Fin n, a i t * Λ i k else 0) := by
    intro r
    simp only [AddMemClass.coe_add, SetLike.val_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, eOne_apply, eTwo_apply]
    rcases eq_or_ne (lexUpperTriEquiv n r).1 (k, t) with h1 | h1
    · have hlt := (lexUpperTriEquiv n r).2
      rw [h1] at hlt
      have hkt_ne : k ≠ t := hlt.ne
      rw [h1]
      simp [hkt_ne, hkt_ne.symm]
    · rcases eq_or_ne (lexUpperTriEquiv n r).1 (t, k) with h2 | h2
      · have hlt := (lexUpperTriEquiv n r).2
        rw [h2] at hlt
        have htk_ne : t ≠ k := hlt.ne
        rw [h2]
        simp [htk_ne, htk_ne.symm]
      · have h1a : ¬ ((lexUpperTriEquiv n r).1.1 = k ∧ (lexUpperTriEquiv n r).1.2 = t) := by
          rintro ⟨ha, hb⟩; exact h1 (Prod.ext ha hb)
        have h2a : ¬ ((lexUpperTriEquiv n r).1.2 = k ∧ (lexUpperTriEquiv n r).1.1 = t) := by
          rintro ⟨ha, hb⟩; exact h2 (Prod.ext hb ha)
        simp [h1, h2, h1a, h2a]
  simp_rw [hterm, Finset.sum_add_distrib]
  rcases lt_trichotomy k t with hkt | rfl | htk
  · have h1 : (∑ r : Fin (n * (n - 1) / 2),
        if (lexUpperTriEquiv n r).1 = (k, t) then ∑ i : Fin n, a i t * Λ i k else 0) =
        ∑ i : Fin n, a i t * Λ i k := by
      let r₀ : Fin (n * (n - 1) / 2) := (lexUpperTriEquiv n).symm ⟨(k, t), hkt⟩
      have hr₀ : (lexUpperTriEquiv n r₀).1 = (k, t) :=
        congrArg Subtype.val ((lexUpperTriEquiv n).apply_symm_apply _)
      rw [Finset.sum_eq_single r₀]
      · simp [hr₀]
      · intro r _ hrr₀
        exact ite_eq_right_iff.mpr fun h ↦
          False.elim (hrr₀ ((lexUpperTriEquiv n).eq_symm_apply.mpr (Subtype.ext h)))
      · simp
    have h2 : (∑ r : Fin (n * (n - 1) / 2),
        if (lexUpperTriEquiv n r).1 = (t, k) then ∑ i : Fin n, a i t * Λ i k else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      have hpq := (lexUpperTriEquiv n r).2
      rw [h] at hpq
      exact False.elim (lt_asymm hkt hpq)
    rw [h1, h2, add_zero, ite_eq_right_iff.mpr fun h ↦ False.elim (hkt.ne h)]
  · have h0 : ∀ a b : Fin n, a = b →
        ∀ r : Fin (n * (n - 1) / 2), (lexUpperTriEquiv n r).1 ≠ (a, b) := by
      rintro a _ rfl r h
      have hpq := (lexUpperTriEquiv n r).2
      rw [h] at hpq
      exact lt_irrefl _ hpq
    simp [h0 _ _ rfl]
  · have h1 : (∑ r : Fin (n * (n - 1) / 2),
        if (lexUpperTriEquiv n r).1 = (k, t) then ∑ i : Fin n, a i t * Λ i k else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      have hpq := (lexUpperTriEquiv n r).2
      rw [h] at hpq
      exact False.elim (lt_asymm htk hpq)
    have h2 : (∑ r : Fin (n * (n - 1) / 2),
        if (lexUpperTriEquiv n r).1 = (t, k) then ∑ i : Fin n, a i t * Λ i k else 0) =
        ∑ i : Fin n, a i t * Λ i k := by
      let r₀ : Fin (n * (n - 1) / 2) := (lexUpperTriEquiv n).symm ⟨(t, k), htk⟩
      have hr₀ : (lexUpperTriEquiv n r₀).1 = (t, k) :=
        congrArg Subtype.val ((lexUpperTriEquiv n).apply_symm_apply _)
      rw [Finset.sum_eq_single r₀]
      · simp [hr₀]
      · intro r _ hrr₀
        exact ite_eq_right_iff.mpr fun h ↦
          False.elim (hrr₀ ((lexUpperTriEquiv n).eq_symm_apply.mpr (Subtype.ext h)))
      · simp
    rw [h1, h2, zero_add, ite_eq_right_iff.mpr fun h ↦ False.elim (htk.ne' h)]

/-- `Z`-sector velocity `V_I^Z(a, Λ) ∈ sl (Fin n) ℝ` such that `∂ℋ_I^Z / ∂Λ = a * V_I^Z(a, Λ)`. -/
noncomputable def hamVelocityZ (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) : sl (Fin n) ℝ :=
  ∑ l : Fin I.card, (-2 * factorFt n I (I.orderEmbOfFin rfl l) a Λ) •
    vecZ hn (I.orderEmbOfFin rfl l)

theorem hamVelocityZ_def (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    hamVelocityZ n hn I a Λ =
      ∑ l : Fin I.card, (-2 * factorFt n I (I.orderEmbOfFin rfl l) a Λ) •
        vecZ hn (I.orderEmbOfFin rfl l) := by rfl

private lemma hamVelocityZ_mem_subspaceCI {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) : hamVelocityZ n hn I a Λ ∈ subspaceCI n hn I := by
  refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_
  rw [subspaceCI_def]
  exact Submodule.subset_span ⟨.inr (.inr l), familyCI_inr_inr hn I l⟩

private lemma two_mul_factorF_eq_neg_sum (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    2 * factorF n I a Λ = -(∑ l ∈ I, 2 * factorFt n I l a Λ) := by
  rw [factorF_apply]
  let g : Fin (n - 2) → ℝ := fun k ↦
    ∑ j : Fin n, (a j ⟨k.1, by have := k.2; omega⟩ * Λ j ⟨k.1, by have := k.2; omega⟩ -
      a j ⟨n - 2, by have := k.2; omega⟩ * Λ j ⟨n - 2, by have := k.2; omega⟩)
  have h1 : (∑ k ∈ I, ∑ l ∈ I, ∑ j : Fin n, pInvWeight I.card k l *
      (2 * a j ⟨n - 2, by have := k.2; omega⟩ * Λ j ⟨n - 2, by have := k.2; omega⟩ -
        a j ⟨k.1, by have := k.2; omega⟩ * Λ j ⟨k.1, by have := k.2; omega⟩ -
        a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩)) =
      -(∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l * (g k + g l)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by
        simp only [g, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hkn : (⟨n - 2, by have := k.2; omega⟩ : Fin n) = ⟨n - 2, by have := l.2; omega⟩ := rfl
        rw [hkn]; ring
  have h2 : ∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l * (g k + g l) =
      2 * ∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l * g l := by
    have hsplit : ∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l * (g k + g l) =
        (∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l * g k) +
          (∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l * g l) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hswap : ∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l * g k =
        ∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l * g l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hp : pInvWeight I.card k l = pInvWeight I.card l k := by
        rw [pInvWeight_apply, pInvWeight_apply]
        by_cases hkl : k = l
        · subst hkl; rfl
        · simp [hkl, Ne.symm hkl]
      rw [hp]
    rw [hsplit, hswap, two_mul]
  have h3 : (∑ k ∈ I, 2 * factorFt n I k a Λ) =
      ∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l * g l := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [factorFt_apply]
    have hmul : 2 * ((1 / 2 : ℝ) * ∑ l ∈ I, ∑ j : Fin n, pInvWeight I.card k l *
        (a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩ -
          a j ⟨n - 2, by have := l.2; omega⟩ * Λ j ⟨n - 2, by have := l.2; omega⟩)) =
        ∑ l ∈ I, ∑ j : Fin n, pInvWeight I.card k l *
          (a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩ -
            a j ⟨n - 2, by have := l.2; omega⟩ * Λ j ⟨n - 2, by have := l.2; omega⟩) := by ring
    rw [hmul]
    exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h1, h2, ← h3]; ring

private lemma hamVelocityZ_val {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) (k t : Fin n) :
    (hamVelocityZ n hn I a Λ : Matrix (Fin n) (Fin n) ℝ) k t =
      if k = t then
        if ht : t.1 < n - 2 then
          if ⟨t.1, ht⟩ ∈ I then 2 * factorFt n I ⟨t.1, ht⟩ a Λ else 0
        else if t.1 = n - 2 then 2 * factorF n I a Λ else 0
      else 0 := by
  rw [hamVelocityZ_def, coe_sum_sl, Matrix.sum_apply]
  have hconv : ∀ f : Fin (n - 2) → ℝ,
      (∑ l : Fin I.card, f (I.orderEmbOfFin rfl l)) = ∑ l ∈ I, f l := fun f ↦ by
    rw [← Finset.sum_coe_sort I f]
    exact Equiv.sum_comp (I.orderIsoOfFin rfl).toEquiv (fun x : I ↦ f x.1)
  have hterm : ∀ l : Fin (n - 2),
      (((-2 * factorFt n I l a Λ) • vecZ hn l : sl (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) k t =
        (if k = t then
          if ht : t.1 < n - 2 then
            if l = ⟨t.1, ht⟩ then 2 * factorFt n I l a Λ else 0
          else if t.1 = n - 2 then -(2 * factorFt n I l a Λ) else 0
        else 0) := fun l ↦ by
    simp only [SetLike.val_smul, val_vecZ, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    by_cases hkt : k = t
    · subst hkt
      by_cases ht : k.1 < n - 2
      · have hkn2 : (⟨n - 2, by omega⟩ : Fin n) ≠ k := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        have hkiff : (⟨l.1, by omega⟩ : Fin n) = k ↔ l = ⟨k.1, ht⟩ :=
          ⟨fun h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h), fun h ↦ by subst h; rfl⟩
        by_cases hlk : l = ⟨k.1, ht⟩
        · simp [ht, hlk, hkn2]
        · have h1 : (⟨l.1, by omega⟩ : Fin n) ≠ k := fun h ↦ hlk (hkiff.mp h)
          simp [ht, hlk, hkn2, h1]
      · by_cases hkn2 : k.1 = n - 2
        · have hkn2' : (⟨n - 2, by omega⟩ : Fin n) = k := Fin.ext hkn2.symm
          have hlk' : (⟨l.1, by omega⟩ : Fin n) ≠ k := fun h ↦ by
            have hv := congrArg Fin.val h; have := l.2; dsimp at hv; omega
          simp [hkn2, hkn2', hlk']
        · have h1 : (⟨n - 2, by omega⟩ : Fin n) ≠ k := fun h ↦ hkn2 (congrArg Fin.val h).symm
          have h2 : (⟨l.1, by omega⟩ : Fin n) ≠ k := fun h ↦ by
            have hv := congrArg Fin.val h; have := l.2; dsimp at hv; omega
          simp [ht, hkn2, h1, h2]
    · have h1 : ¬ ((⟨n - 2, by omega⟩ : Fin n) = k ∧ (⟨n - 2, by omega⟩ : Fin n) = t) :=
        fun ⟨ha, hb⟩ ↦ hkt (ha.symm.trans hb)
      have h2 : ¬ ((⟨l.1, by omega⟩ : Fin n) = k ∧ (⟨l.1, by omega⟩ : Fin n) = t) :=
        fun ⟨ha, hb⟩ ↦ hkt (ha.symm.trans hb)
      simp [hkt, h1, h2]
  simp_rw [hterm]
  rw [hconv (fun l ↦ if k = t then
    if ht : t.1 < n - 2 then
      if l = ⟨t.1, ht⟩ then 2 * factorFt n I l a Λ else 0
    else if t.1 = n - 2 then -(2 * factorFt n I l a Λ) else 0
  else 0)]
  by_cases hkt : k = t
  · subst hkt
    simp only [↓reduceIte]
    by_cases ht : k.1 < n - 2
    · simp only [ht, ↓reduceDIte]
      by_cases hkI : (⟨k.1, ht⟩ : Fin (n - 2)) ∈ I
      · rw [Finset.sum_eq_single ⟨k.1, ht⟩]
        · simp [hkI]
        · intro l _ hlk; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hlk h)
        · intro h; exact False.elim (h hkI)
      · rw [Finset.sum_eq_zero]
        · simp [hkI]
        · intro l hl
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hkI (h ▸ hl))
    · simp only [ht, ↓reduceDIte]
      by_cases hkn2 : k.1 = n - 2
      · simp only [hkn2, ↓reduceIte, Finset.sum_neg_distrib, two_mul_factorF_eq_neg_sum]
      · simp [hkn2]
  · simp [hkt]

/-- The Lie-algebra velocity element `V(a, Λ) ∈ sl (Fin n) ℝ` such that
`∂ℋ_I / ∂Λ = a * V(a, Λ)` and `V(a, Λ) ∈ subspaceCI n hn I`. -/
noncomputable def hamVelocity (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) : sl (Fin n) ℝ :=
  hamVelocityEmpty n a Λ + hamVelocityZ n hn I a Λ

theorem hamVelocity_def (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    hamVelocity n hn I a Λ = hamVelocityEmpty n a Λ + hamVelocityZ n hn I a Λ := by rfl

/-- The Hamiltonian velocity `hamVelocity n hn I a Λ` lies in the distribution subspace
`subspaceCI n hn I`. -/
theorem hamVelocity_mem_subspaceCI {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) : hamVelocity n hn I a Λ ∈ subspaceCI n hn I :=
  Submodule.add_mem _ (hamVelocityEmpty_mem_subspaceCI hn I a Λ)
    (hamVelocityZ_mem_subspaceCI hn I a Λ)

/-- Empty-set velocity factorization: `∂ℋ_∅ / ∂Λ = a * hamVelocityEmpty`. -/
theorem partialMatLambda_coordHamiltonian_empty_eq_mul (n : ℕ)
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.of (partialMatLambda (coordHamiltonian n ∅) a Λ) =
      a * (hamVelocityEmpty n a Λ : Matrix (Fin n) (Fin n) ℝ) := by
  ext s t
  rw [Matrix.of_apply, partialMatLambda_coordHamiltonian_empty, Matrix.mul_apply]
  have hsum : ∑ k : Fin n, a s k * (hamVelocityEmpty n a Λ : Matrix (Fin n) (Fin n) ℝ) k t =
      ∑ k ∈ Finset.univ.erase t, a s k * ∑ i : Fin n, a i t * Λ i k := by
    rw [← Finset.add_sum_erase Finset.univ (fun k : Fin n ↦
        a s k * (hamVelocityEmpty n a Λ : Matrix (Fin n) (Fin n) ℝ) k t) (Finset.mem_univ t)]
    rw [hamVelocityEmpty_val, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hamVelocityEmpty_val, ite_eq_right_iff.mpr fun h ↦
      False.elim ((Finset.mem_erase.mp hk).1 h)]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `Z`-sector velocity factorization: `∂ℋ_I^Z / ∂Λ = a * hamVelocityZ`. -/
theorem partialMatLambda_coordHamiltonianZ_eq_mul {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2))) (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.of (partialMatLambda (coordHamiltonianZ n I) a Λ) =
      a * (hamVelocityZ n hn I a Λ : Matrix (Fin n) (Fin n) ℝ) := by
  ext s t
  rw [Matrix.of_apply, partialMatLambda_coordHamiltonianZ, Matrix.mul_apply]
  simp_rw [hamVelocityZ_val]
  rw [Finset.sum_eq_single t]
  · simp only [↓reduceIte]
    by_cases ht : t.1 < n - 2
    · by_cases htI : (⟨t.1, ht⟩ : Fin (n - 2)) ∈ I
      · simp [ht, htI, mul_assoc, mul_comm]
      · simp [ht, htI]
    · by_cases htn2 : t.1 = n - 2
      · simp [htn2, mul_assoc, mul_left_comm, mul_comm]
      · simp [ht, htn2]
  · intro k _ hkt; simp [hkt]
  · simp

/-- Full velocity factorization in `subspaceCI`: `∂ℋ_I / ∂Λ = a * hamVelocity n hn I a Λ`. -/
theorem partialMatLambda_coordHamiltonian_eq_mul {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2))) (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.of (partialMatLambda (coordHamiltonian n I) a Λ) =
      a * (hamVelocity n hn I a Λ : Matrix (Fin n) (Fin n) ℝ) := by
  ext s t
  rw [Matrix.of_apply, partialMatLambda_coordHamiltonian_eq_add, hamVelocity_def,
    AddMemClass.coe_add, Matrix.mul_add, Matrix.add_apply,
    ← partialMatLambda_coordHamiltonian_empty_eq_mul n a Λ,
    ← partialMatLambda_coordHamiltonianZ_eq_mul hn I a Λ]
  rfl

end VelocityFactorization

/-! ## 2. Determinant conservation, `SL(n, ℝ)` lifts, horizontality, and line-456 erratum -/

section Corollary42

private lemma matrix_eq_sum_single' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
  ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; have h0 : Matrix.single i l (1 : ℝ) i j = 0 := by simp [hlj]
      rw [h0, mul_zero]
    · simp
  · intro k _ hki; refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h0 : Matrix.single k l (1 : ℝ) i j = 0 := by simp [hki]
    rw [h0, mul_zero]
  · simp

private lemma hasDerivAt_matrix_of_entries {n : ℕ} {a : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {a' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (ha : ∀ i j : Fin n, HasDerivAt (fun s ↦ a s i j) (a' i j) t) :
    HasDerivAt a a' t := by
  have hfun : a = fun s ↦ ∑ i : Fin n, ∑ j : Fin n, a s i j • Matrix.single i j (1 : ℝ) :=
    funext fun s ↦ matrix_eq_sum_single' (a s)
  rw [hfun, matrix_eq_sum_single' a']
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    (ha i j).smul_const (Matrix.single i j (1 : ℝ))

private lemma fderiv_coordHamiltonian_inr {n : ℕ} (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (fun Λ' ↦ coordHamiltonian n I a Λ') Λ =
      (fderiv ℝ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        coordHamiltonian n I p.1 p.2) (a, Λ)).comp
        (ContinuousLinearMap.inr ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)) := by
  let G : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun p ↦ coordHamiltonian n I p.1 p.2
  have hG := (contDiff_coordHamiltonian n I).differentiable (by simp) (a, Λ)
  have hcomp : HasFDerivAt (fun Λ' : Matrix (Fin n) (Fin n) ℝ ↦ G (a, Λ'))
      ((fderiv ℝ G (a, Λ)).comp
        (ContinuousLinearMap.inr ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ))) Λ := by
    have hin : HasFDerivAt (fun Λ' : Matrix (Fin n) (Fin n) ℝ ↦ (a, Λ'))
        (ContinuousLinearMap.inr ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)) Λ :=
      (hasFDerivAt_const a Λ).prodMk (hasFDerivAt_id Λ)
    exact hG.hasFDerivAt.comp Λ hin
  exact hcomp.fderiv

private lemma fderiv_coordHamiltonian_inl {n : ℕ} (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (fun a' ↦ coordHamiltonian n I a' Λ) a =
      (fderiv ℝ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        coordHamiltonian n I p.1 p.2) (a, Λ)).comp
        (ContinuousLinearMap.inl ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)) := by
  let G : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun p ↦ coordHamiltonian n I p.1 p.2
  have hG := (contDiff_coordHamiltonian n I).differentiable (by simp) (a, Λ)
  have hcomp : HasFDerivAt (fun a' : Matrix (Fin n) (Fin n) ℝ ↦ G (a', Λ))
      ((fderiv ℝ G (a, Λ)).comp
        (ContinuousLinearMap.inl ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ))) a := by
    have hin : HasFDerivAt (fun a' : Matrix (Fin n) (Fin n) ℝ ↦ (a', Λ))
        (ContinuousLinearMap.inl ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)) a :=
      (hasFDerivAt_id a).prodMk (hasFDerivAt_const Λ a)
    exact hG.hasFDerivAt.comp a hin
  exact hcomp.fderiv

private lemma contDiff_partialMatLambda_along {n : ℕ} {I : Finset (Fin (n - 2))}
    {k : ℕ} {a Λ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (ha : ContDiff ℝ (k : ℕ∞ω) a) (hΛ : ContDiff ℝ (k : ℕ∞ω) Λ) :
    ContDiff ℝ (k : ℕ∞ω) (fun r ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (Matrix.of (partialMatLambda (coordHamiltonian n I) (a r) (Λ r)))) := by
  let G : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun p ↦ coordHamiltonian n I p.1 p.2
  have hG_fd : ContDiff ℝ ∞ (fderiv ℝ G) := (contDiff_infty_iff_fderiv.mp
    (contDiff_coordHamiltonian n I)).2
  have hfd : ContDiff ℝ (k : ℕ∞ω) (fun r ↦ fderiv ℝ G (a r, Λ r)) :=
    (hG_fd.of_le (by simp)).comp (ha.prodMk hΛ)
  have hentry : ∀ s t : Fin n, ContDiff ℝ (k : ℕ∞ω) (fun r ↦
      partialMatLambda (coordHamiltonian n I) (a r) (Λ r) s t) := fun s t ↦ by
    have heq : (fun r ↦ partialMatLambda (coordHamiltonian n I) (a r) (Λ r) s t) =
        fun r ↦ fderiv ℝ G (a r, Λ r) (0, Matrix.single s t (1 : ℝ)) := by
      funext r
      rw [partialMatLambda_def, fderiv_coordHamiltonian_inr]
      rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : Matrix (Fin n) (Fin n) ℝ),
      Matrix.single s t (1 : ℝ))).contDiff.comp hfd
  have hmat : ContDiff ℝ (k : ℕ∞ω) (fun r ↦
      Matrix.of (partialMatLambda (coordHamiltonian n I) (a r) (Λ r))) := by
    have hsum : (fun r ↦ Matrix.of (partialMatLambda (coordHamiltonian n I) (a r) (Λ r))) =
        fun r ↦ ∑ s : Fin n, ∑ t : Fin n,
          partialMatLambda (coordHamiltonian n I) (a r) (Λ r) s t •
            Matrix.single s t (1 : ℝ) :=
      funext fun r ↦ matrix_eq_sum_single' _
    rw [hsum]
    exact ContDiff.sum fun s _ ↦ ContDiff.sum fun t _ ↦ (hentry s t).smul contDiff_const
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ (Matrix (Fin n) (Fin n) ℝ))
    (1 : ℝ →L[ℝ] ℝ)).contDiff.comp hmat

private lemma contDiff_partialMatA_along {n : ℕ} {I : Finset (Fin (n - 2))}
    {k : ℕ} {a Λ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (ha : ContDiff ℝ (k : ℕ∞ω) a) (hΛ : ContDiff ℝ (k : ℕ∞ω) Λ) :
    ContDiff ℝ (k : ℕ∞ω) (fun r ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (-Matrix.of (partialMatA (coordHamiltonian n I) (a r) (Λ r)))) := by
  let G : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun p ↦ coordHamiltonian n I p.1 p.2
  have hG_fd : ContDiff ℝ ∞ (fderiv ℝ G) := (contDiff_infty_iff_fderiv.mp
    (contDiff_coordHamiltonian n I)).2
  have hfd : ContDiff ℝ (k : ℕ∞ω) (fun r ↦ fderiv ℝ G (a r, Λ r)) :=
    (hG_fd.of_le (by simp)).comp (ha.prodMk hΛ)
  have hentry : ∀ s t : Fin n, ContDiff ℝ (k : ℕ∞ω) (fun r ↦
      partialMatA (coordHamiltonian n I) (a r) (Λ r) s t) := fun s t ↦ by
    have heq : (fun r ↦ partialMatA (coordHamiltonian n I) (a r) (Λ r) s t) =
        fun r ↦ fderiv ℝ G (a r, Λ r) (Matrix.single s t (1 : ℝ), 0) := by
      funext r
      rw [partialMatA_def, fderiv_coordHamiltonian_inl]
      rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (Matrix.single s t (1 : ℝ),
      (0 : Matrix (Fin n) (Fin n) ℝ))).contDiff.comp hfd
  have hmat : ContDiff ℝ (k : ℕ∞ω) (fun r ↦
      -Matrix.of (partialMatA (coordHamiltonian n I) (a r) (Λ r))) := by
    have hsum : (fun r ↦ -Matrix.of (partialMatA (coordHamiltonian n I) (a r) (Λ r))) =
        fun r ↦ -∑ s : Fin n, ∑ t : Fin n,
          partialMatA (coordHamiltonian n I) (a r) (Λ r) s t •
            Matrix.single s t (1 : ℝ) :=
      funext fun r ↦ congrArg Neg.neg (matrix_eq_sum_single' _)
    rw [hsum]
    exact (ContDiff.sum fun s _ ↦ ContDiff.sum fun t _ ↦
      (hentry s t).smul contDiff_const).neg
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ (Matrix (Fin n) (Fin n) ℝ))
    (1 : ℝ →L[ℝ] ℝ)).contDiff.comp hmat

/-- Every solution `(a, Λ)` of `coordHamiltonianSystem n I a Λ a₀ Λ₀` is automatically `C^∞` in
both `a` and `Λ`. -/
theorem contDiff_of_coordHamiltonianSystem {n : ℕ} {I : Finset (Fin (n - 2))}
    {a Λ : ℝ → Matrix (Fin n) (Fin n) ℝ} {a₀ Λ₀ : Matrix (Fin n) (Fin n) ℝ}
    (hsys : coordHamiltonianSystem n I a Λ a₀ Λ₀) :
    ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ Λ := by
  rcases (coordHamiltonianSystem_iff n I a Λ a₀ Λ₀).mp hsys with ⟨ha, hΛ, _, _⟩
  have hdiff_a : Differentiable ℝ a := fun t ↦
    (hasDerivAt_matrix_of_entries (ha t)).differentiableAt
  have hdiff_Λ : Differentiable ℝ Λ := fun t ↦
    (hasDerivAt_matrix_of_entries (hΛ t)).differentiableAt
  have hfderiv_a : fderiv ℝ a = fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (Matrix.of (partialMatLambda (coordHamiltonian n I) (a t) (Λ t))) := by
    funext t; exact (hasDerivAt_matrix_of_entries (ha t)).hasFDerivAt.fderiv
  have hfderiv_Λ : fderiv ℝ Λ = fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (-Matrix.of (partialMatA (coordHamiltonian n I) (a t) (Λ t))) := by
    funext t; exact (hasDerivAt_matrix_of_entries (hΛ t)).hasFDerivAt.fderiv
  have hboot : ∀ m : ℕ, ContDiff ℝ (m : ℕ∞ω) a ∧ ContDiff ℝ (m : ℕ∞ω) Λ := by
    intro m
    induction m with
    | zero =>
      exact ⟨contDiff_zero.mpr hdiff_a.continuous, contDiff_zero.mpr hdiff_Λ.continuous⟩
    | succ k ih =>
      have ha_drv : ContDiff ℝ (k : ℕ∞ω) (fderiv ℝ a) := by
        rw [hfderiv_a]; exact contDiff_partialMatLambda_along ih.1 ih.2
      have hΛ_drv : ContDiff ℝ (k : ℕ∞ω) (fderiv ℝ Λ) := by
        rw [hfderiv_Λ]; exact contDiff_partialMatA_along ih.1 ih.2
      refine ⟨?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_one]
        exact contDiff_succ_iff_fderiv.mpr ⟨hdiff_a, by simpa using ha_drv⟩
      · rw [Nat.cast_add, Nat.cast_one]
        exact contDiff_succ_iff_fderiv.mpr ⟨hdiff_Λ, by simpa using hΛ_drv⟩
  exact ⟨contDiff_infty.mpr fun m ↦ (hboot m).1, contDiff_infty.mpr fun m ↦ (hboot m).2⟩

/-- **Determinant invariance** (Corollary 4.2): any solution `(a, Λ)` of
`coordHamiltonianSystem n I a Λ A₀.1 Λ₀` starting at `A₀ : SL(n, ℝ)` satisfies `(a t).det = 1`
for all `t : ℝ`. -/
theorem det_eq_one_of_coordHamiltonianSystem {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    {a Λ : ℝ → Matrix (Fin n) (Fin n) ℝ} {A₀ : SpecialLinearGroup (Fin n) ℝ}
    {Λ₀ : Matrix (Fin n) (Fin n) ℝ} (hsys : coordHamiltonianSystem n I a Λ A₀.1 Λ₀) (t : ℝ) :
    (a t).det = 1 := by
  rcases (coordHamiltonianSystem_iff n I a Λ A₀.1 Λ₀).mp hsys with ⟨ha, _, ha0, _⟩
  have hdet0 : ∀ s : ℝ, HasDerivAt (fun r ↦ (a r).det) 0 s := fun s ↦ by
    have had : HasDerivAt a (Matrix.of (partialMatLambda (coordHamiltonian n I) (a s) (Λ s))) s :=
      hasDerivAt_matrix_of_entries (ha s)
    have hcomp := (Matrix.differentiable_det (a s)).hasFDerivAt.comp_hasDerivAt s had
    rw [partialMatLambda_coordHamiltonian_eq_mul hn I (a s) (Λ s)] at hcomp
    have hzero : fderiv ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) (a s)
        (a s * (hamVelocity n hn I (a s) (Λ s) : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
      refine (Matrix.fderiv_det_apply_adjugate (a s)
        (a s * (hamVelocity n hn I (a s) (Λ s) : Matrix (Fin n) (Fin n) ℝ))).trans ?_
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul, mem_sl_iff.mp (hamVelocity n hn I (a s) (Λ s)).2,
        mul_zero]
    change HasDerivAt (Matrix.det ∘ a) 0 s
    exact hzero ▸ hcomp
  have hconst : (a t).det = (a 0).det :=
    is_const_of_deriv_eq_zero (fun s ↦ (hdet0 s).differentiableAt)
      (fun s ↦ (hdet0 s).deriv) t 0
  exact hconst.trans (ha0 ▸ A₀.2)

/-- Lifting a solution `a : ℝ → Matrix (Fin n) (Fin n) ℝ` of `coordHamiltonianSystem` starting at
`A₀ ∈ SL(n, ℝ)` to a curve `ℝ → SL(n, ℝ)`. -/
noncomputable def slLiftCurve {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    {a Λ : ℝ → Matrix (Fin n) (Fin n) ℝ} {A₀ : SpecialLinearGroup (Fin n) ℝ}
    {Λ₀ : Matrix (Fin n) (Fin n) ℝ} (hsys : coordHamiltonianSystem n I a Λ A₀.1 Λ₀)
    (t : ℝ) : SpecialLinearGroup (Fin n) ℝ :=
  ⟨a t, det_eq_one_of_coordHamiltonianSystem hn I hsys t⟩

theorem slLiftCurve_def {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    {a Λ : ℝ → Matrix (Fin n) (Fin n) ℝ} {A₀ : SpecialLinearGroup (Fin n) ℝ}
    {Λ₀ : Matrix (Fin n) (Fin n) ℝ} (hsys : coordHamiltonianSystem n I a Λ A₀.1 Λ₀)
    (t : ℝ) :
    slLiftCurve hn I hsys t = ⟨a t, det_eq_one_of_coordHamiltonianSystem hn I hsys t⟩ := by
  rfl

@[simp]
theorem slLiftCurve_coe {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    {a Λ : ℝ → Matrix (Fin n) (Fin n) ℝ} {A₀ : SpecialLinearGroup (Fin n) ℝ}
    {Λ₀ : Matrix (Fin n) (Fin n) ℝ} (hsys : coordHamiltonianSystem n I a Λ A₀.1 Λ₀)
    (t : ℝ) : (slLiftCurve hn I hsys t : Matrix (Fin n) (Fin n) ℝ) = a t := by
  rfl

@[simp]
theorem slLiftCurve_zero {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    {a Λ : ℝ → Matrix (Fin n) (Fin n) ℝ} {A₀ : SpecialLinearGroup (Fin n) ℝ}
    {Λ₀ : Matrix (Fin n) (Fin n) ℝ} (hsys : coordHamiltonianSystem n I a Λ A₀.1 Λ₀) :
    slLiftCurve hn I hsys 0 = A₀ :=
  Subtype.ext (((coordHamiltonianSystem_iff n I a Λ A₀.1 Λ₀).mp hsys).2.2.1)

/-- **Corollary 4.2 (`\eqref{eq:Hamsys}`) — horizontality of projected trajectories**: any curve
`(a, Λ)` satisfying `coordHamiltonianSystem n I a Λ A₀.1 Λ₀` starting at `A₀ ∈ SL(n, ℝ)` projects
via `slLiftCurve` to a smooth horizontal curve for `slDistribution n hn I`. -/
theorem isHorizontalCurve_of_coordHamiltonianSystem {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2))) {a Λ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A₀ : SpecialLinearGroup (Fin n) ℝ} {Λ₀ : Matrix (Fin n) (Fin n) ℝ}
    (hsys : coordHamiltonianSystem n I a Λ A₀.1 Λ₀) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Model (Fin n) ℝ) ∞ (slLiftCurve hn I hsys) ∧
      Manifold.IsHorizontalCurve 𝓘(ℝ, Model (Fin n) ℝ) (slDistribution n hn I)
        (slLiftCurve hn I hsys) := by
  let γ := slLiftCurve hn I hsys
  have ha_cd : ContDiff ℝ ∞ a := (contDiff_of_coordHamiltonianSystem hsys).1
  have hcomp_a : (fun B : SpecialLinearGroup (Fin n) ℝ ↦ (B : Matrix (Fin n) (Fin n) ℝ)) ∘ γ =
      a := funext fun s ↦ slLiftCurve_coe hn I hsys s
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Model (Fin n) ℝ) ∞ γ :=
    ((isSmoothEmbedding_subtypeVal (n := Fin n) (𝕜 := ℝ)).of_le
      (show (∞ : ℕ∞ω) ≤ ω by simp)).contMDiff_iff_comp.mpr (hcomp_a ▸ ha_cd.contMDiff)
  refine ⟨hγ_smooth, (Manifold.isHorizontalCurve_iff).mpr fun t ↦ ?_⟩
  let V : sl (Fin n) ℝ := hamVelocity n hn I (a t) (Λ t)
  have hV_mem : V ∈ subspaceCI n hn I := hamVelocity_mem_subspaceCI hn I (a t) (Λ t)
  have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model (Fin n) ℝ) γ t 1 =
      mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm V) (γ t) := by
    apply (isSmoothEmbedding_subtypeVal (n := Fin n) (𝕜 := ℝ)).1.mfderiv_injective (by simp) (γ t)
    apply (NormedSpace.fromTangentSpace ((γ t : Matrix (Fin n) (Fin n) ℝ))).injective
    have hval_diff : MDifferentiableAt 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
        (fun B : SpecialLinearGroup (Fin n) ℝ ↦ (B : Matrix (Fin n) (Fin n) ℝ)) (γ t) :=
      ((contMDiff_subtypeVal (n := Fin n) (𝕜 := ℝ) (k := ∞)).mdifferentiable
        (by simp)).mdifferentiableAt
    have hcomp : mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
        (fun B : SpecialLinearGroup (Fin n) ℝ ↦ (B : Matrix (Fin n) (Fin n) ℝ)) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model (Fin n) ℝ) γ t 1) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
          ((fun B : SpecialLinearGroup (Fin n) ℝ ↦ (B : Matrix (Fin n) (Fin n) ℝ)) ∘ γ) t 1 := by
      have h1 := mfderiv_comp t hval_diff (hγ_smooth.mdifferentiable (by simp)).mdifferentiableAt
      rw [← ContinuousLinearMap.comp_apply, ← h1]
    rw [hcomp, coe_mfderiv_subtypeVal_mulInvariantVectorField, LieEquiv.apply_symm_apply,
      slLiftCurve_coe]
    change NormedSpace.fromTangentSpace (a t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) a t 1) =
      a t * (V : Matrix (Fin n) (Fin n) ℝ)
    rw [mfderiv_eq_fderiv]
    rcases (coordHamiltonianSystem_iff n I a Λ A₀.1 Λ₀).mp hsys with ⟨ha, _, _, _⟩
    have had : HasDerivAt a (a t * (V : Matrix (Fin n) (Fin n) ℝ)) t := by
      rw [← partialMatLambda_coordHamiltonian_eq_mul hn I (a t) (Λ t)]
      exact hasDerivAt_matrix_of_entries (ha t)
    change fderiv ℝ a t 1 = _
    rw [had.hasFDerivAt.fderiv]; simp
  rw [hvel, slDistribution_def, TauCeti.mem_mulInvariantDistribution]
  exact ⟨(groupLieAlgebraEquivSl n).symm V,
    (mem_slDistributionSubspace_iff hn I _).mpr (by simpa using hV_mem), rfl⟩

/-- **Line-456 erratum witness**: `main.tex` line 456 states `(a_{i,j}^0) ∈ sl(n, ℝ)` and
`λ^0 ∈ sl(n, ℝ)^*` for the initial point of Corollary 4.2, whereas `(1 : SL(n, ℝ))` does not lie
in `sl(n, ℝ)` (`trace 1 = n ≠ 0` for `2 ≤ n`), and `(0 : sl(n, ℝ))` does not lie in `SL(n, ℝ)`
(`det 0 = 0 ≠ 1`). -/
theorem corollary42_line456_initial_point_erratum_witness (n : ℕ) (hn : 2 ≤ n) :
    ((1 : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).trace ≠ 0 ∧
      ((0 : sl (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rw [SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (by omega)
  · have hpos : 0 < n := by omega
    have _ : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    rw [ZeroMemClass.coe_zero, Matrix.det_zero]
    exact zero_ne_one

end Corollary42

end Papers.arxiv_2410_15478
