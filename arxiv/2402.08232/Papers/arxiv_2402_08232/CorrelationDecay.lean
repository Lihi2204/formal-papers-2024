module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Integrating
   High-Dimensional Functions Deterministically", arXiv:2402.08232 (v1),
   https://arxiv.org/abs/2402.08232v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08232.Model
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Correlation Decay and Uniform Lower Bounds for the Local Recursion Map

This module establishes the Fréchet differentiability, gradient contraction, mean-value Lipschitz
bound, and uniform positive lower bound for the local marginal recursion map `recursionMap` of
Gamarnik and Smedira (`arXiv:2402.08232v1`).

## Main declarations

- `localDenominator_lower_bound`: lower bound `N * ∏_{e ∋ v} c_e ≤ L(x)` on valid marginal
  vectors `x`.
- `localNumeratorFDeriv`, `localDenominatorFDeriv`, `recursionMapFDeriv`,
  `hasFDerivAt_localNumerator`, `hasFDerivAt_localDenominator`, `hasFDerivAt_recursionMap`,
  `localNumeratorFDeriv_apply_single`, `localDenominatorFDeriv_apply_single`,
  `recursionMapFDeriv_apply_single`: explicit Fréchet derivatives of `localNumerator`,
  `localDenominator`, and `recursionMap` and their coordinate partial derivatives.
- `abs_partialDeriv_recursionMap_le`, `l1Norm_grad_recursionMap_le`,
  `opNorm_fderiv_recursionMap_le`, `abs_recursionMap_sub_le`: coordinatewise partial derivative
  bounds, `ℓ¹` gradient bound `≤ 1 - δ`, operator norm bound, and mean-value Lipschitz
  contraction on `IsMarginalVec`.
- `recursionMap_lower_bound`, `recursionMap_lower_bound_of_isConnected`: uniform positive lower
  bound `1 / (√2 * N) ≤ g_m(x)` on valid marginal vectors for `1 ≤ η` and on arbitrary connected
  hypergraphs.

## Source correspondence

- `sections/correlation.tex`: `localDenominator_lower_bound`, `hasFDerivAt_recursionMap`,
  `recursionMapFDeriv_apply_single`, `abs_partialDeriv_recursionMap_le`,
  `l1Norm_grad_recursionMap_le`, `opNorm_fderiv_recursionMap_le`.
- `sections/algorithm_arxiv.tex`: `abs_recursionMap_sub_le`, `recursionMap_lower_bound`,
  `recursionMap_lower_bound_of_isConnected`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset
open Hypergraph

namespace Papers.arxiv_2402_08232

section DenominatorLowerBound

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma localNumerator_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} (hPot : PotentialBounds H Φ c δ Δ η)
    {v : V} {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {x : PrefixIdx η' N → ℝ} (hx : IsMarginalVec x) (m : Fin N) :
    ∏ e ∈ incEdgesFinset H v, c e ≤ localNumerator H Φ N v β vEnum m x := by
  obtain ⟨hc, -, -, -, -, hΦ⟩ := potentialBounds_iff.mp hPot
  rw [localNumerator_def]
  have hsum1 := sum_prod_prefix_eq_one hx le_rfl
  calc ∏ e ∈ incEdgesFinset H v, c e
      = (∑ yVec : Fin η' → Fin N,
          ∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
          ∏ e ∈ incEdgesFinset H v, c e := by rw [hsum1, one_mul]
    _ = ∑ yVec : Fin η' → Fin N,
          (∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
            ∏ e ∈ incEdgesFinset H v, c e := Finset.sum_mul _ _ _
    _ ≤ ∑ yVec : Fin η' → Fin N,
          (∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
            ∏ e ∈ incEdgesFinset H v,
              Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec m))) := by
        refine Finset.sum_le_sum fun yVec _ => mul_le_mul_of_nonneg_left ?_ ?_
        · exact prod_le_prod_of_nonneg (incEdgesFinset H v) c _
            (fun e he => (hc e (mem_incEdgesFinset_iff.mp he).1).le)
            (fun e he => (hΦ e (mem_incEdgesFinset_iff.mp he).1 _
              (restrictToEdge_gridPoint_mem_unitBox e N _ hN)).1)
        · exact Finset.prod_nonneg fun j _ => (isMarginalVec_iff.mp hx).1 _

/-- Lower bound on the local denominator `L(x)` in terms of the edge-potential lower bounds `c`
and discretization parameter `N` on any valid marginal vector `x`. -/
theorem localDenominator_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} (hPot : PotentialBounds H Φ c δ Δ η)
    {v : V} {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {x : PrefixIdx η' N → ℝ} (hx : IsMarginalVec x) :
    (N : ℝ) * ∏ e ∈ incEdgesFinset H v, c e ≤ localDenominator H Φ N v β vEnum x := by
  rw [localDenominator_def]
  calc (N : ℝ) * ∏ e ∈ incEdgesFinset H v, c e
      = ∑ _l : Fin N, ∏ e ∈ incEdgesFinset H v, c e := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ l : Fin N, localNumerator H Φ N v β vEnum l x :=
        Finset.sum_le_sum fun l _ => localNumerator_lower_bound hPot hN β vEnum hx l

end DenominatorLowerBound

section FrechetDerivative

/-- Explicit Fréchet derivative of `localNumerator H Φ N v β vEnum m` at `x`. -/
noncomputable def localNumeratorFDeriv {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (m : Fin N) (x : PrefixIdx η' N → ℝ) : (PrefixIdx η' N → ℝ) →L[ℝ] ℝ :=
  ∑ yVec : Fin η' → Fin N,
    (∏ e ∈ incEdgesFinset H v,
      Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec m)))) •
    ∑ k : Fin η',
      (∏ j ∈ Finset.univ.erase k,
        x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) •
      (ContinuousLinearMap.proj (R := ℝ)
        ⟨k, fun i : Fin (k.1 + 1) => yVec ⟨i.1, by omega⟩⟩ :
        (PrefixIdx η' N → ℝ) →L[ℝ] ℝ)

/-- Explicit Fréchet derivative of `localDenominator H Φ N v β vEnum` at `x`. -/
noncomputable def localDenominatorFDeriv {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (x : PrefixIdx η' N → ℝ) : (PrefixIdx η' N → ℝ) →L[ℝ] ℝ :=
  ∑ l : Fin N, localNumeratorFDeriv H Φ N v β vEnum l x

/-- Explicit Fréchet derivative of `recursionMap H Φ N v β vEnum m` at `x`. -/
noncomputable def recursionMapFDeriv {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (m : Fin N) (x : PrefixIdx η' N → ℝ) : (PrefixIdx η' N → ℝ) →L[ℝ] ℝ :=
  (localDenominator H Φ N v β vEnum x ^ 2)⁻¹ •
    (localDenominator H Φ N v β vEnum x • localNumeratorFDeriv H Φ N v β vEnum m x -
      localNumerator H Φ N v β vEnum m x • localDenominatorFDeriv H Φ N v β vEnum x)

/-- `localNumerator` is everywhere Fréchet differentiable with derivative `localNumeratorFDeriv`.
-/
theorem hasFDerivAt_localNumerator {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (m : Fin N) (x : PrefixIdx η' N → ℝ) :
    HasFDerivAt (localNumerator H Φ N v β vEnum m)
      (localNumeratorFDeriv H Φ N v β vEnum m x) x := by
  have hfun : localNumerator H Φ N v β vEnum m =
      fun z : PrefixIdx η' N → ℝ =>
        ∑ yVec : Fin η' → Fin N,
          (∏ j : Fin η', z ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
            ∏ e ∈ incEdgesFinset H v,
              Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec m))) := by
    funext z; exact localNumerator_def H Φ N v β vEnum m z
  rw [hfun]
  refine HasFDerivAt.fun_sum fun yVec _ => ?_
  have hprod : HasFDerivAt
      (fun z : PrefixIdx η' N → ℝ =>
        ∏ j ∈ Finset.univ, z ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩)
      (∑ k ∈ Finset.univ,
        (∏ j ∈ Finset.univ.erase k,
          x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) •
        (ContinuousLinearMap.proj (R := ℝ)
          ⟨k, fun i : Fin (k.1 + 1) => yVec ⟨i.1, by omega⟩⟩ :
          (PrefixIdx η' N → ℝ) →L[ℝ] ℝ)) x :=
    HasFDerivAt.finsetProd fun j _ =>
      hasFDerivAt_apply ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩ x
  exact hprod.mul_const _

/-- `localDenominator` is everywhere Fréchet differentiable with derivative
`localDenominatorFDeriv`. -/
theorem hasFDerivAt_localDenominator {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (x : PrefixIdx η' N → ℝ) :
    HasFDerivAt (localDenominator H Φ N v β vEnum)
      (localDenominatorFDeriv H Φ N v β vEnum x) x := by
  have hfun : localDenominator H Φ N v β vEnum =
      fun z : PrefixIdx η' N → ℝ => ∑ l : Fin N, localNumerator H Φ N v β vEnum l z := by
    funext z; exact localDenominator_def H Φ N v β vEnum z
  rw [hfun]
  exact HasFDerivAt.fun_sum fun l _ => hasFDerivAt_localNumerator H Φ N v β vEnum l x

/-- `recursionMap` is Fréchet differentiable at any `x` with nonvanishing `localDenominator`,
with derivative `recursionMapFDeriv`. -/
theorem hasFDerivAt_recursionMap {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (m : Fin N) {x : PrefixIdx η' N → ℝ} (hL : localDenominator H Φ N v β vEnum x ≠ 0) :
    HasFDerivAt (recursionMap H Φ N v β vEnum m)
      (recursionMapFDeriv H Φ N v β vEnum m x) x := by
  have hfun : recursionMap H Φ N v β vEnum m =
      fun z : PrefixIdx η' N → ℝ =>
        localNumerator H Φ N v β vEnum m z * (localDenominator H Φ N v β vEnum z)⁻¹ := by
    funext z; rw [recursionMap_def, div_eq_mul_inv]
  rw [hfun]
  have hU := hasFDerivAt_localNumerator H Φ N v β vEnum m x
  have hD := hasFDerivAt_localDenominator H Φ N v β vEnum x
  have hInv : HasFDerivAt (fun y : ℝ => y⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℝ (-(localDenominator H Φ N v β vEnum x ^ 2)⁻¹))
      (localDenominator H Φ N v β vEnum x) :=
    hasFDerivAt_inv hL
  refine (hU.mul (hInv.comp x hD)).congr_fderiv ?_
  ext h
  simp only [recursionMapFDeriv, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul]
  field_simp
  ring

private def eErase {η' : ℕ} (k : Fin η') :
    Fin k.1 ⊕ Fin (η' - (k.1 + 1)) ≃ {j : Fin η' // j ≠ k} where
  toFun
    | Sum.inl j => ⟨⟨j.1, lt_trans j.isLt k.isLt⟩, fun h => by
        have hval : j.1 = k.1 := congrArg Fin.val h
        have := j.isLt
        omega⟩
    | Sum.inr j => ⟨⟨k.1 + 1 + j.1, by have := j.isLt; have := k.isLt; omega⟩, fun h => by
        have hval : k.1 + 1 + j.1 = k.1 := congrArg Fin.val h
        omega⟩
  invFun j :=
    if h : j.1.1 < k.1 then Sum.inl ⟨j.1.1, h⟩
    else Sum.inr ⟨j.1.1 - (k.1 + 1), by have := j.1.isLt; omega⟩
  left_inv
    | Sum.inl j => by simp [j.2]
    | Sum.inr j => by
      have hnot : ¬ (k.1 + 1 + j.1 < k.1) := by omega
      simp [hnot]
  right_inv j := by
    by_cases h : j.1.1 < k.1
    · simp [h]
    · have hjne : j.1.1 ≠ k.1 := fun heq => j.2 (Fin.ext heq)
      simp only [h, ↓reduceDIte]
      exact Subtype.ext (Fin.ext (by dsimp; omega))

/-- Partial derivative formula for `localNumeratorFDeriv` in the coordinate direction
`Pi.single p 1`. -/
theorem localNumeratorFDeriv_apply_single {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (m : Fin N) (x : PrefixIdx η' N → ℝ) (p : PrefixIdx η' N) :
    localNumeratorFDeriv H Φ N v β vEnum m x (Pi.single p 1) =
      (∏ j : Fin p.1.1,
        x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => p.2 ⟨i.1, by omega⟩⟩) *
      ∑ yVec ∈ Finset.univ.filter (fun y : Fin η' → Fin N =>
        ∀ i : Fin (p.1.1 + 1), y ⟨i.1, by omega⟩ = p.2 i),
        (∏ j : Fin (η' - (p.1.1 + 1)),
          x ⟨⟨p.1.1 + 1 + j.1, by omega⟩,
            fun i : Fin (p.1.1 + 1 + j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
        ∏ e ∈ incEdgesFinset H v,
          Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec m))) := by
  classical
  rcases p with ⟨k, barY⟩
  simp only [localNumeratorFDeriv, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
  have hinner : ∀ yVec : Fin η' → Fin N,
      (∑ k' : Fin η',
        (∏ j ∈ Finset.univ.erase k',
          x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
        (Pi.single (⟨k, barY⟩ : PrefixIdx η' N) (1 : ℝ) : PrefixIdx η' N → ℝ)
          ⟨k', fun i : Fin (k'.1 + 1) => yVec ⟨i.1, by omega⟩⟩) =
      if ∀ i : Fin (k.1 + 1), yVec ⟨i.1, by omega⟩ = barY i then
        ∏ j ∈ Finset.univ.erase k,
          x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩
      else 0 := by
    intro yVec
    rw [Finset.sum_eq_single k]
    · by_cases h : ∀ i : Fin (k.1 + 1), yVec ⟨i.1, by omega⟩ = barY i
      · have heq : (⟨k, fun i : Fin (k.1 + 1) => yVec ⟨i.1, by omega⟩⟩ : PrefixIdx η' N) =
            ⟨k, barY⟩ := by
          congr 1; exact funext h
        simp [h]
      · have hne : (⟨k, fun i : Fin (k.1 + 1) => yVec ⟨i.1, by omega⟩⟩ : PrefixIdx η' N) ≠
            ⟨k, barY⟩ := by
          intro heq
          apply h
          intro i
          exact congrFun (eq_of_heq (Sigma.mk.inj heq).2) i
        simp [h, hne]
    · intro k' _ hk'
      have hne : (⟨k', fun i : Fin (k'.1 + 1) => yVec ⟨i.1, by omega⟩⟩ : PrefixIdx η' N) ≠
          ⟨k, barY⟩ := by
        intro heq
        exact hk' (Sigma.mk.inj heq).1
      simp [hne]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  simp_rw [hinner, mul_ite, mul_zero, ← Finset.sum_filter]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun yVec hyVec => ?_
  rw [Finset.mem_filter] at hyVec
  have hprod :
      (∏ j ∈ Finset.univ.erase k,
        x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) =
      (∏ j : Fin k.1,
        x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => barY ⟨i.1, by omega⟩⟩) *
      (∏ j : Fin (η' - (k.1 + 1)),
        x ⟨⟨k.1 + 1 + j.1, by omega⟩,
          fun i : Fin (k.1 + 1 + j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) := by
    let g : Fin η' → ℝ := fun j => x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩
    calc ∏ j ∈ Finset.univ.erase k, g j
        = ∏ j : {j : Fin η' // j ≠ k}, g j.1 :=
          Finset.prod_subtype (Finset.univ.erase k) (p := fun j => j ≠ k)
            (fun j => by simp) g
      _ = ∏ s : Fin k.1 ⊕ Fin (η' - (k.1 + 1)), g (eErase k s).1 :=
          (Equiv.prod_comp (eErase k) fun j : {j : Fin η' // j ≠ k} => g j.1).symm
      _ = (∏ j : Fin k.1, g ⟨j.1, by omega⟩) *
            (∏ j : Fin (η' - (k.1 + 1)), g ⟨k.1 + 1 + j.1, by omega⟩) :=
          Fintype.prod_sum_type _
      _ = _ := by
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp only [g]
          congr 2
          funext i
          exact hyVec.2 ⟨i.1, by omega⟩
  rw [hprod]
  ring

/-- Partial derivative formula for `localDenominatorFDeriv` in the coordinate direction
`Pi.single p 1`. -/
theorem localDenominatorFDeriv_apply_single {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (x : PrefixIdx η' N → ℝ) (p : PrefixIdx η' N) :
    localDenominatorFDeriv H Φ N v β vEnum x (Pi.single p 1) =
      (∏ j : Fin p.1.1,
        x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => p.2 ⟨i.1, by omega⟩⟩) *
      ∑ l : Fin N, ∑ yVec ∈ Finset.univ.filter (fun y : Fin η' → Fin N =>
        ∀ i : Fin (p.1.1 + 1), y ⟨i.1, by omega⟩ = p.2 i),
        (∏ j : Fin (η' - (p.1.1 + 1)),
          x ⟨⟨p.1.1 + 1 + j.1, by omega⟩,
            fun i : Fin (p.1.1 + 1 + j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
        ∏ e ∈ incEdgesFinset H v,
          Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec l))) := by
  simp only [localDenominatorFDeriv, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [localNumeratorFDeriv_apply_single, ← Finset.mul_sum]

/-- Partial derivative formula for `recursionMapFDeriv` in the coordinate direction
`Pi.single p 1`, factoring out the prefix marginal product along `p`. -/
theorem recursionMapFDeriv_apply_single {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (m : Fin N) (x : PrefixIdx η' N → ℝ) (p : PrefixIdx η' N) :
    recursionMapFDeriv H Φ N v β vEnum m x (Pi.single p 1) =
      ((∏ j : Fin p.1.1,
          x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => p.2 ⟨i.1, by omega⟩⟩) *
        ∑ l : Fin N, ∑ zVec : Fin η' → Fin N,
          ∑ yVec ∈ Finset.univ.filter (fun y : Fin η' → Fin N =>
            ∀ i : Fin (p.1.1 + 1), y ⟨i.1, by omega⟩ = p.2 i),
            (∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => zVec ⟨i.1, by omega⟩⟩) *
            (∏ j : Fin (η' - (p.1.1 + 1)),
              x ⟨⟨p.1.1 + 1 + j.1, by omega⟩,
                fun i : Fin (p.1.1 + 1 + j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
            ((∏ e ∈ incEdgesFinset H v,
                Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum zVec l)))) *
              (∏ e ∈ incEdgesFinset H v,
                Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec m)))) -
             (∏ e ∈ incEdgesFinset H v,
                Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum zVec m)))) *
              (∏ e ∈ incEdgesFinset H v,
                Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec l)))))) /
      localDenominator H Φ N v β vEnum x ^ 2 := by
  let prefP : ℝ := ∏ j : Fin p.1.1,
    x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => p.2 ⟨i.1, by omega⟩⟩
  let fullP : (Fin η' → Fin N) → ℝ := fun zVec =>
    ∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => zVec ⟨i.1, by omega⟩⟩
  let sufP : (Fin η' → Fin N) → ℝ := fun yVec =>
    ∏ j : Fin (η' - (p.1.1 + 1)),
      x ⟨⟨p.1.1 + 1 + j.1, by omega⟩,
        fun i : Fin (p.1.1 + 1 + j.1 + 1) => yVec ⟨i.1, by omega⟩⟩
  let pot : (Fin η' → Fin N) → Fin N → ℝ := fun vec l =>
    ∏ e ∈ incEdgesFinset H v, Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum vec l)))
  let S : Finset (Fin η' → Fin N) :=
    Finset.univ.filter (fun y : Fin η' → Fin N => ∀ i : Fin (p.1.1 + 1), y ⟨i.1, by omega⟩ = p.2 i)
  let A : Fin N → ℝ := fun l => ∑ zVec : Fin η' → Fin N, fullP zVec * pot zVec l
  let B : Fin N → ℝ := fun l => ∑ yVec ∈ S, sufP yVec * pot yVec l
  have hL : localDenominator H Φ N v β vEnum x = ∑ l : Fin N, A l := by
    rw [localDenominator_def]
    exact Finset.sum_congr rfl fun l _ => localNumerator_def H Φ N v β vEnum l x
  have hU : localNumerator H Φ N v β vEnum m x = A m :=
    localNumerator_def H Φ N v β vEnum m x
  have hdU : localNumeratorFDeriv H Φ N v β vEnum m x (Pi.single p 1) = prefP * B m :=
    localNumeratorFDeriv_apply_single H Φ N v β vEnum m x p
  have hdL : localDenominatorFDeriv H Φ N v β vEnum x (Pi.single p 1) =
      prefP * ∑ l : Fin N, B l :=
    localDenominatorFDeriv_apply_single H Φ N v β vEnum x p
  simp only [recursionMapFDeriv, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  rw [hL, hU, hdU, hdL, ← div_eq_inv_mul]
  congr 1
  have h1 : (∑ l : Fin N, A l) * (prefP * B m) = prefP * ((∑ l : Fin N, A l) * B m) := by
    rw [← mul_assoc, mul_comm (∑ l : Fin N, A l) prefP, mul_assoc]
  have h2 : A m * (prefP * ∑ l : Fin N, B l) = prefP * (A m * ∑ l : Fin N, B l) := by
    rw [← mul_assoc, mul_comm (A m) prefP, mul_assoc]
  have halg : (∑ l : Fin N, A l) * (prefP * B m) - A m * (prefP * ∑ l : Fin N, B l) =
      prefP * ∑ l : Fin N, (A l * B m - A m * B l) := by
    rw [h1, h2, ← mul_sub, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [halg]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only [A, B]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun zVec _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun yVec _ => ?_
  ring

end FrechetDerivative

section CorrelationDecayBounds

private def extSetNat {η' N : ℕ} (r : ℕ) (hr : r ≤ η') (pref : Fin r → Fin N) :
    Finset (Fin η' → Fin N) :=
  Finset.univ.filter (fun yVec => ∀ i : Fin r, yVec ⟨i.1, by omega⟩ = pref i)

private def prefixEval {η' N : ℕ} (x : PrefixIdx η' N → ℝ) (yVec : Fin η' → Fin N)
    (k : ℕ) (hk : k < η') : ℝ :=
  x ⟨⟨k, hk⟩, fun i : Fin (k + 1) => yVec ⟨i.1, by omega⟩⟩

private lemma prefixEval_congr {η' N : ℕ} (x : PrefixIdx η' N → ℝ) (yVec : Fin η' → Fin N)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < η') (hk₂ : k₂ < η') (h : k₁ = k₂) :
    prefixEval x yVec k₁ hk₁ = prefixEval x yVec k₂ hk₂ := by
  subst h; rfl

private def tailProd {η' N : ℕ} (x : PrefixIdx η' N → ℝ) (r : ℕ) (hr : r ≤ η')
    (yVec : Fin η' → Fin N) : ℝ :=
  ∏ j : Fin (η' - r), prefixEval x yVec (r + j.1) (by omega)

private lemma sum_extSetNat_tailProd {η' N : ℕ} {x : PrefixIdx η' N → ℝ} (hx : IsMarginalVec x)
    (d r : ℕ) (hr : r + d = η') (pref : Fin r → Fin N) :
    ∑ yVec ∈ extSetNat r (by omega) pref, tailProd x r (by omega) yVec = 1 := by
  classical
  induction d generalizing r with
  | zero =>
    let y₀ : Fin η' → Fin N := fun i => pref ⟨i.1, by omega⟩
    have hset : extSetNat r (by omega) pref = {y₀} := by
      ext yVec
      simp only [extSetNat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h => funext fun i => (h ⟨i.1, by omega⟩).trans (congrArg pref (Fin.ext rfl)),
        ?_⟩
      rintro rfl i
      exact congrArg pref (Fin.ext rfl)
    rw [hset, Finset.sum_singleton]
    dsimp only [tailProd]
    have hempty : IsEmpty (Fin (η' - r)) := ⟨fun j => by have := j.isLt; omega⟩
    exact @Fintype.prod_empty (Fin (η' - r)) ℝ _ _ hempty _
  | succ d ih =>
    have hr1 : r + 1 ≤ η' := by omega
    have hpart : extSetNat r (by omega) pref =
        Finset.univ.biUnion (fun y : Fin N => extSetNat (r + 1) hr1 (Fin.snoc pref y)) := by
      ext yVec
      simp only [extSetNat, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro h
        refine ⟨yVec ⟨r, by omega⟩, fun i => ?_⟩
        induction i using Fin.lastCases with
        | cast i =>
          rw [Fin.snoc_castSucc]
          exact h ⟨i.1, by omega⟩
        | last =>
          simp [Fin.snoc_last]
      · rintro ⟨y, hy⟩ i
        have hi := hy i.castSucc
        rw [Fin.snoc_castSucc] at hi
        exact hi
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N))
        (fun y : Fin N => extSetNat (r + 1) hr1 (Fin.snoc pref y)) := by
      intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro yVec hy₁ hy₂
      rw [extSetNat, Finset.mem_filter] at hy₁ hy₂
      have h1 := hy₁.2 (Fin.last r)
      have h2 := hy₂.2 (Fin.last r)
      simp only [Fin.val_last, Fin.snoc_last] at h1 h2
      exact hne (h1.symm.trans h2)
    rw [hpart, Finset.sum_biUnion hdisj]
    have hterm : ∀ y : Fin N,
        (∑ yVec ∈ extSetNat (r + 1) hr1 (Fin.snoc pref y),
          tailProd x r (by omega) yVec) =
        x ⟨⟨r, by omega⟩, Fin.snoc pref y⟩ := by
      intro y
      have hsplit : ∀ yVec ∈ extSetNat (r + 1) hr1 (Fin.snoc pref y),
          tailProd x r (by omega) yVec =
            x ⟨⟨r, by omega⟩, Fin.snoc pref y⟩ * tailProd x (r + 1) hr1 yVec := by
        intro yVec hyVec
        rw [extSetNat, Finset.mem_filter] at hyVec
        dsimp only [tailProd]
        let eCast : Fin (η' - (r + 1) + 1) ≃ Fin (η' - r) :=
          { toFun := fun j => ⟨j.1, by omega⟩
            invFun := fun j => ⟨j.1, by omega⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.prod_comp eCast, Fin.prod_univ_succ]
        congr 1
        · dsimp only [prefixEval]
          congr 2
          funext i
          exact hyVec.2 i
        · refine Finset.prod_congr rfl fun j _ => ?_
          exact prefixEval_congr x yVec _ _ (by dsimp [eCast]; omega)
      rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, ih (r + 1) (by omega) (Fin.snoc pref y),
        mul_one]
    simp_rw [hterm]
    exact (isMarginalVec_iff.mp hx).2 ⟨r, by omega⟩ pref

private lemma abs_edgePot_mul_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} {v : V} (hv : v ∈ V(H)) (hPot : PotentialBounds H Φ c δ Δ η)
    (hη : 1 ≤ η) {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (zVec yVec : Fin η' → Fin N) (l m : Fin N) :
    |(∏ e ∈ incEdgesFinset H v,
        Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum zVec l)))) *
      (∏ e ∈ incEdgesFinset H v,
        Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec m)))) -
     (∏ e ∈ incEdgesFinset H v,
        Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum zVec m)))) *
      (∏ e ∈ incEdgesFinset H v,
        Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec l))))| ≤
      (∏ e ∈ incEdgesFinset H v, c e ^ 2) * ((1 - δ) / (η : ℝ)) := by
  obtain ⟨hc, hδ0, hδ1, hΔ, _, hΦ⟩ := potentialBounds_iff.mp hPot
  let α : ℝ := (1 - δ) ^ (1 / (2 * (Δ : ℝ))) * (1 + Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ)))
  let M : Finset V → ℝ := fun e => α * c e
  have hM_eq : ∀ e : Finset V,
      (1 - δ) ^ (1 / (2 * (Δ : ℝ))) * c e *
        (1 + Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ))) = M e := by
    intro e; dsimp only [M]; ring
  have hbounds : ∀ (vec₁ vec₂ : Fin η' → Fin N) (a b : Fin N),
      (∏ e ∈ incEdgesFinset H v, c e ^ 2) ≤
        (∏ e ∈ incEdgesFinset H v,
          Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum vec₁ a)))) *
        (∏ e ∈ incEdgesFinset H v,
          Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum vec₂ b)))) ∧
      (∏ e ∈ incEdgesFinset H v,
        Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum vec₁ a)))) *
      (∏ e ∈ incEdgesFinset H v,
        Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum vec₂ b)))) ≤
        ∏ e ∈ incEdgesFinset H v, M e ^ 2 := by
    intro vec₁ vec₂ a b
    rw [← Finset.prod_mul_distrib]
    refine ⟨prod_le_prod_of_nonneg (incEdgesFinset H v) (fun e => c e ^ 2) _
      (fun e _ => sq_nonneg (c e)) (fun e he => ?_),
      prod_le_prod_of_nonneg (incEdgesFinset H v) _ (fun e => M e ^ 2)
      (fun e he => ?_) (fun e he => ?_)⟩
    · have heE : (e : Set V) ∈ E(H) := (mem_incEdgesFinset_iff.mp he).1
      have h1 := (hΦ e heE _
        (restrictToEdge_gridPoint_mem_unitBox e N (nbrAssign v β vEnum vec₁ a) hN)).1
      have h2 := (hΦ e heE _
        (restrictToEdge_gridPoint_mem_unitBox e N (nbrAssign v β vEnum vec₂ b) hN)).1
      have hc0 := (hc e heE).le
      rw [sq]
      exact mul_le_mul h1 h2 hc0 (hc0.trans h1)
    · have heE : (e : Set V) ∈ E(H) := (mem_incEdgesFinset_iff.mp he).1
      have h1 := (hΦ e heE _
        (restrictToEdge_gridPoint_mem_unitBox e N (nbrAssign v β vEnum vec₁ a) hN)).1
      have h2 := (hΦ e heE _
        (restrictToEdge_gridPoint_mem_unitBox e N (nbrAssign v β vEnum vec₂ b) hN)).1
      have hc0 := (hc e heE).le
      exact mul_nonneg (hc0.trans h1) (hc0.trans h2)
    · have heE : (e : Set V) ∈ E(H) := (mem_incEdgesFinset_iff.mp he).1
      have h1 := (hΦ e heE _
        (restrictToEdge_gridPoint_mem_unitBox e N (nbrAssign v β vEnum vec₂ b) hN)).1
      have h2 := (hΦ e heE _
        (restrictToEdge_gridPoint_mem_unitBox e N (nbrAssign v β vEnum vec₁ a) hN)).2
      have h3 := (hΦ e heE _
        (restrictToEdge_gridPoint_mem_unitBox e N (nbrAssign v β vEnum vec₂ b) hN)).2
      rw [hM_eq] at h2 h3
      have hc0 := (hc e heE).le
      rw [sq]
      exact mul_le_mul h2 h3 (hc0.trans h1) (hc0.trans (h1.trans h3))
  obtain ⟨hlo1, hhi1⟩ := hbounds zVec yVec l m
  obtain ⟨hlo2, hhi2⟩ := hbounds zVec yVec m l
  have habs :
      |(∏ e ∈ incEdgesFinset H v,
          Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum zVec l)))) *
        (∏ e ∈ incEdgesFinset H v,
          Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec m)))) -
       (∏ e ∈ incEdgesFinset H v,
          Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum zVec m)))) *
        (∏ e ∈ incEdgesFinset H v,
          Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec l))))| ≤
      (∏ e ∈ incEdgesFinset H v, M e ^ 2) - (∏ e ∈ incEdgesFinset H v, c e ^ 2) := by
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hMprod :
      (∏ e ∈ incEdgesFinset H v, M e ^ 2) - (∏ e ∈ incEdgesFinset H v, c e ^ 2) =
      (∏ e ∈ incEdgesFinset H v, c e ^ 2) * (α ^ (2 * (incEdgesFinset H v).card) - 1) := by
    have hsq : ∀ e, M e ^ 2 = α ^ 2 * c e ^ 2 := fun e => by dsimp only [M]; ring
    simp_rw [hsq, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
    ring
  rw [hMprod] at habs
  refine habs.trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun e _ => sq_nonneg (c e)))
  by_cases hne : (incEdgesFinset H v).Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    have he₀E : (e₀ : Set V) ∈ E(H) := (mem_incEdgesFinset_iff.mp he₀).1
    have hΦ₀ := hΦ e₀ he₀E (restrictToEdge e₀ (fun _ => 0))
      (restrictToEdge_mem_unitBox e₀ _ fun _ _ => ⟨le_rfl, zero_le_one⟩)
    rw [hM_eq] at hΦ₀
    have hα1 : 1 ≤ α := (le_mul_iff_one_le_left (hc e₀ he₀E)).mp (hΦ₀.1.trans hΦ₀.2)
    have hdeg_pos : 0 < (incEdgesFinset H v).card := Finset.card_pos.mpr ⟨e₀, he₀⟩
    have hdeg_le : (incEdgesFinset H v).card ≤ Δ := by
      rw [card_incEdgesFinset_eq_degree]
      exact hΔ v hv
    have hΔpos : 0 < Δ := lt_of_lt_of_le hdeg_pos hdeg_le
    have hΔne : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΔpos.ne'
    have hpow1 : α ^ (2 * (incEdgesFinset H v).card) ≤ α ^ (2 * Δ) :=
      pow_le_pow_right₀ hα1 (by omega)
    have hpow2 : α ^ (2 * Δ) ≤ (1 - δ) * (1 + 1 / (η : ℝ)) := by
      dsimp only [α]
      rw [mul_pow]
      have hrpow : ((1 - δ) ^ (1 / (2 * (Δ : ℝ)))) ^ (2 * Δ) = 1 - δ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hδ1.le)]
        have hexp : 1 / (2 * (Δ : ℝ)) * ((2 * Δ : ℕ) : ℝ) = 1 := by
          push_cast
          field_simp
        rw [hexp, Real.rpow_one]
      have hηpos : (0 : ℝ) < η := Nat.cast_pos.mpr hη
      have hlog_nn : 0 ≤ Real.log (1 + 1 / (η : ℝ)) :=
        Real.log_nonneg (by linarith [one_div_nonneg.mpr hηpos.le])
      have ht_nn : 0 ≤ Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ)) := by positivity
      have hexp_le : (1 + Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ))) ^ (2 * Δ) ≤
          1 + 1 / (η : ℝ) := by
        calc (1 + Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ))) ^ (2 * Δ)
            ≤ (Real.exp (Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ)))) ^ (2 * Δ) := by
              refine pow_le_pow_left₀ (by positivity) ?_ (2 * Δ)
              linarith [Real.add_one_le_exp (Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ)))]
          _ = Real.exp (((2 * Δ : ℕ) : ℝ) * (Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ)))) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp (Real.log (1 + 1 / (η : ℝ))) := by
              congr 1
              push_cast
              field_simp
          _ = 1 + 1 / (η : ℝ) := Real.exp_log (by positivity)
      rw [hrpow]
      exact mul_le_mul_of_nonneg_left hexp_le (sub_nonneg.mpr hδ1.le)
    have hfinal : (1 - δ) * (1 + 1 / (η : ℝ)) - 1 ≤ (1 - δ) / (η : ℝ) := by
      have hEq : (1 - δ) * (1 + 1 / (η : ℝ)) - 1 = (1 - δ) / (η : ℝ) - δ := by ring
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, mul_zero, pow_zero, sub_self]
    exact div_nonneg (sub_nonneg.mpr hδ1.le) (Nat.cast_nonneg η)

/-- Pointwise upper bound on the partial derivatives of `recursionMap` at any valid marginal
vector `x` under multiplicative potential bounds. -/
theorem abs_partialDeriv_recursionMap_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} {v : V} (hv : v ∈ V(H)) (hPot : PotentialBounds H Φ c δ Δ η)
    (hη : 1 ≤ η) {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {x : PrefixIdx η' N → ℝ} (hx : IsMarginalVec x) (m : Fin N) (p : PrefixIdx η' N) :
    ‖fderiv ℝ (recursionMap H Φ N v β vEnum m) x (Pi.single p 1)‖ ≤
      ((1 - δ) * ∏ j : Fin p.1.1,
        x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => p.2 ⟨i.1, by omega⟩⟩) /
      ((η : ℝ) * N) := by
  obtain ⟨hc, hδ0, hδ1, -, -, hΦ⟩ := potentialBounds_iff.mp hPot
  have hLpos : 0 < localDenominator H Φ N v β vEnum x :=
    localDenominator_pos_of_isMarginalVec
      (fun e he => hc e (mem_incEdgesFinset_iff.mp he).1)
      (fun e he z hz => (hΦ e (mem_incEdgesFinset_iff.mp he).1 z hz).1)
      hN β vEnum hx
  rw [(hasFDerivAt_recursionMap H Φ N v β vEnum m hLpos.ne').fderiv, Real.norm_eq_abs,
    recursionMapFDeriv_apply_single, abs_div, abs_sq]
  let prefP : ℝ := ∏ j : Fin p.1.1,
    x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => p.2 ⟨i.1, by omega⟩⟩
  let fullP : (Fin η' → Fin N) → ℝ := fun zVec =>
    ∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => zVec ⟨i.1, by omega⟩⟩
  let sufP : (Fin η' → Fin N) → ℝ := fun yVec =>
    ∏ j : Fin (η' - (p.1.1 + 1)),
      x ⟨⟨p.1.1 + 1 + j.1, by omega⟩,
        fun i : Fin (p.1.1 + 1 + j.1 + 1) => yVec ⟨i.1, by omega⟩⟩
  let potDiff : Fin N → (Fin η' → Fin N) → (Fin η' → Fin N) → ℝ := fun l zVec yVec =>
    (∏ e ∈ incEdgesFinset H v,
        Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum zVec l)))) *
      (∏ e ∈ incEdgesFinset H v,
        Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec m)))) -
     (∏ e ∈ incEdgesFinset H v,
        Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum zVec m)))) *
      (∏ e ∈ incEdgesFinset H v,
        Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec l))))
  let S : Finset (Fin η' → Fin N) :=
    Finset.univ.filter (fun y : Fin η' → Fin N => ∀ i : Fin (p.1.1 + 1), y ⟨i.1, by omega⟩ = p.2 i)
  let C : ℝ := ∏ e ∈ incEdgesFinset H v, c e
  have hxnn : ∀ q, 0 ≤ x q := (isMarginalVec_iff.mp hx).1
  have hpref_nn : 0 ≤ prefP := Finset.prod_nonneg fun _ _ => hxnn _
  have hfull_nn : ∀ zVec, 0 ≤ fullP zVec := fun _ => Finset.prod_nonneg fun _ _ => hxnn _
  have hsuf_nn : ∀ yVec, 0 ≤ sufP yVec := fun _ => Finset.prod_nonneg fun _ _ => hxnn _
  have hsuf_sum : ∑ yVec ∈ S, sufP yVec = 1 :=
    sum_extSetNat_tailProd hx (η' - (p.1.1 + 1)) (p.1.1 + 1) (by omega) p.2
  have hfull_sum : ∑ zVec : Fin η' → Fin N, fullP zVec = 1 :=
    sum_prod_prefix_eq_one hx le_rfl
  have hC_pos : 0 < C := Finset.prod_pos fun e he => hc e (mem_incEdgesFinset_iff.mp he).1
  have hCsq : (∏ e ∈ incEdgesFinset H v, c e ^ 2) = C ^ 2 := by
    dsimp only [C]; rw [Finset.prod_pow]
  have hnum_le :
      |prefP * ∑ l : Fin N, ∑ zVec : Fin η' → Fin N, ∑ yVec ∈ S,
        fullP zVec * sufP yVec * potDiff l zVec yVec| ≤
      prefP * (C ^ 2 * ((1 - δ) / (η : ℝ)) * N) := by
    rw [abs_mul, abs_of_nonneg hpref_nn]
    refine mul_le_mul_of_nonneg_left ?_ hpref_nn
    calc |∑ l : Fin N, ∑ zVec : Fin η' → Fin N, ∑ yVec ∈ S,
            fullP zVec * sufP yVec * potDiff l zVec yVec|
        ≤ ∑ l : Fin N, |∑ zVec : Fin η' → Fin N, ∑ yVec ∈ S,
            fullP zVec * sufP yVec * potDiff l zVec yVec| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin N, ∑ zVec : Fin η' → Fin N, |∑ yVec ∈ S,
            fullP zVec * sufP yVec * potDiff l zVec yVec| :=
          Finset.sum_le_sum fun l _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin N, ∑ zVec : Fin η' → Fin N, ∑ yVec ∈ S,
            |fullP zVec * sufP yVec * potDiff l zVec yVec| :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun zVec _ =>
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin N, ∑ zVec : Fin η' → Fin N, ∑ yVec ∈ S,
            fullP zVec * sufP yVec * (C ^ 2 * ((1 - δ) / (η : ℝ))) := by
          refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun zVec _ =>
            Finset.sum_le_sum fun yVec _ => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hfull_nn zVec) (hsuf_nn yVec)), ← hCsq]
          exact mul_le_mul_of_nonneg_left
            (abs_edgePot_mul_sub_le hv hPot hη hN β vEnum zVec yVec l m)
            (mul_nonneg (hfull_nn zVec) (hsuf_nn yVec))
      _ = C ^ 2 * ((1 - δ) / (η : ℝ)) * N := by
          have hs : ∀ zVec : Fin η' → Fin N,
              (∑ yVec ∈ S, fullP zVec * sufP yVec * (C ^ 2 * ((1 - δ) / (η : ℝ)))) =
              fullP zVec * (C ^ 2 * ((1 - δ) / (η : ℝ))) := fun zVec => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hsuf_sum, mul_one]
          simp_rw [hs]
          have hz :
              (∑ zVec : Fin η' → Fin N, fullP zVec * (C ^ 2 * ((1 - δ) / (η : ℝ)))) =
              C ^ 2 * ((1 - δ) / (η : ℝ)) := by
            rw [← Finset.sum_mul, hfull_sum, one_mul]
          simp_rw [hz]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hL_le : (N : ℝ) * C ≤ localDenominator H Φ N v β vEnum x :=
    localDenominator_lower_bound hPot hN β vEnum hx
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLsq_pos : 0 < ((N : ℝ) * C) ^ 2 := sq_pos_of_pos (mul_pos hNpos hC_pos)
  have hLsq_le : ((N : ℝ) * C) ^ 2 ≤ localDenominator H Φ N v β vEnum x ^ 2 :=
    pow_le_pow_left₀ (mul_pos hNpos hC_pos).le hL_le 2
  have hηpos : (0 : ℝ) < η := Nat.cast_pos.mpr hη
  have hquot : (prefP * (C ^ 2 * ((1 - δ) / (η : ℝ)) * N)) / ((N : ℝ) * C) ^ 2 =
      ((1 - δ) * prefP) / ((η : ℝ) * N) := by
    field_simp
  calc |prefP * ∑ l : Fin N, ∑ zVec : Fin η' → Fin N, ∑ yVec ∈ S,
          fullP zVec * sufP yVec * potDiff l zVec yVec| /
        localDenominator H Φ N v β vEnum x ^ 2
      ≤ (prefP * (C ^ 2 * ((1 - δ) / (η : ℝ)) * N)) / ((N : ℝ) * C) ^ 2 :=
        div_le_div₀ (abs_nonneg _ |>.trans hnum_le) hnum_le hLsq_pos hLsq_le
    _ = ((1 - δ) * prefP) / ((η : ℝ) * N) := hquot

/-- Bound on the `ℓ¹` norm of the gradient of `recursionMap` at any valid marginal vector `x`
under multiplicative potential bounds. -/
theorem l1Norm_grad_recursionMap_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} {v : V} (hv : v ∈ V(H)) (hPot : PotentialBounds H Φ c δ Δ η)
    (hη : 1 ≤ η) {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {x : PrefixIdx η' N → ℝ} (hx : IsMarginalVec x) (m : Fin N) :
    ∑ p : PrefixIdx η' N,
      ‖fderiv ℝ (recursionMap H Φ N v β vEnum m) x (Pi.single p 1)‖ ≤ 1 - δ := by
  obtain ⟨-, -, hδ1, -, hηb, -⟩ := potentialBounds_iff.mp hPot
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hηpos : (0 : ℝ) < η := Nat.cast_pos.mpr hη
  have hinner : ∀ k : Fin η',
      (∑ barY : Fin (k.1 + 1) → Fin N,
        ((1 - δ) * ∏ j : Fin k.1,
          x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => barY ⟨i.1, by omega⟩⟩) /
        ((η : ℝ) * N)) = (1 - δ) / (η : ℝ) := by
    intro k
    let eTuple : (Fin k.1 → Fin N) × Fin N ≃ (Fin (k.1 + 1) → Fin N) :=
      { toFun := fun q => Fin.snoc q.1 q.2
        invFun := fun t => (fun i => t i.castSucc, t (Fin.last k.1))
        left_inv := fun q => Prod.ext
          (funext fun i => @Fin.snoc_castSucc k.1 (fun _ => Fin N) q.2 q.1 i)
          (@Fin.snoc_last k.1 (fun _ => Fin N) q.2 q.1)
        right_inv := fun t => Fin.snoc_init_self t }
    rw [← Equiv.sum_comp eTuple, Fintype.sum_prod_type]
    have hcongr : ∀ (pref : Fin k.1 → Fin N) (last : Fin N),
        (∏ j : Fin k.1,
          x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => eTuple (pref, last) ⟨i.1, by omega⟩⟩) =
        ∏ j : Fin k.1,
          x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => pref ⟨i.1, by omega⟩⟩ := by
      intro pref last
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 2
      funext i
      exact @Fin.snoc_castSucc k.1 (fun _ => Fin N) last pref ⟨i.1, lt_of_lt_of_le i.isLt j.isLt⟩
    simp_rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hterm : ∀ pref : Fin k.1 → Fin N,
        (N : ℝ) * (((1 - δ) * ∏ j : Fin k.1,
          x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => pref ⟨i.1, by omega⟩⟩) /
          ((η : ℝ) * N)) =
        ((1 - δ) / (η : ℝ)) * ∏ j : Fin k.1,
          x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => pref ⟨i.1, by omega⟩⟩ := by
      intro pref
      field_simp
    simp_rw [hterm, ← Finset.mul_sum, sum_prod_prefix_eq_one hx (Nat.le_of_lt k.2), mul_one]
  have hη'_le : η' ≤ η := by
    have hcard1 : η' = ((unconstrainedNeighbors H v β : Finset V) : Set V).ncard := by
      rw [Set.ncard_coe_finset, ← Fintype.card_coe, ← Fintype.card_congr vEnum, Fintype.card_fin]
    have hsub : ((unconstrainedNeighbors H v β : Finset V) : Set V) ⊆ H.neighborSet v := by
      intro u hu
      rw [Finset.mem_coe, mem_unconstrainedNeighbors_iff] at hu
      exact hu.1
    rw [hcard1]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hηb v hv)
  calc ∑ p : PrefixIdx η' N, ‖fderiv ℝ (recursionMap H Φ N v β vEnum m) x (Pi.single p 1)‖
      ≤ ∑ p : PrefixIdx η' N, ((1 - δ) * ∏ j : Fin p.1.1,
          x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => p.2 ⟨i.1, by omega⟩⟩) /
          ((η : ℝ) * N) :=
        Finset.sum_le_sum fun p _ => abs_partialDeriv_recursionMap_le hv hPot hη hN β vEnum hx m p
    _ = ∑ k : Fin η', ∑ barY : Fin (k.1 + 1) → Fin N,
          ((1 - δ) * ∏ j : Fin k.1,
            x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => barY ⟨i.1, by omega⟩⟩) /
          ((η : ℝ) * N) :=
        Fintype.sum_sigma _
    _ = ∑ _k : Fin η', (1 - δ) / (η : ℝ) := Finset.sum_congr rfl fun k _ => hinner k
    _ = (η' : ℝ) * ((1 - δ) / (η : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (η : ℝ) * ((1 - δ) / (η : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hη'_le)
          (div_nonneg (sub_nonneg.mpr hδ1.le) hηpos.le)
    _ = 1 - δ := by field_simp

/-- Operator norm bound `‖fderiv ℝ (recursionMap ... m) x‖ ≤ 1 - δ` with respect to the
supremum norm on `PrefixIdx η' N → ℝ`. -/
theorem opNorm_fderiv_recursionMap_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} {v : V} (hv : v ∈ V(H)) (hPot : PotentialBounds H Φ c δ Δ η)
    (hη : 1 ≤ η) {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {x : PrefixIdx η' N → ℝ} (hx : IsMarginalVec x) (m : Fin N) :
    ‖fderiv ℝ (recursionMap H Φ N v β vEnum m) x‖ ≤ 1 - δ := by
  obtain ⟨-, -, hδ1, -, -, -⟩ := potentialBounds_iff.mp hPot
  refine ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr hδ1.le) fun h => ?_
  let T := fderiv ℝ (recursionMap H Φ N v β vEnum m) x
  have hh : h = ∑ p : PrefixIdx η' N, h p • Pi.single p (1 : ℝ) := by
    ext q
    simp [Pi.single_apply]
  calc ‖T h‖
      = ‖T (∑ p : PrefixIdx η' N, h p • Pi.single p (1 : ℝ))‖ := by conv_lhs => rw [hh]
    _ = ‖∑ p : PrefixIdx η' N, h p • T (Pi.single p (1 : ℝ))‖ := by
        rw [map_sum]; simp_rw [map_smul]
    _ ≤ ∑ p : PrefixIdx η' N, ‖h p • T (Pi.single p (1 : ℝ))‖ := norm_sum_le _ _
    _ = ∑ p : PrefixIdx η' N, |h p| * ‖T (Pi.single p (1 : ℝ))‖ := by
        simp only [Real.norm_eq_abs, smul_eq_mul, abs_mul]
    _ ≤ ∑ p : PrefixIdx η' N, ‖h‖ * ‖T (Pi.single p (1 : ℝ))‖ := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simpa [Real.norm_eq_abs] using norm_le_pi_norm h p
    _ = ‖h‖ * ∑ p : PrefixIdx η' N, ‖T (Pi.single p (1 : ℝ))‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖h‖ * (1 - δ) :=
        mul_le_mul_of_nonneg_left (l1Norm_grad_recursionMap_le hv hPot hη hN β vEnum hx m)
          (norm_nonneg h)
    _ = (1 - δ) * ‖h‖ := mul_comm _ _

/-- Mean-value Lipschitz contraction of `recursionMap` on the convex set of valid marginal
vectors `IsMarginalVec`. -/
theorem abs_recursionMap_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} {v : V} (hv : v ∈ V(H)) (hPot : PotentialBounds H Φ c δ Δ η)
    (hη : 1 ≤ η) {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {x x' : PrefixIdx η' N → ℝ} (hx : IsMarginalVec x) (hx' : IsMarginalVec x') (m : Fin N) :
    |recursionMap H Φ N v β vEnum m x' - recursionMap H Φ N v β vEnum m x| ≤
      (1 - δ) * ‖x' - x‖ := by
  obtain ⟨hc, -, -, -, -, hΦ⟩ := potentialBounds_iff.mp hPot
  have hdiff : ∀ z ∈ {y : PrefixIdx η' N → ℝ | IsMarginalVec y},
      DifferentiableAt ℝ (recursionMap H Φ N v β vEnum m) z := by
    intro z hz
    have hL : localDenominator H Φ N v β vEnum z ≠ 0 :=
      (localDenominator_pos_of_isMarginalVec
        (fun e he => hc e (mem_incEdgesFinset_iff.mp he).1)
        (fun e he z' hz' => (hΦ e (mem_incEdgesFinset_iff.mp he).1 z' hz').1)
        hN β vEnum hz).ne'
    exact (hasFDerivAt_recursionMap H Φ N v β vEnum m hL).differentiableAt
  have hbound : ∀ z ∈ {y : PrefixIdx η' N → ℝ | IsMarginalVec y},
      ‖fderiv ℝ (recursionMap H Φ N v β vEnum m) z‖ ≤ 1 - δ :=
    fun z hz => opNorm_fderiv_recursionMap_le hv hPot hη hN β vEnum hz m
  simpa [Real.norm_eq_abs] using
    (convex_isMarginalVec η' N).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hx hx'

end CorrelationDecayBounds

section RecursionMapLowerBound

/-- Uniform positive lower bound `1 / (√2 * N) ≤ g_m(x)` on the local recursion map for any
valid marginal vector `x` when `1 ≤ η`. -/
theorem recursionMap_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} {v : V} (hv : v ∈ V(H)) (hPot : PotentialBounds H Φ c δ Δ η)
    (hη : 1 ≤ η) {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {x : PrefixIdx η' N → ℝ} (hx : IsMarginalVec x) (m : Fin N) :
    1 / (Real.sqrt 2 * N) ≤ recursionMap H Φ N v β vEnum m x := by
  obtain ⟨hc, hδ0, hδ1, hΔ, _, hΦ⟩ := potentialBounds_iff.mp hPot
  let C : ℝ := ∏ e ∈ incEdgesFinset H v, c e
  have hC_pos : 0 < C := Finset.prod_pos fun e he => hc e (mem_incEdgesFinset_iff.mp he).1
  have hUm : C ≤ localNumerator H Φ N v β vEnum m x :=
    localNumerator_lower_bound hPot hN β vEnum hx m
  have hL_pos : 0 < localDenominator H Φ N v β vEnum x :=
    localDenominator_pos_of_isMarginalVec
      (fun e he => hc e (mem_incEdgesFinset_iff.mp he).1)
      (fun e he z hz => (hΦ e (mem_incEdgesFinset_iff.mp he).1 z hz).1)
      hN β vEnum hx
  let B : ℝ := 1 + Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ))
  have hηpos : (0 : ℝ) < η := Nat.cast_pos.mpr hη
  have hlog_nn : 0 ≤ Real.log (1 + 1 / (η : ℝ)) :=
    Real.log_nonneg (by linarith [one_div_nonneg.mpr hηpos.le])
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    linarith [div_nonneg hlog_nn (by positivity : (0 : ℝ) ≤ 2 * (Δ : ℝ))]
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hrpow_le : (1 - δ) ^ (1 / (2 * (Δ : ℝ))) ≤ 1 :=
    Real.rpow_le_one (sub_nonneg.mpr hδ1.le) (sub_le_self 1 hδ0.le) (by positivity)
  have hBpow_le : B ^ Δ ≤ Real.sqrt 2 := by
    by_cases hΔ0 : Δ = 0
    · rw [hΔ0, pow_zero, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    · have hΔpos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΔ0)
      have hexp_le : B ^ Δ ≤ Real.exp (Real.log (1 + 1 / (η : ℝ)) / 2) := by
        calc B ^ Δ
            ≤ (Real.exp (Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ)))) ^ Δ := by
              refine pow_le_pow_left₀ hB0 ?_ Δ
              dsimp only [B]
              linarith [Real.add_one_le_exp (Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ)))]
          _ = Real.exp ((Δ : ℝ) * (Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ)))) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp (Real.log (1 + 1 / (η : ℝ)) / 2) := by
              congr 1
              field_simp
      have hsqrt_eq : Real.exp (Real.log (1 + 1 / (η : ℝ)) / 2) =
          Real.sqrt (1 + 1 / (η : ℝ)) := by
        rw [← Real.sqrt_mul_self (Real.exp_pos _).le, ← Real.exp_add, add_halves,
          Real.exp_log (by positivity)]
      have hη_le : 1 + 1 / (η : ℝ) ≤ 2 := by
        have h1 : 1 / (η : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hη) hηpos.le
        linarith
      exact hexp_le.trans (hsqrt_eq ▸ Real.sqrt_le_sqrt hη_le)
  have hL_le : localDenominator H Φ N v β vEnum x ≤ (N : ℝ) * (C * Real.sqrt 2) := by
    rw [localDenominator_def]
    have hl_le : ∀ l : Fin N, localNumerator H Φ N v β vEnum l x ≤ C * Real.sqrt 2 := by
      intro l
      rw [localNumerator_def]
      calc ∑ yVec : Fin η' → Fin N,
              (∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
                ∏ e ∈ incEdgesFinset H v,
                  Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec l)))
          ≤ ∑ yVec : Fin η' → Fin N,
              (∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
                (C * Real.sqrt 2) := by
            refine Finset.sum_le_sum fun yVec _ =>
              mul_le_mul_of_nonneg_left ?_
                (Finset.prod_nonneg fun _ _ => (isMarginalVec_iff.mp hx).1 _)
            calc ∏ e ∈ incEdgesFinset H v,
                    Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec l)))
                ≤ ∏ e ∈ incEdgesFinset H v, (c e * B) := by
                  refine prod_le_prod_of_nonneg (incEdgesFinset H v) _ _
                    (fun e he => ?_) (fun e he => ?_)
                  · have heE := (mem_incEdgesFinset_iff.mp he).1
                    exact (hc e heE).le.trans
                      (hΦ e heE _ (restrictToEdge_gridPoint_mem_unitBox e N _ hN)).1
                  · have heE := (mem_incEdgesFinset_iff.mp he).1
                    have hhi := (hΦ e heE _
                      (restrictToEdge_gridPoint_mem_unitBox e N (nbrAssign v β vEnum yVec l) hN)).2
                    have hmul : (1 - δ) ^ (1 / (2 * (Δ : ℝ))) * c e * B ≤ 1 * c e * B :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right hrpow_le (hc e heE).le) hB0
                    simpa [B, one_mul] using hhi.trans hmul
              _ = C * B ^ (incEdgesFinset H v).card := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const]
              _ ≤ C * B ^ Δ := by
                  refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
                  rw [card_incEdgesFinset_eq_degree]
                  exact pow_le_pow_right₀ hB1 (hΔ v hv)
              _ ≤ C * Real.sqrt 2 := mul_le_mul_of_nonneg_left hBpow_le hC_pos.le
        _ = (∑ yVec : Fin η' → Fin N,
              ∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
              (C * Real.sqrt 2) := (Finset.sum_mul _ _ _).symm
        _ = C * Real.sqrt 2 := by rw [sum_prod_prefix_eq_one hx le_rfl, one_mul]
    calc ∑ l : Fin N, localNumerator H Φ N v β vEnum l x
        ≤ ∑ _l : Fin N, C * Real.sqrt 2 := Finset.sum_le_sum fun l _ => hl_le l
      _ = (N : ℝ) * (C * Real.sqrt 2) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdiv : 1 / (Real.sqrt 2 * (N : ℝ)) = C / ((N : ℝ) * (C * Real.sqrt 2)) := by
    field_simp
  rw [recursionMap_def, hdiv]
  exact div_le_div₀ (hC_pos.le.trans hUm) hUm hL_pos hL_le

private lemma exists_mem_neighborSet_of_vertReachable_ne {V : Type*} {H : Hypergraph V}
    {v w : V} (hrel : Relation.ReflTransGen H.Adj v w) (hne : v ≠ w) :
    ∃ u, u ∈ H.neighborSet v := by
  induction hrel with
  | refl => exact absurd rfl hne
  | @tail z w _ hadj ih =>
    rcases eq_or_ne v z with rfl | hvz
    · exact ⟨w, hne.symm, hadj⟩
    · exact ih hvz

/-- Uniform positive lower bound `1 / (√2 * N) ≤ g_m(x)` on the local recursion map for any
valid marginal vector `x` when `H` is connected. -/
theorem recursionMap_lower_bound_of_isConnected {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} {v : V} (hv : v ∈ V(H)) (hPot : PotentialBounds H Φ c δ Δ η)
    (hconn : H.IsConnected) {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {x : PrefixIdx η' N → ℝ} (hx : IsMarginalVec x) (m : Fin N) :
    1 / (Real.sqrt 2 * N) ≤ recursionMap H Φ N v β vEnum m x := by
  by_cases hV : 2 ≤ V(H).ncard
  · have hex : ∃ w ∈ V(H), w ≠ v := by
      by_contra h
      push Not at h
      have hsub : V(H) ⊆ {v} := fun w hw => Set.mem_singleton_iff.mpr (h w hw)
      have hcard := (Set.ncard_le_ncard hsub (Set.finite_singleton v)).trans
        (Set.ncard_singleton v).le
      omega
    obtain ⟨w, hwV, hwne⟩ := hex
    have hreach := (isConnected_def H).mp hconn |>.2 hv hwV
    obtain ⟨u, hu⟩ := exists_mem_neighborSet_of_vertReachable_ne hreach.2.2 hwne.symm
    have hdeg : 0 < (H.neighborSet v).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu⟩
    have hη : 1 ≤ η := hdeg.trans_le ((potentialBounds_iff.mp hPot).2.2.2.2.1 v hv)
    exact recursionMap_lower_bound hv hPot hη hN β vEnum hx m
  · rcases Nat.eq_zero_or_pos η with rfl | hη
    · have hinc_empty : incEdgesFinset H v = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
        obtain ⟨heE, hve⟩ := mem_incEdgesFinset_iff.mp he
        have h1 := hPot.one_le_eta_of_nonempty_edge (Set.toFinite _)
          ⟨(e : Set V), heE, v, Finset.mem_coe.mpr hve⟩
        omega
      have hnum : ∀ l : Fin N, localNumerator H Φ N v β vEnum l x = 1 := by
        intro l
        rw [localNumerator_def, hinc_empty]
        simp_rw [Finset.prod_empty, mul_one]
        exact sum_prod_prefix_eq_one hx le_rfl
      have hden : localDenominator H Φ N v β vEnum x = (N : ℝ) := by
        rw [localDenominator_def]
        simp [hnum, Finset.sum_const]
      rw [recursionMap_def, hnum m, hden]
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact one_div_le_one_div_of_le hNpos (by nlinarith)
    · exact recursionMap_lower_bound hv hPot hη hN β vEnum hx m

end RecursionMapLowerBound

end Papers.arxiv_2402_08232
