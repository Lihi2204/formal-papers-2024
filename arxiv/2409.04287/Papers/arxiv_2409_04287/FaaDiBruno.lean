module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Duong, Tuan Anh Dao, "Sharp
   higher-order $L^2$-asymptotic expansion of solutions to \sigma-evolution equations with
   different damping types", arXiv:2409.04287, https://arxiv.org/abs/2409.04287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2409_04287.MixedPartial

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort

/-!
# One- and Two-Dimensional Faà di Bruno Formulas and Scaling Corollaries

This module proves the one- and two-dimensional Faà di Bruno composition formulas for iterated and
mixed partial derivatives under standard Lean axioms, together with local neighborhood versions and
homogeneous scaling corollaries for parameter-dependent compositions and exponentials.

## Main declarations

* `FaaDiBrunoIndex1D`, `faaDiBruno_1d`, `faaDiBruno_1d_at`: partition index set and global/local
  one-dimensional Faà di Bruno formulas.
* `FaaDiBrunoIndex2D`, `faaDiBruno_2d`, `faaDiBruno_2d_on`: lexicographically ordered composition
  index structure $\mathcal{S}_{\ell, h}^{j, m}$ and global/local two-dimensional Faà di Bruno
  formulas.
* `mixedPartialAB_comp_bound_and_zero`, `mixedPartialAB_exp_mul_bound_and_zero`: reusable uniform
  upper bounds and origin evaluations for homogeneous parameter-dependent compositions $f(g_r(a,b))$
  and exponentials $e^{g_r(a,b) t}$ on $[0, 1]^2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v2`), Section 3.1
Lemma `FadiBruno'sformula` and the repeated Faà di Bruno scaling arguments in Section 3.2,
formalized under standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes` for the `h = 0` index in `Re2.3.2`/`Re2.3.4` at
`(j, m) = (0, 0)`.
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open Finset

/-! ### Index Structures for 1D and 2D Faà di Bruno Formulas -/

/-- Partition index set $\{\beta \in \mathbb{N}^m : \sum_{i=1}^m i \beta_i = m\}$ for the
one-dimensional Faà di Bruno formula. -/
abbrev FaaDiBrunoIndex1D (m : ℕ) : Type :=
  {β : Fin m → ℕ // ∑ i : Fin m, (i.1 + 1) * β i = m}

/-- Finite-type instance on `FaaDiBrunoIndex1D m`. -/
instance instFintypeFaaDiBrunoIndex1D (m : ℕ) : Fintype (FaaDiBrunoIndex1D m) :=
  Fintype.ofEquiv
    {β : Fin m → Fin (m + 1) // ∑ i : Fin m, (i.1 + 1) * (β i).1 = m}
    { toFun := fun β ↦ ⟨fun i ↦ (β.1 i).1, β.2⟩
      invFun := fun β ↦
        ⟨fun i ↦ ⟨β.1 i, Nat.lt_succ_of_le (by
          have h1 : β.1 i ≤ (i.1 + 1) * β.1 i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          have h2 : (i.1 + 1) * β.1 i ≤ ∑ j : Fin m, (j.1 + 1) * β.1 j :=
            Finset.single_le_sum (f := fun j : Fin m ↦ (j.1 + 1) * β.1 j)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have hsum := β.2; omega)⟩, β.2⟩
      left_inv := fun β ↦ by ext i; rfl
      right_inv := fun β ↦ by ext i; rfl }

/-- Lexicographically ordered composition index set $\mathcal{S}_{\ell, h}^{j, m}$ for the
two-dimensional Faà di Bruno formula. -/
@[ext]
structure FaaDiBrunoIndex2D (j m l h : ℕ) where
  /-- Multiplicities $a_\rho > 0$ for $\rho \in \{0, \dots, h - 1\}$. -/
  a : Fin h → ℕ
  /-- First-variable derivative orders $b_{1, \rho}$. -/
  b₁ : Fin h → ℕ
  /-- Second-variable derivative orders $b_{2, \rho}$. -/
  b₂ : Fin h → ℕ
  /-- Positivity of each multiplicity $a_\rho > 0$. -/
  a_pos : ∀ ρ : Fin h, 0 < a ρ
  /-- Non-zero multi-index condition $(b_{1,\rho}, b_{2,\rho}) \neq (0, 0)$. -/
  b_pos : ∀ ρ : Fin h, 0 < b₁ ρ + b₂ ρ
  /-- Sum of multiplicities $\sum_\rho a_\rho = \ell$. -/
  sum_a : ∑ ρ : Fin h, a ρ = l
  /-- Weighted first-order sum $\sum_\rho a_\rho b_{1, \rho} = j$. -/
  sum_a_mul_b₁ : ∑ ρ : Fin h, a ρ * b₁ ρ = j
  /-- Weighted second-order sum $\sum_\rho a_\rho b_{2, \rho} = m$. -/
  sum_a_mul_b₂ : ∑ ρ : Fin h, a ρ * b₂ ρ = m
  /-- Strict lexicographic order $(b_{1,\rho_1}, b_{2,\rho_1}) \prec (b_{1,\rho_2}, b_{2,\rho_2})$
  for $\rho_1 < \rho_2$. -/
  lex_strictMono : StrictMono fun ρ : Fin h ↦ toLex (b₁ ρ, b₂ ρ)

/-- Finite-type instance on `FaaDiBrunoIndex2D j m l h`. -/
instance instFintypeFaaDiBrunoIndex2D (j m l h : ℕ) : Fintype (FaaDiBrunoIndex2D j m l h) :=
  Fintype.ofInjective
    (fun idx : FaaDiBrunoIndex2D j m l h ↦
      ( (fun ρ ↦ ⟨idx.a ρ, Nat.lt_succ_of_le ((Finset.single_le_sum (f := idx.a)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ ρ)).trans (le_of_eq idx.sum_a))⟩ :
          Fin h → Fin (l + 1)),
        (fun ρ ↦ ⟨idx.b₁ ρ, Nat.lt_succ_of_le (((Nat.le_mul_of_pos_left _ (idx.a_pos ρ)).trans
          (Finset.single_le_sum (f := fun σ ↦ idx.a σ * idx.b₁ σ)
            (fun _ _ ↦ Nat.zero_le _) (mem_univ ρ))).trans (le_of_eq idx.sum_a_mul_b₁))⟩ :
          Fin h → Fin (j + 1)),
        (fun ρ ↦ ⟨idx.b₂ ρ, Nat.lt_succ_of_le (((Nat.le_mul_of_pos_left _ (idx.a_pos ρ)).trans
          (Finset.single_le_sum (f := fun σ ↦ idx.a σ * idx.b₂ σ)
            (fun _ _ ↦ Nat.zero_le _) (mem_univ ρ))).trans (le_of_eq idx.sum_a_mul_b₂))⟩ :
          Fin h → Fin (m + 1)) ))
    fun _ _ heq ↦ by
      rcases Prod.mk.inj heq with ⟨ha, hb⟩; rcases Prod.mk.inj hb with ⟨hb₁, hb₂⟩
      ext ρ; exacts [congrArg Fin.val (congrFun ha ρ),
        congrArg Fin.val (congrFun hb₁ ρ), congrArg Fin.val (congrFun hb₂ ρ)]

private lemma faaDiBrunoIndex2D_bounds {j m l h : ℕ}
    (idx : FaaDiBrunoIndex2D j m l h) (ρ : Fin h) :
    idx.a ρ ≤ l ∧ idx.b₁ ρ ≤ j ∧ idx.b₂ ρ ≤ m ∧
      1 ≤ idx.b₁ ρ + idx.b₂ ρ ∧ idx.b₁ ρ + idx.b₂ ρ ≤ j + m := by
  have ha := Finset.single_le_sum (f := idx.a) (fun _ _ ↦ Nat.zero_le _) (mem_univ ρ)
  have h1a := Nat.le_mul_of_pos_left (idx.b₁ ρ) (idx.a_pos ρ)
  have h1b := Finset.single_le_sum (f := fun σ : Fin h ↦ idx.a σ * idx.b₁ σ)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ ρ)
  have h2a := Nat.le_mul_of_pos_left (idx.b₂ ρ) (idx.a_pos ρ)
  have h2b := Finset.single_le_sum (f := fun σ : Fin h ↦ idx.a σ * idx.b₂ σ)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ ρ)
  have hsa := idx.sum_a; have hs1 := idx.sum_a_mul_b₁; have hs2 := idx.sum_a_mul_b₂
  have hbp := idx.b_pos ρ; omega

/-! ### Multi-Index Combinatorial Transition Engine -/

private abbrev Idx2D (N : ℕ) := Fin (N + 1) × Fin (N + 1)

private def ValidMultiIdx2D {N : ℕ} (j m l : ℕ) (c : Idx2D N → ℕ) : Prop :=
  c (0, 0) = 0 ∧ (∑ x : Idx2D N, c x) = l ∧
    (∑ x : Idx2D N, c x * x.1.1) = j ∧ (∑ x : Idx2D N, c x * x.2.1) = m

private abbrev MultiIdx2D (N j m l : ℕ) := {c : Idx2D N → ℕ // ValidMultiIdx2D j m l c}

private instance instFintypeMultiIdx2D (N j m l : ℕ) : Fintype (MultiIdx2D N j m l) := by
  classical
  exact Fintype.ofEquiv
    {c : Idx2D N → Fin (l + 1) // ValidMultiIdx2D j m l (fun x ↦ (c x).1)}
    { toFun := fun c ↦ ⟨fun x ↦ (c.1 x).1, c.2⟩
      invFun := fun c ↦
        ⟨fun x ↦ ⟨c.1 x, Nat.lt_succ_of_le (by
          have h1 := Finset.single_le_sum (f := c.1) (fun _ _ ↦ Nat.zero_le _) (mem_univ x)
          have hsum := c.2.2.1; omega)⟩, c.2⟩
      left_inv := fun c ↦ by ext x; rfl
      right_inv := fun c ↦ by ext x; rfl }

private def multiIdxWeight {N : ℕ} (c : Idx2D N → ℕ) (g : ℝ → ℝ → ℝ) (a₀ b₀ : ℝ) : ℝ :=
  ∏ x : Idx2D N, (1 / ((c x).factorial : ℝ)) *
    ((1 / (((x.1.1).factorial : ℝ) * ((x.2.1).factorial : ℝ))) *
      mixedPartialAB x.1.1 x.2.1 g a₀ b₀) ^ (c x)

private lemma multiIdxWeight_zero {N : ℕ} (g : ℝ → ℝ → ℝ) (a₀ b₀ : ℝ) :
    multiIdxWeight (fun _ : Idx2D N ↦ 0) g a₀ b₀ = 1 := by simp [multiIdxWeight]

private lemma sum_update_mul {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → ℕ) (x : α) (v : ℕ) (w : α → ℕ) :
    (∑ z : α, Function.update c x v z * w z) + c x * w x =
      (∑ z : α, c z * w z) + v * w x := by
  rw [← Finset.add_sum_erase Finset.univ (fun z ↦ Function.update c x v z * w z) (mem_univ x),
    Function.update_self,
    ← Finset.add_sum_erase Finset.univ (fun z ↦ c z * w z) (mem_univ x)]
  have heq : (∑ z ∈ Finset.univ.erase x, Function.update c x v z * w z) =
      ∑ z ∈ Finset.univ.erase x, c z * w z :=
    Finset.sum_congr rfl fun z hz ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
  rw [heq]; omega

private lemma sum_update_plain {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → ℕ) (x : α) (v : ℕ) :
    (∑ z : α, Function.update c x v z) + c x = (∑ z : α, c z) + v := by
  simpa using sum_update_mul c x v (fun _ ↦ 1)

private lemma validMultiIdx2D_shift {N j m j' l : ℕ} {c : Idx2D N → ℕ}
    (hc : ValidMultiIdx2D j m l c) {p q : Idx2D N} [DecidableEq (Idx2D N)]
    (hpq : p ≠ q) (hp0 : p ≠ (0, 0)) (hq0 : q ≠ (0, 0)) (hcp : 0 < c p)
    (hj : j + q.1.1 = j' + p.1.1) (hq2 : q.2 = p.2) :
    ValidMultiIdx2D j' m l (Function.update (Function.update c p (c p - 1)) q (c q + 1)) := by
  rcases hc with ⟨hc0, hsum, hx1, hx2⟩
  let c₁ := Function.update c p (c p - 1)
  let c₂ := Function.update c₁ q (c q + 1)
  have hc₁q : c₁ q = c q := by simp [c₁, Function.update_of_ne hpq.symm]
  have hs0a : (∑ z, c₁ z) + c p = (∑ z, c z) + (c p - 1) := sum_update_plain c p (c p - 1)
  have hs0b : (∑ z, c₂ z) + c₁ q = (∑ z, c₁ z) + (c q + 1) := sum_update_plain c₁ q (c q + 1)
  have hs1a : (∑ z, c₁ z * z.1.1) + c p * p.1.1 =
      (∑ z, c z * z.1.1) + (c p - 1) * p.1.1 := sum_update_mul c p (c p - 1) (fun z ↦ z.1.1)
  have hs1b : (∑ z, c₂ z * z.1.1) + c₁ q * q.1.1 =
      (∑ z, c₁ z * z.1.1) + (c q + 1) * q.1.1 := sum_update_mul c₁ q (c q + 1) (fun z ↦ z.1.1)
  have hs2a : (∑ z, c₁ z * z.2.1) + c p * p.2.1 =
      (∑ z, c z * z.2.1) + (c p - 1) * p.2.1 := sum_update_mul c p (c p - 1) (fun z ↦ z.2.1)
  have hs2b : (∑ z, c₂ z * z.2.1) + c₁ q * q.2.1 =
      (∑ z, c₁ z * z.2.1) + (c q + 1) * q.2.1 := sum_update_mul c₁ q (c q + 1) (fun z ↦ z.2.1)
  have hq2' : q.2.1 = p.2.1 := congrArg Fin.val hq2
  rw [hc₁q] at hs0b hs1b hs2b
  rw [hq2'] at hs2b
  have hm1 : c p * p.1.1 = (c p - 1) * p.1.1 + p.1.1 := by
    cases h : c p with | zero => omega | succ k => simp [Nat.succ_mul]
  have hm1' : (c q + 1) * q.1.1 = c q * q.1.1 + q.1.1 := by ring
  have hm2 : c p * p.2.1 = (c p - 1) * p.2.1 + p.2.1 := by
    cases h : c p with | zero => omega | succ k => simp [Nat.succ_mul]
  have hm2' : (c q + 1) * p.2.1 = c q * p.2.1 + p.2.1 := by ring
  change ValidMultiIdx2D j' m l c₂
  exact ⟨by simp [c₂, c₁, Function.update_of_ne hq0.symm, Function.update_of_ne hp0.symm, hc0],
    by omega, by omega, by omega⟩

private lemma validMultiIdx2D_zero_iff {N l : ℕ} (c : Idx2D N → ℕ) :
    ValidMultiIdx2D 0 0 l c ↔ (l = 0 ∧ c = fun _ ↦ 0) := by
  constructor
  · rintro ⟨hc0, hsum, hx1, hx2⟩
    have hc_all : ∀ x : Idx2D N, c x = 0 := fun x ↦ by
      by_cases hx : x = (0, 0)
      · subst hx; exact hc0
      · have hpos : 0 < x.1.1 + x.2.1 := by
          by_contra h0; apply hx; ext <;> simp at h0 ⊢ <;> omega
        have h1 : c x * x.1.1 = 0 := Nat.eq_zero_of_le_zero (hx1 ▸
          Finset.single_le_sum (f := fun z : Idx2D N ↦ c z * z.1.1)
            (fun _ _ ↦ Nat.zero_le _) (mem_univ x))
        have h2 : c x * x.2.1 = 0 := Nat.eq_zero_of_le_zero (hx2 ▸
          Finset.single_le_sum (f := fun z : Idx2D N ↦ c z * z.2.1)
            (fun _ _ ↦ Nat.zero_le _) (mem_univ x))
        rcases Nat.mul_eq_zero.mp h1 with h | _
        · exact h
        · rcases Nat.mul_eq_zero.mp h2 with h | _ <;> [exact h; omega]
    refine ⟨?_, funext hc_all⟩
    simp [hc_all] at hsum; exact hsum.symm
  · rintro ⟨rfl, rfl⟩; simp [ValidMultiIdx2D]

private lemma idx2D_fst_succ_lt {N j m l : ℕ} {c : Idx2D N → ℕ}
    (hc : ValidMultiIdx2D j m l c) (hjm : j + m < N) {x : Idx2D N} (hx : 0 < c x) :
    x.1.1 + 1 < N + 1 := by
  have h1 := Nat.le_mul_of_pos_left x.1.1 hx
  have h2 := Finset.single_le_sum (f := fun y : Idx2D N ↦ c y * y.1.1)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ x)
  have hsum := hc.2.2.1; omega

private lemma deriv_multiIdxWeight_left {N j m l : ℕ} {c : Idx2D N → ℕ}
    (hc : ValidMultiIdx2D j m l c) (hjm : j + m < N) {g : ℝ → ℝ → ℝ} (b₀ : ℝ)
    (hg_diff : ∀ x : Idx2D N, Differentiable ℝ (fun a ↦ mixedPartialAB x.1.1 x.2.1 g a b₀))
    (a₀ : ℝ) :
    deriv (fun a ↦ multiIdxWeight c g a b₀) a₀ =
      ∑ x ∈ Finset.univ.filter (fun x : Idx2D N ↦ 0 < c x),
        if hx : 0 < c x then
          let x' : Idx2D N := (⟨x.1.1 + 1, idx2D_fst_succ_lt hc hjm hx⟩, x.2)
          let c' := Function.update (Function.update c x (c x - 1)) x' (c x' + 1)
          ((x.1.1 + 1 : ℕ) : ℝ) * ((c' x' : ℝ) * multiIdxWeight c' g a₀ b₀)
        else 0 := by
  let invF (x : Idx2D N) : ℝ := 1 / (((x.1.1).factorial : ℝ) * ((x.2.1).factorial : ℝ))
  let F : Idx2D N → ℝ → ℝ := fun x a ↦
    (1 / ((c x).factorial : ℝ)) * (invF x * mixedPartialAB x.1.1 x.2.1 g a b₀) ^ (c x)
  have hF_diff : ∀ x ∈ (Finset.univ : Finset (Idx2D N)), DifferentiableAt ℝ (F x) a₀ :=
    fun x _ ↦ (((hg_diff x a₀).const_mul _).pow _).const_mul _
  have hprod : deriv (fun a ↦ ∏ x : Idx2D N, F x a) a₀ =
      ∑ x : Idx2D N, deriv (F x) a₀ * ∏ y ∈ Finset.univ.erase x, F y a₀ := by
    simpa [smul_eq_mul, mul_comm] using deriv_fun_finsetProd (u := Finset.univ) hF_diff
  change deriv (fun a ↦ ∏ x : Idx2D N, F x a) a₀ = _
  rw [hprod, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Idx2D N ↦ 0 < c x)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : Idx2D N ↦ ¬ 0 < c x),
      deriv (F x) a₀ * ∏ y ∈ Finset.univ.erase x, F y a₀ = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      simp only [mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hx
      rw [show F x = fun _ ↦ 1 by ext a; simp [F, hx]]; simp
  rw [hzero, add_zero]; refine Finset.sum_congr rfl fun x hx_mem ↦ ?_
  have hx : 0 < c x := (Finset.mem_filter.mp hx_mem).2
  simp only [hx, ↓reduceDIte]
  set x' : Idx2D N := (⟨x.1.1 + 1, idx2D_fst_succ_lt hc hjm hx⟩, x.2)
  have hxx' : x ≠ x' := by intro h; have := congrArg (fun p : Idx2D N ↦ p.1.1) h; simp [x'] at this
  set c' := Function.update (Function.update c x (c x - 1)) x' (c x' + 1)
  have hderiv_Fx : deriv (F x) a₀ = (1 / ((c x).factorial : ℝ)) *
      ((c x : ℝ) * ((invF x * mixedPartialAB x.1.1 x.2.1 g a₀ b₀) ^ (c x - 1)) *
        (invF x * mixedPartialAB (x.1.1 + 1) x.2.1 g a₀ b₀)) := by
    have hd : HasDerivAt (F x) ((1 / ((c x).factorial : ℝ)) *
        ((c x : ℝ) * ((invF x * mixedPartialAB x.1.1 x.2.1 g a₀ b₀) ^ (c x - 1)) *
          (invF x * deriv (fun a ↦ mixedPartialAB x.1.1 x.2.1 g a b₀) a₀))) a₀ :=
      ((((hg_diff x a₀).hasDerivAt.const_mul _).pow (c x)).const_mul _)
    rw [hd.deriv, ← mixedPartialAB_succ_left]
  rw [hderiv_Fx,
    (Finset.insert_erase (Finset.mem_erase.mpr ⟨hxx'.symm, mem_univ x'⟩)).symm,
    Finset.prod_insert (Finset.notMem_erase x' _)]
  have hW' : multiIdxWeight c' g a₀ b₀ =
      ((1 / ((c' x).factorial : ℝ)) * (invF x * mixedPartialAB x.1.1 x.2.1 g a₀ b₀) ^ (c' x)) *
      (((1 / ((c' x').factorial : ℝ)) *
        (invF x' * mixedPartialAB x'.1.1 x'.2.1 g a₀ b₀) ^ (c' x')) *
        ∏ y ∈ (Finset.univ.erase x).erase x', F y a₀) := by
    unfold multiIdxWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ x),
      ← Finset.mul_prod_erase (Finset.univ.erase x) _
        (Finset.mem_erase.mpr ⟨hxx'.symm, mem_univ x'⟩)]
    congr 2; refine Finset.prod_congr rfl fun y hy ↦ ?_
    simp only [mem_erase, mem_univ, and_true] at hy
    simp [F, invF, c', Function.update_of_ne hy.1, Function.update_of_ne hy.2]
  rw [hW']
  have hcx : c' x = c x - 1 := by simp [c', Function.update_of_ne hxx']
  have hcx' : c' x' = c x' + 1 := by simp [c']
  have hfac_cx : ((c x).factorial : ℝ) = (c x : ℝ) * ((c x - 1).factorial : ℝ) := by
    cases h : c x with | zero => omega | succ k => simp [Nat.factorial_succ]
  have hfac_cx' : ((c x' + 1).factorial : ℝ) = ((c x' + 1 : ℕ) : ℝ) * ((c x').factorial : ℝ) := by
    simp [Nat.factorial_succ]
  have hfac_x1 : ((x.1.1 + 1).factorial : ℝ) =
      ((x.1.1 + 1 : ℕ) : ℝ) * ((x.1.1).factorial : ℝ) := by simp [Nat.factorial_succ]
  have hcx_ne : (c x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac1_ne : ((x.1.1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2_ne : ((x.2.1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfaccx_ne : ((c x - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfaccx'_ne : ((c x').factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [F, invF, x', hcx, hcx', hfac_cx, hfac_cx', hfac_x1, pow_succ]
  field_simp [hcx_ne, hfac1_ne, hfac2_ne, hfaccx_ne, hfaccx'_ne]

private lemma differentiableAt_finset_prod_real {α : Type*} (s : Finset α) (F : α → ℝ → ℝ)
    (a : ℝ) (h : ∀ x ∈ s, DifferentiableAt ℝ (F x) a) :
    DifferentiableAt ℝ (fun t ↦ ∏ x ∈ s, F x t) a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.prod_insert hx]
    exact (h x (mem_insert_self x s)).mul (ih fun y hy ↦ h y (mem_insert_of_mem hy))

private lemma multiIdx_step_left {N j' m' : ℕ} (hlt : j' + m' < N)
    {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ} (b' : ℝ) (hf : ContDiff ℝ ((N + 1 : ℕ)) f)
    (hg_diff : ∀ x : Idx2D N, Differentiable ℝ (fun a ↦ mixedPartialAB x.1.1 x.2.1 g a b'))
    (ih : ∀ a', mixedPartialAB j' m' (fun a b ↦ f (g a b)) a' b' =
      ∑ l ∈ Finset.range (j' + m' + 1), iteratedDeriv l f (g a' b') *
        ∑ c : MultiIdx2D N j' m' l,
          (j'.factorial : ℝ) * (m'.factorial : ℝ) * multiIdxWeight c.1 g a' b')
    (a' : ℝ) :
    mixedPartialAB (j' + 1) m' (fun a b ↦ f (g a b)) a' b' =
      ∑ l ∈ Finset.range (j' + 1 + m' + 1), iteratedDeriv l f (g a' b') *
        ∑ c : MultiIdx2D N (j' + 1) m' l,
          ((j' + 1).factorial : ℝ) * (m'.factorial : ℝ) * multiIdxWeight c.1 g a' b' := by
  classical
  rw [mixedPartialAB_succ_left, funext ih]
  have hg0_diff : DifferentiableAt ℝ (fun a ↦ g a b') a' := by
    simpa [mixedPartialAB_zero_zero] using hg_diff (0, 0) a'
  have hW_diff : ∀ c : Idx2D N → ℕ, DifferentiableAt ℝ (fun a ↦ multiIdxWeight c g a b') a' :=
    fun c ↦ differentiableAt_finset_prod_real Finset.univ _ a' fun x _ ↦
      (((hg_diff x a').const_mul _).pow _).const_mul _
  have hterm_hd : ∀ l ∈ Finset.range (j' + m' + 1),
      HasDerivAt (fun a ↦ iteratedDeriv l f (g a b') *
        ∑ c : MultiIdx2D N j' m' l,
          (j'.factorial : ℝ) * (m'.factorial : ℝ) * multiIdxWeight c.1 g a b')
        (∑ c : MultiIdx2D N j' m' l,
          ((iteratedDeriv (l + 1) f (g a' b') * deriv (fun a ↦ g a b') a') *
            ((j'.factorial : ℝ) * (m'.factorial : ℝ) * multiIdxWeight c.1 g a' b') +
          iteratedDeriv l f (g a' b') * ((j'.factorial : ℝ) * (m'.factorial : ℝ) *
            deriv (fun a ↦ multiIdxWeight c.1 g a b') a'))) a' := by
    intro l hl; rw [Finset.mem_range] at hl
    have hfl := hf.differentiable_iteratedDeriv l (Nat.cast_lt.mpr (by omega))
    have hd_f : HasDerivAt (fun a ↦ iteratedDeriv l f (g a b'))
        (iteratedDeriv (l + 1) f (g a' b') * deriv (fun a ↦ g a b') a') a' := by
      have hd1 : HasDerivAt (iteratedDeriv l f) (iteratedDeriv (l + 1) f (g a' b')) (g a' b') := by
        rw [iteratedDeriv_succ]; exact (hfl (g a' b')).hasDerivAt
      simpa [Function.comp_def] using hd1.comp a' hg0_diff.hasDerivAt
    have hd_s := HasDerivAt.fun_sum (u := (Finset.univ : Finset (MultiIdx2D N j' m' l)))
      fun c _ ↦ ((hW_diff c.1).hasDerivAt.const_mul ((j'.factorial : ℝ) * (m'.factorial : ℝ)))
    convert hd_f.mul hd_s using 1
    simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  rw [(HasDerivAt.fun_sum hterm_hd).deriv]
  let e10 : Idx2D N := (⟨1, by omega⟩, 0)
  let LType := Σ (l : Fin (j' + m' + 1)) (c : MultiIdx2D N j' m' l.1),
    {x : Idx2D N // x = (0, 0) ∨ 0 < c.1 x}
  let RType := Σ (l' : Fin (j' + 1 + m' + 1)) (c' : MultiIdx2D N (j' + 1) m' l'.1),
    {y : Idx2D N // 0 < c'.1 y ∧ 0 < y.1.1}
  have hL_ext : ∀ {t₁ t₂ : LType},
      t₁.1.1 = t₂.1.1 → t₁.2.1.1 = t₂.2.1.1 → t₁.2.2.1 = t₂.2.2.1 → t₁ = t₂ := by
    rintro ⟨l₁, c₁, x₁⟩ ⟨l₂, c₂, x₂⟩ hl hc hx
    obtain rfl := Fin.ext hl; obtain rfl := Subtype.ext hc; obtain rfl := Subtype.ext hx; rfl
  have hR_ext : ∀ {t₁ t₂ : RType},
      t₁.1.1 = t₂.1.1 → t₁.2.1.1 = t₂.2.1.1 → t₁.2.2.1 = t₂.2.2.1 → t₁ = t₂ := by
    rintro ⟨l₁, c₁, y₁⟩ ⟨l₂, c₂, y₂⟩ hl hc hy
    obtain rfl := Fin.ext hl; obtain rfl := Subtype.ext hc; obtain rfl := Subtype.ext hy; rfl
  have he10_ne : e10 ≠ (0, 0) := fun h ↦ by
    have := congrArg (fun p : Idx2D N ↦ p.1.1) h; simp [e10] at this
  have hL_to_R0 : ∀ (l : Fin (j' + m' + 1)) (c : MultiIdx2D N j' m' l.1),
      ValidMultiIdx2D (j' + 1) m' (l.1 + 1) (Function.update c.1 e10 (c.1 e10 + 1)) := by
    intro l c; rcases c.2 with ⟨hc0, hsum, hx1, hx2⟩
    let c' := Function.update c.1 e10 (c.1 e10 + 1)
    have hs0 : (∑ z, c' z) + c.1 e10 = (∑ z, c.1 z) + (c.1 e10 + 1) :=
      sum_update_plain c.1 e10 (c.1 e10 + 1)
    have hs1 : (∑ z, c' z * z.1.1) + c.1 e10 * e10.1.1 =
        (∑ z, c.1 z * z.1.1) + (c.1 e10 + 1) * e10.1.1 :=
      sum_update_mul c.1 e10 (c.1 e10 + 1) (fun z ↦ z.1.1)
    have hs2 : (∑ z, c' z * z.2.1) + c.1 e10 * e10.2.1 =
        (∑ z, c.1 z * z.2.1) + (c.1 e10 + 1) * e10.2.1 :=
      sum_update_mul c.1 e10 (c.1 e10 + 1) (fun z ↦ z.2.1)
    have he1 : e10.1.1 = 1 := rfl; have he2 : e10.2.1 = 0 := rfl
    rw [he1, mul_one, mul_one] at hs1; rw [he2, mul_zero, mul_zero] at hs2
    change ValidMultiIdx2D (j' + 1) m' (l.1 + 1) c'
    exact ⟨by simp [c', Function.update_of_ne he10_ne.symm, hc0], by omega, by omega, by omega⟩
  have hL_to_R1 : ∀ (l : Fin (j' + m' + 1)) (c : MultiIdx2D N j' m' l.1) (x : Idx2D N)
      (hx0 : x ≠ (0, 0)) (hxpos : 0 < c.1 x) (hx1_lt : x.1.1 + 1 < N + 1),
      let x' : Idx2D N := (⟨x.1.1 + 1, hx1_lt⟩, x.2)
      ValidMultiIdx2D (j' + 1) m' l.1
        (Function.update (Function.update c.1 x (c.1 x - 1)) x' (c.1 x' + 1)) := by
    intro l c x hx0 hxpos hx1_lt x'
    have hxx' : x ≠ x' := fun h ↦ by have := congrArg (fun p : Idx2D N ↦ p.1.1) h; simp [x'] at this
    have hx'0 : x' ≠ (0, 0) := fun h ↦ by
      have := congrArg (fun p : Idx2D N ↦ p.1.1) h; simp [x'] at this
    exact validMultiIdx2D_shift c.2 hxx' hx0 hx'0 hxpos (by simp [x']; omega) rfl
  have hR_to_L0 : ∀ (l' : Fin (j' + 1 + m' + 1)) (c' : MultiIdx2D N (j' + 1) m' l'.1)
      (hce : 0 < c'.1 e10),
      1 ≤ l'.1 ∧ ValidMultiIdx2D j' m' (l'.1 - 1) (Function.update c'.1 e10 (c'.1 e10 - 1)) := by
    intro l' c' hce; rcases c'.2 with ⟨hc'0, hsum', hx1', hx2'⟩
    have hl'_pos : 1 ≤ l'.1 := by
      have := Finset.single_le_sum (f := c'.1) (fun _ _ ↦ Nat.zero_le _) (mem_univ e10); omega
    let c'' := Function.update c'.1 e10 (c'.1 e10 - 1)
    have hs0 : (∑ z, c'' z) + c'.1 e10 = (∑ z, c'.1 z) + (c'.1 e10 - 1) :=
      sum_update_plain c'.1 e10 (c'.1 e10 - 1)
    have hs1 : (∑ z, c'' z * z.1.1) + c'.1 e10 * e10.1.1 =
        (∑ z, c'.1 z * z.1.1) + (c'.1 e10 - 1) * e10.1.1 :=
      sum_update_mul c'.1 e10 (c'.1 e10 - 1) (fun z ↦ z.1.1)
    have hs2 : (∑ z, c'' z * z.2.1) + c'.1 e10 * e10.2.1 =
        (∑ z, c'.1 z * z.2.1) + (c'.1 e10 - 1) * e10.2.1 :=
      sum_update_mul c'.1 e10 (c'.1 e10 - 1) (fun z ↦ z.2.1)
    have he1 : e10.1.1 = 1 := rfl; have he2 : e10.2.1 = 0 := rfl
    rw [he1, mul_one, mul_one] at hs1; rw [he2, mul_zero, mul_zero] at hs2
    change 1 ≤ l'.1 ∧ ValidMultiIdx2D j' m' (l'.1 - 1) c''
    exact ⟨hl'_pos,
      ⟨by simp [c'', Function.update_of_ne he10_ne.symm, hc'0], by omega, by omega, by omega⟩⟩
  have hR_to_L1 : ∀ (l' : Fin (j' + 1 + m' + 1)) (c' : MultiIdx2D N (j' + 1) m' l'.1)
      (y : Idx2D N) (hye10 : y ≠ e10) (hcy : 0 < c'.1 y) (hy1 : 0 < y.1.1),
      let x : Idx2D N := (⟨y.1.1 - 1, by omega⟩, y.2)
      l'.1 < j' + m' + 1 ∧ ValidMultiIdx2D j' m' l'.1
        (Function.update (Function.update c'.1 y (c'.1 y - 1)) x (c'.1 x + 1)) := by
    intro l' c' y hye10 hcy hy1 x
    have hyx : y ≠ x := fun h ↦ by
      have := congrArg (fun p : Idx2D N ↦ p.1.1) h; simp [x] at this; omega
    have hy0 : y ≠ (0, 0) := fun h ↦ by subst h; simp at hy1
    have hx0 : x ≠ (0, 0) := fun h ↦ hye10 <| by
      ext
      · have : y.1.1 - 1 = 0 := congrArg (fun p : Idx2D N ↦ p.1.1) h; simp [e10]; omega
      · simpa [e10] using congrArg (fun p : Idx2D N ↦ p.2.1) h
    rcases validMultiIdx2D_shift (j' := j') c'.2 hyx hy0 hx0 hcy (by simp [x]; omega) rfl with
      ⟨hc''0, hc''_sum, hc''_1, hc''_2⟩
    set c'' := Function.update (Function.update c'.1 y (c'.1 y - 1)) x (c'.1 x + 1)
    have hle : ∑ z : Idx2D N, c'' z ≤ ∑ z : Idx2D N, c'' z * (z.1.1 + z.2.1) :=
      Finset.sum_le_sum fun z _ ↦ by
        by_cases hz : z = (0, 0)
        · subst hz; simp [hc''0]
        · exact Nat.le_mul_of_pos_right _ (by
            by_contra h0; apply hz; ext <;> simp at h0 ⊢ <;> omega)
    have hdist : (∑ z : Idx2D N, c'' z * (z.1.1 + z.2.1)) =
        (∑ z : Idx2D N, c'' z * z.1.1) + (∑ z : Idx2D N, c'' z * z.2.1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact ⟨by omega, ⟨hc''0, hc''_sum, hc''_1, hc''_2⟩⟩
  let φ : LType ≃ RType :=
    { toFun := fun ⟨l, c, ⟨x, hx⟩⟩ ↦
        if hx0 : x = (0, 0) then
          ⟨⟨l.1 + 1, by omega⟩, ⟨Function.update c.1 e10 (c.1 e10 + 1), hL_to_R0 l c⟩,
            ⟨e10, ⟨by simp, by simp [e10]⟩⟩⟩
        else
          let hxpos : 0 < c.1 x := hx.resolve_left hx0
          let hx1_lt := idx2D_fst_succ_lt c.2 hlt hxpos
          let x' : Idx2D N := (⟨x.1.1 + 1, hx1_lt⟩, x.2)
          ⟨⟨l.1, by omega⟩,
            ⟨Function.update (Function.update c.1 x (c.1 x - 1)) x' (c.1 x' + 1),
              hL_to_R1 l c x hx0 hxpos hx1_lt⟩, ⟨x', ⟨by simp, by simp [x']⟩⟩⟩
      invFun := fun ⟨l', c', ⟨y, hy⟩⟩ ↦
        if hye10 : y = e10 then
          let h0 := hR_to_L0 l' c' (hye10 ▸ hy.1)
          ⟨⟨l'.1 - 1, by omega⟩, ⟨Function.update c'.1 e10 (c'.1 e10 - 1), h0.2⟩,
            ⟨(0, 0), Or.inl rfl⟩⟩
        else
          let x : Idx2D N := (⟨y.1.1 - 1, by have := hy.2; omega⟩, y.2)
          let h1 := hR_to_L1 l' c' y hye10 hy.1 hy.2
          ⟨⟨l'.1, h1.1⟩,
            ⟨Function.update (Function.update c'.1 y (c'.1 y - 1)) x (c'.1 x + 1), h1.2⟩,
            ⟨x, Or.inr (by simp)⟩⟩
      left_inv := fun ⟨l, c, ⟨x, hx⟩⟩ ↦ by
        dsimp only; split_ifs with hx0
        · subst hx0; simp only [↓reduceDIte]; refine hL_ext (by simp) ?_ rfl
          ext z; rcases eq_or_ne z e10 with rfl | hz <;> simp [Function.update_of_ne, *]
        · dsimp only
          set x' : Idx2D N := (⟨x.1.1 + 1, idx2D_fst_succ_lt c.2 hlt (hx.resolve_left hx0)⟩, x.2)
          have hx1_ne : x' ≠ e10 := fun h ↦ hx0 <| by
            ext
            · have : x'.1.1 = 1 := congrArg (fun p : Idx2D N ↦ p.1.1) h
              dsimp [x'] at this; change x.1.1 = 0; omega
            · simpa [x', e10] using congrArg (fun p : Idx2D N ↦ p.2.1) h
          split_ifs with hye10
          · exact absurd hye10 hx1_ne
          · have hxx' : x ≠ x' := fun h ↦ by
              have := congrArg (fun p : Idx2D N ↦ p.1.1) h; simp [x'] at this
            have hx_back : ((⟨x'.1.1 - 1, by have := x'.1.2; omega⟩, x'.2) : Idx2D N) = x := by
              ext <;> simp [x']
            have hxpos : 0 < c.1 x := hx.resolve_left hx0
            refine hL_ext rfl ?_ hx_back; ext z; dsimp only; rw [hx_back]
            by_cases hzx' : z = x'
            · dsimp only [x'] at hxx' hzx'; subst hzx'; simp [Function.update_of_ne hxx'.symm]
            · dsimp only [x'] at hxx' hzx'
              by_cases hzx : z = x
              · subst hzx; simp [Function.update_of_ne hxx']; omega
              · simp [Function.update_of_ne hzx', Function.update_of_ne hzx]
      right_inv := fun ⟨l', c', ⟨y, hy⟩⟩ ↦ by
        dsimp only; split_ifs with hye10
        · subst hye10; simp only [↓reduceDIte]
          refine hR_ext (Nat.sub_add_cancel (hR_to_L0 l' c' hy.1).1) ?_ rfl
          ext z; rcases eq_or_ne z e10 with rfl | hz
          · simp; have := hy.1; omega
          · simp [Function.update_of_ne hz]
        · dsimp only
          set x : Idx2D N := (⟨y.1.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) y.1.2⟩, y.2)
          have hx0 : x ≠ (0, 0) := fun h ↦ hye10 <| by
            ext
            · have : x.1.1 = 0 := congrArg (fun p : Idx2D N ↦ p.1.1) h
              dsimp [x] at this; have := hy.2; simp [e10]; omega
            · simpa [x, e10] using congrArg (fun p : Idx2D N ↦ p.2.1) h
          split_ifs with hx0'
          · exact absurd hx0' hx0
          · have hxy : x ≠ y := fun h ↦ by
              have := congrArg (fun p : Idx2D N ↦ p.1.1) h; simp [x] at this; have := hy.2; omega
            have hy_back : ((⟨x.1.1 + 1, by simp [x]; have := hy.2; have := y.1.2; omega⟩, x.2) :
                Idx2D N) = y := by
              ext <;> [ (simp [x]; have := hy.2; omega); simp [x] ]
            refine hR_ext rfl ?_ hy_back; ext z; dsimp only; rw [hy_back]
            by_cases hzx : z = x
            · dsimp only [x] at hxy hzx; subst hzx; simp [Function.update_of_ne hxy]
            · dsimp only [x] at hxy hzx
              by_cases hzy : z = y
              · subst hzy; simp [Function.update_of_ne hxy.symm]; have := hy.1; omega
              · simp [Function.update_of_ne hzx, Function.update_of_ne hzy] }
  let wL : LType → ℝ := fun ⟨l, c, ⟨x, hx⟩⟩ ↦
    if hx0 : x = (0, 0) then
      (iteratedDeriv (l.1 + 1) f (g a' b') * deriv (fun a ↦ g a b') a') *
        ((j'.factorial : ℝ) * (m'.factorial : ℝ) * multiIdxWeight c.1 g a' b')
    else
      let x' : Idx2D N := (⟨x.1.1 + 1, idx2D_fst_succ_lt c.2 hlt (hx.resolve_left hx0)⟩, x.2)
      let c' := Function.update (Function.update c.1 x (c.1 x - 1)) x' (c.1 x' + 1)
      iteratedDeriv l.1 f (g a' b') * ((j'.factorial : ℝ) * (m'.factorial : ℝ) *
        (((x.1.1 + 1 : ℕ) : ℝ) * ((c' x' : ℝ) * multiIdxWeight c' g a' b')))
  let wR : RType → ℝ := fun ⟨l', c', ⟨y, _⟩⟩ ↦
    iteratedDeriv l'.1 f (g a' b') * ((j'.factorial : ℝ) * (m'.factorial : ℝ) *
      ((y.1.1 : ℝ) * ((c'.1 y : ℝ) * multiIdxWeight c'.1 g a' b')))
  have hw_eq : ∀ t : LType, wL t = wR (φ t) := by
    rintro ⟨l, c, ⟨x, hx⟩⟩; simp only [wL, wR, φ, Equiv.coe_fn_mk]; split_ifs with hx0
    · subst hx0; dsimp only
      set c' := Function.update c.1 e10 (c.1 e10 + 1)
      let rest := ∏ z ∈ Finset.univ.erase e10, (1 / ((c.1 z).factorial : ℝ)) *
        ((1 / (((z.1.1).factorial : ℝ) * ((z.2.1).factorial : ℝ))) *
          mixedPartialAB z.1.1 z.2.1 g a' b') ^ (c.1 z)
      have hW'_e10 : multiIdxWeight c' g a' b' = ((1 / ((c' e10).factorial : ℝ)) *
          ((1 / (((e10.1.1).factorial : ℝ) * ((e10.2.1).factorial : ℝ))) *
            mixedPartialAB e10.1.1 e10.2.1 g a' b') ^ (c' e10)) * rest := by
        unfold multiIdxWeight; rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ e10)]
        congr 1; refine Finset.prod_congr rfl fun z hz ↦ ?_
        simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hz)]
      have hW_e10 : multiIdxWeight c.1 g a' b' = ((1 / ((c.1 e10).factorial : ℝ)) *
          ((1 / (((e10.1.1).factorial : ℝ) * ((e10.2.1).factorial : ℝ))) *
            mixedPartialAB e10.1.1 e10.2.1 g a' b') ^ (c.1 e10)) * rest := by
        unfold multiIdxWeight; rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ e10)]
      have hc'e10 : c' e10 = c.1 e10 + 1 := by simp [c']
      have hfac : ((c.1 e10 + 1).factorial : ℝ) =
          ((c.1 e10 + 1 : ℕ) : ℝ) * ((c.1 e10).factorial : ℝ) := by simp [Nat.factorial_succ]
      have hne : ((c.1 e10).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd1 : mixedPartialAB e10.1.1 e10.2.1 g a' b' = deriv (fun a ↦ g a b') a' := by
        simp [e10, mixedPartialAB_def]
      rw [hW'_e10, hW_e10, hc'e10, hd1, hfac]
      simp only [e10, Fin.val_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
        mul_one, one_div, inv_one, pow_succ]; field_simp [hne]
    · rfl
  have hLHS : (∑ l ∈ Finset.range (j' + m' + 1),
      ∑ c : MultiIdx2D N j' m' l,
        ((iteratedDeriv (l + 1) f (g a' b') * deriv (fun a ↦ g a b') a') *
          ((j'.factorial : ℝ) * (m'.factorial : ℝ) * multiIdxWeight c.1 g a' b') +
        iteratedDeriv l f (g a' b') * ((j'.factorial : ℝ) * (m'.factorial : ℝ) *
          deriv (fun a ↦ multiIdxWeight c.1 g a b') a'))) = ∑ t : LType, wL t := by
    rw [Finset.sum_range, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    let S := Finset.univ.filter (fun x : Idx2D N ↦ x = (0, 0) ∨ 0 < c.1 x)
    let Spos := Finset.univ.filter (fun x : Idx2D N ↦ 0 < c.1 x)
    have hS_eq : S = insert (0, 0) Spos := by
      ext z; simp only [S, Spos, mem_filter, mem_univ, true_and, mem_insert]
    let gL : Idx2D N → ℝ := fun z ↦ if hz : z = (0, 0) ∨ 0 < c.1 z then wL ⟨l, c, ⟨z, hz⟩⟩ else 0
    have h1 : (∑ x : {x : Idx2D N // x = (0, 0) ∨ 0 < c.1 x}, wL ⟨l, c, x⟩) = ∑ z ∈ S, gL z := by
      have hwg : ∀ x : {x : Idx2D N // x = (0, 0) ∨ 0 < c.1 x}, wL ⟨l, c, x⟩ = gL x.1 :=
        fun ⟨z, hz⟩ ↦ by simp [gL, hz]
      simp_rw [hwg]; exact (Finset.sum_subtype S (fun z ↦ by simp [S]) gL).symm
    rw [h1, hS_eq, Finset.sum_insert (by simp [Spos, c.2.1] : ((0, 0) : Idx2D N) ∉ Spos)]; congr 1
    rw [deriv_multiIdxWeight_left c.2 hlt b' hg_diff a', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzpos : 0 < c.1 z := (Finset.mem_filter.mp hz).2
    have hz0 : z ≠ (0, 0) := fun h ↦ by subst h; exact absurd c.2.1 (by omega)
    simp [gL, wL, hzpos, hz0]
  have hRHS : ∑ t : RType, wR t = ∑ l ∈ Finset.range (j' + 1 + m' + 1),
      iteratedDeriv l f (g a' b') * ∑ c : MultiIdx2D N (j' + 1) m' l,
        ((j' + 1).factorial : ℝ) * (m'.factorial : ℝ) * multiIdxWeight c.1 g a' b' := by
    rw [Finset.sum_range, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [Fintype.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ ↦ ?_
    let T := Finset.univ.filter (fun y : Idx2D N ↦ 0 < c'.1 y ∧ 0 < y.1.1)
    let gR : Idx2D N → ℝ := fun z ↦ (iteratedDeriv l'.1 f (g a' b') *
      ((j'.factorial : ℝ) * (m'.factorial : ℝ) * multiIdxWeight c'.1 g a' b')) *
      ((c'.1 z : ℝ) * (z.1.1 : ℝ))
    have hsum_y : (∑ y : {y : Idx2D N // 0 < c'.1 y ∧ 0 < y.1.1}, wR ⟨l', c', y⟩) =
        (iteratedDeriv l'.1 f (g a' b') * ((j'.factorial : ℝ) * (m'.factorial : ℝ) *
          multiIdxWeight c'.1 g a' b')) * ∑ y ∈ T, ((c'.1 y : ℝ) * (y.1.1 : ℝ)) := by
      have hwg : ∀ y : {y : Idx2D N // 0 < c'.1 y ∧ 0 < y.1.1}, wR ⟨l', c', y⟩ = gR y.1 :=
        fun ⟨z, _⟩ ↦ by dsimp only [wR, gR]; ring
      simp_rw [hwg]; rw [← Finset.sum_subtype T (fun y ↦ by simp [T]) gR, ← Finset.mul_sum]
    have hT_all : (∑ y ∈ T, ((c'.1 y : ℝ) * (y.1.1 : ℝ))) =
        ∑ y : Idx2D N, ((c'.1 y : ℝ) * (y.1.1 : ℝ)) :=
      Finset.sum_subset (Finset.subset_univ T) fun y _ hy ↦ by
        simp only [T, mem_filter, mem_univ, true_and, not_and_or, not_lt, Nat.le_zero] at hy
        rcases hy with h0 | h0 <;> simp [h0]
    have hval : (∑ y : Idx2D N, ((c'.1 y : ℝ) * (y.1.1 : ℝ))) = ((j' + 1 : ℕ) : ℝ) := by
      rw [show (∑ y : Idx2D N, ((c'.1 y : ℝ) * (y.1.1 : ℝ))) =
        ((∑ y : Idx2D N, c'.1 y * y.1.1 : ℕ) : ℝ) by push_cast; rfl, c'.2.2.2.1]
    rw [hsum_y, hT_all, hval, show ((j' + 1).factorial : ℝ) =
      ((j' + 1 : ℕ) : ℝ) * (j'.factorial : ℝ) by simp [Nat.factorial_succ]]; ring
  rw [hLHS, Fintype.sum_equiv φ wL wR hw_eq, hRHS]

private lemma multiIdx_base_zero_zero (N : ℕ) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (a₀ b₀ : ℝ) :
    mixedPartialAB 0 0 (fun a b ↦ f (g a b)) a₀ b₀ =
      ∑ l ∈ Finset.range (0 + 0 + 1), iteratedDeriv l f (g a₀ b₀) *
        ∑ c : MultiIdx2D N 0 0 l,
          ((0 : ℕ).factorial : ℝ) * ((0 : ℕ).factorial : ℝ) * multiIdxWeight c.1 g a₀ b₀ := by
  classical
  simp only [Nat.add_zero, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    iteratedDeriv_zero, mixedPartialAB_zero_zero]
  let c₀ : MultiIdx2D N 0 0 0 := ⟨fun _ ↦ 0, (validMultiIdx2D_zero_iff _).mpr ⟨rfl, rfl⟩⟩
  rw [Finset.sum_eq_single c₀]
  · simp [c₀, multiIdxWeight_zero]
  · intro c _ hc; exact absurd (Subtype.ext ((validMultiIdx2D_zero_iff c.1).mp c.2).2) hc
  · intro h; exact absurd (mem_univ c₀) h

/-! ### Smooth Cutoff Extension around a Point in 1D -/

private lemma exists_contDiff_nat_eq_nhds (K : ℕ) {h : ℝ → ℝ} {x₀ : ℝ}
    (hh : ContDiffAt ℝ (⊤ : ℕ∞) h x₀) :
    ∃ H : ℝ → ℝ, ContDiff ℝ (K : ℕ) H ∧ H =ᶠ[nhds x₀] h := by
  have hev : ∀ᶠ y in nhds x₀, ContDiffAt ℝ (K : ℕ) h y :=
    (hh.of_le (by simp)).eventually (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let b : ContDiffBump x₀ :=
    { rIn := δ / 2, rOut := 3 * δ / 4, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let H : ℝ → ℝ := fun y ↦ b y * h y
  let S : Set ℝ := Metric.closedBall x₀ (3 * δ / 4)
  have hsupp : Function.support b ⊆ S := by rw [b.support_eq]; exact Metric.ball_subset_closedBall
  refine ⟨H, contDiff_iff_contDiffAt.mpr fun y ↦ ?_, ?_⟩
  · by_cases hyS : y ∈ S
    · have hy_ball : y ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_closedBall] at hyS; rw [Metric.mem_ball]; linarith
      exact b.contDiff.contDiffAt.mul (hball y hy_ball)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      refine Filter.eventually_of_mem
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hyS) fun z hz ↦ ?_
      have hbz : b z = 0 := by by_contra hne; exact hz (hsupp hne)
      simp [H, hbz]
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ (half_pos hδ)) fun y hy ↦ ?_
    simp [H, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]

/-! ### One-Dimensional Faà di Bruno Formula -/

private lemma faaDiBruno_1d_cN (m : ℕ) {f₁ g₁ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ ((m + 1 : ℕ)) f₁) (hg₁ : ContDiff ℝ ((m + 1 : ℕ)) g₁) (x : ℝ) :
    iteratedDeriv m (fun y ↦ f₁ (g₁ y)) x =
      ∑ β : FaaDiBrunoIndex1D m,
        ((m.factorial : ℝ) / (∏ j : Fin m, ((β.1 j).factorial : ℝ))) *
          iteratedDeriv (∑ j : Fin m, β.1 j) f₁ (g₁ x) *
          ∏ j : Fin m,
            ((1 / (((j.1 + 1).factorial : ℝ))) * iteratedDeriv (j.1 + 1) g₁ x) ^ (β.1 j) := by
  classical
  let g : ℝ → ℝ → ℝ := fun a _ ↦ g₁ a
  have hg_diff : ∀ z : Idx2D m, Differentiable ℝ (fun a ↦ mixedPartialAB z.1.1 z.2.1 g a 0) := by
    intro z; cases hz2 : z.2.1 with
    | zero =>
      rw [show (fun a ↦ mixedPartialAB z.1.1 0 g a 0) = iteratedDeriv z.1.1 g₁ by ext a; simp [g]]
      exact hg₁.differentiable_iteratedDeriv z.1.1 (Nat.cast_lt.mpr z.1.2)
    | succ k =>
      rw [show (fun a ↦ mixedPartialAB z.1.1 (k + 1) g a 0) = fun _ ↦ 0 by
        ext a; simp [mixedPartialAB_def, g, iteratedDeriv_succ']]
      exact differentiable_const 0
  have h2d : ∀ k ≤ m, ∀ a', mixedPartialAB k 0 (fun a b ↦ f₁ (g a b)) a' 0 =
      ∑ l ∈ Finset.range (k + 0 + 1), iteratedDeriv l f₁ (g a' 0) *
        ∑ c : MultiIdx2D m k 0 l,
          (k.factorial : ℝ) * ((0 : ℕ).factorial : ℝ) * multiIdxWeight c.1 g a' 0 := by
    intro k hk; induction k with
    | zero => intro a'; exact multiIdx_base_zero_zero m f₁ g a' 0
    | succ k ih => intro a'; exact multiIdx_step_left (by omega) 0 hf₁ hg_diff (ih (by omega)) a'
  have hmain := h2d m le_rfl x
  simp only [mixedPartialAB_zero_right, g, Nat.add_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one] at hmain
  rw [hmain, Finset.sum_range]
  let emb1D : Fin m → Idx2D m := fun i ↦ (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, 0)
  have hemb_inj : Function.Injective emb1D := fun i₁ i₂ h ↦ by
    have := congrArg (fun p : Idx2D m ↦ p.1.1) h; ext; dsimp [emb1D] at this; omega
  let cOf1D : FaaDiBrunoIndex1D m → Idx2D m → ℕ := fun β z ↦
    ∑ i : Fin m, if emb1D i = z then β.1 i else 0
  have hcOf1D_apply : ∀ (β : FaaDiBrunoIndex1D m) (i : Fin m), cOf1D β (emb1D i) = β.1 i := by
    intro β i; dsimp [cOf1D]
    rw [Finset.sum_congr rfl fun j _ ↦ show (if emb1D j = emb1D i then β.1 j else 0) =
      if j = i then β.1 j else 0 by simp [hemb_inj.eq_iff], Finset.sum_ite_eq' Finset.univ i]
    simp
  have hsum_β_le : ∀ β : FaaDiBrunoIndex1D m, (∑ i : Fin m, β.1 i) < m + 1 := fun β ↦
    Nat.lt_succ_of_le <| (Finset.sum_le_sum fun i _ ↦
      Nat.le_mul_of_pos_left (β.1 i) (by omega : 0 < i.1 + 1)).trans (le_of_eq β.2)
  have hcOf1D_valid : ∀ β : FaaDiBrunoIndex1D m,
      ValidMultiIdx2D m 0 (∑ i : Fin m, β.1 i) (cOf1D β) := by
    intro β; refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [cOf1D]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [show emb1D i ≠ (0, 0) from fun h ↦ by
        have := congrArg (fun p : Idx2D m ↦ p.1.1) h; simp [emb1D] at this]
    · dsimp [cOf1D]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    · dsimp [cOf1D]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans β.2
      rw [Finset.sum_eq_single (emb1D i)] <;>
        [simp [emb1D, mul_comm]; (intro z _ hz; simp [hz.symm]); simp]
    · dsimp [cOf1D]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.sum_eq_single (emb1D i)] <;>
        [simp [emb1D]; (intro z _ hz; simp [hz.symm]); simp]
  have hc_to_1D : ∀ (l : Fin (m + 1)) (c : MultiIdx2D m m 0 l.1),
      (∑ i : Fin m, (i.1 + 1) * c.1 (emb1D i) = m) ∧
      (∀ z : Idx2D m, z ∉ Finset.univ.image emb1D → c.1 z = 0) := by
    intro l c
    have hout : ∀ z : Idx2D m, z ∉ Finset.univ.image emb1D → c.1 z = 0 := fun z hz ↦ by
      by_cases hz2 : z.2 = 0
      · by_cases hz1 : z.1.1 = 0
        · have hz0 : z = (0, 0) := by ext <;> [exact hz1; exact congrArg Fin.val hz2]
          subst hz0; exact c.2.1
        · exfalso; apply hz; rw [Finset.mem_image]
          refine ⟨⟨z.1.1 - 1, by omega⟩, mem_univ _, ?_⟩
          ext <;> [(simp [emb1D]; omega); exact (congrArg Fin.val hz2).symm]
      · have hz2_pos : 0 < z.2.1 := Nat.pos_of_ne_zero fun h ↦ hz2 (Fin.ext h)
        have hle := Finset.single_le_sum (f := fun y : Idx2D m ↦ c.1 y * y.2.1)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ z)
        have h0 := c.2.2.2.2
        rcases Nat.mul_eq_zero.mp (by omega : c.1 z * z.2.1 = 0) with hc0 | _ <;> [exact hc0; omega]
    refine ⟨?_, hout⟩
    calc ∑ i : Fin m, (i.1 + 1) * c.1 (emb1D i)
        = ∑ i : Fin m, c.1 (emb1D i) * (emb1D i).1.1 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [emb1D, mul_comm]
      _ = ∑ z ∈ Finset.univ.image emb1D, c.1 z * z.1.1 :=
          (Finset.sum_image (f := fun z : Idx2D m ↦ c.1 z * z.1.1)
            (fun _ _ _ _ h ↦ hemb_inj h)).symm
      _ = ∑ z : Idx2D m, c.1 z * z.1.1 :=
          Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ by simp [hout z hz]
      _ = m := c.2.2.2.1
  have hS1_ext : ∀ {p₁ p₂ : Σ l : Fin (m + 1), MultiIdx2D m m 0 l.1},
      p₁.1.1 = p₂.1.1 → p₁.2.1 = p₂.2.1 → p₁ = p₂ := by
    rintro ⟨l₁, c₁⟩ ⟨l₂, c₂⟩ hl hc; obtain rfl := Fin.ext hl; obtain rfl := Subtype.ext hc; rfl
  let ψ : (Σ l : Fin (m + 1), MultiIdx2D m m 0 l.1) ≃ FaaDiBrunoIndex1D m :=
    { toFun := fun ⟨l, c⟩ ↦ ⟨fun i ↦ c.1 (emb1D i), (hc_to_1D l c).1⟩
      invFun := fun β ↦ ⟨⟨∑ i : Fin m, β.1 i, hsum_β_le β⟩, ⟨cOf1D β, hcOf1D_valid β⟩⟩
      left_inv := fun ⟨l, c⟩ ↦ by
        have hout := (hc_to_1D l c).2
        have hc_eq : cOf1D ⟨fun i ↦ c.1 (emb1D i), (hc_to_1D l c).1⟩ = c.1 := by
          ext z; by_cases hz : z ∈ Finset.univ.image emb1D
          · rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; exact hcOf1D_apply _ i
          · dsimp [cOf1D]; rw [hout z hz]; refine Finset.sum_eq_zero fun i _ ↦ ?_
            simp [show emb1D i ≠ z from fun h ↦ hz (h ▸ Finset.mem_image_of_mem emb1D (mem_univ i))]
        have hl_eq : (∑ i : Fin m, c.1 (emb1D i)) = l.1 := by
          have := (hcOf1D_valid ⟨fun i ↦ c.1 (emb1D i), (hc_to_1D l c).1⟩).2.1
          rw [hc_eq] at this; exact this.symm.trans c.2.2.1
        exact hS1_ext hl_eq hc_eq
      right_inv := fun β ↦ by ext i; exact hcOf1D_apply β i }
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_sigma (f := fun p : Σ l : Fin (m + 1), MultiIdx2D m m 0 l.1 ↦
      iteratedDeriv p.1.1 f₁ (g₁ x) * ((m.factorial : ℝ) * multiIdxWeight p.2.1 g x 0)),
    ← Equiv.sum_comp ψ.symm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  change iteratedDeriv (∑ i : Fin m, β.1 i) f₁ (g₁ x) *
    ((m.factorial : ℝ) * multiIdxWeight (cOf1D β) g x 0) = _
  have hout : ∀ z : Idx2D m, z ∉ Finset.univ.image emb1D → cOf1D β z = 0 := fun z hz ↦ by
    dsimp [cOf1D]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [show emb1D i ≠ z from fun h ↦ hz (h ▸ Finset.mem_image_of_mem emb1D (mem_univ i))]
  have hW : multiIdxWeight (cOf1D β) g x 0 =
      (1 / ∏ j : Fin m, ((β.1 j).factorial : ℝ)) * ∏ j : Fin m,
        ((1 / (((j.1 + 1).factorial : ℝ))) * iteratedDeriv (j.1 + 1) g₁ x) ^ (β.1 j) := by
    unfold multiIdxWeight
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image emb1D))
      (fun z _ hz ↦ by simp [hout z hz]), Finset.prod_image (fun _ _ _ _ h ↦ hemb_inj h)]
    have h1 : (∏ j : Fin m, (1 / ((cOf1D β (emb1D j)).factorial : ℝ)) *
        ((1 / ((((emb1D j).1.1).factorial : ℝ) * (((emb1D j).2.1).factorial : ℝ))) *
          mixedPartialAB (emb1D j).1.1 (emb1D j).2.1 g x 0) ^ (cOf1D β (emb1D j))) =
        ∏ j : Fin m, (1 / ((β.1 j).factorial : ℝ)) *
          ((1 / (((j.1 + 1).factorial : ℝ))) * iteratedDeriv (j.1 + 1) g₁ x) ^ (β.1 j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [hcOf1D_apply]; simp [emb1D, g]
    rw [h1, Finset.prod_mul_distrib]; congr 1; simp [Finset.prod_inv_distrib]
  rw [hW]; ring

/-- One-dimensional Faà di Bruno formula for all $m \in \mathbb{N}$:
$$\frac{d^m}{dx^m} f_1(g_1(x)) = \sum_{\sum_{j=1}^m j \beta_j = m}
  \frac{m!}{\beta_1! \cdots \beta_m!} f_1^{(\sum_j \beta_j)}(g_1(x))
  \prod_{j=1}^m \left(\frac{1}{j!} g_1^{(j)}(x)\right)^{\beta_j}.$$ -/
theorem faaDiBruno_1d (m : ℕ) {f₁ g₁ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (x : ℝ) :
    iteratedDeriv m (fun y ↦ f₁ (g₁ y)) x =
      ∑ β : FaaDiBrunoIndex1D m,
        ((m.factorial : ℝ) / (∏ j : Fin m, ((β.1 j).factorial : ℝ))) *
          iteratedDeriv (∑ j : Fin m, β.1 j) f₁ (g₁ x) *
          ∏ j : Fin m,
            ((1 / (((j.1 + 1).factorial : ℝ))) * iteratedDeriv (j.1 + 1) g₁ x) ^ (β.1 j) :=
  faaDiBruno_1d_cN m (hf₁.of_le (by simp)) (hg₁.of_le (by simp)) x

/-- Pointwise local one-dimensional Faà di Bruno formula when $g_1$ is smooth at $x$ and $f_1$ is
smooth at $g_1(x)$. -/
theorem faaDiBruno_1d_at (m : ℕ) {f₁ g₁ : ℝ → ℝ} {x : ℝ}
    (hf₁ : ContDiffAt ℝ (⊤ : ℕ∞) f₁ (g₁ x)) (hg₁ : ContDiffAt ℝ (⊤ : ℕ∞) g₁ x) :
    iteratedDeriv m (fun y ↦ f₁ (g₁ y)) x =
      ∑ β : FaaDiBrunoIndex1D m,
        ((m.factorial : ℝ) / (∏ j : Fin m, ((β.1 j).factorial : ℝ))) *
          iteratedDeriv (∑ j : Fin m, β.1 j) f₁ (g₁ x) *
          ∏ j : Fin m,
            ((1 / (((j.1 + 1).factorial : ℝ))) * iteratedDeriv (j.1 + 1) g₁ x) ^ (β.1 j) := by
  obtain ⟨F₁, hF₁, hF₁_eq⟩ := exists_contDiff_nat_eq_nhds (m + 1) hf₁
  obtain ⟨G₁, hG₁, hG₁_eq⟩ := exists_contDiff_nat_eq_nhds (m + 1) hg₁
  have hcomp_eq : (fun y ↦ f₁ (g₁ y)) =ᶠ[nhds x] (fun y ↦ F₁ (G₁ y)) := by
    filter_upwards [hG₁_eq, hg₁.continuousAt.eventually hF₁_eq] with y hyG hyF
    rw [hyG, hyF]
  rw [hcomp_eq.iteratedDeriv_eq m, faaDiBruno_1d_cN m hF₁ hG₁ x, hG₁_eq.eq_of_nhds]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [hF₁_eq.symm.iteratedDeriv_eq (∑ j : Fin m, β.1 j)]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hG₁_eq.symm.iteratedDeriv_eq (j.1 + 1)]

/-! ### Two-Dimensional Faà di Bruno Formula -/

private lemma faaDiBruno_2d_multiIdx_cN {N j m : ℕ} (hjm : j + m ≤ N)
    {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ((N + 1 : ℕ)) f) (hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g))
    (a₀ b₀ : ℝ) :
    mixedPartialAB j m (fun a b ↦ f (g a b)) a₀ b₀ =
      ∑ l ∈ Finset.range (j + m + 1),
        iteratedDeriv l f (g a₀ b₀) *
          ∑ c : MultiIdx2D N j m l,
            (j.factorial : ℝ) * (m.factorial : ℝ) * multiIdxWeight c.1 g a₀ b₀ := by
  classical
  have hleft_only : ∀ k ≤ N, ∀ {h : ℝ → ℝ → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry h) → ∀ a' b',
      mixedPartialAB k 0 (fun a b ↦ f (h a b)) a' b' =
        ∑ l ∈ Finset.range (k + 0 + 1), iteratedDeriv l f (h a' b') *
          ∑ c : MultiIdx2D N k 0 l,
            (k.factorial : ℝ) * ((0 : ℕ).factorial : ℝ) * multiIdxWeight c.1 h a' b' := by
    intro k hk; induction k with
    | zero => intro h _ a' b'; exact multiIdx_base_zero_zero N f h a' b'
    | succ k ih =>
      intro h hh a' b'
      exact multiIdx_step_left (by omega) b' hf
        (fun x ↦ (contDiff_mixedPartialAB_left x.1.1 x.2.1 hh b').differentiable (by simp))
        (fun u ↦ ih (by omega) hh u b') a'
  have hzero_m : ∀ a' b', mixedPartialAB 0 m (fun a b ↦ f (g a b)) a' b' =
      ∑ l ∈ Finset.range (0 + m + 1), iteratedDeriv l f (g a' b') *
        ∑ c : MultiIdx2D N 0 m l,
          ((0 : ℕ).factorial : ℝ) * (m.factorial : ℝ) * multiIdxWeight c.1 g a' b' := by
    intro a' b'
    let g_swap : ℝ → ℝ → ℝ := fun b a ↦ g a b
    have hg_swap : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g_swap) :=
      hg.comp (contDiff_snd.prodMk contDiff_fst)
    have hlhs : mixedPartialAB 0 m (fun a b ↦ f (g a b)) a' b' =
        mixedPartialAB m 0 (fun b a ↦ f (g_swap b a)) b' a' := by simp [g_swap]
    rw [hlhs, hleft_only m (by omega) hg_swap b' a', Nat.zero_add, Nat.add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [g_swap]; congr 1
    let eSwap : Idx2D N ≃ Idx2D N := Equiv.prodComm (Fin (N + 1)) (Fin (N + 1))
    let swapC : ∀ {p q : ℕ}, MultiIdx2D N p q l → MultiIdx2D N q p l := fun c ↦
      ⟨fun x ↦ c.1 (eSwap x), by
        rcases c.2 with ⟨hc0, hsum, hx1, hx2⟩
        exact ⟨by simpa [eSwap] using hc0, (Equiv.sum_comp eSwap c.1).trans hsum,
          (Equiv.sum_comp eSwap (fun z : Idx2D N ↦ c.1 z * z.2.1)).trans hx2,
          (Equiv.sum_comp eSwap (fun z : Idx2D N ↦ c.1 z * z.1.1)).trans hx1⟩⟩
    let sw : MultiIdx2D N 0 m l ≃ MultiIdx2D N m 0 l :=
      { toFun := swapC, invFun := swapC
        left_inv := fun c ↦ by ext x; simp [swapC, eSwap]
        right_inv := fun c ↦ by ext x; simp [swapC, eSwap] }
    refine (Fintype.sum_equiv sw _ _ fun c ↦ ?_).symm
    have hW : multiIdxWeight (fun x ↦ c.1 (eSwap x)) (fun b a ↦ g a b) b' a' =
        multiIdxWeight c.1 g a' b' := by
      unfold multiIdxWeight; rw [← Equiv.prod_comp eSwap]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      simp only [eSwap, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap]
      rw [← mixedPartialAB_comm x.1.1 x.2.1 hg a' b', mul_comm ((x.2.1).factorial : ℝ)]
    change ((0 : ℕ).factorial : ℝ) * (m.factorial : ℝ) * multiIdxWeight c.1 g a' b' =
      (m.factorial : ℝ) * ((0 : ℕ).factorial : ℝ) *
        multiIdxWeight (fun x ↦ c.1 (eSwap x)) (fun b a ↦ g a b) b' a'
    rw [hW]; ring
  have hall : ∀ j', j' + m ≤ N → ∀ a' b', mixedPartialAB j' m (fun a b ↦ f (g a b)) a' b' =
      ∑ l ∈ Finset.range (j' + m + 1), iteratedDeriv l f (g a' b') *
        ∑ c : MultiIdx2D N j' m l,
          (j'.factorial : ℝ) * (m.factorial : ℝ) * multiIdxWeight c.1 g a' b' := by
    intro j' hj'; induction j' with
    | zero => exact hzero_m
    | succ j' ih =>
      intro a' b'
      exact multiIdx_step_left (by omega) b' hf
        (fun x ↦ (contDiff_mixedPartialAB_left x.1.1 x.2.1 hg b').differentiable (by simp))
        (fun u ↦ ih (by omega) u b') a'
  exact hall j hjm a₀ b₀

private lemma faaDiBruno_2d_cN {j m : ℕ} (hjm : 1 ≤ j + m) {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ((j + m + 1 : ℕ)) f) (hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g))
    (x₁ x₂ : ℝ) :
    mixedPartialAB j m (fun a b ↦ f (g a b)) x₁ x₂ =
      ∑ l ∈ Finset.Icc 1 (j + m),
        iteratedDeriv l f (g x₁ x₂) *
          ∑ h ∈ Finset.Icc 1 (j + m),
            ∑ idx : FaaDiBrunoIndex2D j m l h,
              (j.factorial : ℝ) * (m.factorial : ℝ) *
                ∏ ρ : Fin h,
                  (1 / ((idx.a ρ).factorial : ℝ)) *
                    ((1 / (((idx.b₁ ρ).factorial : ℝ) * ((idx.b₂ ρ).factorial : ℝ))) *
                      mixedPartialAB (idx.b₁ ρ) (idx.b₂ ρ) g x₁ x₂) ^ (idx.a ρ) := by
  classical
  set N := j + m
  rw [faaDiBruno_2d_multiIdx_cN (N := N) le_rfl hf hg x₁ x₂]
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext l; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 N)]
  have hl0 : iteratedDeriv 0 f (g x₁ x₂) *
      ∑ c : MultiIdx2D N j m 0,
        (j.factorial : ℝ) * (m.factorial : ℝ) * multiIdxWeight c.1 g x₁ x₂ = 0 := by
    have : IsEmpty (MultiIdx2D N j m 0) := ⟨fun c ↦ by
      have hc0_all : ∀ x : Idx2D N, c.1 x = 0 := fun x ↦ by
        have := Finset.single_le_sum (f := c.1) (fun _ _ ↦ Nat.zero_le _) (mem_univ x)
        have := c.2.2.1; omega
      have hj0 := c.2.2.2.1; have hm0 := c.2.2.2.2; simp [hc0_all] at hj0 hm0; omega⟩
    simp
  rw [hl0, zero_add]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl; congr 1
  let toLexPair : Idx2D N → ℕ ×ₗ ℕ := fun x ↦ toLex (x.1.1, x.2.1)
  have hlex_inj : Function.Injective toLexPair := fun x y h ↦ by
    rcases Prod.mk.inj (congrArg ofLex h) with ⟨h1, h2⟩; ext <;> assumption
  let SrawOf (c : Idx2D N → ℕ) := Finset.univ.filter (fun x : Idx2D N ↦ 0 < c x)
  let SOf (c : Idx2D N → ℕ) := (SrawOf c).image toLexPair
  have h_supp_bounds : ∀ c : MultiIdx2D N j m l, (SOf c.1).card ∈ Finset.Icc 1 N := by
    intro c; rw [Finset.mem_Icc, Finset.card_image_of_injective _ hlex_inj]
    constructor
    · by_contra h0
      simp only [SrawOf, not_le, Nat.lt_one_iff, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, mem_univ, forall_true_left, not_lt, Nat.le_zero] at h0
      have hsum := c.2.2.1; simp [h0] at hsum; omega
    · calc (SrawOf c.1).card = ∑ _x ∈ SrawOf c.1, 1 := by simp
        _ ≤ ∑ x ∈ SrawOf c.1, c.1 x := Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x : Idx2D N, c.1 x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = l := c.2.2.1
        _ ≤ N := hl.2
  have hc_to_idx : ∀ (c : MultiIdx2D N j m l) (ρ : Fin (SOf c.1).card),
      ∃ (h1 : (ofLex ((SOf c.1).orderEmbOfFin rfl ρ)).1 < N + 1)
        (h2 : (ofLex ((SOf c.1).orderEmbOfFin rfl ρ)).2 < N + 1),
        0 < c.1 (⟨(ofLex ((SOf c.1).orderEmbOfFin rfl ρ)).1, h1⟩,
          ⟨(ofLex ((SOf c.1).orderEmbOfFin rfl ρ)).2, h2⟩) := by
    intro c ρ
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem (SOf c.1) rfl ρ) with ⟨x, hx_mem, hx_eq⟩
    rcases Prod.mk.inj (congrArg ofLex hx_eq) with ⟨h1, h2⟩
    refine ⟨h1 ▸ x.1.2, h2 ▸ x.2.2, ?_⟩
    convert (Finset.mem_filter.mp hx_mem).2 using 2
    ext <;> [exact h1.symm; exact h2.symm]
  let xAt (c : MultiIdx2D N j m l) (ρ : Fin (SOf c.1).card) : Idx2D N :=
    (⟨(ofLex ((SOf c.1).orderEmbOfFin rfl ρ)).1, (hc_to_idx c ρ).1⟩,
     ⟨(ofLex ((SOf c.1).orderEmbOfFin rfl ρ)).2, (hc_to_idx c ρ).2.1⟩)
  have hxAt_emb : ∀ c ρ, toLexPair (xAt c ρ) = (SOf c.1).orderEmbOfFin rfl ρ := fun _ _ ↦ rfl
  have hxAt_inj : ∀ c, Function.Injective (xAt c) := fun c _ _ h ↦
    ((SOf c.1).orderEmbOfFin rfl).injective (by rw [← hxAt_emb, ← hxAt_emb, h])
  let toIdx : MultiIdx2D N j m l →
      Σ (h : {h : ℕ // h ∈ Finset.Icc 1 N}), FaaDiBrunoIndex2D j m l h.1 :=
    fun c ↦
      have hxAt_img : Finset.univ.image (xAt c) = SrawOf c.1 := by
        apply Finset.image_injective hlex_inj
        rw [Finset.image_image]; exact Finset.image_orderEmbOfFin_univ (SOf c.1) rfl
      have hsum_eq : ∀ F : Idx2D N → ℕ, (∀ z, c.1 z = 0 → F z = 0) →
          (∑ ρ : Fin (SOf c.1).card, F (xAt c ρ)) = ∑ z : Idx2D N, F z := fun F hF0 ↦ by
        rw [← Finset.sum_image (fun _ _ _ _ h ↦ hxAt_inj c h), hxAt_img]
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ hF0 z ?_
        simpa [SrawOf] using hz
      ⟨⟨(SOf c.1).card, h_supp_bounds c⟩,
        { a := fun ρ ↦ c.1 (xAt c ρ)
          b₁ := fun ρ ↦ (ofLex ((SOf c.1).orderEmbOfFin rfl ρ)).1
          b₂ := fun ρ ↦ (ofLex ((SOf c.1).orderEmbOfFin rfl ρ)).2
          a_pos := fun ρ ↦ (hc_to_idx c ρ).2.2
          b_pos := fun ρ ↦ by
            by_contra h0
            have hx0 : xAt c ρ = (0, 0) := by ext <;> simp [xAt] <;> omega
            have hpos : 0 < c.1 (xAt c ρ) := (hc_to_idx c ρ).2.2
            rw [hx0, c.2.1] at hpos; omega
          sum_a := (hsum_eq (fun z ↦ c.1 z) fun _ h ↦ h).trans c.2.2.1
          sum_a_mul_b₁ := (hsum_eq (fun z ↦ c.1 z * z.1.1)
            fun _ h ↦ by simp [h]).trans c.2.2.2.1
          sum_a_mul_b₂ := (hsum_eq (fun z ↦ c.1 z * z.2.1)
            fun _ h ↦ by simp [h]).trans c.2.2.2.2
          lex_strictMono := by simpa using ((SOf c.1).orderEmbOfFin rfl).strictMono }⟩
  let xOfIdx : ∀ {h : ℕ} (idx : FaaDiBrunoIndex2D j m l h), Fin h → Idx2D N := fun idx ρ ↦
    (⟨idx.b₁ ρ, Nat.lt_succ_of_le ((faaDiBrunoIndex2D_bounds idx ρ).2.1.trans (by omega))⟩,
     ⟨idx.b₂ ρ, Nat.lt_succ_of_le ((faaDiBrunoIndex2D_bounds idx ρ).2.2.1.trans (by omega))⟩)
  have hxOfIdx_inj : ∀ {h : ℕ} (idx : FaaDiBrunoIndex2D j m l h),
      Function.Injective (xOfIdx idx) := fun idx _ _ heq ↦
    idx.lex_strictMono.injective (congrArg toLex (Prod.ext
      (by simpa [xOfIdx] using congrArg (fun p : Idx2D N ↦ p.1.1) heq)
      (by simpa [xOfIdx] using congrArg (fun p : Idx2D N ↦ p.2.1) heq)))
  let cOfIdx : ∀ {h : ℕ}, FaaDiBrunoIndex2D j m l h → Idx2D N → ℕ :=
    fun idx z ↦ ∑ ρ : Fin _, if xOfIdx idx ρ = z then idx.a ρ else 0
  have hcOfIdx_apply : ∀ {h : ℕ} (idx : FaaDiBrunoIndex2D j m l h) (ρ : Fin h),
      cOfIdx idx (xOfIdx idx ρ) = idx.a ρ := fun idx ρ ↦ by
    dsimp [cOfIdx]
    rw [Finset.sum_congr rfl fun σ _ ↦ show (if xOfIdx idx σ = xOfIdx idx ρ then idx.a σ else 0) =
      if σ = ρ then idx.a σ else 0 by simp [(hxOfIdx_inj idx).eq_iff],
      Finset.sum_ite_eq' Finset.univ ρ]
    simp
  have hcOfIdx_valid : ∀ {h : ℕ} (idx : FaaDiBrunoIndex2D j m l h),
      ValidMultiIdx2D j m l (cOfIdx idx) := fun idx ↦ by
    have hmul : ∀ w : Idx2D N → ℕ,
        (∑ z : Idx2D N, cOfIdx idx z * w z) = ∑ ρ, idx.a ρ * w (xOfIdx idx ρ) := fun w ↦ by
      dsimp [cOfIdx]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Finset.sum_eq_single (xOfIdx idx ρ)] <;>
        [simp; (intro z _ hz; simp [hz.symm]); simp]
    refine ⟨?_, ?_, (hmul fun z ↦ z.1.1).trans idx.sum_a_mul_b₁,
      (hmul fun z ↦ z.2.1).trans idx.sum_a_mul_b₂⟩
    · dsimp [cOfIdx]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
      simp [show xOfIdx idx ρ ≠ (0, 0) from fun h0 ↦ by
        have hb1 : idx.b₁ ρ = 0 := congrArg (fun p : Idx2D N ↦ p.1.1) h0
        have hb2 : idx.b₂ ρ = 0 := congrArg (fun p : Idx2D N ↦ p.2.1) h0
        have := idx.b_pos ρ; omega]
    · simpa using (hmul fun _ ↦ 1).trans (by simpa using idx.sum_a)
  have hΞ_ext : ∀ {q₁ q₂ : Σ (k : {k : ℕ // k ∈ Finset.Icc 1 N}), FaaDiBrunoIndex2D j m l k.1}
      (hk : q₁.1.1 = q₂.1.1),
      (∀ ρ : Fin q₂.1.1, q₁.2.a (Fin.cast hk.symm ρ) = q₂.2.a ρ ∧
        q₁.2.b₁ (Fin.cast hk.symm ρ) = q₂.2.b₁ ρ ∧
        q₁.2.b₂ (Fin.cast hk.symm ρ) = q₂.2.b₂ ρ) → q₁ = q₂ := by
    rintro ⟨⟨k₁, hk₁⟩, idx₁⟩ ⟨⟨k₂, hk₂⟩, idx₂⟩ hk hfields
    dsimp only at hk hfields; subst hk; congr 1; ext ρ
    exacts [(hfields ρ).1, (hfields ρ).2.1, (hfields ρ).2.2]
  let Ξ : MultiIdx2D N j m l ≃
      Σ (h : {h : ℕ // h ∈ Finset.Icc 1 N}), FaaDiBrunoIndex2D j m l h.1 :=
    { toFun := toIdx
      invFun := fun ⟨_, idx⟩ ↦ ⟨cOfIdx idx, hcOfIdx_valid idx⟩
      left_inv := fun c ↦ by
        ext z
        change (∑ ρ : Fin (SOf c.1).card, if xAt c ρ = z then c.1 (xAt c ρ) else 0) = c.1 z
        by_cases hz : 0 < c.1 z
        · have hz_mem : toLexPair z ∈ SOf c.1 :=
            Finset.mem_image_of_mem toLexPair (Finset.mem_filter.mpr ⟨mem_univ z, hz⟩)
          rw [← Finset.image_orderEmbOfFin_univ (SOf c.1) rfl, Finset.mem_image] at hz_mem
          rcases hz_mem with ⟨ρ₀, _, hρ₀⟩
          have hxρ₀ : xAt c ρ₀ = z := hlex_inj ((hxAt_emb c ρ₀).trans hρ₀)
          rw [Finset.sum_eq_single ρ₀]
          · simp [hxρ₀]
          · intro ρ _ hne; simp [show xAt c ρ ≠ z from fun h ↦ hne (hxAt_inj c (h.trans hxρ₀.symm))]
          · simp
        · simp only [not_lt, Nat.le_zero] at hz; rw [hz]
          refine Finset.sum_eq_zero fun ρ _ ↦ ?_
          simp [show xAt c ρ ≠ z from fun h ↦ by
            have hpos : 0 < c.1 (xAt c ρ) := (hc_to_idx c ρ).2.2; rw [h, hz] at hpos; omega]
      right_inv := fun ⟨⟨h, hh⟩, idx⟩ ↦ by
        let c := cOfIdx idx
        have hSraw_eq : SrawOf c = Finset.univ.image (xOfIdx idx) := by
          ext z; simp only [SrawOf, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro hz; by_contra hnot; push Not at hnot
            have h0 : c z = 0 := Finset.sum_eq_zero fun ρ _ ↦ by simp [hnot ρ]
            omega
          · rintro ⟨ρ, -, rfl⟩; change 0 < cOfIdx idx (xOfIdx idx ρ)
            rw [hcOfIdx_apply]; exact idx.a_pos ρ
        have hS_eq : SOf c = Finset.univ.image (fun ρ : Fin h ↦ toLex (idx.b₁ ρ, idx.b₂ ρ)) := by
          rw [show SOf c = (SrawOf c).image toLexPair from rfl, hSraw_eq, Finset.image_image]; rfl
        have hcard : (SOf c).card = h := by
          rw [hS_eq, Finset.card_image_of_injective _ idx.lex_strictMono.injective,
            Finset.card_univ, Fintype.card_fin]
        have he_eq : (SOf c).orderEmbOfFin hcard =
            fun ρ : Fin h ↦ toLex (idx.b₁ ρ, idx.b₂ ρ) := by
          symm; refine Finset.orderEmbOfFin_unique hcard (fun ρ ↦ ?_) idx.lex_strictMono
          rw [hS_eq]; exact Finset.mem_image_of_mem _ (mem_univ ρ)
        refine hΞ_ext hcard fun ρ ↦ ?_
        have hcast_gen : ∀ (k : ℕ) (hk : (SOf c).card = k) (σ : Fin k),
            (SOf c).orderEmbOfFin rfl (Fin.cast hk.symm σ) = (SOf c).orderEmbOfFin hk σ := by
          rintro _ rfl σ; rfl
        have he_cast : (SOf c).orderEmbOfFin rfl (Fin.cast hcard.symm ρ) =
            toLex (idx.b₁ ρ, idx.b₂ ρ) := by rw [hcast_gen h hcard ρ, he_eq]
        have hp : ofLex ((SOf c).orderEmbOfFin rfl (Fin.cast hcard.symm ρ)) =
            (idx.b₁ ρ, idx.b₂ ρ) := congrArg ofLex he_cast
        refine ⟨?_, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
        dsimp only [toIdx]
        refine (congrArg (cOfIdx idx) ?_).trans (hcOfIdx_apply idx ρ)
        ext <;> [exact congrArg Prod.fst hp; exact congrArg Prod.snd hp] }
  rw [← Equiv.sum_comp Ξ.symm, Fintype.sum_sigma]
  let G : ℕ → ℝ := fun k ↦ ∑ idx : FaaDiBrunoIndex2D j m l k,
    (j.factorial : ℝ) * (m.factorial : ℝ) *
      ∏ ρ : Fin k, (1 / ((idx.a ρ).factorial : ℝ)) *
        ((1 / (((idx.b₁ ρ).factorial : ℝ) * ((idx.b₂ ρ).factorial : ℝ))) *
          mixedPartialAB (idx.b₁ ρ) (idx.b₂ ρ) g x₁ x₂) ^ (idx.a ρ)
  rw [← show (∑ k : {k : ℕ // k ∈ Finset.Icc 1 N}, G k.1) = ∑ k ∈ Finset.Icc 1 N, G k from
    (Finset.sum_subtype (Finset.Icc 1 N) (fun _ ↦ by simp) G).symm]
  refine Finset.sum_congr rfl fun ⟨h, hh⟩ _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
  have hΞ_symm : (Ξ.symm ⟨⟨h, hh⟩, idx⟩).1 = cOfIdx idx := rfl
  rw [hΞ_symm]; dsimp only [G]; congr 1; unfold multiIdxWeight
  have hout : ∀ z : Idx2D N, z ∉ Finset.univ.image (xOfIdx idx) → cOfIdx idx z = 0 := by
    intro z hz; dsimp [cOfIdx]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    simp [show xOfIdx idx ρ ≠ z from fun h0 ↦ hz (h0 ▸ Finset.mem_image_of_mem _ (mem_univ ρ))]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (xOfIdx idx)))
    (fun z _ hz ↦ by simp [hout z hz]), Finset.prod_image (fun _ _ _ _ h0 ↦ hxOfIdx_inj idx h0)]
  refine Finset.prod_congr rfl fun ρ _ ↦ ?_
  rw [hcOfIdx_apply]

/-- Two-dimensional Faà di Bruno formula for $j + m \ge 1$:
$$\frac{\partial^{j+m}}{\partial x_1^j \partial x_2^m} f(g(x_1, x_2))
  = \sum_{\ell=1}^{j+m} f^{(\ell)}(g(x_1, x_2))
    \sum_{h=1}^{j+m} \sum_{\mathcal{S}_{\ell, h}^{j, m}} j! m!
    \prod_{\rho=1}^h \frac{1}{a_\rho!}
      \left(\frac{1}{b_{1,\rho}! b_{2,\rho}!}
        \partial_1^{b_{1,\rho}} \partial_2^{b_{2,\rho}} g(x_1, x_2)\right)^{a_\rho}.$$ -/
theorem faaDiBruno_2d {j m : ℕ} (hjm : 1 ≤ j + m) {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g))
    (x₁ x₂ : ℝ) :
    mixedPartialAB j m (fun a b ↦ f (g a b)) x₁ x₂ =
      ∑ l ∈ Finset.Icc 1 (j + m),
        iteratedDeriv l f (g x₁ x₂) *
          ∑ h ∈ Finset.Icc 1 (j + m),
            ∑ idx : FaaDiBrunoIndex2D j m l h,
              (j.factorial : ℝ) * (m.factorial : ℝ) *
                ∏ ρ : Fin h,
                  (1 / ((idx.a ρ).factorial : ℝ)) *
                    ((1 / (((idx.b₁ ρ).factorial : ℝ) * ((idx.b₂ ρ).factorial : ℝ))) *
                      mixedPartialAB (idx.b₁ ρ) (idx.b₂ ρ) g x₁ x₂) ^ (idx.a ρ) :=
  faaDiBruno_2d_cN hjm (hf.of_le (by simp)) hg x₁ x₂

/-- Local two-dimensional Faà di Bruno formula at $(x_1, x_2) \in [0, 1]^2$ when $g$ is smooth on
$(-\varepsilon, 1 + \varepsilon)^2$ ($\varepsilon > 0$) and $f$ is smooth at $g(x_1, x_2)$. -/
theorem faaDiBruno_2d_on {j m : ℕ} (hjm : 1 ≤ j + m) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g)
      (Set.Ioo (-ε) (1 + ε) ×ˢ Set.Ioo (-ε) (1 + ε)))
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f (g x₁ x₂)) :
    mixedPartialAB j m (fun a b ↦ f (g a b)) x₁ x₂ =
      ∑ l ∈ Finset.Icc 1 (j + m),
        iteratedDeriv l f (g x₁ x₂) *
          ∑ h ∈ Finset.Icc 1 (j + m),
            ∑ idx : FaaDiBrunoIndex2D j m l h,
              (j.factorial : ℝ) * (m.factorial : ℝ) *
                ∏ ρ : Fin h,
                  (1 / ((idx.a ρ).factorial : ℝ)) *
                    ((1 / (((idx.b₁ ρ).factorial : ℝ) * ((idx.b₂ ρ).factorial : ℝ))) *
                      mixedPartialAB (idx.b₁ ρ) (idx.b₂ ρ) g x₁ x₂) ^ (idx.a ρ) := by
  obtain ⟨G, hG, hG_eq, hG_part⟩ := exists_contDiff_eq_on_box hε hg
  obtain ⟨F, hF, hF_eq⟩ := exists_contDiff_nat_eq_nhds (j + m + 1) hf
  have hGx : G x₁ x₂ = g x₁ x₂ :=
    hG_eq x₁ ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
      x₂ ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
  have hcomp_congr : mixedPartialAB j m (fun a b ↦ f (g a b)) x₁ x₂ =
      mixedPartialAB j m (fun a b ↦ F (G a b)) x₁ x₂ := by
    refine mixedPartialAB_congr_nhds j m ?_
    let V : Set (ℝ × ℝ) := Set.Ioo (-ε / 2) (1 + ε / 2) ×ˢ Set.Ioo (-ε / 2) (1 + ε / 2)
    have hV : V ∈ nhds (x₁, x₂) := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩, ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩⟩
    have hF_eq' : ∀ᶠ y in nhds (Function.uncurry G (x₁, x₂)), F y = f y := by
      change ∀ᶠ y in nhds (G x₁ x₂), F y = f y; rw [hGx]; exact hF_eq
    filter_upwards [hV, (hG.continuous.continuousAt (x := (x₁, x₂))).eventually hF_eq']
      with p hpV hpF
    dsimp only [Function.uncurry] at hpF; rw [hpF, hG_eq p.1 hpV.1 p.2 hpV.2]
  rw [hcomp_congr, faaDiBruno_2d_cN hjm hF hG x₁ x₂, hGx]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hF_eq.symm.iteratedDeriv_eq l]; congr 1
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun ρ _ ↦ ?_
  rw [hG_part x₁ hx₁ x₂ hx₂ (idx.b₁ ρ) (idx.b₂ ρ)]

/-! ### Reusable Homogeneous Scaling Corollaries for Compositions and Exponentials -/

private lemma exists_iteratedDeriv_bound_on_Icc {lo hi : ℝ} {f : ℝ → ℝ}
    (hf : ∀ y ∈ Set.Icc lo hi, ContDiffAt ℝ (⊤ : ℕ∞) f y) (l : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ y ∈ Set.Icc lo hi, |iteratedDeriv l f y| ≤ M := by
  have hcont : ContinuousOn (iteratedDeriv l f) (Set.Icc lo hi) := fun y₀ hy₀ ↦ by
    obtain ⟨F, hF, hF_eq⟩ := exists_contDiff_nat_eq_nhds l (hf y₀ hy₀)
    obtain ⟨U, hU_sub, hU_open, hy₀U⟩ := mem_nhds_iff.mp hF_eq
    have hiter_eq : iteratedDeriv l F =ᶠ[nhds y₀] iteratedDeriv l f :=
      Filter.eventually_of_mem (hU_open.mem_nhds hy₀U) fun z hz ↦
        (show F =ᶠ[nhds z] f from Filter.eventually_of_mem (hU_open.mem_nhds hz)
          fun w hw ↦ hU_sub hw).iteratedDeriv_eq l
    exact ((hF.continuous_iteratedDeriv l le_rfl).continuousAt.congr hiter_eq).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact ⟨max C 0, le_max_right C 0, fun y hy ↦
    (Real.norm_eq_abs _ ▸ hC y hy).trans (le_max_left _ _)⟩

private lemma finset_prod_le_prod_real {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) : (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun x hx ↦ hf x (mem_insert_of_mem hx)) (fun x hx ↦ hfg x (mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx ↦ hf x (mem_insert_of_mem hx))
      ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

private def faaInner2D (j m l : ℕ) (κ : ℕ → ℕ → ℝ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 (j + m), ∑ idx : FaaDiBrunoIndex2D j m l h,
    (j.factorial : ℝ) * (m.factorial : ℝ) * ∏ ρ : Fin h, (1 / ((idx.a ρ).factorial : ℝ)) *
      ((1 / (((idx.b₁ ρ).factorial : ℝ) * ((idx.b₂ ρ).factorial : ℝ))) *
        κ (idx.b₁ ρ) (idx.b₂ ρ)) ^ (idx.a ρ)

private lemma faaInner2D_nonneg {j m l : ℕ} {κ : ℕ → ℕ → ℝ} (hκ : ∀ p q, 0 ≤ κ p q) :
    0 ≤ faaInner2D j m l κ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun idx _ ↦ mul_nonneg (by positivity)
    (Finset.prod_nonneg fun ρ _ ↦ by have := hκ (idx.b₁ ρ) (idx.b₂ ρ); positivity)

private lemma prod_faaDiBrunoIndex2D_scale {j m l h : ℕ}
    (idx : FaaDiBrunoIndex2D j m l h) (κ : ℕ → ℕ → ℝ) (w u v : ℝ) :
    (∏ ρ : Fin h, (1 / ((idx.a ρ).factorial : ℝ)) *
      ((1 / (((idx.b₁ ρ).factorial : ℝ) * ((idx.b₂ ρ).factorial : ℝ))) *
        (κ (idx.b₁ ρ) (idx.b₂ ρ) * w * u ^ (idx.b₁ ρ) * v ^ (idx.b₂ ρ))) ^ (idx.a ρ)) =
    (∏ ρ : Fin h, (1 / ((idx.a ρ).factorial : ℝ)) *
      ((1 / (((idx.b₁ ρ).factorial : ℝ) * ((idx.b₂ ρ).factorial : ℝ))) *
        κ (idx.b₁ ρ) (idx.b₂ ρ)) ^ (idx.a ρ)) * w ^ l * u ^ j * v ^ m := by
  have hterm : ∀ ρ : Fin h, (1 / ((idx.a ρ).factorial : ℝ)) *
      ((1 / (((idx.b₁ ρ).factorial : ℝ) * ((idx.b₂ ρ).factorial : ℝ))) *
        (κ (idx.b₁ ρ) (idx.b₂ ρ) * w * u ^ (idx.b₁ ρ) * v ^ (idx.b₂ ρ))) ^ (idx.a ρ) =
      (((1 / ((idx.a ρ).factorial : ℝ)) *
        ((1 / (((idx.b₁ ρ).factorial : ℝ) * ((idx.b₂ ρ).factorial : ℝ))) *
          κ (idx.b₁ ρ) (idx.b₂ ρ)) ^ (idx.a ρ)) *
        w ^ (idx.a ρ)) * u ^ (idx.a ρ * idx.b₁ ρ) * v ^ (idx.a ρ * idx.b₂ ρ) := fun ρ ↦ by
    set c₀ := 1 / (((idx.b₁ ρ).factorial : ℝ) * ((idx.b₂ ρ).factorial : ℝ))
    rw [show c₀ * (κ (idx.b₁ ρ) (idx.b₂ ρ) * w * u ^ (idx.b₁ ρ) * v ^ (idx.b₂ ρ)) =
      (((c₀ * κ (idx.b₁ ρ) (idx.b₂ ρ)) * w) * u ^ (idx.b₁ ρ)) * v ^ (idx.b₂ ρ) by ring,
      mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (idx.b₁ ρ) (idx.a ρ), mul_comm (idx.b₂ ρ) (idx.a ρ)]; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    idx.sum_a, idx.sum_a_mul_b₁, idx.sum_a_mul_b₂]

private lemma faaInner2D_scale {j m l : ℕ} {G κ : ℕ → ℕ → ℝ} {w u v : ℝ}
    (hG : ∀ p q, 1 ≤ p + q → p + q ≤ j + m → G p q = κ p q * w * u ^ p * v ^ q) :
    faaInner2D j m l G = faaInner2D j m l κ * (w ^ l * u ^ j * v ^ m) := by
  unfold faaInner2D; simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
  have hp : (∏ ρ : Fin h, (1 / ((idx.a ρ).factorial : ℝ)) *
      ((1 / (((idx.b₁ ρ).factorial : ℝ) * ((idx.b₂ ρ).factorial : ℝ))) *
        G (idx.b₁ ρ) (idx.b₂ ρ)) ^ (idx.a ρ)) =
      (∏ ρ : Fin h, (1 / ((idx.a ρ).factorial : ℝ)) *
        ((1 / (((idx.b₁ ρ).factorial : ℝ) * ((idx.b₂ ρ).factorial : ℝ))) *
          κ (idx.b₁ ρ) (idx.b₂ ρ)) ^ (idx.a ρ)) * w ^ l * u ^ j * v ^ m := by
    refine (Finset.prod_congr rfl fun ρ _ ↦ ?_).trans (prod_faaDiBrunoIndex2D_scale idx κ w u v)
    have hbds := (faaDiBrunoIndex2D_bounds idx ρ).2.2.2; rw [hG _ _ hbds.1 hbds.2]
  rw [hp]; ring

private lemma faaInner2D_abs_le {j m l : ℕ} {G κ : ℕ → ℕ → ℝ} {w u v : ℝ}
    (hG : ∀ p q, 1 ≤ p + q → p + q ≤ j + m → |G p q| ≤ κ p q * w * u ^ p * v ^ q) :
    |faaInner2D j m l G| ≤ faaInner2D j m l κ * (w ^ l * u ^ j * v ^ m) := by
  unfold faaInner2D; simp_rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j.factorial : ℝ) * (m.factorial : ℝ)),
    mul_assoc ((j.factorial : ℝ) * (m.factorial : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_
    (by positivity : (0 : ℝ) ≤ (j.factorial : ℝ) * (m.factorial : ℝ))
  rw [Finset.abs_prod, ← mul_assoc, ← mul_assoc, ← prod_faaDiBrunoIndex2D_scale idx κ w u v]
  refine finset_prod_le_prod_real Finset.univ _ _ (fun _ _ ↦ abs_nonneg _) fun ρ _ ↦ ?_
  rw [abs_mul, abs_pow, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (1 / ((idx.a ρ).factorial : ℝ))),
    abs_of_nonneg (by
      positivity : 0 ≤ (1 / (((idx.b₁ ρ).factorial : ℝ) * ((idx.b₂ ρ).factorial : ℝ))))]
  have hbds := (faaDiBrunoIndex2D_bounds idx ρ).2.2.2
  have := hG (idx.b₁ ρ) (idx.b₂ ρ) hbds.1 hbds.2; gcongr

/-- Uniform homogeneous upper bound and origin scaling identity for mixed partial derivatives of a
parameter-dependent composition $f(g_r(a, b))$ on $[0, 1]^2$. -/
theorem mixedPartialAB_comp_bound_and_zero (j m : ℕ)
    {R ε lo hi g₀ : ℝ} {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {u v : ℝ → ℝ} {B d : ℕ → ℕ → ℝ}
    (hε : 0 < ε)
    (hg_smooth : ∀ r ∈ Set.Ioc 0 R, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (g r))
      (Set.Ioo (-ε) (1 + ε) ×ˢ Set.Ioo (-ε) (1 + ε)))
    (hg_range : ∀ r ∈ Set.Ioc 0 R, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      g r a b ∈ Set.Icc lo hi)
    (hf : ∀ y ∈ Set.Icc lo hi, ContDiffAt ℝ (⊤ : ℕ∞) f y)
    (hu_nonneg : ∀ r ∈ Set.Ioc 0 R, 0 ≤ u r) (hv_nonneg : ∀ r ∈ Set.Ioc 0 R, 0 ≤ v r)
    (hg_bound : ∀ p q : ℕ, 1 ≤ p + q → p + q ≤ j + m →
      ∀ r ∈ Set.Ioc 0 R, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB p q (g r) a b| ≤ B p q * u r ^ p * v r ^ q)
    (hg_zero : ∀ p q : ℕ, 1 ≤ p + q → p + q ≤ j + m →
      ∀ r ∈ Set.Ioc 0 R, mixedPartialAB p q (g r) 0 0 = d p q * u r ^ p * v r ^ q)
    (hg_val_zero : ∀ r ∈ Set.Ioc 0 R, g r 0 0 = g₀) :
    ∃ C_bound > 0, ∃ c_zero : ℝ, ∀ r ∈ Set.Ioc 0 R,
      (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB j m (fun a' b' ↦ f (g r a' b')) a b| ≤ C_bound * u r ^ j * v r ^ m) ∧
      mixedPartialAB j m (fun a' b' ↦ f (g r a' b')) 0 0 = c_zero * u r ^ j * v r ^ m := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  by_cases hjm : 1 ≤ j + m
  · choose M hM_nonneg hM_bound using exists_iteratedDeriv_bound_on_Icc hf
    let B' : ℕ → ℕ → ℝ := fun p q ↦ max (B p q) 0
    let C₀ : ℝ := ∑ l ∈ Finset.Icc 1 (j + m), M l * faaInner2D j m l B'
    have hC₀_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hM_nonneg l) (faaInner2D_nonneg fun _ _ ↦ le_max_right _ _)
    let c_zero : ℝ := ∑ l ∈ Finset.Icc 1 (j + m), iteratedDeriv l f g₀ * faaInner2D j m l d
    refine ⟨C₀ + 1, by linarith, c_zero, fun r hr ↦ ⟨fun a ha b hb ↦ ?_, ?_⟩⟩
    · have hu := hu_nonneg r hr; have hv := hv_nonneg r hr
      rw [faaDiBruno_2d_on hjm hε (hg_smooth r hr) ha hb (hf _ (hg_range r hr a ha b hb))]
      change |∑ l ∈ Finset.Icc 1 (j + m), iteratedDeriv l f (g r a b) *
        faaInner2D j m l (fun p q ↦ mixedPartialAB p q (g r) a b)| ≤ (C₀ + 1) * u r ^ j * v r ^ m
      have hterm_le : ∀ l ∈ Finset.Icc 1 (j + m),
          |iteratedDeriv l f (g r a b) *
            faaInner2D j m l (fun p q ↦ mixedPartialAB p q (g r) a b)| ≤
          (M l * faaInner2D j m l B') * (u r ^ j * v r ^ m) := fun l _ ↦ by
        rw [abs_mul, mul_assoc]
        refine mul_le_mul (hM_bound l _ (hg_range r hr a ha b hb)) ?_ (abs_nonneg _) (hM_nonneg l)
        have hp := faaInner2D_abs_le (j := j) (m := m) (l := l)
          (G := fun p q ↦ mixedPartialAB p q (g r) a b) (κ := B') (w := 1) (u := u r) (v := v r)
          fun p q hp1 hp2 ↦ (hg_bound p q hp1 hp2 r hr a ha b hb).trans (by
            rw [mul_one]; have : B p q ≤ B' p q := le_max_left _ _; gcongr)
        simpa [one_pow] using hp
      calc |∑ l ∈ Finset.Icc 1 (j + m), _|
          ≤ ∑ l ∈ Finset.Icc 1 (j + m), _ :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
        _ = C₀ * u r ^ j * v r ^ m := by rw [← Finset.sum_mul]; ring
        _ ≤ (C₀ + 1) * u r ^ j * v r ^ m := by
            have : 0 ≤ u r ^ j * v r ^ m := by positivity
            nlinarith
    · rw [faaDiBruno_2d_on hjm hε (hg_smooth r hr) h01 h01 (hf _ (hg_range r hr 0 h01 0 h01)),
        hg_val_zero r hr]
      change (∑ l ∈ Finset.Icc 1 (j + m), iteratedDeriv l f g₀ *
        faaInner2D j m l (fun p q ↦ mixedPartialAB p q (g r) 0 0)) = c_zero * u r ^ j * v r ^ m
      dsimp only [c_zero]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hs := faaInner2D_scale (j := j) (m := m) (l := l)
        (G := fun p q ↦ mixedPartialAB p q (g r) 0 0) (κ := d) (w := 1) (u := u r) (v := v r)
        fun p q hp1 hp2 ↦ by rw [hg_zero p q hp1 hp2 r hr]; ring
      rw [hs]; ring
  · obtain rfl : j = 0 := by omega
    obtain rfl : m = 0 := by omega
    obtain ⟨M₀, _, hM₀_bound⟩ := exists_iteratedDeriv_bound_on_Icc hf 0
    refine ⟨M₀ + 1, by positivity, f g₀, fun r hr ↦ ⟨fun a ha b hb ↦ ?_, ?_⟩⟩
    · simp only [mixedPartialAB_zero_zero, pow_zero, mul_one]
      have h := hM₀_bound (g r a b) (hg_range r hr a ha b hb)
      rw [iteratedDeriv_zero] at h; linarith
    · rw [mixedPartialAB_zero_zero, hg_val_zero r hr]; simp

private lemma iteratedDeriv_exp (l : ℕ) : iteratedDeriv l Real.exp = Real.exp := by
  induction l with
  | zero => simp
  | succ l ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]

private lemma pow_mul_exp_neg_le (l : ℕ) {c₁ s : ℝ} (hc₁ : 0 < c₁) (hs : 0 ≤ s) :
    s ^ l * Real.exp (-c₁ * s) ≤ ((l : ℝ) / (c₁ / 2)) ^ l * Real.exp (-(c₁ / 2) * s) := by
  cases l with
  | zero => simp only [pow_zero, one_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
  | succ k =>
    set l := k + 1; let δ := c₁ / 2; have hδ : 0 < δ := half_pos hc₁
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    let y := (δ / (l : ℝ)) * s
    have hpow : y ^ l ≤ Real.exp (δ * s) := by
      calc y ^ l ≤ (Real.exp y) ^ l :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp y]) l
        _ = Real.exp ((l : ℝ) * y) := (Real.exp_nat_mul y l).symm
        _ = Real.exp (δ * s) := by congr 1; dsimp [y]; field_simp [ne_of_gt hl_pos]
    have hs_eq : s = ((l : ℝ) / δ) * y := by dsimp [y]; field_simp [ne_of_gt hl_pos, ne_of_gt hδ]
    calc s ^ l * Real.exp (-c₁ * s)
        = ((l : ℝ) / δ) ^ l * (y ^ l * Real.exp (-c₁ * s)) := by rw [hs_eq, mul_pow, mul_assoc]
      _ ≤ ((l : ℝ) / δ) ^ l * (Real.exp (δ * s) * Real.exp (-c₁ * s)) := by gcongr
      _ = ((l : ℝ) / δ) ^ l * Real.exp (-δ * s) := by rw [← Real.exp_add]; congr 2; dsimp [δ]; ring

/-- Uniform exponential decay bound and exact polynomial-exponential evaluation at $(0, 0)$ for
mixed partial derivatives of $e^{g_r(a, b) t}$ on $[0, 1]^2$. -/
theorem mixedPartialAB_exp_mul_bound_and_zero (j m : ℕ)
    {R ε c₁ : ℝ} {g : ℝ → ℝ → ℝ → ℝ} {w u v : ℝ → ℝ} {B d : ℕ → ℕ → ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (hg_smooth : ∀ r ∈ Set.Ioc 0 R, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (g r))
      (Set.Ioo (-ε) (1 + ε) ×ˢ Set.Ioo (-ε) (1 + ε)))
    (hw_nonneg : ∀ r ∈ Set.Ioc 0 R, 0 ≤ w r) (hu_nonneg : ∀ r ∈ Set.Ioc 0 R, 0 ≤ u r)
    (hv_nonneg : ∀ r ∈ Set.Ioc 0 R, 0 ≤ v r)
    (hg_upper : ∀ r ∈ Set.Ioc 0 R, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      g r a b ≤ -c₁ * w r)
    (hg_val_zero : ∀ r ∈ Set.Ioc 0 R, g r 0 0 = -w r)
    (hg_bound : ∀ p q : ℕ, 1 ≤ p + q → p + q ≤ j + m →
      ∀ r ∈ Set.Ioc 0 R, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB p q (g r) a b| ≤ B p q * w r * u r ^ p * v r ^ q)
    (hg_zero : ∀ p q : ℕ, 1 ≤ p + q → p + q ≤ j + m →
      ∀ r ∈ Set.Ioc 0 R, mixedPartialAB p q (g r) 0 0 = d p q * w r * u r ^ p * v r ^ q) :
    (∃ C > 0, ∀ r ∈ Set.Ioc 0 R, ∀ t : ℝ, 0 ≤ t →
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB j m (fun a' b' ↦ Real.exp (g r a' b' * t)) a b| ≤
          C * Real.exp (-(c₁ / 2) * w r * t) * u r ^ j * v r ^ m) ∧
    (∃ C_star : ℕ → ℝ,
      (1 ≤ j + m → C_star 0 = 0) ∧ (j + m = 0 → C_star 0 = 1) ∧
      (∀ r ∈ Set.Ioc 0 R, ∀ t : ℝ,
        mixedPartialAB j m (fun a' b' ↦ Real.exp (g r a' b' * t)) 0 0 =
          Real.exp (-w r * t) * u r ^ j * v r ^ m *
            ∑ h ∈ Finset.range (j + m + 1), C_star h * (w r * t) ^ h) ∧
      (1 ≤ j + m → ∀ r ∈ Set.Ioc 0 R, ∀ t : ℝ,
        mixedPartialAB j m (fun a' b' ↦ Real.exp (g r a' b' * t)) 0 0 =
          Real.exp (-w r * t) * u r ^ j * v r ^ m *
            ∑ h ∈ Finset.Icc 1 (j + m), C_star h * (w r * t) ^ h)) := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  by_cases hjm : 1 ≤ j + m
  · let B' : ℕ → ℕ → ℝ := fun p q ↦ max (B p q) 0
    let C₀ : ℝ := ∑ l ∈ Finset.Icc 1 (j + m), ((l : ℝ) / (c₁ / 2)) ^ l * faaInner2D j m l B'
    have hC₀_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (by positivity) (faaInner2D_nonneg fun _ _ ↦ le_max_right _ _)
    let C_star : ℕ → ℝ := fun l ↦ if l = 0 then 0 else faaInner2D j m l d
    have hg_t_smooth : ∀ r ∈ Set.Ioc 0 R, ∀ t : ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun a' b' ↦ g r a' b' * t)
          (Set.Ioo (-ε) (1 + ε) ×ˢ Set.Ioo (-ε) (1 + ε)) :=
      fun r hr _ ↦ (hg_smooth r hr).mul contDiffOn_const
    have hzero_Icc : ∀ r ∈ Set.Ioc 0 R, ∀ t : ℝ,
        mixedPartialAB j m (fun a' b' ↦ Real.exp (g r a' b' * t)) 0 0 =
          Real.exp (-w r * t) * u r ^ j * v r ^ m *
            ∑ l ∈ Finset.Icc 1 (j + m), C_star l * (w r * t) ^ l := by
      intro r hr t
      rw [faaDiBruno_2d_on hjm hε (hg_t_smooth r hr t) h01 h01 Real.contDiff_exp.contDiffAt,
        hg_val_zero r hr, Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_ne : l ≠ 0 := by rw [Finset.mem_Icc] at hl; omega
      rw [iteratedDeriv_exp]; simp only [C_star, hl_ne, ↓reduceIte]
      change Real.exp (-w r * t) *
        faaInner2D j m l (fun p q ↦ mixedPartialAB p q (fun a' b' ↦ g r a' b' * t) 0 0) =
        Real.exp (-w r * t) * u r ^ j * v r ^ m * (faaInner2D j m l d * (w r * t) ^ l)
      have hs := faaInner2D_scale (j := j) (m := m) (l := l)
        (G := fun p q ↦ mixedPartialAB p q (fun a' b' ↦ g r a' b' * t) 0 0)
        (κ := d) (w := w r * t) (u := u r) (v := v r)
        fun p q hp1 hp2 ↦ by rw [mixedPartialAB_mul_const, hg_zero p q hp1 hp2 r hr]; ring
      rw [hs]; ring
    refine ⟨⟨C₀ + 1, by linarith, fun r hr t ht a ha b hb ↦ ?_⟩,
      ⟨C_star, fun _ ↦ by simp [C_star], fun h0 ↦ by omega, fun r hr t ↦ ?_, fun _ ↦ hzero_Icc⟩⟩
    · have hw := hw_nonneg r hr; have hu := hu_nonneg r hr; have hv := hv_nonneg r hr
      rw [faaDiBruno_2d_on hjm hε (hg_t_smooth r hr t) ha hb Real.contDiff_exp.contDiffAt]
      change |∑ l ∈ Finset.Icc 1 (j + m), iteratedDeriv l Real.exp (g r a b * t) *
        faaInner2D j m l (fun p q ↦ mixedPartialAB p q (fun a' b' ↦ g r a' b' * t) a b)| ≤
        (C₀ + 1) * Real.exp (-(c₁ / 2) * w r * t) * u r ^ j * v r ^ m
      have hterm_le : ∀ l ∈ Finset.Icc 1 (j + m),
          |iteratedDeriv l Real.exp (g r a b * t) *
            faaInner2D j m l (fun p q ↦ mixedPartialAB p q (fun a' b' ↦ g r a' b' * t) a b)| ≤
          (((l : ℝ) / (c₁ / 2)) ^ l * faaInner2D j m l B') *
            (Real.exp (-(c₁ / 2) * w r * t) * u r ^ j * v r ^ m) := fun l _ ↦ by
        rw [iteratedDeriv_exp, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (g r a b * t) ≤ Real.exp (-c₁ * (w r * t)) :=
          Real.exp_le_exp.mpr (by nlinarith [hg_upper r hr a ha b hb])
        have hsum_le := faaInner2D_abs_le (j := j) (m := m) (l := l)
          (G := fun p q ↦ mixedPartialAB p q (fun a' b' ↦ g r a' b' * t) a b)
          (κ := B') (w := w r * t) (u := u r) (v := v r) fun p q hp1 hp2 ↦ by
            rw [mixedPartialAB_mul_const, abs_mul, abs_of_nonneg ht]
            have hgb := mul_le_mul_of_nonneg_right (hg_bound p q hp1 hp2 r hr a ha b hb) ht
            have hB : B p q ≤ B' p q := le_max_left _ _
            calc |mixedPartialAB p q (g r) a b| * t
                ≤ B p q * w r * u r ^ p * v r ^ q * t := hgb
              _ ≤ B' p q * w r * u r ^ p * v r ^ q * t := by gcongr
              _ = B' p q * (w r * t) * u r ^ p * v r ^ q := by ring
        have hS_nonneg : 0 ≤ faaInner2D j m l B' := faaInner2D_nonneg fun _ _ ↦ le_max_right _ _
        calc Real.exp (g r a b * t) *
              |faaInner2D j m l (fun p q ↦ mixedPartialAB p q (fun a' b' ↦ g r a' b' * t) a b)|
            ≤ Real.exp (-c₁ * (w r * t)) *
                (faaInner2D j m l B' * ((w r * t) ^ l * u r ^ j * v r ^ m)) :=
              mul_le_mul hexp_le hsum_le (abs_nonneg _) (le_of_lt (Real.exp_pos _))
          _ = ((w r * t) ^ l * Real.exp (-c₁ * (w r * t))) *
                (faaInner2D j m l B' * (u r ^ j * v r ^ m)) := by ring
          _ ≤ (((l : ℝ) / (c₁ / 2)) ^ l * Real.exp (-(c₁ / 2) * (w r * t))) *
                (faaInner2D j m l B' * (u r ^ j * v r ^ m)) :=
              mul_le_mul_of_nonneg_right (pow_mul_exp_neg_le l hc₁ (by positivity))
                (mul_nonneg hS_nonneg (by positivity))
          _ = (((l : ℝ) / (c₁ / 2)) ^ l * faaInner2D j m l B') *
                (Real.exp (-(c₁ / 2) * w r * t) * u r ^ j * v r ^ m) := by
              rw [show -(c₁ / 2) * (w r * t) = -(c₁ / 2) * w r * t by ring]; ring
      calc |∑ l ∈ Finset.Icc 1 (j + m), _|
          ≤ ∑ l ∈ Finset.Icc 1 (j + m), _ :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
        _ = C₀ * Real.exp (-(c₁ / 2) * w r * t) * u r ^ j * v r ^ m := by
            rw [← Finset.sum_mul]; ring
        _ ≤ (C₀ + 1) * Real.exp (-(c₁ / 2) * w r * t) * u r ^ j * v r ^ m := by
            have : 0 ≤ Real.exp (-(c₁ / 2) * w r * t) * u r ^ j * v r ^ m := by positivity
            nlinarith
    · rw [hzero_Icc r hr t]; congr 1
      have hrange : Finset.range (j + m + 1) = insert 0 (Finset.Icc 1 (j + m)) := by
        ext l; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 (j + m))]; simp [C_star]
  · obtain ⟨rfl, rfl⟩ : j = 0 ∧ m = 0 := by omega
    refine ⟨⟨1, zero_lt_one, fun r hr t ht a ha b hb ↦ ?_⟩,
      ⟨fun l ↦ if l = 0 then 1 else 0, fun h0 ↦ by omega, fun _ ↦ rfl,
        fun r hr t ↦ ?_, fun h0 ↦ by omega⟩⟩
    · simp only [mixedPartialAB_zero_zero, pow_zero, mul_one, one_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := mul_le_mul_of_nonneg_right (hg_upper r hr a ha b hb) ht
      have hwt := mul_nonneg (hw_nonneg r hr) ht
      exact Real.exp_le_exp.mpr (by nlinarith)
    · rw [mixedPartialAB_zero_zero, hg_val_zero r hr]; simp

end
end
end Papers.arxiv_2409_04287
