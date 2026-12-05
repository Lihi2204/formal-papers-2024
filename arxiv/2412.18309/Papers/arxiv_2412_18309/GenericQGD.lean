module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Simple Quantum Gradient
   Descent Without Coherent Oracle Access", arXiv:2412.18309, https://arxiv.org/abs/2412.18309.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2412_18309.BlockEncoding
public import Papers.arxiv_2412_18309.DiagonalEncoding

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2412_18309.Amplification

/-!
# Generic Quantum Gradient Descent (Section 3.1)

This module formalizes Section 3.1 (`main.tex:159-531`) of Nghiem's paper:
- multivariate monomial-sum objectives `f(x) = ∑_{i=1}^K a_i ∏_j x_j^{e_{i,j}}` bridged to
  Mathlib's `MvPolynomial` and analytic `HasDerivAt` partial derivatives (`eqn: 16`),
- a public unconditional counterexample (`counterexample_monomial_partial_bound`) to the
  intermediate inequality `main.tex:429-433`, together with the sharp monomial-derivative bound
  repair `∀ i p, |a_i * e_{i,p}| ≤ M`,
- Method 1 (`algo_firstderivative`, `main.tex:369-378`),
- Lemma 2 (`lemma_constructiongradient`, `main.tex:450-454`),
- Method 2 (`method_quantumgradientdescent`, `main.tex:461-530`).

## Main definitions
- `Monomial`, `MonomialSum`: monomial-sum objectives with `eval`, `supportSet`, `numVars`,
  `totalDegree`, `partialDeriv`, `grad`, and `toMvPolynomial`.
- `gdIter`: exact classical gradient descent trajectory `x_{t+1} = x_t - η ∇f(x_t)`.

## Main results
- `MonomialSum.hasDerivAt_partialDeriv`, `MonomialSum.partialDeriv_eq_pderiv`: analytic and
  algebraic partial derivative identities (`eqn: 16`, `main.tex:316-322`).
- `counterexample_monomial_partial_bound`: unconditional counterexample to `main.tex:429-433`.
- `algo_firstderivative`: exact block encoding of `(1 / M) (∂(a_i f_i) / ∂x_p) |p⟩⟨p|`.
- `lemma_constructiongradient`: `ε`-approximate (and exact real-diagonal) block encoding of
  `(1 / (2 M K)) diag(∇f(x))`.
- `method_quantumgradientdescent`: `T`-step quantum gradient descent block-encoding theorem.
-/

namespace Papers.arxiv_2412_18309

open scoped Matrix Matrix.Norms.L2Operator
open Matrix Cslib.Quantum

public section

section AncillaAlignment

/-- Extend a unitary `U` on `α × ι` by the identity on `γ × ι` to obtain a unitary on
`(α ⊕ γ) × ι` with the exact same top-left block at `Sum.inl z₀`. -/
def extendAncilla {α ι : Type*} (γ : Type*) [DecidableEq γ] [DecidableEq ι]
    (U : Matrix (α × ι) (α × ι) ℂ) : Matrix ((α ⊕ γ) × ι) ((α ⊕ γ) × ι) ℂ :=
  Matrix.of fun p q ↦
    match p.1, q.1 with
    | Sum.inl a₁, Sum.inl a₂ => U (a₁, p.2) (a₂, q.2)
    | Sum.inr g₁, Sum.inr g₂ => if g₁ = g₂ ∧ p.2 = q.2 then 1 else 0
    | _, _ => 0

theorem extendAncilla_mem_unitaryGroup {α γ ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
    {U : Matrix (α × ι) (α × ι) ℂ} (hU : U ∈ unitaryGroup (α × ι) ℂ) :
    extendAncilla γ U ∈ unitaryGroup ((α ⊕ γ) × ι) ℂ := by
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨s₁, i₁⟩ ⟨s₂, i₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]
  cases s₁ with
  | inl a₁ =>
    cases s₂ with
    | inl a₂ =>
      have h2 : ∑ g : γ, ∑ j : ι,
          extendAncilla γ U (Sum.inl a₁, i₁) (Sum.inr g, j) *
            star (extendAncilla γ U (Sum.inl a₂, i₂) (Sum.inr g, j)) = 0 := by
        refine Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [extendAncilla]
      rw [h2, add_zero]
      have h1 := congr_fun (congr_fun hUUh (a₁, i₁)) (a₂, i₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.one_apply] at h1
      simpa [extendAncilla] using h1
    | inr g₂ =>
      have h1 : ∑ a : α, ∑ j : ι,
          extendAncilla γ U (Sum.inl a₁, i₁) (Sum.inl a, j) *
            star (extendAncilla γ U (Sum.inr g₂, i₂) (Sum.inl a, j)) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [extendAncilla]
      have h2 : ∑ g : γ, ∑ j : ι,
          extendAncilla γ U (Sum.inl a₁, i₁) (Sum.inr g, j) *
            star (extendAncilla γ U (Sum.inr g₂, i₂) (Sum.inr g, j)) = 0 := by
        refine Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [extendAncilla]
      rw [h1, h2, add_zero]
      simp
  | inr g₁ =>
    cases s₂ with
    | inl a₂ =>
      have h1 : ∑ a : α, ∑ j : ι,
          extendAncilla γ U (Sum.inr g₁, i₁) (Sum.inl a, j) *
            star (extendAncilla γ U (Sum.inl a₂, i₂) (Sum.inl a, j)) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [extendAncilla]
      have h2 : ∑ g : γ, ∑ j : ι,
          extendAncilla γ U (Sum.inr g₁, i₁) (Sum.inr g, j) *
            star (extendAncilla γ U (Sum.inl a₂, i₂) (Sum.inr g, j)) = 0 := by
        refine Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [extendAncilla]
      rw [h1, h2, add_zero]
      simp
    | inr g₂ =>
      have h1 : ∑ a : α, ∑ j : ι,
          extendAncilla γ U (Sum.inr g₁, i₁) (Sum.inl a, j) *
            star (extendAncilla γ U (Sum.inr g₂, i₂) (Sum.inl a, j)) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [extendAncilla]
      rw [h1, zero_add, Finset.sum_eq_single g₁]
      · rw [Finset.sum_eq_single i₁]
        · by_cases hgg : g₁ = g₂ <;> by_cases hii : i₁ = i₂ <;>
            simp [extendAncilla, hgg, hii, eq_comm]
        · intro j _ hj; simp [extendAncilla, Ne.symm hj]
        · intro hmem; exact (hmem (Finset.mem_univ i₁)).elim
      · intro g _ hg
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [extendAncilla, Ne.symm hg]
      · intro hmem; exact (hmem (Finset.mem_univ g₁)).elim

theorem topLeftBlock_extendAncilla {α γ ι : Type*} [DecidableEq γ] [DecidableEq ι]
    (z₀ : α) (U : Matrix (α × ι) (α × ι) ℂ) :
    topLeftBlock (Sum.inl z₀ : α ⊕ γ) (extendAncilla γ U) = topLeftBlock z₀ U := by
  ext i j
  simp [topLeftBlock_apply, extendAncilla]

/-- Embed any exact block encoding with ancilla cardinality `≤ N` (`0 < N`) into the canonical
ancilla space `Fin N` with distinguished state `⟨0, hN⟩`, preserving the exact top-left block. -/
theorem exists_fin_ancilla_exact {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {z₀ : α} {A : Matrix ι ι ℂ} {U : Matrix (α × ι) (α × ι) ℂ}
    (hU : IsExactBlockEncoding z₀ A U) {N : ℕ} (hN : 0 < N) (hcard : Fintype.card α ≤ N) :
    ∃ U' : Matrix (Fin N × ι) (Fin N × ι) ℂ,
      IsExactBlockEncoding (⟨0, hN⟩ : Fin N) A U' := by
  have hsum_card : Fintype.card (α ⊕ Fin (N - Fintype.card α)) = Fintype.card (Fin N) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e₀ : α ⊕ Fin (N - Fintype.card α) ≃ Fin N := Fintype.equivOfCardEq hsum_card
  let e : α ⊕ Fin (N - Fintype.card α) ≃ Fin N :=
    e₀.trans (Equiv.swap (e₀ (Sum.inl z₀)) ⟨0, hN⟩)
  have hez : e (Sum.inl z₀) = ⟨0, hN⟩ := by simp [e]
  have hExt : IsExactBlockEncoding (Sum.inl z₀ : α ⊕ Fin (N - Fintype.card α)) A
      (extendAncilla (Fin (N - Fintype.card α)) U) :=
    ⟨extendAncilla_mem_unitaryGroup hU.unitary,
     by rw [topLeftBlock_extendAncilla, hU.block_eq]⟩
  have hRe := hExt.reindexAncilla e
  rw [hez] at hRe
  exact ⟨reindexAncilla e (extendAncilla (Fin (N - Fintype.card α)) U), hRe⟩

end AncillaAlignment

section MonomialObjectives

variable {ι κ : Type*}

/-- A real multivariate monomial `a · ∏_j x_j^{e_j}` (`main.tex:163-171`). -/
@[ext]
structure Monomial (ι : Type*) where
  /-- Scalar coefficient `a_i ∈ ℝ`. -/
  coeff : ℝ
  /-- Nonnegative integer exponents `e_{i,j} ∈ ℕ`. -/
  exp : ι → ℕ

/-- A `κ`-term sum of multivariate monomials `f(x) = ∑_{i : κ} a_i ∏_j x_j^{e_{i,j}}`
(`main.tex:161-171`). -/
@[ext]
structure MonomialSum (ι κ : Type*) where
  /-- Component monomials `a_i f_i`. -/
  terms : κ → Monomial ι

/-- Evaluation of a single monomial `a · ∏_j x_j^{e_j}`. -/
def Monomial.eval [Fintype ι] (m : Monomial ι) (x : ι → ℝ) : ℝ :=
  m.coeff * ∏ j : ι, (x j) ^ (m.exp j)

/-- Active variable support `s(f_i) = {j | e_{i,j} > 0}` (`main.tex:167`). -/
def Monomial.supportSet [Fintype ι] (m : Monomial ι) : Finset ι :=
  Finset.univ.filter (fun j ↦ 0 < m.exp j)

/-- Number of active variables `v(f_i) = |s(f_i)|` (`main.tex:167`). -/
def Monomial.numVars [Fintype ι] (m : Monomial ι) : ℕ :=
  m.supportSet.card

/-- Total degree `d(f_i) = ∑_j e_{i,j}` (`main.tex:167`). -/
def Monomial.totalDegree [Fintype ι] (m : Monomial ι) : ℕ :=
  ∑ j : ι, m.exp j

/-- Analytic partial derivative `∂(a f_i) / ∂x_p` (`eqn: 16`, `main.tex:316-322`). -/
def Monomial.partialDeriv [Fintype ι] [DecidableEq ι] (m : Monomial ι) (p : ι) (x : ι → ℝ) : ℝ :=
  if m.exp p = 0 then 0
  else m.coeff * (m.exp p : ℝ) * (x p) ^ (m.exp p - 1) *
    ∏ j ∈ Finset.univ.erase p, (x j) ^ (m.exp j)

theorem Monomial.partialDeriv_apply [Fintype ι] [DecidableEq ι] (m : Monomial ι) (p : ι)
    (x : ι → ℝ) :
    m.partialDeriv p x =
      if m.exp p = 0 then 0
      else m.coeff * (m.exp p : ℝ) * (x p) ^ (m.exp p - 1) *
        ∏ j ∈ Finset.univ.erase p, (x j) ^ (m.exp j) := by
  rfl

/-- Canonical embedding of a `Monomial` into Mathlib's `MvPolynomial ι ℝ`. -/
noncomputable def Monomial.toMvPolynomial [Fintype ι] (m : Monomial ι) : MvPolynomial ι ℝ :=
  MvPolynomial.C m.coeff * ∏ j : ι, (MvPolynomial.X j) ^ (m.exp j)

/-- Evaluation of a monomial sum `f(x) = ∑_i a_i f_i(x)`. -/
def MonomialSum.eval [Fintype ι] [Fintype κ] (f : MonomialSum ι κ) (x : ι → ℝ) : ℝ :=
  ∑ i : κ, (f.terms i).eval x

/-- Partial derivative `∂f / ∂x_p` (`eqn: 16`, `main.tex:316-322`). -/
def MonomialSum.partialDeriv [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : MonomialSum ι κ) (p : ι) (x : ι → ℝ) : ℝ :=
  ∑ i : κ, (f.terms i).partialDeriv p x

/-- Gradient vector `∇f(x) = (∂f/∂x_1, ..., ∂f/∂x_n)`. -/
def MonomialSum.grad [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : MonomialSum ι κ) (x : ι → ℝ) : ι → ℝ :=
  fun p ↦ f.partialDeriv p x

theorem MonomialSum.grad_apply [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : MonomialSum ι κ) (x : ι → ℝ) (p : ι) :
    f.grad x p = ∑ i : κ, (f.terms i).partialDeriv p x := by
  rfl

/-- Canonical embedding of a `MonomialSum` into Mathlib's `MvPolynomial ι ℝ`. -/
noncomputable def MonomialSum.toMvPolynomial [Fintype ι] [Fintype κ]
    (f : MonomialSum ι κ) : MvPolynomial ι ℝ :=
  ∑ i : κ, (f.terms i).toMvPolynomial

theorem Monomial.eval_eq_mvPolynomial_eval [Fintype ι] (m : Monomial ι) (x : ι → ℝ) :
    m.eval x = MvPolynomial.eval x m.toMvPolynomial := by
  simp [Monomial.eval, Monomial.toMvPolynomial, map_mul, map_prod, map_pow]

theorem MonomialSum.eval_eq_mvPolynomial_eval [Fintype ι] [Fintype κ]
    (f : MonomialSum ι κ) (x : ι → ℝ) :
    f.eval x = MvPolynomial.eval x f.toMvPolynomial := by
  simp [MonomialSum.eval, MonomialSum.toMvPolynomial, map_sum,
    Monomial.eval_eq_mvPolynomial_eval]

theorem Monomial.hasDerivAt_partialDeriv [Fintype ι] [DecidableEq ι]
    (m : Monomial ι) (p : ι) (x : ι → ℝ) :
    HasDerivAt (fun t : ℝ ↦ m.eval (Function.update x p t)) (m.partialDeriv p x) (x p) := by
  have hfun : (fun t : ℝ ↦ m.eval (Function.update x p t)) =
      fun t : ℝ ↦ (m.coeff * ∏ j ∈ Finset.univ.erase p, (x j) ^ (m.exp j)) * t ^ (m.exp p) := by
    ext t
    unfold Monomial.eval
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (Function.update x p t j) ^ (m.exp j))
      (Finset.mem_univ p)]
    simp only [Function.update_self]
    have hrest : ∏ j ∈ Finset.univ.erase p, (Function.update x p t j) ^ (m.exp j) =
        ∏ j ∈ Finset.univ.erase p, (x j) ^ (m.exp j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    ring
  rw [hfun]
  have hpow := (hasDerivAt_pow (m.exp p) (x p)).const_mul
    (m.coeff * ∏ j ∈ Finset.univ.erase p, (x j) ^ (m.exp j))
  convert hpow using 1
  unfold Monomial.partialDeriv
  split_ifs with h0
  · simp [h0]
  · ring

/-- Analytic partial derivative of a monomial sum (`eqn: 16`, `main.tex:316-322`). -/
theorem MonomialSum.hasDerivAt_partialDeriv [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : MonomialSum ι κ) (p : ι) (x : ι → ℝ) :
    HasDerivAt (fun t : ℝ ↦ f.eval (Function.update x p t)) (f.partialDeriv p x) (x p) := by
  unfold MonomialSum.eval MonomialSum.partialDeriv
  exact HasDerivAt.fun_sum fun i _ ↦ (f.terms i).hasDerivAt_partialDeriv p x

/-- Algebraic bridge between `Monomial.partialDeriv` and Mathlib's `MvPolynomial.pderiv`. -/
theorem Monomial.partialDeriv_eq_pderiv [Fintype ι] [DecidableEq ι]
    (m : Monomial ι) (p : ι) (x : ι → ℝ) :
    m.partialDeriv p x = MvPolynomial.eval x (MvPolynomial.pderiv p m.toMvPolynomial) := by
  unfold Monomial.toMvPolynomial
  rw [MvPolynomial.pderiv_C_mul, ← Finset.mul_prod_erase Finset.univ
    (fun j ↦ (MvPolynomial.X j : MvPolynomial ι ℝ) ^ (m.exp j)) (Finset.mem_univ p)]
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
  have hrest0 : MvPolynomial.pderiv p
      (∏ j ∈ Finset.univ.erase p, (MvPolynomial.X j : MvPolynomial ι ℝ) ^ (m.exp j)) = 0 := by
    have hnot : p ∉ (∏ j ∈ Finset.univ.erase p,
        (MvPolynomial.X j : MvPolynomial ι ℝ) ^ (m.exp j)).vars := by
      intro hmem
      have hsub := MvPolynomial.vars_prod (s := Finset.univ.erase p)
        (f := fun j ↦ (MvPolynomial.X j : MvPolynomial ι ℝ) ^ (m.exp j)) hmem
      rw [Finset.mem_biUnion] at hsub
      rcases hsub with ⟨j, hj, hpj⟩
      have hpj' := MvPolynomial.vars_pow _ _ hpj
      rw [MvPolynomial.vars_X] at hpj'
      exact Finset.ne_of_mem_erase hj (Finset.mem_singleton.mp hpj').symm
    exact MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot
  rw [hrest0, mul_zero, add_zero]
  simp only [map_mul, MvPolynomial.eval_C, map_natCast, map_pow, MvPolynomial.eval_X, map_prod]
  unfold Monomial.partialDeriv
  split_ifs with h0
  · simp [h0]
  · ring

/-- Algebraic bridge between `MonomialSum.partialDeriv` and Mathlib's `MvPolynomial.pderiv`. -/
theorem MonomialSum.partialDeriv_eq_pderiv [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : MonomialSum ι κ) (p : ι) (x : ι → ℝ) :
    f.partialDeriv p x = MvPolynomial.eval x (MvPolynomial.pderiv p f.toMvPolynomial) := by
  unfold MonomialSum.partialDeriv MonomialSum.toMvPolynomial
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (f.terms i).partialDeriv_eq_pderiv p x

theorem Monomial.abs_partialDeriv_le [Fintype ι] [DecidableEq ι]
    (m : Monomial ι) (p : ι) {x : ι → ℝ} (hx : ∀ j, |x j| ≤ 1) :
    |m.partialDeriv p x| ≤ |m.coeff * (m.exp p : ℝ)| := by
  unfold Monomial.partialDeriv
  split_ifs with h0
  · simp [h0]
  · have hprod : |∏ j ∈ Finset.univ.erase p, (x j) ^ (m.exp j)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx j)
    have hpow : |(x p) ^ (m.exp p - 1)| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx p)
    calc
      |m.coeff * (m.exp p : ℝ) * (x p) ^ (m.exp p - 1) *
          ∏ j ∈ Finset.univ.erase p, (x j) ^ (m.exp j)|
        = |m.coeff * (m.exp p : ℝ)| * |(x p) ^ (m.exp p - 1)| *
            |∏ j ∈ Finset.univ.erase p, (x j) ^ (m.exp j)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |m.coeff * (m.exp p : ℝ)| * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) hprod (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) zero_le_one)
      _ = |m.coeff * (m.exp p : ℝ)| := by ring

/-- Explicit `ℓ_∞` Lipschitz bound for `Monomial.partialDeriv` on `[-1, 1]^ι`. -/
private theorem abs_pow_sub_pow_le_of_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (k : ℕ) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * |a - b| := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) := by ring
    rw [hsplit]
    calc
      |(a - b) * a ^ m + b * (a ^ m - b ^ m)|
        ≤ |(a - b) * a ^ m| + |b * (a ^ m - b ^ m)| := abs_add_le _ _
      _ = |a - b| * |a| ^ m + |b| * |a ^ m - b ^ m| := by rw [abs_mul, abs_mul, abs_pow]
      _ ≤ |a - b| * 1 + 1 * ((m : ℝ) * |a - b|) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) ha) (abs_nonneg _))
            (mul_le_mul hb ih (abs_nonneg _) zero_le_one)
      _ = ((m + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

private theorem abs_prod_sub_prod_le_of_le_one {α : Type*} (s : Finset α)
    (u v : α → ℝ) (d : α → ℕ)
    (hu : ∀ j ∈ s, |u j| ≤ 1) (hv : ∀ j ∈ s, |v j| ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hdiff : ∀ j ∈ s, |u j - v j| ≤ δ) :
    |∏ j ∈ s, (u j) ^ (d j) - ∏ j ∈ s, (v j) ^ (d j)| ≤ ((∑ j ∈ s, d j : ℕ) : ℝ) * δ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hua : |u a| ≤ 1 := hu a (Finset.mem_insert_self a s)
    have hva : |v a| ≤ 1 := hv a (Finset.mem_insert_self a s)
    have hda : |u a - v a| ≤ δ := hdiff a (Finset.mem_insert_self a s)
    have hprod_u : |∏ j ∈ s, (u j) ^ (d j)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun j _ ↦ abs_nonneg _) fun j hj ↦ by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hu j (Finset.mem_insert_of_mem hj))
    have hpow_v : |(v a) ^ (d a)| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hva
    have hih := ih
      (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hv j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hdiff j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hsplit : (u a) ^ (d a) * (∏ j ∈ s, (u j) ^ (d j)) -
        (v a) ^ (d a) * (∏ j ∈ s, (v j) ^ (d j)) =
        ((u a) ^ (d a) - (v a) ^ (d a)) * (∏ j ∈ s, (u j) ^ (d j)) +
        (v a) ^ (d a) * ((∏ j ∈ s, (u j) ^ (d j)) - (∏ j ∈ s, (v j) ^ (d j))) := by ring
    rw [hsplit]
    calc
      |((u a) ^ (d a) - (v a) ^ (d a)) * (∏ j ∈ s, (u j) ^ (d j)) +
          (v a) ^ (d a) * ((∏ j ∈ s, (u j) ^ (d j)) - (∏ j ∈ s, (v j) ^ (d j)))|
        ≤ |((u a) ^ (d a) - (v a) ^ (d a)) * (∏ j ∈ s, (u j) ^ (d j))| +
          |(v a) ^ (d a) * ((∏ j ∈ s, (u j) ^ (d j)) - (∏ j ∈ s, (v j) ^ (d j)))| :=
          abs_add_le _ _
      _ = |(u a) ^ (d a) - (v a) ^ (d a)| * |∏ j ∈ s, (u j) ^ (d j)| +
          |(v a) ^ (d a)| * |(∏ j ∈ s, (u j) ^ (d j)) - (∏ j ∈ s, (v j) ^ (d j))| := by
          rw [abs_mul, abs_mul]
      _ ≤ ((d a : ℝ) * δ) * 1 + 1 * (((∑ j ∈ s, d j : ℕ) : ℝ) * δ) :=
          add_le_add
            (mul_le_mul ((abs_pow_sub_pow_le_of_le_one hua hva (d a)).trans
              (mul_le_mul_of_nonneg_left hda (Nat.cast_nonneg _)))
              hprod_u (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδ))
            (mul_le_mul hpow_v hih (abs_nonneg _) zero_le_one)
      _ = (((d a + ∑ j ∈ s, d j : ℕ) : ℝ)) * δ := by push_cast; ring

/-- Explicit `ℓ_∞` Lipschitz constant for the gradient of a monomial sum on `[-1, 1]^ι`. -/
def MonomialSum.gradLipConst [Fintype ι] [Fintype κ] (f : MonomialSum ι κ) : ℝ :=
  ∑ i : κ, |(f.terms i).coeff| * ((f.terms i).totalDegree : ℝ) ^ 2

theorem MonomialSum.gradLipConst_nonneg [Fintype ι] [Fintype κ] (f : MonomialSum ι κ) :
    0 ≤ f.gradLipConst :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem MonomialSum.abs_grad_sub_le [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : MonomialSum ι κ) {x y : ι → ℝ} (hx : ∀ j, |x j| ≤ 1) (hy : ∀ j, |y j| ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hxy : ∀ j, |x j - y j| ≤ δ) (p : ι) :
    |f.grad x p - f.grad y p| ≤ f.gradLipConst * δ := by
  unfold MonomialSum.grad MonomialSum.partialDeriv MonomialSum.gradLipConst
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  set m := f.terms i
  unfold Monomial.partialDeriv
  split_ifs with h0
  · simp only [sub_self, abs_zero]; positivity
  · let e' : ι → ℕ := Function.update m.exp p (m.exp p - 1)
    have hprod_eq : ∀ z : ι → ℝ,
        (z p) ^ (m.exp p - 1) * ∏ j ∈ Finset.univ.erase p, (z j) ^ (m.exp j) =
          ∏ j : ι, (z j) ^ (e' j) := by
      intro z
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (z j) ^ (e' j)) (Finset.mem_univ p)]
      simp only [e', Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hsub : m.coeff * (m.exp p : ℝ) * (x p) ^ (m.exp p - 1) *
          (∏ j ∈ Finset.univ.erase p, (x j) ^ (m.exp j)) -
        m.coeff * (m.exp p : ℝ) * (y p) ^ (m.exp p - 1) *
          (∏ j ∈ Finset.univ.erase p, (y j) ^ (m.exp j)) =
        (m.coeff * (m.exp p : ℝ)) * (∏ j : ι, (x j) ^ (e' j) - ∏ j : ι, (y j) ^ (e' j)) := by
      rw [mul_assoc (m.coeff * (m.exp p : ℝ)), mul_assoc (m.coeff * (m.exp p : ℝ)),
        hprod_eq x, hprod_eq y]
      ring
    rw [hsub, abs_mul, abs_mul, abs_of_nonneg (a := (m.exp p : ℝ)) (Nat.cast_nonneg _)]
    have hsum_e' : ∑ j : ι, e' j ≤ m.totalDegree := by
      unfold Monomial.totalDegree
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hjp : j = p
      · subst hjp; simp [e']
      · simp [e', hjp]
    have hep : m.exp p ≤ m.totalDegree :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m.exp j)) (Finset.mem_univ p)
    have hpl := abs_prod_sub_prod_le_of_le_one Finset.univ x y e'
      (fun j _ ↦ hx j) (fun j _ ↦ hy j) hδ (fun j _ ↦ hxy j)
    have hle1 : ((∑ j : ι, e' j : ℕ) : ℝ) ≤ (m.totalDegree : ℝ) := Nat.cast_le.mpr hsum_e'
    have hle2 : (m.exp p : ℝ) ≤ (m.totalDegree : ℝ) := Nat.cast_le.mpr hep
    calc
      |m.coeff| * (m.exp p : ℝ) * |∏ j : ι, (x j) ^ (e' j) - ∏ j : ι, (y j) ^ (e' j)|
        ≤ |m.coeff| * (m.exp p : ℝ) * (((∑ j : ι, e' j : ℕ) : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hpl (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      _ ≤ |m.coeff| * (m.totalDegree : ℝ) * ((m.totalDegree : ℝ) * δ) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hle2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hle1 hδ)
            (mul_nonneg (Nat.cast_nonneg _) hδ)
            (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      _ = |m.coeff| * (m.totalDegree : ℝ) ^ 2 * δ := by ring

end MonomialObjectives

section SourceDiscrepancyCounterexample

/-- Public unconditional counterexample to the intermediate claim at `main.tex:429-433`:
boundedness of the total gradient `‖∇f(x)‖₂ ≤ M` (and `|f(x)| ≤ 1/2`) on `[-1/2, 1/2]^n` does
**not** imply `|∂(a_i f_i)(x)/∂x_j| ≤ M` for every individual monomial `i`, because monomials can
cancel in the sum.

Explicit witness: `n = 1`, `K = 2`, `f(x) = 2 x³ - (1/2) x = f₁(x) + f₂(x)`, `M = 1`.
On `[-1/2, 1/2]`: `|f(x)| ≤ 1/4 ≤ 1/2` and `|f'(x)| = |6 x² - 1/2| ≤ 1 = M`, yet
`|∂f₁/∂x (1/2)| = |6 · (1/2)²| = 3/2 > 1 = M`. -/
theorem counterexample_monomial_partial_bound :
    ∃ (f : MonomialSum (Fin 1) (Fin 2)) (M : ℝ),
      0 < M ∧
      (∀ x : Fin 1 → ℝ, (∀ j, |x j| ≤ 1 / 2) → |f.eval x| ≤ 1 / 2) ∧
      (∀ x : Fin 1 → ℝ, (∀ j, |x j| ≤ 1 / 2) →
        Real.sqrt (∑ j : Fin 1, (f.grad x j) ^ 2) ≤ M) ∧
      ∃ x₀ : Fin 1 → ℝ, (∀ j, |x₀ j| ≤ 1 / 2) ∧
        M < |(f.terms 0).partialDeriv 0 x₀| := by
  let f : MonomialSum (Fin 1) (Fin 2) :=
    { terms := fun i ↦
        if i = 0 then ⟨2, fun _ ↦ 3⟩ else ⟨-(1 / 2 : ℝ), fun _ ↦ 1⟩ }
  refine ⟨f, 1, zero_lt_one, ?_, ?_, ?_⟩
  · intro x hx
    have h0 := abs_le.mp (hx 0)
    have hev : f.eval x = 2 * (x 0) ^ 3 - (1 / 2 : ℝ) * x 0 := by
      simp [f, MonomialSum.eval, Monomial.eval, Fin.sum_univ_two]
      ring
    rw [hev, abs_le]
    have hsq : 0 ≤ (x 0) ^ 2 := sq_nonneg _
    have hsq_le : (x 0) ^ 2 ≤ 1 / 4 := by nlinarith
    have hcub : |(x 0) ^ 3| ≤ 1 / 8 := by
      rw [abs_pow]
      have h1 : |x 0| ≤ 1 / 2 := hx 0
      have hsq' : |x 0| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg (x 0)]
      have h3 : |x 0| ^ 3 = |x 0| ^ 2 * |x 0| := by ring
      nlinarith [abs_nonneg (x 0)]
    have hcub_le := abs_le.mp hcub
    constructor <;> linarith
  · intro x hx
    have h0 := abs_le.mp (hx 0)
    have hgr : f.grad x 0 = 6 * (x 0) ^ 2 - (1 / 2 : ℝ) := by
      simp [f, MonomialSum.grad, MonomialSum.partialDeriv, Monomial.partialDeriv,
        Fin.sum_univ_two]
      ring
    simp only [Fin.sum_univ_one, hgr]
    rw [Real.sqrt_sq_eq_abs, abs_le]
    have hsq0 : 0 ≤ (x 0) ^ 2 := sq_nonneg _
    have hsq_le : (x 0) ^ 2 ≤ 1 / 4 := by nlinarith
    constructor <;> linarith
  · refine ⟨fun _ ↦ (1 / 2 : ℝ), fun _ ↦ by norm_num, ?_⟩
    have hval : (f.terms 0).partialDeriv 0 (fun _ ↦ (1 / 2 : ℝ)) = 3 / 2 := by
      simp [f, Monomial.partialDeriv]
      norm_num
    rw [hval]
    norm_num

end SourceDiscrepancyCounterexample

section GenericQGDAlgorithms

/-- Exact block encoding of a power `(x j)^e |k⟩⟨k|` (`algo: firstderivative` step 1,
`main.tex:374`) obtained by `e`-fold `lemma_product_exact` on `singleEntryBlockEncoding`. -/
private theorem singleEntry_pow_exact {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    {z₀ : α} {x : (Fin q → Bool) → ℝ}
    {U_X : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ}
    (hX : IsExactBlockEncoding z₀ (Matrix.diagonal fun r ↦ (x r : ℂ)) U_X)
    (j k : Fin q → Bool) (e : ℕ) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
      IsExactBlockEncoding z ((((x j) ^ e : ℝ) : ℂ) • pureState (ket k)) U := by
  induction e with
  | zero =>
    refine ⟨Fin q → Bool, inferInstance, inferInstance, qubitZero q,
      projectorBlockEncoding k, ?_⟩
    simpa using projectorBlockEncoding_exact k
  | succ m ih =>
    rcases ih with ⟨β, hfin, hdec, z, U_m, hU_m⟩
    have h1 := lemma_singleentry_exact hX j k
    have hprod := lemma_product_exact hU_m h1
    have hmul : ((((x j) ^ m : ℝ) : ℂ) • pureState (ket k)) *
        ((x j : ℂ) • pureState (ket k)) =
        ((((x j) ^ (m + 1) : ℝ) : ℂ) • pureState (ket k)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hidem : pureState (ket k) * pureState (ket k) = pureState (ket k) := by
        rw [pureState_ket_eq_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; ext r; by_cases hr : r = k <;> simp [hr]
      rw [hidem, pow_succ]
      push_cast; rfl
    rw [hmul] at hprod
    let N : ℕ := Fintype.card (β × ((Fin q → Bool) × α)) + 1
    rcases exists_fin_ancilla_exact hprod (Nat.succ_pos _) (Nat.le_succ _) with ⟨U', hU'⟩
    exact ⟨Fin N, inferInstance, inferInstance, ⟨0, Nat.succ_pos _⟩, U', hU'⟩

/-- Product of `∏_{r ∈ s} (x r)^{e r} |p⟩⟨p|` (`algo: firstderivative` step 2,
`main.tex:375`) via repeated `lemma_product_exact`. -/
private theorem singleEntry_finset_prod_exact {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    {z₀ : α} {x : (Fin q → Bool) → ℝ}
    {U_X : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ}
    (hX : IsExactBlockEncoding z₀ (Matrix.diagonal fun r ↦ (x r : ℂ)) U_X)
    (p : Fin q → Bool) (s : Finset (Fin q → Bool)) (e : (Fin q → Bool) → ℕ) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
      IsExactBlockEncoding z ((((∏ r ∈ s, (x r) ^ (e r)) : ℝ) : ℂ) • pureState (ket p)) U := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨Fin q → Bool, inferInstance, inferInstance, qubitZero q,
      projectorBlockEncoding p, ?_⟩
    simpa using projectorBlockEncoding_exact p
  | insert r s hr ih =>
    rcases ih with ⟨β₁, _, _, z₁, U₁, hU₁⟩
    rcases singleEntry_pow_exact hX r p (e r) with ⟨β₂, _, _, z₂, U₂, hU₂⟩
    have hprod := lemma_product_exact hU₂ hU₁
    have hmul : ((((x r) ^ (e r) : ℝ) : ℂ) • pureState (ket p)) *
        ((((∏ j ∈ s, (x j) ^ (e j)) : ℝ) : ℂ) • pureState (ket p)) =
        ((((∏ j ∈ insert r s, (x j) ^ (e j)) : ℝ) : ℂ) • pureState (ket p)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.prod_insert hr]
      have hidem : pureState (ket p) * pureState (ket p) = pureState (ket p) := by
        rw [pureState_ket_eq_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; ext t; by_cases ht : t = p <;> simp [ht]
      rw [hidem]
      push_cast; rfl
    rw [hmul] at hprod
    exact ⟨β₂ × β₁, inferInstance, inferInstance, (z₂, z₁), prodBlockEncoding U₂ U₁, hprod⟩

/-- Method 1 (`algo: firstderivative`, `main.tex:369-378`):
Given an exact block encoding `U_X` of `diag(x)` on `q` qubits, a monomial `m`, a coordinate `p`,
and a scaling bound `M > 0` satisfying the sharp repaired hypothesis `|m.coeff * m.exp p| ≤ M`,
produces an exact block encoding of `(1 / M) (∂(a_i f_i) / ∂x_p) |p⟩⟨p|`. -/
theorem algo_firstderivative {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    {z₀ : α} {x : (Fin q → Bool) → ℝ}
    {U_X : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ}
    (hX : IsExactBlockEncoding z₀ (Matrix.diagonal fun r ↦ (x r : ℂ)) U_X)
    (m : Monomial (Fin q → Bool)) (p : Fin q → Bool) {M : ℝ} (hM : 0 < M)
    (hbound : |m.coeff * (m.exp p : ℝ)| ≤ M) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U_d : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
      IsExactBlockEncoding z ((((m.partialDeriv p x / M : ℝ)) : ℂ) • pureState (ket p)) U_d := by
  by_cases hp0 : m.exp p = 0
  · refine ⟨Bool, inferInstance, inferInstance, false,
      reindexAncilla (Equiv.prodPUnit Bool)
        (scaleBlockEncoding 0 (1 : Matrix (Unit × (Fin q → Bool)) (Unit × (Fin q → Bool)) ℂ)),
      ?_⟩
    have h0 : m.partialDeriv p x = 0 := by simp [Monomial.partialDeriv, hp0]
    rw [h0, zero_div, Complex.ofReal_zero, zero_smul]
    have h1 : IsExactBlockEncoding () (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
        (1 : Matrix (Unit × (Fin q → Bool)) (Unit × (Fin q → Bool)) ℂ) :=
      ⟨one_mem _, topLeftBlock_one ()⟩
    have hs := lemma_scale_real_exact (c := 0) (by norm_num) (by norm_num) h1
    simp only [Complex.ofReal_zero, zero_smul] at hs
    have hre := hs.reindexAncilla (Equiv.prodPUnit Bool)
    simpa using hre
  · let e' : (Fin q → Bool) → ℕ := Function.update m.exp p (m.exp p - 1)
    rcases singleEntry_finset_prod_exact hX p Finset.univ e' with ⟨β, _, _, z, U_p, hU_p⟩
    set c : ℝ := (m.coeff * (m.exp p : ℝ)) / M
    have hc_abs : |c| ≤ 1 := by
      rw [abs_div, abs_of_pos hM, div_le_one hM]
      exact hbound
    have hc_le := abs_le.mp hc_abs
    have hsc := lemma_scale_real_exact hc_le.1 hc_le.2 hU_p
    have hmat_eq : (c : ℂ) • ((((∏ r : Fin q → Bool, (x r) ^ (e' r)) : ℝ) : ℂ) •
        pureState (ket p)) =
        (((m.partialDeriv p x / M : ℝ) : ℂ) • pureState (ket p)) := by
      rw [smul_smul]
      congr 1
      have hprod_eq : ∏ r : Fin q → Bool, (x r) ^ (e' r) =
          (x p) ^ (m.exp p - 1) * ∏ j ∈ Finset.univ.erase p, (x j) ^ (m.exp j) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (x j) ^ (e' j)) (Finset.mem_univ p)]
        simp only [e', Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hderiv : m.partialDeriv p x =
          m.coeff * (m.exp p : ℝ) * ∏ r : Fin q → Bool, (x r) ^ (e' r) := by
        unfold Monomial.partialDeriv
        simp only [hp0, ite_false]
        rw [hprod_eq]; ring
      rw [hderiv]
      dsimp only [c]
      push_cast
      ring
    rw [hmat_eq] at hsc
    exact ⟨Bool × β, inferInstance, inferInstance, (false, z), scaleBlockEncoding c U_p, hsc⟩

/-- Single-monomial gradient block encoding before amplification (`U_i`, `main.tex:386-415`):
exact block encoding of `(1 / (v(m) * M)) * diag(∇(a_i f_i)(x))` when `v(m) > 0`. -/
private theorem monomial_grad_unamplified {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    {z₀ : α} {x : (Fin q → Bool) → ℝ}
    {U_X : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ}
    (hX : IsExactBlockEncoding z₀ (Matrix.diagonal fun r ↦ (x r : ℂ)) U_X)
    (m : Monomial (Fin q → Bool)) {M : ℝ} (hM : 0 < M)
    (hbound : ∀ p, |m.coeff * (m.exp p : ℝ)| ≤ M) (hv : 0 < m.numVars) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U_i : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
      IsExactBlockEncoding z
        (Matrix.diagonal fun p ↦ (((m.partialDeriv p x / ((m.numVars : ℝ) * M) : ℝ)) : ℂ)) U_i := by
  let eS : Fin m.numVars ≃ { p : Fin q → Bool // p ∈ m.supportSet } :=
    (Fintype.equivFinOfCardEq (by simp [Monomial.numVars])).symm
  have hterm : ∀ k : Fin m.numVars,
      ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
        (U : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
        IsExactBlockEncoding z
          ((((m.partialDeriv (eS k).1 x / M : ℝ)) : ℂ) • pureState (ket (eS k).1)) U :=
    fun k ↦ algo_firstderivative hX m (eS k).1 hM (hbound (eS k).1)
  choose βs hfin hdec zs Us hUs using hterm
  let N : ℕ := Finset.univ.sup (fun k : Fin m.numVars ↦ @Fintype.card (βs k) (hfin k)) + 1
  have hN : 0 < N := Nat.succ_pos _
  have halign : ∀ k : Fin m.numVars,
      ∃ U' : Matrix (Fin N × (Fin q → Bool)) (Fin N × (Fin q → Bool)) ℂ,
        IsExactBlockEncoding (⟨0, hN⟩ : Fin N)
          ((((m.partialDeriv (eS k).1 x / M : ℝ)) : ℂ) • pureState (ket (eS k).1)) U' := by
    intro k
    have hle : @Fintype.card (βs k) (hfin k) ≤ N :=
      Nat.le_succ_of_le (Finset.le_sup (f := fun j ↦ @Fintype.card (βs j) (hfin j))
        (Finset.mem_univ k))
    exact @exists_fin_ancilla_exact (βs k) (Fin q → Bool) (hfin k) (hdec k) _ _
      (zs k) _ (Us k) (hUs k) N hN hle
  choose Us' hUs' using halign
  have hlcu := lemma_sumencoding_exact hv (σ := fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp) hUs'
  have hdiag : ((m.numVars : ℂ)⁻¹) •
      ∑ k : Fin m.numVars, (1 : ℂ) •
        ((((m.partialDeriv (eS k).1 x / M : ℝ)) : ℂ) • pureState (ket (eS k).1)) =
      Matrix.diagonal fun p ↦ (((m.partialDeriv p x / ((m.numVars : ℝ) * M) : ℝ)) : ℂ) := by
    ext r c
    simp only [Matrix.smul_apply, Matrix.sum_apply, one_smul, smul_eq_mul,
      pureState_ket_eq_diagonal, Matrix.diagonal_apply, Pi.single_apply]
    by_cases hrc : r = c
    · subst hrc
      simp only [ite_true]
      by_cases hmem : r ∈ m.supportSet
      · let k₀ : Fin m.numVars := eS.symm ⟨r, hmem⟩
        rw [Finset.sum_eq_single k₀]
        · have hk₀ : (eS k₀).1 = r := by simp [k₀]
          rw [hk₀]
          simp only [ite_true, mul_one]
          push_cast; field_simp [(Nat.cast_pos.mpr hv).ne', hM.ne']
        · intro k _ hkk₀
          have hne : r ≠ (eS k).1 := by
            intro heq
            apply hkk₀
            apply eS.injective
            apply Subtype.ext
            simp [k₀, heq]
          simp [hne]
        · intro h; exact (h (Finset.mem_univ k₀)).elim
      · have hexp0 : m.exp r = 0 := by
          simp only [Monomial.supportSet, Finset.mem_filter, Finset.mem_univ, true_and,
            not_lt, Nat.le_zero] at hmem
          exact hmem
        have hsum0 : ∑ k : Fin m.numVars,
            (((m.partialDeriv (eS k).1 x / M : ℝ) : ℂ) * if r = (eS k).1 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne : r ≠ (eS k).1 := fun heq ↦ hmem (heq ▸ (eS k).2)
          simp [hne]
        rw [hsum0, mul_zero]
        simp [Monomial.partialDeriv, hexp0]
    · simp only [hrc, ite_false, mul_zero, Finset.sum_const_zero]
  rw [hdiag] at hlcu
  exact ⟨Fin m.numVars × Fin N, inferInstance, inferInstance, (⟨0, hv⟩, ⟨0, hN⟩),
    lcuBlockEncoding (fun _ ↦ 1) Us', hlcu⟩

/-- Single-monomial gradient block encoding after amplification (`(1/2) v(f_i) U_i`,
`main.tex:416-433`): produces an **exact** real-diagonal block encoding `diag(g̃_i)` with
`|g̃_{i,p} - (1 / (2 M)) ∂(a_i f_i)/∂x_p| ≤ ε` for every `p`. -/
private theorem monomial_grad_amplified {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    {z₀ : α} {x : (Fin q → Bool) → ℝ}
    {U_X : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ}
    (hX : IsExactBlockEncoding z₀ (Matrix.diagonal fun r ↦ (x r : ℂ)) U_X)
    (hx : ∀ r, |x r| ≤ 1)
    (m : Monomial (Fin q → Bool)) {M ε : ℝ} (hM : 0 < M) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hbound : ∀ p, |m.coeff * (m.exp p : ℝ)| ≤ M) :
    ∃ (g : (Fin q → Bool) → ℝ) (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
      IsExactBlockEncoding z (Matrix.diagonal fun p ↦ (g p : ℂ)) U ∧
      ∀ p, |g p - m.partialDeriv p x / (2 * M)| ≤ ε := by
  by_cases hv0 : m.numVars = 0
  · refine ⟨fun _ ↦ 0, Bool, inferInstance, inferInstance, false,
      reindexAncilla (Equiv.prodPUnit Bool)
        (scaleBlockEncoding 0 (1 : Matrix (Unit × (Fin q → Bool)) (Unit × (Fin q → Bool)) ℂ)),
      ?_, ?_⟩
    · have h1 : IsExactBlockEncoding () (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
          (1 : Matrix (Unit × (Fin q → Bool)) (Unit × (Fin q → Bool)) ℂ) :=
        ⟨one_mem _, topLeftBlock_one ()⟩
      have hs := lemma_scale_real_exact (c := 0) (by norm_num) (by norm_num) h1
      simp only [Complex.ofReal_zero, zero_smul] at hs
      have hre := hs.reindexAncilla (Equiv.prodPUnit Bool)
      simp only [Complex.ofReal_zero, Matrix.diagonal_zero]
      simpa using hre
    · intro p
      have hp0 : m.exp p = 0 := by
        by_contra hne
        have hmem : p ∈ m.supportSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, Nat.pos_of_ne_zero hne⟩
        have hpos : 0 < m.numVars := Finset.card_pos.mpr ⟨p, hmem⟩
        omega
      simp [Monomial.partialDeriv, hp0, hε0.le]
  · have hv_pos : 0 < m.numVars := Nat.pos_of_ne_zero hv0
    rcases monomial_grad_unamplified hX m hM hbound hv_pos with ⟨β, _, _, z, U_i, hU_i⟩
    by_cases hv1 : m.numVars = 1
    · have hsc := lemma_scale_real_exact (c := 1 / 2) (by norm_num) (by norm_num) hU_i
      have hdiag : ((1 / 2 : ℝ) : ℂ) • Matrix.diagonal
          (fun p ↦ ((m.partialDeriv p x / ((m.numVars : ℝ) * M) : ℝ) : ℂ)) =
          Matrix.diagonal (fun p ↦ ((m.partialDeriv p x / (2 * M) : ℝ) : ℂ)) := by
        ext r c
        by_cases hrc : r = c
        · subst hrc
          simp only [Matrix.smul_apply, Matrix.diagonal_apply, ite_true, smul_eq_mul, hv1,
            Nat.cast_one, one_mul]
          push_cast; ring
        · simp [hrc]
      rw [hdiag] at hsc
      exact ⟨fun p ↦ m.partialDeriv p x / (2 * M), Bool × β, inferInstance, inferInstance,
        (false, z), scaleBlockEncoding (1 / 2) U_i, hsc, fun p ↦ by simp [hε0.le]⟩
    · by_cases hv2 : m.numVars = 2
      · have hdiag : Matrix.diagonal
            (fun p ↦ ((m.partialDeriv p x / ((m.numVars : ℝ) * M) : ℝ) : ℂ)) =
            Matrix.diagonal (fun p ↦ ((m.partialDeriv p x / (2 * M) : ℝ) : ℂ)) := by
          congr 1; ext p; simp [hv2]
        rw [hdiag] at hU_i
        exact ⟨fun p ↦ m.partialDeriv p x / (2 * M), β, inferInstance, inferInstance, z, U_i, hU_i,
          fun p ↦ by simp [hε0.le]⟩
      · have hv3 : 3 ≤ m.numVars := by omega
        set γ : ℝ := (m.numVars : ℝ) / 2
        have hγ : 1 < γ := by
          have : (3 : ℝ) ≤ (m.numVars : ℝ) := Nat.cast_le.mpr hv3
          dsimp only [γ]; linarith
        have hx_le : ∀ p, |m.partialDeriv p x / ((m.numVars : ℝ) * M)| ≤ (1 - 1 / 3) / γ := by
          intro p
          have hpd := (m.abs_partialDeriv_le p hx).trans (hbound p)
          have hvR : (0 : ℝ) < (m.numVars : ℝ) := Nat.cast_pos.mpr hv_pos
          rw [abs_div, abs_of_pos (mul_pos hvR hM)]
          have h1 : |m.partialDeriv p x| / ((m.numVars : ℝ) * M) ≤ 1 / (m.numVars : ℝ) := by
            rw [div_le_div_iff₀ (mul_pos hvR hM) hvR]
            nlinarith
          have h2 : 1 / (m.numVars : ℝ) ≤ (1 - 1 / 3) / γ := by
            dsimp only [γ]
            have : (1 - 1 / 3 : ℝ) / ((m.numVars : ℝ) / 2) = (4 / 3 : ℝ) / (m.numVars : ℝ) := by
              field_simp [hvR.ne']; ring
            rw [this]
            exact div_le_div_of_nonneg_right (by norm_num) hvR.le
          exact h1.trans h2
        rcases blockEncoding_amplify_diagonal hU_i hγ (by norm_num : (0 : ℝ) < 1 / 3)
          (by norm_num : (1 / 3 : ℝ) < 1 / 2) hε0 hε1 hx_le with
          ⟨g, U_amp, hU_amp, _, habs, _⟩
        refine ⟨g, Bool × β, inferInstance, inferInstance, (false, z), U_amp, hU_amp, fun p ↦ ?_⟩
        have hmul : γ * (m.partialDeriv p x / ((m.numVars : ℝ) * M)) =
            m.partialDeriv p x / (2 * M) := by
          dsimp only [γ]
          have hvR : (m.numVars : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv_pos).ne'
          field_simp [hvR, hM.ne']
        rw [← hmul]
        exact habs p

/-- Lemma 2 (`lemma: constructiongradient`, `main.tex:450-454`, diagonal-input form):
Given an exact block encoding `U_X` of `diag(x)` with `|x_r| ≤ 1`, a monomial sum `f` of `K > 0`
terms, a bound `M > 0` satisfying `∀ i p, |a_i e_{i,p}| ≤ M`, and error tolerance `ε ∈ (0, 1/2)`,
constructs a unitary `U_g` which is simultaneously:
1. an **exact** block encoding of a real diagonal matrix `diag(g̃)` (preserving exact real
   diagonality for multi-step iterations), and
2. an `ε`-approximate block encoding of `(1 / (2 M K)) diag(∇f(x))` with entrywise error `≤ ε`. -/
theorem lemma_constructiongradient_of_diag {α : Type*} [Fintype α] [DecidableEq α] {q K : ℕ}
    (hK : 0 < K) {z₀ : α} {x : (Fin q → Bool) → ℝ}
    {U_X : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ}
    (hX : IsExactBlockEncoding z₀ (Matrix.diagonal fun r ↦ (x r : ℂ)) U_X)
    (hx : ∀ r, |x r| ≤ 1)
    (f : MonomialSum (Fin q → Bool) (Fin K)) {M ε : ℝ} (hM : 0 < M)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hbound : ∀ i p, |(f.terms i).coeff * ((f.terms i).exp p : ℝ)| ≤ M) :
    ∃ (g : (Fin q → Bool) → ℝ) (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U_g : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
      IsExactBlockEncoding z (Matrix.diagonal fun p ↦ (g p : ℂ)) U_g ∧
      (∀ p, |g p - f.grad x p / (2 * M * (K : ℝ))| ≤ ε) ∧
      IsBlockEncoding z 1 ε
        (Matrix.diagonal fun p ↦ (((f.grad x p / (2 * M * (K : ℝ)) : ℝ)) : ℂ)) U_g := by
  have hcomp : ∀ i : Fin K,
      ∃ (g : (Fin q → Bool) → ℝ) (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
        (U : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
        IsExactBlockEncoding z (Matrix.diagonal fun p ↦ (g p : ℂ)) U ∧
        ∀ p, |g p - (f.terms i).partialDeriv p x / (2 * M)| ≤ ε :=
    fun i ↦ monomial_grad_amplified hX hx (f.terms i) hM hε0 hε1 (hbound i)
  choose gs βs hfin hdec zs Us hUs herr using hcomp
  let N : ℕ := Finset.univ.sup (fun i : Fin K ↦ @Fintype.card (βs i) (hfin i)) + 1
  have hN : 0 < N := Nat.succ_pos _
  have halign : ∀ i : Fin K,
      ∃ U' : Matrix (Fin N × (Fin q → Bool)) (Fin N × (Fin q → Bool)) ℂ,
        IsExactBlockEncoding (⟨0, hN⟩ : Fin N) (Matrix.diagonal fun p ↦ (gs i p : ℂ)) U' := by
    intro i
    have hle : @Fintype.card (βs i) (hfin i) ≤ N :=
      Nat.le_succ_of_le (Finset.le_sup (f := fun j ↦ @Fintype.card (βs j) (hfin j))
        (Finset.mem_univ i))
    exact @exists_fin_ancilla_exact (βs i) (Fin q → Bool) (hfin i) (hdec i) _ _
      (zs i) _ (Us i) (hUs i) N hN hle
  choose Us' hUs' using halign
  have hlcu := lemma_sumencoding_exact hK (σ := fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp) hUs'
  let g_avg : (Fin q → Bool) → ℝ := fun p ↦ (∑ i : Fin K, gs i p) / (K : ℝ)
  have hdiag : ((K : ℂ)⁻¹) • ∑ i : Fin K, (1 : ℂ) • Matrix.diagonal (fun p ↦ (gs i p : ℂ)) =
      Matrix.diagonal (fun p ↦ (g_avg p : ℂ)) := by
    ext r c
    simp only [Matrix.smul_apply, Matrix.sum_apply, one_smul, smul_eq_mul,
      Matrix.diagonal_apply, g_avg]
    by_cases hrc : r = c
    · subst hrc
      simp only [ite_true]
      push_cast; ring
    · simp [hrc]
  rw [hdiag] at hlcu
  have hg_err : ∀ p, |g_avg p - f.grad x p / (2 * M * (K : ℝ))| ≤ ε := by
    intro p
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hdiff : g_avg p - f.grad x p / (2 * M * (K : ℝ)) =
        (∑ i : Fin K, (gs i p - (f.terms i).partialDeriv p x / (2 * M))) / (K : ℝ) := by
      dsimp only [g_avg, MonomialSum.grad, MonomialSum.partialDeriv]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      field_simp [hKR.ne', hM.ne']
    rw [hdiff, abs_div, abs_of_pos hKR]
    calc
      |∑ i : Fin K, (gs i p - (f.terms i).partialDeriv p x / (2 * M))| / (K : ℝ)
        ≤ (∑ i : Fin K, |gs i p - (f.terms i).partialDeriv p x / (2 * M)|) / (K : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hKR.le
      _ ≤ (∑ _i : Fin K, ε) / (K : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ herr i p) hKR.le
      _ = ε := by simp [Finset.sum_const, nsmul_eq_mul, hKR.ne']
  refine ⟨g_avg, Fin K × Fin N, inferInstance, inferInstance, (⟨0, hK⟩, ⟨0, hN⟩),
    lcuBlockEncoding (fun _ ↦ 1) Us', hlcu, hg_err, hlcu.unitary, ?_⟩
  simp only [Complex.ofReal_one, one_smul]
  rw [hlcu.block_eq]
  have hsub : Matrix.diagonal (fun p ↦ (((f.grad x p / (2 * M * (K : ℝ)) : ℝ)) : ℂ)) -
      Matrix.diagonal (fun p ↦ (g_avg p : ℂ)) =
      Matrix.diagonal (fun p ↦ (((f.grad x p / (2 * M * (K : ℝ)) - g_avg p : ℝ)) : ℂ)) := by
    ext r c; by_cases hrc : r = c <;> simp [hrc]
  rw [hsub]
  refine l2_opNorm_diagonal_le hε0.le fun p ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact hg_err p

/-- Extracting the `r`-th entry of `U |z⟩` via `Matrix.toEuclideanCLM`. -/
theorem toEuclideanCLM_ket_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (z r : ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) U (ket z)).ofLp r = U r z := by
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, ket_apply]
  rw [Finset.sum_eq_single z]
  · simp
  · intro j _ hj; simp [hj]
  · intro hmem; exact (hmem (Finset.mem_univ z)).elim

/-- Lemma 2 (`lemma: constructiongradient`, `main.tex:450-454`):
Given a `q`-qubit state-preparation unitary `U_prep` preparing a real amplitude vector `x`
(`U_prep |0^q⟩ = ∑_j x_j |j⟩`), constructs an `ε`-approximate (and exact real-diagonal) block
encoding of `(1 / (2 M K)) diag(∇f(x))` under the sharp repaired monomial-derivative bound
`∀ i p, |a_i e_{i,p}| ≤ M`. -/
theorem lemma_constructiongradient {q K : ℕ} (hK : 0 < K)
    {U_prep : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hU_prep : U_prep ∈ unitaryGroup (Fin q → Bool) ℂ)
    {x : (Fin q → Bool) → ℝ}
    (hx_prep : ∀ j, U_prep j (qubitZero q) = (x j : ℂ))
    (f : MonomialSum (Fin q → Bool) (Fin K)) {M ε : ℝ} (hM : 0 < M)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hbound : ∀ i p, |(f.terms i).coeff * ((f.terms i).exp p : ℝ)| ≤ M) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U_g : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
      IsBlockEncoding z 1 ε
        (Matrix.diagonal fun p ↦ (((f.grad x p / (2 * M * (K : ℝ)) : ℝ)) : ℂ)) U_g := by
  have hdiag := lemma_diagonal hU_prep
  have hdiag_x : IsExactBlockEncoding (qubitZero q) (Matrix.diagonal fun r ↦ (x r : ℂ))
      (diagonalBlockEncoding q U_prep) := by
    refine ⟨hdiag.unitary, ?_⟩
    rw [hdiag.block_eq]
    congr 1; ext r; rw [toEuclideanCLM_ket_ofLp, hx_prep]
  have hx_le : ∀ r, |x r| ≤ 1 := by
    intro r
    have hnorm := hdiag_x.norm_le_one
    have h1 : ‖(x r : ℂ)‖ ≤ ‖Matrix.diagonal fun j ↦ (x j : ℂ)‖ := by
      rw [Matrix.l2_opNorm_def]
      have hket : ‖(ket r : EuclideanSpace ℂ (Fin q → Bool))‖ = 1 := norm_ket r
      have hact := ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun j ↦ (x j : ℂ))) (ket r)
      rw [hket, mul_one] at hact
      have heval : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun j ↦ (x j : ℂ))) (ket r)‖ =
          ‖(x r : ℂ)‖ := by
        have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun j ↦ (x j : ℂ)))
            (ket r)‖ ^ 2 = ‖(x r : ℂ)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single r]
          · simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, ket_apply]
          · intro j _ hj
            simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, ket_apply, hj]
          · intro hmem; exact (hmem (Finset.mem_univ r)).elim
        have h0 := norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℂ)
          (Matrix.diagonal fun j ↦ (x j : ℂ))) (ket r))
        have h0' := norm_nonneg (x r : ℂ)
        nlinarith
      exact heval.symm.trans_le hact
    have hxr : ‖(x r : ℂ)‖ = |x r| := by rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  rcases lemma_constructiongradient_of_diag hK hdiag_x hx_le f hM hε0 hε1 hbound with
    ⟨_, β, _, _, z, U_g, _, _, hbe⟩
  exact ⟨β, inferInstance, inferInstance, z, U_g, hbe⟩

/-- Exact classical gradient descent recursion `x_{t+1} = x_t - η ∇f(x_t)` (`eqn: 1`). -/
def gdIter {ι : Type*} (g : (ι → ℝ) → (ι → ℝ)) (η : ℝ) (x₀ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => x₀
  | t + 1 => fun j ↦ gdIter g η x₀ t j - η * g (gdIter g η x₀ t) j

theorem gdIter_zero {ι : Type*} (g : (ι → ℝ) → (ι → ℝ)) (η : ℝ) (x₀ : ι → ℝ) :
    gdIter g η x₀ 0 = x₀ := by
  rfl

theorem gdIter_succ {ι : Type*} (g : (ι → ℝ) → (ι → ℝ)) (η : ℝ) (x₀ : ι → ℝ) (t : ℕ) (j : ι) :
    gdIter g η x₀ (t + 1) j = gdIter g η x₀ t j - η * g (gdIter g η x₀ t) j := by
  rfl

/-- One step of Method 2 (`method: quantumgradientdescent`, `main.tex:474-521`):
from an exact real-diagonal block encoding of `diag(x̃)`, produces an exact real-diagonal block
encoding of `diag(x̃')` approximating `x̃ - (1 / (2 M K)) ∇f(x̃)` entrywise to accuracy `ε`. -/
theorem method_quantumgradientdescent_step {α : Type*} [Fintype α] [DecidableEq α] {q K : ℕ}
    (hK : 0 < K) {z₀ : α} {x : (Fin q → Bool) → ℝ}
    {U_X : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ}
    (hX : IsExactBlockEncoding z₀ (Matrix.diagonal fun r ↦ (x r : ℂ)) U_X)
    (hx : ∀ r, |x r| ≤ 1)
    (f : MonomialSum (Fin q → Bool) (Fin K)) {M ε : ℝ} (hM : 0 < M)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hbound : ∀ i p, |(f.terms i).coeff * ((f.terms i).exp p : ℝ)| ≤ M)
    (hnext_le : ∀ p, |x p - f.grad x p / (2 * M * (K : ℝ))| ≤ 5 / 8) :
    ∃ (x_next : (Fin q → Bool) → ℝ)
      (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U_next : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
      IsExactBlockEncoding z (Matrix.diagonal fun p ↦ (x_next p : ℂ)) U_next ∧
      ∀ p, |x_next p - (x p - f.grad x p / (2 * M * (K : ℝ)))| ≤ ε := by
  set ε₁ : ℝ := min (ε / 2) (1 / 8)
  have hε₁0 : 0 < ε₁ := lt_min (by linarith) (by norm_num)
  have hε₁1 : ε₁ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  rcases lemma_constructiongradient_of_diag hK hX hx f hM hε₁0 hε₁1 hbound with
    ⟨g, βg, _, _, zg, U_g, hU_g, hg_err, _⟩
  let N : ℕ := max (Fintype.card α) (Fintype.card βg) + 1
  have hN : 0 < N := Nat.succ_pos _
  rcases exists_fin_ancilla_exact hX hN (Nat.le_succ_of_le (le_max_left _ _)) with ⟨U_X', hU_X'⟩
  rcases exists_fin_ancilla_exact hU_g hN (Nat.le_succ_of_le (le_max_right _ _)) with ⟨U_g', hU_g'⟩
  let U_hd := halfDiffBlockEncoding U_X' U_g'
  have hU_hd : IsExactBlockEncoding ((⟨0, by decide⟩ : Fin 2), (⟨0, hN⟩ : Fin N))
      (Matrix.diagonal fun p ↦ ((((x p - g p) / 2 : ℝ)) : ℂ)) U_hd := by
    refine ⟨halfDiffBlockEncoding_mem_unitaryGroup hU_X'.unitary hU_g'.unitary, ?_⟩
    rw [topLeftBlock_halfDiffBlockEncoding, hU_X'.block_eq, hU_g'.block_eq]
    ext r c
    by_cases hrc : r = c
    · subst hrc
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, ite_true, smul_eq_mul]
      push_cast; ring
    · simp [hrc]
  have hhd_le : ∀ p, |(x p - g p) / 2| ≤ (1 - 1 / 4) / 2 := by
    intro p
    have htri : |x p - g p| ≤ |x p - f.grad x p / (2 * M * (K : ℝ))| +
        |g p - f.grad x p / (2 * M * (K : ℝ))| := by
      have heq : x p - g p = (x p - f.grad x p / (2 * M * (K : ℝ))) -
          (g p - f.grad x p / (2 * M * (K : ℝ))) := by ring
      rw [heq]; exact abs_sub _ _
    have h1 : |x p - g p| ≤ 3 / 4 := by
      have h2 := hnext_le p
      have h3 := (hg_err p).trans (min_le_right _ _)
      linarith
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  rcases blockEncoding_amplify_diagonal hU_hd (γ := 2) (δ := 1 / 4) (ε := ε / 2)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) hhd_le with
    ⟨x_next, U_amp, hU_amp, _, hamp_err, _⟩
  refine ⟨x_next, Bool × (Fin 2 × Fin N), inferInstance, inferInstance,
    (false, (⟨0, by decide⟩, ⟨0, hN⟩)), U_amp, hU_amp, fun p ↦ ?_⟩
  have h2mul : (2 : ℝ) * ((x p - g p) / 2) = x p - g p := by ring
  have h1 := hamp_err p
  rw [h2mul] at h1
  have h2 := (hg_err p).trans (min_le_left _ _)
  have htri : |x_next p - (x p - f.grad x p / (2 * M * (K : ℝ)))| ≤
      |x_next p - (x p - g p)| + |g p - f.grad x p / (2 * M * (K : ℝ))| := by
    have heq : x_next p - (x p - f.grad x p / (2 * M * (K : ℝ))) =
        (x_next p - (x p - g p)) - (g p - f.grad x p / (2 * M * (K : ℝ))) := by ring
    rw [heq]; exact abs_sub _ _
  linarith

/-- Method 2 (`method: quantumgradientdescent`, `main.tex:461-530`):
Starting from a `q`-qubit state-preparation unitary `U_0` encoding `x₀` (`U_0 |0^q⟩ = ∑ x_{0,j}|j⟩`)
and setting hyperparameter `η = 1 / (2 M K)`, after `T` iterations produces an `ε`-approximate
(and exact real-diagonal) block encoding of `diag(x_T)`, provided the exact gradient descent
trajectory stays inside `[-1/2, 1/2]^n` for all `t ≤ T` and `∀ i p, |a_i e_{i,p}| ≤ M`. -/
theorem method_quantumgradientdescent {q K : ℕ} (hK : 0 < K)
    {U₀ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hU₀ : U₀ ∈ unitaryGroup (Fin q → Bool) ℂ)
    {x₀ : (Fin q → Bool) → ℝ}
    (hx₀_prep : ∀ j, U₀ j (qubitZero q) = (x₀ j : ℂ))
    (f : MonomialSum (Fin q → Bool) (Fin K)) {M : ℝ} (hM : 0 < M)
    (hbound : ∀ i p, |(f.terms i).coeff * ((f.terms i).exp p : ℝ)| ≤ M)
    (T : ℕ)
    (htrajectory : ∀ t ≤ T, ∀ p, |gdIter f.grad (1 / (2 * M * (K : ℝ))) x₀ t p| ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U_T : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
      IsBlockEncoding z 1 ε
        (Matrix.diagonal fun p ↦ ((gdIter f.grad (1 / (2 * M * (K : ℝ))) x₀ T p : ℝ) : ℂ)) U_T := by
  set η : ℝ := 1 / (2 * M * (K : ℝ))
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hη_pos : 0 < η := by positivity
  set L : ℝ := f.gradLipConst
  have hL_nonneg : 0 ≤ L := f.gradLipConst_nonneg
  set r : ℝ := 1 + η * L
  have hr_ge1 : 1 ≤ r := by
    have : 0 ≤ η * L := mul_nonneg hη_pos.le hL_nonneg
    dsimp only [r]; linarith
  set ε_goal : ℝ := min ε (1 / 8)
  have hε_goal_pos : 0 < ε_goal := lt_min hε0 (by norm_num)
  set ε_step : ℝ := ε_goal / (2 * ((T + 1 : ℕ) : ℝ) * r ^ T)
  have hrT_pos : 0 < r ^ T := pow_pos (by linarith) T
  have hε_step_pos : 0 < ε_step := by positivity
  have hε_step_lt : ε_step < 1 / 2 := by
    have h1 : ε_goal ≤ 1 / 8 := min_le_right _ _
    have h2 : (2 : ℝ) ≤ 2 * ((T + 1 : ℕ) : ℝ) * r ^ T := by
      have hT1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hr1 : (1 : ℝ) ≤ r ^ T := one_le_pow₀ hr_ge1
      nlinarith
    have hden : 0 < 2 * ((T + 1 : ℕ) : ℝ) * r ^ T := by linarith
    dsimp only [ε_step]
    rw [div_lt_iff₀ hden]
    linarith
  -- Induct on `t ≤ T` maintaining exact real-diagonal encoding with drift `≤ t * r^t * ε_step`.
  have hind : ∀ t : ℕ, t ≤ T →
      ∃ (x_t : (Fin q → Bool) → ℝ)
        (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
        (U_t : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
        IsExactBlockEncoding z (Matrix.diagonal fun p ↦ (x_t p : ℂ)) U_t ∧
        ∀ p, |x_t p - gdIter f.grad η x₀ t p| ≤ (t : ℝ) * r ^ t * ε_step := by
    intro t
    induction t with
    | zero =>
      intro _
      have hdiag := lemma_diagonal hU₀
      refine ⟨x₀, Fin q → Bool, inferInstance, inferInstance, qubitZero q,
        diagonalBlockEncoding q U₀, ⟨hdiag.unitary, ?_⟩, fun p ↦ by simp [gdIter]⟩
      rw [hdiag.block_eq]
      congr 1; ext p; rw [toEuclideanCLM_ket_ofLp, hx₀_prep]
    | succ t ih =>
      intro ht1
      rcases ih (Nat.le_of_succ_le ht1) with ⟨x_t, β, _, _, z, U_t, hU_t, hdrift⟩
      have hdrift_le_eighth : (t : ℝ) * r ^ t * ε_step ≤ 1 / 16 := by
        have ht_le : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by norm_cast; omega
        have hrt_le : r ^ t ≤ r ^ T := pow_le_pow_right₀ hr_ge1 (Nat.le_of_succ_le ht1)
        have hden : 0 < 2 * ((T + 1 : ℕ) : ℝ) * r ^ T := by positivity
        have hprod_le : (t : ℝ) * r ^ t ≤ ((T + 1 : ℕ) : ℝ) * r ^ T :=
          mul_le_mul ht_le hrt_le (pow_nonneg (by linarith) t) (by positivity)
        have h1 : (t : ℝ) * r ^ t * ε_step ≤ ε_goal / 2 := by
          dsimp only [ε_step]
          have heq : (t : ℝ) * r ^ t * (ε_goal / (2 * ((T + 1 : ℕ) : ℝ) * r ^ T)) =
              ((t : ℝ) * r ^ t / (((T + 1 : ℕ) : ℝ) * r ^ T)) * (ε_goal / 2) := by
            field_simp [hden.ne']
          rw [heq]
          have hfrac : (t : ℝ) * r ^ t / (((T + 1 : ℕ) : ℝ) * r ^ T) ≤ 1 :=
            (div_le_one (by positivity)).mpr hprod_le
          nlinarith
        have h2 : ε_goal ≤ 1 / 8 := min_le_right _ _
        linarith
      have hxt_le1 : ∀ p, |x_t p| ≤ 1 := by
        intro p
        have h1 := htrajectory t (Nat.le_of_succ_le ht1) p
        have h2 := (hdrift p).trans hdrift_le_eighth
        have htri : |x_t p| ≤ |gdIter f.grad η x₀ t p| + |x_t p - gdIter f.grad η x₀ t p| := by
          have := abs_add_le (gdIter f.grad η x₀ t p) (x_t p - gdIter f.grad η x₀ t p)
          simpa using this
        linarith
      have hx_exact_le1 : ∀ p, |gdIter f.grad η x₀ t p| ≤ 1 := fun p ↦
        (htrajectory t (Nat.le_of_succ_le ht1) p).trans (by norm_num)
      have hlip_step : ∀ p,
          |(x_t p - η * f.grad x_t p) - gdIter f.grad η x₀ (t + 1) p| ≤
            r * ((t : ℝ) * r ^ t * ε_step) := by
        intro p
        have hrec : gdIter f.grad η x₀ (t + 1) p =
            gdIter f.grad η x₀ t p - η * f.grad (gdIter f.grad η x₀ t) p := rfl
        rw [hrec]
        have hsplit : (x_t p - η * f.grad x_t p) -
            (gdIter f.grad η x₀ t p - η * f.grad (gdIter f.grad η x₀ t) p) =
            (x_t p - gdIter f.grad η x₀ t p) -
            η * (f.grad x_t p - f.grad (gdIter f.grad η x₀ t) p) := by ring
        rw [hsplit]
        have hgr := f.abs_grad_sub_le hxt_le1 hx_exact_le1
          (by positivity : 0 ≤ (t : ℝ) * r ^ t * ε_step) hdrift p
        calc
          |(x_t p - gdIter f.grad η x₀ t p) -
              η * (f.grad x_t p - f.grad (gdIter f.grad η x₀ t) p)|
            ≤ |x_t p - gdIter f.grad η x₀ t p| +
                |η * (f.grad x_t p - f.grad (gdIter f.grad η x₀ t) p)| := abs_sub _ _
          _ = |x_t p - gdIter f.grad η x₀ t p| +
                η * |f.grad x_t p - f.grad (gdIter f.grad η x₀ t) p| := by
              rw [abs_mul, abs_of_pos hη_pos]
          _ ≤ (t : ℝ) * r ^ t * ε_step + η * (L * ((t : ℝ) * r ^ t * ε_step)) :=
              add_le_add (hdrift p) (mul_le_mul_of_nonneg_left hgr hη_pos.le)
          _ = r * ((t : ℝ) * r ^ t * ε_step) := by dsimp only [r]; ring
      have hnext_bound : ∀ p, |x_t p - f.grad x_t p / (2 * M * (K : ℝ))| ≤ 5 / 8 := by
        intro p
        have hdiv : f.grad x_t p / (2 * M * (K : ℝ)) = η * f.grad x_t p := by
          dsimp only [η]; ring
        rw [hdiv]
        have htri : |x_t p - η * f.grad x_t p| ≤ |gdIter f.grad η x₀ (t + 1) p| +
            |(x_t p - η * f.grad x_t p) - gdIter f.grad η x₀ (t + 1) p| := by
          have := abs_add_le (gdIter f.grad η x₀ (t + 1) p)
            ((x_t p - η * f.grad x_t p) - gdIter f.grad η x₀ (t + 1) p)
          simpa using this
        have htr := htrajectory (t + 1) ht1 p
        have hrt1 : r * ((t : ℝ) * r ^ t * ε_step) ≤ 1 / 8 := by
          have ht_le : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by norm_cast; omega
          have hrt_le : r ^ (t + 1) ≤ r ^ T := pow_le_pow_right₀ hr_ge1 ht1
          have hden : 0 < 2 * ((T + 1 : ℕ) : ℝ) * r ^ T := by positivity
          have heq : r * ((t : ℝ) * r ^ t * ε_step) =
              ((t : ℝ) * r ^ (t + 1) / (((T + 1 : ℕ) : ℝ) * r ^ T)) * (ε_goal / 2) := by
            dsimp only [ε_step]; rw [pow_succ]; field_simp [hden.ne']
          rw [heq]
          have hprod_le : (t : ℝ) * r ^ (t + 1) ≤ ((T + 1 : ℕ) : ℝ) * r ^ T :=
            mul_le_mul ht_le hrt_le (pow_nonneg (by linarith) _) (by positivity)
          have hfrac : (t : ℝ) * r ^ (t + 1) / (((T + 1 : ℕ) : ℝ) * r ^ T) ≤ 1 :=
            (div_le_one (by positivity)).mpr hprod_le
          have hgoal : ε_goal ≤ 1 / 8 := min_le_right _ _
          nlinarith
        linarith [hlip_step p]
      rcases method_quantumgradientdescent_step hK hU_t hxt_le1 f hM hε_step_pos hε_step_lt
        hbound hnext_bound with ⟨x_next, β', _, _, z', U_next, hU_next, hstep_err⟩
      refine ⟨x_next, β', inferInstance, inferInstance, z', U_next, hU_next, fun p ↦ ?_⟩
      have hdiv : f.grad x_t p / (2 * M * (K : ℝ)) = η * f.grad x_t p := by
        dsimp only [η]; ring
      have hse := hstep_err p
      rw [hdiv] at hse
      have htri : |x_next p - gdIter f.grad η x₀ (t + 1) p| ≤
          |x_next p - (x_t p - η * f.grad x_t p)| +
          |(x_t p - η * f.grad x_t p) - gdIter f.grad η x₀ (t + 1) p| := by
        have := abs_add_le (x_next p - (x_t p - η * f.grad x_t p))
          ((x_t p - η * f.grad x_t p) - gdIter f.grad η x₀ (t + 1) p)
        simpa using this
      have h1_le_rt : 1 ≤ r ^ (t + 1) := one_le_pow₀ hr_ge1
      calc
        |x_next p - gdIter f.grad η x₀ (t + 1) p|
          ≤ ε_step + r * ((t : ℝ) * r ^ t * ε_step) := htri.trans (add_le_add hse (hlip_step p))
        _ = ε_step + (t : ℝ) * r ^ (t + 1) * ε_step := by rw [pow_succ]; ring
        _ ≤ r ^ (t + 1) * ε_step + (t : ℝ) * r ^ (t + 1) * ε_step := by
            nlinarith [hε_step_pos]
        _ = ((t + 1 : ℕ) : ℝ) * r ^ (t + 1) * ε_step := by push_cast; ring
  rcases hind T le_rfl with ⟨x_T, β, _, _, z, U_T, hU_T, hdrift_T⟩
  have hfinal_err : ∀ p, |x_T p - gdIter f.grad η x₀ T p| ≤ ε := by
    intro p
    have h1 := hdrift_T p
    have hT_lt : (T : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hden : 0 < 2 * ((T + 1 : ℕ) : ℝ) * r ^ T := by positivity
    have h2 : (T : ℝ) * r ^ T * ε_step ≤ ε_goal / 2 := by
      dsimp only [ε_step]
      have heq : (T : ℝ) * r ^ T * (ε_goal / (2 * ((T + 1 : ℕ) : ℝ) * r ^ T)) =
          ((T : ℝ) / ((T + 1 : ℕ) : ℝ)) * (ε_goal / 2) := by
        field_simp [hden.ne', hrT_pos.ne']
      rw [heq]
      have hfrac : (T : ℝ) / ((T + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr hT_lt
      nlinarith
    have h3 : ε_goal ≤ ε := min_le_left _ _
    linarith
  refine ⟨β, inferInstance, inferInstance, z, U_T, hU_T.unitary, ?_⟩
  simp only [Complex.ofReal_one, one_smul]
  rw [hU_T.block_eq]
  have hsub : Matrix.diagonal (fun p ↦ ((gdIter f.grad η x₀ T p : ℝ) : ℂ)) -
      Matrix.diagonal (fun p ↦ (x_T p : ℂ)) =
      Matrix.diagonal (fun p ↦ (((gdIter f.grad η x₀ T p - x_T p : ℝ)) : ℂ)) := by
    ext r c; by_cases hrc : r = c <;> simp [hrc]
  rw [hsub]
  refine l2_opNorm_diagonal_le hε0.le fun p ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact hfinal_err p

end GenericQGDAlgorithms

end

end Papers.arxiv_2412_18309
