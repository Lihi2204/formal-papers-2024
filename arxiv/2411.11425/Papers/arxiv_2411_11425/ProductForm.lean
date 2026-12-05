module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Frank Redig and Berend van Tol,
"Non-equilibrium steady states with a spatial Markov structure", arXiv:2411.11425 (v1),
https://arxiv.org/abs/2411.11425. Original paper copyright (c) 2025 Frank Redig and
Berend van Tol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2411_11425/README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2411_11425.SliceFubini

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.TFAE

/-!
# Product Form and Marginal Symmetry for Two-Sided Markov Families

This module formalizes Subsections 2.1–2.2 (lines 281–414) of Frank Redig and Berend van Tol,
*"Non-equilibrium steady states with a spatial Markov structure"* (`arXiv:2411.11425v1`), under
standard Lean axioms:

* **Proposition 2.4** (`IsSiteDensityFamily.hasTwoSidedMarkovEq_tfae`, `isTwoSidedMarkov_tfae`):
  equivalence of `HasTwoSidedMarkovEq`, `HasEndMarkovEq`, and `HasProductForm`.
* **Remark 2.5** (`extendSiteDensity`, `IsSiteDensityFamily.isSiteDensityFamily_extendSiteDensity`,
  `extendSiteDensity_endMarkov`, `extendSiteDensity_productForm`): one-step construction of a
  level-`(m + 1)` Markov density from compatible left and right endpoint marginals.
* **Proposition 2.6** (`IsSiteDensityFamily.siteMarginal_symm`): marginal reversal symmetry
  $\Lambda^{n,j}_{a,b}(\theta) = \Lambda^{n,n-j+1}_{b,a}(\theta)$ for symmetric families.

## Source correspondence & notes

* Proposition 2.4 (`\label{prop:characterization_prod}`, `main.tex`, lines 290–371):
  `HasEndMarkovEq`, `HasProductForm`,
  `IsSiteDensityFamily.hasTwoSidedMarkovEq_tfae`, `isTwoSidedMarkov_tfae`. Item 1 of
  Proposition 2.4 cites Definition 2.1 (`IsTwoSidedMarkov`, including $\mathrm{supp}(\Lambda^1) =
  I_{a,b}$), whereas items 2–3 constrain only the factorization equations (see `README.md`,
  `## Formalization Notes`); both the factorization TFAE and the full `IsTwoSidedMarkov` TFAE
  are proved below.
* Remark 2.5 (`\label{rmk:construction}`, lines 373–391): `extendSiteDensity`,
  `extendSiteDensity_endMarkov`, `extendSiteDensity_productForm`.
* Proposition 2.6 (`\label{prop:relation_marginals}`, lines 397–413):
  `IsSiteDensityFamily.siteMarginal_symm`.
-/

public section

namespace Papers.arxiv_2411_11425

open MeasureTheory

/-! ### Private interval, product-splitting, and tuple helpers -/

private lemma pos_of_mem_uIoo {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.uIoo a b) :
    0 < x := lt_trans (lt_min ha hb) hx.1

private lemma ne_left_of_mem_uIoo {a b x : ℝ} (hx : x ∈ Set.uIoo a b) : a ≠ x :=
  fun h ↦ Set.left_notMem_uIoo (h ▸ hx)

private lemma ne_right_of_mem_uIoo {a b x : ℝ} (hx : x ∈ Set.uIoo a b) : x ≠ b :=
  fun h ↦ Set.right_notMem_uIoo (h ▸ hx)

private lemma uIoo_left_subset_of_mem_uIoo {a b x : ℝ} (hx : x ∈ Set.uIoo a b) :
    Set.uIoo a x ⊆ Set.uIoo a b :=
  Set.Ioo_subset_Ioo (le_inf inf_le_left hx.1.le) (sup_le le_sup_left hx.2.le)

private lemma uIoo_right_subset_of_mem_uIoo {a b x : ℝ} (hx : x ∈ Set.uIoo a b) :
    Set.uIoo x b ⊆ Set.uIoo a b :=
  Set.Ioo_subset_Ioo (le_inf hx.1.le inf_le_right) (sup_le hx.2.le le_sup_right)

private lemma exists_suffixTuple_notMem_uIoo {k : ℕ} {a b : ℝ} {θ : Fin (k + 1) → ℝ}
    (h0 : θ ⟨0, Nat.zero_lt_succ k⟩ ∈ Set.uIoo a b) (hθ : ∃ i, θ i ∉ Set.uIoo a b) :
    ∃ s, suffixTuple ⟨0, Nat.zero_lt_succ k⟩ θ s ∉ Set.uIoo (θ ⟨0, Nat.zero_lt_succ k⟩) b := by
  obtain ⟨i, hi⟩ := hθ
  have h0_eq : (0 : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext (Fin.val_zero (k + 1))
  obtain ⟨s, rfl⟩ := Fin.eq_succ_of_ne_zero (i := i) (fun h ↦ hi (by rw [h, h0_eq]; exact h0))
  refine ⟨s, fun hm ↦ hi (uIoo_right_subset_of_mem_uIoo h0 ?_)⟩
  have heq : suffixTuple ⟨0, Nat.zero_lt_succ k⟩ θ s = θ s.succ := by
    rw [suffixTuple_apply]; congr 1; ext; dsimp; omega
  rwa [← heq]

private lemma exists_prefixTuple_notMem_uIoo {k : ℕ} {a b : ℝ} {θ : Fin (k + 1) → ℝ}
    (hl : θ (Fin.last k) ∈ Set.uIoo a b) (hθ : ∃ i, θ i ∉ Set.uIoo a b) :
    ∃ s, prefixTuple (Fin.last k) θ s ∉ Set.uIoo a (θ (Fin.last k)) := by
  obtain ⟨i, hi⟩ := hθ
  have hi_lt : i.val < k := by
    have := Fin.val_ne_of_ne (fun h : i = Fin.last k ↦ hi (h ▸ hl))
    simp only [Fin.val_last] at this; omega
  exact ⟨⟨i.val, hi_lt⟩, fun hm ↦ hi (uIoo_left_subset_of_mem_uIoo hl (by simpa using hm))⟩

private lemma apply_eq_one_of_eq_zero {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (k : ℕ) (hk : k = 0) (a b : ℝ) (θ : Fin k → ℝ) :
    Λ k a b θ = 1 := by subst hk; exact hΛ.zero_apply a b θ

private lemma integral_fin_zero_const {k : ℕ} (hk : k = 0) (c : ℝ) :
    (∫ _ : Fin k → ℝ, c) = c := by
  subst hk; simp [measureReal_def, volume_pi, Measure.pi_empty_univ]

private lemma siteMarginal_congr_idx (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) {j₁ : Fin m₁} {j₂ : Fin m₂} (hj : j₁.val = j₂.val)
    {a₁ a₂ b₁ b₂ x₁ x₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hx : x₁ = x₂) :
    siteMarginal Λ m₁ j₁ a₁ b₁ x₁ = siteMarginal Λ m₂ j₂ a₂ b₂ x₂ := by
  subst hm ha hb hx; obtain rfl : j₁ = j₂ := Fin.ext hj; rfl

private lemma prod_fin_split {n : ℕ} (p q : ℕ) (hpq : p + q = n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      (∏ i : Fin p, f ⟨i.val, by omega⟩) * (∏ i : Fin q, f ⟨p + i.val, by omega⟩) := by
  subst hpq; rw [Fin.prod_univ_add]; rfl

private def joinTuple {n : ℕ} (j : Fin n) (x : ℝ)
    (pre : Fin j.val → ℝ) (suf : Fin (n - 1 - j.val) → ℝ) : Fin n → ℝ :=
  fun k ↦ if hlt : k.val < j.val then pre ⟨k.val, hlt⟩
    else if _ : k.val = j.val then x
    else suf ⟨k.val - (j.val + 1), by have := k.isLt; omega⟩

private lemma joinTuple_self {n : ℕ} (j : Fin n) (x : ℝ)
    (pre : Fin j.val → ℝ) (suf : Fin (n - 1 - j.val) → ℝ) :
    joinTuple j x pre suf j = x := by simp [joinTuple]

private lemma prefixTuple_joinTuple {n : ℕ} (j : Fin n) (x : ℝ)
    (pre : Fin j.val → ℝ) (suf : Fin (n - 1 - j.val) → ℝ) :
    prefixTuple j (joinTuple j x pre suf) = pre := by ext i; simp [joinTuple, i.isLt]

private lemma suffixTuple_joinTuple {n : ℕ} (j : Fin n) (x : ℝ)
    (pre : Fin j.val → ℝ) (suf : Fin (n - 1 - j.val) → ℝ) :
    suffixTuple j (joinTuple j x pre suf) = suf := by
  ext i
  simp [joinTuple, show ¬ j.val + 1 + i.val < j.val by omega,
    show j.val + 1 + i.val ≠ j.val by omega, show j.val + 1 + i.val - (j.val + 1) = i.val by omega]

/-! ### Endpoint spatial Markov property -/

/-- Multiplicative endpoint spatial Markov property: for every `n ≥ 1`, distinct `a, b > 0`, and
`θ ∈ (Set.uIoo a b)^n`, `Λ n a b θ` factors at both sites `n - 1` and `0`. -/
def HasEndMarkovEq (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n (hn : 1 ≤ n) {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
    (∀ i, θ i ∈ Set.uIoo a b) →
      Λ n a b θ = siteMarginal Λ n ⟨n - 1, by omega⟩ a b (θ ⟨n - 1, by omega⟩) *
        Λ (n - 1) a (θ ⟨n - 1, by omega⟩) (prefixTuple ⟨n - 1, by omega⟩ θ) ∧
      Λ n a b θ = siteMarginal Λ n ⟨0, by omega⟩ a b (θ ⟨0, by omega⟩) *
        Λ (n - 1) (θ ⟨0, by omega⟩) b (suffixTuple ⟨0, by omega⟩ θ)

theorem hasEndMarkovEq_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) :
    HasEndMarkovEq Λ = (∀ n (hn : 1 ≤ n) {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) →
        Λ n a b θ = siteMarginal Λ n ⟨n - 1, by omega⟩ a b (θ ⟨n - 1, by omega⟩) *
          Λ (n - 1) a (θ ⟨n - 1, by omega⟩) (prefixTuple ⟨n - 1, by omega⟩ θ) ∧
        Λ n a b θ = siteMarginal Λ n ⟨0, by omega⟩ a b (θ ⟨0, by omega⟩) *
          Λ (n - 1) (θ ⟨0, by omega⟩) b (suffixTuple ⟨0, by omega⟩ θ)) := by rfl

theorem hasEndMarkovEq_iff {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} :
    HasEndMarkovEq Λ ↔ ∀ n (hn : 1 ≤ n) {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) →
        Λ n a b θ = siteMarginal Λ n ⟨n - 1, by omega⟩ a b (θ ⟨n - 1, by omega⟩) *
          Λ (n - 1) a (θ ⟨n - 1, by omega⟩) (prefixTuple ⟨n - 1, by omega⟩ θ) ∧
        Λ n a b θ = siteMarginal Λ n ⟨0, by omega⟩ a b (θ ⟨0, by omega⟩) *
          Λ (n - 1) (θ ⟨0, by omega⟩) b (suffixTuple ⟨0, by omega⟩ θ) := Iff.rfl

/-- Right-endpoint factorization from `HasEndMarkovEq`. -/
theorem HasEndMarkovEq.apply_last {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} (hE : HasEndMarkovEq Λ)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ Set.uIoo a b) :
    Λ n a b θ = siteMarginal Λ n ⟨n - 1, by omega⟩ a b (θ ⟨n - 1, by omega⟩) *
      Λ (n - 1) a (θ ⟨n - 1, by omega⟩) (prefixTuple ⟨n - 1, by omega⟩ θ) :=
  (hE n hn ha hb hab θ hθ).1

/-- Left-endpoint factorization from `HasEndMarkovEq`. -/
theorem HasEndMarkovEq.apply_first {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} (hE : HasEndMarkovEq Λ)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ Set.uIoo a b) :
    Λ n a b θ = siteMarginal Λ n ⟨0, by omega⟩ a b (θ ⟨0, by omega⟩) *
      Λ (n - 1) (θ ⟨0, by omega⟩) b (suffixTuple ⟨0, by omega⟩ θ) :=
  (hE n hn ha hb hab θ hθ).2

/-- Conditional-density form of the right-endpoint Markov equation on the marginal support. -/
theorem HasEndMarkovEq.condDensity_last_eq {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hE : HasEndMarkovEq Λ) {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ Set.uIoo a b)
    (hsupp : θ ⟨n - 1, by omega⟩ ∈ Function.support (siteMarginal Λ n ⟨n - 1, by omega⟩ a b)) :
    condDensity Λ n ⟨n - 1, by omega⟩ a b θ =
      Λ (n - 1) a (θ ⟨n - 1, by omega⟩) (prefixTuple ⟨n - 1, by omega⟩ θ) := by
  rw [condDensity_def, hE.apply_last hn ha hb hab hθ]
  exact mul_div_cancel_left₀ _ (Function.mem_support.mp hsupp)

/-- Conditional-density form of the left-endpoint Markov equation on the marginal support. -/
theorem HasEndMarkovEq.condDensity_first_eq {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hE : HasEndMarkovEq Λ) {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ Set.uIoo a b)
    (hsupp : θ ⟨0, by omega⟩ ∈ Function.support (siteMarginal Λ n ⟨0, by omega⟩ a b)) :
    condDensity Λ n ⟨0, by omega⟩ a b θ =
      Λ (n - 1) (θ ⟨0, by omega⟩) b (suffixTuple ⟨0, by omega⟩ θ) := by
  rw [condDensity_def, hE.apply_first hn ha hb hab hθ]
  exact mul_div_cancel_left₀ _ (Function.mem_support.mp hsupp)

/-! ### Left and right marginal product forms -/

/-- Left marginal product representation $\prod_{i=0}^{n-1} \Lambda^{n-i,1}_{\theta_i, b}
(\theta_{i+1})$ with boundary convention $\theta_0 := a$. -/
noncomputable def leftMarginalProd (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (n : ℕ) (a b : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, siteMarginal Λ (n - i.val) ⟨0, by omega⟩
    (if _ : i.val = 0 then a else θ ⟨i.val - 1, by omega⟩) b (θ i)

theorem leftMarginalProd_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (n : ℕ) (a b : ℝ) (θ : Fin n → ℝ) :
    leftMarginalProd Λ n a b θ = ∏ i : Fin n, siteMarginal Λ (n - i.val) ⟨0, by omega⟩
      (if _ : i.val = 0 then a else θ ⟨i.val - 1, by omega⟩) b (θ i) := by rfl

@[simp] theorem leftMarginalProd_zero (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (a b : ℝ) (θ : Fin 0 → ℝ) : leftMarginalProd Λ 0 a b θ = 1 := by simp [leftMarginalProd]

theorem leftMarginalProd_one (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (θ : Fin 1 → ℝ) :
    leftMarginalProd Λ 1 a b θ = siteMarginal Λ 1 0 a b (θ 0) := by simp [leftMarginalProd]

/-- Recursive peeling of the first factor from `leftMarginalProd Λ (k + 1) a b θ`. -/
theorem leftMarginalProd_succ (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (k : ℕ) (a b : ℝ) (θ : Fin (k + 1) → ℝ) :
    leftMarginalProd Λ (k + 1) a b θ =
      siteMarginal Λ (k + 1) ⟨0, Nat.zero_lt_succ k⟩ a b (θ ⟨0, Nat.zero_lt_succ k⟩) *
        leftMarginalProd Λ k (θ ⟨0, Nat.zero_lt_succ k⟩) b
          (suffixTuple ⟨0, Nat.zero_lt_succ k⟩ θ) := by
  rw [leftMarginalProd_def, Fin.prod_univ_succ]; congr 1
  rw [leftMarginalProd_def]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  apply siteMarginal_congr_idx Λ <;> try rfl
  · simp only [Fin.val_succ]; omega
  · have hs : i.succ.val ≠ 0 := Fin.val_ne_of_ne (Fin.succ_ne_zero i)
    simp only [hs, ↓reduceDIte]
    by_cases hi : i.val = 0 <;> simp only [hi, ↓reduceDIte, suffixTuple_apply] <;>
      (congr 1; ext; dsimp; omega)
  · rw [suffixTuple_apply]; congr 1; ext; dsimp; omega

/-- Right marginal product representation $\prod_{i=0}^{n-1} \Lambda^{n-i,n-i}_{a,
\theta_{n-i+1}}(\theta_{n-i})$ with boundary convention $\theta_{n+1} := b$. -/
noncomputable def rightMarginalProd (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (n : ℕ) (a b : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, siteMarginal Λ (n - i.val) ⟨n - 1 - i.val, by omega⟩ a
    (if _ : i.val = 0 then b else θ ⟨n - i.val, by omega⟩) (θ ⟨n - 1 - i.val, by omega⟩)

theorem rightMarginalProd_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (n : ℕ) (a b : ℝ) (θ : Fin n → ℝ) :
    rightMarginalProd Λ n a b θ = ∏ i : Fin n,
      siteMarginal Λ (n - i.val) ⟨n - 1 - i.val, by omega⟩ a
        (if _ : i.val = 0 then b else θ ⟨n - i.val, by omega⟩)
        (θ ⟨n - 1 - i.val, by omega⟩) := by rfl

@[simp] theorem rightMarginalProd_zero (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (a b : ℝ) (θ : Fin 0 → ℝ) : rightMarginalProd Λ 0 a b θ = 1 := by simp [rightMarginalProd]

theorem rightMarginalProd_one (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (θ : Fin 1 → ℝ) :
    rightMarginalProd Λ 1 a b θ = siteMarginal Λ 1 0 a b (θ 0) := by simp [rightMarginalProd]

/-- Recursive peeling of the rightmost factor from `rightMarginalProd Λ (k + 1) a b θ`. -/
theorem rightMarginalProd_succ (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (k : ℕ) (a b : ℝ) (θ : Fin (k + 1) → ℝ) :
    rightMarginalProd Λ (k + 1) a b θ =
      siteMarginal Λ (k + 1) (Fin.last k) a b (θ (Fin.last k)) *
        rightMarginalProd Λ k a (θ (Fin.last k)) (prefixTuple (Fin.last k) θ) := by
  rw [rightMarginalProd_def, Fin.prod_univ_succ]; congr 1
  rw [rightMarginalProd_def]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  apply siteMarginal_congr_idx Λ <;> try rfl
  · simp only [Fin.val_succ]; omega
  · dsimp; omega
  · have hs : i.succ.val ≠ 0 := Fin.val_ne_of_ne (Fin.succ_ne_zero i)
    simp only [hs, ↓reduceDIte]
    by_cases hi : i.val = 0 <;> simp only [hi, ↓reduceDIte, prefixTuple_apply] <;>
      (congr 1; ext; dsimp; omega)
  · rw [prefixTuple_apply]; congr 1; ext; dsimp; omega

/-- Dual product-form property: for every `n ≥ 1`, distinct `a, b > 0`, and `θ ∈ (Set.uIoo a b)^n`,
`Λ n a b θ` equals both `leftMarginalProd Λ n a b θ` and `rightMarginalProd Λ n a b θ`. -/
def HasProductForm (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n, 1 ≤ n → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
    (∀ i, θ i ∈ Set.uIoo a b) →
      Λ n a b θ = leftMarginalProd Λ n a b θ ∧ Λ n a b θ = rightMarginalProd Λ n a b θ

theorem hasProductForm_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) :
    HasProductForm Λ = (∀ n, 1 ≤ n → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) →
        Λ n a b θ = leftMarginalProd Λ n a b θ ∧ Λ n a b θ = rightMarginalProd Λ n a b θ) := by
  rfl

theorem hasProductForm_iff {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} :
    HasProductForm Λ ↔ ∀ n, 1 ≤ n → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) →
        Λ n a b θ = leftMarginalProd Λ n a b θ ∧ Λ n a b θ = rightMarginalProd Λ n a b θ := Iff.rfl

/-- Left product representation extracted from `HasProductForm`. -/
theorem HasProductForm.apply_left {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} (hP : HasProductForm Λ)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ Set.uIoo a b) :
    Λ n a b θ = leftMarginalProd Λ n a b θ := (hP n hn ha hb hab θ hθ).1

/-- Right product representation extracted from `HasProductForm`. -/
theorem HasProductForm.apply_right {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} (hP : HasProductForm Λ)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ Set.uIoo a b) :
    Λ n a b θ = rightMarginalProd Λ n a b θ := (hP n hn ha hb hab θ hθ).2

private noncomputable def leftPrefixFactor (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (n : ℕ) (j : Fin n) (a b x : ℝ) (pre : Fin j.val → ℝ) : ℝ :=
  ∏ i : Fin (j.val + 1), siteMarginal Λ (n - i.val) ⟨0, by omega⟩
    (if _ : i.val = 0 then a else pre ⟨i.val - 1, by omega⟩) b
    (if hj : i.val < j.val then pre ⟨i.val, hj⟩ else x)

private lemma leftMarginalProd_split (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    {n : ℕ} (j : Fin n) (a b : ℝ) (θ : Fin n → ℝ) :
    leftMarginalProd Λ n a b θ =
      leftPrefixFactor Λ n j a b (θ j) (prefixTuple j θ) *
        leftMarginalProd Λ (n - 1 - j.val) (θ j) b (suffixTuple j θ) := by
  rw [leftMarginalProd_def, prod_fin_split (j.val + 1) (n - 1 - j.val) (by omega)]; congr 1
  · unfold leftPrefixFactor; refine Finset.prod_congr rfl fun i _ ↦ ?_
    apply siteMarginal_congr_idx Λ <;> try rfl
    · by_cases h0 : i.val = 0 <;> simp [h0, prefixTuple_apply]
    · by_cases hj : i.val < j.val <;> simp only [hj, ↓reduceDIte, prefixTuple_apply]; congr 1
      ext; dsimp; omega
  · rw [leftMarginalProd_def]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    apply siteMarginal_congr_idx Λ <;> try rfl
    · dsimp; omega
    · have hne : j.val + 1 + i.val ≠ 0 := by omega
      dsimp only; simp only [hne, ↓reduceDIte]
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceDIte]; congr 1
      · simp only [h0, ↓reduceDIte, suffixTuple_apply]; congr 1; ext; dsimp; omega
    · rw [suffixTuple_apply]

private noncomputable def rightSuffixFactor (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (n : ℕ) (j : Fin n) (a b x : ℝ) (suf : Fin (n - 1 - j.val) → ℝ) : ℝ :=
  ∏ i : Fin (n - j.val), siteMarginal Λ (n - i.val) ⟨n - 1 - i.val, by omega⟩ a
    (if _ : i.val = 0 then b else suf ⟨n - i.val - (j.val + 1), by omega⟩)
    (if _ : i.val < n - 1 - j.val then suf ⟨n - 1 - i.val - (j.val + 1), by omega⟩ else x)

private lemma rightMarginalProd_split (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    {n : ℕ} (j : Fin n) (a b : ℝ) (θ : Fin n → ℝ) :
    rightMarginalProd Λ n a b θ =
      rightMarginalProd Λ j.val a (θ j) (prefixTuple j θ) *
        rightSuffixFactor Λ n j a b (θ j) (suffixTuple j θ) := by
  rw [rightMarginalProd_def, prod_fin_split (n - j.val) j.val (by omega), mul_comm]; congr 1
  · rw [rightMarginalProd_def]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    apply siteMarginal_congr_idx Λ <;> try rfl
    · dsimp; omega
    · dsimp; omega
    · have hne : n - j.val + i.val ≠ 0 := by omega
      dsimp only; simp only [hne, ↓reduceDIte]
      by_cases h0 : i.val = 0 <;> simp only [h0, ↓reduceDIte, prefixTuple_apply] <;>
        (congr 1; ext; dsimp; omega)
    · rw [prefixTuple_apply]; congr 1; ext; dsimp; omega
  · unfold rightSuffixFactor; refine Finset.prod_congr rfl fun i _ ↦ ?_
    apply siteMarginal_congr_idx Λ <;> try rfl
    · by_cases h0 : i.val = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte, suffixTuple_apply]; congr 1; ext; dsimp; omega
    · by_cases hj : i.val < n - 1 - j.val <;>
        simp only [hj, ↓reduceDIte, suffixTuple_apply] <;> (congr 1; ext; dsimp; omega)

private lemma leftMarginalProd_eq_zero_of_notMem_uIoo {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) :
    ∀ {n : ℕ} {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ {θ : Fin n → ℝ},
      (∃ i, θ i ∉ Set.uIoo a b) → leftMarginalProd Λ n a b θ = 0 := by
  intro n; induction n with
  | zero => rintro _ _ _ _ _ _ ⟨i, _⟩; exact i.elim0
  | succ k ih =>
    intro a b ha hb hab θ hθ; rw [leftMarginalProd_succ]
    by_cases h0 : θ ⟨0, Nat.zero_lt_succ k⟩ ∈ Set.uIoo a b
    · rw [ih (pos_of_mem_uIoo ha hb h0) hb (ne_right_of_mem_uIoo h0)
        (exists_suffixTuple_notMem_uIoo h0 hθ), mul_zero]
    · rw [hΛ.siteMarginal_eq_zero_of_notMem_uIoo ⟨0, Nat.zero_lt_succ k⟩ ha hb hab h0, zero_mul]

private lemma rightMarginalProd_eq_zero_of_notMem_uIoo {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) :
    ∀ {n : ℕ} {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ {θ : Fin n → ℝ},
      (∃ i, θ i ∉ Set.uIoo a b) → rightMarginalProd Λ n a b θ = 0 := by
  intro n; induction n with
  | zero => rintro _ _ _ _ _ _ ⟨i, _⟩; exact i.elim0
  | succ k ih =>
    intro a b ha hb hab θ hθ; rw [rightMarginalProd_succ]
    by_cases hl : θ (Fin.last k) ∈ Set.uIoo a b
    · rw [ih ha (pos_of_mem_uIoo ha hb hl) (ne_left_of_mem_uIoo hl)
        (exists_prefixTuple_notMem_uIoo hl hθ), mul_zero]
    · rw [hΛ.siteMarginal_eq_zero_of_notMem_uIoo (Fin.last k) ha hb hab hl, zero_mul]

/-! ### Proposition 2.4: Equivalence of Markov, endpoint, and product-form properties -/

private lemma productForm_eq_all_of_le {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) {M : ℕ}
    (hP : ∀ n, 1 ≤ n → n ≤ M → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) →
        Λ n a b θ = leftMarginalProd Λ n a b θ ∧ Λ n a b θ = rightMarginalProd Λ n a b θ)
    {n : ℕ} (hn : n ≤ M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (θ : Fin n → ℝ) :
    Λ n a b θ = leftMarginalProd Λ n a b θ ∧ Λ n a b θ = rightMarginalProd Λ n a b θ := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [hΛ.zero_apply]
  · by_cases hθ : ∀ i, θ i ∈ Set.uIoo a b
    · exact hP n hpos hn ha hb hab θ hθ
    · push Not at hθ
      rw [hΛ.apply_eq_zero_of_notMem_uIoo ha hb hab hθ,
        leftMarginalProd_eq_zero_of_notMem_uIoo hΛ ha hb hab hθ,
        rightMarginalProd_eq_zero_of_notMem_uIoo hΛ ha hb hab hθ]
      exact ⟨rfl, rfl⟩

private lemma markov_eq_of_productForm_le {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) {M : ℕ}
    (hP : ∀ n, 1 ≤ n → n ≤ M → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) →
        Λ n a b θ = leftMarginalProd Λ n a b θ ∧ Λ n a b θ = rightMarginalProd Λ n a b θ)
    {n : ℕ} (hnm : n ≤ M) (j : Fin n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ Set.uIoo a b) :
    Λ n a b θ = siteMarginal Λ n j a b (θ j) *
      Λ j.val a (θ j) (prefixTuple j θ) * Λ (n - 1 - j.val) (θ j) b (suffixTuple j θ) := by
  set x := θ j
  have hxpos := pos_of_mem_uIoo ha hb (hθ j)
  have hax := ne_left_of_mem_uIoo (hθ j); have hxb := ne_right_of_mem_uIoo (hθ j)
  have hL : ∀ φ : Fin n → ℝ, φ j = x → Λ n a b φ =
      leftPrefixFactor Λ n j a b x (prefixTuple j φ) *
        Λ (n - 1 - j.val) x b (suffixTuple j φ) := fun φ hφ ↦ by
    rw [(productForm_eq_all_of_le hΛ hP hnm ha hb hab φ).1, leftMarginalProd_split Λ j a b φ, hφ,
      ← (productForm_eq_all_of_le hΛ hP (by omega) hxpos hb hxb (suffixTuple j φ)).1]
  have hR : ∀ φ : Fin n → ℝ, φ j = x → Λ n a b φ =
      Λ j.val a x (prefixTuple j φ) * rightSuffixFactor Λ n j a b x (suffixTuple j φ) :=
    fun φ hφ ↦ by
      rw [(productForm_eq_all_of_le hΛ hP hnm ha hb hab φ).2, rightMarginalProd_split Λ j a b φ,
        hφ, ← (productForm_eq_all_of_le hΛ hP (by omega) ha hxpos hax (prefixTuple j φ)).2]
  have hsuf_int := hΛ.integral_eq_one_all (n - 1 - j.val) hxpos hb hxb
  have hpre_int := hΛ.integral_eq_one_all j.val ha hxpos hax
  obtain ⟨suf₀, hsuf₀⟩ : ∃ suf₀, Λ (n - 1 - j.val) x b suf₀ ≠ 0 := by
    by_contra! hzero; linarith [show (∫ suf, Λ (n - 1 - j.val) x b suf) = 0 by simp [hzero]]
  set c : ℝ := rightSuffixFactor Λ n j a b x suf₀ / Λ (n - 1 - j.val) x b suf₀
  have hA : ∀ pre : Fin j.val → ℝ,
      leftPrefixFactor Λ n j a b x pre = c * Λ j.val a x pre := fun pre ↦ by
    have h1 := (hL (joinTuple j x pre suf₀) (joinTuple_self j x pre suf₀)).symm.trans
      (hR (joinTuple j x pre suf₀) (joinTuple_self j x pre suf₀))
    rw [prefixTuple_joinTuple, suffixTuple_joinTuple] at h1
    rw [← mul_div_cancel_right₀ (leftPrefixFactor Λ n j a b x pre) hsuf₀, h1]
    dsimp [c]; ring
  have hφ_eq : ∀ φ : Fin n → ℝ, φ j = x → Λ n a b φ =
      c * (Λ j.val a x (prefixTuple j φ) * Λ (n - 1 - j.val) x b (suffixTuple j φ)) :=
    fun φ hφ ↦ by rw [hL φ hφ, hA (prefixTuple j φ), mul_assoc]
  have hc : siteMarginal Λ n j a b x = c := by
    rw [siteMarginal_def]
    simp_rw [fun rest ↦ hφ_eq (updateCoord j x rest) (updateCoord_same j x rest)]
    rw [integral_const_mul, integral_prefixTuple_mul_suffixTuple_updateCoord,
      hpre_int, hsuf_int, mul_one, mul_one]
  rw [hφ_eq θ rfl, ← hc, mul_assoc]

/-- Under `IsSiteDensityFamily Λ` and `HasProductForm Λ`, the left marginal product representation
holds for every `n : ℕ` and every `θ : Fin n → ℝ` (inside and outside `(Set.uIoo a b)^n`). -/
theorem IsSiteDensityFamily.leftMarginalProd_eq_all {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (hP : HasProductForm Λ)
    (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (θ : Fin n → ℝ) :
    Λ n a b θ = leftMarginalProd Λ n a b θ :=
  (productForm_eq_all_of_le hΛ (fun k hk _ ↦ hP k hk) le_rfl ha hb hab θ).1

/-- Under `IsSiteDensityFamily Λ` and `HasProductForm Λ`, the right marginal product representation
holds for every `n : ℕ` and every `θ : Fin n → ℝ` (inside and outside `(Set.uIoo a b)^n`). -/
theorem IsSiteDensityFamily.rightMarginalProd_eq_all {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (hP : HasProductForm Λ)
    (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (θ : Fin n → ℝ) :
    Λ n a b θ = rightMarginalProd Λ n a b θ :=
  (productForm_eq_all_of_le hΛ (fun k hk _ ↦ hP k hk) le_rfl ha hb hab θ).2

/-- Direction `1 → 2` of Proposition 2.4: `HasTwoSidedMarkovEq` implies `HasEndMarkovEq`. -/
theorem HasTwoSidedMarkovEq.hasEndMarkovEq {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hM : HasTwoSidedMarkovEq Λ) (hΛ : IsSiteDensityFamily Λ) : HasEndMarkovEq Λ := by
  intro n hn a b ha hb hab θ hθ; refine ⟨?_, ?_⟩
  · have hlast := hM.apply ⟨n - 1, by omega⟩ ha hb hab hθ
    have h0 := apply_eq_one_of_eq_zero hΛ (n - 1 - (⟨n - 1, by omega⟩ : Fin n).val)
      (by dsimp; omega) (θ ⟨n - 1, by omega⟩) b (suffixTuple ⟨n - 1, by omega⟩ θ)
    rw [h0, mul_one] at hlast; exact hlast
  · have hfirst := hM.apply ⟨0, by omega⟩ ha hb hab hθ
    rw [hΛ.zero_apply, mul_one] at hfirst; exact hfirst

/-- Direction `2 → 3` of Proposition 2.4: `HasEndMarkovEq` implies `HasProductForm`. -/
theorem IsSiteDensityFamily.hasProductForm_of_hasEndMarkovEq
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (hE : HasEndMarkovEq Λ) : HasProductForm Λ := by
  suffices hall : ∀ n {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
      Λ n a b θ = leftMarginalProd Λ n a b θ ∧ Λ n a b θ = rightMarginalProd Λ n a b θ from
    fun n _ _ _ ha hb hab θ _ ↦ hall n ha hb hab θ
  intro n; induction n with
  | zero => intro a b _ _ _ θ; simp [hΛ.zero_apply]
  | succ k ih =>
    intro a b ha hb hab θ
    by_cases hθ : ∀ i, θ i ∈ Set.uIoo a b
    · have h0 := hθ ⟨0, Nat.zero_lt_succ k⟩; have hl := hθ (Fin.last k)
      refine ⟨?_, ?_⟩
      · rw [hE.apply_first (n := k + 1) (by omega) ha hb hab hθ, leftMarginalProd_succ]; congr 1
        exact (ih (pos_of_mem_uIoo ha hb h0) hb (ne_right_of_mem_uIoo h0) _).1
      · rw [hE.apply_last (n := k + 1) (by omega) ha hb hab hθ, rightMarginalProd_succ]; congr 1
        exact (ih ha (pos_of_mem_uIoo ha hb hl) (ne_left_of_mem_uIoo hl) _).2
    · push Not at hθ
      rw [hΛ.apply_eq_zero_of_notMem_uIoo ha hb hab hθ,
        leftMarginalProd_eq_zero_of_notMem_uIoo hΛ ha hb hab hθ,
        rightMarginalProd_eq_zero_of_notMem_uIoo hΛ ha hb hab hθ]
      exact ⟨rfl, rfl⟩

/-- Direction `3 → 1` of Proposition 2.4: `HasProductForm` implies `HasTwoSidedMarkovEq`. -/
theorem IsSiteDensityFamily.hasTwoSidedMarkovEq_of_hasProductForm
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (hP : HasProductForm Λ) : HasTwoSidedMarkovEq Λ := by
  rw [hasTwoSidedMarkovEq_iff]; intro n j a b ha hb hab θ hθ
  exact markov_eq_of_productForm_le hΛ (fun k hk _ ↦ hP k hk) le_rfl j ha hb hab hθ

/-- Proposition 2.4 (`\label{prop:characterization_prod}`, factorization form): equivalence of
`HasTwoSidedMarkovEq`, `HasEndMarkovEq`, and `HasProductForm` for any site density family. -/
theorem IsSiteDensityFamily.hasTwoSidedMarkovEq_tfae
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} (hΛ : IsSiteDensityFamily Λ) :
    List.TFAE [HasTwoSidedMarkovEq Λ, HasEndMarkovEq Λ, HasProductForm Λ] := by
  tfae_have 1 → 2 := fun hM ↦ hM.hasEndMarkovEq hΛ
  tfae_have 2 → 3 := hΛ.hasProductForm_of_hasEndMarkovEq
  tfae_have 3 → 1 := hΛ.hasTwoSidedMarkovEq_of_hasProductForm
  tfae_finish

/-- Proposition 2.4 (`\label{prop:characterization_prod}`, full `IsTwoSidedMarkov` form): TFAE
retaining the one-site support condition $\mathrm{supp}(\Lambda^1_{a,b}) = I_{a,b}$. -/
theorem isTwoSidedMarkov_tfae (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) :
    List.TFAE
      [IsTwoSidedMarkov Λ,
        IsSiteDensityFamily Λ ∧ HasEndMarkovEq Λ ∧
          ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
            Function.support (fun x ↦ Λ 1 a b (fun _ ↦ x)) = Set.uIoo a b,
        IsSiteDensityFamily Λ ∧ HasProductForm Λ ∧
          ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
            Function.support (fun x ↦ Λ 1 a b (fun _ ↦ x)) = Set.uIoo a b] := by
  tfae_have 1 → 2 := fun h ↦ by
    rw [isTwoSidedMarkov_iff] at h; exact ⟨h.1, h.2.1.hasEndMarkovEq h.1, h.2.2⟩
  tfae_have 2 → 3 := fun ⟨hΛ, hE, hsupp⟩ ↦ ⟨hΛ, hΛ.hasProductForm_of_hasEndMarkovEq hE, hsupp⟩
  tfae_have 3 → 1 := fun ⟨hΛ, hP, hsupp⟩ ↦
    isTwoSidedMarkov_iff.mpr ⟨hΛ, hΛ.hasTwoSidedMarkovEq_of_hasProductForm hP, hsupp⟩
  tfae_finish

/-! ### Remark 2.5: One-step inductive construction from compatible endpoint marginals -/

/-- Family installing $\Lambda^{m+1}_{a,b}(\theta) := L_{a,b}(\theta_1)\Lambda^m_{\theta_1,b}
(\theta_2,\dots)$ at level `m + 1` while leaving all other levels unchanged. -/
def extendSiteDensity (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (m : ℕ) (L : ℝ → ℝ → ℝ → ℝ) :
    (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ :=
  fun n a b θ ↦ if h : n = m + 1 then
    let θ' : Fin (m + 1) → ℝ := θ ∘ Fin.cast h.symm
    L a b (θ' ⟨0, Nat.zero_lt_succ m⟩) *
      Λ m (θ' ⟨0, Nat.zero_lt_succ m⟩) b (suffixTuple ⟨0, Nat.zero_lt_succ m⟩ θ')
  else Λ n a b θ

theorem extendSiteDensity_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (m : ℕ) (L : ℝ → ℝ → ℝ → ℝ) :
    extendSiteDensity Λ m L = fun n a b θ ↦ if h : n = m + 1 then
      let θ' : Fin (m + 1) → ℝ := θ ∘ Fin.cast h.symm
      L a b (θ' ⟨0, Nat.zero_lt_succ m⟩) *
        Λ m (θ' ⟨0, Nat.zero_lt_succ m⟩) b (suffixTuple ⟨0, Nat.zero_lt_succ m⟩ θ')
    else Λ n a b θ := by rfl

@[simp, grind =] theorem extendSiteDensity_self (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (m : ℕ)
    (L : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) (θ : Fin (m + 1) → ℝ) :
    extendSiteDensity Λ m L (m + 1) a b θ = L a b (θ ⟨0, Nat.zero_lt_succ m⟩) *
      Λ m (θ ⟨0, Nat.zero_lt_succ m⟩) b (suffixTuple ⟨0, Nat.zero_lt_succ m⟩ θ) := by
  simp [extendSiteDensity]

@[simp, grind =] theorem extendSiteDensity_of_ne (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (m : ℕ)
    (L : ℝ → ℝ → ℝ → ℝ) {n : ℕ} (hn : n ≠ m + 1) (a b : ℝ) (θ : Fin n → ℝ) :
    extendSiteDensity Λ m L n a b θ = Λ n a b θ := by simp [extendSiteDensity, hn]

private lemma extendSiteDensity_eq_zero_of_notMem_uIoo {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) {m : ℕ} {L : ℝ → ℝ → ℝ → ℝ} (hL : IsOneSiteDensity L)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {θ : Fin (m + 1) → ℝ} (hθ : ∃ i, θ i ∉ Set.uIoo a b) :
    extendSiteDensity Λ m L (m + 1) a b θ = 0 := by
  rw [extendSiteDensity_self]
  by_cases h0 : θ ⟨0, Nat.zero_lt_succ m⟩ ∈ Set.uIoo a b
  · rw [hΛ.apply_eq_zero_of_notMem_uIoo (n := m) (pos_of_mem_uIoo ha hb h0) hb
      (ne_right_of_mem_uIoo h0) (exists_suffixTuple_notMem_uIoo h0 hθ), mul_zero]
  · rw [hL.apply_eq_zero_of_notMem_uIoo ha hb hab h0, zero_mul]

private lemma siteMarginal_first_extendSiteDensity_aux {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (m : ℕ) {L : ℝ → ℝ → ℝ → ℝ} (hL : IsOneSiteDensity L)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (x : ℝ) :
    siteMarginal (extendSiteDensity Λ m L) (m + 1) ⟨0, Nat.zero_lt_succ m⟩ a b x = L a b x := by
  rw [siteMarginal_def]; simp only [extendSiteDensity_self, updateCoord_same]
  by_cases hx : x ∈ Set.uIoo a b
  · have hslice := integral_prefixTuple_mul_suffixTuple_updateCoord
      (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) (fun _ : Fin 0 → ℝ ↦ L a b x) (Λ m x b) x
    have hm : (∫ v : Fin (m + 1 - 1 - 0) → ℝ, Λ m x b v) = 1 :=
      hΛ.integral_eq_one_all m (pos_of_mem_uIoo ha hb hx) hb (ne_right_of_mem_uIoo hx)
    dsimp only at hslice; rw [hslice, integral_fin_zero_const rfl, hm, mul_one]
  · simp_rw [hL.apply_eq_zero_of_notMem_uIoo ha hb hab hx, zero_mul]; exact integral_zero _ _

/-- Remark 2.5 density validity: extending a site density family `Λ` at level `m + 1` via a
one-site density `L` yields a valid `IsSiteDensityFamily`. -/
theorem IsSiteDensityFamily.isSiteDensityFamily_extendSiteDensity
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (m : ℕ) {L : ℝ → ℝ → ℝ → ℝ} (hL : IsOneSiteDensity L) :
    IsSiteDensityFamily (extendSiteDensity Λ m L) := by
  rw [isSiteDensityFamily_iff]
  refine ⟨fun a b θ ↦ ?_, fun n ↦ ?_, fun n hn1 a b ha hb hab ↦ ?_⟩
  · rw [extendSiteDensity_of_ne _ _ _ (Nat.zero_ne_add_one m)]; exact hΛ.zero_apply a b θ
  · by_cases hnm : n = m + 1
    · subst hnm
      have hm0 : Measurable (fun p : ℝ × ℝ × (Fin (m + 1) → ℝ) ↦ p.2.2 ⟨0, Nat.zero_lt_succ m⟩) :=
        (measurable_pi_apply (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))).comp measurable_snd.snd
      have hmSuf : Measurable
          (fun p : ℝ × ℝ × (Fin (m + 1) → ℝ) ↦ suffixTuple ⟨0, Nat.zero_lt_succ m⟩ p.2.2) :=
        Measurable.of_eval fun i ↦ by
          simp_rw [suffixTuple_apply]
          exact (measurable_pi_apply (⟨0 + 1 + i.val, by omega⟩ : Fin (m + 1))).comp
            measurable_snd.snd
      simp only [extendSiteDensity_self]
      exact (hL.measurable.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk hm0))).mul
        ((hΛ.measurable m).comp (hm0.prodMk (measurable_snd.fst.prodMk hmSuf)))
    · simpa [extendSiteDensity_of_ne _ _ _ hnm] using hΛ.measurable n
  · by_cases hnm : n = m + 1
    · subst hnm
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e volume (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      let F : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ L a b p.1 * Λ m p.1 b p.2
      have hFeq : extendSiteDensity Λ m L (m + 1) a b = F ∘ e := by
        ext θ
        have h0eq : θ ⟨0, Nat.zero_lt_succ m⟩ = (e θ).1 :=
          congrArg θ (Fin.ext (Fin.val_zero (m + 1)).symm : (⟨0, _⟩ : Fin (m + 1)) = 0)
        have hsuf : suffixTuple ⟨0, Nat.zero_lt_succ m⟩ θ = (e θ).2 := by
          ext i; rw [suffixTuple_apply]
          change θ ⟨0 + 1 + i.val, _⟩ = θ ((0 : Fin (m + 1)).succAbove i)
          rw [Fin.succAbove_zero]; congr 1; ext; dsimp; omega
        rw [Function.comp_apply, extendSiteDensity_self, h0eq, hsuf]
      have hFmeas : Measurable F := ((hL.measurable_apply a b).comp measurable_fst).mul
        ((hΛ.measurable m).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      have hFnonneg : ∀ p, 0 ≤ F p := fun ⟨x, v⟩ ↦ by
        by_cases hx : x ∈ Set.uIoo a b
        · exact mul_nonneg (hL.apply_nonneg ha hb hab x)
            (hΛ.apply_nonneg (pos_of_mem_uIoo ha hb hx) hb (ne_right_of_mem_uIoo hx) v)
        · simp [F, hL.apply_eq_zero_of_notMem_uIoo ha hb hab hx]
      have hFfin : HasFiniteIntegral F (volume.prod volume) := by
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hFnonneg)]
        have hinner : ∀ x : ℝ, (∫⁻ v : Fin m → ℝ, ENNReal.ofReal (F (x, v))) =
            ENNReal.ofReal (L a b x) := fun x ↦ by
          by_cases hx : x ∈ Set.uIoo a b
          · have hxpos := pos_of_mem_uIoo ha hb hx; have hxb := ne_right_of_mem_uIoo hx
            simp_rw [show ∀ v, ENNReal.ofReal (F (x, v)) =
              ENNReal.ofReal (L a b x) * ENNReal.ofReal (Λ m x b v) from
              fun v ↦ ENNReal.ofReal_mul (hL.apply_nonneg ha hb hab x)]
            rw [lintegral_const_mul _ (hΛ.measurable_apply m x b).ennreal_ofReal,
              ← ofReal_integral_eq_lintegral_ofReal (hΛ.integrable hxpos hb hxb)
                (Filter.Eventually.of_forall (hΛ.apply_nonneg hxpos hb hxb)),
              hΛ.integral_eq_one_all m hxpos hb hxb, ENNReal.ofReal_one, mul_one]
          · simp [F, hL.apply_eq_zero_of_notMem_uIoo ha hb hab hx]
        refine lt_of_le_of_lt (lintegral_prod_le _) ?_
        simp_rw [hinner, ← ofReal_integral_eq_lintegral_ofReal (hL.integrable ha hb hab)
          (Filter.Eventually.of_forall (hL.apply_nonneg ha hb hab)),
          hL.integral_eq_one ha hb hab, ENNReal.ofReal_one]
        exact ENNReal.one_lt_top
      have hint : Integrable (extendSiteDensity Λ m L (m + 1) a b) volume :=
        hFeq ▸ (hmp.integrable_comp_emb e.measurableEmbedding).mpr
          ⟨hFmeas.aestronglyMeasurable, hFfin⟩
      refine ⟨fun θ ↦ by rw [hFeq]; exact hFnonneg (e θ),
        fun θ hθ ↦ extendSiteDensity_eq_zero_of_notMem_uIoo hΛ hL ha hb hab hθ, hint, ?_⟩
      rw [integral_updateCoord ⟨0, Nat.zero_lt_succ m⟩ hint]
      simp_rw [← siteMarginal_def, siteMarginal_first_extendSiteDensity_aux hΛ m hL ha hb hab]
      exact hL.integral_eq_one ha hb hab
    · rw [show extendSiteDensity Λ m L n a b = Λ n a b from
        funext (extendSiteDensity_of_ne Λ m L hnm a b)]
      exact ⟨hΛ.apply_nonneg ha hb hab, fun θ hθ ↦ hΛ.apply_eq_zero_of_notMem_uIoo ha hb hab hθ,
        hΛ.integrable ha hb hab, hΛ.integral_eq_one hn1 ha hb hab⟩

/-- Remark 2.5 endpoint marginals and endpoint Markov equations: for compatible `L, R`,
`extendSiteDensity Λ m L` at level `m + 1` has marginals `L, R` and satisfies both endpoint eqs. -/
theorem extendSiteDensity_endMarkov {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) {m : ℕ} {L R : ℝ → ℝ → ℝ → ℝ}
    (hL : IsOneSiteDensity L) (hR : IsOneSiteDensity R)
    (hcompat : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin (m + 1) → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) → L a b (θ ⟨0, Nat.zero_lt_succ m⟩) *
        Λ m (θ ⟨0, Nat.zero_lt_succ m⟩) b (suffixTuple ⟨0, Nat.zero_lt_succ m⟩ θ) =
      Λ m a (θ (Fin.last m)) (prefixTuple (Fin.last m) θ) * R a b (θ (Fin.last m)))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (∀ x, siteMarginal (extendSiteDensity Λ m L) (m + 1) ⟨0, Nat.zero_lt_succ m⟩ a b x = L a b x) ∧
    (∀ x, siteMarginal (extendSiteDensity Λ m L) (m + 1) (Fin.last m) a b x = R a b x) ∧
    ∀ θ : Fin (m + 1) → ℝ, (∀ i, θ i ∈ Set.uIoo a b) →
      extendSiteDensity Λ m L (m + 1) a b θ =
        siteMarginal (extendSiteDensity Λ m L) (m + 1) (Fin.last m) a b (θ (Fin.last m)) *
          extendSiteDensity Λ m L m a (θ (Fin.last m)) (prefixTuple (Fin.last m) θ) ∧
      extendSiteDensity Λ m L (m + 1) a b θ =
        siteMarginal (extendSiteDensity Λ m L) (m + 1) ⟨0, Nat.zero_lt_succ m⟩ a b
          (θ ⟨0, Nat.zero_lt_succ m⟩) * extendSiteDensity Λ m L m (θ ⟨0, Nat.zero_lt_succ m⟩) b
          (suffixTuple ⟨0, Nat.zero_lt_succ m⟩ θ) := by
  have hmfirst := siteMarginal_first_extendSiteDensity_aux hΛ m hL ha hb hab
  have hcompat_all : ∀ θ : Fin (m + 1) → ℝ, extendSiteDensity Λ m L (m + 1) a b θ =
      Λ m a (θ (Fin.last m)) (prefixTuple (Fin.last m) θ) * R a b (θ (Fin.last m)) := fun θ ↦ by
    by_cases hθ : ∀ i, θ i ∈ Set.uIoo a b
    · rw [extendSiteDensity_self]; exact hcompat ha hb hab θ hθ
    · push Not at hθ; rw [extendSiteDensity_eq_zero_of_notMem_uIoo hΛ hL ha hb hab hθ]
      by_cases hl : θ (Fin.last m) ∈ Set.uIoo a b
      · rw [hΛ.apply_eq_zero_of_notMem_uIoo (n := m) ha (pos_of_mem_uIoo ha hb hl)
          (ne_left_of_mem_uIoo hl) (exists_prefixTuple_notMem_uIoo hl hθ), zero_mul]
      · rw [hR.apply_eq_zero_of_notMem_uIoo ha hb hab hl, mul_zero]
  have hmlast : ∀ x, siteMarginal (extendSiteDensity Λ m L) (m + 1) (Fin.last m) a b x =
      R a b x := fun x ↦ by
    rw [siteMarginal_def]; simp_rw [hcompat_all, updateCoord_same]
    by_cases hx : x ∈ Set.uIoo a b
    · have hslice := integral_prefixTuple_mul_suffixTuple_updateCoord (Fin.last m)
        (Λ m a x) (fun _ : Fin (m + 1 - 1 - (Fin.last m).val) → ℝ ↦ R a b x) x
      have hm := hΛ.integral_eq_one_all m ha (pos_of_mem_uIoo ha hb hx) (ne_left_of_mem_uIoo hx)
      change (∫ rest : {k : Fin (m + 1) // k ≠ Fin.last m} → ℝ,
          Λ m a x (prefixTuple (Fin.last m) (updateCoord (Fin.last m) x rest)) * R a b x) = R a b x
      rw [hslice]; dsimp [Fin.last]; rw [integral_fin_zero_const (by omega), hm, one_mul]
    · simp_rw [hR.apply_eq_zero_of_notMem_uIoo ha hb hab hx, mul_zero]; exact integral_zero _ _
  refine ⟨hmfirst, hmlast, fun θ hθ ↦ ⟨?_, ?_⟩⟩
  · rw [hcompat_all θ, hmlast, extendSiteDensity_of_ne _ _ _ (by omega), mul_comm]
  · rw [extendSiteDensity_self, hmfirst, extendSiteDensity_of_ne _ _ _ (by omega)]

/-- Remark 2.5 product form and two-sided Markov property: if `Λ` has product form on `1 ≤ n ≤ m`
and `L, R` are compatible, `extendSiteDensity Λ m L` has product form and Markov eq on `≤ m + 1`. -/
theorem extendSiteDensity_productForm {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) {m : ℕ}
    (hP : ∀ n, 1 ≤ n → n ≤ m → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) →
        Λ n a b θ = leftMarginalProd Λ n a b θ ∧ Λ n a b θ = rightMarginalProd Λ n a b θ)
    {L R : ℝ → ℝ → ℝ → ℝ} (hL : IsOneSiteDensity L) (hR : IsOneSiteDensity R)
    (hcompat : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin (m + 1) → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) → L a b (θ ⟨0, Nat.zero_lt_succ m⟩) *
        Λ m (θ ⟨0, Nat.zero_lt_succ m⟩) b (suffixTuple ⟨0, Nat.zero_lt_succ m⟩ θ) =
      Λ m a (θ (Fin.last m)) (prefixTuple (Fin.last m) θ) * R a b (θ (Fin.last m))) :
    (∀ n, 1 ≤ n → n ≤ m + 1 → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) →
        extendSiteDensity Λ m L n a b θ = leftMarginalProd (extendSiteDensity Λ m L) n a b θ ∧
        extendSiteDensity Λ m L n a b θ = rightMarginalProd (extendSiteDensity Λ m L) n a b θ) ∧
    ∀ n, n ≤ m + 1 → ∀ (j : Fin n) {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) → extendSiteDensity Λ m L n a b θ =
        siteMarginal (extendSiteDensity Λ m L) n j a b (θ j) *
          extendSiteDensity Λ m L j.val a (θ j) (prefixTuple j θ) *
          extendSiteDensity Λ m L (n - 1 - j.val) (θ j) b (suffixTuple j θ) := by
  have hm_eq : ∀ {k : ℕ}, k ≤ m → ∀ j a b x,
      siteMarginal (extendSiteDensity Λ m L) k j a b x = siteMarginal Λ k j a b x :=
    fun {k} _ _ _ _ _ ↦ by
      simp only [siteMarginal_def, extendSiteDensity_of_ne Λ m L (n := k) (by omega)]
  have hL_le : ∀ {k : ℕ}, k ≤ m → ∀ a b (φ : Fin k → ℝ),
      leftMarginalProd (extendSiteDensity Λ m L) k a b φ = leftMarginalProd Λ k a b φ :=
    fun _ _ _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ hm_eq (by omega) _ _ _ _
  have hR_le : ∀ {k : ℕ}, k ≤ m → ∀ a b (φ : Fin k → ℝ),
      rightMarginalProd (extendSiteDensity Λ m L) k a b φ = rightMarginalProd Λ k a b φ :=
    fun _ _ _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ hm_eq (by omega) _ _ _ _
  have hProd : ∀ n, 1 ≤ n → n ≤ m + 1 → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) →
        extendSiteDensity Λ m L n a b θ = leftMarginalProd (extendSiteDensity Λ m L) n a b θ ∧
        extendSiteDensity Λ m L n a b θ = rightMarginalProd (extendSiteDensity Λ m L) n a b θ := by
    intro n hn1 hnle a b ha hb hab θ hθ
    rcases eq_or_lt_of_le hnle with rfl | hlt
    · have hEnd := (extendSiteDensity_endMarkov hΛ hL hR hcompat ha hb hab).2.2 θ hθ
      have h0 := hθ ⟨0, Nat.zero_lt_succ m⟩; have hl := hθ (Fin.last m)
      refine ⟨?_, ?_⟩
      · rw [hEnd.2, extendSiteDensity_of_ne _ _ _ (by omega), leftMarginalProd_succ, hL_le le_rfl,
          (productForm_eq_all_of_le hΛ hP le_rfl (pos_of_mem_uIoo ha hb h0) hb
            (ne_right_of_mem_uIoo h0) _).1]
      · rw [hEnd.1, extendSiteDensity_of_ne _ _ _ (by omega), rightMarginalProd_succ, hR_le le_rfl,
          (productForm_eq_all_of_le hΛ hP le_rfl ha (pos_of_mem_uIoo ha hb hl)
            (ne_left_of_mem_uIoo hl) _).2]
    · rw [extendSiteDensity_of_ne _ _ _ (by omega), hL_le (by omega), hR_le (by omega)]
      exact hP n hn1 (by omega) ha hb hab θ hθ
  exact ⟨hProd, fun n hn j {a b} ha hb hab θ hθ ↦
    markov_eq_of_productForm_le (hΛ.isSiteDensityFamily_extendSiteDensity m hL) hProd hn j ha hb
      hab hθ⟩

/-! ### Proposition 2.6: Reversal symmetry of single-site marginals -/

/-- Proposition 2.6: for a symmetric site density family `Λ`,
distinct `a, b > 0`, `j : Fin n`, and `θ : ℝ`, the `j`-th marginal with boundary `(a, b)` equals
the reversed `j.rev`-th marginal with swapped boundary `(b, a)`. -/
theorem IsSiteDensityFamily.siteMarginal_symm {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (hSym : IsSymmetricFamily Λ)
    {n : ℕ} (j : Fin n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (θ : ℝ) :
    siteMarginal Λ n j a b θ = siteMarginal Λ n j.rev b a θ := by
  simp_rw [siteMarginal_def, hΛ.symm_apply_all hSym n ha hb hab]
  exact integral_updateCoord_comp_rev j θ (Λ n b a)

end Papers.arxiv_2411_11425

end
