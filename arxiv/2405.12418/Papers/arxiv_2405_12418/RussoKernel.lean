module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder and Anish Sarkar,
   "Learning models on rooted regular trees with majority update policy: convergence and phase
   transition", arXiv:2405.12418 (v1), https://arxiv.org/abs/2405.12418v1. Original paper copyright
   (c) 2024 Moumanti Podder and Anish Sarkar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2405_12418.MajorityPoly

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Heterogeneous Majority Kernel and Russo Coordinate-Perturbation Derivative

Formalization under standard Lean axioms of the Russo coordinate-perturbation identity and exact
diagonal derivative for the equal-success majority kernel $f_m^\ell(p)$ in Section 4 (lines
538–660) of `arXiv:2405.12418v1`.

## Main declarations

- Heterogeneous kernel and polynomial extension:
  `heterogeneousMajorityKernel`, `heterogeneousMajorityKernel_def`,
  `heterogeneousMajorityKernel_const`, `majorityKernelEqualPoly`, `majorityKernelEqualPoly_def`,
  `majorityKernelEqualPoly_coe`, `majorityKernelEqualPoly_symm`,
  `differentiableAt_majorityKernelEqualPoly`.
- Coordinate-perturbation differences and Russo diagonal derivative:
  `heterogeneousMajorityKernel_update_sub_of_lt`,
  `heterogeneousMajorityKernel_update_sub_const_of_lt`,
  `heterogeneousMajorityKernel_update_sub_of_le`,
  `heterogeneousMajorityKernel_update_sub_const_of_le`,
  `hasDerivAt_heterogeneousMajorityKernel_diag`, `hasDerivAt_majorityKernelEqualPoly`,
  `hasDerivWithinAt_majorityKernel_equal`, `deriv_majorityKernelEqualPoly_neg`.

## Source correspondence

- `Fourth_draft.tex` (`arXiv:2405.12418v1`, Section 4,
  lines 538–660):
  - `\eqref{contribution_first_coordinate}` (line 601), `\eqref{contribution_ell+1_coordinate}`
    (line 635), `\eqref{total_derivative}` (line 552), `\eqref{all_p_{i}_equal}` (line 556),
    `\eqref{derivative_as_limit}` (line 560), `\eqref{intermediate_8}` (line 646), and
    `\eqref{objective_derivative}` (line 540):
    `heterogeneousMajorityKernel`, `heterogeneousMajorityKernel_update_sub_of_lt`,
    `heterogeneousMajorityKernel_update_sub_const_of_lt`,
    `heterogeneousMajorityKernel_update_sub_of_le`,
    `heterogeneousMajorityKernel_update_sub_const_of_le`,
    `hasDerivAt_heterogeneousMajorityKernel_diag`, `hasDerivAt_majorityKernelEqualPoly`,
    `hasDerivWithinAt_majorityKernel_equal`, `deriv_majorityKernelEqualPoly_neg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_12418

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology unitInterval

/-- Heterogeneous majority kernel $f_m^\ell(\overline{p})$ where the first $\ell$ children are
in state $B$ with success probabilities $p_0, \dots, p_{\ell-1}$ and the remaining $m - \ell$
children are in state $R$ with success probabilities $p_\ell, \dots, p_{m-1}$. -/
noncomputable def heterogeneousMajorityKernel (m ℓ : ℕ) (p : Fin m → ℝ) : ℝ :=
  ∑ x : Fin m → Bool,
    majorityTieWeight
      (∑ i : Fin m, if i.val < ℓ ∧ x i then 1 else 0)
      (∑ i : Fin m, if ℓ ≤ i.val ∧ x i then 1 else 0) *
    ∏ i : Fin m, (if x i then p i else 1 - p i)

/-- Definitional unfolding of `heterogeneousMajorityKernel`. -/
lemma heterogeneousMajorityKernel_def (m ℓ : ℕ) (p : Fin m → ℝ) :
    heterogeneousMajorityKernel m ℓ p =
      ∑ x : Fin m → Bool,
        majorityTieWeight
          (∑ i : Fin m, if i.val < ℓ ∧ x i then 1 else 0)
          (∑ i : Fin m, if ℓ ≤ i.val ∧ x i then 1 else 0) *
        ∏ i : Fin m, (if x i then p i else 1 - p i) := rfl

/-- Along the constant diagonal $p_i = q$ for $q \in [0, 1]$ and $\ell \le m$,
`heterogeneousMajorityKernel` agrees with `majorityKernel m q q ℓ`. -/
@[simp]
theorem heterogeneousMajorityKernel_const {m ℓ : ℕ} (q : unitInterval) (hℓ : ℓ ≤ m) :
    heterogeneousMajorityKernel m ℓ (fun _ ↦ (q : ℝ)) = majorityKernel m q q ℓ := by
  rw [heterogeneousMajorityKernel_def, majorityKernel_eq_hypercube_sum q q hℓ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> rfl

/-- Polynomial extension $q \mapsto f_m^\ell(q, \dots, q)$ of the equal-success majority kernel to
all $q \in \mathbb{R}$. -/
noncomputable def majorityKernelEqualPoly (m ℓ : ℕ) (q : ℝ) : ℝ :=
  heterogeneousMajorityKernel m ℓ (fun _ ↦ q)

/-- Definitional unfolding of `majorityKernelEqualPoly`. -/
lemma majorityKernelEqualPoly_def (m ℓ : ℕ) (q : ℝ) :
    majorityKernelEqualPoly m ℓ q = heterogeneousMajorityKernel m ℓ (fun _ ↦ q) := rfl

/-- On $[0, 1]$ with $\ell \le m$, `majorityKernelEqualPoly` coincides with
`majorityKernel m q q ℓ`. -/
@[simp]
theorem majorityKernelEqualPoly_coe {m ℓ : ℕ} (q : unitInterval) (hℓ : ℓ ≤ m) :
    majorityKernelEqualPoly m ℓ (q : ℝ) = majorityKernel m q q ℓ :=
  heterogeneousMajorityKernel_const q hℓ

private def coordSplitEquiv {m : ℕ} (j : Fin m) :
    (Bool × ({i : Fin m // i ≠ j} → Bool)) ≃ (Fin m → Bool) where
  toFun bx i := if h : i = j then bx.1 else bx.2 ⟨i, h⟩
  invFun x := (x j, fun i ↦ x i.1)
  left_inv := by
    rintro ⟨b, x⟩; ext
    · simp
    · rename_i i; simp [i.2]
  right_inv x := by funext i; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl

private lemma majorityTieWeight_add_one_left_sub (u v : ℕ) :
    majorityTieWeight (u + 1) v - majorityTieWeight u v =
      if u = v ∨ u + 1 = v then (1 / 2 : ℝ) else 0 := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · rcases eq_or_lt_of_le (show u + 1 ≤ v by omega) with heq | hlt2
    · rw [heq, majorityTieWeight_self, majorityTieWeight_of_gt hlt]; simp
    · have hne : ¬ (u = v ∨ u + 1 = v) := by omega
      rw [majorityTieWeight_of_gt hlt2, majorityTieWeight_of_gt hlt]; simp [hne]
  · rw [majorityTieWeight_of_lt (Nat.lt_succ_self u), majorityTieWeight_self]; simp; norm_num
  · have hne : ¬ (u = v ∨ u + 1 = v) := by omega
    rw [majorityTieWeight_of_lt (Nat.lt_succ_of_lt hgt), majorityTieWeight_of_lt hgt]; simp [hne]

private lemma majorityTieWeight_add_one_right_sub (u v : ℕ) :
    majorityTieWeight u (v + 1) - majorityTieWeight u v =
      if u = v + 1 ∨ u = v then -(1 / 2 : ℝ) else 0 := by
  rcases lt_trichotomy v u with hlt | rfl | hgt
  · rcases eq_or_lt_of_le (show v + 1 ≤ u by omega) with heq | hlt2
    · rw [heq, majorityTieWeight_self, majorityTieWeight_of_lt hlt]; simp [heq.symm]; norm_num
    · have hne : ¬ (u = v + 1 ∨ u = v) := by omega
      rw [majorityTieWeight_of_lt hlt2, majorityTieWeight_of_lt hlt]; simp [hne]
  · rw [majorityTieWeight_of_gt (Nat.lt_succ_self v), majorityTieWeight_self]; simp
  · have hne : ¬ (u = v + 1 ∨ u = v) := by omega
    rw [majorityTieWeight_of_gt (Nat.lt_succ_of_lt hgt), majorityTieWeight_of_gt hgt]; simp [hne]

private lemma sum_bool_hypercube_bernoulli (n : ℕ) (q : ℝ) (φ : ℕ → ℝ) :
    (∑ y : Fin n → Bool,
      φ (∑ i : Fin n, if y i then 1 else 0) *
        ∏ i : Fin n, (if y i then q else 1 - q)) =
      ∑ a ∈ Finset.range (n + 1),
        φ a * ((n.choose a : ℝ) * q ^ a * (1 - q) ^ (n - a)) := by
  let S : (Fin n → Bool) → Finset (Fin n) := fun y ↦ Finset.univ.filter fun i ↦ y i = true
  have hcount : ∀ y : Fin n → Bool, (∑ i : Fin n, if y i then 1 else 0) = (S y).card := fun y ↦ by
    simp [S]
  have hmaps : ∀ y ∈ (Finset.univ : Finset (Fin n → Bool)),
      (S y).card ∈ Finset.range (n + 1) := fun y _ ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_le_univ (S y)).trans_eq (Fintype.card_fin n)
  simp_rw [hcount]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at ha
  have hprod : ∀ y : Fin n → Bool, (S y).card = a →
      (∏ i : Fin n, (if y i then q else 1 - q)) = q ^ a * (1 - q) ^ (n - a) := fun y hy ↦ by
    rw [Finset.prod_ite]
    have hcomp : (Finset.univ.filter fun x : Fin n ↦ ¬y x = true) = (S y)ᶜ := by ext i; simp [S]
    rw [Finset.prod_const, Finset.prod_const, hcomp, Finset.card_compl, Fintype.card_fin, hy]
  have hterm : (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ (S y).card = a),
      φ (S y).card * ∏ i : Fin n, (if y i then q else 1 - q)) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ (S y).card = a),
        φ a * (q ^ a * (1 - q) ^ (n - a)) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_filter] at hy; rw [hy.2, hprod y hy.2]
  rw [hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun y : Fin n → Bool ↦ (S y).card = a)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard a).card := by
    refine Finset.card_bij (fun y _ ↦ S y)
      (fun y hy ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩)
      (fun y₁ _ y₂ _ hEq ↦ funext fun i ↦ by
        have hmem := Finset.ext_iff.mp hEq i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases hy₁ : y₁ i <;> cases hy₂ : y₂ i <;> simp_all)
      (fun s hs ↦ ⟨fun i ↦ decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have hs' : S (fun i ↦ decide (i ∈ s)) = s := by ext i; simp [S]
           rw [hs', (Finset.mem_powersetCard.mp hs).2]⟩, by ext i; simp [S]⟩)
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; ring

private lemma sum_ne_hypercube_bernoulli {m ℓ a b : ℕ} (j : Fin m)
    (s : Fin a ⊕ Fin b ≃ {i : Fin m // i ≠ j})
    (hs_lt : ∀ k : Fin a, (s (.inl k)).1.val < ℓ)
    (hs_ge : ∀ r : Fin b, ℓ ≤ (s (.inr r)).1.val)
    (q : ℝ) (φ : ℕ → ℕ → ℝ) :
    (∑ x : {i : Fin m // i ≠ j} → Bool,
      φ (∑ i : {i : Fin m // i ≠ j}, if i.1.val < ℓ ∧ x i then 1 else 0)
        (∑ i : {i : Fin m // i ≠ j}, if ℓ ≤ i.1.val ∧ x i then 1 else 0) *
      ∏ i : {i : Fin m // i ≠ j}, (if x i then q else 1 - q)) =
      ∑ u ∈ Finset.range (a + 1), ∑ v ∈ Finset.range (b + 1),
        φ u v * ((a.choose u : ℝ) * q ^ u * (1 - q) ^ (a - u)) *
          ((b.choose v : ℝ) * q ^ v * (1 - q) ^ (b - v)) := by
  let e : (Fin a → Bool) × (Fin b → Bool) ≃ ({i : Fin m // i ≠ j} → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool).symm.trans
      (Equiv.arrowCongr s (Equiv.refl Bool))
  have hs_inl : ∀ (y : Fin a → Bool) (z : Fin b → Bool) (k : Fin a),
      e (y, z) (s (.inl k)) = y k := fun y z k ↦ by simp [e, Equiv.arrowCongr]
  have hs_inr : ∀ (y : Fin a → Bool) (z : Fin b → Bool) (r : Fin b),
      e (y, z) (s (.inr r)) = z r := fun y z r ↦ by simp [e, Equiv.arrowCongr]
  have hsumA : ∀ (y : Fin a → Bool) (z : Fin b → Bool),
      (∑ i : {i : Fin m // i ≠ j}, if i.1.val < ℓ ∧ e (y, z) i then 1 else 0) =
        ∑ k : Fin a, if y k then 1 else 0 := fun y z ↦ by
    have h2 : (∑ r : Fin b, if (s (.inr r)).1.val < ℓ ∧ e (y, z) (s (.inr r)) then 1 else 0) =
        0 := Finset.sum_eq_zero fun r _ ↦ by simp [Nat.not_lt.mpr (hs_ge r)]
    rw [← s.sum_comp, Fintype.sum_sum_type, h2, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [hs_lt k, hs_inl]
  have hsumB : ∀ (y : Fin a → Bool) (z : Fin b → Bool),
      (∑ i : {i : Fin m // i ≠ j}, if ℓ ≤ i.1.val ∧ e (y, z) i then 1 else 0) =
        ∑ r : Fin b, if z r then 1 else 0 := fun y z ↦ by
    have h1 : (∑ k : Fin a, if ℓ ≤ (s (.inl k)).1.val ∧ e (y, z) (s (.inl k)) then 1 else 0) =
        0 := Finset.sum_eq_zero fun k _ ↦ by simp [Nat.not_le.mpr (hs_lt k)]
    rw [← s.sum_comp, Fintype.sum_sum_type, h1, zero_add]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [hs_ge r, hs_inr]
  have hprod : ∀ (y : Fin a → Bool) (z : Fin b → Bool),
      (∏ i : {i : Fin m // i ≠ j}, (if e (y, z) i then q else 1 - q)) =
        (∏ k : Fin a, if y k then q else 1 - q) * (∏ r : Fin b, if z r then q else 1 - q) :=
    fun y z ↦ by
      rw [← s.prod_comp, Fintype.prod_sum_type]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ ↦ by simp [hs_inl])
        (Finset.prod_congr rfl fun r _ ↦ by simp [hs_inr])
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [hsumA, hsumB, hprod]
  have hinner : ∀ y : Fin a → Bool,
      (∑ z : Fin b → Bool,
        φ (∑ k : Fin a, if y k then 1 else 0) (∑ r : Fin b, if z r then 1 else 0) *
          ((∏ k : Fin a, if y k then q else 1 - q) *
            ∏ r : Fin b, if z r then q else 1 - q)) =
        (∑ v ∈ Finset.range (b + 1),
          φ (∑ k : Fin a, if y k then 1 else 0) v *
            ((b.choose v : ℝ) * q ^ v * (1 - q) ^ (b - v))) *
          ∏ k : Fin a, if y k then q else 1 - q := fun y ↦ by
    rw [← sum_bool_hypercube_bernoulli, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  simp_rw [hinner]
  rw [sum_bool_hypercube_bernoulli (n := a) (q := q)
    (φ := fun u ↦ ∑ v ∈ Finset.range (b + 1),
      φ u v * ((b.choose v : ℝ) * q ^ v * (1 - q) ^ (b - v)))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by ring

private def finEraseEquiv (n : ℕ) (i₀ : Fin n) : Fin (n - 1) ≃ {i : Fin n // i ≠ i₀} where
  toFun k :=
    if hk : k.val < i₀.val then
      ⟨⟨k.val, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    else
      ⟨⟨k.val + 1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  invFun i :=
    if hi : i.1.val < i₀.val then ⟨i.1.val, by omega⟩
    else ⟨i.1.val - 1, by have := Fin.val_ne_of_ne i.2; omega⟩
  left_inv k := by
    dsimp only; by_cases hk : k.val < i₀.val
    · simp [hk]
    · have hnot : ¬ k.val + 1 < i₀.val := by omega
      simp only [hk, hnot, ↓reduceDIte]; ext; exact Nat.add_sub_cancel k.val 1
  right_inv i := by
    have hne := Fin.val_ne_of_ne i.2; dsimp only; by_cases hi : i.1.val < i₀.val
    · simp [hi]
    · have hnot : ¬ i.1.val - 1 < i₀.val := by omega
      simp only [hi, hnot, ↓reduceDIte]; ext; dsimp; omega

private def finSplitEquiv {m k : ℕ} (hk : k ≤ m) : Fin k ⊕ Fin (m - k) ≃ Fin m where
  toFun
    | .inl i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
    | .inr j => ⟨k + j.val, by omega⟩
  invFun i := if hi : i.val < k then .inl ⟨i.val, hi⟩ else .inr ⟨i.val - k, by omega⟩
  left_inv
    | .inl i => by simp [i.isLt]
    | .inr j => by
      have hnot : ¬ k + j.val < k := by omega
      simp only [hnot, ↓reduceDIte, Sum.inr.injEq]; ext; dsimp; omega
  right_inv i := by dsimp only; split_ifs with hi <;> first | rfl | (ext; dsimp; omega)

private def splitNeOfLt {m ℓ : ℕ} (hℓ : ℓ ≤ m) (j : Fin m) (hj : j.val < ℓ) :
    Fin (ℓ - 1) ⊕ Fin (m - ℓ) ≃ {i : Fin m // i ≠ j} :=
  let j₀ : Fin ℓ := ⟨j.val, hj⟩
  let e1 : Fin (ℓ - 1) ⊕ Fin (m - ℓ) ≃ {x : Fin ℓ ⊕ Fin (m - ℓ) // x ≠ .inl j₀} :=
    { toFun := fun
        | .inl k => ⟨.inl (finEraseEquiv ℓ j₀ k).1, by simp [(finEraseEquiv ℓ j₀ k).2]⟩
        | .inr r => ⟨.inr r, by simp⟩
      invFun := fun
        | ⟨.inl k, hk⟩ => .inl ((finEraseEquiv ℓ j₀).symm ⟨k, by simpa using hk⟩)
        | ⟨.inr r, _⟩ => .inr r
      left_inv := fun | .inl k => by simp | .inr r => rfl
      right_inv := fun | ⟨.inl k, hk⟩ => by simp | ⟨.inr r, _⟩ => rfl }
  e1.trans ((finSplitEquiv hℓ).subtypeEquiv fun x ↦ by
    cases x with
    | inl k => simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff, finSplitEquiv, Equiv.coe_fn_mk, j₀]
    | inr r => simp only [ne_eq, reduceCtorEq, not_false_eq_true, Fin.ext_iff, finSplitEquiv,
        Equiv.coe_fn_mk, true_iff]; omega)

private lemma splitNeOfLt_inl_lt {m ℓ : ℕ} (hℓ : ℓ ≤ m) (j : Fin m) (hj : j.val < ℓ)
    (k : Fin (ℓ - 1)) : (splitNeOfLt hℓ j hj (.inl k)).1.val < ℓ :=
  ((finEraseEquiv ℓ ⟨j.val, hj⟩) k).1.isLt

private lemma splitNeOfLt_inr_ge {m ℓ : ℕ} (hℓ : ℓ ≤ m) (j : Fin m) (hj : j.val < ℓ)
    (r : Fin (m - ℓ)) : ℓ ≤ (splitNeOfLt hℓ j hj (.inr r)).1.val := by
  simp only [splitNeOfLt, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.subtypeEquiv_apply,
    finSplitEquiv]
  omega

private def splitNeOfLe {m ℓ : ℕ} (j : Fin m) (hj : ℓ ≤ j.val) :
    Fin ℓ ⊕ Fin (m - ℓ - 1) ≃ {i : Fin m // i ≠ j} :=
  have hℓm : ℓ ≤ m := by omega
  let r₀ : Fin (m - ℓ) := ⟨j.val - ℓ, by omega⟩
  let e1 : Fin ℓ ⊕ Fin (m - ℓ - 1) ≃ {x : Fin ℓ ⊕ Fin (m - ℓ) // x ≠ .inr r₀} :=
    { toFun := fun
        | .inl k => ⟨.inl k, by simp⟩
        | .inr r => ⟨.inr (finEraseEquiv (m - ℓ) r₀ r).1,
            by simp [(finEraseEquiv (m - ℓ) r₀ r).2]⟩
      invFun := fun
        | ⟨.inl k, _⟩ => .inl k
        | ⟨.inr r, hr⟩ => .inr ((finEraseEquiv (m - ℓ) r₀).symm ⟨r, by simpa using hr⟩)
      left_inv := fun | .inl k => rfl | .inr r => by simp
      right_inv := fun | ⟨.inl k, _⟩ => rfl | ⟨.inr r, hr⟩ => by simp }
  e1.trans ((finSplitEquiv hℓm).subtypeEquiv fun x ↦ by
    cases x with
    | inl k =>
      refine ⟨fun _ h ↦ ?_, fun _ h ↦ nomatch h⟩
      have hv := congrArg Fin.val h; dsimp [finSplitEquiv] at hv; omega
    | inr r =>
      refine ⟨fun h hr ↦ h ?_, fun h heq ↦ h ?_⟩
      · subst hr; exact congrArg Sum.inr (Fin.ext (Nat.add_sub_cancel_left ℓ r.val).symm)
      · injection heq with h'; subst h'; exact Fin.ext (by dsimp [finSplitEquiv, r₀]; omega))

private lemma splitNeOfLe_inl_lt {m ℓ : ℕ} (j : Fin m) (hj : ℓ ≤ j.val)
    (k : Fin ℓ) : (splitNeOfLe j hj (.inl k)).1.val < ℓ := k.isLt

private lemma splitNeOfLe_inr_ge {m ℓ : ℕ} (j : Fin m) (hj : ℓ ≤ j.val)
    (r : Fin (m - ℓ - 1)) : ℓ ≤ (splitNeOfLe j hj (.inr r)).1.val := by
  simp only [splitNeOfLe, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.subtypeEquiv_apply,
    finSplitEquiv]
  omega

private lemma binomial_prod_real_eq_sum (a b : ℕ) (q : unitInterval)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((binomial a q).prod (binomial b q)).real {uv : ℕ × ℕ | P uv} =
      ∑ u ∈ Finset.range (a + 1), ∑ v ∈ Finset.range (b + 1),
        (if P (u, v) then (1 : ℝ) else 0) *
          ((a.choose u : ℝ) * (q : ℝ) ^ u * (1 - (q : ℝ)) ^ (a - u)) *
          ((b.choose v : ℝ) * (q : ℝ) ^ v * (1 - (q : ℝ)) ^ (b - v)) := by
  have hS : MeasurableSet {uv : ℕ × ℕ | P uv} := .of_discrete
  have hind : ((binomial a q).prod (binomial b q)).real {uv : ℕ × ℕ | P uv} =
      ∫ x : ℕ × ℕ, {uv : ℕ × ℕ | P uv}.indicator (fun _ ↦ (1 : ℝ)) x ∂
        ((binomial a q).prod (binomial b q)) := (integral_indicator_one hS).symm
  rw [hind, integral_prod _ ((integrable_const (1 : ℝ)).indicator hS)]
  simp_rw [integral_binomial, ← Nat.range_succ_eq_Iic, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : P (u, v) <;> simp [h]

private lemma heterogeneousMajorityKernel_update_sub_aux {m ℓ : ℕ} (p : Fin m → ℝ)
    (j : Fin m) (δ : ℝ) :
    heterogeneousMajorityKernel m ℓ (Function.update p j (p j + δ)) -
      heterogeneousMajorityKernel m ℓ p =
      ∑ x : {i : Fin m // i ≠ j} → Bool,
        δ *
          (let u := ∑ i : {i : Fin m // i ≠ j}, if i.1.val < ℓ ∧ x i then 1 else 0
           let v := ∑ i : {i : Fin m // i ≠ j}, if ℓ ≤ i.1.val ∧ x i then 1 else 0
           if j.val < ℓ then majorityTieWeight (u + 1) v - majorityTieWeight u v
           else majorityTieWeight u (v + 1) - majorityTieWeight u v) *
        ∏ i : {i : Fin m // i ≠ j}, (if x i then p i.1 else 1 - p i.1) := by
  let e := coordSplitEquiv j
  rw [heterogeneousMajorityKernel_def, heterogeneousMajorityKernel_def,
    ← Equiv.sum_comp e, ← Equiv.sum_comp e,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let u : ℕ := ∑ i : {i : Fin m // i ≠ j}, if i.1.val < ℓ ∧ x i then 1 else 0
  let v : ℕ := ∑ i : {i : Fin m // i ≠ j}, if ℓ ≤ i.1.val ∧ x i then 1 else 0
  let W : ℝ := ∏ i : {i : Fin m // i ≠ j}, (if x i then p i.1 else 1 - p i.1)
  have hA : ∀ b : Bool,
      (∑ i : Fin m, if i.val < ℓ ∧ e (b, x) i then 1 else 0) =
        (if j.val < ℓ ∧ b then 1 else 0) + u := fun b ↦ by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    exact congrArg₂ (· + ·) (by simp [e, coordSplitEquiv])
      (Finset.sum_congr rfl fun i _ ↦ by simp [e, coordSplitEquiv, i.2])
  have hB : ∀ b : Bool,
      (∑ i : Fin m, if ℓ ≤ i.val ∧ e (b, x) i then 1 else 0) =
        (if ℓ ≤ j.val ∧ b then 1 else 0) + v := fun b ↦ by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    exact congrArg₂ (· + ·) (by simp [e, coordSplitEquiv])
      (Finset.sum_congr rfl fun i _ ↦ by simp [e, coordSplitEquiv, i.2])
  have hP : ∀ (q : Fin m → ℝ) (b : Bool),
      (∀ i : {i : Fin m // i ≠ j}, q i.1 = p i.1) →
      (∏ i : Fin m, if e (b, x) i then q i else 1 - q i) =
        (if b then q j else 1 - q j) * W := fun q b hq ↦ by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
    exact congrArg₂ (· * ·) (by simp [e, coordSplitEquiv])
      (Finset.prod_congr rfl fun i _ ↦ by simp [e, coordSplitEquiv, i.2, hq i])
  have hPu : ∀ b : Bool,
      (∏ i : Fin m, if e (b, x) i then Function.update p j (p j + δ) i
        else 1 - Function.update p j (p j + δ) i) =
        (if b then p j + δ else 1 - (p j + δ)) * W := fun b ↦ by
    simpa [Function.update_self] using
      hP (Function.update p j (p j + δ)) b (fun i ↦ Function.update_of_ne i.2 _ _)
  have hPp : ∀ b : Bool,
      (∏ i : Fin m, if e (b, x) i then p i else 1 - p i) =
        (if b then p j else 1 - p j) * W := fun b ↦ hP p b (fun _ ↦ rfl)
  dsimp only
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp only [hA, hB, hPu, hPp, ↓reduceIte, Bool.false_eq_true, and_false, and_true, zero_add]
  by_cases hj : j.val < ℓ
  · have hnot : ¬ ℓ ≤ j.val := Nat.not_le.mpr hj
    have hu : 1 + u = u + 1 := Nat.add_comm 1 u
    simp only [hj, hnot, ↓reduceIte, zero_add, hu]; ring
  · have hle : ℓ ≤ j.val := Nat.not_lt.mp hj
    have hv : 1 + v = v + 1 := Nat.add_comm 1 v
    simp only [hj, hle, ↓reduceIte, zero_add, hv]; ring

/-- Coordinate-perturbation difference of `heterogeneousMajorityKernel` when perturbing a
$B$-child coordinate $j < \ell$ by $\delta$. -/
theorem heterogeneousMajorityKernel_update_sub_of_lt {m ℓ : ℕ} (p : Fin m → ℝ)
    (j : Fin m) (hj : j.val < ℓ) (δ : ℝ) :
    heterogeneousMajorityKernel m ℓ (Function.update p j (p j + δ)) -
      heterogeneousMajorityKernel m ℓ p =
      (δ / 2) * ∑ x : {i : Fin m // i ≠ j} → Bool,
        (if (∑ i : {i : Fin m // i ≠ j}, if i.1.val < ℓ ∧ x i then 1 else 0) =
              (∑ i : {i : Fin m // i ≠ j}, if ℓ ≤ i.1.val ∧ x i then 1 else 0) ∨
            (∑ i : {i : Fin m // i ≠ j}, if i.1.val < ℓ ∧ x i then 1 else 0) + 1 =
              (∑ i : {i : Fin m // i ≠ j}, if ℓ ≤ i.1.val ∧ x i then 1 else 0)
         then (1 : ℝ) else 0) *
        ∏ i : {i : Fin m // i ≠ j}, (if x i then p i.1 else 1 - p i.1) := by
  rw [heterogeneousMajorityKernel_update_sub_aux, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  simp only [hj, ↓reduceIte, majorityTieWeight_add_one_left_sub]
  split_ifs <;> ring

private lemma kernel_update_lt_double_sum {m ℓ : ℕ} (hℓ : ℓ ≤ m) (q : ℝ)
    (j : Fin m) (hj : j.val < ℓ) (δ : ℝ) :
    heterogeneousMajorityKernel m ℓ (Function.update (fun _ ↦ q) j (q + δ)) -
      heterogeneousMajorityKernel m ℓ (fun _ ↦ q) =
      (δ / 2) *
        ((∑ u ∈ Finset.range (ℓ - 1 + 1), ∑ v ∈ Finset.range (m - ℓ + 1),
            (if u = v then (1 : ℝ) else 0) *
              (((ℓ - 1).choose u : ℝ) * q ^ u * (1 - q) ^ (ℓ - 1 - u)) *
              (((m - ℓ).choose v : ℝ) * q ^ v * (1 - q) ^ (m - ℓ - v))) +
         (∑ u ∈ Finset.range (ℓ - 1 + 1), ∑ v ∈ Finset.range (m - ℓ + 1),
            (if u + 1 = v then (1 : ℝ) else 0) *
              (((ℓ - 1).choose u : ℝ) * q ^ u * (1 - q) ^ (ℓ - 1 - u)) *
              (((m - ℓ).choose v : ℝ) * q ^ v * (1 - q) ^ (m - ℓ - v)))) := by
  rw [heterogeneousMajorityKernel_update_sub_of_lt _ j hj δ]
  congr 1
  rw [sum_ne_hypercube_bernoulli j (splitNeOfLt hℓ j hj)
    (splitNeOfLt_inl_lt hℓ j hj) (splitNeOfLt_inr_ge hℓ j hj) q
    (fun u v ↦ if u = v ∨ u + 1 = v then (1 : ℝ) else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h1 : u = v
  · simp [h1]
  · by_cases h2 : u + 1 = v <;> simp [h1, h2]

/-- Specialization of `heterogeneousMajorityKernel_update_sub_of_lt` to constant success
probability $q \in [0, 1]$, expressed via product binomial probabilities. -/
theorem heterogeneousMajorityKernel_update_sub_const_of_lt {m ℓ : ℕ} (hℓ : ℓ ≤ m)
    (q : unitInterval) (j : Fin m) (hj : j.val < ℓ) (δ : ℝ) :
    heterogeneousMajorityKernel m ℓ (Function.update (fun _ ↦ (q : ℝ)) j ((q : ℝ) + δ)) -
      heterogeneousMajorityKernel m ℓ (fun _ ↦ (q : ℝ)) =
      (δ / 2) *
        (((binomial (ℓ - 1) q).prod (binomial (m - ℓ) q)).real {uv : ℕ × ℕ | uv.1 = uv.2} +
         ((binomial (ℓ - 1) q).prod (binomial (m - ℓ) q)).real
           {uv : ℕ × ℕ | uv.1 + 1 = uv.2}) := by
  rw [kernel_update_lt_double_sum hℓ (q : ℝ) j hj δ,
    binomial_prod_real_eq_sum (ℓ - 1) (m - ℓ) q (fun uv ↦ uv.1 = uv.2),
    binomial_prod_real_eq_sum (ℓ - 1) (m - ℓ) q (fun uv ↦ uv.1 + 1 = uv.2)]

/-- Coordinate-perturbation difference of `heterogeneousMajorityKernel` when perturbing an
$R$-child coordinate $j \ge \ell$ by $\delta$. -/
theorem heterogeneousMajorityKernel_update_sub_of_le {m ℓ : ℕ} (p : Fin m → ℝ)
    (j : Fin m) (hj : ℓ ≤ j.val) (δ : ℝ) :
    heterogeneousMajorityKernel m ℓ (Function.update p j (p j + δ)) -
      heterogeneousMajorityKernel m ℓ p =
      -(δ / 2) * ∑ x : {i : Fin m // i ≠ j} → Bool,
        (if (∑ i : {i : Fin m // i ≠ j}, if i.1.val < ℓ ∧ x i then 1 else 0) =
              (∑ i : {i : Fin m // i ≠ j}, if ℓ ≤ i.1.val ∧ x i then 1 else 0) + 1 ∨
            (∑ i : {i : Fin m // i ≠ j}, if i.1.val < ℓ ∧ x i then 1 else 0) =
              (∑ i : {i : Fin m // i ≠ j}, if ℓ ≤ i.1.val ∧ x i then 1 else 0)
         then (1 : ℝ) else 0) *
        ∏ i : {i : Fin m // i ≠ j}, (if x i then p i.1 else 1 - p i.1) := by
  rw [heterogeneousMajorityKernel_update_sub_aux, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  simp only [Nat.not_lt.mpr hj, ↓reduceIte, majorityTieWeight_add_one_right_sub]
  split_ifs <;> ring

private lemma kernel_update_le_double_sum {m ℓ : ℕ} (q : ℝ)
    (j : Fin m) (hj : ℓ ≤ j.val) (δ : ℝ) :
    heterogeneousMajorityKernel m ℓ (Function.update (fun _ ↦ q) j (q + δ)) -
      heterogeneousMajorityKernel m ℓ (fun _ ↦ q) =
      -(δ / 2) *
        ((∑ u ∈ Finset.range (ℓ + 1), ∑ v ∈ Finset.range (m - ℓ - 1 + 1),
            (if u = v + 1 then (1 : ℝ) else 0) *
              ((ℓ.choose u : ℝ) * q ^ u * (1 - q) ^ (ℓ - u)) *
              (((m - ℓ - 1).choose v : ℝ) * q ^ v * (1 - q) ^ (m - ℓ - 1 - v))) +
         (∑ u ∈ Finset.range (ℓ + 1), ∑ v ∈ Finset.range (m - ℓ - 1 + 1),
            (if u = v then (1 : ℝ) else 0) *
              ((ℓ.choose u : ℝ) * q ^ u * (1 - q) ^ (ℓ - u)) *
              (((m - ℓ - 1).choose v : ℝ) * q ^ v * (1 - q) ^ (m - ℓ - 1 - v)))) := by
  rw [heterogeneousMajorityKernel_update_sub_of_le _ j hj δ]
  congr 1
  rw [sum_ne_hypercube_bernoulli j (splitNeOfLe j hj)
    (splitNeOfLe_inl_lt j hj) (splitNeOfLe_inr_ge j hj) q
    (fun u v ↦ if u = v + 1 ∨ u = v then (1 : ℝ) else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h1 : u = v + 1
  · simp [h1]
  · by_cases h2 : u = v <;> simp [h1, h2]

/-- Specialization of `heterogeneousMajorityKernel_update_sub_of_le` to constant success
probability $q \in [0, 1]$, expressed via product binomial probabilities. -/
theorem heterogeneousMajorityKernel_update_sub_const_of_le {m ℓ : ℕ}
    (q : unitInterval) (j : Fin m) (hj : ℓ ≤ j.val) (δ : ℝ) :
    heterogeneousMajorityKernel m ℓ (Function.update (fun _ ↦ (q : ℝ)) j ((q : ℝ) + δ)) -
      heterogeneousMajorityKernel m ℓ (fun _ ↦ (q : ℝ)) =
      -(δ / 2) *
        (((binomial ℓ q).prod (binomial (m - ℓ - 1) q)).real
            {uv : ℕ × ℕ | uv.1 = uv.2 + 1} +
         ((binomial ℓ q).prod (binomial (m - ℓ - 1) q)).real {uv : ℕ × ℕ | uv.1 = uv.2}) := by
  rw [kernel_update_le_double_sum (q : ℝ) j hj δ,
    binomial_prod_real_eq_sum ℓ (m - ℓ - 1) q (fun uv ↦ uv.1 = uv.2 + 1),
    binomial_prod_real_eq_sum ℓ (m - ℓ - 1) q (fun uv ↦ uv.1 = uv.2)]

private lemma choose_pred_mul_eq {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    n * (n - 1).choose r = (n - r) * n.choose r := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp [Nat.choose_eq_zero_of_lt (by omega : r - 1 < r)]
  · have hsub1 : n - r = (n - 1 - r) + 1 := by omega
    have h1 : n.choose r = n.choose (n - r) := (Nat.choose_symm hr).symm
    have h2 : (n - 1).choose r = (n - 1).choose (n - 1 - r) :=
      (Nat.choose_symm (by omega)).symm
    have hn1 : n = (n - 1) + 1 := by omega
    calc
      n * (n - 1).choose r
        = ((n - 1) + 1) * (n - 1).choose (n - 1 - r) := by rw [← hn1, h2]
      _ = ((n - 1) + 1).choose ((n - 1 - r) + 1) * ((n - 1 - r) + 1) :=
          Nat.add_one_mul_choose_eq (n - 1) (n - 1 - r)
      _ = (n - r) * n.choose r := by rw [← hn1, ← hsub1, ← h1, mul_comm]

private lemma double_sum_diag_eq {A B : ℕ} (f : ℕ → ℝ) (g : ℕ → ℝ) (hAB : A ≤ B) :
    (∑ u ∈ Finset.range (A + 1), ∑ v ∈ Finset.range (B + 1),
      (if u = v then (1 : ℝ) else 0) * f u * g v) =
      ∑ r ∈ Finset.range (A + 1), f r * g r := by
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [Finset.sum_eq_single r]
  · simp
  · intro v _ hvr; simp [Ne.symm hvr]
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))

private lemma double_sum_subdiag_eq {A B : ℕ} (f : ℕ → ℝ) (g : ℕ → ℝ) (hAB : A < B) :
    (∑ u ∈ Finset.range (A + 1), ∑ v ∈ Finset.range (B + 1),
      (if u + 1 = v then (1 : ℝ) else 0) * f u * g v) =
      ∑ r ∈ Finset.range (A + 1), f r * g (r + 1) := by
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [Finset.sum_eq_single (r + 1)]
  · simp
  · intro v _ hvr; simp [Ne.symm hvr]
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))

private lemma double_sum_superdiag_eq {A B : ℕ} (f : ℕ → ℝ) (g : ℕ → ℝ) (hAB : A ≤ B + 1) :
    (∑ u ∈ Finset.range (A + 1), ∑ v ∈ Finset.range (B + 1),
      (if u = v + 1 then (1 : ℝ) else 0) * f u * g v) =
      ∑ r ∈ Finset.range A, f (r + 1) * g r := by
  rw [Finset.sum_range_succ']
  have h0 : (∑ v ∈ Finset.range (B + 1),
      (if (0 : ℕ) = v + 1 then (1 : ℝ) else 0) * f 0 * g v) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by simp
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [Finset.sum_eq_single r]
  · simp
  · intro v _ hvr; simp [hvr.symm]
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))

private lemma hasDerivAt_heterogeneousMajorityKernel_diag_raw (m ℓ : ℕ) (q : ℝ) :
    HasDerivAt (fun x : ℝ ↦ heterogeneousMajorityKernel m ℓ (fun _ ↦ x))
      (∑ j : Fin m,
        (heterogeneousMajorityKernel m ℓ (Function.update (fun _ ↦ q) j (q + 1)) -
          heterogeneousMajorityKernel m ℓ (fun _ ↦ q)))
      q := by
  have hfun : (fun x : ℝ ↦ heterogeneousMajorityKernel m ℓ (fun _ ↦ x)) =
      fun x : ℝ ↦ ∑ c : Fin m → Bool,
        majorityTieWeight
          (∑ i : Fin m, if i.val < ℓ ∧ c i then 1 else 0)
          (∑ i : Fin m, if ℓ ≤ i.val ∧ c i then 1 else 0) *
        ∏ i : Fin m, (if c i then x else 1 - x) := by funext x; rfl
  rw [hfun]
  have hterm : ∀ c ∈ (Finset.univ : Finset (Fin m → Bool)),
      HasDerivAt
        (fun x : ℝ ↦
          majorityTieWeight
            (∑ i : Fin m, if i.val < ℓ ∧ c i then 1 else 0)
            (∑ i : Fin m, if ℓ ≤ i.val ∧ c i then 1 else 0) *
          ∏ i : Fin m, (if c i then x else 1 - x))
        (majorityTieWeight
          (∑ i : Fin m, if i.val < ℓ ∧ c i then 1 else 0)
          (∑ i : Fin m, if ℓ ≤ i.val ∧ c i then 1 else 0) *
          ∑ j : Fin m, (∏ i ∈ Finset.univ.erase j, (if c i then q else 1 - q)) *
            (if c j then (1 : ℝ) else -1))
        q := fun c _ ↦ by
    have hprod : HasDerivAt (fun x : ℝ ↦ ∏ i : Fin m, (if c i then x else 1 - x))
        (∑ j : Fin m, (∏ i ∈ Finset.univ.erase j, (if c i then q else 1 - q)) *
          (if c j then (1 : ℝ) else -1)) q := by
      have h := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin m)))
        (f := fun i x ↦ if c i then x else 1 - x)
        (f' := fun i ↦ if c i then (1 : ℝ) else -1) (x := q) fun i _ ↦ by
          cases hci : c i
          · simpa using (hasDerivAt_id' q).const_sub (1 : ℝ)
          · simpa using hasDerivAt_id' q
      have hpfun : (∏ i : Fin m, fun x : ℝ ↦ if c i then x else 1 - x) =
          fun x : ℝ ↦ ∏ i : Fin m, (if c i then x else 1 - x) := by
        funext x; simp [Finset.prod_apply]
      rw [hpfun] at h; simpa [smul_eq_mul] using h
    exact hprod.const_mul _
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [heterogeneousMajorityKernel_def, heterogeneousMajorityKernel_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hprod_upd :
      (∏ i : Fin m, if c i then Function.update (fun _ ↦ q) j (q + 1) i
        else 1 - Function.update (fun _ ↦ q) j (q + 1) i) =
      (if c j then q + 1 else 1 - (q + 1)) *
        ∏ i ∈ Finset.univ.erase j, (if c i then q else 1 - q) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    exact congrArg₂ (· * ·) rfl
      (Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  have hprod_base :
      (∏ i : Fin m, if c i then q else 1 - q) =
      (if c j then q else 1 - q) *
        ∏ i ∈ Finset.univ.erase j, (if c i then q else 1 - q) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  rw [hprod_upd, hprod_base]
  cases c j <;> simp <;> ring

/-- Russo diagonal derivative formula for $q \mapsto f_m^\ell(q, \dots, q)$ on all of $\mathbb{R}$
when $2\ell < m$:
$\frac{d}{dq} f_m^\ell(q, \dots, q) =
-\frac{m - 2\ell}{2} \sum_{r=0}^\ell \binom{m - \ell}{r} \binom{\ell}{r} q^{2r}
(1 - q)^{m - 1 - 2r}$. -/
theorem hasDerivAt_heterogeneousMajorityKernel_diag {m ℓ : ℕ} (hℓ : 2 * ℓ < m) (q : ℝ) :
    HasDerivAt (fun x : ℝ ↦ heterogeneousMajorityKernel m ℓ (fun _ ↦ x))
      (-(((m - 2 * ℓ : ℕ) : ℝ) / 2) *
        ∑ r ∈ Finset.range (ℓ + 1),
          ((m - ℓ).choose r : ℝ) * (ℓ.choose r : ℝ) *
            q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r))
      q := by
  refine (hasDerivAt_heterogeneousMajorityKernel_diag_raw m ℓ q).congr_deriv ?_
  have hℓm : ℓ ≤ m := by omega
  let s := finSplitEquiv hℓm
  rw [← s.sum_comp, Fintype.sum_sum_type]
  have hbern : ∀ (a b u v : ℕ),
      ((a.choose u : ℝ) * q ^ u * (1 - q) ^ (a - u)) *
          ((b.choose v : ℝ) * q ^ v * (1 - q) ^ (b - v)) =
        (a.choose u : ℝ) * (b.choose v : ℝ) *
          q ^ (u + v) * (1 - q) ^ ((a - u) + (b - v)) := fun a b u v ↦ by
    calc
      _ = (a.choose u : ℝ) * (b.choose v : ℝ) *
            (q ^ u * q ^ v) * ((1 - q) ^ (a - u) * (1 - q) ^ (b - v)) := by ring
      _ = _ := by rw [← pow_add, ← pow_add]
  have hge_term : ∀ k : Fin (m - ℓ),
      heterogeneousMajorityKernel m ℓ
          (Function.update (fun _ ↦ q) (s (.inr k)) (q + 1)) -
        heterogeneousMajorityKernel m ℓ (fun _ ↦ q) =
      -(1 / 2 : ℝ) *
        ((∑ r ∈ Finset.range (ℓ + 1),
            (ℓ.choose r : ℝ) * ((m - ℓ - 1).choose r : ℝ) *
              q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r)) +
         ∑ r ∈ Finset.range ℓ,
            (ℓ.choose (r + 1) : ℝ) * ((m - ℓ - 1).choose r : ℝ) *
              q ^ (2 * r + 1) * (1 - q) ^ (m - 2 - 2 * r)) := fun k ↦ by
    have hj : ℓ ≤ (s (.inr k)).val := by dsimp [s, finSplitEquiv]; omega
    rw [kernel_update_le_double_sum q (s (.inr k)) hj 1,
      double_sum_superdiag_eq _ _ (by omega), double_sum_diag_eq _ _ (by omega), add_comm]
    congr 2
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [hbern, show r + r = 2 * r by omega,
        show (ℓ - r) + (m - ℓ - 1 - r) = m - 1 - 2 * r by omega]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [hbern, show (r + 1) + r = 2 * r + 1 by omega,
        show (ℓ - (r + 1)) + (m - ℓ - 1 - r) = m - 2 - 2 * r by omega]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · simp_rw [hge_term]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.range_zero, add_zero,
      Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one, mul_zero,
      Nat.sub_zero, pow_zero, mul_one, one_mul]; ring
  · have hlt_term : ∀ i : Fin ℓ,
        heterogeneousMajorityKernel m ℓ
            (Function.update (fun _ ↦ q) (s (.inl i)) (q + 1)) -
          heterogeneousMajorityKernel m ℓ (fun _ ↦ q) =
        (1 / 2 : ℝ) *
          ((∑ r ∈ Finset.range (ℓ + 1),
              ((ℓ - 1).choose r : ℝ) * ((m - ℓ).choose r : ℝ) *
                q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r)) +
           ∑ r ∈ Finset.range ℓ,
              ((ℓ - 1).choose r : ℝ) * ((m - ℓ).choose (r + 1) : ℝ) *
                q ^ (2 * r + 1) * (1 - q) ^ (m - 2 - 2 * r)) := fun i ↦ by
      rw [kernel_update_lt_double_sum hℓm q (s (.inl i)) i.isLt 1,
        double_sum_diag_eq _ _ (by omega), double_sum_subdiag_eq _ _ (by omega),
        show ℓ - 1 + 1 = ℓ by omega]
      congr 2
      · rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : ℓ - 1 < ℓ)]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [hbern, show r + r = 2 * r by omega,
          show (ℓ - 1 - r) + (m - ℓ - r) = m - 1 - 2 * r by omega]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [hbern, show r + (r + 1) = 2 * r + 1 by omega,
          show (ℓ - 1 - r) + (m - ℓ - (r + 1)) = m - 2 - 2 * r by omega]
    simp_rw [hlt_term, hge_term]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcancel_odd :
        (ℓ : ℝ) * (∑ r ∈ Finset.range ℓ,
          ((ℓ - 1).choose r : ℝ) * ((m - ℓ).choose (r + 1) : ℝ) *
            q ^ (2 * r + 1) * (1 - q) ^ (m - 2 - 2 * r)) =
        ((m - ℓ : ℕ) : ℝ) * (∑ r ∈ Finset.range ℓ,
          (ℓ.choose (r + 1) : ℝ) * ((m - ℓ - 1).choose r : ℝ) *
            q ^ (2 * r + 1) * (1 - q) ^ (m - 2 - 2 * r)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 : ℓ * (ℓ - 1).choose r = ℓ.choose (r + 1) * (r + 1) := by
        have h := Nat.add_one_mul_choose_eq (ℓ - 1) r; rwa [show ℓ - 1 + 1 = ℓ by omega] at h
      have h2 : (m - ℓ) * (m - ℓ - 1).choose r = (m - ℓ).choose (r + 1) * (r + 1) := by
        have h := Nat.add_one_mul_choose_eq (m - ℓ - 1) r
        rwa [show m - ℓ - 1 + 1 = m - ℓ by omega] at h
      have hreal : (ℓ : ℝ) * ((ℓ - 1).choose r : ℝ) * ((m - ℓ).choose (r + 1) : ℝ) =
          ((m - ℓ : ℕ) : ℝ) * (ℓ.choose (r + 1) : ℝ) * ((m - ℓ - 1).choose r : ℝ) := by
        exact_mod_cast (show ℓ * (ℓ - 1).choose r * (m - ℓ).choose (r + 1) =
          (m - ℓ) * ℓ.choose (r + 1) * (m - ℓ - 1).choose r by
            calc
              _ = ℓ.choose (r + 1) * ((m - ℓ).choose (r + 1) * (r + 1)) := by rw [h1]; ring
              _ = ℓ.choose (r + 1) * ((m - ℓ) * (m - ℓ - 1).choose r) := by rw [h2]
              _ = _ := by ring)
      linear_combination (q ^ (2 * r + 1) * (1 - q) ^ (m - 2 - 2 * r)) * hreal
    have heven :
        (ℓ : ℝ) * (∑ r ∈ Finset.range (ℓ + 1),
          ((ℓ - 1).choose r : ℝ) * ((m - ℓ).choose r : ℝ) *
            q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r)) -
        ((m - ℓ : ℕ) : ℝ) * (∑ r ∈ Finset.range (ℓ + 1),
          (ℓ.choose r : ℝ) * ((m - ℓ - 1).choose r : ℝ) *
            q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r)) =
        -(((m - 2 * ℓ : ℕ) : ℝ)) * ∑ r ∈ Finset.range (ℓ + 1),
          ((m - ℓ).choose r : ℝ) * (ℓ.choose r : ℝ) *
            q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hr
      have h1 : (ℓ : ℝ) * ((ℓ - 1).choose r : ℝ) = ((ℓ - r : ℕ) : ℝ) * (ℓ.choose r : ℝ) := by
        exact_mod_cast choose_pred_mul_eq (n := ℓ) (r := r) (by omega) hr
      have h2 : ((m - ℓ : ℕ) : ℝ) * ((m - ℓ - 1).choose r : ℝ) =
          ((m - ℓ - r : ℕ) : ℝ) * ((m - ℓ).choose r : ℝ) := by
        exact_mod_cast choose_pred_mul_eq (n := m - ℓ) (r := r) (by omega) (by omega)
      have hdiff : ((ℓ - r : ℕ) : ℝ) - ((m - ℓ - r : ℕ) : ℝ) = -(((m - 2 * ℓ : ℕ) : ℝ)) := by
        rw [Nat.cast_sub hr, Nat.cast_sub (by omega), Nat.cast_sub hℓm, Nat.cast_sub (by omega)]
        push_cast; ring
      linear_combination (((m - ℓ).choose r : ℝ) * q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r)) * h1 -
        ((ℓ.choose r : ℝ) * q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r)) * h2 +
        (((m - ℓ).choose r : ℝ) * (ℓ.choose r : ℝ) * q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r)) *
          hdiff
    linear_combination (1 / 2 : ℝ) * hcancel_odd + (1 / 2 : ℝ) * heven

/-- Exact derivative of `majorityKernelEqualPoly m ℓ` on $\mathbb{R}$ when $2\ell < m$. -/
theorem hasDerivAt_majorityKernelEqualPoly {m ℓ : ℕ} (hℓ : 2 * ℓ < m) (q : ℝ) :
    HasDerivAt (majorityKernelEqualPoly m ℓ)
      (-(((m - 2 * ℓ : ℕ) : ℝ) / 2) *
        ∑ r ∈ Finset.range (ℓ + 1),
          ((m - ℓ).choose r : ℝ) * (ℓ.choose r : ℝ) *
            q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r))
      q :=
  hasDerivAt_heterogeneousMajorityKernel_diag hℓ q

/-- Derivative within $[0, 1]$ of the equal-success `majorityKernel` as a function of
$q \in [0, 1]$ when $2\ell < m$. -/
theorem hasDerivWithinAt_majorityKernel_equal {m ℓ : ℕ} (hℓ : 2 * ℓ < m)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then majorityKernel m ⟨x, hx⟩ ⟨x, hx⟩ ℓ else 0)
      (-(((m - 2 * ℓ : ℕ) : ℝ) / 2) *
        ∑ r ∈ Finset.range (ℓ + 1),
          ((m - ℓ).choose r : ℝ) * (ℓ.choose r : ℝ) *
            q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r))
      (Set.Icc 0 1) q := by
  have hℓm : ℓ ≤ m := by omega
  refine ((hasDerivAt_majorityKernelEqualPoly hℓ q).hasDerivWithinAt (s := Set.Icc 0 1)).congr
    (fun x hx ↦ ?_) ?_
  · simp only [hx, ↓reduceDIte]; exact (majorityKernelEqualPoly_coe ⟨x, hx⟩ hℓm).symm
  · simp only [hq, ↓reduceDIte]; exact (majorityKernelEqualPoly_coe ⟨q, hq⟩ hℓm).symm

/-- For $2\ell < m$ and $q \in (0, 1)$, the derivative of `majorityKernelEqualPoly m ℓ` at $q$ is
strictly negative. -/
theorem deriv_majorityKernelEqualPoly_neg {m ℓ : ℕ} (hℓ : 2 * ℓ < m)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (majorityKernelEqualPoly m ℓ) q < 0 := by
  rw [(hasDerivAt_majorityKernelEqualPoly hℓ q).deriv]
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hsum_pos :
      0 < ∑ r ∈ Finset.range (ℓ + 1),
        ((m - ℓ).choose r : ℝ) * (ℓ.choose r : ℝ) *
          q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r) := by
    refine lt_of_lt_of_le (pow_pos h1q (m - 1)) ?_
    simpa using Finset.single_le_sum
      (f := fun r ↦ ((m - ℓ).choose r : ℝ) * (ℓ.choose r : ℝ) *
        q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r))
      (fun r _ ↦ by positivity [hq.1, h1q])
      (Finset.mem_range.mpr (Nat.zero_lt_succ ℓ))
  have hcoeff : -(((m - 2 * ℓ : ℕ) : ℝ) / 2) < 0 := by
    have hpos : (0 : ℝ) < ((m - 2 * ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  exact mul_neg_of_neg_of_pos hcoeff hsum_pos


/-- Reflection symmetry of `majorityKernelEqualPoly` across $k \mapsto m - k$ on $\mathbb{R}$. -/
theorem majorityKernelEqualPoly_symm {m k : ℕ} (hk : k ≤ m) (q : ℝ) :
    majorityKernelEqualPoly m (m - k) q = 1 - majorityKernelEqualPoly m k q := by
  rw [majorityKernelEqualPoly_def, majorityKernelEqualPoly_def,
    heterogeneousMajorityKernel_def, heterogeneousMajorityKernel_def]
  let rev : Fin m ≃ Fin m :=
    { toFun := fun i ↦ ⟨m - 1 - i.val, by omega⟩
      invFun := fun i ↦ ⟨m - 1 - i.val, by omega⟩
      left_inv := fun i ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  let e : (Fin m → Bool) ≃ (Fin m → Bool) := Equiv.arrowCongr rev (Equiv.refl Bool)
  have hA : ∀ x : Fin m → Bool,
      (∑ i : Fin m, if i.val < m - k ∧ e x i then 1 else 0) =
        ∑ i : Fin m, if k ≤ i.val ∧ x i then 1 else 0 := fun x ↦ by
    rw [← rev.sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : (rev i).val < m - k ↔ k ≤ i.val := by dsimp [rev]; omega
    simp [hiff, e, Equiv.arrowCongr]
  have hB : ∀ x : Fin m → Bool,
      (∑ i : Fin m, if m - k ≤ i.val ∧ e x i then 1 else 0) =
        ∑ i : Fin m, if i.val < k ∧ x i then 1 else 0 := fun x ↦ by
    rw [← rev.sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : m - k ≤ (rev i).val ↔ i.val < k := by dsimp [rev]; omega
    simp [hiff, e, Equiv.arrowCongr]
  have hP : ∀ x : Fin m → Bool,
      (∏ i : Fin m, if e x i then q else 1 - q) =
        ∏ i : Fin m, if x i then q else 1 - q := fun x ↦ by
    rw [← rev.prod_comp]; refine Finset.prod_congr rfl fun i _ ↦ by simp [e, Equiv.arrowCongr]
  have hsum_one : (∑ x : Fin m → Bool, ∏ i : Fin m, (if x i then q else 1 - q)) = 1 := by
    have h := sum_bool_hypercube_bernoulli m q (fun _ ↦ (1 : ℝ))
    simp only [one_mul] at h
    have hbin := add_pow q (1 - q) m
    rw [add_sub_cancel, one_pow] at hbin
    rw [h]; exact (Finset.sum_congr rfl fun a _ ↦ by ring).trans hbin.symm
  rw [← Equiv.sum_comp e]
  have hterm :
      (∑ x : Fin m → Bool,
        majorityTieWeight
          (∑ i : Fin m, if i.val < m - k ∧ e x i then 1 else 0)
          (∑ i : Fin m, if m - k ≤ i.val ∧ e x i then 1 else 0) *
        ∏ i : Fin m, if e x i then q else 1 - q) =
      ∑ x : Fin m → Bool,
        ((∏ i : Fin m, if x i then q else 1 - q) -
          majorityTieWeight
            (∑ i : Fin m, if i.val < k ∧ x i then 1 else 0)
            (∑ i : Fin m, if k ≤ i.val ∧ x i then 1 else 0) *
          ∏ i : Fin m, if x i then q else 1 - q) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [hA, hB, hP, majorityTieWeight_swap]; ring
  rw [hterm, Finset.sum_sub_distrib, hsum_one]


/-- `majorityKernelEqualPoly m ℓ` is differentiable at every $q \in \mathbb{R}$. -/
theorem differentiableAt_majorityKernelEqualPoly (m ℓ : ℕ) (q : ℝ) :
    DifferentiableAt ℝ (majorityKernelEqualPoly m ℓ) q :=
  (hasDerivAt_heterogeneousMajorityKernel_diag_raw m ℓ q).differentiableAt

end Papers.arxiv_2405_12418

end
