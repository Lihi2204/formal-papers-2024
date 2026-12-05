module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, William Cocke, Andrew
   Misseldine, Geetha Venkataraman, "Exponent-Critical Groups", arXiv:2401.07834,
   https://arxiv.org/abs/2401.07834, DOI: https://doi.org/10.1515/jgth-2024-0177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.Frattini
public import Mathlib.Data.List.Intervals

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Tactic.Group

/-!
# Right-Conjugation Commutators and Abelian Maximal Subgroup Identities

This module develops right-conjugation commutators $[x, y] = x^{-1} y^{-1} x y$ and iterated right
commutators $[x, _i b]$ together with the power, conjugation, and prime-fold commutator identities
on abelian maximal subgroups of finite $p$-groups used in Simon R. Blackburn, William Cocke,
Andrew Misseldine, and Geetha Venkataraman, *Exponent-Critical Groups* (`arXiv:2401.07834`).

## Main declarations

* `Papers.arxiv_2401_07834.rightComm`, `Papers.arxiv_2401_07834.iterRightComm`: right
  commutator $[x, y] = x^{-1} y^{-1} x y$ and iterated right commutator $[x, _i b]$.
* `Papers.arxiv_2401_07834.normalAbelianCommEnd`,
  `Papers.arxiv_2401_07834.mul_pow_eq_of_normal_commutative`,
  `Papers.arxiv_2401_07834.conj_pow_eq_of_normal_commutative`,
  `Papers.arxiv_2401_07834.iterRightComm_eq_of_pow_mem_normal_commutative`,
  `Papers.arxiv_2401_07834.iterRightComm_eq_list_prod_of_pow_mem`: commutator endomorphism and
  power/conjugation identities on normal abelian subgroups.
* `Papers.arxiv_2401_07834.abelianMaximalCommHom`,
  `Papers.arxiv_2401_07834.mul_pow_eq_of_isCoatom`,
  `Papers.arxiv_2401_07834.conj_pow_eq_of_isCoatom`,
  `Papers.arxiv_2401_07834.iterRightComm_prime_eq_of_isCoatom`,
  `Papers.arxiv_2401_07834.iterRightComm_prime_eq_list_prod_of_isCoatom`: specialization to
  abelian maximal subgroups of finite $p$-groups.

## Source correspondence

* `main.tex`:
  * `\label{lem:abelian_index_p_facts}` (Lemma 4.4), `\label{eqn:power}` (Eq. 4.1),
    `\label{eqn:b_order}` (Eq. 4.2), `\label{eqn:conj}` (Eq. 4.3):
    `Papers.arxiv_2401_07834.abelianMaximalCommHom`,
    `Papers.arxiv_2401_07834.mul_pow_eq_of_isCoatom`,
    `Papers.arxiv_2401_07834.conj_pow_eq_of_isCoatom`,
    `Papers.arxiv_2401_07834.iterRightComm_prime_eq_of_isCoatom`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2401_07834

open scoped commutatorElement IsMulCommutative

/-! ### 1. Right-Conjugation Commutators and Iterated Commutators -/

section RightComm

variable {G : Type*} [Group G]

/-- The right-conjugation commutator $[x, y] = x^{-1} y^{-1} x y$ in a group `G`. -/
def rightComm (x y : G) : G := x⁻¹ * y⁻¹ * x * y

/-- Definitional expansion of `rightComm`. -/
theorem rightComm_def (x y : G) : rightComm x y = x⁻¹ * y⁻¹ * x * y := by rfl

@[simp, grind =] theorem rightComm_one_left (y : G) : rightComm (1 : G) y = 1 := by
  simp [rightComm_def]

@[simp, grind =] theorem rightComm_one_right (x : G) : rightComm x (1 : G) = 1 := by
  simp [rightComm_def]

@[simp, grind =] theorem rightComm_self (x : G) : rightComm x x = 1 := by rw [rightComm_def]; group

/-- Right conjugation satisfies $b^{-1} x b = x \cdot [x, b]$. -/
theorem conj_eq_mul_rightComm (x b : G) : b⁻¹ * x * b = x * rightComm x b := by
  rw [rightComm_def]; group

/-- Inverting `rightComm` swaps its arguments: $[x, y]^{-1} = [y, x]$. -/
theorem inv_rightComm (x y : G) : (rightComm x y)⁻¹ = rightComm y x := by
  rw [rightComm_def, rightComm_def]; group

/-- Bridge to `commutatorElement`: `rightComm x y = ⁅x⁻¹, y⁻¹⁆`. -/
theorem rightComm_eq_commutatorElement_inv (x y : G) : rightComm x y = ⁅x⁻¹, y⁻¹⁆ := by
  rw [rightComm_def, commutatorElement_def]; group

/-- Bridge from `commutatorElement`: `⁅x, y⁆ = rightComm x⁻¹ y⁻¹`. -/
theorem commutatorElement_eq_rightComm_inv (x y : G) : ⁅x, y⁆ = rightComm x⁻¹ y⁻¹ := by
  rw [rightComm_def, commutatorElement_def]; group

/-- Product expansion in the left argument: $[xy, b] = y^{-1} [x, b] y [y, b]$. -/
theorem rightComm_mul_left (x y b : G) :
    rightComm (x * y) b = y⁻¹ * rightComm x b * y * rightComm y b := by
  simp only [rightComm_def]; group

/-- Two elements have trivial right commutator if and only if they commute. -/
@[simp, grind =]
theorem rightComm_eq_one_iff {x y : G} : rightComm x y = 1 ↔ Commute x y := by
  rw [rightComm_def, Commute, SemiconjBy]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc x * y = y * x * (x⁻¹ * y⁻¹ * x * y) := by group
      _ = y * x := by rw [h, mul_one]
  · calc x⁻¹ * y⁻¹ * x * y = x⁻¹ * y⁻¹ * (y * x) := by rw [← h]; group
      _ = 1 := by group

/-- Every right commutator belongs to `commutator G`. -/
theorem rightComm_mem_commutator (x y : G) : rightComm x y ∈ _root_.commutator G := by
  rw [rightComm_eq_commutatorElement_inv]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x⁻¹) (Subgroup.mem_top y⁻¹)

/-- Left membership in a normal subgroup is preserved under right commutation. -/
theorem rightComm_mem_normal_left {N : Subgroup G} [hN : N.Normal] {x : G} (hx : x ∈ N) (y : G) :
    rightComm x y ∈ N := by
  have hconj : y⁻¹ * x * y ∈ N := by simpa using hN.conj_mem x hx y⁻¹
  simpa [rightComm_def, mul_assoc] using N.mul_mem (N.inv_mem hx) hconj

/-- Subgroup closure of all right commutators equals `commutator G`. -/
theorem closure_range_rightComm_eq_commutator :
    Subgroup.closure {g : G | ∃ x y : G, rightComm x y = g} = _root_.commutator G := by
  apply le_antisymm
  · rw [Subgroup.closure_le]; rintro _ ⟨x, y, rfl⟩; exact rightComm_mem_commutator x y
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    exact Subgroup.subset_closure ⟨x⁻¹, y⁻¹, (commutatorElement_eq_rightComm_inv x y).symm⟩

@[simp, grind =]
theorem map_rightComm {H : Type*} [Group H] {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (f : F) (x y : G) : f (rightComm x y) = rightComm (f x) (f y) := by simp [rightComm_def]

/-- The $i$-fold iterated right commutator $[x, _i b]$, defined by $[x, _0 b] = x$ and
$[x, _{i+1} b] = [[x, _i b], b]$. -/
def iterRightComm (x b : G) : ℕ → G
  | 0 => x
  | i + 1 => rightComm (iterRightComm x b i) b

/-- Definitional unfolding of `iterRightComm`. -/
theorem iterRightComm_def (x b : G) (i : ℕ) :
    iterRightComm x b i = Nat.rec x (fun _ acc ↦ rightComm acc b) i := by
  induction i with
  | zero => rfl
  | succ _ ih => simp [iterRightComm, ih]

@[simp, grind =] theorem iterRightComm_zero (x b : G) : iterRightComm x b 0 = x := by rfl

@[simp, grind =] theorem iterRightComm_succ (x b : G) (i : ℕ) :
    iterRightComm x b (i + 1) = rightComm (iterRightComm x b i) b := by rfl

theorem iterRightComm_one (x b : G) : iterRightComm x b 1 = rightComm x b := by rfl

@[simp, grind =] theorem iterRightComm_one_left (b : G) (i : ℕ) :
    iterRightComm (1 : G) b i = 1 := by
  induction i with
  | zero => rfl
  | succ _ ih => simp [ih]

/-- Addition law for iterated right commutators: $[x, _{i+j} b] = [[x, _i b], _j b]$. -/
theorem iterRightComm_add (x b : G) (i j : ℕ) :
    iterRightComm x b (i + j) = iterRightComm (iterRightComm x b i) b j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, iterRightComm_succ, ih, iterRightComm_succ]

@[simp, grind =]
theorem map_iterRightComm {H : Type*} [Group H] {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (f : F) (x b : G) (i : ℕ) : f (iterRightComm x b i) = iterRightComm (f x) (f b) i := by
  induction i with
  | zero => rfl
  | succ _ ih => simp [ih]

/-- For $i \ge 1$, $[x, _i b]$ lies in `commutator G`. -/
theorem iterRightComm_mem_commutator (x b : G) {i : ℕ} (hi : 1 ≤ i) :
    iterRightComm x b i ∈ _root_.commutator G := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact rightComm_mem_commutator _ _

/-- Iterated right commutation preserves membership in any normal subgroup `N`. -/
theorem iterRightComm_mem_normal {N : Subgroup G} [N.Normal] {x : G} (hx : x ∈ N) (b : G)
    (i : ℕ) : iterRightComm x b i ∈ N := by
  induction i with
  | zero => exact hx
  | succ _ ih => exact rightComm_mem_normal_left ih b

end RightComm

/-! ### 2. Commutator Endomorphism and Power/Conjugation Identities on Abelian Maximal Subgroups -/

section NormalAbelian

variable {G : Type*} [Group G]

private lemma list_prod_Ico_eq_finset_prod {M : Type*} [CommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ((List.Ico a b).map f).prod = ∏ j ∈ Finset.Ico a b, f j := by
  have hfin : (List.Ico a b).toFinset = Finset.Ico a b := by ext x; simp [List.Ico.mem]
  rw [← hfin, List.prod_toFinset f (List.Ico.nodup a b)]

private lemma coe_list_prod_subgroup (A : Subgroup G) (l : List A) :
    ((l.prod : A) : G) = (l.map Subtype.val).prod := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.prod_cons, Subgroup.coe_mul, ih, List.map_cons, List.prod_cons]

/-- On a normal commutative subgroup `A` of `G`, right commutation $x \mapsto [x, b]$ with `b : G`
defines a group endomorphism `Monoid.End A`. -/
def normalAbelianCommEnd (A : Subgroup G) [A.Normal] [IsMulCommutative A] (b : G) :
    Monoid.End A where
  toFun x := ⟨rightComm (x : G) b, rightComm_mem_normal_left x.2 b⟩
  map_one' := Subtype.ext (rightComm_one_left b)
  map_mul' x y := by
    ext; change rightComm ((x : G) * (y : G)) b = rightComm (x : G) b * rightComm (y : G) b
    rw [rightComm_mul_left]
    have hcomm : Commute (rightComm (x : G) b) (y : G) :=
      Subtype.ext_iff.mp (mul_comm' (⟨_, rightComm_mem_normal_left x.2 b⟩ : A) y)
    rw [mul_assoc (y : G)⁻¹, hcomm.eq, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Definitional formula for `normalAbelianCommEnd`. -/
theorem normalAbelianCommEnd_def (A : Subgroup G) [A.Normal] [IsMulCommutative A] (b : G)
    (x : A) : normalAbelianCommEnd A b x =
      ⟨rightComm (x : G) b, rightComm_mem_normal_left x.2 b⟩ := by rfl

@[simp, grind =]
theorem coe_normalAbelianCommEnd_apply (A : Subgroup G) [A.Normal] [IsMulCommutative A] (b : G)
    (x : A) : ((normalAbelianCommEnd A b x : A) : G) = rightComm (x : G) b := by rfl

private lemma end_mul_apply {M : Type*} [MulOneClass M] (f g : Monoid.End M) (x : M) :
    (f * g) x = f (g x) := rfl

theorem coe_normalAbelianCommEnd_pow_apply (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : G) (j : ℕ) (x : A) :
    (((normalAbelianCommEnd A b ^ j) x : A) : G) = iterRightComm (x : G) b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', end_mul_apply, coe_normalAbelianCommEnd_apply, ih, iterRightComm_succ]

private lemma mul_comm_left_normalAbelian (A : Subgroup G) [A.Normal] [IsMulCommutative A] (b : G)
    (a : A) : (a : G) * b = b * ((a * normalAbelianCommEnd A b a : A) : G) := by
  have h := conj_eq_mul_rightComm (a : G) b
  change b⁻¹ * (a : G) * b = ((a * normalAbelianCommEnd A b a : A) : G) at h
  rw [← h]; group

/-- For a normal commutative subgroup `A` of `G`, any `b : G`, `x : A`, and `i : ℕ`,
$(b x)^i = b^i x^i \prod_{j=1}^{i-1} [x, _j b]^{\binom{i}{j+1}}$ with the product formed in `A`. -/
theorem mul_pow_eq_of_normal_commutative (A : Subgroup G) [A.Normal] [IsMulCommutative A] (b : G)
    (x : A) (i : ℕ) :
    (b * (x : G)) ^ i = b ^ i * (x : G) ^ i *
      ((∏ j ∈ Finset.Ico 1 i,
        (normalAbelianCommEnd A b ^ j) x ^ Nat.choose i (j + 1) : A) : G) := by
  let κ := normalAbelianCommEnd A b
  induction i with
  | zero => simp
  | succ i ih =>
    let P_i : A := ∏ j ∈ Finset.Ico 1 i, (κ ^ j) x ^ Nat.choose i (j + 1)
    have hstep : x ^ i * P_i * κ (x ^ i * P_i) * x =
        x ^ (i + 1) * ∏ j ∈ Finset.Ico 1 (i + 1), (κ ^ j) x ^ Nat.choose (i + 1) (j + 1) := by
      rcases eq_zero_or_pos i with rfl | hi
      · simp [P_i]
      · have hP_ext : P_i = ∏ j ∈ Finset.Ico 1 (i + 1), (κ ^ j) x ^ Nat.choose i (j + 1) := by
          rw [Finset.prod_Ico_succ_top hi, Nat.choose_succ_self, pow_zero, mul_one]
        have hκP : κ P_i = ∏ j ∈ Finset.Ico 2 (i + 1), (κ ^ j) x ^ Nat.choose i j := by
          have h1 : κ P_i = ∏ j ∈ Finset.Ico 1 i, (κ ^ (j + 1)) x ^ Nat.choose i (j + 1) := by
            simp only [P_i, map_prod, map_pow]
            exact Finset.prod_congr rfl fun j _ ↦ by rw [← end_mul_apply, ← pow_succ']
          rw [h1, ← Finset.prod_Ico_add' (fun j ↦ (κ ^ j) x ^ Nat.choose i j) 1 i 1]
        have hsecond :
            κ x ^ i * κ P_i = ∏ j ∈ Finset.Ico 1 (i + 1), (κ ^ j) x ^ Nat.choose i j := by
          rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : 1 < i + 1), pow_one,
            Nat.choose_one_right, hκP]
        have hprod : P_i * (κ x ^ i * κ P_i) =
            ∏ j ∈ Finset.Ico 1 (i + 1), (κ ^ j) x ^ Nat.choose (i + 1) (j + 1) := by
          rw [hsecond, hP_ext, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_add, add_comm, ← Nat.choose_succ_succ]
        calc x ^ i * P_i * κ (x ^ i * P_i) * x
            = x ^ i * x * (P_i * (κ x ^ i * κ P_i)) := by
              rw [map_mul, map_pow]; simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = x ^ (i + 1) * ∏ j ∈ Finset.Ico 1 (i + 1), (κ ^ j) x ^ Nat.choose (i + 1) (j + 1) := by
              rw [← pow_succ, hprod]
    calc (b * (x : G)) ^ (i + 1) = (b * (x : G)) ^ i * (b * (x : G)) := pow_succ _ _
      _ = b ^ i * ((x ^ i * P_i : A) : G) * b * (x : G) := by
        rw [ih]; change b ^ i * (x : G) ^ i * (P_i : G) * (b * (x : G)) = _
        simp only [Subgroup.coe_mul, Subgroup.coe_pow, mul_assoc]
      _ = b ^ i * (b * ((x ^ i * P_i * κ (x ^ i * P_i) : A) : G)) * (x : G) := by
        rw [mul_assoc (b ^ i), mul_comm_left_normalAbelian A b (x ^ i * P_i)]
      _ = b ^ (i + 1) * ((x ^ i * P_i * κ (x ^ i * P_i) * x : A) : G) := by
        simp only [pow_succ, Subgroup.coe_mul, mul_assoc]
      _ = b ^ (i + 1) * (x : G) ^ (i + 1) *
          ((∏ j ∈ Finset.Ico 1 (i + 1), (κ ^ j) x ^ Nat.choose (i + 1) (j + 1) : A) : G) := by
        rw [hstep]; simp only [Subgroup.coe_mul, Subgroup.coe_pow, mul_assoc]

/-- For a normal commutative subgroup `A` of `G`, any `b : G`, `x : A`, and `i : ℕ`,
$b^{-i} x b^i = x \prod_{j=1}^i [x, _j b]^{\binom{i}{j}}$ with the product formed in `A`. -/
theorem conj_pow_eq_of_normal_commutative (A : Subgroup G) [A.Normal] [IsMulCommutative A] (b : G)
    (x : A) (i : ℕ) : (b ^ i)⁻¹ * (x : G) * b ^ i =
      (x : G) * ((∏ j ∈ Finset.Icc 1 i,
        (normalAbelianCommEnd A b ^ j) x ^ Nat.choose i j : A) : G) := by
  let κ := normalAbelianCommEnd A b
  induction i with
  | zero => simp
  | succ i ih =>
    let Q_i : A := ∏ j ∈ Finset.Icc 1 i, (κ ^ j) x ^ Nat.choose i j
    have hstep : x * Q_i * κ (x * Q_i) =
        x * ∏ j ∈ Finset.Icc 1 (i + 1), (κ ^ j) x ^ Nat.choose (i + 1) j := by
      have hκQ : κ Q_i = ∏ j ∈ Finset.Ico 2 (i + 2), (κ ^ j) x ^ Nat.choose i (j - 1) := by
        have h1 : κ Q_i = ∏ j ∈ Finset.Ico 1 (i + 1), (κ ^ (j + 1)) x ^ Nat.choose i j := by
          simp only [Q_i, ← Finset.Ico_add_one_right_eq_Icc, map_prod, map_pow]
          exact Finset.prod_congr rfl fun j _ ↦ by rw [← end_mul_apply, ← pow_succ']
        rw [h1, ← Finset.prod_Ico_add' (fun j ↦ (κ ^ j) x ^ Nat.choose i (j - 1)) 1 (i + 1) 1]
        simp
      have hprod : Q_i * (κ x * κ Q_i) =
          ∏ j ∈ Finset.Icc 1 (i + 1), (κ ^ j) x ^ Nat.choose (i + 1) j := by
        rw [← Finset.Ico_add_one_right_eq_Icc]
        have hleft : (∏ j ∈ Finset.Ico 1 (i + 2), (κ ^ j) x ^ Nat.choose i j) = Q_i := by
          rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ i + 1), Nat.choose_succ_self, pow_zero,
            mul_one, Finset.Ico_add_one_right_eq_Icc]
        have hright :
            (∏ j ∈ Finset.Ico 1 (i + 2), (κ ^ j) x ^ Nat.choose i (j - 1)) = κ x * κ Q_i := by
          rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : 1 < i + 2), Nat.sub_self,
            Nat.choose_zero_right, pow_one, pow_one, hκQ]
        nth_rw 1 [← hleft]
        rw [← hright, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hj).1
        simp only [Nat.add_sub_cancel, ← pow_add, add_comm, ← Nat.choose_succ_succ]
      rw [map_mul, mul_assoc, hprod]
    calc (b ^ (i + 1))⁻¹ * (x : G) * b ^ (i + 1) =
          b⁻¹ * ((b ^ i)⁻¹ * (x : G) * b ^ i) * b := by rw [pow_succ]; group
      _ = b⁻¹ * ((x * Q_i : A) : G) * b := by rw [ih]; rfl
      _ = ((x * Q_i * κ (x * Q_i) : A) : G) := conj_eq_mul_rightComm _ b
      _ = (x : G) * ((∏ j ∈ Finset.Icc 1 (i + 1), (κ ^ j) x ^ Nat.choose (i + 1) j : A) : G) := by
        rw [hstep, Subgroup.coe_mul]

/-- If `A` is a normal commutative subgroup of `G`, `1 ≤ n`, and `b ^ n ∈ A`, then for every
`x : A`, $[x, _n b] = \prod_{j=1}^{n-1} [x, _j b]^{-\binom{n}{j}}$ in `A`. -/
theorem iterRightComm_eq_of_pow_mem_normal_commutative (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] {b : G} {n : ℕ} (hn : 1 ≤ n) (hb : b ^ n ∈ A) (x : A) :
    (normalAbelianCommEnd A b ^ n) x =
      ∏ j ∈ Finset.Ico 1 n, (normalAbelianCommEnd A b ^ j) x ^ (-(Nat.choose n j : ℤ)) := by
  have hcomm : Commute (b ^ n) (x : G) := Subtype.ext_iff.mp (mul_comm' (⟨b ^ n, hb⟩ : A) x)
  have hconjG : (b ^ n)⁻¹ * (x : G) * b ^ n = (x : G) := by
    rw [mul_assoc, ← hcomm.eq, inv_mul_cancel_left]
  have h := conj_pow_eq_of_normal_commutative A b x n
  rw [hconjG] at h
  have h1 : (∏ j ∈ Finset.Icc 1 n, (normalAbelianCommEnd A b ^ j) x ^ Nat.choose n j : A) = 1 :=
    Subtype.ext (mul_left_cancel (h.symm.trans (mul_one (x : G)).symm))
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_succ_top hn, Nat.choose_self, pow_one]
    at h1
  rw [eq_inv_of_mul_eq_one_right h1, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [zpow_neg, zpow_natCast]

/-- Ambient-list version of `iterRightComm_eq_of_pow_mem_normal_commutative`. -/
theorem iterRightComm_eq_list_prod_of_pow_mem {A : Subgroup G} [A.Normal] [IsMulCommutative A]
    {b : G} {n : ℕ} (hn : 1 ≤ n) (hb : b ^ n ∈ A) {x : G} (hx : x ∈ A) :
    iterRightComm x b n =
      ((List.Ico 1 n).map (fun j ↦ iterRightComm x b j ^ (-(Nat.choose n j : ℤ)))).prod := by
  have h := congrArg Subtype.val (iterRightComm_eq_of_pow_mem_normal_commutative A hn hb ⟨x, hx⟩)
  rw [coe_normalAbelianCommEnd_pow_apply, ← list_prod_Ico_eq_finset_prod, coe_list_prod_subgroup,
    List.map_map] at h
  rw [h]; congr 2; ext j
  simp only [Function.comp_apply, Subgroup.coe_zpow, coe_normalAbelianCommEnd_pow_apply]

end NormalAbelian

section AbelianMaximal

variable {p : ℕ} [hp : Fact p.Prime] {P : Type*} [Group P] [Finite P]

/-- For an abelian maximal subgroup `A` of a finite `p`-group `P` and any `b : P`, right
commutation $x \mapsto [x, b]$ defines an endomorphism of `A`. -/
def abelianMaximalCommHom (hP : IsPGroup p P) {A : Subgroup P} (hA : IsCoatom A)
    [IsMulCommutative A] (b : P) : Monoid.End A :=
  have : Group.IsNilpotent P := hP.isNilpotent
  have : A.Normal := (hP.normal_and_index_eq_prime_of_isCoatom hA).1
  normalAbelianCommEnd A b

/-- Comparison of `abelianMaximalCommHom` with `normalAbelianCommEnd`. -/
theorem abelianMaximalCommHom_eq_normalAbelianCommEnd (hP : IsPGroup p P) {A : Subgroup P}
    (hA : IsCoatom A) [A.Normal] [IsMulCommutative A] (b : P) :
    abelianMaximalCommHom hP hA b = normalAbelianCommEnd A b := by ext; rfl

@[simp, grind =]
theorem coe_abelianMaximalCommHom_apply (hP : IsPGroup p P) {A : Subgroup P} (hA : IsCoatom A)
    [IsMulCommutative A] (b : P) (x : A) :
    ((abelianMaximalCommHom hP hA b x : A) : P) = rightComm (x : P) b := by rfl

theorem coe_abelianMaximalCommHom_pow_apply (hP : IsPGroup p P) {A : Subgroup P}
    (hA : IsCoatom A) [IsMulCommutative A] (b : P) (j : ℕ) (x : A) :
    (((abelianMaximalCommHom hP hA b ^ j) x : A) : P) = iterRightComm (x : P) b j := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have : A.Normal := (hP.normal_and_index_eq_prime_of_isCoatom hA).1
  rw [abelianMaximalCommHom_eq_normalAbelianCommEnd]
  exact coe_normalAbelianCommEnd_pow_apply A b j x

/-- Power identity $(b x)^i = b^i x^i \prod_{j=1}^{i-1} [x, _j b]^{\binom{i}{j+1}}$ on an abelian
maximal subgroup `A` of a finite `p`-group `P`. -/
theorem mul_pow_eq_of_isCoatom (hP : IsPGroup p P) {A : Subgroup P} (hA : IsCoatom A)
    [IsMulCommutative A] (b : P) (x : A) (i : ℕ) :
    (b * (x : P)) ^ i = b ^ i * (x : P) ^ i *
      ((∏ j ∈ Finset.Ico 1 i,
        (abelianMaximalCommHom hP hA b ^ j) x ^ Nat.choose i (j + 1) : A) : P) := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have : A.Normal := (hP.normal_and_index_eq_prime_of_isCoatom hA).1
  rw [abelianMaximalCommHom_eq_normalAbelianCommEnd]
  exact mul_pow_eq_of_normal_commutative A b x i

/-- Conjugation identity $b^{-i} x b^i = x \prod_{j=1}^i [x, _j b]^{\binom{i}{j}}$ on an abelian
maximal subgroup `A` of a finite `p`-group `P`. -/
theorem conj_pow_eq_of_isCoatom (hP : IsPGroup p P) {A : Subgroup P} (hA : IsCoatom A)
    [IsMulCommutative A] (b : P) (x : A) (i : ℕ) :
    (b ^ i)⁻¹ * (x : P) * b ^ i =
      (x : P) * ((∏ j ∈ Finset.Icc 1 i,
        (abelianMaximalCommHom hP hA b ^ j) x ^ Nat.choose i j : A) : P) := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have : A.Normal := (hP.normal_and_index_eq_prime_of_isCoatom hA).1
  rw [abelianMaximalCommHom_eq_normalAbelianCommEnd]
  exact conj_pow_eq_of_normal_commutative A b x i

/-- In a finite `p`-group `P`, every maximal subgroup `A` contains `b ^ p` for all `b : P`. -/
theorem pow_prime_mem_of_isCoatom (hP : IsPGroup p P) {A : Subgroup P} (hA : IsCoatom A) (b : P) :
    b ^ p ∈ A := by
  have : Group.IsNilpotent P := hP.isNilpotent
  obtain ⟨hAnorm, hAidx⟩ := hP.normal_and_index_eq_prime_of_isCoatom hA
  have hcard : Nat.card (P ⧸ A) = p := A.index_eq_card.symm.trans hAidx
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcard]; exact pow_card_eq_one'

/-- Prime-fold iterated commutator identity
$[x, _p b] = \prod_{j=1}^{p-1} [x, _j b]^{-\binom{p}{j}}$ in an abelian maximal subgroup `A` of a
finite `p`-group `P`. -/
theorem iterRightComm_prime_eq_of_isCoatom (hP : IsPGroup p P) {A : Subgroup P} (hA : IsCoatom A)
    [IsMulCommutative A] (b : P) (x : A) :
    (abelianMaximalCommHom hP hA b ^ p) x =
      ∏ j ∈ Finset.Ico 1 p,
        (abelianMaximalCommHom hP hA b ^ j) x ^ (-(Nat.choose p j : ℤ)) := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have : A.Normal := (hP.normal_and_index_eq_prime_of_isCoatom hA).1
  rw [abelianMaximalCommHom_eq_normalAbelianCommEnd]
  exact iterRightComm_eq_of_pow_mem_normal_commutative A hp.out.one_le
    (pow_prime_mem_of_isCoatom hP hA b) x

/-- Ambient-list version of `iterRightComm_prime_eq_of_isCoatom` for `x ∈ A`. -/
theorem iterRightComm_prime_eq_list_prod_of_isCoatom (hP : IsPGroup p P) {A : Subgroup P}
    (hA : IsCoatom A) [IsMulCommutative A] (b : P) {x : P} (hx : x ∈ A) :
    iterRightComm x b p =
      ((List.Ico 1 p).map (fun j ↦ iterRightComm x b j ^ (-(Nat.choose p j : ℤ)))).prod := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have : A.Normal := (hP.normal_and_index_eq_prime_of_isCoatom hA).1
  exact iterRightComm_eq_list_prod_of_pow_mem hp.out.one_le
    (pow_prime_mem_of_isCoatom hP hA b) hx

end AbelianMaximal

end Papers.arxiv_2401_07834
