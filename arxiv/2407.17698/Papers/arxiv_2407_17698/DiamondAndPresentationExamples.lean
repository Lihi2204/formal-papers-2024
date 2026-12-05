module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Equidecomposable magmas",
   arXiv:2407.17698, https://arxiv.org/abs/2407.17698, DOI:
   https://doi.org/10.1007/s00012-020-00685-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.Group.Opposite
public import Papers.arxiv_2407_17698.EMagmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The Diamond Magma $\mathbb{N}_\diamond$ and Presentation Examples 7.4(2)–(5)

Formalization under standard Lean axioms of Section 5, Example 5.4 (`\label{ExampDiamond}`,
lines 520–544) and Section 7, Example 7.4(2)–(5) (lines 788–817) of Carles Cardó,
*Equidecomposable magmas*, Algebra Universalis 81, 57 (2020), `arXiv:2407.17698v1`
(`equi.tex`).

## Main declarations

- **Diamond magma $\mathbb{N}_\diamond$ (Example 5.4)**: `PNatDiamondMagma`,
  `PNatDiamondMagma.instAdd`, `PNatDiamondMagma.val_add_coe`,
  `PNatDiamondMagma.two_mul_val_add_int`, `PNatDiamondMagma.two_mul_val_add`,
  `PNatDiamondMagma.add_injective`, `PNatDiamondMagma.add_surjective`,
  `PNatDiamondMagma.diamondEquiv`, `PNatDiamondMagma.instIsEquidecAddMagma`,
  `PNatDiamondMagma.forall_isDecomposable`, `PNatDiamondMagma.one_add_one`,
  `PNatDiamondMagma.one_add_two`, `PNatDiamondMagma.add_succ_pred`,
  `PNatDiamondMagma.closure_one_two_eq_top`, `PNatDiamondMagma.geThreeSubmagma`,
  `PNatDiamondMagma.isSemigraded_geThreeSubmagma`, `PNatDiamondMagma.isFree_geThreeSubmagma`.
- **Example 7.4(2) ($\mathcal{C}_{3_+}$ and $\mathcal{C}_{3_-}$)**:
  `AddOpposite.instIsEquidecAddMagma`, `c3PlusEquivAddOppositeC3Minus`,
  `isEmpty_c3PlusEquivC3Minus`.
- **Example 7.4(3) ($\langle \varepsilon, \beta^* \alpha \rangle \subset \mathbf{Lan}$)**:
  `binaryLanguageClosureEquivPresented`.
- **Example 7.4(4) ($\langle \circ, t \rangle \subset \mathbf{Tree}$)**:
  `planarTreeClosureEquivPresented`, `presentedTreeEquivFreeProd`,
  `planarTreeClosureEquivFreeProd`.
- **Example 7.4(5) ($\mathbb{N}_\diamond$ presentation)**:
  `PNatDiamondMagma.equivPresented`.

## Source correspondence

- `equi.tex` Section 5, Example 5.4 (`\label{ExampDiamond}`, lines 520–544):
  `PNatDiamondMagma`, `PNatDiamondMagma.two_mul_val_add_int`, `PNatDiamondMagma.two_mul_val_add`,
  `PNatDiamondMagma.diamondEquiv`, `PNatDiamondMagma.instIsEquidecAddMagma`,
  `PNatDiamondMagma.forall_isDecomposable`, `PNatDiamondMagma.one_add_one`,
  `PNatDiamondMagma.one_add_two`, `PNatDiamondMagma.add_succ_pred`,
  `PNatDiamondMagma.closure_one_two_eq_top`, `PNatDiamondMagma.geThreeSubmagma`,
  `PNatDiamondMagma.isSemigraded_geThreeSubmagma`, `PNatDiamondMagma.isFree_geThreeSubmagma`.
- `equi.tex` Section 7, Example 7.4(2)–(5) (lines 788–817):
  - Item (2) (lines 788–792): `c3PlusEquivAddOppositeC3Minus`, `isEmpty_c3PlusEquivC3Minus`.
  - Item (3) (lines 794–801): `binaryLanguageClosureEquivPresented`.
  - Item (4) (lines 803–807): `planarTreeClosureEquivPresented`, `presentedTreeEquivFreeProd`,
    `planarTreeClosureEquivFreeProd`.
  - Item (5) (lines 808–815): `PNatDiamondMagma.equivPresented`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_17698

/-! ### 1. The Diamond Magma $\mathbb{N}_\diamond$ (Example 5.4) -/

/-- The positive integers equipped with the Cantor-diagonal diamond operation
$x \diamond y = \frac{1}{2}(x^2 + y^2 + 2xy - x - 3y + 2)$. -/
@[ext] structure PNatDiamondMagma where
  /-- Underlying positive integer value. -/
  val : ℕ+
  deriving DecidableEq

namespace PNatDiamondMagma

private def tri (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  have hdvd : 2 ∣ k * (k + 1) := by
    induction k with
    | zero => exact dvd_zero 2
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨m + (k + 1), ?_⟩
      linarith
  exact Nat.mul_div_cancel' hdvd

private lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + k + 1 := by
  have h1 := two_mul_tri k
  have h2 := two_mul_tri (k + 1)
  nlinarith

private lemma tri_mono : Monotone tri :=
  monotone_nat_of_le_succ fun k ↦ by rw [tri_succ]; omega

/-- Binary magma operation $x \diamond y$ on `PNatDiamondMagma`. -/
instance instAdd : Add PNatDiamondMagma where
  add x y :=
    ⟨⟨((x.val : ℕ) + (y.val : ℕ) - 2) * ((x.val : ℕ) + (y.val : ℕ) - 2 + 1) / 2 +
        (x.val : ℕ), Nat.add_pos_right _ x.val.pos⟩⟩

/-- Explicit triangular-number formula for `(x + y).val` on `PNatDiamondMagma`. -/
theorem val_add_coe (x y : PNatDiamondMagma) :
    ((x + y).val : ℕ) =
      ((x.val : ℕ) + (y.val : ℕ) - 2) * ((x.val : ℕ) + (y.val : ℕ) - 1) / 2 + (x.val : ℕ) := by
  change tri ((x.val : ℕ) + (y.val : ℕ) - 2) + (x.val : ℕ) = _
  have hx := x.val.pos
  have hy := y.val.pos
  have hsub : (x.val : ℕ) + (y.val : ℕ) - 2 + 1 = (x.val : ℕ) + (y.val : ℕ) - 1 := by omega
  rw [tri, hsub]

/-- Closed polynomial identity in `ℤ`:
$2(x \diamond y) = x^2 + y^2 + 2xy - x - 3y + 2$. -/
theorem two_mul_val_add_int (x y : PNatDiamondMagma) :
    2 * ((x + y).val : ℤ) =
      (x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2 + 2 * (x.val : ℤ) * (y.val : ℤ) -
        (x.val : ℤ) - 3 * (y.val : ℤ) + 2 := by
  have hx : 1 ≤ (x.val : ℕ) := x.val.pos
  have hy : 1 ≤ (y.val : ℕ) := y.val.pos
  have hnat : 2 * ((x + y).val : ℕ) =
      ((x.val : ℕ) + (y.val : ℕ) - 2) * ((x.val : ℕ) + (y.val : ℕ) - 2 + 1) + 2 * (x.val : ℕ) := by
    change 2 * (tri ((x.val : ℕ) + (y.val : ℕ) - 2) + (x.val : ℕ)) = _
    rw [Nat.mul_add, two_mul_tri]
  have hint : (2 * ((x + y).val : ℕ) : ℤ) =
      (((x.val : ℕ) + (y.val : ℕ) - 2) * ((x.val : ℕ) + (y.val : ℕ) - 2 + 1) +
        2 * (x.val : ℕ) : ℕ) := congrArg Nat.cast hnat
  push_cast at hint
  have hcast : (((x.val : ℕ) + (y.val : ℕ) - 2 : ℕ) : ℤ) = (x.val : ℤ) + (y.val : ℤ) - 2 := by
    omega
  rw [hcast] at hint
  linarith

/-- Closed polynomial identity in `ℕ`:
$2(x \diamond y) = x^2 + y^2 + 2xy - x - 3y + 2$. -/
theorem two_mul_val_add (x y : PNatDiamondMagma) :
    2 * ((x + y).val : ℕ) =
      (x.val : ℕ) ^ 2 + (y.val : ℕ) ^ 2 + 2 * (x.val : ℕ) * (y.val : ℕ) -
        (x.val : ℕ) - 3 * (y.val : ℕ) + 2 := by
  have h := two_mul_val_add_int x y
  have hx : 1 ≤ (x.val : ℕ) := x.val.pos
  have hy : 1 ≤ (y.val : ℕ) := y.val.pos
  have hge : (x.val : ℕ) + 3 * (y.val : ℕ) ≤
      (x.val : ℕ) ^ 2 + (y.val : ℕ) ^ 2 + 2 * (x.val : ℕ) * (y.val : ℕ) := by nlinarith
  zify [hge, show (x.val : ℕ) ≤ (x.val : ℕ) ^ 2 + (y.val : ℕ) ^ 2 +
      2 * (x.val : ℕ) * (y.val : ℕ) by omega,
    show 3 * (y.val : ℕ) ≤ (x.val : ℕ) ^ 2 + (y.val : ℕ) ^ 2 +
      2 * (x.val : ℕ) * (y.val : ℕ) - (x.val : ℕ) by omega]
  linarith

/-- The diamond operation `(x, y) ↦ x + y` is injective on `PNatDiamondMagma × PNatDiamondMagma`. -/
theorem add_injective :
    Function.Injective (fun p : PNatDiamondMagma × PNatDiamondMagma ↦ p.1 + p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hv : tri ((x₁.val : ℕ) + (y₁.val : ℕ) - 2) + (x₁.val : ℕ) =
      tri ((x₂.val : ℕ) + (y₂.val : ℕ) - 2) + (x₂.val : ℕ) :=
    congrArg (fun z : PNatDiamondMagma ↦ (z.val : ℕ)) h
  set k₁ := (x₁.val : ℕ) + (y₁.val : ℕ) - 2
  set k₂ := (x₂.val : ℕ) + (y₂.val : ℕ) - 2
  have hx₁ : 1 ≤ (x₁.val : ℕ) ∧ (x₁.val : ℕ) ≤ k₁ + 1 := ⟨x₁.val.pos, by have := y₁.val.pos; omega⟩
  have hx₂ : 1 ≤ (x₂.val : ℕ) ∧ (x₂.val : ℕ) ≤ k₂ + 1 := ⟨x₂.val.pos, by have := y₂.val.pos; omega⟩
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · have hle : tri (k₁ + 1) ≤ tri k₂ := tri_mono (Nat.succ_le_of_lt hlt)
      rw [tri_succ] at hle; omega
    · exact heq
    · have hle : tri (k₂ + 1) ≤ tri k₁ := tri_mono (Nat.succ_le_of_lt hgt)
      rw [tri_succ] at hle; omega
  have hx : (x₁.val : ℕ) = (x₂.val : ℕ) := by rw [hk] at hv; omega
  have hy : (y₁.val : ℕ) = (y₂.val : ℕ) := by
    have h1 := x₁.val.pos; have h2 := y₁.val.pos; have h3 := x₂.val.pos; have h4 := y₂.val.pos
    omega
  exact Prod.ext (PNatDiamondMagma.ext (Subtype.ext hx)) (PNatDiamondMagma.ext (Subtype.ext hy))

/-- The diamond operation `(x, y) ↦ x + y` is surjective onto `PNatDiamondMagma`. -/
theorem add_surjective :
    Function.Surjective (fun p : PNatDiamondMagma × PNatDiamondMagma ↦ p.1 + p.2) := by
  have htri : ∀ m : ℕ, ∃ k : ℕ, tri k < m + 1 ∧ m + 1 ≤ tri (k + 1) := by
    intro m
    induction m with
    | zero => exact ⟨0, by decide, by decide⟩
    | succ m ih =>
      obtain ⟨k, hlt, hle⟩ := ih
      rcases lt_or_eq_of_le hle with hstrict | heq
      · exact ⟨k, by omega, hstrict⟩
      · refine ⟨k + 1, by omega, ?_⟩
        rw [tri_succ]; omega
  intro z
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (z.val : ℕ) = m + 1 := ⟨(z.val : ℕ) - 1, by have := z.val.pos; omega⟩
  obtain ⟨k, hlt, hle⟩ := htri m
  rw [← hm] at hlt hle
  have hle' : (z.val : ℕ) ≤ tri k + k + 1 := by rwa [tri_succ] at hle
  let xn : ℕ := (z.val : ℕ) - tri k
  have hxn_pos : 0 < xn := by omega
  have hxn_le : xn ≤ k + 1 := by omega
  let x : ℕ+ := ⟨xn, hxn_pos⟩
  let y : ℕ+ := ⟨k + 2 - xn, by omega⟩
  refine ⟨(⟨x⟩, ⟨y⟩), PNatDiamondMagma.ext (Subtype.ext ?_)⟩
  change tri ((x : ℕ) + (y : ℕ) - 2) + (x : ℕ) = (z.val : ℕ)
  have hx_val : (x : ℕ) = xn := rfl
  have hy_val : (y : ℕ) = k + 2 - xn := rfl
  have hxy : (x : ℕ) + (y : ℕ) - 2 = k := by omega
  rw [hxy, hx_val]; omega

/-- Bijection `PNatDiamondMagma × PNatDiamondMagma ≃ PNatDiamondMagma` given by addition. -/
noncomputable def diamondEquiv : PNatDiamondMagma × PNatDiamondMagma ≃ PNatDiamondMagma :=
  Equiv.ofBijective (fun p ↦ p.1 + p.2) ⟨add_injective, add_surjective⟩

@[simp, grind =] theorem diamondEquiv_apply (p : PNatDiamondMagma × PNatDiamondMagma) :
    diamondEquiv p = p.1 + p.2 := by rfl

/-- `PNatDiamondMagma` is an equidecomposable additive magma. -/
instance instIsEquidecAddMagma : IsEquidecAddMagma PNatDiamondMagma :=
  (isEquidecAddMagma_iff_injective PNatDiamondMagma).mpr add_injective

/-- Every element of `PNatDiamondMagma` is decomposable (equivalently, $\mathbb{N}_\diamond$ is
full). -/
theorem forall_isDecomposable (z : PNatDiamondMagma) : AddMagma.IsDecomposable z := by
  obtain ⟨⟨x, y⟩, hxy⟩ := add_surjective z
  exact ⟨x, y, hxy.symm⟩

/-- First defining relation $1 \diamond 1 = 1$ in $\mathbb{N}_\diamond$. -/
@[simp, grind =] theorem one_add_one : (⟨1⟩ : PNatDiamondMagma) + ⟨1⟩ = ⟨1⟩ := by rfl

/-- Second defining relation $1 \diamond 2 = 2$ in $\mathbb{N}_\diamond$. -/
@[simp, grind =] theorem one_add_two : (⟨1⟩ : PNatDiamondMagma) + ⟨2⟩ = ⟨2⟩ := by rfl

/-- Diagonal step identity $(x + 1) \diamond (y - 1) = (x \diamond y) + 1$ for $y > 1$. -/
theorem add_succ_pred (x y : ℕ+) (hy : 1 < y) :
    (⟨x + 1⟩ : PNatDiamondMagma) + ⟨⟨(y : ℕ) - 1, Nat.sub_pos_of_lt hy⟩⟩ =
      ⟨((⟨x⟩ : PNatDiamondMagma) + ⟨y⟩).val + 1⟩ := by
  apply PNatDiamondMagma.ext; apply Subtype.ext
  change tri (((x + 1 : ℕ+) : ℕ) + ((y : ℕ) - 1) - 2) + ((x + 1 : ℕ+) : ℕ) =
    tri ((x : ℕ) + (y : ℕ) - 2) + (x : ℕ) + 1
  have hy' : 1 < (y : ℕ) := hy
  have hsum : ((x + 1 : ℕ+) : ℕ) + ((y : ℕ) - 1) - 2 = (x : ℕ) + (y : ℕ) - 2 := by
    simp only [PNat.add_coe, PNat.val_ofNat]; omega
  rw [hsum]; simp only [PNat.add_coe, PNat.val_ofNat]; omega

private theorem one_add_succ_val (x : ℕ+) :
    (((⟨1⟩ : PNatDiamondMagma) + ⟨x + 1⟩).val : ℕ) =
      (((⟨x⟩ : PNatDiamondMagma) + ⟨1⟩).val : ℕ) + 1 := by
  change tri (1 + ((x : ℕ) + 1) - 2) + 1 = tri ((x : ℕ) + 1 - 2) + (x : ℕ) + 1
  have hx : 1 ≤ (x : ℕ) := x.pos
  have h1 : 1 + ((x : ℕ) + 1) - 2 = ((x : ℕ) - 1) + 1 := by omega
  have h2 : (x : ℕ) + 1 - 2 = (x : ℕ) - 1 := by omega
  rw [h1, h2, tri_succ]; omega

/-- The elements $1$ and $2$ generate the entire diamond magma $\mathbb{N}_\diamond$. -/
theorem closure_one_two_eq_top :
    AddSubsemigroup.closure ({(⟨1⟩ : PNatDiamondMagma), ⟨2⟩} : Set PNatDiamondMagma) = ⊤ := by
  let S : AddSubsemigroup PNatDiamondMagma :=
    AddSubsemigroup.closure {(⟨1⟩ : PNatDiamondMagma), ⟨2⟩}
  have h1 : (⟨1⟩ : PNatDiamondMagma) ∈ S := AddSubsemigroup.subset_closure (by simp)
  have h2 : (⟨2⟩ : PNatDiamondMagma) ∈ S := AddSubsemigroup.subset_closure (by simp)
  suffices ∀ n : ℕ, ∀ z : PNatDiamondMagma, (z.val : ℕ) = n → z ∈ S from
    (AddSubsemigroup.eq_top_iff' S).mpr fun z ↦ this (z.val : ℕ) z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz
    rcases n with _ | _ | _ | m
    · exact absurd hz (Nat.ne_of_gt z.val.pos)
    · have : z = ⟨1⟩ := PNatDiamondMagma.ext (Subtype.ext hz)
      exact this ▸ h1
    · have : z = ⟨2⟩ := PNatDiamondMagma.ext (Subtype.ext hz)
      exact this ▸ h2
    · let prev : PNatDiamondMagma := ⟨⟨m + 2, by omega⟩⟩
      obtain ⟨⟨x, y⟩, hxy⟩ := add_surjective prev
      have hprev : tri ((x.val : ℕ) + (y.val : ℕ) - 2) + (x.val : ℕ) = m + 2 :=
        congrArg (fun w : PNatDiamondMagma ↦ (w.val : ℕ)) hxy
      by_cases hy1 : (y.val : ℕ) = 1
      · have hy_eq : y = ⟨1⟩ := PNatDiamondMagma.ext (Subtype.ext hy1)
        subst hy_eq
        have hxge : 2 ≤ (x.val : ℕ) := by
          by_contra hxlt
          have hx1 : (x.val : ℕ) = 1 := by have := x.val.pos; omega
          rw [hx1] at hprev; simp [tri] at hprev
        have hz_eq : z = (⟨1⟩ : PNatDiamondMagma) + ⟨x.val + 1⟩ := by
          apply PNatDiamondMagma.ext; apply PNat.eq
          rw [one_add_succ_val x.val, hz]
          have hprev' : (((⟨x.val⟩ : PNatDiamondMagma) + ⟨1⟩).val : ℕ) = m + 2 := hprev
          omega
        have hx_lt : ((x.val + 1 : ℕ+) : ℕ) < m + 3 := by
          have ht := two_mul_tri ((x.val : ℕ) - 1)
          have hsub : (x.val : ℕ) + 1 - 2 = (x.val : ℕ) - 1 := by omega
          simp only [PNat.val_ofNat] at hprev
          rw [hsub] at hprev
          have hxm1 : 1 ≤ (x.val : ℕ) - 1 := by omega
          have htri_pos : 1 ≤ tri ((x.val : ℕ) - 1) := by nlinarith
          simp only [PNat.add_coe, PNat.val_ofNat]
          omega
        rw [hz_eq]
        exact add_mem h1 (ih _ hx_lt ⟨x.val + 1⟩ rfl)
      · have hy_gt : 1 < y.val := lt_of_le_of_ne y.val.pos (fun h ↦ hy1 (congrArg PNat.val h).symm)
        let y' : PNatDiamondMagma := ⟨⟨(y.val : ℕ) - 1, Nat.sub_pos_of_lt hy_gt⟩⟩
        have hz_eq : z = (⟨x.val + 1⟩ : PNatDiamondMagma) + y' := by
          have hstep := add_succ_pred x.val y.val hy_gt
          rw [hstep]
          apply PNatDiamondMagma.ext; apply PNat.eq
          have hprev' : (((⟨x.val⟩ : PNatDiamondMagma) + ⟨y.val⟩).val : ℕ) = m + 2 := hprev
          change (z.val : ℕ) = (((⟨x.val⟩ : PNatDiamondMagma) + ⟨y.val⟩).val : ℕ) + 1
          omega
        have hy' : 2 ≤ (y.val : ℕ) := hy_gt
        have hk_pos : 1 ≤ (x.val : ℕ) + (y.val : ℕ) - 2 := by have := x.val.pos; omega
        have htri_ge : (x.val : ℕ) + (y.val : ℕ) - 2 ≤
            tri ((x.val : ℕ) + (y.val : ℕ) - 2) := by
          have ht := two_mul_tri ((x.val : ℕ) + (y.val : ℕ) - 2)
          nlinarith
        have hx_lt : ((x.val + 1 : ℕ+) : ℕ) < m + 3 := by
          simp only [PNat.add_coe, PNat.val_ofNat]; omega
        have hy_lt : (y'.val : ℕ) < m + 3 := by
          simp only [y', PNat.mk_coe]; have := x.val.pos; omega
        rw [hz_eq]
        exact add_mem (ih _ hx_lt ⟨x.val + 1⟩ rfl) (ih _ hy_lt y' rfl)

/-- The submagma $\mathbb{N}_\diamond \setminus \{1, 2\} =
\{x \in \mathbb{N}_\diamond \mid x \ge 3\}$. -/
def geThreeSubmagma : AddSubsemigroup PNatDiamondMagma where
  carrier := {x : PNatDiamondMagma | 3 ≤ (x.val : ℕ)}
  add_mem' {x y} hx _ := by
    have hx' : 3 ≤ (x.val : ℕ) := hx
    change 3 ≤ tri ((x.val : ℕ) + (y.val : ℕ) - 2) + (x.val : ℕ)
    omega

@[simp, norm_cast] theorem coe_geThreeSubmagma :
    (geThreeSubmagma : Set PNatDiamondMagma) = {x : PNatDiamondMagma | 3 ≤ (x.val : ℕ)} := by
  rfl

@[simp, grind =] theorem mem_geThreeSubmagma_iff {x : PNatDiamondMagma} :
    x ∈ geThreeSubmagma ↔ 3 ≤ (x.val : ℕ) := by rfl

/-- The identity valuation `μ x = x.val` is a semigradation on `geThreeSubmagma`. -/
theorem isSemigraded_geThreeSubmagma : AddMagma.IsSemigraded geThreeSubmagma := by
  refine ⟨fun x ↦ x.1.val, fun x y ↦ ?_⟩
  change (x.1.val : ℕ) < tri ((x.1.val : ℕ) + (y.1.val : ℕ) - 2) + (x.1.val : ℕ) ∧
    (y.1.val : ℕ) < tri ((x.1.val : ℕ) + (y.1.val : ℕ) - 2) + (x.1.val : ℕ)
  have hx : 3 ≤ (x.1.val : ℕ) := x.2
  have hy : 3 ≤ (y.1.val : ℕ) := y.2
  have ht := two_mul_tri ((x.1.val : ℕ) + (y.1.val : ℕ) - 2)
  have htri_ge : (x.1.val : ℕ) + (y.1.val : ℕ) - 2 ≤
      tri ((x.1.val : ℕ) + (y.1.val : ℕ) - 2) := by nlinarith
  omega

/-- The submagma $\mathbb{N}_\diamond \setminus \{1, 2\}$ is a free additive magma. -/
theorem isFree_geThreeSubmagma : AddMagma.IsFree geThreeSubmagma :=
  (AddMagma.isFree_iff_isEquidec_and_isSemigraded geThreeSubmagma).mpr
    ⟨inferInstance, isSemigraded_geThreeSubmagma⟩

end PNatDiamondMagma

/-! ### 2. Example 7.4(2): Anti-Isomorphism and Non-Isomorphism of $\mathcal{C}_{3_+}$ and
$\mathcal{C}_{3_-}$ -/

/-- The opposite magma `Mᵃᵒᵖ` of an equidecomposable additive magma `M` is equidecomposable. -/
instance AddOpposite.instIsEquidecAddMagma {M : Type*} [Add M] [IsEquidecAddMagma M] :
    IsEquidecAddMagma Mᵃᵒᵖ where
  eq_of_add_eq_add {x y x' y'} h := by
    have hun : y.unop + x.unop = y'.unop + x'.unop := by
      simpa [AddOpposite.unop_add] using congrArg AddOpposite.unop h
    obtain ⟨hy, hx⟩ := IsEquidecAddMagma.eq_of_add_eq_add hun
    exact ⟨AddOpposite.unop_injective hx, AddOpposite.unop_injective hy⟩

/-- Explicit anti-isomorphism $\mathcal{C}_{3_+} \simeq_+ (\mathcal{C}_{3_-})^{\mathrm{op}}$. -/
def c3PlusEquivAddOppositeC3Minus :
    AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3) ≃+
      (AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.leftComb 3))ᵃᵒᵖ :=
  let gP := AddMagma.CyclicEquidecMagma.gen (CyclicFreeAddMagma.rightComb 3)
  let gM := AddMagma.CyclicEquidecMagma.gen (CyclicFreeAddMagma.leftComb 3)
  have hR3 : CyclicFreeAddMagma.rightComb 3 =
      CyclicFreeAddMagma.gen + (CyclicFreeAddMagma.gen + CyclicFreeAddMagma.gen) := by
    rw [show (3 : ℕ+) = 2 + 1 from rfl, CyclicFreeAddMagma.rightComb_add_one,
      show (2 : ℕ+) = 1 + 1 from rfl, CyclicFreeAddMagma.rightComb_add_one,
      CyclicFreeAddMagma.rightComb_one]
  have hL3 : CyclicFreeAddMagma.leftComb 3 =
      (CyclicFreeAddMagma.gen + CyclicFreeAddMagma.gen) + CyclicFreeAddMagma.gen := by
    rw [show (3 : ℕ+) = 2 + 1 from rfl, CyclicFreeAddMagma.leftComb_add_one,
      show (2 : ℕ+) = 1 + 1 from rfl, CyclicFreeAddMagma.leftComb_add_one,
      CyclicFreeAddMagma.leftComb_one]
  have hR : gP = gP + (gP + gP) := by
    have h1 := (AddMagma.CyclicEquidecMagma.gen_eq_proj_self (CyclicFreeAddMagma.rightComb 3)).trans
      (congrArg (AddMagma.CyclicEquidecMagma.proj (CyclicFreeAddMagma.rightComb 3)) hR3)
    rw [map_add, map_add, AddMagma.CyclicEquidecMagma.proj_gen] at h1
    exact h1
  have hL : gM = (gM + gM) + gM := by
    have h1 := (AddMagma.CyclicEquidecMagma.gen_eq_proj_self (CyclicFreeAddMagma.leftComb 3)).trans
      (congrArg (AddMagma.CyclicEquidecMagma.proj (CyclicFreeAddMagma.leftComb 3)) hL3)
    rw [map_add, map_add, AddMagma.CyclicEquidecMagma.proj_gen] at h1
    exact h1
  let toHom : AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3) →ₙ+
      (AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.leftComb 3))ᵃᵒᵖ :=
    AddMagma.EMagma.lift (fun _ : Unit ↦ CyclicFreeAddMagma.rightComb 3) (fun _ ↦ .op gM) fun _ ↦ by
      change AddOpposite.op gM = AddOpposite.op gM + (AddOpposite.op gM + AddOpposite.op gM)
      rw [← AddOpposite.op_add, ← AddOpposite.op_add, ← hL]
  let backRaw : AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.leftComb 3) →ₙ+
      (AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3))ᵃᵒᵖ :=
    AddMagma.EMagma.lift (fun _ : Unit ↦ CyclicFreeAddMagma.leftComb 3) (fun _ ↦ .op gP) fun _ ↦ by
      change AddOpposite.op gP = (AddOpposite.op gP + AddOpposite.op gP) + AddOpposite.op gP
      rw [← AddOpposite.op_add, ← AddOpposite.op_add, ← hR]
  let invHom : (AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.leftComb 3))ᵃᵒᵖ →ₙ+
      AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3) :=
    { toFun := fun q ↦ (backRaw q.unop).unop
      map_add' := fun q₁ q₂ ↦ by simp [AddOpposite.unop_add, map_add] }
  have hleft : invHom.comp toHom = AddHom.id _ := by
    apply AddMagma.EMagma.hom_ext; intro u; cases u; rfl
  have hright_raw :
      ({ toFun := fun z ↦ (toHom (invHom (.op z))).unop
         map_add' := fun z₁ z₂ ↦ by
           simp only [AddOpposite.op_add, map_add, AddOpposite.unop_add] } :
        AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.leftComb 3) →ₙ+
          AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.leftComb 3)) = AddHom.id _ := by
    apply AddMagma.EMagma.hom_ext; intro u; cases u; rfl
  { toFun := toHom
    invFun := invHom
    left_inv := fun z ↦ DFunLike.congr_fun hleft z
    right_inv := fun q ↦ AddOpposite.unop_injective (DFunLike.congr_fun hright_raw q.unop)
    map_add' := map_add toHom }

theorem c3PlusEquivAddOppositeC3Minus_gen :
    c3PlusEquivAddOppositeC3Minus
      (AddMagma.CyclicEquidecMagma.gen (CyclicFreeAddMagma.rightComb 3)) =
        AddOpposite.op (AddMagma.CyclicEquidecMagma.gen (CyclicFreeAddMagma.leftComb 3)) := by rfl

private def c3mOp : FreeAddMagma (Fin 2) → FreeAddMagma (Fin 2) → FreeAddMagma (Fin 2)
  | .of 0, .of 0 => .of 1
  | .of 1, .of 0 => .of 0
  | x, y => x + y

private def c3mUnOp : FreeAddMagma (Fin 2) → FreeAddMagma (Fin 2) × FreeAddMagma (Fin 2)
  | .of 0 => (.of 1, .of 0)
  | .of 1 => (.of 0, .of 0)
  | x + y => (x, y)

private lemma c3mUnOp_op (x y : FreeAddMagma (Fin 2)) : c3mUnOp (c3mOp x y) = (x, y) := by
  rcases x with i | ⟨x₁, x₂⟩
  · rcases i with ⟨_ | _ | _, hi⟩ <;> try omega
    all_goals
      rcases y with j | ⟨y₁, y₂⟩
      · rcases j with ⟨_ | _ | _, hj⟩ <;> try omega
        all_goals rfl
      · rfl
  · rfl

private lemma c3mOp_ne_right_assoc (m : FreeAddMagma (Fin 2)) : m ≠ c3mOp m (c3mOp m m) := by
  rcases m with i | ⟨u, v⟩
  · rcases i with ⟨_ | _ | _, hi⟩ <;> try omega
    · exact FreeAddMagma.of_ne_add (0 : Fin 2) (.of 0) (.of 1)
    · have hi1 : (⟨0 + 1, hi⟩ : Fin 2) = 1 := rfl
      rw [hi1]
      exact FreeAddMagma.of_ne_add (1 : Fin 2) (.of 1) (.of 1 + .of 1)
  · intro h
    have hlen := congrArg FreeAddMagma.length h
    change (u + v).length = ((u + v) + ((u + v) + (u + v))).length at hlen
    simp only [FreeAddMagma.length] at hlen
    have hu := u.length_pos
    have hv := v.length_pos
    omega

/-- The cyclic equidecomposable magmas $\mathcal{C}_{3_+}$ and $\mathcal{C}_{3_-}$ are not
isomorphic. -/
theorem isEmpty_c3PlusEquivC3Minus :
    IsEmpty (AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3) ≃+
      AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.leftComb 3)) := by
  refine ⟨fun e ↦ ?_⟩
  let addC3m : Add (FreeAddMagma (Fin 2)) := ⟨c3mOp⟩
  have hequi : @IsEquidecAddMagma (FreeAddMagma (Fin 2)) addC3m :=
    { eq_of_add_eq_add := fun {x y x' y'} h ↦ Prod.mk.inj <| by
        rw [← c3mUnOp_op x y, ← c3mUnOp_op x' y']
        exact congrArg c3mUnOp h }
  let evalM : @AddHom (AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.leftComb 3))
      (FreeAddMagma (Fin 2)) _ addC3m :=
    @AddMagma.EMagma.lift Unit (FreeAddMagma (Fin 2)) addC3m hequi
      (fun _ : Unit ↦ CyclicFreeAddMagma.leftComb 3) (fun _ ↦ .of 0) (fun _ ↦ rfl)
  let gP := AddMagma.CyclicEquidecMagma.gen (CyclicFreeAddMagma.rightComb 3)
  have hR3 : CyclicFreeAddMagma.rightComb 3 =
      CyclicFreeAddMagma.gen + (CyclicFreeAddMagma.gen + CyclicFreeAddMagma.gen) := by
    rw [show (3 : ℕ+) = 2 + 1 from rfl, CyclicFreeAddMagma.rightComb_add_one,
      show (2 : ℕ+) = 1 + 1 from rfl, CyclicFreeAddMagma.rightComb_add_one,
      CyclicFreeAddMagma.rightComb_one]
  have hR : gP = gP + (gP + gP) := by
    have h1 := (AddMagma.CyclicEquidecMagma.gen_eq_proj_self (CyclicFreeAddMagma.rightComb 3)).trans
      (congrArg (AddMagma.CyclicEquidecMagma.proj (CyclicFreeAddMagma.rightComb 3)) hR3)
    rw [map_add, map_add, AddMagma.CyclicEquidecMagma.proj_gen] at h1
    exact h1
  have hz : e gP = e gP + (e gP + e gP) := by
    have := congrArg e hR
    simpa only [map_add] using this
  have hm : evalM (e gP) = c3mOp (evalM (e gP)) (c3mOp (evalM (e gP)) (evalM (e gP))) := by
    have h1 := congrArg evalM hz
    rw [AddHom.map_add, AddHom.map_add] at h1
    exact h1
  exact c3mOp_ne_right_assoc (evalM (e gP)) hm

/-! ### 3. Example 7.4(3): Presentation of
$\langle \varepsilon, \beta^* \alpha \rangle \subset \mathbf{Lan}$ -/

/-- Presentation isomorphism $\langle \varepsilon, \beta^*\alpha \rangle \simeq_+
\langle a, b \mid b \approx a + b \rangle_\boxminus$ inside `BinaryLanguage`. -/
noncomputable def binaryLanguageClosureEquivPresented :
    AddSubsemigroup.closure
      ({(1 : BinaryLanguage),
        BinaryLanguage.betaStar * ⟨({[false]} : Language Bool)⟩} : Set BinaryLanguage) ≃+
      AddMagma.PresentedEquidec Bool
        {(_root_.FreeAddMagma.of true,
          _root_.FreeAddMagma.of false + _root_.FreeAddMagma.of true)} := by
  let a : BinaryLanguage := 1
  let b : BinaryLanguage := BinaryLanguage.betaStar * ⟨({[false]} : Language Bool)⟩
  let R : Set (FreeAddMagma Bool × FreeAddMagma Bool) :=
    {(_root_.FreeAddMagma.of true, _root_.FreeAddMagma.of false + _root_.FreeAddMagma.of true)}
  let f : Bool → BinaryLanguage := fun | false => a | true => b
  have hab : a + b = b := BinaryLanguage.one_add_betaStar_mul_singleton_false
  have ha_nil : [] ∈ a.toLanguage := rfl
  have hb_nil : [] ∉ b.toLanguage := by
    rw [← hab]; exact BinaryLanguage.nil_notMem_toLanguage_add a b
  let φ : AddMagma.PresentedEquidec Bool R →ₙ+ BinaryLanguage :=
    AddMagma.PresentedEquidec.lift R f fun p hp ↦ by
      rcases hp with rfl; exact hab.symm
  have hrel : AddMagma.PresentedEquidec.of R true =
      AddMagma.PresentedEquidec.of R false + AddMagma.PresentedEquidec.of R true :=
    AddMagma.PresentedEquidec.mk_eq_of_mem rfl
  have hinj_term : ∀ n : ℕ, ∀ t₁ t₂ : FreeAddMagma Bool, t₁.length + t₂.length ≤ n →
      _root_.FreeAddMagma.lift f t₁ = _root_.FreeAddMagma.lift f t₂ →
      AddMagma.PresentedEquidec.mk R t₁ = AddMagma.PresentedEquidec.mk R t₂ := by
    intro n
    induction n with
    | zero =>
      intro t₁ t₂ hle
      have h1 := t₁.length_pos
      omega
    | succ n ih =>
      intro t₁ t₂ hle hEq
      rcases t₁ with b₁ | ⟨u₁, v₁⟩
      · cases b₁
        · rcases t₂ with b₂ | ⟨u₂, v₂⟩
          · cases b₂
            · rfl
            · change a = b at hEq; exact (hb_nil (hEq ▸ ha_nil)).elim
          · change a = _root_.FreeAddMagma.lift f u₂ + _root_.FreeAddMagma.lift f v₂ at hEq
            exact (BinaryLanguage.nil_notMem_toLanguage_add _ _ (hEq ▸ ha_nil)).elim
        · rcases t₂ with b₂ | ⟨u₂, v₂⟩
          · cases b₂
            · change b = a at hEq; exact (hb_nil (hEq.symm ▸ ha_nil)).elim
            · rfl
          · have hsum : a + b = _root_.FreeAddMagma.lift f u₂ + _root_.FreeAddMagma.lift f v₂ :=
              hab.trans hEq
            obtain ⟨hu, hv⟩ := IsEquidecAddMagma.eq_of_add_eq_add hsum
            have hu' := ih (.of false) u₂ (by
              have := v₂.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hu
            have hv' := ih (.of true) v₂ (by
              have := u₂.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hv
            rw [AddMagma.PresentedEquidec.mk_of, hrel]
            change AddMagma.PresentedEquidec.mk R (.of false) +
              AddMagma.PresentedEquidec.mk R (.of true) = AddMagma.PresentedEquidec.mk R (u₂ + v₂)
            rw [map_add, ← hu', ← hv']
      · rcases t₂ with b₂ | ⟨u₂, v₂⟩
        · cases b₂
          · change _root_.FreeAddMagma.lift f u₁ + _root_.FreeAddMagma.lift f v₁ = a at hEq
            exact (BinaryLanguage.nil_notMem_toLanguage_add _ _ (hEq.symm ▸ ha_nil)).elim
          · have hsum : _root_.FreeAddMagma.lift f u₁ + _root_.FreeAddMagma.lift f v₁ = a + b :=
              hEq.trans hab.symm
            obtain ⟨hu, hv⟩ := IsEquidecAddMagma.eq_of_add_eq_add hsum
            have hu' := ih u₁ (.of false) (by
              have := v₁.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hu
            have hv' := ih v₁ (.of true) (by
              have := u₁.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hv
            change AddMagma.PresentedEquidec.mk R (u₁ + v₁) = _
            rw [map_add, hu', hv']
            simp only [AddMagma.PresentedEquidec.mk_of]
            exact hrel.symm
        · obtain ⟨hu, hv⟩ := IsEquidecAddMagma.eq_of_add_eq_add hEq
          have hu' := ih u₁ u₂ (by
            have := v₁.length_pos; have := v₂.length_pos
            simp only [FreeAddMagma.length] at hle ⊢; omega) hu
          have hv' := ih v₁ v₂ (by
            have := u₁.length_pos; have := u₂.length_pos
            simp only [FreeAddMagma.length] at hle ⊢; omega) hv
          change AddMagma.PresentedEquidec.mk R (u₁ + v₁) =
            AddMagma.PresentedEquidec.mk R (u₂ + v₂)
          rw [map_add, map_add, hu', hv']
  have hmem : ∀ q : AddMagma.PresentedEquidec Bool R,
      φ q ∈ AddSubsemigroup.closure ({a, b} : Set BinaryLanguage) := fun q ↦ by
    obtain ⟨t, rfl⟩ := AddMagma.PresentedEquidec.mk_surjective R q
    induction t using _root_.FreeAddMagma.recOnAdd with
    | ih1 c => cases c <;> exact AddSubsemigroup.subset_closure (by simp [φ, f])
    | ih2 u v ihu ihv => rw [map_add, map_add]; exact add_mem ihu ihv
  let ψ : AddMagma.PresentedEquidec Bool R →ₙ+
      AddSubsemigroup.closure ({a, b} : Set BinaryLanguage) :=
    { toFun := fun q ↦ ⟨φ q, hmem q⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add φ _ _) }
  have hbij : Function.Bijective ψ := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · obtain ⟨t₁, rfl⟩ := AddMagma.PresentedEquidec.mk_surjective R q₁
      obtain ⟨t₂, rfl⟩ := AddMagma.PresentedEquidec.mk_surjective R q₂
      exact hinj_term (t₁.length + t₂.length) t₁ t₂ le_rfl (congrArg Subtype.val h)
    · induction hx using AddSubsemigroup.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · exact ⟨AddMagma.PresentedEquidec.of R false, rfl⟩
        · exact ⟨AddMagma.PresentedEquidec.of R true, rfl⟩
      | add x₁ x₂ _ _ ih₁ ih₂ =>
        obtain ⟨q₁, hq₁⟩ := ih₁
        obtain ⟨q₂, hq₂⟩ := ih₂
        exact ⟨q₁ + q₂, by rw [map_add, hq₁, hq₂]; rfl⟩
  exact (AddEquiv.ofBijective ψ hbij).symm

/-! ### 4. Example 7.4(4): Presentation and Free Decomposition of
$\langle \circ, t \rangle \subset \mathbf{Tree}$ -/

/-- Presentation isomorphism $\langle \circ, t \rangle \simeq_+
\langle a, b \mid b \approx b + b \rangle_\boxminus$ inside `PlanarBinaryTree`. -/
noncomputable def planarTreeClosureEquivPresented :
    AddSubsemigroup.closure
      ({PlanarBinaryTree.oneVertex,
        (LabelledPlanarTree.fullInfiniteTree : PlanarBinaryTree)} : Set PlanarBinaryTree) ≃+
      AddMagma.PresentedEquidec Bool
        {(_root_.FreeAddMagma.of true,
          _root_.FreeAddMagma.of true + _root_.FreeAddMagma.of true)} := by
  let a : PlanarBinaryTree := PlanarBinaryTree.oneVertex
  let b : PlanarBinaryTree := LabelledPlanarTree.fullInfiniteTree
  let R : Set (FreeAddMagma Bool × FreeAddMagma Bool) :=
    {(_root_.FreeAddMagma.of true, _root_.FreeAddMagma.of true + _root_.FreeAddMagma.of true)}
  let f : Bool → PlanarBinaryTree := fun | false => a | true => b
  have hbb : b + b = b := LabelledPlanarTree.fullInfiniteTree_add_fullInfiniteTree
  have ha_ind : AddMagma.IsIndecomposable a := PlanarBinaryTree.isIndecomposable_oneVertex
  let φ : AddMagma.PresentedEquidec Bool R →ₙ+ PlanarBinaryTree :=
    AddMagma.PresentedEquidec.lift R f fun p hp ↦ by
      rcases hp with rfl; exact hbb.symm
  have hrel : AddMagma.PresentedEquidec.of R true =
      AddMagma.PresentedEquidec.of R true + AddMagma.PresentedEquidec.of R true :=
    AddMagma.PresentedEquidec.mk_eq_of_mem rfl
  have hinj_term : ∀ n : ℕ, ∀ t₁ t₂ : FreeAddMagma Bool, t₁.length + t₂.length ≤ n →
      _root_.FreeAddMagma.lift f t₁ = _root_.FreeAddMagma.lift f t₂ →
      AddMagma.PresentedEquidec.mk R t₁ = AddMagma.PresentedEquidec.mk R t₂ := by
    intro n
    induction n with
    | zero =>
      intro t₁ t₂ hle
      have h1 := t₁.length_pos
      omega
    | succ n ih =>
      intro t₁ t₂ hle hEq
      rcases t₁ with b₁ | ⟨u₁, v₁⟩
      · cases b₁
        · rcases t₂ with b₂ | ⟨u₂, v₂⟩
          · cases b₂
            · rfl
            · exact (ha_ind ⟨b, b, hEq.trans hbb.symm⟩).elim
          · exact (ha_ind ⟨_, _, hEq⟩).elim
        · rcases t₂ with b₂ | ⟨u₂, v₂⟩
          · cases b₂
            · exact (ha_ind ⟨b, b, hEq.symm.trans hbb.symm⟩).elim
            · rfl
          · have hsum : b + b = _root_.FreeAddMagma.lift f u₂ + _root_.FreeAddMagma.lift f v₂ :=
              hbb.trans hEq
            obtain ⟨hu, hv⟩ := IsEquidecAddMagma.eq_of_add_eq_add hsum
            have hu' := ih (.of true) u₂ (by
              have := v₂.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hu
            have hv' := ih (.of true) v₂ (by
              have := u₂.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hv
            rw [AddMagma.PresentedEquidec.mk_of, hrel]
            change AddMagma.PresentedEquidec.mk R (.of true) +
              AddMagma.PresentedEquidec.mk R (.of true) = AddMagma.PresentedEquidec.mk R (u₂ + v₂)
            rw [map_add, ← hu', ← hv']
      · rcases t₂ with b₂ | ⟨u₂, v₂⟩
        · cases b₂
          · exact (ha_ind ⟨_, _, hEq.symm⟩).elim
          · have hsum : _root_.FreeAddMagma.lift f u₁ + _root_.FreeAddMagma.lift f v₁ = b + b :=
              hEq.trans hbb.symm
            obtain ⟨hu, hv⟩ := IsEquidecAddMagma.eq_of_add_eq_add hsum
            have hu' := ih u₁ (.of true) (by
              have := v₁.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hu
            have hv' := ih v₁ (.of true) (by
              have := u₁.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hv
            change AddMagma.PresentedEquidec.mk R (u₁ + v₁) = _
            rw [map_add, hu', hv']
            simp only [AddMagma.PresentedEquidec.mk_of]
            exact hrel.symm
        · obtain ⟨hu, hv⟩ := IsEquidecAddMagma.eq_of_add_eq_add hEq
          have hu' := ih u₁ u₂ (by
            have := v₁.length_pos; have := v₂.length_pos
            simp only [FreeAddMagma.length] at hle ⊢; omega) hu
          have hv' := ih v₁ v₂ (by
            have := u₁.length_pos; have := u₂.length_pos
            simp only [FreeAddMagma.length] at hle ⊢; omega) hv
          change AddMagma.PresentedEquidec.mk R (u₁ + v₁) =
            AddMagma.PresentedEquidec.mk R (u₂ + v₂)
          rw [map_add, map_add, hu', hv']
  have hmem : ∀ q : AddMagma.PresentedEquidec Bool R,
      φ q ∈ AddSubsemigroup.closure ({a, b} : Set PlanarBinaryTree) := fun q ↦ by
    obtain ⟨t, rfl⟩ := AddMagma.PresentedEquidec.mk_surjective R q
    induction t using _root_.FreeAddMagma.recOnAdd with
    | ih1 c => cases c <;> exact AddSubsemigroup.subset_closure (by simp [φ, f])
    | ih2 u v ihu ihv => rw [map_add, map_add]; exact add_mem ihu ihv
  let ψ : AddMagma.PresentedEquidec Bool R →ₙ+
      AddSubsemigroup.closure ({a, b} : Set PlanarBinaryTree) :=
    { toFun := fun q ↦ ⟨φ q, hmem q⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add φ _ _) }
  have hbij : Function.Bijective ψ := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · obtain ⟨t₁, rfl⟩ := AddMagma.PresentedEquidec.mk_surjective R q₁
      obtain ⟨t₂, rfl⟩ := AddMagma.PresentedEquidec.mk_surjective R q₂
      exact hinj_term (t₁.length + t₂.length) t₁ t₂ le_rfl (congrArg Subtype.val h)
    · induction hx using AddSubsemigroup.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · exact ⟨AddMagma.PresentedEquidec.of R false, rfl⟩
        · exact ⟨AddMagma.PresentedEquidec.of R true, rfl⟩
      | add x₁ x₂ _ _ ih₁ ih₂ =>
        obtain ⟨q₁, hq₁⟩ := ih₁
        obtain ⟨q₂, hq₂⟩ := ih₂
        exact ⟨q₁ + q₂, by rw [map_add, hq₁, hq₂]; rfl⟩
  exact (AddEquiv.ofBijective ψ hbij).symm

/-- Free-product isomorphism $\langle a, b \mid b \approx b + b \rangle_\boxminus \simeq_+
\mathbb{M} * \mathcal{I}$. -/
def presentedTreeEquivFreeProd :
    AddMagma.PresentedEquidec Bool
      {(_root_.FreeAddMagma.of true,
        _root_.FreeAddMagma.of true + _root_.FreeAddMagma.of true)} ≃+
      AddMagma.EquidecFreeProd CyclicFreeAddMagma PUnit :=
  let R : Set (FreeAddMagma Bool × FreeAddMagma Bool) :=
    {(_root_.FreeAddMagma.of true, _root_.FreeAddMagma.of true + _root_.FreeAddMagma.of true)}
  let toHom : AddMagma.PresentedEquidec Bool R →ₙ+
      AddMagma.EquidecFreeProd CyclicFreeAddMagma PUnit :=
    AddMagma.PresentedEquidec.lift R
      (fun | false => AddMagma.EquidecFreeProd.inl CyclicFreeAddMagma.gen
           | true => AddMagma.EquidecFreeProd.inr PUnit.unit) fun p hp ↦ by
      rcases hp with rfl
      change AddMagma.EquidecFreeProd.inr PUnit.unit =
        AddMagma.EquidecFreeProd.inr PUnit.unit + AddMagma.EquidecFreeProd.inr PUnit.unit
      rw [← map_add (AddMagma.EquidecFreeProd.inr (M := CyclicFreeAddMagma))]
  let rightHom : PUnit →ₙ+ AddMagma.PresentedEquidec Bool R :=
    { toFun := fun _ ↦ AddMagma.PresentedEquidec.of R true
      map_add' := fun _ _ ↦ AddMagma.PresentedEquidec.mk_eq_of_mem rfl }
  let invHom : AddMagma.EquidecFreeProd CyclicFreeAddMagma PUnit →ₙ+
      AddMagma.PresentedEquidec Bool R :=
    AddMagma.EquidecFreeProd.lift
      (_root_.FreeAddMagma.lift (fun _ ↦ AddMagma.PresentedEquidec.of R false)) rightHom
  have hleft : invHom.comp toHom = AddHom.id _ := by
    apply AddMagma.PresentedEquidec.hom_ext
    rintro (_ | _) <;> rfl
  have hright : toHom.comp invHom = AddHom.id _ := by
    apply AddMagma.EquidecFreeProd.hom_ext
    · ext u; cases u; rfl
    · ext u; cases u; rfl
  { toFun := toHom
    invFun := invHom
    left_inv := fun q ↦ DFunLike.congr_fun hleft q
    right_inv := fun q ↦ DFunLike.congr_fun hright q
    map_add' := map_add toHom }

/-- Combined free-product isomorphism $\langle \circ, t \rangle \simeq_+ \mathbb{M} * \mathcal{I}$.
-/
noncomputable def planarTreeClosureEquivFreeProd :
    AddSubsemigroup.closure
      ({PlanarBinaryTree.oneVertex,
        (LabelledPlanarTree.fullInfiniteTree : PlanarBinaryTree)} : Set PlanarBinaryTree) ≃+
      AddMagma.EquidecFreeProd CyclicFreeAddMagma PUnit :=
  planarTreeClosureEquivPresented.trans presentedTreeEquivFreeProd

/-! ### 5. Example 7.4(5): Presentation of $\mathbb{N}_\diamond$ -/

namespace PNatDiamondMagma

/-- Presentation isomorphism $\mathbb{N}_\diamond \simeq_+
\langle a, b \mid a \approx a + a,\; b \approx a + b \rangle_\boxminus$. -/
noncomputable def equivPresented :
    PNatDiamondMagma ≃+
      AddMagma.PresentedEquidec Bool
        {(_root_.FreeAddMagma.of false,
          _root_.FreeAddMagma.of false + _root_.FreeAddMagma.of false),
         (_root_.FreeAddMagma.of true,
          _root_.FreeAddMagma.of false + _root_.FreeAddMagma.of true)} := by
  let R : Set (FreeAddMagma Bool × FreeAddMagma Bool) :=
    {(_root_.FreeAddMagma.of false,
      _root_.FreeAddMagma.of false + _root_.FreeAddMagma.of false),
     (_root_.FreeAddMagma.of true,
      _root_.FreeAddMagma.of false + _root_.FreeAddMagma.of true)}
  let f : Bool → PNatDiamondMagma := fun | false => ⟨1⟩ | true => ⟨2⟩
  let φ : AddMagma.PresentedEquidec Bool R →ₙ+ PNatDiamondMagma :=
    AddMagma.PresentedEquidec.lift R f fun p hp ↦ by
      rcases hp with rfl | rfl
      · exact one_add_one.symm
      · exact one_add_two.symm
  have hrelF : AddMagma.PresentedEquidec.of R false =
      AddMagma.PresentedEquidec.of R false + AddMagma.PresentedEquidec.of R false :=
    AddMagma.PresentedEquidec.mk_eq_of_mem (Or.inl rfl)
  have hrelT : AddMagma.PresentedEquidec.of R true =
      AddMagma.PresentedEquidec.of R false + AddMagma.PresentedEquidec.of R true :=
    AddMagma.PresentedEquidec.mk_eq_of_mem (Or.inr rfl)
  have h12 : (⟨1⟩ : PNatDiamondMagma) ≠ ⟨2⟩ := by decide
  have hinj_term : ∀ n : ℕ, ∀ t₁ t₂ : FreeAddMagma Bool, t₁.length + t₂.length ≤ n →
      _root_.FreeAddMagma.lift f t₁ = _root_.FreeAddMagma.lift f t₂ →
      AddMagma.PresentedEquidec.mk R t₁ = AddMagma.PresentedEquidec.mk R t₂ := by
    intro n
    induction n with
    | zero =>
      intro t₁ t₂ hle
      have h1 := t₁.length_pos
      omega
    | succ n ih =>
      intro t₁ t₂ hle hEq
      rcases t₁ with b₁ | ⟨u₁, v₁⟩
      · cases b₁
        · rcases t₂ with b₂ | ⟨u₂, v₂⟩
          · cases b₂
            · rfl
            · exact (h12 hEq).elim
          · have hsum : (⟨1⟩ : PNatDiamondMagma) + ⟨1⟩ =
                _root_.FreeAddMagma.lift f u₂ + _root_.FreeAddMagma.lift f v₂ :=
              one_add_one.trans hEq
            obtain ⟨hu, hv⟩ := IsEquidecAddMagma.eq_of_add_eq_add hsum
            have hu' := ih (.of false) u₂ (by
              have := v₂.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hu
            have hv' := ih (.of false) v₂ (by
              have := u₂.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hv
            rw [AddMagma.PresentedEquidec.mk_of, hrelF]
            change AddMagma.PresentedEquidec.mk R (.of false) +
              AddMagma.PresentedEquidec.mk R (.of false) = AddMagma.PresentedEquidec.mk R (u₂ + v₂)
            rw [map_add, ← hu', ← hv']
        · rcases t₂ with b₂ | ⟨u₂, v₂⟩
          · cases b₂
            · exact (h12 hEq.symm).elim
            · rfl
          · have hsum : (⟨1⟩ : PNatDiamondMagma) + ⟨2⟩ =
                _root_.FreeAddMagma.lift f u₂ + _root_.FreeAddMagma.lift f v₂ :=
              one_add_two.trans hEq
            obtain ⟨hu, hv⟩ := IsEquidecAddMagma.eq_of_add_eq_add hsum
            have hu' := ih (.of false) u₂ (by
              have := v₂.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hu
            have hv' := ih (.of true) v₂ (by
              have := u₂.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hv
            rw [AddMagma.PresentedEquidec.mk_of, hrelT]
            change AddMagma.PresentedEquidec.mk R (.of false) +
              AddMagma.PresentedEquidec.mk R (.of true) = AddMagma.PresentedEquidec.mk R (u₂ + v₂)
            rw [map_add, ← hu', ← hv']
      · rcases t₂ with b₂ | ⟨u₂, v₂⟩
        · cases b₂
          · have hsum : _root_.FreeAddMagma.lift f u₁ + _root_.FreeAddMagma.lift f v₁ =
                (⟨1⟩ : PNatDiamondMagma) + ⟨1⟩ := hEq.trans one_add_one.symm
            obtain ⟨hu, hv⟩ := IsEquidecAddMagma.eq_of_add_eq_add hsum
            have hu' := ih u₁ (.of false) (by
              have := v₁.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hu
            have hv' := ih v₁ (.of false) (by
              have := u₁.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hv
            change AddMagma.PresentedEquidec.mk R (u₁ + v₁) = _
            rw [map_add, hu', hv']
            simp only [AddMagma.PresentedEquidec.mk_of]
            exact hrelF.symm
          · have hsum : _root_.FreeAddMagma.lift f u₁ + _root_.FreeAddMagma.lift f v₁ =
                (⟨1⟩ : PNatDiamondMagma) + ⟨2⟩ := hEq.trans one_add_two.symm
            obtain ⟨hu, hv⟩ := IsEquidecAddMagma.eq_of_add_eq_add hsum
            have hu' := ih u₁ (.of false) (by
              have := v₁.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hu
            have hv' := ih v₁ (.of true) (by
              have := u₁.length_pos; simp only [FreeAddMagma.length] at hle ⊢; omega) hv
            change AddMagma.PresentedEquidec.mk R (u₁ + v₁) = _
            rw [map_add, hu', hv']
            simp only [AddMagma.PresentedEquidec.mk_of]
            exact hrelT.symm
        · obtain ⟨hu, hv⟩ := IsEquidecAddMagma.eq_of_add_eq_add hEq
          have hu' := ih u₁ u₂ (by
            have := v₁.length_pos; have := v₂.length_pos
            simp only [FreeAddMagma.length] at hle ⊢; omega) hu
          have hv' := ih v₁ v₂ (by
            have := u₁.length_pos; have := u₂.length_pos
            simp only [FreeAddMagma.length] at hle ⊢; omega) hv
          change AddMagma.PresentedEquidec.mk R (u₁ + v₁) =
            AddMagma.PresentedEquidec.mk R (u₂ + v₂)
          rw [map_add, map_add, hu', hv']
  have hsurj : Function.Surjective φ := fun z ↦ by
    have hmem : z ∈ AddSubsemigroup.closure
        ({(⟨1⟩ : PNatDiamondMagma), ⟨2⟩} : Set PNatDiamondMagma) :=
      closure_one_two_eq_top.symm ▸ trivial
    induction hmem using AddSubsemigroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact ⟨AddMagma.PresentedEquidec.of R false, rfl⟩
      · exact ⟨AddMagma.PresentedEquidec.of R true, rfl⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨q₁, rfl⟩ := ih₁
      obtain ⟨q₂, rfl⟩ := ih₂
      exact ⟨q₁ + q₂, map_add φ q₁ q₂⟩
  have hinj : Function.Injective φ := fun q₁ q₂ h ↦ by
    obtain ⟨t₁, rfl⟩ := AddMagma.PresentedEquidec.mk_surjective R q₁
    obtain ⟨t₂, rfl⟩ := AddMagma.PresentedEquidec.mk_surjective R q₂
    exact hinj_term (t₁.length + t₂.length) t₁ t₂ le_rfl h
  exact (AddEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

end PNatDiamondMagma

end Papers.arxiv_2407_17698
