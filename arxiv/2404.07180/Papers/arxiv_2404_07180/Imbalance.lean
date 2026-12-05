module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07180.BohrRegularity
public import Papers.arxiv_2404_07180.GowersHolder

/-!
# Regularization, Starting Bounds, and Vertical-Segments Imbalance

This module formalizes Steps 1–2 of the density-increment argument for Luka Milićević's paper
*Good bounds for sets lacking skew corners* (`arXiv:2404.07180v1`) under standard Lean axioms:

1. **Set indicators, vertical column densities, and balanced functions** (`setInd`, `vertDensity`,
   `balancedFn`), together with supremum bounds, support bounds, and shift-expectation identities.
2. **Column dichotomy and Bohr scale regularization** (`step1_column_dichotomy`,
   `step1_bohr_regularization`, `step1_translate_regularize`).
3. **Starting configuration bounds** (`starting_bounds`) via regular Bohr change of variables.
4. **Imbalance step** (`step2_imbalance`) passing from skew-corner-freeness and column density
   bounds to a large `2r`-th vertical segments norm of the balanced function.

## Main declarations

* `Papers.arxiv_2404_07180.setInd`, `Papers.arxiv_2404_07180.vertDensity`,
  `Papers.arxiv_2404_07180.balancedFn`
* `Papers.arxiv_2404_07180.step1_column_dichotomy`,
  `Papers.arxiv_2404_07180.step1_bohr_regularization`,
  `Papers.arxiv_2404_07180.step1_translate_regularize`
* `Papers.arxiv_2404_07180.starting_bounds`
* `Papers.arxiv_2404_07180.step2_imbalance`

## Source correspondence

* Section 3, Step 1 (`main.tex` lines 475–498): `step1_column_dichotomy`,
  `step1_bohr_regularization`, `step1_translate_regularize`.
* Section 3, Step 2 and Claim 12 (`main.tex` lines 499–576): `setInd`, `vertDensity`,
  `balancedFn`, `starting_bounds`, `step2_imbalance`.

## Formalization Notes

None in this file (see `README.md#formalization-notes` for Corollary 2, Lemma 3, Corollary 6,
and Lemma 10).
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

/-! ### 1. Set Indicators, Vertical Column Density, and Balanced Functions -/

section HelperFunctions

section SetInd
variable {α : Type*} [DecidableEq α]

/-- Real-valued `{0, 1}` indicator function of a `Finset α`. -/
def setInd (S : Finset α) (x : α) : ℝ := if x ∈ S then 1 else 0

theorem setInd_def (S : Finset α) (x : α) : setInd S x = if x ∈ S then 1 else 0 := rfl

@[simp, grind =] theorem setInd_of_mem {S : Finset α} {x : α} (h : x ∈ S) : setInd S x = 1 := by
  simp [setInd, h]

@[simp, grind =] theorem setInd_of_notMem {S : Finset α} {x : α} (h : x ∉ S) : setInd S x = 0 := by
  simp [setInd, h]

theorem setInd_nonneg (S : Finset α) (x : α) : 0 ≤ setInd S x := by
  by_cases h : x ∈ S <;> simp [h]

theorem setInd_le_one (S : Finset α) (x : α) : setInd S x ≤ 1 := by
  by_cases h : x ∈ S <;> simp [h]

theorem abs_setInd_le_one (S : Finset α) (x : α) : |setInd S x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [setInd_nonneg S x], setInd_le_one S x⟩

theorem setInd_zero_or_one (S : Finset α) (x : α) : setInd S x = 0 ∨ setInd S x = 1 := by
  by_cases h : x ∈ S <;> simp [h]

@[simp] theorem setInd_mul_self (S : Finset α) (x : α) : setInd S x * setInd S x = setInd S x := by
  by_cases h : x ∈ S <;> simp [h]

@[simp] theorem setInd_sq (S : Finset α) (x : α) : setInd S x ^ 2 = setInd S x := by
  rw [sq, setInd_mul_self]

theorem sum_setInd_eq_card_inter (B X : Finset α) : ∑ x ∈ B, setInd X x = (#(X ∩ B) : ℝ) := by
  simp only [setInd_def, Finset.sum_boole]; congr 2; ext x; simp [Finset.mem_inter, and_comm]

/-- Expectation of `setInd X` over `B` equals `#(X ∩ B) / #B`. -/
theorem finAvg_setInd_eq_div (B X : Finset α) :
    finAvg B (setInd X) = (#(X ∩ B) : ℝ) / (#B : ℝ) := by
  rw [finAvg_def, sum_setInd_eq_card_inter, div_eq_inv_mul]

/-- When `X ⊆ B`, the expectation of `setInd X` over `B` equals `#X / #B`. -/
theorem finAvg_setInd_of_subset {B X : Finset α} (h : X ⊆ B) :
    finAvg B (setInd X) = (#X : ℝ) / (#B : ℝ) := by
  rw [finAvg_setInd_eq_div, Finset.inter_eq_left.mpr h]
end SetInd

private lemma singleton_add_eq_image {G : Type*} [Add G] [DecidableEq G] (z : G) (B : Finset G) :
    ({z} + B : Finset G) = B.image (z + ·) := by ext x; simp [Finset.mem_add]

/-- Shifted expectation `𝔼_{a ∈ B} setInd X (z + a)` equals `#(X ∩ ({z} + B)) / #B`. -/
theorem finAvg_shift_setInd_eq_div {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B X : Finset G) (z : G) :
    finAvg B (fun a ↦ setInd X (z + a)) = (#(X ∩ ({z} + B)) : ℝ) / (#B : ℝ) := by
  rw [finAvg_def, div_eq_inv_mul]; congr 1
  rw [show (∑ a ∈ B, setInd X (z + a)) = ∑ u ∈ ({z} + B), setInd X u by
    rw [singleton_add_eq_image, Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)],
    sum_setInd_eq_card_inter]

section VertAndBalanced
variable {N : ℕ}

/-- Vertical column density `𝔼_{y ∈ B} setInd A (x, y)` of `A ⊆ ZMod N × ZMod N` at `x` in `B`. -/
noncomputable def vertDensity (B : Finset (ZMod N)) (A : Finset (ZMod N × ZMod N)) (x : ZMod N) :
    ℝ := finAvg B (fun y ↦ setInd A (x, y))

theorem vertDensity_def (B : Finset (ZMod N)) (A : Finset (ZMod N × ZMod N)) (x : ZMod N) :
    vertDensity B A x = finAvg B (fun y ↦ setInd A (x, y)) := rfl

theorem vertDensity_nonneg (B : Finset (ZMod N)) (A : Finset (ZMod N × ZMod N)) (x : ZMod N) :
    0 ≤ vertDensity B A x := finAvg_nonneg fun _ _ ↦ setInd_nonneg _ _

theorem vertDensity_le_one (B : Finset (ZMod N)) (A : Finset (ZMod N × ZMod N)) (x : ZMod N) :
    vertDensity B A x ≤ 1 := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [vertDensity]
  · exact (finAvg_le_finAvg fun _ _ ↦ setInd_le_one _ _).trans_eq (finAvg_const hB 1)

theorem abs_vertDensity_le_one (B : Finset (ZMod N)) (A : Finset (ZMod N × ZMod N)) (x : ZMod N) :
    |vertDensity B A x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [vertDensity_nonneg B A x], vertDensity_le_one B A x⟩

/-- Outside `X`, the vertical column density of `A ⊆ X ×ˢ B` vanishes. -/
theorem vertDensity_eq_zero_of_notMem {X B : Finset (ZMod N)} {A : Finset (ZMod N × ZMod N)}
    (hA : A ⊆ X ×ˢ B) {x : ZMod N} (hx : x ∉ X) : vertDensity B A x = 0 := by
  rw [vertDensity_def, finAvg_def, Finset.sum_eq_zero, mul_zero]
  exact fun _ _ ↦ setInd_of_notMem fun hmem ↦ hx (Finset.mem_product.mp (hA hmem)).1

/-- The balanced function `setInd A (x, y) - vertDensity B A x` of `A` relative to `B`. -/
noncomputable def balancedFn (B : Finset (ZMod N)) (A : Finset (ZMod N × ZMod N))
    (p : ZMod N × ZMod N) : ℝ := setInd A p - vertDensity B A p.1

theorem balancedFn_def (B : Finset (ZMod N)) (A : Finset (ZMod N × ZMod N))
    (p : ZMod N × ZMod N) : balancedFn B A p = setInd A p - vertDensity B A p.1 := rfl

@[simp] theorem balancedFn_mk (B : Finset (ZMod N)) (A : Finset (ZMod N × ZMod N))
    (x y : ZMod N) : balancedFn B A (x, y) = setInd A (x, y) - vertDensity B A x := rfl

theorem abs_balancedFn_le_one (B : Finset (ZMod N)) (A : Finset (ZMod N × ZMod N))
    (p : ZMod N × ZMod N) : |balancedFn B A p| ≤ 1 :=
  (balancedFn_def B A p).symm ▸ abs_le.mpr
    ⟨by linarith [setInd_nonneg A p, vertDensity_le_one B A p.1],
      by linarith [setInd_le_one A p, vertDensity_nonneg B A p.1]⟩

/-- When `A ⊆ X ×ˢ B` and `p.1 ∉ X`, `balancedFn B A p = 0`. -/
theorem balancedFn_eq_zero_of_notMem {X B : Finset (ZMod N)} {A : Finset (ZMod N × ZMod N)}
    (hA : A ⊆ X ×ˢ B) {p : ZMod N × ZMod N} (hp : p.1 ∉ X) : balancedFn B A p = 0 := by
  rw [balancedFn_def, setInd_of_notMem fun hmem ↦ hp (Finset.mem_product.mp (hA hmem)).1,
    vertDensity_eq_zero_of_notMem hA hp, sub_zero]

/-- Pointwise domination `|balancedFn B A p| ≤ setInd X p.1` whenever `A ⊆ X ×ˢ B`. -/
theorem abs_balancedFn_le_setInd {X B : Finset (ZMod N)} {A : Finset (ZMod N × ZMod N)}
    (hA : A ⊆ X ×ˢ B) (p : ZMod N × ZMod N) : |balancedFn B A p| ≤ setInd X p.1 := by
  by_cases hp : p.1 ∈ X
  · rw [setInd_of_mem hp]; exact abs_balancedFn_le_one B A p
  · rw [balancedFn_eq_zero_of_notMem hA hp, abs_zero, setInd_of_notMem hp]
end VertAndBalanced

end HelperFunctions

/-! ### 2. Step 1: Column Partition and Bohr Scale Regularization -/

section Step1Regularization

private lemma sum_vertDensity_mul_card {N : ℕ} {S B : Finset (ZMod N)}
    (hB : B.Nonempty) (A : Finset (ZMod N × ZMod N)) :
    (∑ x ∈ S, vertDensity B A x) * (#B : ℝ) = (#(A ∩ (S ×ˢ B)) : ℝ) := by
  simp_rw [vertDensity_def, finAvg_def, ← Finset.mul_sum]
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hB.card_pos.ne'), one_mul,
    ← Finset.sum_product', sum_setInd_eq_card_inter]

/-- **Column regularization dichotomy**: for nonempty `X, B ⊆ ZMod N` and `A ⊆ X ×ˢ B` of density
`α > 0`, either some `X₁ ⊆ X` of size `≥ (2 ^ (-13 : ℤ)) ^ 2 * α * #X` has density
`≥ (1 + (2 ^ (-13 : ℤ)) ^ 2) * α`, or `≥ #X / 2` columns have vertical density in
`[(1 - 2 ^ (-13 : ℤ)) * α, (1 + (2 ^ (-13 : ℤ)) ^ 2) * α)`. -/
theorem step1_column_dichotomy {N : ℕ} {X B : Finset (ZMod N)}
    (hX : X.Nonempty) (hB : B.Nonempty) {A : Finset (ZMod N × ZMod N)} (hA : A ⊆ X ×ˢ B)
    {α : ℝ} (hα : 0 < α) (hdens : (#A : ℝ) = α * ((#X : ℝ) * (#B : ℝ))) :
    (∃ X₁ ⊆ X, ((2 : ℝ) ^ (-13 : ℤ)) ^ 2 * α * (#X : ℝ) ≤ (#X₁ : ℝ) ∧
        (1 + ((2 : ℝ) ^ (-13 : ℤ)) ^ 2) * α * ((#X₁ : ℝ) * (#B : ℝ)) ≤
          (#(A ∩ (X₁ ×ˢ B)) : ℝ)) ∨
      (∃ X₂ ⊆ X, (#X : ℝ) / 2 ≤ (#X₂ : ℝ) ∧
        ∀ x ∈ X₂, (1 - (2 : ℝ) ^ (-13 : ℤ)) * α ≤ vertDensity B A x ∧
          vertDensity B A x < (1 + ((2 : ℝ) ^ (-13 : ℤ)) ^ 2) * α) := by
  classical
  let c₁ : ℝ := (2 : ℝ) ^ (-13 : ℤ)
  let X₁ : Finset (ZMod N) := X.filter fun x ↦ (1 + c₁ ^ 2) * α ≤ vertDensity B A x
  by_cases hheavy : c₁ ^ 2 * α * (#X : ℝ) ≤ (#X₁ : ℝ)
  · left; refine ⟨X₁, Finset.filter_subset _ _, hheavy, ?_⟩
    have hsum_ge : (1 + c₁ ^ 2) * α * (#X₁ : ℝ) ≤ ∑ x ∈ X₁, vertDensity B A x :=
      ((by rw [Finset.sum_const, nsmul_eq_mul, mul_comm] :
        (1 + c₁ ^ 2) * α * (#X₁ : ℝ) = ∑ _x ∈ X₁, (1 + c₁ ^ 2) * α)).trans_le
        (Finset.sum_le_sum fun _ hx ↦ (Finset.mem_filter.mp hx).2)
    have hmul := mul_le_mul_of_nonneg_right hsum_ge (Nat.cast_nonneg #B)
    rw [sum_vertDensity_mul_card hB A] at hmul; linarith
  · right; push Not at hheavy
    let X₂ := X.filter fun x ↦
      (1 - c₁) * α ≤ vertDensity B A x ∧ vertDensity B A x < (1 + c₁ ^ 2) * α
    let X₃ := X.filter fun x ↦ vertDensity B A x < (1 - c₁) * α
    refine ⟨X₂, Finset.filter_subset _ _, ?_, fun _ hx ↦ (Finset.mem_filter.mp hx).2⟩
    have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
    have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX.card_pos
    have htot : ∑ x ∈ X, vertDensity B A x = α * (#X : ℝ) := by
      have hm := sum_vertDensity_mul_card hB A (S := X)
      rw [Finset.inter_eq_left.mpr hA, hdens] at hm
      exact mul_right_cancel₀ hB_pos.ne' (by linarith)
    have hpart_sum : ∑ x ∈ X, vertDensity B A x =
        (∑ x ∈ X₁, vertDensity B A x) + (∑ x ∈ X₂, vertDensity B A x) +
          (∑ x ∈ X₃, vertDensity B A x) := by
      have hd12 : Disjoint X₁ X₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2.2
      have hd123 : Disjoint (X₁ ∪ X₂) X₃ := Finset.disjoint_left.mpr fun _ h12 h3 ↦ by
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have : (0 : ℝ) < c₁ := by dsimp [c₁]; norm_num
          nlinarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h3).2]
        · exact not_lt_of_ge (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h3).2
      have hunion : (X₁ ∪ X₂) ∪ X₃ = X := by
        ext x; by_cases hx : x ∈ X
        · dsimp only [X₁, X₂, X₃]
          simp only [Finset.mem_union, Finset.mem_filter, hx, true_and, iff_true]
          rcases lt_or_ge (vertDensity B A x) ((1 - c₁) * α) with hlt | hge
          · exact Or.inr hlt
          · rcases lt_or_ge (vertDensity B A x) ((1 + c₁ ^ 2) * α) with hlt2 | hge2
            · exact Or.inl (Or.inr ⟨hge, hlt2⟩)
            · exact Or.inl (Or.inl hge2)
        · dsimp only [X₁, X₂, X₃]; simp [hx]
      rw [← hunion, Finset.sum_union hd123, Finset.sum_union hd12]
    have hX1_le : ∑ x ∈ X₁, vertDensity B A x ≤ (#X₁ : ℝ) :=
      (Finset.sum_le_sum fun x _ ↦ vertDensity_le_one B A x).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
    have hcard23 : (#X₂ : ℝ) + (#X₃ : ℝ) ≤ (#X : ℝ) := by
      have hd23 : Disjoint X₂ X₃ := Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ not_lt_of_ge h2.1 h3
      exact_mod_cast (Finset.card_union_of_disjoint hd23).symm.trans_le (Finset.card_le_card
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
    have hX2_ub : ∑ x ∈ X₂, (vertDensity B A x - (1 - c₁) * α) ≤ (#X₂ : ℝ) * ((c₁ + c₁ ^ 2) * α) :=
      (Finset.sum_le_sum (g := fun _ ↦ (c₁ + c₁ ^ 2) * α) fun _ hx ↦ by
        linarith [(Finset.mem_filter.mp hx).2.2]).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hX3_ub : ∑ x ∈ X₃, (vertDensity B A x - (1 - c₁) * α) ≤ 0 :=
      Finset.sum_nonpos fun _ hx ↦ by linarith [(Finset.mem_filter.mp hx).2]
    have hsh2 : ∑ x ∈ X₂, (vertDensity B A x - (1 - c₁) * α) =
        (∑ x ∈ X₂, vertDensity B A x) - (#X₂ : ℝ) * ((1 - c₁) * α) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsh3 : ∑ x ∈ X₃, (vertDensity B A x - (1 - c₁) * α) =
        (∑ x ∈ X₃, vertDensity B A x) - (#X₃ : ℝ) * ((1 - c₁) * α) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h23_mul := mul_le_mul_of_nonneg_right hcard23
      (mul_nonneg (by dsimp [c₁]; norm_num : 0 ≤ 1 - c₁) hα.le)
    have hlb : (c₁ - c₁ ^ 2) * (α * (#X : ℝ)) < (#X₂ : ℝ) * ((c₁ + c₁ ^ 2) * α) := by
      linarith only [htot, hpart_sum, hX1_le, hheavy, hX2_ub, hX3_ub, hsh2, hsh3, h23_mul]
    have hlt_x2 : ((#X : ℝ) / 2) * ((c₁ + c₁ ^ 2) * α) < (#X₂ : ℝ) * ((c₁ + c₁ ^ 2) * α) :=
      (by ring : ((#X : ℝ) / 2) * ((c₁ + c₁ ^ 2) * α) = ((c₁ + c₁ ^ 2) / 2) * (α * (#X : ℝ))) ▸
        (mul_lt_mul_of_pos_right (by dsimp [c₁]; norm_num : (c₁ + c₁ ^ 2) / 2 < c₁ - c₁ ^ 2)
          (mul_pos hα hX_pos)).trans hlb
    exact (lt_of_mul_lt_mul_right hlt_x2 (mul_pos (by dsimp [c₁]; norm_num) hα).le).le

/-- **Bohr scale regularization**: density-increment iteration on `X₂ ⊆ B.carrier` terminates in at
most `M = ⌈log (2 / δ₂) / log (1 + 2 ^ (-14 : ℤ))⌉₊ + 1` steps at `{t} + (B.dilate lam).carrier`
with `κ ^ i ≤ lam ≤ 1`, `(B.dilate lam).IsRegular`, and no further `(1 + 2 ^ (-14 : ℤ))` density
increment on any regular `B.dilate μ` (`κ * lam ≤ μ`). -/
theorem step1_bohr_regularization {N : ℕ} [NeZero N] (B : BohrSet N) (hB_reg : B.IsRegular)
    {X₂ : Finset (ZMod N)} (hX₂ : X₂ ⊆ B.carrier) {δ₂ : ℝ} (hδ₂_pos : 0 < δ₂)
    (hdens₂ : (#X₂ : ℝ) = δ₂ * (#B.carrier : ℝ)) {κ : ℝ} (hκ_pos : 0 < κ) :
    let M : ℕ := ⌈Real.log (2 / δ₂) / Real.log (1 + (2 : ℝ) ^ (-14 : ℤ))⌉₊ + 1
    ∃ (t : ZMod N) (lam : ℝ) (i : ℕ), i ≤ M ∧ κ ^ i ≤ lam ∧ lam ≤ 1 ∧ (B.dilate lam).IsRegular ∧
      δ₂ * (1 + (2 : ℝ) ^ (-14 : ℤ)) ^ i ≤
        (#(X₂ ∩ ({t} + (B.dilate lam).carrier)) : ℝ) / (#(B.dilate lam).carrier : ℝ) ∧
      ∀ (t' : ZMod N) (μ : ℝ), κ * lam ≤ μ → (B.dilate μ).IsRegular →
        (#(X₂ ∩ ({t'} + (B.dilate μ).carrier)) : ℝ) / (#(B.dilate μ).carrier : ℝ) ≤
          (1 + (2 : ℝ) ^ (-14 : ℤ)) *
            ((#(X₂ ∩ ({t} + (B.dilate lam).carrier)) : ℝ) / (#(B.dilate lam).carrier : ℝ)) := by
  classical
  intro M; let c₂ : ℝ := (2 : ℝ) ^ (-14 : ℤ)
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; norm_num
  have hlog_pos : 0 < Real.log (1 + c₂) := Real.log_pos (by linarith)
  let Good : ℕ → Prop := fun i ↦ ∃ (t : ZMod N) (lam : ℝ), κ ^ i ≤ lam ∧ lam ≤ 1 ∧
    (B.dilate lam).IsRegular ∧ δ₂ * (1 + c₂) ^ i ≤
      (#(X₂ ∩ ({t} + (B.dilate lam).carrier)) : ℝ) / (#(B.dilate lam).carrier : ℝ)
  have hrel_le_one : ∀ (u : ZMod N) (ρ : ℝ),
      (#(X₂ ∩ ({u} + (B.dilate ρ).carrier)) : ℝ) / (#(B.dilate ρ).carrier : ℝ) ≤ 1 := fun u ρ ↦ by
    rw [div_le_one (Nat.cast_pos.mpr (B.dilate ρ).card_carrier_pos)]
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq (by
      rw [singleton_add_eq_image, Finset.card_image_of_injective _ (add_right_injective u)])
  have hi_lt_M : ∀ i : ℕ, Good i → i < M := by
    rintro i ⟨t, lam, _, _, _, hdens_i⟩
    have hle1 : δ₂ * (1 + c₂) ^ i ≤ 1 := hdens_i.trans (hrel_le_one t lam)
    have hlog_lt := Real.log_lt_log (pow_pos (by linarith : 0 < 1 + c₂) i)
      ((lt_div_iff₀' hδ₂_pos).mpr (by linarith : δ₂ * (1 + c₂) ^ i < 2))
    rw [Real.log_pow] at hlog_lt
    have hi_ceil : i ≤ ⌈Real.log (2 / δ₂) / Real.log (1 + c₂)⌉₊ :=
      Nat.cast_le.mp (((lt_div_iff₀ hlog_pos).mpr hlog_lt).le.trans (Nat.le_ceil _))
    dsimp [M, c₂] at hi_ceil ⊢; omega
  let I : Finset ℕ := (Finset.range (M + 1)).filter Good
  have h0_good : Good 0 := by
    refine ⟨0, 1, by simp, le_rfl, by simpa using hB_reg, ?_⟩
    rw [BohrSet.dilate_one, show ({(0 : ZMod N)} + B.carrier) = B.carrier by
      rw [singleton_add_eq_image]; ext x; simp,
      Finset.inter_eq_left.mpr hX₂, pow_zero, mul_one, hdens₂,
      mul_div_cancel_right₀ _ (Nat.cast_pos.mpr B.card_carrier_pos).ne']
  have hI_ne : I.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0_good⟩⟩
  let i := I.max' hI_ne
  obtain ⟨hi_range, t, lam, hκ_lam, hlam_le, hreg_lam, hdens_i⟩ :=
    Finset.mem_filter.mp (Finset.max'_mem I hI_ne)
  refine ⟨t, lam, i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_range), hκ_lam, hlam_le,
    hreg_lam, hdens_i, fun t' μ hκμ hreg_μ ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hμ_le_one : μ ≤ 1 := by
    by_contra hμ_gt; push Not at hμ_gt
    have hB_le_μ : (#B.carrier : ℝ) ≤ (#(B.dilate μ).carrier : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (by simpa using B.carrier_dilate_mono hμ_gt.le))
    have hub_δ₂ :
        (#(X₂ ∩ ({t'} + (B.dilate μ).carrier)) : ℝ) / (#(B.dilate μ).carrier : ℝ) ≤ δ₂ := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (B.dilate μ).card_carrier_pos)]
      exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans
        (hdens₂.trans_le (mul_le_mul_of_nonneg_left hB_le_μ hδ₂_pos.le))
    have hge_δ₂ := (le_mul_of_one_le_right hδ₂_pos.le
      (one_le_pow₀ (by linarith : 1 ≤ 1 + c₂))).trans hdens_i
    dsimp [c₂] at hgt hc₂_pos hge_δ₂; nlinarith
  have hsucc_good : Good (i + 1) := ⟨t', μ,
    (pow_succ' κ i).trans_le ((mul_le_mul_of_nonneg_left hκ_lam hκ_pos.le).trans hκμ), hμ_le_one,
    hreg_μ,
    ((by rw [pow_succ]; ring : δ₂ * (1 + c₂) ^ (i + 1) = (1 + c₂) * (δ₂ * (1 + c₂) ^ i)).trans_le
      (mul_le_mul_of_nonneg_left hdens_i (by linarith))).trans hgt.le⟩
  have := hi_lt_M (i + 1) hsucc_good
  have := Finset.le_max' I (i + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc_good⟩)
  omega

/-- Translating `(X₂, A)` by `(-t, 0)` and restricting to `(B.dilate lam).carrier` preserves
`IsSkewCornerFree`, relative density, column bounds, and the no-increment bound on `B.dilate μ`. -/
theorem step1_translate_regularize {N : ℕ} [NeZero N] (B : BohrSet N)
    {X₂ : Finset (ZMod N)} {A : Finset (ZMod N × ZMod N)}
    (hA_free : IsSkewCornerFree (A : Set (ZMod N × ZMod N))) {t : ZMod N} {lam α : ℝ}
    (hcol : ∀ u ∈ X₂, (1 - (2 : ℝ) ^ (-13 : ℤ)) * α ≤ vertDensity B.carrier A u ∧
      vertDensity B.carrier A u < (1 + ((2 : ℝ) ^ (-13 : ℤ)) ^ 2) * α) :
    let X_reg : Finset (ZMod N) := (X₂.image fun x ↦ x - t) ∩ (B.dilate lam).carrier
    let A_reg : Finset (ZMod N × ZMod N) :=
      (A.image fun p ↦ (p.1 - t, p.2)) ∩ (X_reg ×ˢ B.carrier)
    X_reg ⊆ (B.dilate lam).carrier ∧ A_reg ⊆ X_reg ×ˢ B.carrier ∧
      IsSkewCornerFree (A_reg : Set (ZMod N × ZMod N)) ∧
      #X_reg = #(X₂ ∩ ({t} + (B.dilate lam).carrier)) ∧
      (∀ x ∈ X_reg, (1 - (2 : ℝ) ^ (-13 : ℤ)) * α ≤ vertDensity B.carrier A_reg x ∧
        vertDensity B.carrier A_reg x ≤ (1 + ((2 : ℝ) ^ (-13 : ℤ)) ^ 2) * α) ∧
      (∀ (μ : ℝ) (z : ZMod N), finAvg (B.dilate μ).carrier (fun a ↦ setInd X_reg (z + a)) ≤
        (#(X₂ ∩ ({t + z} + (B.dilate μ).carrier)) : ℝ) / (#(B.dilate μ).carrier : ℝ)) := by
  classical
  intro X_reg A_reg
  have hmem_Xreg : ∀ x : ZMod N, x ∈ X_reg ↔ t + x ∈ X₂ ∧ x ∈ (B.dilate lam).carrier := fun x ↦ by
    simp only [X_reg, Finset.mem_inter, Finset.mem_image]
    refine ⟨?_, fun ⟨htx, hxB⟩ ↦ ⟨⟨t + x, htx, add_sub_cancel_left t x⟩, hxB⟩⟩
    rintro ⟨⟨u, hu, rfl⟩, hxB⟩; exact ⟨by simpa [add_sub_cancel] using hu, hxB⟩
  refine ⟨Finset.inter_subset_right, Finset.inter_subset_right, ?_, ?_, ?_, ?_⟩
  · refine IsSkewCornerFree.mono (fun q hq ↦ ?_) (hA_free.image_add_left (-t, 0))
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_inter_left (Finset.mem_coe.mp hq))
    exact ⟨p, hp, by ext <;> simp [sub_eq_add_neg, add_comm]⟩
  · refine Finset.card_bij (fun x _ ↦ t + x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ add_left_cancel h)
      fun u hu ↦ ?_
    · obtain ⟨htx, hxB⟩ := (hmem_Xreg x).mp hx
      rw [Finset.mem_inter, singleton_add_eq_image]; exact ⟨htx, Finset.mem_image_of_mem _ hxB⟩
    · rw [Finset.mem_inter, singleton_add_eq_image, Finset.mem_image] at hu
      obtain ⟨huX₂, x, hxB, rfl⟩ := hu; exact ⟨x, (hmem_Xreg x).mpr ⟨huX₂, hxB⟩, rfl⟩
  · intro x hx; obtain ⟨htx, _⟩ := (hmem_Xreg x).mp hx
    rw [show vertDensity B.carrier A_reg x = vertDensity B.carrier A (t + x) by
      rw [vertDensity_def, vertDensity_def]; refine finAvg_congr rfl fun y hy ↦ ?_
      have hiff : (x, y) ∈ A_reg ↔ (t + x, y) ∈ A := by
        simp only [A_reg, Finset.mem_inter, Finset.mem_product, hx, hy, and_self, and_true,
          Finset.mem_image]
        refine ⟨?_, fun hA_mem ↦ ⟨(t + x, y), hA_mem, by simp⟩⟩
        rintro ⟨⟨p₁, p₂⟩, hpA, hp_eq⟩; obtain ⟨hp1, rfl⟩ := Prod.mk.inj hp_eq
        exact (show p₁ = t + x by rw [← hp1]; abel) ▸ hpA
      by_cases hmem : (t + x, y) ∈ A
      · rw [setInd_of_mem (hiff.mpr hmem), setInd_of_mem hmem]
      · rw [setInd_of_notMem (mt hiff.mp hmem), setInd_of_notMem hmem]]
    exact ⟨(hcol (t + x) htx).1, (hcol (t + x) htx).2.le⟩
  · intro μ z; rw [← finAvg_shift_setInd_eq_div]; refine finAvg_le_finAvg fun a _ ↦ ?_
    by_cases hza : z + a ∈ X_reg
    · rw [setInd_of_mem hza, setInd_of_mem (by simpa [add_assoc] using ((hmem_Xreg _).mp hza).1)]
    · rw [setInd_of_notMem hza]; exact setInd_nonneg _ _

end Step1Regularization

/-! ### 3. Starting Configuration Bounds -/

section StartingBounds

private lemma abs_finAvg_le_of_le {α : Type*} (S : Finset α) (f : α → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x ∈ S, |f x| ≤ M) : |finAvg S f| ≤ M := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hM
  · exact (abs_finAvg_le_finAvg_abs S f).trans ((finAvg_le_finAvg hf).trans_eq (finAvg_const hS M))

private lemma finAvg_sub_bohr {N : ℕ} [NeZero N] (B₀ : BohrSet N) (z : ZMod N)
    (f : ZMod N → ℝ) :
    finAvg B₀.carrier (fun t ↦ f (z - t)) = finAvg B₀.carrier (fun t ↦ f (z + t)) := by
  rw [finAvg_def, finAvg_def]; congr 1
  exact Finset.sum_bij (fun t _ ↦ -t) (fun _ ht ↦ B₀.neg_mem_carrier_iff.mpr ht)
    (fun _ _ _ _ h ↦ neg_inj.mp h) (fun t ht ↦ ⟨-t, B₀.neg_mem_carrier_iff.mpr ht, neg_neg t⟩)
    (fun _ _ ↦ by simp [sub_eq_add_neg])

private lemma abs_finAvg_diff_setInd_sub_le {N : ℕ} [NeZero N] (B : BohrSet N)
    {d : ℕ} (hrank : B.rank ≤ d) {lam μ δ : ℝ} (hlam0 : 0 < lam) (hμ0 : 0 < μ)
    (hreg_lam : (B.dilate lam).IsRegular)
    {X : Finset (ZMod N)} (hX : X ⊆ (B.dilate lam).carrier)
    (hdens : (#X : ℝ) = δ * (#(B.dilate lam).carrier : ℝ)) :
    |finAvg (B.dilate lam).carrier (fun x ↦ finAvg (B.dilate μ).carrier
        (fun s ↦ finAvg (B.dilate μ).carrier (fun t ↦ setInd X (x + s - t)))) - δ| ≤
      100 * (μ / lam) * (d : ℝ) := by
  have hρ : 0 ≤ μ / lam := (div_pos hμ0 hlam0).le
  have hdil : ((B.dilate lam).dilate (μ / lam)).carrier = (B.dilate μ).carrier := by
    rw [B.dilate_dilate hlam0.le hρ, div_mul_cancel₀ _ hlam0.ne']
  have hch := chVar_diff (B.dilate lam) hreg_lam hρ hdil.symm.subset hdil.symm.subset
    (fun x _ _ ↦ setInd X x) (fun x _ _ ↦ abs_setInd_le_one X x)
  have hbase : finAvg (B.dilate lam).carrier (fun x ↦ finAvg (B.dilate μ).carrier
      (fun _ ↦ finAvg (B.dilate μ).carrier (fun _ ↦ setInd X x))) = δ := by
    simp_rw [finAvg_const (B.dilate μ).carrier_nonempty]
    rw [finAvg_setInd_of_subset hX, hdens,
      mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (B.dilate lam).card_carrier_pos).ne']
  rw [hbase, abs_sub_comm] at hch
  have hrank_le : ((B.dilate lam).rank : ℝ) ≤ (d : ℝ) := by
    rw [BohrSet.rank_dilate]; exact Nat.cast_le.mpr hrank
  exact hch.trans (mul_le_mul_of_nonneg_left hrank_le (by positivity))

private lemma delta_le_one_of_subset {N : ℕ} [NeZero N] (B₀ : BohrSet N)
    {X : Finset (ZMod N)} (hX : X ⊆ B₀.carrier) {δ : ℝ}
    (hdens : (#X : ℝ) = δ * (#B₀.carrier : ℝ)) : δ ≤ 1 := by
  have hpos : (0 : ℝ) < #B₀.carrier := Nat.cast_pos.mpr B₀.card_carrier_pos
  have hcard : (#X : ℝ) ≤ (#B₀.carrier : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hX)
  nlinarith

private lemma finAvg_prod_diff_setInd_bounds {N : ℕ} [NeZero N] (B : BohrSet N)
    {d : ℕ} (hd : 1 ≤ d) (hrank : B.rank ≤ d)
    {lam μ δ : ℝ} (hlam0 : 0 < lam) (hμ0 : 0 < μ) (hδ0 : 0 < δ)
    (hreg_lam : (B.dilate lam).IsRegular)
    {X : Finset (ZMod N)} (hX : X ⊆ (B.dilate lam).carrier)
    (hdens : (#X : ℝ) = δ * (#(B.dilate lam).carrier : ℝ))
    (hno_inc : ∀ z : ZMod N,
      finAvg (B.dilate μ).carrier (fun a ↦ setInd X (z + a)) ≤ (1 + (2 : ℝ) ^ (-14 : ℤ)) * δ)
    (hμ_c₂ : μ ≤ (2 : ℝ) ^ (-14 : ℤ) * δ ^ 2 * lam / (200 * (d : ℝ))) :
    let c₂ : ℝ := (2 : ℝ) ^ (-14 : ℤ)
    let J := finAvg (B.dilate lam).carrier (fun x ↦ finAvg (B.dilate μ).carrier (fun a ↦
      finAvg (B.dilate μ).carrier (fun s ↦ finAvg (B.dilate μ).carrier
        (fun t ↦ setInd X (x + s - t) * setInd X (x + a)))))
    J ≤ ((1 + c₂ / 2) * δ) * ((1 + c₂) * δ) ∧ (125 / 128 : ℝ) * δ ^ 2 ≤ J := by
  intro c₂ J
  let B_lam := B.dilate lam; let B_μ := B.dilate μ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hδ_le_one : δ ≤ 1 := delta_le_one_of_subset B_lam hX hdens
  have hρ : 0 ≤ μ / lam := (div_pos hμ0 hlam0).le
  have hdil_μ : (B_lam.dilate (μ / lam)).carrier = B_μ.carrier := by
    dsimp [B_lam, B_μ]; rw [B.dilate_dilate hlam0.le hρ, div_mul_cancel₀ _ hlam0.ne']
  have h200 : 200 * (d : ℝ) * (μ / lam) ≤ c₂ * δ ^ 2 := by
    have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 200 * (d : ℝ))).mp hμ_c₂
    rw [mul_div_assoc', div_le_iff₀ hlam0]; linarith
  let g : ZMod N → ℝ := fun x ↦
    finAvg B_μ.carrier (fun s ↦ finAvg B_μ.carrier (fun t ↦ setInd X (x + s - t)))
  let h : ZMod N → ℝ := fun x ↦ finAvg B_μ.carrier (fun a ↦ setInd X (x + a))
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦
    finAvg_nonneg fun _ _ ↦ finAvg_nonneg fun _ _ ↦ setInd_nonneg _ _
  have hh_nn : ∀ x, 0 ≤ h x := fun _ ↦ finAvg_nonneg fun _ _ ↦ setInd_nonneg _ _
  have hg_ub : ∀ x, g x ≤ (1 + c₂) * δ := fun x ↦
    (finAvg_le_finAvg fun s _ ↦ (finAvg_sub_bohr B_μ (x + s) (setInd X)).trans_le
      (hno_inc (x + s))).trans_eq (finAvg_const B_μ.carrier_nonempty _)
  have hJ_eq : J = finAvg B_lam.carrier (fun x ↦ g x * h x) := by
    dsimp [J, B_lam, B_μ, g, h]; refine finAvg_congr rfl fun x _ ↦ ?_
    simp_rw [finAvg_mul_const, finAvg_const_mul]
  rw [hJ_eq]
  have hIdiff := abs_finAvg_diff_setInd_sub_le B hrank hlam0 hμ0 hreg_lam hX hdens
  have hgh_ub : finAvg B_lam.carrier (fun x ↦ g x * h x) ≤
      ((1 + c₂ / 2) * δ) * ((1 + c₂) * δ) := by
    refine ((finAvg_le_finAvg fun x _ ↦ mul_le_mul_of_nonneg_left (hno_inc x) (hg_nn x)).trans_eq
      (finAvg_mul_const _ _ _)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hc2_pos : 0 < c₂ := by dsimp [c₂]; norm_num
    nlinarith [(abs_le.mp hIdiff).2, mul_le_of_le_one_left hδ0.le hδ_le_one]
  have hI_a : |finAvg B_lam.carrier h - δ| ≤ 50 * (μ / lam) * (d : ℝ) := by
    have hch := chVar_single B_lam hreg_lam hρ hdil_μ.symm.subset 1
      (fun x _ ↦ setInd X x) (fun x _ ↦ abs_setInd_le_one X x)
    have hbase : finAvg B_lam.carrier (fun x ↦ finAvg B_μ.carrier (fun _ ↦ setInd X x)) = δ := by
      simp_rw [finAvg_const B_μ.carrier_nonempty]
      rw [finAvg_setInd_of_subset hX, hdens,
        mul_div_cancel_right₀ _ (Nat.cast_pos.mpr B_lam.card_carrier_pos).ne']
    rw [hbase, show (fun x ↦ finAvg B_μ.carrier (fun y ↦ setInd X (x + (1 : ℤ) • y))) = h by
      ext x; simp [h], Int.cast_one, abs_one, mul_one, abs_sub_comm] at hch
    exact hch.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank) (by positivity))
  have hh_var : finAvg B_lam.carrier (fun x ↦ (h x - δ) ^ 2) ≤ 2 * c₂ * δ ^ 2 := by
    have hexp : finAvg B_lam.carrier (fun x ↦ (h x - δ) ^ 2) =
        finAvg B_lam.carrier (fun x ↦ (h x) ^ 2) - 2 * δ * finAvg B_lam.carrier h + δ ^ 2 := by
      rw [show (fun x ↦ (h x - δ) ^ 2) = fun x ↦ ((h x) ^ 2 - 2 * δ * h x) + δ ^ 2 by ext x; ring,
        finAvg_add, finAvg_sub, finAvg_const_mul, finAvg_const B_lam.carrier_nonempty]
    have hsq_le : finAvg B_lam.carrier (fun x ↦ (h x) ^ 2) ≤
        (1 + c₂) * δ * finAvg B_lam.carrier h := by
      rw [← finAvg_const_mul]; exact finAvg_le_finAvg fun x _ ↦
        (sq (h x)).trans_le (mul_le_mul_of_nonneg_right (hno_inc x) (hh_nn x))
    have hdiff_u : δ - finAvg B_lam.carrier h ≤ c₂ * δ ^ 2 := by
      have ha := (abs_le.mp hI_a).1
      have h50 : 50 * (μ / lam) * (d : ℝ) ≤ c₂ * δ ^ 2 := by
        have hμd_nn : 0 ≤ (μ / lam) * (d : ℝ) := by positivity
        linarith only [h200, hμd_nn,
          show 200 * (d : ℝ) * (μ / lam) - 50 * (μ / lam) * (d : ℝ) =
            150 * ((μ / lam) * (d : ℝ)) by ring]
      calc
        δ - finAvg B_lam.carrier h = -(finAvg B_lam.carrier h - δ) := by ring
        _ ≤ 50 * (μ / lam) * (d : ℝ) := neg_le.mp ha
        _ ≤ c₂ * δ ^ 2 := h50
    have hc2_bds : 0 < c₂ ∧ c₂ < 1 := by dsimp [c₂]; norm_num
    have hc2_δ1 : (1 - c₂) * δ ≤ 1 :=
      (mul_le_of_le_one_left hδ0.le (by linarith)).trans hδ_le_one
    have hm1 := mul_le_mul_of_nonneg_left hdiff_u (mul_nonneg (by linarith : 0 ≤ 1 - c₂) hδ0.le)
    have hm2 := mul_le_mul_of_nonneg_right hc2_δ1 (by dsimp [c₂]; positivity : 0 ≤ c₂ * δ ^ 2)
    rw [hexp]; linarith [show (1 + c₂) * δ * finAvg B_lam.carrier h - 2 * δ * finAvg B_lam.carrier h
      + δ ^ 2 = c₂ * δ ^ 2 + ((1 - c₂) * δ) * (δ - finAvg B_lam.carrier h) by ring]
  have hg_sq_ub : finAvg B_lam.carrier (fun x ↦ (g x) ^ 2) ≤ (1 + c₂) ^ 2 * δ ^ 2 :=
    (finAvg_le_finAvg fun x _ ↦ (pow_le_pow_left₀ (hg_nn x) (hg_ub x) 2).trans_eq
      (by ring)).trans_eq (finAvg_const B_lam.carrier_nonempty _)
  have hcs_gh : |finAvg B_lam.carrier (fun x ↦ g x * (h x - δ))| ≤ (2 / 128 : ℝ) * δ ^ 2 := by
    have hcs := sq_abs_finAvg_mul_le B_lam.carrier g (fun x ↦ h x - δ)
    have hprod_ub : finAvg B_lam.carrier (fun x ↦ (g x) ^ 2) *
        finAvg B_lam.carrier (fun x ↦ (h x - δ) ^ 2) ≤ ((2 / 128 : ℝ) * δ ^ 2) ^ 2 :=
      ((mul_le_mul hg_sq_ub hh_var (finAvg_nonneg fun _ _ ↦ sq_nonneg _)
        (by dsimp [c₂]; positivity)).trans_eq
        (by ring : ((1 + c₂) ^ 2 * δ ^ 2) * (2 * c₂ * δ ^ 2) =
          ((1 + c₂) ^ 2 * (2 * c₂)) * δ ^ 4)).trans
        ((mul_le_mul_of_nonneg_right (by dsimp [c₂]; norm_num :
          (1 + c₂) ^ 2 * (2 * c₂) ≤ (2 / 128 : ℝ) ^ 2) (by positivity)).trans_eq (by ring))
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hcs.trans hprod_ub)
  refine ⟨hgh_ub, ?_⟩
  have hdecomp : finAvg B_lam.carrier (fun x ↦ g x * h x) - δ ^ 2 =
      finAvg B_lam.carrier (fun x ↦ g x * (h x - δ)) + δ * (finAvg B_lam.carrier g - δ) := by
    rw [show (fun x ↦ g x * (h x - δ)) = fun x ↦ g x * h x - g x * δ by ext x; ring,
      finAvg_sub, finAvg_mul_const]; ring
  have h2 : -(1 / 128 : ℝ) * δ ^ 2 ≤ δ * (finAvg B_lam.carrier g - δ) := by
    have ha0 := (abs_le.mp hIdiff).1
    have hId_lb : -(c₂ / 2) * δ ^ 2 ≤ finAvg B_lam.carrier g - δ := by
      linarith [show 100 * (μ / lam) * (d : ℝ) = 100 * ((μ / lam) * (d : ℝ)) by ring,
        show 200 * (d : ℝ) * (μ / lam) = 200 * ((μ / lam) * (d : ℝ)) by ring]
    have hc2_le : c₂ / 2 * δ ≤ (1 / 128 : ℝ) :=
      (mul_le_of_le_one_right (by dsimp [c₂]; positivity) hδ_le_one).trans (by dsimp [c₂]; norm_num)
    exact ((by linarith [mul_le_mul_of_nonneg_right hc2_le (sq_nonneg δ),
      show δ * (-(c₂ / 2) * δ ^ 2) = -(c₂ / 2 * δ * δ ^ 2) by ring] :
      -(1 / 128 : ℝ) * δ ^ 2 ≤ δ * (-(c₂ / 2) * δ ^ 2))).trans
      (mul_le_mul_of_nonneg_left hId_lb hδ0.le)
  linarith only [hdecomp, (abs_le.mp hcs_gh).1, h2]

/-- **Starting configuration bounds** for the regularized column-uniform set `A ⊆ X ×ˢ B.carrier`:
the vertical-density quadratic average is at most `(10 / 9) * α ^ 2 * δ ^ 2`, while both shifted
incidence-density averages are at least `(8 / 9) * α ^ 2 * δ ^ 2`. -/
theorem starting_bounds {N : ℕ} [NeZero N] (B : BohrSet N) (hB_reg : B.IsRegular)
    {d : ℕ} (hd : 1 ≤ d) (hrank : B.rank ≤ d)
    {lam μ α δ : ℝ} (hlam0 : 0 < lam) (hμ0 : 0 < μ) (hα0 : 0 < α) (hδ0 : 0 < δ)
    (hreg_lam : (B.dilate lam).IsRegular) {X : Finset (ZMod N)} (hX : X ⊆ (B.dilate lam).carrier)
    (hdens : (#X : ℝ) = δ * (#(B.dilate lam).carrier : ℝ))
    {A : Finset (ZMod N × ZMod N)} (hA : A ⊆ X ×ˢ B.carrier)
    (hcol : ∀ x ∈ X, (1 - (2 : ℝ) ^ (-13 : ℤ)) * α ≤ vertDensity B.carrier A x ∧
      vertDensity B.carrier A x ≤ (1 + ((2 : ℝ) ^ (-13 : ℤ)) ^ 2) * α)
    (hno_inc : ∀ z : ZMod N,
      finAvg (B.dilate μ).carrier (fun a ↦ setInd X (z + a)) ≤ (1 + (2 : ℝ) ^ (-14 : ℤ)) * δ)
    (hμ_c₂ : μ ≤ (2 : ℝ) ^ (-14 : ℤ) * δ ^ 2 * lam / (200 * (d : ℝ)))
    (hμ_αδ : μ ≤ α ^ 2 * δ ^ 2 / (2000 * (d : ℝ))) :
    finAvg (B.dilate lam).carrier (fun x ↦ finAvg (B.dilate μ).carrier (fun a ↦
      finAvg (B.dilate μ).carrier (fun s ↦ finAvg (B.dilate μ).carrier (fun t ↦
        setInd X (x + s - t) * (vertDensity B.carrier A (x + a)) ^ 2)))) ≤
          (10 / 9 : ℝ) * α ^ 2 * δ ^ 2 ∧
    (8 / 9 : ℝ) * α ^ 2 * δ ^ 2 ≤
      finAvg (B.dilate lam).carrier (fun x ↦ finAvg B.carrier (fun y ↦
        finAvg (B.dilate μ).carrier (fun a ↦ finAvg (B.dilate μ).carrier (fun s ↦
          finAvg (B.dilate μ).carrier (fun t ↦
            setInd X (x + s - t) * setInd A (x + a, y + s) * vertDensity B.carrier A (x + a)))))) ∧
    (8 / 9 : ℝ) * α ^ 2 * δ ^ 2 ≤
      finAvg (B.dilate lam).carrier (fun x ↦ finAvg B.carrier (fun y ↦
        finAvg (B.dilate μ).carrier (fun a ↦ finAvg (B.dilate μ).carrier (fun s ↦
          finAvg (B.dilate μ).carrier (fun t ↦ setInd X (x + s - t) *
            setInd A (x + a, y + a + t) * vertDensity B.carrier A (x + a)))))) := by
  let c₁ : ℝ := (2 : ℝ) ^ (-13 : ℤ); let c₂ : ℝ := (2 : ℝ) ^ (-14 : ℤ)
  let B_lam := B.dilate lam; let B_μ := B.dilate μ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h2000 : 2000 * (μ * (d : ℝ)) ≤ α ^ 2 * δ ^ 2 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2000 * (d : ℝ))).mp hμ_αδ]
  obtain ⟨hJ_ub, hJ_lb⟩ :=
    finAvg_prod_diff_setInd_bounds B hd hrank hlam0 hμ0 hδ0 hreg_lam hX hdens hno_inc hμ_c₂
  let J := finAvg B_lam.carrier (fun x ↦ finAvg B_μ.carrier (fun a ↦
    finAvg B_μ.carrier (fun s ↦ finAvg B_μ.carrier (fun t ↦
      setInd X (x + s - t) * setInd X (x + a)))))
  let E₁ := finAvg B_lam.carrier (fun x ↦ finAvg B_μ.carrier (fun a ↦
    finAvg B_μ.carrier (fun s ↦ finAvg B_μ.carrier (fun t ↦
      setInd X (x + s - t) * (vertDensity B.carrier A (x + a)) ^ 2))))
  have hvd_ub : ∀ u, (vertDensity B.carrier A u) ^ 2 ≤ (1 + c₁ ^ 2) ^ 2 * α ^ 2 * setInd X u :=
    fun u ↦ by
      by_cases hu : u ∈ X
      · rw [setInd_of_mem hu, mul_one]
        nlinarith [pow_le_pow_left₀ (vertDensity_nonneg B.carrier A u) (hcol u hu).2 2,
          mul_pow (1 + c₁ ^ 2) α 2]
      · rw [vertDensity_eq_zero_of_notMem hA hu, setInd_of_notMem hu]; simp
  have hvd_lb : ∀ u, (1 - c₁) ^ 2 * α ^ 2 * setInd X u ≤ (vertDensity B.carrier A u) ^ 2 :=
    fun u ↦ by
      by_cases hu : u ∈ X
      · rw [setInd_of_mem hu, mul_one]
        have hc1_nn : 0 ≤ (1 - c₁) * α := mul_nonneg (by dsimp [c₁]; norm_num) hα0.le
        nlinarith [pow_le_pow_left₀ hc1_nn (hcol u hu).1 2, mul_pow (1 - c₁) α 2]
      · rw [setInd_of_notMem hu, mul_zero]; exact sq_nonneg _
  have hbound1 : E₁ ≤ (10 / 9 : ℝ) * α ^ 2 * δ ^ 2 := by
    have hpt : E₁ ≤ (1 + c₁ ^ 2) ^ 2 * α ^ 2 * J := by
      dsimp only [E₁, J]; rw [← finAvg_const_mul]
      refine finAvg_le_finAvg fun x _ ↦ ?_; simp_rw [← finAvg_const_mul]
      refine finAvg_le_finAvg fun a _ ↦ finAvg_le_finAvg fun s _ ↦ finAvg_le_finAvg fun t _ ↦ ?_
      linarith only [mul_le_mul_of_nonneg_left (hvd_ub (x + a)) (setInd_nonneg X (x + s - t))]
    have hnum : (1 + c₁ ^ 2) ^ 2 * (1 + c₂ / 2) * (1 + c₂) ≤ (10 / 9 : ℝ) := by
      dsimp [c₁, c₂]; norm_num
    exact (hpt.trans (mul_le_mul_of_nonneg_left hJ_ub (by positivity))).trans
      ((by ring : (1 + c₁ ^ 2) ^ 2 * α ^ 2 * (((1 + c₂ / 2) * δ) * ((1 + c₂) * δ)) =
        ((1 + c₁ ^ 2) ^ 2 * (1 + c₂ / 2) * (1 + c₂)) * (α ^ 2 * δ ^ 2)).trans_le
        ((mul_le_mul_of_nonneg_right hnum (by positivity)).trans_eq (by ring)))
  have hsingle_b : ∀ H : ZMod N → ZMod N → ℝ, (∀ y w, |H y w| ≤ 1) →
      |finAvg B.carrier (fun y ↦ finAvg B_μ.carrier (fun w ↦ H y w)) -
        finAvg B.carrier (fun y ↦ finAvg B_μ.carrier (fun w ↦ H (y + w) w))| ≤
        50 * μ * (d : ℝ) := fun H hH ↦ by
    have hcs := chVar_single B hB_reg hμ0.le Subset.rfl 1 H hH
    simp only [one_smul, Int.cast_one, abs_one, mul_one] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank) (by positivity))
  have habs3 : ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → |a * b * c| ≤ 1 := fun a b c ha hb hc ↦ by
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg c)
      ((mul_le_of_le_one_left (abs_nonneg b) ha).trans hb)).trans hc
  let avg5 := fun (H : ZMod N → ZMod N → ZMod N → ZMod N → ZMod N → ℝ) ↦
    finAvg B_lam.carrier (fun x ↦ finAvg B.carrier (fun y ↦ finAvg B_μ.carrier (fun a ↦
      finAvg B_μ.carrier (fun s ↦ finAvg B_μ.carrier (fun t ↦ H x y a s t)))))
  let E₀ : ℝ := avg5 fun x y a s t ↦
    setInd X (x + s - t) * setInd A (x + a, y) * vertDensity B.carrier A (x + a)
  have hE₀_lb : (19 / 20 : ℝ) * α ^ 2 * δ ^ 2 ≤ E₀ := by
    have hE₀_eq : E₀ = E₁ := by
      dsimp [E₀, E₁, avg5]; refine finAvg_congr rfl fun x _ ↦ ?_
      rw [finAvg_comm B.carrier B_μ.carrier]; refine finAvg_congr rfl fun a _ ↦ ?_
      rw [finAvg_comm B.carrier B_μ.carrier]; refine finAvg_congr rfl fun s _ ↦ ?_
      rw [finAvg_comm B.carrier B_μ.carrier]; refine finAvg_congr rfl fun t _ ↦ ?_
      rw [show (fun y ↦ setInd X (x + s - t) * setInd A (x + a, y) *
          vertDensity B.carrier A (x + a)) = fun y ↦
          (setInd X (x + s - t) * vertDensity B.carrier A (x + a)) * setInd A (x + a, y) by
        ext y; ring, finAvg_const_mul, ← vertDensity_def]; ring
    have hE₀_ge_J : (1 - c₁) ^ 2 * α ^ 2 * J ≤ E₀ := by
      rw [hE₀_eq]; dsimp only [E₁, J]; rw [← finAvg_const_mul]
      refine finAvg_le_finAvg fun x _ ↦ ?_; simp_rw [← finAvg_const_mul]
      refine finAvg_le_finAvg fun a _ ↦ finAvg_le_finAvg fun s _ ↦ finAvg_le_finAvg fun t _ ↦ ?_
      linarith only [mul_le_mul_of_nonneg_left (hvd_lb (x + a)) (setInd_nonneg X (x + s - t))]
    have hnum2 : (19 / 20 : ℝ) ≤ (1 - c₁) ^ 2 * (125 / 128) := by dsimp [c₁]; norm_num
    exact ((by ring : (19 / 20 : ℝ) * α ^ 2 * δ ^ 2 = (19 / 20 : ℝ) * (α ^ 2 * δ ^ 2)).trans_le
      (mul_le_mul_of_nonneg_right hnum2 (by positivity))).trans
      (((by ring : ((1 - c₁) ^ 2 * (125 / 128)) * (α ^ 2 * δ ^ 2) =
        (1 - c₁) ^ 2 * α ^ 2 * ((125 / 128 : ℝ) * δ ^ 2)).trans_le
        (mul_le_mul_of_nonneg_left hJ_lb (by positivity))).trans hE₀_ge_J)
  have h89_le_910 : (8 / 9 : ℝ) * α ^ 2 * δ ^ 2 ≤ (9 / 10 : ℝ) * α ^ 2 * δ ^ 2 := by
    nlinarith [mul_pos (sq_pos_of_pos hα0) (sq_pos_of_pos hδ0)]
  have hμd_nn : 0 ≤ μ * (d : ℝ) := by positivity
  have hbound2 : (8 / 9 : ℝ) * α ^ 2 * δ ^ 2 ≤ avg5 fun x y a s t ↦
      setInd X (x + s - t) * setInd A (x + a, y + s) * vertDensity B.carrier A (x + a) := by
    have hdiff2 : |E₀ - avg5 fun x y a s t ↦ setInd X (x + s - t) * setInd A (x + a, y + s) *
        vertDensity B.carrier A (x + a)| ≤ 50 * (μ * (d : ℝ)) := by
      rw [← mul_assoc]; dsimp [E₀, avg5]; rw [← finAvg_sub]
      refine abs_finAvg_le_of_le B_lam.carrier _ (by positivity) fun _ _ ↦ ?_
      rw [finAvg_comm B.carrier B_μ.carrier, finAvg_comm B.carrier B_μ.carrier, ← finAvg_sub]
      refine abs_finAvg_le_of_le B_μ.carrier _ (by positivity) fun _ _ ↦ ?_
      rw [finAvg_congr rfl fun _ _ ↦ finAvg_comm B_μ.carrier B_μ.carrier _,
        finAvg_comm B.carrier B_μ.carrier,
        finAvg_congr rfl fun _ _ ↦ finAvg_comm B_μ.carrier B_μ.carrier _,
        finAvg_comm B.carrier B_μ.carrier, ← finAvg_sub]
      exact abs_finAvg_le_of_le B_μ.carrier _ (by positivity) fun _ _ ↦
        hsingle_b _ fun _ _ ↦ habs3 _ _ _ (abs_setInd_le_one _ _) (abs_setInd_le_one _ _)
          (abs_vertDensity_le_one _ _ _)
    linarith only [hE₀_lb, h2000, hμd_nn, (abs_le.mp hdiff2).2, h89_le_910]
  have hbound3 : (8 / 9 : ℝ) * α ^ 2 * δ ^ 2 ≤ avg5 fun x y a s t ↦
      setInd X (x + s - t) * setInd A (x + a, y + a + t) * vertDensity B.carrier A (x + a) := by
    let E_mid := avg5 fun x y a s t ↦
      setInd X (x + s - t) * setInd A (x + a, y + a) * vertDensity B.carrier A (x + a)
    have hstep_a : |E₀ - E_mid| ≤ 50 * (μ * (d : ℝ)) := by
      rw [← mul_assoc]; dsimp [E₀, E_mid, avg5]; rw [← finAvg_sub]
      refine abs_finAvg_le_of_le B_lam.carrier _ (by positivity) fun _ _ ↦ ?_
      have hperm : ∀ H : ZMod N → ZMod N → ZMod N → ZMod N → ℝ,
          finAvg B.carrier (fun y ↦ finAvg B_μ.carrier (fun a ↦
            finAvg B_μ.carrier (fun s ↦ finAvg B_μ.carrier (fun t ↦ H y a s t)))) =
          finAvg B_μ.carrier (fun s ↦ finAvg B_μ.carrier (fun t ↦
            finAvg B.carrier (fun y ↦ finAvg B_μ.carrier (fun a ↦ H y a s t)))) := fun H ↦ by
        rw [finAvg_congr rfl fun _ _ ↦ finAvg_comm B_μ.carrier B_μ.carrier _,
          finAvg_comm B.carrier B_μ.carrier]
        exact finAvg_congr rfl fun _ _ ↦
          (finAvg_congr rfl fun _ _ ↦ finAvg_comm B_μ.carrier B_μ.carrier _).trans
            (finAvg_comm B.carrier B_μ.carrier _)
      rw [hperm _, hperm _, ← finAvg_sub]
      refine abs_finAvg_le_of_le B_μ.carrier _ (by positivity) fun _ _ ↦ ?_; rw [← finAvg_sub]
      exact abs_finAvg_le_of_le B_μ.carrier _ (by positivity) fun _ _ ↦
        hsingle_b _ fun _ _ ↦ habs3 _ _ _ (abs_setInd_le_one _ _) (abs_setInd_le_one _ _)
          (abs_vertDensity_le_one _ _ _)
    have hstep_t : |E_mid - avg5 fun x y a s t ↦ setInd X (x + s - t) *
        setInd A (x + a, y + a + t) * vertDensity B.carrier A (x + a)| ≤ 50 * (μ * (d : ℝ)) := by
      rw [← mul_assoc]; dsimp [E_mid, avg5]; rw [← finAvg_sub]
      refine abs_finAvg_le_of_le B_lam.carrier _ (by positivity) fun x _ ↦ ?_
      rw [finAvg_comm B.carrier B_μ.carrier, finAvg_comm B.carrier B_μ.carrier, ← finAvg_sub]
      refine abs_finAvg_le_of_le B_μ.carrier _ (by positivity) fun a _ ↦ ?_
      rw [finAvg_comm B.carrier B_μ.carrier, finAvg_comm B.carrier B_μ.carrier, ← finAvg_sub]
      refine abs_finAvg_le_of_le B_μ.carrier _ (by positivity) fun s _ ↦ ?_
      rw [show (fun y ↦ finAvg B_μ.carrier (fun t ↦
          setInd X (x + s - t) * setInd A (x + a, y + a + t) * vertDensity B.carrier A (x + a))) =
          fun y ↦ finAvg B_μ.carrier (fun t ↦ setInd X (x + s - t) *
            setInd A (x + a, (y + t) + a) * vertDensity B.carrier A (x + a)) by
        ext y; exact finAvg_congr rfl fun t _ ↦ by rw [add_right_comm y a t]]
      exact hsingle_b _ fun _ _ ↦ habs3 _ _ _ (abs_setInd_le_one _ _)
        (abs_setInd_le_one _ _) (abs_vertDensity_le_one _ _ _)
    linarith only [hE₀_lb, h2000, hμd_nn, (abs_le.mp hstep_a).2, (abs_le.mp hstep_t).2, h89_le_910]
  exact ⟨hbound1, hbound2, hbound3⟩

end StartingBounds

/-! ### 4. Step 2: Imbalance in the Vertical Segments Norm -/

section Step2Imbalance

private lemma finAvg_piFinset_zero {α : Type*} (Z : Fin 0 → Finset α) (g : (Fin 0 → α) → ℝ) :
    finAvg (Fintype.piFinset Z) g = g Fin.elim0 := by
  classical
  rw [finAvg_def, show Fintype.piFinset Z = {Fin.elim0} by
    ext z; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim z Fin.elim0, fun _ i ↦ Fin.elim0 i⟩,
    Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, inv_one, one_mul]

/-- **Imbalance step**: if `A ⊆ X ×ˢ B.carrier` is skew-corner-free and `#(B.dilate μ).carrier ≥
9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2`, then for any even `r ≥ 2` with `log (2 * δ⁻¹) / log 2 ≤ r` and small `μ`,
some translate `x₀ ∈ (B.dilate lam).carrier` has `δ_μ ∈ [(α ^ 2 * δ) / 8, (1 + 2 ^ (-14 : ℤ)) * δ]`
and `2r`-th vertical segments norm power at least `((α ^ 2 * δ) / 16) ^ r`. -/
theorem step2_imbalance {N : ℕ} [NeZero N] (B : BohrSet N) (hB_reg : B.IsRegular)
    {d : ℕ} (hd : 1 ≤ d) (hrank : B.rank ≤ d)
    {lam μ α δ : ℝ} (hlam0 : 0 < lam) (hμ0 : 0 < μ) (hα0 : 0 < α) (hδ0 : 0 < δ)
    (hreg_lam : (B.dilate lam).IsRegular) {X : Finset (ZMod N)} (hX : X ⊆ (B.dilate lam).carrier)
    (hdens : (#X : ℝ) = δ * (#(B.dilate lam).carrier : ℝ))
    {A : Finset (ZMod N × ZMod N)} (hA : A ⊆ X ×ˢ B.carrier)
    (hA_free : IsSkewCornerFree (A : Set (ZMod N × ZMod N)))
    (hcol : ∀ x ∈ X, (1 - (2 : ℝ) ^ (-13 : ℤ)) * α ≤ vertDensity B.carrier A x ∧
      vertDensity B.carrier A x ≤ (1 + ((2 : ℝ) ^ (-13 : ℤ)) ^ 2) * α)
    (hno_inc : ∀ z : ZMod N,
      finAvg (B.dilate μ).carrier (fun a ↦ setInd X (z + a)) ≤ (1 + (2 : ℝ) ^ (-14 : ℤ)) * δ)
    (hμ_c₂ : μ ≤ (2 : ℝ) ^ (-14 : ℤ) * δ ^ 2 * lam / (200 * (d : ℝ)))
    (hμ_αδ : μ ≤ α ^ 2 * δ ^ 2 / (2000 * (d : ℝ)))
    (hBμ_card : 9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2 ≤ (#(B.dilate μ).carrier : ℝ))
    {r : ℕ} (hr_even : Even r) (hr_ge : Real.log (2 * δ⁻¹) / Real.log 2 ≤ (r : ℝ)) (hr_pos : 2 ≤ r)
    (hμ_r : μ ≤ (1 / (100 * (r : ℝ) ^ 2 * (d : ℝ))) * ((α ^ 2 * δ) / 8) ^ r) :
    ∃ x₀ ∈ (B.dilate lam).carrier,
      let δ_μ := finAvg (B.dilate μ).carrier (fun a ↦ setInd X (x₀ + a))
      (α ^ 2 * δ) / 8 ≤ δ_μ ∧ δ_μ ≤ (1 + (2 : ℝ) ^ (-14 : ℤ)) * δ ∧
        ((α ^ 2 * δ) / 16) ^ r ≤ vsNorm B.carrier (B.dilate μ).carrier r
          (fun p ↦ balancedFn B.carrier A (x₀ + p.1, p.2)) ^ (2 * r) := by
  classical
  let B_lam := B.dilate lam; let B_μ := B.dilate μ
  obtain ⟨hE₁, hE₂, hE₃⟩ := starting_bounds B hB_reg hd hrank hlam0 hμ0 hα0 hδ0 hreg_lam
    hX hdens hA hcol hno_inc hμ_c₂ hμ_αδ
  have hX_fiber : ∀ u ∈ X, ∃ y' : ZMod N, (u, y') ∈ A := fun u hu ↦ by
    have hvd_pos : 0 < vertDensity B.carrier A u :=
      (by positivity : 0 < (1 - (2 : ℝ) ^ (-13 : ℤ)) * α).trans_le (hcol u hu).1
    by_contra hnone; push Not at hnone
    linarith [show vertDensity B.carrier A u = 0 by
      rw [vertDensity_def, finAvg_def, Finset.sum_eq_zero (fun y' _ ↦ setInd_of_notMem (hnone y')),
        mul_zero]]
  let avg5 := fun (H : ZMod N → ZMod N → ZMod N → ZMod N → ZMod N → ℝ) ↦
    finAvg B_lam.carrier (fun x ↦ finAvg B.carrier (fun y ↦ finAvg B_μ.carrier (fun a ↦
      finAvg B_μ.carrier (fun s ↦ finAvg B_μ.carrier (fun t ↦ H x y a s t)))))
  let E_A : ℝ := avg5 fun x y a s t ↦
    setInd X (x + s - t) * setInd A (x + a, y + s) * setInd A (x + a, y + a + t)
  have hE_A_ub : E_A ≤ (1 / 9 : ℝ) * α ^ 2 * δ ^ 2 := by
    have hpt_sc : ∀ x y a s t : ZMod N,
        setInd X (x + s - t) * setInd A (x + a, y + s) * setInd A (x + a, y + a + t) ≤
          if s = a + t then 1 else 0 := fun x y a s t ↦ by
      by_cases hx : x + s - t ∈ X
      · by_cases h1 : (x + a, y + s) ∈ A
        · by_cases h2 : (x + a, y + a + t) ∈ A
          · obtain ⟨y', hy'⟩ := hX_fiber (x + s - t) hx
            have ha0 := isSkewCornerFree_iff.mp hA_free (x + a) (y + a + t) y' (s - t - a) h2
              ((Prod.ext rfl (by abel_nf) :
                (x + a, (y + a + t) + (s - t - a)) = (x + a, y + s)).symm ▸ h1)
              ((Prod.ext (by abel_nf) rfl :
                ((x + a) + (s - t - a), y') = (x + s - t, y')).symm ▸ hy')
            rw [setInd_of_mem hx, setInd_of_mem h1, setInd_of_mem h2, mul_one, mul_one]
            simp [eq_of_sub_eq_zero (show s - (a + t) = 0 by rw [← ha0]; abel)]
          · rw [setInd_of_notMem h2, mul_zero]; split_ifs <;> norm_num
        · rw [setInd_of_notMem h1, mul_zero, zero_mul]; split_ifs <;> norm_num
      · rw [setInd_of_notMem hx, zero_mul, zero_mul]; split_ifs <;> norm_num
    have hs_avg : ∀ a t : ZMod N,
        finAvg B_μ.carrier (fun s ↦ if s = a + t then (1 : ℝ) else 0) ≤ (#B_μ.carrier : ℝ)⁻¹ :=
      fun _ _ ↦ finAvg_def _ _ ▸ (mul_le_mul_of_nonneg_left
        (by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)
        (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (mul_one _)
    have hinv_le : (#B_μ.carrier : ℝ)⁻¹ ≤ (1 / 9 : ℝ) * α ^ 2 * δ ^ 2 :=
      (inv_anti₀ (by positivity) hBμ_card).trans_eq (by field_simp [hα0.ne', hδ0.ne'])
    dsimp [E_A, avg5]
    refine (finAvg_le_finAvg (g := fun _ ↦ (1 / 9 : ℝ) * α ^ 2 * δ ^ 2) fun x _ ↦ ?_).trans_eq
      (finAvg_const B_lam.carrier_nonempty _)
    refine (finAvg_le_finAvg (g := fun _ ↦ (1 / 9 : ℝ) * α ^ 2 * δ ^ 2) fun y _ ↦ ?_).trans_eq
      (finAvg_const B.carrier_nonempty _)
    refine (finAvg_le_finAvg (g := fun _ ↦ (1 / 9 : ℝ) * α ^ 2 * δ ^ 2) fun a _ ↦ ?_).trans_eq
      (finAvg_const B_μ.carrier_nonempty _)
    rw [finAvg_comm B_μ.carrier B_μ.carrier]
    refine (finAvg_le_finAvg fun t _ ↦ ?_).trans_eq (finAvg_const B_μ.carrier_nonempty _)
    exact (finAvg_le_finAvg fun s _ ↦ hpt_sc x y a s t).trans ((hs_avg a t).trans hinv_le)
  let S := B_lam.carrier ×ˢ (B_μ.carrier ×ˢ B_μ.carrier)
  let χ : ZMod N × (ZMod N × ZMod N) → ℝ := fun q ↦ setInd X (q.1 + q.2.1 - q.2.2)
  let F : ZMod N × (ZMod N × ZMod N) → ℝ := fun q ↦ finAvg B.carrier (fun y ↦
    finAvg B_μ.carrier (fun a ↦ balancedFn B.carrier A (q.1 + a, y + q.2.1) *
      balancedFn B.carrier A (q.1 + a, y + a + q.2.2)))
  have hEbal_ge : (1 / 2 : ℝ) * α ^ 2 * δ ^ 2 ≤ |finAvg S (fun q ↦ χ q * F q)| := by
    have hEbal_eq : finAvg S (fun q ↦ χ q * F q) = E_A -
        (avg5 fun x y a s t ↦
          setInd X (x + s - t) * setInd A (x + a, y + s) * vertDensity B.carrier A (x + a)) -
        (avg5 fun x y a s t ↦
          setInd X (x + s - t) * setInd A (x + a, y + a + t) * vertDensity B.carrier A (x + a)) +
        finAvg B_lam.carrier (fun x ↦ finAvg B_μ.carrier (fun a ↦ finAvg B_μ.carrier (fun s ↦
          finAvg B_μ.carrier (fun t ↦
            setInd X (x + s - t) * (vertDensity B.carrier A (x + a)) ^ 2)))) := by
      dsimp only [S, E_A, avg5]; rw [finAvg_product]; simp_rw [finAvg_product]; dsimp only [χ, F]
      simp_rw [show ∀ x s t : ZMod N,
          setInd X (x + s - t) * finAvg B.carrier (fun y ↦ finAvg B_μ.carrier (fun a ↦
            balancedFn B.carrier A (x + a, y + s) * balancedFn B.carrier A (x + a, y + a + t))) =
          finAvg B.carrier (fun y ↦ finAvg B_μ.carrier (fun a ↦ setInd X (x + s - t) *
            balancedFn B.carrier A (x + a, y + s) * balancedFn B.carrier A (x + a, y + a + t)))
        from fun _ _ _ ↦ by
          rw [← finAvg_const_mul]; refine finAvg_congr rfl fun _ _ ↦ ?_
          rw [← finAvg_const_mul]; exact finAvg_congr rfl fun _ _ ↦ by ring]
      simp_rw [show ∀ (H : ZMod N → ZMod N → ZMod N → ZMod N → ℝ),
          finAvg B_μ.carrier (fun s ↦ finAvg B_μ.carrier (fun t ↦
            finAvg B.carrier (fun y ↦ finAvg B_μ.carrier (fun a ↦ H y a s t)))) =
          finAvg B.carrier (fun y ↦ finAvg B_μ.carrier (fun a ↦
            finAvg B_μ.carrier (fun s ↦ finAvg B_μ.carrier (fun t ↦ H y a s t)))) from fun _ ↦ by
        rw [finAvg_congr rfl fun _ _ ↦ finAvg_comm B_μ.carrier B.carrier _,
          finAvg_comm B_μ.carrier B.carrier]
        exact finAvg_congr rfl fun _ _ ↦
          (finAvg_congr rfl fun _ _ ↦ finAvg_comm B_μ.carrier B_μ.carrier _).trans
            (finAvg_comm B_μ.carrier B_μ.carrier _)]
      simp_rw [show ∀ x y a s t : ZMod N,
          setInd X (x + s - t) * balancedFn B.carrier A (x + a, y + s) *
            balancedFn B.carrier A (x + a, y + a + t) =
          (setInd X (x + s - t) * setInd A (x + a, y + s) * setInd A (x + a, y + a + t) -
            setInd X (x + s - t) * setInd A (x + a, y + s) * vertDensity B.carrier A (x + a) -
            setInd X (x + s - t) * setInd A (x + a, y + a + t) * vertDensity B.carrier A (x + a)) +
            setInd X (x + s - t) * (vertDensity B.carrier A (x + a)) ^ 2
        from fun _ _ _ _ _ ↦ by simp only [balancedFn_mk]; ring, finAvg_add, finAvg_sub]
      exact congrArg _ (finAvg_congr rfl fun _ _ ↦ finAvg_const B.carrier_nonempty _)
    have h59 : -(5 / 9 : ℝ) * α ^ 2 * δ ^ 2 ≤ -(1 / 2 : ℝ) * α ^ 2 * δ ^ 2 := by
      nlinarith [mul_pos (sq_pos_of_pos hα0) (sq_pos_of_pos hδ0)]
    dsimp only [avg5, B_lam, B_μ] at hEbal_eq
    exact (by linarith only [hEbal_eq, hE_A_ub, hE₁, hE₂, hE₃, h59] :
      (1 / 2 : ℝ) * α ^ 2 * δ ^ 2 ≤ -finAvg S (fun q ↦ χ q * F q)).trans (neg_le_abs _)
  have hr1 : 1 ≤ r := by omega
  have hholder := abs_finAvg_mul_pow_le_of_zero_or_one (S := S) (χ := χ) hr1
    (fun q _ ↦ setInd_zero_or_one X (q.1 + q.2.1 - q.2.2)) F
  have hχ_ub : finAvg S χ ≤ 2 * δ := by
    have hId := (abs_le.mp (abs_finAvg_diff_setInd_sub_le B hrank hlam0 hμ0 hreg_lam hX hdens)).2
    have hm := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : (0 : ℝ) < 200 * (d : ℝ))).mp hμ_c₂) (inv_nonneg.mpr hlam0.le)
    have h200 : 200 * ((μ / lam) * (d : ℝ)) ≤ (2 : ℝ) ^ (-14 : ℤ) * δ ^ 2 :=
      ((by ring : 200 * ((μ / lam) * (d : ℝ)) = μ * (200 * (d : ℝ)) * lam⁻¹).trans_le hm).trans_eq
        (mul_inv_cancel_right₀ hlam0.ne' _)
    have hc2_δ : (2 : ℝ) ^ (-14 : ℤ) * δ ^ 2 ≤ δ := by
      have := (mul_le_of_le_one_right (by positivity : 0 ≤ (2 : ℝ) ^ (-14 : ℤ))
        (delta_le_one_of_subset B_lam hX hdens)).trans (by norm_num : (2 : ℝ) ^ (-14 : ℤ) ≤ 1)
      nlinarith
    have hχ_eq : finAvg S χ = finAvg (B.dilate lam).carrier (fun x ↦
        finAvg (B.dilate μ).carrier (fun s ↦ finAvg (B.dilate μ).carrier (fun t ↦
          setInd X (x + s - t)))) := by
      dsimp only [S, χ, B_lam, B_μ]; rw [finAvg_product]; simp_rw [finAvg_product]
    have hμd_nn : 0 ≤ (μ / lam) * (d : ℝ) := by positivity
    have h100_le : 100 * (μ / lam) * (d : ℝ) ≤ δ :=
      calc
        100 * (μ / lam) * (d : ℝ) = 100 * ((μ / lam) * (d : ℝ)) := by ring
        _ ≤ 200 * ((μ / lam) * (d : ℝ)) := by linarith only [hμd_nn]
        _ ≤ (2 : ℝ) ^ (-14 : ℤ) * δ ^ 2 := h200
        _ ≤ δ := hc2_δ
    linarith only [hId, hχ_eq, h100_le]
  have hFr_lb : ((α ^ 2 * δ) / 8) ^ r ≤ finAvg S (fun q ↦ |F q| ^ r) := by
    have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ (Real.log_pos one_lt_two)).mp hr_ge)
    rw [Real.exp_log (by positivity : 0 < 2 * δ⁻¹), mul_comm (r : ℝ), Real.exp_mul,
      Real.exp_log zero_lt_two, Real.rpow_natCast] at hexp
    have h1_le_2rδ : 1 ≤ (2 : ℝ) ^ r * (2 * δ) := by
      have hm := mul_le_mul_of_nonneg_right hexp hδ0.le
      rw [mul_assoc, inv_mul_cancel₀ hδ0.ne', mul_one] at hm; linarith
    let m : ℕ := r - 1
    have hpow_alg : (2 * δ) ^ m * ((α ^ 2 * δ) / 8) ^ r * ((2 : ℝ) ^ r * (2 * δ)) =
        ((1 / 2 : ℝ) * α ^ 2 * δ ^ 2) ^ r := by
      rw [show r = m + 1 by omega]
      calc
        (2 * δ) ^ m * ((α ^ 2 * δ) / 8) ^ (m + 1) * ((2 : ℝ) ^ (m + 1) * (2 * δ))
          = ((2 * δ) ^ m * (2 * δ)) * (((α ^ 2 * δ) / 8) ^ (m + 1) * (2 : ℝ) ^ (m + 1)) := by ring
        _ = (2 * δ) ^ (m + 1) * (((α ^ 2 * δ) / 8) * 2) ^ (m + 1) := by
          rw [← pow_succ, ← mul_pow]
        _ = (2 * δ * (((α ^ 2 * δ) / 8) * 2)) ^ (m + 1) := by rw [← mul_pow]
        _ = ((1 / 2 : ℝ) * α ^ 2 * δ ^ 2) ^ (m + 1) := by congr 1; ring
    exact le_of_mul_le_mul_left ((le_mul_of_one_le_right (by positivity) h1_le_2rδ).trans
      ((hpow_alg.trans_le (pow_le_pow_left₀ (by positivity) hEbal_ge r)).trans
        (hholder.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (finAvg_nonneg fun _ _ ↦ setInd_nonneg _ _) hχ_ub m)
          (finAvg_nonneg fun _ _ ↦ by positivity))))) (by positivity)
  have hsum_x : ∑ _x ∈ B_lam.carrier, ((α ^ 2 * δ) / 8) ^ r ≤
      ∑ x ∈ B_lam.carrier, finAvg (B_μ.carrier ×ˢ B_μ.carrier) (fun p ↦ |F (x, p)| ^ r) := by
    rw [finAvg_product, finAvg_def] at hFr_lb; rw [Finset.sum_const, nsmul_eq_mul]
    exact (le_inv_mul_iff₀ (Nat.cast_pos.mpr B_lam.card_carrier_pos)).mp hFr_lb
  obtain ⟨x₀, hx₀_mem, hx₀_ge⟩ := Finset.exists_le_of_sum_le B_lam.carrier_nonempty hsum_x
  refine ⟨x₀, hx₀_mem, ?_⟩; intro δ_μ
  have hδ_μ_lb : (α ^ 2 * δ) / 8 ≤ δ_μ := by
    have hne_μμ := B_μ.carrier_nonempty.product B_μ.carrier_nonempty
    have hsum_p : ∑ _p ∈ B_μ.carrier ×ˢ B_μ.carrier, ((α ^ 2 * δ) / 8) ^ r ≤
        ∑ p ∈ B_μ.carrier ×ˢ B_μ.carrier, |F (x₀, p)| ^ r := by
      have h1 := hx₀_ge; rw [finAvg_def] at h1; rw [Finset.sum_const, nsmul_eq_mul]
      exact (le_inv_mul_iff₀ (Nat.cast_pos.mpr hne_μμ.card_pos)).mp h1
    obtain ⟨_, _, hp₀_ge⟩ := Finset.exists_le_of_sum_le hne_μμ hsum_p
    refine (le_of_pow_le_pow_left₀ (by omega : r ≠ 0) (abs_nonneg _) hp₀_ge).trans ?_
    dsimp [F, δ_μ]; refine (abs_finAvg_le_finAvg_abs B.carrier _).trans
      ((finAvg_le_finAvg fun _ _ ↦ ?_).trans_eq (finAvg_const B.carrier_nonempty _))
    refine (abs_finAvg_le_finAvg_abs B_μ.carrier _).trans (finAvg_le_finAvg fun _ _ ↦ ?_)
    rw [abs_mul]; exact (mul_le_mul (abs_balancedFn_le_setInd hA _) (abs_balancedFn_le_one _ _ _)
      (abs_nonneg _) (setInd_nonneg _ _)).trans_eq (mul_one _)
  let B_pi := Fintype.piFinset fun _ : Fin r ↦ B.carrier
  let Bμ_pi := Fintype.piFinset fun _ : Fin r ↦ B_μ.carrier
  let P₀ : (Fin r → ZMod N) × (Fin r → ZMod N) → ℝ := fun ya ↦
    finAvg B_μ.carrier (fun s ↦ ∏ i : Fin r, balancedFn B.carrier A (x₀ + ya.2 i, ya.1 i + s))
  let P₁ : (Fin r → ZMod N) × (Fin r → ZMod N) → ℝ := fun ya ↦
    finAvg B_μ.carrier (fun t ↦
      ∏ i : Fin r, balancedFn B.carrier A (x₀ + ya.2 i, ya.1 i + ya.2 i + t))
  have hx₀_unfac : finAvg (B_μ.carrier ×ˢ B_μ.carrier) (fun p ↦ |F (x₀, p)| ^ r) =
      finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ P₀ ya * P₁ ya) := by
    simp_rw [hr_even.pow_abs]
    have hFr_prod : ∀ p : ZMod N × ZMod N, (F (x₀, p)) ^ r = finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦
        (∏ i : Fin r, balancedFn B.carrier A (x₀ + ya.2 i, ya.1 i + p.1)) *
          (∏ i : Fin r, balancedFn B.carrier A (x₀ + ya.2 i, ya.1 i + ya.2 i + p.2))) := fun p ↦ by
      rw [finAvg_product B_pi Bμ_pi]; dsimp only [F, B_pi, Bμ_pi]
      have hy_prod : ∀ y : Fin r → ZMod N,
          finAvg (Fintype.piFinset fun _ : Fin r ↦ B_μ.carrier) (fun a ↦
            (∏ i : Fin r, balancedFn B.carrier A (x₀ + a i, y i + p.1)) *
              (∏ i : Fin r, balancedFn B.carrier A (x₀ + a i, y i + a i + p.2))) =
            ∏ i : Fin r, finAvg B_μ.carrier (fun b ↦
              balancedFn B.carrier A (x₀ + b, y i + p.1) *
                balancedFn B.carrier A (x₀ + b, y i + b + p.2)) := fun y ↦ by
        simp_rw [← Finset.prod_mul_distrib]
        exact finAvg_piFinset_prod (fun _ : Fin r ↦ B_μ.carrier) (fun i b ↦
          balancedFn B.carrier A (x₀ + b, y i + p.1) *
            balancedFn B.carrier A (x₀ + b, y i + b + p.2))
      simp_rw [hy_prod]
      rw [finAvg_piFinset_prod (fun _ : Fin r ↦ B.carrier) (fun _ b ↦ finAvg B_μ.carrier (fun a ↦
        balancedFn B.carrier A (x₀ + a, b + p.1) * balancedFn B.carrier A (x₀ + a, b + a + p.2))),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hFr_prod]; rw [finAvg_comm (B_μ.carrier ×ˢ B_μ.carrier) (B_pi ×ˢ Bμ_pi)]
    refine finAvg_congr rfl fun ya _ ↦ ?_; rw [finAvg_product]
    simp_rw [finAvg_const_mul B_μ.carrier]; exact finAvg_mul_const B_μ.carrier _ (P₁ ya)
  have hcs_vs : (((α ^ 2 * δ) / 8) ^ r) ^ 2 ≤
      finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₀ ya) ^ 2) *
        finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₁ ya) ^ 2) :=
    (pow_le_pow_left₀ (by positivity) ((hx₀_ge.trans_eq hx₀_unfac).trans (le_abs_self _)) 2).trans
      (sq_abs_finAvg_mul_le (B_pi ×ˢ Bμ_pi) P₀ P₁)
  have hV₀_eq : finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₀ ya) ^ 2) =
      vsNorm B.carrier B_μ.carrier r
        (fun p ↦ balancedFn B.carrier A (x₀ + p.1, p.2)) ^ (2 * r) := by
    rw [vsNorm_pow_two_mul B.carrier B_μ.carrier hr1, vsInner_eq_finAvg_mul, finAvg_product]
    exact finAvg_congr rfl fun _ _ ↦ finAvg_congr rfl fun _ _ ↦ sq _
  have hV_diff : |finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₀ ya) ^ 2) -
      finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₁ ya) ^ 2)| ≤ 50 * μ * (r : ℝ) ^ 2 * (d : ℝ) := by
    let ν : Fin r → Fin r → ℤ := fun i j ↦ if i = j then 1 else 0
    let G : (Fin r → ZMod N) → (Fin r → ZMod N) → (Fin 0 → ZMod N) → ℝ := fun y a _ ↦
      (finAvg B_μ.carrier (fun t ↦ ∏ i : Fin r, balancedFn B.carrier A (x₀ + a i, y i + t))) ^ 2
    have hcv := chVar_general (k := r) (ℓ := r) (m := 0) (d := d)
      (fun _ ↦ B) (fun _ ↦ hB_reg) (fun _ ↦ hrank) hμ0.le
      (fun _ ↦ B_μ.carrier) (fun _ _ ↦ Subset.rfl) Fin.elim0 ν G fun _ _ _ ↦ by
        dsimp [G]; rw [abs_pow]
        refine (pow_le_pow_left₀ (abs_nonneg _)
          (abs_finAvg_le_of_le B_μ.carrier _ zero_le_one fun _ _ ↦ ?_) 2).trans_eq (one_pow 2)
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          fun _ _ ↦ abs_balancedFn_le_one _ _ _).trans_eq Finset.prod_const_one
    simp_rw [finAvg_piFinset_zero] at hcv
    have hG_shift : ∀ y a : Fin r → ZMod N,
        G (fun i ↦ y i + ∑ j : Fin r, ν i j • a j) a Fin.elim0 = (P₁ (y, a)) ^ 2 := fun y a ↦ by
      dsimp only [G, P₁, ν]; congr 2; ext t
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [show (∑ j : Fin r, (if i = j then (1 : ℤ) else 0) • a j) = a i by simp [ite_smul]]
    simp_rw [hG_shift] at hcv
    rw [finAvg_product B_pi Bμ_pi, finAvg_product B_pi Bμ_pi]
    have hsup_le : ((Finset.univ.sup fun p : Fin r × Fin r ↦ (ν p.1 p.2).natAbs : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Finset.sup_le fun _ _ ↦ by dsimp [ν]; split_ifs <;> decide
    exact (hcv.trans (mul_le_mul_of_nonneg_left hsup_le (by positivity))).trans_eq (by ring)
  refine ⟨hδ_μ_lb, hno_inc x₀, ?_⟩; rw [← hV₀_eq]
  let L : ℝ := ((α ^ 2 * δ) / 8) ^ r; let E : ℝ := 50 * μ * (r : ℝ) ^ 2 * (d : ℝ)
  let V₀ : ℝ := finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₀ ya) ^ 2)
  let V₁ : ℝ := finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₁ ya) ^ 2)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hE_le : E ≤ L / 2 := by
    have h100_pos : (0 : ℝ) < 100 * (r : ℝ) ^ 2 * (d : ℝ) := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      positivity
    have hm := mul_le_mul_of_nonneg_left hμ_r h100_pos.le
    rw [show (100 * (r : ℝ) ^ 2 * (d : ℝ)) * ((1 / (100 * (r : ℝ) ^ 2 * (d : ℝ))) * L) = L by
      field_simp [h100_pos.ne']] at hm
    linarith [show 2 * E = (100 * (r : ℝ) ^ 2 * (d : ℝ)) * μ by dsimp [E]; ring]
  have hV₁_le : V₁ ≤ V₀ + E := by
    have ha := (abs_le.mp hV_diff).1; change -E ≤ V₀ - V₁ at ha; linarith only [ha]
  have hV₀_ge : L - E ≤ V₀ := by
    by_contra hlt; push Not at hlt
    have hprod_lt : V₀ * V₁ < L ^ 2 :=
      ((mul_le_mul_of_nonneg_right hlt.le (finAvg_nonneg fun _ _ ↦ sq_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left (by linarith only [hV₁_le, hlt])
          (by linarith only [hL_pos, hE_le]))).trans_le
        ((mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ E by dsimp [E]; positivity])
          hL_pos.le).trans_eq (sq L).symm)
    change L ^ 2 ≤ V₀ * V₁ at hcs_vs; linarith only [hprod_lt, hcs_vs]
  have h16_le : ((α ^ 2 * δ) / 16) ^ r ≤ L / 2 :=
    ((by dsimp [L]; rw [← mul_pow]; congr 1; ring :
      ((α ^ 2 * δ) / 16) ^ r = (1 / 2 : ℝ) ^ r * L).trans_le
      (mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hr1).trans_eq
        (pow_one _)) hL_pos.le)).trans_eq (by ring)
  linarith only [h16_le, hE_le, hV₀_ge]

end Step2Imbalance

end Papers.arxiv_2404_07180
