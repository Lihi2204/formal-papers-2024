module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A generalization of
   the hexastix arrangement to higher dimensions", arXiv:2408.07112 (v1),
   https://arxiv.org/abs/2408.07112. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Voronoi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Finite-Field Discrete Logarithm Matrices and Row-Difference Bijections

Formalization of the finite-field discrete logarithm matrix $M$, the row-difference residue
bijection modulo $n - 1$, and row/column shift invariance of uniform distribution modulo $1$ from
Section 3 ("A family of optimal solutions") of Jan Kristian Haugland, *"A generalization of the
hexastix arrangement to higher dimensions"*, `arXiv:2408.07112v1`, verified under standard Lean
axioms:

1. **Discrete logarithm**: `discreteLog` on nonzero elements of a finite field $F$ with primitive
   element $\alpha$, taking values in $\{0, \dots, |F| - 2\}$, together with uniqueness,
   injectivity, and the quotient congruence `discreteLog_sub_modEq`.
2. **Discrete-logarithm matrix (`M`)**: the $(n + 1) \times (n + 1)$ matrix `discreteLogMatrix`
   and the bijection `discreteLogMatrix_row_sub_bijective` (and surjection
   `discreteLogMatrix_row_sub_surjective`) showing that for any $i \neq j$, the difference between
   rows $i$ and $j$ across columns $r \notin \{i, j\}$ attains every residue modulo $n - 1$.
3. **Shift invariance**: conversion `isUniformModOne_sub_of_zmod_bijective` from `ZMod m`
   bijectivity to `Euclidean.IsUniformModOne`, and invariance `isUniformModOne_row_col_shift`
   under arbitrary row and column shifts.

## Main declarations

* `Papers.arxiv_2408_07112.discreteLog`, `Papers.arxiv_2408_07112.discreteLog_lt`,
  `Papers.arxiv_2408_07112.pow_discreteLog`, `Papers.arxiv_2408_07112.zpow_discreteLog`,
  `Papers.arxiv_2408_07112.discreteLog_eq_of_pow_eq`,
  `Papers.arxiv_2408_07112.discreteLog_sub_modEq`
* `Papers.arxiv_2408_07112.discreteLogMatrix`,
  `Papers.arxiv_2408_07112.discreteLogMatrix_diag`,
  `Papers.arxiv_2408_07112.discreteLogMatrix_last_left`,
  `Papers.arxiv_2408_07112.discreteLogMatrix_last_right`,
  `Papers.arxiv_2408_07112.discreteLogMatrix_castSucc`,
  `Papers.arxiv_2408_07112.discreteLogMatrix_lt`
* `Papers.arxiv_2408_07112.discreteLogMatrix_row_sub_bijective`,
  `Papers.arxiv_2408_07112.discreteLogMatrix_row_sub_surjective`
* `Papers.arxiv_2408_07112.isUniformModOne_sub_of_zmod_bijective`,
  `Papers.arxiv_2408_07112.isUniformModOne_row_col_shift`

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`), Section 3 ("A family of
  optimal solutions"):
  - Discrete logarithm and matrix $M$: `discreteLog`, `discreteLogMatrix`.
  - Proposition 3.1: `discreteLogMatrix_row_sub_bijective`,
    `discreteLogMatrix_row_sub_surjective`.
  - Row/column constant shift invariance: `isUniformModOne_sub_of_zmod_bijective`,
    `isUniformModOne_row_col_shift`.
-/

public section

namespace Papers.arxiv_2408_07112

open Finset

/-! ### 1. Discrete logarithm and discrete-logarithm matrix -/

section DiscreteLog

private theorem orderOf_primitive_eq {F : Type*} [Field F] [Fintype F]
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    orderOf α = Fintype.card F - 1 := by
  classical
  have htop : Nat.card (⊤ : Subgroup Fˣ) = Fintype.card Fˣ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Subgroup.topEquiv.toEquiv]
  rw [← Nat.card_zpowers, hα, htop, Fintype.card_units]

private theorem exists_pow_lt_eq_unitsMk0 {F : Type*} [Field F] [Fintype F]
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) (x : F) (hx : x ≠ 0) :
    ∃ k : ℕ, k < Fintype.card F - 1 ∧ α ^ k = Units.mk0 x hx := by
  have hx_mem : Units.mk0 x hx ∈ Subgroup.zpowers α := hα ▸ Subgroup.mem_top _
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hx_mem
  let q : ℕ := Fintype.card F - 1
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_pos : (0 : ℤ) < q := by omega
  let k : ℕ := (m % (q : ℤ)).toNat
  have hk_eq : (k : ℤ) = m % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg m hq_pos.ne')
  have hk_lt : k < q := by
    have hlt : (k : ℤ) < q := hk_eq ▸ Int.emod_lt_of_pos m hq_pos
    omega
  refine ⟨k, hk_lt, ?_⟩
  have hdiv : (q : ℤ) * (m / (q : ℤ)) + (k : ℤ) = m := by
    rw [hk_eq]
    exact Int.mul_ediv_add_emod m q
  have hk_sub : (k : ℤ) = m - (q : ℤ) * (m / (q : ℤ)) := by omega
  have hord : orderOf α = q := orderOf_primitive_eq α hα
  have hq_pow : α ^ (q : ℤ) = 1 := by
    rw [zpow_natCast, ← hord, pow_orderOf_eq_one]
  rw [← zpow_natCast, hk_sub, zpow_sub, zpow_mul, hq_pow, one_zpow, inv_one, mul_one, hm]

/-- The discrete logarithm of a nonzero finite-field element `x` to base `α`, taking values in
`{0, ..., Fintype.card F - 2}`. -/
def discreteLog {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) (x : F) (hx : x ≠ 0) : ℕ :=
  Nat.find (by
    obtain ⟨k, _, hk⟩ := exists_pow_lt_eq_unitsMk0 α hα x hx
    exact ⟨k, hk⟩ : ∃ k : ℕ, α ^ k = Units.mk0 x hx)

/-- Definitional unfolding of `discreteLog`. -/
theorem discreteLog_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) (x : F) (hx : x ≠ 0) :
    discreteLog α hα x hx =
      Nat.find (by
        obtain ⟨k, _, hk⟩ := exists_pow_lt_eq_unitsMk0 α hα x hx
        exact ⟨k, hk⟩ : ∃ k : ℕ, α ^ k = Units.mk0 x hx) := by rfl

/-- `discreteLog α hα x hx` is strictly less than `Fintype.card F - 1`. -/
@[simp]
theorem discreteLog_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) (x : F) (hx : x ≠ 0) :
    discreteLog α hα x hx < Fintype.card F - 1 := by
  obtain ⟨k, hk_lt, hk_pow⟩ := exists_pow_lt_eq_unitsMk0 α hα x hx
  rw [discreteLog_def]
  exact lt_of_le_of_lt
    (Nat.find_min' (p := fun m ↦ α ^ m = Units.mk0 x hx) _ hk_pow) hk_lt

/-- Raising the primitive element `α` to `discreteLog α hα x hx` recovers `Units.mk0 x hx`. -/
@[simp]
theorem pow_discreteLog {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) (x : F) (hx : x ≠ 0) :
    α ^ discreteLog α hα x hx = Units.mk0 x hx := by
  rw [discreteLog_def]
  exact Nat.find_spec (p := fun m ↦ α ^ m = Units.mk0 x hx) _

/-- Raising the primitive element `α` to `(discreteLog α hα x hx : ℤ)` recovers
`Units.mk0 x hx`. -/
theorem zpow_discreteLog {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) (x : F) (hx : x ≠ 0) :
    α ^ (discreteLog α hα x hx : ℤ) = Units.mk0 x hx := by
  rw [zpow_natCast, pow_discreteLog]

/-- Uniqueness of `discreteLog`: any `k < Fintype.card F - 1` with `α ^ k = Units.mk0 x hx`
equals `discreteLog α hα x hx`. -/
theorem discreteLog_eq_of_pow_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) {x : F} (hx : x ≠ 0) {k : ℕ}
    (hk_lt : k < Fintype.card F - 1) (hk_pow : α ^ k = Units.mk0 x hx) :
    k = discreteLog α hα x hx := by
  have hord : orderOf α = Fintype.card F - 1 := orderOf_primitive_eq α hα
  have hmin : discreteLog α hα x hx ≤ k := by
    rw [discreteLog_def]
    exact Nat.find_min' (p := fun m ↦ α ^ m = Units.mk0 x hx) _ hk_pow
  have hsub_pow : α ^ (k - discreteLog α hα x hx) = 1 := by
    have h1 : α ^ ((k - discreteLog α hα x hx) + discreteLog α hα x hx) =
        α ^ discreteLog α hα x hx := by
      rw [Nat.sub_add_cancel hmin, hk_pow, pow_discreteLog]
    rw [pow_add] at h1
    have h2 : α ^ (k - discreteLog α hα x hx) * α ^ discreteLog α hα x hx =
        1 * α ^ discreteLog α hα x hx := by
      simpa using h1
    exact mul_right_cancel h2
  have hdvd : Fintype.card F - 1 ∣ k - discreteLog α hα x hx := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hsub_pow
  have hsub_lt : k - discreteLog α hα x hx < Fintype.card F - 1 := by omega
  have hzero : k - discreteLog α hα x hx = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub_lt
  omega

/-- The discrete logarithm of `1` equals `0`. -/
@[simp]
theorem discreteLog_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    discreteLog α hα (1 : F) one_ne_zero = 0 := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact (discreteLog_eq_of_pow_eq α hα one_ne_zero (by omega) (by simp)).symm

/-- Injectivity of `discreteLog` on nonzero field elements. -/
theorem discreteLog_inj {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : discreteLog α hα x hx = discreteLog α hα y hy) :
    x = y := by
  have hu : Units.mk0 x hx = Units.mk0 y hy := by
    rw [← pow_discreteLog α hα x hx, ← pow_discreteLog α hα y hy, h]
  exact congrArg Units.val hu

/-- Difference of discrete logarithms modulo `Fintype.card F - 1` equals the discrete logarithm
of the quotient `x / y`. -/
theorem discreteLog_sub_modEq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    ((discreteLog α hα x hx : ℤ) - (discreteLog α hα y hy : ℤ) : ZMod (Fintype.card F - 1)) =
      (discreteLog α hα (x / y) (div_ne_zero hx hy) : ZMod (Fintype.card F - 1)) := by
  let k₁ : ℤ := discreteLog α hα x hx
  let k₂ : ℤ := discreteLog α hα y hy
  let k₃ : ℤ := discreteLog α hα (x / y) (div_ne_zero hx hy)
  have hzpow : α ^ (k₁ - k₂ - k₃) = 1 := by
    rw [zpow_sub, zpow_sub, zpow_discreteLog, zpow_discreteLog, zpow_discreteLog]
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one]
    field_simp
  have hdvd : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ k₁ - k₂ - k₃ := by
    rw [← orderOf_primitive_eq α hα]
    exact orderOf_dvd_iff_zpow_eq_one.2 hzpow
  have hzero : ((k₁ - k₂ - k₃ : ℤ) : ZMod (Fintype.card F - 1)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (k₁ - k₂ - k₃) (Fintype.card F - 1)).2 hdvd
  dsimp only [k₁, k₂, k₃] at hzero
  push_cast at hzero ⊢
  exact sub_eq_zero.1 hzero

/-- The `(n + 1) × (n + 1)` discrete-logarithm matrix `M` associated with an enumeration `a` of a
finite field `F` of order `n` and a primitive element `α : Fˣ`. -/
def discreteLogMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℕ :=
  Matrix.of fun i j ↦
    if hij : i = j then 0
    else if hi : i = Fin.last (Fintype.card F) then 0
    else if hj : j = Fin.last (Fintype.card F) then 0
    else discreteLog α hα (a (i.castPred hi) - a (j.castPred hj))
      (sub_ne_zero.mpr (a.injective.ne (fun h ↦ hij (Fin.castPred_inj.mp h))))

/-- Definitional unfolding of `discreteLogMatrix`. -/
theorem discreteLogMatrix_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    discreteLogMatrix a α hα =
      Matrix.of fun i j ↦
        if hij : i = j then 0
        else if hi : i = Fin.last (Fintype.card F) then 0
        else if hj : j = Fin.last (Fintype.card F) then 0
        else discreteLog α hα (a (i.castPred hi) - a (j.castPred hj))
          (sub_ne_zero.mpr (a.injective.ne (fun h ↦ hij (Fin.castPred_inj.mp h)))) := by rfl

/-- Entrywise formula for `discreteLogMatrix`. -/
theorem discreteLogMatrix_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i j : Fin (Fintype.card F + 1)) :
    discreteLogMatrix a α hα i j =
      if hij : i = j then 0
      else if hi : i = Fin.last (Fintype.card F) then 0
      else if hj : j = Fin.last (Fintype.card F) then 0
      else discreteLog α hα (a (i.castPred hi) - a (j.castPred hj))
        (sub_ne_zero.mpr (a.injective.ne (fun h ↦ hij (Fin.castPred_inj.mp h)))) := by rfl

/-- Diagonal entries of `discreteLogMatrix` vanish. -/
@[simp, grind =]
theorem discreteLogMatrix_diag {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i : Fin (Fintype.card F + 1)) :
    discreteLogMatrix a α hα i i = 0 := by
  simp [discreteLogMatrix_apply]

/-- Last-row entries of `discreteLogMatrix` vanish. -/
@[simp, grind =]
theorem discreteLogMatrix_last_left {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (j : Fin (Fintype.card F + 1)) :
    discreteLogMatrix a α hα (Fin.last (Fintype.card F)) j = 0 := by
  rw [discreteLogMatrix_apply]
  by_cases hj : Fin.last (Fintype.card F) = j <;> simp [hj]

/-- Last-column entries of `discreteLogMatrix` vanish. -/
@[simp, grind =]
theorem discreteLogMatrix_last_right {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i : Fin (Fintype.card F + 1)) :
    discreteLogMatrix a α hα i (Fin.last (Fintype.card F)) = 0 := by
  rw [discreteLogMatrix_apply]
  by_cases hi : i = Fin.last (Fintype.card F) <;> simp [hi]

/-- Off-diagonal evaluation of `discreteLogMatrix` on indices below `Fin.last`. -/
theorem discreteLogMatrix_castSucc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    {i j : Fin (Fintype.card F)} (hij : i ≠ j) :
    discreteLogMatrix a α hα i.castSucc j.castSucc =
      discreteLog α hα (a i - a j) (sub_ne_zero.mpr (a.injective.ne hij)) := by
  rw [discreteLogMatrix_apply]
  simp [hij, Fin.castSucc_ne_last]

/-- Every entry of `discreteLogMatrix` is strictly less than `Fintype.card F - 1`. -/
@[simp]
theorem discreteLogMatrix_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i j : Fin (Fintype.card F + 1)) :
    discreteLogMatrix a α hα i j < Fintype.card F - 1 := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [discreteLogMatrix_apply]
  split_ifs
  · omega
  · omega
  · omega
  · exact discreteLog_lt _ _ _ _

end DiscreteLog

/-! ### 2. Row-difference bijection modulo $n - 1$ -/

section RowDifferences

private theorem card_subtype_ne_pair {m : ℕ} (hm : 2 ≤ m) {i j : Fin (m + 1)} (hij : i ≠ j) :
    Fintype.card {r : Fin (m + 1) // r ≠ i ∧ r ≠ j} = m - 1 := by
  have hset : (Finset.univ.filter fun r : Fin (m + 1) ↦ r ≠ i ∧ r ≠ j) =
      Finset.univ \ ({i, j} : Finset (Fin (m + 1))) := by
    ext r
    simp
  rw [Fintype.card_subtype, hset, Finset.card_sdiff,
    Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.card_pair hij,
    Finset.card_univ, Fintype.card_fin]
  omega

private theorem zmod_natCast_eq_natCast_of_lt {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a : ZMod m) = (b : ZMod m)) :
    a = b := by
  have ha' : (a : ZMod m).val = a := ZMod.val_natCast_of_lt ha
  have hb' : (b : ZMod m).val = b := ZMod.val_natCast_of_lt hb
  rw [← ha', ← hb', h]

private theorem zmod_natCast_ne_zero_of_pos_lt {m a : ℕ} (ha0 : 0 < a) (ham : a < m) :
    (a : ZMod m) ≠ 0 := by
  intro h
  have h0 : a = 0 := zmod_natCast_eq_natCast_of_lt ham (by omega) (by simpa using h)
  omega

/-- For any distinct rows `i ≠ j` of `discreteLogMatrix a α hα`, the column-wise difference
`r ↦ ((M_{i, r} - M_{j, r} : ℤ) : ZMod (Fintype.card F - 1))` over `r ∉ {i, j}` is bijective
onto `ZMod (Fintype.card F - 1)`. -/
theorem discreteLogMatrix_row_sub_bijective {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    {i j : Fin (Fintype.card F + 1)} (hij : i ≠ j) :
    Function.Bijective
      (fun r : {r : Fin (Fintype.card F + 1) // r ≠ i ∧ r ≠ j} ↦
        ((discreteLogMatrix a α hα i r.1 : ℤ) -
          (discreteLogMatrix a α hα j r.1 : ℤ) : ZMod (Fintype.card F - 1))) := by
  have hn2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hne0 : NeZero (Fintype.card F - 1) := ⟨by omega⟩
  have hcard : Fintype.card {r : Fin (Fintype.card F + 1) // r ≠ i ∧ r ≠ j} =
      Fintype.card (ZMod (Fintype.card F - 1)) := by
    rw [card_subtype_ne_pair hn2 hij, ZMod.card (Fintype.card F - 1)]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, hcard⟩
  rintro ⟨r, hri, hrj⟩ ⟨s, hsi, hsj⟩ hrs
  dsimp only at hrs
  by_cases hi : i = Fin.last (Fintype.card F)
  · subst hi
    have hj : j ≠ Fin.last (Fintype.card F) := hij.symm
    obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    obtain ⟨r₀, rfl⟩ := Fin.exists_castSucc_eq.2 hri
    obtain ⟨s₀, rfl⟩ := Fin.exists_castSucc_eq.2 hsi
    have hjr : j₀ ≠ r₀ := fun h ↦ hrj (congrArg Fin.castSucc h.symm)
    have hjs : j₀ ≠ s₀ := fun h ↦ hsj (congrArg Fin.castSucc h.symm)
    simp only [discreteLogMatrix_last_left, CharP.cast_eq_zero, Int.cast_zero, zero_sub,
      discreteLogMatrix_castSucc a α hα hjr, discreteLogMatrix_castSucc a α hα hjs] at hrs
    have hrs' :
        ((discreteLog α hα (a j₀ - a r₀) (sub_ne_zero.mpr (a.injective.ne hjr)) : ℕ) :
          ZMod (Fintype.card F - 1)) =
        ((discreteLog α hα (a j₀ - a s₀) (sub_ne_zero.mpr (a.injective.ne hjs)) : ℕ) :
          ZMod (Fintype.card F - 1)) := by
      simpa using neg_inj.1 hrs
    have heq_nat := zmod_natCast_eq_natCast_of_lt (discreteLog_lt _ _ _ _)
      (discreteLog_lt _ _ _ _) hrs'
    have heq_F := discreteLog_inj α hα _ _ heq_nat
    have hr₀s₀ : r₀ = s₀ := a.injective (by linear_combination -heq_F)
    subst hr₀s₀
    rfl
  · by_cases hj : j = Fin.last (Fintype.card F)
    · subst hj
      obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      obtain ⟨r₀, rfl⟩ := Fin.exists_castSucc_eq.2 hrj
      obtain ⟨s₀, rfl⟩ := Fin.exists_castSucc_eq.2 hsj
      have hir : i₀ ≠ r₀ := fun h ↦ hri (congrArg Fin.castSucc h.symm)
      have his : i₀ ≠ s₀ := fun h ↦ hsi (congrArg Fin.castSucc h.symm)
      simp only [discreteLogMatrix_last_left, CharP.cast_eq_zero, Int.cast_zero, sub_zero,
        discreteLogMatrix_castSucc a α hα hir, discreteLogMatrix_castSucc a α hα his] at hrs
      have hrs' :
          ((discreteLog α hα (a i₀ - a r₀) (sub_ne_zero.mpr (a.injective.ne hir)) : ℕ) :
            ZMod (Fintype.card F - 1)) =
          ((discreteLog α hα (a i₀ - a s₀) (sub_ne_zero.mpr (a.injective.ne his)) : ℕ) :
            ZMod (Fintype.card F - 1)) := by
        simpa using hrs
      have heq_nat := zmod_natCast_eq_natCast_of_lt (discreteLog_lt _ _ _ _)
        (discreteLog_lt _ _ _ _) hrs'
      have heq_F := discreteLog_inj α hα _ _ heq_nat
      have hr₀s₀ : r₀ = s₀ := a.injective (by linear_combination -heq_F)
      subst hr₀s₀
      rfl
    · obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      have hij₀ : i₀ ≠ j₀ := fun h ↦ hij (congrArg Fin.castSucc h)
      have haij : a i₀ - a j₀ ≠ 0 := sub_ne_zero.mpr (a.injective.ne hij₀)
      by_cases hr : r = Fin.last (Fintype.card F)
      · subst hr
        by_cases hs : s = Fin.last (Fintype.card F)
        · subst hs; rfl
        · exfalso
          obtain ⟨s₀, rfl⟩ := Fin.exists_castSucc_eq.2 hs
          have his : i₀ ≠ s₀ := fun h ↦ hsi (congrArg Fin.castSucc h.symm)
          have hjs : j₀ ≠ s₀ := fun h ↦ hsj (congrArg Fin.castSucc h.symm)
          simp only [discreteLogMatrix_last_right, CharP.cast_eq_zero, Int.cast_zero, sub_zero,
            discreteLogMatrix_castSucc a α hα his, discreteLogMatrix_castSucc a α hα hjs] at hrs
          rw [discreteLog_sub_modEq] at hrs
          have hq_ne_one : (a i₀ - a s₀) / (a j₀ - a s₀) ≠ 1 := by
            intro h1
            have hjs_ne : a j₀ - a s₀ ≠ 0 := sub_ne_zero.mpr (a.injective.ne hjs)
            have heq : a i₀ - a s₀ = a j₀ - a s₀ := (div_eq_one_iff_eq hjs_ne).1 h1
            exact haij (by linear_combination heq)
          have hdiv_ne : (a i₀ - a s₀) / (a j₀ - a s₀) ≠ 0 :=
            div_ne_zero (sub_ne_zero.mpr (a.injective.ne his))
              (sub_ne_zero.mpr (a.injective.ne hjs))
          have hlog_pos : 0 < discreteLog α hα ((a i₀ - a s₀) / (a j₀ - a s₀)) hdiv_ne := by
            by_contra h0
            have h0' : discreteLog α hα ((a i₀ - a s₀) / (a j₀ - a s₀)) hdiv_ne = 0 := by omega
            have hpow := pow_discreteLog α hα ((a i₀ - a s₀) / (a j₀ - a s₀)) hdiv_ne
            rw [h0', pow_zero] at hpow
            exact hq_ne_one (congrArg Units.val hpow).symm
          exact zmod_natCast_ne_zero_of_pos_lt hlog_pos (discreteLog_lt _ _ _ _) hrs.symm
      · by_cases hs : s = Fin.last (Fintype.card F)
        · exfalso
          subst hs
          obtain ⟨r₀, rfl⟩ := Fin.exists_castSucc_eq.2 hr
          have hir : i₀ ≠ r₀ := fun h ↦ hri (congrArg Fin.castSucc h.symm)
          have hjr : j₀ ≠ r₀ := fun h ↦ hrj (congrArg Fin.castSucc h.symm)
          simp only [discreteLogMatrix_last_right, CharP.cast_eq_zero, Int.cast_zero, sub_zero,
            discreteLogMatrix_castSucc a α hα hir, discreteLogMatrix_castSucc a α hα hjr] at hrs
          rw [discreteLog_sub_modEq] at hrs
          have hq_ne_one : (a i₀ - a r₀) / (a j₀ - a r₀) ≠ 1 := by
            intro h1
            have hjr_ne : a j₀ - a r₀ ≠ 0 := sub_ne_zero.mpr (a.injective.ne hjr)
            have heq : a i₀ - a r₀ = a j₀ - a r₀ := (div_eq_one_iff_eq hjr_ne).1 h1
            exact haij (by linear_combination heq)
          have hdiv_ne : (a i₀ - a r₀) / (a j₀ - a r₀) ≠ 0 :=
            div_ne_zero (sub_ne_zero.mpr (a.injective.ne hir))
              (sub_ne_zero.mpr (a.injective.ne hjr))
          have hlog_pos : 0 < discreteLog α hα ((a i₀ - a r₀) / (a j₀ - a r₀)) hdiv_ne := by
            by_contra h0
            have h0' : discreteLog α hα ((a i₀ - a r₀) / (a j₀ - a r₀)) hdiv_ne = 0 := by omega
            have hpow := pow_discreteLog α hα ((a i₀ - a r₀) / (a j₀ - a r₀)) hdiv_ne
            rw [h0', pow_zero] at hpow
            exact hq_ne_one (congrArg Units.val hpow).symm
          exact zmod_natCast_ne_zero_of_pos_lt hlog_pos (discreteLog_lt _ _ _ _) hrs
        · obtain ⟨r₀, rfl⟩ := Fin.exists_castSucc_eq.2 hr
          obtain ⟨s₀, rfl⟩ := Fin.exists_castSucc_eq.2 hs
          have hir : i₀ ≠ r₀ := fun h ↦ hri (congrArg Fin.castSucc h.symm)
          have hjr : j₀ ≠ r₀ := fun h ↦ hrj (congrArg Fin.castSucc h.symm)
          have his : i₀ ≠ s₀ := fun h ↦ hsi (congrArg Fin.castSucc h.symm)
          have hjs : j₀ ≠ s₀ := fun h ↦ hsj (congrArg Fin.castSucc h.symm)
          simp only [discreteLogMatrix_castSucc a α hα hir, discreteLogMatrix_castSucc a α hα hjr,
            discreteLogMatrix_castSucc a α hα his, discreteLogMatrix_castSucc a α hα hjs] at hrs
          rw [discreteLog_sub_modEq, discreteLog_sub_modEq] at hrs
          have heq_nat := zmod_natCast_eq_natCast_of_lt (discreteLog_lt _ _ _ _)
            (discreteLog_lt _ _ _ _) hrs
          have heq_F := discreteLog_inj α hα _ _ heq_nat
          have hjr_ne : a j₀ - a r₀ ≠ 0 := sub_ne_zero.mpr (a.injective.ne hjr)
          have hjs_ne : a j₀ - a s₀ ≠ 0 := sub_ne_zero.mpr (a.injective.ne hjs)
          have hcross : (a i₀ - a r₀) * (a j₀ - a s₀) = (a i₀ - a s₀) * (a j₀ - a r₀) :=
            (div_eq_div_iff hjr_ne hjs_ne).1 heq_F
          have hprod : (a i₀ - a j₀) * (a r₀ - a s₀) = 0 := by linear_combination hcross
          rcases mul_eq_zero.1 hprod with h0 | h0
          · exact False.elim (haij h0)
          · have hr₀s₀ : r₀ = s₀ := a.injective (sub_eq_zero.1 h0)
            subst hr₀s₀
            rfl

/-- For any distinct rows `i ≠ j` of `discreteLogMatrix a α hα`, the column-wise difference
`r ↦ ((M_{i, r} - M_{j, r} : ℤ) : ZMod (Fintype.card F - 1))` over `r ∉ {i, j}` contains all
residues modulo `Fintype.card F - 1`. -/
theorem discreteLogMatrix_row_sub_surjective {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    {i j : Fin (Fintype.card F + 1)} (hij : i ≠ j) :
    Function.Surjective
      (fun r : {r : Fin (Fintype.card F + 1) // r ≠ i ∧ r ≠ j} ↦
        ((discreteLogMatrix a α hα i r.1 : ℤ) -
          (discreteLogMatrix a α hα j r.1 : ℤ) : ZMod (Fintype.card F - 1))) :=
  (discreteLogMatrix_row_sub_bijective a α hα hij).surjective

end RowDifferences

/-! ### 3. Shift invariance and uniform distribution modulo $1$ -/

section ShiftInvariance

private def zmodEquivFin (m : ℕ) [NeZero m] : ZMod m ≃ Fin m where
  toFun z := ⟨z.val, ZMod.val_lt z⟩
  invFun k := (k.val : ZMod m)
  left_inv z := ZMod.natCast_zmod_val z
  right_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)

private theorem coe_zmod_intCast_val (m : ℕ) [NeZero m] (a : ℤ) :
    (((a : ZMod m).val : ℕ) : ℤ) = a % (m : ℤ) := by
  have hm : (0 : ℤ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hnonneg : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a hm.ne'
  have h1 : ((a % (m : ℤ)).toNat : ℤ) = a % (m : ℤ) := Int.toNat_of_nonneg hnonneg
  have hmod : (a : ZMod m) = ((a % (m : ℤ)).toNat : ZMod m) := by
    calc (a : ZMod m)
        = ((a % (m : ℤ) : ℤ) : ZMod m) := (ZMod.intCast_mod a m).symm
      _ = (((a % (m : ℤ)).toNat : ℤ) : ZMod m) := by rw [h1]
      _ = ((a % (m : ℤ)).toNat : ZMod m) := Int.cast_natCast _
  have hlt : (a % (m : ℤ)).toNat < m := by
    have h2 : a % (m : ℤ) < m := Int.emod_lt_of_pos a hm
    omega
  rw [hmod, ZMod.val_natCast_of_lt hlt, h1]

/-- If `r ↦ ((f r - g r : ℤ) : ZMod m)` is a bijection from `ι` to `ZMod m`, then
`r ↦ ((f r : ℝ) - (g r : ℝ)) / m` is uniformly distributed modulo `1`. -/
theorem isUniformModOne_sub_of_zmod_bijective {ι : Type*} [Fintype ι]
    (m : ℕ) [NeZero m] (f g : ι → ℤ)
    (hbij : Function.Bijective (fun r : ι ↦ ((f r - g r : ℤ) : ZMod m))) :
    Euclidean.IsUniformModOne (fun r : ι ↦ ((f r : ℝ) - (g r : ℝ)) / (m : ℝ)) := by
  rw [Euclidean.isUniformModOne_iff]
  let e : ι ≃ ZMod m := Equiv.ofBijective _ hbij
  have hcard : Fintype.card ι = m := (Fintype.card_congr e).trans (ZMod.card m)
  let σ : ι ≃ Fin (Fintype.card ι) := (e.trans (zmodEquivFin m)).trans (finCongr hcard.symm)
  refine ⟨0, σ, fun r ↦ ⟨(f r - g r) / (m : ℤ), ?_⟩⟩
  have hσ_val : ((σ r : ℕ) : ℤ) = (f r - g r) % (m : ℤ) := by
    change (((((f r - g r : ℤ) : ZMod m).val : ℕ) : ℤ)) = (f r - g r) % (m : ℤ)
    exact coe_zmod_intCast_val m (f r - g r)
  have hed : (f r - g r) - ((σ r : ℕ) : ℤ) = (m : ℤ) * ((f r - g r) / (m : ℤ)) := by
    rw [hσ_val]
    have h := Int.mul_ediv_add_emod (f r - g r) (m : ℤ)
    omega
  have hedR : ((f r : ℝ) - (g r : ℝ)) - ((σ r : ℕ) : ℝ) =
      (m : ℝ) * (((f r - g r) / (m : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hed
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hcardR : (Fintype.card ι : ℝ) = (m : ℝ) := by exact_mod_cast hcard
  rw [zero_add, hcardR]
  field_simp
  linarith

/-- Adding row constants and column constants to a matrix preserves uniform distribution modulo
`1` of row differences along any column indexing map `φ : κ → ι₂`. -/
theorem isUniformModOne_row_col_shift {ι₁ ι₂ κ : Type*} [Fintype κ]
    (A : ι₁ → ι₂ → ℝ) (rowShift : ι₁ → ℝ) (colShift : ι₂ → ℝ)
    (i j : ι₁) (φ : κ → ι₂)
    (hA : Euclidean.IsUniformModOne (fun r : κ ↦ A i (φ r) - A j (φ r))) :
    Euclidean.IsUniformModOne
      (fun r : κ ↦
        (A i (φ r) + rowShift i + colShift (φ r)) -
        (A j (φ r) + rowShift j + colShift (φ r))) := by
  have hfun :
      (fun r : κ ↦
        (A i (φ r) + rowShift i + colShift (φ r)) -
        (A j (φ r) + rowShift j + colShift (φ r))) =
      fun r : κ ↦ (A i (φ r) - A j (φ r)) + (rowShift i - rowShift j) := by
    ext r
    ring
  rw [hfun]
  exact hA.add_const (rowShift i - rowShift j)

end ShiftInvariance

end Papers.arxiv_2408_07112

end
