module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, "Positive definiteness of a
   class of cyclic symmetric tensors", arXiv:2409.01747, https://arxiv.org/abs/2409.01747.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.Basic
public import PaperLib.LinearAlgebra.StructuredTensor.CompletelyPositive
public import PaperLib.LinearAlgebra.StructuredTensor.Dominance
public import PaperLib.LinearAlgebra.StructuredTensor.Positivity
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor Symmetry, Contractions, Inner/Outer Products, and Polarization Identities

Basic Section 2 and Section 3 infrastructure for `arXiv:2409.01747` on top of the canonical
`PaperLib` carriers `CubicTensor`, `CubicTensor.IsSymmetric`, `CubicTensor.homogForm`,
`CubicTensor.vecContract`, `CubicTensor.IsPosSemidef`, `CubicTensor.IsPosDef`,
`CubicTensor.symOuterPow`, `Matrix.outerProd`, `Matrix.frobeniusInner`, and
`Matrix.frobeniusNorm`.

## Main declarations

* `apply_of_comp_inj`, `apply4_perm`: symmetry invariance under arbitrary injective mode
  reindexing.
* `sum_fin4_fun_eq`, `sum_fin3_fun_eq`: explicit multi-fold finite sum decompositions.
* `isSymm4_homogForm_two`: explicit binary quartic expansion (`eq:f`, `main.tex:53-55`).
* `tensorSlice`, `mixedContraction`: mode-0 slices `\mathcal{T}_k` and mixed contractions
  `\mathcal{T} x^k y^{d-k}` (`main.tex:196, 210`).
* `homogForm_eq_frobeniusInner_symOuterPow`, `vecContract_eq_frobeniusInner_symOuterPow`: Section 3
  inner-product representations (`main.tex:190-196`).
* `outerProd_two_add_left`, `outerProd_two_add_right`, `outerProd_two_smul_left`,
  `outerProd_two_smul_right`: outer-product bilinearity (`main.tex:197-198`).
* `symOuterPow_three_add_smul`, `symOuterPow_four_add_smul`, `homogForm_add_smul_four`,
  `homogForm_add_smul_three`: Section 3 binomial and polarization formulas (`main.tex:200-210`).
* `section3_four_coeff_counterexample`, `section3_three_coeff_counterexample`: counterexamples
  to the typographical coefficients `3 \alpha \beta^3` (`main.tex:203`) and `\alpha^4`
  (`main.tex:208`).

## Source correspondence

* `main.tex` (`arXiv:2409.01747`):
  - Section 2 Definition 2.1 (`main.tex:40-50`): reused directly via `CubicTensor.IsSymmetric`,
    `CubicTensor.IsPosSemidef`, and `CubicTensor.IsPosDef`.
  - Section 2 Eq. `\eqref{eq:f}` (`main.tex:53-55`): `isSymm4_homogForm_two`.
  - Section 3 (`main.tex:174-210`): `homogForm_eq_frobeniusInner_symOuterPow`,
    `vecContract_eq_frobeniusInner_symOuterPow`, `outerProd_two_*`, `symOuterPow_three_add_smul`,
    `symOuterPow_four_add_smul`, `homogForm_add_smul_four`, `homogForm_add_smul_three`.

## Formalization Notes

* `main.tex:203` writes `3\alpha\beta^3 x \otimes y^{\otimes 3}` instead of `4\alpha\beta^3`
  (disproved in `section3_four_coeff_counterexample`), and `main.tex:208` writes `\alpha^4`
  instead of `\alpha^3` (disproved in `section3_three_coeff_counterexample`).
-/

public section

namespace Papers.arxiv_2409_01747

open CubicTensor

/-! ### Symmetry Helpers, Index Sums & Binary 4th-Order Expansion -/

section SymmetryHelpers

private lemma vecCons_eval3 {α : Type*} (a b c : α) :
    (![a, b, c] : Fin 3 → α) 0 = a ∧
    (![a, b, c] : Fin 3 → α) 1 = b ∧
    (![a, b, c] : Fin 3 → α) 2 = c := ⟨rfl, rfl, rfl⟩

private lemma vecCons_eval4 {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) 0 = a ∧
    (![a, b, c, d] : Fin 4 → α) 1 = b ∧
    (![a, b, c, d] : Fin 4 → α) 2 = c ∧
    (![a, b, c, d] : Fin 4 → α) 3 = d := ⟨rfl, rfl, rfl, rfl⟩

private def consPairEquiv (m n : ℕ) : (Fin n × (Fin m → Fin n)) ≃ (Fin (m + 1) → Fin n) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by ext <;> simp [Fin.cons]
  right_inv f := funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k

private lemma sum_fin_succ {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (g : (Fin (m + 1) → Fin n) → R) :
    (∑ idx : Fin (m + 1) → Fin n, g idx) =
      ∑ i : Fin n, ∑ idx' : Fin m → Fin n, g (Fin.cons i idx') := by
  rw [← (consPairEquiv m n).sum_comp]
  exact Fintype.sum_prod_type _

private lemma sum_fin_zero {n : ℕ} {R : Type*} [AddCommMonoid R]
    (g : (Fin 0 → Fin n) → R) : (∑ idx : Fin 0 → Fin n, g idx) = g ![] := by
  refine Finset.sum_eq_single ![] (fun idx _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  exact False.elim (hne (funext fun k ↦ Fin.elim0 k))

/-- Explicit four-fold expansion of a sum over `Fin 4 → Fin n`. -/
theorem sum_fin4_fun_eq {n : ℕ} {R : Type*} [AddCommMonoid R] (g : (Fin 4 → Fin n) → R) :
    (∑ idx : Fin 4 → Fin n, g idx) =
      ∑ i₀ : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, g ![i₀, i₁, i₂, i₃] := by
  simp_rw [sum_fin_succ, sum_fin_zero]
  refine Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦
    Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦ rfl

/-- Explicit three-fold expansion of a sum over `Fin 3 → Fin n`. -/
theorem sum_fin3_fun_eq {n : ℕ} {R : Type*} [AddCommMonoid R] (g : (Fin 3 → Fin n) → R) :
    (∑ idx : Fin 3 → Fin n, g idx) =
      ∑ i₀ : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, g ![i₀, i₁, i₂] := by
  simp_rw [sum_fin_succ, sum_fin_zero]
  refine Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦
    Finset.sum_congr rfl fun i₂ _ ↦ rfl

/-- If `T : CubicTensor m n R` is symmetric and `σ : Fin m → Fin m` is injective, then
`T (idx ∘ σ) = T idx`. -/
theorem apply_of_comp_inj {m n : ℕ} {R : Type*} {T : CubicTensor m n R}
    (hT : T.IsSymmetric) {σ : Fin m → Fin m} (hσ : Function.Injective σ)
    (idx : Fin m → Fin n) : T (idx ∘ σ) = T idx :=
  hT (Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ, rfl⟩)) idx

private lemma symm4_eq {n : ℕ} {R : Type*} {T : CubicTensor 4 n R} (hT : T.IsSymmetric)
    (idx₁ idx₂ : Fin 4 → Fin n) (σ : Fin 4 → Fin 4) (hσ : Function.Injective σ)
    (heq : idx₁ = idx₂ ∘ σ) : T idx₁ = T idx₂ :=
  heq ▸ apply_of_comp_inj hT hσ idx₂

/-- Explicit entry-symmetry identities for a 4th-order `n`-dimensional symmetric tensor
relating arbitrary permutations of four indices. -/
theorem apply4_perm {n : ℕ} {R : Type*} {T : CubicTensor 4 n R} (hT : T.IsSymmetric)
    (a b c d : Fin n) :
    T ![b, a, c, d] = T ![a, b, c, d] ∧
    T ![a, c, b, d] = T ![a, b, c, d] ∧
    T ![a, b, d, c] = T ![a, b, c, d] ∧
    T ![b, c, d, a] = T ![a, b, c, d] :=
  ⟨symm4_eq hT _ _ ![1, 0, 2, 3] (by decide) (funext fun k ↦ by fin_cases k <;> rfl),
   symm4_eq hT _ _ ![0, 2, 1, 3] (by decide) (funext fun k ↦ by fin_cases k <;> rfl),
   symm4_eq hT _ _ ![0, 1, 3, 2] (by decide) (funext fun k ↦ by fin_cases k <;> rfl),
   symm4_eq hT _ _ ![1, 2, 3, 0] (by decide) (funext fun k ↦ by fin_cases k <;> rfl)⟩

private lemma apply4_two_0001 {R : Type*} {T : CubicTensor 4 2 R} (hT : T.IsSymmetric) :
    T ![0, 0, 1, 0] = T ![0, 0, 0, 1] ∧
    T ![0, 1, 0, 0] = T ![0, 0, 0, 1] ∧
    T ![1, 0, 0, 0] = T ![0, 0, 0, 1] :=
  ⟨symm4_eq hT _ _ ![0, 1, 3, 2] (by decide) (funext fun k ↦ by fin_cases k <;> rfl),
   symm4_eq hT _ _ ![0, 3, 1, 2] (by decide) (funext fun k ↦ by fin_cases k <;> rfl),
   symm4_eq hT _ _ ![3, 0, 1, 2] (by decide) (funext fun k ↦ by fin_cases k <;> rfl)⟩

private lemma apply4_two_0011 {R : Type*} {T : CubicTensor 4 2 R} (hT : T.IsSymmetric) :
    T ![0, 1, 0, 1] = T ![0, 0, 1, 1] ∧
    T ![0, 1, 1, 0] = T ![0, 0, 1, 1] ∧
    T ![1, 0, 0, 1] = T ![0, 0, 1, 1] ∧
    T ![1, 0, 1, 0] = T ![0, 0, 1, 1] ∧
    T ![1, 1, 0, 0] = T ![0, 0, 1, 1] :=
  ⟨symm4_eq hT _ _ ![0, 2, 1, 3] (by decide) (funext fun k ↦ by fin_cases k <;> rfl),
   symm4_eq hT _ _ ![0, 2, 3, 1] (by decide) (funext fun k ↦ by fin_cases k <;> rfl),
   symm4_eq hT _ _ ![2, 0, 1, 3] (by decide) (funext fun k ↦ by fin_cases k <;> rfl),
   symm4_eq hT _ _ ![2, 0, 3, 1] (by decide) (funext fun k ↦ by fin_cases k <;> rfl),
   symm4_eq hT _ _ ![2, 3, 0, 1] (by decide) (funext fun k ↦ by fin_cases k <;> rfl)⟩

private lemma apply4_two_0111 {R : Type*} {T : CubicTensor 4 2 R} (hT : T.IsSymmetric) :
    T ![1, 0, 1, 1] = T ![0, 1, 1, 1] ∧
    T ![1, 1, 0, 1] = T ![0, 1, 1, 1] ∧
    T ![1, 1, 1, 0] = T ![0, 1, 1, 1] :=
  ⟨symm4_eq hT _ _ ![1, 0, 2, 3] (by decide) (funext fun k ↦ by fin_cases k <;> rfl),
   symm4_eq hT _ _ ![1, 2, 0, 3] (by decide) (funext fun k ↦ by fin_cases k <;> rfl),
   symm4_eq hT _ _ ![1, 2, 3, 0] (by decide) (funext fun k ↦ by fin_cases k <;> rfl)⟩

/-- Equation `(2.1)`: for a 4th-order 2-dimensional symmetric tensor `T`,
`T.homogForm x` expands as the binary quartic form in `x 0` and `x 1`. -/
theorem isSymm4_homogForm_two {R : Type*} [CommRing R] {T : CubicTensor 4 2 R}
    (hT : T.IsSymmetric) (x : Fin 2 → R) :
    T.homogForm x =
      T ![0, 0, 0, 0] * x 0 ^ 4 + 4 * T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 +
        6 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + 4 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
        T ![1, 1, 1, 1] * x 1 ^ 4 := by
  rw [homogForm_def, sum_fin4_fun_eq]
  simp only [Fin.sum_univ_two, Fin.prod_univ_four, vecCons_eval4]
  obtain ⟨h0010, h0100, h1000⟩ := apply4_two_0001 hT
  obtain ⟨h0101, h0110, h1001, h1010, h1100⟩ := apply4_two_0011 hT
  obtain ⟨h1011, h1101, h1110⟩ := apply4_two_0111 hT
  rw [h0010, h0100, h1000, h0101, h0110, h1001, h1010, h1100, h1011, h1101, h1110]
  ring

end SymmetryHelpers

/-! ### Section 3: Inner Products, Outer Products, and Polarization -/

section InnerOuterProducts

/-- Mode-0 `k`-slice `\mathcal{T}_k = (t_{k i_2 \cdots i_d})` of an order-`(d + 1)` tensor
(`main.tex:196`). -/
@[expose] def tensorSlice {d n : ℕ} {R : Type*} (T : CubicTensor (d + 1) n R) (k : Fin n) :
    CubicTensor d n R :=
  fun idx ↦ T (Fin.cons k idx)

theorem tensorSlice_def {d n : ℕ} {R : Type*} (T : CubicTensor (d + 1) n R) (k : Fin n) :
    tensorSlice T k = fun idx ↦ T (Fin.cons k idx) := rfl

@[simp, grind =] theorem tensorSlice_apply {d n : ℕ} {R : Type*} (T : CubicTensor (d + 1) n R)
    (k : Fin n) (idx : Fin d → Fin n) : tensorSlice T k idx = T (Fin.cons k idx) := rfl

/-- Mixed contraction `\mathcal{T} x^k y^{d - k}` pairing the first `k` modes of `T` against `x`
and the remaining modes against `y` (`main.tex:210`). -/
@[expose] def mixedContraction {d n : ℕ} {R : Type*} [CommSemiring R] (T : CubicTensor d n R)
    (k : ℕ) (x y : Fin n → R) : R :=
  ∑ idx : Fin d → Fin n, T idx * ∏ i : Fin d, if (i : ℕ) < k then x (idx i) else y (idx i)

theorem mixedContraction_def {d n : ℕ} {R : Type*} [CommSemiring R] (T : CubicTensor d n R)
    (k : ℕ) (x y : Fin n → R) :
    mixedContraction T k x y = ∑ idx : Fin d → Fin n,
      T idx * ∏ i : Fin d, if (i : ℕ) < k then x (idx i) else y (idx i) := rfl

/-- `mixedContraction` equals the Frobenius inner product of `T` against the rank-1 outer product
having `x` in the first `k` modes and `y` in the remaining modes. -/
theorem mixedContraction_eq_frobeniusInner {d n : ℕ} (T : CubicTensor d n ℝ) (k : ℕ)
    (x y : Fin n → ℝ) :
    mixedContraction T k x y =
      Matrix.frobeniusInner T (Matrix.outerProd fun i : Fin d ↦ if (i : ℕ) < k then x else y) := by
  simp only [mixedContraction_def, Matrix.frobeniusInner_def, Matrix.outerProd_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> rfl

/-- For `k = d`, `mixedContraction T d x y` reduces to `T.homogForm x`. -/
@[simp] theorem mixedContraction_self_order {d n : ℕ} {R : Type*} [CommSemiring R]
    (T : CubicTensor d n R) (x y : Fin n → R) : mixedContraction T d x y = T.homogForm x := by
  simp only [mixedContraction_def, homogForm_def]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

/-- For `k = 0`, `mixedContraction T 0 x y` reduces to `T.homogForm y`. -/
@[simp] theorem mixedContraction_zero {d n : ℕ} {R : Type*} [CommSemiring R]
    (T : CubicTensor d n R) (x y : Fin n → R) : mixedContraction T 0 x y = T.homogForm y := by
  simp only [mixedContraction_def, homogForm_def]
  refine Finset.sum_congr rfl fun idx _ ↦ rfl

/-- Section 3 identity (`main.tex:190`): `\mathcal{T} x^d = \langle \mathcal{T}, x^{\otimes d}
\rangle`. -/
theorem homogForm_eq_frobeniusInner_symOuterPow {d n : ℕ} (T : CubicTensor d n ℝ)
    (x : Fin n → ℝ) : T.homogForm x = Matrix.frobeniusInner T (symOuterPow d x) := by
  simp [homogForm_def, Matrix.frobeniusInner_def, symOuterPow_apply]

/-- Section 3 identity (`main.tex:191-196`): the `k`-th component of `\mathcal{T} x^d` equals the
Frobenius inner product `\langle \mathcal{T}_k, x^{\otimes d} \rangle` of the `k`-th mode-0
slice against `x^{\otimes d}`. -/
theorem vecContract_eq_frobeniusInner_symOuterPow {d n : ℕ} (T : CubicTensor (d + 1) n ℝ)
    (x : Fin n → ℝ) (k : Fin n) :
    T.vecContract x k = Matrix.frobeniusInner (tensorSlice T k) (symOuterPow d x) := by
  rw [vecContract_apply_of_pos (Nat.succ_pos d), Matrix.frobeniusInner_def,
    ← (consPairEquiv d n).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs with h0
    · dsimp only [consPairEquiv, Equiv.coe_fn_mk]
      rw [tensorSlice_apply, symOuterPow_apply]
      congr 1
      refine (Finset.prod_bij (fun (i : Fin d) _ ↦ i.succ)
        (fun i _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.succ_injective d h)
        (fun j hj ↦ ?_)
        (fun i _ ↦ by rw [Fin.cons_succ])).symm
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hj).1
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · exact absurd (rfl : (consPairEquiv d n (k, idx)) ⟨0, Nat.succ_pos d⟩ = k) h0
  · intro j _ hjk
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    split_ifs with h0
    · exact absurd h0 hjk
    · rfl
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

/-- Left additivity of the rank-1 matrix outer product `(x + y) \otimes z = x \otimes z + y \otimes
z` (`main.tex:197`). -/
theorem outerProd_two_add_left {n : ℕ} {R : Type*} [CommSemiring R] (x y z : Fin n → R) :
    Matrix.outerProd ![x + y, z] = Matrix.outerProd ![x, z] + Matrix.outerProd ![y, z] := by
  have h1 : ![x + y, z] = Function.update ![x, z] 0 (x + y) := by
    ext k j; fin_cases k <;> simp
  have h2 : ![x, z] = Function.update ![x, z] 0 x := by ext k j; fin_cases k <;> simp
  have h3 : ![y, z] = Function.update ![x, z] 0 y := by ext k j; fin_cases k <;> simp
  rw [h1, Matrix.outerProd_update_add, ← h2, ← h3]

/-- Right additivity of the rank-1 matrix outer product `z \otimes (x + y) = z \otimes x +
z \otimes y` (`main.tex:197`). -/
theorem outerProd_two_add_right {n : ℕ} {R : Type*} [CommSemiring R] (x y z : Fin n → R) :
    Matrix.outerProd ![z, x + y] = Matrix.outerProd ![z, x] + Matrix.outerProd ![z, y] := by
  have h1 : ![z, x + y] = Function.update ![z, x] 1 (x + y) := by
    ext k j; fin_cases k <;> simp
  have h2 : ![z, x] = Function.update ![z, x] 1 x := by ext k j; fin_cases k <;> simp
  have h3 : ![z, y] = Function.update ![z, x] 1 y := by ext k j; fin_cases k <;> simp
  rw [h1, Matrix.outerProd_update_add, ← h2, ← h3]

/-- Left scalar homogeneity of the rank-1 matrix outer product `(\alpha x) \otimes y =
\alpha (x \otimes y)` (`main.tex:198`). -/
theorem outerProd_two_smul_left {n : ℕ} {R : Type*} [CommSemiring R] (α : R) (x y : Fin n → R) :
    Matrix.outerProd ![α • x, y] = α • Matrix.outerProd ![x, y] := by
  have h1 : ![α • x, y] = Function.update ![x, y] 0 (α • x) := by
    ext k j; fin_cases k <;> simp
  have h2 : ![x, y] = Function.update ![x, y] 0 x := by ext k j; fin_cases k <;> simp
  rw [h1, Matrix.outerProd_update_smul, ← h2]

/-- Right scalar homogeneity of the rank-1 matrix outer product `x \otimes (\alpha y) =
\alpha (x \otimes y)` (`main.tex:198`). -/
theorem outerProd_two_smul_right {n : ℕ} {R : Type*} [CommSemiring R] (α : R) (x y : Fin n → R) :
    Matrix.outerProd ![x, α • y] = α • Matrix.outerProd ![x, y] := by
  have h1 : ![x, α • y] = Function.update ![x, y] 1 (α • y) := by
    ext k j; fin_cases k <;> simp
  have h2 : ![x, y] = Function.update ![x, y] 1 y := by ext k j; fin_cases k <;> simp
  rw [h1, Matrix.outerProd_update_smul, ← h2]

/-- Exact multilinearity expansion of `(\alpha x + \beta y)^{\otimes 3}` into 3rd-order rank-1
outer products (`main.tex:200-201`). -/
theorem symOuterPow_three_add_smul {n : ℕ} {R : Type*} [CommRing R] (α β : R)
    (x y : Fin n → R) :
    symOuterPow 3 (α • x + β • y) =
      α ^ 3 • symOuterPow 3 x +
      (α ^ 2 * β) • (Matrix.outerProd ![x, x, y] + Matrix.outerProd ![x, y, x] +
        Matrix.outerProd ![y, x, x]) +
      (α * β ^ 2) • (Matrix.outerProd ![x, y, y] + Matrix.outerProd ![y, x, y] +
        Matrix.outerProd ![y, y, x]) +
      β ^ 3 • symOuterPow 3 y := by
  funext idx
  simp only [symOuterPow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_three,
    Matrix.outerProd_apply, vecCons_eval3]
  ring

/-- Exact multilinearity expansion of `(\alpha x + \beta y)^{\otimes 4}` into 4th-order rank-1
outer products, showing the true coefficient sum of `4` degree-`(1,3)` terms rather than `3` as
misprinted at `main.tex:203`. -/
theorem symOuterPow_four_add_smul {n : ℕ} {R : Type*} [CommRing R] (α β : R)
    (x y : Fin n → R) :
    symOuterPow 4 (α • x + β • y) =
      α ^ 4 • symOuterPow 4 x +
      (α ^ 3 * β) • (Matrix.outerProd ![x, x, x, y] + Matrix.outerProd ![x, x, y, x] +
        Matrix.outerProd ![x, y, x, x] + Matrix.outerProd ![y, x, x, x]) +
      (α ^ 2 * β ^ 2) • (Matrix.outerProd ![x, x, y, y] + Matrix.outerProd ![x, y, x, y] +
        Matrix.outerProd ![x, y, y, x] + Matrix.outerProd ![y, x, x, y] +
        Matrix.outerProd ![y, x, y, x] + Matrix.outerProd ![y, y, x, x]) +
      (α * β ^ 3) • (Matrix.outerProd ![x, y, y, y] + Matrix.outerProd ![y, x, y, y] +
        Matrix.outerProd ![y, y, x, y] + Matrix.outerProd ![y, y, y, x]) +
      β ^ 4 • symOuterPow 4 y := by
  funext idx
  simp only [symOuterPow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_four,
    Matrix.outerProd_apply, vecCons_eval4]
  ring

private lemma isSymmetric_sum_outerProd_perm {d n : ℕ} {R : Type*} [CommRing R]
    {T : CubicTensor d n R} (hT : T.IsSymmetric) (u : Fin d → Fin n → R) (σ : Fin d → Fin d)
    (hσ : Function.Injective σ) :
    (∑ idx : Fin d → Fin n, T idx * Matrix.outerProd (u ∘ σ) idx) =
      ∑ idx : Fin d → Fin n, T idx * Matrix.outerProd u idx := by
  let π : Equiv.Perm (Fin d) :=
    Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ, rfl⟩)
  let e : (Fin d → Fin n) ≃ (Fin d → Fin n) :=
    ⟨fun idx ↦ idx ∘ π, fun idx ↦ idx ∘ π.symm,
      fun idx ↦ funext fun k ↦ by simp, fun idx ↦ funext fun k ↦ by simp⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hT_eq : T (e idx) = T idx := hT π idx
  have hprod : Matrix.outerProd (u ∘ σ) (e idx) = Matrix.outerProd u idx := by
    rw [Matrix.outerProd_apply, Matrix.outerProd_apply]
    have hcomp (k : Fin d) : (u ∘ σ) k (e idx k) = u (π k) (idx (π k)) := rfl
    rw [Finset.prod_congr rfl fun k _ ↦ hcomp k]
    exact Equiv.prod_comp π (fun k ↦ u k (idx k))
  rw [hT_eq, hprod]

private lemma sum_outerProd_3_to_mixed {n : ℕ} {R : Type*} [CommRing R]
    {T : CubicTensor 3 n R} (hT : T.IsSymmetric) (x y : Fin n → R) :
    ((∑ idx : Fin 3 → Fin n, T idx * Matrix.outerProd ![x, x, y] idx) =
      mixedContraction T 2 x y) ∧
    ((∑ idx : Fin 3 → Fin n, T idx * Matrix.outerProd ![x, y, x] idx) =
      mixedContraction T 2 x y) ∧
    ((∑ idx : Fin 3 → Fin n, T idx * Matrix.outerProd ![y, x, x] idx) =
      mixedContraction T 2 x y) ∧
    ((∑ idx : Fin 3 → Fin n, T idx * Matrix.outerProd ![x, y, y] idx) =
      mixedContraction T 1 x y) ∧
    ((∑ idx : Fin 3 → Fin n, T idx * Matrix.outerProd ![y, x, y] idx) =
      mixedContraction T 1 x y) ∧
    ((∑ idx : Fin 3 → Fin n, T idx * Matrix.outerProd ![y, y, x] idx) =
      mixedContraction T 1 x y) := by
  have h2 : (∑ idx : Fin 3 → Fin n, T idx * Matrix.outerProd ![x, x, y] idx) =
      mixedContraction T 2 x y := by
    simp only [mixedContraction_def, Matrix.outerProd_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ by congr 1
  have h1 : (∑ idx : Fin 3 → Fin n, T idx * Matrix.outerProd ![x, y, y] idx) =
      mixedContraction T 1 x y := by
    simp only [mixedContraction_def, Matrix.outerProd_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ by congr 1
  refine ⟨h2, ?_, ?_, h1, ?_, ?_⟩
  · rw [show ![x, y, x] = ![x, x, y] ∘ ![0, 2, 1] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, x, y] ![0, 2, 1] (by decide)).trans h2
  · rw [show ![y, x, x] = ![x, x, y] ∘ ![2, 0, 1] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, x, y] ![2, 0, 1] (by decide)).trans h2
  · rw [show ![y, x, y] = ![x, y, y] ∘ ![1, 0, 2] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, y, y] ![1, 0, 2] (by decide)).trans h1
  · rw [show ![y, y, x] = ![x, y, y] ∘ ![1, 2, 0] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, y, y] ![1, 2, 0] (by decide)).trans h1

private lemma sum_outerProd_4_to_mixed {n : ℕ} {R : Type*} [CommRing R]
    {T : CubicTensor 4 n R} (hT : T.IsSymmetric) (x y : Fin n → R) :
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![x, x, x, y] idx) =
      mixedContraction T 3 x y) ∧
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![x, x, y, x] idx) =
      mixedContraction T 3 x y) ∧
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![x, y, x, x] idx) =
      mixedContraction T 3 x y) ∧
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![y, x, x, x] idx) =
      mixedContraction T 3 x y) ∧
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![x, x, y, y] idx) =
      mixedContraction T 2 x y) ∧
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![x, y, x, y] idx) =
      mixedContraction T 2 x y) ∧
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![x, y, y, x] idx) =
      mixedContraction T 2 x y) ∧
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![y, x, x, y] idx) =
      mixedContraction T 2 x y) ∧
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![y, x, y, x] idx) =
      mixedContraction T 2 x y) ∧
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![y, y, x, x] idx) =
      mixedContraction T 2 x y) ∧
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![x, y, y, y] idx) =
      mixedContraction T 1 x y) ∧
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![y, x, y, y] idx) =
      mixedContraction T 1 x y) ∧
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![y, y, x, y] idx) =
      mixedContraction T 1 x y) ∧
    ((∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![y, y, y, x] idx) =
      mixedContraction T 1 x y) := by
  have h3 : (∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![x, x, x, y] idx) =
      mixedContraction T 3 x y := by
    simp only [mixedContraction_def, Matrix.outerProd_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ by congr 1
  have h2 : (∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![x, x, y, y] idx) =
      mixedContraction T 2 x y := by
    simp only [mixedContraction_def, Matrix.outerProd_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ by congr 1
  have h1 : (∑ idx : Fin 4 → Fin n, T idx * Matrix.outerProd ![x, y, y, y] idx) =
      mixedContraction T 1 x y := by
    simp only [mixedContraction_def, Matrix.outerProd_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ by congr 1
  refine ⟨h3, ?_, ?_, ?_, h2, ?_, ?_, ?_, ?_, ?_, h1, ?_, ?_, ?_⟩
  · rw [show ![x, x, y, x] = ![x, x, x, y] ∘ ![0, 1, 3, 2] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, x, x, y] ![0, 1, 3, 2] (by decide)).trans h3
  · rw [show ![x, y, x, x] = ![x, x, x, y] ∘ ![0, 3, 1, 2] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, x, x, y] ![0, 3, 1, 2] (by decide)).trans h3
  · rw [show ![y, x, x, x] = ![x, x, x, y] ∘ ![3, 0, 1, 2] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, x, x, y] ![3, 0, 1, 2] (by decide)).trans h3
  · rw [show ![x, y, x, y] = ![x, x, y, y] ∘ ![0, 2, 1, 3] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, x, y, y] ![0, 2, 1, 3] (by decide)).trans h2
  · rw [show ![x, y, y, x] = ![x, x, y, y] ∘ ![0, 2, 3, 1] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, x, y, y] ![0, 2, 3, 1] (by decide)).trans h2
  · rw [show ![y, x, x, y] = ![x, x, y, y] ∘ ![2, 0, 1, 3] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, x, y, y] ![2, 0, 1, 3] (by decide)).trans h2
  · rw [show ![y, x, y, x] = ![x, x, y, y] ∘ ![2, 0, 3, 1] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, x, y, y] ![2, 0, 3, 1] (by decide)).trans h2
  · rw [show ![y, y, x, x] = ![x, x, y, y] ∘ ![2, 3, 0, 1] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, x, y, y] ![2, 3, 0, 1] (by decide)).trans h2
  · rw [show ![y, x, y, y] = ![x, y, y, y] ∘ ![1, 0, 2, 3] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, y, y, y] ![1, 0, 2, 3] (by decide)).trans h1
  · rw [show ![y, y, x, y] = ![x, y, y, y] ∘ ![1, 2, 0, 3] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, y, y, y] ![1, 2, 0, 3] (by decide)).trans h1
  · rw [show ![y, y, y, x] = ![x, y, y, y] ∘ ![1, 2, 3, 0] by ext k; fin_cases k <;> rfl]
    exact (isSymmetric_sum_outerProd_perm hT ![x, y, y, y] ![1, 2, 3, 0] (by decide)).trans h1

/-- Section 3 polarization identity (`main.tex:206-207`) for a 4th-order symmetric tensor `T`. -/
theorem homogForm_add_smul_four {n : ℕ} {R : Type*} [CommRing R] {T : CubicTensor 4 n R}
    (hT : T.IsSymmetric) (α β : R) (x y : Fin n → R) :
    T.homogForm (α • x + β • y) =
      α ^ 4 * T.homogForm x +
      4 * α ^ 3 * β * mixedContraction T 3 x y +
      6 * α ^ 2 * β ^ 2 * mixedContraction T 2 x y +
      4 * α * β ^ 3 * mixedContraction T 1 x y +
      β ^ 4 * T.homogForm y := by
  have h1 : T.homogForm (α • x + β • y) =
      ∑ idx : Fin 4 → Fin n, T idx * symOuterPow 4 (α • x + β • y) idx := by
    simp [homogForm_def, symOuterPow_apply]
  rw [h1]
  simp only [symOuterPow_four_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  simp_rw [mul_left_comm (T _), ← Finset.mul_sum]
  have ⟨hx3y, hxxxy, hxyxx, hyxxx, hx2y2, hxyxy, hxyyx, hyxxy, hyxyx, hyyxx, hxy3, hyxyy, hyyxy,
    hyyyx⟩ := sum_outerProd_4_to_mixed hT x y
  have hx4 : (∑ idx : Fin 4 → Fin n, T idx * symOuterPow 4 x idx) = T.homogForm x := by
    simp [homogForm_def, symOuterPow_apply]
  have hy4 : (∑ idx : Fin 4 → Fin n, T idx * symOuterPow 4 y idx) = T.homogForm y := by
    simp [homogForm_def, symOuterPow_apply]
  rw [hx4, hy4, hx3y, hxxxy, hxyxx, hyxxx, hx2y2, hxyxy, hxyyx, hyxxy, hyxyx, hyyxx, hxy3,
    hyxyy, hyyxy, hyyyx]
  ring

/-- Section 3 polarization identity (`main.tex:208-209`, repaired leading exponent `\alpha^3`)
for a 3rd-order symmetric tensor `A`. -/
theorem homogForm_add_smul_three {n : ℕ} {R : Type*} [CommRing R] {A : CubicTensor 3 n R}
    (hA : A.IsSymmetric) (α β : R) (x y : Fin n → R) :
    A.homogForm (α • x + β • y) =
      α ^ 3 * A.homogForm x +
      3 * α ^ 2 * β * mixedContraction A 2 x y +
      3 * α * β ^ 2 * mixedContraction A 1 x y +
      β ^ 3 * A.homogForm y := by
  have h1 : A.homogForm (α • x + β • y) =
      ∑ idx : Fin 3 → Fin n, A idx * symOuterPow 3 (α • x + β • y) idx := by
    simp [homogForm_def, symOuterPow_apply]
  rw [h1]
  simp only [symOuterPow_three_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  simp_rw [mul_left_comm (A _), ← Finset.mul_sum]
  have ⟨hxxy, hxyx, hyxx, hxyy, hyxy, hyyx⟩ := sum_outerProd_3_to_mixed hA x y
  have hx3 : (∑ idx : Fin 3 → Fin n, A idx * symOuterPow 3 x idx) = A.homogForm x := by
    simp [homogForm_def, symOuterPow_apply]
  have hy3 : (∑ idx : Fin 3 → Fin n, A idx * symOuterPow 3 y idx) = A.homogForm y := by
    simp [homogForm_def, symOuterPow_apply]
  rw [hx3, hy3, hxxy, hxyx, hyxx, hxyy, hyxy, hyyx]
  ring

/-- Counterexample refuting the coefficient `3 \alpha \beta^3` at `main.tex:203` in dimension
`n = 1` (where `x \otimes y^{\otimes 3}` equals `y \otimes x \otimes y^{\otimes 2}`), taking
`\alpha = 2`, `\beta = 1`, `x = y = ![1]`. -/
theorem section3_four_coeff_counterexample :
    ∃ (α β : ℝ) (x y : Fin 1 → ℝ),
      symOuterPow 4 (α • x + β • y) ≠
        α ^ 4 • symOuterPow 4 x +
        (4 * α ^ 3 * β) • Matrix.outerProd ![x, x, x, y] +
        (6 * α ^ 2 * β ^ 2) • Matrix.outerProd ![x, x, y, y] +
        (3 * α * β ^ 3) • Matrix.outerProd ![x, y, y, y] +
        β ^ 4 • symOuterPow 4 y := by
  refine ⟨2, 1, ![1], ![1], fun h ↦ ?_⟩
  have h0 := congrFun h 0
  simp only [symOuterPow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_four,
    Matrix.outerProd_apply, Matrix.cons_val_zero, Matrix.cons_val_fin_one] at h0
  norm_num at h0

/-- Counterexample refuting the leading term `\alpha^4 \mathcal{A} x^3` at `main.tex:208`
(repaired to `\alpha^3`), taking `A = allOne 3 1`, `\alpha = 2`, `\beta = 1`, `x = y = ![1]`. -/
theorem section3_three_coeff_counterexample :
    ∃ (A : CubicTensor 3 1 ℝ) (_hA : A.IsSymmetric) (α β : ℝ) (x y : Fin 1 → ℝ),
      A.homogForm (α • x + β • y) ≠
        α ^ 4 * A.homogForm x +
        3 * α ^ 2 * β * mixedContraction A 2 x y +
        3 * α * β ^ 2 * mixedContraction A 1 x y +
        β ^ 3 * A.homogForm y := by
  refine ⟨fun _ ↦ 1, fun _ _ ↦ rfl, 2, 1, ![1], ![1], fun h ↦ ?_⟩
  simp only [homogForm_def, mixedContraction_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at h
  norm_num at h

end InnerOuterProducts

end Papers.arxiv_2409_01747
