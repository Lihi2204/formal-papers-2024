module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Ahmadi, Grigoriy Blekherman, Pablo
   A. Parrilo, "Convex Ternary Quartics Are SOS-Convex", arXiv:2404.14440,
   https://arxiv.org/abs/2404.14440, DOI: https://doi.org/10.1137/24m1655834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.HessianForm

import Mathlib.Tactic.FinCases

/-!
# Three Families of Biquadratic Forms, Hessian Symmetry, and Choi's Counterexample

This module formalizes the first part of Section 2 of Amir Ali Ahmadi, Grigoriy Blekherman, and
Pablo A. Parrilo, *Convex Ternary Quartics Are SOS-Convex* (`arXiv:2404.14440`,
`ternary_quartics_sosconvex.tex`), strictly inside
`namespace Papers.arxiv_2404_14440` under standard Lean axioms:

1. **Three types of biquadratic forms**: general-$n$
   and ternary (`n = 3`) real dimension formulas (`36`, `21`, `15`) for
   `biquadraticSubmodule`, `symBiquadraticSubmodule`, and `hessianQuarticSubmodule`, the
   inclusion `hessianQuarticSubmodule ≤ symBiquadraticSubmodule`, factor-swap symmetry of
   Hessian biquadratic forms, and Euler recovery
   `(12⁻¹ : ℝ) • diagonalRestrictAlgHom σ ℝ (hessianForm p) = p`.
2. **Bilinear Segre expansion**: exact coordinate expansion of `(1, 1)`-bihomogeneous forms
   (`eq_sum_segreExponent_of_isBihomogeneous_one_one`).
3. **Choi biquadratic form**: the polynomial matrix `choiMatrix`
   and biquadratic form `choiBiquadratic`, global nonnegativity via an explicit Schur-complement
   sum-of-squares identity, failure of mixed third partial commutativity
   (`pderiv 2 (choiMatrix 0 0) ≠ pderiv 0 (choiMatrix 0 2)`), failure of `(x, y)`-symmetry
   (hence non-membership in `hessianQuarticSubmodule (Fin 3) ℝ`), and failure of SOS and
   `(1, 1)`-bidegree SOS representability.

## Main declarations

- `Papers.arxiv_2404_14440.finrank_biquadraticSubmodule_real`,
  `Papers.arxiv_2404_14440.finrank_symBiquadraticSubmodule_real`,
  `Papers.arxiv_2404_14440.finrank_hessianQuarticSubmodule_real`,
  `Papers.arxiv_2404_14440.finrank_biquadraticSubmodule_fin_three_real`,
  `Papers.arxiv_2404_14440.finrank_symBiquadraticSubmodule_fin_three_real`,
  `Papers.arxiv_2404_14440.finrank_hessianQuarticSubmodule_fin_three_real`,
  `Papers.arxiv_2404_14440.hessianQuarticSubmodule_fin_three_le_symBiquadraticSubmodule`,
  `Papers.arxiv_2404_14440.factorSwapAlgEquiv_hessianForm_quartic`,
  `Papers.arxiv_2404_14440.factorSwapAlgEquiv_hessianForm_fin_three`,
  `Papers.arxiv_2404_14440.euler_hessian_recovery_quartic`,
  `Papers.arxiv_2404_14440.euler_hessian_recovery`.
- `Papers.arxiv_2404_14440.eq_sum_segreExponent_of_isBihomogeneous_one_one`.
- `Papers.arxiv_2404_14440.choiMatrix`,
  `Papers.arxiv_2404_14440.choiMatrix_third_pderiv_ne`,
  `Papers.arxiv_2404_14440.choiBiquadratic`,
  `Papers.arxiv_2404_14440.isBiquadratic_choiBiquadratic`,
  `Papers.arxiv_2404_14440.eval_choiBiquadratic_nonneg`,
  `Papers.arxiv_2404_14440.not_isSymBiquadratic_choiBiquadratic`,
  `Papers.arxiv_2404_14440.choiBiquadratic_not_mem_hessianQuarticSubmodule`,
  `Papers.arxiv_2404_14440.not_isBidegreeSOS_choiBiquadratic`,
  `Papers.arxiv_2404_14440.not_isSumSq_choiBiquadratic`.

## Source correspondence

Corresponds to Section 2 (`ternary_quartics_sosconvex.tex`,
lines 321–452):
- `\label{eq:choi.matrix}` (lines 364–376): `choiMatrix`, `choiMatrix_third_pderiv_ne`,
  `choiBiquadratic`, `isBiquadratic_choiBiquadratic`, `eval_choiBiquadratic_nonneg`,
  `not_isSymBiquadratic_choiBiquadratic`, `choiBiquadratic_not_mem_hessianQuarticSubmodule`,
  `not_isBidegreeSOS_choiBiquadratic`, `not_isSumSq_choiBiquadratic`.
- `\label{def:3.types.of.biquadratics}` (lines 382–393, 439–441):
  `finrank_biquadraticSubmodule_real`, `finrank_symBiquadraticSubmodule_real`,
  `finrank_hessianQuarticSubmodule_real`, `finrank_biquadraticSubmodule_fin_three_real`,
  `finrank_symBiquadraticSubmodule_fin_three_real`,
  `finrank_hessianQuarticSubmodule_fin_three_real`,
  `hessianQuarticSubmodule_fin_three_le_symBiquadraticSubmodule`.
- `\label{eq:Euler.Hessian}` (lines 393–396): `euler_hessian_recovery_quartic`,
  `euler_hessian_recovery`.
- `\label{lem:Hessian.biqauad.sym}` (lines 403–412): `factorSwapAlgEquiv_hessianForm_quartic`,
  `factorSwapAlgEquiv_hessianForm_fin_three`.

## Formalization Notes

None (the degree-`d` footnote on line 393 divides by `d(d - 1)` and is documented in
`README.md#formalization-notes` together with the degree-`1` corollary sharpness check).
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

namespace Papers.arxiv_2404_14440

/-! ### Part 1: Three types of biquadratic forms, Hessian symmetry, and Euler recovery -/

section ThreeTypes

/-- The space of real `n`-ary biquadratic forms has dimension `((n + 1).choose 2) ^ 2`. -/
theorem finrank_biquadraticSubmodule_real (n : ℕ) :
    Module.finrank ℝ (biquadraticSubmodule (Fin n) (Fin n) ℝ) = ((n + 1).choose 2) ^ 2 := by
  rw [finrank_biquadraticSubmodule, Fintype.card_fin, sq]

/-- The space of real symmetric `n`-ary biquadratic forms has dimension
`((n + 1).choose 2 + 1).choose 2` (equivalently `1/2 C(n+1,2)^2 + 1/2 C(n+1,2)`). -/
theorem finrank_symBiquadraticSubmodule_real (n : ℕ) :
    Module.finrank ℝ (symBiquadraticSubmodule (Fin n) ℝ) =
      (((n + 1).choose 2) + 1).choose 2 := by
  rw [finrank_symBihomogeneousSubmodule, Fintype.card_fin,
    Nat.multichoose_eq, show n + 2 - 1 = n + 1 by omega]

/-- The space of real `n`-ary Hessian biquadratic forms has dimension `(n + 3).choose 4`. -/
theorem finrank_hessianQuarticSubmodule_real (n : ℕ) :
    Module.finrank ℝ (hessianQuarticSubmodule (Fin n) ℝ) = (n + 3).choose 4 := by
  rw [finrank_hessianQuarticSubmodule ℝ (by norm_num), Fintype.card_fin]

/-- The space of real ternary biquadratic forms has dimension `36`. -/
theorem finrank_biquadraticSubmodule_fin_three_real :
    Module.finrank ℝ (biquadraticSubmodule (Fin 3) (Fin 3) ℝ) = 36 :=
  finrank_biquadraticSubmodule_fin_three ℝ

/-- The space of real symmetric ternary biquadratic forms has dimension `21`. -/
theorem finrank_symBiquadraticSubmodule_fin_three_real :
    Module.finrank ℝ (symBiquadraticSubmodule (Fin 3) ℝ) = 21 :=
  finrank_symBiquadraticSubmodule_fin_three ℝ

/-- The space of Hessian biquadratic forms of real ternary quartics has dimension `15`. -/
theorem finrank_hessianQuarticSubmodule_fin_three_real :
    Module.finrank ℝ (hessianQuarticSubmodule (Fin 3) ℝ) = 15 :=
  finrank_hessianQuarticSubmodule_fin_three ℝ (by norm_num)

/-- Every ternary quartic Hessian biquadratic form is symmetric in `(x, y)`. -/
theorem hessianQuarticSubmodule_fin_three_le_symBiquadraticSubmodule :
    hessianQuarticSubmodule (Fin 3) ℝ ≤ symBiquadraticSubmodule (Fin 3) ℝ :=
  hessianQuarticSubmodule_le_symBiquadraticSubmodule

/-- **Lemma `lem:Hessian.biqauad.sym`**: the Hessian biquadratic form of any `n`-ary real
quartic form is symmetric in `(x, y)`. -/
theorem factorSwapAlgEquiv_hessianForm_quartic {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous 4) :
    factorSwapAlgEquiv σ ℝ (hessianForm p) = hessianForm p :=
  (hessianForm_mem_symBiquadraticSubmodule hp).2

/-- The Hessian form of any ternary quartic is invariant under swapping `x` and `y`. -/
theorem factorSwapAlgEquiv_hessianForm_fin_three {p : MvPolynomial (Fin 3) ℝ}
    (hp : p.IsHomogeneous 4) :
    factorSwapAlgEquiv (Fin 3) ℝ (hessianForm p) = hessianForm p :=
  factorSwapAlgEquiv_hessianForm_quartic hp

/-- **Euler's recovery formula**: for any `n`-ary real quartic form
`p`, `(1 / 12) * h_p(x, x) = p(x)`. -/
theorem euler_hessian_recovery_quartic {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous 4) :
    (12⁻¹ : ℝ) • diagonalRestrictAlgHom σ ℝ (hessianForm p) = p := by
  rw [diagonalRestrictAlgHom_hessianForm hp, ← Nat.cast_smul_eq_nsmul ℝ]
  have h12 : ((4 * (4 - 1) : ℕ) : ℝ) = (12 : ℝ) := by norm_num
  rw [h12, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Euler's recovery formula for ternary quartics: `(1 / 12) * h_p(x, x) = p(x)`. -/
theorem euler_hessian_recovery {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous 4) :
    (12⁻¹ : ℝ) • diagonalRestrictAlgHom (Fin 3) ℝ (hessianForm p) = p :=
  euler_hessian_recovery_quartic hp

end ThreeTypes

/-! ### Part 2: `(1, 1)`-bihomogeneous Segre expansion and Choi biquadratic form -/

section SegreExpansion

private lemma isBihomogeneous_rename_inl {σ ρ : Type*} {d : ℕ} {q : MvPolynomial σ ℝ}
    (hq : q.IsHomogeneous d) :
    IsBihomogeneous (ρ := ρ) d 0 (q.rename Sum.inl) := by
  induction hq using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isBihomogeneous_zero d 0
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
  | monomial e r he =>
    rw [rename_monomial]
    have h := isBihomogeneous_monomial (σ := σ) (ρ := ρ) (e.mapDomain Sum.inl) r
    have hl : degLeft (e.mapDomain (Sum.inl : σ → σ ⊕ ρ)) = d := by
      rw [degLeft_def, Finsupp.sum_mapDomain_index
        (fun a ↦ by rcases a with _ | _ <;> simp)
        (fun a _ _ ↦ by rcases a with _ | _ <;> simp)]
      simpa [Finsupp.weight_apply] using he
    have hr : degRight (e.mapDomain (Sum.inl : σ → σ ⊕ ρ)) = 0 := by
      rw [degRight_def, Finsupp.sum_mapDomain_index
        (fun a ↦ by rcases a with _ | _ <;> simp)
        (fun a _ _ ↦ by rcases a with _ | _ <;> simp)]
      simp
    rwa [hl, hr] at h

private lemma exists_unique_eq_single_of_sum_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (hf : ∑ i : α, f i = 1) :
    ∃ i₀ : α, ∀ i : α, f i = if i = i₀ then 1 else 0 := by
  have hne : ∃ i₀ : α, f i₀ ≠ 0 := by
    by_contra hall; simp only [not_exists, ne_eq, not_not] at hall; simp [hall] at hf
  obtain ⟨i₀, hi₀⟩ := hne
  have hle : f i₀ ≤ 1 := by
    rw [← hf]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  have hi1 : f i₀ = 1 := by omega
  have hsum_erase : f i₀ + ∑ j ∈ Finset.univ.erase i₀, f j = 1 := by
    rw [Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀), hf]
  have herase0 : ∑ j ∈ Finset.univ.erase i₀, f j = 0 := by omega
  refine ⟨i₀, fun i ↦ ?_⟩
  by_cases hi : i = i₀
  · subst hi; simp [hi1]
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero_iff.mp herase0 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

private lemma segreExponent_inj {σ ρ : Type*} :
    Function.Injective (segreExponent : σ × ρ → σ ⊕ ρ →₀ ℕ) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  classical
  have hi : i₁ = i₂ := by
    have h1 := DFunLike.congr_fun h (Sum.inl i₁)
    simp only [segreExponent_def, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero] at h1
    split_ifs at h1 with heq; exact heq.symm
  have hj : j₁ = j₂ := by
    have h2 := DFunLike.congr_fun h (Sum.inr j₁)
    simp only [segreExponent_def, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      reduceCtorEq, Sum.inr.injEq, ↓reduceIte, zero_add] at h2
    split_ifs at h2 with heq; exact heq.symm
  exact Prod.ext hi hj

/-- Every `(1, 1)`-bihomogeneous polynomial expands uniquely in the bilinear Segre basis
`X (Sum.inl i) * X (Sum.inr j)`. -/
theorem eq_sum_segreExponent_of_isBihomogeneous_one_one {σ ρ R : Type*}
    [Fintype σ] [Fintype ρ] [CommSemiring R] {g : MvPolynomial (σ ⊕ ρ) R}
    (hg : IsBihomogeneous 1 1 g) :
    g = ∑ i : σ, ∑ j : ρ,
      C (g.coeff (segreExponent (i, j))) * X (Sum.inl i) * X (Sum.inr j) := by
  classical
  have hterm : ∀ i : σ, ∀ j : ρ,
      C (g.coeff (segreExponent (i, j))) * X (Sum.inl i) * X (Sum.inr j) =
        monomial (segreExponent (i, j)) (g.coeff (segreExponent (i, j))) := fun i j ↦ by
    rw [mul_assoc, ← segreGen_def, segreGen_eq_monomial, C_mul_monomial, mul_one]
  simp_rw [hterm]
  ext e
  rw [coeff_sum]
  simp_rw [coeff_sum, coeff_monomial]
  by_cases he : degLeft e = 1 ∧ degRight e = 1
  · have hl : ∑ i : σ, e (Sum.inl i) = 1 := by simpa [degLeft_eq_sum] using he.1
    have hr : ∑ j : ρ, e (Sum.inr j) = 1 := by simpa [degRight_eq_sum] using he.2
    obtain ⟨i₀, hi₀⟩ := exists_unique_eq_single_of_sum_eq_one _ hl
    obtain ⟨j₀, hj₀⟩ := exists_unique_eq_single_of_sum_eq_one _ hr
    have he_eq : e = segreExponent (i₀, j₀) := by
      ext (i | j)
      · simp [segreExponent_def, hi₀ i, Finsupp.single_apply, eq_comm]
      · simp [segreExponent_def, hj₀ j, Finsupp.single_apply, eq_comm]
    subst he_eq
    have hsum : ∀ i : σ,
        (∑ j : ρ, if segreExponent (i, j) = segreExponent (i₀, j₀) then
          g.coeff (segreExponent (i, j)) else 0) =
        if i = i₀ then g.coeff (segreExponent (i₀, j₀)) else 0 := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte]
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj
          simp [show segreExponent (i, j) ≠ segreExponent (i, j₀) from
            fun h ↦ hj (Prod.ext_iff.mp (segreExponent_inj h)).2]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [show segreExponent (i, j) ≠ segreExponent (i₀, j₀) from
          fun h ↦ hi (Prod.ext_iff.mp (segreExponent_inj h)).1]
    simp [hsum]
  · have hg0 : g.coeff e = 0 := by
      by_contra hne; exact he (isBihomogeneous_iff_degLeft_degRight.mp hg hne)
    rw [hg0]; symm
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : segreExponent (i, j) ≠ e := fun h ↦ by
      apply he; rw [← h]; exact ⟨degLeft_segreExponent (i, j), degRight_segreExponent (i, j)⟩
    simp [hne]

end SegreExpansion

section ChoiBiquadratic

/-- Choi's `3 × 3` positive semidefinite polynomial matrix, which fails symmetry of Hessian forms
and fails to admit a sum-of-squares factorization. -/
noncomputable def choiMatrix : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => X 0 ^ 2 + 2 * X 1 ^ 2 | 0, 1 => -(X 0 * X 1) | 0, 2 => -(X 0 * X 2)
    | 1, 0 => -(X 0 * X 1) | 1, 1 => X 1 ^ 2 + 2 * X 2 ^ 2 | 1, 2 => -(X 1 * X 2)
    | 2, 0 => -(X 0 * X 2) | 2, 1 => -(X 1 * X 2) | 2, 2 => X 2 ^ 2 + 2 * X 0 ^ 2

/-- Definitional formula for `Papers.arxiv_2404_14440.choiMatrix`. -/
theorem choiMatrix_def :
    choiMatrix = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => X 0 ^ 2 + 2 * X 1 ^ 2 | 0, 1 => -(X 0 * X 1) | 0, 2 => -(X 0 * X 2)
      | 1, 0 => -(X 0 * X 1) | 1, 1 => X 1 ^ 2 + 2 * X 2 ^ 2 | 1, 2 => -(X 1 * X 2)
      | 2, 0 => -(X 0 * X 2) | 2, 1 => -(X 1 * X 2) | 2, 2 => X 2 ^ 2 + 2 * X 0 ^ 2 := rfl

/-- Entry `(i, j)` of `Papers.arxiv_2404_14440.choiMatrix`. -/
@[simp, grind =]
lemma choiMatrix_apply (i j : Fin 3) :
    choiMatrix i j = match i, j with
      | 0, 0 => X 0 ^ 2 + 2 * X 1 ^ 2 | 0, 1 => -(X 0 * X 1) | 0, 2 => -(X 0 * X 2)
      | 1, 0 => -(X 0 * X 1) | 1, 1 => X 1 ^ 2 + 2 * X 2 ^ 2 | 1, 2 => -(X 1 * X 2)
      | 2, 0 => -(X 0 * X 2) | 2, 1 => -(X 1 * X 2) | 2, 2 => X 2 ^ 2 + 2 * X 0 ^ 2 := rfl

/-- Explicit third-derivative obstruction showing `choiMatrix` is not a valid Hessian matrix:
`∂/∂x₂ (C 0 0) = 0 ≠ -X 2 = ∂/∂x₀ (C 0 2)`. -/
theorem choiMatrix_third_pderiv_ne :
    pderiv (2 : Fin 3) (choiMatrix 0 0) ≠ pderiv (0 : Fin 3) (choiMatrix 0 2) := by
  have h1 : pderiv (2 : Fin 3) (choiMatrix 0 0) = 0 := by
    simp [pderiv_X, show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from rfl]
  have h2 : pderiv (0 : Fin 3) (choiMatrix 0 2) = -(X 2 : MvPolynomial (Fin 3) ℝ) := by
    simp [pderiv_X]
  rw [h1, h2]
  intro heq
  have hev := congrArg (eval ![0, 0, 1]) heq
  simp at hev

/-- Choi's ternary biquadratic form `yᵀ C(x) y` associated with `choiMatrix`. -/
noncomputable def choiBiquadratic : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (choiMatrix i j).rename Sum.inl * X (Sum.inr i) * X (Sum.inr j)

/-- Definitional formula for `Papers.arxiv_2404_14440.choiBiquadratic`. -/
theorem choiBiquadratic_def :
    choiBiquadratic =
      ∑ i : Fin 3, ∑ j : Fin 3, (choiMatrix i j).rename Sum.inl * X (Sum.inr i) * X (Sum.inr j) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2404_14440.choiBiquadratic`. -/
@[simp, grind =]
theorem eval_choiBiquadratic (x y : Fin 3 → ℝ) :
    eval (Sum.elim x y) choiBiquadratic =
      (x 0 ^ 2 + 2 * x 1 ^ 2) * y 0 ^ 2 + (x 1 ^ 2 + 2 * x 2 ^ 2) * y 1 ^ 2 +
        (x 2 ^ 2 + 2 * x 0 ^ 2) * y 2 ^ 2 -
        2 * x 0 * x 1 * y 0 * y 1 - 2 * x 0 * x 2 * y 0 * y 2 - 2 * x 1 * x 2 * y 1 * y 2 := by
  rw [choiBiquadratic_def]
  simp only [Fin.sum_univ_three, map_add, map_neg, map_mul, map_pow,
    map_ofNat, eval_rename, eval_X, Sum.elim_inr, choiMatrix_apply]
  change (x 0 ^ 2 + 2 * x 1 ^ 2) * y 0 * y 0 + (-(x 0 * x 1)) * y 0 * y 1 +
      (-(x 0 * x 2)) * y 0 * y 2 +
    ((-(x 0 * x 1)) * y 1 * y 0 + (x 1 ^ 2 + 2 * x 2 ^ 2) * y 1 * y 1 +
      (-(x 1 * x 2)) * y 1 * y 2) +
    ((-(x 0 * x 2)) * y 2 * y 0 + (-(x 1 * x 2)) * y 2 * y 1 +
      (x 2 ^ 2 + 2 * x 0 ^ 2) * y 2 * y 2) = _
  ring

private lemma isHomogeneous_choiMatrix (i j : Fin 3) : (choiMatrix i j).IsHomogeneous 2 := by
  have hdiag : ∀ a b : Fin 3, ((X a : MvPolynomial (Fin 3) ℝ) ^ 2 + 2 * X b ^ 2).IsHomogeneous 2 :=
    fun a b ↦ (MvPolynomial.isHomogeneous_X_pow a 2).add
      (by simpa only [map_ofNat] using MvPolynomial.isHomogeneous_C_mul_X_pow (2 : ℝ) b 2)
  have hoff : ∀ a b : Fin 3, (-(X a * X b : MvPolynomial (Fin 3) ℝ)).IsHomogeneous 2 :=
    fun a b ↦ ((isHomogeneous_X ℝ a).mul (isHomogeneous_X ℝ b)).neg
  fin_cases i <;> fin_cases j <;> simp only [choiMatrix_apply] <;>
    first
    | exact hdiag 0 1 | exact hdiag 1 2 | exact hdiag 2 0
    | exact hoff 0 1 | exact hoff 0 2 | exact hoff 1 2

/-- `choiBiquadratic` is a `(2, 2)`-bihomogeneous (biquadratic) form. -/
theorem isBiquadratic_choiBiquadratic : IsBiquadratic choiBiquadratic := by
  rw [isBiquadratic_iff, choiBiquadratic_def]
  refine IsBihomogeneous.sum _ _ fun i _ ↦ IsBihomogeneous.sum _ _ fun j _ ↦ ?_
  simpa using ((isBihomogeneous_rename_inl (isHomogeneous_choiMatrix i j)).mul
    (isBihomogeneous_X_inr i)).mul (isBihomogeneous_X_inr j)

/-- `choiBiquadratic` is globally nonnegative on `ℝ³ × ℝ³`. -/
theorem eval_choiBiquadratic_nonneg (x y : Fin 3 → ℝ) :
    0 ≤ eval (Sum.elim x y) choiBiquadratic := by
  rw [eval_choiBiquadratic]
  set a : ℝ := x 0 ^ 2 + 2 * x 1 ^ 2
  set d₂ : ℝ := 2 * x 1 ^ 4 + 2 * x 0 ^ 2 * x 2 ^ 2 + 4 * x 1 ^ 2 * x 2 ^ 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hd₂ : 0 ≤ d₂ := by dsimp [d₂]; positivity
  by_cases ha0 : a = 0
  · have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    rw [hx0, hx1]
    nlinarith [sq_nonneg (x 2 * y 1), sq_nonneg (x 2 * y 2)]
  · by_cases hd0 : d₂ = 0
    · have hx1 : x 1 = 0 := by
        have h4 : (x 1 ^ 2) ^ 2 = 0 := by
          nlinarith [sq_nonneg (x 1 ^ 2), sq_nonneg (x 0 * x 2), sq_nonneg (x 1 * x 2)]
        exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp h4)
      have hx02 : x 0 * x 2 = 0 := by
        nlinarith [sq_nonneg (x 1 ^ 2), sq_nonneg (x 0 * x 2), sq_nonneg (x 1 * x 2)]
      dsimp [a]
      rw [hx1]
      have hrew : (x 0 ^ 2 + 2 * 0 ^ 2) * y 0 ^ 2 + (0 ^ 2 + 2 * x 2 ^ 2) * y 1 ^ 2 +
          (x 2 ^ 2 + 2 * x 0 ^ 2) * y 2 ^ 2 -
          2 * x 0 * 0 * y 0 * y 1 - 2 * x 0 * x 2 * y 0 * y 2 - 2 * 0 * x 2 * y 1 * y 2 =
          (x 0 * y 0) ^ 2 + 2 * (x 2 * y 1) ^ 2 + (x 2 ^ 2 + 2 * x 0 ^ 2) * y 2 ^ 2 -
            2 * (x 0 * x 2) * y 0 * y 2 := by ring
      rw [hrew, hx02]
      nlinarith [sq_nonneg (x 0 * y 0), sq_nonneg (x 2 * y 1), sq_nonneg (x 2 * y 2),
        sq_nonneg (x 0 * y 2)]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hd_pos : 0 < d₂ := lt_of_le_of_ne hd₂ (Ne.symm hd0)
      set detC : ℝ := 4 * (x 0 ^ 4 * x 2 ^ 2 + x 1 ^ 4 * x 0 ^ 2 +
        x 2 ^ 4 * x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2)
      have hid : a * d₂ * ((x 0 ^ 2 + 2 * x 1 ^ 2) * y 0 ^ 2 +
          (x 1 ^ 2 + 2 * x 2 ^ 2) * y 1 ^ 2 + (x 2 ^ 2 + 2 * x 0 ^ 2) * y 2 ^ 2 -
          2 * x 0 * x 1 * y 0 * y 1 - 2 * x 0 * x 2 * y 0 * y 2 -
          2 * x 1 * x 2 * y 1 * y 2) =
          d₂ * (a * y 0 - x 0 * x 1 * y 1 - x 0 * x 2 * y 2) ^ 2 +
          (d₂ * y 1 + (-a * x 1 * x 2 - x 0 ^ 2 * x 1 * x 2) * y 2) ^ 2 +
          a * detC * y 2 ^ 2 := by
        dsimp [a, d₂, detC]
        ring
      have hdet : 0 ≤ detC := by dsimp [detC]; positivity
      have hrhs : 0 ≤ d₂ * (a * y 0 - x 0 * x 1 * y 1 - x 0 * x 2 * y 2) ^ 2 +
          (d₂ * y 1 + (-a * x 1 * x 2 - x 0 ^ 2 * x 1 * x 2) * y 2) ^ 2 +
          a * detC * y 2 ^ 2 := by positivity
      rw [← hid] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs (mul_pos ha_pos hd_pos)

/-- `choiBiquadratic` is not symmetric under swapping `x` and `y`. -/
theorem not_isSymBiquadratic_choiBiquadratic : ¬ IsSymBiquadratic choiBiquadratic := by
  intro h
  have hswap : factorSwapAlgEquiv (Fin 3) ℝ choiBiquadratic = choiBiquadratic :=
    (isSymBihomogeneous_iff 2 choiBiquadratic).mp h |>.2
  have hev := congrArg (eval (Sum.elim ![1, 0, 0] ![0, 1, 0])) hswap
  rw [eval_factorSwapAlgEquiv, eval_choiBiquadratic, eval_choiBiquadratic] at hev
  norm_num at hev

/-- `choiBiquadratic` does not lie in the Hessian quartic subspace. -/
theorem choiBiquadratic_not_mem_hessianQuarticSubmodule :
    choiBiquadratic ∉ hessianQuarticSubmodule (Fin 3) ℝ := fun hmem ↦
  not_isSymBiquadratic_choiBiquadratic
    ((mem_symBihomogeneousSubmodule_iff 2 choiBiquadratic).mp
      (hessianQuarticSubmodule_fin_three_le_symBiquadraticSubmodule hmem))

private lemma sum_sq_eq_zero_forall {r : ℕ} {f : Fin r → ℝ} (h : ∑ k : Fin r, f k ^ 2 = 0) :
    ∀ k : Fin r, f k = 0 := fun k ↦
  sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (f i)).mp h k (Finset.mem_univ k))

private lemma sum_sq_cancel_of_pair {r : ℕ} {u v w : Fin r → ℝ}
    (h1 : ∑ k : Fin r, (u k + v k + w k) ^ 2 = 2)
    (h2 : ∑ k : Fin r, (-u k - v k + w k) ^ 2 = 2)
    (h3 : ∑ k : Fin r, w k ^ 2 = 2) :
    ∀ k : Fin r, u k + v k = 0 := by
  have h0 : ∑ k : Fin r, (Real.sqrt 2 * (u k + v k)) ^ 2 = 0 := by
    have heq : ∀ k : Fin r, (Real.sqrt 2 * (u k + v k)) ^ 2 =
        (u k + v k + w k) ^ 2 + (-u k - v k + w k) ^ 2 - 2 * w k ^ 2 := fun k ↦ by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3]
    norm_num
  intro k
  have hk := sum_sq_eq_zero_forall h0 k
  exact (mul_eq_zero.mp hk).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))

private lemma choi_cancel_pair {r : ℕ} {c : Fin r → Fin 3 → Fin 3 → ℝ}
    (hev_sum : ∀ x y : Fin 3 → ℝ, eval (Sum.elim x y) choiBiquadratic =
      ∑ k : Fin r, (∑ i : Fin 3, ∑ j : Fin 3, c k i j * x i * y j) ^ 2)
    {i j : Fin 3} (hzero : ∀ k : Fin r, c k i j = 0)
    (hp1 : eval (Sum.elim (Pi.single i 1 + Pi.single j 1)
      (Pi.single i 1 + Pi.single j 1)) choiBiquadratic = 2)
    (hp2 : eval (Sum.elim (-Pi.single i 1 + Pi.single j 1)
      (Pi.single i 1 - Pi.single j 1)) choiBiquadratic = 2)
    (hp3 : eval (Sum.elim (Pi.single j 1) (Pi.single i 1)) choiBiquadratic = 2) :
    ∀ k : Fin r, c k i i + c k j j = 0 := by
  have hbilin : ∀ (k : Fin r) (x y : Fin 3),
      (∑ a : Fin 3, ∑ b : Fin 3,
        c k a b * (Pi.single x 1 : Fin 3 → ℝ) a * (Pi.single y 1 : Fin 3 → ℝ) b) =
        c k x y := fun k x y ↦ by
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hs1 : ∑ k : Fin r, (c k i i + c k j j + c k j i) ^ 2 = 2 := by
    have h := hev_sum (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 + Pi.single j 1)
    rw [hp1] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· ^ 2) ?_
    have hsum : (∑ a : Fin 3, ∑ b : Fin 3, c k a b *
        (Pi.single i 1 + Pi.single j 1 : Fin 3 → ℝ) a *
        (Pi.single i 1 + Pi.single j 1 : Fin 3 → ℝ) b) =
        c k i i + c k i j + c k j i + c k j j := by
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, hbilin]
      ring
    rw [hsum, hzero k]; ring
  have hs2 : ∑ k : Fin r, (-(c k i i) - c k j j + c k j i) ^ 2 = 2 := by
    have h := hev_sum (-Pi.single i 1 + Pi.single j 1) (Pi.single i 1 - Pi.single j 1)
    rw [hp2] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· ^ 2) ?_
    have hsum : (∑ a : Fin 3, ∑ b : Fin 3, c k a b *
        (-Pi.single i 1 + Pi.single j 1 : Fin 3 → ℝ) a *
        (Pi.single i 1 - Pi.single j 1 : Fin 3 → ℝ) b) =
        -c k i i + c k i j + c k j i - c k j j := by
      have hint : ∀ a b : Fin 3,
          c k a b * (-Pi.single i 1 + Pi.single j 1 : Fin 3 → ℝ) a *
            (Pi.single i 1 - Pi.single j 1 : Fin 3 → ℝ) b =
          -(c k a b * (Pi.single i 1 : Fin 3 → ℝ) a * (Pi.single i 1 : Fin 3 → ℝ) b) +
            c k a b * (Pi.single j 1 : Fin 3 → ℝ) a * (Pi.single i 1 : Fin 3 → ℝ) b +
            c k a b * (Pi.single i 1 : Fin 3 → ℝ) a * (Pi.single j 1 : Fin 3 → ℝ) b -
            c k a b * (Pi.single j 1 : Fin 3 → ℝ) a * (Pi.single j 1 : Fin 3 → ℝ) b :=
        fun a b ↦ by simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
      simp_rw [hint, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        hbilin]
      ring
    rw [hsum, hzero k]; ring
  have hs3 : ∑ k : Fin r, (c k j i) ^ 2 = 2 := by
    have h := hev_sum (Pi.single j 1) (Pi.single i 1)
    rw [hp3] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· ^ 2) (hbilin k j i).symm
  exact sum_sq_cancel_of_pair hs1 hs2 hs3

/-- `choiBiquadratic` is not a `(1, 1)`-bidegree sum of squares. -/
theorem not_isBidegreeSOS_choiBiquadratic : ¬ IsBidegreeSOS 1 1 choiBiquadratic := by
  rintro ⟨r, g, hg, hsum⟩
  let c : Fin r → Fin 3 → Fin 3 → ℝ := fun k i j ↦ (g k).coeff (segreExponent (i, j))
  have hev_g : ∀ k : Fin r, ∀ x y : Fin 3 → ℝ,
      eval (Sum.elim x y) (g k) = ∑ i : Fin 3, ∑ j : Fin 3, c k i j * x i * y j := by
    intro k x y
    conv_lhs => rw [eq_sum_segreExponent_of_isBihomogeneous_one_one (hg k)]
    simp [c]
  have hev_sum : ∀ x y : Fin 3 → ℝ,
      eval (Sum.elim x y) choiBiquadratic =
        ∑ k : Fin r, (∑ i : Fin 3, ∑ j : Fin 3, c k i j * x i * y j) ^ 2 := fun x y ↦ by
    have h1 := congrArg (eval (Sum.elim x y)) hsum
    simp only [map_sum, map_pow] at h1
    simpa only [hev_g] using h1
  have h01 : ∀ k : Fin r, c k 0 1 = 0 := sum_sq_eq_zero_forall <| by
    have h := hev_sum ![1, 0, 0] ![0, 1, 0]; rw [eval_choiBiquadratic] at h
    simpa [Fin.sum_univ_three] using h.symm
  have h12 : ∀ k : Fin r, c k 1 2 = 0 := sum_sq_eq_zero_forall <| by
    have h := hev_sum ![0, 1, 0] ![0, 0, 1]; rw [eval_choiBiquadratic] at h
    simpa [Fin.sum_univ_three] using h.symm
  have h20 : ∀ k : Fin r, c k 2 0 = 0 := sum_sq_eq_zero_forall <| by
    have h := hev_sum ![0, 0, 1] ![1, 0, 0]; rw [eval_choiBiquadratic] at h
    simpa [Fin.sum_univ_three] using h.symm
  have hc01 : ∀ k : Fin r, c k 0 0 + c k 1 1 = 0 := choi_cancel_pair hev_sum h01
    (by simp only [eval_choiBiquadratic, Pi.add_apply, Pi.single_apply]; norm_num)
    (by simp only [eval_choiBiquadratic, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.single_apply]; norm_num)
    (by simp only [eval_choiBiquadratic, Pi.single_apply]; norm_num)
  have hc12 : ∀ k : Fin r, c k 1 1 + c k 2 2 = 0 := choi_cancel_pair hev_sum h12
    (by simp only [eval_choiBiquadratic, Pi.add_apply, Pi.single_apply]; norm_num)
    (by simp only [eval_choiBiquadratic, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.single_apply]; norm_num)
    (by simp only [eval_choiBiquadratic, Pi.single_apply]; norm_num)
  have hc20 : ∀ k : Fin r, c k 2 2 + c k 0 0 = 0 := choi_cancel_pair hev_sum h20
    (by simp only [eval_choiBiquadratic, Pi.add_apply, Pi.single_apply]; norm_num)
    (by simp only [eval_choiBiquadratic, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.single_apply]; norm_num)
    (by simp only [eval_choiBiquadratic, Pi.single_apply]; norm_num)
  have h00_zero : ∀ k : Fin r, c k 0 0 = 0 := fun k ↦ by
    have := hc01 k; have := hc12 k; have := hc20 k; linarith
  have hsum1 := hev_sum ![1, 0, 0] ![1, 0, 0]; rw [eval_choiBiquadratic] at hsum1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, h00_zero, mul_zero, zero_mul, add_zero, zero_add, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at hsum1
  norm_num at hsum1

/-- `choiBiquadratic` is not a sum of squares in `MvPolynomial (Fin 3 ⊕ Fin 3) ℝ`. -/
theorem not_isSumSq_choiBiquadratic : ¬ IsSumSq choiBiquadratic := fun h ↦
  not_isBidegreeSOS_choiBiquadratic
    (isBidegreeSOS_iff_isBihomogeneous_and_isSumSq.mpr ⟨isBiquadratic_choiBiquadratic, h⟩)

end ChoiBiquadratic

end Papers.arxiv_2404_14440
