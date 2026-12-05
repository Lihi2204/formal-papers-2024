module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Polynomial Divided Difference
   Operators Satisfying the Braid Relations", arXiv:2404.19395,
   https://arxiv.org/abs/2404.19395, DOI: https://doi.org/10.1007/s10801-026-01552-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19395.CanonicalForms
public import PaperLib.RepresentationTheory.HeckeAlgebra.TwoParameterHecke

/-!
# Operator Composition, Two-Parameter Hecke Lifting, and Same-Index Commutativity

This module formalizes the general operator-composition, Hecke-algebra lifting, and same-index
commutativity results from Section `\ref{HecandCom}` of *Polynomial Divided Difference Operators
Satisfying the Braid Relations* (`arXiv:2404.19395`), under standard Lean axioms:
1. Composition of polynomial divided difference operators at the same index `i`
   (`\ref{prodopers}`): `polDivDiffMap_firstForm_comp_firstForm`,
   `polDivDiffMap_firstForm_comp_eq`, `isPolDivDiffOp_comp`, `opQ0_comp`, and `opR0_comp`.
2. Equivalence between the two-parameter Hecke relation and differential identities on `opT` and
   `opR0` when `opQ0 ≠ 0` (`\ref{forHecke}`): `polDivDiffMap_firstForm_hecke_iff` and
   `hecke_iff_of_opQ0_ne_zero`.
3. Same-index commutativity criteria (`\ref{comindexi}`): `polDivDiffMap_firstForm_comm_iff` and
   `commute_iff_of_isPolDivDiffOp`.
4. Universal two-parameter Hecke algebra representation `heckeLiftOfPolDivDiffOp` from
   `TwoParameterHeckeAlgebra (CoxeterMatrix.A (n - 1)) R μ ν` onto
   `Algebra.adjoin R (Set.range π)` via `TwoParameterHeckeAlgebra.lift`.
5. Degenerate Hecke classifications and $\varphi\,\partial(\psi\,\cdot)$ expansions from Section
   `\ref{HecandCom}`: `mul_pairEmbed_hecke_iff`, `opQ0_zero_hecke_iff`, `swap_mul_pairEmbed_sq`,
   `opT_zero_hecke_iff`, `polDivDiffMap_mul_adjDividedDiff_mul`, and
   `mul_adjDividedDiff_mul_hecke`.

## Main declarations

* `Papers.arxiv_2404_19395.polDivDiffMap_firstForm_comp_firstForm`,
  `Papers.arxiv_2404_19395.polDivDiffMap_firstForm_comp_eq`,
  `Papers.arxiv_2404_19395.isPolDivDiffOp_comp`, `Papers.arxiv_2404_19395.opQ0_comp`,
  `Papers.arxiv_2404_19395.opR0_comp`.
* `Papers.arxiv_2404_19395.polDivDiffMap_firstForm_hecke_iff`,
  `Papers.arxiv_2404_19395.hecke_iff_of_opQ0_ne_zero`.
* `Papers.arxiv_2404_19395.polDivDiffMap_firstForm_comm_iff`,
  `Papers.arxiv_2404_19395.commute_iff_of_isPolDivDiffOp`.
* `Papers.arxiv_2404_19395.prod_map_braidWord_of_isPolDivDiffOp`,
  `Papers.arxiv_2404_19395.heckeLiftOfPolDivDiffOp`,
  `Papers.arxiv_2404_19395.heckeLiftOfPolDivDiffOp_u`,
  `Papers.arxiv_2404_19395.range_heckeLiftOfPolDivDiffOp`.
* `Papers.arxiv_2404_19395.mul_pairEmbed_hecke_iff`,
  `Papers.arxiv_2404_19395.opQ0_zero_hecke_iff`,
  `Papers.arxiv_2404_19395.swap_mul_pairEmbed_sq`,
  `Papers.arxiv_2404_19395.opT_zero_hecke_iff`,
  `Papers.arxiv_2404_19395.polDivDiffMap_mul_adjDividedDiff_mul`,
  `Papers.arxiv_2404_19395.opQ0_mul_adjDividedDiff_mul`,
  `Papers.arxiv_2404_19395.opR0_mul_adjDividedDiff_mul`,
  `Papers.arxiv_2404_19395.opT_mul_adjDividedDiff_mul`.

## Source correspondence

* `main.tex` (Section `\ref{HecandCom}`):
  - Lemma `\ref{prodopers}`: `polDivDiffMap_firstForm_comp_firstForm`,
    `polDivDiffMap_firstForm_comp_eq`, `isPolDivDiffOp_comp`, `opQ0_comp`, `opR0_comp`.
  - Corollary `\ref{forHecke}`: `polDivDiffMap_firstForm_hecke_iff`,
    `hecke_iff_of_opQ0_ne_zero`.
  - Corollary `\ref{comindexi}`: `polDivDiffMap_firstForm_comm_iff`,
    `commute_iff_of_isPolDivDiffOp`.
  - Section `\ref{HecandCom}` Hecke lifting & degenerate-operator remarks:
    `heckeLiftOfPolDivDiffOp`, `heckeLiftOfPolDivDiffOp_u`, `range_heckeLiftOfPolDivDiffOp`,
    `mul_pairEmbed_hecke_iff`, `opQ0_zero_hecke_iff`, `swap_mul_pairEmbed_sq`,
    `opT_zero_hecke_iff`, `polDivDiffMap_mul_adjDividedDiff_mul`,
    `mul_adjDividedDiff_mul_hecke`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19395

open MvPolynomial TauCeti.BraidGroup

/-! ### 1. Composition of Same-Index Operators -/

section Composition

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma adjDividedDiff_comp_adjDividedDiff (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    adjDividedDiff R i (adjDividedDiff R i f) = 0 := by
  have h := LinearMap.congr_fun (adjDividedDiff_sq (R := R) i) f
  simpa only [mul_apply_eq_comp, LinearMap.zero_apply] using h

/-- Explicit expansion for the composition of two first-form polynomial divided difference
operators acting at the same index `i`. -/
theorem polDivDiffMap_firstForm_comp_firstForm (i : Fin (n - 1))
    (Q₁ R₁ Q₂ R₂ : MvPolynomial (Fin 2) R) (f : MvPolynomial (Fin n) R) :
    polDivDiffMap i 0 Q₁ R₁ 0 (polDivDiffMap i 0 Q₂ R₂ 0 f) =
      pairEmbed i (Q₁ * divDiff2 Q₂ + R₁ * Q₂ + Q₁ * swap2 R₂) * adjDividedDiff R i f +
        pairEmbed i (Q₁ * divDiff2 R₂ + R₁ * R₂) * f := by
  rw [polDivDiffMap_apply, polDivDiffMap_apply]
  simp only [map_zero, zero_mul, zero_add, add_zero]
  rw [map_add, adjDividedDiff_pairEmbed_mul, adjDividedDiff_pairEmbed_mul,
    adjDividedDiff_comp_adjDividedDiff]
  simp only [mul_zero, add_zero, map_add, map_mul]
  ring

/-- Operator-level composition of two first-form polynomial divided difference operators at
the same index `i`, returning a first-form polynomial divided difference operator. -/
theorem polDivDiffMap_firstForm_comp_eq (i : Fin (n - 1))
    (Q₁ R₁ Q₂ R₂ : MvPolynomial (Fin 2) R) :
    polDivDiffMap i 0 Q₁ R₁ 0 ∘ₗ polDivDiffMap i 0 Q₂ R₂ 0 =
      polDivDiffMap i 0 (Q₁ * divDiff2 Q₂ + R₁ * Q₂ + Q₁ * swap2 R₂)
        (Q₁ * divDiff2 R₂ + R₁ * R₂) 0 := by
  refine LinearMap.ext fun f ↦ ?_
  rw [LinearMap.comp_apply, polDivDiffMap_firstForm_comp_firstForm, polDivDiffMap_apply]
  simp only [map_zero, zero_mul, zero_add, add_zero]

/-- The property `IsPolDivDiffOp i` is closed under operator composition. -/
theorem isPolDivDiffOp_comp {i : Fin (n - 1)}
    {π₁ π₂ : Module.End R (MvPolynomial (Fin n) R)}
    (h₁ : IsPolDivDiffOp i π₁) (h₂ : IsPolDivDiffOp i π₂) :
    IsPolDivDiffOp i (π₁ ∘ₗ π₂) := by
  rw [polDivDiffMap_opQ0_opR0 h₁, polDivDiffMap_opQ0_opR0 h₂, polDivDiffMap_firstForm_comp_eq]
  exact isPolDivDiffOp_polDivDiffMap i _ _ _ _

/-- The property `IsPolDivDiffOp i` is closed under multiplication in `Module.End`. -/
theorem isPolDivDiffOp_mul {i : Fin (n - 1)}
    {π₁ π₂ : Module.End R (MvPolynomial (Fin n) R)}
    (h₁ : IsPolDivDiffOp i π₁) (h₂ : IsPolDivDiffOp i π₂) :
    IsPolDivDiffOp i (π₁ * π₂) :=
  isPolDivDiffOp_comp h₁ h₂

private lemma comp_eq_firstForm {i : Fin (n - 1)}
    {π₁ π₂ : Module.End R (MvPolynomial (Fin n) R)}
    (h₁ : IsPolDivDiffOp i π₁) (h₂ : IsPolDivDiffOp i π₂) :
    π₁ ∘ₗ π₂ = polDivDiffMap i 0
      (opQ0 h₁ * divDiff2 (opQ0 h₂) + opR0 h₁ * opQ0 h₂ + opQ0 h₁ * swap2 (opR0 h₂))
      (opQ0 h₁ * divDiff2 (opR0 h₂) + opR0 h₁ * opR0 h₂) 0 := by
  conv_lhs => rw [polDivDiffMap_opQ0_opR0 h₁, polDivDiffMap_opQ0_opR0 h₂]
  exact polDivDiffMap_firstForm_comp_eq i _ _ _ _

/-- Canonical `opQ0` polynomial of a composition of two `IsPolDivDiffOp i` operators. -/
theorem opQ0_comp {i : Fin (n - 1)} {π₁ π₂ : Module.End R (MvPolynomial (Fin n) R)}
    (h₁ : IsPolDivDiffOp i π₁) (h₂ : IsPolDivDiffOp i π₂) :
    opQ0 (isPolDivDiffOp_comp h₁ h₂) =
      opQ0 h₁ * divDiff2 (opQ0 h₂) + opR0 h₁ * opQ0 h₂ + opQ0 h₁ * swap2 (opR0 h₂) := by
  rw [opQ0_eq _ (comp_eq_firstForm h₁ h₂), canonQ0_zero_zero]

/-- Canonical `opR0` polynomial of a composition of two `IsPolDivDiffOp i` operators. -/
theorem opR0_comp {i : Fin (n - 1)} {π₁ π₂ : Module.End R (MvPolynomial (Fin n) R)}
    (h₁ : IsPolDivDiffOp i π₁) (h₂ : IsPolDivDiffOp i π₂) :
    opR0 (isPolDivDiffOp_comp h₁ h₂) =
      opQ0 h₁ * divDiff2 (opR0 h₂) + opR0 h₁ * opR0 h₂ := by
  rw [opR0_eq _ (comp_eq_firstForm h₁ h₂), canonR0_zero_zero]

private lemma polDivDiffMap_firstForm_smul_add_const (i : Fin (n - 1))
    (Q₀ R₀ : MvPolynomial (Fin 2) R) (μ ν : R) :
    μ • polDivDiffMap i 0 Q₀ R₀ 0 + ν • (1 : Module.End R (MvPolynomial (Fin n) R)) =
      polDivDiffMap i 0 (C μ * Q₀) (C μ * R₀ + C ν) 0 := by
  refine LinearMap.ext fun f ↦ ?_
  have hC (c : R) : pairEmbed i (C c : MvPolynomial (Fin 2) R) = C c := by
    rw [pairEmbed_def, rename_C]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    polDivDiffMap_apply, map_zero, zero_mul, zero_add, add_zero, map_add, map_mul, hC,
    MvPolynomial.smul_eq_C_mul]
  ring

end Composition

/-! ### 2. Hecke Condition for Operators with Nonvanishing `opQ0` -/

section HeckeCondition

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma divDiff2_X_sub_X_mul (p : MvPolynomial (Fin 2) R) :
    divDiff2 ((X 0 - X 1) * p) = p + swap2 p := by
  rw [divDiff2_eq_iff, map_mul, map_sub, swap2_X_zero, swap2_X_one]
  ring

private lemma divDiff2_T_eq_of_firstForm (Q₀ R₀ : MvPolynomial (Fin 2) R) :
    divDiff2 ((X 0 - X 1) * R₀ + Q₀) = divDiff2 Q₀ + R₀ + swap2 R₀ := by
  rw [map_add, divDiff2_X_sub_X_mul]
  ring

private lemma divDiff2_R_mul_swap2_T (Q₀ R₀ : MvPolynomial (Fin 2) R) :
    let T := (X 0 - X 1) * R₀ + Q₀
    divDiff2 (R₀ * swap2 T) + R₀ * swap2 R₀ =
      Q₀ * divDiff2 R₀ + R₀ * R₀ - divDiff2 T * R₀ := by
  intro T
  have hswap : divDiff2 (R₀ * swap2 T) = T * divDiff2 R₀ - divDiff2 T * R₀ := by
    rw [mul_comm R₀ (swap2 T), divDiff2_mul, divDiff2_swap2, swap2_swap2]
    ring
  have hmul := mul_divDiff2 R₀
  have hT : T = (X 0 - X 1) * R₀ + Q₀ := rfl
  linear_combination hswap + R₀ * hmul + divDiff2 R₀ * hT

/-- First-form criterion for a polynomial divided difference operator with `Q₀ ≠ 0` over an
integral domain `R` to satisfy the two-parameter Hecke quadratic relation `π^2 = μ π + ν`. -/
theorem polDivDiffMap_firstForm_hecke_iff [IsDomain R] {i : Fin (n - 1)}
    {Q₀ R₀ : MvPolynomial (Fin 2) R} (hQ : Q₀ ≠ 0) (μ ν : R) :
    let π := polDivDiffMap i 0 Q₀ R₀ 0
    let T := (X 0 - X 1) * R₀ + Q₀
    π * π = μ • π + ν • 1 ↔
      divDiff2 T = C μ ∧ divDiff2 (R₀ * swap2 T) + R₀ * swap2 R₀ = C ν := by
  intro π T
  have hsq : π * π =
      polDivDiffMap i 0 (Q₀ * divDiff2 T) (Q₀ * divDiff2 R₀ + R₀ * R₀) 0 := by
    change π ∘ₗ π = _
    rw [polDivDiffMap_firstForm_comp_eq, show Q₀ * divDiff2 Q₀ + R₀ * Q₀ + Q₀ * swap2 R₀ =
      Q₀ * (divDiff2 Q₀ + R₀ + swap2 R₀) from by ring, ← divDiff2_T_eq_of_firstForm]
  have hrhs : μ • π + ν • (1 : Module.End R (MvPolynomial (Fin n) R)) =
      polDivDiffMap i 0 (C μ * Q₀) (C μ * R₀ + C ν) 0 :=
    polDivDiffMap_firstForm_smul_add_const i Q₀ R₀ μ ν
  rw [hsq, hrhs]
  constructor
  · intro heq
    obtain ⟨h1, h2⟩ := polDivDiffMap_firstForm_inj heq
    have hT : divDiff2 T = C μ := mul_left_cancel₀ hQ (by simpa only [mul_comm (C μ) Q₀] using h1)
    refine ⟨hT, ?_⟩
    rw [divDiff2_R_mul_swap2_T, hT]
    linear_combination h2
  · rintro ⟨hT, hnu⟩
    have h1 : Q₀ * divDiff2 T = C μ * Q₀ := by rw [hT, mul_comm]
    have h2 : Q₀ * divDiff2 R₀ + R₀ * R₀ = C μ * R₀ + C ν := by
      have hid := divDiff2_R_mul_swap2_T Q₀ R₀
      dsimp only at hid
      rw [hT, hnu] at hid
      linear_combination -hid
    rw [h1, h2]

/-- Over an integral domain `R`, a polynomial divided difference operator `π` with `opQ0 hπ ≠ 0`
satisfies `π * π = μ • π + ν • 1` if and only if `divDiff2 (opT hπ) = C μ` and
`divDiff2 (opR0 hπ * swap2 (opT hπ)) + opR0 hπ * swap2 (opR0 hπ) = C ν`. -/
theorem hecke_iff_of_opQ0_ne_zero [IsDomain R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (hQ : opQ0 hπ ≠ 0) (μ ν : R) :
    π * π = μ • π + ν • 1 ↔
      divDiff2 (opT hπ) = C μ ∧
        divDiff2 (opR0 hπ * swap2 (opT hπ)) + opR0 hπ * swap2 (opR0 hπ) = C ν := by
  conv_lhs => rw [polDivDiffMap_opQ0_opR0 hπ]
  rw [opT_def hπ]
  exact polDivDiffMap_firstForm_hecke_iff hQ μ ν

end HeckeCondition

/-! ### 3. Same-Index Commutativity -/

section Commutativity

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Two first-form polynomial divided difference operators at the same index `i` commute if and
only if `Q₁ * divDiff2 Q₂ = Q₂ * divDiff2 Q₁` and `Q₁ * divDiff2 R₂ = Q₂ * divDiff2 R₁`. -/
theorem polDivDiffMap_firstForm_comm_iff (i : Fin (n - 1))
    (Q₁ R₁ Q₂ R₂ : MvPolynomial (Fin 2) R) :
    polDivDiffMap i 0 Q₁ R₁ 0 ∘ₗ polDivDiffMap i 0 Q₂ R₂ 0 =
        polDivDiffMap i 0 Q₂ R₂ 0 ∘ₗ polDivDiffMap i 0 Q₁ R₁ 0 ↔
      Q₁ * divDiff2 Q₂ = Q₂ * divDiff2 Q₁ ∧ Q₁ * divDiff2 R₂ = Q₂ * divDiff2 R₁ := by
  rw [polDivDiffMap_firstForm_comp_eq, polDivDiffMap_firstForm_comp_eq]
  constructor
  · intro heq
    obtain ⟨hQ, hR⟩ := polDivDiffMap_firstForm_inj heq
    have hR' : Q₁ * divDiff2 R₂ = Q₂ * divDiff2 R₁ := by linear_combination hR
    have hs₁ := mul_divDiff2 R₁
    have hs₂ := mul_divDiff2 R₂
    have hQ' : Q₁ * divDiff2 Q₂ = Q₂ * divDiff2 Q₁ := by
      linear_combination hQ - Q₁ * hs₂ + Q₂ * hs₁ + (X 0 - X 1) * hR'
    exact ⟨hQ', hR'⟩
  · rintro ⟨hQ', hR'⟩
    have hs₁ := mul_divDiff2 R₁
    have hs₂ := mul_divDiff2 R₂
    have hQ : Q₁ * divDiff2 Q₂ + R₁ * Q₂ + Q₁ * swap2 R₂ =
        Q₂ * divDiff2 Q₁ + R₂ * Q₁ + Q₂ * swap2 R₁ := by
      linear_combination hQ' + Q₁ * hs₂ - Q₂ * hs₁ - (X 0 - X 1) * hR'
    have hR : Q₁ * divDiff2 R₂ + R₁ * R₂ = Q₂ * divDiff2 R₁ + R₂ * R₁ := by
      linear_combination hR'
    rw [hQ, hR]

/-- Two polynomial divided difference operators at the same index `i` commute if and only if
`opQ0 h₁ * divDiff2 (opQ0 h₂) = opQ0 h₂ * divDiff2 (opQ0 h₁)` and
`opQ0 h₁ * divDiff2 (opR0 h₂) = opQ0 h₂ * divDiff2 (opR0 h₁)`. -/
theorem commute_iff_of_isPolDivDiffOp {i : Fin (n - 1)}
    {π₁ π₂ : Module.End R (MvPolynomial (Fin n) R)}
    (h₁ : IsPolDivDiffOp i π₁) (h₂ : IsPolDivDiffOp i π₂) :
    π₁ ∘ₗ π₂ = π₂ ∘ₗ π₁ ↔
      opQ0 h₁ * divDiff2 (opQ0 h₂) = opQ0 h₂ * divDiff2 (opQ0 h₁) ∧
        opQ0 h₁ * divDiff2 (opR0 h₂) = opQ0 h₂ * divDiff2 (opR0 h₁) := by
  conv_lhs => rw [polDivDiffMap_opQ0_opR0 h₁, polDivDiffMap_opQ0_opR0 h₂]
  exact polDivDiffMap_firstForm_comm_iff i (opQ0 h₁) (opR0 h₁) (opQ0 h₂) (opR0 h₂)

end Commutativity

/-! ### 4. Two-Parameter Hecke Algebra Lifting Bridge -/

section HeckeLift

variable {n : ℕ} {R : Type*} [CommRing R]

/-- A family of polynomial divided difference operators satisfying adjacent cubic braid relations
automatically satisfies all Coxeter braid relations of `CoxeterMatrix.A (n - 1)`. -/
theorem prod_map_braidWord_of_isPolDivDiffOp
    {π : Fin (n - 1) → Module.End R (MvPolynomial (Fin n) R)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hcubic : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      π i * π j * π i = π j * π i * π j)
    (i j : Fin (n - 1)) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map π).prod =
      ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map π).prod := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · rw [CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_eq_three hadj,
      CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_eq_three hadj.symm,
      TauCeti.prod_map_alternatingWord_three, TauCeti.prod_map_alternatingWord_three]
    rcases hadj with h | h
    · exact (hcubic h).symm
    · exact hcubic h
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_eq_two h2,
      CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_eq_two h2.symm,
      TauCeti.prod_map_alternatingWord_two, TauCeti.prod_map_alternatingWord_two]
    exact commute_of_isPolDivDiffOp_of_dist_ge_two h2 (hπ i) (hπ j)

/-- Universal `R`-algebra homomorphism from `TwoParameterHeckeAlgebra (CoxeterMatrix.A (n - 1))`
to `Module.End R (MvPolynomial (Fin n) R)` determined by a family of polynomial divided difference
operators satisfying the quadratic Hecke relations and adjacent cubic braid relations. -/
noncomputable def heckeLiftOfPolDivDiffOp (μ ν : R)
    (π : Fin (n - 1) → Module.End R (MvPolynomial (Fin n) R))
    (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hquad : ∀ i, π i * π i = μ • π i + ν • 1)
    (hcubic : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      π i * π j * π i = π j * π i * π j) :
    TwoParameterHeckeAlgebra (CoxeterMatrix.A (n - 1)) R μ ν →ₐ[R]
      Module.End R (MvPolynomial (Fin n) R) :=
  TwoParameterHeckeAlgebra.lift (CoxeterMatrix.A (n - 1)) μ ν π hquad
    (prod_map_braidWord_of_isPolDivDiffOp hπ hcubic)

/-- Definitional unfolding of `heckeLiftOfPolDivDiffOp`. -/
lemma heckeLiftOfPolDivDiffOp_def (μ ν : R)
    (π : Fin (n - 1) → Module.End R (MvPolynomial (Fin n) R))
    (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hquad : ∀ i, π i * π i = μ • π i + ν • 1)
    (hcubic : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      π i * π j * π i = π j * π i * π j) :
    heckeLiftOfPolDivDiffOp μ ν π hπ hquad hcubic =
      TwoParameterHeckeAlgebra.lift (CoxeterMatrix.A (n - 1)) μ ν π hquad
        (prod_map_braidWord_of_isPolDivDiffOp hπ hcubic) := by rfl

/-- Evaluation of `heckeLiftOfPolDivDiffOp` on standard generator `u`. -/
@[simp, grind =] theorem heckeLiftOfPolDivDiffOp_u {μ ν : R}
    {π : Fin (n - 1) → Module.End R (MvPolynomial (Fin n) R)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hquad : ∀ i, π i * π i = μ • π i + ν • 1)
    (hcubic : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      π i * π j * π i = π j * π i * π j)
    (i : Fin (n - 1)) :
    heckeLiftOfPolDivDiffOp μ ν π hπ hquad hcubic
      (TwoParameterHeckeAlgebra.u (CoxeterMatrix.A (n - 1)) μ ν i) = π i :=
  TwoParameterHeckeAlgebra.lift_u _ _ _ i

/-- The image of `heckeLiftOfPolDivDiffOp` equals the `R`-subalgebra generated by
`Set.range π`. -/
theorem range_heckeLiftOfPolDivDiffOp (μ ν : R)
    (π : Fin (n - 1) → Module.End R (MvPolynomial (Fin n) R))
    (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hquad : ∀ i, π i * π i = μ • π i + ν • 1)
    (hcubic : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      π i * π j * π i = π j * π i * π j) :
    (heckeLiftOfPolDivDiffOp μ ν π hπ hquad hcubic).range =
      Algebra.adjoin R (Set.range π) := by
  rw [← Algebra.map_top,
    ← TwoParameterHeckeAlgebra.adjoin_range_u (CoxeterMatrix.A (n - 1)) R μ ν,
    AlgHom.map_adjoin, ← Set.range_comp]
  have hcomp : ⇑(heckeLiftOfPolDivDiffOp μ ν π hπ hquad hcubic) ∘
      TwoParameterHeckeAlgebra.u (CoxeterMatrix.A (n - 1)) (R := R) μ ν = π :=
    funext (heckeLiftOfPolDivDiffOp_u hπ hquad hcubic)
  rw [hcomp]

end HeckeLift

/-! ### 5. Degenerate Hecke Operators and $\varphi\,\partial(\psi\,\cdot)$ Expansions -/

section DegenerateAndFactored

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma finTwo_homogeneousComponent_totalDegree_ne_zero
    {p : MvPolynomial (Fin 2) R} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    fun d ↦ Multiset.card (Finsupp.toMultiset d)
  have hdeg : Finsupp.degree m = p.totalDegree := by
    rw [totalDegree_eq, hmeq, Finsupp.card_toMultiset]
    simp only [Finsupp.sum]
    exact rfl
  intro h0
  have hc := congrArg (fun q : MvPolynomial (Fin 2) R ↦ q.coeff m) h0
  rw [coeff_homogeneousComponent] at hc
  simp only [hdeg, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hc
  exact mem_support_iff.mp hm hc

private lemma totalDegree_mul_finTwo_of_isDomain [IsDomain R]
    {p q : MvPolynomial (Fin 2) R} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  apply le_antisymm (totalDegree_mul p q)
  by_contra hlt
  set dp := p.totalDegree with hdp
  set dq := q.totalDegree with hdq
  have hlt' : (p * q).totalDegree < dp + dq := Nat.lt_of_not_ge hlt
  have hz : homogeneousComponent (dp + dq) (p * q) = 0 :=
    homogeneousComponent_eq_zero (dp + dq) (p * q) hlt'
  have hterm (i j : ℕ) :
      homogeneousComponent (dp + dq) (homogeneousComponent i p * homogeneousComponent j q) =
        if dp + dq = i + j then homogeneousComponent i p * homogeneousComponent j q else 0 := by
    have hhom : (homogeneousComponent i p * homogeneousComponent j q).IsHomogeneous (i + j) :=
      (homogeneousComponent_isHomogeneous i p).mul (homogeneousComponent_isHomogeneous j q)
    ext d
    rw [coeff_homogeneousComponent]
    split_ifs with hd heq heq
    · rfl
    · exact hhom.coeff_eq_zero (show Finsupp.degree d ≠ i + j by omega)
    · exact (hhom.coeff_eq_zero (fun h ↦ hd (h.trans heq.symm))).symm
    · simp [AddMonoidAlgebra.coeff_zero]
  have hexp : homogeneousComponent (dp + dq) (p * q) =
      homogeneousComponent dp p * homogeneousComponent dq q := by
    conv_lhs =>
      arg 2
      rw [← sum_homogeneousComponent p, ← sum_homogeneousComponent q]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, hterm]
    rw [Finset.sum_eq_single dq]
    · rw [Finset.sum_eq_single dp]
      · simp
      · intro i hi hine
        rw [ite_eq_right_iff]
        intro h
        exfalso
        omega
      · intro hmem
        simp [← hdp] at hmem
    · intro j hj hjne
      rw [Finset.mem_range] at hj
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [ite_eq_right_iff]
      intro h
      exfalso
      omega
    · intro hmem
      simp [← hdq] at hmem
  rw [hexp] at hz
  exact mul_ne_zero (finTwo_homogeneousComponent_totalDegree_ne_zero hp)
    (finTwo_homogeneousComponent_totalDegree_ne_zero hq) hz

private lemma totalDegree_eq_zero_of_sq_eq_linear [IsDomain R]
    {r : MvPolynomial (Fin 2) R} {μ ν : R} (hr : r * r = C μ * r + C ν) :
    r.totalDegree = 0 := by
  by_cases h0 : r = 0
  · simp [h0]
  by_contra hdeg
  have hpos : 0 < r.totalDegree := Nat.pos_of_ne_zero hdeg
  have hmul : (r * r).totalDegree = r.totalDegree + r.totalDegree :=
    totalDegree_mul_finTwo_of_isDomain h0 h0
  have hrhs : (C μ * r + C ν).totalDegree ≤ r.totalDegree := by
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    exact (totalDegree_mul _ _).trans (by simp)
  rw [hr] at hmul
  omega

private lemma exists_C_of_sq_eq_linear [IsDomain R]
    {r : MvPolynomial (Fin 2) R} {μ ν : R} (hr : r * r = C μ * r + C ν) :
    ∃ c : R, r = C c ∧ c ^ 2 = μ * c + ν := by
  have hdeg : r.totalDegree = 0 := totalDegree_eq_zero_of_sq_eq_linear hr
  obtain ⟨c, rfl⟩ : ∃ c : R, r = C c := ⟨r.coeff 0, totalDegree_eq_zero_iff_eq_C.mp hdeg⟩
  refine ⟨c, rfl, ?_⟩
  have hc : (C (c ^ 2) : MvPolynomial (Fin 2) R) = C (μ * c + ν) := by
    simpa only [sq, map_mul, map_add] using hr
  exact C_injective (Fin 2) R hc

/-- Multiplication by `pairEmbed i r` satisfies `π * π = μ • π + ν • 1` over an integral
domain `R` if and only if `r = C c` for some `c : R` with `c ^ 2 = μ * c + ν`. -/
theorem mul_pairEmbed_hecke_iff [IsDomain R] (i : Fin (n - 1))
    (r : MvPolynomial (Fin 2) R) (μ ν : R) :
    let π := Algebra.lmul R (MvPolynomial (Fin n) R) (pairEmbed i r)
    π * π = μ • π + ν • 1 ↔ ∃ c : R, r = C c ∧ c ^ 2 = μ * c + ν := by
  intro π
  have hπ_eq : π = polDivDiffMap i 0 0 r 0 := by
    refine LinearMap.ext fun f ↦ ?_
    simp [π, Algebra.coe_lmul_eq_mul, polDivDiffMap_apply]
  have hsq : π * π = polDivDiffMap i 0 0 (r * r) 0 := by
    change π ∘ₗ π = _
    rw [hπ_eq, polDivDiffMap_firstForm_comp_eq]
    simp
  have hrhs : μ • π + ν • (1 : Module.End R (MvPolynomial (Fin n) R)) =
      polDivDiffMap i 0 0 (C μ * r + C ν) 0 := by
    rw [hπ_eq, polDivDiffMap_firstForm_smul_add_const, mul_zero]
  rw [hsq, hrhs]
  constructor
  · intro heq
    exact exists_C_of_sq_eq_linear (polDivDiffMap_firstForm_inj heq).2
  · rintro ⟨c, rfl, hc⟩
    have heq : (C c : MvPolynomial (Fin 2) R) * C c = C μ * C c + C ν := by
      rw [← map_mul, ← map_mul, ← map_add, ← sq, hc]
    rw [heq]

/-- A polynomial divided difference operator `π` with `opQ0 hπ = 0` over an integral domain `R`
satisfies `π * π = μ • π + ν • 1` if and only if `opR0 hπ = C c` with `c ^ 2 = μ * c + ν`. -/
theorem opQ0_zero_hecke_iff [IsDomain R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (hQ : opQ0 hπ = 0) (μ ν : R) :
    π * π = μ • π + ν • 1 ↔ ∃ c : R, opR0 hπ = C c ∧ c ^ 2 = μ * c + ν := by
  obtain ⟨R₀, hR₀, hπ_eq⟩ :
      ∃ R₀ : MvPolynomial (Fin 2) R, opR0 hπ = R₀ ∧
        π = Algebra.lmul R (MvPolynomial (Fin n) R) (pairEmbed i R₀) := by
    refine ⟨opR0 hπ, rfl, LinearMap.ext fun f ↦ ?_⟩
    conv_lhs => rw [polDivDiffMap_opQ0_opR0 hπ, hQ]
    simp [polDivDiffMap_apply, Algebra.coe_lmul_eq_mul]
  rw [hR₀, hπ_eq]
  exact mul_pairEmbed_hecke_iff i R₀ μ ν

/-- Pointwise action of the pure-transposition operator `polDivDiffMap i 0 0 0 R₀`. -/
theorem polDivDiffMap_zero_zero_zero_apply (i : Fin (n - 1))
    (R₀ : MvPolynomial (Fin 2) R) (f : MvPolynomial (Fin n) R) :
    polDivDiffMap i 0 0 0 R₀ f = pairEmbed i R₀ * rename (transposition i) f := by
  simp [polDivDiffMap_apply]

/-- Squaring the pure-transposition operator `f ↦ pairEmbed i R₀ * rename (transposition i) f`
yields multiplication by `pairEmbed i (R₀ * swap2 R₀)`. -/
theorem swap_mul_pairEmbed_sq (i : Fin (n - 1)) (R₀ : MvPolynomial (Fin 2) R)
    (f : MvPolynomial (Fin n) R) :
    (polDivDiffMap i 0 0 0 R₀ * polDivDiffMap i 0 0 0 R₀) f =
      pairEmbed i (R₀ * swap2 R₀) * f := by
  have hren : ∀ g : MvPolynomial (Fin n) R,
      rename (transposition i) (rename (transposition i) g) = g := by
    intro g
    rw [rename_rename]
    have hcomp : ((transposition i : Equiv.Perm (Fin n)) ∘ transposition i) = id := by
      ext x
      exact congrArg Fin.val (Equiv.Perm.ext_iff.mp (transposition_mul_self i) x)
    rw [hcomp, rename_id_apply]
  simp only [mul_apply_eq_comp, polDivDiffMap_zero_zero_zero_apply, map_mul,
    rename_transposition_pairEmbed, hren, ← mul_assoc]

private lemma eq_polDivDiffMap_S_of_opT_eq_zero {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (hT : opT hπ = 0) :
    π = polDivDiffMap i 0 0 0 (opR0 hπ) := by
  have hQ : opQ0 hπ = -((X 0 - X 1) * opR0 hπ) := by
    have ht := opT_def hπ
    rw [hT] at ht
    linear_combination -ht
  conv_lhs => rw [polDivDiffMap_opQ0_opR0 hπ]
  rw [polDivDiffMap_eq_firstForm i 0 0 0 (opR0 hπ), canonQ0_def, canonR0_def, hQ]
  simp

/-- A nonzero polynomial divided difference operator `π` with `opT hπ = 0` over an integral
domain `R` satisfies `π * π = μ • π + ν • 1` if and only if `μ = 0` and `opR0 hπ = C c` for
some `c : R` with `c ^ 2 = ν`. -/
theorem opT_zero_hecke_iff [IsDomain R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (hT : opT hπ = 0) (hne : π ≠ 0) (μ ν : R) :
    π * π = μ • π + ν • 1 ↔ μ = 0 ∧ ∃ c : R, opR0 hπ = C c ∧ c ^ 2 = ν := by
  have hπS : π = polDivDiffMap i 0 0 0 (opR0 hπ) := eq_polDivDiffMap_S_of_opT_eq_zero hπ hT
  have hR_ne : opR0 hπ ≠ 0 := by
    intro h0
    apply hne
    rw [hπS, h0]
    ext f
    simp [polDivDiffMap_apply]
  have hQ : opQ0 hπ = -((X 0 - X 1) * opR0 hπ) := by
    have ht := opT_def hπ
    rw [hT] at ht
    linear_combination -ht
  have hsq : π * π = polDivDiffMap i 0 0 (opR0 hπ * swap2 (opR0 hπ)) 0 := by
    refine LinearMap.ext fun f ↦ ?_
    have hmul : (π * π) f =
        (polDivDiffMap i 0 0 0 (opR0 hπ) * polDivDiffMap i 0 0 0 (opR0 hπ)) f := by
      conv_lhs => rw [hπS]
    rw [hmul, swap_mul_pairEmbed_sq]
    simp [polDivDiffMap_apply]
  have hrhs : μ • π + ν • (1 : Module.End R (MvPolynomial (Fin n) R)) =
      polDivDiffMap i 0 (C μ * opQ0 hπ) (C μ * opR0 hπ + C ν) 0 := by
    conv_lhs => rw [polDivDiffMap_opQ0_opR0 hπ]
    exact polDivDiffMap_firstForm_smul_add_const i (opQ0 hπ) (opR0 hπ) μ ν
  rw [hsq, hrhs]
  constructor
  · intro heq
    obtain ⟨h1, h2⟩ := polDivDiffMap_firstForm_inj heq
    have hreg : (X 0 - X 1 : MvPolynomial (Fin 2) R) * (-(C μ * opR0 hπ)) =
        (X 0 - X 1) * 0 := by
      rw [mul_zero]
      rw [hQ] at h1
      linear_combination -h1
    have hCμR : C μ * opR0 hπ = 0 :=
      neg_eq_zero.mp (isLeftRegular_X_sub_X (by decide : (0 : Fin 2) ≠ 1) hreg)
    have hCμ : (C μ : MvPolynomial (Fin 2) R) = 0 :=
      (mul_eq_zero.mp hCμR).resolve_right hR_ne
    have hμ : μ = 0 := C_injective (Fin 2) R (hCμ.trans (map_zero _).symm)
    subst hμ
    rw [map_zero, zero_mul, zero_add] at h2
    have hprod : opR0 hπ * swap2 (opR0 hπ) = C ν := h2
    have hsw_ne : swap2 (opR0 hπ) ≠ 0 := fun h ↦ hR_ne (by
      have := congrArg swap2 h
      simpa using this)
    have hdeg_mul := totalDegree_mul_finTwo_of_isDomain hR_ne hsw_ne
    have hdeg_sw : (swap2 (opR0 hπ)).totalDegree = (opR0 hπ).totalDegree := by
      rw [swap2_def]
      exact totalDegree_renameEquiv (Equiv.swap (0 : Fin 2) 1) _
    have hdeg_nu : (opR0 hπ * swap2 (opR0 hπ)).totalDegree = 0 := by rw [hprod]; simp
    have hdeg : (opR0 hπ).totalDegree = 0 := by omega
    obtain ⟨c, hc⟩ : ∃ c : R, opR0 hπ = C c :=
      ⟨(opR0 hπ).coeff 0, totalDegree_eq_zero_iff_eq_C.mp hdeg⟩
    refine ⟨rfl, c, hc, ?_⟩
    rw [hc, swap2_C, ← map_mul, ← sq] at hprod
    exact C_injective (Fin 2) R hprod
  · rintro ⟨rfl, c, hc, hcsq⟩
    have h1 : (0 : MvPolynomial (Fin 2) R) = C 0 * opQ0 hπ := by simp
    have h2 : opR0 hπ * swap2 (opR0 hπ) = C 0 * opR0 hπ + C ν := by
      rw [hc, swap2_C, ← map_mul, ← sq, hcsq]
      simp
    rw [← h1, h2]

/-- Expansion of the factored operator
`f ↦ pairEmbed i φ * adjDividedDiff R i (pairEmbed i ψ * f)` in first canonical form. -/
theorem polDivDiffMap_mul_adjDividedDiff_mul (i : Fin (n - 1))
    (φ ψ : MvPolynomial (Fin 2) R) :
    Algebra.lmul R (MvPolynomial (Fin n) R) (pairEmbed i φ) ∘ₗ adjDividedDiff R i ∘ₗ
        Algebra.lmul R (MvPolynomial (Fin n) R) (pairEmbed i ψ) =
      polDivDiffMap i 0 (φ * swap2 ψ) (φ * divDiff2 ψ) 0 := by
  refine LinearMap.ext fun f ↦ ?_
  change pairEmbed i φ * adjDividedDiff R i (pairEmbed i ψ * f) = _
  rw [adjDividedDiff_pairEmbed_mul, polDivDiffMap_apply]
  simp only [map_zero, zero_mul, zero_add, add_zero, map_mul]
  ring

/-- The factored operator `f ↦ pairEmbed i φ * adjDividedDiff R i (pairEmbed i ψ * f)` is a
polynomial divided difference operator at index `i`. -/
theorem isPolDivDiffOp_mul_adjDividedDiff_mul (i : Fin (n - 1))
    (φ ψ : MvPolynomial (Fin 2) R) :
    IsPolDivDiffOp i
      (Algebra.lmul R (MvPolynomial (Fin n) R) (pairEmbed i φ) ∘ₗ adjDividedDiff R i ∘ₗ
        Algebra.lmul R (MvPolynomial (Fin n) R) (pairEmbed i ψ)) := by
  rw [polDivDiffMap_mul_adjDividedDiff_mul]
  exact isPolDivDiffOp_polDivDiffMap i _ _ _ _

/-- Canonical `opQ0` polynomial of
`f ↦ pairEmbed i φ * adjDividedDiff R i (pairEmbed i ψ * f)`. -/
theorem opQ0_mul_adjDividedDiff_mul (i : Fin (n - 1)) (φ ψ : MvPolynomial (Fin 2) R) :
    opQ0 (isPolDivDiffOp_mul_adjDividedDiff_mul i φ ψ) = φ * swap2 ψ := by
  rw [opQ0_eq _ (polDivDiffMap_mul_adjDividedDiff_mul i φ ψ), canonQ0_zero_zero]

/-- Canonical `opR0` polynomial of
`f ↦ pairEmbed i φ * adjDividedDiff R i (pairEmbed i ψ * f)`. -/
theorem opR0_mul_adjDividedDiff_mul (i : Fin (n - 1)) (φ ψ : MvPolynomial (Fin 2) R) :
    opR0 (isPolDivDiffOp_mul_adjDividedDiff_mul i φ ψ) = φ * divDiff2 ψ := by
  rw [opR0_eq _ (polDivDiffMap_mul_adjDividedDiff_mul i φ ψ), canonR0_zero_zero]

/-- Canonical `opT` polynomial of `f ↦ pairEmbed i φ * adjDividedDiff R i (pairEmbed i ψ * f)`. -/
theorem opT_mul_adjDividedDiff_mul (i : Fin (n - 1)) (φ ψ : MvPolynomial (Fin 2) R) :
    opT (isPolDivDiffOp_mul_adjDividedDiff_mul i φ ψ) = φ * ψ := by
  rw [opT_def, opQ0_mul_adjDividedDiff_mul, opR0_mul_adjDividedDiff_mul]
  have hmul := mul_divDiff2 ψ
  linear_combination φ * hmul

/-- Squaring `f ↦ pairEmbed i φ * adjDividedDiff R i (pairEmbed i ψ * f)` multiplies its output by
`pairEmbed i (divDiff2 (φ * ψ))`. -/
theorem mul_adjDividedDiff_mul_sq (i : Fin (n - 1)) (φ ψ : MvPolynomial (Fin 2) R) :
    let π := Algebra.lmul R (MvPolynomial (Fin n) R) (pairEmbed i φ) ∘ₗ adjDividedDiff R i ∘ₗ
      Algebra.lmul R (MvPolynomial (Fin n) R) (pairEmbed i ψ)
    π * π = Algebra.lmul R (MvPolynomial (Fin n) R) (pairEmbed i (divDiff2 (φ * ψ))) * π := by
  intro π
  refine LinearMap.ext fun f ↦ ?_
  change pairEmbed i φ * adjDividedDiff R i
      (pairEmbed i ψ * (pairEmbed i φ * adjDividedDiff R i (pairEmbed i ψ * f))) =
    pairEmbed i (divDiff2 (φ * ψ)) *
      (pairEmbed i φ * adjDividedDiff R i (pairEmbed i ψ * f))
  rw [show pairEmbed i ψ * (pairEmbed i φ * adjDividedDiff R i (pairEmbed i ψ * f)) =
      pairEmbed i (φ * ψ) * adjDividedDiff R i (pairEmbed i ψ * f) from by
        rw [map_mul (pairEmbed i)]; ring]
  rw [adjDividedDiff_pairEmbed_mul, adjDividedDiff_comp_adjDividedDiff, mul_zero, add_zero]
  ring

/-- When `divDiff2 (φ * ψ) = C μ`, the operator
`f ↦ pairEmbed i φ * adjDividedDiff R i (pairEmbed i ψ * f)` satisfies `π * π = μ • π`. -/
theorem mul_adjDividedDiff_mul_hecke (i : Fin (n - 1)) {φ ψ : MvPolynomial (Fin 2) R} {μ : R}
    (hdiv : divDiff2 (φ * ψ) = C μ) :
    let π := Algebra.lmul R (MvPolynomial (Fin n) R) (pairEmbed i φ) ∘ₗ adjDividedDiff R i ∘ₗ
      Algebra.lmul R (MvPolynomial (Fin n) R) (pairEmbed i ψ)
    π * π = μ • π := by
  intro π
  refine LinearMap.ext fun f ↦ ?_
  have hsq := LinearMap.congr_fun (mul_adjDividedDiff_mul_sq i φ ψ) f
  rw [hsq, hdiv]
  have hC : pairEmbed i (C μ : MvPolynomial (Fin 2) R) = C μ := by
    rw [pairEmbed_def, rename_C]
  change pairEmbed i (C μ) * π f = μ • π f
  rw [hC, MvPolynomial.smul_eq_C_mul]

end DegenerateAndFactored

end Papers.arxiv_2404_19395
