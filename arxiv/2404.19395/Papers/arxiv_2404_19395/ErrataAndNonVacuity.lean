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

public import Papers.arxiv_2404_19395.NonDegenerate
public import Papers.arxiv_2404_19395.VanishingQ0
public import Papers.arxiv_2404_19395.HeckeClassification
public import Papers.arxiv_2404_19395.SameIndexCommuting
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Formalization Notes Counterexamples, Repaired Introductory Theorem 2, and Joint Non-Vacuity

This module formalizes, under standard Lean axioms:
1. The `P = R = 0` canonical form with `Q = opT hπ` and `S = opR0 hπ` (Remark after
   `\ref{Tcan}`).
2. Counterexample to the literal display of the second introductory theorem (where "non-degenerate"
   was written instead of operators with vanishing `opQ0`), together with the repaired theorem
   (`intro_thm2_repaired`).
3. Forward and converse counterexamples to the literal Case (2) formula in Proposition
   `\ref{sameindex}` (which prints `(b - e) x` instead of `(b - e) y`).
4. Explicit counterexamples to the prose remarks following Proposition `\ref{sameindex}`:
   characteristic-2 invertibility when `b = c` and `e = 1`; non-commutation of symmetric
   `opT = 0` operators with Case (1) away from characteristic 2; commutation of Strict Case (2)
   with nonsymmetric `opT = 0` in characteristic 2; and commuting non-scalar `WithVanQ0Spec`
   families for `n = 4`.
5. Explicit joint non-vacuity witnesses on `Fin 4` and `Fin 5` over `ℚ` for `NonDegMainSpec`
   (Case (1) and Case (2)), `WithVanQ0Spec` (simultaneously exhibiting complement, isolated, and
   maximal-interval indices), and vanishing-`opT` families with non-constant `opR0`.

## Main declarations

* `Papers.arxiv_2404_19395.polDivDiffMap_zero_opT_zero_opR0`,
  `Papers.arxiv_2404_19395.existsUnique_zero_P_R_form`.
* `Papers.arxiv_2404_19395.intro_thm2_literal_counterexample`,
  `Papers.arxiv_2404_19395.intro_thm2_repaired`.
* `Papers.arxiv_2404_19395.sameindex_printed_case2_forward_counterexample`,
  `Papers.arxiv_2404_19395.sameindex_printed_case2_converse_counterexample`.
* `Papers.arxiv_2404_19395.remark_L549_char2_invertible_counterexample`,
  `Papers.arxiv_2404_19395.degenT_commute_prose_counterexample_rat`,
  `Papers.arxiv_2404_19395.degenT_commute_strictCase2_zmod2`,
  `Papers.arxiv_2404_19395.commuting_withvanQ0_families_counterexample_n4`.
* `Papers.arxiv_2404_19395.nonDegMainSpec_case1_witness_n4`,
  `Papers.arxiv_2404_19395.nonDegMainSpec_case2_witness_n4`,
  `Papers.arxiv_2404_19395.withVanQ0Spec_witness_n5`,
  `Papers.arxiv_2404_19395.degenT_witness_n4`.

## Source correspondence

* `main.tex`:
  - Introduction (second unnumbered theorem): `intro_thm2_literal_counterexample`,
    `intro_thm2_repaired`.
  - Section `\ref{CanQuad}` (Remark after `\ref{Tcan}`): `polDivDiffMap_zero_opT_zero_opR0`,
    `existsUnique_zero_P_R_form`.
  - Section `\ref{HecandCom}` (Proposition `\ref{sameindex}` & final remarks):
    `sameindex_printed_case2_forward_counterexample`,
    `sameindex_printed_case2_converse_counterexample`,
    `remark_L549_char2_invertible_counterexample`, `degenT_commute_prose_counterexample_rat`,
    `degenT_commute_strictCase2_zmod2`, `commuting_withvanQ0_families_counterexample_n4`.

## Formalization Notes

All compiled source discrepancies in the introduction and Section `\ref{HecandCom}` are
formally witnessed here under standard Lean axioms (`intro_thm2_literal_counterexample`,
`sameindex_printed_case2_forward_counterexample`, `sameindex_printed_case2_converse_counterexample`,
`remark_L549_char2_invertible_counterexample`, `degenT_commute_prose_counterexample_rat`,
`degenT_commute_strictCase2_zmod2`, `commuting_withvanQ0_families_counterexample_n4`).
-/

public section

namespace Papers.arxiv_2404_19395

open MvPolynomial TauCeti.BraidGroup

/-! ### 1. The `P = R = 0` Normalization Remark After Corollary `\ref{Tcan}` -/

section FourthForm

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **Remark after Corollary `\ref{Tcan}`**: Any polynomial divided difference operator `π`
equals `polDivDiffMap i 0 (opT hπ) 0 (opR0 hπ)` (normalization with `P = R = 0`). -/
theorem polDivDiffMap_zero_opT_zero_opR0 {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    π = polDivDiffMap i 0 (opT hπ) 0 (opR0 hπ) := by
  conv_lhs => rw [polDivDiffMap_opQ0_opR0 hπ]
  rw [polDivDiffMap_eq_firstForm i 0 (opT hπ) 0 (opR0 hπ), canonQ0_def, canonR0_def,
    opT_def, map_zero, map_zero, zero_add, add_zero]
  congr 1 <;> ring

/-- Uniqueness of the `P = R = 0` normalization from the Remark after Corollary `\ref{Tcan}`. -/
theorem existsUnique_zero_P_R_form {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    ∃! qs : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R,
      π = polDivDiffMap i 0 qs.1 0 qs.2 := by
  refine ⟨⟨opT hπ, opR0 hπ⟩, polDivDiffMap_zero_opT_zero_opR0 hπ, ?_⟩
  rintro ⟨Q', S'⟩ h
  have h1 := canonQ0_canonR0_eq_of_polDivDiffMap_eq
    ((polDivDiffMap_zero_opT_zero_opR0 hπ).symm.trans h)
  have hS : S' = opR0 hπ := by
    have hr := h1.2; rw [canonR0_def, canonR0_def] at hr; simpa using hr.symm
  have hQ : Q' = opT hπ := by
    have hq := h1.1; rw [canonQ0_def, canonQ0_def, hS] at hq
    simp only [map_zero, zero_add] at hq; linear_combination -hq
  exact Prod.ext hQ hS

end FourthForm

/-! ### 2. Private Evaluation Helpers for Counterexamples and Witnesses -/

section Helpers

variable {R : Type*}

private lemma coeff_fin2_add' [CommSemiring R] (p q : MvPolynomial (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d :=
  AddMonoidAlgebra.coeff_add p q ▸ rfl

private lemma coeff_fin2_C_mul_X_pow' [CommRing R] (c : R) (a b i j : ℕ) :
    (C c * X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R).coeff
      (Finsupp.single 0 i + Finsupp.single 1 j) = if a = i ∧ b = j then c else 0 := by
  have h : (C c * X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
    rw [mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      C_mul_monomial, mul_one]
  have hiff : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 i + Finsupp.single 1 j ↔ a = i ∧ b = j :=
    ⟨fun heq ↦ ⟨by simpa using DFunLike.congr_fun heq 0,
      by simpa using DFunLike.congr_fun heq 1⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  simp only [h, coeff_monomial, hiff]

private lemma isPos2_C_mul_X_zero' [CommSemiring R] (r : R) :
    IsPos2 (C r * X 0 : MvPolynomial (Fin 2) R) := by
  have h1 : (X 0 : MvPolynomial (Fin 2) R) = X 0 ^ 1 := (pow_one _).symm
  rw [h1, isPos2_iff]
  exact isPairPos_C_mul r ((isPos2_iff _).mp (isPos2_X_zero_pow (k := 1) Nat.one_pos))

private lemma isPos2_quad' [CommSemiring R] (r s : R) :
    IsPos2 (C r * X 0 ^ 2 + C s * X 0 : MvPolynomial (Fin 2) R) :=
  (isPos2_iff _).mpr (isPairPos_add
    (isPairPos_C_mul r ((isPos2_iff _).mp (isPos2_X_zero_pow (k := 2) (by decide))))
    ((isPos2_iff _).mp (isPos2_C_mul_X_zero' s)))

private lemma pairEmbed_C_eq'' {n : ℕ} [CommSemiring R] (i : Fin (n - 1)) (c : R) :
    pairEmbed i (C c : MvPolynomial (Fin 2) R) = C c := by
  rw [pairEmbed_def, rename_C]

private lemma smul_one_eq_polDivDiffMap' {n : ℕ} [CommRing R] (i : Fin (n - 1)) (μ : R) :
    (μ • (1 : Module.End R (MvPolynomial (Fin n) R))) = polDivDiffMap i 0 0 (C μ) 0 := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.smul_apply, one_apply_eq_self, polDivDiffMap_apply, map_zero, zero_mul,
    zero_add, add_zero, pairEmbed_C_eq'', smul_eq_C_mul]

private lemma one_eq_polDivDiffMap' {n : ℕ} [CommRing R] (i : Fin (n - 1)) :
    (1 : Module.End R (MvPolynomial (Fin n) R)) = polDivDiffMap i 0 0 1 0 := by
  simpa using smul_one_eq_polDivDiffMap' (R := R) i 1

private lemma isPolDivDiffOp_one {n : ℕ} [CommRing R] (i : Fin (n - 1)) :
    IsPolDivDiffOp i (1 : Module.End R (MvPolynomial (Fin n) R)) := by
  rw [one_eq_polDivDiffMap' i]
  exact isPolDivDiffOp_polDivDiffMap _ _ _ _ _

private lemma opQ0_one_eq_zero' {n : ℕ} [CommRing R] (i : Fin (n - 1))
    (hπ : IsPolDivDiffOp i (1 : Module.End R (MvPolynomial (Fin n) R))) :
    opQ0 hπ = 0 := by
  rw [opQ0_eq hπ (one_eq_polDivDiffMap' i), canonQ0_zero_zero]

private lemma opQ0_polDivDiffMap_eq' {n : ℕ} [CommRing R] {i : Fin (n - 1)}
    {Q₀ R₀ : MvPolynomial (Fin 2) R}
    (hπ : IsPolDivDiffOp i (polDivDiffMap i 0 Q₀ R₀ 0)) :
    opQ0 hπ = Q₀ := by
  rw [opQ0_eq hπ rfl, canonQ0_zero_zero]

private lemma opR0_polDivDiffMap_eq' {n : ℕ} [CommRing R] {i : Fin (n - 1)}
    {Q₀ R₀ : MvPolynomial (Fin 2) R}
    (hπ : IsPolDivDiffOp i (polDivDiffMap i 0 Q₀ R₀ 0)) :
    opR0 hπ = R₀ := by
  rw [opR0_eq hπ rfl, canonR0_zero_zero]

private lemma opT_polDivDiffMap_eq' {n : ℕ} [CommRing R] {i : Fin (n - 1)}
    {Q₀ R₀ : MvPolynomial (Fin 2) R}
    (hπ : IsPolDivDiffOp i (polDivDiffMap i 0 Q₀ R₀ 0)) :
    opT hπ = (X 0 - X 1) * R₀ + Q₀ := by
  rw [opT_def, opQ0_polDivDiffMap_eq', opR0_polDivDiffMap_eq']

private lemma factor_X0_eq_polDivDiffMap {n : ℕ} [CommRing R] (i : Fin (n - 1)) :
    polDivDiffMap i 0 (X 1 : MvPolynomial (Fin 2) R) 1 0 =
      Algebra.lmul R (MvPolynomial (Fin n) R) (pairEmbed i (1 : MvPolynomial (Fin 2) R)) ∘ₗ
        adjDividedDiff R i ∘ₗ
        Algebra.lmul R (MvPolynomial (Fin n) R) (pairEmbed i (X 0 : MvPolynomial (Fin 2) R)) := by
  rw [polDivDiffMap_mul_adjDividedDiff_mul]
  have hd : divDiff2 (X 0 : MvPolynomial (Fin 2) R) = 1 := by
    rw [divDiff2_eq_iff, swap2_X_zero, mul_one]
  rw [hd, swap2_X_zero, one_mul, mul_one]

private lemma factor_X0_sq_eq {n : ℕ} [CommRing R] (i : Fin (n - 1)) :
    polDivDiffMap i 0 (X 1 : MvPolynomial (Fin 2) R) 1 0 *
        polDivDiffMap i 0 (X 1 : MvPolynomial (Fin 2) R) 1 0 =
      (1 : R) • polDivDiffMap i 0 (X 1 : MvPolynomial (Fin 2) R) 1 0 := by
  rw [factor_X0_eq_polDivDiffMap]
  refine mul_adjDividedDiff_mul_hecke i ?_
  rw [one_mul, divDiff2_eq_iff, swap2_X_zero, C_1, mul_one]

private lemma divDiff2_X1_sq [CommRing R] :
    divDiff2 (X 1 ^ 2 : MvPolynomial (Fin 2) R) = -(X 0 + X 1) := by
  rw [divDiff2_eq_iff, map_pow, swap2_X_one]; ring

private lemma divDiff2_X1 [CommRing R] :
    divDiff2 (X 1 : MvPolynomial (Fin 2) R) = -1 := by
  rw [divDiff2_eq_iff, swap2_X_one]; ring

private lemma X1_ne_zero [CommRing R] [Nontrivial R] :
    (X 1 : MvPolynomial (Fin 2) R) ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval ![0, 1]) h0
  simp at hev

private lemma X0_ne_zero [CommRing R] [Nontrivial R] :
    (X 0 : MvPolynomial (Fin 2) R) ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
  simp at hev

private lemma factor_X0_ne_zero {n : ℕ} [CommRing R] [Nontrivial R]
    (i : Fin (n - 1)) :
    polDivDiffMap i 0 (X 1 : MvPolynomial (Fin 2) R) 1 0 ≠ 0 := fun h0 ↦ by
  have hz := congrArg (fun T : Module.End R (MvPolynomial (Fin n) R) ↦ T 1) h0
  simp only [polDivDiffMap_firstForm_one, LinearMap.zero_apply] at hz
  have h1 : (1 : MvPolynomial (Fin 2) R) = 0 :=
    pairEmbed_injective i (hz.trans (map_zero _).symm)
  have hev := congrArg (MvPolynomial.eval 0) h1
  simp at hev

private lemma polDivDiffMap_000S_ne_zero {n : ℕ} [CommRing R] (i : Fin (n - 1))
    {S : MvPolynomial (Fin 2) R} (hS : S ≠ 0) :
    polDivDiffMap i 0 0 0 S ≠ 0 := fun h0 ↦ hS <| by
  have h1 := congrArg (fun T : Module.End R (MvPolynomial (Fin n) R) ↦ T 1) h0
  simp only [polDivDiffMap_apply, map_zero, zero_mul, zero_add, map_one, mul_one,
    LinearMap.zero_apply] at h1
  exact pairEmbed_injective i (h1.trans (map_zero _).symm)

private lemma ne_smul_one_of_opQ0_ne_zero {n : ℕ} [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (hQ : opQ0 hπ ≠ 0) (μ : R) : π ≠ μ • 1 := fun heq ↦
  hQ (by rw [opQ0_eq hπ (heq.trans (smul_one_eq_polDivDiffMap' i μ)), canonQ0_zero_zero])

end Helpers

/-! ### 3. Counterexample and Repair for Introductory Theorem 2 (`main.tex` L87–89) -/

section IntroThm2

/-- **Counterexample to the literal display of Introductory Theorem 2** (`main.tex` L87–89,
`arXiv:2404.19395`): over `ℚ` with `n = 4`, the family
`π := ![1, polDivDiffMap 1 0 (X 1) 1 0, 1]` (where `π 1 f = ∂₁(x₂ f)`) satisfies all standing
hypotheses (`∀ i, IsPolDivDiffOp i (π i)`, `∀ i, π i ≠ 0`, quadratic and cubic braid relations,
and `∃ i₀, opQ0 (hπ i₀) = 0`), yet `π 1` is **non-degenerate** and is **not** a scalar multiple
of `1`, refuting the literal printed claim that all non-degenerate `π_i` equal `μ · Id`. -/
theorem intro_thm2_literal_counterexample :
    let π : Fin 3 → Module.End ℚ (MvPolynomial (Fin 4) ℚ) :=
      ![1, polDivDiffMap 1 0 (X 1) 1 0, 1]
    ∃ hπ : ∀ i, IsPolDivDiffOp i (π i),
      (∀ i, π i ≠ 0) ∧
      (∀ {i k : Fin 3}, (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i → π i ∘ₗ π k = π k ∘ₗ π i) ∧
      (∀ {i j : Fin 3}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j) ∧
      (∃ i₀, opQ0 (hπ i₀) = 0) ∧
      (IsNonDegenerateOp (hπ 1) ∧ ∀ μ : ℚ, π 1 ≠ μ • 1) := by
  intro π
  have hπ : ∀ i, IsPolDivDiffOp i (π i) := fun i ↦ by
    fin_cases i
    · exact isPolDivDiffOp_one 0
    · exact isPolDivDiffOp_polDivDiffMap 1 0 (X 1) 1 0
    · exact isPolDivDiffOp_one 2
  have hsq : π 1 * π 1 = (1 : ℚ) • π 1 := factor_X0_sq_eq 1
  have hQ1 : opQ0 (hπ 1) = X 1 := opQ0_polDivDiffMap_eq' (hπ 1)
  have hT1 : opT (hπ 1) = X 0 := by
    rw [opT_eq (hπ 1) rfl, polyT_def]; ring
  refine ⟨hπ, fun i ↦ ?_, fun hik ↦ commute_of_isPolDivDiffOp_of_dist_ge_two hik (hπ _) (hπ _),
    fun {i j} hij ↦ ?_, ⟨0, opQ0_one_eq_zero' 0 (hπ 0)⟩,
    ⟨(isNonDegenerateOp_iff (hπ 1)).mpr ⟨hQ1 ▸ X1_ne_zero, hT1 ▸ X0_ne_zero⟩,
      ne_smul_one_of_opQ0_ne_zero (hπ 1) (hQ1 ▸ X1_ne_zero)⟩⟩
  · fin_cases i
    · exact one_ne_zero
    · exact factor_X0_ne_zero 1
    · exact one_ne_zero
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · change (1 : Module.End ℚ _) ∘ₗ π 1 ∘ₗ 1 = π 1 ∘ₗ 1 ∘ₗ π 1
      change 1 * π 1 * 1 = π 1 * 1 * π 1
      rw [one_mul, mul_one, hsq, one_smul]
    · change π 1 ∘ₗ (1 : Module.End ℚ _) ∘ₗ π 1 = 1 ∘ₗ π 1 ∘ₗ 1
      change π 1 * 1 * π 1 = 1 * π 1 * 1
      rw [one_mul, mul_one, hsq, one_smul]

/-- **Repaired Introductory Theorem 2**: for `n ≥ 4`, a nonzero family of polynomial divided
difference operators over a field `K` satisfies the braid relations and has some vanishing `opQ0`
if and only if `WithVanQ0Spec hπ` holds (where the operators outside `I` equal `μ • 1`, the
isolated indices in `I` act by `φ ∂(ψ ·)`, and the intervals in `I` belong to Case (2) of
Theorem `\ref{main}`), yielding a two-parameter Hecke algebra representation `ℋ_{μ, 0}`. -/
theorem intro_thm2_repaired {n : ℕ} {K : Type*} [Field K] (hn : 4 ≤ n)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i)) :
    ((∀ {i k : Fin (n - 1)}, (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i → π i ∘ₗ π k = π k ∘ₗ π i) ∧
      (∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j) ∧
      ∃ i₀, opQ0 (hπ i₀) = 0) ↔
    WithVanQ0Spec hπ ∧
      ∃ μ : K, μ ≠ 0 ∧ (∀ i, π i * π i = μ • π i + (0 : K) • 1) ∧
        ∃ φ : TwoParameterHeckeAlgebra (CoxeterMatrix.A (n - 1)) K μ 0 →ₐ[K]
            Module.End K (MvPolynomial (Fin n) K),
          (∀ i, φ (TwoParameterHeckeAlgebra.u (CoxeterMatrix.A (n - 1)) μ 0 i) = π i) ∧
            φ.range = Algebra.adjoin K (Set.range π) :=
  ⟨fun h ↦ let hs := (withvanQ0 hn hne hπ).mp h; ⟨hs, withvanQ0_hecke hπ hs⟩,
   fun ⟨hs, _⟩ ↦ (withvanQ0 hn hne hπ).mpr hs⟩

end IntroThm2

/-! ### 4. Counterexamples to Literal Printed Case (2) of Proposition `\ref{sameindex}` -/

section SameIndexCounterexamples

/-- **Forward counterexample to literal printed Proposition `\ref{sameindex}` Case (2)**
(`main.tex` L535, `arXiv:2404.19395`): over `ℚ`, `n = 3`, `i = 0`, the commuting `IsMainOp` pair
`π f = y ∂₀ f + f` and `ϖ f = y ∂₀ f` (from the repaired Case (2) formula with `(b - e) y` at
`a = 0, b = 1, c = 0, d = 0, e = 0, lam = 1`) is non-collinear and commutes, yet fails all four
cases of the literal printed proposition with `(b - e) * X 0` in Case (2). -/
theorem sameindex_printed_case2_forward_counterexample :
    let π : Module.End ℚ (MvPolynomial (Fin 3) ℚ) := polDivDiffMap 0 0 (X 1) 1 0
    let ϖ : Module.End ℚ (MvPolynomial (Fin 3) ℚ) := polDivDiffMap 0 0 (X 1) 0 0
    ∃ (hπ : IsPolDivDiffOp 0 π) (hϖ : IsPolDivDiffOp 0 ϖ),
      IsMainOp hπ ∧ IsMainOp hϖ ∧ (∀ lam : ℚ, ϖ ≠ lam • π) ∧ π ∘ₗ ϖ = ϖ ∘ₗ π ∧
      ¬ ((∃ a b c d e a' b' c' d' e' : ℚ,
            IsExtendedCase1Op hπ a b c d e ∧ IsExtendedCase1Op hϖ a' b' c' d' e' ∧
              c - b + 2 * e = 0 ∧ c' - b' + 2 * e' = 0) ∨
         (∃ a b c d e lam : ℚ, a * d = b * c ∧ b ≠ c ∧ b - c ≠ 2 * e ∧ lam ≠ 0 ∧
            π = polDivDiffMap 0 0
              (C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 0 + C d) (C (b - c - e)) 0 ∧
            ϖ = lam • polDivDiffMap 0 0
              (C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 0 + C d) (C (-e)) 0) ∨
         (∃ a b c d lam : ℚ, a ≠ 0 ∧ b ≠ c ∧ a * d = b * c ∧ lam ≠ 0 ∧
            π = polDivDiffMap 0 0 (C a * X 0 ^ 2 + C (b + c) * X 0 + C d)
              (-(C a * X 0 + C c)) 0 ∧
            ϖ = lam • polDivDiffMap 0 0 (C a * X 0 ^ 2 + C (b + c) * X 0 + C d)
              (-(C a * X 0 + C b)) 0) ∨
         (∃ a b c d lam : ℚ, a ≠ 0 ∧ b ≠ c ∧ a * d = b * c ∧ lam ≠ 0 ∧
            π = polDivDiffMap 0 0 (C a * X 1 ^ 2 + C (b + c) * X 1 + C d)
              (C a * X 1 + C b) 0 ∧
            ϖ = lam • polDivDiffMap 0 0 (C a * X 1 ^ 2 + C (b + c) * X 1 + C d)
              (C a * X 1 + C c) 0)) := by
  intro π ϖ
  have hπ : IsPolDivDiffOp 0 π := isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hϖ : IsPolDivDiffOp 0 ϖ := isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hextπ : IsExtendedCase1Op hπ 0 1 0 0 0 := by
    have hπ3 : π = polDivDiffMap 0 (X 0) 0 0 0 := by
      rw [polDivDiffMap_eq_firstForm 0 (X 0) 0 0 0, canonQ0_def, canonR0_def]
      have hd : divDiff2 (X 0 : MvPolynomial (Fin 2) ℚ) = 1 := by
        rw [divDiff2_eq_iff, swap2_X_zero, mul_one]
      simp only [swap2_X_zero, hd, mul_zero, sub_zero, add_zero, zero_add]
      rfl
    have hthird := polDivDiffMap_thirdForm_inj (opQSub_isPos2 hπ) isPos2_zero
      (opRPlus_isPos2 hπ) isPos2_zero ((polDivDiffMap_opThird hπ).symm.trans hπ3)
    refine (isExtendedCase1Op_iff _ _ _ _ _ _).mpr
      ⟨Or.inr (Or.inl one_ne_zero), by ring, ?_, by rw [hthird.2.1]; simp, hthird.2.2⟩
    rw [hthird.1]; simp
  have hextϖ : IsExtendedCase1Op hϖ 0 0 1 0 (-1) := by
    have hϖ3 : ϖ = polDivDiffMap 0 (X 0 + X 1) (C (-1) * X 0) 0 0 := by
      rw [polDivDiffMap_eq_firstForm 0 (X 0 + X 1) (C (-1) * X 0) 0 0, canonQ0_def, canonR0_def]
      have hd : divDiff2 (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
        rw [divDiff2_eq_iff, map_add, swap2_X_zero, swap2_X_one]; ring
      rw [hd]
      simp only [map_add, swap2_X_zero, swap2_X_one, mul_zero, sub_zero, zero_add, map_neg, C_1]
      change polDivDiffMap 0 0 (X 1) 0 0 = _
      congr 1; ring
    have hthird := polDivDiffMap_thirdForm_inj (opQSub_isPos2 hϖ) (isPos2_C_mul_X_zero' (-1))
      (opRPlus_isPos2 hϖ) isPos2_zero ((polDivDiffMap_opThird hϖ).symm.trans hϖ3)
    refine (isExtendedCase1Op_iff _ _ _ _ _ _).mpr
      ⟨Or.inr (Or.inr (Or.inl one_ne_zero)), by ring, ?_, hthird.2.1, hthird.2.2⟩
    rw [hthird.1]; simp
  have hns : ∀ lam : ℚ, ϖ ≠ lam • π := fun lam h ↦ by
    have h1 := congrArg (fun T : Module.End ℚ (MvPolynomial (Fin 3) ℚ) ↦ T 1) h
    simp only [ϖ, π, polDivDiffMap_firstForm_one, map_zero, LinearMap.smul_apply, map_one] at h1
    have hlam0 : lam = 0 := by
      have hev := congrArg (MvPolynomial.eval 0) h1
      simpa using hev.symm
    subst hlam0; rw [zero_smul] at h
    exact X1_ne_zero ((opQ0_polDivDiffMap_eq' hϖ).symm.trans
      ((opQ0_eq_zero_and_opT_eq_zero_iff_eq_zero hϖ).mpr h).1)
  have hcomm : π ∘ₗ ϖ = ϖ ∘ₗ π := by
    rw [commute_iff_of_isPolDivDiffOp hπ hϖ, opQ0_polDivDiffMap_eq', opQ0_polDivDiffMap_eq',
      opR0_polDivDiffMap_eq', opR0_polDivDiffMap_eq', divDiff2_X1, divDiff2_one, map_zero]
    simp
  refine ⟨hπ, hϖ, (isMainOp_iff hπ).mpr (Or.inl ⟨_, _, _, _, _, hextπ⟩),
    (isMainOp_iff hϖ).mpr (Or.inl ⟨_, _, _, _, _, hextϖ⟩), hns, hcomm, ?_⟩
  rintro (⟨a, b, c, d, e, _, _, _, _, _, hext1, _, h0, _⟩ |
      ⟨a, b, c, d, e, _, _, _, _, _, hπeq, _⟩ |
      ⟨a, b, c, d, _, ha, _, _, _, hπeq, _⟩ |
      ⟨a, b, c, d, _, ha, _, _, _, hπeq, _⟩)
  · have hd := divDiff2_opQ0_of_isExtendedCase1Op hext1
    rw [opQ0_polDivDiffMap_eq', divDiff2_X1, h0, C_0] at hd
    have hev := congrArg (MvPolynomial.eval 0) hd
    simp at hev
  · have hQ := (canonQ0_canonR0_eq_of_polDivDiffMap_eq hπeq).1
    rw [canonQ0_zero_zero, canonQ0_zero_zero] at hQ
    have h00 := congrArg (MvPolynomial.eval ![0, 0]) hQ
    have h01 := congrArg (MvPolynomial.eval ![0, 1]) hQ
    simp only [eval_add, eval_mul, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add] at h00 h01
    exact one_ne_zero (h01.trans h00.symm)
  · have hR := (canonQ0_canonR0_eq_of_polDivDiffMap_eq hπeq).2
    rw [canonR0_zero_zero, canonR0_zero_zero] at hR
    have h00 := congrArg (MvPolynomial.eval ![0, 0]) hR
    have h10 := congrArg (MvPolynomial.eval ![1, 0]) hR
    simp at h00 h10
    exact ha (by linarith)
  · have hR := (canonQ0_canonR0_eq_of_polDivDiffMap_eq hπeq).2
    rw [canonR0_zero_zero, canonR0_zero_zero] at hR
    have h00 := congrArg (MvPolynomial.eval ![0, 0]) hR
    have h01 := congrArg (MvPolynomial.eval ![0, 1]) hR
    simp at h00 h01
    exact ha (by linarith)

/-- **Converse counterexample to literal printed Proposition `\ref{sameindex}` Case (2)**
(`main.tex` L535, `arXiv:2404.19395`): taking the valid parameters `(a, b, c, d, e, lam) =
(1, 2, 1, 2, 0, 1)` (`ad = bc`, `b ≠ c`, `b - c ≠ 2e`, `lam ≠ 0`), the literal printed formula
`π_bad k = polDivDiffMap k 0 (X 0 * X 1 + 3 * X 0 + 2) 1 0` (from `(b - e) * X 0`) has
`opT (hπ k) = X 0 * X 1 + 4 * X 0 - X 1 + 2`, failing `IsMainOp` and failing the cubic braid
relation on `n = 3`. -/
theorem sameindex_printed_case2_converse_counterexample :
    let a : ℚ := 1; let b : ℚ := 2; let c : ℚ := 1; let d : ℚ := 2
    let e : ℚ := 0; let lam : ℚ := 1
    let Q_bad : MvPolynomial (Fin 2) ℚ :=
      C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 0 + C d
    let π_bad : Fin 2 → Module.End ℚ (MvPolynomial (Fin 3) ℚ) :=
      fun k ↦ polDivDiffMap k 0 Q_bad (C (b - c - e)) 0
    let ϖ_bad : Module.End ℚ (MvPolynomial (Fin 3) ℚ) :=
      lam • polDivDiffMap 0 0 Q_bad (C (-e)) 0
    a * d = b * c ∧ b ≠ c ∧ b - c ≠ 2 * e ∧ lam ≠ 0 ∧
      (∃ hπ : ∀ k, IsPolDivDiffOp k (π_bad k), ∀ k, ¬ IsMainOp (hπ k)) ∧
      π_bad 0 ∘ₗ ϖ_bad = ϖ_bad ∘ₗ π_bad 0 ∧
      π_bad 0 ∘ₗ π_bad 1 ∘ₗ π_bad 0 ≠ π_bad 1 ∘ₗ π_bad 0 ∘ₗ π_bad 1 := by
  intro a b c d e lam Q_bad π_bad ϖ_bad
  have hπ : ∀ k, IsPolDivDiffOp k (π_bad k) := fun k ↦ isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hT_bad : ∀ k, opT (hπ k) = C 1 * X 0 * X 1 + C 4 * X 0 + C (-1) * X 1 + C 2 := fun k ↦ by
    rw [opT_polDivDiffMap_eq' (hπ k)]
    simp only [Q_bad, a, b, c, d, e, map_add, map_sub, map_neg, map_zero, C_1, map_ofNat]
    ring
  have hnot : ∀ k, ¬ IsMainOp (hπ k) := fun k hm ↦ by
    have hadbc : ∀ a' b' c' d' : ℚ, a' * d' = b' * c' →
        opT (hπ k) = C a' * X 0 * X 1 + C b' * X 0 + C c' * X 1 + C d' → False := by
      intro a' b' c' d' had hT'
      obtain ⟨h11, h10, h01, h00⟩ : 1 = a' ∧ 4 = b' ∧ -1 = c' ∧ 2 = d' := by
        have hc (i j : ℕ) := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦
          p.coeff (Finsupp.single 0 i + Finsupp.single 1 j)) ((hT_bad k).symm.trans hT')
        have hw : ∀ u v w z : ℚ,
            (C u * X 0 * X 1 + C v * X 0 + C w * X 1 + C z : MvPolynomial (Fin 2) ℚ) =
              C u * X 0 ^ 1 * X 1 ^ 1 + C v * X 0 ^ 1 * X 1 ^ 0 +
                C w * X 0 ^ 0 * X 1 ^ 1 + C z * X 0 ^ 0 * X 1 ^ 0 := fun _ _ _ _ ↦ by simp
        rw [hw, hw] at hc
        simp only [coeff_fin2_add', coeff_fin2_C_mul_X_pow'] at hc
        exact ⟨by simpa using hc 1 1, by simpa using hc 1 0,
          by simpa using hc 0 1, by simpa using hc 0 0⟩
      rw [← h11, ← h10, ← h01, ← h00] at had
      norm_num at had
    rcases (isMainOp_iff (hπ k)).mp hm with ⟨a', b', c', d', e', h1⟩ |
        ⟨a', b', c', d', h3⟩ | ⟨a', b', c', d', h4⟩
    · obtain ⟨_, had, hPS, hQS, hRP⟩ := (isExtendedCase1Op_iff _ _ _ _ _ _).mp h1
      exact hadbc a' b' c' d' had (otherforms_case1 (hπ k) hPS hQS hRP).2.2.2.2
    · obtain ⟨_, had, hPS, hQS, hRP⟩ := (isStrictCase2Row3Op_iff _ _ _ _ _).mp h3
      rcases otherforms_case2 (hπ k)
          ((isCase2ThirdForm_iff _ _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨hPS, hQS, hRP⟩))))
        with ⟨_, _, _, _, hT'⟩ | ⟨_, _, _, _, hT'⟩ | ⟨_, _, _, _, hT'⟩ | ⟨_, _, _, _, hT'⟩ <;>
        exact hadbc a' b' c' d' had hT'
    · obtain ⟨_, had, hPS, hQS, hRP⟩ := (isStrictCase2Row4Op_iff _ _ _ _ _).mp h4
      rcases otherforms_case2 (hπ k)
          ((isCase2ThirdForm_iff _ _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨hPS, hQS, hRP⟩))))
        with ⟨_, _, _, _, hT'⟩ | ⟨_, _, _, _, hT'⟩ | ⟨_, _, _, _, hT'⟩ | ⟨_, _, _, _, hT'⟩ <;>
        exact hadbc a' b' c' d' had hT'
  have hcomm : π_bad 0 ∘ₗ ϖ_bad = ϖ_bad ∘ₗ π_bad 0 := by
    have h1 : ϖ_bad = π_bad 0 - (1 : ℚ) • 1 := by
      simp only [ϖ_bad, π_bad, lam, b, c, e, one_smul]
      refine LinearMap.ext fun f ↦ ?_
      simp only [LinearMap.sub_apply, one_apply_eq_self, polDivDiffMap_apply, map_zero, zero_mul,
        zero_add, add_zero, neg_zero, pairEmbed_C_eq'']
      have hsub : (C ((2 : ℚ) - 1 - 0) : MvPolynomial (Fin 3) ℚ) = 1 := by norm_num
      rw [hsub]; ring
    rw [h1]
    ext f; simp
  have hnbraid : π_bad 0 ∘ₗ π_bad 1 ∘ₗ π_bad 0 ≠ π_bad 1 ∘ₗ π_bad 0 ∘ₗ π_bad 1 := fun hbr ↦ by
    have hQ0 : opQ0 (hπ 0) ≠ 0 := by
      rw [opQ0_polDivDiffMap_eq']; intro h0
      have hev := congrArg (MvPolynomial.eval ![0, 0]) h0; simp [Q_bad, d] at hev
    have hQ1 : opQ0 (hπ 1) ≠ 0 := by
      rw [opQ0_polDivDiffMap_eq']; intro h0
      have hev := congrArg (MvPolynomial.eval ![0, 0]) h0; simp [Q_bad, d] at hev
    have hrel := (relswithT_of_cubicBraid (i := 0) (j := 1) rfl (hπ 0) (hπ 1) hQ0 hQ1 hbr).1
    rw [hT_bad 0, embedXZ_def, embedYX_def, embedYZ_def, embedXY_def] at hrel
    have hev := congrArg (MvPolynomial.eval (![1, 2, 0] : Fin 3 → ℚ)) hrel
    simp at hev
    norm_num at hev
  exact ⟨by norm_num [a, b, c, d], by norm_num [b, c], by norm_num [b, c, e],
    by norm_num [lam], ⟨hπ, hnot⟩, hcomm, hnbraid⟩

end SameIndexCounterexamples

/-! ### 5. Counterexamples to the Remarks Following Proposition `\ref{sameindex}` -/

section RemarksAfterSameIndex

/-- **Counterexample to the Remark at `main.tex` L549 in characteristic 2**:
Over `ZMod 2`, `n = 3`, `i = 0`, the Extended Case (1) operator `π f = (X 0 + X 1 + 1) * ∂₀ f + f`
has parameters `(a, b, c, d, e) = (0, 0, 0, 1, 1)` satisfying `c - b + 2 * e = 0` (Case (1) of
Proposition `\ref{sameindex}`, commuting with the distinct Case (1) operator `ϖ f = ∂₀ f`),
symmetric `opQ0 hπ`, and `b = c`, yet `e ≠ 0`, `e ≠ b - c`, and `IsUnit π` (`π * π = 1`),
disproving the universal prose claim `"invertible when b ≠ c, and not otherwise"` in
characteristic 2. -/
theorem remark_L549_char2_invertible_counterexample :
    let π : Module.End (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2)) :=
      polDivDiffMap 0 0 (X 0 + X 1 + 1) 1 0
    let ϖ : Module.End (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2)) :=
      polDivDiffMap 0 0 1 0 0
    ∃ (hπ : IsPolDivDiffOp 0 π) (hϖ : IsPolDivDiffOp 0 ϖ),
      IsExtendedCase1Op hπ 0 0 0 1 1 ∧ IsExtendedCase1Op hϖ 0 0 0 1 0 ∧
      (0 - 0 + 2 * (1 : ZMod 2) = 0 ∧ 0 - 0 + 2 * (0 : ZMod 2) = 0) ∧
      (opQ0 hπ).IsSymmetric ∧ (∀ lam : ZMod 2, ϖ ≠ lam • π) ∧ π ∘ₗ ϖ = ϖ ∘ₗ π ∧
      ((0 : ZMod 2) = 0 ∧ IsUnit π ∧ π * π = 1) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 : (2 : ZMod 2) = 0 := by simpa using ZMod.natCast_self 2
  have h2p : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
    rw [← map_ofNat (C : ZMod 2 →+* MvPolynomial (Fin 2) (ZMod 2)) 2, h2, map_zero]
  have hneg : ∀ p : MvPolynomial (Fin 2) (ZMod 2), -p = p := fun p ↦
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2p, zero_mul])
  intro π ϖ
  have hπ : IsPolDivDiffOp 0 π := isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hϖ : IsPolDivDiffOp 0 ϖ := isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hextπ : IsExtendedCase1Op hπ 0 0 0 1 1 := by
    have hπ3 : π = polDivDiffMap 0 (-X 0 + 1) (C 1 * X 0) 0 0 := by
      rw [polDivDiffMap_eq_firstForm 0 (-X 0 + 1) (C 1 * X 0) 0 0, canonQ0_def, canonR0_def]
      have hd : divDiff2 (-X 0 + 1 : MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
        rw [divDiff2_eq_iff, map_add, map_neg, map_one, swap2_X_zero, hneg (X 0), hneg (X 1)]
        ring
      rw [hd]
      simp only [map_add, map_neg, map_one, swap2_X_zero, one_mul, mul_zero, sub_zero,
        zero_add]
      change polDivDiffMap 0 0 (X 0 + X 1 + 1) 1 0 = _
      congr 1
      rw [hneg (X 1)]; ring
    have hthird := polDivDiffMap_thirdForm_inj (opQSub_isPos2 hπ) (isPos2_C_mul_X_zero' 1)
      (opRPlus_isPos2 hπ) isPos2_zero ((polDivDiffMap_opThird hπ).symm.trans hπ3)
    refine (isExtendedCase1Op_iff _ _ _ _ _ _).mpr
      ⟨Or.inr (Or.inr (Or.inr one_ne_zero)), by ring, ?_, hthird.2.1, hthird.2.2⟩
    rw [hthird.1]; simp [hneg]
  have hextϖ : IsExtendedCase1Op hϖ 0 0 0 1 0 := by
    have hϖ3 : ϖ = polDivDiffMap 0 1 0 0 0 := by
      rw [polDivDiffMap_eq_firstForm 0 1 0 0 0, canonQ0_def, canonR0_def]
      simp; rfl
    have hthird := polDivDiffMap_thirdForm_inj (opQSub_isPos2 hϖ) isPos2_zero
      (opRPlus_isPos2 hϖ) isPos2_zero ((polDivDiffMap_opThird hϖ).symm.trans hϖ3)
    refine (isExtendedCase1Op_iff _ _ _ _ _ _).mpr
      ⟨Or.inr (Or.inr (Or.inr one_ne_zero)), by ring, ?_, by rw [hthird.2.1]; simp, hthird.2.2⟩
    rw [hthird.1]; simp
  obtain ⟨hneπ, hadπ, hPSπ, hQSπ, hRPπ⟩ := (isExtendedCase1Op_iff _ _ _ _ _ _).mp hextπ
  have hsq : π * π = ((0 : ZMod 2) - 0) • π + ((1 : ZMod 2) * (1 + 0 - 0)) • 1 :=
    hecke_rel_of_case1 hπ hneπ hadπ one_ne_zero (by simp) hPSπ hQSπ hRPπ
  have hsq1 : π * π = 1 := by simpa using hsq
  have hunit : IsUnit π := isUnit_of_hecke_ne π 0 0 1 one_ne_zero (by simp) hsq
  have hns : ∀ lam : ZMod 2, ϖ ≠ lam • π := fun lam h ↦ by
    have h1 := congrArg (fun T : Module.End (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2)) ↦ T 1) h
    simp only [ϖ, π, polDivDiffMap_firstForm_one, map_zero, LinearMap.smul_apply, map_one] at h1
    have hlam0 : lam = 0 := by
      have hev := congrArg (MvPolynomial.eval 0) h1
      simpa using hev.symm
    subst hlam0; rw [zero_smul] at h
    have hQ : (1 : MvPolynomial (Fin 2) (ZMod 2)) = 0 :=
      (opQ0_polDivDiffMap_eq' hϖ).symm.trans
        ((opQ0_eq_zero_and_opT_eq_zero_iff_eq_zero hϖ).mpr h).1
    have hev := congrArg (MvPolynomial.eval 0) hQ
    simp at hev
  have hcomm : π ∘ₗ ϖ = ϖ ∘ₗ π := by
    rw [commute_iff_of_isPolDivDiffOp hπ hϖ, divDiff2_opQ0_of_isExtendedCase1Op hextπ,
      divDiff2_opQ0_of_isExtendedCase1Op hextϖ, divDiff2_opR0_of_isExtendedCase1Op hextπ,
      divDiff2_opR0_of_isExtendedCase1Op hextϖ]
    simp [h2]
  exact ⟨hπ, hϖ, hextπ, hextϖ, ⟨by simpa using h2, by simp⟩,
    (isExtendedCase1Op_isSymmetric_opQ0_iff hextπ).mpr (by simpa using h2), hns, hcomm,
    rfl, hunit, hsq1⟩

/-- **Counterexample to the Remark at `main.tex` L551 away from characteristic 2**:
Over `ℚ`, `n = 3`, `i = 0`, the Case (1) operator `π = ∂₀` (`a=b=c=0, d=1, e=0`, symmetric
`opQ0 = 1`, vanishing `divDiff2 (opR0)`) and the vanishing-`opT` operator `ϖ = s₀` (`opR0 = 1`,
symmetric) satisfy every prose hypothesis of L551, yet fail to commute (`π ∘ₗ ϖ ≠ ϖ ∘ₗ π`). -/
theorem degenT_commute_prose_counterexample_rat :
    let π : Module.End ℚ (MvPolynomial (Fin 3) ℚ) := polDivDiffMap 0 0 1 0 0
    let ϖ : Module.End ℚ (MvPolynomial (Fin 3) ℚ) := polDivDiffMap 0 0 0 0 1
    ∃ (hπ : IsPolDivDiffOp 0 π) (hϖ : IsPolDivDiffOp 0 ϖ),
      IsExtendedCase1Op hπ 0 0 0 1 0 ∧ (0 - 0 + 2 * (0 : ℚ) = 0) ∧
      (opQ0 hπ).IsSymmetric ∧ divDiff2 (opR0 hπ) = 0 ∧
      ϖ ≠ 0 ∧ opT hϖ = 0 ∧ (opR0 hϖ).IsSymmetric ∧ π ∘ₗ ϖ ≠ ϖ ∘ₗ π := by
  intro π ϖ
  have hπ : IsPolDivDiffOp 0 π := isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hϖ : IsPolDivDiffOp 0 ϖ := isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hext : IsExtendedCase1Op hπ 0 0 0 1 0 := by
    have hπ3 : π = polDivDiffMap 0 1 0 0 0 := by
      rw [polDivDiffMap_eq_firstForm 0 1 0 0 0, canonQ0_def, canonR0_def]
      simp; rfl
    have hthird := polDivDiffMap_thirdForm_inj (opQSub_isPos2 hπ) isPos2_zero
      (opRPlus_isPos2 hπ) isPos2_zero ((polDivDiffMap_opThird hπ).symm.trans hπ3)
    refine (isExtendedCase1Op_iff _ _ _ _ _ _).mpr
      ⟨Or.inr (Or.inr (Or.inr one_ne_zero)), by ring, ?_, by rw [hthird.2.1]; simp, hthird.2.2⟩
    rw [hthird.1]; simp
  have hϖ0 : ϖ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun T : Module.End ℚ (MvPolynomial (Fin 3) ℚ) ↦ T 1) h0
    simp [ϖ, polDivDiffMap_apply] at h1
  have hTϖ : opT hϖ = 0 := by rw [opT_eq hϖ rfl, polyT_def]; simp
  have hRϖ : opR0 hϖ = 1 := by rw [opR0_eq hϖ rfl, canonR0_def]; simp
  exact ⟨hπ, hϖ, hext, by ring, (isExtendedCase1Op_isSymmetric_opQ0_iff hext).mpr (by ring),
    divDiff2_opR0_of_isExtendedCase1Op hext, hϖ0, hTϖ,
    (isSymmetric_finTwo_iff _).mpr (by rw [hRϖ, map_one]),
    not_commute_main_degenT_of_two_ne_zero two_ne_zero hπ hϖ
      ((isMainOp_iff hπ).mpr (Or.inl ⟨_, _, _, _, _, hext⟩)) hϖ0 hTϖ⟩

/-- **Counterexample to the Remark at `main.tex` L551 in characteristic 2**:
Over `ZMod 2`, `n = 3`, `i = 0`, the Strict Case (2) Row 3 operator
`π f = X 1 ^ 2 * ∂₀ f + X 1 * f` (`a = 1, b = c = d = 0`) and the vanishing-`opT` operator
`ϖ f = X 1 ^ 2 * s₀ f` (`opR0 hϖ = X 1 ^ 2`) satisfy `π ∘ₗ ϖ = ϖ ∘ₗ π`, even though `π` does
not belong to Extended Case (1), `opQ0 hπ` is not symmetric, `divDiff2 (opR0 hπ) ≠ 0`, and
`opR0 hϖ` is not symmetric. -/
theorem degenT_commute_strictCase2_zmod2 :
    let π : Module.End (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2)) :=
      polDivDiffMap 0 0 (X 1 ^ 2) (X 1) 0
    let ϖ : Module.End (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2)) :=
      polDivDiffMap 0 0 0 0 (X 1 ^ 2)
    ∃ (hπ : IsPolDivDiffOp 0 π) (hϖ : IsPolDivDiffOp 0 ϖ),
      IsStrictCase2Row3Op hπ 1 0 0 0 ∧ (∀ a b c d e : ZMod 2, ¬ IsExtendedCase1Op hπ a b c d e) ∧
      ¬ (opQ0 hπ).IsSymmetric ∧ divDiff2 (opR0 hπ) ≠ 0 ∧
      ϖ ≠ 0 ∧ opT hϖ = 0 ∧ ¬ (opR0 hϖ).IsSymmetric ∧ π ∘ₗ ϖ = ϖ ∘ₗ π := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 : (2 : ZMod 2) = 0 := by simpa using ZMod.natCast_self 2
  have h2p : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
    rw [← map_ofNat (C : ZMod 2 →+* MvPolynomial (Fin 2) (ZMod 2)) 2, h2, map_zero]
  have hneg : ∀ p : MvPolynomial (Fin 2) (ZMod 2), -p = p := fun p ↦
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2p, zero_mul])
  intro π ϖ
  have hπ : IsPolDivDiffOp 0 π := isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hϖ : IsPolDivDiffOp 0 ϖ := isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hr3 : IsStrictCase2Row3Op hπ 1 0 0 0 := by
    have hπ3 : π = polDivDiffMap 0 (X 0 ^ 2) 0 (C (-1) * X 0) 0 := by
      rw [polDivDiffMap_eq_firstForm 0 (X 0 ^ 2) 0 (C (-1) * X 0) 0, canonQ0_def, canonR0_def]
      have hd : divDiff2 (X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) = X 0 + X 1 := by
        rw [divDiff2_eq_iff, map_pow, swap2_X_zero]; ring
      rw [hd]
      simp only [map_pow, swap2_X_zero, add_zero, mul_zero, sub_zero, map_neg, C_1]
      change polDivDiffMap 0 0 (X 1 ^ 2) (X 1) 0 = _
      congr 1; ring
    have hthird := polDivDiffMap_thirdForm_inj (opQSub_isPos2 hπ) isPos2_zero
      (opRPlus_isPos2 hπ) (isPos2_C_mul_X_zero' (-1)) ((polDivDiffMap_opThird hπ).symm.trans hπ3)
    refine (isStrictCase2Row3Op_iff _ _ _ _ _).mpr ⟨one_ne_zero, by ring, ?_, ?_, hthird.2.2⟩
    · rw [hthird.1]; simp
    · rw [hthird.2.1]; simp
  have hnot_ext : ∀ a b c d e : ZMod 2, ¬ IsExtendedCase1Op hπ a b c d e := fun a b c d e hext ↦ by
    have hd1 := divDiff2_opR0_of_isExtendedCase1Op hext
    have hd2 := divDiff2_opR0_of_isStrictCase2Row3Op hr3
    rw [hd1] at hd2
    have hev := congrArg (MvPolynomial.eval 0) hd2
    simp at hev
  have hQ_nsym : ¬ (opQ0 hπ).IsSymmetric := fun hs ↦ by
    rw [opQ0_polDivDiffMap_eq'] at hs
    have hsw := (isSymmetric_finTwo_iff _).mp hs
    rw [map_pow, swap2_X_one] at hsw
    have hev := congrArg (MvPolynomial.eval ![1, 0]) hsw
    simp at hev
  have hdR_ne : divDiff2 (opR0 hπ) ≠ 0 := by
    rw [divDiff2_opR0_of_isStrictCase2Row3Op hr3]
    intro h0; have hev := congrArg (MvPolynomial.eval 0) h0; simp at hev
  have hϖ0 : ϖ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun T : Module.End (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2)) ↦ T 1) h0
    simp only [ϖ, polDivDiffMap_apply, map_zero, zero_mul, zero_add, map_one, mul_one,
      LinearMap.zero_apply] at h1
    have h2' : (X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 :=
      pairEmbed_injective 0 (h1.trans (map_zero _).symm)
    have hev := congrArg (MvPolynomial.eval ![0, 1]) h2'
    simp at hev
  have hTϖ : opT hϖ = 0 := by rw [opT_eq hϖ rfl, polyT_def]; simp
  have hRϖ : opR0 hϖ = X 1 ^ 2 := by rw [opR0_eq hϖ rfl, canonR0_def]; simp
  have hR_nsym : ¬ (opR0 hϖ).IsSymmetric := fun hs ↦ by
    rw [hRϖ] at hs
    have hsw := (isSymmetric_finTwo_iff _).mp hs
    rw [map_pow, swap2_X_one] at hsw
    have hev := congrArg (MvPolynomial.eval ![1, 0]) hsw
    simp at hev
  have hcomm : π ∘ₗ ϖ = ϖ ∘ₗ π := by
    rw [commute_strictCase2Row3_degenT_charTwo_iff h2 hπ hϖ hϖ0 hTϖ hr3]
    refine ⟨rfl, ?_⟩
    rw [opQ0_polDivDiffMap_eq', hRϖ, divDiff2_X1_sq, C_1, one_mul, hneg (X 0 + X 1),
      sub_eq_add_neg, hneg (X 1)]
    ring
  exact ⟨hπ, hϖ, hr3, hnot_ext, hQ_nsym, hdR_ne, hϖ0, hTϖ, hR_nsym, hcomm⟩

/-- **Counterexample to the final Remark at `main.tex` L553**:
Over `ℚ`, `n = 4`, the families `π := ![polDivDiffMap 0 0 (X 1) 1 0, 1, 1]` and
`ϖ := ![1, 1, polDivDiffMap 2 0 (X 1) 1 0]` both satisfy `WithVanQ0Spec` (all quadratic and
cubic braid relations, nonzero, some vanishing `opQ0`), commute globally (`∀ i j, π i ∘ₗ ϖ j =
ϖ j ∘ₗ π i`), yet neither family consists solely of scalar multiples of `1`. -/
theorem commuting_withvanQ0_families_counterexample_n4 :
    let π : Fin 3 → Module.End ℚ (MvPolynomial (Fin 4) ℚ) :=
      ![polDivDiffMap 0 0 (X 1) 1 0, 1, 1]
    let ϖ : Fin 3 → Module.End ℚ (MvPolynomial (Fin 4) ℚ) :=
      ![1, 1, polDivDiffMap 2 0 (X 1) 1 0]
    ∃ (hπ : ∀ i, IsPolDivDiffOp i (π i)) (hϖ : ∀ j, IsPolDivDiffOp j (ϖ j)),
      (∀ i, π i ≠ 0) ∧ (∀ j, ϖ j ≠ 0) ∧
      WithVanQ0Spec hπ ∧ WithVanQ0Spec hϖ ∧
      (∀ i j : Fin 3, π i ∘ₗ ϖ j = ϖ j ∘ₗ π i) ∧
      ((∃ i, ∀ μ : ℚ, π i ≠ μ • 1) ∧ (∃ j, ∀ μ : ℚ, ϖ j ≠ μ • 1)) := by
  intro π ϖ
  have hπ : ∀ i, IsPolDivDiffOp i (π i) := fun i ↦ by
    fin_cases i
    · exact isPolDivDiffOp_polDivDiffMap 0 0 (X 1) 1 0
    · exact isPolDivDiffOp_one 1
    · exact isPolDivDiffOp_one 2
  have hϖ : ∀ j, IsPolDivDiffOp j (ϖ j) := fun j ↦ by
    fin_cases j
    · exact isPolDivDiffOp_one 0
    · exact isPolDivDiffOp_one 1
    · exact isPolDivDiffOp_polDivDiffMap 2 0 (X 1) 1 0
  have hπ0 : ∀ i, π i ≠ 0 := fun i ↦ by
    fin_cases i <;> [exact factor_X0_ne_zero 0; exact one_ne_zero; exact one_ne_zero]
  have hϖ0 : ∀ j, ϖ j ≠ 0 := fun j ↦ by
    fin_cases j <;> [exact one_ne_zero; exact one_ne_zero; exact factor_X0_ne_zero 2]
  have hQπ0 : opQ0 (hπ 0) ≠ 0 := (opQ0_polDivDiffMap_eq' (hπ 0)).symm ▸ X1_ne_zero
  have hQϖ2 : opQ0 (hϖ 2) ≠ 0 := (opQ0_polDivDiffMap_eq' (hϖ 2)).symm ▸ X1_ne_zero
  have hsqπ : π 0 * π 0 = (1 : ℚ) • π 0 := factor_X0_sq_eq 0
  have hsqϖ : ϖ 2 * ϖ 2 = (1 : ℚ) • ϖ 2 := factor_X0_sq_eq 2
  have hspecπ : WithVanQ0Spec hπ := (withvanQ0 (by decide : 4 ≤ 4) hπ0 hπ).mp
    ⟨fun hik ↦ commute_of_isPolDivDiffOp_of_dist_ge_two hik (hπ _) (hπ _),
     fun {i j} hij ↦ by
       fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
       · change π 0 * 1 * π 0 = 1 * π 0 * 1; rw [one_mul, mul_one, hsqπ, one_smul]
       · rfl,
     ⟨1, opQ0_one_eq_zero' 1 (hπ 1)⟩⟩
  have hspecϖ : WithVanQ0Spec hϖ := (withvanQ0 (by decide : 4 ≤ 4) hϖ0 hϖ).mp
    ⟨fun hik ↦ commute_of_isPolDivDiffOp_of_dist_ge_two hik (hϖ _) (hϖ _),
     fun {i j} hij ↦ by
       fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
       · rfl
       · change 1 * ϖ 2 * 1 = ϖ 2 * 1 * ϖ 2; rw [one_mul, mul_one, hsqϖ, one_smul],
     ⟨0, opQ0_one_eq_zero' 0 (hϖ 0)⟩⟩
  refine ⟨hπ, hϖ, hπ0, hϖ0, hspecπ, hspecϖ, fun i j ↦ ?_,
    ⟨0, ne_smul_one_of_opQ0_ne_zero (hπ 0) hQπ0⟩, ⟨2, ne_smul_one_of_opQ0_ne_zero (hϖ 2) hQϖ2⟩⟩
  fin_cases i <;> fin_cases j
  · change π 0 * 1 = 1 * π 0; rw [mul_one, one_mul]
  · change π 0 * 1 = 1 * π 0; rw [mul_one, one_mul]
  · exact commute_of_isPolDivDiffOp_of_dist_ge_two (Or.inl (by decide)) (hπ 0) (hϖ 2)
  · rfl
  · rfl
  · change 1 * ϖ 2 = ϖ 2 * 1; rw [one_mul, mul_one]
  · rfl
  · rfl
  · change 1 * ϖ 2 = ϖ 2 * 1; rw [one_mul, mul_one]

end RemarksAfterSameIndex

/-! ### 6. Joint Non-Vacuity Witnesses -/

section JointNonVacuity

/-- **Joint non-vacuity witness for `NonDegMainSpec` Case (1)** (`n = 4` over `ℚ`):
taking `(a, b, c, d, e) = (1, 1, 1, 1, 2)` yields a non-degenerate family satisfying all
quadratic and cubic braid relations, the Hecke relation `π i * π i = 0 • π i + 4 • 1`, and
strict non-scalarness at every index. -/
theorem nonDegMainSpec_case1_witness_n4 :
    let π : Fin 3 → Module.End ℚ (MvPolynomial (Fin 4) ℚ) :=
      fun i ↦ polDivDiffMap i (X 0 * X 1 - X 0 + X 1 + 1) (2 * X 0) 0 0
    ∃ hπ : ∀ i, IsPolDivDiffOp i (π i),
      (∀ i, π i ≠ 0) ∧ (∀ i, IsNonDegenerateOp (hπ i)) ∧
      (∀ i, IsExtendedCase1Op (hπ i) 1 1 1 1 2) ∧ NonDegMainSpec hπ ∧
      (∀ {i k : Fin 3}, (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i → π i ∘ₗ π k = π k ∘ₗ π i) ∧
      (∀ {i j : Fin 3}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j) ∧
      (∀ i, π i * π i = (0 : ℚ) • π i + (4 : ℚ) • 1) ∧
      (∀ (i : Fin 3) (μ : ℚ), π i ≠ μ • 1) := by
  intro π
  have hπ : ∀ i, IsPolDivDiffOp i (π i) := fun i ↦ isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hcan : ∀ i, opPSup (hπ i) = C 1 * X 0 * X 1 + C (1 - 2) * X 0 + C 1 * X 1 + C 1 ∧
      opQSub (hπ i) = C 2 * X 0 ∧ opRPlus (hπ i) = 0 := fun i ↦ by
    have hthird := polDivDiffMap_thirdForm_inj (opQSub_isPos2 (hπ i))
      (isPos2_C_mul_X_zero' 2) (opRPlus_isPos2 (hπ i)) isPos2_zero <| by
      rw [← polDivDiffMap_opThird (hπ i)]
      change polDivDiffMap i (X 0 * X 1 - X 0 + X 1 + 1) (2 * X 0) 0 0 =
        polDivDiffMap i (X 0 * X 1 - X 0 + X 1 + 1) (C 2 * X 0) 0 0
      rw [show (C 2 : MvPolynomial (Fin 2) ℚ) = 2 from map_ofNat C 2]
    refine ⟨?_, hthird.2.1, hthird.2.2⟩
    rw [hthird.1]; simp only [C_1, one_mul, map_sub, map_ofNat]; ring
  have hext : ∀ i, IsExtendedCase1Op (hπ i) 1 1 1 1 2 := fun i ↦
    (isExtendedCase1Op_iff _ _ _ _ _ _).mpr
      ⟨Or.inl one_ne_zero, by ring, (hcan i).1, (hcan i).2.1, (hcan i).2.2⟩
  have hnd : ∀ i, IsNonDegenerateOp (hπ i) := fun i ↦
    isNonDegenerateOp_of_isMainOp (hπ i)
      ((isMainOp_iff (hπ i)).mpr (Or.inl ⟨1, 1, 1, 1, 2, hext i⟩))
  have hspec : NonDegMainSpec hπ := (nonDegMainSpec_iff hπ).mpr
    (Or.inl ⟨1, 1, 1, 1, 2, Or.inl one_ne_zero, by ring, by norm_num, by norm_num, hcan⟩)
  have hbr := (main_braid (by decide : 3 ≤ 4) hπ hnd).mpr hspec
  refine ⟨hπ, fun i ↦ ne_zero_of_isMainOp (hπ i)
      ((isMainOp_iff (hπ i)).mpr (Or.inl ⟨1, 1, 1, 1, 2, hext i⟩)), hnd, hext,
    hspec, hbr.1, fun {i j} hij ↦ ?_, fun i ↦ ?_, fun i μ ↦
    ne_smul_one_of_opQ0_ne_zero (hπ i) ((isNonDegenerateOp_iff (hπ i)).mp (hnd i)).1 μ⟩
  · let k : Fin (4 - 2) := ⟨(i : ℕ), by have := j.isLt; omega⟩
    have hk := hbr.2 k
    rwa [show leftIdx k = i from Fin.ext (val_leftIdx k),
      show rightIdx k = j from Fin.ext ((val_rightIdx k).trans hij)] at hk
  · have hr := hecke_rel_of_case1 (hπ i) (Or.inl one_ne_zero) (by ring) (by norm_num)
      (by norm_num) (hcan i).1 (hcan i).2.1 (hcan i).2.2
    norm_num [sub_self] at hr
    simpa [zero_smul] using hr

/-- **Joint non-vacuity witness for `NonDegMainSpec` Case (2)** (`n = 4` over `ℚ`):
taking `(a, b, c, d) = (1, 1, 0, 0)` and mixing distinct Case (2) rows across indices
(`i = 0`: Row 1, `i = 1`: Row 3, `i = 2`: Row 4) satisfies `NonDegMainSpec`, non-degeneracy,
all braid relations, and `π i * π i = 1 • π i + 0 • 1`. -/
theorem nonDegMainSpec_case2_witness_n4 :
    let π : Fin 3 → Module.End ℚ (MvPolynomial (Fin 4) ℚ) :=
      ![polDivDiffMap 0 (X 0 * X 1 + X 0) 0 0 0,
        polDivDiffMap 1 (X 0 ^ 2 + X 0) 0 (-X 0) 0,
        polDivDiffMap 2 0 (X 0 ^ 2 + X 0) (-X 0) 0]
    ∃ hπ : ∀ i, IsPolDivDiffOp i (π i),
      (∀ i, π i ≠ 0) ∧ (∀ i, IsNonDegenerateOp (hπ i)) ∧
      NonDegMainSpec hπ ∧
      (∀ {i k : Fin 3}, (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i → π i ∘ₗ π k = π k ∘ₗ π i) ∧
      (∀ {i j : Fin 3}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j) ∧
      (∀ i, π i * π i = (1 : ℚ) • π i + (0 : ℚ) • 1) ∧
      opQ0 (hπ 0) ≠ opQ0 (hπ 1) ∧ opQ0 (hπ 1) ≠ opQ0 (hπ 2) := by
  intro π
  have hπ : ∀ i, IsPolDivDiffOp i (π i) := fun i ↦ by
    fin_cases i <;> exact isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hcase : ∀ i, IsCase2ThirdForm (1 : ℚ) 1 0 0 (opPSup (hπ i)) (opQSub (hπ i))
      (opRPlus (hπ i)) := fun i ↦ by
    fin_cases i
    · have h3 := polDivDiffMap_thirdForm_inj (opQSub_isPos2 (hπ 0)) isPos2_zero
        (opRPlus_isPos2 (hπ 0)) isPos2_zero (polDivDiffMap_opThird (hπ 0)).symm
      exact (isCase2ThirdForm_iff _ _ _ _ _ _ _).mpr
        (Or.inl ⟨by rw [h3.1]; simp, h3.2.1, h3.2.2⟩)
    · have h3 := polDivDiffMap_thirdForm_inj (opQSub_isPos2 (hπ 1)) isPos2_zero
        (opRPlus_isPos2 (hπ 1)) (isPos2_C_mul_X_zero' (-1)) <| by
        rw [← polDivDiffMap_opThird (hπ 1)]
        change polDivDiffMap 1 (X 0 ^ 2 + X 0) 0 (-X 0) 0 =
          polDivDiffMap 1 (X 0 ^ 2 + X 0) 0 (C (-1) * X 0) 0
        simp
      exact (isCase2ThirdForm_iff _ _ _ _ _ _ _).mpr
        (Or.inr (Or.inr (Or.inl ⟨by rw [h3.1]; simp, by rw [h3.2.1]; simp, h3.2.2⟩)))
    · have h3 := polDivDiffMap_thirdForm_inj (opQSub_isPos2 (hπ 2)) (isPos2_quad' 1 1)
        (opRPlus_isPos2 (hπ 2)) (isPos2_C_mul_X_zero' (-1)) <| by
        rw [← polDivDiffMap_opThird (hπ 2)]
        change polDivDiffMap 2 0 (X 0 ^ 2 + X 0) (-X 0) 0 =
          polDivDiffMap 2 0 (C 1 * X 0 ^ 2 + C 1 * X 0) (C (-1) * X 0) 0
        simp
      exact (isCase2ThirdForm_iff _ _ _ _ _ _ _).mpr
        (Or.inr (Or.inr (Or.inr ⟨by rw [h3.1]; simp, h3.2.1, h3.2.2⟩)))
  have hnd : ∀ i, IsNonDegenerateOp (hπ i) := fun i ↦
    isNonDegenerateOp_of_case2 (hπ i) (Or.inl one_ne_zero) (by norm_num) (hcase i)
  have hspec : NonDegMainSpec hπ :=
    (nonDegMainSpec_iff hπ).mpr (Or.inr ⟨1, 1, 0, 0, Or.inl one_ne_zero, by norm_num, hcase⟩)
  have hbr := (main_braid (by decide : 3 ≤ 4) hπ hnd).mpr hspec
  refine ⟨hπ, fun i ↦ ne_zero_of_isMainOp (hπ i) (isMainOp_of_nonDegMainSpec hspec i), hnd,
    hspec, hbr.1, fun {i j} hij ↦ ?_, fun i ↦ ?_, fun h01 ↦ ?_, fun h12 ↦ ?_⟩
  · let k : Fin (4 - 2) := ⟨(i : ℕ), by have := j.isLt; omega⟩
    have hk := hbr.2 k
    rwa [show leftIdx k = i from Fin.ext (val_leftIdx k),
      show rightIdx k = j from Fin.ext ((val_rightIdx k).trans hij)] at hk
  · simpa using hecke_rel_of_case2 (hπ i) (Or.inl one_ne_zero) (by norm_num) (hcase i)
  · rw [opQ0_eq (hπ 0) rfl, opQ0_eq (hπ 1) rfl] at h01
    simp only [canonQ0_def, map_add, map_mul, map_pow, swap2_X_zero, swap2_X_one,
      add_zero, mul_zero, sub_zero] at h01
    have hev := congrArg (MvPolynomial.eval ![0, 1]) h01
    simp at hev
  · rw [opQ0_eq (hπ 1) rfl, opQ0_eq (hπ 2) rfl] at h12
    simp only [canonQ0_def, map_pow, map_add, swap2_X_zero, add_zero, mul_zero, sub_zero,
      zero_add, map_zero] at h12
    have hev := congrArg (MvPolynomial.eval ![0, 1]) h12
    simp at hev

/-- **Joint non-vacuity witness for `WithVanQ0Spec`** (`n = 5` over `ℚ`, `μ = 1`):
simultaneously exhibits a non-empty scalar complement (`1`), an isolated non-scalar factored
operator (`0`), and a maximal Case (2) interval `(2, 3)` mixing Row 1 and Row 3. -/
theorem withVanQ0Spec_witness_n5 :
    let π : Fin (5 - 1) → Module.End ℚ (MvPolynomial (Fin 5) ℚ) :=
      ![polDivDiffMap 0 0 (X 1) 1 0,
        1,
        polDivDiffMap 2 (X 0 * X 1 + X 0) 0 0 0,
        polDivDiffMap 3 (X 0 ^ 2 + X 0) 0 (-X 0) 0]
    ∃ hπ : ∀ i, IsPolDivDiffOp i (π i),
      (∀ i, π i ≠ 0) ∧
      (∀ {i k : Fin 4}, (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i → π i ∘ₗ π k = π k ∘ₗ π i) ∧
      (∀ {i j : Fin 4}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j) ∧
      (∃ i₀, opQ0 (hπ i₀) = 0) ∧ WithVanQ0Spec hπ ∧
      IsIsolatedIn (nonScalarSet π) 0 ∧ IsMaximalIntervalIn (nonScalarSet π) 2 3 := by
  intro π
  have hπ : ∀ i, IsPolDivDiffOp i (π i) := fun i ↦ by
    fin_cases i
    · exact isPolDivDiffOp_polDivDiffMap 0 0 (X 1) 1 0
    · exact isPolDivDiffOp_one 1
    · exact isPolDivDiffOp_polDivDiffMap 2 (X 0 * X 1 + X 0) 0 0 0
    · exact isPolDivDiffOp_polDivDiffMap 3 (X 0 ^ 2 + X 0) 0 (-X 0) 0
  have hns : ∀ i : Fin 4, i ∈ nonScalarSet π ↔ i = 0 ∨ i = 2 ∨ i = 3 := fun i ↦ by
    fin_cases i
    · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (mem_nonScalarSet_iff π 0).mpr <|
        ne_smul_one_of_opQ0_ne_zero (hπ 0) ((opQ0_polDivDiffMap_eq' (hπ 0)).symm ▸ X1_ne_zero)⟩
    · refine ⟨fun h ↦ absurd (one_smul ℚ (1 : Module.End ℚ (MvPolynomial (Fin 5) ℚ))).symm
          (((mem_nonScalarSet_iff π 1).mp h) 1), fun h ↦ by simp at h⟩
    · refine ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ (mem_nonScalarSet_iff π 2).mpr <|
        ne_smul_one_of_opQ0_ne_zero (hπ 2) ?_⟩
      rw [opQ0_eq (hπ 2) rfl, canonQ0_def]; simp only [map_add, map_mul, swap2_X_zero,
        swap2_X_one, add_zero, mul_zero, sub_zero]
      intro h0; have hev := congrArg (MvPolynomial.eval ![0, 1]) h0; simp at hev
    · refine ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ (mem_nonScalarSet_iff π 3).mpr <|
        ne_smul_one_of_opQ0_ne_zero (hπ 3) ?_⟩
      rw [opQ0_eq (hπ 3) rfl, canonQ0_def]; simp only [map_add, map_pow, swap2_X_zero,
        add_zero, mul_zero, sub_zero]
      intro h0; have hev := congrArg (MvPolynomial.eval ![0, 1]) h0; simp at hev
  have hiso : IsIsolatedIn (nonScalarSet π) 0 := by
    rw [isIsolatedIn_iff, hns 0]
    refine ⟨Or.inl rfl, fun j hj ↦ ?_⟩
    fin_cases j <;> simp at hj; simp [hns]
  have hmax : IsMaximalIntervalIn (nonScalarSet π) 2 3 := by
    rw [isMaximalIntervalIn_iff]
    refine ⟨by decide, fun k h2 h3 ↦ ?_, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · fin_cases k <;> simp at h2 h3 <;> simp [hns]
    · fin_cases p <;> simp at hp; simp [hns]
    · fin_cases q <;> simp at hq
  have hcase23 : ∀ k, (2 : Fin 4) ≤ k → k ≤ 3 →
      IsCase2ThirdForm (1 : ℚ) 1 0 0 (opPSup (hπ k)) (opQSub (hπ k)) (opRPlus (hπ k)) := by
    intro k hk1 hk2
    fin_cases k <;> try exact absurd hk1 (by decide)
    · have h3 := polDivDiffMap_thirdForm_inj (opQSub_isPos2 (hπ 2)) isPos2_zero
        (opRPlus_isPos2 (hπ 2)) isPos2_zero (polDivDiffMap_opThird (hπ 2)).symm
      exact (isCase2ThirdForm_iff _ _ _ _ _ _ _).mpr
        (Or.inl ⟨by rw [h3.1]; simp, h3.2.1, h3.2.2⟩)
    · have h3 := polDivDiffMap_thirdForm_inj (opQSub_isPos2 (hπ 3)) isPos2_zero
        (opRPlus_isPos2 (hπ 3)) (isPos2_C_mul_X_zero' (-1)) <| by
        rw [← polDivDiffMap_opThird (hπ 3)]
        change polDivDiffMap 3 (X 0 ^ 2 + X 0) 0 (-X 0) 0 =
          polDivDiffMap 3 (X 0 ^ 2 + X 0) 0 (C (-1) * X 0) 0
        simp
      exact (isCase2ThirdForm_iff _ _ _ _ _ _ _).mpr
        (Or.inr (Or.inr (Or.inl ⟨by rw [h3.1]; simp, by rw [h3.2.1]; simp, h3.2.2⟩)))
  have hspec : WithVanQ0Spec hπ := (withVanQ0Spec_iff hπ).mpr <| by
    refine ⟨1, one_ne_zero, ⟨1, by simp [hns]⟩, fun i hi ↦ ?_, fun i hi ↦ ?_, fun l r hlr ↦ ?_⟩
    · fin_cases i
      · exact absurd ((hns 0).mpr (Or.inl rfl)) hi
      · exact (one_smul ℚ (1 : Module.End ℚ (MvPolynomial (Fin 5) ℚ))).symm
      · exact absurd ((hns 2).mpr (Or.inr (Or.inl rfl))) hi
      · exact absurd ((hns 3).mpr (Or.inr (Or.inr rfl))) hi
    · have hi0 : i = 0 := by
        obtain ⟨hi_in, hi_adj⟩ := (isIsolatedIn_iff _ _).mp hi
        fin_cases i
        · rfl
        · simp [hns] at hi_in
        · exact absurd (by simp [hns]) (hi_adj 3 (Or.inr rfl))
        · exact absurd (by simp [hns]) (hi_adj 2 (Or.inl rfl))
      subst hi0
      refine ⟨1, X 0, ?_, fun f ↦ ?_⟩
      · rw [one_mul, divDiff2_eq_iff, swap2_X_zero]; simp
      · have heq := congrArg (fun T : Module.End ℚ _ ↦ T f) (factor_X0_eq_polDivDiffMap (n := 5)
          (R := ℚ) 0)
        simpa [π] using heq
    · obtain ⟨hlt, hI, hp, hq⟩ := (isMaximalIntervalIn_iff _ _ _).mp hlr
      have hl2 : l = 2 := by
        fin_cases l <;> fin_cases r <;> simp at hlt <;>
          first | exact absurd ((hns 1).mp (hI 1 (by decide) (by decide))) (by decide) | rfl
      have hr3 : r = 3 := by
        subst hl2; fin_cases r <;> simp at hlt; rfl
      subst hl2; subst hr3
      exact ⟨1, 1, 0, 0, Or.inl one_ne_zero, by norm_num, by norm_num, hcase23⟩
  have hne2 : π 2 ≠ 0 := by
    have hnd2 := isNonDegenerateOp_of_case2 (hπ 2) (Or.inl one_ne_zero) (by norm_num)
      (hcase23 2 le_rfl (by decide))
    exact fun h0 ↦ ((isNonDegenerateOp_iff (hπ 2)).mp hnd2).1
      ((opQ0_eq_zero_and_opT_eq_zero_iff_eq_zero (hπ 2)).mpr h0).1
  have hne3 : π 3 ≠ 0 := by
    have hnd3 := isNonDegenerateOp_of_case2 (hπ 3) (Or.inl one_ne_zero) (by norm_num)
      (hcase23 3 (by decide) le_rfl)
    exact fun h0 ↦ ((isNonDegenerateOp_iff (hπ 3)).mp hnd3).1
      ((opQ0_eq_zero_and_opT_eq_zero_iff_eq_zero (hπ 3)).mpr h0).1
  have hne : ∀ i, π i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact factor_X0_ne_zero 0
    · exact one_ne_zero
    · exact hne2
    · exact hne3
  have hbr := (withvanQ0 (by decide : 4 ≤ 5) hne hπ).mpr hspec
  exact ⟨hπ, hne, hbr.1, hbr.2.1, hbr.2.2, hspec, hiso, hmax⟩

/-- **Joint non-vacuity witness for Proposition `\ref{degenT}`** (`n = 4` over `ℚ`):
the family `π := ![polDivDiffMap 0 0 0 0 (X 0), polDivDiffMap 1 0 0 0 (X 1),
polDivDiffMap 2 0 0 0 (X 0)]` has `opT = 0`, non-constant `opR0` across indices, and
satisfies all quadratic and cubic braid relations. -/
theorem degenT_witness_n4 :
    let π : Fin 3 → Module.End ℚ (MvPolynomial (Fin 4) ℚ) :=
      ![polDivDiffMap 0 0 0 0 (X 0), polDivDiffMap 1 0 0 0 (X 1), polDivDiffMap 2 0 0 0 (X 0)]
    ∃ hπ : ∀ i, IsPolDivDiffOp i (π i),
      (∀ i, π i ≠ 0) ∧ (∀ i, opT (hπ i) = 0) ∧
      (∀ {i k : Fin 3}, (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i → π i ∘ₗ π k = π k ∘ₗ π i) ∧
      (∀ {i j : Fin 3}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j) ∧
      opR0 (hπ 0) ≠ opR0 (hπ 1) := by
  intro π
  have hπ : ∀ i, IsPolDivDiffOp i (π i) := fun i ↦ by
    fin_cases i <;> exact isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hT : ∀ i, opT (hπ i) = 0 := fun i ↦ by
    fin_cases i <;> rw [opT_eq (hπ _) rfl, polyT_def] <;> ring
  have hR0 : opR0 (hπ 0) = X 0 := by rw [opR0_eq (hπ 0) rfl, canonR0_def]; simp
  have hR1 : opR0 (hπ 1) = X 1 := by rw [opR0_eq (hπ 1) rfl, canonR0_def]; simp
  have hR2 : opR0 (hπ 2) = X 0 := by rw [opR0_eq (hπ 2) rfl, canonR0_def]; simp
  have hQ0 : opQ0 (hπ 0) = -(X 0 - X 1) * X 0 := by
    rw [opQ0_eq (hπ 0) rfl, canonQ0_def]; simp only [map_zero, zero_add]; ring
  have hQ1 : opQ0 (hπ 1) = -(X 0 - X 1) * X 1 := by
    rw [opQ0_eq (hπ 1) rfl, canonQ0_def]; simp only [map_zero, zero_add]; ring
  have hQ2 : opQ0 (hπ 2) = -(X 0 - X 1) * X 0 := by
    rw [opQ0_eq (hπ 2) rfl, canonQ0_def]; simp only [map_zero, zero_add]; ring
  have hne : ∀ i, π i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact polDivDiffMap_000S_ne_zero 0 X0_ne_zero
    · exact polDivDiffMap_000S_ne_zero 1 X1_ne_zero
    · exact polDivDiffMap_000S_ne_zero 2 X0_ne_zero
  have hae01 : AlmostEqual (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) := by
    simpa [univar0_X, univar1_X] using
      almostEqual_univar0_mul_univar1 (R := ℚ) (p₁ := Polynomial.X) (p₂ := 1)
        (q₁ := 1) (q₂ := Polynomial.X)
        (by simp [univar0_X]) (by simp [univar1_X]) (by ring)
  have hae10 : AlmostEqual (X 1 : MvPolynomial (Fin 2) ℚ) (X 0) := by
    simpa [univar0_X, univar1_X] using
      almostEqual_univar0_mul_univar1 (R := ℚ) (p₁ := 1) (p₂ := Polynomial.X)
        (q₁ := Polynomial.X) (q₂ := 1)
        (by simp [univar1_X]) (by simp [univar0_X]) (by ring)
  have hbr : ∀ {i j : Fin 3}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j := by
    intro i j hij
    rw [cubicBraid_iff_coeffs_eq hij (hπ i) (hπ j), hT i, hT j]
    have htail : cubicCoeffSSigma (0 : MvPolynomial (Fin 2) ℚ) (opQ0 (hπ i)) 0 (opQ0 (hπ j)) = 0 ∧
        cubicCoeffSigmaS (0 : MvPolynomial (Fin 2) ℚ) (opQ0 (hπ i)) 0 (opQ0 (hπ j)) = 0 ∧
        cubicCoeffSSigmaS (opQ0 (hπ i)) (opQ0 (hπ j)) = 0 := by
      have hae : AlmostEqual (opQ0 (hπ i)) (opQ0 (hπ j)) := by
        fin_cases i <;> fin_cases j <;> simp at hij
        · rw [hQ0, hQ1]
          exact almostEqual_mul_left (neg_ne_zero.mpr (isPureTwoVar_ne_zero
            isPureTwoVar_X_zero_sub_X_one)) hae01
        · rw [hQ1, hQ2]
          exact almostEqual_mul_left (neg_ne_zero.mpr (isPureTwoVar_ne_zero
            isPureTwoVar_X_zero_sub_X_one)) hae10
      simpa [hT i, hT j] using cubicTailCoeffs_eq_zero_of_eq_of_almostEqual (hπ i) (hπ j)
        ((hT i).trans (hT j).symm) hae
    refine ⟨?_, ?_, ?_, htail⟩ <;> [rw [cubicCoeffId_def]; rw [cubicCoeffS_def];
        rw [cubicCoeffSigma_def]] <;>
      simp
  refine ⟨hπ, hne, hT, fun hik ↦ commute_of_isPolDivDiffOp_of_dist_ge_two hik (hπ _) (hπ _),
    hbr, fun h ↦ ?_⟩
  rw [hR0, hR1] at h
  have hev := congrArg (MvPolynomial.eval ![1, 0]) h
  simp at hev

end JointNonVacuity

end Papers.arxiv_2404_19395
