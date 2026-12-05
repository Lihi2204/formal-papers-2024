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

public import Papers.arxiv_2404_19395.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Canonical Forms, $T$-Polynomial Invariance, and Quadratic Relations (`CanonicalForms`)

This module formalizes Section `\ref{CanQuad}` of *Polynomial Divided Difference Operators
Satisfying the Braid Relations* (`arXiv:2404.19395`):
1. The modified Leibniz rules for $\partial_i$ (`\ref{Leibniz}`): `adjDividedDiff_mul`,
   `adjDividedDiff_mul_of_rename_transposition_eq`, and `divDiff2_mul_right_of_isSymmetric`.
2. The three canonical presentations of a polynomial divided difference operator (`\ref{canform}`),
   producing $(Q_0, R_0)$, $(P_+, Q^+, R_+)$, and $(P^+, Q_+, R_+)$ uniquely with $R_+$ shared and
   $P_+ + Q^+ = P^+ + Q_+$.
3. The invariant polynomial $T(x_i, x_{i+1}) := P + (x_i - x_{i+1}) R + Q$ (`\eqref{Tpol}` and
   `\ref{Tcan}`), together with the cleared-denominator identity
   $(x_i - x_{i+1})\,\pi_i(f) = T(x_i, x_{i+1}) f - Q_0(x_i, x_{i+1}) s_i f$.
4. The quadratic braid relations (`\ref{quadcom}`): $\pi_i \pi_k = \pi_k \pi_i$ whenever
   $|k - i| \ge 2$.

## Main declarations

* `Papers.arxiv_2404_19395.adjDividedDiff_mul`,
  `Papers.arxiv_2404_19395.adjDividedDiff_mul_of_rename_transposition_eq`,
  `Papers.arxiv_2404_19395.divDiff2_mul_right_of_isSymmetric`.
* `Papers.arxiv_2404_19395.canonQ0`, `Papers.arxiv_2404_19395.canonR0`,
  `Papers.arxiv_2404_19395.polyT`, `Papers.arxiv_2404_19395.existsUnique_firstForm`,
  `Papers.arxiv_2404_19395.existsUnique_secondForm`,
  `Papers.arxiv_2404_19395.existsUnique_thirdForm`.
* `Papers.arxiv_2404_19395.opQ0`, `Papers.arxiv_2404_19395.opR0`,
  `Papers.arxiv_2404_19395.opT`, `Papers.arxiv_2404_19395.opRPlus`,
  `Papers.arxiv_2404_19395.opPPlus`, `Papers.arxiv_2404_19395.opQSup`,
  `Papers.arxiv_2404_19395.opPSup`, `Papers.arxiv_2404_19395.opQSub`.
* `Papers.arxiv_2404_19395.polyT_eq_of_polDivDiffMap_eq`,
  `Papers.arxiv_2404_19395.mul_polDivDiffMap_eq`,
  `Papers.arxiv_2404_19395.polDivDiffMap_comm_of_dist_ge_two`,
  `Papers.arxiv_2404_19395.commute_of_isPolDivDiffOp_of_dist_ge_two`.

## Source correspondence

* `main.tex` (Section `\ref{CanQuad}`):
  - Lemma `\ref{Leibniz}`: `adjDividedDiff_mul`,
    `adjDividedDiff_mul_of_rename_transposition_eq`, `divDiff2_mul_right_of_isSymmetric`.
  - Proposition `\ref{canform}`: `existsUnique_firstForm`, `existsUnique_secondForm`,
    `existsUnique_thirdForm`, `opQ0`, `opR0`, `opRPlus`, `opPPlus`, `opQSup`, `opPSup`,
    `opQSub`, `opPPlus_add_opQSup_eq`.
  - Equation `\eqref{Tpol}` & Corollary `\ref{Tcan}`: `polyT`, `polyT_eq_of_polDivDiffMap_eq`,
    `pairEmbed_polyT_eq`, `pairEmbed_canonQ0_eq`, `mul_polDivDiffMap_eq`.
  - Proposition `\ref{quadcom}`: `polDivDiffMap_comm_of_dist_ge_two`,
    `commute_of_isPolDivDiffOp_of_dist_ge_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19395

open MvPolynomial TauCeti.BraidGroup

/-! ### 1. Modified Leibniz Rules (`\ref{Leibniz}`) -/

section Leibniz

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **Lemma 1 (`\ref{Leibniz}`)**: Modified Leibniz rule
$\partial_i(fg) = \partial_i f \cdot g + s_i f \cdot \partial_i g$ on `MvPolynomial (Fin n) R`. -/
theorem adjDividedDiff_mul (i : Fin (n - 1)) (f g : MvPolynomial (Fin n) R) :
    adjDividedDiff R i (f * g) =
      adjDividedDiff R i f * g + rename (transposition i) f * adjDividedDiff R i g := by
  simp only [adjDividedDiff_apply, transposition_eq_swap]
  exact swapDividedDiff_mul (strand_ne_strandSucc i) f g

/-- **Lemma 1 (`\ref{Leibniz}`, second part)**: If `g` is symmetric under `transposition i`,
multiplication by `g` commutes with $\partial_i$: $\partial_i(fg) = \partial_i f \cdot g$. -/
theorem adjDividedDiff_mul_of_rename_transposition_eq {i : Fin (n - 1)}
    {f g : MvPolynomial (Fin n) R} (hg : rename (transposition i) g = g) :
    adjDividedDiff R i (f * g) = adjDividedDiff R i f * g := by
  rw [adjDividedDiff_mul]
  have hz : adjDividedDiff R i g = 0 := by
    rw [adjDividedDiff_apply, swapDividedDiff_eq_zero_iff, ← transposition_eq_swap]
    exact hg
  rw [hz, mul_zero, add_zero]

/-- Two-variable version of the second part of Lemma 1 (`\ref{Leibniz}`): if `q` is symmetric,
`divDiff2 (p * q) = divDiff2 p * q`. -/
theorem divDiff2_mul_right_of_isSymmetric (p : MvPolynomial (Fin 2) R)
    {q : MvPolynomial (Fin 2) R} (hq : q.IsSymmetric) :
    divDiff2 (p * q) = divDiff2 p * q := by
  rw [mul_comm, divDiff2_mul_of_isSymmetric hq, mul_comm]

end Leibniz

/-! ### 2. Canonical Presentations (`\ref{canform}`) and Invariant `T` (`\ref{Tcan}`) -/

section CanonicalForms

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Canonical $Q_0$ polynomial associated to a presentation `(P, Q, R₀, S)`. -/
noncomputable def canonQ0 (P Q S : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  swap2 P + Q - (X 0 - X 1) * S

/-- Definitional unfolding of `canonQ0`. -/
lemma canonQ0_def (P Q S : MvPolynomial (Fin 2) R) :
    canonQ0 P Q S = swap2 P + Q - (X 0 - X 1) * S := by rfl

/-- Canonical $R_0$ polynomial associated to a presentation `(P, Q, R₀, S)`. -/
noncomputable def canonR0 (P R₀ S : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  R₀ + S + divDiff2 P

/-- Definitional unfolding of `canonR0`. -/
lemma canonR0_def (P R₀ S : MvPolynomial (Fin 2) R) :
    canonR0 P R₀ S = R₀ + S + divDiff2 P := by rfl

@[simp] theorem canonQ0_zero_zero (Q₀ : MvPolynomial (Fin 2) R) :
    canonQ0 0 Q₀ 0 = Q₀ := by
  rw [canonQ0_def, map_zero, zero_add, mul_zero, sub_zero]

@[simp] theorem canonR0_zero_zero (R₀ : MvPolynomial (Fin 2) R) :
    canonR0 0 R₀ 0 = R₀ := by
  rw [canonR0_def, add_zero, map_zero, add_zero]

/-- Polynomial $T(x_i, x_{i+1}) := P + (x_i - x_{i+1}) R₀ + Q$ from Equation `\eqref{Tpol}`. -/
noncomputable def polyT (P Q R₀ : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  P + (X 0 - X 1) * R₀ + Q

/-- Definitional unfolding of `polyT`. -/
lemma polyT_def (P Q R₀ : MvPolynomial (Fin 2) R) :
    polyT P Q R₀ = P + (X 0 - X 1) * R₀ + Q := by rfl

theorem polyT_eq_canon (P Q R₀ S : MvPolynomial (Fin 2) R) :
    polyT P Q R₀ = (X 0 - X 1) * canonR0 P R₀ S + canonQ0 P Q S := by
  rw [polyT_def, canonR0_def, canonQ0_def]
  have hmul := mul_divDiff2 P
  linear_combination -hmul

theorem polDivDiffMap_eq_elim_S (i : Fin (n - 1))
    (P Q R₀ S : MvPolynomial (Fin 2) R) :
    polDivDiffMap i P Q R₀ S =
      polDivDiffMap i P (Q - (X 0 - X 1) * S) (R₀ + S) 0 := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [polDivDiffMap_apply, map_zero, zero_mul, add_zero, map_sub, map_mul, map_add,
    pairEmbed_X_zero, pairEmbed_X_one]
  have hdiff := mul_adjDividedDiff (R := R) i f
  linear_combination (pairEmbed i S) * hdiff

theorem polDivDiffMap_eq_firstForm (i : Fin (n - 1))
    (P Q R₀ S : MvPolynomial (Fin 2) R) :
    polDivDiffMap i P Q R₀ S =
      polDivDiffMap i 0 (canonQ0 P Q S) (canonR0 P R₀ S) 0 := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [polDivDiffMap_apply, map_zero, zero_mul, zero_add, add_zero,
    canonQ0_def, canonR0_def, map_add, map_sub, map_mul, pairEmbed_X_zero, pairEmbed_X_one,
    adjDividedDiff_pairEmbed_mul]
  have hdiff := mul_adjDividedDiff (R := R) i f
  linear_combination (pairEmbed i S) * hdiff

theorem polDivDiffMap_firstForm_one (i : Fin (n - 1))
    (Q₀ R₀ : MvPolynomial (Fin 2) R) :
    polDivDiffMap i 0 Q₀ R₀ 0 1 = pairEmbed i R₀ := by
  simp [polDivDiffMap_apply]

theorem polDivDiffMap_firstForm_X_strand (i : Fin (n - 1))
    (Q₀ R₀ : MvPolynomial (Fin 2) R) :
    polDivDiffMap i 0 Q₀ R₀ 0 (X (strand i)) = pairEmbed i (Q₀ + X 0 * R₀) := by
  have hX : adjDividedDiff R i (X (strand i)) = 1 := by
    rw [adjDividedDiff_apply, swapDividedDiff_X_left]
  simp only [polDivDiffMap_apply, map_zero, zero_mul, zero_add, add_zero, hX, mul_one,
    map_add, map_mul, pairEmbed_X_zero]
  ring

theorem polDivDiffMap_one (i : Fin (n - 1))
    (P Q R₀ S : MvPolynomial (Fin 2) R) :
    polDivDiffMap i P Q R₀ S 1 = pairEmbed i (canonR0 P R₀ S) := by
  rw [polDivDiffMap_eq_firstForm, polDivDiffMap_firstForm_one]

theorem polDivDiffMap_X_strand (i : Fin (n - 1))
    (P Q R₀ S : MvPolynomial (Fin 2) R) :
    polDivDiffMap i P Q R₀ S (X (strand i)) =
      pairEmbed i (canonQ0 P Q S + X 0 * canonR0 P R₀ S) := by
  rw [polDivDiffMap_eq_firstForm, polDivDiffMap_firstForm_X_strand]

theorem pairEmbed_canonQ0_eq (i : Fin (n - 1))
    (P Q R₀ S : MvPolynomial (Fin 2) R) :
    pairEmbed i (canonQ0 P Q S) =
      polDivDiffMap i P Q R₀ S (X (strand i)) -
        X (strand i) * polDivDiffMap i P Q R₀ S 1 := by
  rw [polDivDiffMap_X_strand, polDivDiffMap_one]
  simp only [map_add, map_mul, pairEmbed_X_zero]
  ring

theorem pairEmbed_polyT_eq (i : Fin (n - 1))
    (P Q R₀ S : MvPolynomial (Fin 2) R) :
    pairEmbed i (polyT P Q R₀) =
      polDivDiffMap i P Q R₀ S (X (strand i)) -
        X (strandSucc i) * polDivDiffMap i P Q R₀ S 1 := by
  rw [polyT_eq_canon (S := S), polDivDiffMap_X_strand, polDivDiffMap_one]
  simp only [map_add, map_mul, map_sub, pairEmbed_X_zero, pairEmbed_X_one]
  ring

theorem mul_polDivDiffMap_eq (i : Fin (n - 1))
    (P Q R₀ S : MvPolynomial (Fin 2) R) (f : MvPolynomial (Fin n) R) :
    (X (strand i) - X (strandSucc i)) * polDivDiffMap i P Q R₀ S f =
      pairEmbed i (polyT P Q R₀) * f -
        pairEmbed i (canonQ0 P Q S) * rename (transposition i) f := by
  rw [polDivDiffMap_eq_firstForm, polDivDiffMap_apply]
  simp only [map_zero, zero_mul, zero_add, add_zero]
  rw [mul_add, mul_left_comm, mul_adjDividedDiff, polyT_eq_canon (S := S),
    map_add, map_mul, map_sub, pairEmbed_X_zero, pairEmbed_X_one]
  ring

theorem polDivDiffMap_firstForm_inj {i : Fin (n - 1)}
    {Q₁ R₁ Q₂ R₂ : MvPolynomial (Fin 2) R}
    (h : polDivDiffMap i 0 Q₁ R₁ 0 = polDivDiffMap i 0 Q₂ R₂ 0) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have h1 := DFunLike.congr_fun h 1
  simp only [polDivDiffMap_firstForm_one] at h1
  have hR : R₁ = R₂ := pairEmbed_injective i h1
  have hX := DFunLike.congr_fun h (X (strand i))
  simp only [polDivDiffMap_firstForm_X_strand] at hX
  have hQX := pairEmbed_injective i hX
  rw [hR] at hQX
  exact ⟨add_right_cancel hQX, hR⟩

theorem canonQ0_canonR0_eq_of_polDivDiffMap_eq {i : Fin (n - 1)}
    {P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ S₂ : MvPolynomial (Fin 2) R}
    (h : polDivDiffMap i P₁ Q₁ R₁ S₁ = polDivDiffMap i P₂ Q₂ R₂ S₂) :
    canonQ0 P₁ Q₁ S₁ = canonQ0 P₂ Q₂ S₂ ∧ canonR0 P₁ R₁ S₁ = canonR0 P₂ R₂ S₂ := by
  have h' : polDivDiffMap i 0 (canonQ0 P₁ Q₁ S₁) (canonR0 P₁ R₁ S₁) 0 =
      polDivDiffMap i 0 (canonQ0 P₂ Q₂ S₂) (canonR0 P₂ R₂ S₂) 0 := by
    rw [← polDivDiffMap_eq_firstForm, ← polDivDiffMap_eq_firstForm, h]
  exact polDivDiffMap_firstForm_inj h'

/-- **Corollary 6 (`\ref{Tcan}`)**: The polynomial $T = P + (x_i - x_{i+1})R + Q$ is independent
of the presentation of a polynomial divided difference operator. -/
theorem polyT_eq_of_polDivDiffMap_eq {i : Fin (n - 1)}
    {P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ S₂ : MvPolynomial (Fin 2) R}
    (h : polDivDiffMap i P₁ Q₁ R₁ S₁ = polDivDiffMap i P₂ Q₂ R₂ S₂) :
    polyT P₁ Q₁ R₁ = polyT P₂ Q₂ R₂ := by
  obtain ⟨hQ, hR⟩ := canonQ0_canonR0_eq_of_polDivDiffMap_eq h
  rw [polyT_eq_canon (S := S₁), polyT_eq_canon (S := S₂), hQ, hR]

/-- **Proposition 5 (`\ref{canform}`, first form)**: Every polynomial divided difference operator
has a unique presentation with `P = 0` and `S = 0`. -/
theorem existsUnique_firstForm {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    ∃! qr : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R,
      π = polDivDiffMap i 0 qr.1 qr.2 0 := by
  obtain ⟨P, Q, R₀, S, rfl⟩ := isPolDivDiffOp_iff.mp hπ
  refine ⟨⟨canonQ0 P Q S, canonR0 P R₀ S⟩, polDivDiffMap_eq_firstForm i P Q R₀ S, ?_⟩
  rintro ⟨Q', R'⟩ h
  have h1 := polDivDiffMap_firstForm_inj
    ((polDivDiffMap_eq_firstForm i P Q R₀ S).symm.trans h)
  exact Prod.ext h1.1.symm h1.2.symm

private lemma polDivDiffMap_shift_symR (i : Fin (n - 1))
    (P Q R₀ : MvPolynomial (Fin 2) R) :
    let Rtilde := symPreimage 0 1 (symPart 0 1 R₀)
    polDivDiffMap i P Q R₀ 0 =
      polDivDiffMap i (P + Rtilde) (Q - swap2 Rtilde) (posPart 0 1 R₀) 0 := by
  intro Rtilde
  have hs : rename (Equiv.swap (0 : Fin 2) 1) (symPart 0 1 R₀) = symPart 0 1 R₀ :=
    rename_swap_symPart 0 1 R₀
  have hdiv : divDiff2 Rtilde = symPart 0 1 R₀ := by
    rw [divDiff2_def]
    exact swapDividedDiff_symPreimage (by decide : (0 : Fin 2) ≠ 1) hs
  rw [polDivDiffMap_eq_firstForm i P Q R₀ 0,
    polDivDiffMap_eq_firstForm i (P + Rtilde) (Q - swap2 Rtilde) (posPart 0 1 R₀) 0]
  have hQ : canonQ0 P Q 0 = canonQ0 (P + Rtilde) (Q - swap2 Rtilde) 0 := by
    rw [canonQ0_def, canonQ0_def, map_add]; ring
  have hR : canonR0 P R₀ 0 = canonR0 (P + Rtilde) (posPart 0 1 R₀) 0 := by
    rw [canonR0_def, canonR0_def, map_add, hdiv]
    conv_lhs => rw [← posPart_add_symPart 0 1 R₀]
    ring
  rw [hQ, hR]

theorem polDivDiffMap_secondForm_inj {i : Fin (n - 1)}
    {P₁ Q₁ R₁ P₂ Q₂ R₂ : MvPolynomial (Fin 2) R}
    (hP₁ : IsPos2 P₁) (hP₂ : IsPos2 P₂) (hR₁ : IsPos2 R₁) (hR₂ : IsPos2 R₂)
    (h : polDivDiffMap i P₁ Q₁ R₁ 0 = polDivDiffMap i P₂ Q₂ R₂ 0) :
    P₁ = P₂ ∧ Q₁ = Q₂ ∧ R₁ = R₂ := by
  obtain ⟨hQ, hR⟩ := canonQ0_canonR0_eq_of_polDivDiffMap_eq h
  rw [canonR0_def, canonR0_def, add_zero, add_zero] at hR
  have hsym₁ : rename (Equiv.swap (0 : Fin 2) 1) (divDiff2 P₁) = divDiff2 P₁ := by
    rw [← swap2_def]; exact swap2_divDiff2 P₁
  have hsym₂ : rename (Equiv.swap (0 : Fin 2) 1) (divDiff2 P₂) = divDiff2 P₂ := by
    rw [← swap2_def]; exact swap2_divDiff2 P₂
  obtain ⟨hReq, hdiv⟩ := unique_pos_add_sym
    ((isPos2_iff R₁).mp hR₁) ((isPos2_iff R₂).mp hR₂) hsym₁ hsym₂ hR
  have hPeq : P₁ = P₂ := divDiff2_bijOn_isPos2.injOn hP₁ hP₂ hdiv
  rw [canonQ0_def, canonQ0_def, hPeq, mul_zero, sub_zero, sub_zero] at hQ
  exact ⟨hPeq, add_left_cancel hQ, hReq⟩

theorem polDivDiffMap_thirdForm_inj {i : Fin (n - 1)}
    {P₁ Q₁ R₁ P₂ Q₂ R₂ : MvPolynomial (Fin 2) R}
    (hQ₁ : IsPos2 Q₁) (hQ₂ : IsPos2 Q₂) (hR₁ : IsPos2 R₁) (hR₂ : IsPos2 R₂)
    (h : polDivDiffMap i P₁ Q₁ R₁ 0 = polDivDiffMap i P₂ Q₂ R₂ 0) :
    P₁ = P₂ ∧ Q₁ = Q₂ ∧ R₁ = R₂ := by
  obtain ⟨hQ, hR⟩ := canonQ0_canonR0_eq_of_polDivDiffMap_eq h
  have hT := polyT_eq_of_polDivDiffMap_eq h
  rw [canonR0_def, canonR0_def, add_zero, add_zero] at hR
  have hsym₁ : rename (Equiv.swap (0 : Fin 2) 1) (divDiff2 P₁) = divDiff2 P₁ := by
    rw [← swap2_def]; exact swap2_divDiff2 P₁
  have hsym₂ : rename (Equiv.swap (0 : Fin 2) 1) (divDiff2 P₂) = divDiff2 P₂ := by
    rw [← swap2_def]; exact swap2_divDiff2 P₂
  obtain ⟨hReq, hdiv⟩ := unique_pos_add_sym
    ((isPos2_iff R₁).mp hR₁) ((isPos2_iff R₂).mp hR₂) hsym₁ hsym₂ hR
  rw [polyT_def, polyT_def, hReq] at hT
  have hsub : P₁ - P₂ = Q₂ - Q₁ := by linear_combination hT
  have hpos : IsPairPos (0 : Fin 2) 1 (Q₂ - Q₁) :=
    isPairPos_sub ((isPos2_iff Q₂).mp hQ₂) ((isPos2_iff Q₁).mp hQ₁)
  have hsym : rename (Equiv.swap (0 : Fin 2) 1) (Q₂ - Q₁) = Q₂ - Q₁ := by
    rw [← hsub, ← swap2_def, ← divDiff2_eq_zero_iff, map_sub, hdiv, sub_self]
  have hQz : Q₂ - Q₁ = 0 := eq_zero_of_isPairPos_of_rename_swap hpos hsym
  have hQeq : Q₁ = Q₂ := (sub_eq_zero.mp hQz).symm
  rw [hQeq, sub_self, sub_eq_zero] at hsub
  exact ⟨hsub, hQeq, hReq⟩

private lemma exists_second_and_third_from (i : Fin (n - 1))
    (P Q R₀ S : MvPolynomial (Fin 2) R) :
    let R' := R₀ + S
    let Q' := Q - (X 0 - X 1) * S
    let Rtilde := symPreimage 0 1 (symPart 0 1 R')
    let P₁ := P + Rtilde
    let Q₁ := Q' - swap2 Rtilde
    let RPlus := posPart 0 1 R'
    IsPos2 RPlus ∧
      IsPos2 (posPart 0 1 P₁) ∧
      IsPos2 (posPart 0 1 Q₁) ∧
      polDivDiffMap i P Q R₀ S =
        polDivDiffMap i (posPart 0 1 P₁) (Q₁ + symPart 0 1 P₁) RPlus 0 ∧
      polDivDiffMap i P Q R₀ S =
        polDivDiffMap i (P₁ + symPart 0 1 Q₁) (posPart 0 1 Q₁) RPlus 0 ∧
      posPart 0 1 P₁ + (Q₁ + symPart 0 1 P₁) =
        (P₁ + symPart 0 1 Q₁) + posPart 0 1 Q₁ := by
  intro R' Q' Rtilde P₁ Q₁ RPlus
  have hS := polDivDiffMap_eq_elim_S i P Q R₀ S
  have hR := polDivDiffMap_shift_symR i P Q' R'
  have h2 : polDivDiffMap i P₁ Q₁ RPlus 0 =
      polDivDiffMap i (posPart 0 1 P₁) (Q₁ + symPart 0 1 P₁) RPlus 0 := by
    rw [polDivDiffMap_eq_firstForm i P₁ Q₁ RPlus 0,
      polDivDiffMap_eq_firstForm i (posPart 0 1 P₁) (Q₁ + symPart 0 1 P₁) RPlus 0]
    have hsP : swap2 (symPart 0 1 P₁) = symPart 0 1 P₁ := by
      rw [swap2_def]; exact rename_swap_symPart 0 1 P₁
    have hdP : divDiff2 (symPart 0 1 P₁) = 0 := (divDiff2_eq_zero_iff _).mpr hsP
    have hP : posPart 0 1 P₁ + symPart 0 1 P₁ = P₁ := posPart_add_symPart 0 1 P₁
    have hQ : canonQ0 P₁ Q₁ 0 = canonQ0 (posPart 0 1 P₁) (Q₁ + symPart 0 1 P₁) 0 := by
      rw [canonQ0_def, canonQ0_def]
      conv_lhs => rw [← hP, map_add, hsP]
      ring
    have hR0 : canonR0 P₁ RPlus 0 = canonR0 (posPart 0 1 P₁) RPlus 0 := by
      rw [canonR0_def, canonR0_def]
      conv_lhs => rw [← hP, map_add, hdP]
      ring
    rw [hQ, hR0]
  have h3 : polDivDiffMap i P₁ Q₁ RPlus 0 =
      polDivDiffMap i (P₁ + symPart 0 1 Q₁) (posPart 0 1 Q₁) RPlus 0 := by
    rw [polDivDiffMap_eq_firstForm i P₁ Q₁ RPlus 0,
      polDivDiffMap_eq_firstForm i (P₁ + symPart 0 1 Q₁) (posPart 0 1 Q₁) RPlus 0]
    have hsQ : swap2 (symPart 0 1 Q₁) = symPart 0 1 Q₁ := by
      rw [swap2_def]; exact rename_swap_symPart 0 1 Q₁
    have hdQ : divDiff2 (symPart 0 1 Q₁) = 0 := (divDiff2_eq_zero_iff _).mpr hsQ
    have hQdec : posPart 0 1 Q₁ + symPart 0 1 Q₁ = Q₁ := posPart_add_symPart 0 1 Q₁
    have hQ : canonQ0 P₁ Q₁ 0 = canonQ0 (P₁ + symPart 0 1 Q₁) (posPart 0 1 Q₁) 0 := by
      rw [canonQ0_def, canonQ0_def]
      conv_lhs => rw [← hQdec]
      conv_rhs => rw [map_add, hsQ]
      ring
    have hR0 : canonR0 P₁ RPlus 0 = canonR0 (P₁ + symPart 0 1 Q₁) RPlus 0 := by
      rw [canonR0_def, canonR0_def]
      conv_rhs => rw [map_add, hdQ]
      ring
    rw [hQ, hR0]
  refine ⟨(isPos2_iff _).mpr (isPairPos_posPart 0 1 R'),
    (isPos2_iff _).mpr (isPairPos_posPart 0 1 P₁),
    (isPos2_iff _).mpr (isPairPos_posPart 0 1 Q₁),
    hS.trans (hR.trans h2), hS.trans (hR.trans h3), ?_⟩
  have hP := posPart_add_symPart 0 1 P₁
  have hQ := posPart_add_symPart 0 1 Q₁
  linear_combination hP - hQ

/-- **Proposition 5 (`\ref{canform}`, second form)**: Every polynomial divided difference operator
has a unique presentation `(P₊, Q⁺, R₊)` with `S = 0` and `P₊, R₊` $\partial$-positive. -/
theorem existsUnique_secondForm {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    ∃! t : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R,
      IsPos2 t.1 ∧ IsPos2 t.2.2 ∧ π = polDivDiffMap i t.1 t.2.1 t.2.2 0 := by
  obtain ⟨P, Q, R₀, S, rfl⟩ := isPolDivDiffOp_iff.mp hπ
  have h := exists_second_and_third_from i P Q R₀ S
  dsimp only at h
  refine ⟨⟨_, _, _⟩, ⟨h.2.1, h.1, h.2.2.2.1⟩, ?_⟩
  rintro ⟨P', Q', R'⟩ ⟨hP', hR', heq⟩
  obtain ⟨hP, hQ, hR⟩ := polDivDiffMap_secondForm_inj h.2.1 hP' h.1 hR'
    (h.2.2.2.1.symm.trans heq)
  exact Prod.ext hP.symm (Prod.ext hQ.symm hR.symm)

/-- **Proposition 5 (`\ref{canform}`, third form)**: Every polynomial divided difference operator
has a unique presentation `(P⁺, Q₊, R₊)` with `S = 0` and `Q₊, R₊` $\partial$-positive. -/
theorem existsUnique_thirdForm {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    ∃! t : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R,
      IsPos2 t.2.1 ∧ IsPos2 t.2.2 ∧ π = polDivDiffMap i t.1 t.2.1 t.2.2 0 := by
  obtain ⟨P, Q, R₀, S, rfl⟩ := isPolDivDiffOp_iff.mp hπ
  have h := exists_second_and_third_from i P Q R₀ S
  dsimp only at h
  refine ⟨⟨_, _, _⟩, ⟨h.2.2.1, h.1, h.2.2.2.2.1⟩, ?_⟩
  rintro ⟨P', Q', R'⟩ ⟨hQ', hR', heq⟩
  obtain ⟨hP, hQ, hR⟩ := polDivDiffMap_thirdForm_inj h.2.2.1 hQ' h.1 hR'
    (h.2.2.2.2.1.symm.trans heq)
  exact Prod.ext hP.symm (Prod.ext hQ.symm hR.symm)

/-- Canonical $Q_0$ polynomial of a polynomial divided difference operator `π`. -/
noncomputable def opQ0 {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : MvPolynomial (Fin 2) R :=
  (existsUnique_firstForm hπ).exists.choose.1

/-- Canonical $R_0$ polynomial of a polynomial divided difference operator `π`. -/
noncomputable def opR0 {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : MvPolynomial (Fin 2) R :=
  (existsUnique_firstForm hπ).exists.choose.2

/-- Canonical invariant $T$-polynomial of a polynomial divided difference operator `π`. -/
noncomputable def opT {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : MvPolynomial (Fin 2) R :=
  (X 0 - X 1) * opR0 hπ + opQ0 hπ

/-- Canonical $P_+$ polynomial (second form) of `π`. -/
noncomputable def opPPlus {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : MvPolynomial (Fin 2) R :=
  (existsUnique_secondForm hπ).exists.choose.1

/-- Canonical $Q^+$ polynomial (second form) of `π`. -/
noncomputable def opQSup {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : MvPolynomial (Fin 2) R :=
  (existsUnique_secondForm hπ).exists.choose.2.1

/-- Canonical $\partial$-positive $R_+$ polynomial (shared by second and third forms) of `π`. -/
noncomputable def opRPlus {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : MvPolynomial (Fin 2) R :=
  (existsUnique_secondForm hπ).exists.choose.2.2

/-- Canonical $P^+$ polynomial (third form) of `π`. -/
noncomputable def opPSup {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : MvPolynomial (Fin 2) R :=
  (existsUnique_thirdForm hπ).exists.choose.1

/-- Canonical $Q_+$ polynomial (third form) of `π`. -/
noncomputable def opQSub {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : MvPolynomial (Fin 2) R :=
  (existsUnique_thirdForm hπ).exists.choose.2.1

lemma opT_def {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) :
    opT hπ = (X 0 - X 1) * opR0 hπ + opQ0 hπ := by rfl

theorem polDivDiffMap_opQ0_opR0 {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    π = polDivDiffMap i 0 (opQ0 hπ) (opR0 hπ) 0 :=
  (existsUnique_firstForm hπ).exists.choose_spec

theorem opQ0_eq {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) {P Q R₀ S : MvPolynomial (Fin 2) R}
    (h : π = polDivDiffMap i P Q R₀ S) :
    opQ0 hπ = canonQ0 P Q S := by
  have h1 := (canonQ0_canonR0_eq_of_polDivDiffMap_eq
    ((polDivDiffMap_opQ0_opR0 hπ).symm.trans h)).1
  rwa [canonQ0_zero_zero] at h1

theorem opR0_eq {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) {P Q R₀ S : MvPolynomial (Fin 2) R}
    (h : π = polDivDiffMap i P Q R₀ S) :
    opR0 hπ = canonR0 P R₀ S := by
  have h1 := (canonQ0_canonR0_eq_of_polDivDiffMap_eq
    ((polDivDiffMap_opQ0_opR0 hπ).symm.trans h)).2
  rwa [canonR0_zero_zero] at h1

theorem opT_eq {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) {P Q R₀ S : MvPolynomial (Fin 2) R}
    (h : π = polDivDiffMap i P Q R₀ S) :
    opT hπ = polyT P Q R₀ := by
  rw [opT_def, opR0_eq hπ h, opQ0_eq hπ h, ← polyT_eq_canon (S := S)]

theorem mul_apply_eq_opT_sub_opQ0 {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (f : MvPolynomial (Fin n) R) :
    (X (strand i) - X (strandSucc i)) * π f =
      pairEmbed i (opT hπ) * f - pairEmbed i (opQ0 hπ) * rename (transposition i) f := by
  conv_lhs => rw [polDivDiffMap_opQ0_opR0 hπ]
  rw [mul_polDivDiffMap_eq, polyT_def, canonQ0_def, opT_def]
  simp

theorem opPPlus_isPos2 {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : IsPos2 (opPPlus hπ) :=
  (existsUnique_secondForm hπ).exists.choose_spec.1

theorem opRPlus_isPos2 {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : IsPos2 (opRPlus hπ) :=
  (existsUnique_secondForm hπ).exists.choose_spec.2.1

theorem polDivDiffMap_opSecond {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    π = polDivDiffMap i (opPPlus hπ) (opQSup hπ) (opRPlus hπ) 0 :=
  (existsUnique_secondForm hπ).exists.choose_spec.2.2

theorem opQSub_isPos2 {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : IsPos2 (opQSub hπ) :=
  (existsUnique_thirdForm hπ).exists.choose_spec.1

theorem opRPlus_third_eq {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) :
    (existsUnique_thirdForm hπ).exists.choose.2.2 = opRPlus hπ := by
  have h2 := polDivDiffMap_opSecond hπ
  have h3 := (existsUnique_thirdForm hπ).exists.choose_spec.2.2
  have hR := (canonQ0_canonR0_eq_of_polDivDiffMap_eq (h3.symm.trans h2)).2
  rw [canonR0_def, canonR0_def, add_zero, add_zero] at hR
  have hsym₁ : rename (Equiv.swap (0 : Fin 2) 1)
      (divDiff2 (existsUnique_thirdForm hπ).exists.choose.1) =
      divDiff2 (existsUnique_thirdForm hπ).exists.choose.1 := by
    rw [← swap2_def]; exact swap2_divDiff2 _
  have hsym₂ : rename (Equiv.swap (0 : Fin 2) 1) (divDiff2 (opPPlus hπ)) =
      divDiff2 (opPPlus hπ) := by
    rw [← swap2_def]; exact swap2_divDiff2 _
  exact (unique_pos_add_sym
    ((isPos2_iff _).mp (existsUnique_thirdForm hπ).exists.choose_spec.2.1)
    ((isPos2_iff _).mp (opRPlus_isPos2 hπ)) hsym₁ hsym₂ hR).1

theorem polDivDiffMap_opThird {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    π = polDivDiffMap i (opPSup hπ) (opQSub hπ) (opRPlus hπ) 0 := by
  rw [← opRPlus_third_eq hπ]
  exact (existsUnique_thirdForm hπ).exists.choose_spec.2.2

/-- **Proposition 5 (`\ref{canform}`, final identities)**: `P₊ + Q⁺ = P⁺ + Q₊`,
$Q_0 = s(P_+) + Q^+ = s(P^+) + Q_+$, $R_0 = R_+ + \partial(P_+) = R_+ + \partial(P^+)$, and
$T = P_+ + (x_i - x_{i+1}) R_+ + Q^+ = P^+ + (x_i - x_{i+1}) R_+ + Q_+$. -/
theorem opPPlus_add_opQSup_eq {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    opPPlus hπ + opQSup hπ = opPSup hπ + opQSub hπ := by
  have hT2 := opT_eq hπ (polDivDiffMap_opSecond hπ)
  have hT3 := opT_eq hπ (polDivDiffMap_opThird hπ)
  rw [polyT_def] at hT2 hT3
  linear_combination hT3 - hT2

end CanonicalForms

/-! ### 3. Quadratic Braid Relations (`\ref{quadcom}`) -/

section QuadraticRelations

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma polDivDiffMap_firstForm_comp {i k : Fin (n - 1)}
    (hik : (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i)
    (Q₁ R₁ Q₂ R₂ : MvPolynomial (Fin 2) R) (f : MvPolynomial (Fin n) R) :
    polDivDiffMap i 0 Q₁ R₁ 0 (polDivDiffMap k 0 Q₂ R₂ 0 f) =
      pairEmbed i Q₁ * pairEmbed k Q₂ * adjDividedDiff R i (adjDividedDiff R k f) +
        pairEmbed i Q₁ * pairEmbed k R₂ * adjDividedDiff R i f +
        pairEmbed i R₁ * pairEmbed k Q₂ * adjDividedDiff R k f +
        pairEmbed i R₁ * pairEmbed k R₂ * f := by
  have hdQ : adjDividedDiff R i (pairEmbed k Q₂ * adjDividedDiff R k f) =
      pairEmbed k Q₂ * adjDividedDiff R i (adjDividedDiff R k f) :=
    adjDividedDiff_pairEmbed_mul_of_dist_ge_two hik.symm Q₂ (adjDividedDiff R k f)
  have hdR : adjDividedDiff R i (pairEmbed k R₂ * f) =
      pairEmbed k R₂ * adjDividedDiff R i f :=
    adjDividedDiff_pairEmbed_mul_of_dist_ge_two hik.symm R₂ f
  simp only [polDivDiffMap_apply, map_zero, zero_mul, zero_add, add_zero, map_add, hdQ, hdR]
  ring

/-- **Proposition 7 (`\ref{quadcom}`)**: Any two polynomial divided difference operators with
$|k - i| \ge 2$ commute: $\pi_i \circ \pi_k = \pi_k \circ \pi_i$. -/
theorem polDivDiffMap_comm_of_dist_ge_two {i k : Fin (n - 1)}
    (hik : (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i)
    (P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ S₂ : MvPolynomial (Fin 2) R) :
    polDivDiffMap i P₁ Q₁ R₁ S₁ ∘ₗ polDivDiffMap k P₂ Q₂ R₂ S₂ =
      polDivDiffMap k P₂ Q₂ R₂ S₂ ∘ₗ polDivDiffMap i P₁ Q₁ R₁ S₁ := by
  rw [polDivDiffMap_eq_firstForm i P₁ Q₁ R₁ S₁, polDivDiffMap_eq_firstForm k P₂ Q₂ R₂ S₂]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.comp_apply]
  rw [polDivDiffMap_firstForm_comp hik, polDivDiffMap_firstForm_comp hik.symm]
  have hcomm : adjDividedDiff R i (adjDividedDiff R k f) =
      adjDividedDiff R k (adjDividedDiff R i f) := by
    have h := LinearMap.congr_fun (adjDividedDiff_comm (R := R) hik) f
    simpa only [mul_apply_eq_comp] using h
  rw [hcomm]
  ring

/-- **Proposition 7 (`\ref{quadcom}`, `IsPolDivDiffOp` form)**: Two operators satisfying
`IsPolDivDiffOp` at indices `i` and `k` with $|k - i| \ge 2$ commute. -/
theorem commute_of_isPolDivDiffOp_of_dist_ge_two {i k : Fin (n - 1)}
    (hik : (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i)
    {π₁ π₂ : Module.End R (MvPolynomial (Fin n) R)}
    (h₁ : IsPolDivDiffOp i π₁) (h₂ : IsPolDivDiffOp k π₂) :
    π₁ ∘ₗ π₂ = π₂ ∘ₗ π₁ := by
  obtain ⟨P₁, Q₁, R₁, S₁, rfl⟩ := isPolDivDiffOp_iff.mp h₁
  obtain ⟨P₂, Q₂, R₂, S₂, rfl⟩ := isPolDivDiffOp_iff.mp h₂
  exact polDivDiffMap_comm_of_dist_ge_two hik P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ S₂

end QuadraticRelations

/-! ### 4. Univariate Polynomial Embeddings into `MvPolynomial (Fin 2) R` -/

section Univar

variable {R : Type*}

/-- Canonical embedding of univariate polynomials in the first variable `X 0` of
`MvPolynomial (Fin 2) R`. -/
noncomputable def univar0 [CommSemiring R] : Polynomial R →ₐ[R] MvPolynomial (Fin 2) R :=
  Polynomial.aeval (X 0)

/-- Canonical embedding of univariate polynomials in the second variable `X 1` of
`MvPolynomial (Fin 2) R`. -/
noncomputable def univar1 [CommSemiring R] : Polynomial R →ₐ[R] MvPolynomial (Fin 2) R :=
  Polynomial.aeval (X 1)

lemma univar0_def [CommSemiring R] :
    (univar0 : Polynomial R →ₐ[R] MvPolynomial (Fin 2) R) = Polynomial.aeval (X 0) := by rfl

lemma univar1_def [CommSemiring R] :
    (univar1 : Polynomial R →ₐ[R] MvPolynomial (Fin 2) R) = Polynomial.aeval (X 1) := by rfl

@[simp] theorem univar0_X [CommSemiring R] :
    univar0 (Polynomial.X : Polynomial R) = X 0 := by
  rw [univar0_def, Polynomial.aeval_X]

@[simp] theorem univar1_X [CommSemiring R] :
    univar1 (Polynomial.X : Polynomial R) = X 1 := by
  rw [univar1_def, Polynomial.aeval_X]

theorem univar0_C [CommSemiring R] (r : R) :
    univar0 (Polynomial.C r) = (C r : MvPolynomial (Fin 2) R) := by
  rw [univar0_def, Polynomial.C_eq_algebraMap, AlgHom.commutes, MvPolynomial.algebraMap_eq]

theorem univar1_C [CommSemiring R] (r : R) :
    univar1 (Polynomial.C r) = (C r : MvPolynomial (Fin 2) R) := by
  rw [univar1_def, Polynomial.C_eq_algebraMap, AlgHom.commutes, MvPolynomial.algebraMap_eq]

@[simp] theorem swap2_univar0 [CommSemiring R] (q : Polynomial R) :
    swap2 (univar0 q) = univar1 q := by
  induction q using Polynomial.induction_on with
  | C r => rw [univar0_C, univar1_C, swap2_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n r h =>
    simp only [map_mul, map_pow, univar0_X, univar1_X, swap2_X_zero] at h ⊢
    rw [pow_succ, ← mul_assoc, h, mul_assoc]

@[simp] theorem swap2_univar1 [CommSemiring R] (q : Polynomial R) :
    swap2 (univar1 q) = univar0 q := by
  rw [← swap2_univar0, swap2_swap2]

theorem univar0_monomial [CommSemiring R] (n : ℕ) (r : R) :
    univar0 (Polynomial.monomial n r) = MvPolynomial.monomial (Finsupp.single 0 n) r := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, univar0_X, univar0_C,
    MvPolynomial.C_mul_X_pow_eq_monomial]

theorem univar1_monomial [CommSemiring R] (n : ℕ) (r : R) :
    univar1 (Polynomial.monomial n r) = MvPolynomial.monomial (Finsupp.single 1 n) r := by
  rw [← swap2_univar0, univar0_monomial, swap2_def]
  simp [MvPolynomial.rename_monomial]

theorem coeff_univar0 [CommSemiring R] (q : Polynomial R) (d : Fin 2 →₀ ℕ) :
    (univar0 q).coeff d = if d 1 = 0 then q.coeff (d 0) else 0 := by
  conv_lhs => rw [q.as_sum_support, map_sum]
  simp only [univar0_monomial, coeff_sum, coeff_monomial]
  have heq : ∀ x : ℕ, (Finsupp.single (0 : Fin 2) x = d) ↔ (d 1 = 0 ∧ x = d 0) := by
    intro x
    constructor
    · intro h; subst h; simp
    · rintro ⟨hd1, rfl⟩; ext i; fin_cases i <;> simp [hd1]
  by_cases hd1 : d 1 = 0
  · simp only [hd1, ↓reduceIte]
    rw [Finset.sum_eq_single (d 0)]
    · simp [heq, hd1]
    · intro b _ hbd; simp [heq, hd1, hbd]
    · intro hmem; simp [Polynomial.notMem_support_iff.mp hmem]
  · simp [hd1, heq]

theorem coeff_univar1 [CommSemiring R] (q : Polynomial R) (d : Fin 2 →₀ ℕ) :
    (univar1 q).coeff d = if d 0 = 0 then q.coeff (d 1) else 0 := by
  conv_lhs => rw [q.as_sum_support, map_sum]
  simp only [univar1_monomial, coeff_sum, coeff_monomial]
  have heq : ∀ x : ℕ, (Finsupp.single (1 : Fin 2) x = d) ↔ (d 0 = 0 ∧ x = d 1) := by
    intro x
    constructor
    · intro h; subst h; simp
    · rintro ⟨hd0, rfl⟩; ext i; fin_cases i <;> simp [hd0]
  by_cases hd0 : d 0 = 0
  · simp only [hd0, ↓reduceIte]
    rw [Finset.sum_eq_single (d 1)]
    · simp [heq, hd0]
    · intro b _ hbd; simp [heq, hd0, hbd]
    · intro hmem; simp [Polynomial.notMem_support_iff.mp hmem]
  · simp [hd0, heq]

theorem univar0_injective [CommSemiring R] :
    Function.Injective (univar0 : Polynomial R →ₐ[R] MvPolynomial (Fin 2) R) := by
  intro p q h
  ext n
  have hc := congrArg (fun f : MvPolynomial (Fin 2) R ↦ f.coeff (Finsupp.single 0 n)) h
  simpa [coeff_univar0] using hc

theorem univar1_injective [CommSemiring R] :
    Function.Injective (univar1 : Polynomial R →ₐ[R] MvPolynomial (Fin 2) R) := by
  intro p q h
  ext n
  have hc := congrArg (fun f : MvPolynomial (Fin 2) R ↦ f.coeff (Finsupp.single 1 n)) h
  simpa [coeff_univar1] using hc

theorem degreeOf_one_univar0 [CommSemiring R] (q : Polynomial R) :
    (univar0 q).degreeOf 1 = 0 := by
  classical
  rw [degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
  rw [mem_support_iff, coeff_univar0] at hd
  by_contra h0
  simp [show d 1 ≠ 0 by omega] at hd

theorem degreeOf_zero_univar1 [CommSemiring R] (q : Polynomial R) :
    (univar1 q).degreeOf 0 = 0 := by
  classical
  rw [degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
  rw [mem_support_iff, coeff_univar1] at hd
  by_contra h0
  simp [show d 0 ≠ 0 by omega] at hd

theorem degreeOf_zero_univar0 [CommSemiring R] (q : Polynomial R) :
    (univar0 q).degreeOf 0 = q.natDegree := by
  classical
  rw [degreeOf_eq_sup]
  apply le_antisymm
  · refine Finset.sup_le fun d hd ↦ ?_
    rw [mem_support_iff, coeff_univar0] at hd
    split_ifs at hd with h1
    · exact Polynomial.le_natDegree_of_ne_zero hd
    · exact absurd rfl hd
  · by_cases hq : q = 0
    · simp [hq]
    · have hmem : Finsupp.single (0 : Fin 2) q.natDegree ∈ (univar0 q).support := by
        rw [mem_support_iff, coeff_univar0]
        simpa using Polynomial.leadingCoeff_ne_zero.mpr hq
      have hle := Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 0) hmem
      simpa using hle

theorem degreeOf_one_univar1 [CommSemiring R] (q : Polynomial R) :
    (univar1 q).degreeOf 1 = q.natDegree := by
  classical
  rw [degreeOf_eq_sup]
  apply le_antisymm
  · refine Finset.sup_le fun d hd ↦ ?_
    rw [mem_support_iff, coeff_univar1] at hd
    split_ifs at hd with h0
    · exact Polynomial.le_natDegree_of_ne_zero hd
    · exact absurd rfl hd
  · by_cases hq : q = 0
    · simp [hq]
    · have hmem : Finsupp.single (1 : Fin 2) q.natDegree ∈ (univar1 q).support := by
        rw [mem_support_iff, coeff_univar1]
        simpa using Polynomial.leadingCoeff_ne_zero.mpr hq
      have hle := Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 1) hmem
      simpa using hle

theorem eq_univar0_of_degreeOf_one_eq_zero [CommSemiring R] {p : MvPolynomial (Fin 2) R}
    (hp : p.degreeOf 1 = 0) : ∃ q : Polynomial R, p = univar0 q := by
  refine ⟨∑ d ∈ p.support, Polynomial.monomial (d 0) (p.coeff d), ?_⟩
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : d 1 = 0 := Nat.eq_zero_of_le_zero (hp ▸ le_degreeOf_of_mem_support _ hd)
  have hdeq : d = Finsupp.single 0 (d 0) := by ext i; fin_cases i <;> simp [hd1]
  rw [univar0_monomial]
  exact congrArg (fun m ↦ MvPolynomial.monomial m (p.coeff d)) hdeq

theorem eq_univar1_of_degreeOf_zero_eq_zero [CommSemiring R] {p : MvPolynomial (Fin 2) R}
    (hp : p.degreeOf 0 = 0) : ∃ q : Polynomial R, p = univar1 q := by
  refine ⟨∑ d ∈ p.support, Polynomial.monomial (d 1) (p.coeff d), ?_⟩
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d 0 = 0 := Nat.eq_zero_of_le_zero (hp ▸ le_degreeOf_of_mem_support _ hd)
  have hdeq : d = Finsupp.single 1 (d 1) := by ext i; fin_cases i <;> simp [hd0]
  rw [univar1_monomial]
  exact congrArg (fun m ↦ MvPolynomial.monomial m (p.coeff d)) hdeq

end Univar

end Papers.arxiv_2404_19395
