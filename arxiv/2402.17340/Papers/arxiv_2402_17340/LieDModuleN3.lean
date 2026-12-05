module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyuki Ochiai, "A D-module approach to
   invariant distributions with finitely many orbits", arXiv:2402.17340 (v1),
   https://arxiv.org/abs/2402.17340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2402_17340.DModuleN3
public import Papers.arxiv_2402_17340.LieDModuleN2
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.FiniteLength
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Lie Subalgebras, Characters, Erratum Disproofs, and Non-Holonomicity for $n = 3$

Formalization of the Lie-algebraic and $\mathcal{D}$-module structures for $n = 3$ in §3.1 of
Hiroyuki Ochiai, *A D-module approach to invariant distributions with finitely many orbits*
(`arXiv:2402.17340v1`), under standard Lean axioms:

- Solvable complex Lie subalgebras
  $\mathfrak{h}_3 \subset \mathfrak{h}_1 \subset \mathfrak{gl}(6, \mathbb{C})$ of complex
  dimensions $6$ and $15$.
- Formalization and disproofs of the printed errata in lines 751, 758, 774, and 780 of `main.tex`:
  $\chi_l(E_{i6}) = 0$ ($2 \le i \le 6$) forces $\chi_l(E_{66}) = 0$, giving
  $(\rho - \chi_l)(\mathfrak{h}_1) \nsubseteq \mathcal{I}_{1l}$,
  $\mathcal{I}_3^{\mathrm{print}} \nsubseteq \mathcal{I}_{1l}$, and
  $(\rho - \chi^{\mathrm{print}})(\mathfrak{h}_3) \nsubseteq \mathcal{I}_{1l}$.
- Sharp repair $\chi_l(E_{66}) = 1$ giving $\chi = \chi_l|_{\mathfrak{h}_3} = 0$,
  $\mathcal{I}_3 \subset \mathcal{I}_{1l}$, the full inclusion square, Lagrange-interpolation
  surjectivity $\mathcal{M}_3 \to \bigoplus_{l=0}^L \mathcal{M}_{1l}$, and non-holonomicity of
  $\mathcal{M}_3 = \mathcal{D}/\mathcal{I}_3$.

## Main declarations

- `Papers.arxiv_2402_17340.E6`, `Papers.arxiv_2402_17340.h1N3`,
  `Papers.arxiv_2402_17340.h3N3`, `Papers.arxiv_2402_17340.h3N3_le_h1N3`,
  `Papers.arxiv_2402_17340.finrank_h1N3`, `Papers.arxiv_2402_17340.finrank_h3N3`,
  `Papers.arxiv_2402_17340.instIsSolvableH1N3`, `Papers.arxiv_2402_17340.instIsSolvableH3N3`.
- `Papers.arxiv_2402_17340.charChiLN3Printed`, `Papers.arxiv_2402_17340.charChiN3Printed`,
  `Papers.arxiv_2402_17340.idealI3N3Printed`,
  `Papers.arxiv_2402_17340.not_range_rhoSubChi_charChiLN3Printed_subset_idealI1N3`,
  `Papers.arxiv_2402_17340.not_idealI3N3Printed_le_idealI1N3`,
  `Papers.arxiv_2402_17340.not_range_rhoSubChi_charChiN3Printed_subset_idealI1N3`.
- `Papers.arxiv_2402_17340.charChiLN3`, `Papers.arxiv_2402_17340.charChiN3`,
  `Papers.arxiv_2402_17340.charChiLN3_comp_inclusion`, `Papers.arxiv_2402_17340.idealI3N3`,
  `Papers.arxiv_2402_17340.moduleM3N3`, `Papers.arxiv_2402_17340.diagram_inclusions_n3`,
  `Papers.arxiv_2402_17340.surjective_quotientMap_M3_to_M1_n3`,
  `Papers.arxiv_2402_17340.quotientMapM3ToDirectSumN3`,
  `Papers.arxiv_2402_17340.surjective_quotientMapM3ToDirectSumN3`,
  `Papers.arxiv_2402_17340.not_isHolonomic_moduleM3N3`.

## Source correspondence

- `main.tex` (§3.1, lines 740–782).

## Formalization Notes

- `main.tex` (§3.1, lines 751, 758, 774, 780):
  $\chi_l(E_{i6}) = 0$ ($2 \le i \le 6$) forces $\chi_l(E_{66}) = 0$, giving
  $(\rho - \chi_l)(E_{66}) = -z_6 \partial_6 \equiv 1 \pmod{\mathcal{I}_{1l}}$, so
  $(\rho - \chi_l)(\mathfrak{h}_1) \nsubseteq \mathcal{I}_{1l}$ and
  $z_4 \partial_4 + z_5 \partial_5 + z_6 \partial_6 - 1 \notin \mathcal{I}_{1l}$.
  Repaired by $\chi_l(E_{66}) = 1$, giving $\chi = 0$ on $\mathfrak{h}_3$ and
  $z_4 \partial_4 + z_5 \partial_5 + z_6 \partial_6 \in \mathcal{I}_{1l}$.
-/

public section

namespace Papers.arxiv_2402_17340

open WeylAlgebra
open scoped Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Standard matrix units $E_{ij} \in \mathfrak{gl}(6, \mathbb{C})$ -/

/-- Standard $(i, j)$ matrix unit $E_{ij}$ in $\mathfrak{gl}(6, \mathbb{C})$ (0-indexed). -/
def E6 (i j : Fin 6) : Matrix (Fin 6) (Fin 6) ℂ := Matrix.single i j (1 : ℂ)

/-- Unfolding of `E6` as `Matrix.single`. -/
theorem E6_def (i j : Fin 6) : E6 i j = Matrix.single i j (1 : ℂ) := by rfl

@[simp, grind =]
theorem E6_apply (i j k l : Fin 6) : E6 i j k l = if i = k ∧ j = l then 1 else 0 := by
  simp [E6, Matrix.single_apply]

/-- Product of two matrix units in $\mathfrak{gl}(6, \mathbb{C})$. -/
theorem E6_mul_E6 (i j k l : Fin 6) : E6 i j * E6 k l = if j = k then E6 i l else 0 := by
  ext a b; simp only [Matrix.mul_apply, E6_apply]
  split_ifs with h
  · subst h; rw [Finset.sum_eq_single j (fun _ _ hx ↦ by simp [hx.symm])
      (fun hx ↦ absurd (Finset.mem_univ j) hx)]
    by_cases hia : i = a <;> by_cases hlb : l = b <;> simp [hia, hlb]
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hj : j = x
    · subst hj; simp [Ne.symm h]
    · simp [hj]

/-- Lie bracket of two matrix units in $\mathfrak{gl}(6, \mathbb{C})$. -/
theorem lie_E6_E6 (i j k l : Fin 6) :
    ⁅E6 i j, E6 k l⁆ = (if j = k then E6 i l else 0) - (if l = i then E6 k j else 0) := by
  change E6 i j * E6 k l - E6 k l * E6 i j = _; rw [E6_mul_E6, E6_mul_E6]

/-- Value of `vecFieldLieHom 6` on the matrix unit `E6 i j`. -/
@[simp]
theorem vecFieldLieHom_E6 (i j : Fin 6) :
    vecFieldLieHom 6 (E6 i j) = -(X ℂ j * D ℂ i) := by rw [E6_def, vecFieldLieHom_single]

/-! ### Lie subalgebras $\mathfrak{h}_1, \mathfrak{h}_3 \subset \mathfrak{gl}(6, \mathbb{C})$ -/

private abbrev IsH1N3 (A : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  (∀ i : Fin 6, i ≠ 0 → A i 0 = 0) ∧ (∀ j : Fin 6, j ≠ 5 → A 5 j = 0) ∧
    A 1 1 + A 4 4 = A 2 2 + A 3 3 ∧ A 3 1 = A 4 2 ∧
    A 1 2 = 0 ∧ A 1 3 = 0 ∧ A 1 4 = 0 ∧ A 2 1 = 0 ∧ A 2 3 = 0 ∧
    A 2 4 = 0 ∧ A 3 2 = 0 ∧ A 3 4 = 0 ∧ A 4 1 = 0 ∧ A 4 3 = 0

private lemma isH1N3_lie_diag_zero {A B : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : IsH1N3 A) (hB : IsH1N3 B) (i : Fin 6) : (A * B - B * A) i i = 0 := by
  rcases hA with ⟨ha0, ha5, _, _, ha12, ha13, ha14, ha21, ha23, ha24, ha32, ha34, ha41, ha43⟩
  rcases hB with ⟨hb0, hb5, _, _, hb12, hb13, hb14, hb21, hb23, hb24, hb32, hb34, hb41, hb43⟩
  fin_cases i <;> simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_six,
    ha0 1 (by decide), ha0 2 (by decide), ha0 3 (by decide), ha0 4 (by decide),
    ha0 5 (by decide), ha5 1 (by decide), ha5 2 (by decide), ha5 3 (by decide),
    ha5 4 (by decide), hb0 1 (by decide), hb0 2 (by decide), hb0 3 (by decide),
    hb0 4 (by decide), hb0 5 (by decide), hb5 1 (by decide), hb5 2 (by decide),
    hb5 3 (by decide), hb5 4 (by decide), ha12, ha13, ha14, ha21, ha23, ha24,
    ha32, ha34, ha41, ha43, hb12, hb13, hb14, hb21, hb23, hb24, hb32, hb34, hb41, hb43] <;> ring

/-- The 15-dimensional solvable complex Lie subalgebra
$\mathfrak{h}_1 \subset \mathfrak{gl}(6, \mathbb{C})$ from Section 3.1. -/
def h1N3 : LieSubalgebra ℂ (Matrix (Fin 6) (Fin 6) ℂ) where
  carrier := {A | (∀ i : Fin 6, i ≠ 0 → A i 0 = 0) ∧
    (∀ j : Fin 6, j ≠ 5 → A 5 j = 0) ∧ A 1 1 + A 4 4 = A 2 2 + A 3 3 ∧ A 3 1 = A 4 2 ∧
    A 1 2 = 0 ∧ A 1 3 = 0 ∧ A 1 4 = 0 ∧ A 2 1 = 0 ∧ A 2 3 = 0 ∧
    A 2 4 = 0 ∧ A 3 2 = 0 ∧ A 3 4 = 0 ∧ A 4 1 = 0 ∧ A 4 3 = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    rcases hA with ⟨ha0, ha5, had, ha31, ha⟩; rcases hB with ⟨hb0, hb5, hbd, hb31, hb⟩
    refine ⟨fun i hi ↦ by simp [ha0 i hi, hb0 i hi],
      fun j hj ↦ by simp [ha5 j hj, hb5 j hj],
      by simp only [Matrix.add_apply]; linear_combination had + hbd,
      by simp [ha31, hb31], ?_⟩; simp [ha, hb]
  smul_mem' c {A} hA := by
    rcases hA with ⟨ha0, ha5, had, ha31, ha⟩
    refine ⟨fun i hi ↦ by simp [ha0 i hi], fun j hj ↦ by simp [ha5 j hj],
      by simp only [Matrix.smul_apply, smul_eq_mul]; linear_combination c * had,
      by simp [ha31], ?_⟩; simp [ha]
  lie_mem' {A B} hA hB := by
    change IsH1N3 (A * B - B * A)
    have hd := isH1N3_lie_diag_zero hA hB
    rcases hA with ⟨ha0, ha5, had, ha31, ha12, ha13, ha14, ha21, ha23, ha24, ha32, ha34,
      ha41, ha43⟩
    rcases hB with ⟨hb0, hb5, hbd, hb31, hb12, hb13, hb14, hb21, hb23, hb24, hb32, hb34,
      hb41, hb43⟩
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (A * B - B * A) i 0 = 0; simp only [Matrix.sub_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k = 0 <;> simp [hk, ha0 i hi, hb0 k],
        Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k = 0 <;> simp [hk, hb0 i hi, ha0 k],
        sub_zero]
    · change (A * B - B * A) 5 j = 0; simp only [Matrix.sub_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k = 5 <;> simp [hk, hb5 j hj, ha5 k],
        Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k = 5 <;> simp [hk, ha5 j hj, hb5 k],
        sub_zero]
    · rw [hd 1, hd 4, hd 2, hd 3]
    · simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_six,
        ha0 3 (by decide), ha0 4 (by decide), ha5 1 (by decide), ha5 2 (by decide),
        hb0 3 (by decide), hb0 4 (by decide), hb5 1 (by decide), hb5 2 (by decide),
        ha12, ha21, ha32, ha34, ha41, ha43, hb12, hb21, hb32, hb34, hb41, hb43, ha31, hb31]
      linear_combination -B 4 2 * had + A 4 2 * hbd
    all_goals simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_six,
      ha0 1 (by decide), ha0 2 (by decide), ha0 3 (by decide), ha0 4 (by decide),
      ha5 1 (by decide), ha5 2 (by decide), ha5 3 (by decide), ha5 4 (by decide),
      hb0 1 (by decide), hb0 2 (by decide), hb0 3 (by decide), hb0 4 (by decide),
      hb5 1 (by decide), hb5 2 (by decide), hb5 3 (by decide), hb5 4 (by decide),
      ha12, ha13, ha14, ha21, ha23, ha24, ha32, ha34, ha41, ha43,
      hb12, hb13, hb14, hb21, hb23, hb24, hb32, hb34, hb41, hb43]

@[simp, grind =]
theorem mem_h1N3_iff (A : Matrix (Fin 6) (Fin 6) ℂ) :
    A ∈ h1N3 ↔
      (∀ i : Fin 6, i ≠ 0 → A i 0 = 0) ∧ (∀ j : Fin 6, j ≠ 5 → A 5 j = 0) ∧
        A 1 1 + A 4 4 = A 2 2 + A 3 3 ∧ A 3 1 = A 4 2 ∧
        A 1 2 = 0 ∧ A 1 3 = 0 ∧ A 1 4 = 0 ∧ A 2 1 = 0 ∧ A 2 3 = 0 ∧
        A 2 4 = 0 ∧ A 3 2 = 0 ∧ A 3 4 = 0 ∧ A 4 1 = 0 ∧ A 4 3 = 0 := by rfl

/-- Membership $E_{1j} \in \mathfrak{h}_1$ (`E6 0 j ∈ h1N3`) for all $j$. -/
theorem E6_zero_mem_h1N3 (j : Fin 6) : E6 0 j ∈ h1N3 := by
  rw [mem_h1N3_iff]
  refine ⟨fun i hi ↦ ?_, fun _ _ ↦ by simp [E6_apply], by simp [E6_apply]⟩
  simp only [E6_apply, ite_eq_right_iff]; rintro ⟨rfl, _⟩; exact absurd rfl hi

/-- Membership $E_{i6} \in \mathfrak{h}_1$ (`E6 i 5 ∈ h1N3`) for $i \neq 0$. -/
theorem E6_five_mem_h1N3 (i : Fin 6) (_hi : i ≠ 0) : E6 i 5 ∈ h1N3 := by
  rw [mem_h1N3_iff]
  refine ⟨fun _ _ ↦ by simp [E6_apply], fun l hl ↦ ?_, by simp [E6_apply]⟩
  simp only [E6_apply, ite_eq_right_iff]; rintro ⟨_, rfl⟩; exact absurd rfl hl

/-- Membership $E_{22} + E_{33} \in \mathfrak{h}_1$. -/
theorem E6_11_add_22_mem_h1N3 : E6 1 1 + E6 2 2 ∈ h1N3 := by rw [mem_h1N3_iff]; simp [E6_apply]

/-- Membership $E_{44} + E_{55} \in \mathfrak{h}_1$. -/
theorem E6_33_add_44_mem_h1N3 : E6 3 3 + E6 4 4 ∈ h1N3 := by rw [mem_h1N3_iff]; simp [E6_apply]

/-- Membership $E_{22} + E_{44} \in \mathfrak{h}_1$. -/
theorem E6_11_add_33_mem_h1N3 : E6 1 1 + E6 3 3 ∈ h1N3 := by rw [mem_h1N3_iff]; simp [E6_apply]

/-- Membership $E_{42} + E_{53} \in \mathfrak{h}_1$. -/
theorem E6_31_add_42_mem_h1N3 : E6 3 1 + E6 4 2 ∈ h1N3 := by rw [mem_h1N3_iff]; simp [E6_apply]

private lemma h1N3_eq_sum_gen {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ h1N3) :
    A = A 0 0 • E6 0 0 + A 0 1 • E6 0 1 + A 0 2 • E6 0 2 + A 0 3 • E6 0 3 +
      A 0 4 • E6 0 4 + A 0 5 • E6 0 5 + A 1 5 • E6 1 5 + A 2 5 • E6 2 5 +
      A 3 5 • E6 3 5 + A 4 5 • E6 4 5 + A 5 5 • E6 5 5 +
      A 2 2 • (E6 1 1 + E6 2 2) + A 4 4 • (E6 3 3 + E6 4 4) +
      (A 1 1 - A 2 2) • (E6 1 1 + E6 3 3) + A 3 1 • (E6 3 1 + E6 4 2) := by
  rcases (mem_h1N3_iff A).mp hA with
    ⟨ha0, ha5, had, ha31, ha12, ha13, ha14, ha21, ha23, ha24, ha32, ha34, ha41, ha43⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E6_apply, ha0 1 (by decide), ha0 2 (by decide), ha0 3 (by decide),
      ha0 4 (by decide), ha0 5 (by decide), ha5 1 (by decide), ha5 2 (by decide),
      ha5 3 (by decide), ha5 4 (by decide),
      ha31, ha12, ha13, ha14, ha21, ha23, ha24, ha32, ha34, ha41, ha43]
  linear_combination -had

/-- Explicit 15-generator spanning characterization of `h1N3`. -/
theorem h1N3_toSubmodule_eq_span :
    (h1N3 : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ)) =
      Submodule.span ℂ
        { E6 0 0, E6 0 1, E6 0 2, E6 0 3, E6 0 4, E6 0 5,
          E6 1 5, E6 2 5, E6 3 5, E6 4 5, E6 5 5,
          E6 1 1 + E6 2 2, E6 3 3 + E6 4 4, E6 1 1 + E6 3 3, E6 3 1 + E6 4 2 } := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro A hA; rw [h1N3_eq_sum_gen hA]; repeat' apply Submodule.add_mem
    all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rintro A (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl)
    all_goals first
      | exact E6_zero_mem_h1N3 _ | exact E6_five_mem_h1N3 _ (by decide)
      | exact E6_11_add_22_mem_h1N3 | exact E6_33_add_44_mem_h1N3
      | exact E6_11_add_33_mem_h1N3 | exact E6_31_add_42_mem_h1N3

private noncomputable def h1N3ComplexEquiv : h1N3 ≃ₗ[ℂ] (Fin 15 → ℂ) where
  toFun A := ![A.1 0 0, A.1 0 1, A.1 0 2, A.1 0 3, A.1 0 4, A.1 0 5, A.1 1 5, A.1 2 5,
    A.1 3 5, A.1 4 5, A.1 5 5, A.1 2 2, A.1 4 4, A.1 1 1 - A.1 2 2, A.1 3 1]
  invFun v := ⟨v 0 • E6 0 0 + v 1 • E6 0 1 + v 2 • E6 0 2 + v 3 • E6 0 3 +
    v 4 • E6 0 4 + v 5 • E6 0 5 + v 6 • E6 1 5 + v 7 • E6 2 5 +
    v 8 • E6 3 5 + v 9 • E6 4 5 + v 10 • E6 5 5 +
    v 11 • (E6 1 1 + E6 2 2) + v 12 • (E6 3 3 + E6 4 4) +
    v 13 • (E6 1 1 + E6 3 3) + v 14 • (E6 3 1 + E6 4 2), by
      change _ ∈ (h1N3 : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ))
      rw [h1N3_toSubmodule_eq_span]; repeat' apply Submodule.add_mem
      all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩
  left_inv A := Subtype.ext (h1N3_eq_sum_gen A.2).symm
  right_inv v := by ext i; fin_cases i <;> simp [E6_apply]
  map_add' A B := by ext i; fin_cases i <;> simp [sub_add_sub_comm]
  map_smul' c A := by ext i; fin_cases i <;> simp [mul_sub]

/-- $\dim_\mathbb{C} \mathfrak{h}_1 = 15$ for $n = 3$. -/
theorem finrank_h1N3 : Module.finrank ℂ h1N3 = 15 := by
  simpa [Module.finrank_fin_fun] using h1N3ComplexEquiv.finrank_eq

private def coordZeroSubmod (P : Fin 6 → Fin 6 → Prop) : Submodule ℂ h1N3 where
  carrier := {y | ∀ i j, P i j → y.1 i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {a b} ha hb i j h := by change a.1 i j + b.1 i j = 0; rw [ha i j h, hb i j h, add_zero]
  smul_mem' c {a} ha i j h := by change c * a.1 i j = 0; rw [ha i j h, mul_zero]

/-- $\mathfrak{h}_1$ is a solvable complex Lie algebra for $n = 3$. -/
scoped instance instIsSolvableH1N3 : LieAlgebra.IsSolvable h1N3 := by
  have hds1 : ∀ x ∈ LieAlgebra.derivedSeries ℂ h1N3 1, ∀ i j : Fin 6, i = j → x.1 i j = 0 := by
    intro x hx
    exact (show (LieAlgebra.derivedSeries ℂ h1N3 1 : Submodule ℂ h1N3) ≤
        coordZeroSubmod (fun i j ↦ i = j) by
      rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
      rintro z ⟨a, b, rfl⟩ i j rfl; exact isH1N3_lie_diag_zero a.2 b.2 i) hx
  let P2 (i j : Fin 6) : Prop :=
    ¬((i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 5)) ∨ ((i = 3 ∨ i = 4) ∧ j = 5))
  have hds2 : ∀ x ∈ LieAlgebra.derivedSeries ℂ h1N3 2, ∀ i j : Fin 6, P2 i j → x.1 i j = 0 := by
    intro x hx
    have hsub : (LieAlgebra.derivedSeries ℂ h1N3 2 : LieSubmodule ℂ h1N3 h1N3).toSubmodule ≤
        coordZeroSubmod P2 := by
      rw [show (LieAlgebra.derivedSeries ℂ h1N3 2 : LieSubmodule ℂ h1N3 h1N3).toSubmodule =
          (⁅LieAlgebra.derivedSeries ℂ h1N3 1, LieAlgebra.derivedSeries ℂ h1N3 1⁆ :
            LieSubmodule ℂ h1N3 h1N3).toSubmodule from rfl,
        LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
      rintro z ⟨a, ha, b, hb, rfl⟩ i j hij
      have haD := fun k ↦ hds1 a ha k k rfl; have hbD := fun k ↦ hds1 b hb k k rfl
      rcases (mem_h1N3_iff a.1).mp a.2 with ⟨ha0, ha5, _, _, ha12, ha13, ha14, ha21, ha23,
        ha24, ha32, ha34, ha41, ha43⟩
      rcases (mem_h1N3_iff b.1).mp b.2 with ⟨hb0, hb5, _, _, hb12, hb13, hb14, hb21, hb23,
        hb24, hb32, hb34, hb41, hb43⟩
      change (a.1 * b.1 - b.1 * a.1) i j = 0
      fin_cases i <;> fin_cases j <;> simp [P2] at hij <;>
        simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_six,
          ha0 1 (by decide), ha0 2 (by decide), ha0 3 (by decide), ha0 4 (by decide),
          ha0 5 (by decide), ha5 1 (by decide), ha5 2 (by decide), ha5 3 (by decide),
          ha5 4 (by decide), hb0 1 (by decide), hb0 2 (by decide), hb0 3 (by decide),
          hb0 4 (by decide), hb0 5 (by decide), hb5 1 (by decide), hb5 2 (by decide),
          hb5 3 (by decide), hb5 4 (by decide), haD 0, haD 1, haD 2, haD 3, haD 4, haD 5,
          hbD 0, hbD 1, hbD 2, hbD 3, hbD 4, hbD 5, ha12, ha13, ha14, ha21, ha23, ha24,
          ha32, ha34, ha41, ha43, hb12, hb13, hb14, hb21, hb23, hb24, hb32, hb34, hb41, hb43]
    exact hsub hx
  refine ⟨3, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hsub : (LieAlgebra.derivedSeries ℂ h1N3 3 : LieSubmodule ℂ h1N3 h1N3).toSubmodule ≤
      (⊥ : Submodule ℂ h1N3) := by
    rw [show (LieAlgebra.derivedSeries ℂ h1N3 3 : LieSubmodule ℂ h1N3 h1N3).toSubmodule =
        (⁅LieAlgebra.derivedSeries ℂ h1N3 2, LieAlgebra.derivedSeries ℂ h1N3 2⁆ :
          LieSubmodule ℂ h1N3 h1N3).toSubmodule from rfl,
      LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro z ⟨a, ha, b, hb, rfl⟩
    have ha2 := hds2 a ha; have hb2 := hds2 b hb
    rw [SetLike.mem_coe, Submodule.mem_bot]; ext i j
    have hprod (u v : h1N3) (hu : ∀ r c, P2 r c → u.1 r c = 0)
        (hv : ∀ r c, P2 r c → v.1 r c = 0) : ∑ k : Fin 6, u.1 i k * v.1 k j = 0 := by
      rw [Fin.sum_univ_six, hu i 0 (by simp [P2]), hv 1 j (by simp [P2]),
        hv 2 j (by simp [P2]), hu i 3 (by simp [P2]), hu i 4 (by simp [P2]),
        hv 5 j (by simp [P2])]; ring
    change (a.1 * b.1 - b.1 * a.1) i j = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, hprod a b ha2 hb2, hprod b a hb2 ha2, sub_zero]
  exact hsub (show x ∈ LieAlgebra.derivedSeries ℂ h1N3 3 by
    rw [← SetLike.mem_coe, LieIdeal.coe_derivedSeries_eq_int]; exact hx)

/-- The 6-dimensional solvable complex Lie subalgebra
$\mathfrak{h}_3 \subset \mathfrak{h}_1 \subset \mathfrak{gl}(6, \mathbb{C})$ from Section 3.1. -/
def h3N3 : LieSubalgebra ℂ (Matrix (Fin 6) (Fin 6) ℂ) where
  carrier := {A | A ∈ h1N3 ∧ A 0 0 = A 1 1 ∧ A 1 1 = A 2 2 ∧
    A 3 3 = A 4 4 ∧ A 4 4 = A 5 5 ∧ A 0 4 = A 1 5 ∧
    A 0 1 = 0 ∧ A 0 3 = 0 ∧ A 0 5 = 0 ∧ A 2 5 = 0 ∧ A 4 5 = 0}
  zero_mem' := ⟨h1N3.zero_mem, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  add_mem' {A B} hA hB := by
    rcases hA with ⟨hA1, hA⟩; rcases hB with ⟨hB1, hB⟩
    refine ⟨h1N3.add_mem hA1 hB1, ?_⟩; simp [hA, hB]
  smul_mem' c {A} hA := by
    rcases hA with ⟨hA1, hA⟩
    refine ⟨h1N3.smul_mem c hA1, ?_⟩; simp [hA]
  lie_mem' {A B} hA hB := by
    rcases hA with ⟨hA1, h01, h12, h34, h45, h04, h01z, h03z, h05z, h25z, h45z⟩
    rcases hB with ⟨hB1, g01, g12, g34, g45, g04, g01z, g03z, g05z, g25z, g45z⟩
    rcases (mem_h1N3_iff A).mp hA1 with
      ⟨ha0, ha5, _, _, ha12, ha13, ha14, ha21, ha23, ha24, _, ha34, ha41, ha43⟩
    rcases (mem_h1N3_iff B).mp hB1 with
      ⟨hb0, hb5, _, _, hb12, hb13, hb14, hb21, hb23, hb24, _, hb34, hb41, hb43⟩
    have hd := isH1N3_lie_diag_zero hA1 hB1
    refine ⟨h1N3.lie_mem hA1 hB1,
      by change (A * B - B * A) 0 0 = (A * B - B * A) 1 1; rw [hd 0, hd 1],
      by change (A * B - B * A) 1 1 = (A * B - B * A) 2 2; rw [hd 1, hd 2],
      by change (A * B - B * A) 3 3 = (A * B - B * A) 4 4; rw [hd 3, hd 4],
      by change (A * B - B * A) 4 4 = (A * B - B * A) 5 5; rw [hd 4, hd 5], ?_,
      by change (A * B - B * A) 0 1 = 0; simp [Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_six, h01z, h03z, h05z, g01z, g03z, g05z, ha21, ha41, hb21, hb41],
      by change (A * B - B * A) 0 3 = 0; simp [Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_six, ha5 3 (by decide), hb5 3 (by decide), h03z, g03z,
        ha13, ha23, ha43, hb13, hb23, hb43],
      by change (A * B - B * A) 0 5 = 0; simp [Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_six, h01z, h03z, h05z, h25z, h45z, g01z, g03z, g05z, g25z, g45z],
      by change (A * B - B * A) 2 5 = 0; simp [Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_six, ha0 2 (by decide), hb0 2 (by decide), h25z, g25z,
        ha21, ha23, ha24, hb21, hb23, hb24],
      by change (A * B - B * A) 4 5 = 0; simp [Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_six, ha0 4 (by decide), hb0 4 (by decide), h25z, h45z, g25z, g45z,
        ha41, ha43, hb41, hb43]⟩
    change (A * B - B * A) 0 4 = (A * B - B * A) 1 5
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_six,
      ha0 1 (by decide), ha5 4 (by decide), hb0 1 (by decide), hb5 4 (by decide),
      h01, h12, h45, h04, h01z, h03z, h05z, h25z, h45z, g01, g12, g45, g04,
      g01z, g03z, g05z, g25z, g45z, ha12, ha13, ha14, ha24, ha34,
      hb12, hb13, hb14, hb24, hb34]; ring

@[simp, grind =]
theorem mem_h3N3_iff (A : Matrix (Fin 6) (Fin 6) ℂ) :
    A ∈ h3N3 ↔
      A ∈ h1N3 ∧ A 0 0 = A 1 1 ∧ A 1 1 = A 2 2 ∧
        A 3 3 = A 4 4 ∧ A 4 4 = A 5 5 ∧ A 0 4 = A 1 5 ∧
        A 0 1 = 0 ∧ A 0 3 = 0 ∧ A 0 5 = 0 ∧ A 2 5 = 0 ∧ A 4 5 = 0 := by rfl

/-- Inclusion $\mathfrak{h}_3 \le \mathfrak{h}_1$ in $\mathfrak{gl}(6, \mathbb{C})$. -/
theorem h3N3_le_h1N3 : h3N3 ≤ h1N3 := fun _ h ↦ h.1

/-- Membership $E_{11} + E_{22} + E_{33} \in \mathfrak{h}_3$. -/
theorem E6_00_add_11_add_22_mem_h3N3 : E6 0 0 + E6 1 1 + E6 2 2 ∈ h3N3 :=
  (mem_h3N3_iff _).mpr
    ⟨by rw [add_assoc]; exact h1N3.add_mem (E6_zero_mem_h1N3 0) E6_11_add_22_mem_h1N3,
     by simp [E6_apply]⟩

/-- Membership $E_{44} + E_{55} + E_{66} \in \mathfrak{h}_3$. -/
theorem E6_33_add_44_add_55_mem_h3N3 : E6 3 3 + E6 4 4 + E6 5 5 ∈ h3N3 :=
  (mem_h3N3_iff _).mpr ⟨h1N3.add_mem E6_33_add_44_mem_h1N3
    (E6_five_mem_h1N3 5 (by decide)), by simp [E6_apply]⟩

/-- Membership $E_{42} + E_{53} \in \mathfrak{h}_3$. -/
theorem E6_31_add_42_mem_h3N3 : E6 3 1 + E6 4 2 ∈ h3N3 :=
  (mem_h3N3_iff _).mpr ⟨E6_31_add_42_mem_h1N3, by simp [E6_apply]⟩

/-- Membership $E_{15} + E_{26} \in \mathfrak{h}_3$. -/
theorem E6_04_add_15_mem_h3N3 : E6 0 4 + E6 1 5 ∈ h3N3 :=
  (mem_h3N3_iff _).mpr ⟨h1N3.add_mem (E6_zero_mem_h1N3 4)
    (E6_five_mem_h1N3 1 (by decide)), by simp [E6_apply]⟩

/-- Membership $E_{13} \in \mathfrak{h}_3$. -/
theorem E6_02_mem_h3N3 : E6 0 2 ∈ h3N3 :=
  (mem_h3N3_iff _).mpr ⟨E6_zero_mem_h1N3 2, by simp [E6_apply]⟩

/-- Membership $E_{46} \in \mathfrak{h}_3$. -/
theorem E6_35_mem_h3N3 : E6 3 5 ∈ h3N3 :=
  (mem_h3N3_iff _).mpr ⟨E6_five_mem_h1N3 3 (by decide), by simp [E6_apply]⟩

private lemma h3N3_eq_sum_gen {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ h3N3) :
    A = A 0 0 • (E6 0 0 + E6 1 1 + E6 2 2) + A 3 3 • (E6 3 3 + E6 4 4 + E6 5 5) +
      A 3 1 • (E6 3 1 + E6 4 2) + A 0 4 • (E6 0 4 + E6 1 5) +
      A 0 2 • E6 0 2 + A 3 5 • E6 3 5 := by
  rcases (mem_h3N3_iff A).mp hA with
    ⟨hA1, h01, h12, h34, h45, h04, h01z, h03z, h05z, h25z, h45z⟩
  rcases (mem_h1N3_iff A).mp hA1 with
    ⟨ha0, ha5, _, ha31, ha12, ha13, ha14, ha21, ha23, ha24, ha32, ha34, ha41, ha43⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E6_apply, ha0 1 (by decide), ha0 2 (by decide), ha0 3 (by decide),
      ha0 4 (by decide), ha0 5 (by decide), ha5 1 (by decide),
      ha5 2 (by decide), ha5 3 (by decide), ha5 4 (by decide),
      h01, h12, h34, h45, h04, h01z, h03z, h05z, h25z, h45z,
      ha31, ha12, ha13, ha14, ha21, ha23, ha24, ha32, ha34, ha41, ha43]

/-- Explicit 6-generator spanning characterization of `h3N3`. -/
theorem h3N3_toSubmodule_eq_span :
    (h3N3 : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ)) =
      Submodule.span ℂ
        { E6 0 0 + E6 1 1 + E6 2 2, E6 3 3 + E6 4 4 + E6 5 5,
          E6 3 1 + E6 4 2, E6 0 4 + E6 1 5, E6 0 2, E6 3 5 } := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro A hA; rw [h3N3_eq_sum_gen hA]; repeat' apply Submodule.add_mem
    all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rintro A (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first
      | exact E6_00_add_11_add_22_mem_h3N3 | exact E6_33_add_44_add_55_mem_h3N3
      | exact E6_31_add_42_mem_h3N3 | exact E6_04_add_15_mem_h3N3
      | exact E6_02_mem_h3N3 | exact E6_35_mem_h3N3

private noncomputable def h3N3ComplexEquiv : h3N3 ≃ₗ[ℂ] (Fin 6 → ℂ) where
  toFun A := ![A.1 0 0, A.1 3 3, A.1 3 1, A.1 0 4, A.1 0 2, A.1 3 5]
  invFun v := ⟨v 0 • (E6 0 0 + E6 1 1 + E6 2 2) + v 1 • (E6 3 3 + E6 4 4 + E6 5 5) +
    v 2 • (E6 3 1 + E6 4 2) + v 3 • (E6 0 4 + E6 1 5) + v 4 • E6 0 2 + v 5 • E6 3 5, by
      change _ ∈ (h3N3 : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ))
      rw [h3N3_toSubmodule_eq_span]; repeat' apply Submodule.add_mem
      all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩
  left_inv A := Subtype.ext (h3N3_eq_sum_gen A.2).symm
  right_inv v := by ext i; fin_cases i <;> simp [E6_apply]
  map_add' A B := by ext i; fin_cases i <;> simp
  map_smul' c A := by ext i; fin_cases i <;> simp

/-- $\dim_\mathbb{C} \mathfrak{h}_3 = 6$ for $n = 3$. -/
theorem finrank_h3N3 : Module.finrank ℂ h3N3 = 6 := by
  simpa [Module.finrank_fin_fun] using h3N3ComplexEquiv.finrank_eq

/-- $\mathfrak{h}_3$ is a solvable complex Lie algebra for $n = 3$. -/
scoped instance instIsSolvableH3N3 : LieAlgebra.IsSolvable h3N3 :=
  (LieSubalgebra.inclusion_injective h3N3_le_h1N3).lieAlgebra_isSolvable

/-! ### Printed erratum formalization and disproofs (`main.tex` L751, L758, L774, L780) -/

private lemma complex_lie_zero (a b : ℂ) : ⁅a, b⁆ = 0 := by change a * b - b * a = 0; ring

/-- Printed character $\chi_l^{\mathrm{print}} : \mathfrak{h}_1 \to \mathbb{C}$ (`main.tex`
lines 748–751), satisfying $\chi_l(E_{i6}) = 0$ for $2 \le i \le 6$ ($E_{66} \mapsto 0$). -/
def charChiLN3Printed (l : ℕ) : h1N3 →ₗ⁅ℂ⁆ ℂ where
  toFun A := -(l : ℂ) * A.1 1 1 + (l : ℂ) * A.1 2 2 - A.1 3 3
  map_add' A B := by simp; ring
  map_smul' r A := by simp; ring
  map_lie' {A B} := by
    rw [complex_lie_zero]; have hd := isH1N3_lie_diag_zero A.2 B.2
    change -(l : ℂ) * (A.1 * B.1 - B.1 * A.1) 1 1 + (l : ℂ) * (A.1 * B.1 - B.1 * A.1) 2 2 -
      (A.1 * B.1 - B.1 * A.1) 3 3 = 0; rw [hd 1, hd 2, hd 3]; ring

@[simp]
theorem charChiLN3Printed_apply (l : ℕ) (A : h1N3) :
    charChiLN3Printed l A = -(l : ℂ) * A.1 1 1 + (l : ℂ) * A.1 2 2 - A.1 3 3 := by rfl

/-- `charChiLN3Printed` satisfies all printed formulas in `main.tex` lines 748–751. -/
theorem charChiLN3Printed_generators (l : ℕ) :
    charChiLN3Printed l ⟨E6 1 1 + E6 2 2, E6_11_add_22_mem_h1N3⟩ = 0 ∧
      charChiLN3Printed l ⟨E6 1 1 + E6 3 3, E6_11_add_33_mem_h1N3⟩ = -1 - (l : ℂ) ∧
      charChiLN3Printed l ⟨E6 3 3 + E6 4 4, E6_33_add_44_mem_h1N3⟩ = -1 ∧
      (∀ j : Fin 6, charChiLN3Printed l ⟨E6 0 j, E6_zero_mem_h1N3 j⟩ = 0) ∧
      (∀ (i : Fin 6) (hi : i ≠ 0),
        charChiLN3Printed l ⟨E6 i 5, E6_five_mem_h1N3 i hi⟩ = 0) ∧
      charChiLN3Printed l ⟨E6 3 1 + E6 4 2, E6_31_add_42_mem_h1N3⟩ = 0 := by
  refine ⟨?_, ?_, ?_, fun j ↦ ?_, fun i _hi ↦ ?_, ?_⟩ <;> simp [E6_apply]; ring

/-- Printed restricted character $\chi^{\mathrm{print}} : \mathfrak{h}_3 \to \mathbb{C}$ given by
$A \mapsto -A_{44}$ (`-A.1 3 3`). -/
def charChiN3Printed : h3N3 →ₗ⁅ℂ⁆ ℂ where
  toFun A := -A.1 3 3
  map_add' A B := by simp; ring
  map_smul' r A := by simp
  map_lie' {A B} := by
    rw [complex_lie_zero]; change -(A.1 * B.1 - B.1 * A.1) 3 3 = 0
    rw [isH1N3_lie_diag_zero (h3N3_le_h1N3 A.2) (h3N3_le_h1N3 B.2) 3, neg_zero]

@[simp]
theorem charChiN3Printed_apply (A : h3N3) : charChiN3Printed A = -A.1 3 3 := by rfl

/-- Restriction of `charChiLN3Printed l` along $\mathfrak{h}_3 \le \mathfrak{h}_1$ equals
`charChiN3Printed` independently of $l$. -/
@[simp]
theorem charChiN3Printed_eq_comp (l : ℕ) :
    (charChiLN3Printed l).comp (LieSubalgebra.inclusion h3N3_le_h1N3) = charChiN3Printed := by
  ext A; have h12 : A.1 1 1 = A.1 2 2 := ((mem_h3N3_iff A.1).mp A.2).2.2.1
  simp only [LieHom.comp_apply, LieSubalgebra.coe_inclusion, charChiLN3Printed_apply,
    charChiN3Printed_apply, h12]; ring

/-- Printed left ideal $\mathcal{I}_3^{\mathrm{print}} \subset W_{\mathrm{Fin}\,6}(\mathbb{C})$
from lines 773–777 of `main.tex`, with $z_4 \partial_4 + z_5 \partial_5 + z_6 \partial_6 - 1$. -/
noncomputable def idealI3N3Printed :
    Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6)) :=
  Submodule.span (WeylAlgebra ℂ (Fin 6))
    { X ℂ 0 * D ℂ 0 + X ℂ 1 * D ℂ 1 + X ℂ 2 * D ℂ 2,
      X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 + X ℂ 5 * D ℂ 5 - 1,
      X ℂ 4 * D ℂ 0 + X ℂ 5 * D ℂ 1, X ℂ 1 * D ℂ 3 + X ℂ 2 * D ℂ 4,
      X ℂ 2 * D ℂ 0, X ℂ 5 * D ℂ 3 }

/-- Unfolding of `idealI3N3Printed`. -/
theorem idealI3N3Printed_def :
    idealI3N3Printed = Submodule.span (WeylAlgebra ℂ (Fin 6))
      { X ℂ 0 * D ℂ 0 + X ℂ 1 * D ℂ 1 + X ℂ 2 * D ℂ 2,
        X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 + X ℂ 5 * D ℂ 5 - 1,
        X ℂ 4 * D ℂ 0 + X ℂ 5 * D ℂ 1, X ℂ 1 * D ℂ 3 + X ℂ 2 * D ℂ 4,
        X ℂ 2 * D ℂ 0, X ℂ 5 * D ℂ 3 } := by rfl

private lemma one_notMem_after_printed_euler (l : ℕ)
    (hmem : X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 + X ℂ 5 * D ℂ 5 - 1 ∈ idealI1N3 l) : False := by
  have h34 : X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 - 1 ∈ idealI1N3 l := by
    rw [idealI1N3_def]; exact Submodule.subset_span (by simp)
  have hX5 : X ℂ 5 ∈ idealI1N3 l := by rw [idealI1N3_def]; exact Submodule.subset_span (by simp)
  have hdiff := (idealI1N3 l).sub_mem
    ((idealI1N3 l).add_mem h34 ((idealI1N3 l).smul_mem (D ℂ 5) hX5)) hmem
  rw [smul_eq_mul, D_mul_X_self, show (X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 - 1) +
    (X ℂ 5 * D ℂ 5 + 1) - (X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 + X ℂ 5 * D ℂ 5 - 1) =
    (1 : WeylAlgebra ℂ (Fin 6)) by abel] at hdiff
  exact one_notMem_idealI1N3 l hdiff

/-- Disproof of the printed claim $(\rho - \chi_l)(\mathfrak{h}_1) \subseteq \mathcal{I}_{1l}$
(`main.tex` line 758) under `charChiLN3Printed` ($\chi_l(E_{66}) = 0$). -/
theorem not_range_rhoSubChi_charChiLN3Printed_subset_idealI1N3 (l : ℕ) :
    ¬ Set.range (rhoSubChi 6 (charChiLN3Printed l)) ⊆
      (idealI1N3 l : Set (WeylAlgebra ℂ (Fin 6))) := by
  intro hsub
  have hmem := hsub ⟨⟨E6 5 5, E6_five_mem_h1N3 5 (by decide)⟩, rfl⟩
  rw [rhoSubChi_def, vecFieldLieHom_E6, show charChiLN3Printed l
    ⟨E6 5 5, E6_five_mem_h1N3 5 (by decide)⟩ = 0 by simp [E6_apply], map_zero, sub_zero] at hmem
  have hX5 : X ℂ 5 ∈ idealI1N3 l := by rw [idealI1N3_def]; exact Submodule.subset_span (by simp)
  have hdiff := (idealI1N3 l).sub_mem ((idealI1N3 l).smul_mem (D ℂ 5) hX5) (neg_mem_iff.mp hmem)
  rw [smul_eq_mul, D_mul_X_self, add_sub_cancel_left] at hdiff
  exact one_notMem_idealI1N3 l hdiff

/-- Disproof of the printed inclusion $\mathcal{I}_3^{\mathrm{print}} \subseteq \mathcal{I}_{1l}$
(`main.tex` line 780) with the printed `- 1` in line 774. -/
theorem not_idealI3N3Printed_le_idealI1N3 (l : ℕ) : ¬ idealI3N3Printed ≤ idealI1N3 l := by
  intro hle; apply one_notMem_after_printed_euler l
  apply hle; rw [idealI3N3Printed_def]; exact Submodule.subset_span (by simp)

/-- Disproof of the printed inclusion $(\rho - \chi^{\mathrm{print}})(\mathfrak{h}_3) \subseteq
\mathcal{I}_{1l}$ (`main.tex` lines 774, 780). -/
theorem not_range_rhoSubChi_charChiN3Printed_subset_idealI1N3 (l : ℕ) :
    ¬ Set.range (rhoSubChi 6 charChiN3Printed) ⊆
      (idealI1N3 l : Set (WeylAlgebra ℂ (Fin 6))) := by
  intro hsub
  have hmem := hsub ⟨⟨E6 3 3 + E6 4 4 + E6 5 5, E6_33_add_44_add_55_mem_h3N3⟩, rfl⟩
  have hval : charChiN3Printed ⟨E6 3 3 + E6 4 4 + E6 5 5, E6_33_add_44_add_55_mem_h3N3⟩ = -1 := by
    simp [E6_apply]
  rw [rhoSubChi_def, hval, map_add, map_add, vecFieldLieHom_E6, vecFieldLieHom_E6,
    vecFieldLieHom_E6, map_neg, map_one, sub_neg_eq_add] at hmem
  change _ ∈ idealI1N3 l at hmem
  exact one_notMem_after_printed_euler l (neg_mem_iff.mp (by convert hmem using 1; abel))

/-! ### Sharp repair: repaired characters $\chi_l, \chi$, ideal $\mathcal{I}_3$, and diagram -/

/-- Repaired character $\chi_l : \mathfrak{h}_1 \to \mathbb{C}$ ($l \in \mathbb{N}$) with
$\chi_l(E_{66}) = 1$, matching $\chi_l(E_{44}) = 1$ in the $n = 2$ case. -/
def charChiLN3 (l : ℕ) : h1N3 →ₗ⁅ℂ⁆ ℂ where
  toFun A := -(l : ℂ) * A.1 1 1 + (l : ℂ) * A.1 2 2 - A.1 3 3 + A.1 5 5
  map_add' A B := by simp; ring
  map_smul' r A := by simp; ring
  map_lie' {A B} := by
    rw [complex_lie_zero]; have hd := isH1N3_lie_diag_zero A.2 B.2
    change -(l : ℂ) * (A.1 * B.1 - B.1 * A.1) 1 1 + (l : ℂ) * (A.1 * B.1 - B.1 * A.1) 2 2 -
      (A.1 * B.1 - B.1 * A.1) 3 3 + (A.1 * B.1 - B.1 * A.1) 5 5 = 0
    rw [hd 1, hd 2, hd 3, hd 5]; ring

@[simp]
theorem charChiLN3_apply (l : ℕ) (A : h1N3) :
    charChiLN3 l A = -(l : ℂ) * A.1 1 1 + (l : ℂ) * A.1 2 2 - A.1 3 3 + A.1 5 5 := by rfl

/-- Exact values of `charChiLN3 l` on the generators of $\mathfrak{h}_1$ (`E_{66} ↦ 1`). -/
theorem charChiLN3_generators (l : ℕ) :
    (∀ j : Fin 6, charChiLN3 l ⟨E6 0 j, E6_zero_mem_h1N3 j⟩ = 0) ∧
      (∀ (i : Fin 6) (hi : i ≠ 0), i ≠ 5 →
        charChiLN3 l ⟨E6 i 5, E6_five_mem_h1N3 i hi⟩ = 0) ∧
      charChiLN3 l ⟨E6 5 5, E6_five_mem_h1N3 5 (by decide)⟩ = 1 ∧
      charChiLN3 l ⟨E6 1 1 + E6 2 2, E6_11_add_22_mem_h1N3⟩ = 0 ∧
      charChiLN3 l ⟨E6 1 1 + E6 3 3, E6_11_add_33_mem_h1N3⟩ = -1 - (l : ℂ) ∧
      charChiLN3 l ⟨E6 3 3 + E6 4 4, E6_33_add_44_mem_h1N3⟩ = -1 ∧
      charChiLN3 l ⟨E6 3 1 + E6 4 2, E6_31_add_42_mem_h1N3⟩ = 0 :=
  ⟨fun j ↦ by simp [E6_apply], fun i _ hi5 ↦ by simp [E6_apply, hi5], by simp [E6_apply],
    by simp [E6_apply], by simp [E6_apply]; ring, by simp [E6_apply], by simp [E6_apply]⟩

/-- Repaired character $\chi : \mathfrak{h}_3 \to \mathbb{C}$, which is identically $0$. -/
def charChiN3 : h3N3 →ₗ⁅ℂ⁆ ℂ := 0

@[simp]
theorem charChiN3_apply (A : h3N3) : charChiN3 A = 0 := by rfl

/-- Restricting `charChiLN3 l` along $\mathfrak{h}_3 \le \mathfrak{h}_1$ yields
`charChiN3 = 0`. -/
@[simp]
theorem charChiLN3_comp_inclusion (l : ℕ) :
    (charChiLN3 l).comp (LieSubalgebra.inclusion h3N3_le_h1N3) = charChiN3 := by
  ext A; rcases (mem_h3N3_iff A.1).mp A.2 with ⟨_, _, h12, h34, h45, _⟩
  simp only [LieHom.comp_apply, LieSubalgebra.coe_inclusion, charChiLN3_apply, charChiN3_apply,
    h12, h34, h45]; ring

/-- Repaired left ideal $\mathcal{I}_3 \subset W_{\mathrm{Fin}\,6}(\mathbb{C})$ generated by
$(\rho - \chi)(\mathfrak{h}_3)$ with $\chi = 0$. -/
noncomputable def idealI3N3 : Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6)) :=
  Submodule.span (WeylAlgebra ℂ (Fin 6))
    { X ℂ 0 * D ℂ 0 + X ℂ 1 * D ℂ 1 + X ℂ 2 * D ℂ 2,
      X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 + X ℂ 5 * D ℂ 5,
      X ℂ 4 * D ℂ 0 + X ℂ 5 * D ℂ 1, X ℂ 1 * D ℂ 3 + X ℂ 2 * D ℂ 4,
      X ℂ 2 * D ℂ 0, X ℂ 5 * D ℂ 3 }

/-- Unfolding of `idealI3N3`. -/
theorem idealI3N3_def :
    idealI3N3 = Submodule.span (WeylAlgebra ℂ (Fin 6))
      { X ℂ 0 * D ℂ 0 + X ℂ 1 * D ℂ 1 + X ℂ 2 * D ℂ 2,
        X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 + X ℂ 5 * D ℂ 5,
        X ℂ 4 * D ℂ 0 + X ℂ 5 * D ℂ 1, X ℂ 1 * D ℂ 3 + X ℂ 2 * D ℂ 4,
        X ℂ 2 * D ℂ 0, X ℂ 5 * D ℂ 3 } := by rfl

/-- Quotient left $\mathcal{D}$-module $\mathcal{M}_3 = \mathcal{D} / \mathcal{I}_3$ ($n = 3$). -/
abbrev moduleM3N3 : Type := WeylAlgebra ℂ (Fin 6) ⧸ idealI3N3

private lemma csmul_mem_leftIdeal
    {K : Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6))}
    (c : ℂ) {P : WeylAlgebra ℂ (Fin 6)} (hP : P ∈ K) : c • P ∈ K := by
  rw [← algebraMap_smul (WeylAlgebra ℂ (Fin 6)) c P]; exact K.smul_mem _ hP

/-- $(\rho - \chi)(\mathfrak{h}_3) \subseteq \mathcal{I}_3$ under the repaired `charChiN3` and
`idealI3N3`. -/
theorem range_rhoSubChi_charChiN3_subset_idealI3N3 :
    Set.range (rhoSubChi 6 charChiN3) ⊆ (idealI3N3 : Set (WeylAlgebra ℂ (Fin 6))) := by
  rintro _ ⟨x, rfl⟩
  change rhoSubChi 6 charChiN3 x ∈ idealI3N3
  have hx : x = x.1 0 0 • ⟨E6 0 0 + E6 1 1 + E6 2 2, E6_00_add_11_add_22_mem_h3N3⟩ +
      x.1 3 3 • ⟨E6 3 3 + E6 4 4 + E6 5 5, E6_33_add_44_add_55_mem_h3N3⟩ +
      x.1 3 1 • ⟨E6 3 1 + E6 4 2, E6_31_add_42_mem_h3N3⟩ +
      x.1 0 4 • ⟨E6 0 4 + E6 1 5, E6_04_add_15_mem_h3N3⟩ +
      x.1 0 2 • ⟨E6 0 2, E6_02_mem_h3N3⟩ + x.1 3 5 • ⟨E6 3 5, E6_35_mem_h3N3⟩ :=
    Subtype.ext (h3N3_eq_sum_gen x.2)
  rw [hx]; simp only [rhoSubChi_add, rhoSubChi_smul]; repeat' apply add_mem
  all_goals apply csmul_mem_leftIdeal
  · rw [show rhoSubChi 6 charChiN3 ⟨_, E6_00_add_11_add_22_mem_h3N3⟩ =
        -(X ℂ 0 * D ℂ 0 + X ℂ 1 * D ℂ 1 + X ℂ 2 * D ℂ 2) by simp only [rhoSubChi_def,
          charChiN3_apply, map_zero, sub_zero, map_add, vecFieldLieHom_E6]; abel,
      neg_mem_iff, idealI3N3_def]; exact Submodule.subset_span (by simp)
  · rw [show rhoSubChi 6 charChiN3 ⟨_, E6_33_add_44_add_55_mem_h3N3⟩ =
        -(X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 + X ℂ 5 * D ℂ 5) by simp only [rhoSubChi_def,
          charChiN3_apply, map_zero, sub_zero, map_add, vecFieldLieHom_E6]; abel,
      neg_mem_iff, idealI3N3_def]; exact Submodule.subset_span (by simp)
  · simp only [rhoSubChi_def, charChiN3_apply, map_zero, sub_zero, map_add, vecFieldLieHom_E6]
    rw [← neg_add, neg_mem_iff, idealI3N3_def]; exact Submodule.subset_span (by simp)
  · simp only [rhoSubChi_def, charChiN3_apply, map_zero, sub_zero, map_add, vecFieldLieHom_E6]
    rw [← neg_add, neg_mem_iff, idealI3N3_def]; exact Submodule.subset_span (by simp)
  · simp only [rhoSubChi_def, charChiN3_apply, map_zero, sub_zero, vecFieldLieHom_E6,
      neg_mem_iff, idealI3N3_def]; exact Submodule.subset_span (by simp)
  · simp only [rhoSubChi_def, charChiN3_apply, map_zero, sub_zero, vecFieldLieHom_E6,
      neg_mem_iff, idealI3N3_def]; exact Submodule.subset_span (by simp)

/-- $(\rho - \chi_l)(\mathfrak{h}_1) \subseteq \mathcal{I}_{1l}$ under `charChiLN3 l`. -/
theorem range_rhoSubChi_charChiLN3_subset_idealI1N3 (l : ℕ) :
    Set.range (rhoSubChi 6 (charChiLN3 l)) ⊆ (idealI1N3 l : Set (WeylAlgebra ℂ (Fin 6))) := by
  rintro _ ⟨x, rfl⟩
  change rhoSubChi 6 (charChiLN3 l) x ∈ idealI1N3 l
  have hx : x = x.1 0 0 • ⟨E6 0 0, E6_zero_mem_h1N3 0⟩ + x.1 0 1 • ⟨E6 0 1, E6_zero_mem_h1N3 1⟩ +
      x.1 0 2 • ⟨E6 0 2, E6_zero_mem_h1N3 2⟩ + x.1 0 3 • ⟨E6 0 3, E6_zero_mem_h1N3 3⟩ +
      x.1 0 4 • ⟨E6 0 4, E6_zero_mem_h1N3 4⟩ + x.1 0 5 • ⟨E6 0 5, E6_zero_mem_h1N3 5⟩ +
      x.1 1 5 • ⟨E6 1 5, E6_five_mem_h1N3 1 (by decide)⟩ +
      x.1 2 5 • ⟨E6 2 5, E6_five_mem_h1N3 2 (by decide)⟩ +
      x.1 3 5 • ⟨E6 3 5, E6_five_mem_h1N3 3 (by decide)⟩ +
      x.1 4 5 • ⟨E6 4 5, E6_five_mem_h1N3 4 (by decide)⟩ +
      x.1 5 5 • ⟨E6 5 5, E6_five_mem_h1N3 5 (by decide)⟩ +
      x.1 2 2 • ⟨E6 1 1 + E6 2 2, E6_11_add_22_mem_h1N3⟩ +
      x.1 4 4 • ⟨E6 3 3 + E6 4 4, E6_33_add_44_mem_h1N3⟩ +
      (x.1 1 1 - x.1 2 2) • ⟨E6 1 1 + E6 3 3, E6_11_add_33_mem_h1N3⟩ +
      x.1 3 1 • ⟨E6 3 1 + E6 4 2, E6_31_add_42_mem_h1N3⟩ := Subtype.ext (h1N3_eq_sum_gen x.2)
  rw [hx]; simp only [rhoSubChi_add, rhoSubChi_smul]
  have hD0 : D ℂ 0 ∈ idealI1N3 l := by rw [idealI1N3_def]; exact Submodule.subset_span (by simp)
  have hX5 : X ℂ 5 ∈ idealI1N3 l := by rw [idealI1N3_def]; exact Submodule.subset_span (by simp)
  have hzero (j : Fin 6) :
      rhoSubChi 6 (charChiLN3 l) ⟨E6 0 j, E6_zero_mem_h1N3 j⟩ ∈ idealI1N3 l := by
    rw [rhoSubChi_def, vecFieldLieHom_E6, (charChiLN3_generators l).1 j, map_zero, sub_zero,
      neg_mem_iff]; exact (idealI1N3 l).smul_mem (X ℂ j) hD0
  have hfive {i : Fin 6} (hi : i ≠ 0) (hi5 : i ≠ 5) :
      rhoSubChi 6 (charChiLN3 l) ⟨E6 i 5, E6_five_mem_h1N3 i hi⟩ ∈ idealI1N3 l := by
    rw [rhoSubChi_def, vecFieldLieHom_E6, (charChiLN3_generators l).2.1 i hi hi5, map_zero,
      sub_zero, neg_mem_iff, ← D_mul_X_of_ne hi5]; exact (idealI1N3 l).smul_mem (D ℂ i) hX5
  repeat' apply add_mem
  all_goals apply csmul_mem_leftIdeal
  iterate 6 exact hzero _
  iterate 4 exact hfive (by decide) (by decide)
  · rw [show rhoSubChi 6 (charChiLN3 l) ⟨_, E6_five_mem_h1N3 5 (by decide)⟩ =
        -(D ℂ 5 * X ℂ 5) by simp only [rhoSubChi_def, vecFieldLieHom_E6,
          (charChiLN3_generators l).2.2.1, map_one, D_mul_X_self]; abel, neg_mem_iff]
    exact (idealI1N3 l).smul_mem (D ℂ 5) hX5
  · rw [rhoSubChi_def, map_add, vecFieldLieHom_E6, vecFieldLieHom_E6,
      (charChiLN3_generators l).2.2.2.1, map_zero, sub_zero, ← neg_add, neg_mem_iff,
      idealI1N3_def]; exact Submodule.subset_span (by simp)
  · rw [show rhoSubChi 6 (charChiLN3 l) ⟨_, E6_33_add_44_mem_h1N3⟩ =
        -(X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 - 1) by simp only [rhoSubChi_def, map_add,
          vecFieldLieHom_E6, (charChiLN3_generators l).2.2.2.2.2.1, map_neg, map_one]; abel,
      neg_mem_iff, idealI1N3_def]; exact Submodule.subset_span (by simp)
  · rw [show rhoSubChi 6 (charChiLN3 l) ⟨_, E6_11_add_33_mem_h1N3⟩ =
        -(X ℂ 1 * D ℂ 1 + X ℂ 3 * D ℂ 3 - ((1 + l : ℕ) : ℂ) • 1) by simp only [rhoSubChi_def,
          map_add, vecFieldLieHom_E6, (charChiLN3_generators l).2.2.2.2.1,
          Algebra.algebraMap_eq_smul_one, Nat.cast_add, Nat.cast_one]; module,
      neg_mem_iff, idealI1N3_def]; exact Submodule.subset_span (by simp)
  · rw [rhoSubChi_def, map_add, vecFieldLieHom_E6, vecFieldLieHom_E6,
      (charChiLN3_generators l).2.2.2.2.2.2, map_zero, sub_zero, ← neg_add, neg_mem_iff,
      idealI1N3_def]; exact Submodule.subset_span (by simp)

/-- $(\rho - \chi)(\mathfrak{h}_3) \subseteq (\rho - \chi_l)(\mathfrak{h}_1)$ for every
$l \in \mathbb{N}$. -/
theorem range_rhoSubChi_charChiN3_subset_range_charChiLN3 (l : ℕ) :
    Set.range (rhoSubChi 6 charChiN3) ⊆ Set.range (rhoSubChi 6 (charChiLN3 l)) := by
  rintro _ ⟨x, rfl⟩; refine ⟨LieSubalgebra.inclusion h3N3_le_h1N3 x, ?_⟩
  have hχ : charChiLN3 l (LieSubalgebra.inclusion h3N3_le_h1N3 x) = charChiN3 x := by
    rw [← LieHom.comp_apply, charChiLN3_comp_inclusion]
  simp [rhoSubChi_def, hχ]

/-- Inclusion $\mathcal{I}_3 \le \mathcal{I}_{1l}$ for every $l \in \mathbb{N}$. -/
theorem idealI3N3_le_idealI1N3 (l : ℕ) : idealI3N3 ≤ idealI1N3 l := by
  rw [idealI3N3_def, Submodule.span_le]
  have hD0 : D ℂ 0 ∈ idealI1N3 l := by rw [idealI1N3_def]; exact Submodule.subset_span (by simp)
  have hX5 : X ℂ 5 ∈ idealI1N3 l := by rw [idealI1N3_def]; exact Submodule.subset_span (by simp)
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe]
  · rw [add_assoc]; refine add_mem ((idealI1N3 l).smul_mem (X ℂ 0) hD0) ?_
    rw [idealI1N3_def]; exact Submodule.subset_span (by simp)
  · have h34 : X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 - 1 ∈ idealI1N3 l := by
      rw [idealI1N3_def]; exact Submodule.subset_span (by simp)
    have hsum := add_mem h34 ((idealI1N3 l).smul_mem (D ℂ 5) hX5)
    rwa [smul_eq_mul, D_mul_X_self, sub_add_add_cancel] at hsum
  · refine add_mem ((idealI1N3 l).smul_mem (X ℂ 4) hD0) ?_
    rw [← D_mul_X_of_ne (by decide : (1 : Fin 6) ≠ 5)]
    exact (idealI1N3 l).smul_mem (D ℂ 1) hX5
  · rw [idealI1N3_def]; exact Submodule.subset_span (by simp)
  · exact (idealI1N3 l).smul_mem (X ℂ 2) hD0
  · rw [← D_mul_X_of_ne (by decide : (3 : Fin 6) ≠ 5)]
    exact (idealI1N3 l).smul_mem (D ℂ 3) hX5

/-- Set-level inclusion $\mathcal{I}_3 \subseteq \mathcal{I}_{1l}$ ($l \in \mathbb{N}$). -/
theorem coe_idealI3N3_subset_idealI1N3 (l : ℕ) :
    (idealI3N3 : Set (WeylAlgebra ℂ (Fin 6))) ⊆ (idealI1N3 l : Set (WeylAlgebra ℂ (Fin 6))) :=
  idealI3N3_le_idealI1N3 l

/-- Full commutative square of subset inclusions for $n = 3$. -/
theorem diagram_inclusions_n3 (l : ℕ) :
    Set.range (rhoSubChi 6 charChiN3) ⊆ (idealI3N3 : Set (WeylAlgebra ℂ (Fin 6))) ∧
      Set.range (rhoSubChi 6 (charChiLN3 l)) ⊆ (idealI1N3 l : Set (WeylAlgebra ℂ (Fin 6))) ∧
      Set.range (rhoSubChi 6 charChiN3) ⊆ Set.range (rhoSubChi 6 (charChiLN3 l)) ∧
      (idealI3N3 : Set (WeylAlgebra ℂ (Fin 6))) ⊆
        (idealI1N3 l : Set (WeylAlgebra ℂ (Fin 6))) :=
  ⟨range_rhoSubChi_charChiN3_subset_idealI3N3, range_rhoSubChi_charChiLN3_subset_idealI1N3 l,
    range_rhoSubChi_charChiN3_subset_range_charChiLN3 l, coe_idealI3N3_subset_idealI1N3 l⟩

/-! ### Quotient homomorphisms, Lagrange interpolation, and non-holonomicity of $\mathcal{M}_3$ -/

/-- Surjectivity of $\mathcal{M}_3 \to \mathcal{M}_{1l}$ for $n = 3$ and $l \in \mathbb{N}$. -/
theorem surjective_quotientMap_M3_to_M1_n3 (l : ℕ) :
    Function.Surjective (Submodule.factor (idealI3N3_le_idealI1N3 l)) :=
  Submodule.factor_surjective (idealI3N3_le_idealI1N3 l)

/-- Natural $\mathcal{D}$-module homomorphism $\mathcal{M}_3 \to \bigoplus_{l=0}^L
\mathcal{M}_{1l}$ sending $[P] \mapsto ([P])_{0 \le l \le L}$. -/
noncomputable def quotientMapM3ToDirectSumN3 (L : ℕ) :
    moduleM3N3 →ₗ[WeylAlgebra ℂ (Fin 6)] ((l : Fin (L + 1)) → moduleM1N3 l.val) :=
  LinearMap.pi fun l : Fin (L + 1) ↦ Submodule.factor (idealI3N3_le_idealI1N3 l.val)

@[simp]
theorem quotientMapM3ToDirectSumN3_mk (L : ℕ) (P : WeylAlgebra ℂ (Fin 6)) (l : Fin (L + 1)) :
    quotientMapM3ToDirectSumN3 L (Submodule.Quotient.mk P) l = Submodule.Quotient.mk P := by rfl

/-- Surjectivity of $\mathcal{M}_3 \to \bigoplus_{l=0}^L \mathcal{M}_{1l}$ ($L \in \mathbb{N}$)
via Lagrange interpolation in $\theta = z_2 \partial_2 + z_4 \partial_4 - 1$. -/
theorem surjective_quotientMapM3ToDirectSumN3 (L : ℕ) :
    Function.Surjective (quotientMapM3ToDirectSumN3 L) := by
  intro v
  choose P hP using fun l : Fin (L + 1) ↦ Submodule.Quotient.mk_surjective (idealI1N3 l.val) (v l)
  set θ : WeylAlgebra ℂ (Fin 6) := X ℂ 1 * D ℂ 1 + X ℂ 3 * D ℂ 3 - 1
  have haeval_mod : ∀ (p : ℂ[X]) (m : ℕ),
      Polynomial.aeval θ p - (p.eval (m : ℂ)) • 1 ∈ idealI1N3 m := by
    intro p m
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (by simp :
      (p - Polynomial.C (p.eval (m : ℂ))).IsRoot (m : ℂ))
    have happ := congrArg (Polynomial.aeval θ)
      (show q * (Polynomial.X - Polynomial.C (m : ℂ)) = p - Polynomial.C (p.eval (m : ℂ)) by
        rw [mul_comm]; exact hq.symm)
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_sub, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at happ
    rw [← happ]
    have hgen : θ - (m : ℂ) • 1 ∈ idealI1N3 m := by
      rw [show θ - (m : ℂ) • 1 = X ℂ 1 * D ℂ 1 + X ℂ 3 * D ℂ 3 - ((1 + m : ℕ) : ℂ) • 1 by
        dsimp [θ]; rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel, idealI1N3_def]
      exact Submodule.subset_span (by simp)
    exact (idealI1N3 m).smul_mem (Polynomial.aeval θ q) hgen
  let lagrangePoly (l : Fin (L + 1)) : ℂ[X] :=
    ∏ k ∈ Finset.univ.erase l,
      Polynomial.C (((l.val : ℂ) - (k.val : ℂ))⁻¹) * (Polynomial.X - Polynomial.C (k.val : ℂ))
  have heval_lagrange : ∀ l m : Fin (L + 1),
      (lagrangePoly l).eval (m.val : ℂ) = if l = m then 1 else 0 := by
    intro l m; rw [← Polynomial.coe_evalRingHom]
    simp only [lagrangePoly, map_prod, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    split_ifs with hlm
    · subst hlm; refine Finset.prod_eq_one fun k hk ↦ inv_mul_cancel₀ (sub_ne_zero.mpr
        (Nat.cast_injective.ne (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk).symm)))
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hlm, Finset.mem_univ m⟩) (by simp)
  refine ⟨Submodule.Quotient.mk
    (∑ l : Fin (L + 1), P l * Polynomial.aeval θ (lagrangePoly l)), ?_⟩
  ext m; rw [quotientMapM3ToDirectSumN3_mk, ← hP m, Submodule.Quotient.eq]
  conv_rhs => rw [show P m = ∑ l : Fin (L + 1), P l * ((if l = m then (1 : ℂ) else 0) • 1) by
    rw [Finset.sum_eq_single m (fun _ _ hlm ↦ by simp [hlm])
      (fun hn ↦ absurd (Finset.mem_univ m) hn)]; simp]
  rw [← Finset.sum_sub_distrib]; refine sum_mem fun l _ ↦ ?_
  rw [← mul_sub, ← heval_lagrange l m]
  exact (idealI1N3 m.val).smul_mem (P l) (haeval_mod (lagrangePoly l) m.val)

/-- The $\mathcal{D}$-module $\mathcal{M}_3 = \mathcal{D}/\mathcal{I}_3$ for $n = 3$ is not
holonomic, as it maps onto $\bigoplus_{l=0}^L \mathcal{M}_{1l}$ for every $L \in \mathbb{N}$. -/
theorem not_isHolonomic_moduleM3N3 : ¬ WeylAlgebra.IsHolonomic ℂ (Fin 6) moduleM3N3 := by
  intro hhol
  let N (L : ℕ) : Submodule (WeylAlgebra ℂ (Fin 6)) moduleM3N3 :=
    LinearMap.ker (quotientMapM3ToDirectSumN3 L)
  have hlt : ∀ L : ℕ, N (L + 1) < N L := fun L ↦ by
    refine lt_of_le_of_ne (fun x hx ↦ by
      obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective idealI3N3 x
      rw [LinearMap.mem_ker] at hx ⊢; ext l; exact congrFun hx l.castSucc) fun heq ↦ ?_
    let target : (l : Fin (L + 2)) → moduleM1N3 l.val := fun l ↦
      if l = Fin.last (L + 1) then Submodule.Quotient.mk 1 else 0
    obtain ⟨x, hx⟩ := surjective_quotientMapM3ToDirectSumN3 (L + 1) target
    have hx_NL : x ∈ N L := by
      obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective idealI3N3 x
      rw [LinearMap.mem_ker]; ext l; have hval := congrFun hx l.castSucc
      simp only [quotientMapM3ToDirectSumN3_mk, Fin.val_castSucc] at hval ⊢
      simpa [target, Fin.castSucc_ne_last] using hval
    have hx_NL1 : x ∈ N (L + 1) := heq ▸ hx_NL
    rw [LinearMap.mem_ker] at hx_NL1
    have hlast := congrFun (hx.symm.trans hx_NL1) (Fin.last (L + 1))
    simp only [target, ↓reduceIte, Pi.zero_apply] at hlast
    have hsec := congrArg (moduleM1N3EquivBYX (L + 1)) hlast
    rw [moduleM1N3EquivBYX_mk, one_smul, map_zero] at hsec
    exact sectionTlN3_ne_zero (L + 1) hsec
  obtain ⟨_, ⟨L₀, rfl⟩, hmin⟩ := WellFounded.has_min hhol.isArtinian (Set.range N) ⟨N 0, 0, rfl⟩
  exact hmin (N (L₀ + 1)) ⟨L₀ + 1, rfl⟩ (hlt L₀)

end Papers.arxiv_2402_17340
