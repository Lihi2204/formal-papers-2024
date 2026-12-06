module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bouzid Mosbahi, Ahmed Zahari, "An
   Algorithmic Approach to Inner Derivations of Low-Dimensional Zinbiel Algebras",
   arXiv:2412.20599, https://arxiv.org/abs/2412.20599. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20599.LowDimModels
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Inner Derivations of Low-Dimensional Complex Zinbiel Algebras

This module computes the explicit matrix representation
`LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) (innerAd Z w)` and the exact
dimension `Module.finrank ℂ (innerAdSubmodule Z)` for every low-dimensional complex Zinbiel algebra
model in Section 4 of Mosbahi and Zahari, *An Algorithmic Approach to Inner Derivations of
Low-Dimensional Zinbiel Algebras* (`arXiv:2412.20599`):

- **Table 1 / Theorem 4.2**: `A2_0`, `A2_1` (both dimension $0$).
- **Table 2 / Theorem 4.4**: `A3_1`, `A3_2`, `A3_3` (dimension $0$), `A3_4`, `A3_5`, `A3_6 lam`
  (dimension $2$), and `A3_7` (dimension $2$ for $\mathrm{Inn}(A_3^7)$, and dimension $1$ for the
  genuine derivation intersection $\mathrm{Inn}(A_3^7) \cap \mathrm{Der}(A_3^7)$).
- **Table 3 / Theorem 4.6**: `A4_0`, `A4_1` through `A4_12`, and `A4_directSum`, including the
  corrected dimension $2$ for `A4_2` and corrected coefficient $1$ for `A4_10`.
- **Corollary 4.7**: unconditional dimension bounds on $\mathrm{Inn}(Z)$ and
  $\mathrm{Inn}(Z) \cap \mathrm{Der}(Z)$ for all 2-, 3-, and 4-dimensional complex Zinbiel
  algebras, together with attainment witnesses.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_20599

section Helpers

private theorem toMatrix_innerAd_apply {n : ℕ} (Z : ZinbielAlgebra ℂ (Fin n → ℂ))
    (w : Fin n → ℂ) (j i : Fin n) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) (innerAd Z w) j i =
      (Z.prec (Pi.single i 1) w - Z.prec w (Pi.single i 1)) j := by
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, innerAd_apply]

private theorem mem_ker_innerAd_iff_toMatrix_eq_zero {n : ℕ}
    (Z : ZinbielAlgebra ℂ (Fin n → ℂ)) (w : Fin n → ℂ) :
    w ∈ LinearMap.ker (innerAd Z) ↔
      LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) (innerAd Z w) = 0 := by
  rw [LinearMap.mem_ker]
  exact ((LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))).map_eq_zero_iff).symm

private theorem finrank_innerAdSubmodule_eq_zero_of_toMatrix {n : ℕ}
    (Z : ZinbielAlgebra ℂ (Fin n → ℂ))
    (hM : ∀ w, LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))
      (innerAd Z w) = 0) :
    Module.finrank ℂ (innerAdSubmodule Z) = 0 := by
  have hzero : innerAd Z = 0 := by
    apply LinearMap.ext
    intro w
    have hw : w ∈ LinearMap.ker (innerAd Z) :=
      (mem_ker_innerAd_iff_toMatrix_eq_zero Z w).2 (hM w)
    rw [LinearMap.mem_ker] at hw
    exact hw
  rw [innerAdSubmodule_def, hzero, LinearMap.range_zero, finrank_bot]

private theorem finrank_innerAdSubmodule_eq_two_of_toMatrix_fin3
    (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)) (c : ℂ) (hc : c ≠ 0)
    (hM : ∀ w, LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3)) (innerAd Z w) =
      ![![0, 0, 0], ![0, 0, 0], ![c * w 1, -c * w 0, 0]]) :
    Module.finrank ℂ (innerAdSubmodule Z) = 2 := by
  have hker : ∀ w, w ∈ LinearMap.ker (innerAd Z) ↔ w 0 = 0 ∧ w 1 = 0 := by
    intro w
    rw [mem_ker_innerAd_iff_toMatrix_eq_zero, hM]
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · have h0 : w 0 = 0 := by
        simpa [hc] using congr_fun (congr_fun h 2) 1
      have h1 : w 1 = 0 := by
        simpa [hc] using congr_fun (congr_fun h 2) 0
      exact ⟨h0, h1⟩
    · ext j i
      fin_cases j <;> fin_cases i <;> simp [h0, h1]
  let e : LinearMap.ker (innerAd Z) ≃ₗ[ℂ] (Fin 1 → ℂ) :=
    { toFun := fun w ↦ ![w.1 2]
      map_add' := fun x y ↦ by ext i; fin_cases i; rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i; rfl
      invFun := fun v ↦ ⟨![0, 0, v 0], (hker _).2 ⟨rfl, rfl⟩⟩
      left_inv := fun w ↦ by
        rcases (hker w.1).1 w.2 with ⟨h0, h1⟩
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [h0, h1]
      right_inv := fun v ↦ by ext i; fin_cases i; rfl }
  have hker_dim : Module.finrank ℂ (LinearMap.ker (innerAd Z)) = 1 := by
    rw [e.finrank_eq, Module.finrank_fin_fun]
  have hrk := finrank_innerAdSubmodule_add_finrank_ker Z
  rw [hker_dim, Module.finrank_fin_fun] at hrk
  omega

private theorem finrank_innerAdSubmodule_eq_three_of_toMatrix_fin4
    (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hM : ∀ w, LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd Z w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![a * w 1, -a * w 0, 0, 0], ![b * w 2, 0, -b * w 0, 0]]) :
    Module.finrank ℂ (innerAdSubmodule Z) = 3 := by
  have hker : ∀ w, w ∈ LinearMap.ker (innerAd Z) ↔ w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
    intro w
    rw [mem_ker_innerAd_iff_toMatrix_eq_zero, hM]
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
    · have h0 : w 0 = 0 := by
        simpa [ha] using congr_fun (congr_fun h 2) 1
      have h1 : w 1 = 0 := by
        simpa [ha] using congr_fun (congr_fun h 2) 0
      have h2 : w 2 = 0 := by
        simpa [hb] using congr_fun (congr_fun h 3) 0
      exact ⟨h0, h1, h2⟩
    · ext j i
      fin_cases j <;> fin_cases i <;> simp [h0, h1, h2]
  let e : LinearMap.ker (innerAd Z) ≃ₗ[ℂ] (Fin 1 → ℂ) :=
    { toFun := fun w ↦ ![w.1 3]
      map_add' := fun x y ↦ by ext i; fin_cases i; rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i; rfl
      invFun := fun v ↦ ⟨![0, 0, 0, v 0], (hker _).2 ⟨rfl, rfl, rfl⟩⟩
      left_inv := fun w ↦ by
        rcases (hker w.1).1 w.2 with ⟨h0, h1, h2⟩
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [h0, h1, h2]
      right_inv := fun v ↦ by ext i; fin_cases i; rfl }
  have hker_dim : Module.finrank ℂ (LinearMap.ker (innerAd Z)) = 1 := by
    rw [e.finrank_eq, Module.finrank_fin_fun]
  have hrk := finrank_innerAdSubmodule_add_finrank_ker Z
  rw [hker_dim, Module.finrank_fin_fun] at hrk
  omega

private theorem finrank_innerAdSubmodule_eq_two_of_ker_equiv_fin2
    (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ))
    (e : LinearMap.ker (innerAd Z) ≃ₗ[ℂ] (Fin 2 → ℂ)) :
    Module.finrank ℂ (innerAdSubmodule Z) = 2 := by
  have hker_dim : Module.finrank ℂ (LinearMap.ker (innerAd Z)) = 2 := by
    rw [e.finrank_eq, Module.finrank_fin_fun]
  have hrk := finrank_innerAdSubmodule_add_finrank_ker Z
  rw [hker_dim, Module.finrank_fin_fun] at hrk
  omega

private theorem finrank_innerAdSubmodule_eq_two_of_toMatrix_fin4_pair
    (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)) (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hM : ∀ w, LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd Z w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![a * w 1, -a * w 0, 0, 0], ![b * w 1, -b * w 0, 0, 0]]) :
    Module.finrank ℂ (innerAdSubmodule Z) = 2 := by
  have hker : ∀ w, w ∈ LinearMap.ker (innerAd Z) ↔ w 0 = 0 ∧ w 1 = 0 := by
    intro w
    rw [mem_ker_innerAd_iff_toMatrix_eq_zero, hM]
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · rcases hab with ha | hb
      · have h0 : w 0 = 0 := by simpa [ha] using congr_fun (congr_fun h 2) 1
        have h1 : w 1 = 0 := by simpa [ha] using congr_fun (congr_fun h 2) 0
        exact ⟨h0, h1⟩
      · have h0 : w 0 = 0 := by simpa [hb] using congr_fun (congr_fun h 3) 1
        have h1 : w 1 = 0 := by simpa [hb] using congr_fun (congr_fun h 3) 0
        exact ⟨h0, h1⟩
    · ext j i
      fin_cases j <;> fin_cases i <;> simp [h0, h1]
  refine finrank_innerAdSubmodule_eq_two_of_ker_equiv_fin2 Z
    { toFun := fun w ↦ ![w.1 2, w.1 3]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl
      invFun := fun v ↦ ⟨![0, 0, v 0, v 1], (hker _).2 ⟨rfl, rfl⟩⟩
      left_inv := fun w ↦ by
        rcases (hker w.1).1 w.2 with ⟨h0, h1⟩
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [h0, h1]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }

private theorem finrank_innerAdSubmodule_eq_two_of_ker_fin4_02
    (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ))
    (hker : ∀ w, w ∈ LinearMap.ker (innerAd Z) ↔ w 0 = 0 ∧ w 2 = 0) :
    Module.finrank ℂ (innerAdSubmodule Z) = 2 :=
  finrank_innerAdSubmodule_eq_two_of_ker_equiv_fin2 Z
    { toFun := fun w ↦ ![w.1 1, w.1 3]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl
      invFun := fun v ↦ ⟨![0, v 0, 0, v 1], (hker _).2 ⟨rfl, rfl⟩⟩
      left_inv := fun w ↦ by
        rcases (hker w.1).1 w.2 with ⟨h0, h2⟩
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [h0, h2]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }

private theorem finrank_innerAdSubmodule_eq_two_of_ker_fin4_0_eq12
    (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ))
    (hker : ∀ w, w ∈ LinearMap.ker (innerAd Z) ↔ w 0 = 0 ∧ w 1 = w 2) :
    Module.finrank ℂ (innerAdSubmodule Z) = 2 :=
  finrank_innerAdSubmodule_eq_two_of_ker_equiv_fin2 Z
    { toFun := fun w ↦ ![w.1 1, w.1 3]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl
      invFun := fun v ↦ ⟨![0, v 0, v 0, v 1], (hker _).2 ⟨rfl, rfl⟩⟩
      left_inv := fun w ↦ by
        rcases (hker w.1).1 w.2 with ⟨h0, h12⟩
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [h0, h12]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }

end Helpers

section Table1

/-- Matrix representation of $\mathrm{ad}_w$ on the 2-dimensional abelian algebra $A_2^0$. -/
theorem innerAd_toMatrix_A2_0 (w : Fin 2 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2)) (innerAd A2_0 w) = 0 := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp

/-- Dimension of $\mathrm{Inn}(A_2^0)$ is $0$. -/
theorem finrank_innerAdSubmodule_A2_0 : Module.finrank ℂ (innerAdSubmodule A2_0) = 0 :=
  finrank_innerAdSubmodule_eq_zero_of_toMatrix A2_0 innerAd_toMatrix_A2_0

/-- Matrix representation of $\mathrm{ad}_w$ on $A_2^1$ (Table 1). -/
theorem innerAd_toMatrix_A2_1 (w : Fin 2 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2)) (innerAd A2_1 w) = 0 := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp

/-- Dimension of $\mathrm{Inn}(A_2^1)$ is $0$ (Table 1). -/
theorem finrank_innerAdSubmodule_A2_1 : Module.finrank ℂ (innerAdSubmodule A2_1) = 0 :=
  finrank_innerAdSubmodule_eq_zero_of_toMatrix A2_1 innerAd_toMatrix_A2_1

end Table1

section Table2

/-- Matrix representation of $\mathrm{ad}_w$ on $A_3^1$ (Table 2). -/
theorem innerAd_toMatrix_A3_1 (w : Fin 3 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3)) (innerAd A3_1 w) = 0 := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp

/-- Dimension of $\mathrm{Inn}(A_3^1)$ is $0$ (Table 2). -/
theorem finrank_innerAdSubmodule_A3_1 : Module.finrank ℂ (innerAdSubmodule A3_1) = 0 :=
  finrank_innerAdSubmodule_eq_zero_of_toMatrix A3_1 innerAd_toMatrix_A3_1

/-- Matrix representation of $\mathrm{ad}_w$ on $A_3^2$ (Table 2). -/
theorem innerAd_toMatrix_A3_2 (w : Fin 3 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3)) (innerAd A3_2 w) = 0 := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp

/-- Dimension of $\mathrm{Inn}(A_3^2)$ is $0$ (Table 2). -/
theorem finrank_innerAdSubmodule_A3_2 : Module.finrank ℂ (innerAdSubmodule A3_2) = 0 :=
  finrank_innerAdSubmodule_eq_zero_of_toMatrix A3_2 innerAd_toMatrix_A3_2

/-- Matrix representation of $\mathrm{ad}_w$ on $A_3^3$ (Table 2). -/
theorem innerAd_toMatrix_A3_3 (w : Fin 3 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3)) (innerAd A3_3 w) = 0 := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp

/-- Dimension of $\mathrm{Inn}(A_3^3)$ is $0$ (Table 2). -/
theorem finrank_innerAdSubmodule_A3_3 : Module.finrank ℂ (innerAdSubmodule A3_3) = 0 :=
  finrank_innerAdSubmodule_eq_zero_of_toMatrix A3_3 innerAd_toMatrix_A3_3

/-- Matrix representation of $\mathrm{ad}_w$ on $A_3^4$ (Table 2). -/
theorem innerAd_toMatrix_A3_4 (w : Fin 3 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3)) (innerAd A3_4 w) =
      ![![0, 0, 0], ![0, 0, 0], ![w 1, -w 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp <;> ring

/-- Dimension of $\mathrm{Inn}(A_3^4)$ is $2$ (Table 2). -/
theorem finrank_innerAdSubmodule_A3_4 : Module.finrank ℂ (innerAdSubmodule A3_4) = 2 :=
  finrank_innerAdSubmodule_eq_two_of_toMatrix_fin3 A3_4 1 one_ne_zero fun w ↦ by
    rw [innerAd_toMatrix_A3_4]
    ext j i
    fin_cases j <;> fin_cases i <;> simp

/-- Matrix representation of $\mathrm{ad}_w$ on $A_3^5$ (Table 2). -/
theorem innerAd_toMatrix_A3_5 (w : Fin 3 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3)) (innerAd A3_5 w) =
      ![![0, 0, 0], ![0, 0, 0], ![-w 1, w 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp

/-- Dimension of $\mathrm{Inn}(A_3^5)$ is $2$ (Table 2). -/
theorem finrank_innerAdSubmodule_A3_5 : Module.finrank ℂ (innerAdSubmodule A3_5) = 2 :=
  finrank_innerAdSubmodule_eq_two_of_toMatrix_fin3 A3_5 (-1) (by norm_num) fun w ↦ by
    rw [innerAd_toMatrix_A3_5]
    ext j i
    fin_cases j <;> fin_cases i <;> simp

/-- Matrix representation of $\mathrm{ad}_w$ on $A_3^6(\lambda)$ (Table 2). -/
theorem innerAd_toMatrix_A3_6 (lam : ℂ) (w : Fin 3 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3)) (innerAd (A3_6 lam) w) =
      ![![0, 0, 0], ![0, 0, 0], ![w 1, -w 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp

/-- Dimension of $\mathrm{Inn}(A_3^6(\lambda))$ is $2$ for every $\lambda \in \mathbb{C}$
(Table 2). -/
theorem finrank_innerAdSubmodule_A3_6 (lam : ℂ) :
    Module.finrank ℂ (innerAdSubmodule (A3_6 lam)) = 2 :=
  finrank_innerAdSubmodule_eq_two_of_toMatrix_fin3 (A3_6 lam) 1 one_ne_zero fun w ↦ by
    rw [innerAd_toMatrix_A3_6]
    ext j i
    fin_cases j <;> fin_cases i <;> simp

/-- Matrix representation of $\mathrm{ad}_w$ on $A_3^7$ (correcting Table 2). -/
theorem innerAd_toMatrix_A3_7 (w : Fin 3 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3)) (innerAd A3_7 w) =
      ![![0, 0, 0], ![0, 0, 0], ![-(1 / 2 : ℂ) * w 1, (1 / 2 : ℂ) * w 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp <;> ring

/-- Dimension of $\mathrm{Inn}(A_3^7)$ is $2$ (correcting Table 2). -/
theorem finrank_innerAdSubmodule_A3_7 : Module.finrank ℂ (innerAdSubmodule A3_7) = 2 :=
  finrank_innerAdSubmodule_eq_two_of_toMatrix_fin3 A3_7 (-(1 / 2 : ℂ)) (by norm_num) fun w ↦ by
    rw [innerAd_toMatrix_A3_7]
    ext j i
    fin_cases j <;> fin_cases i <;> simp

/-- On $A_3^7$, the adjoint map $\mathrm{ad}_w$ is a genuine Zinbiel derivation if and only if
$w_0 = 0$. -/
theorem isZinbielDerivation_innerAd_A3_7_iff (w : Fin 3 → ℂ) :
    IsZinbielDerivation A3_7 (innerAd A3_7 w) ↔ w 0 = 0 := by
  rw [isZinbielDerivation_iff]
  refine ⟨fun h ↦ ?_, fun hw0 u v ↦ ?_⟩
  · have h0 : w 0 - (2 : ℂ)⁻¹ * w 0 = 0 := by
      simpa using congr_fun (h (Pi.single 0 1) (Pi.single 0 1)) 2
    have hmul : (2 : ℂ) * (w 0 - (2 : ℂ)⁻¹ * w 0) = w 0 := by ring
    rw [h0, mul_zero] at hmul
    exact hmul.symm
  · ext i
    fin_cases i <;> simp [hw0]

/-- The intersection $\mathrm{Inn}(A_3^7) \cap \mathrm{Der}(A_3^7)$ is spanned by the single
nonzero derivation $\mathrm{ad}_{e_2}$ and therefore has complex dimension $1$. -/
theorem finrank_innerAdSubmodule_inf_derivationSubmodule_A3_7 :
    Module.finrank ℂ
      (innerAdSubmodule A3_7 ⊓ derivationSubmodule A3_7 :
        Submodule ℂ (Module.End ℂ (Fin 3 → ℂ))) = 1 := by
  have hspan :
      (innerAdSubmodule A3_7 ⊓ derivationSubmodule A3_7 :
        Submodule ℂ (Module.End ℂ (Fin 3 → ℂ))) =
        Submodule.span ℂ {innerAd A3_7 (Pi.single 1 1)} := by
    ext f
    simp only [Submodule.mem_inf, mem_innerAdSubmodule, mem_derivationSubmodule,
      Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨w, rfl⟩, hder⟩
      have hw0 : w 0 = 0 := (isZinbielDerivation_innerAd_A3_7_iff w).1 hder
      refine ⟨w 1, ?_⟩
      ext u i
      fin_cases i <;> simp [hw0]; ring
    · rintro ⟨c, rfl⟩
      refine ⟨⟨c • Pi.single 1 1, by simp⟩, ?_⟩
      rw [← map_smul, isZinbielDerivation_innerAd_A3_7_iff]
      simp
  have hne : innerAd A3_7 (Pi.single 1 1) ≠ 0 := by
    intro h
    have h2 : (2 : ℂ)⁻¹ - 1 = 0 := by
      simpa using congr_fun (DFunLike.congr_fun h (Pi.single 0 1)) 2
    norm_num at h2
  rw [hspan, finrank_span_singleton hne]

end Table2

section Table3

/-- Matrix representation of $\mathrm{ad}_w$ on the 4-dimensional abelian algebra $A_4^0$. -/
theorem innerAd_toMatrix_A4_0 (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd A4_0 w) = 0 := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp

/-- Dimension of $\mathrm{Inn}(A_4^0)$ is $0$. -/
theorem finrank_innerAdSubmodule_A4_0 : Module.finrank ℂ (innerAdSubmodule A4_0) = 0 :=
  finrank_innerAdSubmodule_eq_zero_of_toMatrix A4_0 innerAd_toMatrix_A4_0

/-- Matrix representation of $\mathrm{ad}_w$ on $A_4^1$ (Table 3). -/
theorem innerAd_toMatrix_A4_1 (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd A4_1 w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![-w 1, w 0, 0, 0], ![-2 * w 2, 0, 2 * w 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp <;> ring

/-- Dimension of $\mathrm{Inn}(A_4^1)$ is $3$ (Table 3). -/
theorem finrank_innerAdSubmodule_A4_1 : Module.finrank ℂ (innerAdSubmodule A4_1) = 3 :=
  finrank_innerAdSubmodule_eq_three_of_toMatrix_fin4 A4_1 (-1) (-2) (by norm_num) (by norm_num)
    fun w ↦ by
      rw [innerAd_toMatrix_A4_1]
      ext j i
      fin_cases j <;> fin_cases i <;> simp

/-- Matrix representation of $\mathrm{ad}_w$ on $A_4^2$ (Table 3). -/
theorem innerAd_toMatrix_A4_2 (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd A4_2 w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![w 1 - w 2, -w 0, w 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp <;> ring

/-- Dimension of $\mathrm{Inn}(A_4^2)$ is $2$ (correcting Table 3). -/
theorem finrank_innerAdSubmodule_A4_2 : Module.finrank ℂ (innerAdSubmodule A4_2) = 2 := by
  refine finrank_innerAdSubmodule_eq_two_of_ker_fin4_0_eq12 A4_2 fun w ↦ ?_
  rw [mem_ker_innerAd_iff_toMatrix_eq_zero, innerAd_toMatrix_A4_2]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h12⟩ ↦ ?_⟩
  · have h0 : w 0 = 0 := by simpa using congr_fun (congr_fun h 3) 2
    have h12 : w 1 = w 2 := by simpa [sub_eq_zero] using congr_fun (congr_fun h 3) 0
    exact ⟨h0, h12⟩
  · ext j i
    fin_cases j <;> fin_cases i <;> simp [h0, h12]

/-- Matrix representation of $\mathrm{ad}_w$ on $A_4^3$ (Table 3). -/
theorem innerAd_toMatrix_A4_3 (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd A4_3 w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![-w 2, 0, w 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp <;> ring

/-- Dimension of $\mathrm{Inn}(A_4^3)$ is $2$ (Table 3). -/
theorem finrank_innerAdSubmodule_A4_3 : Module.finrank ℂ (innerAdSubmodule A4_3) = 2 := by
  refine finrank_innerAdSubmodule_eq_two_of_ker_fin4_02 A4_3 fun w ↦ ?_
  rw [mem_ker_innerAd_iff_toMatrix_eq_zero, innerAd_toMatrix_A4_3]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h2⟩ ↦ ?_⟩
  · have h0 : w 0 = 0 := by simpa using congr_fun (congr_fun h 3) 2
    have h2 : w 2 = 0 := by simpa using congr_fun (congr_fun h 3) 0
    exact ⟨h0, h2⟩
  · ext j i
    fin_cases j <;> fin_cases i <;> simp [h0, h2]

/-- Matrix representation of $\mathrm{ad}_w$ on $A_4^4$ (Table 3). -/
theorem innerAd_toMatrix_A4_4 (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd A4_4 w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![2 * w 1, -2 * w 0, 0, 0], ![w 2, 0, -w 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp <;> ring

/-- Dimension of $\mathrm{Inn}(A_4^4)$ is $3$ (Table 3). -/
theorem finrank_innerAdSubmodule_A4_4 : Module.finrank ℂ (innerAdSubmodule A4_4) = 3 :=
  finrank_innerAdSubmodule_eq_three_of_toMatrix_fin4 A4_4 2 1 (by norm_num) one_ne_zero fun w ↦ by
    rw [innerAd_toMatrix_A4_4]
    ext j i
    fin_cases j <;> fin_cases i <;> simp

/-- Matrix representation of $\mathrm{ad}_w$ on $A_4^5$ (Table 3). -/
theorem innerAd_toMatrix_A4_5 (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd A4_5 w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![2 * w 1, -2 * w 0, 0, 0], ![w 2, 0, -w 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp <;> ring

/-- Dimension of $\mathrm{Inn}(A_4^5)$ is $3$ (Table 3). -/
theorem finrank_innerAdSubmodule_A4_5 : Module.finrank ℂ (innerAdSubmodule A4_5) = 3 :=
  finrank_innerAdSubmodule_eq_three_of_toMatrix_fin4 A4_5 2 1 (by norm_num) one_ne_zero fun w ↦ by
    rw [innerAd_toMatrix_A4_5]
    ext j i
    fin_cases j <;> fin_cases i <;> simp

/-- Matrix representation of $\mathrm{ad}_w$ on $A_4^6$ (Table 3). -/
theorem innerAd_toMatrix_A4_6 (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd A4_6 w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![2 * w 1, -2 * w 0, 0, 0], ![0, 0, 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp <;> ring

/-- Dimension of $\mathrm{Inn}(A_4^6)$ is $2$ (Table 3). -/
theorem finrank_innerAdSubmodule_A4_6 : Module.finrank ℂ (innerAdSubmodule A4_6) = 2 :=
  finrank_innerAdSubmodule_eq_two_of_toMatrix_fin4_pair A4_6 2 0 (Or.inl (by norm_num)) fun w ↦ by
    rw [innerAd_toMatrix_A4_6]
    ext j i
    fin_cases j <;> fin_cases i <;> simp

/-- Matrix representation of $\mathrm{ad}_w$ on $A_4^7$ (Table 3). -/
theorem innerAd_toMatrix_A4_7 (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd A4_7 w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![w 1, -w 0, 0, 0], ![-w 1, w 0, 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp; ring

/-- Dimension of $\mathrm{Inn}(A_4^7)$ is $2$ (Table 3). -/
theorem finrank_innerAdSubmodule_A4_7 : Module.finrank ℂ (innerAdSubmodule A4_7) = 2 :=
  finrank_innerAdSubmodule_eq_two_of_toMatrix_fin4_pair A4_7 1 (-1) (Or.inl one_ne_zero) fun w ↦ by
    rw [innerAd_toMatrix_A4_7]
    ext j i
    fin_cases j <;> fin_cases i <;> simp

/-- Matrix representation of $\mathrm{ad}_w$ on $A_4^8(\alpha)$ (Table 3). -/
theorem innerAd_toMatrix_A4_8 (α : ℂ) (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd (A4_8 α) w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![α * w 1, -α * w 0, 0, 0], ![w 1, -w 0, 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp; ring

/-- Dimension of $\mathrm{Inn}(A_4^8(\alpha))$ is $2$ for every $\alpha \in \mathbb{C}$,
including $\alpha = 0$ (Table 3). -/
theorem finrank_innerAdSubmodule_A4_8 (α : ℂ) :
    Module.finrank ℂ (innerAdSubmodule (A4_8 α)) = 2 :=
  finrank_innerAdSubmodule_eq_two_of_toMatrix_fin4_pair (A4_8 α) α 1 (Or.inr one_ne_zero)
    fun w ↦ by
      rw [innerAd_toMatrix_A4_8]
      ext j i
      fin_cases j <;> fin_cases i <;> simp

/-- Matrix representation of $\mathrm{ad}_w$ on $A_4^9(\alpha)$ (Table 3). -/
theorem innerAd_toMatrix_A4_9 (α : ℂ) (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd (A4_9 α) w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![2 * α * w 1, -2 * α * w 0, 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp <;> ring

/-- Dimension of $\mathrm{Inn}(A_4^9(\alpha))$ is $2$ whenever $\alpha \ne 0$ (Table 3). -/
theorem finrank_innerAdSubmodule_A4_9_of_ne_zero {α : ℂ} (hα : α ≠ 0) :
    Module.finrank ℂ (innerAdSubmodule (A4_9 α)) = 2 :=
  finrank_innerAdSubmodule_eq_two_of_toMatrix_fin4_pair (A4_9 α) 0 (2 * α)
    (Or.inr (mul_ne_zero (by norm_num) hα)) fun w ↦ by
      rw [innerAd_toMatrix_A4_9]
      ext j i
      fin_cases j <;> fin_cases i <;> simp

/-- Dimension of $\mathrm{Inn}(A_4^9(0))$ is $0$ (Table 3). -/
theorem finrank_innerAdSubmodule_A4_9_zero :
    Module.finrank ℂ (innerAdSubmodule (A4_9 0)) = 0 := by
  refine finrank_innerAdSubmodule_eq_zero_of_toMatrix (A4_9 0) fun w ↦ ?_
  rw [innerAd_toMatrix_A4_9]
  ext j i
  fin_cases j <;> fin_cases i <;> simp

/-- Matrix representation of $\mathrm{ad}_w$ on $A_4^{10}$ (correcting Table 3's coefficient from
$2$ to $1$). -/
theorem innerAd_toMatrix_A4_10 (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd A4_10 w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![w 1, -w 0, 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp

/-- Dimension of $\mathrm{Inn}(A_4^{10})$ is $2$ (Table 3). -/
theorem finrank_innerAdSubmodule_A4_10 : Module.finrank ℂ (innerAdSubmodule A4_10) = 2 :=
  finrank_innerAdSubmodule_eq_two_of_toMatrix_fin4_pair A4_10 0 1 (Or.inr one_ne_zero) fun w ↦ by
    rw [innerAd_toMatrix_A4_10]
    ext j i
    fin_cases j <;> fin_cases i <;> simp

/-- Matrix representation of $\mathrm{ad}_w$ on $A_4^{11}$ (Table 3). -/
theorem innerAd_toMatrix_A4_11 (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd A4_11 w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![2 * w 1, -2 * w 0, 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp <;> ring

/-- Dimension of $\mathrm{Inn}(A_4^{11})$ is $2$ (Table 3). -/
theorem finrank_innerAdSubmodule_A4_11 : Module.finrank ℂ (innerAdSubmodule A4_11) = 2 :=
  finrank_innerAdSubmodule_eq_two_of_toMatrix_fin4_pair A4_11 0 2 (Or.inr (by norm_num)) fun w ↦ by
    rw [innerAd_toMatrix_A4_11]
    ext j i
    fin_cases j <;> fin_cases i <;> simp

/-- Matrix representation of $\mathrm{ad}_w$ on $A_4^{12}$ (Table 3). -/
theorem innerAd_toMatrix_A4_12 (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (innerAd A4_12 w) =
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![w 1, -w 0, 0, 0], ![-w 1, w 0, 0, 0]] := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp

/-- Dimension of $\mathrm{Inn}(A_4^{12})$ is $2$ (Table 3). -/
theorem finrank_innerAdSubmodule_A4_12 : Module.finrank ℂ (innerAdSubmodule A4_12) = 2 :=
  finrank_innerAdSubmodule_eq_two_of_toMatrix_fin4_pair A4_12 1 (-1) (Or.inl one_ne_zero) fun w ↦ by
    rw [innerAd_toMatrix_A4_12]
    ext j i
    fin_cases j <;> fin_cases i <;> simp

/-- Matrix representation of $\mathrm{ad}_w$ on the decomposable 4-dimensional algebra
$A_2^1 \oplus A_2^1$. -/
theorem innerAd_toMatrix_A4_directSum (w : Fin 4 → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4))
      (innerAd A4_directSum w) = 0 := by
  ext j i
  rw [toMatrix_innerAd_apply]
  fin_cases j <;> fin_cases i <;> simp

/-- Dimension of $\mathrm{Inn}(A_2^1 \oplus A_2^1)$ is $0$. -/
theorem finrank_innerAdSubmodule_A4_directSum :
    Module.finrank ℂ (innerAdSubmodule A4_directSum) = 0 :=
  finrank_innerAdSubmodule_eq_zero_of_toMatrix A4_directSum innerAd_toMatrix_A4_directSum

end Table3

section Corollary47

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]

/-- Every 2-dimensional complex Zinbiel algebra has $\dim_{\mathbb{C}} \mathrm{Inn}(Z) = 0$. -/
theorem corollary_4_7_dim2 (Z : ZinbielAlgebra ℂ A) (hdim : Module.finrank ℂ A = 2) :
    Module.finrank ℂ (innerAdSubmodule Z) = 0 :=
  finrank_innerAdSubmodule_eq_zero_of_finrank_eq_two Z hdim

/-- Every 3-dimensional complex Zinbiel algebra satisfies
$\dim_{\mathbb{C}} \mathrm{Inn}(Z) \le 2$. -/
theorem corollary_4_7_dim3 (Z : ZinbielAlgebra ℂ A) (hdim : Module.finrank ℂ A = 3) :
    Module.finrank ℂ (innerAdSubmodule Z) ≤ 2 := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have h := finrank_innerAdSubmodule_le_pred Z
  omega

/-- Attainment of dimension $0$ for 3-dimensional complex Zinbiel algebras (via $A_3^1$). -/
theorem corollary_4_7_dim3_attains_zero :
    ∃ Z : ZinbielAlgebra ℂ (Fin 3 → ℂ), Module.finrank ℂ (innerAdSubmodule Z) = 0 :=
  ⟨A3_1, finrank_innerAdSubmodule_A3_1⟩

/-- Attainment of dimension $2$ for 3-dimensional complex Zinbiel algebras (via $A_3^4$). -/
theorem corollary_4_7_dim3_attains_two :
    ∃ Z : ZinbielAlgebra ℂ (Fin 3 → ℂ), Module.finrank ℂ (innerAdSubmodule Z) = 2 :=
  ⟨A3_4, finrank_innerAdSubmodule_A3_4⟩

/-- Every 4-dimensional complex Zinbiel algebra satisfies
$\dim_{\mathbb{C}} \mathrm{Inn}(Z) \le 3$. -/
theorem corollary_4_7_dim4 (Z : ZinbielAlgebra ℂ A) (hdim : Module.finrank ℂ A = 4) :
    Module.finrank ℂ (innerAdSubmodule Z) ≤ 3 := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have h := finrank_innerAdSubmodule_le_pred Z
  omega

/-- Attainment of dimension $0$ for 4-dimensional complex Zinbiel algebras (via $A_4^9(0)$). -/
theorem corollary_4_7_dim4_attains_zero :
    ∃ Z : ZinbielAlgebra ℂ (Fin 4 → ℂ), Module.finrank ℂ (innerAdSubmodule Z) = 0 :=
  ⟨A4_9 0, finrank_innerAdSubmodule_A4_9_zero⟩

/-- Attainment of dimension $2$ for 4-dimensional complex Zinbiel algebras (via $A_4^3$). -/
theorem corollary_4_7_dim4_attains_two :
    ∃ Z : ZinbielAlgebra ℂ (Fin 4 → ℂ), Module.finrank ℂ (innerAdSubmodule Z) = 2 :=
  ⟨A4_3, finrank_innerAdSubmodule_A4_3⟩

/-- Attainment of dimension $3$ for 4-dimensional complex Zinbiel algebras (via $A_4^1$). -/
theorem corollary_4_7_dim4_attains_three :
    ∃ Z : ZinbielAlgebra ℂ (Fin 4 → ℂ), Module.finrank ℂ (innerAdSubmodule Z) = 3 :=
  ⟨A4_1, finrank_innerAdSubmodule_A4_1⟩

/-- Every 2-dimensional complex Zinbiel algebra has
$\dim_{\mathbb{C}} (\mathrm{Inn}(Z) \cap \mathrm{Der}(Z)) = 0$. -/
theorem corollary_4_7_der_dim2 (Z : ZinbielAlgebra ℂ A) (hdim : Module.finrank ℂ A = 2) :
    Module.finrank ℂ
      (innerAdSubmodule Z ⊓ derivationSubmodule Z : Submodule ℂ (Module.End ℂ A)) = 0 := by
  have hle :
      Module.finrank ℂ
        (innerAdSubmodule Z ⊓ derivationSubmodule Z : Submodule ℂ (Module.End ℂ A)) ≤
      Module.finrank ℂ (innerAdSubmodule Z) :=
    Submodule.finrank_mono inf_le_left
  have h0 := corollary_4_7_dim2 Z hdim
  omega

/-- Every 3-dimensional complex Zinbiel algebra satisfies
$\dim_{\mathbb{C}} (\mathrm{Inn}(Z) \cap \mathrm{Der}(Z)) \le 2$. -/
theorem corollary_4_7_der_dim3 (Z : ZinbielAlgebra ℂ A) (hdim : Module.finrank ℂ A = 3) :
    Module.finrank ℂ
      (innerAdSubmodule Z ⊓ derivationSubmodule Z : Submodule ℂ (Module.End ℂ A)) ≤ 2 := by
  have hle :
      Module.finrank ℂ
        (innerAdSubmodule Z ⊓ derivationSubmodule Z : Submodule ℂ (Module.End ℂ A)) ≤
      Module.finrank ℂ (innerAdSubmodule Z) :=
    Submodule.finrank_mono inf_le_left
  have h2 := corollary_4_7_dim3 Z hdim
  omega

/-- Every 4-dimensional complex Zinbiel algebra satisfies
$\dim_{\mathbb{C}} (\mathrm{Inn}(Z) \cap \mathrm{Der}(Z)) \le 3$. -/
theorem corollary_4_7_der_dim4 (Z : ZinbielAlgebra ℂ A) (hdim : Module.finrank ℂ A = 4) :
    Module.finrank ℂ
      (innerAdSubmodule Z ⊓ derivationSubmodule Z : Submodule ℂ (Module.End ℂ A)) ≤ 3 := by
  have hle :
      Module.finrank ℂ
        (innerAdSubmodule Z ⊓ derivationSubmodule Z : Submodule ℂ (Module.End ℂ A)) ≤
      Module.finrank ℂ (innerAdSubmodule Z) :=
    Submodule.finrank_mono inf_le_left
  have h3 := corollary_4_7_dim4 Z hdim
  omega

end Corollary47

end Papers.arxiv_2412_20599
