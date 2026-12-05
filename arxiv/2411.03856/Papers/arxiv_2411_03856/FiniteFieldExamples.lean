module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Flaut, Andreea Baias, "Remarks
   regarding some special matrices", arXiv:2411.03856, https://arxiv.org/abs/2411.03856v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03856.OctonionRepresentations
public import Mathlib.Data.ZMod.Basic

/-!
# Finite-Field $k$-Potent Matrix Examples (Example 6)

This module formalizes Example 6 of Cristina Flaut and Andreea Baias,
*Remarks regarding some special matrices*, `arXiv:2411.03856v1`, Section 2 (`main.tex:420-480`):

* **Example 6 i)** (`main.tex:420-444`): the $5$-potent quaternion $x = 2 + 3 i + j + 3 k$ in
  $\mathbb{H}_{\mathbb{Z}_5}$ and its $5$-potent $4 \times 4$ matrix representations $\varphi(x)$
  and $\rho(x)$, together with `example6_i_norm_x_eq_three` showing $\mathbf{n}(x) = 3 \neq 1$ in
  $\mathbb{Z}_5$ (whereas $\mathbf{n}(\gamma) = 1$ and $\mathbf{n}(x)^4 = 1$).
* **Example 6 ii)** (`main.tex:446-480`): the $13$-potent octonion
  $x = 3 + 2 f_1 + f_2 + f_3 + f_4 + f_5 + f_6 + f_7$ in $\mathbb{O}_{\mathbb{Z}_{13}}$ and its
  $13$-potent $8 \times 8$ matrix representations $\Phi(x)$ and $\Psi(x)$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_03856

open Matrix PaperLib.CayleyDickson
open scoped Quaternion

/-! ### Example 6 i): $5$-potent quaternion over $\mathbb{Z}_5$ (`main.tex:420-444`) -/

section Example6i

/-- The element $\gamma = i + 2 j + k \in \mathbb{H}_{\mathbb{Z}_5} = \mathbb{H}(-1,-1)$ over
$\mathbb{Z}_5$ in Example 6 i) (`main.tex:423`). -/
def example6_i_gamma : ℍ[ZMod 5,(-1 : ZMod 5),0,(-1 : ZMod 5)] :=
  ⟨0, 1, 2, 1⟩

/-- The $5$-potent quaternion $x = 2 + 3 i + j + 3 k \in \mathbb{H}_{\mathbb{Z}_5}$ over
$\mathbb{Z}_5$ in Example 6 i) (`main.tex:422`). -/
def example6_i_x : ℍ[ZMod 5,(-1 : ZMod 5),0,(-1 : ZMod 5)] :=
  ⟨2, 3, 1, 3⟩

/-- In Example 6 i) (`main.tex:423-424`), the text states $\mathbf{n}_x = 1$ alongside
$\gamma = i + 2j + k$ and $\gamma^2 = -1$. In fact, over $\mathbb{Z}_5$,
$\mathbf{n}(x) = 2^2 + 3^2 + 1^2 + 3^2 = 23 = 3 \neq 1$ (while $\mathbf{n}(\gamma) = 1$ and
$\mathbf{n}(x)^4 = 3^4 = 1$). -/
theorem example6_i_norm_x_eq_three :
    quatNorm (-1 : ZMod 5) (-1 : ZMod 5) example6_i_x = 3 ∧
    quatNorm (-1 : ZMod 5) (-1 : ZMod 5) example6_i_x ≠ 1 ∧
    quatNorm (-1 : ZMod 5) (-1 : ZMod 5) example6_i_x ^ 4 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [quatNorm_apply]; dsimp [example6_i_x]; decide)

/-- All valid claims of Example 6 i) (`main.tex:420-444`):
$\gamma^2 = -1$, $\mathbf{n}(\gamma) = 1$, $x = 2 + 3\gamma$, $x^2 = 2\gamma$, $x^4 = 1$,
$x^5 = x$, $x$ is $5$-potent, explicit $4 \times 4$ matrices $\varphi(x)$ and $\rho(x)$,
$\varphi(x)^4 = \rho(x)^4 = I_4$, and $5$-potency of $\varphi(x)$ and $\rho(x)$. -/
theorem example6_i_claims :
    example6_i_gamma ^ 2 = -1 ∧
    quatNorm (-1 : ZMod 5) (-1 : ZMod 5) example6_i_gamma = 1 ∧
    example6_i_x = (2 : ZMod 5) • 1 + (3 : ZMod 5) • example6_i_gamma ∧
    example6_i_x ^ 2 = (2 : ZMod 5) • example6_i_gamma ∧
    example6_i_x ^ 4 = 1 ∧
    example6_i_x ^ 5 = example6_i_x ∧
    IsKPotent example6_i_x 5 ∧
    quatLeftRepr (-1 : ZMod 5) (-1 : ZMod 5) example6_i_x =
      Matrix.of ![![2, -3, -1, -3], ![3, 2, -3, 1], ![1, 3, 2, -3], ![3, -1, 3, 2]] ∧
    quatRightRepr (-1 : ZMod 5) (-1 : ZMod 5) example6_i_x =
      Matrix.of ![![2, -3, -1, -3], ![3, 2, 3, -1], ![1, -3, 2, 3], ![3, 1, -3, 2]] ∧
    quatLeftRepr (-1 : ZMod 5) (-1 : ZMod 5) example6_i_x ^ 4 = 1 ∧
    quatRightRepr (-1 : ZMod 5) (-1 : ZMod 5) example6_i_x ^ 4 = 1 ∧
    IsKPotent (quatLeftRepr (-1 : ZMod 5) (-1 : ZMod 5) example6_i_x) 5 ∧
    IsKPotent (quatRightRepr (-1 : ZMod 5) (-1 : ZMod 5) example6_i_x) 5 := by
  have hx4 : example6_i_x ^ 4 = 1 := by
    dsimp [example6_i_x]
    ext <;> decide
  have hx5 : IsKPotent example6_i_x 5 := by
    rw [isKPotent_iff]
    refine ⟨by decide, ?_, ?_⟩
    · simp only [unitalMulPow_succ, rightMulPow_succ, rightMulPow_zero, example6_i_x]
      ext <;> decide
    · intro m hm1 hm5 hEq
      have hre : (unitalMulPow example6_i_x m).re = example6_i_x.re :=
        congrArg QuaternionAlgebra.re hEq
      have hm : m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl <;>
        (simp only [unitalMulPow_succ, rightMulPow_succ, rightMulPow_zero, example6_i_x] at hre
         revert hre
         decide)
  refine ⟨?_, ?_, ?_, ?_, hx4, ?_, hx5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [example6_i_gamma]; ext <;> decide
  · rw [quatNorm_apply]; dsimp [example6_i_gamma]; decide
  · dsimp [example6_i_x, example6_i_gamma]; ext <;> decide
  · dsimp [example6_i_x, example6_i_gamma]; ext <;> decide
  · dsimp [example6_i_x]; ext <;> decide
  · rw [quatLeftRepr_def]; dsimp [example6_i_x]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  · rw [quatRightRepr_def]; dsimp [example6_i_x]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  · rw [← quatLeftRepr_pow, hx4, quatLeftRepr_one]
  · rw [← quatRightRepr_pow, hx4, quatRightRepr_one]
  · exact (isKPotent_quatLeftRepr_iff (-1 : ZMod 5) (-1 : ZMod 5) example6_i_x 5).mpr hx5
  · exact (isKPotent_quatRightRepr_iff (-1 : ZMod 5) (-1 : ZMod 5) example6_i_x 5).mpr hx5

end Example6i

/-! ### Example 6 ii): $13$-potent octonion over $\mathbb{Z}_{13}$ (`main.tex:446-480`) -/

section Example6ii

/-- The $13$-potent octonion
$x = 3 + 2 f_1 + f_2 + f_3 + f_4 + f_5 + f_6 + f_7 \in \mathbb{O}_{\mathbb{Z}_{13}}$ over
$\mathbb{Z}_{13}$ in Example 6 ii) (`main.tex:446-449`). -/
def example6_ii_x : GenOctonion (ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13) :=
  ⟨⟨3, 2, 1, 1⟩, ⟨1, 1, 1, 1⟩⟩

private def ex6Coeffs : ℕ → ZMod 13 × ZMod 13
  | 0 => (0, 1)
  | m + 1 =>
    let p := ex6Coeffs m
    (6 * p.1 + p.2, -(6 * p.1))

private theorem oct_mul_self_eq_trace_smul_sub_norm_ex6
    (x : GenOctonion (ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13)) :
    x * x = octTrace (-1) (-1) (-1) x • x -
      octNorm (-1) (-1) (-1) x • (1 : GenOctonion (ZMod 13) (-1) (-1) (-1)) := by
  have h := (oct_sq_sub_trace_smul_add_norm (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13) x).2
  calc
    x * x = (x * x - octTrace (-1) (-1) (-1) x • x +
        octNorm (-1) (-1) (-1) x • (1 : GenOctonion (ZMod 13) (-1) (-1) (-1))) +
        (octTrace (-1) (-1) (-1) x • x -
          octNorm (-1) (-1) (-1) x • (1 : GenOctonion (ZMod 13) (-1) (-1) (-1))) := by abel
    _ = octTrace (-1) (-1) (-1) x • x -
        octNorm (-1) (-1) (-1) x • (1 : GenOctonion (ZMod 13) (-1) (-1) (-1)) := by
      rw [h, zero_add]

private theorem unitalMulPow_succ_left_ex6
    (x : GenOctonion (ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13)) (m : ℕ) :
    unitalMulPow x (m + 1) = x * unitalMulPow x m := by
  cases m with
  | zero => simp
  | succ k => simp

private theorem unitalMulPow_example6_ii_x (m : ℕ) :
    unitalMulPow example6_ii_x m =
      (ex6Coeffs m).1 • example6_ii_x +
        (ex6Coeffs m).2 • (1 : GenOctonion (ZMod 13) (-1) (-1) (-1)) := by
  induction m with
  | zero =>
    simp [ex6Coeffs]
  | succ m ih =>
    have ht : octTrace (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13) example6_ii_x = 6 := by
      rw [octTrace_apply]; dsimp [example6_ii_x]; decide
    have hn : octNorm (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13) example6_ii_x = 6 := by
      rw [octNorm_eq_coords]; dsimp [example6_ii_x]; decide
    dsimp [ex6Coeffs]
    rw [unitalMulPow_succ_left_ex6, ih, mul_add, mul_smul_comm, mul_smul_comm, mul_one,
      oct_mul_self_eq_trace_smul_sub_norm_ex6, ht, hn, smul_sub, smul_smul, smul_smul,
      add_smul, neg_smul, mul_comm 6 (ex6Coeffs m).1]
    abel

/-- All claims of Example 6 ii) (`main.tex:446-480`):
$x$ is $13$-potent in $\mathbb{O}_{\mathbb{Z}_{13}}$, explicit $8 \times 8$ matrices $\Phi(x)$ and
$\Psi(x)$ matching `main.tex:450-478`, and $13$-potency of $\Phi(x)$ and $\Psi(x)$. -/
theorem example6_ii_claims :
    octTrace (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13) example6_ii_x = 6 ∧
    octNorm (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13) example6_ii_x = 6 ∧
    IsKPotent example6_ii_x 13 ∧
    octLeftRepr (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13) example6_ii_x =
      Matrix.of
        ![![3, -2, -1, -1, -1, -1, -1, -1],
          ![2, 3, -1, 1, -1, 1, 1, -1],
          ![1, 1, 3, -2, -1, -1, 1, 1],
          ![1, -1, 2, 3, -1, 1, -1, 1],
          ![1, 1, 1, 1, 3, -2, -1, -1],
          ![1, -1, 1, -1, 2, 3, 1, -1],
          ![1, -1, -1, 1, 1, -1, 3, 2],
          ![1, 1, -1, -1, 1, 1, -2, 3]] ∧
    octRightRepr (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13) example6_ii_x =
      Matrix.of
        ![![3, -2, -1, -1, -1, -1, -1, -1],
          ![2, 3, 1, -1, 1, -1, -1, 1],
          ![1, -1, 3, 2, 1, 1, -1, -1],
          ![1, 1, -2, 3, 1, -1, 1, -1],
          ![1, -1, -1, -1, 3, 2, 1, 1],
          ![1, 1, -1, 1, -2, 3, -1, 1],
          ![1, 1, 1, -1, -1, 1, 3, -2],
          ![1, -1, 1, 1, -1, -1, 2, 3]] ∧
    IsKPotent (octLeftRepr (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13) example6_ii_x) 13 ∧
    IsKPotent (octRightRepr (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13) example6_ii_x) 13 := by
  have hx13 : IsKPotent example6_ii_x 13 := by
    rw [isKPotent_iff]
    refine ⟨by decide, ?_, ?_⟩
    · rw [unitalMulPow_example6_ii_x 13]
      have h13 : ex6Coeffs 13 = (1, 0) := by decide
      rw [h13]
      simp
    · intro m hm1 hm13 hEq
      have hPair :
          ((unitalMulPow example6_ii_x m).fst.re, (unitalMulPow example6_ii_x m).fst.imI) =
            (example6_ii_x.fst.re, example6_ii_x.fst.imI) := by
        rw [hEq]
      rw [unitalMulPow_example6_ii_x m] at hPair
      dsimp [example6_ii_x] at hPair
      have hm :
          m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
            m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (revert hPair; decide)
  refine ⟨?_, ?_, hx13, ?_, ?_, ?_, ?_⟩
  · rw [octTrace_apply]; dsimp [example6_ii_x]; decide
  · rw [octNorm_eq_coords]; dsimp [example6_ii_x]; decide
  · rw [octLeftRepr_def]; dsimp [example6_ii_x]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  · rw [octRightRepr_def]; dsimp [example6_ii_x]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  · exact
      (isKPotent_octLeftRepr_iff (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13)
        example6_ii_x 13).mpr hx13
  · exact
      (isKPotent_octRightRepr_iff (-1 : ZMod 13) (-1 : ZMod 13) (-1 : ZMod 13)
        example6_ii_x 13).mpr hx13

end Example6ii

end Papers.arxiv_2411_03856
