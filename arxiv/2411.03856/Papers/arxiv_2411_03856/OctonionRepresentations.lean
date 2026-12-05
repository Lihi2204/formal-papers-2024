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

public import Papers.arxiv_2411_03856.MatrixRepresentations

/-!
# Octonion Matrix Representations, Power Homomorphisms, and $k$-Potency Preservation

This module formalizes Proposition 2 (`main.tex:358-384`), Proposition 1 v) for $\Phi$ and $\Psi$
(`main.tex:353-355`), Proposition 3 (`main.tex:386-399`), and Remark 5 (`main.tex:414-418`) of
Cristina Flaut and Andreea Baias, *Remarks regarding some special matrices*, `arXiv:2411.03856v1`,
Section 2.

All proofs use only standard Lean axioms.

## Main results

* **Proposition 2 and Proposition 1 v) for $\Phi, \Psi$ (`main.tex:353-384`)**:
  - i) Additivity (`octLeftRepr_add`, `octRightRepr_add`).
  - ii) Square compatibility (`octLeftRepr_sq`, `octRightRepr_sq`).
  - iii) Moufang symmetric product compatibility (`octLeftRepr_mul_self_right`,
    `octRightRepr_mul_self_right`).
  - iv) Scalar homogeneity and unitality (`octLeftRepr_smul`, `octRightRepr_smul`,
    `octLeftRepr_one`, `octRightRepr_one`).
  - v) Conjugation transpose on $\mathbb{O}_K = \mathbb{O}(-1,-1,-1)$ (`octLeftRepr_star_neg_one`,
    `octRightRepr_star_neg_one`), general metric-adjoint identity
    $G_8 \varepsilon(\overline{x}) = \varepsilon(x)^T G_8$ (`octMetricDiag_mul_octLeftRepr_star`,
    `octMetricDiag_mul_octRightRepr_star`), two-sided norm-multiple identities
    (`octLeftRepr_mul_star`, `octLeftRepr_star_mul`, `octRightRepr_mul_star`,
    `octRightRepr_star_mul`), and matrix-inverse identities (`octLeftRepr_mul_inv_norm_smul_star`,
    `octRightRepr_mul_inv_norm_smul_star`, `octLeftRepr_inv`, `octRightRepr_inv`).
  - vi) Injectivity (`octLeftRepr_inj`, `octRightRepr_inj`).
* **Proposition 3 (`main.tex:386-399`)**:
  - Power homomorphisms $\Phi(x^n) = \Phi(x)^n$ (`octLeftRepr_unitalMulPow`) and
    $\Psi(x^n) = \Psi(x)^n$ (`octRightRepr_unitalMulPow`) for all $n \in \mathbb{N}$.
* **Remark 5 (`main.tex:414-418`)**:
  - Exact equivalences of $k$-potency and nilpotency index between $x$ and $\varepsilon(x)$ for
    all $\varepsilon \in \{\varphi, \rho, \Phi, \Psi\}$.
-/

public section

namespace Papers.arxiv_2411_03856

open Matrix PaperLib.CayleyDickson
open scoped Quaternion

/-! ### 1. Proposition 2: Octonion representations $\Phi$ and $\Psi$ (`main.tex:353-384`) -/

section Proposition2

variable {K : Type*} [CommRing K] (a b c : K)

private theorem vec8_0 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (0 : Fin 8) = v0 := rfl
private theorem vec8_1 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (1 : Fin 8) = v1 := rfl
private theorem vec8_2 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (2 : Fin 8) = v2 := rfl
private theorem vec8_3 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (3 : Fin 8) = v3 := rfl
private theorem vec8_4 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (4 : Fin 8) = v4 := rfl
private theorem vec8_5 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (5 : Fin 8) = v5 := rfl
private theorem vec8_6 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (6 : Fin 8) = v6 := rfl
private theorem vec8_7 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (7 : Fin 8) = v7 := rfl

private theorem matrix8_eq_of_mulVec_octCoordEquiv
    {M N : Matrix (Fin 8) (Fin 8) K}
    (h : ∀ y : GenOctonion K a b c,
      M.mulVec (octCoordEquiv a b c y) = N.mulVec (octCoordEquiv a b c y)) :
    M = N := by
  ext i j
  have hj := congrFun (h ((octCoordEquiv a b c).symm (Pi.single j 1))) i
  rw [LinearEquiv.apply_symm_apply] at hj
  simpa [Matrix.mulVec_single] using hj

local instance instIsAlternativeGenOctonion : IsAlternative (GenOctonion K a b c) :=
  (oct_isAlternative_flexible_powerAssociative a b c).1

local instance instIsFlexibleGenOctonion : IsFlexible (GenOctonion K a b c) :=
  (oct_isAlternative_flexible_powerAssociative a b c).2.1

local instance instIsPowerAssociativeGenOctonion : IsPowerAssociative (GenOctonion K a b c) :=
  (oct_isAlternative_flexible_powerAssociative a b c).2.2

/-- Proposition 2 i) for $\Phi$ (`main.tex:364-365`): $\Phi(x + y) = \Phi(x) + \Phi(y)$. -/
theorem octLeftRepr_add (x y : GenOctonion K a b c) :
    octLeftRepr a b c (x + y) = octLeftRepr a b c x + octLeftRepr a b c y := by
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro z
  rw [Matrix.add_mulVec, ← octCoordEquiv_mul_eq_octLeftRepr_mulVec,
    ← octCoordEquiv_mul_eq_octLeftRepr_mulVec, ← octCoordEquiv_mul_eq_octLeftRepr_mulVec,
    add_mul, map_add]

/-- Proposition 2 i) for $\Psi$ (`main.tex:364-365`): $\Psi(x + y) = \Psi(x) + \Psi(y)$. -/
theorem octRightRepr_add (x y : GenOctonion K a b c) :
    octRightRepr a b c (x + y) = octRightRepr a b c x + octRightRepr a b c y := by
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro z
  rw [Matrix.add_mulVec, ← octCoordEquiv_mul_eq_octRightRepr_mulVec,
    ← octCoordEquiv_mul_eq_octRightRepr_mulVec, ← octCoordEquiv_mul_eq_octRightRepr_mulVec,
    mul_add, map_add]

/-- Proposition 2 ii) for $\Phi$ (`main.tex:367`): $\Phi(x^2) = \Phi(x)^2$, proved via left
alternativity $(x x) z = x (x z)$ (`main.tex:380-384`). -/
theorem octLeftRepr_sq (x : GenOctonion K a b c) :
    octLeftRepr a b c (x * x) = octLeftRepr a b c x ^ 2 := by
  rw [sq]
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro z
  rw [← Matrix.mulVec_mulVec, ← octCoordEquiv_mul_eq_octLeftRepr_mulVec,
    ← octCoordEquiv_mul_eq_octLeftRepr_mulVec, ← octCoordEquiv_mul_eq_octLeftRepr_mulVec,
    IsLeftAlternative.left_alt x z]

/-- Proposition 2 ii) for $\Psi$ (`main.tex:367`): $\Psi(x^2) = \Psi(x)^2$, proved via right
alternativity $z (x x) = (z x) x$ (`main.tex:380-384`). -/
theorem octRightRepr_sq (x : GenOctonion K a b c) :
    octRightRepr a b c (x * x) = octRightRepr a b c x ^ 2 := by
  rw [sq]
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro z
  rw [← Matrix.mulVec_mulVec, ← octCoordEquiv_mul_eq_octRightRepr_mulVec,
    ← octCoordEquiv_mul_eq_octRightRepr_mulVec, ← octCoordEquiv_mul_eq_octRightRepr_mulVec,
    IsRightAlternative.right_alt z x]

/-- Proposition 2 iii) for $\Phi$ (`main.tex:369-370`):
$\Phi((x y) x) = \Phi(x) \Phi(y) \Phi(x)$, proved via the left Moufang identity
$x (y (x z)) = ((x y) x) z$ (`main.tex:380-384`). -/
theorem octLeftRepr_mul_self_right (x y : GenOctonion K a b c) :
    octLeftRepr a b c ((x * y) * x) =
      octLeftRepr a b c x * octLeftRepr a b c y * octLeftRepr a b c x := by
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro z
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← octCoordEquiv_mul_eq_octLeftRepr_mulVec, ← octCoordEquiv_mul_eq_octLeftRepr_mulVec,
    ← octCoordEquiv_mul_eq_octLeftRepr_mulVec, ← octCoordEquiv_mul_eq_octLeftRepr_mulVec,
    moufang_left x y z]

/-- Proposition 2 iii) for $\Psi$ (`main.tex:369-370`):
$\Psi((x y) x) = \Psi(x) \Psi(y) \Psi(x)$, proved via flexibility $(x y) x = x (y x)$ and the right
Moufang identity $((z x) y) x = z (x (y x))$ (`main.tex:380-384`). -/
theorem octRightRepr_mul_self_right (x y : GenOctonion K a b c) :
    octRightRepr a b c ((x * y) * x) =
      octRightRepr a b c x * octRightRepr a b c y * octRightRepr a b c x := by
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro z
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← octCoordEquiv_mul_eq_octRightRepr_mulVec, ← octCoordEquiv_mul_eq_octRightRepr_mulVec,
    ← octCoordEquiv_mul_eq_octRightRepr_mulVec, ← octCoordEquiv_mul_eq_octRightRepr_mulVec,
    IsFlexible.flexible x y, moufang_right x z y]

/-- Proposition 2 iv) for $\Phi$ (`main.tex:372-373`): $\Phi(\alpha x) = \alpha \Phi(x)$. -/
theorem octLeftRepr_smul (α : K) (x : GenOctonion K a b c) :
    octLeftRepr a b c (α • x) = α • octLeftRepr a b c x := by
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro z
  rw [Matrix.smul_mulVec, ← octCoordEquiv_mul_eq_octLeftRepr_mulVec,
    ← octCoordEquiv_mul_eq_octLeftRepr_mulVec, smul_mul_assoc, map_smul]

/-- Proposition 2 iv) for $\Psi$ (`main.tex:372-373`): $\Psi(\alpha x) = \alpha \Psi(x)$. -/
theorem octRightRepr_smul (α : K) (x : GenOctonion K a b c) :
    octRightRepr a b c (α • x) = α • octRightRepr a b c x := by
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro z
  rw [Matrix.smul_mulVec, ← octCoordEquiv_mul_eq_octRightRepr_mulVec,
    ← octCoordEquiv_mul_eq_octRightRepr_mulVec, mul_smul_comm, map_smul]

/-- Proposition 2 iv) unitality for $\Phi$ (`main.tex:372-373`): $\Phi(1) = I_8$. -/
@[simp] theorem octLeftRepr_one :
    octLeftRepr a b c (1 : GenOctonion K a b c) = 1 := by
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro z
  rw [Matrix.one_mulVec, ← octCoordEquiv_mul_eq_octLeftRepr_mulVec, one_mul]

/-- Proposition 2 iv) unitality for $\Psi$ (`main.tex:372-373`): $\Psi(1) = I_8$. -/
@[simp] theorem octRightRepr_one :
    octRightRepr a b c (1 : GenOctonion K a b c) = 1 := by
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro z
  rw [Matrix.one_mulVec, ← octCoordEquiv_mul_eq_octRightRepr_mulVec, mul_one]

@[simp] theorem octLeftRepr_zero :
    octLeftRepr a b c (0 : GenOctonion K a b c) = 0 := by
  simpa using octLeftRepr_smul a b c (0 : K) (0 : GenOctonion K a b c)

@[simp] theorem octRightRepr_zero :
    octRightRepr a b c (0 : GenOctonion K a b c) = 0 := by
  simpa using octRightRepr_smul a b c (0 : K) (0 : GenOctonion K a b c)

/-- Proposition 2 v) for $\Phi$ on $\mathbb{O}_K = \mathbb{O}(-1,-1,-1)$ (`main.tex:375`):
$\Phi(\overline{x}) = \Phi(x)^T$. -/
theorem octLeftRepr_star_neg_one (x : GenOctonion K (-1 : K) (-1 : K) (-1 : K)) :
    octLeftRepr (-1 : K) (-1 : K) (-1 : K) (star x) =
      (octLeftRepr (-1 : K) (-1 : K) (-1 : K) x).transpose := by
  rw [octLeftRepr_def, octLeftRepr_def]
  ext i j
  (fin_cases i <;> fin_cases j <;>
    dsimp [Matrix.transpose_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
      vec8_7]) <;>
    ring

/-- Proposition 2 v) for $\Psi$ on $\mathbb{O}_K = \mathbb{O}(-1,-1,-1)$ (`main.tex:375`):
$\Psi(\overline{x}) = \Psi(x)^T$. -/
theorem octRightRepr_star_neg_one (x : GenOctonion K (-1 : K) (-1 : K) (-1 : K)) :
    octRightRepr (-1 : K) (-1 : K) (-1 : K) (star x) =
      (octRightRepr (-1 : K) (-1 : K) (-1 : K) x).transpose := by
  rw [octRightRepr_def, octRightRepr_def]
  ext i j
  (fin_cases i <;> fin_cases j <;>
    dsimp [Matrix.transpose_apply, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
      vec8_7]) <;>
    ring

/-- Norm-gram diagonal matrix
$G_8 = \mathrm{diag}(1, -a, -b, ab, -c, ac, bc, -abc) \in \mathcal{M}_8(K)$ for $\mathbb{O}(a,b,c)$.
-/
def octMetricDiag : Matrix (Fin 8) (Fin 8) K :=
  Matrix.diagonal ![1, -a, -b, a * b, -c, a * c, b * c, -(a * b * c)]

theorem octMetricDiag_def :
    octMetricDiag a b c =
      Matrix.diagonal ![(1 : K), -a, -b, a * b, -c, a * c, b * c, -(a * b * c)] := by rfl

/-- Metric-adjoint identity for $\Phi$ on general $\mathbb{O}(a,b,c)$:
$G_8 \Phi(\overline{x}) = \Phi(x)^T G_8$. -/
theorem octMetricDiag_mul_octLeftRepr_star (x : GenOctonion K a b c) :
    octMetricDiag a b c * octLeftRepr a b c (star x) =
      (octLeftRepr a b c x).transpose * octMetricDiag a b c := by
  rw [octMetricDiag_def, octLeftRepr_def, octLeftRepr_def]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
  (fin_cases i <;> fin_cases j <;>
    dsimp [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]) <;>
    ring

/-- Metric-adjoint identity for $\Psi$ on general $\mathbb{O}(a,b,c)$:
$G_8 \Psi(\overline{x}) = \Psi(x)^T G_8$. -/
theorem octMetricDiag_mul_octRightRepr_star (x : GenOctonion K a b c) :
    octMetricDiag a b c * octRightRepr a b c (star x) =
      (octRightRepr a b c x).transpose * octMetricDiag a b c := by
  rw [octMetricDiag_def, octRightRepr_def, octRightRepr_def]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
  (fin_cases i <;> fin_cases j <;>
    dsimp [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]) <;>
    ring

private theorem oct_star_eq_trace_smul_sub (x : GenOctonion K a b c) :
    star x = octTrace a b c x • (1 : GenOctonion K a b c) - x := by
  have h := (oct_add_and_mul_star a b c x).1
  calc
    star x = (x + star x) - x := by abel
    _ = octTrace a b c x • (1 : GenOctonion K a b c) - x := by rw [h]

private theorem oct_mul_self_eq_trace_smul_sub_norm (x : GenOctonion K a b c) :
    x * x = octTrace a b c x • x - octNorm a b c x • (1 : GenOctonion K a b c) := by
  have h := (oct_sq_sub_trace_smul_add_norm a b c x).2
  calc
    x * x = (x * x - octTrace a b c x • x + octNorm a b c x • (1 : GenOctonion K a b c)) +
        (octTrace a b c x • x - octNorm a b c x • (1 : GenOctonion K a b c)) := by abel
    _ = octTrace a b c x • x - octNorm a b c x • (1 : GenOctonion K a b c) := by
      rw [h, zero_add]

/-- Norm-multiple conjugate identity for $\Phi$ on general $\mathbb{O}(a,b,c)$ (`main.tex:353-355`,
`main.tex:375`): $\Phi(x) \Phi(\overline{x}) = \mathbf{n}(x) I_8$. -/
theorem octLeftRepr_mul_star (x : GenOctonion K a b c) :
    octLeftRepr a b c x * octLeftRepr a b c (star x) =
      octNorm a b c x • (1 : Matrix (Fin 8) (Fin 8) K) := by
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro y
  rw [← Matrix.mulVec_mulVec, ← octCoordEquiv_mul_eq_octLeftRepr_mulVec,
    ← octCoordEquiv_mul_eq_octLeftRepr_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← map_smul]
  congr 1
  rw [oct_star_eq_trace_smul_sub, sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm,
    ← IsLeftAlternative.left_alt x y, oct_mul_self_eq_trace_smul_sub_norm, sub_mul,
    smul_mul_assoc, smul_mul_assoc, one_mul, sub_sub_cancel]

/-- Reverse norm-multiple conjugate identity for $\Phi$:
$\Phi(\overline{x}) \Phi(x) = \mathbf{n}(x) I_8$ (`main.tex:353-355`). -/
theorem octLeftRepr_star_mul (x : GenOctonion K a b c) :
    octLeftRepr a b c (star x) * octLeftRepr a b c x =
      octNorm a b c x • (1 : Matrix (Fin 8) (Fin 8) K) := by
  have h := octLeftRepr_mul_star a b c (star x)
  rw [star_star] at h
  have hn : octNorm a b c (star x) = octNorm a b c x := by
    simp [octNorm_eq_coords]
  rwa [hn] at h

/-- Norm-multiple conjugate identity for $\Psi$ on general $\mathbb{O}(a,b,c)$ (`main.tex:353-355`,
`main.tex:375`): $\Psi(x) \Psi(\overline{x}) = \mathbf{n}(x) I_8$. -/
theorem octRightRepr_mul_star (x : GenOctonion K a b c) :
    octRightRepr a b c x * octRightRepr a b c (star x) =
      octNorm a b c x • (1 : Matrix (Fin 8) (Fin 8) K) := by
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro y
  rw [← Matrix.mulVec_mulVec, ← octCoordEquiv_mul_eq_octRightRepr_mulVec,
    ← octCoordEquiv_mul_eq_octRightRepr_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← map_smul]
  congr 1
  rw [oct_star_eq_trace_smul_sub, mul_sub, mul_smul_comm, mul_one, sub_mul, smul_mul_assoc,
    IsRightAlternative.right_alt y x, oct_mul_self_eq_trace_smul_sub_norm, mul_sub,
    mul_smul_comm, mul_smul_comm, mul_one, sub_sub_cancel]

/-- Reverse norm-multiple conjugate identity for $\Psi$:
$\Psi(\overline{x}) \Psi(x) = \mathbf{n}(x) I_8$ (`main.tex:353-355`). -/
theorem octRightRepr_star_mul (x : GenOctonion K a b c) :
    octRightRepr a b c (star x) * octRightRepr a b c x =
      octNorm a b c x • (1 : Matrix (Fin 8) (Fin 8) K) := by
  have h := octRightRepr_mul_star a b c (star x)
  rw [star_star] at h
  have hn : octNorm a b c (star x) = octNorm a b c x := by
    simp [octNorm_eq_coords]
  rwa [hn] at h

/-- Property v) for $\Phi$ (`main.tex:353-355`): whenever $u \cdot \mathbf{n}(x) = 1$,
$\Phi(u \overline{x})$ is the two-sided inverse of $\Phi(x)$. -/
theorem octLeftRepr_mul_inv_norm_smul_star {x : GenOctonion K a b c} {u : K}
    (hu : u * octNorm a b c x = 1) :
    octLeftRepr a b c x * octLeftRepr a b c (u • star x) = 1 ∧
    octLeftRepr a b c (u • star x) * octLeftRepr a b c x = 1 := by
  refine ⟨?_, ?_⟩
  · rw [octLeftRepr_smul, mul_smul_comm, octLeftRepr_mul_star, smul_smul, hu, one_smul]
  · rw [octLeftRepr_smul, smul_mul_assoc, octLeftRepr_star_mul, smul_smul, hu, one_smul]

/-- Property v) for $\Psi$ (`main.tex:353-355`): whenever $u \cdot \mathbf{n}(x) = 1$,
$\Psi(u \overline{x})$ is the two-sided inverse of $\Psi(x)$. -/
theorem octRightRepr_mul_inv_norm_smul_star {x : GenOctonion K a b c} {u : K}
    (hu : u * octNorm a b c x = 1) :
    octRightRepr a b c x * octRightRepr a b c (u • star x) = 1 ∧
    octRightRepr a b c (u • star x) * octRightRepr a b c x = 1 := by
  refine ⟨?_, ?_⟩
  · rw [octRightRepr_smul, mul_smul_comm, octRightRepr_mul_star, smul_smul, hu, one_smul]
  · rw [octRightRepr_smul, smul_mul_assoc, octRightRepr_star_mul, smul_smul, hu, one_smul]

/-- Property v) matrix-inverse form for $\Phi$ over an arbitrary field $F$ (`main.tex:353-355`):
whenever $\mathbf{n}(x) \neq 0$, $\Phi(\mathbf{n}(x)^{-1} \overline{x}) = \Phi(x)^{-1}$. -/
theorem octLeftRepr_inv {F : Type*} [Field F] (a b c : F) {x : GenOctonion F a b c}
    (hx : octNorm a b c x ≠ 0) :
    octLeftRepr a b c ((octNorm a b c x)⁻¹ • star x) = (octLeftRepr a b c x)⁻¹ :=
  (Matrix.inv_eq_right_inv
    (octLeftRepr_mul_inv_norm_smul_star a b c (inv_mul_cancel₀ hx)).1).symm

/-- Property v) matrix-inverse form for $\Psi$ over an arbitrary field $F$ (`main.tex:353-355`):
whenever $\mathbf{n}(x) \neq 0$, $\Psi(\mathbf{n}(x)^{-1} \overline{x}) = \Psi(x)^{-1}$. -/
theorem octRightRepr_inv {F : Type*} [Field F] (a b c : F) {x : GenOctonion F a b c}
    (hx : octNorm a b c x ≠ 0) :
    octRightRepr a b c ((octNorm a b c x)⁻¹ • star x) = (octRightRepr a b c x)⁻¹ :=
  (Matrix.inv_eq_right_inv
    (octRightRepr_mul_inv_norm_smul_star a b c (inv_mul_cancel₀ hx)).1).symm

/-- Proposition 2 vi) for $\Phi$ (`main.tex:377-378`):
$\Phi(x) = \Phi(y) \iff x = y$. -/
theorem octLeftRepr_inj {x y : GenOctonion K a b c} :
    octLeftRepr a b c x = octLeftRepr a b c y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  apply (octCoordEquiv a b c).injective
  have h1 := congrArg (fun M ↦ M.mulVec (octCoordEquiv a b c 1)) h
  simpa only [← octCoordEquiv_mul_eq_octLeftRepr_mulVec, mul_one] using h1

/-- Proposition 2 vi) for $\Psi$ (`main.tex:377-378`):
$\Psi(x) = \Psi(y) \iff x = y$. -/
theorem octRightRepr_inj {x y : GenOctonion K a b c} :
    octRightRepr a b c x = octRightRepr a b c y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  apply (octCoordEquiv a b c).injective
  have h1 := congrArg (fun M ↦ M.mulVec (octCoordEquiv a b c 1)) h
  simpa only [← octCoordEquiv_mul_eq_octRightRepr_mulVec, one_mul] using h1

end Proposition2

/-! ### 2. Proposition 3: Power homomorphisms $\Phi(x^n) = \Phi(x)^n$ and $\Psi(x^n) = \Psi(x)^n$
(`main.tex:386-399`) -/

section Proposition3

variable {K : Type*} [CommRing K] (a b c : K)

local instance instIsAlternativeGenOctonionProp3 : IsAlternative (GenOctonion K a b c) :=
  (oct_isAlternative_flexible_powerAssociative a b c).1

private theorem unitalMulPow_succ_eq_mul_left (x : GenOctonion K a b c) (m : ℕ) :
    unitalMulPow x (m + 1) = x * unitalMulPow x m := by
  cases m with
  | zero => simp
  | succ k => simp

private theorem exists_linear_comb_unitalMulPow (x : GenOctonion K a b c) (m : ℕ) :
    ∃ α β : K, unitalMulPow x m = α • x + β • (1 : GenOctonion K a b c) := by
  induction m with
  | zero =>
    refine ⟨0, 1, ?_⟩
    simp
  | succ m ih =>
    rcases ih with ⟨α, β, hm⟩
    refine ⟨α * octTrace a b c x + β, -(α * octNorm a b c x), ?_⟩
    rw [unitalMulPow_succ_eq_mul_left, hm, mul_add, mul_smul_comm, mul_smul_comm, mul_one,
      oct_mul_self_eq_trace_smul_sub_norm, smul_sub, smul_smul, smul_smul, add_smul, neg_smul]
    abel

private theorem unitalMulPow_succ_mul_eq (x y : GenOctonion K a b c) (m : ℕ) :
    unitalMulPow x (m + 1) * y = x * (unitalMulPow x m * y) := by
  rcases exists_linear_comb_unitalMulPow a b c x m with ⟨α, β, hm⟩
  calc
    unitalMulPow x (m + 1) * y = (x * (α • x + β • (1 : GenOctonion K a b c))) * y := by
      rw [unitalMulPow_succ_eq_mul_left, hm]
    _ = α • ((x * x) * y) + β • (x * y) := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, add_mul, smul_mul_assoc,
        smul_mul_assoc]
    _ = α • (x * (x * y)) + β • (x * y) := by
      rw [IsLeftAlternative.left_alt x y]
    _ = x * ((α • x + β • (1 : GenOctonion K a b c)) * y) := by
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_add, mul_smul_comm, mul_smul_comm]
    _ = x * (unitalMulPow x m * y) := by
      rw [← hm]

private theorem mul_unitalMulPow_succ_eq (x y : GenOctonion K a b c) (m : ℕ) :
    y * unitalMulPow x (m + 1) = (y * unitalMulPow x m) * x := by
  rcases exists_linear_comb_unitalMulPow a b c x m with ⟨α, β, hm⟩
  calc
    y * unitalMulPow x (m + 1) = y * (x * (α • x + β • (1 : GenOctonion K a b c))) := by
      rw [unitalMulPow_succ_eq_mul_left, hm]
    _ = α • (y * (x * x)) + β • (y * x) := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, mul_add, mul_smul_comm, mul_smul_comm]
    _ = α • ((y * x) * x) + β • (y * x) := by
      rw [IsRightAlternative.right_alt y x]
    _ = (y * (α • x + β • (1 : GenOctonion K a b c))) * x := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, add_mul, smul_mul_assoc, smul_mul_assoc]
    _ = (y * unitalMulPow x m) * x := by
      rw [← hm]

/-- Proposition 3 for $\Phi$ (`main.tex:386-399`):
$\Phi(x^n) = \Phi(x)^n$ for every $x \in \mathbb{O}(a,b,c)$ and $n \in \mathbb{N}$. -/
theorem octLeftRepr_unitalMulPow (x : GenOctonion K a b c) (n : ℕ) :
    octLeftRepr a b c (unitalMulPow x n) = octLeftRepr a b c x ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← ih]
    apply matrix8_eq_of_mulVec_octCoordEquiv a b c
    intro y
    rw [← Matrix.mulVec_mulVec, ← octCoordEquiv_mul_eq_octLeftRepr_mulVec,
      ← octCoordEquiv_mul_eq_octLeftRepr_mulVec, ← octCoordEquiv_mul_eq_octLeftRepr_mulVec,
      unitalMulPow_succ_mul_eq]

/-- Proposition 3 for $\Psi$ (`main.tex:386-399`):
$\Psi(x^n) = \Psi(x)^n$ for every $x \in \mathbb{O}(a,b,c)$ and $n \in \mathbb{N}$. -/
theorem octRightRepr_unitalMulPow (x : GenOctonion K a b c) (n : ℕ) :
    octRightRepr a b c (unitalMulPow x n) = octRightRepr a b c x ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← ih]
    apply matrix8_eq_of_mulVec_octCoordEquiv a b c
    intro y
    rw [← Matrix.mulVec_mulVec, ← octCoordEquiv_mul_eq_octRightRepr_mulVec,
      ← octCoordEquiv_mul_eq_octRightRepr_mulVec, ← octCoordEquiv_mul_eq_octRightRepr_mulVec,
      mul_unitalMulPow_succ_eq]

end Proposition3

/-! ### 3. Remark 5: $k$-potency and nilpotency preservation under $\varphi, \rho, \Phi, \Psi$
(`main.tex:414-418`) -/

section Remark5

variable {K : Type*} [CommRing K] (a b c : K)

private theorem isKPotent_map_iff {A B : Type*} [Mul A] [One A] [Mul B] [One B]
    (f : A → B) (hpow : ∀ x m, f (unitalMulPow x m) = unitalMulPow (f x) m)
    (hinj : ∀ {x y}, f x = f y ↔ x = y) (x : A) (k : ℕ) :
    IsKPotent (f x) k ↔ IsKPotent x k := by
  simp only [isKPotent_iff, ← hpow, ne_eq, hinj]

private theorem isNilpotentWithIndex_map_iff {A B : Type*}
    [Mul A] [One A] [Zero A] [Mul B] [One B] [Zero B]
    (f : A → B) (hzero : f 0 = 0) (hpow : ∀ x m, f (unitalMulPow x m) = unitalMulPow (f x) m)
    (hinj : ∀ {x y}, f x = f y ↔ x = y) (x : A) (n : ℕ) :
    IsNilpotentWithIndex (f x) n ↔ IsNilpotentWithIndex x n := by
  simp only [isNilpotentWithIndex_iff, ← hpow, ← hzero, ne_eq, hinj]

/-- Remark 5 for $\varphi$ (`main.tex:414-418`): $\varphi(x)$ is $k$-potent if and only if
$x \in \mathbb{H}(a,b)$ is $k$-potent. -/
theorem isKPotent_quatLeftRepr_iff (x : ℍ[K,a,0,b]) (k : ℕ) :
    IsKPotent (quatLeftRepr a b x) k ↔ IsKPotent x k :=
  isKPotent_map_iff (quatLeftRepr a b)
    (fun y m ↦ by rw [unitalMulPow_eq_pow, unitalMulPow_eq_pow, quatLeftRepr_pow])
    (quatLeftRepr_inj a b) x k

/-- Remark 5 for $\rho$ (`main.tex:414-418`): $\rho(x)$ is $k$-potent if and only if
$x \in \mathbb{H}(a,b)$ is $k$-potent. -/
theorem isKPotent_quatRightRepr_iff (x : ℍ[K,a,0,b]) (k : ℕ) :
    IsKPotent (quatRightRepr a b x) k ↔ IsKPotent x k :=
  isKPotent_map_iff (quatRightRepr a b)
    (fun y m ↦ by rw [unitalMulPow_eq_pow, unitalMulPow_eq_pow, quatRightRepr_pow])
    (quatRightRepr_inj a b) x k

/-- Remark 5 for $\Phi$ (`main.tex:414-418`): $\Phi(x)$ is $k$-potent if and only if
$x \in \mathbb{O}(a,b,c)$ is $k$-potent. -/
theorem isKPotent_octLeftRepr_iff (x : GenOctonion K a b c) (k : ℕ) :
    IsKPotent (octLeftRepr a b c x) k ↔ IsKPotent x k :=
  isKPotent_map_iff (octLeftRepr a b c)
    (fun y m ↦ by rw [unitalMulPow_eq_pow, octLeftRepr_unitalMulPow])
    (octLeftRepr_inj a b c) x k

/-- Remark 5 for $\Psi$ (`main.tex:414-418`): $\Psi(x)$ is $k$-potent if and only if
$x \in \mathbb{O}(a,b,c)$ is $k$-potent. -/
theorem isKPotent_octRightRepr_iff (x : GenOctonion K a b c) (k : ℕ) :
    IsKPotent (octRightRepr a b c x) k ↔ IsKPotent x k :=
  isKPotent_map_iff (octRightRepr a b c)
    (fun y m ↦ by rw [unitalMulPow_eq_pow, octRightRepr_unitalMulPow])
    (octRightRepr_inj a b c) x k

/-- Nilpotency-index equivalence for $\varphi$ (`main.tex:405-418`): $\varphi(x)$ is nilpotent of
index $n$ if and only if $x \in \mathbb{H}(a,b)$ is nilpotent of index $n$. -/
theorem isNilpotentWithIndex_quatLeftRepr_iff (x : ℍ[K,a,0,b]) (n : ℕ) :
    IsNilpotentWithIndex (quatLeftRepr a b x) n ↔ IsNilpotentWithIndex x n :=
  isNilpotentWithIndex_map_iff (quatLeftRepr a b) (quatLeftRepr_zero a b)
    (fun y m ↦ by rw [unitalMulPow_eq_pow, unitalMulPow_eq_pow, quatLeftRepr_pow])
    (quatLeftRepr_inj a b) x n

/-- Nilpotency-index equivalence for $\rho$ (`main.tex:405-418`): $\rho(x)$ is nilpotent of index
$n$ if and only if $x \in \mathbb{H}(a,b)$ is nilpotent of index $n$. -/
theorem isNilpotentWithIndex_quatRightRepr_iff (x : ℍ[K,a,0,b]) (n : ℕ) :
    IsNilpotentWithIndex (quatRightRepr a b x) n ↔ IsNilpotentWithIndex x n :=
  isNilpotentWithIndex_map_iff (quatRightRepr a b) (quatRightRepr_zero a b)
    (fun y m ↦ by rw [unitalMulPow_eq_pow, unitalMulPow_eq_pow, quatRightRepr_pow])
    (quatRightRepr_inj a b) x n

/-- Nilpotency-index equivalence for $\Phi$ (`main.tex:405-418`): $\Phi(x)$ is nilpotent of index
$n$ if and only if $x \in \mathbb{O}(a,b,c)$ is nilpotent of index $n$. -/
theorem isNilpotentWithIndex_octLeftRepr_iff (x : GenOctonion K a b c) (n : ℕ) :
    IsNilpotentWithIndex (octLeftRepr a b c x) n ↔ IsNilpotentWithIndex x n :=
  isNilpotentWithIndex_map_iff (octLeftRepr a b c) (octLeftRepr_zero a b c)
    (fun y m ↦ by rw [unitalMulPow_eq_pow, octLeftRepr_unitalMulPow])
    (octLeftRepr_inj a b c) x n

/-- Nilpotency-index equivalence for $\Psi$ (`main.tex:405-418`): $\Psi(x)$ is nilpotent of index
$n$ if and only if $x \in \mathbb{O}(a,b,c)$ is nilpotent of index $n$. -/
theorem isNilpotentWithIndex_octRightRepr_iff (x : GenOctonion K a b c) (n : ℕ) :
    IsNilpotentWithIndex (octRightRepr a b c x) n ↔ IsNilpotentWithIndex x n :=
  isNilpotentWithIndex_map_iff (octRightRepr a b c) (octRightRepr_zero a b c)
    (fun y m ↦ by rw [unitalMulPow_eq_pow, octRightRepr_unitalMulPow])
    (octRightRepr_inj a b c) x n

end Remark5

end Papers.arxiv_2411_03856
