module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avram Sidi, "Analogue of the Cauchy-Schwarz
   inequality for determinants: a simple proof", arXiv:2403.19691 (v1),
   https://arxiv.org/abs/2403.19691. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GramCauchySchwarz

/-!
# Rectangular Unitary Contraction and Hadamard's Inequality

This module formalizes the Euclidean $\ell_2$ norm representation, Hadamard's determinant
inequality for square complex matrices, and the rectangular unitary contraction bound
$|\det(U^* V)| \le 1$ together with its column-span equality characterization, along with
concrete $3 \times 2$ complex rectangular unitary witnesses demonstrating non-vacuity ($n = 2 <
m = 3$), strict contraction, and exact equality.

## Main declarations

* `Papers.arxiv_2403_19691.euclidean_norm_eq_sqrt`: Euclidean $\ell_2$ norm identity
  $\|z\| = \sqrt{\mathrm{Re}(z^* z)}$ for $z \in \mathbb{C}^q$.
* `Papers.arxiv_2403_19691.hadamard_det_le`: Hadamard's determinant inequality
  $|\det H| \le \prod_{j=1}^s \|h_j\|$ in Euclidean column-norm form.
* `Papers.arxiv_2403_19691.hadamard_det_le_sqrt`: Hadamard's determinant inequality in
  $\sqrt{\mathrm{Re}(h_j^* h_j)}$ form.
* `Papers.arxiv_2403_19691.rectUnitary_dim_le`: dimension bound $n \le m$ for any
  rectangular unitary matrix $U \in \mathbb{C}^{m \times n}$ satisfying $U^* U = I_n$.
* `Papers.arxiv_2403_19691.rectUnitary_norm_det_le`: contraction bound $|\det(U^* V)| \le 1$
  for rectangular unitary matrices $U, V \in \mathbb{C}^{m \times n}$.
* `Papers.arxiv_2403_19691.rectUnitary_norm_det_eq_one_iff`: equality criterion
  $|\det(U^* V)| = 1$ if and only if the columns of $U$ and $V$ span the same subspace of
  $\mathbb{C}^m$.
* `Papers.arxiv_2403_19691.lemma_one`: combined statement of the rectangular unitary contraction
  bound and its column-span equality characterization.
* `Papers.arxiv_2403_19691.witnessUnitaryU`,
  `Papers.arxiv_2403_19691.witnessUnitaryVStrict`,
  `Papers.arxiv_2403_19691.witnessUnitaryVEqual`,
  `Papers.arxiv_2403_19691.witnessUnitaryU_conjTranspose_mul_self`,
  `Papers.arxiv_2403_19691.witnessUnitaryVStrict_conjTranspose_mul_self`,
  `Papers.arxiv_2403_19691.witnessUnitaryVEqual_conjTranspose_mul_self`,
  `Papers.arxiv_2403_19691.witnessUnitary_strict_ineq`,
  `Papers.arxiv_2403_19691.witnessUnitary_eq`: concrete $3 \times 2$ complex rectangular unitary
  witnesses for non-vacuity, strict contraction, and equality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.19691v1`):
* Footnote 1 (Euclidean $\ell_2$ norm): `euclidean_norm_eq_sqrt`.
* Footnote 2 (Hadamard's determinant inequality): `hadamard_det_le`, `hadamard_det_le_sqrt`.
* Lemma 1 (Eqs. (1)–(6)): `rectUnitary_dim_le`,
  `rectUnitary_norm_det_le`, `rectUnitary_norm_det_eq_one_iff`, `lemma_one`.
  Note that $U^* U = I_n$ automatically implies $n \le m$, so the formalized statements hold for
  all $m, n \in \mathbb{N}$ without requiring $m > n$ as an extra assumption.
* Concrete $3 \times 2$ witnesses (`n = 2 < m = 3`): `witnessUnitaryU`,
  `witnessUnitaryVStrict`, `witnessUnitaryVEqual`, `witnessUnitaryU_conjTranspose_mul_self`,
  `witnessUnitaryVStrict_conjTranspose_mul_self`, `witnessUnitaryVEqual_conjTranspose_mul_self`,
  `witnessUnitary_strict_ineq`, `witnessUnitary_eq`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2403_19691

/-- The standard Euclidean $\ell_2$ norm of $z \in \mathbb{C}^q$ equals
$\sqrt{\mathrm{Re}(z^* z)}$. -/
theorem euclidean_norm_eq_sqrt {q : ℕ} (z : EuclideanSpace ℂ (Fin q)) :
    ‖z‖ = Real.sqrt (Complex.re (star (WithLp.ofLp z) ⬝ᵥ WithLp.ofLp z)) := by
  have hsq : Complex.re (star (WithLp.ofLp z) ⬝ᵥ WithLp.ofLp z) = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hsq, Real.sqrt_sq (norm_nonneg z)]

/-- **Hadamard's determinant inequality**: for any square complex matrix
$H \in \mathbb{C}^{s \times s}$, $|\det H| \le \prod_{j=1}^s \|h_j\|$, where $h_j$ is the $j$-th
column of $H$ equipped with the Euclidean $\ell_2$ norm. -/
theorem hadamard_det_le {s : ℕ} (H : Matrix (Fin s) (Fin s) ℂ) :
    ‖H.det‖ ≤ ∏ j : Fin s, ‖WithLp.toLp 2 (H.col j)‖ :=
  Matrix.norm_det_le_prod_norm_col H

/-- **Hadamard's determinant inequality (square-root Gram form)**: for any square complex matrix
$H \in \mathbb{C}^{s \times s}$, $|\det H| \le \prod_{j=1}^s \sqrt{\mathrm{Re}(h_j^* h_j)}$. -/
theorem hadamard_det_le_sqrt {s : ℕ} (H : Matrix (Fin s) (Fin s) ℂ) :
    ‖H.det‖ ≤ ∏ j : Fin s, Real.sqrt (Complex.re (star (H.col j) ⬝ᵥ H.col j)) := by
  calc
    ‖H.det‖ ≤ ∏ j : Fin s, ‖WithLp.toLp 2 (H.col j)‖ := hadamard_det_le H
    _ = ∏ j : Fin s, Real.sqrt (Complex.re (star (H.col j) ⬝ᵥ H.col j)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [euclidean_norm_eq_sqrt (WithLp.toLp 2 (H.col j)), WithLp.ofLp_toLp]

/-- Any rectangular unitary matrix $U \in \mathbb{C}^{m \times n}$ satisfying $U^* U = I_n$
necessarily has $n \le m$. -/
theorem rectUnitary_dim_le {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℂ} (hU : Uᴴ * U = 1) :
    n ≤ m := by
  simpa using Matrix.card_le_of_conjTranspose_mul_self hU

/-- **Rectangular unitary contraction bound**: if $U, V \in \mathbb{C}^{m \times n}$ satisfy
$U^* U = I_n$ and $V^* V = I_n$, then $|\det(U^* V)| \le 1$. -/
theorem rectUnitary_norm_det_le {m n : ℕ} {U V : Matrix (Fin m) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ‖(Uᴴ * V).det‖ ≤ 1 :=
  Matrix.norm_det_conjTranspose_mul_le_one hU hV

/-- **Rectangular unitary contraction equality criterion**: for $U, V \in \mathbb{C}^{m \times n}$
satisfying $U^* U = I_n$ and $V^* V = I_n$, $|\det(U^* V)| = 1$ if and only if the columns of $U$
and the columns of $V$ span the same subspace of $\mathbb{C}^m$. -/
theorem rectUnitary_norm_det_eq_one_iff {m n : ℕ} {U V : Matrix (Fin m) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ‖(Uᴴ * V).det‖ = 1 ↔
      Submodule.span ℂ (Set.range U.col) = Submodule.span ℂ (Set.range V.col) :=
  Matrix.norm_det_conjTranspose_mul_eq_one_iff hU hV

/-- Combined rectangular unitary contraction bound and column-span equality characterization for
$U, V \in \mathbb{C}^{m \times n}$ satisfying $U^* U = I_n$ and $V^* V = I_n$. -/
theorem lemma_one {m n : ℕ} (U V : Matrix (Fin m) (Fin n) ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ‖(Uᴴ * V).det‖ ≤ 1 ∧
      (‖(Uᴴ * V).det‖ = 1 ↔
        Submodule.span ℂ (Set.range U.col) = Submodule.span ℂ (Set.range V.col)) :=
  ⟨rectUnitary_norm_det_le hU hV, rectUnitary_norm_det_eq_one_iff hU hV⟩

/-- Concrete $3 \times 2$ rectangular unitary witness $U$ with standard basis columns $e_0, e_1$. -/
def witnessUnitaryU : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then 1 else 0)
    else (if i = 1 then 1 else 0)

/-- Concrete $3 \times 2$ rectangular unitary witness $V_{\mathrm{strict}}$ with standard basis
columns $e_0, e_2$, spanning a different $2$-dimensional subspace of $\mathbb{C}^3$ from
`witnessUnitaryU`. -/
def witnessUnitaryVStrict : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then 1 else 0)
    else (if i = 2 then 1 else 0)

/-- Concrete $3 \times 2$ rectangular unitary witness $V_{\mathrm{eq}}$ with complex orthonormal
columns $[3/5, 4/5, 0]^T$ and $[-(4/5)i, (3/5)i, 0]^T$, spanning the same $2$-dimensional
subspace of $\mathbb{C}^3$ as `witnessUnitaryU`. -/
noncomputable def witnessUnitaryVEqual : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if j = 0 then
      if i = 0 then (3 : ℂ) / 5 else if i = 1 then (4 : ℂ) / 5 else 0
    else
      if i = 0 then -(4 : ℂ) / 5 * Complex.I
      else if i = 1 then (3 : ℂ) / 5 * Complex.I
      else 0

/-- Verification that `witnessUnitaryU` satisfies $U^* U = I_2$. -/
theorem witnessUnitaryU_conjTranspose_mul_self :
    witnessUnitaryUᴴ * witnessUnitaryU = 1 := by
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, witnessUnitaryU]

/-- Verification that `witnessUnitaryVStrict` satisfies $V_{\mathrm{strict}}^* V_{\mathrm{strict}} =
I_2$. -/
theorem witnessUnitaryVStrict_conjTranspose_mul_self :
    witnessUnitaryVStrictᴴ * witnessUnitaryVStrict = 1 := by
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, witnessUnitaryVStrict]

/-- Verification that `witnessUnitaryVEqual` satisfies $V_{\mathrm{eq}}^* V_{\mathrm{eq}} =
I_2$. -/
theorem witnessUnitaryVEqual_conjTranspose_mul_self :
    witnessUnitaryVEqualᴴ * witnessUnitaryVEqual = 1 := by
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    · (apply Complex.ext <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          witnessUnitaryVEqual, map_ofNat (starRingEnd ℂ)])
      norm_num

/-- Strict contraction witness: $|\det(U^* V_{\mathrm{strict}})| = 0 < 1$ for $3 \times 2$
rectangular unitary matrices with distinct column spaces. -/
theorem witnessUnitary_strict_ineq :
    ‖(witnessUnitaryUᴴ * witnessUnitaryVStrict).det‖ < 1 := by
  have hdet : (witnessUnitaryUᴴ * witnessUnitaryVStrict).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, witnessUnitaryU, witnessUnitaryVStrict]
  rw [hdet, norm_zero]
  exact zero_lt_one

/-- Equality witness: $|\det(U^* V_{\mathrm{eq}})| = 1$ and the columns of $U$ and
$V_{\mathrm{eq}}$ span the same subspace of $\mathbb{C}^3$. -/
theorem witnessUnitary_eq :
    ‖(witnessUnitaryUᴴ * witnessUnitaryVEqual).det‖ = 1 ∧
      Submodule.span ℂ (Set.range witnessUnitaryU.col) =
        Submodule.span ℂ (Set.range witnessUnitaryVEqual.col) := by
  have hdet_eq : (witnessUnitaryUᴴ * witnessUnitaryVEqual).det = Complex.I := by
    rw [Matrix.det_fin_two]
    (apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        witnessUnitaryU, witnessUnitaryVEqual])
    norm_num
  have hnorm : ‖(witnessUnitaryUᴴ * witnessUnitaryVEqual).det‖ = 1 := by
    rw [hdet_eq, Complex.norm_I]
  exact ⟨hnorm, (lemma_one _ _ witnessUnitaryU_conjTranspose_mul_self
    witnessUnitaryVEqual_conjTranspose_mul_self).2.mp hnorm⟩

end Papers.arxiv_2403_19691
