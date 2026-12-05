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

public import Papers.arxiv_2411_03856.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix Representations of Quaternions and Block Decompositions (Proposition 1)

This module formalizes the explicit matrix formulas and $2 \times 2$ block decompositions of
$\Phi$ and $\Psi$ (`main.tex:266-329`), together with Proposition 1 (`main.tex:331-356`) of
Cristina Flaut and Andreea Baias, *Remarks regarding some special matrices*, `arXiv:2411.03856v1`,
Section 2.

All proofs use only standard Lean axioms.

## Main results

* **Explicit formulas and block decompositions (`main.tex:266-329`)**:
  - `octLeftRepr_def`, `octRightRepr_def`: explicit $8 \times 8$ matrices (Equations (3)–(4)).
  - `octLeftRepr_block`, `octLeftRepr_block_neg_one`, `octLeftRepr_block_neg_one_counterexample`:
    $4 \times 4$ block decomposition of $\Phi(x)$ for arbitrary $c$ and at $c = -1$, plus
    counterexample showing the printed $-\rho(x'') E_4$ fails when $c \neq -1$.
  - `octRightRepr_block`, `octRightRepr_block_neg_one`, `octRightRepr_block_literal_counterexample`:
    $4 \times 4$ block decomposition of $\Psi(x)$ for arbitrary $c$ and at $c = -1$, plus
    counterexample showing the printed lower-left block $\varphi(x')$ fails unless $x' = x''$.
* **Proposition 1 (`main.tex:331-356`)**:
  - i) Additivity (`quatLeftRepr_add`, `quatRightRepr_add`).
  - ii) Left multiplicativity (`quatLeftRepr_mul`), right anti-multiplicativity
    (`quatRightRepr_mul`), commuting-pair multiplicativity (`quatRightRepr_mul_eq_mul_of_comm`),
    power homomorphisms (`quatLeftRepr_pow`, `quatRightRepr_pow`), and counterexample
    `prop1_ii_rho_not_mul_hom` on real division $\mathbb{H}(-1,-1)$.
  - iii) Scalar homogeneity and unitality (`quatLeftRepr_smul`, `quatRightRepr_smul`,
    `quatLeftRepr_one`, `quatRightRepr_one`).
  - iv) Transpose identity on $\mathbb{H}_K = \mathbb{H}(-1,-1)$ (`quatLeftRepr_star_neg_one`,
    `quatRightRepr_star_neg_one`), general metric-adjoint repair
    $G_4 \varepsilon(\overline{x}) = \varepsilon(x)^T G_4$ (`quatMetricDiag_mul_quatLeftRepr_star`,
    `quatMetricDiag_mul_quatRightRepr_star`), and counterexamples on both split $\mathbb{H}(1,1)$
    (`prop1_iv_transpose_counterexample_split`) and real division $\mathbb{H}(-2,-1)$
    (`prop1_iv_transpose_counterexample_division`).
  - v) Norm-multiple identity (`quatLeftRepr_mul_star`, `quatRightRepr_mul_star`), two-sided
    inverse identities (`quatLeftRepr_mul_inv_norm_smul_star`,
    `quatRightRepr_mul_inv_norm_smul_star`), general matrix-inverse formulas over any field
    (`quatLeftRepr_inv`, `quatRightRepr_inv`), and literal real division quaternion inverse
    identities $\varepsilon(x^{-1}) = \varepsilon(x)^{-1}$ (`quatLeftRepr_inv_real`,
    `quatRightRepr_inv_real`).
  - vi) Injectivity (`quatLeftRepr_inj`, `quatRightRepr_inj`).
-/

public section

namespace Papers.arxiv_2411_03856

open Matrix PaperLib.CayleyDickson
open scoped Quaternion

/-! ### 1. Private coordinate-vector and matrix indexing helpers -/

section Helpers

variable {K : Type*} [CommRing K] (a b c : K)

private theorem vec4_0 {α : Type*} (v0 v1 v2 v3 : α) :
    ![v0, v1, v2, v3] (0 : Fin 4) = v0 := rfl
private theorem vec4_1 {α : Type*} (v0 v1 v2 v3 : α) :
    ![v0, v1, v2, v3] (1 : Fin 4) = v1 := rfl
private theorem vec4_2 {α : Type*} (v0 v1 v2 v3 : α) :
    ![v0, v1, v2, v3] (2 : Fin 4) = v2 := rfl
private theorem vec4_3 {α : Type*} (v0 v1 v2 v3 : α) :
    ![v0, v1, v2, v3] (3 : Fin 4) = v3 := rfl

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

/-- Explicit $8 \times 8$ matrix formula for $\Phi(x)$ (`octLeftRepr`, Equation (3),
`main.tex:299-313`). -/
theorem octLeftRepr_def (x : GenOctonion K a b c) :
    octLeftRepr a b c x =
      let x0 := x.fst.re
      let x1 := x.fst.imI
      let x2 := x.fst.imJ
      let x3 := x.fst.imK
      let x4 := x.snd.re
      let x5 := x.snd.imI
      let x6 := x.snd.imJ
      let x7 := x.snd.imK
      Matrix.of
        ![![x0, a * x1, b * x2, -(a * b * x3), c * x4, -(a * c * x5), -(b * c * x6),
            a * b * c * x7],
          ![x1, x0, b * x3, -(b * x2), c * x5, -(c * x4), b * c * x7, -(b * c * x6)],
          ![x2, -(a * x3), x0, a * x1, c * x6, -(a * c * x7), -(c * x4), a * c * x5],
          ![x3, -x2, x1, x0, c * x7, -(c * x6), c * x5, -(c * x4)],
          ![x4, -(a * x5), -(b * x6), a * b * x7, x0, a * x1, b * x2, -(a * b * x3)],
          ![x5, -x4, -(b * x7), b * x6, x1, x0, -(b * x3), b * x2],
          ![x6, a * x7, -x4, -(a * x5), x2, a * x3, x0, -(a * x1)],
          ![x7, x6, -x5, -x4, x3, x2, -x1, x0]] := by
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro y
  rw [← octCoordEquiv_mul_eq_octLeftRepr_mulVec]
  ext i
  rw [octCoordEquiv_apply, octCoordEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  (fin_cases i <;>
    dsimp [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]) <;>
    ring

/-- Explicit $8 \times 8$ matrix formula for $\Psi(x)$ (`octRightRepr`, Equation (4),
`main.tex:315-329`). -/
theorem octRightRepr_def (x : GenOctonion K a b c) :
    octRightRepr a b c x =
      let x0 := x.fst.re
      let x1 := x.fst.imI
      let x2 := x.fst.imJ
      let x3 := x.fst.imK
      let x4 := x.snd.re
      let x5 := x.snd.imI
      let x6 := x.snd.imJ
      let x7 := x.snd.imK
      Matrix.of
        ![![x0, a * x1, b * x2, -(a * b * x3), c * x4, -(a * c * x5), -(b * c * x6),
            a * b * c * x7],
          ![x1, x0, -(b * x3), b * x2, -(c * x5), c * x4, -(b * c * x7), b * c * x6],
          ![x2, a * x3, x0, -(a * x1), -(c * x6), a * c * x7, c * x4, -(a * c * x5)],
          ![x3, x2, -x1, x0, -(c * x7), c * x6, -(c * x5), c * x4],
          ![x4, a * x5, b * x6, -(a * b * x7), x0, -(a * x1), -(b * x2), a * b * x3],
          ![x5, x4, b * x7, -(b * x6), -x1, x0, b * x3, -(b * x2)],
          ![x6, -(a * x7), x4, a * x5, -x2, -(a * x3), x0, a * x1],
          ![x7, -x6, x5, x4, -x3, -x2, x1, x0]] := by
  apply matrix8_eq_of_mulVec_octCoordEquiv a b c
  intro y
  rw [← octCoordEquiv_mul_eq_octRightRepr_mulVec]
  ext i
  rw [octCoordEquiv_apply, octCoordEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  (fin_cases i <;>
    dsimp [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]) <;>
    ring

end Helpers

/-! ### 2. Block decompositions of $\Phi(x)$ and $\Psi(x)$ (`main.tex:266-298`) -/

section BlockDecompositions

variable {K : Type*} [CommRing K] (a b c : K)

/-- $2 \times 2$ block decomposition of the left octonion representation $\Phi(x)$ into $4 \times 4$
quaternion blocks $\begin{pmatrix} \varphi(x') & c\,\rho(x'') E_4 \\ \varphi(x'') E_4 & \rho(x')
\end{pmatrix}$ (`main.tex:266-273`, Equation (3)). -/
theorem octLeftRepr_block (x : GenOctonion K a b c) :
    (octLeftRepr a b c x).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (quatLeftRepr a b x.fst)
        (c • (quatRightRepr a b x.snd * diagE4 K))
        (quatLeftRepr a b x.snd * diagE4 K)
        (quatRightRepr a b x.fst) := by
  rw [octLeftRepr_def, quatLeftRepr_def, quatLeftRepr_def, quatRightRepr_def, quatRightRepr_def,
    diagE4_def]
  ext (i | i) (j | j) <;>
    (simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
      Matrix.mul_diagonal, smul_eq_mul]
     (fin_cases i <;> fin_cases j <;>
       dsimp [finSumFinEquiv, vec4_0, vec4_1, vec4_2, vec4_3,
         vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]) <;>
       ring)

/-- At $c = -1$, the block decomposition of $\Phi(x)$ has upper-right block $-\rho(x'') E_4$
(`main.tex:266-272`). -/
theorem octLeftRepr_block_neg_one (x : GenOctonion K a b (-1 : K)) :
    (octLeftRepr a b (-1 : K) x).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (quatLeftRepr a b x.fst)
        (-(quatRightRepr a b x.snd * diagE4 K))
        (quatLeftRepr a b x.snd * diagE4 K)
        (quatRightRepr a b x.fst) := by
  rw [octLeftRepr_block, neg_one_smul]

/-- Counterexample showing that the literal block formula with upper-right block $-\rho(x'') E_4$
(`main.tex:266-272`) fails on general $\mathbb{O}(a,b,c)$ when $c \neq -1$: on
$\mathbb{O}(-1,-1,1)$ over $\mathbb{R}$ at $x = f_4$, the upper-right $(0,0)$ entry of $\Phi(f_4)$
is $c = 1 \neq -1$. -/
theorem octLeftRepr_block_neg_one_counterexample :
    let x : GenOctonion ℝ (-1 : ℝ) (-1 : ℝ) (1 : ℝ) := ⟨0, 1⟩
    (octLeftRepr (-1 : ℝ) (-1 : ℝ) (1 : ℝ) x).submatrix finSumFinEquiv finSumFinEquiv ≠
      Matrix.fromBlocks
        (quatLeftRepr (-1 : ℝ) (-1 : ℝ) x.fst)
        (-(quatRightRepr (-1 : ℝ) (-1 : ℝ) x.snd * diagE4 ℝ))
        (quatLeftRepr (-1 : ℝ) (-1 : ℝ) x.snd * diagE4 ℝ)
        (quatRightRepr (-1 : ℝ) (-1 : ℝ) x.fst) := by
  dsimp only
  intro h
  have h04 := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
  rw [octLeftRepr_def, quatRightRepr_def, diagE4_def] at h04
  simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
    Matrix.mul_diagonal] at h04
  dsimp [finSumFinEquiv, vec4_0, vec8_0, vec8_4] at h04
  norm_num at h04

/-- $2 \times 2$ block decomposition of the right octonion representation $\Psi(x)$ into
$4 \times 4$ quaternion blocks $\begin{pmatrix} \rho(x') & c\,\varphi(\overline{x''}) \\
\varphi(x'') & \rho(\overline{x'}) \end{pmatrix}$ (`main.tex:283-289`, Equation (4)). -/
theorem octRightRepr_block (x : GenOctonion K a b c) :
    (octRightRepr a b c x).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (quatRightRepr a b x.fst)
        (c • quatLeftRepr a b (star x.snd))
        (quatLeftRepr a b x.snd)
        (quatRightRepr a b (star x.fst)) := by
  rw [octRightRepr_def, quatLeftRepr_def, quatLeftRepr_def, quatRightRepr_def, quatRightRepr_def]
  ext (i | i) (j | j) <;>
    ((fin_cases i <;> fin_cases j <;>
      dsimp [Matrix.submatrix_apply, finSumFinEquiv, Matrix.fromBlocks,
        vec4_0, vec4_1, vec4_2, vec4_3,
        vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]) <;>
      ring)

/-- At $c = -1$, the block decomposition of $\Psi(x)$ has upper-right block
$-\varphi(\overline{x''})$ (`main.tex:283-289`). -/
theorem octRightRepr_block_neg_one (x : GenOctonion K a b (-1 : K)) :
    (octRightRepr a b (-1 : K) x).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (quatRightRepr a b x.fst)
        (-quatLeftRepr a b (star x.snd))
        (quatLeftRepr a b x.snd)
        (quatRightRepr a b (star x.fst)) := by
  rw [octRightRepr_block, neg_one_smul]

/-- Counterexample showing that the literal block formula printed for $\Psi(x)$ at
`main.tex:283-289` (with lower-left block $\varphi(x')$ instead of $\varphi(x'')$) fails even on
real division octonions $\mathbb{O}(-1,-1,-1)$ at $x = 1$: the lower-left $(0,0)$ entry of
$\Psi(1)$ is $0 \neq 1$. -/
theorem octRightRepr_block_literal_counterexample :
    let x : GenOctonion ℝ (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) := 1
    (octRightRepr (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x).submatrix finSumFinEquiv finSumFinEquiv ≠
      Matrix.fromBlocks
        (quatRightRepr (-1 : ℝ) (-1 : ℝ) x.fst)
        (-quatLeftRepr (-1 : ℝ) (-1 : ℝ) (star x.snd))
        (quatLeftRepr (-1 : ℝ) (-1 : ℝ) x.fst)
        (quatRightRepr (-1 : ℝ) (-1 : ℝ) (star x.fst)) := by
  dsimp only
  intro h
  have h40 := congrFun (congrFun h (Sum.inr 0)) (Sum.inl 0)
  simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Double.one_fst] at h40
  rw [octRightRepr_def, quatLeftRepr_def] at h40
  dsimp [finSumFinEquiv, vec4_0, vec8_0, vec8_4] at h40
  norm_num at h40

end BlockDecompositions

/-! ### 3. Proposition 1: Quaternion representations $\varphi$ and $\rho$ (`main.tex:331-356`) -/

section Proposition1

variable {K : Type*} [CommRing K] (a b : K)

/-- Proposition 1 i) for $\varphi$ (`main.tex:334-335`): $\varphi(x + y) = \varphi(x) + \varphi(y)$.
-/
theorem quatLeftRepr_add (x y : ℍ[K,a,0,b]) :
    quatLeftRepr a b (x + y) = quatLeftRepr a b x + quatLeftRepr a b y := by
  simp only [quatLeftRepr_eq_leftMulMatrix, map_add]

/-- Proposition 1 i) for $\rho$ (`main.tex:334-335`): $\rho(x + y) = \rho(x) + \rho(y)$. -/
theorem quatRightRepr_add (x y : ℍ[K,a,0,b]) :
    quatRightRepr a b (x + y) = quatRightRepr a b x + quatRightRepr a b y := by
  rw [quatRightRepr_def, quatRightRepr_def, quatRightRepr_def]
  ext i j
  (fin_cases i <;> fin_cases j <;>
    dsimp [vec4_0, vec4_1, vec4_2, vec4_3]) <;>
    ring

/-- Proposition 1 ii) for $\varphi$ (`main.tex:337-338`): $\varphi(x y) = \varphi(x) \varphi(y)$. -/
theorem quatLeftRepr_mul (x y : ℍ[K,a,0,b]) :
    quatLeftRepr a b (x * y) = quatLeftRepr a b x * quatLeftRepr a b y := by
  simp only [quatLeftRepr_eq_leftMulMatrix, map_mul]

/-- Proposition 1 ii) sharp identity for $\rho$ (`main.tex:337-338`): because $\rho$ is the
right-multiplication matrix representation $p \mapsto p q$ (`main.tex:241`), it is an algebra
anti-homomorphism satisfying $\rho(x y) = \rho(y) \rho(x)$. -/
theorem quatRightRepr_mul (x y : ℍ[K,a,0,b]) :
    quatRightRepr a b (x * y) = quatRightRepr a b y * quatRightRepr a b x := by
  rw [quatRightRepr_def, quatRightRepr_def, quatRightRepr_def]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  (fin_cases i <;> fin_cases j <;>
    dsimp [vec4_0, vec4_1, vec4_2, vec4_3]) <;>
    ring

/-- On commuting quaternions $x y = y x$ (in particular powers of a single quaternion $x$),
$\rho(x y) = \rho(x) \rho(y)$ (`main.tex:337-338`). -/
theorem quatRightRepr_mul_eq_mul_of_comm {x y : ℍ[K,a,0,b]} (hxy : x * y = y * x) :
    quatRightRepr a b (x * y) = quatRightRepr a b x * quatRightRepr a b y := by
  rw [hxy, quatRightRepr_mul]

/-- Counterexample to the literal multiplicativity claim $\rho(x y) = \rho(x) \rho(y)$ in
Proposition 1 ii) (`main.tex:337-338`) on the real division quaternion algebra
$\mathbb{H}(-1,-1)$: for $x = f_1$ and $y = f_2$, $\rho(f_1 f_2) \neq \rho(f_1) \rho(f_2)$. -/
theorem prop1_ii_rho_not_mul_hom :
    quatRightRepr (-1 : ℝ) (-1 : ℝ)
        (quatF1 (-1 : ℝ) (-1 : ℝ) * quatF2 (-1 : ℝ) (-1 : ℝ)) ≠
      quatRightRepr (-1 : ℝ) (-1 : ℝ) (quatF1 (-1 : ℝ) (-1 : ℝ)) *
        quatRightRepr (-1 : ℝ) (-1 : ℝ) (quatF2 (-1 : ℝ) (-1 : ℝ)) := by
  intro h
  have h30 :
      quatRightRepr (-1 : ℝ) (-1 : ℝ)
          (quatF1 (-1 : ℝ) (-1 : ℝ) * quatF2 (-1 : ℝ) (-1 : ℝ)) 3 0 =
        (quatRightRepr (-1 : ℝ) (-1 : ℝ) (quatF1 (-1 : ℝ) (-1 : ℝ)) *
          quatRightRepr (-1 : ℝ) (-1 : ℝ) (quatF2 (-1 : ℝ) (-1 : ℝ))) 3 0 := by
    rw [h]
  rw [quatRightRepr_def, quatRightRepr_def, quatRightRepr_def, quatF1_def, quatF2_def,
    Matrix.mul_apply, Fin.sum_univ_four] at h30
  dsimp [vec4_0, vec4_1, vec4_2, vec4_3] at h30
  norm_num at h30

/-- Proposition 1 iii) for $\varphi$ (`main.tex:340-341`): $\varphi(\alpha x) = \alpha \varphi(x)$.
-/
theorem quatLeftRepr_smul (α : K) (x : ℍ[K,a,0,b]) :
    quatLeftRepr a b (α • x) = α • quatLeftRepr a b x := by
  rw [quatLeftRepr_def, quatLeftRepr_def]
  ext i j
  (fin_cases i <;> fin_cases j <;>
    dsimp [vec4_0, vec4_1, vec4_2, vec4_3]) <;>
    ring

/-- Proposition 1 iii) for $\rho$ (`main.tex:340-341`): $\rho(\alpha x) = \alpha \rho(x)$. -/
theorem quatRightRepr_smul (α : K) (x : ℍ[K,a,0,b]) :
    quatRightRepr a b (α • x) = α • quatRightRepr a b x := by
  rw [quatRightRepr_def, quatRightRepr_def]
  ext i j
  (fin_cases i <;> fin_cases j <;>
    dsimp [vec4_0, vec4_1, vec4_2, vec4_3]) <;>
    ring

/-- Proposition 1 iii) unitality for $\varphi$ (`main.tex:340-341`): $\varphi(1) = I_4$. -/
@[simp] theorem quatLeftRepr_one :
    quatLeftRepr a b (1 : ℍ[K,a,0,b]) = 1 := by
  simp only [quatLeftRepr_eq_leftMulMatrix, map_one]

/-- Proposition 1 iii) unitality for $\rho$ (`main.tex:340-341`): $\rho(1) = I_4$. -/
@[simp] theorem quatRightRepr_one :
    quatRightRepr a b (1 : ℍ[K,a,0,b]) = 1 := by
  rw [quatRightRepr_def]
  ext i j
  (fin_cases i <;> fin_cases j <;>
    dsimp [Matrix.one_apply, vec4_0, vec4_1, vec4_2, vec4_3]) <;>
    ring

@[simp] theorem quatLeftRepr_zero :
    quatLeftRepr a b (0 : ℍ[K,a,0,b]) = 0 := by
  simp only [quatLeftRepr_eq_leftMulMatrix, map_zero]

@[simp] theorem quatRightRepr_zero :
    quatRightRepr a b (0 : ℍ[K,a,0,b]) = 0 := by
  simpa using quatRightRepr_smul a b (0 : K) (0 : ℍ[K,a,0,b])

/-- Power homomorphism for $\varphi$: $\varphi(x^n) = \varphi(x)^n$ for all $n \in \mathbb{N}$. -/
theorem quatLeftRepr_pow (x : ℍ[K,a,0,b]) (n : ℕ) :
    quatLeftRepr a b (x ^ n) = quatLeftRepr a b x ^ n := by
  simp only [quatLeftRepr_eq_leftMulMatrix, map_pow]

/-- Power homomorphism for $\rho$: $\rho(x^n) = \rho(x)^n$ for all $n \in \mathbb{N}$ (even though
$\rho$ is an anti-homomorphism, powers of a single quaternion commute). -/
theorem quatRightRepr_pow (x : ℍ[K,a,0,b]) (n : ℕ) :
    quatRightRepr a b (x ^ n) = quatRightRepr a b x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, quatRightRepr_mul, ih, ← pow_succ', pow_succ]

/-- Proposition 1 iv) for $\varphi$ on $\mathbb{H}_K = \mathbb{H}(-1,-1)$ (`main.tex:343`):
$\varphi(\overline{x}) = \varphi(x)^T$. -/
theorem quatLeftRepr_star_neg_one (x : ℍ[K,(-1 : K),0,(-1 : K)]) :
    quatLeftRepr (-1 : K) (-1 : K) (star x) =
      (quatLeftRepr (-1 : K) (-1 : K) x).transpose := by
  rw [quatLeftRepr_def, quatLeftRepr_def]
  ext i j
  (fin_cases i <;> fin_cases j <;>
    dsimp [Matrix.transpose_apply, vec4_0, vec4_1, vec4_2, vec4_3]) <;>
    ring

/-- Proposition 1 iv) for $\rho$ on $\mathbb{H}_K = \mathbb{H}(-1,-1)$ (`main.tex:343`):
$\rho(\overline{x}) = \rho(x)^T$. -/
theorem quatRightRepr_star_neg_one (x : ℍ[K,(-1 : K),0,(-1 : K)]) :
    quatRightRepr (-1 : K) (-1 : K) (star x) =
      (quatRightRepr (-1 : K) (-1 : K) x).transpose := by
  rw [quatRightRepr_def, quatRightRepr_def]
  ext i j
  (fin_cases i <;> fin_cases j <;>
    dsimp [Matrix.transpose_apply, vec4_0, vec4_1, vec4_2, vec4_3]) <;>
    ring

/-- Norm-gram diagonal matrix $G_4 = \mathrm{diag}(1, -a, -b, a b) \in \mathcal{M}_4(K)$ for the
generalized quaternion algebra $\mathbb{H}(a,b)$. -/
def quatMetricDiag : Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal ![1, -a, -b, a * b]

theorem quatMetricDiag_def :
    quatMetricDiag a b = Matrix.diagonal ![(1 : K), -a, -b, a * b] := by rfl

/-- Metric-adjoint identity for $\varphi$ on general $\mathbb{H}(a,b)$ (`main.tex:343`,
`main.tex:351-353`): $G_4 \varphi(\overline{x}) = \varphi(x)^T G_4$. -/
theorem quatMetricDiag_mul_quatLeftRepr_star (x : ℍ[K,a,0,b]) :
    quatMetricDiag a b * quatLeftRepr a b (star x) =
      (quatLeftRepr a b x).transpose * quatMetricDiag a b := by
  rw [quatMetricDiag_def, quatLeftRepr_def, quatLeftRepr_def]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
  (fin_cases i <;> fin_cases j <;>
    dsimp [vec4_0, vec4_1, vec4_2, vec4_3]) <;>
    ring

/-- Metric-adjoint identity for $\rho$ on general $\mathbb{H}(a,b)$ (`main.tex:343`,
`main.tex:351-353`): $G_4 \rho(\overline{x}) = \rho(x)^T G_4$. -/
theorem quatMetricDiag_mul_quatRightRepr_star (x : ℍ[K,a,0,b]) :
    quatMetricDiag a b * quatRightRepr a b (star x) =
      (quatRightRepr a b x).transpose * quatMetricDiag a b := by
  rw [quatMetricDiag_def, quatRightRepr_def, quatRightRepr_def]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
  (fin_cases i <;> fin_cases j <;>
    dsimp [vec4_0, vec4_1, vec4_2, vec4_3]) <;>
    ring

/-- Counterexample showing that the unweighted transpose identity
$\varphi(\overline{x}) = \varphi(x)^T$ of Proposition 1 iv) (`main.tex:343`, `main.tex:351-353`)
fails on the split quaternion algebra $\mathbb{H}(1,1)$ over $\mathbb{R}$ for $x = f_1$. -/
theorem prop1_iv_transpose_counterexample_split :
    quatLeftRepr (1 : ℝ) (1 : ℝ) (star (quatF1 (1 : ℝ) (1 : ℝ))) ≠
      (quatLeftRepr (1 : ℝ) (1 : ℝ) (quatF1 (1 : ℝ) (1 : ℝ))).transpose := by
  intro h
  have h10 :
      quatLeftRepr (1 : ℝ) (1 : ℝ) (star (quatF1 (1 : ℝ) (1 : ℝ))) 1 0 =
        (quatLeftRepr (1 : ℝ) (1 : ℝ) (quatF1 (1 : ℝ) (1 : ℝ))).transpose 1 0 := by
    rw [h]
  rw [quatLeftRepr_def, quatLeftRepr_def, quatF1_def] at h10
  dsimp [Matrix.transpose_apply, vec4_0, vec4_1, vec4_2, vec4_3] at h10
  norm_num at h10

/-- Counterexample showing that the unweighted transpose identity
$\varphi(\overline{x}) = \varphi(x)^T$ (`main.tex:343`, `main.tex:351-353`) also fails on the
real *division* generalized quaternion algebra $\mathbb{H}(-2,-1)$ for $x = f_1$. -/
theorem prop1_iv_transpose_counterexample_division :
    IsQuatDivisionAlgebra (-2 : ℝ) (-1 : ℝ) ∧
    quatLeftRepr (-2 : ℝ) (-1 : ℝ) (star (quatF1 (-2 : ℝ) (-1 : ℝ))) ≠
      (quatLeftRepr (-2 : ℝ) (-1 : ℝ) (quatF1 (-2 : ℝ) (-1 : ℝ))).transpose := by
  refine ⟨?_, ?_⟩
  · rw [isQuatDivisionAlgebra_iff]
    intro x hx
    have h := quatNorm_apply (-2 : ℝ) (-1 : ℝ) x
    have hsum : x.re ^ 2 + 2 * x.imI ^ 2 + x.imJ ^ 2 + 2 * x.imK ^ 2 = 0 := by linarith
    have h0 : x.re = 0 := by
      nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have h1 : x.imI = 0 := by
      nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have h2 : x.imJ = 0 := by
      nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have h3 : x.imK = 0 := by
      nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    ext <;> simp [h0, h1, h2, h3]
  · intro h
    have h10 :
        quatLeftRepr (-2 : ℝ) (-1 : ℝ) (star (quatF1 (-2 : ℝ) (-1 : ℝ))) 1 0 =
          (quatLeftRepr (-2 : ℝ) (-1 : ℝ) (quatF1 (-2 : ℝ) (-1 : ℝ))).transpose 1 0 := by
      rw [h]
    rw [quatLeftRepr_def, quatLeftRepr_def, quatF1_def] at h10
    dsimp [Matrix.transpose_apply, vec4_0, vec4_1, vec4_2, vec4_3] at h10
    norm_num at h10

/-- Norm-multiple conjugate identity for $\varphi$ on general $\mathbb{H}(a,b)$:
$\varphi(x) \varphi(\overline{x}) = \mathbf{n}(x) I_4$ and
$\varphi(\overline{x}) \varphi(x) = \mathbf{n}(x) I_4$. -/
theorem quatLeftRepr_mul_star (x : ℍ[K,a,0,b]) :
    quatLeftRepr a b x * quatLeftRepr a b (star x) =
      quatNorm a b x • (1 : Matrix (Fin 4) (Fin 4) K) ∧
    quatLeftRepr a b (star x) * quatLeftRepr a b x =
      quatNorm a b x • (1 : Matrix (Fin 4) (Fin 4) K) := by
  obtain ⟨_, h1, h2⟩ := quat_add_and_mul_star a b x
  refine ⟨?_, ?_⟩
  · rw [← quatLeftRepr_mul, h1, quatLeftRepr_smul, quatLeftRepr_one]
  · rw [← quatLeftRepr_mul, h2, quatLeftRepr_smul, quatLeftRepr_one]

/-- Norm-multiple conjugate identity for $\rho$ on general $\mathbb{H}(a,b)$:
$\rho(x) \rho(\overline{x}) = \mathbf{n}(x) I_4$ and
$\rho(\overline{x}) \rho(x) = \mathbf{n}(x) I_4$. -/
theorem quatRightRepr_mul_star (x : ℍ[K,a,0,b]) :
    quatRightRepr a b x * quatRightRepr a b (star x) =
      quatNorm a b x • (1 : Matrix (Fin 4) (Fin 4) K) ∧
    quatRightRepr a b (star x) * quatRightRepr a b x =
      quatNorm a b x • (1 : Matrix (Fin 4) (Fin 4) K) := by
  obtain ⟨_, h1, h2⟩ := quat_add_and_mul_star a b x
  refine ⟨?_, ?_⟩
  · rw [← quatRightRepr_mul, h2, quatRightRepr_smul, quatRightRepr_one]
  · rw [← quatRightRepr_mul, h1, quatRightRepr_smul, quatRightRepr_one]

/-- Proposition 1 v) for $\varphi$ (`main.tex:346`): for any $x \in \mathbb{H}(a,b)$ whose norm
$\mathbf{n}(x)$ has inverse $u \in K$ ($u \cdot \mathbf{n}(x) = 1$), $\varphi(u \overline{x})$ is
the two-sided matrix inverse of $\varphi(x)$. -/
theorem quatLeftRepr_mul_inv_norm_smul_star {x : ℍ[K,a,0,b]} {u : K}
    (hu : u * quatNorm a b x = 1) :
    quatLeftRepr a b x * quatLeftRepr a b (u • star x) = 1 ∧
    quatLeftRepr a b (u • star x) * quatLeftRepr a b x = 1 := by
  obtain ⟨h1, h2⟩ := quatLeftRepr_mul_star a b x
  refine ⟨?_, ?_⟩
  · rw [quatLeftRepr_smul, mul_smul_comm, h1, smul_smul, hu, one_smul]
  · rw [quatLeftRepr_smul, smul_mul_assoc, h2, smul_smul, hu, one_smul]

/-- Proposition 1 v) for $\rho$ (`main.tex:346`): for any $x \in \mathbb{H}(a,b)$ whose norm
$\mathbf{n}(x)$ has inverse $u \in K$ ($u \cdot \mathbf{n}(x) = 1$), $\rho(u \overline{x})$ is the
two-sided matrix inverse of $\rho(x)$. -/
theorem quatRightRepr_mul_inv_norm_smul_star {x : ℍ[K,a,0,b]} {u : K}
    (hu : u * quatNorm a b x = 1) :
    quatRightRepr a b x * quatRightRepr a b (u • star x) = 1 ∧
    quatRightRepr a b (u • star x) * quatRightRepr a b x = 1 := by
  obtain ⟨h1, h2⟩ := quatRightRepr_mul_star a b x
  refine ⟨?_, ?_⟩
  · rw [quatRightRepr_smul, mul_smul_comm, h1, smul_smul, hu, one_smul]
  · rw [quatRightRepr_smul, smul_mul_assoc, h2, smul_smul, hu, one_smul]

/-- Proposition 1 v) matrix-inverse form for $\varphi$ over an arbitrary field $K$
(`main.tex:346`): whenever $\mathbf{n}(x) \neq 0$,
$\varphi(\mathbf{n}(x)^{-1} \overline{x}) = \varphi(x)^{-1}$. -/
theorem quatLeftRepr_inv {F : Type*} [Field F] (a b : F) {x : ℍ[F,a,0,b]}
    (hx : quatNorm a b x ≠ 0) :
    quatLeftRepr a b ((quatNorm a b x)⁻¹ • star x) = (quatLeftRepr a b x)⁻¹ :=
  (Matrix.inv_eq_right_inv
    (quatLeftRepr_mul_inv_norm_smul_star a b (inv_mul_cancel₀ hx)).1).symm

/-- Proposition 1 v) matrix-inverse form for $\rho$ over an arbitrary field $K$
(`main.tex:346`): whenever $\mathbf{n}(x) \neq 0$,
$\rho(\mathbf{n}(x)^{-1} \overline{x}) = \rho(x)^{-1}$. -/
theorem quatRightRepr_inv {F : Type*} [Field F] (a b : F) {x : ℍ[F,a,0,b]}
    (hx : quatNorm a b x ≠ 0) :
    quatRightRepr a b ((quatNorm a b x)⁻¹ • star x) = (quatRightRepr a b x)⁻¹ :=
  (Matrix.inv_eq_right_inv
    (quatRightRepr_mul_inv_norm_smul_star a b (inv_mul_cancel₀ hx)).1).symm

/-- Proposition 1 v) literal inverse identity for $\varphi$ on the real division quaternion
algebra $\mathbb{H} = \mathbb{H}(-1,-1)$ (`main.tex:346`): $\varphi(x^{-1}) = \varphi(x)^{-1}$
for every $x \neq 0$. -/
theorem quatLeftRepr_inv_real {x : ℍ[ℝ]} (hx : x ≠ 0) :
    quatLeftRepr (-1 : ℝ) (-1 : ℝ) x⁻¹ = (quatLeftRepr (-1 : ℝ) (-1 : ℝ) x)⁻¹ := by
  have hmul : quatLeftRepr (-1 : ℝ) (-1 : ℝ) x * quatLeftRepr (-1 : ℝ) (-1 : ℝ) x⁻¹ = 1 := by
    rw [← quatLeftRepr_mul, mul_inv_cancel₀ hx, quatLeftRepr_one]
  exact (Matrix.inv_eq_right_inv hmul).symm

/-- Proposition 1 v) literal inverse identity for $\rho$ on the real division quaternion
algebra $\mathbb{H} = \mathbb{H}(-1,-1)$ (`main.tex:346`): $\rho(x^{-1}) = \rho(x)^{-1}$
for every $x \neq 0$. -/
theorem quatRightRepr_inv_real {x : ℍ[ℝ]} (hx : x ≠ 0) :
    quatRightRepr (-1 : ℝ) (-1 : ℝ) x⁻¹ = (quatRightRepr (-1 : ℝ) (-1 : ℝ) x)⁻¹ := by
  have hmul : quatRightRepr (-1 : ℝ) (-1 : ℝ) x * quatRightRepr (-1 : ℝ) (-1 : ℝ) x⁻¹ = 1 := by
    rw [← quatRightRepr_mul, inv_mul_cancel₀ hx, quatRightRepr_one]
  exact (Matrix.inv_eq_right_inv hmul).symm

/-- Proposition 1 vi) for $\varphi$ (`main.tex:348-349`):
$\varphi(x) = \varphi(y) \iff x = y$. -/
theorem quatLeftRepr_inj {x y : ℍ[K,a,0,b]} :
    quatLeftRepr a b x = quatLeftRepr a b y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h0 : quatLeftRepr a b x 0 0 = quatLeftRepr a b y 0 0 := by rw [h]
  have h1 : quatLeftRepr a b x 1 0 = quatLeftRepr a b y 1 0 := by rw [h]
  have h2 : quatLeftRepr a b x 2 0 = quatLeftRepr a b y 2 0 := by rw [h]
  have h3 : quatLeftRepr a b x 3 0 = quatLeftRepr a b y 3 0 := by rw [h]
  rw [quatLeftRepr_def, quatLeftRepr_def] at h0 h1 h2 h3
  ext
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Proposition 1 vi) for $\rho$ (`main.tex:348-349`):
$\rho(x) = \rho(y) \iff x = y$. -/
theorem quatRightRepr_inj {x y : ℍ[K,a,0,b]} :
    quatRightRepr a b x = quatRightRepr a b y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h0 : quatRightRepr a b x 0 0 = quatRightRepr a b y 0 0 := by rw [h]
  have h1 : quatRightRepr a b x 1 0 = quatRightRepr a b y 1 0 := by rw [h]
  have h2 : quatRightRepr a b x 2 0 = quatRightRepr a b y 2 0 := by rw [h]
  have h3 : quatRightRepr a b x 3 0 = quatRightRepr a b y 3 0 := by rw [h]
  rw [quatRightRepr_def, quatRightRepr_def] at h0 h1 h2 h3
  ext
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end Proposition1

end Papers.arxiv_2411_03856
