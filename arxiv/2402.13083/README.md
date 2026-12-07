# Formalization of `arXiv:2402.13083v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bi-monotone maps on the set of all variance-covariance matrices with respect to minus partial order*
- **Author(s)**: Gregor Dolinar, Dijana Ilišević, Bojan Kuzma, Janko Marovt
- **Copyright**: Copyright © 2025 Gregor Dolinar, Dijana Ilišević, Bojan Kuzma, Janko Marovt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13083 (`arXiv:2402.13083v1`, `arXiv:2402.13083`); DOI: https://doi.org/10.1016/j.laa.2024.10.025; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes Gregor Dolinar, Dijana Ilišević, Bojan Kuzma, and Janko Marovt, *"Bi-monotone maps on the set of all variance-covariance matrices with respect to minus partial order"* (`arXiv:2402.13083v1`, `MPO-PSD1.tex`), characterizing all surjective maps on the cone $H_n^+(\mathbb{R})$ of $n \times n$ real positive semidefinite matrices ($n \ge 3$) that preserve Hartwig's minus partial order $\le^-$ in both directions — without assuming additivity, linearity, or continuity:

$$\Phi \colon H_n^+(\mathbb{R}) \to H_n^+(\mathbb{R}) \text{ is surjective and } \le^-\text{-bi-monotone} \iff \exists S \in \mathrm{GL}_n(\mathbb{R}),\; \forall A \in H_n^+(\mathbb{R}),\; \Phi(A) = S A S^T.$$

All definitions, propositions, lemmas, remarks, proof steps, and theorems in Sections 1–4 of `arXiv:2402.13083v1` are formalized inside `namespace Papers.arxiv_2402_13083` under standard Lean axioms. Every cited external theorem used by the paper — including Marsaglia–Styan rank subtractivity, Mitra–Bhimasankaram–Malik constrained Gauss–Markov model theorem, Šemrl's bounded-operator rank-one minus-order lemma on arbitrary Hilbert spaces, Sylvester's positive-semidefinite congruence reduction, singular value decomposition, and Mackey's real subspace lattice theorem / Artin's Fundamental Theorem of Projective Geometry — is proved under standard Lean axioms.

## Reusable `PaperLib` Prerequisites

- `PaperLib.LinearAlgebra.Matrix.MinusOrder`: ring-general Hartwig minus partial order `Matrix.MinusLE` / `Matrix.MinusLT`, idempotent and Hermitian projection characterizations, Loewner coincidence on projections, direct-sum range decomposition, and Marsaglia–Styan rank subtractivity.
- `PaperLib.LinearAlgebra.Projectivization.FundamentalTheorem`: projective collineations, Artin's Fundamental Theorem of Projective Geometry over arbitrary division rings for `3 ≤ Module.rank K V`, rigidity of `ℝ` (`Real.ringHom_eq_id`), and Mackey's real subspace lattice isomorphism theorem (`Submodule.exists_linearEquiv_real_of_orderIso`), with `ℂ³` and `ℚ²` sharpness witnesses.

## Module Map (`Papers/arxiv_2402_13083/`)

| File | Scope in `MPO-PSD1.tex` (`arXiv:2402.13083v1`) | Key Declarations (`Papers.arxiv_2402_13083`) |
| :--- | :--- | :--- |
| `Defs.lean` | Sec. 1 Prop. 1.1; Sec. 2 Lemma 2.1 & orthogonal projectors | `GaussMarkovModel.minusLE_iff_exists_isConstrainedBy`, `ketBra_clmMinusLE_iff`, `vecMulVec_star_minusLE_iff`, `vecMulVec_star_self_minusLE_iff`, `IsOrthProj`, `orthProjMatrix`, `orthProjMatrix_minusLE_orthProjMatrix_iff` |
| `SpectralEllipsoids.lean` | Sec. 2 rank-one characterizations, Lemma 2.2, Remark 2.3 & eq. `(3)` | `posSemidef_and_rank_eq_one_iff`, `isOrthProj_and_rank_eq_one_iff`, `vecMulVec_star_self_minusLE_sum_single_iff`, `psdEllipsoid`, `vecMulVec_minusLE_iff_mem_psdEllipsoid`, `eq_iff_forall_rank_one_minusLE` |
| `PlanarEllipses.lean` | Sec. 3 planar ellipses, 4-way intersection, Lemma 3.1, automatic ellipse surjectivity | `planarEllipse`, `IsConcentricEllipse`, `TouchesEllipse`, `IsSubspaceConcentricEllipse.eq_iff_exists_four_le_encard_inter`, `MapsConcentricEllipsesInto.isConcentricEllipse_image` |
| `ConcentricEllipses.lean` | Sec. 3 Lemmas 3.2, 3.3, 3.4, Remark 3.5 | `MapsConcentricEllipsesInto.preserves_or_reverses_containment`, `mapsConcentricEllipses_unitCircle_diag_int_eq`, `mapsConcentricEllipses_unitCircle_pos_diag`, `existsUnique_tiltedUnitEllipse_touching`, `tiltedUnitEllipseMatrix_tiltedTouchParam_diagonal` |
| `TiltedTangency.lean` | Sec. 3 Steps 1–9, Lemma 3.6 & eq. `(10)` | `div_sub_one_eq_sq_of_forall_exists_standardEllipse_touches`, `eq_params_of_touches_tiltedUnitEllipses` |
| `EllipseRigidity.lean` | Sec. 3 Steps 10–15 planar rigidity | `eq_and_apply_eq_or_neg_of_mapsConcentricEllipses`, `eq_on_unitCircle2D_of_mapsConcentricEllipses` |
| `ProjectorReduction.lean` | Sec. 4 eq. `(17)`, PSD congruence to $E_k$, Theorem 2 Steps 1–5, extremal SVD | `AreCongruent`, `prefixProj`, `exists_isUnit_mul_mul_transpose_eq_prefixProj`, `IsMinusBiMonotone.exists_isUnit_map_orthProjMatrix`, `exists_orthogonal_mul_diagonal_mul_orthogonal_max_min` |
| `MainTheorem.lean` | Sec. 4 Steps 6–7, Theorem 2, Theorem 1, `n = 3` witness & `n = 1` sharpness | `surjective_and_minusLE_iff_exists_isUnit_congr`, `surjective_and_isMinusBiMonotone_iff`, `surjOn_posSemidef_and_minusLE_iff`, `surjective_and_add_and_minusLE_iff_exists_isUnit_congr`, `exists_fin_three_joint_nonvacuity_witness`, `exists_fin_one_surjective_minusBiMonotone_not_congr` |

## Formalization Notes

**Source**: Gregor Dolinar, Dijana Ilišević, Bojan Kuzma, and Janko Marovt, *"Bi-monotone maps on the set of all variance-covariance matrices with respect to minus partial order"*, `arXiv:2402.13083v1` (`MPO-PSD1.tex`).

Both main theorems of `arXiv:2402.13083v1` (**Theorem 1**, lines 197–206, and **Theorem 2**, lines 1138–1147) hold as stated and are proved under standard Lean axioms in `Papers/arxiv_2402_13083/MainTheorem.lean` without any added or modified hypotheses. Below we record four local statement discrepancies in auxiliary Section 2–3 lemmas and remarks of `MPO-PSD1.tex`, each accompanied by a compiling Lean counterexample on genuine matrix/planar carriers and a sharp repaired theorem.

---

### 1. Unstated Hermitian Hypothesis in the Matrix Specialization of Lemma 2.1

1. **Source location**: `MPO-PSD1.tex` (`arXiv:2402.13083v1`), Section 2, Lemma 2.1, lines 254–257:
   > *"In particular, rank-one $x \otimes x^\ast \in H_n^+(\mathbb{F})$ satisfies $x \otimes x^\ast \le^- A$ if and only if $x \in \mathrm{Im}\, A$ and there exists $z \in \mathbb{F}^n$ such that $\langle x, z \rangle = 1$ and $x = A z$."*
2. **Statement discrepancy**: The first sentence of Lemma 2.1 states Šemrl's general bounded-operator criterion with $y = A^\ast z$ for arbitrary $A \in B(\mathcal{H})$, which holds without restriction. In the second sentence, specializing to $y = x$ on $\mathbb{F}^n$ replaces $x = A^\ast z$ by $x = A z$ without restricting $A$ to $H_n(\mathbb{F})$ ($A^\ast = A$). For the non-Hermitian oblique projection
   $$A = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix} \in M_2(\mathbb{R}), \qquad x = z = \begin{pmatrix} 1 \\ 0 \end{pmatrix},$$
   $x \otimes x^\ast = \mathrm{diag}(1, 0) \in H_2^+(\mathbb{R})$ has rank $1$, $x = A z \in \mathrm{Im}\, A$, and $\langle x, z \rangle = 1$, whereas $\mathrm{rank}(A - x \otimes x^\ast) = 1 \ne 1 - 1 = \mathrm{rank}(A) - \mathrm{rank}(x \otimes x^\ast)$, so $x \otimes x^\ast \not\le^- A$.
3. **Compiling Lean counterexamples**: `Papers.arxiv_2402_13083.fin_two_vecMulVec_star_not_minusLE_of_mulVec_eq` and `Papers.arxiv_2402_13083.exists_vecMulVec_star_not_minusLE_of_mulVec_eq` in `Papers/arxiv_2402_13083/Defs.lean`.
4. **Repaired statements**:
   - `Papers.arxiv_2402_13083.ketBra_clmMinusLE_iff` (general Hilbert space $B(\mathcal{H})$ with $y = A^\ast z$),
   - `Papers.arxiv_2402_13083.vecMulVec_star_minusLE_iff` (general $A \in M_n(\mathbb{F})$ with $y = A^H z$), and
   - `Papers.arxiv_2402_13083.vecMulVec_star_self_minusLE_iff` (Hermitian $A \in H_n(\mathbb{F})$ with $x = A z$, covering all downstream applications to $H_n^+(\mathbb{F})$).

---

### 2. Sign Positivity for Pointwise Coordinate-Vertex Fixing in Lemma 3.3

1. **Source location**: `MPO-PSD1.tex` (`arXiv:2402.13083v1`), Section 3, Lemma 3.3, lines 432–433:
   > *"Let $\Phi \colon \mathbb{R}^2 \to \mathbb{R}^2$ be a bijection which maps concentric ellipses into concentric ellipses and its restriction to the unit circle $\mathbf{K}$ equals $x \mapsto T x / \|T x\|$ for some invertible diagonal matrix $T = \mathrm{diag}(\mu, \lambda)$. Then, $\Phi$ fixes $\mathbf{K}$ set-wise and fixes the points $(\pm 1, 0)$ and $(0, \pm 1)$. Moreover, it leaves the interior of the unit circle invariant."*
2. **Statement discrepancy**: Take $\Phi(x) = -x$ on $\mathbb{R}^2$ and $T = \mathrm{diag}(-1, -1)$ ($\mu = \lambda = -1 \ne 0$). Then $T$ is an invertible diagonal matrix, $\Phi$ is a bijection mapping every concentric ellipse onto itself, and $\Phi(x) = -x = T x / \|T x\|$ on $\mathbf{K}$, while $\Phi(1, 0) = (-1, 0) \ne (1, 0)$ and $\Phi(0, 1) = (0, -1) \ne (0, 1)$. Setwise invariance of $\{(\pm 1, 0)\}$, $\{(0, \pm 1)\}$, $\mathbf{K}$, and $\mathrm{int}\,\mathbf{K}$ holds for all nonzero $\mu, \lambda$, whereas pointwise fixing of $(\pm 1, 0)$ and $(0, \pm 1)$ uses $\mu > 0$ and $\lambda > 0$ (as subsequently normalized on line 669).
3. **Compiling Lean counterexample**: `Papers.arxiv_2402_13083.exists_bijective_mapsConcentricEllipses_not_fix_unitVec` in `Papers/arxiv_2402_13083/ConcentricEllipses.lean`.
4. **Repaired statements**:
   - `Papers.arxiv_2402_13083.mapsConcentricEllipses_unitCircle_diag_int_eq` (for all $\mu \ne 0, \lambda \ne 0$: proves $\Phi(\mathbf{K}) = \mathbf{K}$, setwise invariance of $\{(\pm 1, 0)\}$ and $\{(0, \pm 1)\}$, and $\Phi(\mathrm{int}\,\mathbf{K}) = \mathrm{int}\,\mathbf{K}$), and
   - `Papers.arxiv_2402_13083.mapsConcentricEllipses_unitCircle_pos_diag` (for $\mu > 0$ and $\lambda > 0$: additionally proves $\Phi(\pm 1, 0) = (\pm 1, 0)$ and $\Phi(0, \pm 1) = (0, \pm 1)$).

---

### 3. Symmetric Angle $\phi = \pi/4$ in Equation `(10)` of the Proof of Lemma 3.6

1. **Source location**: `MPO-PSD1.tex` (`arXiv:2402.13083v1`), Section 3, closing remark in the proof of Lemma 3.6, equation `(10)`, lines 981–986:
   > *"Let us remark for the future use that with this $\gamma$ we have $v = (b_0 - 1)(1 + t^2)$ and $u = (a_0 - 1)(1 + t^2)$, which implies that the parameters of a touching ellipse (with $t = \tan\phi$) are $a = a_0(1 + t^2) - t^2$, $b = b_0(1 + t^2) - t^2$."*
2. **Statement discrepancy**: Lemma 3.6 itself (`(a_0 - 1)/(b_0 - 1) = \gamma^2`, lines 950–956) holds as stated. At the single angle $\phi = \pi/4$ ($t = \tan\phi = 1$, where $1 - t^4 = 0$), $\arctan(\gamma \tan\phi) = \arctan(\gamma \cot\phi)$ so the four tilted ellipses $\widehat{E_1}, \widehat{E_2}, \widehat{E_3}, \widehat{E_4}$ coincide pairwise ($\widehat{E_1} = \widehat{E_3}$ and $\widehat{E_2} = \widehat{E_4}$). For $a_0 = b_0 = 2$, $\gamma = 1$, and $\phi = \pi/4$, the standard ellipse $4 x^2 + \frac{5}{2} y^2 = 1$ lies inside and touches all four $\widehat{E_i}$, whereas equation `(10)` gives $a = b = 3 \ne 4$.
3. **Compiling Lean counterexample**: `Papers.arxiv_2402_13083.exists_touches_tiltedUnitEllipses_pi_div_four_ne_params` in `Papers/arxiv_2402_13083/TiltedTangency.lean`.
4. **Repaired statements**:
   - `Papers.arxiv_2402_13083.div_sub_one_eq_sq_of_forall_exists_standardEllipse_touches` (Lemma 3.6 as stated), and
   - `Papers.arxiv_2402_13083.eq_params_of_touches_tiltedUnitEllipses` (equation `(10)` for all $\phi \in (0, \pi/2)$ with $\phi \ne \pi/4$; in Step 10 of `EllipseRigidity.lean`, the circle image formula `(11)` is then deduced for all $r > 4$, including $r = 7$ corresponding to $\phi = \pi/4$, via strict Loewner containment across $r' \ne 7$).

---

### 4. Pointwise Antipodal Sign Freedom Off the Unit Circle in Section 3 Steps 12–15

1. **Source location**: `MPO-PSD1.tex` (`arXiv:2402.13083v1`), Section 3 overview (lines 665–670) and Step 15 conclusion (line 1099):
   > *"Within a sequence of steps we will show that $\lambda = \mu$ and that $\Phi$ fixes all the points from $\mathbb{R}^2$."* (line 670)
   > *"Moreover, from the equation for $\Phi$, we see that $\Phi(x + i y) = x + i y$ is the identity."* (line 1099)
2. **Statement discrepancy**: Every concentric ellipse $E_Q = \{x \in \mathbb{R}^2 : x^T Q x = 1\}$ is centrally symmetric ($-x \in E_Q \iff x \in E_Q$). Step 11 (line 1010, equation `(12)`) determines $\Phi(z)$ up to a pointwise sign $\pm$, which Steps 12–15 omit. Explicitly, for $\mu = \lambda = 1$ ($T = I_2$), the involutive bijection
   $$\Phi(x) = \begin{cases} -x & \text{if } \|x\| = \tfrac{1}{2}, \\ x & \text{if } \|x\| \ne \tfrac{1}{2} \end{cases}$$
   maps every concentric ellipse $E_Q$ onto $E_Q$ itself, maps $\mathrm{int}\,\mathbf{K}$ onto $\mathrm{int}\,\mathbf{K}$, and equals $x = T x / \|T x\|$ on $\mathbf{K}$, while $\Phi(\tfrac{1}{2}, 0) = (-\tfrac{1}{2}, 0) \ne (\tfrac{1}{2}, 0)$.
3. **Compiling Lean counterexample**: `Papers.arxiv_2402_13083.exists_bijective_mapsConcentricEllipses_unitCircle_id_not_id` in `Papers/arxiv_2402_13083/EllipseRigidity.lean`.
4. **Repaired statements**:
   - `Papers.arxiv_2402_13083.eq_and_apply_eq_or_neg_of_mapsConcentricEllipses` (proving $\lambda = \mu$ and $\forall x \in \mathbb{R}^2,\; \Phi(x) = x \vee \Phi(x) = -x$) and `Papers.arxiv_2402_13083.eq_on_unitCircle2D_of_mapsConcentricEllipses` ($\forall x \in \mathbf{K},\; \Phi(x) = x$).
   - In Section 4 Step 6, planar vectors $x \in \mathbb{R}^2 \setminus \{0\}$ represent rank-one positive semidefinite matrices $x \otimes x^T = (-x) \otimes (-x)^T$, so the antipodal sign cancels identically and both **Theorem 2** and **Theorem 1** hold verbatim.
