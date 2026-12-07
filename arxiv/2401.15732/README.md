# An Advance in the Arithmetic of the Lie Groups as an Alternative to the Forms of the Campbell-Baker-Hausdorff-Dynkin Theorem (`arXiv:2401.15732v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of all definitions, operator transformation tables, main theorems,
corollaries, twelve three-operator factorization orderings, and quantum spin-$1/2$ / $\mathfrak{so}(3)$
models from Sunghyun Kim, Zhichen Liu, and Richard A. Klemm, *"An advance in the arithmetic of the
Lie groups as an alternative to the forms of the Campbell-Baker-Hausdorff-Dynkin theorem"*
(`arXiv:2401.15732v1`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

1. **Table III, Rows 1 and 2 (`main.tex`, Table III, lines 470 and 478 of `arXiv:2401.15732v1`) — Rightmost exponent subscript `-p_2` printed in place of `-p_3`**
   - **Source text**: In Section IV, Table III presents the eight product transformations of $\mathrm{e}^{\mathbf{V}(\mathbf{X}, \mathbf{Y}, \mathbf{Z})} = \mathrm{e}^{a\mathbf{X} + b\mathbf{Y} + c\mathbf{Z}}$ obtained by cyclic permutations of $\{\mathbf{X}, \mathbf{Y}, \mathbf{Z}\}$ and $\{a, b, c\}$ from Table II. In the first two rows of Table III, the outer transformation parameter is $p_3 = \frac{1}{\kappa}\tan^{-1}(c/b)$ and the leftmost factor is $\mathrm{e}^{p_3\mathbf{X}}$, while the rightmost factor in the Equivalence column is printed with subscript $-p_2$ rather than $-p_3$:
     - Row 1 (line 470): $\mathrm{e}^{p_3\mathbf{X}}\mathrm{e}^{q_3\mathbf{Z}}\mathrm{e}^{r\mathbf{Y}}\mathrm{e}^{-q_3\mathbf{Z}}\mathrm{e}^{-p_2\mathbf{X}}$
     - Row 2 (line 478): $\mathrm{e}^{p_3\mathbf{X}}\mathrm{e}^{q'_3\mathbf{Z}}\mathrm{e}^{r\mathbf{X}}\mathrm{e}^{-q'_3\mathbf{Z}}\mathrm{e}^{-p_2\mathbf{X}}$
   - **Formalization note**: Since the first conjugation step transforms $\mathbf{V}$ by $\mathrm{e}^{-p_3\mathbf{X}} \mathbf{V} \mathrm{e}^{p_3\mathbf{X}}$, inverting that conjugation requires the matching right-hand factor $\mathrm{e}^{-p_3\mathbf{X}}$ (analogous to $\mathrm{e}^{p_4\mathbf{X}} \cdots \mathrm{e}^{-p_4\mathbf{X}}$ in rows 3–4 of Table III). Because $p_2 = -\frac{1}{\kappa}\tan^{-1}(a/b)$ and $p_3 = \frac{1}{\kappa}\tan^{-1}(c/b)$ have opposite signs for positive $a, b, c$, replacing $\mathrm{e}^{-p_3\mathbf{X}}$ by $\mathrm{e}^{-p_2\mathbf{X}}$ multiplies $\mathrm{e}^{\mathbf{V}}$ on the right by $\mathrm{e}^{(p_3 - p_2)\mathbf{X}} \neq 1$.
   - **Counterexample on genuine carriers**: For any 3-cyclic Lie triple $(\mathbf{X}, \mathbf{Y}, \mathbf{Z})$ with $\kappa = 1$ and $\mathbf{Z} \neq 0$ — and in particular on the concrete $3 \times 3$ real rotation generators $(\mathbf{X}, \mathbf{Y}, \mathbf{Z}) = (L_x, L_y, L_z) \in \mathfrak{so}(3) \subset M_3(\mathbb{R})$ (`Papers.arxiv_2401_15732.so3X`, `so3Y`, `so3Z`) — with positive scalars $a = 1, b = 1, c = 1$ (so $p_3 = \pi/4$ and $p_2 = -\pi/4$), the printed expressions with $\mathrm{e}^{-p_2\mathbf{X}}$ are not equal to $\mathrm{e}^{\mathbf{X} + \mathbf{Y} + \mathbf{Z}}$:
     - `Papers.arxiv_2401_15732.IsCyclicLieTriple.table3_row1_printed_p2_ne_exp` (`TwelveForms.lean`) and `Papers.arxiv_2401_15732.table3_row1_printed_p2_so3_ne_exp` (`Applications.lean`)
     - `Papers.arxiv_2401_15732.IsCyclicLieTriple.table3_row2_printed_p2_ne_exp` (`TwelveForms.lean`) and `Papers.arxiv_2401_15732.table3_row2_printed_p2_so3_ne_exp` (`Applications.lean`)
   - **Amended statements**: With the matching right-hand factor $\mathrm{e}^{-p_3\mathbf{X}}$, both identities hold as proved in `Papers.arxiv_2401_15732.IsCyclicLieTriple.exp_linearComb3_table3_row1`, `exp_linearComb3_table3_row2`, `exists_exp_linearComb3_eq_conj_X_Z_Y_sqrt`, and `exists_exp_linearComb3_eq_conj_X_Z_X_sqrt` (`Papers/arxiv_2401_15732/TwelveForms.lean`).

2. **Theorem 1, Corollary 1, and Tables II–III (`main.tex`, Section III–IV, Eqs. (11), (17)–(19), (22)–(24), (27)–(29), and (31)–(35)) — Non-degeneracy ($\kappa \neq 0$), $\tan^{-1}$ branch cut, and complex-coefficient conventions**
   - **Non-degeneracy ($\kappa \neq 0$)**: The closed-form parameter formulas such as $p = \frac{1}{\kappa}\tan^{-1}(b/a)$ (Eq. (17)) and $q_1 = -\frac{1}{\kappa}\tan^{-1}(c/\sqrt{a^2 + b^2})$ (Eq. (27)) implicitly require a nonzero structure constant $\kappa \neq 0$ (when $\kappa = 0$, the operators commute and conjugation acts trivially). All factorization theorems in `MainTheorem.lean` and `TwelveForms.lean` state `hκ : κ ≠ 0` explicitly.
   - **Principal branch of $\tan^{-1}$**: For the existential factorizations (`exists_exp_linearComb2_eq_conj_Z_X`, `exists_exp_linearComb2_eq_conj_Z_X_sqrt`, `exists_exp_linearComb3_eq_conj_Z_Y_X`, `exists_exp_linearComb3_eq_conj_Z_Y_X_sqrt`, `twelve_forms_exp_linearComb3_exists`, and their complex counterparts), the angle $\theta$ satisfying $\cos\theta = a/\sqrt{a^2 + b^2}$ and $\sin\theta = b/\sqrt{a^2 + b^2}$ (Eq. (18)) exists for all $a, b \in \mathbb{R}$ without sign restrictions. For the explicit closed-form $\tan^{-1}$ formulas (e.g., `exp_linearComb2_eq_conj_Z_X_arctan`, `exp_linearComb2_eq_conj_Z_Y_arctan`, `exp_linearComb3_eq_conj_Z_Y_X_arctan`, and `twelve_forms_exp_linearComb3_arctan`), the principal branch $\tan^{-1} : \mathbb{R} \to (-\pi/2, \pi/2)$ satisfies $\cos(\tan^{-1}(b/a)) = a/\sqrt{a^2 + b^2}$ only for $a > 0$ (whereas $a < 0$ yields $-a/\sqrt{a^2 + b^2}$ and $a = 0$ is singular); accordingly, the explicit $\tan^{-1}$ theorems carry the corresponding positivity hypotheses ($a > 0$, $b > 0$, $c > 0$ as needed for the denominators).
   - **Complex structure constant $\kappa \in \mathbb{C} \setminus \{0\}$**: In the complex-algebra versions (including $\kappa = \mathrm{i}$ for quantum spin operators), the linear-combination coefficients are taken to be real scalars $a, b, c \in \mathbb{R}$ with an optional common complex prefactor $\alpha \in \mathbb{C}$ (as in Eq. (2), where $\alpha = -\mathrm{i}$), avoiding complex null vectors where $a^2 + b^2 = 0$.

## Source & Attribution

- **Title**: An advance in the arithmetic of the Lie groups as an alternative to the forms of the
  Campbell-Baker-Hausdorff-Dynkin theorem
- **Authors**: Sunghyun Kim, Zhichen Liu, and Richard A. Klemm
- **Copyright**: Copyright © 2024 Sunghyun Kim, Zhichen Liu, and Richard A. Klemm (retained under
  the Creative Commons Attribution 4.0 International license).
- **Source**: `arXiv:2401.15732v1` (<https://arxiv.org/abs/2401.15732>), published in
  *Physica Scripta* vol. 99, 08219 (2024), DOI: <https://doi.org/10.1088/1402-4896/ad5e11>; staged
  LaTeX source in `main.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original paper and this adaptation are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2401_15732.lean`
  and `Papers/arxiv_2401_15732/*.lean`) and its accompanying documentation (`README.md`,
  `## Formalization Notes`) are an AI-generated formalization adapted from the source preprint, translating and
  formalizing the mathematical statements and proofs into Lean 4. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Mathematical Summary

For a triple of operators $\{\mathbf{O}_\mu\} = \{\mathbf{X}, \mathbf{Y}, \mathbf{Z}\}$ in a
complete normed algebra satisfying the 3-cyclic Lie commutator relation (Definition 1, Eq. (8))
$$[\mathbf{O}_\mu, \mathbf{O}_\nu] = \kappa \varepsilon_{\mu\nu\lambda}\mathbf{O}_\lambda$$
with structure constant $\kappa \neq 0$, the adjoint exponential transformation (Definition 2, Eq. (10))
$$\mathbf{O}_\nu \mapsto \mathrm{e}^{-p\mathbf{O}_\mu}\mathbf{O}_\nu\mathrm{e}^{p\mathbf{O}_\mu}$$
admits the Hadamard Taylor commutator expansion (Eqs. (12)–(14)) and acts as a rotation in the
plane spanned by the other two basis operators (Table I), e.g.,
$$\mathrm{e}^{-p\mathbf{Z}}\mathbf{X}\mathrm{e}^{p\mathbf{Z}}
  = \mathbf{X}\cos(\kappa p) - \mathbf{Y}\sin(\kappa p), \qquad
  \mathrm{e}^{-p\mathbf{Z}}\mathbf{Y}\mathrm{e}^{p\mathbf{Z}}
  = \mathbf{Y}\cos(\kappa p) + \mathbf{X}\sin(\kappa p).$$
Using this rotational conjugation in place of the infinite Campbell–Baker–Hausdorff–Dynkin series:

1. **Theorem 1 (Eq. (11); Real & Complex $\kappa$)**: For any linear combination
   $\mathbf{U}(\mathbf{X}, \mathbf{Y}) = a\mathbf{X} + b\mathbf{Y}$, there exist scalars $p$ and
   $q = \sqrt{a^2 + b^2}$ (given for $a > 0$ by $p = \frac{1}{\kappa}\tan^{-1}(b/a)$, Eq. (17)) such that
   $$\mathrm{e}^{a\mathbf{X} + b\mathbf{Y}}
     = \mathrm{e}^{p\mathbf{Z}}\mathrm{e}^{q\mathbf{X}}\mathrm{e}^{-p\mathbf{Z}},$$
   and analogously $\mathrm{e}^{a\mathbf{X} + b\mathbf{Y}} =
   \mathrm{e}^{p'\mathbf{Z}}\mathrm{e}^{q\mathbf{Y}}\mathrm{e}^{-p'\mathbf{Z}}$ with
   $p' = -\frac{1}{\kappa}\tan^{-1}(a/b)$ for $b > 0$ (Eqs. (22)–(23)). Both the real case ($\kappa \in \mathbb{R}
   \setminus \{0\}$) and the complex case ($\kappa \in \mathbb{C} \setminus \{0\}$, including
   $\kappa = \mathrm{i}$ for quantum spin operators) are proved.
2. **Corollary 1 (Eq. (24)) & Twelve Factorizations (Tables II and III)**: For any
   three-operator linear combination
   $\mathbf{V}(\mathbf{X}, \mathbf{Y}, \mathbf{Z}) = a\mathbf{X} + b\mathbf{Y} + c\mathbf{Z}$,
   iterated conjugation with $r = \sqrt{a^2 + b^2 + c^2}$ yields
   $$\mathrm{e}^{a\mathbf{X} + b\mathbf{Y} + c\mathbf{Z}}
     = \mathrm{e}^{p_1\mathbf{Z}}\mathrm{e}^{q_1\mathbf{Y}}\mathrm{e}^{r\mathbf{X}}
       \mathrm{e}^{-q_1\mathbf{Y}}\mathrm{e}^{-p_1\mathbf{Z}}$$
   together with all twelve distinct five-factor exponential decompositions in Table II (first
   transforming with respect to $\mathbf{Z}$) and Table III (first transforming with respect to
   $\mathbf{X}$ or $\mathbf{Y}$ via cyclic permutations).
3. **Physical Spin and Rotation Models**: The formalization instantiates `IsCyclicLieTriple` and
   the main factorization theorems on the real 3D rotation generators in Mathlib's
   `LieAlgebra.Orthogonal.so (Fin 3) ℝ` ($\kappa = 1$), the quantum spin-$1/2$ operators
   $\bm{J}_x, \bm{J}_y, \bm{J}_z \in M_2(\mathbb{C})$ ($\kappa = \mathrm{i}$ in units of $\hbar$)
   constructed from `TauCeti.pauli`, the skew-Hermitian $\mathfrak{su}(2)$ basis, and the
   transition operator in Gottfried's magnetic resonance spin wave function $\Psi(t)$ (Section I,
   Eqs. (1)–(2)), both for arbitrary spin triples and concretely for spin-$1/2$.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2401_15732`.

| Source location (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section I, Eqs. (1)–(2) | `Applications.lean` | `gottfriedTransitionFactorOp`, `IsCyclicLieTriple.exists_gottfriedTransitionFactorOp_eq_conj`, `gottfriedTransitionFactor`, `gottfriedWaveFunction`, `gottfriedTransitionFactor_eq_exp_linearComb2`, `exists_gottfriedTransitionFactor_eq_conj`, `exists_gottfriedWaveFunction_eq_conj`, `exists_gottfriedTransitionFactor_eq_conj_su2` |
| Section II, Eqs. (6)–(7) | `Defs.lean`, `Applications.lean` | `exists_exp_linearComb2_ne_exp_mul_exp`, `IsCyclicLieTriple.exists_exp_linearComb2_ne_exp_mul_exp`, `exists_exp_linearComb2_so3_ne_exp_mul_exp` |
| Section III, Def. 1 & Eqs. (8)–(9) | `Defs.lean`, `Applications.lean` | `leviCivita3`, `basisOp`, `IsCyclicLieTriple`, `isCyclicLieTriple_iff_forall_lie_basisOp`, `jacobi_identity`, `isCyclicLieTriple_so3`, `isCyclicLieTriple_spinHalf`, `isCyclicLieTriple_su2` |
| Section III, Def. 2 & Eqs. (10), (15), (20)–(21), (30) | `Defs.lean` | `expTransform`, `linearComb2`, `linearComb3`, `expTransform_pow_right`, `expTransform_exp_right`, `exp_eq_conj_of_expTransform_eq`, `exp_eq_double_conj_of_expTransform_eq` |
| Section III, Eqs. (12)–(14) & Table I | `MainTheorem.lean` | `hasDerivAt_expTransform`, `deriv_expTransform_zero`, `iteratedDeriv_expTransform`, `iteratedDeriv_expTransform_zero`, `hasSum_expTransform_taylor`, `expTransform_eq_tsum_taylor`, `IsCyclicLieTriple.taylorTerm_two_mul`, `taylorTerm_two_mul_add_one`, `expTransform_X_Y` through `expTransform_Z_Y` (real & complex) + `expTransform_self` |
| Section III, Theorem 1 (Eq. (11)) & Eqs. (16)–(23) | `MainTheorem.lean` | `IsCyclicLieTriple.expTransform_Z_linearComb2`, `exists_exp_linearComb2_eq_conj_Z_X`, `exists_exp_linearComb2_eq_conj_Z_X_sqrt`, `exp_linearComb2_eq_conj_Z_X_arctan`, `exists_exp_linearComb2_eq_conj_Z_Y_sqrt`, `exp_linearComb2_eq_conj_Z_Y_arctan`, `exists_exp_linearComb2_eq_conj_Z_X_smul_complex`, `exists_exp_linearComb2_eq_conj_Z_X_complex`, `exp_linearComb2_eq_conj_Z_X_arctan_complex` |
| Section III, Corollary 1 (Eq. (24)) & Eqs. (25)–(30) | `MainTheorem.lean` | `IsCyclicLieTriple.expTransform_Z_linearComb3_arctan_X`, `expTransform_Y_add_Z`, `expTransform_Y_sqrt_X_add_Z_arctan`, `exists_exp_linearComb3_eq_conj_Z_Y_X`, `exists_exp_linearComb3_eq_conj_Z_Y_X_sqrt`, `exp_linearComb3_eq_conj_Z_Y_X_arctan`, `exists_exp_linearComb3_eq_conj_Z_Y_X_complex`, `exp_linearComb3_eq_conj_Z_Y_X_arctan_complex` |
| Section IV, Eqs. (31)–(35), Table II & Table III | `TwelveForms.lean`, `Applications.lean` | `paramR`, `paramP1`–`paramP6`, `paramQ1`–`paramQ6`, `paramQ1'`–`paramQ6'`, `IsCyclicLieTriple.exp_linearComb3_table2_row1`–`row4`, `exp_linearComb3_table3_row1`–`row8`, `twelve_forms_exp_linearComb3_arctan`, `twelve_forms_exp_linearComb3_exists`, `table3_row1_printed_p2_ne_exp`, `table3_row2_printed_p2_ne_exp`, `table3_row1_printed_p2_so3_ne_exp`, `table3_row2_printed_p2_so3_ne_exp` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2401_15732`
- `lake exe axioms --module Papers.arxiv_2401_15732`
- See [Formalization Notes](#formalization-notes) for details on source typographical repairs and conventions.
