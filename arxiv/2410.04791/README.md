# Streets–Tian Conjecture on Lie Algebras with Codimension $2$ Abelian Ideals

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> Kexiang Cao and Fangyang Zheng, *"Streets-Tian Conjecture on Lie algebras with codimension $2$
> abelian ideals"*, `arXiv:2410.04791v1` (`https://arxiv.org/abs/2410.04791`).

## Source & Attribution

- **Title**: *Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals*
- **Author(s)**: Kexiang Cao, Fangyang Zheng
- **Copyright**: Copyright © 2024 Kexiang Cao, Fangyang Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04791 (`arXiv:2410.04791v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, and proposition in `main.tex` (`arXiv:2410.04791v1`,
compiled lines 1–832) is proved in full under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero external axioms, zero conjectures, and zero `sorry`s:

- **Proposition 1 (Section 1, `main.tex:148–150`)**: proved at the compact complex manifold level
  (`Papers.arxiv_2410_04791.exists_kahler_of_lieComplexQuotient_of_isHermitianSymplecticManifold`,
  `exists_kahler_of_lieComplexQuotient_of_isHermitianSymplecticForm`,
  `exists_kahler_of_lieComplexQuotient_of_taming`, and their `Γ \ G` specializations) as well as at
  the Lie-algebraic level (`exists_isKahlerMetric_of_isHermitianSymplecticMetric`), including Milnor's
  unimodularity theorem for compact quotients `Γ \ G`, Belgun / Enrietti–Fino–Vezzoni symmetrization,
  and left-invariant Kähler descent.
- **3-step solvability observation (`main.tex:154`)**: proved in
  `derivedSeries_three_eq_bot_of_codimensionTwo` and `isSolvable_of_codimensionTwo_abelianIdeal`.
- **Lemma 1 (Section 2, `main.tex:226–249`)**: skew-symmetric matrix characterization (eq. (5))
  of left-invariant Hermitian-symplectic metrics (`isHermitianSymplecticMetric_iff_exists_skewMatrix`).
- **Lemma 2 (Section 2, `main.tex:253–263`)**: vanishing of `d`-exact strongly nonnegative
  `(p,p)`-forms on compact Hermitian-symplectic manifolds (`eq_zero_of_isHermitianSymplecticManifold_of_exact`)
  and its Lie-algebraic Chevalley–Eilenberg counterpart (`not_exact_diag_oneOne_of_isUnimodular_isHermitianSymplectic`).
- **Lemma 3 (Section 3, `main.tex:310–317`)**: admissible-frame structure-constant relations
  (Lemma 3 and eqs. (6)–(16)).
- **Lemma 4 (Section 4, `main.tex:384–403`)**: block Hermitian-symplectic equations
  (eqs. (17)–(22)).
- **Case 1 & Case 2 (`main.tex:406–519`)**: elimination of the non-abelian quotient case (`NonAbelianVanishing.lean`),
  rank reduction $r_0 = 0$ in the abelian quotient case (`AbelianReduction.lean`), simultaneous unitary
  diagonalization, and explicit Kähler frame construction in the $r_0 = 0$ case (`AbelianKahler.lean`).

Two minor computational discrepancies in Section 4 of `arXiv:2410.04791v1` (`main.tex:468` and
`main.tex:513–517`) are documented with compiling Lie-algebraic counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes) and [ErrataWitnesses.lean](Papers/arxiv_2410_04791/ErrataWitnesses.lean).

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2410_04791.lean](Papers/arxiv_2410_04791/) | Root export importing all 16 submodules |
| [HermitianLieAlgebra.lean](Papers/arxiv_2410_04791/HermitianLieAlgebra.lean) | Integrable complex structures, `(1,0)/(0,1)` splittings, Hermitian/Kähler/HS metrics, frames, structure equations, unimodularity |
| [ChernTorsion.lean](Papers/arxiv_2410_04791/ChernTorsion.lean) | Chern torsion vanishing (`isKahlerMetric_iff_chernTorsion_eq_zero`), frame metric construction, unitary frame change, and Lemma 1 |
| [CodimensionTwoIdeal.lean](Papers/arxiv_2410_04791/CodimensionTwoIdeal.lean) | $\mathfrak{a}_J$, admissible unitary frames, and Lemma 3 (admissible-frame structure-constant relations) |
| [BracketConstants.lean](Papers/arxiv_2410_04791/BracketConstants.lean) | Block matrices $E_\alpha, V_\alpha, Y_\alpha$, real constants $(a,b,c,c',d',\sigma)$, Jacobi & unimodularity identities (eqs. (9)–(16)) |
| [AdaptedFrames.lean](Papers/arxiv_2410_04791/AdaptedFrames.lean) | Non-abelian filtration (`generic`/`half-generic`/`degenerate`), abelian rank $r_0 \le 2$, and adapted frame existence |
| [HermitianSymplecticSystem.lean](Papers/arxiv_2410_04791/HermitianSymplecticSystem.lean) | Lemma 4: tail Chern torsion vanishing and block equations (eqs. (17)–(22)) |
| [UnimodularVanishing.lean](Papers/arxiv_2410_04791/UnimodularVanishing.lean) | Chevalley–Eilenberg Leibniz rule, unimodular top-form exact vanishing, and diagonal `(1,1)` obstruction |
| [AbelianReduction.lean](Papers/arxiv_2410_04791/AbelianReduction.lean) | Case 2 rank reduction forcing $r_0 = 0$ (`rankAbelianCase_eq_zero_of_isHermitianSymplecticMetric`) |
| [NonAbelianVanishing.lean](Papers/arxiv_2410_04791/NonAbelianVanishing.lean) | Case 1 (`L / 𝔞` non-abelian) non-existence of Hermitian-symplectic metrics (`not_isHermitianSymplecticMetric_of_nonabelian`) |
| [CompactManifold.lean](Papers/arxiv_2410_04791/CompactManifold.lean) | Manifold-level `IsHermitianSymplecticForm`, `IsHermitianSymplecticManifold`, `(2,0)`-characterization, and taming equivalence |
| [CompactVanishing.lean](Papers/arxiv_2410_04791/CompactVanishing.lean) | Pointwise positivity algebra and compact manifold Lemma 2 |
| [LieQuotient.lean](Papers/arxiv_2410_04791/LieQuotient.lean) | Discrete quotient manifolds `Γ \ G`, smooth form descent, and left-invariant almost complex structures |
| [LieSymmetrization.lean](Papers/arxiv_2410_04791/LieSymmetrization.lean) | Milnor unimodularity, Belgun/EFV symmetrization, and left-invariant Kähler descent |
| [AbelianKahler.lean](Papers/arxiv_2410_04791/AbelianKahler.lean) | Simultaneous unitary diagonalization, $r_0 = 0$ Kähler frame perturbation, and Lie-algebraic Streets–Tian theorem |
| [MainTheorem.lean](Papers/arxiv_2410_04791/MainTheorem.lean) | 3-step solvability (`main.tex:154`) and manifold-level Proposition 1 |
| [ErrataWitnesses.lean](Papers/arxiv_2410_04791/ErrataWitnesses.lean) | Explicit 4D/6D Lie algebra counterexamples & sharp repairs for Section 4 discrepancies and joint non-vacuity check |
| [Formalization Notes](#formalization-notes) | Statement and computational discrepancies in `arXiv:2410.04791v1` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2410_04791
lake exe axioms --module Papers.arxiv_2410_04791
```

## Formalization Notes

Statement and computational discrepancies identified while formalizing Kexiang Cao and Fangyang
Zheng, *"Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals"*
(`arXiv:2410.04791v1`, `main.tex`). Both items are computational
slips in intermediate Section 4 formulas whose conclusions remain true after the sharp corrections
verified below.

### 1. Subcase 2 $\tilde{E}_1$ Coefficient Exponent (`main.tex:468`)

- **Source statement (`main.tex`, Section 4, lines 464–468)**:
  In Case 2 Subcase 2 ($c' = 0$, $b \neq 0$), after setting $U = \delta' \begin{bmatrix} 1 & t \\ t & 1 \end{bmatrix}$ with $t = i\delta / \delta'$ and computing
  $$\tilde{E}_\beta = \sum_{\beta_1} U_{\beta\beta_1} (U E_{\beta_1} U^\ast) = (U_{\beta 1}\kappa - U_{\beta 2} t\kappa)\frac{1}{\delta'^2} \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix},$$
  line 468 writes
  $$\tilde{E}_1 = \frac{\kappa}{\delta'^4} \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}, \qquad \tilde{E}_2 = 0.$$
- **Discrepancy**:
  Since $\delta'^2 = 1 - \delta^2$ and $t = i\delta / \delta'$, one has $\delta'^2 (1 - t^2) = 1$, so
  $$U_{11}\kappa - U_{12} t\kappa = \delta' (1 - t^2) \kappa = \frac{\kappa}{\delta'}.$$
  Multiplying by $\frac{1}{\delta'^2}$ gives the exact coefficient $\frac{\kappa}{\delta'^3}$, rather
  than $\frac{\kappa}{\delta'^4}$. The contradiction used on lines 469–471 only requires
  $\tilde{D}^1_{21} \neq 0$, which holds whenever $b \neq 0$ and $\delta' > 0$.
- **Compiling witness and sharp repair**:
  In [ErrataWitnesses.lean](Papers/arxiv_2410_04791/ErrataWitnesses.lean), `Witness4` constructs a $4$-dimensional
  unimodular real Lie algebra (`[Jx, x] = y`) with codimension-$2$ abelian ideal $\mathfrak{a}$,
  abelian quotient, integrable $J$, Hermitian metric with $\delta = 1/2$ and
  $\delta' = \sqrt{3}/2 \neq 1$, and Subcase 2 constants ($a = c = c' = d' = \sigma = 0$, $b = 1$).
  Theorem `erratum1_subcase2_exponent_counterexample` proves
  $$\tilde{E}_1 = \frac{\kappa}{\delta'^3} \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}, \qquad \tilde{E}_2 = 0, \qquad \tilde{D}^1_{21} \neq \frac{\kappa}{\delta'^4}.$$
  The rank-reduction proof in [AbelianReduction.lean](Papers/arxiv_2410_04791/AbelianReduction.lean) (`rankAbelianCase_eq_zero_of_isHermitianSymplecticMetric`) uses the exact $\delta'^{-3}$ expression.

### 2. Kähler Perturbation Sign in Case 2, $r_0 = 0$ (`main.tex:513–517`)

- **Source statement (`main.tex`, Section 4, lines 513–517)**:
  With $v^\beta_\alpha = D^\beta_{r\alpha}$ and $Y_\alpha = (D^s_{r\alpha})$ (so $v^\beta_\alpha = Y_\alpha \bar{a}_\beta$ for $a_\beta \in \mathbb{C}^{n-2}$ at line 513), line 515 defines the perturbed frame
  $$\tilde{e}_\alpha = e_\alpha + \sum_{i=3}^n a_{\alpha i} e_i \quad (1 \le \alpha \le 2), \qquad \tilde{e}_i = e_i \quad (3 \le i \le n),$$
  and line 517 claims $\tilde{Y}_\alpha = Y_\alpha$ and $\tilde{v}^\beta_\alpha = v^\beta_\alpha - Y_\alpha \bar{a}_\beta = 0$.
- **Discrepancy**:
  Under the unitary coframe convention $D^j_{ik} = \bar{\varphi}_i([\bar{e}_j, e_k])$, shifting $e_\alpha$ to $e_\alpha + \sum_{s=3}^n a_{\alpha s} e_s$ shifts $\bar{e}_\beta$ by $+\sum_{s=3}^n \bar{a}_{\beta s} \bar{e}_s$ while keeping $\bar{\varphi}_r = \bar{\varphi}_r^0$ along $[\bar{e}_s, e_\alpha]$ and annihilating $[\bar{e}_\beta, e_s]$ under $\bar{\varphi}_r$ (since $[\bar{e}_j, e_s] \in \mathfrak{g}^{1,0}$). Consequently, the plus-sign perturbation gives
  $$\tilde{v}^\beta_\alpha = v^\beta_\alpha + Y_\alpha \bar{a}_\beta = 2 v^\beta_\alpha,$$
  which does not vanish whenever $v^\beta_\alpha \neq 0$, leaving non-vanishing Chern torsion. Replacing the sign in line 515 with $\tilde{e}_\alpha = e_\alpha - \sum_{i=3}^n a_{\alpha i} e_i$ yields $\tilde{v}^\beta_\alpha = v^\beta_\alpha - Y_\alpha \bar{a}_\beta = 0$ and vanishing Chern torsion.
- **Compiling witness and sharp repair**:
  In [ErrataWitnesses.lean](Papers/arxiv_2410_04791/ErrataWitnesses.lean), `Witness6` constructs a $6$-dimensional
  non-nilpotent, unimodular, Hermitian-symplectic Lie algebra (`[Jx, x] = Ju`, `[Jx, u] = Ju`,
  `[Jx, Ju] = -u`) with codimension-$2$ abelian ideal, abelian quotient, and rank $r_0 = 0$,
  equipped with an admissible frame satisfying $v^\beta_\alpha = Y_\alpha \bar{a}_\beta$ for
  $a_1 = 1$, $a_2 = 0$:
  - `erratum2_plus_sign_not_kahler` proves that the plus-sign perturbation produces
    $\tilde{v}^1_1(0) = 2/\sqrt{2} \neq 0$ and Chern torsion component $\tilde{T}^0_{02} = 2/\sqrt{2} \neq 0$,
    so the associated metric is **not** Kähler.
  - `erratum2_minus_sign_kahler` proves that the repaired minus-sign perturbation produces
    $\tilde{v} = 0$, $\tilde{T} = 0$, and a genuine Kähler metric.
  The main Kähler construction in [AbelianKahler.lean](Papers/arxiv_2410_04791/AbelianKahler.lean) (`exists_isKahlerMetric_of_abelian_rank_zero`) formalizes this repaired minus-sign perturbation.
