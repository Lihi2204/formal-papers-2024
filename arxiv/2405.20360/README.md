# A Note on the Dual of $L_1$ for General Measure Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alok Goswami and B. V. Rao**, *"A Note on the Dual of $L_1$ for general
measure spaces"* (`arXiv:2405.20360v1`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing
Alok Goswami and B. V. Rao, *"A Note on the Dual of $L_1$ for general measure spaces"*
(`arXiv:2405.20360v1`).

### 1. Connective in the Piecewise Definition of $g_A$ (`main.tex`, lines 90–91)

- **Compiled source location (`arXiv:2405.20360v1`)**: `main.tex`, lines 90–91 (first unit-square
  example on $\Omega = [0, 1] \times [0, 1]$ with Borel $\sigma$-field $\mathcal{A}$ and
  cross-section measure $\mu(A) = \sum_x \lambda(A_x^v) + \sum_y \lambda(A_y^h)$).
- **Source text**: Given sequences $(x_i : i \ge 1)$ and $(y_j : j \ge 1)$ outside which
  $\lambda(A_x^v) = 0$ and $\lambda(A_y^h) = 0$, lines 90–91 define $g_A$ on $A \in \mathcal{S}$ by:
  > "$g_A(x,y) = 0$, if $x \neq x_i$ for all $i$ or if $y \neq y_j$ for all $j$ or if
  > $(x,y) = (x_i,y_j)$ for some $(i,j)$. For all other points, put $g_A(x,y) = y$ if $x = x_i$
  > for some $i$ and $g_A(x,y) = x$ if $y = y_j$ for some $j$."
- **Note**: In line 90, the connective between "$x \neq x_i$ for all $i$" and
  "$y \neq y_j$ for all $j$" is written as `"or if"` rather than `"and"`. Read literally as a
  three-way disjunction, every point $(x, y) \in [0, 1] \times [0, 1]$ satisfies at least one of
  $x \notin \{x_i : i \ge 1\}$, $y \notin \{y_j : j \ge 1\}$, or
  $(x, y) \in \{(x_i, y_j) : i, j \ge 1\}$, leaving no remaining points for line 91 and making the
  literal function identically $0$ on every $A \in \mathcal{S}$. Because the bounded linear
  functional $T$ satisfies $T(\mathbf{1}_{\{0\} \times [0, 1]}) = \int_0^1 y \, \mathrm{d}y = 1/2
  \neq 0$, the identically zero germ does not represent $T$.
- **Lean counterexample**: In `Papers/arxiv_2405_20360/CrossSectionExample.lean`:
  - `Papers.arxiv_2405_20360.crossSection_literal_or_condition_trivial` and
    `Papers.arxiv_2405_20360.crossSectionLiteralOrSliceFn_eq_zero` show that the literal
    disjunction holds at every point $(x, y) \in [0, 1]^2$ for any sequences $(x_i), (y_j)$,
    forcing the literal slice function to vanish identically;
  - `Papers.arxiv_2405_20360.crossSectionFunctional_zeroLineIndicator` and
    `Papers.arxiv_2405_20360.zero_germ_toDual_ne_crossSectionFunctional` show on the genuine Borel
    cross-section measure space $([0, 1]^2, \mathcal{A}, \mu)$ that
    $T(\mathbf{1}_{\{0\} \times [0, 1]}) = 1/2 \neq 0$, so `(0 : MeasureGerm crossSectionMeasure)`
    does not induce $T$.
- **Formalized statement**: Replacing the first `"or if"` with `"and"` — setting $g_A(x, y) = 0$
  when ($x \neq x_i$ for all $i$ **and** $y \neq y_j$ for all $j$) or when $(x, y) = (x_i, y_j)$ for
  some $(i, j)$ — partitions $A$ into four disjoint Borel sets matching line 91 and yields
  `Papers.arxiv_2405_20360.crossSectionSliceFn` and `Papers.arxiv_2405_20360.crossSectionGerm`,
  for which `Papers.arxiv_2405_20360.crossSectionGerm_toDual` proves $T_G = T$.

## Source & Attribution

- **Title**: A Note on the Dual of $L_1$ for general measure spaces
- **Authors**: Alok Goswami and B. V. Rao
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the
  CC0 1.0 Universal Public Domain Dedication (2024).
- **Source**: https://arxiv.org/abs/2405.20360 (`arXiv:2405.20360v1`, `math.FA`, submitted
  2024-05-30)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication —
  https://creativecommons.org/publicdomain/zero/1.0/ (legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis, without warranties
  or conditions of any kind, as set forth in Section 4(b) of the CC0 1.0 Universal legal code
  (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2405.20360/`, the
  umbrella module `Papers/arxiv-2405.20360.lean`, and `README.md` are an AI-generated
  formalization adapted from the preprint `arXiv:2405.20360v1`. No endorsement by, or affiliation
  with, the original authors is implied.

## Mathematical Scope

Every definition, proposition, theorem, remark, and counterexample in `arXiv:2405.20360v1` is
formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, and
`Quot.sound`), with no custom axioms, external pillar assumptions, or omitted sections:

1. **Germs and the Banach space $L_{\infty\infty}(\mu)$**: On any measure space
   $(\Omega, \mathcal{A}, \mu)$, let $\mathcal{S}$ be the family of $\sigma$-finite sets in
   $\mathcal{A}$. A germ $G = (g_A : A \in \mathcal{S})$ is a family of extended real-valued
   functions $g_A : A \to \overline{\mathbb{R}}$, each measurable with respect to the restricted
   $\sigma$-field on $A$, satisfying $\|G\| = \sup_{A \in \mathcal{S}} \|g_A\|_\infty < \infty$ and
   $g_A = g_B$ $\mu$-almost everywhere on $A \cap B$. Quotienting by slicewise almost-everywhere
   equivalence yields a complete normed vector space $L_{\infty\infty}(\mu)$.
2. **Isometric duality $L_1(\Omega, \mathcal{A}, \mu)^* \simeq L_{\infty\infty}(\mu)$**: Every germ
   class $[G] \in L_{\infty\infty}(\mu)$ defines a continuous linear functional
   $Tf = \int_F f g_F \, \mathrm{d}\mu$ on $L_1(\Omega, \mathcal{A}, \mu)$ (where
   $F = \{f \neq 0\} \in \mathcal{S}$) with $\|T\| = \|G\|$. Conversely, restricting any
   $T \in L_1(\Omega, \mathcal{A}, \mu)^*$ to each $\sigma$-finite set $A \in \mathcal{S}$ and
   applying the $\sigma$-finite $L_1$–$L_\infty$ representation theorem produces a consistent germ
   $G$ with $\|G\| = \|T\|$, establishing the linear isometric isomorphism
   `LInftyInfty μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ 1 μ)` (together with the `RCLike` extension covering
   complex function spaces).
3. **Borel cross-section counterexample on $[0, 1] \times [0, 1]$**: For the Borel measure
   $\mu(A) = \sum_x \lambda(A_x^v) + \sum_y \lambda(A_y^h)$ on $[0, 1]^2$, the functional
   $Tf = \sum_x \int f(x, y) y \, \mathrm{d}y + \sum_y \int f(x, y) x \, \mathrm{d}x$ is bounded of
   norm $1$, and its explicit piecewise germ cannot be represented by any Borel-measurable function
   $g$ on $[0, 1]^2$. (A minor `"or if"` vs `"and"` connective slip in the source formula for $g_A$
   on line 90 is documented in `## Formalization Notes`.)
4. **Global representation under $\sigma$-finite partitions**: If $\Omega = \bigsqcup_\alpha
   \Omega_\alpha$ is a pairwise disjoint union of $\sigma$-finite sets satisfying null determination
   ($A \in \mathcal{A}$ and $\mu(A \cap \Omega_\alpha) = 0$ for all $\alpha$ imply $\mu(A) = 0$) and
   local measurability ($A \cap \Omega_\alpha \in \mathcal{A}$ for all $\alpha$ implies
   $A \in \mathcal{A}$), then gluing $g|_{\Omega_\alpha} = g_{\Omega_\alpha}$ represents every germ
   by an $\mathcal{A}$-measurable function, respects germ equivalence up to $\mu$-almost-everywhere
   equality, and yields $L_\infty(\mu) \simeq L_1(\mu)^*$ (demonstrated on uncountable discrete
   $\mathbb{R}$ with counting measure).
5. **Horizontal-line counterexample to the Dunford–Schwartz remark**: Equipping $[0, 1]^2$ with the
   $\sigma$-field $\mathcal{A}$ of Borel sets $A$ such that $A$ or $A^c$ lies in countably many
   horizontal lines $\Omega_y = [0, 1] \times \{y\}$ and $\mu(A) = \sum_y \lambda(A_y^h)$, both
   conditions in the remark of Dunford and Schwartz [1957, Section IV.8.5, p. 290] hold while local
   measurability fails, and the germ of $Tf = \sum_y \int f(x, y) x \, \mathrm{d}x$ admits no single
   $\mathcal{A}$-measurable representative.

## Section-to-Module Mapping

| Source passage (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Lines 24–25, 31–51, 65–67 ($\sigma$-finite sets, germs, `~`, items (i)–(iv), representability) | `Papers/arxiv_2405_20360/Germ.lean` | `Papers.arxiv_2405_20360.IsSigmaFiniteSet`, `Papers.arxiv_2405_20360.SigmaFiniteSets`, `Papers.arxiv_2405_20360.MeasureGerm`, `Papers.arxiv_2405_20360.LInftyInfty`, `Papers.arxiv_2405_20360.MeasureGerm.IsRepresentable` |
| Lines 13–16, 28–29, 52–62 ($\sigma$-finite recall, scalar extension, items (v)–(viii)) | `Papers/arxiv_2405_20360/Duality.lean` | `Papers.arxiv_2405_20360.existsUnique_lp_top_representing_dual_of_sigmaFinite`, `Papers.arxiv_2405_20360.LInftyInfty.instCompleteSpace`, `Papers.arxiv_2405_20360.MeasureGerm.toDual`, `Papers.arxiv_2405_20360.MeasureGerm.ofDual`, `Papers.arxiv_2405_20360.LInftyInfty.dualOneEquiv`, `Papers.arxiv_2405_20360.ScalarLInftyInfty.dualOneEquiv` |
| Lines 65–98 (cross-section measure on $[0, 1]^2$ and non-representable germ) | `Papers/arxiv_2405_20360/CrossSectionExample.lean` | `Papers.arxiv_2405_20360.crossSectionMeasure`, `Papers.arxiv_2405_20360.crossSectionFunctional`, `Papers.arxiv_2405_20360.crossSectionGerm`, `Papers.arxiv_2405_20360.crossSectionGerm_toDual`, `Papers.arxiv_2405_20360.not_isRepresentable_crossSectionGerm` |
| Lines 18–26, 100–111 (partition conditions and global measurable representation) | `Papers/arxiv_2405_20360/Decomposition.lean` | `Papers.arxiv_2405_20360.IsSigmaFinitePartition`, `Papers.arxiv_2405_20360.HasNullDetermination`, `Papers.arxiv_2405_20360.HasLocalMeasurability`, `Papers.arxiv_2405_20360.MeasureGerm.glueOnPartition`, `Papers.arxiv_2405_20360.MeasureGerm.isRepresentedBy_glueOnPartition`, `Papers.arxiv_2405_20360.dualOneEquivLpTopOfPartition`, `Papers.arxiv_2405_20360.discreteReal_count_partition_witness` |
| Lines 113–122 (horizontal-line counterexample when local measurability fails) | `Papers/arxiv_2405_20360/HorizontalLineExample.lean` | `Papers.arxiv_2405_20360.HorizontalLineSquare`, `Papers.arxiv_2405_20360.horizontalLineMeasure`, `Papers.arxiv_2405_20360.hasCountableFiniteMeasureIntersections_horizontalLineSet`, `Papers.arxiv_2405_20360.hasNullDetermination_horizontalLineSet`, `Papers.arxiv_2405_20360.not_hasLocalMeasurability_horizontalLineSet`, `Papers.arxiv_2405_20360.horizontalLineFunctional`, `Papers.arxiv_2405_20360.not_isRepresentable_ofDual_horizontalLineFunctional`, `Papers.arxiv_2405_20360.dunford_schwartz_remark_counterexample` |
| Umbrella export | `Papers/arxiv-2405.20360.lean` | Re-exports all five modules above |
