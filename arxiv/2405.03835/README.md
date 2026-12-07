# Kannappan–Wilson and Van Vleck–Wilson Functional Equations on Semigroups (`arXiv:2405.03835v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Youssef Aserrar and Elhoucien Elqorachi, *Kannappan-Wilson and Van
Vleck-Wilson functional equations on semigroups* (`arXiv:2405.03835v1`), verified completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or
megatheorems.

## Formalization Notes

This section documents two minor boundary-case discrepancies in Corollary 3.5, Theorem 4.5, and
Corollary 4.6 of Youssef Aserrar and Elhoucien Elqorachi, *Kannappan-Wilson and Van Vleck-Wilson
functional equations on semigroups*, `arXiv:2405.03835v1` (DOI:
https://doi.org/10.1007/s10474-024-01433-y, *Acta Mathematica Hungarica*, 2024). Both items concern
boundary branches of the published classification lists where a solution family already analyzed in
the paper's proof text is omitted from the theorem or corollary summary. Repairing both statements
yields exact two-way `↔` characterizations on arbitrary semigroups without neutral elements,
accompanied by compiling counterexample witnesses on `TestSemigroup`.

---

### 1. Constant Solutions in Corollary 3.5 (Section 3.2, `arXiv:2405.03835v1`)

#### Source statement

For a semigroup $S$, an involutive automorphism $\sigma : S \to S$, and a fixed central element
$z_0 \in Z(S)$, Corollary 3.5 (for Eq. (2.5)) states that every solution $f : S \to \mathbb{C}$ of
Jensen's functional equation
\[
  f(xyz_0) + f(\sigma(y)xz_0) = 2f(x), \qquad x, y \in S
\]
has the form $f = \gamma_1 + A$, where $\gamma_1 \in \mathbb{C}$ is a constant and
$A : S \to \mathbb{C}$ is a **non-zero** additive function satisfying $A \circ \sigma = -A$ and
$A(z_0) = 0$.

#### Note

In the proof of Corollary 3.5, applying Theorem 3.3 with $g \equiv 1$ also admits:
- Family (1) of Theorem 3.3 ($f \equiv 0$, $g \equiv 1$), giving the constant solution $f \equiv 0$;
- Family (2) of Theorem 3.3 with $m \equiv 1$ ($m(z_0) = 1 \neq 0$ and
  $\tfrac{1}{2} m(z_0)(m + m^*) \equiv 1$), giving every nonzero constant solution
  $f \equiv \lambda_2 \in \mathbb{C} \setminus \{0\}$.

Indeed, any constant function $f(x) = \gamma_1$ trivially satisfies
$\gamma_1 + \gamma_1 = 2\gamma_1$, which corresponds to $A \equiv 0$. On any semigroup (and in
particular on `TestSemigroup`), a constant function $c$ cannot be written as $\gamma_1 + A$ for a
non-zero additive map $A$, because $f = \gamma_1 + A$ being constant forces $A(x) = c - \gamma_1$ to
be constant and additive, hence $A(z_0^2) = 2A(z_0) \implies A \equiv 0$.

#### Formalization repair and compiling witness

- **Formalized statement**: `Papers.arxiv_2405_03835.KannappanVanVleck.jensen_classification` drops
  the `A ≠ 0` restriction so that constant solutions correspond to `A = 0`, establishing an exact
  two-way equivalence `↔`.
- **Counterexample witness**:
  `Papers.arxiv_2405_03835.KannappanVanVleck.jensen_nonzero_additive_counterexample` in
  `Papers/arxiv_2405_03835/KannappanWilson.lean` verifies on the non-abelian, non-monoidal semigroup
  `TestSemigroup = Equiv.Perm (Fin 3) × Multiplicative (ℕ+ × ℕ+)` with
  $z_0 = (1, (1, 1)) \in Z(\text{TestSemigroup})$ that $f \equiv 0$ and $f \equiv 1$ satisfy
  `IsJensenEq testInvolution z₀ f`, while for every $c \in \mathbb{C}$ no non-zero additive map $A$
  and constant $\gamma_1$ can satisfy $c = \gamma_1 + A(x)$ for all $x$.

---

### 2. Single-Character Solutions in Theorem 4.5 and Corollary 4.6 (Section 4.2, `arXiv:2405.03835v1`)

#### Source statement

Theorem 4.5 (for Eq. (2.7)) lists the solutions $f, g : S \to \mathbb{C}$ ($g \neq 0$) of the
Van Vleck–Wilson equation
\[
  \int_S f(xyt)\,d\mu(t) - \int_S f(\sigma(y)xt)\,d\mu(t) = 2f(x)g(y), \qquad x, y \in S
\]
as:
1. $f = 0$ and $g \neq 0$ arbitrary;
2. $f = \alpha_1 \chi + \alpha_2 \chi^*$ and
   $g = \left(\int_S \chi(s)\,d\mu(s)\right)\frac{\chi - \chi^*}{2}$, where
   $\chi : S \to \mathbb{C}$ is multiplicative, $(\alpha_1, \alpha_2) \neq (0, 0)$,
   $\chi \neq \chi^*$, and
   $\int_S \chi(s)\,d\mu(s) = -\int_S \chi^*(s)\,d\mu(s) \neq 0$.

Corollary 4.6 (for Eq. (2.8)) specializes $\mu = \delta_{z_0}$ ($z_0 \in Z(S)$) and requires
$\chi(z_0) = -\chi^*(z_0) \neq 0$ in Family (2).

#### Note

In Case 1 of the proof of Theorem 4.5 (where $\int_S g(s)\,d\mu(s) = 0$), the authors derive the
solution
\[
  f = \lambda m, \qquad g = \left(\int_S m(s)\,d\mu(s)\right)\frac{m - m^*}{2}
\]
with $\lambda \neq 0$, $m$ multiplicative, $m \neq m^*$, and $\int_S m(s)\,d\mu(s) \neq 0$. For this
pair, $\int_S g(s)\,d\mu(s) = 0$ means $\int_S m(s)\,d\mu(s) = +\int_S m^*(s)\,d\mu(s)$, **not**
$-\int_S m^*(s)\,d\mu(s)$. More generally, for *any* multiplicative $m : S \to \mathbb{C}$ with
$m \neq m^*$ and $\int_S m(s)\,d\mu(s) \neq 0$ (regardless of the value of
$\int_S m^*(s)\,d\mu(s)$) and any $c \in \mathbb{C} \setminus \{0\}$, direct substitution gives
\[
  \int_S c m(xyt)\,d\mu(t) - \int_S c m(\sigma(y)xt)\,d\mu(t)
  = c m(x)\bigl(m(y) - m(\sigma(y))\bigr)\int_S m(t)\,d\mu(t) = 2 f(x) g(y),
\]
because $f$ contains only $m$ (with zero coefficient on $m^*$, corresponding to the single-term
branches $\alpha_2 = 0$ or $\alpha_1 = 0$ in Case 2(i), completely analogous to Family (2) of
Theorem 3.2). The anti-symmetry condition
$\int_S \chi(s)\,d\mu(s) = -\int_S \chi^*(s)\,d\mu(s)$ (resp. $\chi(z_0) = -\chi^*(z_0)$) is forced
only when **both** $\alpha_1 \neq 0$ and $\alpha_2 \neq 0$. In particular, whenever
$\sigma(z_0) = z_0$ in Corollary 4.6, $\chi(z_0) = -\chi(\sigma(z_0))$ forces $\chi(z_0) = 0$, so
the stated Family (2) of Corollary 4.6 is empty even though nonzero single-character solutions exist.

#### Formalization repair and compiling witness

- **Amended theorems**: `Papers.arxiv_2405_03835.KannappanVanVleck.vanVleckWilson_classification`
  and `Papers.arxiv_2405_03835.KannappanVanVleck.vanVleckPoint_classification` include the
  single-character family `f = c • m`, `g = (∫ m dμ) • ((m - m ∘ σ) / 2)` (resp.
  `g = m(z₀) • ((m - m ∘ σ) / 2)`) with `c ≠ 0`, `m ≠ m.comp σ`, and `∫ m dμ ≠ 0` (resp.
  `m(z₀) ≠ 0`) alongside the two-character anti-symmetric family, yielding exact two-way `↔`
  classifications while preserving the conclusion that all nonzero solutions are abelian.
- **Counterexample witness**:
  `Papers.arxiv_2405_03835.KannappanVanVleck.vanVleckWilson_omitted_singleChar_counterexample` in
  `Papers/arxiv_2405_03835/VanVleckWilson.lean` constructs on `TestSemigroup` the central element
  $z_0 = (1, (1, 1)) \in Z(\text{TestSemigroup})$ fixed by $\sigma = \text{testInvolution}$, sets
  $\mu = \delta_{z_0}$, $f = \text{testChar}$, and
  $g(x) = \text{testChar}(z_0)\frac{\text{testChar}(x) - \text{testChar}(\sigma(x))}{2}$, and
  proves that $f \neq 0$, $g \neq 0$, and $(f, g)$ solves both `IsVanVleckPointEq` and
  `IsVanVleckWilsonEq`, whereas no multiplicative $\chi : \text{TestSemigroup} \to \mathbb{C}$ can
  satisfy $\chi(z_0) = -\chi(\sigma(z_0)) \neq 0$ (or
  $\int \chi\,d\mu = -\int (\chi \circ \sigma)\,d\mu \neq 0$).

## Source & Attribution

- **Title**: *Kannappan-Wilson and Van Vleck-Wilson functional equations on semigroups*
- **Author(s)**: Youssef Aserrar, Elhoucien Elqorachi
- **Copyright**: Copyright © 2024 Youssef Aserrar, Elhoucien Elqorachi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.03835 (`arXiv:2405.03835v1`); DOI: https://doi.org/10.1007/s10474-024-01433-y (*Acta Mathematica Hungarica*, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

Every definition, remark, lemma, theorem, and corollary in `arXiv:2405.03835v1` is formalized in
Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Reusable Semigroup Functional-Equation Prerequisites (`PaperLib`)**:
   - `PaperLib.Analysis.FunctionalEquation.SemigroupSineExt`: Dedekind linear independence of
     nonzero semigroup homomorphisms `S →ₙ* L` into an integral domain (`MulHom.linearIndepOn_ne_zero`),
     semigroup structural predicates (`FunctionalEquation.IsMultiplicative`, `FunctionalEquation.IsAdditive`,
     `FunctionalEquation.IsCentral`, `FunctionalEquation.IsAbelian`, `FunctionalEquation.IsSpecialSineAddition`), involutive
     parity parts (`FunctionalEquation.evenPart`, `FunctionalEquation.oddPart`), separation and linear-dependence
     lemmas (`FunctionalEquation.eq_zero_or_eq_zero_of_mul_add_mul_comm_eq_zero`,
     `FunctionalEquation.exists_nontrivial_linear_comb_eq_zero_of_apply_mul_eq_sub`), and complete two-way
     classifications of the general semigroup sine addition law (`FunctionalEquation.sineAddition_classification`)
     and odd sine subtraction law (`FunctionalEquation.odd_sineSubtraction_classification`).
   - `PaperLib.Analysis.FunctionalEquation.SemigroupWilson`: complete two-way classifications and
     abelianity theorems over algebraically closed fields of characteristic $\neq 2$ for Stetkær's
     semigroup d'Alembert variant (`FunctionalEquation.dAlembertVariant_classification`) and Wilson's
     semigroup equation (`FunctionalEquation.wilsonVariant_classification`, Theorem 2.1 of the paper).

2. **Paper Definitions, Measures & Monoid Reduction (`Papers/arxiv_2405_03835/Defs.lean`)**:
   - Central Dirac-span complex measures `MeasureTheory.ComplexMeasure.IsCentralDiracSpan` built on
     Mathlib's `MeasureTheory.ComplexMeasure S` (`VectorMeasure S ℂ`) and `Set.center S`, with
     unconditional integrability, finite-sum representation, Fubini interchange, and character/sine
     shift-integration identities.
   - Functional equation predicates `IsKannappanWilsonEq`, `IsKannappanWilsonPointEq`,
     `IsJensenEq`, `IsSymmetrizedEq`, `IsVanVleckBasicEq`, `IsVanVleckWilsonEq`, and
     `IsVanVleckPointEq`.
   - Remark 2.2 (`remark1_monoid_zero`, `remark1_monoid_wilson`) reducing the integral
     Kannappan–Wilson equation on a monoid to `FunctionalEquation.IsSemigroupWilson`, and the non-abelian,
     non-monoidal test semigroup `TestSemigroup = Equiv.Perm (Fin 3) × Multiplicative (ℕ+ × ℕ+)`.

3. **Section 3 — Kannappan–Wilson Functional Equations (`Papers/arxiv_2405_03835/KannappanWilson.lean`)**:
   - Lemma 3.1: `kannappanWilson_integral_factorization`, `kannappanWilson_leftIntegral_ne_zero`,
     `kannappanWilson_normalized_wilson`, and `kannappanWilson_leftIntegral_eq_smul`.
   - Theorem 3.2: `kannappanWilson_classification` (two-way `↔` into 4 families) and
     `kannappanWilson_abelian`.
   - Theorem 3.3: `kannappanWilsonPoint_classification` and `kannappanWilsonPoint_abelian` (on bare
     `[Semigroup S]` without measurable-space assumptions).
   - Remark 3.4: `kannappanWilsonPoint_zero_rhs_vanishes_on_right_ideal`,
     `kannappanWilsonPoint_zero_rhs_vanishes_on_center_mul_of_regular`, and
     `kannappanWilsonPoint_zero_rhs_nonvanishing_counterexample`.
   - Corollary 3.5: `jensen_classification` (repaired to include constant solutions via `A = 0`; see
     `## Formalization Notes`), `jensen_abelian`, and `jensen_nonzero_additive_counterexample`.
   - Corollary 3.6: `symmetrized_classification` and `symmetrized_abelian`.
   - Intended-domain witness `kannappanWilson_witnesses_on_testSemigroup` instantiating all three
     nontrivial families of Theorem 3.2 on `TestSemigroup` with a two-point central Dirac measure.

4. **Section 4 — Van Vleck–Wilson Functional Equations (`Papers/arxiv_2405_03835/VanVleckWilson.lean`)**:
   - Lemma 4.1: `vanVleck_linearDependent_of_apply_mul_eq_sub`.
   - Theorem 4.2: `vanVleckBasic_classification` and `vanVleckBasic_abelian`.
   - Remark 4.3: `vanVleckBasic_self_eq_zero`.
   - Lemma 4.4: `vanVleckWilson_normalized_wilson` and `vanVleckWilson_leftIntegral_eq_smul`.
   - Theorem 4.5 and Corollary 4.6: `vanVleckWilson_classification`, `vanVleckWilson_abelian`,
     `vanVleckPoint_classification`, and `vanVleckPoint_abelian` (including the single-character
     family from Case 1 and single-term Case 2(i); see `## Formalization Notes` and
     `vanVleckWilson_omitted_singleChar_counterexample`), plus the multi-Dirac witness
     `vanVleckWilson_witnesses_on_testSemigroup`.
