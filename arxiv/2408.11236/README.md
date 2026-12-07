# Formalization of `arXiv:2408.11236`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. C. Rodríguez-Vallarte, G. Salgado, and O. A. Sánchez-Valenzuela,
*On extensions of Frobenius-Kähler and Sasakian Lie algebras* (`arXiv:2408.11236v2`, DOI
`10.1142/s0219498827500939`).

## Scope & Verification

All definitions, theorems, propositions, lemmas, corollaries, remarks, low-dimensional examples, and
counterexamples are formalized inside `namespace Papers.arxiv_2408_11236` and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms and
zero `sorry`s.

The formalization builds on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`
(`LieAlgebra`, `LieDerivation`, `LieAlgebra.ofTwoCocycle`, `LieAlgebra.SemiDirectSum`,
`Module.Dual.kirillovForm`, `LieAlgebra.IsFrobeniusFunctional`, `Module.Dual.IsContact`,
`TauCeti.AlmostComplexStructure`, `TauCeti.SymplecticForm`, `TauCeti.AlmostContactStructure`,
`LieAlgebra.nijenhuis`, `LinearMap.nijenhuisTorsion`, `TauCeti.heisenberg`,
`TauCeti.LieAlgebra.AffineLine`, and `LieAlgebra.Milnor3`).

In Remark 2.1 (`main.tex:485-518`), the paper passes from positive-definite metric tuples
$(g, J, \omega)$ and $(g, \xi, \alpha, \Phi)$ to metric-free pairs $(J, \omega)$ and triples
$(\xi, \alpha, \Phi)$. Because a fixed compatible pair/triple induces a positive-definite metric
precisely under taming, both levels (`KahlerMetricStructure` / `KahlerStructure` and
`SasakianMetricStructure` / `SasakianStructure`) and their exact equivalence under taming are
formalized, together with positive-definite metric realizations for the central-extension,
double-extension, and §5 constructions. Several local discrepancies in the compiled source text
(Propositions 2.5–2.6, Theorem 3.1 / Lemmas 3.2–3.8, the proof formula of Theorem 4.1, and the
well-definedness of $\Phi$ in Theorem 4.4) are documented with machine-checked counterexamples and
sharp repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2408_11236.lean`](Papers/arxiv_2408_11236/): root export module.
- [`Papers/arxiv_2408_11236/Defs.lean`](Papers/arxiv_2408_11236/Defs.lean): §2.1 central, derivation, and double
  extensions; Frobenius and contact Lie algebras and constructions (1)–(2); almost Kähler,
  Kähler, Frobenius-Kähler, and Sasakian structures (metric and metric-free formulations plus
  Remark 2.1 adapted-metric bridges).
- [`Papers/arxiv_2408_11236/CentralAndIntegrable.lean`](Papers/arxiv_2408_11236/CentralAndIntegrable.lean): §2.1–2.2
  Theorems 2.2–2.3 (`Thm:Kahler-Nijenhuis-Torsion`), Corollary 2.4 (both directions, metric and
  metric-free), Proposition 2.5 (`Prop:KahlerNoCentralExtensionSasakian`) with repaired no-go
  theorems and counterexamples, and Proposition 2.6 (`Prop:NJ=0`) with exact characterization and
  sharpness/counterexample witnesses.
- [`Papers/arxiv_2408_11236/SasakianDoubleExtension.lean`](Papers/arxiv_2408_11236/SasakianDoubleExtension.lean): §3.1
  Sasakian double extensions (Theorem 3.1, Lemmas 3.2–3.8, unconditional sufficiency
  `doubleExtSasakianStructure`, repaired equivalence `sasakian_doubleExt_iff` under
  $\alpha(D(z)) \neq 0$, and $5$-dimensional Heisenberg double-extension counterexamples).
- [`Papers/arxiv_2408_11236/FrobeniusSasakianExtensions.lean`](Papers/arxiv_2408_11236/FrobeniusSasakianExtensions.lean):
  §4.1 Theorem 4.1 (`FKtoSasaki`) with proof-formula counterexamples; §4.2 Theorem 4.2, Corollary
  4.3, codimension-$1$ unimodular contact ideal $\ker(\mathrm{tr}\circ\mathrm{ad})$, Theorem 4.4
  (with counterexample on $\mathfrak{aff}(1) \times \mathfrak{aff}(1)$), Remark 4.5, and
  Corollary 4.6.
- [`Papers/arxiv_2408_11236/Examples.lean`](Papers/arxiv_2408_11236/Examples.lean): §5 constructions on the $3$-dimensional
  Heisenberg Lie algebra $\mathfrak{h}_3$, classification of its principal derivations,
  $\mathfrak{h}_3(D)$ ($D_{4,1/2}$) and the exterior convention remark (`paperWedge`),
  $\mathfrak{h}_3(D, E)$ ($\mathfrak{g}_0$, trivial center), $(\mathfrak{h}_3(D))_\omega$
  ($\mathfrak{g}_5$, $1$-dimensional center, positive-definite metric), positive-definite
  $5$-dimensional Theorem 3.1 witness, and Remark 5.5 ($\mathfrak{so}(3)$ admitting no principal
  derivation).

## Source & Attribution

- **Title**: *On extensions of Frobenius-Kähler and Sasakian Lie algebras*
- **Author(s)**: M. C. Rodríguez-Vallarte, G. Salgado, O. A. Sánchez-Valenzuela
- **Copyright**: Copyright © 2025 M. C. Rodríguez-Vallarte, G. Salgado, O. A. Sánchez-Valenzuela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11236 (`arXiv:2408.11236v2`); DOI: https://doi.org/10.1142/s0219498827500939; *Journal of Algebra and Its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Reference source: M. C. Rodríguez-Vallarte, G. Salgado, and O. A. Sánchez-Valenzuela,
*On extensions of Frobenius-Kähler and Sasakian Lie algebras*, `arXiv:2408.11236v2`
(`main.tex`, DOI `10.1142/s0219498827500939`).

The following discrepancies in the compiled source text were identified during formalization; each
is accompanied by a machine-checked counterexample on genuine Lie-algebraic carriers and a sharp
repaired theorem under standard Lean axioms.

### 1. Proposition 2.5 (`Prop:KahlerNoCentralExtensionSasakian`, `main.tex:584-630`)

- **Compiled statement**: For any Sasakian Lie algebra $(\mathfrak{g}, \xi, \alpha, \Phi)$, no
  central extension $\mathfrak{g}_\theta$ admits a Kähler structure $(J, \omega)$ satisfying
  $J|_{\ker\alpha} = \Phi$ and $\omega|_{\ker\alpha} = -d\alpha$. In the proof (`main.tex:606-618`),
  it is asserted that $N_J = 0$ forces $\theta \equiv 0$, and then that $\omega = d\alpha + \xi^*
  \wedge z^*$ cannot be closed.
- **Discrepancy**:
  1. In dimension $1$ ($\mathfrak{g} = \mathbb{R}$, $\ker\alpha = \{0\}$), the trivial central
     extension $\mathfrak{g}_0 = \mathbb{R} \oplus \langle z \rangle$ admits a positive-definite
     Kähler metric structure with $J|_{\ker\alpha} = \Phi$, $J(\xi) = z$, $J(z) = -\xi$, and
     $\omega = d\alpha - \alpha \wedge z^*$.
  2. In dimension $3$ on the Heisenberg Sasakian Lie algebra $\mathfrak{h}_3$, the trivial central
     extension $\mathfrak{h}_3 \oplus \langle z \rangle$ admits a symplectic-complex Kähler
     structure $(J, \omega)$ satisfying $J|_{\ker\alpha} = \Phi$, $J(\xi) = z$, $J(z) = -\xi$,
     and $\omega|_{\ker\alpha} = -d\alpha$ (with $\omega = e^1 \wedge e^2 + e^1 \wedge z^* - e^2
     \wedge e^3$, which does not take the form $d\alpha + \xi^* \wedge z^*$).
  3. In the proof (`main.tex:606-618`), the coefficient of $z$ in $N_J(x, y)$ for $x, y \in
     \ker\alpha$ is $\theta(\Phi x, \Phi y) - \theta(x, y)$ (not $\theta(\Phi x, \Phi y) +
     \theta(x, y)$), so $N_J = 0$ does not imply $\theta = 0$: on $\mathfrak{h}_3$, the nonzero
     $2$-cocycle $\theta = -d\alpha$ admits an integrable $J$ extending $\Phi$ with $J(\xi) = z$
     and $J(z) = -\xi$.
- **Counterexamples**:
  - `Papers.arxiv_2408_11236.exists_kahlerMetric_centralExt_dim_one`
    (`Papers/arxiv_2408_11236/CentralAndIntegrable.lean`)
  - `Papers.arxiv_2408_11236.exists_kahler_centralExt_heisenberg`
    (`Papers/arxiv_2408_11236/CentralAndIntegrable.lean`)
  - `Papers.arxiv_2408_11236.exists_nonzero_cocycle_integrable_centralExt`
    (`Papers/arxiv_2408_11236/CentralAndIntegrable.lean`)
- **Repaired statements**: When $\dim \mathfrak{g} \ge 3$ (equivalently $\ker\alpha \neq \{0\}$)
  and $\omega(\ker\alpha, z) = 0$ while $\omega(\xi, z) \neq 0$ — in particular for the proof's
  ansatz $\omega = c_1 d\alpha + c_2 (\alpha \wedge z^*)$ with $c_2 \neq 0$, or for any
  positive-definite Kähler metric structure with $J(\xi) = z$ and $\omega(\ker\alpha, z) = 0$ — no
  closed symplectic $2$-form exists on $\mathfrak{g}_\theta$, proved directly from
  $d\omega(x, y, z) = 0$ in `not_exists_kahler_centralExt_of_ker_ne_bot`,
  `not_exists_kahler_centralExt_of_sasakian`, and `not_exists_kahlerMetric_centralExt_of_sasakian`.

### 2. Proposition 2.6 (`Prop:NJ=0`, `main.tex:636-666`)

- **Compiled statement**: Given a symplectic Lie algebra $(\mathfrak{h}, \omega)$ with complex
  structure $J$ ($N_J = 0$) and double extension $\mathfrak{g} = \mathfrak{h}(D, \omega)$ with
  $\bar J|_\mathfrak{h} = J$, $\bar J(\xi) = D$, $\bar J(D) = -\xi$, it is stated that
  $N_{\bar J} = 0$ if and only if $\bar J(D x) = D(J x)$ for all $x \in \mathfrak{h}$.
- **Discrepancy**: For $x, y \in \mathfrak{h}$,
  $$N_{\bar J}(x, y) = N_J(x, y) + (\omega(Jx, Jy) - \omega(x, y))\,\xi - (\omega(Jx, y) + \omega(x, Jy))\,D,$$
  which vanishes on $\mathfrak{h} \times \mathfrak{h}$ if and only if $\omega$ is $J$-invariant.
  Without assuming $J$-invariance of $\omega$, on the $4$-dimensional abelian Lie algebra
  $\mathbb{R}^4$ with $\omega = e^1 \wedge e^3 - e^2 \wedge e^4$, standard complex structure $J$,
  and $D = 0$, both $N_J = 0$ and $\bar J(D x) = D(J x)$ hold while $N_{\bar J} \neq 0$.
- **Counterexample**:
  - `Papers.arxiv_2408_11236.exists_doubleExt_not_invariant_nijenhuis_ne_zero`
    (`Papers/arxiv_2408_11236/CentralAndIntegrable.lean`)
- **Repaired statements**: `nijenhuis_doubleExt_eq_zero_iff_invariant_and_comm` proves the exact
  characterization $N_{\bar J} = 0 \iff (\omega\text{ is }J\text{-invariant} \land \forall x \in
  \mathfrak{h},\; \bar J(D x) = D(J x))$, and `nijenhuis_doubleExt_eq_zero_iff` recovers the
  stated equivalence under $J$-invariance of $\omega$ (without requiring $D(\xi) = 0$, as witnessed
  by `exists_doubleExt_deriv_centralGen_ne_zero_nijenhuis_eq_zero`).

### 3. Theorem 3.1 and Lemmas 3.2–3.8 (`main.tex:756-1144`)

- **Compiled statements**:
  - Theorem 3.1 (`main.tex:756-782`) asserts that on a contact double extension
    $(\mathfrak{g}(\theta, D), \alpha)$ with $\alpha = \bar\alpha + z^*$, Reeb vector
    $\xi = u + a\bar\xi + b z$ ($a + b = 1$), $w = c\bar\xi + d z$ ($c + d = 0$), and $\Phi$ as in
    `(1)`, $(\mathfrak{g}(\theta, D), \xi, \alpha, \Phi)$ is Sasakian if and only if conditions
    (1)–(5) hold, without repeating the hypothesis $\alpha(D(z)) \neq 0$ from `main.tex:704` (and
    with a misprint $\theta(\bar\Phi x, y) + \theta(y, \bar\Phi y) = 0$ in condition (1) at
    `main.tex:775` for $\theta(\bar\Phi x, y) + \theta(x, \bar\Phi y) = 0$ at `main.tex:808`).
  - Lemmas 3.3 and 3.4 (`main.tex:854-867, 938-949`) assert unqualified equivalences
    $M(x, w) = 0 \iff (\bar\xi \in \mathrm{Rad}(\theta) \land D \circ \bar\Phi = \Phi \circ D
    \text{ on } \ker\bar\alpha)$ and $M(x, D) = 0 \iff (\bar\xi \in \mathrm{Rad}(\theta) \land
    D \circ \bar\Phi = \Phi \circ D \text{ on } \ker\bar\alpha)$.
  - In Lemma 3.2 (`main.tex:825, 828, 839`), the terms $\theta(\bar\Phi x, y)\Phi(z)$ and
    $\theta(x, \bar\Phi y)\Phi(z)$ carry a minus sign in $M(x, y)$; in Lemma 3.5
    (`main.tex:1025-1037`), $[\bar\Phi x, \bar\xi]$ contributes $-a\,\theta(\bar\Phi x,
    \bar\xi)\Phi(z)$ to $M(x, \xi)$; in Lemma 3.8 (`main.tex:1101-1114`), deducing $M(D, \xi) = 0$
    from $c[\bar\xi, u] + \Phi(D(\xi)) = 0$ uses the Reeb identity $\alpha([\xi, D]) = 0$.
- **Discrepancy**:
  1. On the $5$-dimensional double extension of the Heisenberg Sasakian Lie algebra $\mathfrak{h}_3$
     by $\theta = e^1 \wedge e^3$ and the derivation $D(e_2) = -z$, $D(e_1) = D(e_3) = D(z) = 0$,
     with $\alpha = e^3 + z^*$, $\xi = z$ ($a = 0, b = 1, u = 0$), and $w = e_3 - z$ ($c = 1,
     d = -1$), $(\mathfrak{g}(\theta, D), \xi, \alpha, \Phi)$ is a genuine contact Sasakian Lie
     algebra, yet $\alpha(D(z)) = 0$ and both condition (2) ($\bar\xi \in \mathrm{Rad}(\theta)$)
     and condition (3) ($D \circ \bar\Phi = \Phi \circ D$ on $\ker\bar\alpha$) fail.
  2. On the same $5$-dimensional double extension, even with $a = 1, b = 0, c = 1, d = -1, u = 0$,
     both $M(x, w) = 0$ and $M(x, D) = 0$ hold for all $x \in \ker\bar\alpha$, while both
     $\bar\xi \in \mathrm{Rad}(\theta)$ and $D \circ \bar\Phi = \Phi \circ D$ on $\ker\bar\alpha$
     fail (the $\theta$ and $D$ terms cancel against each other).
- **Counterexamples**:
  - `Papers.arxiv_2408_11236.counterexample_thm31_without_hDz`
    (`Papers/arxiv_2408_11236/SasakianDoubleExtension.lean`)
  - `Papers.arxiv_2408_11236.counterexample_lemma33_34_mp`
    (`Papers/arxiv_2408_11236/SasakianDoubleExtension.lean`)
- **Repaired statements**: `sasakian_doubleExt_iff` proves the full equivalence of Theorem 3.1
  under the standing hypothesis $\alpha(D(z)) \neq 0$ (`main.tex:704`) and corrected condition (1);
  `doubleExtSasakianStructure` proves the sufficient direction unconditionally; and exact pointwise
  formulas plus conditional equivalences under $\bar\xi \in \mathrm{Rad}(\theta)$ are proved for
  Lemmas 3.2–3.8 in `SasakianDoubleExtension.lean`.

### 4. Proof Formula of Theorem 4.1 (`FKtoSasaki`, `main.tex:1202-1206`)

- **Compiled proof step**: In the proof of Theorem 4.1 (`main.tex:1203`), the endomorphism $\Phi$
  on $\mathfrak{g}(D)$ is written as $\Phi(x) = J(x) + \bar\alpha(x)\,\xi$ for $x \in \mathfrak{g}$
  and $\Phi(\xi) = 0$, and it is claimed that $\Phi^2 = -\mathrm{Id} + \bar\alpha \otimes \xi$.
- **Discrepancy**: For any nontrivial Frobenius-Kähler Lie algebra $(\mathfrak{g}, \alpha, J)$ and
  any derivation $D$, $\Phi_{\mathrm{paper}}(x) = J(x) + \alpha(x)\xi$ satisfies
  $\Phi_{\mathrm{paper}}^2(x) = -x + \alpha(Jx)\xi$ and $\bar\alpha(\Phi_{\mathrm{paper}}(x)) =
  \alpha(Jx) + \alpha(x)$, so it fails both $\Phi^2 = -\mathrm{Id} + \bar\alpha \otimes \xi$ and
  $\bar\alpha \circ \Phi = 0$ (since $J^2 = -\mathrm{Id}$ prevents $\alpha \circ J = \pm \alpha$
  when $\alpha \neq 0$).
- **Counterexamples**:
  - `Papers.arxiv_2408_11236.frobeniusKahlerDerivPhiPaper_not_sq`
    (`Papers/arxiv_2408_11236/FrobeniusSasakianExtensions.lean`)
  - `Papers.arxiv_2408_11236.frobeniusKahlerDerivPhiPaper_not_comp_eta`
    (`Papers/arxiv_2408_11236/FrobeniusSasakianExtensions.lean`)
- **Repaired proof**: Replacing $\Phi(x) = J(x) + \bar\alpha(x)\xi$ by
  $\Phi(x) = J(x) - \alpha(Jx)\xi$, $\Phi(\xi) = 0$ (`frobeniusKahlerDerivPhi`) satisfies
  $\bar\alpha \circ \Phi = 0$, $\Phi^2 = -\mathrm{Id} + \bar\alpha \otimes \xi$, and
  $N_\Phi = -d\bar\alpha \otimes \xi$, establishing the stated Theorem 4.1 (`fkToSasaki`,
  `sasakianOfFrobeniusKahlerDeriv`) with no additional hypotheses.

### 5. Well-Definedness of $\Phi$ in Theorem 4.4 (`main.tex:1331-1351`)

- **Compiled statement**: For an arbitrary Frobenius-Kähler Lie algebra $(\mathfrak{g}, \alpha, J)$
  with principal element $x_P$ and codimension-$1$ unimodular contact ideal
  $\mathfrak{h} = \ker(\mathrm{tr}\circ\mathrm{ad})$ equipped with $\bar\alpha = \alpha|_{\mathfrak{h}}$
  and Reeb vector $\xi$, `main.tex:1342-1343` defines $\Phi : \mathfrak{h} \to \mathfrak{h}$ by
  $\Phi(\xi) = 0$ and $\Phi(x) = J(x)$ for $x \in \ker\bar\alpha$, and Theorem 4.4 states that
  $(\xi, \bar\alpha, \Phi)$ is Sasakian on $\mathfrak{h}$ iff $[\mathrm{ad}(\xi), \Phi] = 0$.
- **Discrepancy**: In general, $J(\ker\bar\alpha)$ need not be contained in $\mathfrak{h}$ (let
  alone $\ker\bar\alpha$), so the formula $\Phi(x) = J(x)$ does not define an endomorphism of
  $\mathfrak{h}$ without assuming $J(\ker\bar\alpha) \subseteq \ker\bar\alpha$. On the
  $4$-dimensional Frobenius-Kähler Lie algebra $\mathfrak{aff}(1) \times \mathfrak{aff}(1)$ with
  $\alpha = e^2 + e^4$ and $J = J_2 \oplus J_1$, the vector $v_0 = ((0, 1), (0, -1))$ lies in
  $\ker\bar\alpha \subset \mathfrak{h}$, whereas $J(v_0) = ((-1/2, 0), (1, 0))$ has
  $\mathrm{tr}(\mathrm{ad}(J(v_0))) = 1/2 \neq 0$, so $J(v_0) \notin \mathfrak{h}$.
- **Counterexample**:
  - `Papers.arxiv_2408_11236.prodAffine_J_ker_not_mem_ideal`
    (`Papers/arxiv_2408_11236/FrobeniusSasakianExtensions.lean`)
- **Repaired statements**: `sasakian_unimodularKernelIdeal_iff` proves Theorem 4.4 under the sharp
  well-definedness hypothesis $J(\ker\bar\alpha) \subseteq \ker\bar\alpha$. Moreover,
  `ker_unimodularIdealAlpha_invariant_of_J_reeb` proves that $J(\xi) = c\,x_P$ ($c \neq 0$)
  automatically implies $J(\ker\bar\alpha) \subseteq \ker\bar\alpha$, so Remark 4.5
  (`comm_reeb_iff_comm_principal_on_ker`) and Corollary 4.6
  (`sasakian_unimodularKernelIdeal_iff_comm_principal`) hold under their stated hypothesis
  $J(\xi) = x_P$.
