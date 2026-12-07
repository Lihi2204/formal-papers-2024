# New Scattered Linearized Quadrinomials (`arXiv:2402.14742v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Valentino Smaldore, Corrado Zanella, and Ferdinando Zullo,
*"New scattered linearized quadrinomials"*, `arXiv:2402.14742v5` (published in *Linear Algebra and
its Applications*, DOI: https://doi.org/10.1016/j.laa.2024.08.012).

Every compiled definition, lemma, proposition, theorem, corollary, and remark in
`8231409.tex` is formalized in `namespace Papers.arxiv_2402_14742`
over canonical finite-field extensions $E / F$, $F$-linear endomorphisms $E \to_F E$, and
projective lines $\mathbb{P}(E \times E)$. Two statement discrepancies in the source — Lemma
2.1(7) (requiring $m \in \mathbb{F}_{q^t}^*$) and Proposition 4.4 (along with Theorem 4.5,
where anti-diagonal and diagonal matrices in $\mathrm{GL}_2(E)$ yield self-adjoint equivalences
such as $\varphi_{1,3} \sim_{\mathrm{GL}_2} \varphi_{1,3}^\top$ at $t = 6$) — are accompanied by
concrete finite-field counterexamples and sharp repaired characterizations documented in
`## Formalization Notes`. The paper's main existence theorem (**Theorem 4.7**) holds in its exact
stated generality via direct polynomial coefficient comparison across all three previously known
families $(i)$–$(iii)$.

## Formalization Notes

**Paper**: Valentino Smaldore, Corrado Zanella, and Ferdinando Zullo, *"New scattered linearized
quadrinomials"*, `arXiv:2402.14742v5` (https://arxiv.org/abs/2402.14742, DOI:
https://doi.org/10.1016/j.laa.2024.08.012).

All counterexamples, sharp characterizations, and amended statements below are formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2402_14742`.

---

### Item 1: Lemma 2.1(7) (Section 2 of `8231409.tex`)

#### Source statement

At the opening of Section 2 of `8231409.tex`, the map $\beta_{m,\sigma}$ is introduced for
arbitrary $m \in \mathbb{F}_{q^n}$ ($n = 2t$) by
$$\beta = \beta_{m,\sigma} = m(X^\sigma - X^{\sigma^{t+1}}), \qquad m \in \mathbb{F}_{q^n}.$$
Lemma 2.1 (Section 2 of `8231409.tex`) states in item 6 that
$\ker \beta = \mathbb{F}_{q^t}$ (implicitly for $m \ne 0$) and in item 7 that
$\mathrm{Im}\,\beta = W$, where $W = \{x \in \mathbb{F}_{q^{2t}} : x^{q^t} + x = 0\}$.

#### Discrepancy and counterexample

Because $X^\sigma - X^{\sigma^{t+1}}$ maps $\mathbb{F}_{q^{2t}}$ onto $W$, the image of
$\beta_{m,\sigma}$ for general $m \in \mathbb{F}_{q^{2t}}$ is the left-multiplied subspace
$m \cdot W$ (`Papers.arxiv_2402_14742.range_betaMap_eq_map_mulLeft`). In particular:

* For $m = 0$, $\mathrm{Im}(\beta_{0,\sigma}) = \{0\} \ne W$.
* For any $m \in W \setminus \{0\} \subseteq \mathbb{F}_{q^{2t}} \setminus \mathbb{F}_{q^t}$,
   Lemma 2.1(2) gives $m \cdot W = \mathbb{F}_{q^t} \ne W$.

Over $F = \mathbb{F}_3$ and $E = \mathbb{F}_{3^6}$ ($t = 3 \ge 3$, $n = 6$, $J = 1$), this is
established in `Papers.arxiv_2402_14742.counterexample_lem_techn_range_betaMap`.

#### Adjusted formulation and downstream impact

`Papers.arxiv_2402_14742.range_betaMap_eq_skewSubspace_iff` proves the exact equivalence
$$\mathrm{Im}(\beta_{m,\sigma}) = W \iff m \in \mathbb{F}_{q^t} \text{ and } m \ne 0,$$
and `Papers.arxiv_2402_14742.range_betaMap` specializes this to $m \in \mathbb{F}_{q^t}^*$.
Every subsequent result in Sections 2–4 explicitly assumes $m \in \mathbb{F}_{q^t}^*$, so no
downstream statement is affected.

---

### Item 2: Proposition 4.4 and Theorem 4.5 (Section 4 of `8231409.tex`)

#### Source statements

Proposition 4.4 (Section 4 of `8231409.tex`) states:

> Let $t > 4$. For any $m, \mu \in \mathbb{F}_{q^t}$ such that $\varphi_{m,q}$ is scattered,
> $\varphi_{m,q}$ and $\phi_\mu$ are nonequivalent.

Immediately following its proof, Theorem 4.5 (Section 4 of `8231409.tex`) states as a direct
corollary (via Equation (18), $\varphi_{m,q}^\top = \phi_{m^{q^{t-1}}}$):

> For $t > 4$ the $\mathrm{\Gamma L}$-class of any scattered linear set of type $L_{\varphi_{m,q}}$
> is at least two.

#### Discrepancy and counterexample

In the proof of Proposition 4.4 (Section 4 of `8231409.tex`), comparing coefficients for a matrix
$M = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{GL}(2, \mathbb{F}_{q^{2t}})$ yields
$a \in W$ and $b \in \mathbb{F}_{q^t}$, after which the proof divides by both $a$ and $b$
to eliminate $\mu$ and obtain $m^{q-1} = (a/b)^{q^2 - 1}$. Two edge cases are overlooked:

1. **Anti-diagonal and diagonal matrices ($a = 0$ or $b = 0$)**: Taking the invertible
   anti-diagonal matrix $M = \begin{pmatrix} 0 & 1 \\ 4 & 0 \end{pmatrix} \in
   \mathrm{GL}(2, \mathbb{F}_{q^{2t}})$ and $\tau = \mathrm{id}$ shows that for *every* $t > 4$ and
   *every* $m \in \mathbb{F}_{q^t}^*$, $\varphi_{m,q}$ is $\mathrm{GL}(2, \mathbb{F}_{q^{2t}})$-equivalent
   to $\phi_{m^{-q^{t-1}}}$ (`Papers.arxiv_2402_14742.gammaLEquiv_adjointCompanionMap_inv`). In
   particular, at $q = 3$, $t = 6 > 4$, $m = 1 \in \mathbb{F}_{3^6}^*$, and $\mu = 1$, Remark 2.7
   ensures that $\varphi_{1,3}$ is scattered over $\mathbb{F}_{3^{12}} / \mathbb{F}_3$, yet
   $\varphi_{1,3}$ is $\mathrm{GL}_2$-equivalent to its own trace adjoint $\varphi_{1,3}^\top =
   \phi_1$. This is proved in `Papers.arxiv_2402_14742.counterexample_prop_p_class_adjoint`,
   with the negated universal claim and joint standing-hypothesis witness recorded in
   `Papers.arxiv_2402_14742.disproof_prop_p_class` and
   `Papers.arxiv_2402_14742.nonvacuous_prop_p_class_standing`.
2. **Non-square $\mathbb{F}_q^*$-multiples for odd $t$**: In the final step of the proof of
   Proposition 4.4 in `8231409.tex`, when $t$ is odd and $a \ne 0$, $b \ne 0$, the identity
   $\tau(m)^{q-1} = (a/b)^{q^2 - 1} = ((a/b)^{q+1})^{q-1}$ only determines $\tau(m)$ up to a
   scalar $\lambda \in \mathbb{F}_q^*$; if $\lambda$ is a non-square in $\mathbb{F}_q^*$, then
   $\lambda^{(q^t-1)/2} = -1$, flipping the sign in $\tau(m)^{(q^t-1)/2} = \pm (-1)^{(q+1)/2}$.

#### Adjusted formulation and downstream impact

* **Exact equivalence criterion (Proposition 4.4)**:
  `Papers.arxiv_2402_14742.gammaLEquiv_adjointCompanionMap_iff` proves for all $t > 4$ and
  $m \in \mathbb{F}_{q^t}^*$ that $\varphi_{m,q} \sim_{\mathrm{\Gamma L}} \phi_\mu$ holds if and
  only if there exist $\tau \in \mathrm{Aut}(\mathbb{F}_{q^{2t}})$ and $(a, b) \in W \times
  \mathbb{F}_{q^t}$ with nonzero determinant parameter satisfying the diagonal ($b = 0$),
  anti-diagonal ($a = 0$), or coupled ($a \ne 0, b \ne 0$) Frobenius equations; for even $t > 4$
  when $\varphi_{m,q}$ is scattered, excluding the $a = 0$ and $b = 0$ loci yields
  $\varphi_{m,q} \not\sim_{\mathrm{\Gamma L}} \phi_\mu$
  (`Papers.arxiv_2402_14742.not_gammaLEquiv_adjointCompanionMap_of_ne_zero`).
* **Amended $\mathrm{\Gamma L}$-class bound (Theorem 4.5)**:
  Taking $\mathbb{F}_{q^t}/\mathbb{F}_q$-norms in `gammaLEquiv_adjointCompanionMap_iff` at
  $\mu = m^{q^{t-1}}$ shows that $\varphi_{m,q} \sim_{\mathrm{\Gamma L}} \varphi_{m,q}^\top$ forces
  $\mathrm{N}_{\mathbb{F}_{q^t}/\mathbb{F}_q}(m)^{p^k + 1} = 1$ for some $k \in \mathbb{N}$ (where
  $p = \mathrm{char}(\mathbb{F}_q)$). Consequently, whenever
  $\mathrm{N}_{\mathbb{F}_{q^t}/\mathbb{F}_q}(m)^{p^k + 1} \ne 1$ for all $k \in \mathbb{N}$,
  $\varphi_{m,q} \not\sim_{\mathrm{\Gamma L}} \varphi_{m,q}^\top$ and the linear set
  $L_{\varphi_{m,q}}$ has $\mathrm{\Gamma L}$-class at least $2$
  (`Papers.arxiv_2402_14742.two_le_gammaLClass_quadrinomialMap`). Moreover, for all $t > 4$ with
  ($t$ even and $q > 3$) or ($t$ odd, $q > 5$, and $q \ne 9$), choosing $m$ with primitive (or
  primitive-square) $\mathbb{F}_{q^t}/\mathbb{F}_q$-norm yields a scattered, genuinely new
  quadrinomial $\varphi_{m,q}$ whose linear set has $\mathrm{\Gamma L}$-class at least $2$
  (`Papers.arxiv_2402_14742.exists_scattered_new_and_two_le_gammaLClass`).
* **Main Theorem 4.7 (Section 4 of `8231409.tex`)**:
  **Theorem 4.7 holds in its full stated generality without any added hypothesis**
  (`Papers.arxiv_2402_14742.exists_scattered_quadrinomialMap_not_previouslyKnown`). As noted by
  the authors immediately before Proposition 4.6 in Section 4 of `8231409.tex`, direct polynomial
  coefficient comparison (`Papers.arxiv_2402_14742.norm_midField_eq_one_of_gammaLEquiv_knownFamilyIII`)
  shows that if $\varphi_{m,q}$ is $\mathrm{\Gamma L}$-equivalent to any quadrinomial $\psi_{s,h}$
  in family $(iii) = (iii\text{-}a) \cup (iii\text{-}b)$ (with $h^{q^t + 1} = -1$, whether $h \in
  \mathbb{F}_{q^t}$ or $h \notin \mathbb{F}_{q^t}$), then necessarily
  $\mathrm{N}_{\mathbb{F}_{q^t}/\mathbb{F}_q}(m) = 1$, bypassing Proposition 4.4.

## Source & Attribution

- **Title**: *New scattered linearized quadrinomials*
- **Author(s)**: Valentino Smaldore, Corrado Zanella, Ferdinando Zullo
- **Copyright**: Copyright © 2024 Valentino Smaldore, Corrado Zanella, Ferdinando Zullo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14742 (`arXiv:2402.14742v5`); DOI: https://doi.org/10.1016/j.laa.2024.08.012; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Source Correspondence

| Module | Source Coverage (`8231409.tex`) | Key Declarations (`Papers.arxiv_2402_14742`) |
|:--- |:--- |:--- |
| `Defs.lean` | §1 Preliminaries & §2 Lemma 2.1 | `midField`, `skewSubspace`, `alphaMap`, `betaMap`, `quadrinomialMap`, `adjointCompanionMap`, `skewPowerSet`, `IsPseudoregulusMap`, `IsLunardonPolverinoMap`, `IsKnownFamilyIII`, `IsPreviouslyKnownScattered`, `isCompl_midField_skewSubspace`, `ker_alphaMap`, `range_alphaMap`, `ker_betaMap`, `range_betaMap_eq_skewSubspace_iff`, `range_betaMap`, `counterexample_lem_techn_range_betaMap` |
| `PartiallyScattered.lean` | §2 Theorem 2.2, Theorem 2.3, Proposition 2.4, Proposition 2.5, Corollary 2.6, Remark 2.7 | `isRightPartiallyScattered_quadrinomialMap`, `isScattered_quadrinomialMap`, `not_isScattered_quadrinomialMap_of_sigma_sub_one_pow`, `not_isScattered_quadrinomialMap_of_sigma_add_one_pow`, `isScattered_quadrinomialMap_one_iff`, `skewPowerSet_eq_pow_eq`, `skewPowerSet_sub_one_eq`, `ncard_skewPowerSet_sub_one`, `skewPowerSet_add_one_even_eq`, `ncard_skewPowerSet_add_one_even`, `skewPowerSet_add_one_odd_eq`, `ncard_skewPowerSet_add_one_odd`, `exists_isScattered_quadrinomialMap`, `isScattered_quadrinomialMap_one_of_even_or_mod_four`, `not_isScattered_quadrinomialMap_one_of_odd_mod_four` |
| `Stabilizer.lean` | §3 Proposition 3.1, Theorem 3.2, Remarks 3.3 & 3.4 | `graphStabilizer_conjugate_of_gammaLEquiv`, `ncard_graphStabilizer_eq_of_gammaLEquiv`, `mem_graphStabilizer_quadrinomialMap_iff`, `ncard_offDiag_graphStabilizer_odd`, `ncard_offDiag_graphStabilizer_even_of_mem`, `ncard_offDiag_graphStabilizer_even_of_notMem`, `graphStabilizer_eq_scalar_of_isScattered`, `graphStabilizerEquivFrobeniusPowTwo_of_isScattered`, `graphStabilizer_quadrinomialMap_one_even`, `mem_graphStabilizer_quadrinomialMap_one_odd`, `exists_rankOne_graphStabilizer_and_linearSetWeight_eq_half` |
| `Nonequivalence.lean` | §4 Propositions 4.1, 4.2, 4.3 & direct Family $(iii)$ analysis | `not_gammaLEquiv_of_isPseudoregulusMap`, `not_gammaLEquiv_of_isLunardonPolverinoMap`, `norm_midField_eq_one_of_gammaLEquiv_knownFamilyIIIA`, `norm_midField_eq_one_of_gammaLEquiv_knownFamilyIII` |
| `AdjointMain.lean` | §4 Equation (18), Amended Proposition 4.4 & Theorem 4.5, Proposition 4.6, Theorem 4.7 | `traceAdjoint_quadrinomialMap_eq`, `gammaLEquiv_adjointCompanionMap_iff`, `gammaLEquiv_adjointCompanionMap_inv`, `not_gammaLEquiv_adjointCompanionMap_of_ne_zero`, `counterexample_prop_p_class_adjoint`, `disproof_prop_p_class`, `nonvacuous_prop_p_class_standing`, `two_le_gammaLClass_quadrinomialMap`, `exists_scattered_new_and_two_le_gammaLClass`, `gammaLEquiv_traceAdjoint`, `ncard_skewPowerSet_union_norm_one_lt`, `exists_scattered_quadrinomialMap_not_previouslyKnown`, `witness_even_galoisField_five_twelve`, `witness_odd_galoisField_seven_ten` |

Reusable paper-independent theory for scattered and $(L/R)$-partially scattered linear maps,
maximum rank distance (MRD) codes, trace adjoints of $q$-polynomials, $\mathrm{\Gamma L}_2$-graph
equivalence, graph stabilizers, and the $\mathrm{\Gamma L}$-class of projective linear sets is
developed in `PaperLib/FieldTheory/Finite/ScatteredLinearMap.lean` and
`PaperLib/FieldTheory/Finite/TraceAdjointEquiv.lean`.
