# Uniform and couniform dimensions of inverse polynomial modules over skew Ore polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sebastián Higuera and Armando Reyes, *Uniform and couniform dimensions of
inverse polynomial modules over skew Ore polynomials*, `arXiv:2408.07073` (`math.RA`).

## Formalization Notes

Formalization notes and statement discrepancies identified in Sebastián Higuera and Armando Reyes,
*Uniform and couniform dimensions of inverse polynomial modules over skew Ore polynomials*,
`arXiv:2408.07073` (`math.RA`, compiled source `main.tex`).

### 1. Skew-Derivation Compatibility Needed for Associativity in Definition 2.1

- **Source location**: `main.tex`, Section 2, Definition 2.1 (lines 115–117) and lines 137–145.
- **Note**: Definition 2.1 defines the skew Ore polynomial ring $A := R(x; \sigma, \delta)$
  for an arbitrary ring automorphism $\sigma$ of $R$ and locally nilpotent $\sigma$-derivation
  $\delta$ via the commutation rule $x r = \sigma(r) x + x \delta(r) x$, and Section 2 states
  that $x^{-1} r = \sigma'(r) x^{-1} + \delta'(r)$ with $\sigma' = \sigma^{-1}$ and
  $\delta' = -\delta \sigma^{-1}$. Without a compatibility relation between $\sigma$ and $\delta$
  (specifically that $\delta'$ is a $\sigma'$-derivation, equivalently
  $\delta(rs) = r\delta(s) + \delta(r)\sigma(s)$ for all $r, s \in R$, which holds whenever
  $\delta \circ \sigma = \sigma \circ \delta$), multiplication on $R(x; \sigma, \delta)$ is not
  associative.
- **Lean counterexample**: `Papers.arxiv_2408_07073.erratum_associativity_counterexample` in
  `Papers/arxiv-2408.07073/DualAndErrata.lean`. Over the noncommutative ring
  $R = T_2(\mathbb{Q}) \times T_2(\mathbb{Q})$ of pairs of $2 \times 2$ upper-triangular matrices
  over $\mathbb{Q}$, the coordinate-swap automorphism $\sigma(A, B) = (B, A)$ and the inner
  $\sigma$-derivation $\delta(p) = \sigma(p)u - u p$ with $u = (e_{12}, 0)$ satisfy $\delta^2 = 0$
  (hence $\delta$ is locally nilpotent), yet $(x \cdot r) \cdot s \neq x \cdot (r \cdot s)$ for
  $r = (e_{11}, 0)$ and $s = (0, e_{11})$.
- **Formalized statement**: Assuming `IsSkewOreCompatible σ δ` (derived automatically from
  $\delta \circ \sigma = \sigma \circ \delta$ in `isSkewOreCompatible_of_commute`, and hence
  automatic when $\sigma = \mathrm{id}_R$ or $\delta = 0$), `SkewOrePoly.ringInstance` constructs
  an associative ring structure on $R(x; \sigma, \delta)$ satisfying $x r = \sigma(r) x + x \delta(r) x$
  (`SkewOrePoly.X_mul_C`).

### 2. Monomial Exponent in Equation (2.3)

- **Source location**: `main.tex`, Section 2, Equation (2.3) (lines 155–157).
- **Note**: Equation (2.3) writes
  $(r x^{-k})(s x^{-k'}) = \sum_{i=0}^k r f_k^i(s) x^{-(k + k')}$, placing the constant exponent
  $-(k + k')$ inside the sum instead of $-(i + k')$. By Equation (2.2),
  $x^{-k} s = \sum_{i=0}^k f_k^i(s) x^{-i}$, so multiplying on the left by $r$ and on the right
  by $x^{-k'}$ yields $\sum_{i=0}^k r f_k^i(s) x^{-(i + k')}$.
- **Lean counterexample**: `Papers.arxiv_2408_07073.erratum_relacion3_exponent_counterexample` in
  `Papers/arxiv-2408.07073/DualAndErrata.lean`. In $\mathbb{Q}[X][x^{-1}]$ with $\sigma = \mathrm{id}$
  and $\delta = d/dX$, taking $k = k' = 1$, $r = 1$, and $s = X$ gives
  $\sum_{i=0}^1 f_1^i(X) x^{-(i+1)} = -x^{-1} + X x^{-2}$, whereas
  $\sum_{i=0}^1 f_1^i(X) x^{-2} = (X - 1) x^{-2}$.
- **Formalized statement**: `InversePolyModule.monomial_rsmul_C` and `InversePolyModule.rsmulR`
  use the corrected exponent $i$ (and hence $i + k'$ after right multiplication by $x^{-k'}$).

### 3. Lemma 4.3, Remark 4.4, Lemma 4.6, Theorem 4.7, and Corollary 4.8 for $\delta(R) \nsubseteq J(R)$

- **Source location**: `main.tex`, Section 4, Lemma 4.3 (lines 288–295), Remark 4.4
  (lines 297–299), Lemma 4.6 (lines 311–318), Theorem 4.7 (lines 322–340), Corollary 4.8
  (lines 344–348), and Section 5 Examples 5.1, 5.3, 5.4, and 5.5 (lines 360–422).
- **Note**: Lemma 4.3, Remark 4.4, Lemma 4.6, Theorem 4.7, and Corollary 4.8 are false as
  stated when $\delta \neq 0$ without requiring $\delta(R) \subseteq J(R)$. Over the 4-element
  commutative Artinian local ring $R = \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ (`DualNumF2`),
  take $\sigma = \mathrm{id}_R$ and the $\mathbb{F}_2$-linear derivation
  $\delta(a + b\varepsilon) = b \cdot 1$ (`dualNumF2Deriv`), for which $\delta^2 = 0$ and
  $\delta(\varepsilon) = 1 \notin J(R) = \varepsilon R$. Here $R$ is right perfect
  (`isRightPerfectRing_dualNumF2`), every right $R$-module including $R[x^{-1}]_R$ is right Bass
  (`isBassModule_dualNumF2_inversePolyModule`), $N = \varepsilon R$ is superfluous in $R_R$
  (`isSuperfluous_dualNumF2MaxIdeal`), and $R_R$ is hollow with $\mathrm{corank}(R_R) = 1$.
  However, in $R[x^{-1}]_A$ ($A = R(x; \mathrm{id}_R, \delta)$), the subset
  $$Q_A = \{ f \in R[x^{-1}] \mid \forall k \in \mathbb{N},\; (f_k)_0 = (f_{k+1})_1 \}$$
  (`dualNumF2CompSubmodule`) is a proper right $A$-submodule ($1 \cdot x^0 \notin Q_A$) satisfying
  $N[x^{-1}]_A + Q_A = R[x^{-1}]_A$ with $Q_A \cap N[x^{-1}]_A = \{0, \varepsilon x^0\} \subseteq_s R[x^{-1}]_A$
  and $R[x^{-1}]_A / Q_A$ and $R[x^{-1}]_A / N[x^{-1}]_A$ both hollow. Consequently,
  $N[x^{-1}]_A \nsubseteq_s R[x^{-1}]_A$, $R[x^{-1}]_A$ is not hollow, and
  $\mathrm{corank}(R[x^{-1}]_A) = 2 \neq 1 = \mathrm{corank}(R_R)$.
  In addition, even when $\delta = 0$ (where Lemma 4.3 is true), the intermediate ungraded step
  $\langle P_k \rangle + N_R = M_R$ in the source proof of Lemma 4.3 fails for a fixed $k$ when
  $P_R$ mixes degrees.
- **Lean counterexamples**:
  - `Papers.arxiv_2408_07073.dualNumF2_couniformDim_eq_two` in
    `Papers/arxiv-2408.07073/DualNumCounterexample.lean` and
    `Papers.arxiv_2408_07073.erratum_lemma4_3_counterexample`,
    `Papers.arxiv_2408_07073.erratum_remark4_4_counterexample`,
    `Papers.arxiv_2408_07073.erratum_lemma4_6_counterexample`,
    `Papers.arxiv_2408_07073.erratum_theorem4_7_counterexample`, and
    `Papers.arxiv_2408_07073.erratum_corollary4_8_counterexample` in
    `Papers/arxiv-2408.07073/DualAndErrata.lean`.
  - `Papers.arxiv_2408_07073.erratum_lemma4_3_proof_step_counterexample` in
    `Papers/arxiv-2408.07073/DualAndErrata.lean` (for the ungraded $P_0$ projection step over
    $R = \mathbb{F}_2$, $\delta = 0$).
- **Amended statements**:
  - For arbitrary $(\sigma, \delta)$, the reverse implications
    $N[x^{-1}]_A \subseteq_s M[x^{-1}]_A \implies N_R \subseteq_s M_R$
    (`isSuperfluous_of_inversePolySubmodule`) and
    $M[x^{-1}]_A\text{ hollow} \implies M_R\text{ hollow}$
    (`isHollowModule_of_isHollowModule_inversePolyModule`), Lemma 4.5 for simple modules
    (`isHollowModule_inversePolyModule_of_isSimpleModule`), and the lower bound
    $\mathrm{corank}(M_R) \le \mathrm{corank}(M[x^{-1}]_A)$
    (`couniformDim_le_couniformDim_inversePolyModule`) hold unconditionally.
  - Whenever $\delta(R) \subseteq J(R)$ (`∀ r : R, δ r ∈ Ring.jacobson R`, witnessed non-vacuously
    with both $\sigma \neq \mathrm{id}$ and $\delta \neq 0$ over $\mathbb{Q}[\varepsilon]/(\varepsilon^3)$
    in `jointWitness_truncPoly3Rat_nonDegenerate`, and specializing to $\delta = 0$), every maximal
    right $R$-submodule $P_R \subsetneq M[x^{-1}]_R$ annihilates $J(R)$, so $P_k$ is a right
    $R$-submodule of $M_R$ and the full statements of Lemma 4.3
    (`isSuperfluous_inversePolySubmodule_of_delta_mem_jacobson`,
    `isSuperfluous_inversePolySubmodule_of_delta_eq_zero`), Remark 4.4
    (`isSuperfluous_inversePolySubmodule_of_isRightPerfect_delta_mem_jacobson`,
    `isSuperfluous_inversePolySubmodule_of_isRightPerfect_delta_eq_zero`), Lemma 4.6
    (`isHollowModule_inversePolyModule_of_delta_mem_jacobson`,
    `isHollowModule_inversePolyModule_of_isRightPerfect_delta_mem_jacobson`,
    `isHollowModule_inversePolyModule_of_delta_eq_zero`,
    `isHollowModule_inversePolyModule_of_isRightPerfect_delta_eq_zero`), Theorem 4.7
    (`couniformDim_inversePolyModule_of_delta_mem_jacobson`,
    `couniformDim_inversePolyModule_of_delta_eq_zero`), Corollary 4.8
    (`couniformDim_inversePolyModule_of_isRightPerfect_delta_mem_jacobson`,
    `couniformDim_inversePolyModule_of_isRightPerfect_delta_eq_zero`), and Corollary 4.9
    (`couniformDim_inversePolyModule_of_isRightPerfect_refl`) hold.
  - Over any semisimple ring $R$ (in particular over any division ring $D$ in Example 5.4), every
    superfluous submodule is $0$ and every hollow $R$-module is simple, so
    $\mathrm{corank}(M[x^{-1}]_A) = \mathrm{corank}(M_R)$ holds unconditionally for arbitrary
    $(\sigma, \delta)$ via Lemma 4.5 (`couniformDim_inversePolyModule_of_isSemisimpleRing`,
    `example_5_4_smits_couniformDim`). In Section 5, Example 5.2 ($MW_q$, where $\delta = 0$ after
    Lopes's change of variables) also satisfies the couniform equality
    (`example_5_2_meromorphicWeyl_couniformDim`), whereas Examples 5.1, 5.3 ($c \neq 0$), and 5.5
    ($p_{11} \neq 0$) over $K[X]$ fail in general when $\delta \neq 0$ (e.g. for $K = \mathbb{F}_2$
    and $M = \mathbb{F}_2[X]/(X^2)$).

### 4. Minor Proof-Formula Typo in Lemma 3.1

- **Source location**: `main.tex`, Section 3, proof of Lemma 3.1 (line 229).
- **Note**: For $0 \neq m(x) \in M[x^{-1}]_A$ of degree $k$ with leading coefficient $m_k$,
  the proof writes $m(x)(x^{k-1}\sigma(r)) = m_k r x^{-1} - m_k \delta(r)$, which does not apply
  when $k = 0$ and omits the lower-degree term $m_{k-1}\sigma(r)$ when $k \ge 1$. Multiplying on
  the right by $x^k r$ yields $m(x) x^k r = m_k r x^0 \in N[x^{-1}]_A \setminus \{0\}$ uniformly
  for all $k \ge 0$, so the statement of Lemma 3.1 holds verbatim (`essential_inversePolySubmodule`).

## Source & Attribution

- **Title**: *Uniform and couniform dimensions of inverse polynomial modules over skew Ore polynomials*
- **Author(s)**: Sebastián Higuera, Armando Reyes
- **Copyright**: Copyright © 2024 Sebastián Higuera, Armando Reyes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07073v1 (`arXiv:2408.07073v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2408_07073`, exported by
[`Papers/arxiv-2408.07073.lean`](Papers/arxiv_2408_07073/):

- **Sections 2–3 (Skew Ore polynomial rings, inverse polynomial modules, compatibility, and
  uniform dimension)**: Complete formalization of Definition 2.1, Example 2.2 (1)–(6), word-sum
  endomorphisms $f_j^i$ (Equation (2.2)), Definition 2.4, Example 2.5 (1)–(2), Proposition 2.6,
  the right $A$-module $M[x^{-1}]_A$ (Equations (3.1)–(3.2)), Lemma 3.1, Lemma 3.2, and Theorem 3.3
  ($\mathrm{rudim}(M[x^{-1}]_A) = \mathrm{rudim}(M_R)$).
- **Section 4 (Couniform dimension)**: Complete formalization of Definition 4.1, Proposition 4.2
  (a)–(b), Lemma 4.5 for simple modules (valid for arbitrary $(\sigma, \delta)$), the unconditional reverse
  implications and lower bound $\mathrm{corank}(M_R) \le \mathrm{corank}(M[x^{-1}]_A)$ for
  arbitrary $(\sigma, \delta)$, the sharp repaired equivalences and couniform dimension equalities
  of Lemma 4.3, Remark 4.4, Lemma 4.6, Theorem 4.7, Corollary 4.8, and Corollary 4.9 whenever
  $\delta(R) \subseteq J(R)$ (including $\delta = 0$) or when $R$ is semisimple, and formal
  counterexamples over $R = \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ refuting the stated
  $\delta \neq 0$ claims when $\delta(R) \nsubseteq J(R)$ (see `## Formalization Notes`).
- **Section 5 (Examples)**: Formalization of Examples 5.1–5.5 (Jordan plane, $q$-meromorphic
  Weyl algebra $MW_q$, Golovashkin–Maksimov algebra $Q(0,b,c)$, Smits's higher-order skew Ore
  polynomial rings over division rings, and trimmed double Ore extensions $R_P[y_1, y_2; \sigma]$),
  including uniform and valid couniform dimension preservation theorems, joint non-vacuity
  witnesses, and compiling formalization notes counterexamples.

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`SkewOreRing.lean`](Papers/arxiv_2408_07073/SkewOreRing.lean) | Section 2 (Def. 2.1, Eq. (2.1), Eq. (2.2) `wordSum`) | `IsSkewOreCompatible`, `wordSum`, `SkewOrePoly`, `SkewOrePoly.ringInstance`, `SkewOrePoly.X_mul_C`, `SkewOrePoly.X_mul_C_eq_sum` |
| [`InversePolyModule.lean`](Papers/arxiv_2408_07073/InversePolyModule.lean) | Sections 2–3 (Eq. (2.2) `rsmulR`, Eqs. (3.1)–(3.2)) | `InversePolyModule`, `moduleOpR`, `moduleOpSkewOre`, `monomial_one_rsmul_C`, `monomial_rsmul_X_pow`, `inversePolySubmodule`, `quotientEquiv` |
| [`Compatibility.lean`](Papers/arxiv_2408_07073/Compatibility.lean) | Section 2 (Def. 2.4, Ex. 2.5, Prop. 2.6) | `IsCompatible`, `IsCompletelyCompatible`, `IsCompletelyCompatible.mem_submodule_pow`, `quotient`, `inv` |
| [`UniformDimension.lean`](Papers/arxiv_2408_07073/UniformDimension.lean) | Section 3 (Lemmas 3.1–3.2, Theorem 3.3) | `IsUniformModule`, `essential_inversePolySubmodule`, `uniform_inversePolySubmodule`, `rightUniformDim`, `rightUniformDim_inversePolyModule` |
| [`CouniformProperties.lean`](Papers/arxiv_2408_07073/CouniformProperties.lean) | Section 4 (Def. 4.1, Prop. 4.2) | `couniformDim`, `IsHollowModule`, `couniformDim_quotient_eq_of_isSuperfluous`, `couniformDim_dfinsupp`, `couniformDim_lt_top_iff`, `IsBassModule`, `IsRightPerfectRing` |
| [`CouniformDimension.lean`](Papers/arxiv_2408_07073/CouniformDimension.lean) | Section 4 (Lemmas 4.3–4.6, Thm. 4.7, Cors. 4.8–4.9) | `isSuperfluous_of_inversePolySubmodule`, `isSuperfluous_inversePolySubmodule_of_delta_mem_jacobson`, `isHollowModule_inversePolyModule_of_isSimpleModule`, `isHollowModule_inversePolyModule_of_delta_mem_jacobson`, `couniformDim_inversePolyModule_of_delta_mem_jacobson`, `couniformDim_inversePolyModule_of_isSemisimpleRing`, `couniformDim_inversePolyModule_of_delta_eq_zero`, `couniformDim_inversePolyModule_of_isRightPerfect_delta_eq_zero` |
| [`Examples.lean`](Papers/arxiv_2408_07073/Examples.lean) | Sections 2 & 5 (Ex. 2.2, Ex. 5.1–5.5) | `quantumPlaneSkewOre`, `jordanPlaneSkewOre`, `meromorphicWeylSkewOre`, `golovashkinMaksimovSkewOre`, `smitsSkewOre`, `example_5_1_jordanPlane`–`example_5_5_trimmedDoubleOre_couniformDim_zero`, `example_5_2_meromorphicWeyl_couniformDim`, `example_5_4_smits_couniformDim` |
| [`DualNumCounterexample.lean`](Papers/arxiv_2408_07073/DualNumCounterexample.lean) | Section 4 Note 3 (`𝔽₂[ε]/(ε²)`) | `DualNumF2`, `isRightPerfectRing_dualNumF2`, `dualNumF2Deriv`, `isBassModule_dualNumF2_inversePolyModule`, `dualNumF2CompSubmodule`, `dualNumF2_couniformDim_eq_two` |
| [`DualAndErrata.lean`](Papers/arxiv_2408_07073/DualAndErrata.lean) | Joint witnesses & `## Formalization Notes` | `jointWitness_quantumPlane_polyResidue`, `TruncPoly3Rat`, `isRightPerfectRing_truncPoly3Rat`, `jointWitness_truncPoly3Rat_nonDegenerate`, `erratum_*_counterexample` |
