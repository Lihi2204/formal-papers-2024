# Formalization of `arXiv:2411.11184` — A Lie Group Corresponding to the Free Lie Algebra and Its Universality

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statement discrepancies and proof adjustments encountered when formalizing
Yury A. Neretin, *A Lie group corresponding to the free Lie algebra and its universality*,
`arXiv:2411.11184` (`2025-03-29`), against the compiled LaTeX source
`main.tex`. Each item is paired with a compiling counterexample on
genuine mathematical carriers and its corresponding repair or bypass in the Lean 4 formalization.

---

### 1. Theorem 1.3 (§1.4, `main.tex:629–636`, eq. (1.4)): Missing $g \ne 0$ / $c_\emptyset = 1$ condition

- **Compiled statement**: Theorem 1.3 states that an element $g \in \overline{\mathrm{Afr}}_n$ lies
  in $\overline{\mathrm{Fr}}_n = \exp(\overline{\mathfrak{fr}}_n)$ if and only if
  $\Delta g = g \otimes g$.
- **Note**: The zero formal series $g = 0 \in \overline{\mathrm{Afr}}_n$ satisfies
  $\Delta(0) = 0 \otimes 0$, since $\Delta$ is an algebra homomorphism. However, every
  $g = \exp(x)$ ($x \in \overline{\mathfrak{fr}}_n$) has unit constant term $c_\emptyset = 1$,
  so $0 \notin \overline{\mathrm{Fr}}_n$. Similarly, in the quadratic shuffle equations (1.5)
  (`main.tex:640–642`), the $(\emptyset, \emptyset)$ equation gives
  $c_\emptyset^2 = c_\emptyset$; excluding $g = 0$ forces $c_\emptyset = 1$ and suffices for
  membership in $\overline{\mathrm{Fr}}_n$.
- **Counterexample witness**:
  `Papers.arxiv_2411_11184.zero_coproductComplete_and_notMem_FrCompleteSet` in
  `Papers/arxiv_2411_11184/FormalGroup.lean`, proving
  `coproductComplete n 0 = tmulComplete 0 0 ∧ (0 : AfrComplete n) ∉ FrCompleteSet n` for every
  `n : ℕ`.
- **Amended formalization**: `Papers.arxiv_2411_11184.mem_FrCompleteSet_iff_coproduct` (`g ≠ 0 ∧
  coproductComplete n g = tmulComplete g g`),
  `Papers.arxiv_2411_11184.mem_FrCompleteSet_iff_coeff_one_and_coproduct` (`coeff 1 g = 1 ∧
  coproductComplete n g = tmulComplete g g`), and
  `Papers.arxiv_2411_11184.mem_FrCompleteSet_iff_shuffle_system` (`FormalGroup.lean`).

---

### 2. Observation 2.6 (§2.2, `main.tex:1082–1118`): Missing $n \ge 2$ hypothesis

- **Compiled statement**: Observation 2.6 states without explicit hypothesis on the number of
  generators $n$ that the image of $\exp : \mathfrak{fr}_n^\infty \to \mathrm{Fr}_n^\infty$ does
  not contain a neighborhood of the identity $1 \in \mathrm{Fr}_n^\infty$. Its proof immediately
  selects two generators $\omega_1, \omega_2$; the condition $n \ge 2$ is mentioned only later in
  §2.4 Remark (b) (`main.tex:1392`).
- **Note**: For $n = 1$, $\mathrm{Afr}_1$ is commutative,
  $\mathfrak{fr}_1^\infty = \mathbb{R}\omega_0$ is $1$-dimensional, and
  $\exp : \mathfrak{fr}_1^\infty \to \mathrm{Fr}_1^\infty$ is surjective, so its image is all of
  $\mathrm{Fr}_1^\infty$ and trivially contains a neighborhood of the identity. (For $n = 0$,
  $\mathrm{Fr}_0^\infty$ is trivial and $\exp$ is likewise surjective.)
- **Counterexample witness**:
  `Papers.arxiv_2411_11184.observation_2_6_counterexample_one` in
  `Papers/arxiv_2411_11184/BanachGroups.lean`, proving
  `Function.Surjective (expInfty 1) ∧ Set.range (expInfty 1) ∈ 𝓝 (1 : FrInfty 1)`.
- **Amended formalization**: `Papers.arxiv_2411_11184.observation_2_6` in `BanachGroups.lean`,
  stating `¬ Set.range (expInfty n) ∈ 𝓝 (1 : FrInfty n)` under the explicit hypothesis `2 ≤ n`.

---

### 3. Proof of Theorems 2.10–2.11 (§2.4, `main.tex:1519–1522`): Nonexistence of linear discrete central quotients

- **Compiled text**: In reducing Theorems 2.10–2.11 to the linear
  case (`Lemma 2.12`), the proof states:
  *"By Ado theorem, any finite-dimensional Lie algebra admits a faithful representation.
  Equivalently, for any connected Lie group $G$ some quotient of $G$ by a discrete subgroup $Z$
  in its center is a linear group."*
- **Note**: While Ado's theorem provides a faithful finite-dimensional representation of the
  Lie algebra $\mathfrak{g}$, this does not imply that every connected real Lie group $G$ admits a
  discrete central subgroup $Z \le Z(G)$ such that $G / Z$ is linear (i.e., admits a faithful
  continuous finite-dimensional real representation). Consider the connected $3$-dimensional real
  Lie group $G = H_3(\mathbb{R}) / 2\pi\mathbb{Z} \cong \mathbb{R} \times \mathbb{R} \times S^1$
  (the Heisenberg group modulo a central discrete subgroup $2\pi\mathbb{Z}$). In any continuous
  finite-dimensional real representation of $G$, the infinitesimal central generator $C = [A, B]$
  commutes with $A$ and is therefore nilpotent; combined with $\exp(2\pi C) = I$, this forces
  $C = 0$, so the representation is trivial on the entire connected central circle $Z(G) \cong S^1$.
  Consequently, for every discrete subgroup $D \le Z(G)$, the quotient $G / D$ admits no faithful
  continuous finite-dimensional real linear representation.
- **Counterexample witness**:
  `Papers.arxiv_2411_11184.HeisenbergCircle.heisenbergCircle_no_linear_discrete_central_quotient`
  (together with `HeisenbergCircle.heisenbergCircle_rep_trivial_on_center`) in
  `Papers/arxiv_2411_11184/HeisenbergCounterexample.lean`, constructing `HeisenbergCircle` as a
  connected $3$-dimensional smooth real Lie group and proving that no quotient `HeisenbergCircle ⧸ D`
  by a discrete central subgroup `D` injects continuously into `(V →L[ℝ] V)ˣ` for any
  finite-dimensional real normed space `V`.
- **Bypass in the formalization**: Theorems 2.10 and 2.11 (`theorem_2_10`, `theorem_2_11_a`,
  `theorem_2_11_b` in `Papers/arxiv_2411_11184/Universality.lean`) remain completely true as
  stated, and are proved directly without forming a linear quotient of $G$. Specifically, Ado's
  theorem in characteristic zero (`TauCeti.adoCharZero`) yields a faithful finite-dimensional real
  Lie-algebra representation $\rho : \mathfrak{g} \to \mathrm{End}_{\mathbb{R}}(V)$ directly at
  the Lie-algebra level. For $\xi > \sum_j \|\rho(X_j)\|$, the continuous Lie-algebra homomorphism
  $\mathfrak{fr}_n^\xi \to \mathfrak{g}$ integrates via $\mathrm{Exp}$ and local
  Baker–Campbell–Hausdorff compatibility (`exists_hom_FrXi_of_faithful_lieRep` in
  `LocalExtension.lean`) to a local group homomorphism on a neighborhood of $1 \in \mathrm{Fr}_n^\xi$,
  which then extends uniquely to a global continuous homomorphism $\mathrm{Fr}_n^\xi \to G$ via the
  scaling contraction on $\mathrm{Fr}_n^\xi$ (`extend_local_hom_FrXi` in `LocalExtension.lean`). In
  addition, `theorem_2_10_heisenbergCircle` and `theorem_2_11_a_heisenbergCircle`
  (`Universality.lean`) directly exhibit the universal quotient maps onto $H_3(\mathbb{R})/2\pi\mathbb{Z}$.

## Source & Attribution

- **Title**: *A Lie group corresponding to the free Lie algebra and its universality*
- **Author(s)**: Yury A. Neretin
- **Copyright**: Copyright © 2025 Yury A. Neretin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11184 (`arXiv:2411.11184v2`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Verification

This directory contains a Lean 4 formalization of Yury A. Neretin, *A Lie group corresponding to
the free Lie algebra and its universality* (`arXiv:2411.11184`, `2025-03-29`,
`main.tex`). All declarations reside inside
`namespace Papers.arxiv_2411_11184`, contain zero `sorry`s, and are verified **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproven
conjectures.

**Formalized scope and statement notes**:
- **Complete section coverage (§1.1–§1.5, §2.1–§2.4)**: Every numbered definition, construction,
  lemma, proposition, theorem, corollary, and observation in the compiled text is formalized,
  culminating in universality and uniqueness for $\mathrm{Fr}_n^\infty$ (`theorem_2_10`) and
  $\mathrm{Fr}_n^\xi$ (`theorem_2_11_a`, `theorem_2_11_b`), together with concrete non-trivial
  witnesses (`Circle` for $U(1) \cong \mathrm{SO}(2)$, `Matrix.specialOrthogonalGroup (Fin k) ℝ`
  for $\mathrm{SO}(k)$, `Matrix.unitaryGroup (Fin k) ℂ` for $\mathrm{U}(k)$, and the non-linear
  $3$-dimensional Lie group $H_3(\mathbb{R})/2\pi\mathbb{Z}$).
- **Finite-dimensional Lie groups in §2.4**: Following the paper's standing context in §2.4
  (`main.tex:1318–1328`, appealing to Ado's theorem and local surjectivity of $\mathrm{Exp}$),
  Theorems 2.10–2.11 and Lemma 2.12 are stated for connected finite-dimensional real Lie groups
  (`[FiniteDimensional ℝ E] [LieGroup I ∞ G] [ConnectedSpace G]`). Note that in `main.tex:1318`
  the adjective `linear` is commented out (`%linear`), so Theorems 2.10–2.11 apply to general
  connected finite-dimensional real Lie groups (including non-linear groups such as
  $H_3(\mathbb{R})/2\pi\mathbb{Z}$), while Lemma 2.12 (`l:th`) covers the linear case.
- **Discrepancies and repairs**: See [Formalization Notes](#formalization-notes) for the three verified discrepancies
  in `main.tex` (Theorem 1.3 excluding $g = 0$ / requiring $c_\emptyset = 1$, Observation 2.6
  requiring $n \ge 2$, and the nonexistence of linear discrete central quotients for
  $H_3(\mathbb{R})/2\pi\mathbb{Z}$ in the §2.4 proof), each accompanied by a compiling Lean
  counterexample and repair/bypass.

---

## Module Map

| Module | Topic | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2411_11184.lean`](Papers/arxiv_2411_11184/) | Root umbrella importing all 13 paper submodules | Re-exports all declarations in `Papers.arxiv_2411_11184` |
| [`Basic.lean`](Papers/arxiv_2411_11184/Basic.lean) | §1.1 Free associative algebra $\mathrm{Afr}_n$ and formal completion $\overline{\mathrm{Afr}}_n$ | `Word`, `Afr`, `AfrHomog`, `AfrPos`, `AfrComplete`, `withSeminorms_seminormWord`, `AfrCompletePos` |
| [`ExpAndDilation.lean`](Papers/arxiv_2411_11184/ExpAndDilation.lean) | §1.1 Formal $\exp$, $\ln$, scaling $\mathcal{M}_\xi$, and anti-automorphism $x^\circ$ | `seriesExp`, `seriesLog`, `seriesLog_seriesExp`, `seriesExp_seriesLog`, `dilation`, `starCirc` |
| [`Coproduct.lean`](Papers/arxiv_2411_11184/Coproduct.lean) | §1.2 Coproduct $\Delta$ on $\mathrm{Afr}_n$ and completed tensor square | `subword`, `coproductAfr`, `AfrTensorComplete`, `coproductComplete`, `coproductComplete_seriesExp_of_primitive`, `coproductComplete_seriesLog_of_grouplike` |
| [`FreeLieAlgebra.lean`](Papers/arxiv_2411_11184/FreeLieAlgebra.lean) | §1.3 Free Lie algebra $\mathfrak{fr}_n$, $\overline{\mathfrak{fr}}_n$, and Friedrichs' theorem | `frLie`, `frToAfr`, `universalEnvelopingEquivAfr`, `mem_frSubalgebra_iff_coproduct`, `frComplete`, `mem_frComplete_iff_coproduct` |
| [`FormalGroup.lean`](Papers/arxiv_2411_11184/FormalGroup.lean) | §1.4 Formal group $\overline{\mathrm{Fr}}_n$, Campbell–Hausdorff, Ree's theorem, shuffles | `existsUnique_bch_frComplete`, `FrComplete`, `inv_eq_starCirc`, `mem_FrCompleteSet_iff_coproduct`, `zero_coproductComplete_and_notMem_FrCompleteSet`, `shuffleWord`, `mem_FrCompleteSet_iff_shuffle_system`, `isClosed_FrCompleteSet` |
| [`OrderedExponential.lean`](Papers/arxiv_2411_11184/OrderedExponential.lean) | §1.5 Logarithmic derivatives and ordered exponentials in $\overline{\mathrm{Fr}}_n$ | `proposition_1_5`, `orderedExp`, `orderedExp_volterra`, `orderedExp_mem_FrCompleteSet`, `proposition_1_6_a`, `proposition_1_6_b`, `orderedExp_const`, `orderedExp_piecewise_const`, `orderedExp_shift` |
| [`BanachAlgebras.lean`](Papers/arxiv_2411_11184/BanachAlgebras.lean) | §2.1 Weighted $\ell^1$ Banach algebras $\mathrm{Afr}_n^\xi$ and Fréchet algebra $\mathrm{Afr}_n^\infty$ | `xiNorm`, `AfrXi`, `AfrInfty`, `dilationXi`, `dilationInfty`, `evalBanachXi`, `evalBanachInfty`, `proposition_2_1_a`, `proposition_2_1_b`, `continuous_dilationXi_Icc`, `continuous_dilationInfty_Icc` |
| [`BanachGroups.lean`](Papers/arxiv_2411_11184/BanachGroups.lean) | §2.2 Groups $\mathrm{Fr}_n^\xi, \mathrm{Fr}_n^\infty$, Polish/contractible properties, $\exp$/$\ln$ | `frXi`, `frInfty`, `FrXi`, `FrInfty`, `FrXi.iso`, `isClosed_FrXiSet`, `instPolishSpaceFrXi`, `instContractibleSpaceFrXi`, `simplyConnectedSpace_FrXi`, `expXi`, `expInfty`, `logXi`, `subgroup_closure_range_expXi_eq_top`, `observation_2_6`, `observation_2_6_counterexample_one` |
| [`Density.lean`](Papers/arxiv_2411_11184/Density.lean) | §2.2–§2.3 Ordered exponentials in $\mathrm{Fr}_n^\xi$, Lemma 2.9, and density in $\mathrm{Fr}_n^\infty$ | `frToInfty`, `denseRange_frToInfty`, `volterraOp`, `volterraResolvent`, `orderedExpXi`, `lemma_2_8_a`, `lemma_2_8_b`, `lemma_2_9`, `proposition_2_7` |
| [`LocalExtension.lean`](Papers/arxiv_2411_11184/LocalExtension.lean) | §2.4 Contracting local-hom extension, local BCH ODE compatibility, and Lemma 2.12 | `extend_local_hom_of_homomorphic_contraction`, `extend_local_hom_FrXi`, `local_bch_compatible_of_lieRep`, `exists_hom_FrXi_of_faithful_lieRep`, `unique_hom_FrXi`, `lemma_2_12_FrXi`, `lemma_2_12_FrInfty_exists` |
| [`HeisenbergCounterexample.lean`](Papers/arxiv_2411_11184/HeisenbergCounterexample.lean) | §2.4 Counterexample group $H_3(\mathbb{R})/2\pi\mathbb{Z}$ (`## Formalization Notes` §3) | `HeisenbergCircle`, `heisenbergModel`, `HeisenbergCircle.instLieGroup`, `HeisenbergCircle.heisenbergCircle_rep_trivial_on_center`, `HeisenbergCircle.heisenbergCircle_no_linear_discrete_central_quotient` |
| [`Universality.lean`](Papers/arxiv_2411_11184/Universality.lean) | §2.4 Theorems 2.10–2.11 and $S^1$, $H_3(\mathbb{R})/2\pi\mathbb{Z}$ witnesses | `range_freeLieAlgebra_lift`, `surjective_freeLieAlgebra_lift_iff`, `unique_hom_FrInfty`, `theorem_2_10`, `theorem_2_11_a`, `theorem_2_11_b`, `theorem_2_10_circle`, `theorem_2_11_a_circle`, `theorem_2_10_heisenbergCircle`, `theorem_2_11_a_heisenbergCircle` |
| [`ClassicalWitnesses.lean`](Papers/arxiv_2411_11184/ClassicalWitnesses.lean) | §2.4 Remark (b): explicit $2$-generator quotients for $\mathrm{SO}(k)$ and $\mathrm{U}(k)$ | `soMatrixGenerators`, `unitaryMatrixGenerators`, `lieSpan_soMatrixGenerators_eq_top`, `lieSpan_unitaryMatrixGenerators_eq_top`, `theorem_2_10_specialOrthogonalGroup`, `theorem_2_11_a_specialOrthogonalGroup`, `theorem_2_10_unitaryGroup`, `theorem_2_11_a_unitaryGroup` |

---

## Paper-to-Lean Result Index

| Paper Item | Source Location (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |:--- |
| §1.1 $\mathrm{Afr}_n, \overline{\mathrm{Afr}}_n, \exp, \ln, \mathcal{M}_\xi, x^\circ$ | `335–451` | `Afr`, `AfrComplete`, `seriesExp`, `seriesLog`, `dilation`, `starCirc` (`Basic.lean`, `ExpAndDilation.lean`) |
| §1.2 Coproduct $\Delta$ & eq. (1.1) | `453–525` | `coproductAfr`, `coproductComplete`, `tensorCoeff_coproductComplete` (`Coproduct.lean`) |
| Theorem 1.1 (a)–(d) (Friedrichs) | `569–588` | `frToAfr_injective`, `universalEnvelopingEquivAfr`, `mem_frSubalgebra_iff_coproduct`, `frCompleteSeriesToComplete_injective`, `mem_frComplete_iff_coproduct` (`FreeLieAlgebra.lean`) |
| Theorem 1.2 (Campbell–Hausdorff) | `604–610` | `existsUnique_bch_frComplete` (`FormalGroup.lean`) |
| Inversion identity eq. (1.3) | `615–622` | `inv_eq_starCirc` (`FormalGroup.lean`) |
| Theorem 1.3 (Ree) & eq. (1.4) | `629–636` | `mem_FrCompleteSet_iff_coproduct`, `mem_FrCompleteSet_iff_coeff_one_and_coproduct`, `zero_coproductComplete_and_notMem_FrCompleteSet` (`FormalGroup.lean`; see `## Formalization Notes` §1) |
| Shuffle equations eq. (1.5) | `638–659` | `shuffleWord`, `mem_FrCompleteSet_iff_shuffle_system` (`FormalGroup.lean`) |
| Corollary 1.4 | `661–663` | `isClosed_FrCompleteSet`, `instPolishSpaceFrComplete` (`FormalGroup.lean`) |
| Proposition 1.5 & eq. (1.6) | `681–718` | `proposition_1_5`, `deriv_left_log_mem_frComplete` (`OrderedExponential.lean`) |
| Proposition 1.6 (a)–(b) & eqs. (1.7)–(1.9) | `721–820` | `proposition_1_6_a`, `proposition_1_6_b`, `orderedExp_mem_FrCompleteSet`, `orderedExp_unique_absolutelyContinuous`, `orderedExp_unique_continuous_volterra` (`OrderedExponential.lean`) |
| §2.1 $\mathrm{Afr}_n^\xi, \mathrm{Afr}_n^\infty$ | `831–866` | `xiNorm`, `AfrXi`, `AfrInfty`, `dilationXi`, `dilationInfty`, `starCircXi`, `starCircInfty` (`BanachAlgebras.lean`) |
| Proposition 2.1 (a)–(b) | `875–908` | `proposition_2_1_a`, `proposition_2_1_b` (`BanachAlgebras.lean`) |
| Lemma 2.2 | `922–949` | `continuous_dilationXi_Icc`, `continuous_dilationInfty`, `continuous_dilationInfty_Icc` (`BanachAlgebras.lean`) |
| §2.2 Canonical isomorphisms $\mathrm{Fr}_n^\xi \simeq \mathrm{Fr}_n^\eta$ | `977` | `FrXi.iso` (`BanachGroups.lean`) |
| Proposition 2.3 | `981–1002` | `isClosed_FrXiSet`, `isClosed_FrInftySet`, `instPolishSpaceFrXi`, `instPolishSpaceFrInfty` (`BanachGroups.lean`) |
| Proposition 2.4 | `1006–1022` | `instContractibleSpaceFrXi`, `instContractibleSpaceFrInfty`, `simplyConnectedSpace_FrXi`, `simplyConnectedSpace_FrInfty` (`BanachGroups.lean`) |
| Corollary 2.5 | `1051–1060` | `subgroup_closure_range_expXi_eq_top` (`BanachGroups.lean`) |
| Observation 2.6 | `1082–1118` | `observation_2_6` ($n \ge 2$), `observation_2_6_counterexample_one` ($n = 1$) (`BanachGroups.lean`; see `## Formalization Notes` §2) |
| Proposition 2.7 | `1123–1128`, `1275–1312` | `proposition_2_7` (`Density.lean`) |
| Lemma 2.8 (a)–(b) | `1137–1203` | `lemma_2_8_a`, `lemma_2_8_b`, `lemma_2_8_b_uniform` (`Density.lean`) |
| Lemma 2.9 | `1242–1262` | `lemma_2_9` (`Density.lean`) |
| Theorem 2.10 & eq. (2.2) | `1330–1341` | `theorem_2_10`, `unique_hom_FrInfty` (`Universality.lean`) |
| Theorem 2.11 (a)–(b) | `1346–1374` | `theorem_2_11_a`, `theorem_2_11_b` (`Universality.lean`) |
| §2.4 Remark (b) ($\mathrm{U}(k)$, $\mathrm{SO}(k)$, $S^1$, $H_3(\mathbb{R})/2\pi\mathbb{Z}$) | `1390–1398` | `theorem_2_10_circle`, `theorem_2_11_a_circle`, `theorem_2_10_heisenbergCircle`, `theorem_2_11_a_heisenbergCircle` (`Universality.lean`), `theorem_2_10_specialOrthogonalGroup`, `theorem_2_11_a_specialOrthogonalGroup`, `theorem_2_10_unitaryGroup`, `theorem_2_11_a_unitaryGroup` (`ClassicalWitnesses.lean`) |
| Lemma 2.12 (linear Lie groups) | `1400–1508` | `lemma_2_12_FrXi`, `lemma_2_12_FrInfty_exists` (`LocalExtension.lean`) |
| §2.4 Linear quotient remark in proof of Theorems 2.10–2.11 | `1519–1522` | `HeisenbergCircle.heisenbergCircle_no_linear_discrete_central_quotient`, `HeisenbergCircle.heisenbergCircle_rep_trivial_on_center` (`HeisenbergCounterexample.lean`; see `## Formalization Notes` §3) |
