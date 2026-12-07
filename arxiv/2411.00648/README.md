# Formalization of `arXiv:2411.00648v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of Chris Busenhart, *Maximal Circular Point Sets over Arbitrary Fields and an Application to Cryptography* (`arXiv:2411.00648v1`, November 2024).

## Formalization Notes

Source reference: Chris Busenhart, *Maximal Circular Point Sets over Arbitrary Fields and an Application to Cryptography*, [`https://arxiv.org/abs/2411.00648`](https://arxiv.org/abs/2411.00648) (`arXiv:2411.00648v1`, November 2024).

### Note

#### 1. Proposition 3.21 (`\label{prop_alg_crit}`, `arXiv:2411.00648v1`, Section 3.3, lines 1284–1286)

- **Source statement** (`arXiv:2411.00648v1`): For a circle $C(M, r)_{\mathbb{F}}$ ($\chr(\mathbb{F}) \neq 2$, $r \neq 0$) and $q \neq 4 r^2$, states that $q$ is perfect with respect to $C(M, r)_{\mathbb{F}}$ if and only if there exists $t \in \boldsymbol{P}(\mathbb{F})^{*}$ with $q = \left(\frac{4 t r^2}{t^2 + r^2}\right)^2$.
- **Note**: The reverse implication requires $r^2 \in \boldsymbol{P}(\mathbb{F})$ (as well as $t^2 + r^2 \neq 0$ so the denominator is nonzero). In the proof (`arXiv:2411.00648v1`, line 1322), Corollary 3.15 is invoked to deduce $r^2 \in \boldsymbol{P}(\mathbb{F})$, even though Corollary 3.15 only applies once $q$ is known to be perfect (or a 3-point circular point set exists).
- **Lean counterexample**: `FieldPlane.not_prop_alg_crit_as_stated` in `Papers/arxiv_2411_00648/PerfectDistances.lean` constructs the genuine Euclidean circle `circle (0, 0) (1 + Real.sqrt 2)` over `ℝ` (`ringChar ℝ = 0 ≠ 2`, `r ≠ 0`) with `t = 1 ∈ (⊥ : Subfield ℝ)`, `t ≠ 0`, `t ^ 2 + r ^ 2 ≠ 0`, and `q = (4 * t * r ^ 2 / (t ^ 2 + r ^ 2)) ^ 2 = 6 + 4 * √2 ≠ 4 * r ^ 2`, and proves `¬ IsPerfectDistance (0, 0) r q` (since `6 + 4 * √2 ∉ ℚ`).
- **Formalized statement**: `FieldPlane.isPerfectDistance_iff_exists_param` in `Papers/arxiv_2411_00648/PerfectDistances.lean` adds `r ^ 2 ∈ (⊥ : Subfield F)` and `(t : F) ^ 2 + r ^ 2 ≠ 0` to the right-hand side and proves the full equivalence.

#### 2. Proposition 4.9 (`\label{prop_perf_and_square_root}`, `arXiv:2411.00648v1`, Section 4.1, lines 1647–1649)

- **Source statement** (`arXiv:2411.00648v1`): Let $\mathbb{F}$ be a prime field different from $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$, $r \in \mathbb{F}^*$, and $(a_1, a_2) \in C((0, 0), r)_{\mathbb{F}}$. States that $(a_1, a_2)$ has a square root in the rotation group if and only if the induced squared distance $D^2((a_1, a_2), (r, 0))$ is perfect.
- **Note**: The forward implication does not hold at the identity element $(a_1, a_2) = (r, 0)$: $(r, 0)$ is its own square root under $\odot_r$, whereas its induced squared distance is $D^2((r, 0), (r, 0)) = 0$, and perfect distances are strictly nonzero in characteristic $\neq 2$ (as noted in `arXiv:2411.00648v1`, line 1070).
- **Lean counterexample**: `FieldPlane.not_prop_perf_and_square_root_as_stated` in `Papers/arxiv_2411_00648/CircleSquareRoot.lean` uses the genuine prime field `ℚ` (`ringChar ℚ ∉ {2, 3, 5}`), `r = 1 ≠ 0`, and `A = (1, 0) ∈ circle (0, 0) 1`, proving `HasCircleSqrt (1 : ℚ) (1, 0)` alongside `¬ IsPerfectDistance (0, 0) (1 : ℚ) (inducedSqDist 1 (1, 0))`.
- **Amended theorem and antipodal completion**: `FieldPlane.hasCircleSqrt_iff_isPerfectDistance_induced` in `Papers/arxiv_2411_00648/CircleSquareRoot.lean` includes the hypothesis `A ≠ (r, 0)` and proves the equivalence. In addition, the forward proof in `arXiv:2411.00648v1` cites Lemma 3.19, which requires $q \neq 4 r^2$, without treating the antipodal point $(-r, 0)$ where the induced squared distance equals $4 r^2$; `FieldPlane.isPerfectDistance_four_mul_sq_of_primeField` establishes that $4 r^2$ is nevertheless perfect over every prime field $\mathbb{F} \not\cong \mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$ via the third point $(-7r/25, 24r/25)$.

### Formalization Notes on Proofs and Examples

1. **Section 2.2, secant parametrization (`arXiv:2411.00648v1`, lines 433 and 454)**: The remark preceding Corollary 2.13 writes that every admissible parameter $t$ gives a point different from $(0, \pm r)$, whereas $t = 0$ yields $(0, -r)$ (`FieldPlane.paramNeTwo_apply` in `Parametrization.lean`); Corollary 2.13 itself correctly retains $t = 0$.
2. **Section 2.2, Example 2.16 (`\label{ex_f5_zero_radius}`, `arXiv:2411.00648v1`, line 530)**: The closing sentence states that the parabola $y = x^2$ over $\mathbb{F}_5$ contains $(1, 2)$ and $(2, 4)$, whereas $1^2 = 1 \neq 2$ in $\mathbb{F}_5$; both points lie on the line $y = 2x$.
3. **Section 3.1, Lemma 3.4 (`\label{lemma_uniform_prop}`, `arXiv:2411.00648v1`, line 723)**: The formula $\theta^{(q_1, q_2)} \circ (\theta^{(p_1, p_2)})^{-1}$ applies the inverse to the second rotation instead of the first; `FieldPlane.exists_rotationAround_apply_eq` (`Basic.lean`) constructs the transitive rotation directly.
4. **Section 3.2, Example 3.17 (`\label{ex_non_perf}`, `arXiv:2411.00648v1`, line 1166) and Lemma 3.19 (`\label{perf_vers_occurring}`, `arXiv:2411.00648v1`, line 1204)**: Example 3.17 prints $(4, 1)$ in place of $(0, 4)$ as the fourth point of $C((0, 0), 1)_{\mathbb{F}_5}$ (`FieldPlane.circle_zero_one_zmod_five_eq`, `FieldPlane.not_mem_circle_zero_one_zmod_five` in `PerfectDistances.lean`). In the proof of Lemma 3.19, $D^2(P_2, P_3)$ is written $4q$ instead of $4 y^2 = 4 q (1 - q / (4 r^2))$.
5. **Section 3.3, proof of Theorem 3.23 (`\label{theo_general_c-maximal}`, `arXiv:2411.00648v1`, line 1439)**: The characteristic-$0$ paragraph states that $r^2 + t^2 = 0$ never occurs for $t \in \boldsymbol{P}(\mathbb{F})$ when $r \neq 0$, which fails over $\mathbb{C}$ with $r = i$ and $t = 1$ (`FieldPlane.exists_mem_bot_sq_add_sq_eq_zero_complex` in `GeneralFields.lean`). The Table 1 conclusion $\aleph_0$ holds unconditionally (`FieldPlane.cardinal_generalRatCircleSet_of_charZero`, `FieldPlane.exists_cMaximal_complex_I`), because at most two elements $t \in \boldsymbol{P}(\mathbb{F})$ satisfy $t^2 + r^2 = 0$.
6. **Section 4.1, Proposition 4.2 & Example 4.3 (`\label{ex_rotation}`, `arXiv:2411.00648v1`, lines 1563, 1588–1590)**: The displayed norm verification and coordinate product write $a_1 b_1 - a_2 b_2$ instead of $a_1 a_2 - b_1 b_2$ (`FieldPlane.rotMul`, `FieldPlane.toComplex_rotMul_one` in `RotationGroup.lean`).
7. **Section 4.1, Corollary 4.7 proof (`arXiv:2411.00648v1`, line 1628)**: The proof writes $(kr)^n \in \mathbb{N}$ for arbitrary $r \in \mathbb{Q}^*$, which is negative when $r < 0$ and $n$ is odd; `FieldPlane.gaussianInt_pow_notMem_int` (`RotationGroup.lean`) proves the corresponding result over $\mathbb{Z}$ so Corollary 4.7 holds for all $r \neq 0$.
8. **Section 4.1, Proposition 4.9 proof display (`arXiv:2411.00648v1`, line 1666) & Examples 4.10–4.11 (`arXiv:2411.00648v1`, lines 1679–1691)**: Line 1666 omits dividing $2 r^2 - 2 a_1 r$ by $4$. Example 4.10 writes $(8/5, 6/5) \in C((0, 0), 1)_{\mathbb{Q}}$ instead of $C((0, 0), 2)_{\mathbb{Q}}$ (`FieldPlane.not_mem_circle_one_eight_fifths_six_fifths`) and gives $D^2((8/5, 6/5), (2, 0)) = 16/5$ (the value for $(6/5, 8/5)$) rather than $8/5$ (`FieldPlane.inducedSqDist_two_eight_fifths_six_fifths`); neither is a rational square. Example 4.11 writes $(0, 1)$ instead of $(1, 0)$ as the base point (`FieldPlane.not_hasRationalSqDist_one_zero_zero_one`), and restricting strictly to $t \in \mathbb{Q}_+$ ($t > 0$) omits $(-1, 0)$, which is obtained at $t = 0$ (`FieldPlane.neg_one_zero_notMem_pos_range_rotMul_one_paramNeTwo_sq` in `CircleSquareRoot.lean`).
9. **Section 4.2, binary exponentiation (`arXiv:2411.00648v1`, lines 1708–1710)**: The sum starts at $j = 1$ rather than $j = 0$, omitting the $2^0$ bit; `FieldPlane.circle_pow_binary_expansion` (`RotationGroup.lean`) sums over `Finset.range (N + 1)` starting at $j = 0$.

## Source & Attribution

- **Title**: *Maximal Circular Point Sets over Arbitrary Fields and an Application to Cryptography*
- **Author**: Chris Busenhart (Departement of Mathematics, ETH Zürich)
- **Copyright**: Copyright © 2024 Chris Busenhart (retained under CC BY 4.0)
- **Source**: [`https://arxiv.org/abs/2411.00648`](https://arxiv.org/abs/2411.00648) (`arXiv:2411.00648v1`, November 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 Section 5 without representations or warranties of any kind (see [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2411_00648.lean`, `Papers/arxiv_2411_00648/*.lean`) and the accompanying documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2411.00648v1` (adapted Lean code licensed under Apache-2.0). All compiled mathematical definitions, propositions, lemmas, theorems, corollaries, and examples from Sections 2–4 have been translated and formalized in Lean 4, including explicit repaired statements and counterexamples for the two proposition statement discrepancies documented in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement by or affiliation with the original author or ETH Zürich is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, facts, propositions, lemmas, theorems, corollaries, and concrete examples in Sections 2.1, 2.2, 3.1, 3.2, 3.3, 4.1, and 4.2 of `arXiv:2411.00648v1` (excluding commented LaTeX draft notes).
- **Discrepancies**: Two proposition statements require additional hypotheses for validity (`Proposition 3.21` and `Proposition 4.9`); compiling counterexamples and repaired equivalences are included and documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2411.00648v1`) | Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 2.1 (Facts 2.1–2.3, Definitions 2.4–2.12) | `Papers/arxiv_2411_00648/Basic.lean` | Prime/finite field facts (`IsPrimeField`, `finiteField_card_prime_pow`, `finiteField_embed_iff_dvd`, `finiteField_not_isSquare_neg_one_iff`), `IsPrimeSquare`, translations and rotations (`translationSubgroup`, `rotationSubgroup`), `sqDist`, `circle`, rational/circular point sets, e- and c-maximality, `ZMod 7` examples |
| Section 2.2 (Corollary 2.13 – Example 2.16) | `Papers/arxiv_2411_00648/Parametrization.lean` | Secant parametrizations (`paramCharTwo`, `paramNeTwo`), circle cardinality (`cardinal_circle`, `card_circle_of_finite`), `sqDist` parametrization (`sqDist_paramNeTwo`), char-2 vanishing and char-`≠ 2` non-vanishing, `ZMod 5` zero-radius example |
| Section 3.1 (Example 3.1 – Theorem 3.9) | `Papers/arxiv_2411_00648/PrimeField.lean` | Uniformity property (`HasUniformityProperty`), square-class coset map (`circleCosetMap`, `signHom`, `ratUnitsCosetEquiv`), prime-field partition (`theorem_prime_field_partition`), `ZMod 13` and `ℚ` cardinality theorems |
| Sections 3.2–3.3 (Example 3.10 – Lemma 3.22) | `Papers/arxiv_2411_00648/PerfectDistances.lean` | `IsPerfectDistance`, `HasExtensionProperty`, `HasAlgCircleProp`, radius condition (`r_sq_mem_primeField_of_card_ge_three`), extension equivalence, prime-field occurrence (Lemma 3.19) and triangle side rationality (Example 3.20), amended Proposition 3.21 (`isPerfectDistance_iff_exists_param`), multiplicity (`exists_two_mem_circle_sqDist_eq_iff`, Lemma 3.22), `ZMod 5`, `ZMod 7`, and `F₄₉` examples |
| Section 3.3 (Theorem 3.23 – Corollary 3.24) | `Papers/arxiv_2411_00648/GeneralFields.lean` | `perfectParam` fiber structure, explicit `generalRatCircleSet`, universal existence (`exists_isCMaximalCircularPointSet`), 15-case Table 1 classification (`theorem_general_cMaximal`), `-1`-square congruence (`finiteField_isSquare_neg_one_iff_mod_four`), `F₉`/`F₄₉`/`ℝ`/`ℂ` witnesses |
| Section 4.1 (Definition 4.1 – Corollary 4.7) & Section 4.2 | `Papers/arxiv_2411_00648/RotationGroup.lean` | Rotation product `rotMul` and group `circleCommGroup`, embedding into `Circle` and `ℂˣ`, cyclic/acyclic points, rational acyclicity via `GaussianInt` (`isAcyclic_of_ne_zero_rat`), Diffie–Hellman shared key, binary exponentiation |
| Section 4.1 (Definition 4.8 – Example 4.11) | `Papers/arxiv_2411_00648/CircleSquareRoot.lean` | `inducedSqDist`, `HasCircleSqrt`, diameter perfectness (`isPerfectDistance_four_mul_sq_of_primeField`), amended Proposition 4.9 (`hasCircleSqrt_iff_isPerfectDistance_induced`), Examples 4.10 and 4.11 |
| Umbrella | `Papers/arxiv_2411_00648.lean` | Publicly re-exports all seven modules |

## Headline Results

- **`FieldPlane.theorem_prime_field_partition`** (`PrimeField.lean`): Over any prime field `F` and nonzero radius `r`, the e-maximal (equivalently c-maximal) circular point sets on `circle M r` partition the circle into `[Fˣ : Subgroup.square Fˣ]` disjoint classes of uniform cardinality (`|F|`, `(|F| - 1)/2`, `(|F| + 1)/2`, or `ℵ₀`).
- **`FieldPlane.hasExtensionProperty_iff_isPerfectDistance`** (`PerfectDistances.lean`): In characteristic `≠ 2` with `r ≠ 0`, a squared distance has the extension property on `circle M r` if and only if it is perfect.
- **`FieldPlane.exists_isCMaximalCircularPointSet`** and **`FieldPlane.theorem_general_cMaximal`** (`GeneralFields.lean`): Every circle of nonzero radius over an arbitrary field `F` admits a c-maximal circular point set, and its cardinality matches all 15 characteristic and radius cases of Table 1 (`|F|`, `2`, `(char(F) ± 1)/2`, `ℵ₀`, or `≤ 2`).
- **`FieldPlane.finiteField_isSquare_neg_one_iff_mod_four`** (`GeneralFields.lean`): Over a finite field of odd characteristic, `-1` is a square iff `|F| ≡ 1 (mod 4)`, proved by partitioning `{t : F | t ≠ 0 ∧ t^2 + 1 ≠ 0 ∧ t^2 ≠ 1}` into 4-element fibers of `perfectParam 1`.
- **`FieldPlane.isAcyclic_of_ne_zero_rat`** (`RotationGroup.lean`): Every point on `circle (0, 0) r` over `ℚ` (`r ≠ 0`) with both coordinates nonzero is acyclic in the rotation group.
- **`FieldPlane.hasCircleSqrt_iff_isPerfectDistance_induced`** (`CircleSquareRoot.lean`): Over any prime field not isomorphic to `𝔽₂`, `𝔽₃`, or `𝔽₅`, a point `A ∈ circle (0, 0) r` distinct from `(r, 0)` has a square root in the rotation group iff `inducedSqDist r A` is perfect.
