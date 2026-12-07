# Jordan Left $\alpha$-Centralizers on Certain Algebras (`arXiv:2410.02553`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **M. Eisaei, M. J. Mehdipour, and Gh. R. Moghimi**, *Jordan left $\alpha$-centralizer on certain algebras* (`arXiv:2410.02553`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and proof discrepancies encountered while formalizing **M. Eisaei, M. J. Mehdipour, and Gh. R. Moghimi**, *Jordan left $\alpha$-centralizer on certain algebras* (`arXiv:2410.02553`, `main.tex`). Each statement discrepancy is paired with a compiling counterexample on canonical carriers in `Papers/arxiv_2410_02553/Counterexamples.lean` and a sharp amended theorem.

---

### 1. Proposition 3.3(b): Unrestricted Quantification Over All Jordan Left $\alpha$-Centralizers on $L^1(G)$

- **Source location**: `arXiv:2410.02553`, Section 3, Proposition 3.3 and its proof (`main.tex`, lines 385–399).
- **Source statement**: For a locally compact group $G$ and a continuous epimorphism $\alpha$ on $L^1(G)$, Proposition 3.3 asserts the equivalence of:
  - `(a)` there is a nonzero compact Jordan left $\alpha$-centralizer on $L^1(G)$;
  - `(b)` every Jordan left $\alpha$-centralizer on $L^1(G)$ is compact;
  - `(c)` $G$ is compact.
- **Note**: Implication `(c) → (b)` does not hold when $G$ is an infinite compact group (even for bounded operators and $\alpha = \mathrm{id}$). By Wendel's theorem (and Theorem 3.1), left centralizers on $L^1(G)$ correspond to convolution with measures $\mu \in M(G)$, not merely functions $\psi \in L^1(G)$. Taking $\mu = \delta_1 \in M(G)$ gives the identity operator $T = \mathrm{id}_{L^1(G)}$, which is a bounded left centralizer (hence a bounded Jordan left centralizer) on $L^1(G)$; when $G$ is an infinite compact group such as the circle group $\mathbb{T}$, $L^1(G)$ is infinite-dimensional, so $\mathrm{id}_{L^1(G)}$ is not compact by Riesz's theorem. In addition, the proof on lines 398–399 invokes Proposition 2.6, which requires a unital Banach algebra, whereas $L^1(G)$ is unital only when $G$ is discrete, and cites Akemann [1] and Sakai [14], whose compactness characterization applies to inner left multipliers $\varphi \mapsto \psi * \varphi$ ($\psi \in L^1(G)$) rather than all multipliers in $M(G)$.
- **Compiling counterexample**: `Papers.arxiv_2410_02553.prop_3_3_b_counterexample` and `Papers.arxiv_2410_02553.not_prop_3_3_b` in `Papers/arxiv_2410_02553/Counterexamples.lean` verify on the compact Hausdorff topological group `Circle` with regular left Haar measure `haar` that `Lp ℂ 1 haar` is infinite-dimensional (`infinite_lp_circle`), $\alpha = \mathrm{id}$ is a continuous surjective convolution endomorphism, and $T = \mathrm{id}$ is a bounded Jordan left $\alpha$-centralizer that is not compact (`not_isCompactOperator_id_lp_circle`).
- **Amended statements**: In `Papers/arxiv_2410_02553/GroupCentralizer.lean`:
  1. `Papers.arxiv_2410_02553.exists_nonzero_compact_isGroupJordanLeftAlphaCentralizer_iff_compactSpace` proves `(a) ↔ (c)` unconditionally for any locally compact group $G$ without assuming $L^1(G)$ is unital (using Corollary 3.2 and the Open Mapping Theorem instead of Proposition 2.6).
  2. `Papers.arxiv_2410_02553.forall_lp_compact_isGroupLeftAlphaCentralizer_iff_compactSpace` and `Papers.arxiv_2410_02553.prop_3_3_repaired` prove the three-way equivalence `(a) ↔ (b') ↔ (c)`, where `(b')` states that for every $\psi \in L^1(G)$, the $L^1(G)$-induced left $\alpha$-centralizer $\varphi \mapsto \psi * \alpha(\varphi)$ is compact.

---

### 2. Remark 2.2(i): Ring Characteristic $\mathrm{char}(R) \neq 2$ vs. $2$-Torsion-Freeness

- **Source location**: `arXiv:2410.02553`, Section 2, Remark 2.2(i) (`main.tex`, lines 228–229; see also the base-field characteristic needed in Theorem 2.1, Remark 2.2(ii), and Corollary 2.3).
- **Source statement**: Remark 2.2(i) states that Theorem 2.1 holds for a ring $R$ with $\mathrm{char}(R) \neq 2$.
- **Note**: The proof of Zalar's triple-product identity $T(xyx) = T(x)\alpha(y)\alpha(x)$ (`main.tex`, equation `(2.6)`) cancels a factor of $2$ from $2T(xyx) = 2T(x)\alpha(y)\alpha(x)$, which requires the additive group of $R$ to have no nonzero $2$-torsion ($2x = 0 \implies x = 0$). For an algebra over a field $\mathbb{k}$ (the setting of Section 2, where Section 1 and Section 3 work over $\mathbb{C}$), $\mathrm{char}(\mathbb{k}) \neq 2$ makes $2$ invertible and implies $2$-torsion-freeness; for a general ring $R$, however, $\mathrm{char}(R) = 0 \neq 2$ is compatible with nonzero $2$-torsion. For $R = \mathbb{Z} \times \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$, $\mathrm{char}(R) = 0 \neq 2$ and $R$ is unital, yet $\alpha(n, a + b\varepsilon) = (n, 0)$ is a nonzero ring endomorphism and $T(n, a + b\varepsilon) = (0, b\varepsilon)$ satisfies $T(x^2) = (0, 2ab\varepsilon) = 0 = T(x)\alpha(x)$ for all $x \in R$ while $T((0, \varepsilon)(0, 1)) = (0, \varepsilon) \neq 0 = T(0, \varepsilon)\alpha(0, 1)$.
- **Compiling counterexample**: `Papers.arxiv_2410_02553.CharZeroTwoTorsionRing`, `Papers.arxiv_2410_02553.ringChar_charZeroTwoTorsionRing`, `Papers.arxiv_2410_02553.remark_2_2_i_counterexample_isJordan`, `Papers.arxiv_2410_02553.remark_2_2_i_counterexample_not_isLeft`, and `Papers.arxiv_2410_02553.not_remark_2_2_i` in `Papers/arxiv_2410_02553/Counterexamples.lean`.
- **Formalized statement**: `Papers.arxiv_2410_02553.isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_of_right_id` in `Papers/arxiv_2410_02553/AlgebraCentralizer.lean` proves Remark 2.2(i) for any $2$-torsion-free non-unital ring (`IsTwoTorsionFree R`) with a right identity, and `isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_algebra` deduces Theorem 2.1 over any field $\mathbb{k}$ with `NeZero (2 : 𝕜)`.

---

### 3. Proof Note on Theorem 2.4 (Non-Circular Bidual Argument; Statement Holds as Written)

- **Source location**: `arXiv:2410.02553`, Section 2, proof of Theorem 2.4 (`main.tex`, lines 283–299).
- **Observation**: Theorem 2.4 itself is mathematically true as stated. In the source proof, however, line 285 asserts that for a bounded Jordan left $\alpha$-centralizer $T$, one immediately has $T^*(f)a = \alpha^*(f\,T(a))$ for all $f \in A^*$ and $a \in A$, and hence $T^{**}(mn) = T^{**}(m)\alpha^{**}(n)$ for all $m, n \in A^{**}$. Evaluating $T^*(f)a = \alpha^*(f\,T(a))$ on $b \in A$ reads $\langle f, T(ab) \rangle = \langle f, T(a)\alpha(b) \rangle$, which by Hahn–Banach is already equivalent to the desired conclusion $T(ab) = T(a)\alpha(b)$ of Theorem 2.4; moreover, in general the first Arens extension $T^{**}$ of a Jordan map need not satisfy $T^{**}(m^2) = T^{**}(m)\alpha^{**}(m)$ on arbitrary $m \in A^{**}$ without Arens regularity.
- **Resolution**: `Papers.arxiv_2410_02553.isLeftAlphaCentralizer_of_hasBoundedApproxIdentity` (and `isLeftAlphaCentralizer_of_isApproximateUnit`) in `Papers/arxiv_2410_02553/BanachCentralizer.lean` proves the exact statement of Theorem 2.4 non-circularly by combining the polarized Zalar identity $T(xyz + zyx) = T(x)\alpha(y)\alpha(z) + T(z)\alpha(y)\alpha(x)$ with a weak* cluster point $u \in A^{**}$ of the bounded approximate identity under the first Arens product (`TauCeti.arensMul`), using only the legitimate one-variable weak* continuity of Arens multiplication when one factor lies in $A$. (Similarly, minor typographical slips inside the display equations `(2.1)`, `(2.7)`, line 194, and `(2.9)` of the proof of Theorem 2.1 are corrected in `AlgebraCentralizer.lean` without affecting Theorem 2.1's statement.)

## Source & Attribution

- **Title**: *Jordan left $\alpha$-centralizer on certain algebras*
- **Author(s)**: M. Eisaei, M. J. Mehdipour, Gh. R. Moghimi
- **Copyright**: Copyright © 2024 M. Eisaei, M. J. Mehdipour, Gh. R. Moghimi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.02553 (`arXiv:2410.02553v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, intermediate identities, propositions, theorems, and corollaries of `arXiv:2410.02553` (`main.tex`) are formalized inside `namespace Papers.arxiv_2410_02553` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms or unproved conditional hypotheses:

1. **Section 1 & Section 2 (Algebraic and Normed Theory)**:
   - Left $\alpha$-centralizers (`IsLeftAlphaCentralizer`) and Jordan left $\alpha$-centralizers (`IsJordanLeftAlphaCentralizer`), bridged to `Ring.IsLeftCentralizer` and `Ring.IsJordanLeftCentralizer` when $\alpha = \mathrm{id}$.
   - **Theorem 2.1** (`isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_algebra` and `isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_of_right_id`): on an algebra over a field of characteristic $\neq 2$ (or a $2$-torsion-free non-unital ring) possessing a right identity $u$, every Jordan left $\alpha$-centralizer is a left $\alpha$-centralizer.
   - **Remark 2.2(i)–(ii)** (`isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_of_right_id`, `eq_mul_of_isJordanLeftAlphaCentralizer_unital_ring`, `eq_mul_of_isJordanLeftAlphaCentralizer_unital`): ring-level generalization under `IsTwoTorsionFree R` and unital representation $T(x) = T(1)\alpha(x)$ (note: Remark 2.2(iii) is narrative literature commentary citing external second-dual and weighted group algebra examples).
   - **Corollary 2.3** (`continuous_of_isJordanLeftAlphaCentralizer_of_unital_normedAlgebra`, `norm_apply_le_of_isJordanLeftAlphaCentralizer_unital`): automatic continuity and operator-norm bound $\|T(x)\| \le \|T(1)\|\,\|\alpha\|\,\|x\|$ on unital normed algebras.
   - **Theorem 2.4** (`isLeftAlphaCentralizer_of_hasBoundedApproxIdentity`, `isLeftAlphaCentralizer_of_hasBoundedApproxIdentity_algHom`, and general normed-field variant `isLeftAlphaCentralizer_of_isApproximateUnit`): on a normed/Banach algebra with a bounded approximate identity, every bounded Jordan left $\alpha$-centralizer for a continuous homomorphism $\alpha$ is a left $\alpha$-centralizer, proved non-circularly via a weak* cluster point in $A^{**}$ equipped with the first Arens product (`TauCeti.arensMul`).
   - **Corollary 2.5** (`isLeftAlphaCentralizer_of_nonUnitalCStarAlgebra`): specialization to possibly non-unital $C^*$-algebras (`NonUnitalCStarAlgebra`) via Mathlib's `CStarAlgebra.approximateUnit`.
   - **Proposition 2.6** (`exists_nonzero_compact_isJordanLeftCentralizer_iff`, `exists_nonzero_compact_isJordanLeftCentralizer_add_iff`): on a unital Banach algebra with a continuous surjective homomorphism $\alpha$, existence of a nonzero compact Jordan left centralizer is equivalent to existence of a nonzero compact Jordan left $\alpha$-centralizer (proved via the Open Mapping Theorem).

2. **Section 1 & Section 3 (Group Algebra $L^1(G)$ and Measure Algebra $M(G)$)**:
   - On a locally compact group $G$ with regular left Haar measure $\mu$, $L^1(G)$ is formalized on `Lp ℂ 1 μ` with Haar convolution `MeasureTheory.Lp.convolutionL`, complexified approximate identity `approxIdLp`, and isometric algebra embedding `toMeasureDual : Lp ℂ 1 μ →ₗᵢ[ℂ] StrongDual ℂ C₀(G, ℂ)` intertwining `Lp.convolutionL` with the measure-algebra convolution `measureConv` on $M(G) = C_0(G)^*$.
   - **Section 3 opening deduction** (`isGroupLeftAlphaCentralizer_of_isGroupJordanLeftAlphaCentralizer`): every bounded Jordan left $\alpha$-centralizer on $L^1(G)$ is a left $\alpha$-centralizer, deduced directly from Theorem 2.4 via `hasBoundedApproxIdentity_groupL1Algebra`.
   - **Theorem 3.1** (`exists_measure_of_isGroupJordanLeftAlphaCentralizer`): Wendel-type representation $T(\varphi) = \nu * \alpha(\varphi)$ for a bounded Radon functional $\nu \in C_0(G)^*$.
   - **Corollary 3.2** (`exists_lp_of_compact_isGroupJordanLeftAlphaCentralizer`): Akemann–Sakai representation $T(\varphi) = \psi * \alpha(\varphi)$ with $\psi \in L^1(G)$ whenever $\alpha$ is surjective and $T$ is compact, proved directly from standard Lean axioms via Open Mapping and comparison of norm and weak* cluster points along `approxIdLp`.
   - **Proposition 3.3** (`exists_nonzero_compact_isGroupJordanLeftAlphaCentralizer_iff_compactSpace`, `forall_lp_compact_isGroupLeftAlphaCentralizer_iff_compactSpace`, `prop_3_3_repaired`): full proof of Sakai and Akemann's compactness theorems on `Lp ℂ 1 μ` (`isCompactOperator_convolutionL_of_compactSpace` via Arzelà–Ascoli and `compactSpace_of_isCompactOperator_convolutionL` via disjoint compact right-translates), establishing `(a) ↔ (c)` as stated and the repaired equivalence `(a) ↔ (b') ↔ (c)` where `(b')` quantifies over $L^1(G)$-induced left $\alpha$-centralizers $\varphi \mapsto \psi * \alpha(\varphi)$ (see `## Formalization Notes` and `Counterexamples.lean` for why unrestricted `(b)` fails on infinite compact groups such as `Circle`).

## Section-to-Module Mapping

| Source section | Lean module | Main contents |
|:--- |:--- |:--- |
| Sections 1–2 (through Corollary 2.3) | `Papers/arxiv_2410_02553/AlgebraCentralizer.lean` | `IsLeftAlphaCentralizer`, `IsJordanLeftAlphaCentralizer`, Zalar identities, Theorem 2.1, Remark 2.2(i)–(ii), Corollary 2.3, `RightIdWitnessAlg` |
| Section 2 (Theorem 2.4 – Proposition 2.6) | `Papers/arxiv_2410_02553/BanachCentralizer.lean` | `HasBoundedApproxIdentity`, Theorem 2.4 (Arens bidual), Corollary 2.5 ($C^*$-algebras), Proposition 2.6 (Open Mapping), `matrixWitness_joint` |
| Section 1 & Section 3 background | `Papers/arxiv_2410_02553/GroupAlgebra.lean` | `approxIdLp`, uniform continuity on `C₀(G, ℂ)`, `measureConv` on `StrongDual ℂ C₀(G, ℂ)`, isometric algebra embedding `toMeasureDual`, weak* approximate-identity convergence |
| Section 3 (Theorem 3.1 – Proposition 3.3) | `Papers/arxiv_2410_02553/GroupCentralizer.lean` | `GroupL1Algebra`, Theorem 3.1, Corollary 3.2, Sakai–Akemann compactness theorems, Proposition 3.3 `(a) ↔ (c)` and `(a) ↔ (b') ↔ (c)` |
| Statement discrepancies (`## Formalization Notes`) | `Papers/arxiv_2410_02553/Counterexamples.lean` | Compiling counterexamples for Proposition 3.3(b) on `Circle` and Remark 2.2(i) on `CharZeroTwoTorsionRing` |
| Paper export | `Papers/arxiv_2410_02553.lean` | Re-exports all modules of `Papers.arxiv_2410_02553` |
