# Formalization of *On the structure vector field in lightlike hypersurfaces* (`arXiv:2404.00037v1`)

This directory contains a complete, `sorry`-free Lean 4 formalization of Samuel Ssekajja's paper *"On the structure vector field in lightlike hypersurfaces"* (`arXiv:2404.00037v1`, initial submission dated `2024-03-23`; single version staged).

All declarations live in `namespace Papers.arxiv_2404_00037`, stated directly on canonical semi-Riemannian, lightlike hypersurface, and indefinite almost contact metric structures, and are proven under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Formalization Notes

The notes below record statement discrepancies and missing side conditions identified while formalizing Samuel Ssekajja, *"On the structure vector field in lightlike hypersurfaces"* (`arXiv:2404.00037v1`, initial submission dated `2024-03-23`; single version staged). Each item below is resolved in `Papers.arxiv_2404_00037` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and accompanied by a compiling smooth hypersurface counterexample in [`Papers/arxiv_2404_00037/Witnesses.lean`](Papers/arxiv_2404_00037/Witnesses.lean) or [`Papers/arxiv_2404_00037/DisconnectedWitness.lean`](Papers/arxiv_2404_00037/DisconnectedWitness.lean).

### 1. Missing `2ab ≠ 1` Nondegeneracy Guard in the `D'` Splitting, Theorem 3.5 (`\ref{c8}`), and Proposition 4.1(2) (`\ref{c17}`) (`arXiv:2404.00037v1`, `main.tex:128-130, 210-211, 285`)

- **Source statement**:
  - In `main.tex:128-130`, after computing $g(\bar{\phi}\xi, \bar{\phi}N) = 1 - ab$, the paper concludes that the orthogonal complement $D'$ of $\bar{\phi}TM^\perp \oplus \bar{\phi}\mathrm{tr}(TM)$ inside $S(TM)$ is non-degenerate and satisfies the orthogonal direct-sum decomposition $S(TM) = \{\bar{\phi}TM^\perp \oplus \bar{\phi}\mathrm{tr}(TM)\} \perp D'$ (`(\ref{p13})`).
  - In `main.tex:210-211` (Theorem `\ref{c8}`, Case `(1)`), at $2ab = 1$ the proof deduces $g(W', W') = 0$ from $g(W', W') + 2ab = 1$ and then writes *"which implies that $W' = 0$ by the fact that $D'$ is non-degenerate"*.
  - In `main.tex:285` (Proposition `\ref{c17}(2)`), the proof derives $l_1(1 - 2ab) = 0$ and $l_2(1 - 2ab) = 0$ and concludes $l_1 = l_2 = 0$ *"Since $2ab \neq 1$"*, without proving $2ab \neq 1$ from the proper inascreen hypotheses.
- **Mathematical observation**:
  - Because $g(\bar{\phi}\xi, \bar{\phi}\xi) = -b^2$, $g(\bar{\phi}N, \bar{\phi}N) = -a^2$, and $g(\bar{\phi}\xi, \bar{\phi}N) = 1 - ab$, the Gram determinant of $\{\bar{\phi}\xi, \bar{\phi}N\}$ is
    $$(1 - ab)^2 - (-b^2)(-a^2) = 1 - 2ab.$$
    When $2ab = 1$ (for instance $a = \tfrac{1}{2}$, $b = 1$, where $1 - ab = \tfrac{1}{2} \neq 0$), the subspace $\bar{\phi}TM^\perp \oplus \bar{\phi}\mathrm{tr}(TM)$ is degenerate along $\tfrac{1}{2}\bar{\phi}\xi + \bar{\phi}N$, which lies in both $\bar{\phi}TM^\perp \oplus \bar{\phi}\mathrm{tr}(TM)$ and $D'$, rendering $g|_{D'}$ degenerate and allowing a nonzero null vector $W' \in D'$ with $g(W', W') = 0$.
- **Formalization resolution & counterexample**:
  - [`Decomposition.lean`](Papers/arxiv_2404_00037/Decomposition.lean) (`disjoint_phiRadTransSubspace_dPrimeSubspace_of_two_mul_reebAB_ne_one`, `phiRadTransSubspace_sup_dPrimeSubspace_eq_ambientScreenSubspace`, and `nondegenerate_restrict_dPrimeSubspace_of_two_mul_reebAB_ne_one`) proves the direct-sum splitting `(\ref{p13})` and nondegeneracy of $g|_{D'}$ under the exact sharp guard `2 * reebAB S L x ≠ 1`.
  - [`StructureVectorField.lean`](Papers/arxiv_2404_00037/StructureVectorField.lean) (`reeb_dichotomy_at`) proves Theorem `\ref{c8}` unconditionally (including when $2ab = 1$), since `reebScreenVec_mem_dPrimeSubspace` shows $W \in D'$ ($f_1 = f_2 = 0$) identically for all values of $2ab$, and also proves index-$2$ rigidity (`reebScreenVec_eq_zero_of_signature_snd_eq_two_of_two_mul_reebAB_eq_one`).
  - [`ProperInascreen.lean`](Papers/arxiv_2404_00037/ProperInascreen.lean) (`IsProperInascreen.linearIndependent_φ_transversalVec_φ_rad`) proves Proposition `\ref{c17}(2)` unconditionally for all proper inascreen hypersurfaces via Jin's theorem (`isAscreen_iff_map_normalSubspace_φ_eq_map_transversalSubspace_φ`).
  - [`Witnesses.lean`](Papers/arxiv_2404_00037/Witnesses.lean) (`properInascreenTwoABEqOneHypersurface7D`, `isProperInascreen_properInascreenTwoABEqOneHypersurface7D`, `two_mul_reebAB_eq_one_properInascreenTwoABEqOneHypersurface7D`, `reebScreenVec_ne_zero_and_null_properInascreenTwoABEqOneHypersurface7D`, `not_disjoint_phiRadTransSubspace_dPrimeSubspace_twoABEqOne`, `not_nondegenerate_restrict_dPrimeSubspace_twoABEqOne`) constructs an explicit $6$-dimensional proper inascreen lightlike hypersurface in `flatPseudoAlmostContact 1 2` ($\mathbb{R}^7$ of signature $(3, 4)$) having $2ab = 1$ everywhere, on which $e_3 + e_5$ is a nonzero vector lying in both $\bar{\phi}TM^\perp \oplus \bar{\phi}\mathrm{tr}(TM)$ and $D'$, $g|_{D'}$ is degenerate, and $W' \neq 0$ is null.

### 2. Screen-Distribution Dependence of `a = 0` in Tangential Lightlike Hypersurfaces (`arXiv:2404.00037v1`, `main.tex:126` & Example 3.8, `main.tex:249-253`)

- **Source statement**:
  - In `main.tex:126` and Example 3.8 (`main.tex:249-253`), the text states that whenever $M$ is tangent to $\zeta$ ($b = \eta(\xi) = 0$), one also has $a = \eta(N) = 0$, i.e., $\zeta \in S(TM)$.
- **Mathematical observation**:
  - While a $\bar{\phi}$-adapted screen distribution containing $\zeta$ exists fiberwise whenever $\zeta$ is tangent (`exists_isScreenSubspace_phi_adapted_and_ξ_mem`), for an arbitrary $\bar{\phi}$-adapted screen distribution $S(TM)$ on a tangential lightlike hypersurface one has $\zeta = W + a\xi$ with $W \in S(TM)$ and $a = \bar{g}(\zeta, N)$ not necessarily zero.
- **Formalization resolution & counterexample**:
  - [`StructureVectorField.lean`](Papers/arxiv_2404_00037/StructureVectorField.lean) (`IsTangential.isInascreen`, `IsTangential.reebNormalVec_eq_zero_iff`, and `IsTangential.reebNormalVec_eq_zero_iff_mem_dPrimeSubspace`) proves that every $\bar{\phi}$-screen-adapted tangential lightlike hypersurface is inascreen ($W' \neq 0$) and characterizes precisely when $a = 0$ (`reebNormalVec S L x = 0`), namely if and only if $\zeta \in S(TM)$ (`S.ξ (L.immersion x) ∈ L.ambientScreenSubspace x`, equivalently `∈ dPrimeSubspace S L x`).
  - [`Witnesses.lean`](Papers/arxiv_2404_00037/Witnesses.lean) (`tangentialNonAlignedHypersurface5D`, `isTangential_tangentialNonAlignedHypersurface5D`, `isInascreen_tangentialNonAlignedHypersurface5D`, `reebNormalVec_ne_zero_tangentialNonAlignedHypersurface5D`) constructs an explicit $4$-dimensional tangential lightlike hypersurface in `flatPseudoAlmostContact 1 1` ($\mathbb{R}^5$ of signature $(3, 2)$) with a $\bar{\phi}$-adapted screen where $b = 0$ while $a = 1 \neq 0$ (`reebNormalVec ≠ 0`) and $\zeta \notin S(TM)$.

### 3. Global Connectedness Hypothesis in Corollary 3.6 (`arXiv:2404.00037v1`, `main.tex:240-242`)

- **Source statement**:
  - Corollary 3.6 (`main.tex:240-242`) states that every lightlike hypersurface with $\bar{\phi}D' \subseteq D'$ is either ascreen or tangential with $\zeta$ tangent to $D'$.
- **Mathematical observation**:
  - The pointwise classification holds at each point $x \in M$, whereas passing from the pointwise disjunction to a global alternative across all of $M$ requires $M$ to be connected: on a disconnected hypersurface, one connected component may be ascreen ($W' = 0$) while another is tangential with $\zeta \in D'$ ($W' = \zeta \neq 0$).
- **Formalization resolution & counterexample**:
  - [`StructureVectorField.lean`](Papers/arxiv_2404_00037/StructureVectorField.lean) proves both the pointwise disjunction without connectedness (`dPrimeSubspace_φ_invariant_at_or`) and the global alternative under `[ConnectedSpace M]` (`isAscreen_or_isTangential_of_dPrimeSubspace_φ_invariant`, proved via openness of $\{x \mid W'_x \neq 0\}$ and $\{x \mid \zeta_x \notin T_x M\}$).
  - [`DisconnectedWitness.lean`](Papers/arxiv_2404_00037/DisconnectedWitness.lean) (`disconnectedPhiInvariantHypersurface5D`, `isScreenPhiAdapted_disconnectedPhiInvariantHypersurface5D`, `dPrimeSubspace_φ_invariant_disconnectedPhiInvariantHypersurface5D`, `not_isAscreen_and_not_isTangential_disconnectedPhiInvariantHypersurface5D`) constructs an explicit smooth disconnected lightlike hypersurface $(\mathbb{R}^4 \sqcup \mathbb{R}^4) \to \mathbb{R}^5$ with $\bar{\phi}$-adapted screen and $\bar{\phi}D' \subseteq D'$ everywhere that is neither globally ascreen nor globally tangential.

## Source & Attribution

- **Title**: *On the structure vector field in lightlike hypersurfaces*
- **Author(s)**: Samuel Ssekajja
- **Copyright**: Copyright © 2024 Samuel Ssekajja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00037 (`arXiv:2404.00037v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

- **Complete coverage**: Every formalizable definition, equation, proposition, theorem, example, and corollary across Sections 2, 3, and 4 of `main.tex` (`arXiv:2404.00037v1`, `2024-03-23`) is formalized in Lean 4 without `sorry`.
- **Axiom footprint**: Every theorem in `Papers.arxiv_2404_00037` depends solely on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
- **Joint non-vacuity & counterexamples**: `Papers/arxiv_2404_00037/Witnesses.lean` and `Papers/arxiv_2404_00037/DisconnectedWitness.lean` construct explicit smooth lightlike hypersurfaces in the canonical flat indefinite almost contact metric models `flatPseudoAlmostContact 1 1` (signature `(3, 2)`) and `flatPseudoAlmostContact 1 2` (signature `(3, 4)`), proving that all hypotheses of the paper's main theorems are jointly inhabited on genuine non-degenerate geometric objects, and exhibiting explicit smooth counterexamples to the three statement discrepancies (`2ab ≠ 1` in the `D'` splitting, screen-choice dependence of `a = 0` on tangential hypersurfaces, and connectedness in the global `D'`-invariance dichotomy) recorded in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2404_00037.lean`](Papers/arxiv_2404_00037/): Top-level entry point re-exporting all submodules.
- [`Papers/arxiv_2404_00037/Decomposition.lean`](Papers/arxiv_2404_00037/Decomposition.lean): Frame-free Duggal–Bejancu decomposition $\zeta = W + a\xi + bN$ along $T\bar{M}|_M = S(TM) \perp \{TM^\perp \oplus \mathrm{tr}(TM)\}$, $\bar{\phi}$-adapted screen distributions, the distributions $\bar{\phi}TM^\perp \oplus \bar{\phi}\mathrm{tr}(TM)$ and $D'$, the quadratic identity $g(W,W) + 2ab = 1$, and nondegeneracy of $g|_{D'}$ when $2ab \neq 1$.
- [`Papers/arxiv_2404_00037/StructureVectorField.lean`](Papers/arxiv_2404_00037/StructureVectorField.lean): $\bar{\phi}$-invariance criterion for $D'$ (Proposition 3.2), Jin's criterion for ascreen lightlike hypersurfaces (Theorem 3.4), the main structure-vector-field dichotomy (Theorem 3.5), global and pointwise classification when $D'$ is $\bar{\phi}$-invariant (Corollary 3.6 and Proposition 3.9), and tangential lightlike hypersurfaces (Example 3.8).
- [`Papers/arxiv_2404_00037/ProperInascreen.lean`](Papers/arxiv_2404_00037/ProperInascreen.lean): Fundamental properties of proper inascreen lightlike hypersurfaces (Proposition 4.1), dimension lower bounds $\dim M \ge 4$ and $\dim \bar{M} \ge 5$ (Proposition 4.2), the induced almost complex structure $\phi$ and transversal $1$-form $\omega$, non-existence of invariant proper inascreen hypersurfaces (Proposition 4.3), incompatibility of $(g,\phi)$ with almost Hermitian or skew-symmetric structures (Proposition 4.4), and construction of the compatible degenerate almost Hermitian structure $(\tilde{g}, \phi)$ with $\tilde{g} = g + \omega \otimes \omega$ (Theorem 4.5).
- [`Papers/arxiv_2404_00037/Witnesses.lean`](Papers/arxiv_2404_00037/Witnesses.lean): Concrete smooth hyperplane witnesses and statement-discrepancy counterexamples in `flatPseudoAlmostContact 1 1` and `flatPseudoAlmostContact 1 2`.
- [`Papers/arxiv_2404_00037/DisconnectedWitness.lean`](Papers/arxiv_2404_00037/DisconnectedWitness.lean): Disconnected smooth lightlike hypersurface $(\mathbb{R}^4 \sqcup \mathbb{R}^4) \to \mathbb{R}^5$ with $\bar{\phi}$-invariant $D'$ refuting global dichotomy without connectedness.
- `## Formalization Notes`: Statement discrepancies and proof-step notes comparing `arXiv:2404.00037v1` against the formalized theorems, each accompanied by a compiling smooth counterexample.

## Source-to-Lean Correspondence

### Section 2 (`\ref{pre}`, `main.tex:62-115`)

| Paper Reference | Description | Lean Declaration (`Papers.arxiv_2404_00037` / `PaperLib`) |
|:--- |:--- |:--- |
| Eqs. `(\ref{p1})`–`(\ref{bg2})` | Indefinite almost contact metric identities | `PseudoAlmostContactMetricStructure` (`PaperLib.Geometry.Contact.PseudoMetric`) |
| Eqs. `(\ref{n97})`–`(\ref{n100})` | Lightlike hypersurface screen and transversal splittings | `LightlikeHypersurface` (`PaperLib.Geometry.PseudoRiemannian.LightlikeHypersurface`) |
| `main.tex:101-114` | Local Gauss–Weingarten equations and induced connections | `lightlikeCovDeriv`, `lightlikeSecondFF`, `transversalOneForm`, `transversalShapeOp`, `screenCovDeriv`, `screenSecondFF`, `screenShapeOp` (`PaperLib.Geometry.PseudoRiemannian.LightlikeGaussWeingarten`) |

### Section 3 (`\ref{lightlike hypersurfaces}`, `main.tex:116-259`)

| Paper Reference | Description | Lean Declaration (`Papers.arxiv_2404_00037`) |
|:--- |:--- |:--- |
| Eq. `(\ref{po})` (`main.tex:119-125`) | Decomposition $\zeta = W + a\xi + bN$ with $a = \eta(N)$, $b = \eta(\xi)$ | `reebScreenVec`, `reebNormalVec`, `reebTransversalVec`, `reeb_eq_add`, `reebAB` |
| `main.tex:126` | Quadratic identity $g(W, W) + 2ab = 1$ | `metric_reebScreenVec_self_add_two_mul_reebAB` |
| `main.tex:128` | Screen $\bar{\phi}$-adaptation ($\bar{\phi}TM^\perp \le S(TM)$ and $\bar{\phi}\mathrm{tr}(TM) \le S(TM)$) | `IsScreenPhiAdapted`, `isScreenPhiAdapted_iff`, `map_transversalSubspace_φ_le_ambientScreenSubspace` |
| `main.tex:128` | Inner product $g(\bar{\phi}\xi, \bar{\phi}N) = 1 - ab$ | `metric_φ_rad_φ_transversalVec` |
| Eq. `(\ref{p13})` (`main.tex:129-131`) | Orthogonal complement $D'$ of $\bar{\phi}TM^\perp \oplus \bar{\phi}\mathrm{tr}(TM)$ in $S(TM)$ | `phiRadTransSubspace`, `dPrimeSubspace`, `disjoint_phiRadTransSubspace_dPrimeSubspace_of_two_mul_reebAB_ne_one`, `phiRadTransSubspace_sup_dPrimeSubspace_eq_ambientScreenSubspace`, `nondegenerate_restrict_dPrimeSubspace_of_two_mul_reebAB_ne_one` |
| Eqs. `(\ref{n101})`–`(\ref{bg3})` | Refined decompositions of $TM$ and $T\bar{M}|_M$ | `phiRadTransSubspace_sup_dPrimeSubspace_sup_normalSubspace_eq_tangentSubspace`, `phiRadTransSubspace_sup_dPrimeSubspace_sup_orthogonal_screen_eq_top` |
| Eq. `(\ref{po1})` (`main.tex:138-141`) | Screen component $W = W' + f_1\bar{\phi}N + f_2\bar{\phi}\xi$ (`W' = W` unconditionally) | `reebScreenVec_mem_dPrimeSubspace`, `reeb_phiRadTrans_coeff_relations` |
| Proposition 3.1 (`main.tex:143-156`) | $\bar{\phi}D' \subset S(TM)$ | `map_dPrimeSubspace_φ_le_ambientScreenSubspace` |
| Proposition 3.2 (`\ref{c9}`, `main.tex:157-174`) | $D'$ is $\bar{\phi}$-invariant iff $a = b = 0$ or $W' = 0$ | `dPrimeSubspace_φ_invariant_iff`, `dPrimeSubspace_φ_invariant_iff_η` |
| Definition 3.3 (`main.tex:175-179`) | Ascreen lightlike hypersurface ($\zeta \in TM^\perp \oplus \mathrm{tr}(TM)$) | `IsAscreen`, `isAscreen_iff_reebScreenVec_eq_zero` |
| Theorem 3.4 (`\ref{c31}`, `main.tex:181-183`) | Jin's theorem: $M$ is ascreen iff $\bar{\phi}TM^\perp = \bar{\phi}\mathrm{tr}(TM)$ | `isAscreen_iff_map_normalSubspace_φ_eq_map_transversalSubspace_φ` |
| Theorem 3.5 (`\ref{c8}`, `main.tex:187-238`) | Dichotomy: $\zeta = a\xi + bN$ (ascreen) or $\zeta = W' + a\xi + bN$ with $W' \in D' \setminus \{0\}$ | `reeb_dichotomy_at`, `isAscreen_xor_reebScreenVec_ne_zero` |
| Corollary 3.6 (`main.tex:240-242`) | $\bar{\phi}$-invariance of $D'$ implies ascreen or tangential with $\zeta \in D'$ | `dPrimeSubspace_φ_invariant_at_or` (pointwise), `isAscreen_or_isTangential_of_dPrimeSubspace_φ_invariant` (connected) |
| Definition 3.7 (`\ref{c13}`, `main.tex:244-248`) | Inascreen ($W' \neq 0$) and proper inascreen ($W' \neq 0$ and $b \neq 0$) | `IsInascreen`, `IsProperInascreen` |
| Example 3.8 (`main.tex:249-253`) | Tangential lightlike hypersurfaces are inascreen; $a = 0 \iff \zeta \in S(TM)$ | `IsTangential`, `IsTangential.isInascreen`, `IsTangential.reebNormalVec_eq_zero_iff` |
| Proposition 3.9 (`main.tex:255-257`) | Inascreen with $\bar{\phi}$-invariant $D'$ implies tangential with $\zeta \in D'$ | `IsInascreen.isTangential_of_dPrimeSubspace_φ_invariant` |

### Section 4 (`\ref{parasff}`, `main.tex:261-361`)

| Paper Reference | Description | Lean Declaration (`Papers.arxiv_2404_00037`) |
|:--- |:--- |:--- |
| Proposition 4.1 (`\ref{c17}`, `main.tex:265-290`) | Proper inascreen properties: (1) $D'$ never $\bar{\phi}$-invariant; (2) $\bar{\phi}N, \bar{\phi}\xi$ linearly independent; (3) $\zeta$ linearly independent of $TM$ | `IsProperInascreen.not_dPrimeSubspace_φ_invariant`, `IsProperInascreen.linearIndependent_φ_transversalVec_φ_rad`, `IsProperInascreen.linearIndependent_tangent_reeb` |
| Proposition 4.2 (`main.tex:292-294`) | Dimension bounds $\dim M \ge 4$ and $\dim \bar{M} \ge 5$ | `IsProperInascreen.four_le_finrank_and_five_le_ambient_finrank` |
| Eqs. `(\ref{bg34})`–`(\ref{bg38})` (`main.tex:295-311`) | Tangential decomposition $\bar{\phi}X = \phi X + \omega(X)\zeta$ and almost complex structure $\phi^2 = -I$, $\omega \circ \phi = \eta$ | `inducedAlmostComplex`, `inducedTransversalForm`, `inducedTransversalOneForm`, `inducedAlmostComplex_apply_apply`, `inducedTransversalForm_inducedAlmostComplex` |
| Proposition 4.3 (`\ref{bg50}`, `main.tex:314-319`) | Non-existence of invariant proper inascreen lightlike hypersurfaces ($\omega \neq 0$) | `IsInvariant`, `not_map_tangentSubspace_φ_le`, `not_isInvariant_of_notMem_tangentSubspace`, `IsProperInascreen.not_isInvariant` |
| Eqs. `(\ref{bg40})`–`(\ref{bg41})` (`main.tex:321-326`) | Metric compatibility and skew-symmetry defect formulas for $(g, \phi)$ | `inducedMetric_inducedAlmostComplex`, `inducedMetric_inducedAlmostComplex_skew_defect` |
| Proposition 4.4 (`main.tex:328-350`) | Neither $(g, \phi)$ almost Hermitian nor $\phi$ skew-symmetric with respect to $g$ | `IsProperInascreen.not_inducedMetric_compatible_and_not_skew` |
| Eq. `(\ref{bg52})` & Theorem 4.5 (`\ref{c30}`, `main.tex:351-361`) | Degenerate almost Hermitian structure $(\tilde{g}, \phi)$ with $\tilde{g} = g + \omega \otimes \omega$ | `tildeMetric`, `tildeMetric_symm`, `tildeMetric_inducedAlmostComplex`, `two_le_finrank_ker_tildeMetric`, `not_nondegenerate_tildeMetric`, `IsProperInascreen.exists_degenerateAlmostHermitian` |

## Formalization Conventions & Notes

- **Standing Section 4 hypothesis in Proposition 4.3 (`\ref{bg50}`, `main.tex:262, 295-299, 314-319`)**: Section 4 opens with the standing convention that it focuses on *proper* inascreen lightlike hypersurfaces ($b = \eta(\xi) \neq 0$, i.e., $\zeta$ nowhere tangent to $M$), which is the regime where the tangential-and-Reeb projection `(\ref{bg34})` defining $\phi$ and $\omega$ is well-defined (`IsInvariant` means $\omega = 0$). In `ProperInascreen.lean`, `not_isInvariant_of_notMem_tangentSubspace` and `IsProperInascreen.not_isInvariant` prove $\omega \neq 0$ whenever $\zeta$ is nowhere tangent, while `not_map_tangentSubspace_φ_le` additionally proves the unconditional subspace non-invariance $\bar{\phi}(T_x M) \not\subseteq T_x M$ at every point of *every* lightlike hypersurface (including tangential ones).
- **Degenerate almost Hermitian terminology in Theorem 4.5 (`\ref{c30}`, `main.tex:351-361`)**: At `main.tex:351`, the paper explicitly notes that $\tilde{g} = g + \omega \otimes \omega$ is degenerate on $M$ because $\tilde{g}(X, \xi) = 0$ and $\tilde{g}(X, \phi\xi) = 0$ for all $X \in \Gamma(TM)$, and uses *"almost Hermitian structure"* in Theorem 4.5 to mean a smooth symmetric bilinear form $\tilde{g}$ compatible with the smooth almost complex structure $\phi$ ($\tilde{g}(\phi X, \phi Y) = \tilde{g}(X, Y)$, `(\ref{bg52})`). `ProperInascreen.lean` formalizes $\tilde{g}$ (`tildeMetric`), its symmetry (`tildeMetric_symm`), its $\phi$-compatibility (`tildeMetric_inducedAlmostComplex`), and the rank-$\ge 2$ radical containing $\mathrm{Rad}(TM) \oplus \phi(\mathrm{Rad}(TM))$ (`tildeMetric_apply_rad_eq_zero`, `tildeMetric_apply_inducedAlmostComplex_rad_eq_zero`, `two_le_finrank_ker_tildeMetric`, `not_nondegenerate_tildeMetric`), packaging the complete statement in `IsProperInascreen.exists_degenerateAlmostHermitian`.
