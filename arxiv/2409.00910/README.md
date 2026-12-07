# Formalization of `arXiv:2409.00910v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: `main.tex` (`arXiv:2409.00910v2`), *Extreme 5-dimensional black holes with $\mathrm{SU}(2)$-symmetric horizons* by Eric Bahuaud, Sharmila Gunasekaran, Hari K Kunduri, and Eric Woolgar.

All three findings below are localized issues in intermediate statements or discussion remarks; **Theorem 1.1** and **Theorem 1.2** are completely valid and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no omitted dependent claims.

---

### Note 1: Omitted Connectedness Hypothesis in Lemma 2.8

* **Source location**: Lemma 2.8 (`main.tex:338`, `arXiv:2409.00910v2`).
* **Statement in source**: Lemma 2.8 asserts that if $G$ is a compact 3-dimensional Lie group with left-invariant metric $\gamma$, and $q = \frac{1}{2}\mathcal{L}_X\gamma - \frac{1}{m}X^\flat \otimes X^\flat$ is left-invariant for a smooth vector field $X$, then $X$ is left-invariant (also tacitly assuming $m \neq 0$ from Eq. (1.1)).
* **Issue**: Connectedness of $G$ is omitted. The proof integrates a 1-parameter flow differential inequality along integral curves from the identity $e \in G$ and therefore only constrains $X$ on the identity component of $G$. On a disconnected compact 3-dimensional Lie group, one may scale $X$ by $-1$ on another connected component while keeping $X$ Killing and keeping $q = -\frac{1}{m}X^\flat \otimes X^\flat$ left-invariant.
* **Formalized counterexample**: `Papers.arxiv_2409_00910.erratum_lemma2_8_disconnected_counterexample` (`ErrataLemma28.lean`) constructs the compact Hausdorff 3-dimensional disconnected Lie group $G = \mathrm{SU}(2) \times \{\pm 1\}$ (`TauCeti.SU2 × TopologicalGroup.circleOrderTwoSubgroup`) with the product of the unit round 3-sphere metric and the canonical 0-dimensional metric, together with the smooth Killing vector field $X(g, z) = \mathrm{sgn}(z)\,\sigma_3(g)$. It satisfies all explicit hypotheses of Lemma 2.8 and has left-invariant $q$ for every $m \neq 0$, yet $X$ is not left-invariant.
* **Formalization**: `Papers.arxiv_2409_00910.lemma2_8` (`CompactLeftInvariant.lean`) adds `[ConnectedSpace G]` (and `m ≠ 0`), under which the lemma holds and supports Theorem 1.1 and Theorem 1.2 on the connected group $\mathrm{SU}(2)$.

---

### Note 2: Non-Berger Left-Invariant Metrics Do Not Admit Nonzero Left-Invariant Killing Fields or Milnor-Diagonal Solutions

* **Source location**: Section 3.2 (`main.tex:513` and `530`, Eq. (3.11)–(3.12), `arXiv:2409.00910v2`).
* **Statement in source**: In the proof and discussion of Theorem 1.2, line 513 asserts that each choice of $\rho_i$ yields a choice of $b_i$ solving Eq. (3.11)–(3.12) (with $\mathcal{L}_X\gamma = 0$, $X = k E_3 \neq 0$, and Milnor-diagonal $B$), and line 530 states: *"For each choice of the $\rho_i$, there is a choice of the $b_i$ solving (1.1)."* and *"if all the $\rho_i$ are distinct then the metric cannot be a Berger sphere."*
* **Issue**: When the three Ricci eigenvalues $\rho_1, \rho_2, \rho_3$ are pairwise distinct (i.e., the left-invariant metric $\gamma$ on $\mathrm{SU}(2)$ is non-Berger), the structure constants satisfy $c_1 \neq c_2 \neq c_3 \neq c_1$ (Eq. (2.1), Lemma 2.2). By Eq. (2.6), a nonzero left-invariant vector field $X = \sum x_i E_i$ is Killing if and only if $x_1(1 - \beta^2) = x_2(\varepsilon^2 - 1) = x_3(\beta^2 - \varepsilon^2) = 0$, which forces at least two of $\{1, \varepsilon^2, \beta^2\}$ to coincide — i.e., $\gamma$ must be a Berger sphere. Moreover, if $B$ is left-invariant and diagonal in the Milnor frame, Lemma 3.1 gives $\langle X, \mathrm{div}_\gamma B \rangle = 0$, so Lemma 2.8 and Proposition 2.7 force $X$ to be left-invariant and Killing, again forcing $\gamma$ to be a Berger sphere.
* **Formalized disproofs** (`ErrataSec32.lean`):
  1. `Papers.arxiv_2409_00910.erratum_sec3_2_no_nonBerger_killing`: **no** non-Berger smooth left-invariant metric $g$ on `TauCeti.SU2` admits any nonzero left-invariant Killing field (building on `SU2KillingRigidity.lean`).
  2. `Papers.arxiv_2409_00910.erratum_sec3_2_no_nonBerger_milnorDiag`: **no** non-Berger normalized metric `su2ParamMetric` solves Eq. (1.1) with $m \neq 0$, smooth $X$ ($X_1 \neq 0$), and left-invariant Milnor-diagonal $B$.
  3. `Papers.arxiv_2409_00910.erratum_sec3_2_no_distinct_ricci_milnorDiag`: explicit witness $(\varepsilon, \beta) = (1/2, 3/4)$ with pairwise distinct Ricci eigenvalues ($\rho_1 \neq \rho_2 \neq \rho_3 \neq \rho_1$, `¬IsBergerSphereMetric`) admitting no Milnor-diagonal solution.
* **Formalization**: Theorem 1.2 itself only asserts the existence of *some* left-invariant solutions with $\mathcal{L}_X\gamma = 0$ and Milnor-diagonal $B$, which is true on Berger spheres (`Papers.arxiv_2409_00910.theorem1_2_existence` in `Theorem12.lean`). Furthermore, non-Berger left-invariant metrics with pairwise distinct Ricci eigenvalues *do* solve Eq. (1.1) with $\kappa \neq 0$ once one drops $\mathcal{L}_X\gamma = 0$ and allows $B$ to have an off-diagonal $E_1 \odot E_2$ term compensating $\frac{1}{2}\mathcal{L}_{E_3}\gamma$ (`Papers.arxiv_2409_00910.theorem1_2_nonBerger_offDiag_existence` in `Theorem12.lean`).

---

### Note 3: On Berger Solutions in Eq. (3.11)–(3.12) (or with Killing $X \neq 0$), the Eigenvalues $b_i$ Cannot All Be Distinct

* **Source location**: Section 3.2 (`main.tex:532`, Sentence 1, scoped to Eq. (3.11)–(3.12) and Killing $X$, `arXiv:2409.00910v2`).
* **Statement in source**: Sentence 1 of line 532 states: *"There are solutions in which the Ricci endomorphism has a repeated eigenvalue, say $\rho_1=\rho_2$, and the metric is a Berger sphere, but the $b_i$ are all distinct."*
* **Issue**: Inside the Section 3.2 Milnor-diagonal / Killing-$X$ ansatz Eq. (3.11)–(3.12), $\rho_1 = \Lambda + \kappa b_1$ and $\rho_2 = \Lambda + \kappa b_2$. Since $\kappa \neq 0$, $\rho_1 = \rho_2$ immediately forces $b_1 = b_2$. More generally, for *any* smooth left-invariant metric $g$ on $\mathrm{SU}(2)$, $\kappa \neq 0$, nonzero left-invariant Killing $X$, and solution $B$ of Eq. (1.1), Killing rigidity forces $g$ to be a Berger metric whose Ricci tensor restricts to a scalar on $X^\perp$, hence $B_1$ restricts to a scalar multiple $b_0 g_1$ on $X_1^\perp$. Consequently, in any $g_1$-orthonormal basis diagonalizing $B_1$, at least two of the three eigenvalues of $B_1$ must coincide (whereas dropping $\mathcal{L}_X\gamma = 0$ and Milnor-diagonality of $B$ yields Berger sphere solutions where $B|_{X^\perp}$ has distinct eigenvalues).
* **Formalized disproofs** (`ErrataSec32.lean`):
  1. `Papers.arxiv_2409_00910.erratum_sec3_2_diag_rho12_forces_b12`: $\kappa \neq 0$ and $m \neq 0$ with $\rho_1 = \rho_2$ in Eq. (3.11)–(3.12) force $b_1 = b_2$ and $b_3 = (\rho_3 - \Lambda - k^2/m)/\kappa$.
  2. `Papers.arxiv_2409_00910.erratum_sec3_2_su2Param_diag_rho12_forces_b12`: geometric `IsNearHorizonGeometry` version on `su2ParamMetric` with $X = k E_3$ and Milnor-diagonal $B$, proving $\rho_1 = \rho_2$ forces $b_1 = b_2$, $b_3 = (\rho_3 - \Lambda - k^2/m)/\kappa$, and $\neg(b_1 \neq b_2 \wedge b_2 \neq b_3 \wedge b_1 \neq b_3)$.
  3. `Papers.arxiv_2409_00910.erratum_sec3_2_killing_forces_repeated_orth_b`: for any smooth left-invariant metric $g$ on `TauCeti.SU2`, $\kappa \neq 0$, nonzero left-invariant Killing $X$, and solution $B$ of Eq. (1.1), there exists $b_0 \in \mathbb{R}$ such that $B_1(u, v) = b_0 g_1(u, v)$ for all $u \perp X_1$.
  4. `Papers.arxiv_2409_00910.erratum_sec3_2_berger_no_three_distinct_b`: in any $g_1$-orthonormal eigenbasis of $B_1$ for such a Killing-$X$ solution, its three eigenvalues cannot be pairwise distinct.
* **Formalization**: If one drops the requirement that $X$ be Killing and $B$ be Milnor-diagonal (so $X$ is not aligned with the $\mathrm{U}(1)$ axis of a non-round Berger sphere, or $B$ is off-diagonal on $X^\perp$), then Berger spheres *do* admit solutions where $B|_{X^\perp}$ has distinct eigenvalues (`Papers.arxiv_2409_00910.theorem1_2_not_necessary` in `Theorem12.lean`), and on the round 3-sphere with Killing $X \neq 0$ one has $B_1|_{X_1^\perp} = \frac{2-\Lambda}{\kappa}\gamma_1$ with eigenvalue along $X_1$ distinct from $\frac{2-\Lambda}{\kappa}$ rather than three distinct $b_i$.

## Source & Attribution

- **Title**: *Extreme 5-dimensional black holes with SU(2)-symmetric horizons*
- **Author(s)**: Eric Bahuaud, Sharmila Gunasekaran, Hari K Kunduri, Eric Woolgar
- **Copyright**: Copyright © 2024 Eric Bahuaud, Sharmila Gunasekaran, Hari K Kunduri, Eric Woolgar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.00910 (`arXiv:2409.00910v2`); arXiv gr-qc (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a complete Lean 4 formalization of `main.tex` (`arXiv:2409.00910v2`, English, no figures or ancillary files). All declarations are placed strictly inside `namespace Papers.arxiv_2409_00910`, built on canonical shared carriers from `Mathlib`, `TauCeti` (`TauCeti.SU2`, `TauCeti.leftInvariantMetric`, `TauCeti.Isom`, `CovariantDerivative.leviCivitaConnection`, `LieAlgebra.InnerProductLieAlgebra`, `LieAlgebra.IsMilnorBasis`), and `PaperLib`.

* **Completeness & Formalization notes**: Every compiled definition, equation, lemma, proposition, theorem, and Appendix A computation in `main.tex` is formalized, including both **Theorem 1.1** and all four parts of **Theorem 1.2**. Three localized formalization notes in `main.tex` (an omitted connectedness hypothesis in Lemma 2.8 and two existence claims in Section 3.2) are formalized with concrete counterexamples/impossibility theorems and adjusted formulations in `## Formalization Notes` (`ErrataLemma28.lean`, `ErrataSec32.lean`). Neither Theorem 1.1 nor Theorem 1.2 fails or loses any dependent results.

---

## Module Map

| File | Scope & Key Contents |
|:--- |:--- |
| `Papers/arxiv_2409_00910.lean` | Root umbrella importing all 14 formalization modules |
| `SU2Smooth.lean` | Smooth Lie group structure on `TauCeti.SU2`, Pauli basis, normalized two-parameter metric `su2ParamMetric` (Eq. (2.1)) |
| `SU2NormalForm.lean` | $\mathrm{SO}(3)$ diagonalization & homothety normal form for arbitrary left-invariant metrics on `TauCeti.SU2` (Eq. (2.1)) |
| `QuasiEinsteinLie.lean` | Near-horizon equation (Eq. (1.1)), `lemma2_4`, `corollary2_5`, `corollary2_6`, `proposition2_7` + manifold bridge |
| `HomothetyTransfer.lean` | Constant rescaling and diffeomorphism pullback transfer for Levi-Civita, Ricci, Lie derivative, Killing, Eq. (1.1), and `TauCeti.Isom` |
| `CompactLeftInvariant.lean` | Milnor-frame divergence `lemma3_1_*`, `lemma3_2*`, and repaired `lemma2_8` (with `[ConnectedSpace G]` and `m ≠ 0`) |
| `SU2Berger.lean` | Ricci eigenvalues Eq. (2.2), `IsBergerSphereParams`/`IsBergerSphereMetric` (Definition 2.1), `bergerSU2U1Isom`, `lemma2_2`, `lemma2_3` |
| `SU2NonBerger.lean` | Non-isometry of $\beta^2 = 1 - \varepsilon^2$, $\varepsilon \neq \beta$ metrics (`main.tex:201`) and distinct-Ricci non-Berger obstruction (`main.tex:530`) |
| `SU2MilnorTensors.lean` | Milnor-diagonal/off-diagonal left-invariant $(0,2)$-tensors and algebraic Lie-algebra evaluation lemmas |
| `Theorem11.lean` | General $\mathrm{SU}(2) \times \mathrm{U}(1)$ isometry group, `theorem1_1_normalForm`, `theorem1_1` (Theorem 1.1), Sec. 2.4 (Eq. (2.26)–(2.27)) |
| `SU2KillingRigidity.lean` | Classification of nonzero left-invariant Killing fields on `TauCeti.SU2` |
| `Theorem12.lean` | All four parts of Theorem 1.2 (Eq. (3.11)–(3.12)) including non-Berger off-diagonal solutions |
| `AppendixA.lean` | Myers–Perry–(A)dS horizon family (Eq. (A.2), Eq. (A.4)–(A.6)) and joint non-vacuity witnesses for Theorems 1.1 & 1.2 |
| `ErrataLemma28.lean` | Disconnected compact 3D counterexample `erratum_lemma2_8_disconnected_counterexample` to Lemma 2.8 |
| `ErrataSec32.lean` | Impossibility theorems disproving Section 3.2 lines 513, 530, and 532 Sentence 1 (scoped to Eq. (3.11)–(3.12) / Killing $X$) |

---

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2409_00910.*`) | Module |
|:--- |:--- |:--- |
| Eq. (1.1) | `IsNearHorizonGeometry`, `IsAlgebraicNearHorizon`, `isNearHorizonGeometry_mulInvariant_iff` | `QuasiEinsteinLie.lean` |
| Eq. (2.1) | `su2PauliTangentEquiv`, `su2PauliBasis`, `su2ParamBilin`, `su2ParamMetric`, `exists_normalForm_innerProduct_su2`, `exists_normalForm_metric_su2` | `SU2Smooth.lean`, `SU2NormalForm.lean` |
| Eq. (2.2) & round $S^3$ | `ricciEigenvalue₁`/`₂`/`₃`, `ricciEigenvalue₃_ge_max`, `su2ParamMilnorBasis`, `su2ParamMilnorBasis_metricRicci`, `su2ParamMetric_one_one_ricci` | `SU2Berger.lean` |
| Eq. (2.2) non-isometry (`main.tex:201`) | `ricciEigenvalues_of_sum_sq_eq_one`, `not_isBergerSphereMetric_of_sum_sq_eq_one_ne`, `not_isometric_half_berger_of_sum_sq_eq_one_ne` | `SU2NonBerger.lean` |
| Definition 2.1 | `IsBergerSphereParams`, `IsBergerSphereMetric`, `bergerSU2U1Isom`, `exists_su2U1Isom_of_isBergerSphereParams` | `SU2Berger.lean`, `Theorem11.lean` |
| Lemma 2.2 (Eq. (2.3)–(2.5)) | `lemma2_2` | `SU2Berger.lean` |
| Lemma 2.2 / `main.tex:530` | `not_isBergerSphereMetric_of_pairwise_distinct_ricci` | `SU2NonBerger.lean` |
| Lemma 2.3 (Eq. (2.6)) | `lemma2_3`, `su2ParamMetric_isKillingField_mulInvariant_iff`, `isBergerSphereMetric_of_nonzero_leftInvariant_killing` | `SU2Berger.lean`, `SU2KillingRigidity.lean` |
| Lemma 2.4 (Eq. (2.7)–(2.11)) | `sum_metricLeviCivita_basis_self_eq_zero`, `lemma2_4` | `QuasiEinsteinLie.lean` |
| Corollary 2.5 (Eq. (2.12)) | `innerAlgDivergence_metricRicci_eq_zero`, `corollary2_5` | `QuasiEinsteinLie.lean` |
| Corollary 2.6 (Eq. (2.13)–(2.14)) | `corollary2_6` | `QuasiEinsteinLie.lean` |
| Proposition 2.7 (Eq. (2.15)–(2.19)) | `proposition2_7`, `proposition2_7_manifold`, `innerAlgDivergence_eq_zero_of_isCodazzi`, `innerAlgDivergence_innerSL_eq_zero`, `innerAlgDivergence_eq_neg_half_inner_lieDeriv` | `QuasiEinsteinLie.lean` |
| Lemma 2.8 (Eq. (2.20)–(2.23)) | `lemma2_8` (repaired with `[ConnectedSpace G]`, `m ≠ 0`); `erratum_lemma2_8_disconnected_counterexample` | `CompactLeftInvariant.lean`, `ErrataLemma28.lean` |
| Theorem 1.1 (Eq. (2.24)–(2.25)) | `theorem1_1_normalForm`, `theorem1_1` | `Theorem11.lean` |
| Sec. 2.4 (Eq. (2.26)–(2.27)) | `bergerSphere_ricci_diag`, `myersPerry_extreme_relations` | `Theorem11.lean` |
| Lemma 3.1 (Eq. (3.1)–(3.10)) | `algDivergence`, `lemma3_1_sum_eq`, `lemma3_1_div_eq`, `lemma3_1_explicit`, `lemma3_1_diag_eq_zero`, `lemma3_1_diag_div_eq_zero` | `CompactLeftInvariant.lean` |
| Lemma 3.2 | `lemma3_2`, `lemma3_2_manifold` | `CompactLeftInvariant.lean` |
| Theorem 1.2 (Eq. (3.11)–(3.12)) | `theorem1_2_existence`, `theorem1_2_nonBerger_offDiag_existence`, `theorem1_2_sufficient_milnorDiag`, `theorem1_2_sufficient_general`, `theorem1_2_sufficient_general_of_leftInvariant_B`, `theorem1_2_not_necessary`, `theorem1_2_kappa_zero_limit` | `Theorem12.lean` |
| Sec. 3.2 formalization notes (lines 513, 530, 532) | `erratum_sec3_2_no_nonBerger_killing`, `erratum_sec3_2_no_nonBerger_milnorDiag`, `erratum_sec3_2_no_distinct_ricci_milnorDiag`, `erratum_sec3_2_diag_rho12_forces_b12`, `erratum_sec3_2_su2Param_diag_rho12_forces_b12`, `erratum_sec3_2_killing_forces_repeated_orth_b`, `erratum_sec3_2_berger_no_three_distinct_b` | `ErrataSec32.lean` |
| Appendix A (Eq. (A.2), Eq. (A.4)–(A.6)) | `myersPerryAdS_mass_constraint`, `myersPerryAdSRoot`, `myersPerryAdS_smallest_pos_root`, `myersPerryAdS_nearHorizon_isSolution`, `myersPerryAdS_extreme_isSolution`, `myersPerryAdS_extreme_satisfies_theorem1_1`, `myersPerryAdS_nearHorizon_satisfies_theorem1_2` | `AppendixA.lean` |
