# Transposed Poisson Structures on Extended and Deformative Schrödinger-Virasoro Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zarina Shermatova, *Transposed Poisson structures on the extended Schrödinger-Virasoro and the original deformative Schrödinger-Virasoro algebras*, `arXiv:2408.14160v1` (`2024-08-26`), built from `main.tex` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms.

> **Important Notice**: Theorem `\ref{maini4}` (`main.tex:1153-1155`, `arXiv:2408.14160v1`) and its Corollary (`main.tex:1161-1163`, `arXiv:2408.14160v1`) are **false as stated** on several of the target families and are formally disproved inside `Papers.arxiv_2408_14160`, alongside sharp classifications and non-vacuity proofs. See [Formalization Notes](#formalization-notes) for details.

## Scope

* **Canonical Carriers**: Built on `Mathlib` Lie algebra and grading primitives together with shared carriers in `PaperLib` (`PaperLib.Algebra.Lie.DeltaDerivation.{Basic,Graded}`, `PaperLib.Algebra.TransposedPoisson.LieStructure`, `PaperLib.Algebra.Virasoro.{Basic,HalfDerivations}`) and `TauCeti.Algebra.Lie.Sl2.Basic` (for the Section 1 counterexample).
* **Repaired Source Discrepancies** (in addition to `\ref{maini4}` and its Corollary; see [Formalization Notes](#formalization-notes)):
  1. `main.tex:353-358`: Homogeneous decomposition $\Delta(\mathfrak{L}) = \bigoplus_{g \in G} \Delta_g(\mathfrak{L})$ fails without finite generation (`CounterexampleLie`, `not_isInternal_homogeneousDeltaDerivationSubmodule`) and holds under finite generation (`isInternal_homogeneousDeltaDerivationSubmodule_of_fg`).
  2. `main.tex:815-826`: The raw `[Y_{m+1/2}, Y_{n+1/2}]` bracket on $\widetilde{L_{1,\mu}}^4$ fails the Jacobi identity (`rawSV4_jacobi_fails`) and is repaired in `cocycleSV4` / `DeformativeSV4`.
  3. `main.tex:903-911` (`\ref{even1}`): Part 1 does not separate degree $0$ ($\langle \mathrm{Id} \rangle$, `sv1_even1_part1_refutation`) from nonzero even degrees $2j$ ($\{0\}$, `sv1_homog_even_of_ne_one`), and Part 2 places `Id` in $\Delta_{2j}$ for $j \neq 0$ (`sv1_even1_part2_refutation_ne_one`, `sv1_even1_part2_refutation_one`); repaired in `sv1_homog_even_of_ne_one` and `sv1_homog_even_one`.

## Module Map & Paper Correspondence

### Supporting Shared Infrastructure (`PaperLib`)

* `PaperLib/Algebra/Virasoro/HalfDerivations.lean`: $\mathbb{Z}$-grading `LieAlgebra.Virasoro.grading`, finite Lie-generation `lieSpan_pos_neg_eq_top`, homogeneous $\frac{1}{2}$-derivation classification, scalar rigidity `exists_eq_smul_id_of_isDeltaDerivation_inv_two`, and transposed Poisson rigidity `not_isTransposedPoissonAlgebra` for the Virasoro algebra (`\cite{FKL}` background).

### Paper Modules (`Papers/arxiv_2408_14160.lean` and `Papers/arxiv_2408_14160/*.lean`)

| Paper Item (`main.tex`) | Module | Lean Declaration(s) (`Papers.arxiv_2408_14160`) |
| --- | --- | --- |
| Defs (`L318-340`): Transposed Poisson & $\delta$-derivations | `Preliminaries.lean` | `isDeltaDerivation_inv_two_iff`, `isTransposedPoissonMul_iff_two_smul`, `isTransposedPoissonAlgebra_iff_two_smul` |
| Lemma `L353-358`: Graded decomposition (counterexample & repair) | `Preliminaries.lean` | `CounterexampleLie`, `counterexampleHalfDeriv`, `not_isInternal_homogeneousDeltaDerivationSubmodule`, `isInternal_homogeneousDeltaDerivationSubmodule_of_fg` |
| Lemma `\ref{l01}` (`L360-363`) & Lemma (`L366-368`) | `Preliminaries.lean` | `isDeltaDerivation_inv_two_mulLeft`, `eq_zero_of_isTransposedPoissonMul_of_nonabelian_of_forall_inv_two`, `not_isTransposedPoissonAlgebra_of_forall_inv_two` |
| Def (`L391-399`): $\widetilde{\mathfrak{so}}$ (`ExtendedSW`) | `ExtendedSWDefs.lean` | `ExtendedSW`, `swGrading`, `lieSpan_sw_eq_top`, `sw_nonabelian` |
| Thm (`L402-404`): $\frac{1}{2}$-derivations & TP rigidity of $\widetilde{\mathfrak{so}}$ | `ExtendedSWRigidity.lean` | `extendedSW_homog_even_eq_zero`, `extendedSW_homog_zero_eq_smul_id`, `extendedSW_homog_odd_eq_zero`, `extendedSW_forall_isDeltaDerivation_inv_two`, `extendedSW_not_isTransposedPoissonAlgebra` |
| Def (`L535-538`): $\mathcal{HV}$ (`TwistedHV`) & Thm `\ref{tr}` (`L539-541`) | `ExtendedSVDefs.lean`, `ExtendedSWRigidity.lean` | `TwistedHV`, `TwistedHV.hvGrading`, `TwistedHV.lieSpan_hv_eq_top`, `twistedHV_forall_isDeltaDerivation_inv_two`, `twistedHV_not_isTransposedPoissonAlgebra` |
| Def (`L543-556`): $\hat{\mathfrak{so}}$ (`ExtendedSV`) | `ExtendedSVLie.lean`, `ExtendedSVDefs.lean` | `ExtendedSV`, `ExtendedSV.esvGrading`, `ExtendedSV.esvParityGrading`, `ExtendedSV.lieSpan_esv_eq_top`, `ExtendedSV.derivedSeries_one_esv_eq_top` |
| Lemma `\ref{even}` (`L558-641`) & Lemma `\ref{lemm10}` (`L642-701`) | `ExtendedSV.lean` | `esv_homog_even_eq_zero`, `esv_homog_zero_eq_smul_id`, `esv_homog_odd_eq_zero` |
| Thm (`L705-707`) & Cor (`L709-711`): $\hat{\mathfrak{so}}$ rigidity | `ExtendedSV.lean` | `esv_forall_isDeltaDerivation_inv_two`, `esv_not_isTransposedPoissonAlgebra`, `esv_eq_zero_of_isTransposedPoissonMul` |
| Defs (`L754-887`): $L_{\lambda,\mu}$ & central extensions $\widetilde{L_{\lambda,\mu}}^1,\dots,\widetilde{L_{-1,\mu}}^5$ | `DeformativeCarrier.lean`, `DeformativeLie.lean`, `DeformativeGrading.lean`, `DeformativeFamilies.lean` | `DeformativeCocycle`, `DeformativeExt`, `DeformativeSW`, `DeformativeSV1`–`DeformativeSV5`, `rawSV4_jacobi_fails`, `sv1Grading`–`sv5Grading`, `exists_finset_lieSpan_eq_top_SV1`–`SV5` |
| Lemma `\ref{even1}` (`L903-979`, refuted & repaired) | `DeformativeType1Homog.lean` | `sv1Phi`, `sv1Psi`, `sv1_even1_part1_refutation`, `sv1_even1_part2_refutation_ne_one`, `sv1_even1_part2_refutation_one`, `sv1_homog_even_of_ne_one`, `sv1_homog_even_one` |
| Lemma `\ref{lem10}` (`L981-1032`) | `DeformativeType1Homog.lean` | `sv1_homog_odd_of_ne_one`, `sv1_homog_odd_of_regime`, `sv1_homog_odd_one` |
| Thm (`L1034-1035`) & Thm `\ref{maini2}` (`L1043-1055`): $\widetilde{L_{\lambda,\mu}}^1$ | `DeformativeType1.lean` | `sv1_forall_isDeltaDerivation_inv_two_of_ne_one`, `sv1_not_isTransposedPoissonAlgebra_of_ne_one`, `sv1Deriv`, `sv1_isDeltaDerivation_inv_two_iff_one`, `sv1_theorem_maini2` |
| Thm (`L1069-1151`): TP classification on $\widetilde{L_{1,\mu}}^1$ | `DeformativeType1.lean` | `sv1TPMul`, `isTransposedPoissonMul_sv1TPMul`, `isTransposedPoissonAlgebra_sv1TPMul_iff`, `sv1_isTransposedPoissonMul_iff`, `sv1_theorem_tp` |
| Thm `\ref{maini4}` & Cor (`L1153-1163`) on $\widetilde{L_{-3,\mu}}^2$ & $\widetilde{L_{-1,\mu}}^3$ | `DeformativeTypes2And3.lean` | `sv2_isDeltaDerivation_inv_two_iff`, `sv2_exists_isDeltaDerivation_inv_two_not_smul_id`, `sv2_isTransposedPoissonMul_iff`, `sv2_exists_isTransposedPoissonAlgebra`, `sv2_standing_nonvacuous`, `sv3_forall_isDeltaDerivation_inv_two`, `sv3_not_isTransposedPoissonAlgebra` |
| Thm `\ref{maini4}` & Cor (`L1153-1163`) on $\widetilde{L_{1,\mu}}^4$ | `DeformativeType4.lean` | `sv4Phi`, `sv4Psi`, `sv4_isDeltaDerivation_inv_two_iff`, `sv4_exists_isDeltaDerivation_inv_two_not_smul_id`, `sv4_standing_nonvacuous`, `sv4_not_isTransposedPoissonAlgebra` |
| Thm `\ref{maini4}` & Cor (`L1153-1163`) on $\widetilde{L_{-1,\mu}}^5$ | `DeformativeType5.lean` | `sv5Eta`, `sv5CentralDeriv`, `sv5TPMul`, `sv5_isDeltaDerivation_inv_two_iff`, `sv5_exists_isDeltaDerivation_inv_two_not_smul_id`, `sv5_isTransposedPoissonMul_iff`, `sv5_exists_isTransposedPoissonAlgebra`, `sv5_standing_nonvacuous` |

## Source & Attribution

* **Title**: *Transposed Poisson structures on the extended Schrödinger-Virasoro and the original deformative Schrödinger-Virasoro algebras*
* **Author**: Zarina Shermatova
* **Dedication / Copyright**: Dedicated to the public domain by the author under CC0 1.0 Universal (`SOURCE_LICENSE.txt`).
* **Source URL & Version**: `https://arxiv.org/abs/2408.14160` (`arXiv:2408.14160v1`, 2024-08-26, `arXiv math.RA (2024)`).
* **License**: CC0 1.0 Universal — `https://creativecommons.org/publicdomain/zero/1.0/` (full legal code: `https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
* **No Warranties**: Provided on an "as-is" basis without warranties of any kind (see CC0 1.0 Section 4(b), `https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
* **Adaptation & Non-Endorsement Notice**: This directory and `Papers/arxiv_2408_14160.lean` contain an AI-generated Lean 4 formalization and documentation adapted from the `arXiv:2408.14160v1` LaTeX source (`main.tex`). No endorsement by the original author is implied.

## Formalization Notes

All counterexamples, disproofs, and repaired theorems recorded below are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using `main.tex` (`arXiv:2408.14160v1`).

### 1. Finite-Generation Hypothesis for Homogeneous Decomposition (`main.tex:353-358`)

* **Compiled source statement (`main.tex:353-358`, `arXiv:2408.14160v1`)**: The Lemma states for any $G$-graded Lie algebra $\mathfrak{L} = \bigoplus_{g \in G} \mathfrak{L}_g$ that every $\frac{1}{2}$-derivation decomposes into a direct sum of homogeneous $\frac{1}{2}$-derivations: $\Delta(\mathfrak{L}) = \bigoplus_{g \in G} \Delta_g(\mathfrak{L})$.
* **Discrepancy**: The decomposition fails in general when $\mathfrak{L}$ is not finitely generated.
* **Formalized counterexample (`Papers/arxiv_2408_14160/Preliminaries.lean`)**:
  * `Papers.arxiv_2408_14160.CounterexampleLie K` defines $\mathfrak{sl}_2(K) \oplus \bigoplus_{n \in \mathbb{N}} K e_n$ with zero brackets on the $e_n$ summand (non-abelian via `exists_lie_ne_zero_counterexampleLie`), graded over $\mathbb{Z}$ (`counterexampleGrading`) with $\mathfrak{sl}_2(K)$ in degree $0$ and $e_n$ in degree $n + 1$.
  * `Papers.arxiv_2408_14160.counterexampleHalfDeriv K` acts as $0$ on $\mathfrak{sl}_2(K)$ and maps $e_n \mapsto e_{2n+1}$ (shift $n + 1$). It is a $\frac{1}{2}$-derivation (`isDeltaDerivation_counterexampleHalfDeriv`) whose homogeneous projection `gradeProj` in degree $n + 1$ is nonzero for every $n \in \mathbb{N}$ (`gradeProj_counterexampleHalfDeriv_succ_ne_zero`).
  * `Papers.arxiv_2408_14160.not_isInternal_homogeneousDeltaDerivationSubmodule`, `not_mem_iSup_homogeneousDeltaDerivationSubmodule`, and `not_exists_finset_sum_homogeneous_counterexampleHalfDeriv` prove that $\Delta(\mathfrak{L}) \neq \bigoplus_{g \in \mathbb{Z}} \Delta_g(\mathfrak{L})$, and `not_finitelyGenerated_counterexampleLie` shows the algebra is not finitely generated.
* **Repair**: Adding finite generation (`∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤`) restores the direct sum decomposition (`Papers.arxiv_2408_14160.isInternal_homogeneousDeltaDerivationSubmodule_of_fg` and `exists_finset_sum_gradeProj_of_fg`). Every algebra studied in Sections 2–3 is proved finitely generated (`lieSpan_sw_eq_top`, `lieSpan_hv_eq_top`, `lieSpan_esv_eq_top`, and `exists_finset_lieSpan_eq_top_SV1`–`SV5`), so all downstream applications go through seamlessly.

### 2. Jacobi Identity in the Type-4 Extension $\widetilde{L_{1,\mu}}^4$ (`main.tex:815-826`)

* **Compiled source statement (`main.tex:815-826`, `arXiv:2408.14160v1`)**: Defines $\widetilde{L_{1,\mu}}^4$ ($\mu \in \frac{1}{2} + \mathbb{Z}$) with central terms in $[L_m, M_n]$, $[L_m, Y_{n+1/2}]$, and
  $$[Y_{m+\frac{1}{2}}, Y_{n+\frac{1}{2}}] = (n - m) M_{m+n+1} - \delta_{m+n+2\mu, 0} (m + \mu)\bigl((m + \mu)^2 - 1\bigr) C_M.$$
* **Discrepancy**: With the $\delta_{m+n+2\mu,0}$ and $m + \mu$ index shift above, the bracket fails the Jacobi identity on $(L_0, Y_{-t+1/2}, Y_{1-t+1/2})$ whenever $\mu = t - \frac{1}{2}$ ($t \in \mathbb{Z}$), yielding $C_M$-coordinate $+\frac{3}{8} \neq 0$. (In `[Y_{m+1/2}, Y_{n+1/2}] = (n-m) M_{m+n+1} + \dots`, the $M$-index is $m + n + 1$, so compatibility with `[L_0, M_{m+n+1}]` and the half-integer grading requires $\delta_{m+n+2\mu+1, 0}$ and coefficient $-\bigl(m + \mu + \frac{1}{2}\bigr)\bigl((m + \mu + \frac{1}{2})^2 - 1\bigr)$.)
* **Formalized counterexample and repair (`Papers/arxiv_2408_14160/DeformativeFamilies.lean`)**:
  * `Papers.arxiv_2408_14160.rawSV4Bracket` transcribes the verbatim bracket from `main.tex:815-826`, and `Papers.arxiv_2408_14160.rawSV4_jacobi_fails` proves the Jacobi failure for every $\mu = t - 2^{-1}$ over any field `K` of characteristic zero.
  * `Papers.arxiv_2408_14160.cocycleSV4` / `DeformativeSV4` implements the repaired 2-cocycle and satisfies all skew-symmetry and Jacobi identities (`DeformativeCocycle`).

### 3. Homogeneous Even-Degree Classification `\ref{even1}` (`main.tex:903-911`)

* **Compiled source statement (`main.tex:903-911`, `arXiv:2408.14160v1`)**:
  1. Part 1 (`main.tex:905-906`) states that if $\mu \in \frac{1}{2} + \mathbb{Z}$ and $\lambda \neq -3, -1, 1$, then $\Delta_j(\widetilde{L_{\lambda,\mu}}^1)$ "is trivial" (indexing integer degrees by $j \in \mathbb{Z}$, corresponding to degree $2j$ in our 2-scaled grading `sv1Grading`, whereas the proof conclusion at `main.tex:977` writes $\varphi_j = 0$ for $j \neq 0$ and $\varphi_0 = \lambda_1 \mathrm{Id}$).
  2. Part 2 (`main.tex:907-909`) writes $\Delta_j(\widetilde{L_{\lambda,\mu}}^1) = \langle \mathrm{Id} \rangle$ ($\lambda \neq 1$) and $\Delta_j(\widetilde{L_{1,\mu}}^1) = \langle \mathrm{Id}, \varphi_j \rangle$ ($\lambda = 1$) uniformly across all $j \in \mathbb{Z}$.
* **Discrepancy**:
  1. In Part 1, under either meaning of "trivial" — $\{0\}$ (zero map, as at `main.tex:977` for $j \neq 0$) or $\langle \mathrm{Id} \rangle$ (scalar multiples of $\mathrm{Id}$, matching `main.tex:345`) — the uniform claim across all $j \in \mathbb{Z}$ requires separating $j = 0$ from $j \neq 0$: `LinearMap.id` is a nonzero homogeneous $\frac{1}{2}$-derivation of degree $0 = 2 \cdot 0$, contradicting $\Delta_0 = \{0\}$, and has degree $0 \neq 2j$, contradicting $\mathrm{Id} \in \Delta_{2j}$ for $j \neq 0$.
  2. In Part 2, for $j \neq 0$, `LinearMap.id` has degree $0 \neq 2j$, so $\mathrm{Id} \notin \Delta_{2j}$ whenever $j \neq 0$.
* **Formalized refutations and repair (`Papers/arxiv_2408_14160/DeformativeType1Homog.lean`)**:
  * `Papers.arxiv_2408_14160.sv1_even1_part1_refutation` refutes $\Delta_0 = 0$ in Part 1 at $j = 0$, $\lambda = 0$, $\mu = -\frac{1}{2}$, while `Papers.arxiv_2408_14160.sv1_homog_even_of_ne_one` shows $\Delta_{2j} = \{0\}$ (excluding nonzero $\mathrm{Id}$) for all $j \neq 0$, $\lambda \neq 1$, and $\mu \in K$.
  * `Papers.arxiv_2408_14160.sv1_even1_part2_refutation_ne_one` ($\lambda = 0, \mu = 0, j = 1$) and `Papers.arxiv_2408_14160.sv1_even1_part2_refutation_one` ($\lambda = 1, \mu = 0, j = 1$) show $\mathrm{Id} \notin \Delta_{2j}$ for $j \neq 0$.
  * `Papers.arxiv_2408_14160.sv1_homog_even_of_ne_one` (valid for all $\lambda \neq 1$ and all $\mu \in K$) and `Papers.arxiv_2408_14160.sv1_homog_even_one` separate $j \neq 0$ from $j = 0$, giving the sharp classifications from which the rest of Section 3 for $\widetilde{L_{\lambda,\mu}}^1$ (`sv1_theorem_maini2` and `sv1_theorem_tp`) is derived.

### 4. Theorem `\ref{maini4}` and Corollary (`main.tex:1153-1163`)

* **Compiled source statements (`main.tex:1153-1163`, `arXiv:2408.14160v1`)**:
  * **Theorem `\ref{maini4}` (`\label{maini4}` at `main.tex:1153-1155`)**: States that every $\frac{1}{2}$-derivation on $\widetilde{L_{-3,\mu}}^2$ ($\mu \in \frac{1}{2}+\mathbb{Z}$), $\widetilde{L_{-1,\mu}}^3$ ($\mu \in \frac{1}{2}+\mathbb{Z}$), $\widetilde{L_{1,\mu}}^4$ ($\mu \in \frac{1}{2}+\mathbb{Z}$), and $\widetilde{L_{-1,\mu}}^5$ ($\mu \in \mathbb{Z}$) is trivial (a scalar multiple of $\mathrm{Id}$).
  * **Corollary (unnumbered Corollary following `\ref{maini4}` at `main.tex:1161-1163`)**: States that none of these four infinite-dimensional Lie algebras admits a nontrivial transposed Poisson algebra structure.
* **Discrepancy**: Theorem `\ref{maini4}` is negated as stated on three of the four families (`DeformativeSV2`, repaired `DeformativeSV4`, and `DeformativeSV5`), and the Corollary is negated as stated on two of them (`DeformativeSV2` and `DeformativeSV5`), while both hold on `DeformativeSV3` and the Corollary holds on repaired `DeformativeSV4`.
  * **Type-2 extension $\widetilde{L_{-3,\mu}}^2$ (`DeformativeSV2 K ((t : K) - 2⁻¹)`, `Papers/arxiv_2408_14160/DeformativeTypes2And3.lean`)**:
    When $\lambda = -3$ and $\mu = t - \frac{1}{2}$ ($t \in \mathbb{Z}$), the mode $Y_{-t+1/2}$ never appears with a nonzero coefficient in the derived ideal $[L, L]$: $[L_m, Y_{n+1/2}] = (n + \frac{1}{2} + m + t - \frac{1}{2}) Y_{m+n+1/2} + \delta_{m+n+t, 0} C_{LY} = (m + n + t) Y_{m+n+1/2} + \delta_{m+n+t, 0} C_{LY}$ vanishes on $Y_{-t+1/2}$ whenever $m + n = -t$, while $[Y_k, Y_l]$ only produces $M$ modes. Thus `⁅x, y⁆.modeY (-t) = 0` identically, so mapping $Y_{-t+1/2} \mapsto w_1 C_L + w_2 C_{LY}$ and all other basis elements to $0$ yields a 2-parameter family `sv2CentralDeriv K t w₁ w₂` of non-scalar $\frac{1}{2}$-derivations (e.g., `sv2CentralDeriv K t 1 0`), and `x, y ↦ (x.modeY (-t) * y.modeY (-t)) • (a C_L + b C_{LY})` yields a 2-parameter family `sv2TPMul K t a b` of nontrivial transposed Poisson algebra structures (e.g., `sv2TPMul K t 1 0`).
    * Negation of `\ref{maini4}`: `Papers.arxiv_2408_14160.sv2_exists_isDeltaDerivation_inv_two_not_smul_id` constructs a non-scalar $\frac{1}{2}$-derivation (`sv2CentralDeriv K t 1 0`), and `Papers.arxiv_2408_14160.sv2_isDeltaDerivation_inv_two_iff` gives the full 3-parameter classification `c • Id + sv2CentralDeriv K t w₁ w₂`.
    * Negation of Corollary: `Papers.arxiv_2408_14160.sv2_exists_isTransposedPoissonAlgebra` (`sv2TPMul K t 1 0`) and `Papers.arxiv_2408_14160.sv2_not_forall_not_isTransposedPoissonAlgebra` negate the Corollary, and `Papers.arxiv_2408_14160.sv2_isTransposedPoissonMul_iff` classifies all transposed Poisson multiplications as `sv2TPMul K t a b`.
    * Non-vacuity: `Papers.arxiv_2408_14160.sv2_standing_nonvacuous` proves standing-hypothesis non-vacuity.
  * **Type-3 extension $\widetilde{L_{-1,\mu}}^3$ (`DeformativeSV3 K ((t : K) - 2⁻¹)`, `Papers/arxiv_2408_14160/DeformativeTypes2And3.lean`)**:
    Both Theorem `\ref{maini4}` and the Corollary hold (`Papers.arxiv_2408_14160.sv3_forall_isDeltaDerivation_inv_two`, `Papers.arxiv_2408_14160.sv3_not_isTransposedPoissonAlgebra`).
  * **Repaired Type-4 extension $\widetilde{L_{1,\mu}}^4$ (`DeformativeSV4 K ((t : K) - 2⁻¹)`, `Papers/arxiv_2408_14160/DeformativeType4.lean`)**:
    The presence of the three central elements $(C_L, C_{LY}, C_M)$ permits non-scalar homogeneous $\frac{1}{2}$-derivations `sv4Phi K t` (degree $1 - 2t$: $L_n \mapsto Y_{n-t}$, $Y_n \mapsto M_{n-t+1}$, $C_L \mapsto -12 C_{LY}$, $C_{LY} \mapsto C_M$) and `sv4Psi K t` (degree $2 - 4t$: $L_n \mapsto M_{n+1-2t}$, $C_L \mapsto -12 C_M$). (Note: the verbatim bracket for $\widetilde{L_{1,\mu}}^4$ at `main.tex:815-826` also fails the Jacobi identity, `Papers.arxiv_2408_14160.rawSV4_jacobi_fails`, and is repaired in `cocycleSV4`.)
    * Negation of `\ref{maini4}`: `Papers.arxiv_2408_14160.sv4_exists_isDeltaDerivation_inv_two_not_smul_id` constructs a non-scalar $\frac{1}{2}$-derivation (`sv4Phi K t`), and `Papers.arxiv_2408_14160.sv4_isDeltaDerivation_inv_two_iff` gives the full 3-parameter classification `c • Id + a • sv4Phi K t + b • sv4Psi K t`.
    * Confirmation of Corollary: `Papers.arxiv_2408_14160.sv4_not_isTransposedPoissonAlgebra` shows that no nontrivial transposed Poisson structure exists on repaired `DeformativeSV4` (left-multiplication commutativity forces all coefficients to vanish).
    * Non-vacuity: `Papers.arxiv_2408_14160.sv4_standing_nonvacuous` proves standing-hypothesis non-vacuity.
  * **Type-5 extension $\widetilde{L_{-1,\mu}}^5$ (`DeformativeSV5 K (t : K)`, `Papers/arxiv_2408_14160/DeformativeType5.lean`)**:
    For $\lambda = -1$ and $\mu = t \in \mathbb{Z}$, the linear functional `sv5Eta K t x := x.modeM (-2 * t) - 2 * x.central.2` vanishes on the derived ideal (`sv5Eta_lie`): in $[L_m, M_n] = (n + m + 2t) M_{m+n}$, the coefficient on $M_{-2t}$ vanishes when $m + n = -2t$, while in $[Y_{m+1/2}, Y_{n+1/2}] = (n - m) M_{m+n+1} - \delta_{m+n+2t+1, 0}(m + t + \frac{1}{2}) C_Y$, whenever $m + n + 1 = -2t$ one has $n - m = -2(m + t + \frac{1}{2})$, canceling against $2 \cdot (-(m + t + \frac{1}{2}))$. Hence `sv5CentralDeriv K t w₁ w₂` ($x \mapsto \eta(x)(w_1 C_L + w_2 C_Y)$) gives non-scalar $\frac{1}{2}$-derivations (e.g., `sv5CentralDeriv K t 1 0`) and `sv5TPMul K t a b` ($x, y \mapsto \eta(x)\eta(y)(a C_L + b C_Y)$) gives nontrivial transposed Poisson algebra structures (e.g., `sv5TPMul K t 1 0`).
    * Negation of `\ref{maini4}`: `Papers.arxiv_2408_14160.sv5_exists_isDeltaDerivation_inv_two_not_smul_id` constructs a non-scalar $\frac{1}{2}$-derivation (`sv5CentralDeriv K t 1 0`), and `Papers.arxiv_2408_14160.sv5_isDeltaDerivation_inv_two_iff` gives the full 3-parameter classification `c • Id + sv5CentralDeriv K t w₁ w₂`.
    * Negation of Corollary: `Papers.arxiv_2408_14160.sv5_exists_isTransposedPoissonAlgebra` (`sv5TPMul K t 1 0`) and `Papers.arxiv_2408_14160.sv5_not_forall_not_isTransposedPoissonAlgebra` negate the Corollary, and `Papers.arxiv_2408_14160.sv5_isTransposedPoissonMul_iff` classifies all transposed Poisson multiplications as `sv5TPMul K t a b`.
    * Non-vacuity: `Papers.arxiv_2408_14160.sv5_standing_nonvacuous` proves standing-hypothesis non-vacuity.
* **Downstream results not formalized (depend on `\ref{maini4}` and its Corollary)**: None — Theorem `\ref{maini4}` (`main.tex:1153-1155`) and its Corollary (`main.tex:1161-1163`) are the final compiled results of `main.tex` prior to the bibliography and `\end{document}` (`main.tex:1644`). On the two cases where the claims hold, `Papers.arxiv_2408_14160.sv3_forall_isDeltaDerivation_inv_two`, `Papers.arxiv_2408_14160.sv3_not_isTransposedPoissonAlgebra`, and `Papers.arxiv_2408_14160.sv4_not_isTransposedPoissonAlgebra` confirm rigidity.
