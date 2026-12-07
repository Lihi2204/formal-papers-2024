# The Property $(E_A)$ and Local Spectral Theory (`arXiv:2402.10170v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *"The property $(E_A)$ and local spectral theory"* by Elvis Aponte, Lourival Lima, and José Sanabria (`arXiv:2402.10170v1`, 2024).

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing Elvis Aponte, Lourival Lima, and José Sanabria, *"The property $(E_A)$ and local spectral theory"*, `arXiv:2402.10170v1` (2024), together with the corresponding Lean counterexamples and amended statements in `namespace Papers.arxiv_2402_10170`.

---

### 1. Definition of $\rho_{uf}(\mathbb{T})$ in Section 3 vs. Theorem 4.1 and Corollary 4.2

- **Source location (`arXiv:2402.10170v1`)**: `main.tex`, Section 3 (line 316), Section 4, Theorem 4.1 (lines 444–451) and Corollary 4.2 (lines 453–455), and Section 5(iv), (vi) (lines 546, 550).
- **Note**: Line 316 defines
  $$\rho_{uf}(\mathbb{T}) := \mathfrak{S}(\mathbb{T}) \setminus \mathfrak{S}_{uf}(\mathbb{T}).$$
  However, the proof of Theorem 4.1 (lines 448–449) uses both $\rho(\mathbb{T}) \subseteq \rho_{uf}(\mathbb{T})$ and the implication $\lambda \notin \mathfrak{S}_{uf}(\mathbb{T}) \implies \lambda \in \rho_{uf}(\mathbb{T})$, which correspond to the standard upper semi-Fredholm resolvent set $\mathbb{C} \setminus \mathfrak{S}_{uf}(\mathbb{T})$ (as in P. Aiena, *Fredholm and Local Spectral Theory II*, 2018).
  Under the literal formula $\mathfrak{S}(\mathbb{T}) \setminus \mathfrak{S}_{uf}(\mathbb{T})$, Theorem 4.1 and Corollary 4.2 do not hold: for the unilateral left shift $L$ on the infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ (studied in Example 3.6, lines 384–388), $\mathfrak{S}(L) = \overline{\mathbb{D}}(0, 1)$ and $\mathfrak{S}_{uf}(L) = \Gamma(0, 1)$, so $\mathfrak{S}(L) \setminus \mathfrak{S}_{uf}(L) = \mathbb{D}(0, 1)$ is connected, yet $\mathfrak{S}_{ub}(L) = \mathfrak{S}_{uw}(L) = \overline{\mathbb{D}}(0, 1) \neq \Gamma(0, 1)$, so $L$ satisfies neither property $(bz)$ nor property $(E_A)$.
- **Lean counterexample**: `Papers.arxiv_2402_10170.counterexample_connected_sigmaDiffUF_leftShift` in [`SpectralExamples.lean`](Papers/arxiv_2402_10170/SpectralExamples.lean) proves on `leftShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2` that `sigmaDiffUpperSemiFredholm leftShift` ($\mathfrak{S}(L) \setminus \mathfrak{S}_{uf}(L)$) is connected while `¬ HasPropertyBZ leftShift` and `¬ HasPropertyEA leftShift`.
- **Amended statements**: [`PropertyEA.lean`](Papers/arxiv_2402_10170/PropertyEA.lean) defines both `sigmaDiffUpperSemiFredholm T` ($\mathfrak{S}(T) \setminus \mathfrak{S}_{uf}(T)$) and `upperSemiFredholmResolvent T` ($\mathbb{C} \setminus \mathfrak{S}_{uf}(T)$), and proves Theorem 4.1 (`hasPropertyBZ_of_isConnected_upperSemiFredholmResolvent`), Corollary 4.2 (`hasPropertyEA_of_isConnected_upperSemiFredholmResolvent`), and Section 5(iv) (`not_isConnected_upperSemiFredholmResolvent_of_not_hasPropertyEA`) for `upperSemiFredholmResolvent T` (with non-scalar infinite-dimensional non-vacuity witnessed on `harmonicLeftShift` by `isConnected_upperSemiFredholmResolvent_harmonicLeftShift`). Section 5(vi) holds under both definitions (`nonempty_derivedSet_inter_upperSemiFredholmResolvent_of_not_hasPropertyEA` and `nonempty_derivedSet_approxPoint_inter_sigmaDiffUF_of_not_hasPropertyEA`) because $\mathrm{Acc}(\mathfrak{S}_a(T)) \subseteq \mathfrak{S}(T)$.

---

### 2. Isolated Points of Infinite Nullity in Theorem 4.7 and Corollary 4.8

- **Source location (`arXiv:2402.10170v1`)**: `main.tex`, Section 4, Theorem 4.7 (lines 504–510) and Corollary 4.8 (lines 511–513).
- **Note**: Theorem 4.7 states that if $\mathbb{T} \in \mathbb{L}(\mathbb{X})$ satisfies property $(E_A)$, then
  $$\mathfrak{S}_{uf}(\mathbb{T}) = \mathfrak{S}_{ubf}(\mathbb{T}) \cup \mathrm{Acc}(\mathfrak{S}_{uf}(\mathbb{T})),$$
  and Corollary 4.8 asserts the same equality under $\mathrm{Acc}(\mathfrak{S}_a(\mathbb{T})) \subseteq \mathfrak{S}_{uf}(\mathbb{T})$. The proof on line 508 cites `[Aiena, Theorem 3.55]` as $\mathfrak{S}_{uw}(\mathbb{T}) = \mathfrak{S}_{ubw}(\mathbb{T}) \cup \mathrm{Acc}(\mathfrak{S}_{uw}(\mathbb{T}))$ (whereas Theorem 3.55 of Aiena (2018) decomposes $\sigma_{ub}(T)$ via $\sigma_{ubw}(T)$ and isolated eigenvalues). In general, $\mathrm{Acc}(\mathfrak{S}_{uf}(\mathbb{T})) \subseteq \mathfrak{S}_{ubf}(\mathbb{T})$ already holds by punctured-disc stability of upper semi-$B$-Fredholm operators, while an isolated point $\mu \in \mathrm{iso}(\mathfrak{S}_{uf}(\mathbb{T}))$ with infinite-dimensional kernel $\alpha(\mu I - \mathbb{T}) = \infty$ can still be upper semi-$B$-Fredholm (hence outside $\mathfrak{S}_{ubf}(\mathbb{T})$).
  Two examples from Section 3 of `arXiv:2402.10170v1` itself illustrate this behavior on infinite-dimensional complex Hilbert spaces:
  1. For the zero operator $Z = 0$ on $\ell^2(\mathbb{N}, \mathbb{C})$ (Example 3.2, lines 333–336), $Z$ satisfies property $(E_A)$ and $\mathrm{Acc}(\mathfrak{S}_a(Z)) = \emptyset \subseteq \mathfrak{S}_{uf}(Z)$, yet $\mathfrak{S}_{uf}(Z) = \{0\}$ while $\mathfrak{S}_{ubf}(Z) \cup \mathrm{Acc}(\mathfrak{S}_{uf}(Z)) = \emptyset$.
  2. For the non-zero, non-nilpotent direct sum $W = I \oplus S$ on $\ell^2(\mathbb{N}, \mathbb{C}) \times \ell^2(\mathbb{N}, \mathbb{C})$ where $S$ is the injective quasinilpotent weighted right shift (Example 3.10, lines 428–430), $W$ satisfies property $(E_A)$, $\mathrm{Acc}(\mathfrak{S}_a(W)) = \emptyset \subseteq \mathfrak{S}_{uf}(W)$, and $W^n \neq 0$ for all $n \in \mathbb{N}$, yet $\mathfrak{S}_{uf}(W) = \{0, 1\}$ while $\mathfrak{S}_{ubf}(W) \cup \mathrm{Acc}(\mathfrak{S}_{uf}(W)) = \{0\}$ ($1 \notin \mathfrak{S}_{ubf}(W)$ because $(I - W)(\mathbb{X}) = \{0\} \times \ell^2(\mathbb{N}, \mathbb{C})$ is closed and $(I - W)|_{\{0\} \times \ell^2}$ is invertible).
- **Lean counterexamples**: `Papers.arxiv_2402_10170.counterexample_bFredholm_union_zero_l2` and `Papers.arxiv_2402_10170.counterexample_bFredholm_union_one_prodMap` in [`SpectralExamples.lean`](Papers/arxiv_2402_10170/SpectralExamples.lean).
- **Amended statements**: [`PropertyEA.lean`](Papers/arxiv_2402_10170/PropertyEA.lean) establishes:
  - the unconditional decomposition $\mathfrak{S}_{uf}(T) = \mathfrak{S}_{ubf}(T) \cup \mathrm{Acc}(\mathfrak{S}_{uf}(T)) \cup \{\mu \in \mathrm{iso}(\mathfrak{S}_{uf}(T)) : \alpha(\mu I - T) = \infty\}$ (`upperSemiFredholmSpectrum_eq_bFredholm_union_derivedSet_union_isolated_nullity_top`) and the necessary-and-sufficient criterion `upperSemiFredholmSpectrum_eq_upperSemiBFredholmSpectrum_union_derivedSet_iff`;
  - the exact B-Weyl decompositions under property $(E_A)$ (`upperSemiFredholmSpectrum_eq_bWeyl_union_derived_union_iso_of_hasPropertyEA`) and under $\mathrm{Acc}(\mathfrak{S}_a(T)) \subseteq \mathfrak{S}_{uf}(T)$ (`upperSemiFredholmSpectrum_eq_bWeyl_union_derived_union_iso_of_derived_subset`); and
  - the sharp finite-nullity identities `upperSemiWeylSpectrum_eq_bFredholm_union_derivedSet_of_hasPropertyEA` and `upperSemiWeylSpectrum_eq_bFredholm_union_derivedSet_of_derivedSet_subset` when $\alpha(\mu I - T) < \infty$ on $\mathrm{iso}(\mathfrak{S}_{uf}(T))$ (jointly witnessed with nonempty $\mathrm{iso}(\mathfrak{S}_{uf}(P)) = \{0\}$ on `harmonicLeftShift` by `nonempty_isolatedPoints_and_finite_nullity_harmonicLeftShift`).

## Source & Attribution

- **Title**: *The property $(E_A)$ and local spectral theory*
- **Author(s)**: Elvis Aponte, Lourival Lima, José Sanabria
- **Copyright**: Copyright © 2024 Elvis Aponte, Lourival Lima, José Sanabria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10170 (`arXiv:2402.10170v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every theorem, proposition, lemma, corollary, remark, concrete operator example, and Section 5 contrapositive in `arXiv:2402.10170v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound` only, with zero additional axioms or conditional conjecture hypotheses). All paper-specific definitions, lemmas, and theorems reside in `namespace Papers.arxiv_2402_10170` on bounded linear operators `X →L[ℂ] X` over general complex Banach spaces `X` (and on `lp (fun _ : ℕ ↦ ℂ) p` / `lp (fun _ : ℕ ↦ ℂ) 2` for the sequence-space examples).

Two statement discrepancies in `arXiv:2402.10170v1` — concerning the formula for $\rho_{uf}(\mathbb{T})$ in Section 3 relative to Theorem 4.1 / Corollary 4.2, and isolated points of infinite nullity in Theorem 4.7 / Corollary 4.8 — are documented alongside compiling counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Overview & Section Mapping

| Source section (`arXiv:2402.10170v1`) | Lean module | Main mathematical content |
|:--- |:--- |:--- |
| Section 2 (lines 244–260) | [`Preliminaries.lean`](Papers/arxiv_2402_10170/Preliminaries.lean) | Isolated/accumulation points (`isolatedPoints`, `derivedSet`), shift sign symmetries, Banach lower semi-Fredholm/semi-Weyl operators, upper/lower semi-Browder operators, left Drazin invertibility, $B$-Fredholm and $B$-Weyl operators, power-range restrictions, Grabiner–Berkani punctured-disc stability |
| Section 2 (lines 261–280) | [`SpectraAndDuality.lean`](Papers/arxiv_2402_10170/SpectraAndDuality.lean) | Surjective, Banach lower semi-Fredholm/semi-Weyl, upper semi-Browder, left Drazin, and upper semi $B$-Fredholm/$B$-Weyl spectra, bounded-below characterization of $\mathfrak{S}_a(T)$, spectral inclusions, B-Fredholm infinite-nullity decompositions, Banach transpose (`dualOp`) duality on `StrongDual ℂ X` |
| Section 2 (lines 281–293, Remark 2.1) & Section 3 (line 346) | [`SVEP.lean`](Papers/arxiv_2402_10170/SVEP.lean) | Single-valued extension property (`HasSVEPAt`, `HasSVEP`), Finch's finite-ascent theorem, non-clustering of $\mathfrak{S}_a(T)$, localized $\Phi_+(X)$ SVEP equivalences, component constancy of SVEP on $\mathbb{C} \setminus \mathfrak{S}_{uf}(T)$ |
| Section 3, Example 3.4 & Section 4, Example 4.11 | [`BetaProduct.lean`](Papers/arxiv_2402_10170/BetaProduct.lean), [`CesaroOperator.lean`](Papers/arxiv_2402_10170/CesaroOperator.lean), [`CesaroSpectrum.lean`](Papers/arxiv_2402_10170/CesaroSpectrum.lean) | Boundedness of the discrete Cesàro operator $C_p$ on $\ell^p(\mathbb{N}, \mathbb{C})$ ($1 < p < \infty$), Beta-product asymptotics, Rhoades–Neumann theorem $\sigma(C_p) = \Gamma_q$, González interior Fredholm index $-1$ theorem, $\sigma_a(C_p) = \sigma_{uf}(C_p) = \sigma_{uw}(C_p) = \partial \Gamma_q$ |
| Sections 3–4 concrete operator models | [`ShiftExamples.lean`](Papers/arxiv_2402_10170/ShiftExamples.lean) | Unilateral shifts `leftShift` and `rightShift` on $\ell^2(\mathbb{N}, \mathbb{C})$, Banach-dual intertwining `l2StrongDualEquiv`, `tailProj` (Example 3.1), zero and identity operators on infinite-dimensional spaces (Examples 3.2, 4.11), $I \oplus S$ and `weightedRightShift` (Example 3.10), `shiftDirectSum` (Example 4.3), finite-rank-power and algebraic operators (Example 4.6), `harmonicLeftShift` (Example 4.11) |
| Sections 3, 4, and 5 | [`PropertyEA.lean`](Papers/arxiv_2402_10170/PropertyEA.lean) | Spectral differences (`deltaUF`, `capDeltaUF`, `deltaUBF`, `capDeltaUBF`, `capDeltaUW`, `piA00`, `sigmaDiffUpperSemiFredholm`, `upperSemiFredholmResolvent`), `HasPropertyEA`, `HasPropertyGEA`, `HasPropertyBZ`, Theorem 3.5, Corollary 3.7, Lemma 3.8, Theorem 3.9, interior characterization of $(bz)$, Theorem 4.1, Corollary 4.2, Theorem 4.4, Corollary 4.5(i)–(iv), amended Theorem 4.7 & Corollary 4.8, Theorem 4.9, Corollary 4.10, Section 5 conclusions (i)–(vii) |
| Sections 3–4 example verifications & counterexamples | [`SpectralExamples.lean`](Papers/arxiv_2402_10170/SpectralExamples.lean) | Direct verifications of `HasPropertyEA`, `HasPropertyGEA`, `HasPropertyBZ`, and `HasSVEP` across all concrete examples, Banach-dual asymmetry for `dualOp leftShift` and `dualOp rightShift`, compiling counterexamples for Theorem 4.1 (literal $\rho_{uf}$) and Theorem 4.7 / Corollary 4.8, and intended-domain non-vacuity witnesses |
