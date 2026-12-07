# Formalization of `arXiv:2406.16417v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Florian Schager and Michael Wallner, *A Bijection Between Stacked Directed Polyominoes and Motzkin Paths with Catastrophes* (`arXiv_v2.tex`, `arXiv:2406.16417v2`).

All theorems, definitions, bijections, generating function identities, and asymptotic bounds in this formalization are proved completely without `sorry` and strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproven conjecture hypotheses. Eight statement and formula discrepancies found in `arXiv_v2.tex` (`cor:motzkin_meanders`, `thm:width`, Theorem 19, Theorem 20, `lem:cum_size`, and `lem:no-SE`) are shown not to hold as stated by compiling Lean counterexamples and formalized in their sharp amended forms; see `## Formalization Notes`.

## Formalization Notes

The notes below record verified statement and formula discrepancies found in `arXiv_v2.tex` (`arXiv:2406.16417v2`), together with compiling Lean 4 counterexample theorems and amended statements inside `namespace Papers.arxiv_2406_16417`.

### 1. Corollary 6 (`cor:motzkin_meanders`, `arXiv_v2.tex` lines 185, 206): Bivariate Meander Numerator

- **Compiled source formula**:
  $$M_{\mathcal{M}}(z, u) = \frac{2z(u + 1) - 1 + \sqrt{1 - 2z - 3z^2}}{2z\left(u - z(u^2 + u + 1)\right)}.$$
- **Formalization note**: Expanding the numerator $2z(u + 1) - 1 + \sqrt{1 - 2z - 3z^2}$ at $u = 1$ yields $4z - 1 + \sqrt{1 - 2z - 3z^2} = 3z - 2z^2 - \cdots$, which gives $[z^1] (2z(1 - 3z)M_{\mathcal{M}}(z, 1)) = 3$ instead of $2$ (note $[z^0] M_{\mathcal{M}}(z, 1) = 1$, so $[z^1] (2z(1-3z)M_{\mathcal{M}}(z,1)) = 2$). The numerator should be $2zu + z - 1 + \sqrt{1 - 2z - 3z^2}$, whose specialization at $u = 1$ gives $3z - 1 + \sqrt{1 - 2z - 3z^2}$ and reproduces the paper's subsequent expression at line 189.
- **Disproof declarations** (`MotzkinGeneratingFunctions.lean`): `cor_motzkin_meanders_total_literal_false`, `cor_motzkin_meanders_bivar_literal_false`, `cor_motzkin_meanders_bivar_literal_false_rat`.
- **Repaired declarations** (`MotzkinGeneratingFunctions.lean`): `cor_motzkin_meanders_bivar_eq`, `meanderRatFunc_motzkinStepSet_posSqrt`.

### 2. Corollary 6 (`cor:motzkin_meanders`, `arXiv_v2.tex` line 190): Series Expansion Exponent

- **Compiled source formula**:
  $$M_{\mathcal{M}}(z, 1) = 1 + 2z + 5z^2 + 13z^3 + 35z^3 + 96z^5 + 267z^6 + 750z^7 + \mathcal{O}(z^8).$$
- **Formalization note**: The fourth-order term is printed as $35z^3$ rather than $35z^4$, making the literal $z^3$ coefficient $13 + 35 = 48 \neq 13$ and the literal $z^4$ coefficient $0 \neq 35$.
- **Disproof declaration** (`MotzkinGeneratingFunctions.lean`): `cor_motzkin_meanders_poly_literal_false`.
- **Repaired declaration** (`MotzkinGeneratingFunctions.lean`): `meanderTotalSeries_motzkin_initial_coeffs`.

### 3. Corollary 6 (`cor:motzkin_meanders`, `arXiv_v2.tex` line 198): Motzkin Kernel Equation

- **Compiled source formula**:
  $$1 - z(1 + u + u^2) = 0.$$
- **Formalization note**: For the Motzkin step set $\mathcal{M} = \{-1, 0, 1\}$, $P(u) = u^{-1} + 1 + u$, so clearing denominators in $1 - z P(u) = 0$ gives $u - z(1 + u + u^2) = 0$, rather than $1 - z(1 + u + u^2) = 0$. For the small root $u_1(z) = z M(z)$, the expression $1 - z(1 + u_1(z) + u_1(z)^2)$ has constant coefficient $1 \neq 0$.
- **Disproof declaration** (`MotzkinGeneratingFunctions.lean`): `cor_motzkin_meanders_kernel_literal_false`.
- **Repaired declarations** (`MotzkinGeneratingFunctions.lean`): `motzkinSmallBranch_quadratic_eq`, `motzkinSmallBranch_kernel_eq`, `kernelPowerSeries_motzkinStepSet`.

### 4. Theorem 15 (`thm:width`, `arXiv_v2.tex` line 352): Unnormalized Width Limit vs. Normalized Bounds

- **Compiled source statement**:
  $$\lim_{n \to \infty} \mathbb{E}[W_n] \in \left[\frac{9}{28n}, \frac{6n}{7}\right].$$
- **Formalization note**: As shown in Section 4 (lines 626–636), the asymptotic bounds apply to the *normalized* expected width $\mathbb{E}[W_n] / n$, yielding $\frac{9}{28} \le \liminf_{n\to\infty} \frac{\mathbb{E}[W_n]}{n} \le \limsup_{n\to\infty} \frac{\mathbb{E}[W_n]}{n} \le \frac{6}{7}$. Literally, $\mathbb{E}[W_n] \to +\infty$ as $n \to \infty$ (so $\mathbb{E}[W_n]$ has no finite real limit), the lower endpoint $\frac{9}{28n} \to 0$ rather than growing as $\frac{9}{28}n$, and at finite $n = 1$ the unique stacked pyramid has width $1$, so $\mathbb{E}[W_1] = 1 > \frac{6}{7}$.
- **Disproof declarations** (`WidthBounds.lean`): `thm_width_literal_limit_false`, `thm_width_finite_one_false`, `thm_width_finite_one_scaled_false`.
- **Repaired declarations** (`WidthBounds.lean`): `thm_width_eventually_between`, `thm_width_subseq_limit_mem`, `le_liminf_expectedStackedWidth_div_nat`, `limsup_expectedStackedWidth_div_nat_le`, `tendsto_expectedStackedWidth_atTop`.

### 5. Theorem 19 (`arXiv_v2.tex` line 428): Univariate Stacked Animal Generating Function $S(z)$

- **Compiled source formula**:
  $$S(z) = \frac{(1 - z)(1 - 3z) - (1 - 4z)\sqrt{(1 - 3z)(1 + z)}}{2z(2 - 7z)}.$$
- **Formalization note**: Clearing denominators gives $2z(2 - 7z)S(z)$, whose $[z^1]$ coefficient is $0$ (since $S(0) = 0$), whereas $(1 - z)(1 - 3z) - (1 - 4z)\sqrt{1 - 2z - 3z^2}$ has $[z^1]$ coefficient $-4 - (-1 - 4) = 1 \neq 0$. The first factor in the numerator should be $(1 - 2z)(1 - 3z)$.
- **Disproof declarations** (`AnimalGeneratingFunctions.lean`): `thm_gf_stacked_literal_false`, `thm_gf_stacked_literal_false_real`.
- **Repaired declaration** (`AnimalGeneratingFunctions.lean`): `two_mul_X_mul_two_sub_seven_X_mul_stackedPyramidSeries`.

### 6. Theorem 20 (`arXiv_v2.tex` line 464): Final Generating-Function Identity

- **Compiled source formula**:
  $$S(z, 1, 1) = \frac{z E_{\mathcal{M}}(z)}{1 - z M_{\mathcal{M}}(z)} = z M_{\mathcal{M}}(z).$$
- **Formalization note**: The intermediate ratio $\frac{z E_{\mathcal{M}}(z)}{1 - z M_{\mathcal{M}}(z)}$ equals $z D(z) E_{\mathcal{M}}(z) = z E_{\mathrm{cat}}(z)$ (confirming Theorem 20 for Motzkin excursions with catastrophes), not $z M_{\mathcal{M}}(z)$. At $z^3$, $[z^3] S(z) = 6 \neq 5 = [z^3] (z M_{\mathcal{M}}(z))$. (Relatedly, lines 454 and 464 print $Q_s(z)$ in place of $Q(z)$, and line 433 refers to "Motzkin paths with catastrophes" for Motzkin excursions with catastrophes.)
- **Disproof declarations** (`AnimalGeneratingFunctions.lean`): `stackedPyramidSeries_eq_X_mul_meanderTotalSeries_false`, `stackedPyramidSeries_nat_ne_X_mul_meanderTotalSeries`.
- **Repaired declarations** (`AnimalGeneratingFunctions.lean`): `one_sub_X_mul_meanderTotalSeries_mul_stackedPyramidSeries`, `stackedPyramidSeries_eq_X_mul_catExcursionSeries`, `stackedAnimalSeries_eq_X_mul_catExcursionSeries`, `card_stackedPyramid_succ_eq_card_motzkinCatExcursion`.

### 7. Lemma 23 (`lem:cum_size`, `arXiv_v2.tex` lines 583, 590, 597): Cumulative Catastrophe Size Limit and $D(z)$

- **Compiled source statements**:
  1. Statement (L583) and proof conclusion (L597): $\lim_{n \to \infty} \mathbb{E}[S_n] = \frac{3}{14}n$ and $\mathbb{E}[S_n] = \frac{3}{14}n$.
  2. Proof (L590): $D(z) = \frac{1}{1 - z \cdot M(z, 1)} = \frac{1 - u_1(z)}{1 - z \cdot P(1)}$.
- **Formalization notes**:
  1. $\mathbb{E}[S_n] \to +\infty$ and admits no finite limit as $n \to \infty$, and for $n = 1$ we have $\mathbb{E}[S_1] = 0 \neq \frac{3}{14}$. The normalized ratio satisfies $\lim_{n\to\infty} \mathbb{E}[S_n]/n = \frac{3}{14}$ ($\mathbb{E}[S_n] \sim \frac{3}{14}n$).
  2. For $P(1) = 3$, $\frac{1 - u_1(z)}{1 - 3z}$ equals the meander series $M_{\mathcal{M}}(z, 1)$ rather than $D(z)$; indeed $[z^1] D(z) = 1 \neq 2 = [z^1] M_{\mathcal{M}}(z, 1)$. The cleared formula for $D(z)$ is $(1 + (u_1(z) - 4)z)D(z) = 1 - 3z$.
- **Disproof declarations**: `lem_cum_size_literal_limit_false`, `lem_cum_size_exact_eq_false` (`ParameterAsymptotics.lean`); `lem_cum_size_catEndSeries_literal_false` (`MotzkinGeneratingFunctions.lean`).
- **Amended declarations**: `tendsto_expectedCumCatSize_div_nat`, `isEquivalent_expectedCumCatSize` (`ParameterAsymptotics.lean`); `one_add_u₁_sub_four_mul_X_mul_catEndSeries` (`MotzkinGeneratingFunctions.lean`).

### 8. Lemma 24 (`lem:no-SE`, `arXiv_v2.tex` lines 604, 605, 612, 617): $\mathbf{SE}$-Step Expectation and Bivariate Generating Function

- **Compiled source statements**:
  1. Statement (L604–605): defines $X_n$ on "a Motzkin excursion of length $n$" (omitting "with catastrophes") and writes $\mathbb{E}[X_n] \xrightarrow{n \to \infty} \frac{n}{7}$.
  2. Proof (L612): writes $E_{\mathcal{M}}(z, x) = \frac{u_1(z, x)(-1 + u_1(z, x))}{z(-1 + (x - u_1(z, x) + 3)z)x}$.
  3. Proof (L617): writes $\mathbb{E}[X_n] = [z^n] \left(\frac{\frac{\partial}{\partial x} E_{\mathcal{M}}(z, 1)}{E_{\mathcal{M}}(z, 1)}\right)$.
- **Formalization notes**:
  1. For classical Motzkin excursions *without* catastrophes, $\mathbb{E}[X_n]/n \ge \frac{1}{4} > \frac{1}{7}$ for all $n \ge 2$ and $\mathbb{E}[X_n] \to +\infty$, so neither $\mathbb{E}[X_n]/n \to \frac{1}{7}$ nor a finite limit holds without catastrophes. On Motzkin excursions *with catastrophes*, $\mathbb{E}[X_n] \to +\infty$ and $\mathbb{E}[X_n]/n \to \frac{1}{7}$ ($\mathbb{E}[X_n] \sim \frac{n}{7}$).
  2. The numerator factor in $E_{\mathcal{M}}(z, x)$ should be $(-1 + (x + 2)z)$ rather than $(-1 + u_1(z, x))$, which already fails at $[z^2]$ in the cleared equation.
  3. The expectation is the ratio of coefficients $\frac{[z^n] \partial_x E_{\mathcal{M}}(z, 1)}{[z^n] E_{\mathcal{M}}(z, 1)}$, not $[z^n]$ of the power-series quotient $\partial_x E_{\mathcal{M}}(z, 1) / E_{\mathcal{M}}(z, 1)$; at $n = 2$, the latter equals $1 \neq \frac{1}{6} = \mathbb{E}[X_2]$.
- **Disproof declarations**: `lem_no_se_without_cat_not_tendsto_one_seventh`, `lem_no_se_without_cat_literal_limit_false`, `lem_no_se_literal_limit_false`, `lem_no_se_bivar_literal_false` (`ParameterAsymptotics.lean`); `lem_no_se_literal_expectation_false` (`MotzkinGeneratingFunctions.lean`).
- **Amended declarations**: `catExcursionSeBivarSeries_cleared_eq`, `isEquivalent_coeff_catSeSumSeries`, `tendsto_expectedCatSeSteps_div_nat`, `isEquivalent_expectedCatSeSteps` (`ParameterAsymptotics.lean`).

## Source & Attribution

- **Title**: *A Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative Catastrophes* (manuscript `arXiv_v2.tex` title: *A Bijection Between Stacked Directed Polyominoes and Motzkin Paths with Catastrophes*)
- **Author(s)**: Florian Schager, Michael Wallner
- **Copyright**: Copyright © 2024 Florian Schager, Michael Wallner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16417 (`arXiv:2406.16417v2`); DOI: https://doi.org/10.4204/EPTCS.403.34; EPTCS 403, 2024, pp. 169-176
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Modeling Notes

- **Canonical carriers**: Square lattice polyominoes reuse `Combinatorics.Grid.IsPolyomino` (`PaperLib.Combinatorics.Grid.Polyomino`); Motzkin paths reuse `Combinatorics.MotzkinPath` (`PaperLib.Combinatorics.LatticePath.Motzkin`) and `Nat.motzkin` / `PowerSeries.motzkinSeries` / `PowerSeries.motzkinDiscriminant` (`PaperLib.Combinatorics.Enumerative.Motzkin`); formal square roots use `PowerSeries.posSqrt` (`PaperLib.RingTheory.PowerSeries.Sqrt`); Puiseux-field kernel roots use `TauCeti.puiseuxField` (`TauCeti.RingTheory.LaurentSeries.Puiseux`); analyticity and singularity transfer use `PowerSeries.OnOpenDisc` (`TauCeti.RingTheory.PowerSeries.OpenDisc`) and `PowerSeries.isEquivalent_of_eq_choose_mul_inv_pow_add_coeff_real` (`PaperLib.Combinatorics.Analytic.SingularityTransfer`).
- **Simple step sets**: In Section 1.2 (Definition 4 and Theorem 5) and Section 2 (Theorem 16), `arXiv_v2.tex` defines a simple step set $\mathcal{S} \subseteq \mathbb{Z}$ with characteristic polynomial $P(u) = \sum_{s \in \mathcal{S}} u^s$ (unit step weights $p_s = 1$). Accordingly, the formalized `gf_meanders_excursions` and `gf_catastrophes` take `S : Finset ℤ` with $p_{-c} = p_d = 1$.
- **Direct asymptotic proof for `lem:cum_size`**: Rather than appealing to an external central limit theorem for $(S_n - \mu n)/(\sigma\sqrt{n}) \to \mathcal{N}(0, 1)$, Lemma 23 (`tendsto_expectedCumCatSize_div_nat`) is proved directly from the rational equation for `cumCatSizeSeries` and double-pole singularity transfer on `OnOpenDisc (1 / 3)`.
- **Cited minimal-dimer asymptotic**: In the proof of Theorem 15 (`arXiv_v2.tex` line 631), the paper cites Bousquet-Mélou and Rechnitzer (*LatticeAnimals*, Proposition 2) for the asymptotic expected number of minimal dimers $\mathbb{E}[K_n] \sim \frac{3}{28} n$. That cited result is proved from first principles here (`tendsto_expectedMinimalDimers_div_nat` in `AnimalGeneratingFunctions.lean`).
- **Figures**: The image assets referenced in `arXiv_v2.tex` (`images/...`) are not included in the source archive; every mathematical definition and proof in `arXiv_v2.tex` is fully specified in text and formalized faithfully.

## Module Map

All declarations reside strictly inside `namespace Papers.arxiv_2406_16417`.

| Module | Contents |
|:--- |:--- |
| [DimerHeaps.lean](Papers/arxiv_2406_16417/DimerHeaps.lean) | Lattice/directed animals, heaps of dimers, strict pyramids/half-pyramids, Viennot's bijection |
| [LatticePaths.lean](Papers/arxiv_2406_16417/LatticePaths.lean) | Simple directed walks, bridges, meanders, excursions, `Combinatorics.MotzkinPath` bridge |
| [CatastrophePaths.lean](Papers/arxiv_2406_16417/CatastrophePaths.lean) | Lattice paths with alternative catastrophes, arch decompositions, formal GF identities |
| [HeapSplitting.lean](Papers/arxiv_2406_16417/HeapSplitting.lean) | Animal-to-heap mapping $V$, Cartier–Foata trace equivalence, upper-cone splitting |
| [ConeSplitting.lean](Papers/arxiv_2406_16417/ConeSplitting.lean) | Singleton upper-cone splitting and `dropOnTop` gluing invariants |
| [StackedAnimals.lean](Papers/arxiv_2406_16417/StackedAnimals.lean) | Inverse $\overline{V}$, multi-directed animals, stacked pyramids, stacked animals, recursive decomposition |
| [HalfPyramidBijection.lean](Papers/arxiv_2406_16417/HalfPyramidBijection.lean) | Bijection `StrictHalfPyramid (n + 1) ≃ Excursion motzkinStepSet n` (`lemma:half_pyramids`) |
| [PyramidBijections.lean](Papers/arxiv_2406_16417/PyramidBijections.lean) | Bijection `StrictPyramid (n + 1) ≃ {w // w.HasOnlyHorizCat}` (`lemma:pyramids`) |
| [PolarSingularity.lean](Papers/arxiv_2406_16417/PolarSingularity.lean) | `OnOpenDisc (1 / 3)` analyticity of Motzkin series and simple/double-pole singularity transfer |
| [KernelGeneratingFunctions.lean](Papers/arxiv_2406_16417/KernelGeneratingFunctions.lean) | Puiseux-field kernel method for meanders, excursions, and catastrophes (`thm:gf_meanders_excursions`, `thm:gf_catastrophes`) |
| [ParameterAsymptotics.lean](Papers/arxiv_2406_16417/ParameterAsymptotics.lean) | Cumulative catastrophe size (`lem:cum_size`), `SE`-step bivariate GF & asymptotics (`lem:no-SE`), formalization notes |
| [MotzkinGeneratingFunctions.lean](Papers/arxiv_2406_16417/MotzkinGeneratingFunctions.lean) | Explicit Motzkin meander/excursion/catastrophe formulas (`cor:motzkin_meanders`, `cor:motzkin_excursions`, `ex:motzkin_excursions`), formalization notes |
| [StackedBijection.lean](Papers/arxiv_2406_16417/StackedBijection.lean) | Inductive shift/split equivalences for the main bijection and parameter transport |
| [StackedBijectionMain.lean](Papers/arxiv_2406_16417/StackedBijectionMain.lean) | Main bijection `thm:bijection` and pointwise width bounds |
| [AnimalGeneratingFunctions.lean](Papers/arxiv_2406_16417/AnimalGeneratingFunctions.lean) | Generating functions for directed animals (`thm:gf_directed_animals`), stacked animals (Theorems 19–20), minimal-dimer limit, formalization notes |
| [WidthBounds.lean](Papers/arxiv_2406_16417/WidthBounds.lean) | Normalized expected width bounds `[9 / 28, 6 / 7]` (`thm:width`) and formalization notes |

## Source-to-Lean Correspondence

| Source item (`arXiv_v2.tex`) | Lean declaration(s) | Status / notes |
|:--- |:--- |:--- |
| Definition 1 (`def:lattice_animals`, L77) | `IsLatticeAnimal`, `FixedLatticeAnimal`, `AnimalTranslateEquiv`, `normalizeAnimal` (`DimerHeaps.lean`) | Exact on `Combinatorics.Grid.IsPolyomino` |
| Definition 2 (`def:directed_animal`, L85) | `IsDirectedAnimal`, `RootedDirectedAnimal`, `DirectedAnimalClass`, `directedAnimalClassEquiv` (`DimerHeaps.lean`) | Exact |
| Definition 3 (Heaps of dimers, L94) | `IsDimerHeap`, `IsStrictHeap`, `IsConnectedHeap`, `minimalDimers`, `heapWidth`, `IsPyramid`, `IsHalfPyramid`, `leftWidth`, `rightWidth` (`DimerHeaps.lean`) | Exact |
| Definition 4 (Lattice paths, L147) | `LatticeWalk`, `LatticeWalk.IsBridge`, `LatticeWalk.IsMeander`, `LatticeWalk.IsExcursion`, `MeanderAt`, `Meander`, `Excursion`, `motzkinStepSet`, `motzkinMeanderEquiv`, `motzkinExcursionEquiv` (`LatticePaths.lean`) | Exact |
| Theorem 5 (`thm:gf_meanders_excursions`, L167) | `gf_meanders_excursions`, `gf_meanders_excursions_complex`, `meanderRatFunc` (`KernelGeneratingFunctions.lean`) | Exact (`S : Finset ℤ` unweighted) |
| Corollary 6 (`cor:motzkin_meanders`, L182) | `cor_motzkin_meanders_bivar_eq`, `meanderRatFunc_motzkinStepSet_posSqrt`, `cor_motzkin_meanders_total_eq`, `meanderTotalSeries_motzkin_initial_coeffs` (`MotzkinGeneratingFunctions.lean`) | Repaired; 3 formalization notes disproved in `## Formalization Notes` |
| Corollary 7 (`cor:motzkin_excursions`, L214) | `cor_motzkin_excursions_eq`, `puiseuxOfPowerSeries_excursionSeries_motzkin`, `excursionSeries_motzkin_initial_coeffs` (`MotzkinGeneratingFunctions.lean`) | Exact (`Nat.motzkin` / OEIS A001006) |
| Definition 8 (`def:catastrophe`, L226) | `CatStep`, `CatStep.nextAlt?`, `CatMeander`, `CatExcursion`, `MotzkinCatExcursion` (`CatastrophePaths.lean`) | Exact |
| Definition 9 & Remark 10 (`remark:bijection`, L251) | `directedAnimalToPyramid`, `directedAnimalPyramidEquiv` (`DimerHeaps.lean`) | Exact |
| Definition 11 (Animal-to-heap $V$, L279) | `animalToHeapRaw`, `animalToHeap`, `animalToHeapRaw_eq_directedAnimalToPyramid` (`HeapSplitting.lean`) | Exact |
| Definition 12 (`def:multi_directed_animals`, L297) | `MultiDirectedHeap`, `MultiDirectedAnimal`, `multiDirectedHeapEquiv` (`StackedAnimals.lean`) | Exact |
| Definition 13 (`def:stacked_directed_animals`, L321) | `StackedPyramid`, `StackedDirectedAnimal`, `stackedDirectedAnimalEquivStackedPyramid`, `stackedRightWidth`, `stackedPyramidDecompEquiv` (`StackedAnimals.lean`) | Exact |
| Theorem 14 (`thm:bijection`, L339, L547) | `motzkinCatExcursionEquivStackedAnimal`, `motzkinCatExcursionEquivStackedPyramid`, `stackedPyramidEquivMotzkinCatExcursion`, `card_stackedDirectedAnimal_eq_card_motzkinCatExcursion` (`StackedBijectionMain.lean`) | Exact |
| Theorem 15 (`thm:width`, L350, L626) | `thm_width_eventually_between`, `thm_width_subseq_limit_mem`, `le_liminf_expectedStackedWidth_div_nat`, `limsup_expectedStackedWidth_div_nat_le`, `tendsto_expectedStackedWidth_atTop` (`WidthBounds.lean`) | Repaired (normalized `E[W_n]/n`); literal L352 disproved in `## Formalization Notes` |
| Theorem 16 (`thm:gf_catastrophes`, L372) | `gf_catastrophes`, `gf_catastrophes_complex`, `catMeanderRatFunc` (`KernelGeneratingFunctions.lean`); `catEndSeries`, `singleCatEndSeries` (`CatastrophePaths.lean`) | Exact |
| Corollary 17 (`ex:motzkin_excursions`, L391) | `ex_motzkin_excursions_u₁_eq`, `two_sub_seven_mul_X_mul_catExcursionSeries`, `ex_motzkin_excursions_radical_eq`, `catExcursionSeries_motzkin_initial_coeffs` (`MotzkinGeneratingFunctions.lean`) | Exact (OEIS A059712) |
| Theorem 18 (`thm:gf_directed_animals`, L405) | `two_mul_X_mul_halfPyramidSeries`, `one_sub_u_halfPyramid_mul_pyramidRightWidthBivarSeries`, `thm_gf_directed_animals_pyramidTotal_sq`, `one_sub_three_X_mul_two_mul_pyramidTotal_add_one` (`AnimalGeneratingFunctions.lean`) | Exact |
| Theorem 19 (Stacked animal GFs, L420) | `one_sub_t_pyramidTotal_sq_mul_stackedPyramidTrivarSeries`, `cleared_stackedPyramidTrivarSeries_eq`, `stackedPyramidMinDimersBivarSeries_eq`, `two_mul_X_mul_two_sub_seven_X_mul_stackedPyramidSeries` (`AnimalGeneratingFunctions.lean`) | Univariate `S(z)` repaired; L428 disproved in `## Formalization Notes` |
| Theorem 20 (Equality of GFs, L432) | `stackedPyramidSeries_eq_X_mul_catExcursionSeries`, `stackedAnimalSeries_eq_X_mul_catExcursionSeries`, `card_stackedPyramid_succ_eq_card_motzkinCatExcursion`, `one_sub_X_mul_meanderTotalSeries_mul_stackedPyramidSeries` (`AnimalGeneratingFunctions.lean`) | Repaired proof; L464 equality disproved in `## Formalization Notes` |
| Lemma 21 (`lemma:half_pyramids`, L499) | `strictHalfPyramidEquivMotzkinExcursion`, `strictHalfPyramidMotzkinPathEquiv`, `heapWidth_add_seStepCount_halfPyramid_le` (`HalfPyramidBijection.lean`) | Exact |
| Lemma 22 (`lemma:pyramids`, L525) | `strictPyramidEquivHorizCatExcursion`, `horizCatCount_strictPyramidEquivHorizCatExcursion`, `cumCatSize_strictPyramidEquivHorizCatExcursion`, `heapWidth_add_seStepCount_strictPyramid_le` (`PyramidBijections.lean`) | Exact |
| Lemma 23 (`lem:cum_size`, L580) | `tendsto_expectedCumCatSize_div_nat`, `isEquivalent_expectedCumCatSize`, `one_add_u₁_sub_four_mul_X_mul_catEndSeries` (`ParameterAsymptotics.lean`, `MotzkinGeneratingFunctions.lean`) | Repaired (`E[S_n]/n → 3/14`); L583/L590/L597 disproved in `## Formalization Notes` |
| Lemma 24 (`lem:no-SE`, L602) | `catExcursionSeBivarSeries_cleared_eq`, `isEquivalent_coeff_catSeSumSeries`, `tendsto_expectedCatSeSteps_div_nat`, `isEquivalent_expectedCatSeSteps` (`ParameterAsymptotics.lean`) | Repaired (with catastrophes, `E[X_n]/n → 1/7`); L604/L605/L612/L617 disproved in `## Formalization Notes` |
| Cited minimal-dimer limit (L631, [LatticeAnimals, Prop. 2]) | `one_sub_two_halfPyramid_sq_mul_stackedMinDimersSumSeries`, `isEquivalent_coeff_stackedMinDimersSumSeries`, `tendsto_expectedMinimalDimers_div_nat`, `isEquivalent_expectedMinimalDimers` (`AnimalGeneratingFunctions.lean`) | Proved from first principles under standard Lean axioms |
