# Monochromatic Polynomial Sumset Structures on $\mathbb{N}$: An Ultrafilter Proof

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sayan Goswami, *"Monochromatic Polynomial sumset structures on
$\mathbb{N}$: an ultrafilter proof"* (`arXiv:2404.08724`, submitted 2024-04-12).

## Formalization Notes

Source inspected: `main.tex` (`arXiv:2404.08724`, submitted
2024-04-12; Sayan Goswami, *"Monochromatic Polynomial sumset structures on $\mathbb{N}$: an
ultrafilter proof"*).

All counterexamples below are proved under standard Lean axioms on canonical `ℤ`, `Set ℤ`, and
`Ultrafilter ℤ` carriers in `Papers/arxiv_2404_08724/Counterexamples.lean`, and all repaired
statements and sharp characterizations are proved in `Papers/arxiv_2404_08724/MainTheorem.lean`.

---

### 1. Theorem `\ref{2}` (`main.tex:90-92`): Missing Hypothesis Excluding Functions Cofinitely Outside $\mathbb{N}$

#### Compiled Statement (`main.tex:90-92`)

> Let $f : \mathbb{Z} \to \mathbb{Z}$ be any function such that $f(\mathbb{N}) \setminus \mathbb{N}$
> is finite. Then for every finite partition of $\mathbb{N}$, there exists two infinite subsets
> $B, C \subseteq \mathbb{N}$ such that $f(B) + f(C) = \{f(b) + f(c) : b \in B, c \in C\}$ is
> monochromatic.

#### Note

Under both standard conventions $\mathbb{N} = \{1, 2, \dots\}$ (`posNat`) and
$\mathbb{N} = \{0, 1, 2, \dots\}$ (`natSet`), the hypothesis that $f(\mathbb{N}) \setminus \mathbb{N}$
is finite holds automatically whenever $f(\mathbb{N})$ is finite (in particular for constant or
eventually negative functions). For example:

- Setting $f(n) = -1$ for all $n \in \mathbb{Z}$ gives
  $f(\mathbb{N}) \setminus \mathbb{N} = \{-1\}$, which is finite (`constNegOne_sdiff_posNat_finite`,
  `constNegOne_sdiff_natSet_finite`), yet for any nonempty subsets $B, C \subseteq \mathbb{N}$ one
  has $f(B) + f(C) = \{-2\} \not\subseteq \mathbb{N}$, so $f(B) + f(C)$ cannot be contained in any
  cell of a partition of $\mathbb{N}$ (`not_isPartitionRegularImageSumset_posNat_constNegOne`,
  `not_isPartitionRegularImageSumset_natSet_constNegOne`).
- Even requiring $f(\mathbb{N}) \cap \mathbb{N} \neq \emptyset$ in addition to finiteness of
  $f(\mathbb{N}) \setminus \mathbb{N}$ is insufficient: for
  $f(n) = 1$ if $n = 1$ and $f(n) = -1$ otherwise on $\mathbb{N}^+$, both
  $f(\mathbb{N}^+) \setminus \mathbb{N}^+ = \{-1\}$ is finite and
  $f(\mathbb{N}^+) \cap \mathbb{N}^+ = \{1\}$ is nonempty
  (`oneOnOneElseNegOne_sdiff_posNat_finite`, `oneOnOneElseNegOne_inter_posNat_nonempty`), yet any
  infinite subsets $B, C \subseteq \mathbb{N}^+$ contain elements $b, c > 1$ with
  $f(b) + f(c) = -2 \notin \mathbb{N}^+$
  (`not_isPartitionRegularImageSumset_posNat_oneOnOneElseNegOne`).

#### Amended Statements (`MainTheorem.lean`)

1. **Infinite-image / finite-to-one repairs**: adding `(f '' posNat).Infinite`
   (`theorem2_of_image_infinite_of_sdiff_finite`) or finite-to-one on `posNat`
   (`theorem2_of_finiteToOne_of_sdiff_finite`) alongside `(f '' posNat \ posNat).Finite` yields
   infinite subsets $B, C \subseteq \mathbb{N}^+$ (with infinite images $f(B), f(C)$) whose image
   sumset $f(B) + f(C)$ is monochromatic. In particular, every polynomial $P \in \mathbb{Z}[X]$
   with positive leading coefficient and zero constant term satisfies these hypotheses, so Theorem
   `\ref{1}` (`lianXiao_polynomial_sumset_posNat`, `lianXiao_polynomial_sumset_pnat`,
   `lianXiao_polynomial_sumset_nat`) holds without change.
2. **Sharp necessary and sufficient condition**: for an arbitrary $f : \mathbb{Z} \to \mathbb{Z}$,
   every finite partition of $\mathbb{N}$ admits infinite subsets $B, C \subseteq \mathbb{N}$ with
   monochromatic $f(B) + f(C)$ if and only if $\{n \in \mathbb{N} \mid f(n) \in \mathbb{N}\}$ is
   infinite (`isPartitionRegularImageSumset_posNat_iff`, `isPartitionRegularImageSumset_natSet_iff`).

---

### 2. Section 2 Proof (`main.tex:117` and `main.tex:121-130`): Ultrafilter Pushforward Nonprincipality and Distinctness in Sequence Extraction

#### Compiled Proof Claims (`main.tex:117`, `main.tex:121-130`)

1. Line 117 claims: *"for every nonprinciple ultrafilter $p \in \beta\mathbb{N}$, we have
   $\tilde{f}(p) \in \beta\mathbb{N}$, and it is a nonprinciple ultrafilter in $\beta\mathbb{N}$."*
2. Lines 121--130 inductively choose $f(y_{N+1}) \in B \cap \bigcap_{i=1}^N (-f(x_i) + A)$ and
   $f(x_{N+1}) \in B \cap \bigcap_{i=1}^{N+1} (-f(y_i) + A)$ without explicitly excluding
   previously chosen values $\{f(x_1), \dots, f(x_N)\}$ and $\{f(y_1), \dots, f(y_N)\}$.

#### Note

1. If $f$ is not finite-to-one on $\mathbb{N}$, $\tilde{f}(p)$ need not be nonprincipal even when
   $f(\mathbb{N}) \setminus \mathbb{N} = \emptyset$: for $f(n) = 1$, $\tilde{f}(p) = \mathrm{pure}(1)$
   is principal for every ultrafilter $p$ (`not_isNonprincipal_map_constOne`). Moreover, even when
   $f(\mathbb{N}) \cap \mathbb{N}$ is infinite (e.g., $f(n) = n$ for even $n$ and $f(n) = -1$ for
   odd $n$), a nonprincipal ultrafilter $p$ supported on the odd positive integers satisfies
   $\tilde{f}(p) = \mathrm{pure}(-1)$, which is neither nonprincipal nor contains $\mathbb{N}$
   (`exists_nonprincipal_posNat_map_not_nonprincipal_and_notMem`).
2. In the inductive step (`main.tex:128`), without subtracting the finite sets of already chosen
   values (using nonprincipality of $\tilde{f}(p)$), a constant choice $x_n = x_1$, $y_n = y_1$
   satisfies conditions (1)--(2) of `main.tex:124-126` while producing singleton sets
   $B = \{x_1\}$ and $C = \{y_1\}$ rather than infinite subsets.

#### Repaired Proof Steps (`MainTheorem.lean`)

- Under finite-to-one on $S$, $\tilde{f}(p)$ is nonprincipal and contains $T$ for *every*
  nonprincipal $p$ with $S \in p$ (`isNonprincipal_map_of_finiteToOne`,
  `target_mem_map_of_sdiff_finite`). More generally, whenever $f(S) \cap T$ is infinite, passing
  to an infinite injective slice $S_0 \subseteq S$ yields a nonprincipal ultrafilter $p$ on which
  $\tilde{f}(p)$ is nonprincipal and contains both $f(S_0)$ and $T$
  (`exists_nonprincipal_map_mem_of_image_inter_infinite`).
- Using nonprincipality of $q = \tilde{f}(p)$, each inductive step intersects with the cofinite
  complement of previously selected image elements (`exists_injective_seqs_add_mem_of_mem_ultraAdd`),
  guaranteeing injective sequences and hence genuinely infinite sets $B, C$ and $f(B), f(C)$.

## Source & Attribution

- **Title**: *Monochromatic Polynomial sumset structures on $\mathbb{N}$: an ultrafilter proof*
- **Author(s)**: Sayan Goswami
- **Copyright**: Copyright © 2024 Sayan Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.08724 (`arXiv:2404.08724v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2404_08724/` live inside `namespace Papers.arxiv_2404_08724`
on canonical `Mathlib` and `PaperLib` carriers (`Ultrafilter`, `Ultrafilter.ultraAdd`,
`Polynomial ℤ`, and `Dynamics.upperNaturalDensity`):

- **Section 1.1 Preliminaries** (`StoneCechExtension.lean`): filter/ultrafilter partition
  regularity, nonprincipal ultrafilters (`Filter.cofinite`), Stone--Čech continuous extension
  (`Ultrafilter.map` = `Ultrafilter.extend (pure ∘ f)`), and subsemigroup closure of `posNat`
  ($\mathbb{N}^+$) and `natSet` ($\mathbb{N}_{\ge 0}$) under `Ultrafilter.ultraAdd`.
- **Section 2 Proof & Amended Theorem `\ref{2}`** (`MainTheorem.lean`): pushforward
  nonprincipality and target membership under finite-to-one or injective-slice hypotheses,
  inductive extraction of injective sumset sequences from $A \in \tilde{f}(p) + \tilde{f}(p)$,
  amended Theorem `\ref{2}` under finite-to-one (`theorem2_of_finiteToOne_of_sdiff_finite`) and
  infinite-image (`theorem2_of_image_infinite_of_sdiff_finite`) hypotheses, and the sharp
  necessary-and-sufficient characterization `{n ∈ S | f n ∈ S}.Infinite` on both `posNat` and
  `natSet` (`isPartitionRegularImageSumset_posNat_iff`, `isPartitionRegularImageSumset_natSet_iff`).
- **Section 1 Theorem `\ref{1}` (Lian--Xiao Polynomial Sumset Theorem)**
  (`PolynomialCorollary.lean`): proved directly as a corollary of the Section 2 ultrafilter theorem
  for all $P \in \mathbb{Z}[X]$ with positive leading coefficient and zero constant term
  (`lianXiao_polynomial_sumset_posNat`, `lianXiao_polynomial_sumset_pnat`,
  `lianXiao_polynomial_sumset_nat`).
- **Cited Section 1 Density Sumset Background** (`BackgroundDensity.lean`): the unlabelled
  introductory Moreira--Richter--Robertson sumset theorem (`main.tex:78-80`, *Ann. of Math.* (2)
  189(2), 605--652, 2019, Theorem 1.1) is formalized separately via
  `Combinatorics.moreira_richter_robertson_sumset` (`PaperLib.Combinatorics.Ramsey.MoreiraSumset`).
- **Formalization Notes & Counterexamples** (`Counterexamples.lean`, `## Formalization Notes`):
  compiling counterexamples explaining why the literal hypothesis
  $(f(\mathbb{N}) \setminus \mathbb{N})$ finite in Theorem `\ref{2}` and the unguarded pushforward
  nonprincipality claim in Section 2 require the repairs above.

## Section-to-Module Mapping

| Source section / item (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1, unlabelled theorem (lines 78--80, `\cite{M}`) | `Papers/arxiv_2404_08724/BackgroundDensity.lean` | `moreira_richter_robertson_sumset_intro`, `moreira_richter_robertson_sumset_intro_posNat`, `exists_mono_sumset_via_upperDensity` |
| Section 1, Theorem `\ref{1}` (lines 84--86, `\cite[Theorem 1.6]{LX}`) | `Papers/arxiv_2404_08724/PolynomialCorollary.lean` | `lianXiao_polynomial_sumset_posNat`, `lianXiao_polynomial_sumset_pnat`, `lianXiao_polynomial_sumset_nat` |
| Section 1, Theorem `\ref{2}` (lines 90--92) | `Papers/arxiv_2404_08724/MainTheorem.lean` | `theorem2_of_finiteToOne_of_sdiff_finite`, `theorem2_of_image_infinite_of_sdiff_finite`, `isPartitionRegularImageSumset_posNat_iff`, `isPartitionRegularImageSumset_natSet_iff` |
| Section 1.1, Preliminaries (lines 94--112) | `Papers/arxiv_2404_08724/StoneCechExtension.lean` | `IsNonprincipal`, `exists_nonprincipal_mem_of_infinite`, `exists_mem_of_eq_iUnion_finite`, `continuous_ultrafilterMap`, `ultrafilterMap_eq_extend_pure`, `posNat_mem_ultraAdd` |
| Section 2, Proof of Theorem `\ref{2}` (lines 114--134) | `Papers/arxiv_2404_08724/MainTheorem.lean` | `isNonprincipal_map_of_finiteToOne`, `target_mem_map_of_sdiff_finite`, `exists_nonprincipal_map_mem_of_image_inter_infinite`, `exists_injective_seqs_add_mem_of_mem_ultraAdd`, `exists_infinite_image_sumset_mem_of_image_inter_infinite` |
| Statement & proof discrepancies (`## Formalization Notes`) | `Papers/arxiv_2404_08724/Counterexamples.lean` | `not_isPartitionRegularImageSumset_posNat_constNegOne`, `not_isPartitionRegularImageSumset_posNat_oneOnOneElseNegOne`, `not_isNonprincipal_map_constOne`, `exists_nonprincipal_posNat_map_not_nonprincipal_and_notMem` |
