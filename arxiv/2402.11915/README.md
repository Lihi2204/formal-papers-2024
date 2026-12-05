# Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields

Lean 4 (`v4.36.0`) formalization of *Optimal Pseudorandom Generators for Low-Degree Polynomials
Over Moderately Large Fields* by Ashish Dwivedi, Zeyu Guo, and Ben Lee Volk (`arXiv:2402.11915v1`).

Every compiled definition, lemma, theorem, corollary, and construction in
`main.tex` is formalized and proved completely with zero `sorry`s
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and zero megatheorem
axioms.

## Source & Attribution

- **Title**: *Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields*
- **Author(s)**: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk
- **Copyright**: Copyright © 2024 Ashish Dwivedi, Zeyu Guo, Ben Lee Volk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.11915 (`arXiv:2402.11915v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Formalized Results

All declarations live in `namespace Papers.arxiv_2402_11915` and are re-exported from
`Papers/arxiv_2402_11915.lean`.

| Source Item | Lean Declaration | Summary |
| :--- | :--- | :--- |
| Definition 2.1 (`def:PRG`) | `IsPolyPRG`, `isPolyPRG_iff_sum_abs`, `seedLength` | $\varepsilon$-PRGs for degree-$\le d$ polynomials and base-2 seed length |
| Definition 2.2 (`def:HSG`) | `IsPolyHSG`, `isPolyHSG_iff_card_filter` | Hitting set generators with density $1 - \delta$ |
| Theorem 2.3 (`thm:optimalHSG`) | `thm_optimalHSG_explicit_consts`, `thm_optimalHSG` | Existence of optimal-density polynomial HSGs over $\mathbb{F}_q$ for $q \ge C d / \delta$ |
| Fact 2.4 (`fact:extension`) | `fact_extension` | Field-extension invariance of polynomial HSGs |
| Lemma 2.6 (`lem:base-change`) | `lem_base_change` | Finite-field indecomposability persists over $\overline{\mathbb{F}}_q$ |
| Lemma 2.7 (`lem:equidistributed`) | `lem_equidistributed_explicit`, `lem_equidistributed` | Output distribution of indecomposable $f$ is $O(d^2 / \sqrt{q})$-close to uniform (all characteristics) |
| Lemma 2.8 (`lem:indec2irred`) | `lem_indec2irred`, `irreducible_subTransc_of_isIndecomposable` | Indecomposability over $\overline{\mathbb{F}}$ iff irreducibility of $f - t$ over $\overline{\mathbb{F}(t)}$ |
| Definition 3.1 (`defn:hypH`) | `SatisfiesHypH`, `shearAut` | Lecerf's Hypothesis (H) and shear automorphisms $s_{\mathbf{a}}$ |
| Lemma 3.3 (`lem:hypH-1`) | `lem_hypH_1`, `lem_hypH_1_counterexample` | Shear normalization of $y$-degree and leading coefficient (see Formalization Notes) |
| Lemma 3.4 (`lem:hypH-2`) | `lem_hypH_2` | Hypothesis (H) for $f + c t$ over $\mathbb{F}(t)$ when $\mathrm{char}(\mathbb{F}) = 0$ or $> d$ |
| Corollary 3.5 (`cor:goods`) | `cor_goods` | Degree-$\le d$ polynomial $B$ certifying Hypothesis (H) after shear |
| Section 4 (`sec:lecerf`) | `exists_henselFactorization`, `thm_lecerf_spec`, `thm_lecerf_generic` | Hensel factorization and Lecerf's differential-equation irreducibility characterization |
| Lemma 4.6 (`lem:Bertinian`) | `lem_Bertinian`, `bertinianBadCoverNum_le_two_pow_sub_one`, `bertinianBadCoverNum_le_one` | Covering Bertinian bad points by $2^{d-1} - 1$ degree-$\le (2d - 1)$ polynomials (and single-polynomial bound) |
| Prime-degree Bertinian bound | `lem_Bertinian_prime_degree` | Single degree-$\le (2d' - 1)$ covering polynomial for prime-degree $f - t$ |
| Construction 5.1 (`construction:prg`) | `prgOfHSG`, `eval_prgOfHSG`, `seedLength_prgOfHSG` | Plane-restriction PRG $G(r, s, u, v)$ built from an HSG $H$ |
| Lemma 5.2 (`lem:reduction`) | `lem_reduction`, `lem_reduction_prime_degree` | High-probability preservation of indecomposability on HSG-selected planes |
| Theorem 5.3 / Theorem 1.1 (`thm:main2`, `thm:main`) | `thm_main2`, `thm_main` | Existence of $\varepsilon$-PRG for degree-$\le d$ polynomials with seed length $O(d \log n + \log q)$ (via `prgOfHSG`; see Formalization Notes) |
| Theorem 5.4 / Theorem 1.2 (`thm:prime-degree`, `thm:prime-degree-intro`) | `thm_prime_degree`, `thm_prime_degree_intro` | Existence of $\varepsilon$-PRG for prime-degree polynomials up to $d$ with field size $q \ge C d^4 / \varepsilon^2$ (via `prgOfHSG`; see Formalization Notes) |
| Non-vacuity witnesses | `isIndecomposable_X0_sq_add_X1`, `thm_main_hypotheses_nonvacuous` | Unconditional joint satisfiability of main theorem hypotheses on concrete prime fields and polynomials |

## Module Structure

- `Defs.lean`: Core definitions (`IsPolyPRG`, `IsPrimeDegPolyPRG`, `IsPolyHSG`, `seedLength`,
  `IsDecomposable`, `IsIndecomposable`, `finLastEquiv`, `evalZeroY`, `SatisfiesHypH`, `shearAut`,
  `restrictLine`, `IsBertinianGood`, `IsBertinianBad`, `bertinianBadCoverNum`,
  `bertinianBadCoverNumStar`, `prgOfHSG`).
- `HSG.lean`: `fact_extension`, `thm_optimalHSG_explicit_consts`, `thm_optimalHSG`.
- `HypothesisH.lean`: `lem_hypH_1_counterexample`, `lem_hypH_1`, `lem_hypH_2`, `cor_goods`.
- `PolyDecomp.lean`, `Luroth.lean`, `IndecIrred.lean`, `Indecomposable.lean`: Polynomial
  decomposition, Lüroth's theorem, `lem_indec2irred`, and `lem_base_change`.
- `Hensel.lean`, `Lecerf.lean`, `LecerfSpec.lean`, `LecerfGeneric.lean`: Hensel factorization and
  Lecerf's differential-equation irreducibility theory.
- `Bertinian.lean`, `BertinianAllChar.lean`: `lem_Bertinian`, `lem_Bertinian_prime_degree`,
  covering-number bounds, and the all-characteristic covering bound used in equidistribution.
- `HasseWeilBombieri.lean`, `HasseWeilTwist.lean`, `HasseWeilTwistBound.lean`, `HasseWeil.lean`,
  `PlaneCurveBound.lean`: Bombieri's elementary Hasse–Weil bound for function fields over finite
  fields and the affine plane curve point-counting bound.
- `FiberCountHensel.lean`, `FiberCount.lean`, `Equidistribution.lean`: Explicit Hensel root
  construction, Stein–Lorenzini / Najib reducible-fiber bound ($\le 3 d^4$), and
  `lem_equidistributed`.
- `MainTheorems.lean`: `lem_reduction`, `lem_reduction_prime_degree`, `thm_main2`, `thm_main`,
  `thm_prime_degree`, `thm_prime_degree_intro`, and non-vacuity witnesses.

## Formalization Notes

- **Degree hypothesis in Lemma 3.3 (`lem:hypH-1`, `main.tex:318-320`, `arXiv:2402.11915v1`)**:
  The statement of `lem:hypH-1` assumes that $f \in \mathbb{F}[\mathbf{x}, y]$ is a nonzero
  polynomial of "degree at most $d$" and concludes that there exists a nonzero $B \in
  \mathbb{F}[\mathbf{x}]$ of degree at most $d$ such that $B(\mathbf{a}) \neq 0 \implies
  \deg_y(s_{\mathbf{a}}(f)) = d$. When $\deg(f) < d$, the degree-$d$ homogeneous part $f_d$ is
  zero, so $\deg_y(s_{\mathbf{a}}(f)) \le \deg(f) < d$ for every $\mathbf{a} \in \mathbb{F}^n$.
  The compiling counterexample `Papers.arxiv_2402_11915.lem_hypH_1_counterexample` (in
  `HypothesisH.lean`, proved under standard Lean axioms) exhibits this with $f = 1 \in
  \mathbb{Q}[x, y]$ and $d = 1$. The proof in `main.tex:323-333` and its downstream application
  in Corollary 3.5 (`cor:goods`) intend $\deg(f) = d$; our sharp formalization
  `Papers.arxiv_2402_11915.lem_hypH_1` assumes `f.totalDegree = d` (and `f ≠ 0`), under which
  the conclusion and all downstream theorems hold in full.

- **Computational explicitness and HSG existence (`IsPolyPRG`, `IsPrimeDegPolyPRG`, `IsPolyHSG`, `thm_optimalHSG`, `thm_main`, `thm_prime_degree_intro`)**:
  The definitions `IsPolyPRG`, `IsPrimeDegPolyPRG`, and `IsPolyHSG` (in `Defs.lean`) formalize
  the distributional fooling / hitting properties and seed-length bounds without a computational
  complexity model, and therefore omit the polynomial-time explicitness requirement of
  Definitions 2.1 and 2.2. Likewise, `thm_optimalHSG` and `thm_optimalHSG_explicit_consts` (in
  `HSG.lean`) establish the existence of optimal-density hitting set generators via the
  probabilistic method rather than formalizing Guruswami and Xing's explicit algebraic-geometry
  code construction [GX14]. In `thm_main2`, `thm_main`, `thm_prime_degree`, and
  `thm_prime_degree_intro`, the plane-restriction generator is constructed explicitly from an HSG
  via `prgOfHSG` (Construction 5.1), with the underlying HSG supplied existentially by
  `thm_optimalHSG_explicit_consts`.
