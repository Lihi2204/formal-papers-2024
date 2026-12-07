# On a Variant of Schu's Lemma (`arXiv:2406.16378`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. I. Boț and C. Zălinescu, *On a variant of Schu's lemma* (`arXiv:2406.16378`, `main.tex`).

## Source & Attribution

- **Title**: *On a variant of Schu's lemma*
- **Author(s)**: R. I. Boț (R. I. Bot), C. Zălinescu (C. Zalinescu)
- **Copyright**: Copyright © 2024 R. I. Boț, C. Zălinescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16378 (`arXiv:2406.16378v2`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, alternative proof, classical specialization, algebraic parameter bound, counterexample, and literature refutation in `main.tex` (`arXiv:2406.16378`) is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

## Module Map

### Paper Modules (`Papers/arxiv_2406_16378/`)

- [`Papers/arxiv_2406_16378.lean`](Papers/arxiv_2406_16378/): Root umbrella re-exporting all formalization modules for `arXiv:2406.16378`.
- [`Papers/arxiv_2406_16378/SchuAlternativeProof.lean`](Papers/arxiv_2406_16378/SchuAlternativeProof.lean):
  - `min_sq_le_mul_one_sub`: weight lower bound $(\min\{b, 1 - c\})^2 \le \lambda(1 - \lambda)$ for $\lambda \in [b, c] \subseteq (0, 1)$.
  - `gamma_sq_modulus_le_norm_sq_combo`: Boț and Zălinescu's quadratic uniform convexity inequality.
  - `schu_lemma_alternative_proof`: Boț and Zălinescu's direct subsequence/$\limsup$ proof of Schu's lemma via Zălinescu's closed-ball quadratic convexity theorem (`[Zal02, Theorem 4.1(ii)]`).
  - `schu_lemma_banach`, `schu_lemma_banach_real`: Schu's lemma (`[Sch91, Lemma 1.3]`) in uniformly convex Banach spaces in extended-real and guarded real $\limsup$ forms.
  - `dotson_lemma`, `zeidler_const_weight_lemma`, `takele_krishna_reddy_lemma`: Dotson's lemma (`[Dot70, Lemma 3]`), Zeidler's constant-weight criterion (`[Zei86, Problem 10.1(c)]`), and Takele–Krishna Reddy's symmetric-weight criterion (`[TakRed19, Lemma 2.1]`).
- [`Papers/arxiv_2406_16378/HyperbolicAndModular.lean`](Papers/arxiv_2406_16378/HyperbolicAndModular.lean):
  - `zero_lt_mul_one_sub_and_lt_half`: proof that $b, c \in (0, 1)$ and $t \in [b, c]$ imply $0 < b(1 - c) < \frac{1}{2}$, showing the extra bound in `[ChWaLeChYa12, Lemma 3.2]` is superfluous.
  - `laowang_panyanak_lemma_2_9`, `laowang_panyanak_lemma_2_9_swap`, `laowang_panyanak_lemma_2_9_real`: Laowang–Panyanak's lemma (`[LaoPan10, Lemma 2.9]`) for uniformly convex conical geodesic bicombings with modulus monotone in $r$.
  - `cat0_schu_lemma`, `cat0_schu_lemma_real`: specializations to $\mathrm{CAT}(0)$ metric spaces (`[LaoPan09, Lemma 2.7]`, `[ChWaLeChYa12, Lemma 3.2]`).
  - `dehaish_kozlowski_lemma_3_2`, `dehaish_kozlowski_lp_lemma`: Dehaish–Kozlowski's lemma (`[DehKoz12, Lemma 3.2]`, `[KhaKoz15, Lemma 4.2]`) for convex $(\mathrm{UUC1})$ function modulars and $L^p(\mu)$ ($1 < p < \infty$).
- [`Papers/arxiv_2406_16378/Counterexamples.lean`](Papers/arxiv_2406_16378/Counterexamples.lean):
  - `example_1`: Example 1 in arbitrary nontrivial real normed spaces.
  - `refute_khan_ahmad_abbas_lemma_2_2`: refutation of `[KhAhAb23, Lemma 2.2]` and `[ReIqBaEtBo23, Lemma 2.5]` when $t_n \in (0, 1)$ is not bounded away from $0$ and $1$.
  - `refute_khan_fukhar_ud_din_khan_limsup_step`: counterexample to the false implication from $\limsup_{n \to \infty} d(x_n, x) \le r$ to $d(x_n, x) \le r + \frac{1}{n}$ in `[KhFuKh12, Lemma 2.5]`.
  - `example_2`: Example 2 in arbitrary nontrivial real normed spaces.
  - `refute_kim_kiuchi_takahashi_lemma_2_4`: refutation of `[KiKiTa02, Lemma 2.4]`, `[AgOrSa09, Theorem 2.3.13]`, and `[Des20, Theorem 2.7]` when $\lim$ is weakened to $\limsup$.
  - `refute_zhou_cui_lemma_2_2`: refutation of `[ZhoCui15, Lemma 2.2]` in $\mathrm{CAT}(0)$ spaces.
  - `refute_bejenaru_postolache_lemma_1`: refutation of `[BejPos19, Lemma 1]`, `[BejPos20b, Lemma 2.6]`, and `[BejPos20c, Lemma 1]` in convex $(\mathrm{UUC1})$ modular spaces via $L^2([0, 1])$.

### Supporting Library Modules (`PaperLib/`)

- `PaperLib.Analysis.Convex.Uniform.BallConvexity`: midpoint-to-segment uniform convexity transfer and Zălinescu's quantitative uniform convexity of $x \mapsto \|x\|^2$ on centered closed balls.
- `PaperLib.Analysis.Convex.Uniform.SchuLemma`: Schu's lemma, Dotson's lemma, Zeidler's constant-weight criterion, and Takele–Krishna Reddy's symmetric-weight criterion in uniformly convex seminormed spaces.
- `PaperLib.Analysis.ModularSpace.UniformConvex`: uniform convexity property $(\mathrm{UUC1})$, the canonical $L^p(\mu)$ modular `FunctionModular.lpModular`, and Dehaish–Kozlowski's convergence lemma on `FunctionModular`.
- `PaperLib.Geometry.Metric.UniformHyperbolic.Basic`: explicit-modulus uniformly convex conical geodesic bicombings, equivalence with canonical `IsUniformlyConvex`, uniqueness of ratio-$t$ points, Busemann convexity, and models on uniformly convex normed spaces, $\mathrm{CAT}(0)$ spaces, and $\mathbb{H}^2$.
- `PaperLib.Geometry.Metric.UniformHyperbolic.SchuLemma`: Laowang–Panyanak's lemma for uniformly convex conical bicombings with monotone-in-$r$ modulus and the $\mathrm{CAT}(0)$ Schu lemma.
