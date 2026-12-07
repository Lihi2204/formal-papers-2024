# Formalization of `arXiv:2403.16213v1` (`arXiv:2403.16213v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohammad Daher, *"Caracterisation of Frechet differentiability norm for dual complex Banach spaces"*, `arXiv:2403.16213v1` (`arXiv:2403.16213v1`, submitted 2024-03-24).

## Formalization Notes

- **Source**: Mohammad Daher, *"Caracterisation of Frechet differentiability norm for dual complex Banach spaces"*, `arXiv:2403.16213v1` (`arXiv:2403.16213v1`, `main.tex`, submitted 2024-03-24).

### 1. Note

#### `Remark \ref{GT}` (`arXiv:2403.16213v1`, `main.tex`, lines 332–341)

- **Source statement**: For a complex Banach space $X$, $X$ is pointwise strongly smooth (`\label{UL}`, termed *"uniformly smooth"* in the paper) if and only if for all sequences $(f_n^*)_{n \ge 0}, (g_n^*)_{n \ge 0}$ in $S_{X^*}$ and every $x \in S_X$ satisfying $\langle x, f_n^* \rangle \to 1$ and $\langle x, g_n^* \rangle \to 1$, the difference $f_n^* - g_n^*$ converges to $0$ in the weak topology. (Note: line 338 writes $\lVert f_n^* - g_n^* \rVert \to 0$ followed by *"in the weak topology"*.)
- **Note**: While the forward implication holds (norm convergence $\lVert f_n^* - g_n^* \rVert \to 0$ implies weak convergence $f_n^* - g_n^* \xrightarrow{w} 0$), the converse fails under weak convergence. Specifically, on **every** reflexive complex Banach space $X$ whose norm is Gâteaux smooth, the closed dual unit ball $B_{X^*}$ is weak$^*$-compact by the Banach–Alaoglu theorem, every weak$^*$ cluster point of $(f_n^*)$ or $(g_n^*)$ is a unit-norm functional supporting $x$, uniqueness of the supporting functional forces both sequences to converge weak$^*$ to the unique supporting functional $x^* \in S_{X^*}$, and reflexivity of $X$ identifies weak$^*$ convergence on $X^*$ with weak convergence. Consequently, every reflexive Gâteaux-smooth complex Banach space satisfies the weak-topology sequential condition of `Remark \ref{GT}`, even when its norm is not Fréchet differentiable (and hence not pointwise strongly smooth in the sense of `\label{UL}`).
- **Lean counterexample (`Papers/arxiv_2403_16213/RemarkCounterexample.lean`)**:
  - `Papers.arxiv_2403_16213.RenormL2` equips $\ell^2(\mathbb{N}; \mathbb{C})$ with the equivalent norm
    $$N(f) = \max\bigl(\lvert f_0 \rvert,\, \lVert f - f_0 e_0 \rVert_2\bigr) + \lVert T f \rVert_2, \qquad (T f)_k = 2^{-(k+1)} f_k,$$
    which is complete (`instCompleteSpaceRenormL2`), reflexive (`surjective_inclusionInDoubleDual_renormL2`), and strictly convex over $\mathbb{R}$ (`instStrictConvexSpaceRealRenormL2`).
  - `Papers.arxiv_2403_16213.CounterexampleSpace` (`StrongDual ℂ RenormL2`) is therefore a genuine complex Banach space that is reflexive (`counterexampleSpace_reflexive`) and Gâteaux smooth (`instIsSmoothNormCounterexampleSpace`), so it satisfies the weak-topology condition `RemarkGTWeakCond CounterexampleSpace` (`remarkGT_counterexample_weakCond`).
  - Evaluating at the unit functional $x_0(f) = \tfrac{3}{2} f_0$ with $u = \tfrac{2}{3} e_0$ and $v_n = \lVert e_0 + e_{n+1} \rVert^{-1} (e_0 + e_{n+1})$ shows $\lVert J(u) - J(v_n) \rVert \ge \tfrac{1}{2}$ for all $n$ despite $\langle x_0, J(u) \rangle = 1$ and $\langle x_0, J(v_n) \rangle \to 1$, proving `¬ IsPointwiseStronglySmooth ℂ CounterexampleSpace` (`remarkGT_counterexample_not_pointwiseStronglySmooth`), `¬ IsFrechetDiffBanach CounterexampleSpace` (`remarkGT_counterexample_not_frechetDiffBanach`), and `not_remarkGT_converse`.
- **Formalized statement**: Replacing weak convergence with norm convergence $\lVert f_n^* - g_n^* \rVert \to 0$ yields the valid two-sided characterization `Papers.arxiv_2403_16213.remarkGT_repaired` (matching Deville–Godefroy–Zizler, *Smoothness and Renormings in Banach Spaces*, Chap. I, Thm. 1.4), alongside the valid one-way weak-convergence implication `Papers.arxiv_2403_16213.remarkGT_forward`.

### 2. Minor Routine Formalization Notes

The following standard conventions and minor typographical slips in `arXiv:2403.16213v1` do not affect mathematical validity and are handled directly in the formalization:

- **Terminology in Definition `\label{UL}` (`main.tex`, lines 155–161)**: The paper uses the term *"uniformly smooth"* for Šmulian's pointwise strong-exposure smoothness property at each unit vector $x$ (rather than uniform smoothness in the sense of a uniform modulus of smoothness). To prevent ambiguity alongside `NormedSpace.IsUniformlySmooth`, this predicate is named `Papers.arxiv_2403_16213.IsPointwiseStronglySmooth` and bridged via `@[simp]` to `NormedSpace.IsSmulyanSmooth` (`isPointwiseStronglySmooth_iff_isSmulyanSmooth`). Within `\label{UL}`, the carrier written `(Y, \lVert \cdot \rVert)` and spheres written $S_X, S_{X^*}, B_{X^*}$ refer to the same space, and the inequality $\langle x, g \rangle > 1 - \delta$ on complex spaces refers to real-valued pairings (as made explicit in lines 208–212 of the proof of Theorem `\label{K}`), which is equivalent to $\mathrm{Re}\langle x, g \rangle > 1 - \delta$ (`isPointwiseStronglySmooth_iff_re`).
- **Typographical dual-sphere notation in Condition `(2)` (`main.tex`, line 172) and `\eqref{LL}` (`main.tex`, line 235)**: Line 172 writes $a^* \in S_X$ where $a^* \in S_{X^*}$ is intended (and written explicitly in Corollary `\label{wq}` item 2, line 325); line 235 writes $u_n$ for $u_n^* \in B_{X^*}$. In lines 260–313, the weak$^*$ neighborhoods $D_n, E_n$ produce vectors in $B_X$ whose norms converge to $1$, which normalize immediately to unit-sphere sequences in $S_X$.
- **Two-sided use of Lemma `\label{vvv}` (`main.tex`, lines 362–373 and 436)**: Lemma `\label{vvv}` is phrased with *"if"*, whereas line 436 of the proof of Theorem `\label{ts}` also applies the *"only if"* direction on $X^*$; both directions hold and are formalized as an `↔` equivalence in `Papers.arxiv_2403_16213.lemma_vvv`.

## Source & Attribution

- **Title**: *Caracterisation of Frechet differentiability norm for dual complex Banach spaces*
- **Author(s)**: Mohammad Daher
- **Copyright**: Copyright © 2024 Mohammad Daher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16213 (`arXiv:2403.16213v1`, `arXiv:2403.16213v1`, submitted 2024-03-24); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, and proofs in `main.tex` (`arXiv:2403.16213v1`) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no unproved hypotheses:

1. **Dual Fréchet Differentiability Characterization (Section 1, lines 132–330)**:
   - Definitions of Fréchet differentiability, Gâteaux differentiability, smoothness, pointwise strong-exposure smoothness, and the dual almost-norming sequence property `(2)`.
   - **Theorem `\label{K}`** (`Papers.arxiv_2403_16213.theorem_K`): for every complex Banach (or normed) space $X$, $X^*$ satisfies pointwise strong-exposure smoothness if and only if $X$ satisfies the dual almost-norming sequence condition `(2)`, proved via phase normalization in the forward direction and Goldstine's weak$^*$-density theorem in the converse direction.
   - **Corollary `\label{wq}`** (`Papers.arxiv_2403_16213.corollary_wq`): three-way equivalence (`List.TFAE`) between Fréchet differentiability of $X^*$, the dual almost-norming sequence condition `(2)`, and pointwise strong-exposure smoothness of $X^*$.

2. **Analysis and Counterexample for `Remark \ref{GT}` (Section 1, lines 332–341)**:
   - Proves the valid forward implication (`Papers.arxiv_2403_16213.remarkGT_forward`) and the norm-topology characterization (`Papers.arxiv_2403_16213.remarkGT_repaired`).
   - Shows that the converse under weak convergence fails on every reflexive Gâteaux-smooth non-Fréchet-smooth complex Banach space, and constructs an explicit counterexample (`Papers.arxiv_2403_16213.CounterexampleSpace`, `not_remarkGT_converse`) by equipping $\ell^2(\mathbb{N}; \mathbb{C})$ with an equivalent strictly convex norm. Details are recorded in `## Formalization Notes`.

3. **Gâteaux Differentiability of Dual Bochner $L^p$ Spaces (Section 1, lines 343–453)**:
   - Weak$^*$ Bochner spaces $VB^p(\Omega, X^*)$ (`Papers.arxiv_2403_16213.VBp`, abbreviating `MeasureTheory.WeakStarBochnerLp`), power-norm Gâteaux smoothness criterion **Lemma `\label{vvv}`** (`lemma_vvv`), and uniform symmetric difference-quotient bound **Lemma `\label{UN}`** (`lemma_UN`, `lemma_UN_isGreatest`).
   - **Theorem `\label{ts}`** (`Papers.arxiv_2403_16213.theorem_ts`): for every probability space $(\Omega, \mu)$, complex Banach space $X$ with Gâteaux differentiable dual $X^*$, and $1 < p < \infty$, the dual Bochner space $L^p(\Omega, X)^*$ has a Gâteaux differentiable norm, proved via separable subspace reduction, the isometric duality $L^p(\Omega, X)^* \simeq VB^{p'}(\Omega, X^*)$, and Lebesgue's dominated convergence theorem.

## Module Mapping

| Module | Source Location (`main.tex`) | Mathematical Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_16213/Defs.lean` | Lines 132–175 (`\label{tz}`, Gâteaux, `(2)`) | Norm differentiability and smoothness predicates (`IsFrechetDiffBanach`, `IsGateauxDiffBanach`, `IsSmoothBanach`, `IsPointwiseStronglySmooth`, `DualSeqAlmostNorming`) and `@[simp]` bridges to `PaperLib.Analysis.NormedSpace` carriers |
| `Papers/arxiv_2403_16213/SmulyanCharacterization.lean` | Lines 183–330 | `theorem_K`, `corollary_wq`, pairwise equivalences, and positive/negative witnesses on $\ell^2(\mathbb{N}; \mathbb{C})$ and $\ell^\infty_2(\mathbb{C})$ |
| `Papers/arxiv_2403_16213/RemarkCounterexample.lean` | Lines 332–341 | `RemarkGTWeakCond`, `remarkGT_forward`, `remarkGT_repaired`, `RenormL2`, `CounterexampleSpace`, and `not_remarkGT_converse` |
| `Papers/arxiv_2403_16213/BochnerDualGateaux.lean` | Lines 343–453 (`VB^p`) | `VBp`, `lemma_vvv`, `lemma_UN`, `theorem_ts`, generalized `σ`-finite/`RCLike` formulation, and probability-space Hilbert witness |
| `Papers/arxiv_2403_16213.lean` | Full paper (`lines 1–483`) | Top-level export module re-exporting all paper modules |

## Shared Mathematical Prerequisites in `PaperLib`

- `PaperLib/Analysis/NormedSpace/FrechetSmoothness.lean`: Fréchet and Gâteaux smoothness of norms, linear-isometry invariance, and symmetric power-norm difference-quotient criteria.
- `PaperLib/Analysis/NormedSpace/SmulyanSmoothness.lean`: Šmulian's pointwise strong-exposure smoothness criterion and Goldstine sequential dual characterizations over `RCLike`.
- `PaperLib/Analysis/NormedSpace/SeparableSmoothDual.lean`: Hereditary dual smoothness along linear isometries and separable-subspace reduction for strong duals.
- `PaperLib/MeasureTheory/Function/Lp/WeakStarBochner.lean` & `PaperLib/MeasureTheory/Function/Lp/WeakStarDual.lean`: Separable-codomain embedding for Bochner $L^p$, weak$^*$ Bochner $L^q_{w*}(\mu; E^*)$ spaces, and the isometric duality `WeakStarBochnerLp 𝕜 E q μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp E p μ)`.
