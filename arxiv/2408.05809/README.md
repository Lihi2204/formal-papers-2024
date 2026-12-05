# Lappan's Five-Point Theorem for $\varphi$-Normal Harmonic Mappings (`arXiv:2408.05809`)

Lean 4 (`v4.36.0`, `module` system) formalization of Nisha Bohra, Gopal Datt, and Ritesh Pal,
*Lappan's five-point theorem for $\varphi$-Normal Harmonic Mappings* (`arXiv:2408.05809`).

**Scope and axiom summary:** All compiled declarations live strictly inside
`namespace Papers.arxiv_2408_05809` and compile with zero `sorry`s **under standard Lean axioms**
only (`propext`, `Classical.choice`, `Quot.sound`). The formalization establishes all standing
definitions, all five Section 2 lemmas (Lemmas 2.1–2.5), Theorem 1.4 (`theorem_1_4`) together with
an explicit non-vacuity witness (`theorem_1_4_nonvacuity`), and **formally refutes Theorems 1.3,
1.5, and 1.6** via explicit sense-preserving counterexamples without conditional wrappers for the
refuted results.

## Source & Attribution

- **Title**: *Lappan's five-point theorem for {\phi}-Normal Harmonic Mappings*
- **Author(s)**: Nisha Bohra, Gopal Datt, Ritesh Pal
- **Copyright**: Copyright © 2024 Nisha Bohra, Gopal Datt, Ritesh Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05809 (`arXiv:2408.05809`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Three main theorems in `arXiv:2408.05809` are false as stated even under all standing and local
hypotheses (including sense-preservingness and convexity of $1/\varphi$). Each is refuted directly
under standard Lean axioms in [`Counterexamples.lean`](Papers/arxiv_2408_05809/Counterexamples.lean), and no conditional
wrappers are emitted:

- **Theorem 1.3** (`\label{T M: Zalcman}`, `main.tex:200-205`, `arXiv:2408.05809`): refuted by
  `Papers.arxiv_2408_05809.not_theorem_1_3` (supported by
  `Papers.arxiv_2408_05809.rescaled_limit_const_fCounterexample`,
  `Papers.arxiv_2408_05809.isSmoothlyIncreasing_varphiCounterexample`,
  `Papers.arxiv_2408_05809.harmonicOnNhd_fCounterexample`,
  `Papers.arxiv_2408_05809.isSensePreservingOn_fCounterexample`, and
  `Papers.arxiv_2408_05809.not_isPhiNormalHarmonicMapping_fCounterexample`). See [Formalization Notes](#formalization-notes).
  Downstream results not formalized (depend on refuted Theorem 1.3): none beyond Theorems 1.5 and
  1.6 below, which cite Theorem 1.3 in their proofs and are themselves directly refuted.
- **Theorem 1.5** (`\label{T: five valued}`, `main.tex:227-234`, `arXiv:2408.05809`): refuted by
  `Papers.arxiv_2408_05809.not_theorem_1_5` using the same counterexample pair and the five-point
  omitted set `{0, -1, -2, -3, -4}`. See [Formalization Notes](#formalization-notes).
  Downstream results not formalized (depend on refuted Theorem 1.5): none.
- **Theorem 1.6** (`\label{T: four point}`, `main.tex:243-252`, `arXiv:2408.05809`): the literal
  closed-interval `[0, 1]` hypothesis (`main.tex:244`) is unsatisfiable as proved by
  `Papers.arxiv_2408_05809.not_exists_smoothlyIncreasingOnIcc`, and the intended `[0, 1)`
  statement is refuted by `Papers.arxiv_2408_05809.not_theorem_1_6_on_Ico` using the four-point
  omitted set `{0, -1, -2, -3}`. See [Formalization Notes](#formalization-notes).
  Downstream results not formalized (depend on refuted Theorem 1.6): none.

## Module Inventory

- [`../arxiv-2408.05809.lean`](Papers/arxiv_2408_05809/): top-level re-export module for
  `Papers.arxiv_2408_05809`.
- [`Defs.lean`](Papers/arxiv_2408_05809/Defs.lean): unit disc `unitDisc`, `IsNormalHarmonicMapping`, `IsSmoothlyIncreasing`, `IsSmoothlyIncreasingOnIcc`,
  `IsPhiNormalHarmonicMapping`, `IsHarmonicZeroOrderAtLeast`, and `IsMultipleHarmonicZero`.
- [`EssentialLemmas.lean`](Papers/arxiv_2408_05809/EssentialLemmas.lean): Section 2 lemmas:
  - `lemma_2_1_suff` and `lemma_2_1_converse_of_re_nonneg` (harmonic Marty criterion and
    canonical-decomposition partial converse under `Re(h_n g_n) ≥ 0`),
  - `lemma_2_2` (`\label{L: Hurwitz}`, Duren's harmonic Hurwitz theorem),
  - `lemma_2_3_of_decomp` and `lemma_2_3`,
  - `lemma_2_4_sharp` and `lemma_2_4`,
  - `lemma_2_5`.
- [`MainTheorems.lean`](Papers/arxiv_2408_05809/MainTheorems.lean): `theorem_1_4` proved via
  `ConvexOn.slope_mono_adjacent`, and `theorem_1_4_nonvacuity` witnessing all hypotheses jointly on
  `φ(r) = (1 - r)⁻²`, `f(z) = z`, and `z_n = 1 - 1 / (n + 2)`.
- [`Counterexamples.lean`](Papers/arxiv_2408_05809/Counterexamples.lean): counterexample weight
  `varphiCounterexample(r) = (1 - r)^(-3/2)` and sense-preserving harmonic mapping
  `fCounterexample(z) = 1 + (1 - z)⁻¹ + conj(1 - (1 - z)⁻¹ - log(1 - z))` (`Re f > 1` on
  `unitDisc`), proving `not_theorem_1_3`, `not_theorem_1_5`, `not_exists_smoothlyIncreasingOnIcc`,
  and `not_theorem_1_6_on_Ico`.
- [Formalization Notes](#formalization-notes): detailed mathematical notes on refuted claims and proof discrepancies.

### Shared Library Modules Imported

- `PaperLib.Analysis.HarmonicMapping.NormalFamily`: `Complex.harmonicSphericalDeriv`,
  `Complex.IsHarmonicNormalFamilyOn`, harmonic Marty sufficient criterion (`Ponnusamy 20`), Cantor
  diagonal exhaustion, and harmonic Hurwitz theorem (`Duren`).
- `PaperLib.Analysis.Nevanlinna.SecondMainTheorem`: `Complex.totallyRamifiedValues`,
  `Complex.finite_totallyRamifiedValues_of_differentiable`, and
  `Complex.ncard_totallyRamifiedValues_le_two_of_differentiable`.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Def. 1.1 (`D: normal harmonic`, `main.tex:122-131`) | `unitDisc`, `IsNormalHarmonicMapping` | Formalized |
| Smoothly increasing (`main.tex:158-167`, `main.tex:244`) | `IsSmoothlyIncreasing`, `IsSmoothlyIncreasingOnIcc` | Formalized |
| Def. 1.2 (`main.tex:181-187`) | `IsPhiNormalHarmonicMapping` | Formalized |
| Thm. 1.3 (`T M: Zalcman`, `main.tex:200-205`) | `not_theorem_1_3` | Refuted |
| Thm. 1.4 (`T: new Z`, `main.tex:212-217`) | `theorem_1_4`, `theorem_1_4_nonvacuity` | Proved |
| Thm. 1.5 (`T: five valued`, `main.tex:227-234`) | `not_theorem_1_5` | Refuted |
| Thm. 1.6 (`T: four point`, `main.tex:243-252`) | `not_exists_smoothlyIncreasingOnIcc`, `not_theorem_1_6_on_Ico` | Refuted |
| Lemma 2.1 (`main.tex:267-287`) | `lemma_2_1_suff`, `lemma_2_1_converse_of_re_nonneg` | Proved |
| Lemma 2.2 (`L: Hurwitz`, `main.tex:290-294`) | `lemma_2_2` | Proved |
| Lemma 2.3 (`L: multiple sol`, `main.tex:297-300`) | `lemma_2_3`, `lemma_2_3_of_decomp` | Proved |
| Lemma 2.4 (`L: f z hol`, `main.tex:306-309`) | `lemma_2_4`, `lemma_2_4_sharp` | Proved (sharp `≤ 2`) |
| Lemma 2.5 (`L: four zeros`, `main.tex:323-328`) | `lemma_2_5` | Proved |

## Formalization Notes

This document records mathematical statement discrepancies and proof-level notes observed while
formalizing Nisha Bohra, Gopal Datt, and Ritesh Pal, *Lappan's five-point theorem for
$\varphi$-Normal Harmonic Mappings* (`arXiv:2408.05809`, `main.tex`).

### 1. Refuted Main Theorems (Formal Counterexamples Under Standard Lean Axioms)

Consider the smoothly increasing weight and sense-preserving harmonic mapping on $\mathbb{D}$:
$$\varphi(r) = (1 - r)^{-3/2}, \qquad h(z) = 1 + \frac{1}{1 - z}, \qquad g(z) = 1 - \frac{1}{1 - z} - \log(1 - z), \qquad f(z) = h(z) + \overline{g(z)}.$$
These satisfy:
- `IsSmoothlyIncreasing varphiCounterexample` (`Papers.arxiv_2408_05809.isSmoothlyIncreasing_varphiCounterexample`; in fact $1/\varphi(r) = (1-r)^{3/2}$ is also convex on $[0, 1)$),
- `HarmonicOnNhd fCounterexample unitDisc` (`harmonicOnNhd_fCounterexample`),
- `Complex.IsSensePreservingOn fCounterexample unitDisc` with $|g'(z)|/|h'(z)| = |z| < 1$ (`isSensePreservingOn_fCounterexample`) and canonical normalization `gCounterexample 0 = 0` (`gCounterexample_zero`),
- $\operatorname{Re} f(z) = 2 - \log|1 - z| > 2 - \log 2 > 1$ for all $z \in \mathbb{D}$ (`one_lt_re_fCounterexample`),
- `¬ IsPhiNormalHarmonicMapping varphiCounterexample fCounterexample` (`not_isPhiNormalHarmonicMapping_fCounterexample`), since along $z_n = 1 - 1/(n+2)$, $f^{\#}(z_n)/\varphi(|z_n|) \gtrsim (n+2)^{1/2} / (1 + (2 + \log(n+2))^2) \to \infty$.

This pair refutes three main theorems of `arXiv:2408.05809` directly under standard Lean axioms:

1. **Theorem 1.3 (`\label{T M: Zalcman}`, `main.tex:200-205`, `arXiv:2408.05809`)**:
   - **Formal refutation**: `Papers.arxiv_2408_05809.not_theorem_1_3` (via `Papers.arxiv_2408_05809.rescaled_limit_const_fCounterexample`).
   - **Mathematical note**: If $f(z_n + \rho_n \zeta / \varphi(|z_n|))$ converges pointwise (in particular locally uniformly) in $\mathbb{C}$ to a finite harmonic mapping $g(\zeta)$ with $\rho_n > 0$ and $\rho_n \to 0$, then convergence at $\zeta = 0$ bounds $|f(z_n)| \le M$. Since $\operatorname{Re} f(z) = 2 - \log|1 - z|$, this forces $|1 - z_n| \ge e^{2 - M} > 0$, uniformly bounding $|h'|$ and $|g'|$ near $z_n$ and forcing $f(z_n + \rho_n \zeta / \varphi(|z_n|)) - f(z_n) \to 0$, so every limit $g$ is constant. Unlike meromorphic mappings into $\mathbb{P}^1$, planar harmonic mappings take values only in $\mathbb{C}$, so along a blow-up sequence with $|f(z_n)| \to \infty$ (the regime arising in non-$\varphi$-normal harmonic mappings), the rescaled maps $g_n(\zeta) = f(z_n + \rho_n \zeta / \varphi(|z_n|))$ do not admit a subsequence converging locally uniformly in $\mathbb{C}$ to a finite harmonic mapping.
   - **Proof note (`main.tex:360-394`)**: In `main.tex:377-378`, the authors invoke normality via $g_n^{\#}(\zeta) \to 1$ to extract a subsequence converging locally uniformly to a harmonic map $g : \mathbb{C} \to \mathbb{C}$, without ruling out compact divergence to $\infty$ when $|f(z_n)| \to \infty$; conversely, `main.tex:384-394` deduces constant limits without accounting for non-normality under $|f(z_n)| \to \infty$.

2. **Theorem 1.5 (`\label{T: five valued}`, `main.tex:227-234`, `arXiv:2408.05809`)**:
   - **Formal refutation**: `Papers.arxiv_2408_05809.not_theorem_1_5` with $E = \{0, -1, -2, -3, -4\}$.
   - **Mathematical note**: Because $\operatorname{Re} f(z) > 1$ on $\mathbb{D}$, $f(\mathbb{D})$ avoids the entire half-plane $\{\operatorname{Re} w \le 1\}$, so $f^{-1}(E) \cap \mathbb{D} = \emptyset$ and any supremum over $f^{-1}(E)$ is vacuously finite, while $f$ is not $\varphi$-normal. Unlike meromorphic functions (which by Picard's theorem can omit at most two values if non-normal), sense-preserving harmonic mappings on $\mathbb{D}$ can omit an open half-plane while exhibiting arbitrarily large spherical derivative relative to $\varphi$.
   - **Proof note (`main.tex:428-456`)**: The proof relies on Theorem 1.3; `main.tex:435` also writes $g_n(\zeta_n) - \alpha = 0$ where $g_n(\zeta_n) = 0$ was intended, and `main.tex:441` writes $g_n^{\#}(\zeta_n) \to g(\zeta_0)$ rather than $g^{\#}(\zeta_0)$.

3. **Theorem 1.6 (`\label{T: four point}`, `main.tex:243-252`, `arXiv:2408.05809`)**:
   - **Literal `[0, 1]` domain discrepancy (`main.tex:244`)**: Theorem 1.6 states $\varphi : [0, 1] \to (0, \infty)$ is smoothly increasing. Monotonicity on the closed interval $[0, 1]$ forces $\varphi(r)(1 - r) \le \varphi(1)$ for all $r \in [0, 1)$, contradicting $\varphi(r)(1 - r) \to \infty$ as $r \to 1^-$. Formalized by `Papers.arxiv_2408_05809.not_exists_smoothlyIncreasingOnIcc`.
   - **Intended `[0, 1)` domain refutation**: Even when the domain is corrected to $[0, 1)$, Theorem 1.6 fails for the same `(varphiCounterexample, fCounterexample)` with $E = \{0, -1, -2, -3\}$, since $f^{-1}(E) \cap \mathbb{D} = \emptyset$ makes both suprema vacuous. Formalized by `Papers.arxiv_2408_05809.not_theorem_1_6_on_Ico`.
   - **Proof notes (`main.tex:463-566`)**: The proof relies on Theorem 1.3; `main.tex:465` writes $z_n \to 1^-$ instead of $|z_n| \to 1^-$; `main.tex:511` writes "at most 3" where "at least 3" was intended; `main.tex:517-519` writes $H', G', F$ instead of $h', g', f$; and `main.tex:559` drops the factor $1 / \varphi^2(|z_n|)$ on the additive term $1$ inside the parentheses.

### 2. Discrepancies in Sound Statements & Proofs (Repaired in Formalization)

1. **Theorem 1.4 (`\label{T: new Z}`, `main.tex:212-217`, `main.tex:398-421`)**:
   - **Proof note**: `main.tex:416-418` writes $\psi'(|z_n|)$ without assuming $\varphi$ (or $\psi = 1/\varphi$) is differentiable, and `main.tex:419` writes $(f \circ \phi_{z_n})^{\#}(z) \le 1$ instead of $\le 2 M$.
   - **Resolution**: `Papers.arxiv_2408_05809.theorem_1_4` proves the exact statement of Theorem 1.4 without assuming differentiability of $\varphi$, using the three-point convexity monotonicity inequality `ConvexOn.slope_mono_adjacent` on $w = 2|z_n| - 1 < |z_n| < |z_n| + R / \varphi(|z_n|)$ to bound $\varphi(|\phi_{z_n}(z)|) / \varphi(|z_n|) \le 2$, yielding the uniform spherical-derivative bound $2 M$.

2. **Lemma 2.1 partial converse (`main.tex:271-287`)**:
   - **Proof note**: `main.tex:275-287` infers that the holomorphic component families $\mathcal{H}_{\mathcal{F}}$ and $\mathcal{G}_{\mathcal{F}}$ are individually normal from normality of $\mathcal{F} = \{h + \overline{g}\}$ without justifying how normality transfers to components.
   - **Resolution**: Using the standing canonical normalization $g_n(z_0) = 0$ (`main.tex:107`) together with $\operatorname{Re}(h_n(z) g_n(z)) \ge 0$ on $\mathbb{D}$, the holomorphic open mapping theorem forces $h_n g_n \equiv 0$ on $\mathbb{D}$ (`eqOn_zero_or_eqOn_zero_of_re_nonneg`), so each $f_n$ equals $h_n$ or $\overline{g_n}$ on $\mathbb{D}$ and holomorphic Marty necessity yields the uniform compact spherical-derivative bound (`Papers.arxiv_2408_05809.lemma_2_1_converse_of_re_nonneg`).

3. **Lemmas 2.3, 2.4, and 2.5 (`main.tex:297-339`)**:
   - **Note**: Lemmas 2.4 and 2.5 state `≤ 3` and Lemma 2.3 states `≤ 4` (for sense-preserving harmonic mappings on $\mathbb{C}$), whereas Nevanlinna's Second Main Theorem implies the sharper bound `≤ 2` (`Papers.arxiv_2408_05809.lemma_2_4_sharp`). Both the sharp bound `≤ 2` and the stated paper bounds (`≤ 4`, `≤ 3`) are proved in `EssentialLemmas.lean`. Additionally, `main.tex:335` writes the relation for $h(z)$ using $\overline{\alpha h(0)} - |\alpha|^2 h(0)$ assuming $g(0) = 0$; `lemma_2_3_and_2_5_aux` uses the general constant $c = g(0) - \alpha h(0)$ valid without $g(0) = 0$, so `lemma_2_3_of_decomp` omits the redundant `g 0 = 0` hypothesis.
