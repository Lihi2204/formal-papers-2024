# Algebraic Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Rodrigo Santos Monteiro**, *Algebraic Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces*, `arXiv:2412.11011v2` (`TCC-Arxiv.tex`).

## Formalization Notes

Source preprint: Rodrigo Santos Monteiro, *Algebraic Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces*, `arXiv:2412.11011v2` (`TCC-Arxiv.tex`).

The notes below record three statement discrepancies in the compiled text of `arXiv:2412.11011v2`, each verified in Lean 4 with a compiling counterexample on genuine mathematical carriers alongside the corresponding amended statement.

---

### 1. Order Characterization of Limit Modification (`TCC-Arxiv.tex:1329`, Section 2.2 `\label{modifiers}`)

- **Compiled source statement**: Following Definition `\label{symbol:limitMod}` (`TCC-Arxiv.tex:1323-1325`), line 1329 remarks that the limit modification $\sqcup(L)$ of a convergence space $\langle X, L \rangle$ is the *infimum* of all limit convergences on $X$ that are coarser than $L$.
- **Analysis**: Under Definition `\label{symbol:preconvergenceOrder}` (`TCC-Arxiv.tex:1028-1030`), $M \le L$ means $M$ is coarser than $L$ ($L(\varphi) \subseteq M(\varphi)$), with bottom element `Preconvergence.chaotic X` ($\lim \equiv X$, `TCC-Arxiv.tex:1060-1071`). Because `Preconvergence.chaotic X` is itself a limit convergence coarser than every $L$, the lattice infimum $\bigwedge \{M \mid M\text{ is a limit convergence and } M \le L\}$ collapses to `Preconvergence.chaotic X`; the finest limit convergence coarser than $L$ is instead the *supremum* $\bigvee \{M \mid M\text{ is a limit convergence and } M \le L\}$.
- **Lean counterexample and repair (`Papers/arxiv_2412_11011/Modifications.lean`)**:
  - Counterexample on Euclidean $\mathbb{R}$: `Papers.arxiv_2412_11011.Preconvergence.sInf_isLimit_le_eq_chaotic` and `Papers.arxiv_2412_11011.Preconvergence.limitModification_ofTopologicalSpace_real_ne_sInf`.
  - Repaired characterization: `Papers.arxiv_2412_11011.Preconvergence.IsConvergence.limitModification_eq_sSup` proves `L.limitModification = SupSet.sSup {M : Preconvergence X | M.IsLimit ∧ M ≤ L}`.

---

### 2. Codomain Isotonicity in Evaluation Continuity for Continuous Convergence (`TCC-Arxiv.tex:1419-1435`, Section 2.3 `\label{sec2.4}`)

- **Compiled source statement**: The unlabelled proposition at `TCC-Arxiv.tex:1419-1425` states for general preconvergence spaces $X$ and $Y$ (per `TCC-Arxiv.tex:1377`) that continuous convergence on $\mathcal{C}(X, Y)$ is the coarsest preconvergence making the evaluation map $\mathrm{ev} : \mathcal{C}(X, Y) \times X \to Y$, $\langle f, x \rangle \mapsto f(x)$, continuous.
- **Analysis**: Coarseness (`continuousConvergence ≤ M` whenever `ev` is continuous on `M × L_X`) holds unconditionally for all preconvergence spaces $X$ and $Y$. However, continuity of $\mathrm{ev}$ with respect to continuous convergence itself uses isotonicity of the codomain $Y$, as explicitly invoked inside both of the paper's proofs (`TCC-Arxiv.tex:1428`: *"Since the preconvergence on $Y$ is isotone, this proves that $\mathrm{ev}$ is continuous"*; `TCC-Arxiv.tex:1434`: passing to the diagonal subnet $\langle f_d(x_d) \rangle_d$ of $\langle f_d(x_{d'}) \rangle_{d, d'}$). When $Y$ is not isotone, $\mathrm{ev}$ can fail to be continuous on $\mathcal{C}(X, Y) \times X$.
- **Lean counterexample and repair (`Papers/arxiv_2412_11011/ContinuousConvergence.lean`)**:
  - Counterexample without codomain isotonicity: `Papers.arxiv_2412_11011.Preconvergence.not_isContinuous_eval_topOnlyBool` on `Preconvergence.topOnlyBool`.
  - Unconditional coarseness: `Papers.arxiv_2412_11011.Preconvergence.continuousConvergence_le_of_isContinuous_eval`.
  - Repaired evaluation continuity and universal equivalence under `L'.IsIsotone`: `Papers.arxiv_2412_11011.Preconvergence.IsIsotone.isContinuous_eval_continuousConvergence` and `Papers.arxiv_2412_11011.Preconvergence.IsIsotone.isContinuous_eval_iff_continuousConvergence_le`.

---

### 3. Stem Condition in the Planar Lollipop Limit Space (`TCC-Arxiv.tex:961, 1573, 2026`, Example `\label{lollipop}`)

- **Compiled source statement**: For a lollipop $X = L \cup C \subseteq \mathbb{R}^2$ (union of an affine line $L$ and a circle $C$ meeting at $L \cap C = \{p\}$, with stem $S = L \setminus \{p\}$ and countable dense subset $D \subseteq S$), clause (2)(ii) of Example `\label{lollipop}` (`TCC-Arxiv.tex:961`) defines $\lambda$-convergence at $x = p$ using $\varphi^\uparrow \# D$ (filter meshing) alongside $\varphi \to_{\mathbb{R}^2} p$, followed in clause (2)(iii) (`TCC-Arxiv.tex:962`) by closure under subnets of finite mixings of nets satisfying (i) ($C \in \varphi^\uparrow$ and $\varphi \to_{\mathbb{R}^2} p$) or (ii). Subsequent examples claim that $\mathrm{adh}_\lambda(S \setminus D) = S$ and $\langle X, \lambda \rangle$ is not topological (`TCC-Arxiv.tex:1573`), and that sequences in $S \setminus D$ approaching $p$ in $\mathbb{R}^2$ do not $\lambda$-converge to $p$, confining loops at $p$ to $C$ (`TCC-Arxiv.tex:2026`).
- **Analysis**: Because $D$ is dense in $S = L \setminus \{p\}$ and $p \in L \cap C \subseteq \overline{S}$, $p$ lies in the Euclidean closure of $D$, so the Euclidean neighborhood filter $\mathcal{N}_p$ on $X$ meshes with $D$ ($\mathcal{N}_p \# D$). Under literal clause (2)(ii), a net inducing $\mathcal{N}_p$ therefore $\lambda$-converges to $p$, and because clause (2)(iii) closes under subnets (refinements $\mathcal{F} \le \mathcal{N}_p$), *every* net in $X$ converging to $p$ in $\mathbb{R}^2$ $\lambda$-converges to $p$. Consequently, the literal preconvergence coincides with the Euclidean subspace topology on $X$, is topological, satisfies $p \in \mathrm{adh}(S \setminus D)$ (so $\mathrm{adh}(S \setminus D) \neq S$), and admits sequences in $S \setminus D$ converging to $p$. Replacing $\varphi^\uparrow \# D$ in clause (2)(ii) by $D \in \varphi^\uparrow$ (parallel to $C \in \varphi^\uparrow$ in clause (2)(i)) yields the intended non-topological limit space in which $\mathrm{adh}_\lambda(S \setminus D) = S$, $\mathrm{adh}_\lambda(S) = L$, adherence is non-idempotent, and every continuous path starting on $C$ remains in $C$.
- **Lean counterexamples and repair (`Papers/arxiv_2412_11011/LollipopSpace.lean`, `LollipopFundamentalGroup.lean`)**:
  - Literal meshing collapse and counterexamples: `Papers.arxiv_2412_11011.lollipopLiteralPreconvergence_eq_ofTopologicalSpace`, `isTopological_lollipopLiteralPreconvergence`, `basePt_mem_adherence_lollipopLiteral`, `adherence_stemSub_sdiff_denseSub_lollipopLiteral_ne`, and `exists_seq_stemSub_sdiff_denseSub_convergesNet_lollipopLiteral` (with concrete planar witness `stdTangentLine`, `Metric.sphere 0 1`, `stdBasePt`, `stdDenseStem`).
  - Repaired lollipop limit space (`D ∈ φ^↑`): `Papers.arxiv_2412_11011.lollipopPreconvergence`, `isLimit_lollipopPreconvergence`, `adherence_stemSub_sdiff_denseSub`, `adherence_stemSub`, `adherence_adherence_ne_adherence`, `not_isTopological_lollipopPreconvergence`, `not_isTopological_stdLollipop`, `LollipopSpace.path_mem_circleSub`, `LollipopSpace.fundamentalGroupMulEquivInt`, and `stdLollipopFundamentalGroupMulEquivInt`.

## Source & Attribution

- **Title**: *Algebraic Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces*
- **Author(s)**: Rodrigo Santos Monteiro
- **Copyright**: Copyright © 2024 Rodrigo Santos Monteiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11011 (`arXiv:2412.11011v2`, 2024-12-14); arXiv math.AT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical definition, construction, example, lemma, proposition, theorem, and corollary in Chapters 1–4 of `arXiv:2412.11011v2` is formalized inside `namespace Papers.arxiv_2412_11011` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero assumed open conjectures. Chapter 5 (`TCC-Arxiv.tex:2217-2244`) consists solely of informal remarks and open research directions on universal coverings and sheaves on limit spaces, with no mathematical theorems, propositions, lemmas, or corollaries to formalize.

Canonical upstream carriers are used throughout, including `Filter`, `Ultrafilter`, `TopologicalSpace`, `unitInterval`, `Circle`, `EuclideanSpace ℝ (Fin 2)`, `AffineSubspace`, `_root_.FundamentalGroupoid`, `_root_.FundamentalGroup`, and `CategoryTheory.Grpd` from `Mathlib`; `Circle.fundamentalGroupMulEquiv`, `TauCeti.EuclideanSpace.sphereHomeomorphCircle`, and `TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds` from `TauCeti`; and `IsProperFilterSets`, `IsUltrafilterSets`, `ConvergenceSpace`, and `CategoryTheory.ConvCat` from `PaperLib`.

Three statement discrepancies in `arXiv:2412.11011v2` (infimum vs. supremum in the order characterization of limit modification, isotonicity of the codomain for evaluation continuity of continuous convergence, and membership vs. meshing in clause (2)(ii) of the planar lollipop limit space) are documented alongside compiling counterexamples and adjusted formulations in `## Formalization Notes`. Minor typographical/notational normalizations in `TCC-Arxiv.tex` (pushforward filter direction `Filter.map (f i) ψ.inducedFilter = inducedNetFilter φ` at lines 1134 and 1161, cross-reference `\ref{seq}` at line 1268, image inclusion `H '' A ⊆ C` in Lebesgue's lemma at line 2086, and `(N ∩ M) ∪ {x₀}` at line 2205) are noted in the corresponding module headers.

## Module Map

| Module | Contents (`TCC-Arxiv.tex`) |
|:--- |:--- |
| `Papers/arxiv_2412_11011/Defs.lean` | Set-theoretic filters, upward closures, filter bases, sequence tail filters, FIP, meshing, preorder nets, bundled `Net X`, Aarnes–Andenaes subnets, net mixings, `Preconvergence`, `NetOperator`, convergence axioms, and bundled continuous maps (Ch. 1 & §2.1). |
| `Papers/arxiv_2412_11011/Filters.lean` | Neighborhood and tail filter examples, basis generation criteria, three-way ultrafilter equivalence, FIP ultrafilter lemma, pushforward/pullback bases, and filter characterizations of compactness and continuity (§1.1). |
| `Papers/arxiv_2412_11011/Nets.lean` | Tagged partitions and Riemann–Stieltjes sum nets, divisibility-order sensitivity on `ℕ+`, surjectivity of `Net.inducedFilter`, net characterizations of closure, openness, and continuity, subnet convergence, and universal net mixings (§1.2). |
| `Papers/arxiv_2412_11011/ConstructionsDefs.lean` | Fineness `CompleteLattice` on `Preconvergence X`, initial/final structures (`comap`, `induced`, `subspace`, `prod`, `pi`, `map`, `coinduced`, `quotient`, `coproduct`), inherence, topological/limit modifications, continuous convergence, adherence, compactness, convergence systems, `PrConvCat`, and `KentConvCat` (Ch. 2). |
| `Papers/arxiv_2412_11011/PreconvergenceBasic.lean` | Bijection `Preconvergence X ≃ NetOperator X`, filter characterizations of centered/isotone/stable axioms, equivalence `{L // L.IsLimit} ≃ ConvergenceSpace X`, convergence hierarchy (`IsTopological` → `IsPretopological` → `IsPseudotopological` → `IsLimit` → `IsKent` → `IsConvergence`), and sequential convergence `seqReal` / `SeqReal` on `ℝ` (§2.1). |
| `Papers/arxiv_2412_11011/InitialFinal.lean` | Universal properties of initial and final preconvergences, preservation of limit-space axioms under initial structures and suprema, and non-stability of the `[0, 1]` endpoint-identification quotient (§2.1). |
| `Papers/arxiv_2412_11011/Modifications.lean` | Properties of inherence and `L`-open sets, topological modification of `seqReal`, `PrConvCat.toTopCat ⊣ PrConvCat.fromTopCat`, limit modification `sSup` characterization (and `sInf` counterexample), and `KentConvCat.toConvCat ⊣ KentConvCat.fromConvCat` (§2.2). |
| `Papers/arxiv_2412_11011/ContinuousConvergence.lean` | Net and filter characterizations of continuous convergence, evaluation universal property under `L'.IsIsotone` (plus sharpness counterexample on `Bool`), exponential currying, composition continuity, adherence, closed sets, convergence covers, and compactness (§§2.3–2.4). |
| `Papers/arxiv_2412_11011/CircleIntervalExamples.lean` | Finite-tail chordal preconvergence `circleFiniteTail r` on `Circle` and its indiscrete topological modification, one-sided convergence `oneSidedHalf` at `1/2` on `unitInterval`, and the §3.1 path-concatenation / closed-pasting counterexample. |
| `Papers/arxiv_2412_11011/LollipopSpace.lean` | Planar lollipop geometry in `EuclideanSpace ℝ (Fin 2)` (plus concrete `StdLollipop`), literal meshing collapse analysis, repaired `lollipopPreconvergence` and `LollipopSpace`, non-idempotence of adherence (`adh(S \ D) = S`, `adh(S) = L`) and non-topologicality, path confinement to `C`, and circle subspace homeomorphism (`\label{lollipop}`, §2.4, §3.3). |
| `Papers/arxiv_2412_11011/HomotopyDefs.lean` | Piecewise concatenation `pathConcatFun`, `Preconvergence.Path`, `ConvergenceSpace.subspace` and topological-notions bridges, `ConvergenceSpace.Path`, `Homotopy`, `Homotopic`, `HoLimCat`, relative `Path.Homotopy`, and `ConvergenceSpace.FundamentalGroupoid` carrier (Ch. 3–4). |
| `Papers/arxiv_2412_11011/PastingHomotopy.lean` | Directed tail restrictions, subspace restriction/corestriction and local continuity, Monteiro's net-collapsing Pasting Lemma for closed binary covers of limit spaces, path concatenation `Path.trans`, curried/uncurried homotopies, homotopy equivalence and horizontal composition, and `Category HoLimCat` (§§3.1–3.2). |
| `Papers/arxiv_2412_11011/FundamentalGroupoid.lean` | Relative path homotopy operations, `[0, 3]` three-way pasting associativity and groupoid laws, `Groupoid (FundamentalGroupoid X)`, functor `Π : ConvCat ⥤ Grpd` and natural isomorphism with `TopCat ⥤ Grpd`, uncountable local image lemma, discreteness of `Π(SeqReal)`, `FundamentalGroup`, and product isomorphisms (§3.3). |
| `Papers/arxiv_2412_11011/LollipopFundamentalGroup.lean` | Loop and relative-homotopy corestriction to the lollipop circle subspace, group isomorphism `π₁(LollipopSpace, p) ≃* Multiplicative ℤ`, Cartesian square isomorphism `π₁(LollipopSpace × LollipopSpace, (p, p)) ≃* Multiplicative ℤ × Multiplicative ℤ`, and specializations to `StdLollipop` (§3.3). |
| `Papers/arxiv_2412_11011/VanKampen.lean` | Lebesgue number lemma for convergence systems, groupoid Seifert–van Kampen colimit theorem `vanKampenIsColimit` in `Grpd` for intersection-closed convergence covers of limit spaces, and Example 4.0.1 re-deriving `Π(SeqReal) ≅ Discrete SeqReal` via Seifert–van Kampen (Ch. 4). |
| `Papers/arxiv_2412_11011.lean` | Top-level umbrella module re-exporting the entire formalization. |
