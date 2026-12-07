# Transformers on Markov Data: Constant Depth Suffices (`arXiv:2407.17686v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, and theorems in
*Transformers on Markov Data: Constant Depth Suffices* (`arXiv:2407.17686v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or
external megatheorems.

## Formalization Notes

This file records two mathematical discrepancies encountered while formalizing the compiled source
of *Transformers on Markov Data: Constant Depth Suffices* (`arXiv:2407.17686v1`, Nived Rajaraman,
Marco Bondaschi, Kannan Ramchandran, Michael Gastpar, and Ashok Vardhan Makkuva), together with
their compiling counterexamples and adjusted formulations in `Papers.arxiv_2407_17686`.

---

### 1. Logarithmic-Depth Layer Count in Theorem 4.5 (`main.tex:672-674` vs. `appendix.tex:151-413`)

- **Compiled source statement (`main.tex:672-674`, Theorem 4.5)**:
  States that the conditional $k$-gram model can be represented by an attention-only transformer
  with relative position encodings, $L = \lceil \log_2(k + 1) \rceil$ layers, $1$ head per layer,
  and embedding dimension at most $2 k (S + 1) + S$.
- **Note**:
  In the proof (`appendix.tex:153-413`), $\ell^\star = \lceil \log_2(k + 1) \rceil$ layers of
  dyadic window doubling are required to aggregate a token window of size
  $k^\star = 2^{\ell^\star} \ge k + 1$ into the hidden representation (`appendix.tex:204-283`),
  after which one additional attention layer is required to perform the $k$-gram induction-head
  matching and value averaging (`appendix.tex:328-412`, where the final value matrix is indexed
  $\bm{W}_V^{(\ell^\star + 2)}$ on `appendix.tex:392`; compare also `constant-depth.tex:4`). Thus
  the construction uses $L = \lceil \log_2(k + 1) \rceil + 1$ layers rather than
  $\lceil \log_2(k + 1) \rceil$ layers.

  At $k = 1$, the unshifted formula evaluates to $\lceil \log_2(1 + 1) \rceil = 1$
  (`clog_two_one_add_one`). However, in a $1$-layer, $1$-head attention-only transformer with a
  fixed final query symbol, both the softmax denominator and the numerator of the pre-activation
  logit are affine-linear functions of the binary indicators of the preceding tokens, and no ratio
  of affine-linear functions on $\{0, 1\}^3$ can approximate `condKGram 1` within $\varepsilon =
  1 / 20$ across the eight length-$7$ sequences $(b_0, b_1, b_2, 0, 1, 0, 0)$ for any alphabet
  size $S \ge 2$ and any embedding dimension $d \in \mathbb{N}$. (Similarly, at $k = 7$,
  $\lceil \log_2(7 + 1) \rceil = 3$, whereas the construction satisfies Assumption 6.2 and
  Theorem 6.3 rules out $L = 3$ since $2^{3 - 1} = 4 \le 7 - 2$.)
- **Compiling counterexample**:
  `Papers.arxiv_2407_17686.not_attnOnlyRepresentsCondKGram_one_layer_one`
  (`Papers/arxiv_2407_17686/LogDepth.lean`) proves that for every $S \ge 2$ and every $d : \mathbb{N}$,
  `¬ AttnOnlyRepresentsCondKGram 1 S 1 d (fun _ ↦ 1)`.
- **Formalization**:
  `Papers.arxiv_2407_17686.theorem_logk` (`Papers/arxiv_2407_17686/LogDepth.lean`) proves that
  for every $k \ge 1$ and $S : \mathbb{N}$, $L = \lceil \log_2(k + 1) \rceil + 1$ layers and $1$
  head per layer in dimension $d = (2^{\lceil \log_2(k + 1) \rceil} + 1) S + \lceil \log_2(k + 1)
  \rceil + 1 \le 2 k (S + 1) + S$ uniformly represent `condKGram k` (with $k = 0$ handled at
  $L = 1$ in `attnOnlyRepresentsCondKGram_zero`).

---

### 2. Zero-Coordinate Edge Case in Claim 1 of Appendix E (`appendix.tex:822-834`)

- **Compiled source statement (`appendix.tex:822-834`, inside the proof of Lemma E.1)**:
  Given a nonzero vector $\bm{n} \in \ker \widetilde{\bm{M}}_{n,i}^\times$ scaled by its
  smallest-magnitude nonzero coordinate $\bm{n}_1$, the vector $\bm{w} = \bm{n}_1^{-1} \bm{n}$ has
  no nonzero coordinates in $(-1, 1)$. In Case II (`appendix.tex:829-834`), assuming $\bm{w}$ has
  at least one coordinate strictly outside $[-1, 1]$, Claim 1 (`appendix.tex:832-834`)
  asserts that the sign vector $\widetilde{\bm{n}} \in \mathcal{H}_k = \{\pm 1\}^k$ lies in
  $\mathrm{conv}(\mathcal{H}_k \cup \{\bm{w}\})$ and is not a vertex (extreme point) of that set.
- **Note**:
  Scaling by the smallest-magnitude *nonzero* coordinate permits $\bm{w}$ to retain zero
  coordinates. Whenever $\bm{w}$ has at least one zero coordinate $w_r = 0$, any sign completion
  $\widetilde{\bm{n}} \in \mathcal{H}_k$ takes value $\widetilde{n}_r \in \{\pm 1\}$ at coordinate
  $r$, so $\widetilde{n}_r w_r = 0 < 1 = \widetilde{n}_r^2$; consequently $\bm{w}$ cannot receive
  positive weight in any convex decomposition of $\widetilde{\bm{n}}$ over
  $\mathcal{H}_k \cup \{\bm{w}\}$, and $\widetilde{\bm{n}}$ remains an extreme point of
  $\mathrm{conv}(\mathcal{H}_k \cup \{\bm{w}\})$. Explicitly, for $k = 4$ and
  $\bm{w} = (2, 1, 0, 0) \in \ker M$ where $M \in \mathbb{R}^{4 \times 4}$ has rank $2 \le 4 - 2$,
  $|w_1| = 1$ is the smallest nonzero coordinate magnitude and $|w_0| = 2 > 1$, yet every
  $\widetilde{\bm{n}} \in \mathcal{H}_4$ with $\widetilde{n}_0 = \widetilde{n}_1 = 1$ strictly
  maximizes $z \mapsto \frac{1}{3} z_0 + z_1 + \widetilde{n}_2 z_2 + \widetilde{n}_3 z_3$ over
  $\mathcal{H}_4 \cup \{\bm{w}\}$ and is therefore an extreme point of
  $\mathrm{conv}(\mathcal{H}_4 \cup \{\bm{w}\})$.
- **Compiling counterexample**:
  `Papers.arxiv_2407_17686.claim_zero_coord_counterexample`
  (`Papers/arxiv_2407_17686/LowerBoundAttnOnly.lean`).
- **Adjusted formulation and unconditional validity of Lemma E.1**:
  1. `Papers.arxiv_2407_17686.claim_sign_mem_convexHull_not_extremePoints`
     (`Papers/arxiv_2407_17686/LowerBoundAttnOnly.lean`) proves Claim 1 under the sharp
     hypothesis that $\bm{w}$ has no zero coordinates ($\forall j,\, 1 \le |w_j|$ and
     $\exists j_0,\, 1 < |w_{j_0}|$).
  2. Crucially, the enclosing Lemma E.1 (`appendix.tex:804-806`) and all
     downstream conditional lower bounds (Theorem 6.3, Theorem 6.4,
     Theorem 6.5) hold **unconditionally as stated** without any extra hypothesis:
     normalizing $\bm{n} \ne 0$ by $\|\bm{n}\|_\infty$ gives $\bm{z} = \bm{n} / \|\bm{n}\|_\infty
     \in [-1, 1]^k$ with $\|\bm{z}\|_\infty = 1$, so $\bm{y} - \bm{z} \in [-1, 1]^k \setminus
     \{\bm{y}\} \subseteq \mathrm{conv}(\mathcal{H}_k)$ for $\bm{y} = \mathrm{signVec}(\bm{z}) \in
     \mathcal{H}_k$ (`lemma_lowrank`, `theorem_lb_general`, `theorem_lb_Llayer`,
     `theorem_lb_kheads`).

## Source & Attribution

- **Title**: *Transformers on Markov Data: Constant Depth Suffices*
- **Author(s)**: Nived Rajaraman, Marco Bondaschi, Kannan Ramchandran, Michael Gastpar, Ashok Vardhan Makkuva
- **Copyright**: Copyright © 2024 Nived Rajaraman, Marco Bondaschi, Kannan Ramchandran, Michael Gastpar, Ashok Vardhan Makkuva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17686 (`arXiv:2407.17686v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical definitions, intermediate lemmas, upper-bound constructions, and unconditional and
conditional lower-bound theorems in `arXiv:2407.17686v1` are proved under standard Lean axioms on
canonical shared carriers from `Mathlib` and `PaperLib` (`Finset.softmax`,
`NeuralNetwork.causalMask`, `NeuralNetwork.AffineLayer`, `NeuralNetwork.relu`,
`NeuralNetwork.coordMean`, `NeuralNetwork.coordVar`, `NeuralNetwork.layerNorm`, and
`CommunicationComplexity.InteractiveProtocol`). Yao's deterministic set-disjointness communication
lower bound cited in Appendix D is proved from first principles in
`PaperLib.Computability.CommunicationComplexity.SetDisjointness`.

Empirical gradient-descent training curves, attention heatmaps, and hyperparameter tables
(`main.tex` Section 3, `constant-depth.tex` Figure 4, and `appendix.tex` Sections F–G) are
experimental illustrations rather than mathematical theorems and are outside formalization scope.
Theorem 5.1 (`constant-depth.tex:8-29`) is formalized both for the standard Pre-LN `Figure 1`
architecture (`StandardTransformer`, `ConstantDepthStandard.lean`, `constant-depth.tex:6`,
`main.tex:476-535`) and for the rearranged Architecture 2 (`ModifiedTransformer`,
`ConstantDepth.lean`, `appendix.tex:416-663`).
Definition 4.3 is formalized via final-layer pre-softmax attention score
maximization at causal pairs $i \le n$ (`finalHeadScore`, `RealizesInductionHeadGlobal`,
`RealizesInductionHeadQuery`), matching `appendix.tex:735-737, 802-808, 922-929`.
In Theorem 6.1, `appendix.tex:685` writes the conditional trigram
formula conditioning on the trailing $2$ tokens (`condKGram 2`), yielding the stated bound
$T / 3 \le 2 p H + d p + 2$ when $3 \mid T$. `OneLayerModels.lean`, `OneLayerProtocol.lean`, and
`LowerBoundOneLayer.lean` formalize the $p$-bit $1$-layer transformer lower bound uniformly for
every Markov order $k \ge 2$ across general finite commutative $p$-bit accumulators
(`PBitsOneLayerTransformer`, `theorem_lb_1layer`, `theorem_lb_1layer_condKGram`, requiring no
overflow hypothesis), signed two's-complement modular arithmetic (`SignedOneLayerTransformer`,
`theorem_lb_1layer_signed`), real-valued $p$-bit codebooks (`CodebookOneLayerTransformer`,
`theorem_lb_1layer_codebook`), IEEE-style binary floating-point arithmetic (`BitFloat`,
`FloatOneLayerTransformer`, `theorem_lb_1layer_float`), and unsigned non-overflowing fixed-point
arithmetic (`QuantizedOneLayerTransformer`, `theorem_lb_1layer_unsigned`). Two statement
discrepancies in `arXiv:2407.17686v1` (the off-by-one layer count $\lceil \log_2(k + 1) \rceil + 1$
in Theorem 4.5 and the zero-coordinate edge case in Claim 1 of Appendix E) are documented with
compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2407_17686/Defs.lean` | Conditional $k$-gram model (`HistoryMatches`, `matchIndices`, `condKGram`), causal relative-position attention-only transformers (`RelPosHead`, `AttnOnlyLayer`, `AttentionOnlyTransformer`, `AttnOnlyRepresentsCondKGram`), position-only attention (`SatisfiesPosOnlyAttn`), and $k$-th order induction heads (`RealizesInductionHeadQuery`, `RealizesInductionHeadGlobal`). |
| `Papers/arxiv_2407_17686/SoftmaxApprox.lean` | Standard Pre-LN (`StandardLayer`, `StandardTransformer`, `StandardRepresentsCondKGram`) and rearranged (`ModifiedLayer`, `ModifiedTransformer`, `ModifiedRepresentsCondKGram`) causal transformers with ReLU feed-forward networks and coordinatewise layer normalization, plus quantitative and asymptotic `Finset.softmax` concentration lemmas. |
| `Papers/arxiv_2407_17686/WarmupAttentionOnly.lean` | Two-layer attention-only representations of conditional $1$-grams (`theorem_simple`, $d = 3 S + 2$) and conditional $k$-grams (`theorem_simple_k`, $d = (k + 2) S + k + 1$), plus the non-asymptotic $O(\log T)$-weight / $O(1 / T)$-error bound (`theorem_simple_k_quant`). |
| `Papers/arxiv_2407_17686/LogDepth.lean` | Single-head logarithmic-depth attention-only representation in $L = \lceil \log_2(k + 1) \rceil + 1$ layers and dimension $\le 2 k (S + 1) + S$ (`theorem_logk`), plus the $k = 1, L = 1$ impossibility counterexample (`not_attnOnlyRepresentsCondKGram_one_layer_one`). |
| `Papers/arxiv_2407_17686/ConstantDepth.lean` | Antipodal layer-normalization unit-norm reduction (`layerNorm_zero_antipodalVec_left`), the $3^{-k}$ normalized ternary-history separation bound (`lemma_normerror`), and the $3$-layer, $1$-head constant-depth `ModifiedTransformer` representation in dimension $12 S + 6 = O(S)$ (`theorem_main`). |
| `Papers/arxiv_2407_17686/StandardLayerHalf.lean` | Half-space antipodal lifting primitives, block layout, $k = 0$ exact construction, $3$-layer high-temperature parameter family (`stdConstDepthModel`), and ideal softmax limit lemmas for the `Figure 1` Pre-LN `StandardTransformer`. |
| `Papers/arxiv_2407_17686/ConstantDepthStandard.lean` | $3$-layer, $1$-head constant-depth `StandardTransformer` representation in dimension $12 S + 6 = O(S)$ (`theorem_main_standard`, `exists_constant_depth_standard_represents_condKGram`) and interior-probability non-vacuity witness (`exists_nonvacuous_constant_depth_standard_condKGram`). |
| `Papers/arxiv_2407_17686/OneLayerModels.lean` | Sequence-level $p$-bit $1$-layer transformer carriers: `PBitsOneLayerTransformer`, `SignedOneLayerTransformer` (`signedDecode`), `CodebookOneLayerTransformer` (`FitsInCodebook`), `BitFloat`/`FloatOneLayerTransformer` (`FitsInFloat`), and `QuantizedOneLayerTransformer` (`FitsInPBits`). |
| `Papers/arxiv_2407_17686/OneLayerProtocol.lean` | Yao's deterministic set-disjointness lower bound (`theorem_yao_lb`, `theorem_yao_lb_nonempty`), repeating motif sequences (`disjointnessSeq`), and interactive protocol simulations (`exists_protocol_of_pBitsOneLayerTransformer`, `exists_protocol_of_signedOneLayerTransformer`, `exists_protocol_of_codebookOneLayerTransformer`, `exists_protocol_of_floatOneLayerTransformer`, `exists_protocol_of_quantizedOneLayerTransformer`). |
| `Papers/arxiv_2407_17686/LowerBoundOneLayer.lean` | Unconditional size lower bounds against $p$-bit $1$-layer transformers (`theorem_lb_1layer`, `theorem_lb_1layer_condKGram`, and `_signed`/`_codebook`/`_float`/`_unsigned` variants) plus non-vacuity witnesses (`exists_quantizedOneLayerTransformer_fitsInPBits`, `exists_nonvacuous_theorem_lb_1layer`, `exists_nonvacuous_theorem_lb_1layer_signed`, `exists_nonvacuous_theorem_lb_1layer_float`). |
| `Papers/arxiv_2407_17686/LowerBoundAttnOnly.lean` | Zero-coordinate counterexample and adjusted formulation for Claim 1 of Appendix E (`claim_zero_coord_counterexample`, `claim_sign_mem_convexHull_not_extremePoints`), unconditional low-rank bilinear maximization impossibility (`lemma_lowrank`), and conditional size lower bounds on attention-only induction heads (`theorem_lb_general`, `theorem_lb_Llayer`, `theorem_lb_kheads`). |
