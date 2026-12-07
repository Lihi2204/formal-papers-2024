# Rauzy Complexity and Block Entropy (`arXiv:2406.18383v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor typographical discrepancies in the compiled LaTeX source of Verónica Becher, Olivier Carton, and Santiago Figueira, *Rauzy complexity and block entropy* (`rauzydim_R2.tex`, `arXiv:2406.18383v2`), together with Lean counterexamples and the corrected statements formalized in `Papers.arxiv_2406_18383`.

---

### 1. Marginal Probability Subword Bracket Convention (Section 1, line 548)

#### Source Statement
In Section 1 (`rauzydim_R2.tex`, line 548), for $w = x[0:n)$ of length $n$, $1 \le \ell < n$, and $0 \le i \le \ell$, the unnumbered marginal probability display reads:
$$p(X_i^{n,\ell} = a) = \frac{|w[i : n - \ell + i]|_a}{n - \ell}.$$

#### Note
In Section 1 (lines 264–267), $w[r : s]$ denotes the **closed** subword from index $r$ to index $s$ inclusive (of length $s - r + 1$), whereas $w[r : s)$ denotes the **half-open** subword from index $r$ to $s - 1$ (of length $s - r$). The closed slice $w[i : n - \ell + i]$ has length $(n - \ell + i) - i + 1 = n - \ell + 1$ (and for $i = \ell$, its upper index $n - \ell + \ell = n$ exceeds the maximum valid index $n - 1$ of $w$). In contrast, `Proposition 2` (`\ref{prop:probabilities}`, line 711) states the general marginal formula with a half-open right bracket:
$$p(X_{i-j}^{n,\ell} = a_0, \dots, X_i^{n,\ell} = a_j) = \frac{|w[i-j : n - \ell + i)|_{a_0 \cdots a_j}}{n - \ell},$$
which for $j = 0$ yields the half-open slice $w[i : n - \ell + i)$ of length $n - \ell$.

#### Lean Counterexample
For $w = 01$ ($n = 2$), $\ell = 1$, $i = 0$, and $a = 0$, the closed slice $w[0 : 2 - 1 + 0] = w[0 : 1] = 01$ gives $|w[0 : 1]|_0 / (2 - 1) = 1 / 1 = 1$, whereas $X_0^{2,1}$ is a deterministic random variable on the single starting index $k \in \{0\}$ with $X_0^{2,1}(0) = w[0] = 0$ and the half-open slice $w[0 : 1) = 0$ gives $|w[0 : 1)|_0 / (2 - 1) = 1$, and for $w = 00$ ($n = 2$), $\ell = 1$, $i = 0$, $a = 0$, the closed slice $w[0 : 1] = 00$ gives $|00|_0 / 1 = 2 \neq 1 = p(X_0^{2,1} = 0)$:

```lean
import Papers.arxiv_2406_18383.BlockVariables

open Papers.arxiv_2406_18383

example :
    let w : List Bool := [false, false]
    let closedFreq : ℝ :=
      (InfiniteWord.wordOccurrenceCount [false] (wordSliceCC w 0 (2 - 1 + 0)) : ℝ) /
        ((2 - 1 : ℕ) : ℝ)
    let actualProb : ℝ :=
      ((blockSampleMeasure w.length 1).map (wordTupleRV w 1 0 0)).real {fun _ ↦ false}
    closedFreq = 2 ∧ actualProb = 1 ∧ closedFreq ≠ actualProb := by
  dsimp only
  have hclosed : InfiniteWord.wordOccurrenceCount [false] (wordSliceCC [false, false] 0 1) = 2 := by
    decide
  have hactual :
      InfiniteWord.wordOccurrenceCount (blockToWord (fun _ : Fin 1 ↦ false))
        (wordSlice [false, false] 0 1) = 1 := by
    decide
  rw [wordTupleRV_prob (w := [false, false]) (ℓ := 1) (s := 0) (j := 0) (by decide) (by decide)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_zero,
    Nat.reduceSub, hclosed, hactual, Nat.cast_ofNat, Nat.cast_one, div_one]
  norm_num
```

#### Amended Statement
Using the half-open subword slice $w[i : n - \ell + i)$,
$$p(X_i^{n,\ell} = a) = \frac{|w[i : n - \ell + i)|_a}{n - \ell},$$
which is proved as the $j = 0$ specialization of `Papers.arxiv_2406_18383.prop_probabilities` (`Proposition 2`, `\ref{prop:probabilities}`).

---

### 2. Cylinder-Measure Product Upper Index (Section 4, line 1062)

#### Source Statement
In Section 4 (`rauzydim_R2.tex`, line 1062), for a Markov chain with state space $Q$, symbol-labeled transition matrices $P^{(0)}, P^{(1)}$, stationary distribution $\pi$, and a finite word $w \in \mathbb{B}^*$ of length $|w|$, the cylinder probability $\mu([w])$ is written as:
$$\mu([w]) = \sum_{q_1, q_2, \dots, q_{|w|} \in Q} \pi(q_1) \prod_{j=1}^{|w|-1} P^{(w(j))}_{q_j q_{j+1}}.$$

#### Note
A word $w$ of length $|w|$ consists of $|w|$ symbols $w(1), \dots, w(|w|)$ (in $1$-based indexing) and corresponds to a path of $|w|$ transitions across $|w| + 1$ states $q_1, \dots, q_{|w|+1} \in Q$. With $|w|$ states and $|w| - 1$ transition factors, the final symbol $w(|w|)$ is omitted; in particular, for $|w| = 1$, the empty product $\prod_{j=1}^0$ equals $1$, giving $\mu([0]) = \mu([1]) = \sum_{q_1 \in Q} \pi(q_1) = 1$ and $\mu([0]) + \mu([1]) = 2 \neq 1$.

#### Lean Counterexample
For the uniform one-state Bernoulli Markov chain `bernoulliChain (1 / 2) _ _` ($Q = \{\star\}$, $\pi(\star) = 1$, $P^{(0)}_{\star,\star} = P^{(1)}_{\star,\star} = 1/2$) and $w = [0]$ ($|w| = 1$), the $|w| - 1$ formula assigns probability $1$ to both $[0]$ and $[1]$, whereas the $|w|$-transition cylinder probability `cylProb` gives $1/2$ for each and sums to $1$:

```lean
import Papers.arxiv_2406_18383.MarkovChain

open Papers.arxiv_2406_18383

example :
    let M := bernoulliChain (1 / 2) (by norm_num) (by norm_num)
    let w0 : List Bool := [false]
    let w1 : List Bool := [true]
    let truncatedFormula : List Bool → ℝ := fun _ ↦ ∑ q : Unit, M.stat q
    truncatedFormula w0 + truncatedFormula w1 = 2 ∧
      cylProb M w0 + cylProb M w1 = 1 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp [bernoulliChain]
    norm_num
  · rw [cylProb_bernoulliChain_half, cylProb_bernoulliChain_half]
    norm_num
```

#### Amended Statement
Summing over all $|w| + 1$ states $q_1, \dots, q_{|w|+1} \in Q$ with $|w|$ transition factors,
$$\mu([w]) = \sum_{q_1, \dots, q_{|w|+1} \in Q} \pi(q_1) \prod_{j=1}^{|w|} P^{(w(j))}_{q_j q_{j+1}},$$
which is formalized by `Papers.arxiv_2406_18383.cylProb` and proved to normalize over $\mathbb{B}^k$ in `Papers.arxiv_2406_18383.sum_cylProb_blockToWord`.

## Source & Attribution

- **Title**: *Rauzy complexity and block entropy* (arXiv metadata title: *Rauzy dimension and finite-state dimension*)
- **Author(s)**: Verónica Becher, Olivier Carton, Santiago Figueira
- **Copyright**: Copyright © 2025 Verónica Becher, Olivier Carton, Santiago Figueira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18383 (`arXiv:2406.18383v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This Lean 4 formalization proves all mathematical definitions, propositions, lemmas, corollaries, theorems, and constructive examples in Verónica Becher, Olivier Carton, and Santiago Figueira, *Rauzy complexity and block entropy* (`rauzydim_R2.tex`, `arXiv:2406.18383v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Specifically, the formalization covers:
1. **Conditional block entropy characterization (`Theorem 3` / `\ref{thm:hc_equals_h}`)**: Existence of the block-length limits $\underline{h}(x) = \lim_{\ell \to \infty} \underline{h}_\ell(x)$, $\overline{h}(x) = \lim_{\ell \to \infty} \overline{h}_\ell(x)$, $\underline{hc}(x) = \lim_{\ell \to \infty} \underline{hc}_\ell(x)$, and $\overline{hc}(x) = \lim_{\ell \to \infty} \overline{hc}_\ell(x)$, and the identities $\underline{h} = \underline{hc}$ and $\overline{h} = \overline{hc}$.
2. **Subadditivity under binary real addition (`Theorem 2` / `\ref{thm:subadditive}`)**: The negation-shift reduction (`Lemma 1` / `\ref{lem:simplification}`) and full subadditivity bounds $\underline{h}(x) - \overline{h}(y) \le \underline{h}(x+y) \le \underline{h}(x) + \overline{h}(y)$ and $\overline{h}(x) - \overline{h}(y) \le \overline{h}(x+y) \le \overline{h}(x) + \overline{h}(y)$ for modular real addition on $\mathbb{B}^{\mathbb{N}}$.
3. **Bounds relating Rauzy complexity and block entropy, and sharpness (`Theorem 1` / `\ref{thm:main}`, `Proposition 4` / `\ref{prop:sharp}`)**: The inequalities $2\underline{\gamma}(x) \le \underline{h}(x) \le \mathfrak{h}(\underline{\gamma}(x))$, $2\overline{\gamma}(x) \le \overline{h}(x) \le \mathfrak{h}(\overline{\gamma}(x))$, $2\underline{\beta}(x) \le \underline{h}(x) \le \mathfrak{h}(\underline{\beta}(x))$, and $2\overline{\beta}(x) \le \overline{h}(x) \le \mathfrak{h}(\overline{\beta}(x))$ for every $x \in \mathbb{B}^{\mathbb{N}}$, together with constructive generic sequences for Bernoulli and periodic-phase Markov chains proving sharpness for every $\alpha \in [0, 1/2]$ and $\varepsilon > 0$.
4. **Separation of forward and backward Rauzy complexities (`Proposition 1` / `\ref{prop:gamma-beta}`)**: The order-$(\ell+1)$ snake Markov chain construction (`Lemma 2` / `\ref{lem:snake}`), the word-frequency formula (`Lemma 3` / `\ref{lem:freqs2betagamma}`), and a generic sequence for the four-state Markov chain of Figure 2 (`\ref{fig:Markovchain}`) satisfying $\underline{\beta}(x) = \overline{\beta}(x) \le 9503/20736 < 11/24 \le \underline{\gamma}(x) = \overline{\gamma}(x)$, showing $\underline{\beta} \neq \underline{\gamma}$ and $\overline{\beta} \neq \overline{\gamma}$.

Two minor statement discrepancies in `arXiv:2406.18383v2` (the bracket convention in the unnumbered marginal display on line 548 and the upper product limit in the cylinder-measure formula on line 1062) are documented with Lean counterexamples in `## Formalization Notes`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2406_18383` and are re-exported by [Papers/arxiv_2406_18383.lean](Papers/arxiv_2406_18383/):

| Module | Mathematical Content |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2406_18383/Defs.lean) | Subword slicing (`wordSlice`, `wordSliceOC`, `wordSliceCC`), fixed-length block conversions (`wordToBlock`, `blockToWord`), finite-word and infinite-sequence Rauzy complexities ($\beta_\ell, \gamma_\ell, \underline{\beta}, \overline{\beta}, \underline{\gamma}, \overline{\gamma}$), antitonicity in $\ell$, base-2 binary entropy $\mathfrak{h}$, and non-aligned block entropies ($h_\ell, \underline{h}, \overline{h}$). |
| [BlockVariables.lean](Papers/arxiv_2406_18383/BlockVariables.lean) | Uniform block sample measure (`blockSampleMeasure`), sliding-window block random variables $X_0^{n,\ell}, \dots, X_\ell^{n,\ell}$, conditional block entropies ($\underline{hc}, \overline{hc}$), and modular binary real addition (`seqToReal`, `realToSeq`, `binaryAdd`, `binaryNeg`). |
| [CondEntropyEq.lean](Papers/arxiv_2406_18383/CondEntropyEq.lean) | Multi-variable chain rule, conditioning monotonicity, `Proposition 2` (`\ref{prop:probabilities}`), `Corollaries 1–4`, `Proposition 3` (`\ref{from_ell_prime_to_ell}`), block-length limit existence, and `Theorem 3` (`\ref{thm:hc_equals_h}`). |
| [Subadditive.lean](Papers/arxiv_2406_18383/Subadditive.lean) | Block entropy vanishing for eventually constant/dyadic sequences, `Lemma 1` (`\ref{lem:simplification}`), carry-bit entropy decomposition, and `Theorem 2` (`\ref{thm:subadditive}`). |
| [MainBounds.lean](Papers/arxiv_2406_18383/MainBounds.lean) | Binary conditional entropy sandwich in terms of Bayes error probability, word-reversal duality between $\beta_\ell$ and $\gamma_\ell$, and `Theorem 1`, item 1 (`\ref{thm:main}`). |
| [MarkovChain.lean](Papers/arxiv_2406_18383/MarkovChain.lean) | Finite-state symbol-labeled Markov chains (`LabeledMarkovChain`), transition path weights (`pathWeight`), stationary cylinder probabilities (`cylProb`), and one-state Bernoulli Markov chains (`bernoulliChain`). |
| [MarkovGeneric.lean](Papers/arxiv_2406_18383/MarkovGeneric.lean) | Generic binary sequences for Markov chains (`IsGenericFor`), asymptotic word-frequency limits, and constructive existence of generic and Borel normal sequences (`exists_generic_seq`, `exists_normal_seq`). |
| [Sharpness.lean](Papers/arxiv_2406_18383/Sharpness.lean) | Bernoulli upper-bound witness, periodic-phase Markov chain lower-bound witness, `Proposition 4` (`\ref{prop:sharp}`), and combined `Theorem 1` (`\ref{thm:main}`). |
| [GammaBetaDiff.lean](Papers/arxiv_2406_18383/GammaBetaDiff.lean) | Snake Markov chains (`SnakeState`, `snakeMarkovChain`), `Lemma 2` (`\ref{lem:snake}`), `Lemma 3` (`\ref{lem:freqs2betagamma}`), the four-state Markov chain of Figure 2 (`example4Chain`), and `Proposition 1` (`\ref{prop:gamma-beta}`). |

## Source-to-Lean Correspondence

All theorem, proposition, lemma, corollary, and figure labels below refer to `rauzydim_R2.tex` (`arXiv:2406.18383v2`):

| Source Item | Location | Lean Declaration (`Papers.arxiv_2406_18383.*`) |
|:--- |:--- |:--- |
| $\beta_\ell(w), \gamma_\ell(w), \underline{\beta}, \overline{\beta}, \underline{\gamma}, \overline{\gamma}$ | Section 1, lines 293–324 | `rauzyBetaWord`, `rauzyGammaWord`, `lowerRauzyBeta`, `upperRauzyBeta`, `lowerRauzyGamma`, `upperRauzyGamma` |
| `Proposition 1` (`\ref{prop:gamma-beta}`) | Section 1, line 365; Section 5, line 1217 | `prop_gamma_beta_witness`, `prop_gamma_beta` |
| $\occ{w}{u}, h_\ell(w), \underline{h}, \overline{h}, \mathfrak{h}(\alpha)$ | Section 1, lines 378–445 | `InfiniteWord.wordOccurrenceCount`, `blockEntropyWord`, `lowerBlockEntropy`, `upperBlockEntropy`, `binaryEntropy` |
| `Theorem 1` (`\ref{thm:main}`) | Section 1, line 460; Section 4, lines 964–1046 | `thm_main_part1`, `prop_sharp`, `thm_main` |
| `Theorem 2` (`\ref{thm:subadditive}`) | Section 1, line 498; Section 3, line 899 | `thm_subadditive_lower`, `thm_subadditive_upper`, `thm_subadditive` |
| $X_0^{n,\ell}, \dots, X_\ell^{n,\ell}$, $\underline{hc}, \overline{hc}$ | Section 1, lines 538–647 | `blockSampleMeasure`, `wordBlockRV`, `wordTupleRV`, `wordBlockJointEntropy`, `wordBlockCondEntropy`, `lowerCondBlockEntropy`, `upperCondBlockEntropy` |
| `Theorem 3` (`\ref{thm:hc_equals_h}`) | Section 1, line 667; Section 2, line 804 | `thm_hc_equals_h_lower`, `thm_hc_equals_h_upper`, `thm_hc_equals_h` |
| `Proposition 2` (`\ref{prop:probabilities}`) | Section 2, line 707 | `prop_probabilities` |
| `Corollary 1` (`\ref{cor:probi_probk}`) | Section 2, line 717 | `cor_probi_probk` |
| `Corollary 2` (`\ref{cor:conditionalEntropy}`) | Section 2, line 731 | `cor_conditionalEntropy` |
| `Corollary 3` (`\ref{cor:ell_prime}`) | Section 2, line 741 | `cor_ell_prime` |
| `Corollary 4` (`\ref{cor:H_ell_ell_prime}`) | Section 2, line 767 | `cor_H_ell_ell_prime` |
| `Proposition 3` (`\ref{from_ell_prime_to_ell}`) | Section 2, line 777 | `from_ell_prime_to_ell` |
| `Lemma 1` (`\ref{lem:simplification}`) | Section 3, line 881 | `lem_simplification_lower`, `lem_simplification_upper`, `lem_simplification` |
| `Proposition 4` (`\ref{prop:sharp}`) | Section 4, line 1047 | `prop_sharp` |
| Cylinder measure $\mu([w])$ & generic sequences | Section 4, lines 1060–1070 | `LabeledMarkovChain`, `pathWeight`, `cylProb`, `IsGenericFor`, `exists_generic_seq` |
| `Lemma 2` (`\ref{lem:snake}`) & snake Markov chain | Section 5, lines 1115–1164 | `SnakeState`, `snakeMarkovChain`, `lem_snake` |
| `Lemma 3` (`\ref{lem:freqs2betagamma}`) | Section 5, line 1168 | `lem_freqs2betagamma` |
| `Figure 2` (`\ref{fig:Markovchain}`) | Section 5, line 1194 | `example4Chain` |
