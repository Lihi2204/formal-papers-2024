# On the Behavior of Binary Block-Counting Functions Under Addition (`arXiv:2412.15851v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bartosz Sobolewski, *On the behavior of binary block-counting functions
under addition* (`arXiv:2412.15851v1`), formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three minor statement discrepancies encountered while formalizing Bartosz
Sobolewski, *On the behavior of binary block-counting functions under addition*
(`arXiv:2412.15851v1`, `Block_counting.tex`). None of the three
affects the validity or asymptotic order of the main result (Theorem 1.2). Each item below cites
the compiled source location in `arXiv:2412.15851v1`, exhibits a Lean counterexample on the paper's
actual carriers, and points to the amended theorem proved under standard Lean axioms.

---

### 1. Proposition 4.2(b) (Section 4.1, lines 508–518 & 601–604)

- **Source statement (`arXiv:2412.15851v1`, lines 516, 603)**: For $w \in \{\mathtt{0}^\ell,
  \mathtt{1}^\ell\}$ ($\ell = |w| \ge 2$), Proposition 4.2(b) states that $\mathcal{D}^w_t(k)$ is a
  finite union of arithmetic progressions from $\mathcal{F}_t$ whose common differences are at most
  $2^{2h(t) + |k| + \ell - 1}$, where $h(t) = |(t)_2|$.
- **Note**: In Case (II) of the proof (`Block_counting.tex`, line 603), for a
  carry-stopping word $u\mathtt{0}\mathtt{1}^s y$ ($|u| = \ell - 1$, $|y| = h$), subtracting
  $|u\mathtt{1}\mathtt{0}^s z|_w \le h - \ell + 2$ from $|u\mathtt{0}\mathtt{1}^s y|_w \ge s - \ell
  + 1$ gives $(s - \ell + 1) - (h - \ell + 2) = s - h - 1$, whereas line 603 writes $s - h + 1$
  (off by a factor of $4 = 2^2$ in the progression difference $2^{h + \ell + s}$). In addition, when
  $h < \ell - 1$, the term $|u\mathtt{1}\mathtt{0}^s z|_w = |u\mathtt{1}|_w + |z|_w$ is bounded by
  $1 + 0 = 1$ (or up to $\ell - 1$ for $h \le \ell - 2$) rather than $h - \ell + 2$.
- **Lean counterexamples (`Papers/arxiv-2412.15851/CarryPartition.lean`)**:
  - `Papers.arxiv_2412_15851.counterexample_prop_arith_prog_b_two`: for $w = \mathtt{11}$
    ($\ell = 2$), $t = 1$ ($h(1) = 1$), and $k = 0$, $n = 11 \in \mathcal{A}(\mathtt{1011})
    \subseteq \mathcal{D}^{\mathtt{11}}_1(0)$ has unique $\mathcal{F}_1$-progression difference
    $16 > 2^{2 \cdot 1 + 0 + 2 - 1} = 8$, and no dyadic progression of difference $\le 8$
    containing $11$ is contained in $\mathcal{D}^{\mathtt{11}}_1(0)$.
  - `Papers.arxiv_2412_15851.counterexample_prop_arith_prog_b_four`: for $w = \mathtt{1111}$
    ($\ell = 4$), $t = 1$ ($h(1) = 1$), and $k = 0$, $n = 239 \in
    \mathcal{A}(\mathtt{11101111}) \subseteq \mathcal{D}^{\mathtt{1111}}_1(0)$ has unique
    $\mathcal{F}_1$-progression difference $256 > 2^{2 \cdot 1 + 0 + 4 - 1} = 32$.
- **Formalized statement**: `Papers.arxiv_2412_15851.blockDiffSet_finite_union_of_const_word` and
  `blockDiffSet_finite_union_of_const_word_of_le` (`CarryPartition.lean`) prove that for
  $w \in \{\mathtt{0}^\ell, \mathtt{1}^\ell\}$, $\mathcal{D}^w_t(k)$ is a finite union of
  progressions from $\mathcal{F}_t$ with differences at most
  $2^{\max(2h(t) + |k| + \ell + 1,\, h(t) + |k| + 2\ell)}$. This bound plays the identical role in
  establishing the exact dyadic window count (`card_condBlockDiffSet_inter_range_two_pow` in
  `Density.lean`) and Lemma 5.2 (`tendsto_dyadic_condMean` in `FirstMoments.lean`).

---

### 2. Proposition C (Section 3, lines 348–357 & Section 8, line 2436)

- **Source statement (`arXiv:2412.15851v1`, lines 348–357)**: Proposition C states that for all
  $t \in \mathbb{N}$ satisfying $N^{\mathtt{01}}(t) \ge \ell + 3$, one has
  $|\gamma^w_t(\theta)| \le \exp(-L N^{\mathtt{01}}(t) \theta^2)$ with
  $L = \frac{\pi^2}{2^{\ell + 2}(\ell + 3)}$, without stating the fundamental-interval restriction
  $\theta \in [-\pi, \pi]$.
- **Mathematical discrepancies**:
  1. Because $\gamma^w_t(\theta)$ is $2\pi$-periodic with $\gamma^w_t(2\pi) = \gamma^w_t(0) = 1$,
     an unrestricted Gaussian decay bound on $\mathbb{R}$ cannot hold at $\theta = 2\pi$ for any
     $L > 0$ when $N^{\mathtt{01}}(t) \ge \ell + 3$. (Proposition C is only invoked on
     $\theta_0 \le |\theta| \le \pi$ in Section 3, line 397, and Lemma 8.1 explicitly assumes
     $\theta \in [-\pi, \pi]$.)
  2. In the proof of Proposition C (`Block_counting.tex`, Eq. (8.2), line 2436), the
     established matrix-product contraction for $\theta \in [-\pi, \pi]$ is
     $\|\Lambda_t(\theta)\|_\infty \le \bigl(1 - \frac{\theta^2}{2^{\ell + 2}\pi^2}\bigr)^{N^{\mathtt{01}}(t)/(\ell + 3)}$,
     which via $1 - x \le e^{-x}$ gives the constant
     $L = \frac{1}{2^{\ell + 2}\pi^2(\ell + 3)}$ with $\pi^2$ in the denominator rather than the
     numerator.
- **Lean counterexamples (`Papers/arxiv-2412.15851/CharFun.lean`)**:
  - `Papers.arxiv_2412_15851.counterexample_prop_char_fun_bound_periodicity`: for every word $w$
    with $|w| \ge 2$, every $t$ with $N^{\mathtt{01}}(t) \ge |w| + 3$, and every $L > 0$,
    $\|\gamma^w_t(2\pi)\| = 1 > \exp(-L N^{\mathtt{01}}(t)(2\pi)^2)$.
  - `Papers.arxiv_2412_15851.counterexample_prop_char_fun_bound_constant`: on $[-\pi, \pi]$
    itself, for $w = \mathtt{111}$ ($\ell = 3$), $t = 1365$ ($N^{\mathtt{01}}(1365) = 6 = \ell + 3$),
    and $\theta = \pi \in [-\pi, \pi]$, exact rational evaluation via Proposition 4.5 gives
    $\gamma^{\mathtt{111}}_{1365}(\pi) = \frac{1241}{24576} > \exp\bigl(-\frac{\pi^2}{2^5 \cdot 6}
    \cdot 6 \cdot \pi^2\bigr) = \exp(-\pi^4 / 32)$.
- **Formalized statement**: `Papers.arxiv_2412_15851.norm_charFun_le_exp` (`CharFun.lean`) proves
  $\|\gamma^w_t(\theta)\| \le \exp(-L N^{\mathtt{01}}(t)\theta^2)$ for all $\theta \in [-\pi, \pi]$
  and $N^{\mathtt{01}}(t) \ge |w| + 3$ with the explicit positive constant
  `charFunDecayConst w` $= \frac{1}{2^{|w| + 2}\pi^2(|w| + 3)}$, which directly yields the Section 3
  tail estimate (`norm_charFun_tail_integral_le` in `MainTheorem.lean`) and Theorem 1.2.

---

### 3. Single-Digit Reflection Note (Section 1, line 174)

- **Source statement (`arXiv:2412.15851v1`, line 174)**: Explaining why $w = \mathtt{0}$ reduces to
  $w = \mathtt{1}$, Section 1 notes that $d^{\mathtt{0}}_t(n) = -d^{\mathtt{1}}_t(n)$ whenever
  $(n)_2$ and $(n + t)_2$ have the same length (a set of density $1$), and writes
  $\delta^{\mathtt{0}}_t(j) = \delta^{\mathtt{1}}_t(j)$ for all $j \in \mathbb{Z}$.
- **Note**: Negating the difference $d^{\mathtt{0}}_t(n) = -d^{\mathtt{1}}_t(n)$
  reverses the sign of the level-set index, giving $\delta^{\mathtt{0}}_t(j) =
  \delta^{\mathtt{1}}_t(-j)$ (in agreement with Proposition 4.3 at $w = \mathtt{1}$,
  $\overline{w} = \mathtt{0}$). Because the Gaussian kernel $\exp(-j^2 / (2\kappa(t)))$ in
  equation `(1.1)` is even in $j$, the subsequent conclusion on line 174—that `(1.1)` holds with
  $\delta^{\mathtt{0}}_t(j)$ on the left-hand side—remains completely valid.
- **Lean counterexample (`Papers/arxiv-2412.15851/MainTheorem.lean`)**:
  - `Papers.arxiv_2412_15851.counterexample_singleton_zero_density_sign`: at $t = 1$ and $j = 1$,
    both $\mathrm{dens}\{n \in \mathbb{N} : N^{\mathtt{0}}(n + 1) - N^{\mathtt{0}}(n) = 1\}$ and
    $\delta^{\mathtt{0}}_1(1)$ equal $1 / 8$, whereas $\delta^{\mathtt{1}}_1(1) = 1 / 2$.
- **Formalized statement**: `Papers.arxiv_2412_15851.blockDiffDensity_singleton_false` and
  `hasAsymptoticDensity_rawBlockDiffSet_singleton_false` (`MainTheorem.lean`) establish
  $\delta^{\mathtt{0}}_t(j) = \delta^{\mathtt{1}}_t(-j)$ for all $t \in \mathbb{N}$ and
  $j \in \mathbb{Z}$.

## Source & Attribution

- **Title**: *On the behavior of binary block-counting functions under addition*
- **Author(s)**: Bartosz Sobolewski
- **Copyright**: Copyright © 2024 Bartosz Sobolewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.15851 (`arXiv:2412.15851v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2412.15851v1` (`Block_counting.tex`).
- **Open conjecture disclosure**: Cusick's binary sum-of-digits conjecture (Conjecture 1.1 in
  Section 1, stated as motivation in the paper and not assumed by any of its theorems) is
  formulated as the `Prop` definition `Nat.CusickConjecture` in
  `PaperLib/Data/Nat/CusickConjecture.lean` (with unconditional existence of `c_t`, scale
  invariance `c_{2t} = c_t`, and closed forms `c_0 = 1` and `c_{2^k} = 3 / 4`), and bridged to
  `blockCount [true]` in `Papers/arxiv-2412.15851/MainTheorem.lean`.
- **Statement repairs**: Three minor statement discrepancies in `arXiv:2412.15851v1`
  (Proposition 4.2(b), Proposition C, and the single-digit sign note on line 174) are documented
  with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Main Results

For any binary block `w : List Bool` of length `|w| ≥ 2` and shift `t : ℕ`, let
`N = blockCount [false, true] t` denote the number of maximal runs of `1`s in the binary expansion
of `t`, `blockDiffDensity w t k` (`δ^w_t(k)`) denote the asymptotic natural density of
`{n : ℕ | d^w_t(n) = k}`, and `blockVar w t` (`v^w_t`) denote the variance of `δ^w_t`:

- **Proposition A (`VarianceBounds.blockVar_bounds`)**:
  `4^{-(|w|-1)} N ≤ v^w_t ≤ (3(|w| + 2) / 2^{|w|-2}) N` for all `t : ℕ`.
- **Proposition B (`NormalApprox.norm_charFun_sub_gaussianCharFun_le`)**:
  `‖γ^w_t(θ) - exp(-(v^w_t / 2) θ^2)‖ ≤ K(θ₀) N |θ|^3` for all `θ ∈ [-θ₀, θ₀]` (`θ₀ > 0`), with
  explicit closed-form constant `normalApproxConst w θ₀`.
- **Proposition C (`CharFun.norm_charFun_le_exp`)**:
  `‖γ^w_t(θ)‖ ≤ exp(-L N θ^2)` for all `θ ∈ [-π, π]` and `N ≥ |w| + 3`, with explicit constant
  `charFunDecayConst w = 1 / (2^{|w|+2} π^2 (|w| + 3))`.
- **Theorem 1.2 (`MainTheorem.abs_blockDiffDensity_sub_gaussianMainTerm_le`,
  `MainTheorem.blockDiffDensity_sub_gaussianMainTerm_isBigO`,
  `MainTheorem.rawBlockDiffSet_density_sub_gaussianMainTerm_isBigO`)**:
  for each `k ∈ ℤ` (and uniformly in `k` with explicit constant depending only on `w`),
  `δ^w_t(k) = (2π v^w_t)^{-1/2} exp(-k^2 / (2 v^w_t)) + O((log N)^2 / N)` as `N → ∞`, both for the
  length-corrected difference `blockDiff w t` and for the unmodified difference
  `n ↦ N^w(n + t) - N^w(n)`.

## Section-to-Module Mapping

| Paper Section | Lean Module(s) | Key Contents |
|:--- |:--- |:--- |
| Section 1 (Conjecture 1.1, motivation) | `PaperLib/Data/Nat/CusickConjecture.lean`, `Papers/arxiv-2412.15851/Defs.lean`, `Papers/arxiv-2412.15851/MainTheorem.lean` | `Nat.CusickConjecture`, `Nat.cusickDensity`, Kummer identity, `|w| = 1` reflection |
| Section 2 & Section 4.1 (Notation, Lemma 4.1) | `Papers/arxiv-2412.15851/Defs.lean` | `binWordVal`, `canonicalBin`, `blockCount`, `blockDiff`, `blockDiff_no_carry`, `stepPhi`, `blockDiff_recurrence` |
| Section 4.1 (Partition `ℱ_t`, Prop. 4.2) | `Papers/arxiv-2412.15851/CarryPartition.lean` | `dyadicProg`, `carryPartition`, `symmCarryWordEquiv`, Prop. 4.2 & counterexamples |
| Section 4.1–4.2 (Densities, Props. 4.3–4.4, Cor. 4.6) | `Papers/arxiv-2412.15851/Density.lean` | `blockDiffDensity`, `condBlockDiffDensity`, Prop. 4.3, Prop. 4.4, finite moments (Cor. 4.6) |
| Section 4.2 (Matrices `A_t, B_t, C_t`, Lemma 4.7) | `Papers/arxiv-2412.15851/MatrixRecurrence.lean` | `charMatA`/`B`/`C`, `det_one_sub_charMatC_one`, `snakeProd_apply`, `realMatA_pow_apply` |
| Section 4.2 & Section 8 (Prop. 4.5, Lemma 4.8, Prop. C) | `Papers/arxiv-2412.15851/CharFun.lean` | `charFun`, Fourier inversion, Prop. 4.5, Lemma 4.8, Prop. C & counterexamples |
| Section 5 (First moments, Props. 5.1 & 5.4, Lemmas 5.2–5.3, Cor. 5.5) | `Papers/arxiv-2412.15851/FirstMoments.lean` | `condMean`, `blockMean_eq_zero`, dyadic limit & prefix-suffix overlap formulas |
| Section 6 (Prop. 6.1, Cor. 6.2, Lemma 6.4, Prop. 6.5) | `Papers/arxiv-2412.15851/SecondMoments.lean` | `blockVar`, `condSecondMoment`, `condVar`, parity recurrences, `|v_{t,j} - v_{t,k}| ≤ 16` |
| Section 6 (Lemma 6.3, Proposition A) | `Papers/arxiv-2412.15851/ForcingBounds.lean`, `Papers/arxiv-2412.15851/VarianceBounds.lean` | Exceptional word families, forcing-term bounds `q_t`, two-sided linear variance bounds |
| Section 3 & Section 7 (Lemma 7.1, Gaussian inversion/tails) | `Papers/arxiv-2412.15851/OrderThree.lean` | `orderThreeConst`, `expQuadRem3`, `gaussian_charFun_fourier_inversion`, `integral_exp_neg_mul_sq_Ioi_le` |
| Section 7 (Lemma 7.2, Proposition B) | `Papers/arxiv-2412.15851/NormalApprox.lean` | `gaussianCharFun`, `vecInfNorm_condCharFunApproxErrVec_le`, `norm_charFun_sub_gaussianCharFun_le` |
| Section 8 (Lemma 8.1, block matrix contraction) | `Papers/arxiv-2412.15851/BlockContraction.lean` | `norm_one_add_expI_pair_le`, `charBlockD`, `realBlockProd_row_dichotomy`, `exists_charLambdaProd_norm_le` |
| Section 1 & Section 3 (Theorem 1.2, Remark `(1.5)`) | `Papers/arxiv-2412.15851/MainTheorem.lean`, `Papers/arxiv-2412.15851.lean` | Truncated Fourier assembly, Theorem 1.2 (effective & `IsBigO`), main-term dominance |
