# A Split Fast Fourier Transform Algorithm for Block Toeplitz Matrix-Vector Multiplication (`arXiv:2406.17981v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Discrepancies identified between the compiled LaTeX source (`toeMul.tex`, `arXiv:2406.17981v1`) and the mathematically verified statements.

1. **Section II.A, line 168 vs. lines 176 & 188 (sign convention in phase-shift matrix $P$)**
   - **Compiled source**: Line 168 defines $P = \mathrm{diag}[1, \ldots, e^{i \pi k / n}, \ldots, -1]$, whereas the proof on line 176 sets $\tilde{\omega} = \exp(-i\pi/n)$ and line 188 obtains $\tilde{\omega}^{(2l+1)k} = \omega^{lk} \exp(-i\pi k / n)$.
   - **Note**: With the $1/n$-normalized forward DFT $\mathcal{F}(\mathbf{v})_l = \frac{1}{n} \sum_{k=0}^{n-1} v_k \exp(-2\pi i l k / n)$, evaluating the odd frequencies $2l+1$ of $\tilde{\mathbf{v}} = [\mathbf{v}, 0]$ yields $\frac{1}{2} \mathcal{F}(P \mathbf{v})_l$ precisely when $P = \mathrm{diag}(\exp(-i \pi k / n))$, and with this negative exponent its conjugate inverse $P^{\dagger}$ cancels the shift on the inverse DFT merge. Notice also that the displayed formula on line 184 writes $\exp(i l \pi / n)$ outside the sum over $k$ rather than $\exp(-i \pi k / n)$ inside the sum (while line 188 evaluates the sum using $\tilde{\omega}^{(2l+1)k}$).
   - **Formalization & resolution**: `Papers.arxiv_2406_17981.phaseShiftDiag` uses $P_{kk} = \exp(-i \pi k / n)$ (`phaseShiftEntry n k`), and `scaledDFT_zeroPad1D_odd` proves the exact odd-frequency splitting identity $\mathcal{F}_{2n}(\tilde{\mathbf{v}})_{2l+1} = \frac{1}{2} \mathcal{F}_n(P \mathbf{v})_l$.

2. **Section II.A, unnumbered display on line 204 (order of $\mathcal{F}^{-1}$ and $\overline{P}$ in branch merging)**
   - **Compiled source**: The unnumbered display on line 204 of `toeMul.tex` writes
     $$\tilde{\mathbf{v}} = \mathcal{F}^{-1}\!\left(\frac{1}{2}\bigl(\mathcal{F}(\mathbf{v}_{\text{even}}) + \overline{P}\mathcal{F}(\mathbf{v}_{\text{odd}})\bigr)\right),$$
     applying $\overline{P}$ in frequency space before $\mathcal{F}^{-1}$ (whereas Section II.B line 259 and Algorithm 1 line 228 merge after $\mathcal{F}^{-1}$ in physical space).
   - **Counterexample (`EvenOddDFT.lean`, `errata_eq204_counterexample`)**: Taking $n = 2$, $\mathbf{v}_{\text{even}} = (0, 0)$, and $\mathbf{v}_{\text{odd}} = (1, 0)$ gives a direct contradiction: applying $\overline{P}$ before $\mathcal{F}^{-1}$ produces non-real imaginary part $\frac{1}{4}$ at index $1$, differing from the physical-space merge $\frac{1}{2}(\mathbf{v}_{\text{even}} + P^{\dagger}\mathbf{v}_{\text{odd}})$.
   - **Formalization & repair**: `projFirstHalf_scaledIDFT_interleave_half` proves that the first $n$ coordinates of $\mathcal{F}_{2n}^{-1}\!\left(\frac{1}{2} \mathrm{interleave}(\mathcal{F}_n(\mathbf{v}_{\text{even}}), \mathcal{F}_n(\mathbf{v}_{\text{odd}}))\right)$ equal `mergeBranch1D n vEven vOdd` $= \frac{1}{2}(\mathbf{v}_{\text{even}} + P^{\dagger} \mathbf{v}_{\text{odd}})$.

3. **Section II.C, Eq. (1) (omitted factors of $2$ in the intermediate complexity ratio)**
   - **Compiled source**: Eq. (1) (lines 406–408 of `toeMul.tex`) states
     $$R_c = \frac{2^{d+1} s \log_2(2^d s) + 2^d s}{2(2^d - 1) s (2\log_2(n) + 1) + 2^d s},$$
     and simplifies this on line 408 to
     $$= \frac{d\log_2(2n) + 1}{(1 - 2^{-d})(2\log_2(n) + 1) + 1}.$$
   - **Counterexample (`Complexity.lean`, `errata_eq408_counterexample`)**: Dividing numerator and denominator of the first expression in Eq. (1) (line 406) by $2^d s$ preserves factors of $2$ on the first terms of both numerator and denominator; for $n = 2, d = 1$, the true ratio from line 406 is $R_c(2, 1) = \frac{5}{4}$, whereas the simplified expression in Eq. (1) (line 408) evaluates to $\frac{6}{5} \neq \frac{5}{4}$. (As $n \to \infty$, both expressions converge to $d / (2 - 2^{-d+1})$.)
   - **Formalization & repair**: `complexityRatio_eq` proves the exact simplified formula
     $$R_c(n, d) = \frac{2 d \log_2(2n) + 1}{2(1 - 2^{-d})(2\log_2(n) + 1) + 1},$$
     and `tendsto_complexityRatio_atTop` establishes the limit $\lim_{n\to\infty} R_c(n, d) = d / (2 - 2^{1-d})$.

4. **Section II.C, lines 434 & 437 (DFT reflection identities for symmetric and antisymmetric vectors)**
   - **Compiled source**: Line 434 states that $v_i = v_{n-i}$ ($i = 1, \dots, n-1$) implies $f_i = f_{n/2+i}$, and line 437 states that $v_i = -v_{n-i}$ implies $f_{i+n/2} = -f_i - 2 f_0$.
   - **Counterexamples (`EvenOddDFT.lean`, `errata_symm_halfShift_counterexample`, `errata_skewSymm_halfShift_counterexample`)**:
     - For $n = 6$ and $\mathbf{v} = (0, 0, 0, 1, 0, 0)$ ($v_i = v_{6-i}$ for $1 \le i \le 5$), $f_1 = \frac{1}{6} e^{-i\pi} = -\frac{1}{6}$ whereas $f_4 = \frac{1}{6} e^{-4 i \pi} = \frac{1}{6} \neq f_1$.
     - For $n = 4$ and $\mathbf{v} = (1, 0, 0, 0)$ ($v_i = -v_{4-i}$ for $1 \le i \le 3$), $f_l = \frac{1}{4}$ for every $l$, so $f_3 = \frac{1}{4} \neq -\frac{1}{4} - \frac{2}{4} = -\frac{3}{4}$.
   - **Formalization & repair**: `scaledDFT_palindromic_reflection` proves $f_{n-i} = f_i$ when $v_{n-i} = v_i$ ($1 \le i < n$), and `scaledDFT_antiPalindromic_reflection` proves $f_{n-i} = -f_i + 2 f_0$ when $v_{n-i} = -v_i$ ($1 \le i < n$). Note also that the two-level $8 \times 8$ array example on lines 453–462 displays the reflection pattern `0, 1, 2, 3, 4, 3, 2, 1` (with one extra zero column/row at index $4$ of size $2n = 8$, matching $f_{8-i} = f_i$, and an unaddressed `V^{11}` typo in the bottom-right entry where $f^{11}$ is intended).

## Source & Attribution

- **Title**: *A Split Fast Fourier Transform Algorithm for Block Toeplitz Matrix-Vector Multiplication*
- **Author(s)**: Alexandre Siron, Sean Molesky
- **Copyright**: Copyright © 2024 Alexandre Siron, Sean Molesky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17981 (`arXiv:2406.17981v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized mathematical claims, algorithms, complexity formulas, asymptotic limits, memory ratios, and Table I rational benchmarks from the compiled text of `toeMul.tex` (`arXiv:2406.17981v1`, lines 1–581 up to `\end{document}`) are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom `axiom` or `megatheorem` declarations and zero `sorry`s.

- **Non-theorem empirical content**: Section III (`Results`), Fig. 3, and the wall-clock timing comparisons in Section IV report experimental Julia/FFTW3 CPU benchmark measurements on random complex arrays and do not state mathematical theorems; these empirical runtime plots are outside mathematical formalization scope.

## Module Map

- [`Papers.arxiv_2406_17981.EvenOddDFT`](Papers/arxiv_2406_17981/EvenOddDFT.lean) — Diagonal phase-shift operator `phaseShiftDiag` ($P$) and conjugate inverse `invPhaseShiftDiag` ($P^{\dagger}$), $1/n$-normalized DFT `scaledDFT` and unnormalized IDFT `scaledIDFT` bridged to `Matrix.dftMatrix` / `Matrix.posDFTMatrix`, even-odd DFT splitting of zero-padded vectors (`scaledDFT_zeroPad1D_even`, `scaledDFT_zeroPad1D_odd`), physical-space inverse DFT branch merging (`mergeBranch1D`, `projFirstHalf_scaledIDFT_interleave_half`), palindromic and anti-palindromic Fourier reflection symmetries (`scaledDFT_palindromic_reflection`, `scaledDFT_antiPalindromic_reflection`), and counterexamples for Section II.A (unnumbered display on line 204) and Section II.C lines 434 & 437.
- [`Papers.arxiv_2406_17981.MultiBlockToeplitz`](Papers/arxiv_2406_17981/MultiBlockToeplitz.lean) — Dependent multilevel tensor indices `TensorIdx dims`, recursive `IsMultiBlockToeplitz` on `Matrix.IsBlockToeplitz`, negative-frequency DFT blocks `blockCirculantNegFreq`, 1-level block Toeplitz split-FFT factorization (`mulVec_blockToeplitz_eq_scaledDFT`, `mulVec_blockToeplitz_split_eq`), and multilevel Toeplitz frequency slicing `splitToeplitzFreq`.
- [`Papers.arxiv_2406_17981.SplitFFT`](Papers/arxiv_2406_17981/SplitFFT.lean) — Algorithm 1 primitives (`fftAlongHead`, `ifftAlongHead`, `sptBrn`, `mrgBrn`, `mulBrn`, `nxtId`), recursive branching execution `toeMulBrn` / `toeMul`, full multilevel correctness theorem `toeMul_eq_mulVec` (`toeMul dims T v = T *ᵥ v`), and an explicit non-symmetric 2-level ($2 \times 2$ blocks of $2 \times 2$) verification `toeMul_2x2_block_witness`.
- [`Papers.arxiv_2406_17981.Complexity`](Papers/arxiv_2406_17981/Complexity.lean) — Operational complexity $C_{\text{embed}}$ (`embedComplexity`) and $C_{\text{split}}$ (`splitComplexitySum_eq_splitComplexity`), ratio `complexityRatio` and its $n \to \infty$ limit $d / (2 - 2^{1-d})$ (`tendsto_complexityRatio_atTop`), general and symmetric/skew-symmetric peak memory ratios `memoryRatio` and `symmetricMemoryRatio`, Table I rational values for $d = 2, \dots, 6$ (`table_d2_values`–`table_d6_values`), and the finite-$n$ counterexample `errata_eq408_counterexample` to Eq. (1) (line 408).
- [`Papers.arxiv_2406_17981`](Papers/arxiv_2406_17981/) — Top-level root module importing all four submodules.
