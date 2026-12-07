# Non-intersecting path explanation for block Pfaffians and applications into skew-orthogonal polynomials (`arXiv:2404.00281`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record compiled-source statement discrepancies identified while formalizing Zong-Jun Yao and Shi-Hao Li, *Non-intersecting path explanation for block Pfaffians and applications into skew-orthogonal polynomials*, `arXiv:2404.00281` (`stembridge_Mar29.tex`). For each item, the Lean 4 formalization adopts the mathematically sound amended statement and supplies a machine-checked counterexample refuting the literal printed formulation on non-degenerate objects satisfying all standing assumptions of the paper.

---

### 1. Section 2 (Lines 244–273): Confluent Mixed Multiple Orthogonal Polynomials (Proposition 2.7)

**Compiled source (`stembridge_Mar29.tex`, lines 250–272)**:
1. Lines 250–262 define determinantal functions $P_{\vec{a}-e_k,\vec{b}}(x)$ and $Q_{\vec{a},\vec{b}-e_l}(x)$ by replacing the final row of block $k$ (for $P$) or the final column of block $l$ (for $Q$) with $(1, x, \dots, x^{b_j-1})\omega_{2,j}(x)$ or $(1, x, \dots, x^{a_j-1})^\top \omega_{1,j}(x)$, respectively. Lines 270–271 then write the subscripts as $P_{\vec{a},\vec{b}}(x)$ and $Q_{\vec{a},\vec{b}}(x)$.
2. Lines 270–271 state orthogonality for $p = 0, \dots, a_j - 1$ for all $j = 1, \dots, k$ (and $p = 0, \dots, b_j - 1$ for all $j = 1, \dots, l$). Because only the last row `(k - 1, a_{k-1} - 1)` (in 0-indexed notation) or last column `(l - 1, b_{l-1} - 1)` is removed from the $N \times N$ moment matrix, column/row repetition gives vanishing only for the $N - 1$ indices strictly preceding that omitted entry (matching Daems and Kuijlaars, *J. Approx. Theory* 146 (2007), 91–114); at the final index `p = a_k - 1` of the last block $j = k$ (respectively `p = b_l - 1` of $j = l$), the integral evaluates to the full $N \times N$ moment determinant, which is nonzero in general.

**Formalization and counterexamples (`BiorthogonalMixedOrtho.lean`)**:
- Amended statements: `NonIntersectingWalks.mixedMultipleOrthoP_integral_eq_zero`, `NonIntersectingWalks.mixedMultipleOrthoQ_integral_eq_zero`, `NonIntersectingWalks.brownianMixedOrthoP_integral_eq_zero`, `NonIntersectingWalks.brownianMixedOrthoQ_integral_eq_zero` (assuming `blockSum j a + p + 1 < blockSum k a`, resp. `blockSum m b + q + 1 < blockSum l b`).
- Counterexamples: `NonIntersectingWalks.mixedMultipleOrthoP_last_ne_zero` and `NonIntersectingWalks.mixedMultipleOrthoQ_last_ne_zero` take $k = l = 1$, $a_0 = b_0 = 1$, and Gaussian weights $p(0, x; 1)$, $p(x, 0; 1)$, giving integral $p(0, 0; 2) = (2\sqrt{\pi})^{-1} \neq 0$.

---

### 2. Section 3 (Remark 3.3, Eq. (3.3), Lines 345–358): Skew-Symmetry Sign & Discrete Measure

**Compiled source (`stembridge_Mar29.tex`, lines 347–358)**:
1. **Line 353**: prints $\langle f_1(x), f_2(x)\rangle = -\langle f_1(x), f_2(x)\rangle$ instead of $-\langle f_2(x), f_1(x)\rangle$.
2. **Lines 355–357**: writes $w(x) = \sum \delta_{x \in I}$ inside the continuous Lebesgue integral $\int_{\mathbb{R} \times \mathbb{R}} f_1(x) f_2(y) \operatorname{sgn}(y - x) w(x) w(y)\, dx\, dy$. Interpreting $w$ as a pointwise indicator function on a finite set $\operatorname{pos}(I) \subset \mathbb{R}$ makes $w = 0$ Lebesgue almost everywhere, so the Lebesgue integral vanishes identically, whereas replacing $dx\, dy$ by the discrete atomic measure supported on $\operatorname{pos}(I)$ yields Eq. (3.2).

**Formalization and counterexamples (`PathPfaffianDefs.lean`, `StembridgeWitnessesAndErrata.lean`)**:
- Amended identities: `PathPfaffians.skewInner_swap` (`skewInner w f₁ f₂ = -skewInner w f₂ f₁`) and the discrete finite-sum formula `PathPfaffians.intervalPathGF2_eq_discreteSkewInner`.
- Counterexamples (`StembridgeWitnessesAndErrata.lean`):
  - `PathPfaffians.skewInner_printed_sign_counterexample` evaluates `skewInner` at unit weight on `brownianPsi α 1 0` and `brownianPsi α 1 1` (`α k = k`), obtaining `brownianQ 0 1 1 > 0`, giving a counterexample to `= -skewInner w f₁ f₂`.
  - `PathPfaffians.skewInner_diracWeight_counterexample` checks on `ladderDigraph 2` (`u = ![0, 1]`, `I = ![2, 3]`, unit weights) that Lebesgue integration against the pointwise finite-support indicator gives `0` even for exact interpolants of $h(u^{(i)}, \cdot)$, while `intervalPathGF2 = 1 ≠ 0`.

---

### 3. Section 3.4 (Lines 593–647): Odd Partition Function `Z_{2n+1}`, Propositions 3.12–3.13

**Compiled source (`stembridge_Mar29.tex`, lines 595–646)**:
1. **Lines 597 & 599 (`Z_{2n+1}`)**: line 597 prints upper limit `2N+1` in $\det(p(\alpha_j, x_k; T))_{j,k=1}^{2N+1}$ (for $N = 2n+1$), and line 599 prints $Q_{\mathbb{R}}(\alpha_k)$ instead of $-Q_{\mathbb{R}}(\alpha_k)$ in the bottom-left block of the $(2n+2) \times (2n+2)$ Pfaffian matrix, violating skew-symmetry whenever $Q_{\mathbb{R}}(\alpha_k) \neq 0$ (for Brownian heat kernels, $Q_{\mathbb{R}}(\alpha_k) = 1$).
2. **Lines 613–618 (Proposition 3.12, `P_{2n+1}`)**: prints columns/rows ordered `(Q_{2n}, \Psi_{2n}(x), v_{2n+2})` (swapping the last two blocks relative to $P_{2n}(x)$), placing $\psi_{2n+2}(x)$ above the diagonal in column `2n+2` instead of `-v_{2n+2}^\top` in column `2n+1`. With the printed ordering, $\langle P_{2n}, P_{2m+1} \rangle_{\mathbb{R}}$ fails to vanish for $n \neq m$.
3. **Lines 631–646 (Proposition 3.13, `R_{2n}` and `R_{2n+1}`)**: line 633 prints lowercase `-\psi_{2n+1}^\top(x)` for `-\Psi_{2n+1}^\top(x)`; line 638 omits transpose (`-\Psi_{2n+2}(x)`); lines 644–645 write `p(\alpha_m, x; T)` instead of `p(\alpha_m, y; T)` inside the $dy$ integral; and line 644 prints `\delta_{2n+1, m}` (`1`-indexed $m \le 2n+1$), whereas all first `2n+1` basis functions are already columns of $Q_{2n+1}$ (so those inner products vanish) and the non-zero $Z_{2n+2}/Z_{2n}$ pairing occurs at index `2n+2` (`2n+1` in 0-indexed Lean notation).

**Formalization and counterexamples (`SkewOrthogonalBrownian.lean`)**:
- Amended definitions & theorems: `SkewOrthogonal.oddSkewGram`, `SkewOrthogonal.brownianZOdd_eq_integral`, `SkewOrthogonal.skewOrthoPOdd`, `SkewOrthogonal.realSkewInner_skewOrthoPEven_odd`, `SkewOrthogonal.realSkewInner_partialSkewOrthoREven`, `SkewOrthogonal.realSkewInner_partialSkewOrthoROdd`.
- Counterexamples:
  - `SkewOrthogonal.skewOrthoPOddPrinted_counterexample` (`n = 0, m = 1`, `α k = k, T = 1`): evaluates `realSkewInner (skewOrthoPEven (brownianPsi α 1) 0) (skewOrthoPOddPrinted (brownianPsi α 1) 1) = 2 * brownianQ 0 3 1 ≠ 0`.
  - `SkewOrthogonal.partialSkewOrthoREven_printed_counterexample` (`n = 0, m = 0`, matching `1`-indexed $m = 1 = 2n+1$): evaluates `realSkewInner (partialSkewOrthoREven (brownianPsi α 1) 0) (brownianPsi α 1 0) = 0 ≠ brownianZEven α 1 1 / brownianZEven α 1 0 > 0`.

---

### 4. Section 4.1 (Lines 665–715, Theorem 4.3): Border Order & Eq. (4.4) Block Placement

**Compiled source (`stembridge_Mar29.tex`, lines 678 and 710–713)**:
1. **Line 678 (`\tilde{Q}_J`)**: defines the border vector $\tilde{Q}_J = (\tilde{Q}_J(v^{(j)}))_{1 \le j \le s}$ in ascending order $v^{(1)}, \dots, v^{(s)}$, whereas line 669 (`\tilde{Q}`), line 672 (`H`), and the vertex order $(u^{(1)}, \dots, u^{(r)}, v^{(s)}, \dots, v^{(1)})$ in Eq. (4.3) (`.eo`, lines 701–705) and Eq. (4.2) (`.oo`, lines 692–697) require the descending order $(\tilde{Q}_J(v^{(s+1-j)}))_{1 \le j \le s}$.
2. **Lines 710–713 (Eq. (4.4), `.oe` case where `r` is odd, `s` is even)**: prints the `3 × 3` block matrix with `Q_I` (`r × 1`) in block `(1, 2)`, `\tilde{Q}` (`s × s`) in block `(2, 2)`, and `0` in block `(3, 3)`. Whenever $s \neq 1$, the `(2, 2)` and `(1, 2)` dimensions are incompatible; even interpreting the `(2, 2)` entry as the `1 × 1` `0` block and placing `0` in `(3, 3)` yields Pfaffian `0` whenever `r = 1, s = 2`. The valid skew-symmetric block matrix places `0` (`1 × 1`) in `(2, 2)`, `[H; 0]` in `(1..2, 3)`, and `\tilde{Q}` (`s × s`) in `(3, 3)`.
3. **Minor proof notation notes**: line 742 writes `\mathscr{P}(J, v^{(i)})` twice instead of `\mathscr{P}(J, v^{(j)})` on the second path; line 774 writes `u^{(s+2-\ell)}` (which matches `s - \ell + 2` for 1-indexed `v^{(i)}` paired with `u^{(i + 1 - \ell)}` for `i = \ell, \dots, s`).

**Formalization and counterexamples (`TwoBlockPfaffians.lean`, `TwoBlockErrata.lean`)**:
- Amended definitions & theorems: `PathPfaffians.twoBlockQtildeCol`, `PathPfaffians.twoBlockMatrixOE`, and `PathPfaffians.pfaffian_twoBlockMatrix{EE,OE,EO,OO}_eq`.
- Counterexamples (`TwoBlockErrata.lean`):
  - `PathPfaffians.twoBlockQtildeColPrinted_eo_counterexample` (`ladderDigraph 3`, `r = 0, s = 3`): printed ascending `twoBlockQtildeColPrinted` gives Pfaffian `14 ≠ 6` on `.eo`.
  - `PathPfaffians.twoBlockQtildeColPrinted_oo_counterexample` (`ladderDigraph 4`, `r = 1, s = 3`): printed ascending `twoBlockQtildeColPrinted` gives Pfaffian `70 ≠ 30` on `.oo`.
  - `PathPfaffians.twoBlockMatrixOE_printed_zero_counterexample` (`ladderDigraph 3`, `r = 1, s = 2`): placing `0` in the `(3, 3)` block as printed gives Pfaffian `0 ≠ 1` on `.oe`.

---

### 5. Section 4.2 (Lines 821–942): Confluent `Z_{n_1,n_2}`, Propositions 4.4–4.5

**Compiled source (`stembridge_Mar29.tex`, lines 824, 910–911, 929–940)**:
1. **Line 824 (Eq. (4.7))**: prints `-H(v^{(i)}, u^{(j)})` in the `(2, 1)` block, where by definition `H(v^{(i)}, u^{(j)}) = \langle \psi_{2,i}, \psi_{1,j}\rangle_{\mathbb{R}} = -\langle \psi_{1,j}, \psi_{2,i}\rangle_{\mathbb{R}} = -(H^\top)_{ij}`. Thus `-H(v^{(i)}, u^{(j)}) = +(H^\top)_{ij}` breaks skew-symmetry; the valid skew-symmetric block is `-H^\top = (+H(v^{(i)}, u^{(j)}))`.
2. **Lines 910–911 (Proposition 4.4)**: omits alternating block-permutation signs:
   - Line 910 omits `(-1)^{n_2}` when `i = 1` (passing `n_2` columns of the second block).
   - Line 911 omits `(-1)^{n_2+1}` when `i = 1` and `-1` when `i = 2`.
   (Note also lines 910–911 write `p(y, a_i; T)`, which equals `p(a_i, y; T)` by Brownian kernel symmetry.)
3. **Lines 929–940 (Proposition 4.5)**:
   - Line 929 prints `\tilde{R}_{n_1+1,n_2}(x)` a second time instead of `\tilde{R}_{n_1,n_2+1}(x)`.
   - Line 932 prints `\tilde{Q}_{\mathbb{R}^2}(v^{(k)}, v^{(l)})` with transposed indices `(k, l)` relative to row `l`, column `k` in lines 924–925 and 931–932.
   - Lines 939–940 write `R_{\vec{n}+e_i}` instead of `\tilde{R}_{\vec{n}+e_i}`, omit the overall `-1` factor from Laplace expansion of the bordered matrix, print `Z_{\vec{n}+e_1}` instead of `Z_{\vec{n}+e_2}` on line 940, and state `\delta_{i, 2}` on line 940 even though `\tilde{R}_{n_1,n_2+1}` is only guaranteed orthogonal to the first $n_1$ functions of the first source (`i = 1, 1 \le j \le n_1`, so at `n_1 = 0`, pairing with `p(\cdot, a_1; T)` does not vanish).

**Formalization and counterexamples (`MultipleSkewOrthogonal.lean`)**:
- Amended definitions & theorems: `SkewOrthogonal.confluentSkewBlockMatrix`, `SkewOrthogonal.realSkewInner_multiSkewR_psi{₁,₂}`, `SkewOrthogonal.realSkewInner_multiSkewRStep{1,2}_psi{₁,₂}`, `SkewOrthogonal.multiPartialSkewR2`, `SkewOrthogonal.realSkewInner_multiPartialSkewR{1,2}_psi{₁,₂}`, and their Brownian specializations.
- Counterexamples:
  - `SkewOrthogonal.confluentSkewZ_printed_block_counterexample` (`MPrintedᵀ ≠ -MPrinted` for `ψ₁ 0 = p(0, ·; 1)`, `ψ₂ 0 = p(1, ·; 1)`).
  - `SkewOrthogonal.multiSkewR_printed_sign_counterexample` (`n₁ = 0, n₂ = 1`: `-Z_{1,1} < 0 < Z_{1,1}`) and `SkewOrthogonal.multiSkewRStep1_printed_sign_counterexample` (`n₁ = 1, n₂ = 0`: `-Z_{2,0} < 0 < Z_{2,0}`).
  - `SkewOrthogonal.multiPartialSkewR1_printed_counterexample` (`⟨\tilde{R}_{1,1}, p(·, 0; 1)⟩ = -Z_{1,1} ≠ Z_{1,1}`) and `SkewOrthogonal.multiPartialSkewR2_printed_counterexample` (`⟨\tilde{R}_{0,2}, p(·, 1; 1)⟩ = -Z_{0,2} ≠ Z_{1,1}` and `⟨\tilde{R}_{0,2}, p(·, 0; 1)⟩ = -2 p(1, 0; 2) ≠ 0`).

---

### 6. Section 5 (Lines 946–1092, Theorem 5.5, Eq. (5.2)): Swapped `I`/`J` Labels & Ascending `\tilde{Q}`

**Compiled source (`stembridge_Mar29.tex`, lines 949–970 and 1008–1028)**:
1. **Lines 949–970 & 1008–1023 (Swapped interval labels `I` and `J`)**: Sections 3–4, Definition 5.4 (line 1004), and the proof of Theorem 5.5 (lines 1039–1091) consistently orient paths from $u_k$ to $I_k$ and from $J_l$ to $v_l$, placing $J_1, \dots, J_n$ in the source configuration $T_\tau(\mathbf{u}_1, \dots, \mathbf{u}_m; J_1, \dots, J_n)$ and $I_1, \dots, I_m$ in the target configuration $\hat{T}_\tau(I_1, \dots, I_m; \mathbf{v}_1, \dots, \mathbf{v}_n)$, with diagonal blocks $Q_{I_k}$ and $\tilde{Q}_{J_l}$. Lines 949–970 and 1008–1023 (Eq. (5.2)) invert the letters $I$ and $J$ (writing $T_\tau(\mathbf{u}; I)$, $\hat{T}_\tau(J; \mathbf{v})$, $Q_{J_k}$, and $\tilde{Q}_{I_l}$).
2. **Line 1023 (Missing index reversal in `\tilde{Q}`)**: prints $\tilde{Q}_{I_l}(v_l^{(k)}, v_l^{(l)})_{1 \le k,l \le s_l}$ in ascending order $(k, l)$ instead of the descending order $\tilde{Q}_{J_l}(v_l^{(s_l + 1 - k)}, v_l^{(s_l + 1 - l)})$ needed for skew-symmetry sign compatibility with $H_{\mathbf{u}_i, \mathbf{v}_j} = (h(u_i^{(k)}, v_j^{(s_j + 1 - l)}))$ (lines 1025–1027) and the two-block case Eq. (4.1) (line 669).

**Formalization and counterexamples (`PathPfaffianDefs.lean`, `MultiBlockPfaffian.lean`, `StembridgeWitnessesAndErrata.lean`)**:
- Amended definitions & theorem: `PathPfaffians.blockPfaffianMatrix` and `PathPfaffians.pfaffian_blockPfaffianMatrix_eq_multiBlockPathGF` (`blockPfaffianMatrix_pfaffian_eq_multiBlockPathGF`).
- Counterexample (`StembridgeWitnessesAndErrata.lean`): `PathPfaffians.multiBlock_printed_swapped_and_unreversed_counterexample` on `ladderDigraph 4` (`m = n = 1, r = s = p = q = 2`, unit weights) proves `IsBlockDCompatible`, `IsBlockDSeparated`, and `multiBlockPathGF = 1 = (blockPfaffianMatrix ...).pfaffian`, while the unreversed `\tilde{Q}` matrix has Pfaffian `-1 ≠ 1` and swapping `I` and `J` gives Pfaffian `0 ≠ 1`.

## Source & Attribution

- **Title**: *Non-intersecting path explanation for block Pfaffians and applications into skew-orthogonal polynomials*
- **Author(s)**: Zong-Jun Yao, Shi-Hao Li
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2404.00281 (`arXiv:2404.00281v1`); DOI: https://doi.org/10.1016/j.aam.2024.102803; Advances in Applied Mathematics
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, remarks, and proof constructions in the compiled source `stembridge_Mar29.tex` (`arXiv:2404.00281`), organized across 25 Lean 4 modules under `Papers.arxiv_2404_00281` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

All combinatorics, digraphs, Pfaffians, Brownian heat kernels, and de Bruijn integrals build on shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`TauCeti.ArrowWalk`, `Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_id`, `Matrix.IsAlternating.pfaffian`, `Matrix.pfaffian`, `Matrix.upperOnesAlt`, `TauCeti.PerfectMatching`, `ProbabilityTheory.pfaffian`, `ProbabilityTheory.realSign`, `ProbabilityTheory.skewGram`, `ProbabilityTheory.debruijn_integral_eq_pfaffian`, and `ProbabilityTheory.brownianHeatKernel`).

**Scope notes**:
- Continuous-time stochastic process narratives (the Karlin–McGregor conditional-probability discussion around Eq. (2.2) in Section 2, the probability density Eq. (3.6) in Section 3.4, and the formal confluent limit in lines 805–814 of Section 4.2) are formalized via the paper's explicit Brownian transition-kernel determinants, ordered Weyl-chamber (`orderedChamber`) Andréief/de Bruijn integrals, and confluent monomial-kernel bases.
- Section 3.2's literature comparison quoting Ishikawa–Wakayama (*J. Combin. Theory Ser. A*, 2006, Theorems 4.3–4.4) is expository background contrasting their method with Stembridge's.
- Several printed formulas in Sections 2, 3, 3.4, 4.1, 4.2, and 5 contain typographical sign, index, ordering, or block-placement discrepancies; the theorems are formalized in amended form and every discrepancy is paired with a verified Lean counterexample on non-degenerate witnesses (see `## Formalization Notes`).

## Module Architecture

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| `PfaffianOneFactor` | Sec 3 (Eq. (3.4)) | `OneFactor`, `crossingNumber`, `oneFactorSign`, `oneFactorPfaffian_eq_pfaffian` |
| `PfaffianBlocks` | Sec 3–5 toolkit | Stembridge's 1-factor sign-change lemma (`oneFactorSign_swapVertices`), Laplace/block-Pfaffian toolkit (`skewBlock`, `pfaffian_skewBlock_zero_diag`), bridge to `ProbabilityTheory.pfaffian` |
| `LGVAndOrthogonal` | Sec 2 (Theorem 2.5, Eq. (2.2)) | `IsDCompatible`, LGV theorem, `Fin 4` witness, `brownianKernel`, Chapman–Kolmogorov integral, Andréief identity on `orderedChamber` |
| `BiorthogonalMixedOrtho` | Sec 2 (Propositions 2.6–2.7, L244–273) | General & Brownian biorthogonal functions (`biorthogonal_integral_eq`, `brownianBiorthogonal_integral_eq`), confluent mixed MOPs (`mixedMultipleOrtho{P,Q}_integral_eq_zero`), last-block counterexamples |
| `ViciousWalkersOPUC` | Sec 2 (L278–284) | Discrete-time vicious random walkers on `stepLattice` and `pmWalkLattice`, binomial determinant `viciousWalkers_count_eq_det_choose` |
| `UnitCircleOPUC` | Sec 2 (Proposition 2.8, L285–309) | Circle-integral binomial representation (`binomial_eq_circleIntegral`), Toeplitz moment matrix, OPUC determinantal orthogonality (`opucDetPoly_integral_mul_star_eq`), specialization to `(1 + z)^(2T) z^(-T)` |
| `PathPfaffianDefs` | Sec 3 (Eqs. (3.1)–(3.3), Remark 3.3) & Sec 5 setup | `intervalPathGF{1,2}`, `revIntervalPathGF{1,2}`, `skewInner`, `intervalPathGF2_eq_discreteSkewInner`, `BlockOrder`, `IsBlockDCompatible`, `IsBlockDSeparated`, `blockPfaffianMatrix`, `MultiBlockPathFamily`, `IsContinuousOneFactor` |
| `SkewOrthogonalBrownian` | Sec 3.4 (Propositions 3.12–3.13, L571–648) | `realSkewInner`, `oddSkewGram`, even/odd de Bruijn identities, `brownianZ{Even,Odd}`, Prop 3.12 (`skewOrthoP{Even,Odd}`), Prop 3.13 (`partialSkewOrthoR{Even,Odd}`), printed counterexamples |
| `PairedPathFamily` | Sec 5 proof step 1 | Exact 1-factor swap parity (`oneFactorSign_swapVertices_exact`), acyclic walk surgery (`spliceWalk`), `PairedPathFamily` |
| `BlockPathSwap` | Sec 5 proof step 2a | Collision pickers (`twoSmallest`), `swapUTails`, `swapVPrefixes`, weight preservation |
| `BlockPathInvolution` | Sec 5 proof step 2b | Two-stage sign-reversing involution `blockPathInvolution`, cancellation of intersecting paired families |
| `BlockPathContinuity` | Sec 5 proof step 3a | Equivalence of disjoint paired families and continuous 1-factors (`isContinuousOneFactor_of_uvPaired_iff`) |
| `BlockPfaffianExpansion` | Sec 5 expansion | Pfaffian expansion `pfaffian_blockPfaffianMatrix_eq_sum_pairedPathFamily` |
| `MultiBlockPfaffian` | Sec 5 (Theorem 5.5, Eq. (5.2)) | Crossing-number factorization `sum_oneFactorSign_compatible_eq_one`, Theorem 5.5 / Eq. (5.2) (`pfaffian_blockPfaffianMatrix_eq_multiBlockPathGF`, `blockPfaffianMatrix_pfaffian_eq_multiBlockPathGF`) |
| `MultipleSkewOrthogonal` | Sec 4.2 (Eq. (4.7), Propositions 4.4–4.5) | Confluent `Z_{n₁,n₂}`, `multiSkewR`, `multiSkewRStep{1,2}` (Prop 4.4), `multiPartialSkewR{1,2}` (Prop 4.5), Brownian specializations and printed counterexamples |
| `TwoBlockPathCore` | Sec 4.1 setup | `IsTwoBlockDCompatible`, `IsTwoBlockDSeparated`, consecutiveness and parity conservation for `TwoBlockPathFamily`, parity GFs `twoBlockParityGF` |
| `TwoBlockDigraphAux` | Sec 4.1 & 3.2 aux | `.ee` bridge to `MultiBlockPathFamily`, isolated-vertex lift `auxDigraph`, border GF identities |
| `TwoBlockUAugmentation` | Sec 4.1 odd-`u` reduction | `u`-side vertex augmentation (`uAugU`, `uAugI`), `twoBlockParityGF_uAug_{ee_eq_oe,eo_eq_oo}` |
| `TwoBlockVAugmentation` | Sec 4.1 odd-`v` reduction | `v`-side vertex augmentation (`vAugV`, `vAugJ`), `twoBlockParityGF_vAug_ee_eq_eo` |
| `TwoBlockPfaffians` | Sec 4.1 (Theorem 4.3, Eqs. (4.1)–(4.4)) | `twoBlockMatrix{EE,OE,EO,OO}`, all four parity theorems `pfaffian_twoBlockMatrix{EE,OE,EO,OO}_eq`, `r = s = 2` expansion |
| `TwoBlockWitnesses` | Sec 4.1 witnesses | Planar `rightUpGrid` crossing lemma, positive-weight witnesses for all four parities of Theorem 4.3 |
| `TwoBlockErrata` | Sec 4.1 formalization notes | `ladderDigraph` toolkit and positive-weight counterexamples to printed line 678 (`\tilde{Q}_J`) and lines 710–713 (Eq. (4.4)) |
| `StembridgeVOI` | Sec 3.2 (Definition 3.9, Theorem 3.11) | `IsStembridgeVOIDCompatible`, `StembridgeVOIFamily`, `stembridgeVOIGF_{even,odd}`, `stembridgeVOIGF_uAug_eq`, `stembridgeVOIGF_lgv_eq_det` |
| `StembridgeInterval` | Sec 3.1 (Theorem 3.7, Remark 3.8) | `StembridgePathFamily`, `stembridgePathGF_{even,odd,single,two}`, `RevStembridgePathFamily`, `revStembridgePathGF_{even,odd,single,two}` |
| `StembridgeWitnessesAndErrata` | Sec 3 & Sec 5 witnesses/formalization notes | Positive-weight `rightUpGrid` witnesses for Sec 3.1–3.2; counterexamples for Remark 3.3 / Eq. (3.3) (lines 353, 355–357) and Sec 5 (Theorem 5.5 / Eq. (5.2), lines 1019–1028) |
