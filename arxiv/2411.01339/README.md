# Cyclicity of Composition Operators on the Paley–Wiener Spaces (`arXiv:2411.01339v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Cyclicity of composition operators on the Paley-Wiener spaces"* by Pham Viet Hai, Waleed Noor, and Osmar Reis Severiano (`arXiv:2411.01339v4`).

## Formalization Notes

**Paper**: Pham Viet Hai, Waleed Noor, and Osmar Reis Severiano, *"Cyclicity of composition operators on the Paley-Wiener spaces"*, `arXiv:2411.01339v4` (https://arxiv.org/abs/2411.01339, DOI: https://doi.org/10.5802/crmath.765).

Below we record three minor statement and normalization notes encountered when formalizing `main.tex` on the canonical Paley–Wiener spaces `MeasureTheory.PaleyWienerSpace σ` ($B^2_\sigma$, $\sigma > 0$), together with compiling witnesses and the corresponding sharpened statements proved under standard Lean axioms.

---

### 1. Theorem 3.4(2) (`\label{cyclic vector}`, `main.tex:525–530`): Omitted Hypothesis $b \in \mathbb{R}$

#### Source statement
Under the standing hypotheses $\sigma > 0$ and $\phi(z) = z + b$ with $b \in \mathbb{C}$, Theorem 3.4 states that the reproducing kernels $(k_w)_{w \in \mathbb{C}}$ in $B^2_\sigma$ are:
1. all cyclic vectors for $C_\phi$ when $b \in \mathbb{C} \setminus \mathbb{R}$ or $0 < |b| < \pi / \sigma$, $b \in \mathbb{R}$, and
2. never cyclic for $C_\phi$ when $|b| = \pi / \sigma$.

#### Discrepancy and counterexample
Part (2) omits the hypothesis $b \in \mathbb{R}$ ($\mathrm{Im}(b) = 0$) that is introduced partway through the proof (`main.tex:535`: *"So now let $b \in \mathbb{R}$"*). Whenever $b \in \mathbb{C} \setminus \mathbb{R}$ has modulus $|b| = \pi / \sigma$, Part (1) applies and every reproducing kernel $k_w$ is in fact a cyclic vector for $C_\phi$. For instance, taking $\sigma = \pi > 0$ and $b = i \in \mathbb{C} \setminus \mathbb{R}$ gives $\|b\| = 1 = \pi / \pi$, yet every $k_w \in B^2_\pi$ (and in particular $k_0$) is cyclic for $C_{z+i}$.

- **Counterexample in Lean**: `Papers.arxiv_2411_01339.errata_thm_cyclic_vector_part2_counterexample` (`Papers/arxiv_2411_01339/KernelCyclicity.lean`).
- **Sharpened statements in Lean**: `Papers.arxiv_2411_01339.thm_cyclic_vector_part2_repaired` and `thm_cyclic_vector_part2_repaired'` (adding $\mathrm{Im}(b) = 0$, i.e., $b \in \mathbb{R}$, in `Papers/arxiv_2411_01339/KernelCyclicity.lean`), together with the two-way characterization across all $b, w \in \mathbb{C}$ in `Papers.arxiv_2411_01339.isCyclicVector_compOp_one_reproducingKernel_iff` (`Papers/arxiv_2411_01339/Cyclicity.lean`).

---

### 2. Proof of Proposition 3.1 (`\label{case a<1}`, `main.tex:475`): Fixed-Point Kernel $k_\alpha$

#### Source proof step
For $\phi(z) = a z + b$ with $a \in \mathbb{R}$, $0 < |a| < 1$, and $b \in \mathbb{C}$, the proof of Proposition 3.1 (`main.tex:475`) writes: *"For $C_\phi^*$ we show that every reproducing kernel $k_w$ is a cyclic vector. This is because $(C_\phi^*)^n k_w = C_{\phi^{[n]}}^* k_w = k_{\phi^{[n]}(w)}$ and $\phi^{[n]}(w)$ converges to the attractive fixed point $\alpha \coloneqq \frac{b}{1 - a}$ of $\phi$. So any $f \in B^2_\sigma$ orthogonal to the orbit of $k_w$ under $C_\phi^*$ must vanish on a sequence with a limit point and hence $f \equiv 0$."*

#### Discrepancy and counterexample
At the attractive fixed point $w = \alpha = \frac{b}{1 - a}$, the iterate sequence $\phi^{[n]}(\alpha) = \alpha$ is constant rather than a sequence of distinct points accumulating at $\alpha$. Consequently $(C_\phi^*)^n k_\alpha = k_\alpha$ for every $n \in \mathbb{N}$, so the linear span of the orbit of $k_\alpha$ is one-dimensional ($\mathbb{C} k_\alpha$) and cannot be dense in the infinite-dimensional space $B^2_\sigma$ ($\sigma > 0$). For every $w \ne \alpha$ (such as $w = \alpha + 1$), one has $\phi^{[n]}(w) - \alpha = a^n (w - \alpha) \ne 0$ and $\phi^{[n]}(w) \to \alpha$, so the identity theorem applies and $k_w$ is cyclic; thus the statement of Proposition 3.1 itself ($C_\phi^*$ is cyclic on $B^2_\sigma$) holds without modification.

- **Counterexample at $w = \alpha$ in Lean**: `Papers.arxiv_2411_01339.not_isCyclicVector_adjoint_compOp_reproducingKernel_attractiveFixedPoint` and concrete specialization `not_isCyclicVector_adjoint_reproducingKernel_zero_half` ($\sigma = \pi$, $\phi(z) = \frac{1}{2} z$, $w = 0$) in `Papers/arxiv_2411_01339/ComplexSymmetry.lean`.
- **Sharpened kernel equivalence and Proposition 3.1 in Lean**: `Papers.arxiv_2411_01339.isCyclicVector_adjoint_compOp_reproducingKernel_iff_of_abs_lt_one` ($k_w$ is cyclic for $C_\phi^*$ iff $w \ne \frac{b}{1 - a}$) and `prop_case_abs_lt_one` (`Papers/arxiv_2411_01339/ComplexSymmetry.lean`).

---

### 3. Section 2.1 Reproducing-Kernel Fourier Transform (`main.tex:241`, repeated at `main.tex:535`): Unitary $(2\pi)^{-1/2}$ Prefactor

#### Source formula
Section 2.1 (`main.tex:231–241`) equips $B^2_\sigma$ with $\|f\|^2 = \int_{-\infty}^\infty |f(t)|^2\,\mathrm{d}t$, defines $k_w(z) = \frac{\sin\sigma(z - \overline{w})}{\pi(z - \overline{w})}$, defines the unitary inverse Fourier transform onto $L^2[-\sigma, \sigma]$ by $(\mathfrak{F}^{-1} F)(z) \coloneqq \frac{1}{\sqrt{2\pi}} \int_{-\sigma}^\sigma F(t) e^{i z t}\,\mathrm{d}t$, and writes $(\widehat{k_w})(t) = e^{-i \overline{w} t}$ for $\widehat{f} \coloneqq \mathfrak{F} f$ (repeated at `main.tex:535`).

#### Discrepancy and counterexample
Evaluating $\mathfrak{F}^{-1}$ on $t \mapsto e^{-i \overline{w} t}$ gives $\frac{1}{\sqrt{2\pi}} \int_{-\sigma}^\sigma e^{i(z - \overline{w})t}\,\mathrm{d}t = \sqrt{2\pi}\,k_w(z)$ rather than $k_w(z)$ (at $\sigma = \pi$ and $w = z = 0$, $(\mathfrak{F}^{-1} 1)(0) = \sqrt{2\pi} \ne 1 = k_0(0)$, and $\|1\|^2_{L^2[-\pi, \pi]} = 2\pi \ne 1 = \|k_0\|^2_{B^2_\pi}$). The exact spectral formula under this unitary convention is $(\mathfrak{F} k_w)(t) = (2\pi)^{-1/2} e^{-i \overline{w} t}$. Because $(2\pi)^{-1/2}$ is a nonzero constant, $(\mathfrak{F} k_w)$ is cyclic for $\widehat{C}_\phi = M_{e^{i b t}}$ if and only if $t \mapsto e^{-i \overline{w} t}$ is cyclic, so Theorem 3.4(1) (`main.tex:535`) is unaffected.

- **Counterexample in Lean**: `Papers.arxiv_2411_01339.reproducingKernel_fourier_missing_two_pi_counterexample` (`Papers/arxiv_2411_01339/AdjointFormula.lean`).
- **Exact normalized identity in Lean**: `MeasureTheory.PaleyWienerSpace.coeFn_paleyWienerFourier_reproducingKernel` (`PaperLib/Analysis/Fourier/PaleyWienerSpace.lean`) and `Papers.arxiv_2411_01339.paleyWienerFourier_reproducingKernel_eq_smul_expIccLp` (`Papers/arxiv_2411_01339/KernelCyclicity.lean`).

---

*Historical literature note*: In `main.tex:163–164` and `main.tex:302–306`, the authors point out that an adjoint formula claimed in earlier literature — G. A. Chacón, G. R. Chacón, and J. Giménez, *Proc. Amer. Math. Soc.* **135** (2007), p. 2209, $(C_\phi^* f)(z) = \frac{1}{a} f\!\left(\frac{z - \overline{b}}{a}\right)$ for $0 < a < 1$ on $B^2_\pi$ — does not map $B^2_\pi$ into $B^2_\pi$ because $z \mapsto f((z - \overline{b})/a)$ has exponential type $\pi / a > \pi$ whenever $f$ has exact exponential type $\pi$. That observation of `arXiv:2411.01339v4` is formalized directly in `Papers/arxiv_2411_01339/Boundedness.lean` (`chacon_erroneous_adjoint_expGrowthType`, `chacon_erroneous_adjoint_not_hasExponentialTypeLE`, and `chacon_erroneous_adjoint_ne_adjoint_pi`).

## Source & Attribution

- **Title**: *Cyclicity of composition operators on the Paley-Wiener spaces*
- **Author(s)**: Pham Viet Hai, Waleed Noor, Osmar Reis Severiano
- **Copyright**: Copyright © 2025 Pham Viet Hai, Waleed Noor, Osmar Reis Severiano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01339 (`arXiv:2411.01339v4`, `arXiv:2411.01339v4`); DOI: https://doi.org/10.5802/crmath.765; Centre Mersenne (*C. R. Math. Acad. Sci. Paris*, DOI `10.5802/crmath.765`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every definition, intermediate identity, proposition, theorem, summary table entry, and proof in `arXiv:2411.01339v4` is formalized on the canonical entire Paley–Wiener reproducing kernel Hilbert spaces `MeasureTheory.PaleyWienerSpace σ` ($B^2_\sigma$, $\sigma > 0$) inside `namespace Papers.arxiv_2411_01339` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no open-conjecture or preprint hypotheses.

In particular, all classical background results invoked in the paper — the two-way Paley–Wiener theorem and sinc reproducing kernel theory on $B^2_\sigma$, the Levin–Boas radial `limsup` exponential-type formula, the half-plane Blaschke zero condition for $B^2_\sigma$, Carleman's exponential completeness theorem on $C[-\sigma, \sigma]$ and $L^2[-\sigma, \sigma]$, Garcia–Putinar complex symmetry via Hilbert conjugations, the Hilden–Wallen obstruction ruling out supercyclic normal operators on Hilbert spaces of dimension at least two, and the affine-symbol characterization of bounded composition operators on $B^2_\sigma$ — are proved from `Mathlib` and `TauCeti` under standard Lean axioms.

Three minor statement/normalization notes (notably the omitted $b \in \mathbb{R}$ hypothesis in Theorem 3.4(2), the fixed-point kernel $k_\alpha$ in the proof of Proposition 3.1, and the unitary $(2\pi)^{-1/2}$ factor in $\mathfrak{F} k_w$) are documented with compiling counterexamples and sharpened statements in `## Formalization Notes`.

## Module Architecture

### Reusable Prerequisites in `PaperLib/`

- `PaperLib/Dynamics/LinearDynamics/Cyclicity.lean`: cyclic and supercyclic vectors and operators (`Dynamics.IsCyclicVector`, `Dynamics.IsCyclic`, `Dynamics.IsSupercyclicVector`, `Dynamics.IsSupercyclic`), linear/antilinear conjugacy invariance, finite-degree polynomial obstructions, and the Hilden–Wallen theorem (`Dynamics.IsStarNormal.not_isSupercyclic`).
- `PaperLib/Analysis/InnerProductSpace/HilbertConjugation.lean`: antiunitary involutions (`HilbertConjugation`), $J$-symmetry (`HilbertConjugation.IsSymmetric`), complex symmetry (`HilbertConjugation.IsComplexSymmetric`), Garcia–Putinar orthonormal-basis symmetry equivalence, and transfer of cyclicity and supercyclicity between $T$ and $T^\dagger$.
- `PaperLib/Analysis/Fourier/PaleyWienerSpace.lean`: exponential type (`Complex.HasExponentialType`, `Complex.expGrowthType`, `Complex.HasExponentialTypeLE`), Phragmén–Lindelöf and Boas $L^2$-to-$L^\infty$ bounds, the classical two-way entire Paley–Wiener theorem, the separable RKHS `MeasureTheory.PaleyWienerSpace σ` ($B^2_\sigma$), unitary angular-frequency Fourier isomorphism `paleyWienerFourier`, sinc reproducing kernels `reproducingKernel`, and the Shannon orthonormal family.
- `PaperLib/Analysis/Fourier/PaleyWienerZeros.lean`: Levin–Boas radial maximum-modulus formula (`Complex.expGrowthType_eq_limsup_log_circleMaxNorm`) and half-plane Blaschke zero summability for $B^2_\sigma$ (`MeasureTheory.PaleyWienerSpace.summable_abs_im_div_one_add_norm_sq_of_zeros`).
- `PaperLib/Analysis/Fourier/CarlemanCompleteness.lean`: exponential elements and bounded multiplication operators (`ContinuousMap.expIcc`, `MeasureTheory.Lp.expIccLp`, `MeasureTheory.Lp.expMulCLM`, `MeasureTheory.Lp.expMulCLE`), Carleman's uniqueness and completeness theorems on $C[-\sigma, \sigma]$ and $L^2[-\sigma, \sigma]$ (`ContinuousMap.dense_span_expIcc_of_liminf_gt`, `MeasureTheory.Lp.dense_span_expIccLp_of_liminf_gt`), the bilateral Nyquist Hilbert basis (`MeasureTheory.Lp.nyquistHilbertBasis`), and Runge polynomial approximation of $e^{-i b t}$ on compact proper subintervals.

### Paper Formalization in `Papers/arxiv_2411_01339/`

- `Papers/arxiv_2411_01339.lean`: top-level umbrella module exporting the complete formalization.
- `Papers/arxiv_2411_01339/Defs.lean`: affine symbols (`affineSymbol`), closed-form iterate formula (`affineSymbol_iterate`, `\eqref{iterate}`), attractive fixed point (`attractiveFixedPoint`), bounded composition operator (`compOp`), iterate identities, and reproducing-kernel actions of $C_\phi$ and $C_\phi^\dagger$.
- `Papers/arxiv_2411_01339/AdjointFormula.lean`: weighted Fourier composition operators (`fourierCompOp`, `fourierCompOpAdjoint`), Proposition 2.1 (`\label{adjoint formula}`: `paleyWienerFourier_compOp`, `adjoint_fourierCompOp`, `paleyWienerFourier_adjoint_compOp`), $a = \pm 1$ specializations, and exact operator norm `opNorm_compOp`.
- `Papers/arxiv_2411_01339/Boundedness.lean`: closed-graph automatic continuity (`preservesPaleyWiener_iff_hasBoundedCompOp`), full two-way affine-symbol characterization (`hasBoundedCompOp_iff_exists_affineSymbol`, `\eqref{b1}` and `\eqref{symbol}`), and refutation of the Chacón–Chacón–Giménez adjoint formula (`chacon_erroneous_adjoint_ne_adjoint_pi`).
- `Papers/arxiv_2411_01339/ComplexSymmetry.lean`: Proposition 3.1 (`\label{case a<1}`: `prop_case_abs_lt_one` and sharp fixed-point kernel criterion `isCyclicVector_adjoint_compOp_reproducingKernel_iff_of_abs_lt_one`), Hilbert conjugation `paleyWienerConj` ($J_a$), Proposition 3.2 (`\label{normal}`: `prop_normal_of_eq_one_or_neg_one`), global symmetry/normality/self-adjointness/unitarity characterizations, and non-normal complex-symmetric witness (`exists_isComplexSymmetric_not_isStarNormal_compOp`).
- `Papers/arxiv_2411_01339/KernelCyclicity.lean`: Theorem 3.4 (`\label{cyclic vector}`: `thm_cyclic_vector_part1`, repaired `thm_cyclic_vector_part2_repaired`, and counterexample `errata_thm_cyclic_vector_part2_counterexample`).
- `Papers/arxiv_2411_01339/Cyclicity.lean`: essential injectivity of $t \mapsto e^{i b t}$ on $[-\sigma, \sigma]$ (`IsAeInjExpIcc`, `isAeInjExpIcc_iff_regime`), critical-Nyquist shell-weighted cyclic vector (`isCyclic_expMulCLM_of_im_eq_zero_of_norm_eq`), supercritical period-shift non-cyclicity (`not_isCyclic_expMulCLM_of_im_eq_zero_of_norm_gt`), Theorem 3.3 (`\label{cyclic}`: `isCyclic_compOp_iff`, `not_isSupercyclic_compOp`, `isCyclic_adjoint_compOp_iff`, `thm_cyclic`), global kernel cyclicity equivalence (`isCyclicVector_compOp_one_reproducingKernel_iff`), and Table 1 (`table_one_summary`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2411_01339`) | Module |
|:--- |:--- |:--- |
| Equations `\eqref{b1}`, `\eqref{symbol}` (`main.tex:133, 248`) | `affineSymbol`, `compOp`, `hasBoundedCompOp_iff_exists_affineSymbol`, `preservesPaleyWiener_iff_exists_affineSymbol` | `Defs.lean`, `Boundedness.lean` |
| Table 1 (`\label{tab:example}`, `main.tex:143–162`) | `table_one_summary`, `table_one_regime_witnesses_pi` | `Cyclicity.lean` |
| Equation `\eqref{iterate}` & fixed point (`main.tex:252–258`) | `iterateShift`, `affineSymbol_iterate`, `attractiveFixedPoint`, `tendsto_affineSymbol_iterate_attractiveFixedPoint`, `compOp_pow` | `Defs.lean` |
| Kernel adjoint identity $C_\phi^* k_w = k_{\phi(w)}$ (`main.tex:251`) | `adjoint_compOp_reproducingKernel`, `adjoint_compOp_pow_reproducingKernel` | `Defs.lean` |
| Proposition 2.1 (`\label{adjoint formula}`, `main.tex:271–301`) | `fourierCompOp`, `fourierCompOpAdjoint`, `paleyWienerFourier_compOp`, `adjoint_fourierCompOp`, `paleyWienerFourier_adjoint_compOp` | `AdjointFormula.lean` |
| Chacón–Chacón–Giménez adjoint refutation (`main.tex:302–306`) | `expGrowthType_reproducingKernel`, `chacon_erroneous_adjoint_not_hasExponentialTypeLE`, `chacon_erroneous_adjoint_ne_adjoint_pi` | `Boundedness.lean` |
| Proposition 3.1 (`\label{case a<1}`, `main.tex:473–476`) | `not_isCyclic_compOp_of_abs_lt_one`, `isCyclic_adjoint_compOp_of_abs_lt_one`, `not_isComplexSymmetric_compOp_of_abs_lt_one`, `prop_case_abs_lt_one`, `isCyclicVector_adjoint_compOp_reproducingKernel_iff_of_abs_lt_one` | `ComplexSymmetry.lean` |
| Conjugation $J_a$ (`main.tex:478`) | `paleyWienerConj`, `paleyWienerConj_apply` | `ComplexSymmetry.lean` |
| Proposition 3.2 (`\label{normal}`, `main.tex:487–504`) | `isSymmetric_paleyWienerConj_compOp`, `isComplexSymmetric_compOp_of_abs_eq_one`, `isStarNormal_compOp_iff_of_abs_eq_one`, `isSelfAdjoint_compOp_iff_of_abs_eq_one`, `compOp_mem_unitary_iff_of_abs_eq_one`, `prop_normal_of_eq_one_or_neg_one` | `ComplexSymmetry.lean` |
| Theorem 3.3 (`\label{cyclic}`, `main.tex:510–522`) | `isAeInjExpIcc_iff_regime`, `isCyclic_expMulCLM_iff`, `isCyclic_compOp_iff`, `not_isSupercyclic_compOp`, `isCyclic_adjoint_compOp_iff`, `thm_cyclic` | `Cyclicity.lean` |
| Theorem 3.4 (`\label{cyclic vector}`, `main.tex:525–540`) | `thm_cyclic_vector_part1`, `thm_cyclic_vector_part2_repaired`, `isCyclicVector_compOp_one_reproducingKernel_iff`, `errata_thm_cyclic_vector_part2_counterexample` | `KernelCyclicity.lean`, `Cyclicity.lean` |
