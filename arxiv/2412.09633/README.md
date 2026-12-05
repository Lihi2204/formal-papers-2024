# Formalization of `arXiv:2412.09633v1`

Formalization in Lean 4 of Shantia Yarahmadian, Maryam Rahmani, and Michael Mazzola, *"A Novel Wavelet-base Algorithm for Reconstruction of the Time-Domain Impulse Response from Band-limited Scattering Parameters with Applications"* (`arXiv:2412.09633v1`, compiled LaTeX source `RYM10.tex`).

## Formalization Notes

All references below refer to compiled LaTeX source `RYM10.tex` (`arXiv:2412.09633v1`). Each mathematical discrepancy identified during formalization has a verified counterexample in `Papers/arxiv_2412_09633/ErrataCounterexamples.lean` or `Papers/arxiv_2412_09633/AlgorithmErrataCounterexamples.lean` and an amended statement in the main formalization modules under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 2.1, Eq. (3) (`RYM10.tex:107–109`): Sign in the Second Kramers–Kronig Relation

- **Source statement**: Eq. (2) gives $u(\omega) = \frac{1}{\pi} P \int_{-\infty}^{+\infty} \frac{v(\omega')}{\omega - \omega'}\, d\omega'$, and Eq. (3) writes $v(\omega) = \frac{1}{\pi} P \int_{-\infty}^{+\infty} \frac{u(\omega')}{\omega - \omega'}\, d\omega'$ with the same sign, under Eq. (1)'s inverse Fourier convention $f(t) = \frac{1}{2\pi} \int_{-\infty}^{+\infty} F(\omega) e^{i\omega t}\, d\omega$ (so $F(\omega) = \int_{-\infty}^{+\infty} f(t) e^{-i\omega t}\, dt$).
- **Note**: For a causal real-valued signal $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ ($\mathrm{supp}(f) \subseteq [0, \infty)$), the analytic continuation of $F(\omega) = u(\omega) + i v(\omega)$ lies in the lower half-plane, yielding the Hilbert/Riesz transform identity $\mathcal{R}_1 F = i F$ (where $\widehat{\mathcal{R}_1 g}(\xi) = -i\,\mathrm{sgn}(\xi)\hat{g}(\xi)$ matches $\frac{1}{\pi} P \int \frac{g(\omega')}{\omega - \omega'}\, d\omega'$). Taking real and imaginary parts gives $\mathcal{R}_1 v = u$ (matching Eq. (2)), while the second relation carries the opposite sign $\mathcal{R}_1 u = -v$.
- **Counterexample (`ErrataCounterexamples.lean`)**: On `causalExpSignal` ($f_0(t) = e^{-t}\mathbf{1}_{t \ge 0}$, whose spectrum is $(1 + i\omega)^{-1}$ with $u_0(\omega) = (1+\omega^2)^{-1}$ and $v_0(\omega) = -\omega(1+\omega^2)^{-1}$):
  - `erratum_eq3_rieszTransform_causalExpSignal` proves $v_0 \neq 0$ in $L^2(\mathbb{R})$, $\mathcal{R}_1 u_0 = -v_0$, and $\mathcal{R}_1 u_0 \neq v_0$.
  - `erratum_eq3_hilbertTransformPV_causalExpRealSpec` proves that pointwise at $\omega = 1$, the Cauchy principal value integral $\frac{1}{\pi} P \int_{-\infty}^{+\infty} \frac{u_0(\omega')}{1 - \omega'}\, d\omega'$ converges to a strictly positive value whereas $v_0(1) = -1/2 < 0$.
- **Formalization**: `kramersKronig_rieszTransform_of_causal` and `kramersKronig_rieszTransform_causalExpSignal` in `ContinuousWaveletSpectrum.lean` prove $\mathcal{R}_1 F = i F$, $\mathcal{R}_1 v = u$, and $\mathcal{R}_1 u = -v$.

---

### 2. Section 2.2 (`RYM10.tex:114`): Eigenvalue Modulus vs. Passivity for Non-Normal Scattering Matrices

- **Source statement**: Section 2.2 states that in an $N$-port scattering matrix $S$, if all eigenvalues have magnitude less than $1$, then $S$ belongs to a passive component, and suggests enforcing passivity by dividing $S$ at offending frequencies by the maximum eigenvalue modulus.
- **Note**: Passivity of a linear $N$-port scattering matrix $S \in \mathbb{C}^{N \times N}$ requires $\Vert S a \Vert_2 \le \Vert a \Vert_2$ for all $a \in \mathbb{C}^N$ (equivalently $\Vert S \Vert_{\mathrm{op}} \le 1$, or $I - S^* S \succeq 0$). For normal matrices ($S^* S = S S^*$), having all eigenvalues satisfy $|\mu| \le 1$ implies $\Vert S \Vert_{\mathrm{op}} \le 1$, whereas for non-normal (even complex-symmetric reciprocal, $S^T = S$) matrices, the operator norm $\Vert S \Vert_{\mathrm{op}}$ can strictly exceed $1$ even when every eigenvalue satisfies $|\mu| < 1$. Moreover, dividing by the maximum eigenvalue modulus ($< 1$) increases $\Vert S \Vert_{\mathrm{op}}$ further and does not restore passivity.
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_sec2_2_passivity` constructs the reciprocal $2 \times 2$ matrix
  $$S = \begin{pmatrix} \frac{1}{2} + i & 1 \\ 1 & \frac{1}{2} - i \end{pmatrix}$$
  (`nonPassiveSymmetricMatrix`), proving $S^T = S$, every eigenvalue equals $\mu = 1/2$ ($|\mu| = 1/2 < 1$), yet $\neg\mathrm{IsPassiveScattering}\, S$, $\neg(I - S^* S).\mathrm{PosSemidef}$, and $\neg\mathrm{IsPassiveScattering}\, ((|1/2|)^{-1} S)$.
- **Formalization**: `isPassiveScattering_of_isStarNormal_of_eigenvalues_norm_le_one` proves the eigenvalue criterion under the normality hypothesis $S^* S = S S^*$, and `normalizePassiveScattering` / `isPassiveScattering_normalizePassiveScattering` normalize by $\max(\Vert S \Vert_{\mathrm{op}}, 1)$ in `ContinuousWaveletSpectrum.lean`.

---

### 3. Section 5.1, Eq. (7) (`RYM10.tex:178`): Wavelet Admissibility vs. Compact Support

- **Source statement**: Section 5.1 writes "$C_\psi$ is the admissible constant and should satisfy $0 < C_\psi < \infty$, in other words it should be a function with compact support."
- **Note**: Admissibility ($0 < C_\psi < \infty$ with $L^2(\mathbb{R})$ admissibility integrability, implying $\hat{\psi}(0) = 0$ when $\psi \in L^1(\mathbb{R})$) neither implies nor is implied by compact support in time. A continuous, compactly supported function with nonzero mean violates $\hat{\psi}(0) = 0$ and fails admissibility, while an admissible bandlimited wavelet cannot have compact support in time by the Paley–Wiener uncertainty obstruction.
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_sec5_1_admissible_vs_compactSupport` proves both directions:
  1. `bartlettWindow 1` is continuous, compactly supported, integrable, and has strictly positive $L^2$ norm, yet fails admissibility (`¬ IsAdmissibleWavelet`);
  2. `Real.bandlimitedTest` satisfies `IsAdmissibleWavelet`, yet fails `HasCompactSupport` (`not_hasCompactSupport_bandlimitedTest`).
- **Formalization**: Explicit admissibility predicates `IsAdmissibleWavelet` and `IsAdmissibleWaveletLp` (with `isAdmissibleWavelet_bandlimitedTest` as witness) replace compact support in `ContinuousWaveletSpectrum.lean` and `PaperLib.Analysis.Fourier.ContinuousWavelet.Moyal`.

---

### 4. Section 5.3, Eq. (12) (`RYM10.tex:222–228`): Limit Directions in Truncated Wavelet Reconstruction

- **Source statement**: Eq. (12) writes the truncated CWT reconstruction convergence limit with limit directions $A_1 \to \infty$, $A_2, B \to \infty$, $\Omega_1 \to +\infty$, $\Omega_2 \to -\infty$ (and omits the synthesis atom $\psi^{a,b}$ inside the outer integral).
- **Note**: In the truncation box $\{A_1 \le |a| \le A_2, |b| \le B\}$ and frequency band $[\Omega_1, \Omega_2]$, taking $A_1 \to +\infty$ (for fixed $A_2$) or taking $\Omega_1 \to +\infty, \Omega_2 \to -\infty$ makes the integration domain empty ($\Omega_2 < \Omega_1$ or $A_2 < A_1$), collapsing the truncated reconstruction operator to $0$. The intended domain expansion requires $A_1 \to 0^+$, $A_2 \to +\infty$, $B \to +\infty$, $\Omega_1 \to -\infty$, and $\Omega_2 \to +\infty$.
- **Counterexample (`ErrataCounterexamples.lean`)**: On the admissible test signal `bandlimitedWavelet` ($t \mapsto \mathrm{Real.bandlimitedTest}(t) \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, nonzero in $L^2(\mathbb{R})$ by `norm_toLp_bandlimitedWavelet_pos`), `erratum_eq12_literal_limits` proves that the $L^2$-error norm fails to tend to $0$ both under the joint limit $(A_1, A_2, B, \Omega_1, \Omega_2) \to (+\infty, +\infty, +\infty, +\infty, -\infty)$ and as $A_1 \to +\infty$ for any fixed $A_2, B, \Omega_1, \Omega_2$.
- **Formalization**: `reconstruction_tendsto` (`ContinuousWaveletSpectrum.lean`) and `cwt_truncated_reconstruct_tendsto` (`PaperLib.Analysis.Fourier.ContinuousWavelet.Reconstruction`) prove $L^2(\mathbb{R})$ convergence under $(A_1, A_2, B, \Omega_1, \Omega_2) \to (0^+, +\infty, +\infty, -\infty, +\infty)$.

---

### 5. Section 5.3, Eqs. (15)–(16) (`RYM10.tex:249–268`): Interior Box vs. Complement Tail Error Bound

- **Source statement**: Eqs. (15)–(16) estimate the $L^2$ reconstruction error $\Vert f - f_{A_1, A_2, B, \Omega_1, \Omega_2} \Vert_{L^2}$ by applying Cauchy–Schwarz and Calderón–Moyal orthogonality over the *interior* region $\{A_1 \le |a| \le A_2, |b| \le B\}$ (with $[\Omega_1, \Omega_2]$) rather than its complement tail.
- **Note**: Because $f = \frac{1}{C_\psi}\iint_{\mathbb{R}^2} (W_\psi f)(a,b)\psi^{a,b}\, \frac{da\,db}{a^2}$, subtracting the integral over $\{A_1 \le |a| \le A_2, |b| \le B\}$ (and $[\Omega_1, \Omega_2]$) leaves the integral over the *complement* tail region (plus the frequency-tail contribution), not the interior box. Indeed, as the box grows to $\mathbb{R}^2$, the RHS of Eq. (16) converges to $\Vert f \Vert_{L^2}$ instead of $0$, while for small $B \ge 0$ the interior integral can be arbitrarily small whereas the reconstruction error is near $\Vert f \Vert_{L^2}$.
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_eq15_16_interior_vs_tail` proves on `bandlimitedWavelet`:
  1. At $B = 0$, both the middle bound and RHS bound of Eq. (16) vanish strictly below the nonzero error $\Vert f \Vert_{L^2}$;
  2. There exists a strictly non-degenerate box $(A_1, A_2, B, \Omega_1, \Omega_2) = (1, 2, B_0, -1, 1)$ with $B_0 > 0$ where both the middle bound and RHS bound of Eq. (16) are strictly less than the true $L^2$ reconstruction error;
  3. The full-plane limit of Eq. (16)'s RHS equals $\Vert f \Vert_{L^2} > 0$.
- **Formalization**: `norm_sub_cwtBoxReconstruct_le` (`ContinuousWaveletSpectrum.lean` and `PaperLib.Analysis.Fourier.ContinuousWavelet.Reconstruction`) proves the explicit three-term complement tail bound (scale-shell complement, frequency complement, and translation complement).

---

### 6. Section 5.3, Remark 2, Eq. (19) (`RYM10.tex:290–295`): Missing $\sqrt{|a|}$ Factor Inside the Frequency Integral

- **Source statement**: Eq. (19) writes
  $$f(t) = \frac{1}{2\pi C_\psi} \int_{-\infty}^{+\infty} \int_{-\infty}^{+\infty} \frac{1}{\sqrt{|a|}} \psi\!\left(\frac{t - b}{a}\right) \left(\int_{-\infty}^{+\infty} F(\omega) e^{ib\omega} \overline{\Psi(a\omega)}\, d\omega\right) \frac{da\, db}{a^2}.$$
- **Note**: Eq. (18) defines $(W_\psi f)(a, b) = \frac{1}{2\pi}\int F(\omega) \sqrt{|a|} e^{ib\omega}\overline{\Psi(a\omega)}\, d\omega$ (needed for the $L^2$-normalized wavelet atom $\psi^{a,b}(t) = |a|^{-1/2}\psi((t-b)/a)$). Omitting $\sqrt{|a|}$ inside the $\omega$-integral of Eq. (19) while retaining $|a|^{-1/2}$ outside removes one factor of $|a|^{1/2}$ from $da\,db/a^2$, turning the frequency multiplier from $1$ into $\frac{C_\psi'}{C_\psi} |\omega|^{1/2}$, where $C_\psi' = \int_{\mathbb{R}} |\Psi(u)|^2 |u|^{-3/2}\, du$. Even on admissible $L^1 \cap L^2$ bandlimited pairs, the literal Eq. (19) integral fails to reconstruct $f(t)$.
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_eq19_missing_sqrt_abs` takes $f = \mathrm{bandlimitedWavelet}$ (whose Fourier transform is real, nonnegative, and supported in $[5/8, 7/8]$) and dilated mother wavelet $\psi(t) = \mathrm{bandlimitedWavelet}(t / 16)$ (also in $L^1 \cap L^2$ with `IsAdmissibleWavelet`), proving $(f(0)).\mathrm{re} > 0$ while the literal Eq. (19) integral at $t = 0$ strictly exceeds $\frac{3}{2} (f(0)).\mathrm{re} > (f(0)).\mathrm{re}$.
- **Formalization**: `wavelet_fourier_inversion_tendsto` (`ContinuousWaveletSpectrum.lean`) and `cwtTruncatedReconstruct` (`BoxOperator.lean`) retain $\sqrt{|a|}$ inside the frequency integral, proving convergence to $f$ in $L^2(\mathbb{R})$.

---

### 7. Section 6/7, Eqs. (25)–(27) (`RYM10.tex:386–406`): Sampling Period Convention and Scale-Count Example

- **Source statements**: Eq. (25) defines $T_s = \frac{2\pi}{\Delta \omega}$ and $s_1 = 2 T_s$. Using $N = 1000$, $\omega_N = 100$, and $ds = 39/80 = 0.4875$, Eq. (27) reports $t_{\max} = N/\omega_N = 10$, $T_s = t_{\max}/N = 0.01$, $s_1 = 0.02$, and Section 7 reports $n_s = 20$ from Eq. (26) ($n_s \le \frac{\ln(N / (s_1 \omega_N))}{ds \ln 2}$).
- **Discrepancies**:
  1. With angular frequency spacing $\Delta \omega = \omega_N / N = 100 / 1000 = 0.1\ \mathrm{rad/s}$, Eq. (25) gives $T_s = 2\pi / 0.1 = 20\pi \neq 0.01$; even interpreting $\omega_N = 100$ in Hz ($\Delta \omega = 2\pi \Delta f = 2\pi \cdot 0.1$), Eq. (25) gives $2\pi / \Delta \omega = 10 = t_{\max}$, whereas Eq. (27)'s sampling step $T_s = t_{\max} / N = 0.01$ corresponds to dividing $2\pi$ by the total angular frequency span $\Omega_{\max} = 2\pi \omega_N = 200\pi$ rather than the spacing $\Delta \omega$.
  2. With $N / (s_1 \omega_N) = 1000 / (0.02 \times 100) = 500$, $\frac{\ln 500}{0.4875 \ln 2} \approx 18.391$ ($s_1 2^{18 \cdot ds} \le 10$ while $s_1 2^{19 \cdot ds} > 10$ and $s_1 2^{20 \cdot ds} > 10$). Thus the maximal integer satisfying Eq. (26) is $n_s = 18$, whereas $n_s = 19$ and $n_s = 20$ exceed the bound.
- **Counterexamples (`AlgorithmErrataCounterexamples.lean`)**:
  - `erratum_eq25_vs_eq27_Ts` proves `samplingPeriod (100 / 1000) = 20 * Real.pi`, `samplingPeriod (100 / 1000) ≠ 1 / 100`, `samplingPeriod (2 * Real.pi * (100 / 1000)) = 10 ≠ 1 / 100`, and `samplingPeriod (2 * Real.pi * 100) = 1 / 100`.
  - `erratum_eq27_ns_exceeds_bound` proves both $\neg (20 \le \ln(500)/(ds \ln 2))$ and $\neg (19 \le \ln(500)/(ds \ln 2))$, together with $18 \le \ln(500)/(ds \ln 2)$.
- **Formalization**: `scaleCoverage_iff` and `scaleCoverage_example_18` in `DiscreteAlgorithm.lean`.

---

### 8. Section 7, Eqs. (28)–(29) (`RYM10.tex:417–447`): First-Iteration Matrix $[\Psi_{ij}^1]$ vs. Row-Wise Discrete CWT

- **Source statements**: Eq. (28) writes $[x_{\mathrm{rec}}^1(t)] = \frac{1}{2\pi C_\psi}\sum_a\sum_b \frac{1}{a^2 \sqrt{a}} [\psi((t-b)/a)] \times \mathrm{iFFT}\{[\Psi_{ij}^1][X(\omega)]\}$, where Eq. (29) displays the $n_s \times (2N + 1)$ matrix $[\Psi_{ij}^1]$ with entries $\mu_i (s_i \omega_1)^m e^{s_i \omega_1}$ in column $1$, $\mu_i (s_i \omega_N)^m e^{s_i \omega_N}$ in column $2$ (row $2$ printing $e^{s_1 \omega_1}, e^{s_1 \omega_N}$), and $0$ in columns $3, \dots, 2N+1$.
- **Discrepancies**:
  1. Multiplying an $n_s \times (2N + 1)$ matrix $[\Psi_{ij}^1]$ by the $(2N + 1)$-vector $[X(\omega)]$ collapses each row into an $n_s$-vector rather than producing $n_s$ length-$(2N + 1)$ filtered frequency rows for `iFFT` (in Section 7's benchmark, $n_s = 18 \neq 2001 = 2N + 1$).
  2. Columns $3, \dots, 2N + 1$ of Eq. (29) vanish identically while column $2$ already places $\omega_N$, zeroing out intermediate frequency bins such as $\omega_2, \dots, \omega_{N-1}$.
  3. The exponential factors in Eq. (29) carry $+s_i \omega_j > 0$ (exponentially growing rather than Eq. (36)'s decaying Paul filter $e^{-s_i \omega_j}$), and row $2$ prints $s_1$ instead of $s_2$ inside $\exp(\cdot)$.
  4. Eq. (28) mixes discrete $\mathrm{iFFT}$ synthesis with an outer continuous-style product $\sum_a \sum_b \frac{1}{a^2 \sqrt{a}}[\psi((t-b)/a)] \times \mathrm{iFFT}\{\cdots\}$, whereas the actual discrete CWTFT synthesis (Eqs. (38)–(42)) applies pointwise row filtering (`paulWaveletFilter * Xhat`) and `iFFT` per scale row, followed by scale-weighted summation `cwtSum` and zero-mean normalization `cwtReconstructZeroMean`.
- **Counterexample (`AlgorithmErrataCounterexamples.lean`)**: `eq29PsiMatrix` and `erratum_eq28_29_psiMatrix` construct the literal Eq. (29) matrix and verify on $N = 3, n_s = 2, S = [1, 2], X^0 = [0, 1, 0]$ that columns $\ge 2$ vanish, `eq29PsiMatrix *ᵥ Xhat = 0` whereas `cwtSum` at index $0$ is strictly positive, Eq. (29)'s $+s_0 \omega_1$ exponential strictly exceeds $1$ and Eq. (36)'s decaying filter weight, row $1$'s `s_0` mismatch violates the $i = 1$ formula, and $18 \neq 2 \cdot 1000 + 1$.
- **Formalization**: First iteration `paperAlgoTime ... 0` (`= reconstructTimeWithDC ... 0`, `paperAlgo_eq_reconstructStep_zero`) in `DiscreteAlgorithm.lean` performs well-typed row-wise Hadamard filtering `cwtRow` / `cwtSum` (Eqs. (36)–(42)) on `hermitianExpand X0`.

---

### 9. Section 7, Eqs. (42)–(48), (51) (`RYM10.tex:549–623, 646–649`): DC Weighting, Circular Mean, Scale Placement, and Index Collision

- **Source statements**: Eq. (42) writes $[x_{\mathrm{rec}}^{n+1}(t)]_{1 \times 2N} = \frac{[\mathrm{Sum}_j]/C - \tilde{x}_{\mathrm{rec}}^{n+1}}{\mu_{\mathrm{wav}}} + \frac{X^0(\omega_1)}{N}$, where Eq. (43) defines $\tilde{X}_{\mathrm{rec}}^{n+1}$ as the $2N$-point mean of $x_{\mathrm{rec}}^{n+1}$. Eqs. (44) and (51) place $-\tilde{X}_{\mathrm{rec}}^{n+1}$ inside $\sum_{k=1}^{n_s} \frac{\cdots - \tilde{X}_{\mathrm{rec}}^{n+1}}{C\sqrt{s_k}}$. Eqs. (47)–(48) write $\sum_{k=1}^{2N+1} WFT_{k, j}$ inside $\sum_{k=1}^{n_s} D_k$.
- **Discrepancies**:
  1. $X^0(\omega_1)/N$ uses the non-DC positive bin $\omega_1$ and division by $N$ rather than the unscaled DC DFT coefficient divided by $2N + 1$ (on constant signals $X^0(\omega_1) = 0$; conversely adding $X^0(\omega_1)/N$ shifts the DFT DC bin by $(2N+1)/N$).
  2. Defining $x_{\mathrm{rec}}^{n+1}$ in terms of its own mean $\tilde{x}_{\mathrm{rec}}^{n+1}$ makes Eq. (42) circular, and $2N$ mismatches the $(2N+1)$-point DFT vector length of `Sum_j`.
  3. Placing $-\tilde{X}_{\mathrm{rec}}^{n+1}$ inside the $k$-sum of Eqs. (44) and (51) subtracts $\tilde{X}_{\mathrm{rec}}^{n+1} \sum_{k=1}^{n_s} (C\sqrt{s_k})^{-1}$ rather than $\tilde{X}_{\mathrm{rec}}^{n+1}/C$.
  4. Eqs. (47)–(48) collide the frequency-bin summation variable with the scale index $k$.
- **Counterexample (`AlgorithmErrataCounterexamples.lean`)**: `erratum_eq42_44_dc_and_circular` verifies each of items (1)–(3) on concrete $N = 2$ `ZMod 5` and $S = [1, 4]$ inputs.
- **Formalization**: `DiscreteAlgorithm.lean` uses uniform `ZMod (2 * N + 1)` indexing (`cwtReconstructZeroMean` subtracts `timeMean` outside the scale sum and divides by `C`, `reconstructTimeWithDC` adds `dcVal / (2N + 1)` so `dft x 0 = dcVal`, and `wDelta` / `discreteAdmissibility` separate the inner `j : ZMod (2N + 1)` and outer `k : Fin n_s` sums).

---

### 10. Section 7, Eqs. (49)–(50) (`RYM10.tex:628–641`): Lookup Table Difference Sign, Branch Output, and Two-Step Span

- **Source statement**: Eq. (49) sets $[DD_l] = [tab_{val} - m]$, $min = \min([DD])$, $index = l_{\min}$, and Eq. (50) returns $tab_{val}(index)$ if $min < \sqrt{\epsilon}$ and interpolates linearly between $index - 1$ and $index + 1$ otherwise.
- **Discrepancies**:
  1. Omitting $|\cdot|$ in $DD_l = tab_{val}(l) - m$ selects the leftmost index $0$ whenever $m > tab_{val}(0)$ (`DD_0 < 0 < √ε`), and the first branch of Eq. (50) returns the abscissa $tab_{val}(index)$ instead of the ordinate $tab_\mu(index)$.
  2. Even with $|tab_{val}(l) - m|$, interpolating across $[index - 1, index + 1]$ drops the value at $index$, skips $tab_\mu(index)$, fails to be continuous when the nearest grid index changes, and disagrees with piecewise-linear interpolation across the true enclosing interval $[index, index + 1]$.
- **Counterexample (`AlgorithmErrataCounterexamples.lean`)**: `erratum_eq49_50_lookup` proves both that literal Eq. (49) selects index $0$ at $m = 4$ giving $tab_{val}(0) = 1 \neq 5/3 = \mathrm{muWavInterp}(4)$, and that even with $|tab_{val} - m|$ on a convex table at $m = 4.05$, literal Eq. (50)'s $[23, 25]$ secant strictly exceeds `muWavInterp` on $[24, 25]$.
- **Formalization**: `muWavInterp`, `continuous_muWavInterp`, `muWavInterp_grid`, `muWavInterp_on_segment`, and `muWavInterp_pos` in `DiscreteAlgorithm.lean`.

---

### 11. Section 8, Eqs. (52)–(53) and Eq. (30) vs. Eqs. (57)–(59) (`RYM10.tex:451–456, 656–678, 712–749`): Non-Decaying Bound `B`, Negativity, and One-Step Stabilization

- **Source statements**: Section 8 claims $\lim_{n \to n_s} |x_{\mathrm{rec}}^{n+1}(t) - x_{\mathrm{rec}}^n(t)| \le \epsilon$ (Eq. (52)) via $[X_{\mathrm{rec}}^{n+1}(t) - X_{\mathrm{rec}}^{n}(t)] \le B$ (Eq. (53)), asserting that $B = \frac{1}{\mu_{\mathrm{wav}}} \sum_{k=1}^{n_s} \frac{\mathrm{Re}(\mathrm{iFFT}(\mathrm{WFT} \times \hat{X}_{\mathrm{rec}}^n))}{C\sqrt{s_k}}$ decreases as $n$ increases. Step $0 \to 1$ uses Eq. (30), while $n \ge 1$ uses Eqs. (57)–(59).
- **Discrepancies**:
  1. `paulWaveletFilter` vanishes at the DC bin $0$, so replacing the DC entry of $\hat{X}_{\mathrm{rec}}^n$ leaves every term of $B$ invariant (`cwtSum_hermitianExpandWithDC_eq`): $B(n, j)$ is completely constant in $n$ (not decreasing).
  2. Since `paulWaveletFilter ... 0 = 0`, $\sum_j B(n, j) = 0$; whenever $B(n, 0) > 0$, some index $j_0$ satisfies $B(n, j_0) < 0$, so $0 = x_{\mathrm{rec}}^{n+1}(t_{j_0}) - x_{\mathrm{rec}}^n(t_{j_0}) > B(n, j_0)$ for all $n \ge 1$ (and similarly at $n = 0$ when $c_1 > 0$), giving a counterexample to Eq. (53)'s inequality directly.
  3. On `paperAlgo`, step $0 \to 1$ (`dcUpdateEq30`, which omits the additive $\mathrm{Re}\{X^n(\omega_0)\}$ term and compares against $X^0(\omega_2)$) typically produces $c_1 \neq 0$ (failing Eq. (52) at $n = 0$ / $n_s = 0$). Because `reconstructTimeWithDC` adds the DC offset as a spatially constant shift in $j$, all non-DC DFT bins ($k \neq 0$) of `paperAlgoTime` are invariant in `c_n` (`dft_reconstructTimeWithDC_ne_zero`), so `dcUpdateSigned` (Eqs. (57)–(59)) gives $c_{n+1} = c_1$ for all $n \ge 1$ independently of any true signal DC offset $\delta$.
- **Counterexamples (`AlgorithmErrataCounterexamples.lean`)**:
  - `erratum_eq53_bound_constant_and_pos` proves on $N = 2, n_s = 1, m = 4, d\omega = 10, X^0 = [0, 1]$ that $B(n, j) = B(0, j)$ for all $n$, $B(0, 0) > 0$, $\sum_j B(0, j) = 0$, and $\exists j_0,\ B(0, j_0) < 0 = x_{\mathrm{rec}}^{n+1}(j_0) - x_{\mathrm{rec}}^n(j_0)$ for all $n \ge 1$.
  - `erratum_eq52_paperAlgo_issues` proves on the same input with $s_n = 1/2, \kappa = 2, \mu_{\mathrm{wav}} = 1$ that $c_1 > 0$ (hence $|x_{\mathrm{rec}}^1(j) - x_{\mathrm{rec}}^0(j)| > 0$), and that for arbitrary target DC values $c_{\mathrm{true}} \neq c_1$, `paperAlgoDC` and `paperAlgoDFT ... n 0` stabilize identically at $c_1 \neq c_{\mathrm{true}}$.
- **Formalization**: `paperAlgo_eq_reconstructStep_zero`, `paperAlgo_eq_reconstructStep`, `dcUpdateSigned_reconstructStep_stabilizes`, `paperAlgoDC_stabilizes_from_one`, `paperAlgo_stabilizes_from_one`, and `discreteAlgo_end_to_end_witness` in `DiscreteAlgorithm.lean`.

---

### 12. Section 9, Lemma (`RYM10.tex:698–700`): Omitted Continuity and Order Hypotheses

- **Source statement**: Section 9's Lemma states: "Let $F \in [0, b]$ with $0 < b < \infty$ and let $Y(t) = a_1 e^{\lambda_1 t} + \cdots + a_k e^{\lambda_k t}$ where $\lambda_1 < \cdots < \lambda_k$ and $a_i \neq 0$ for $i = 1, \ldots, k$. Then $Y$ is a unique approximation to $F$ on $[0, b]$ from $V_n(\mathbb{R})$ if and only if $F - Y$ alternates at least $n + k$ times on $[0, b]$."
- **Discrepancies**:
  1. "$F \in [0, b]$" omits continuity $F \in C([0, b])$; on discontinuous functions, $Y \in V_n(\mathbb{R})$ can be the unique best uniform approximation on $[0, b]$ without $F - Y$ alternating $n + k$ times.
  2. The condition $1 \le k \le n$ (ensuring $Y \in V_n(\mathbb{R})$) is omitted; when $k > n$, $F - Y$ can alternate $n + k$ times while $Y \notin V_n(\mathbb{R})$.
- **Counterexamples (`AlgorithmErrataCounterexamples.lean`)**:
  - `erratum_sec9_k_gt_n` exhibits $n = 1, k = 2, Y(t) = 1 + e^t, F(t) = Y(t) + \cos(3\pi t)$ on $[0, 1]$ with `AlternatesAtLeast (1 + 2) (F - Y) 0 1` yet $Y \notin \mathrm{ExponentialSumSpace}\, 1$.
  - `erratum_sec9_discontinuous` exhibits $n = 1, k = 1, Y(t) = 1$, and $F(0) = F(1) = 2$, $F(t) = t$ on $(0, 1/2]$, $F(t) = 1 - t$ on $(1/2, 1)$, proving `IsUniqueBestUniformApprox (ExponentialSumSpace 1) F Y 0 1` yet `¬ AlternatesAtLeast (1 + 1) (F - Y) 0 1`.
- **Formalization**: `sec9_chebyshev_alternation_lemma` and `sec9_chebyshev_alternation_metricProjSet_iff` in `AlternationAndBenchmark.lean` (via `ExponentialSumApprox.uniqueBestUniformApprox_exponentialSumSpace_iff` in `PaperLib.Analysis.Approximation.ExponentialSumChebyshev.Alternation`).

---

### 13. Section 10, Eq. (56) (`RYM10.tex:706–710`): Missing $1/n$ Coefficient in Sigma Notation

- **Source statement**: Eq. (56) writes $\sum_{n=1}^{10} t^n e^{-n|t|} = t e^{-|t|} + \frac{1}{2} t^2 e^{-2|t|} + \cdots + \frac{1}{10} t^{10} e^{-10|t|}$.
- **Note**: The sigma notation on the LHS omits the $1/n$ factor that appears explicitly in every term $n \ge 2$ of the expanded RHS (and matches the simulation curve in `result2.png`). Literally as written, $\sum_{n=1}^{10} t^n e^{-n|t|} \neq \sum_{n=1}^{10} \frac{1}{n} t^n e^{-n|t|}$.
- **Counterexample (`AlgorithmErrataCounterexamples.lean`)**: `erratum_eq56_sum_missing_inv_n` evaluates both expressions at $t = 1$ and proves `benchmarkSignal 1 < ∑ n : Fin 10, 1^((n : ℕ) + 1) * Real.exp (-(((n : ℕ) + 1 : ℝ) * |1|))` (hence `≠`).
- **Formalization**: `benchmarkSignal` (`AlternationAndBenchmark.lean`) uses the $1/n$-weighted expanded RHS sum $\sum_{n=1}^{10} \frac{1}{n} t^n e^{-n|t|}$.

---

### Additional Typographical Notes Accommodated Directly in Definitions

- **Eq. (6) (`RYM10.tex:167`)**: The synthesis factor is printed as $1/\sqrt{a}$ instead of $1/\sqrt{|a|}$ (matching Eq. (5) and Eq. (19)).
- **Eq. (9) (`RYM10.tex:190–196`)**: The first line omits the $1/\sqrt{|a|}$ normalization factor inside the unnormalized integral, and the RHS prints $\sqrt{a}$ instead of $\sqrt{|a|}$; formalized with $|a|$ in `cwt`, `waFouTransform`, and `cwt_eq_angularFourier`.
- **Eq. (13) (`RYM10.tex:235`)**: Missing norm/parenthesis delimiters on the LHS and $\Vert \psi^{a,b} \Vert_{L^2} = \Vert \psi \Vert_{L^2}$ factor; formalized via `cwtBox_scale_trans_integral_eq` and `norm_waveletAtomLp`.
- **Eq. (34) (`RYM10.tex:484`)**: Printed with $e^{s_k \omega_j}$ without the minus sign shown in Eq. (36) ($e^{-s_k \omega_j}$); formalized using Eq. (36)'s decaying filter $e^{-s_k \omega_j}$.

## Source & Attribution

- **Title**: *A Novel Wavelet-base Algorithm for Reconstruction of the Time-Domain Impulse Response from Band-limited Scattering Parameters with Applications*
- **Author(s)**: Shantia Yarahmadian, Maryam Rahmani, Michael Mazzola
- **Copyright**: Copyright © 2024 Shantia Yarahmadian, Maryam Rahmani, Michael Mazzola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.09633 (`arXiv:2412.09633v1`); arXiv eess.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Mathematical Content**: All mathematical definitions, equations, intermediate lemmas, theorems, diagram identities (`Spara.png`, `loop2.png`, `flowchart.png`, `scales.png`), discrete algorithm steps, exponential-sum Chebyshev alternation lemma, and Section 10 analytical benchmark waveform properties from `RYM10.tex` are formalized.
- **Statement Discrepancies & Repairs**: Where literal statements in `RYM10.tex` contained sign, spectral-passivity, admissibility-vs-compact-support, limit-direction, truncation-region, missing `√|a|` kernel factor (Eq. (19)), sampling-period, scale-count rounding, first-iteration matrix `[Ψ_{ij}^1]` (Eqs. (28)–(29)), DC-normalization/circularity, lookup-formula, iteration-stabilization, omitted-hypothesis, or missing `1/n` factor (Eq. (56)) discrepancies (detailed in `## Formalization Notes`), the amended theorems are proved in the main modules and compiling counterexamples on genuine mathematical carriers are proved in `ErrataCounterexamples.lean` and `AlgorithmErrataCounterexamples.lean`.
- **Non-Theorem Empirical Artifacts**: Numerical ship-hull FEA/simulation waveform plots (`ImpulseResponse.png`, `result1.png`–`result3.png`, `result1.bmp`) and MATLAB's proprietary internal `CWTFT` empirical table values (`tab_val`, `tab_μ` referenced in Eqs. (49)–(50)) are non-theorem numerical/software artifacts; the formalization proves the exact properties of the piecewise-linear table-interpolation operator `muWavInterp`, the signed DC update formulas with gains `κ = 2, 10, 430` (Eqs. (57)–(59)), and all analytical properties of the Section 10 benchmark signal `f(t)` (Eq. (56)).

## Module Map

### Paper Modules (`Papers/arxiv_2412_09633`)

- `Papers/arxiv_2412_09633.lean` — Root entrypoint re-exporting all five submodules below.
- `Papers/arxiv_2412_09633/ContinuousWaveletSpectrum.lean` —
  - Angular-frequency Fourier conventions (`MeasureTheory.angularFourier`, `MeasureTheory.angularInvFourier`) and Parseval/inversion theorems (`angularFourier_eq_sqrt_two_pi_mul_bochnerFourier`, `angularInv_angularFourier_eq`, `angularInv_angularFourier_ae`, `angularFourier_parseval`; Eqs. (1), (8)).
  - $N$-port scattering matrix and two-port port-ratio identities (`scatteringMatrix`, `twoPort_scattering_formulas`, `scatteringMatrix_timeDomain_reconstruct`; Fig. 1 / `Spara.png`).
  - Causality truncation (`causalTrunc`, `angularFourier_causalTrunc_ne_of_not_ae_causal`), non-causal symmetric windows (`hannWindow`, `bartlettWindow`, `hammingWindow`, `*_neg_time_energy_pos`, `neg_time_energy_pos_of_bandlimited_freq_window`), and $L^2(\mathbb{R})$ / pointwise Kramers–Kronig relations (`kramersKronig_rieszTransform_of_causal`, `kramersKronig_rieszTransform_causalExpSignal`; Eqs. (2)–(3) repaired).
  - Energy passivity (`IsPassiveScattering`, `isPassiveScattering_iff_posSemidef`, `isPassiveScattering_iff_opNorm_le_one`, `isPassiveScattering_of_isStarNormal_of_eigenvalues_norm_le_one`, `normalizePassiveScattering`, `isPassiveScattering_normalizePassiveScattering`; Sec. 2.2) and time-delay $L^2$ invariance (`angularFourier_translate`, `eLpNorm_translate_two`; Sec. 2.3).
  - Time-frequency localization obstruction (`eq_zero_of_compactSupport_time_and_fourier`, `eq_zero_of_continuous_compactSupport_time_and_fourier`; Sec. 5), `WaFou` and `Gabor.waveletTransform` bridges (`waFouTransform`, `cwt_eq_angularFourier`, `cwt_eq_gabor_waveletTransform`, `loop2_commutes`; `loop2.png`, Eqs. (9), (18)–(19)), full-$L^2(\mathbb{R})$ and $L^1 \cap L^2$ Calderón–Moyal orthogonality (`cwtLp_moyal_orthogonality`, `cwtLp_moyal_energy`, `cwt_moyal_orthogonality_memLp`, `cwt_moyal_energy_memLp`, `cwt_moyal_orthogonality`, `cwt_moyal_energy`; Theorem 1, Eqs. (10)–(11)), box scale-translation measure identity (`cwtBox_scale_trans_integral_eq`; Eq. (13)), Cauchy–Schwarz bound (`norm_cwtLp_le`; Remark 1, Eq. (17)), and truncated CWT $L^2$-reconstruction & explicit tail error bound (`reconstruction_tendsto`, `norm_sub_cwtBoxReconstruct_le`, `wavelet_fourier_inversion_tendsto`; Eqs. (12), (14)–(16), (19) repaired).
- `Papers/arxiv_2412_09633/DiscreteAlgorithm.lean` —
  - Discrete uniform frequency grid (`freqGrid`) and Hermitian conjugate-symmetric spectrum extension (`hermitianExpandWithDC`, `hermitianExpand`, `invDFT_hermitianExpandWithDC_im_eq_zero`, `invDFT_hermitianExpand_im_eq_zero`; Eqs. (20)–(21), (31)–(33)).
  - Geometric scale grid and scale-coverage equivalence (`scaleAt`, `paulAlpha`, `samplingPeriod`, `scaleCoverage_iff`, `scaleCoverage_example_18`, `scaleCoverage_example_20_gt`; Eqs. (22)–(27), `scales.png`).
  - Paul-$m$ wavelet filter matrix, discrete admissibility `C`, and piecewise-linear lookup interpolation (`paulMu`, `paulWaveletFilter`, `cwtRow`, `cwtSum`, `cwtRow_hermitianExpandWithDC_eq`, `wDelta`, `discreteAdmissibility`, `discreteAdmissibility_pos`, `muWavInterp`, `continuous_muWavInterp`, `muWavInterp_grid`, `muWavInterp_on_segment`, `muWavInterp_pos`, `defaultTabVal`, `defaultTabMu`; repaired first-iteration Eqs. (28)–(29) via `cwtSum`/`paperAlgoTime ... 0`, and Eqs. (34)–(51)).
  - Single-iteration reconstruction step matching `flowchart.png` (`cwtReconstructZeroMean`, `reconstructTimeWithDC`, `clampedSpectrum`, `reconstructStep`, `reconstructStep_clamped_invDFT_im_eq_zero`), first-step Eq. (30) and iterative Eqs. (57)–(59) signed DC updates (`dcUpdateGain`, `dcUpdateEq30`, `dcUpdateSigned`, `dcUpdateSigned_reconstructStep_stabilizes`, `dcUpdateSigned_simulation_gains`), the paper's iterative state sequence (`paperAlgoDC`, `paperAlgoTime`, `paperAlgoDFT`, `paperAlgoClamped`, `paperAlgoClamped_nonDC`, `paperAlgoClamped_invDFT_im_eq_zero`, `paperAlgo_eq_reconstructStep_zero`, `paperAlgo_eq_reconstructStep`, `paperAlgoDC_stabilizes_from_one`, `paperAlgo_stabilizes_from_one`), and end-to-end instantiation (`discreteAlgo_end_to_end_witness`).
- `Papers/arxiv_2412_09633/AlternationAndBenchmark.lean` —
  - Section 9 Chebyshev alternation lemma for exponential-sum spaces `V_n(ℝ)` (`paperExpSumSpace_eq`, `sum_exp_mem_V_n`, `sec9_chebyshev_alternation_lemma`, `sec9_chebyshev_alternation_metricProjSet_iff`; Eqs. (54)–(55)).
  - Section 10 benchmark signal `f(t) = ∑_{n=1}^{10} n⁻¹ tⁿ e^{-n|t|}` (`benchmarkSignal`, `benchmarkSignal_mem_L1_and_L2`, `benchmarkSignal_cwt_reconstruct_tendsto`, `benchmarkSignal_rightHalf_mem_exponentialSumSpace`; Eq. (56) repaired).
- `Papers/arxiv_2412_09633/ErrataCounterexamples.lean` —
  - Compiling continuous-theory counterexamples on genuine carriers for Sections 2.1–5.3 (including Eq. (19)) discrepancies in `## Formalization Notes`.
- `Papers/arxiv_2412_09633/AlgorithmErrataCounterexamples.lean` —
  - Compiling discrete-algorithm, Section 9, and Section 10 counterexamples (`eq29PsiMatrix`, `erratum_eq28_29_psiMatrix`, `erratum_eq56_sum_missing_inv_n`, plus Eqs. (25)–(27), (42)–(44), (49)–(53), and Section 9) in `## Formalization Notes`.

### Supporting Reusable `PaperLib` Modules

- `PaperLib.Analysis.Fourier.ContinuousWavelet.Basic` — Wavelet atoms (`cwtAtom`, `waveletAtomLp`), CWT (`cwt`, `cwtLp`), Fourier-domain CWT formula, and $L^2$ bounds.
- `PaperLib.Analysis.Fourier.ContinuousWavelet.Moyal` — Wavelet admissibility (`waveletAdmissibilityConst`, `waveletAdmissibilityConstLp`, `IsAdmissibleWavelet`, `IsAdmissibleWaveletLp`) and full-$L^2(\mathbb{R})$ / $L^1 \cap L^2$ Calderón–Moyal orthogonality and energy identities.
- `PaperLib.Analysis.Fourier.ContinuousWavelet.BoxOperator` — Strong continuity of `waveletAtomLp`, Schwartz duality in $L^2(\mathbb{R})$, and truncated box reconstruction operators (`cwtTruncatedReconstruct`, `cwtBoxReconstruct`).
- `PaperLib.Analysis.Fourier.ContinuousWavelet.TailBounds` — Scale-tail, frequency-tail, and translation-tail $L^2(\mathbb{R})$ error bounds.
- `PaperLib.Analysis.Fourier.ContinuousWavelet.Reconstruction` — Quantitative box-error bound (`norm_sub_cwtBoxReconstruct_le`), $L^2$ convergence (`cwt_truncated_reconstruct_tendsto`), and admissible bandlimited witness (`isAdmissibleWavelet_bandlimitedTest`).
- `PaperLib.Analysis.Approximation.ExponentialSumChebyshev.DiffOp` — Real-rooted constant-coefficient differential operators `∏ (D + λ_i)` (`applyDiffFactor`, `applyDiffPoly`), exponential-sum space `ExponentialSumSpace`, and annihilation of `∑ a_i e^{λ_i t}`.
- `PaperLib.Analysis.Approximation.ExponentialSumChebyshev.HaarTangent` — Rolle zero bounds, tangent spaces at exponential sums, and Chebyshev Haar condition on compact intervals.
- `PaperLib.Analysis.Approximation.ExponentialSumChebyshev.Alternation` — Braess–Rice–Kammler characterization of unique best uniform approximation in `ExponentialSumSpace` via Chebyshev alternation (`uniqueBestUniformApprox_exponentialSumSpace_iff`, `metricProjSet_exponentialSumSubspaceOn_eq_singleton_iff`).
