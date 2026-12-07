# Pulsation of Quantum Walk on Johnson Graph (`arXiv:2411.01468v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Taisuke Hosaka and Etsuo Segawa, *Pulsation of quantum walk on Johnson graph* (`arXiv:2411.01468v1`).

## Formalization Notes

1. **Transposed star-arc orientation in the one-step reflection relation**
   - **Source location**: `main.tex` (`arXiv:2411.01468v1`), Section 4 (line 1090).
   - **Note**: In the derivation of $p_s(t) = \|\psi_t(S_+)\|^2 + \|\psi_t(S_-)\|^2$, line 1090 displays $\psi_{t+1}(S_-) = -\psi_t(S_+)$. Under the paper's arc orientation ($S_+$ denotes arcs directed from leaves into the star center $v^*$, and $S_-$ denotes arcs directed from $v^*$ out to the leaves) and initial state $\psi_0$ supported uniformly on $A_J$, the coin operator $2K^*K - I_A$ acts as $-I$ on any leaf vertex (which has degree $1$), so the shift $S$ maps $S_-$ into $S_+$ with a minus sign: $\psi_{t+1}(S_+) = -\psi_t(S_-)$.
   - **Counterexample (`InvariantSpectralDecomp.lean`)**: `Papers.arxiv_2411_01468.not_evolveState_starOut_step_eq_neg_starIn_example` instantiates $n = 3$, $k = 1$, $m = 1$, $t = 0$ on $J(3, 1) \wedge_{v^*} S_1$, where $\psi_1(S_-) = \frac{4}{3\sqrt{6}} \ne 0 = -\psi_0(S_+)$.
   - **Amended statement (`InvariantSpectralDecomp.lean`)**: `Papers.arxiv_2411_01468.evolveState_starIn_step_eq_neg_starOut` proves $\psi_{t+1}(S_+) = -\psi_t(S_-)$ for all $n, k, m, v^*, t$, which yields $p_s(t) = \|\psi_t(S_+)\|^2 + \|\psi_{t+1}(S_+)\|^2$ (`starFindingProb_eq_normSq_starIn_add_starOut`) and preserves the derivation following Eq. (18) (`starFindingProb_uniform_approx`).

2. **Stationary measure $\pi$, normalization constant $C_\pi$, and detailed-balance index for $T(\epsilon)$**
   - **Source location**: `main.tex` (`arXiv:2411.01468v1`), Section 4 (lines 452–463, Eq. (3)) and Lemma 5.
   - **Note**: Three minor typos appear in the stationary-measure setup: (i) the formula $\pi_j = \frac{d}{m}|X_j|C_\pi$ omits the $+m$ contribution from $\deg(v^*) = d + m$ at $j = 0$, where $\pi_0 = \frac{d + m}{m} C_\pi$; (ii) line 459 writes $C_\pi = m / (m + |A_J|)$ instead of $C_\pi = m / (2m + |A_J|)$ (since the star $S_m$ contributes $m$ incoming and $m$ outgoing arcs, giving $|A| = 2m + |A_J|$ total arcs; this $m + |A_J|$ denominator also carries into Lemma 5's overlap display); and (iii) Eq. (3) writes $q_j \pi_j = p_j \pi_{j+1}$ with $p_j$ in place of $p_{j+1}$ (with boundary relation $x \pi_0 = p_1 \pi_1$ at $j = 0$, where $x = \frac{d}{d + m}$).
   - **Counterexamples (`JohnsonReduction.lean`)**: `Papers.arxiv_2411_01468.not_unnormPiWeight_sum_with_single_m` verifies on $J(3, 1) \wedge_{v^*} S_1$ ($n = 3, k = 1, m = 1$) that $1 + \sum_{j=0}^1 \tilde{\pi}_j = 8 \ne 7 = 1 + |A_J|/m$, and `Papers.arxiv_2411_01468.not_detailedBalance_unshifted_index` verifies $q_0 \tilde{\pi}_0 = \frac{2}{3} \ne 0 = p_0 \tilde{\pi}_1$.
   - **Amended statements (`JohnsonReduction.lean`, `InvariantSpectralDecomp.lean`)**: `Papers.arxiv_2411_01468.piStarLeafWeight_add_sum_normPiWeight` establishes $\pi_* + \sum_{j=0}^k \pi_j = 1$ with $\pi_0 = \frac{d + m}{2m + |A_J|}$ and $C_\pi = m / (2m + |A_J|)$, `Papers.arxiv_2411_01468.detailedBalance_projWalkMatrix` proves the exact detailed balance equations $T_{0,0}\pi_0 = x\pi_0 = p_1\pi_1 = T_{1,0}\pi_1$ and $T_{j+1,j}\pi_j = q_j\pi_j = p_{j+1}\pi_{j+1} = T_{j,j+1}\pi_{j+1}$ for $1 \le j < k$, and `Papers.arxiv_2411_01468.smtDartState_inner_initialState_formula` proves the exact initial-state overlap with the corrected denominator $2m + |A_J|$.

3. **Eigenvector correspondence in Proposition 1**
   - **Source location**: `main.tex` (`arXiv:2411.01468v1`), Section 4, Proposition 1.
   - **Note**: Proposition 1 displays $\mathrm{Ker}(\mu - T) = \mathrm{Ker}(\mu - D_\pi^{1/2})$ for $\mu \in \mathrm{Spec}(T)$ instead of the similarity eigenvector correspondence induced by $J = D_\pi^{1/2} T D_\pi^{-1/2}$: namely, $Tx = \mu x \iff J(D_\pi^{1/2} x) = \mu (D_\pi^{1/2} x)$.
   - **Formalization (`JohnsonReduction.lean`)**: `Papers.arxiv_2411_01468.charpoly_projWalkMatrix_eq_symWalkMatrix` proves $\mathrm{Spec}(T) = \mathrm{Spec}(J)$, and `Papers.arxiv_2411_01468.projWalkMatrix_mulVec_iff_symWalkMatrix_mulVec` (together with `projWalkMatrix_map_mulVec_iff_symWalkMatrix_map_mulVec`) formalizes the exact $D_\pi^{1/2}$ similarity eigenvector correspondence between $T$ and $J$.

4. **Star-arc amplitudes and $O(\epsilon)$ perturbation remainder in Lemma 4**
   - **Source location**: `main.tex` (`arXiv:2411.01468v1`), Section 4, Lemma 4.
   - **Note**: Lemma 4 displays $\psi_{\pm\theta}(\mathcal{W}) = \frac{\sqrt{M(\mathcal{W})}}{\sqrt{2}|\sin\theta|}(1 - e^{\pm i\theta})$ as an exact equality for all $\mathcal{W} \in A^{\mathrm{inv}}$, suppressing both the $O(\epsilon)$ perturbation remainder from $u(\epsilon) = \mathbf{1} + O(\epsilon)$ (Eq. (13)) and the distinct boundary behavior on the star arc classes $S_+$ and $S_-$ where $f(-1) = 0$ yields factors $f_0$ and $-e^{\pm i\theta} f_0$ rather than $(1 - e^{\pm i\theta})$.
   - **Formalization (`InvariantSpectralDecomp.lean`, `Pulsation.lean`)**: `Papers.arxiv_2411_01468.smtDartState_inner_starIn` and `Papers.arxiv_2411_01468.smtDartState_inner_starOut` establish the exact star-arc inner-product formulas (with factors $f_0$ and $-e^{\pm i\theta} f_0$), and `Pulsation.lean` tracks the $O(\epsilon)$ perturbation remainder rigorously throughout the uniform asymptotic approximation (`starFindingProb_uniform_approx`).

## Source & Attribution

- **Title**: Pulsation of quantum walk on Johnson graph
- **Authors**: Taisuke Hosaka, Etsuo Segawa
- **Source**: [arXiv:2411.01468](https://arxiv.org/abs/2411.01468) (`arXiv:2411.01468v1`)
- **Original copyright**: Copyright (c) 2024 the author(s)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)); distributed without warranties as set forth in the CC BY 4.0 legal code.
- **Modifications**: All mathematical definitions, lemmas, propositions, and theorems from `arXiv:2411.01468v1` have been translated and formalized in Lean 4 inside `namespace Papers.arxiv_2411_01468`. No endorsement by the original authors is implied.

## Scope

All compiled mathematical definitions, propositions, lemmas, and main theorems of `arXiv:2411.01468v1` (Sections 2–4) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Model & Grover walk** (`Model.lean`): graph join $G = J(n, k) \wedge_{v^*} S_m$, degree formulas, arc decomposition, Grover evolution operator $U = S(2K^*K - I_A)$, unitarity, initial uniform state $\psi_0$ on $A_J$ (Eq. (1)), and star-finding probability $p_s(t)$.
- **Distance-shell reduction & isospectrality** (`JohnsonReduction.lean`): distance shells $X_j$, Johnson graph intersection numbers $(a_j, b_j, c_j)$ (Eq. (2)), projected random walk $T(\epsilon)$, stationary distribution and detailed balance (Eq. (3)), and characteristic polynomial equality $\det(xI - T(\epsilon)) = \det(xI - J(\epsilon))$ (Proposition 1).
- **Spectral mapping theorem** (`SpectralMapping.lean`): lift of $J(\epsilon)$-eigenvectors to $U$-eigenvectors with eigenvalues $e^{\pm i\theta}$ (Proposition 2).
- **Invariant arc subspace** (`InvariantArcSpace.lean`): $3k + 2$ arc equivalence classes $A^{\mathrm{inv}}$, orthonormal basis $\{e_a\}$, decomposition of $\psi_0$, and inner products $\langle e_a, \varphi_\pm \rangle$ (Lemma 1).
- **Spectral truncation & star projections** (`InvariantSpectralDecomp.lean`): two-mode approximation of $\langle e_a, \psi_t \rangle$ (Eq. (17)), star-arc amplitudes (Lemma 4), initial-state overlaps (Lemma 5), and the one-step reflection $\psi_{t+1}(S_+) = -\psi_t(S_-)$.
- **Perturbation expansion** (`Perturbation.lean`, `KatoCoeffIdentity.lean`, `KatoBranch.lean`): spectrum of $T(0)$ (Lemma 2), reduced resolvent $S$ (Eqs. (11)–(12)), equivalence of recursive Rayleigh--Schrödinger and Kato resolvent trace coefficients (Eq. (10)), convergent power series $(\lambda(\epsilon), u(\epsilon))$ (Lemma 3 / Eq. (14), Eq. (13)), and perturbed eigenpair of $J(\epsilon)$ (Proposition 3).
- **Pulsation & optimal running time** (`Pulsation.lean`): eigenangle asymptotics $\theta \sim \sqrt{2 m k^k k! \epsilon^{k+1}}$ (Eq. (19)), uniform approximation $\sup_{v^*, t} |p_s(t) - \sin^2(t\theta)| \to 0$ (Eq. (18)), Theorem 1, Theorem 2, and concrete non-vacuity checks on $J(5, 2) \wedge_{v^*} S_1$.

Minor typographical discrepancies in `arXiv:2411.01468v1` are documented—together with compiling counterexamples where applicable and the amended statements—in `## Formalization Notes`.

## Module Map

| Source section / statement (`main.tex`) | Lean module | Key declarations (`Papers.arxiv_2411_01468`) |
|:--- |:--- |:--- |
| Sec. 2: $J(n,k) \wedge_{v^*} S_m$, $U$, $\psi_0$ (Eq. (1)), $p_s(t)$ | `Model.lean` | `johnsonStarGraph`, `groverWalkOp`, `groverWalkOp_mul_conjTranspose`, `initialState`, `evolveState`, `starFindingProb` |
| Sec. 4 (Proposition 1, Eq. (3)) | `JohnsonReduction.lean` | `shellJ`, `projWalkMatrix`, `detailedBalance_projWalkMatrix`, `symWalkMatrix`, `charpoly_projWalkMatrix_eq_symWalkMatrix`, `projWalkMatrix_mulVec_iff_symWalkMatrix_mulVec` |
| Sec. 4 (Proposition 2) | `SpectralMapping.lean` | `liftShellVec`, `smtDartState`, `smtDartState_eigenvector`, `smtDartState_norm_sq` |
| Sec. 3 (Theorems 1–2), Sec. 4 (Eqs. (18)–(19)) | `Pulsation.lean` | `pulsationAngle`, `optimalTimeSteps`, `pulsationAngle_asymptotic`, `starFindingProb_uniform_approx`, `pulsation_prob_even_tendsto`, `pulsation_prob_odd_tendsto`, `optimalTimeSteps_asymptotic` |
| Sec. 4 (Lemma 1) | `InvariantArcSpace.lean` | `InvArcClass`, `invArcBasisVec`, `invArcBasisVec_orthonormal`, `initialState_eq_sum_invArcBasisVec`, `smtDartState_inner_invArcBasisVec` |
| Sec. 4 (Lemmas 4–5, Eq. (17)) | `InvariantSpectralDecomp.lean` | `smtDartState_inner_starIn`, `smtDartState_inner_starOut`, `smtDartState_inner_initialState_formula`, `evolveState_inner_invArcBasisVec_approx`, `evolveState_starIn_step_eq_neg_starOut`, `starFindingProb_eq_normSq_starIn_add_starOut` |
| Sec. 4 (Lemma 2, Eq. (10)) | `Perturbation.lean`, `KatoCoeffIdentity.lean` | `perturbT0`, `charpoly_perturbT0`, `reducedResolventT0`, `katoEigenCoeff_eq_zero_of_le`, `katoEigenCoeff_succ`, `katoSeriesPair_fst_eq_katoEigenCoeff` |
| Sec. 4 (Proposition 3, Lemma 3, Eqs. (13)–(14)) | `KatoBranch.lean` | `katoEigenBranch`, `katoEigvecBranch`, `katoEigenBranch_asymptotic`, `katoEigvecBranch_sub_one_bound`, `projWalkMatrix_eq_perturbT`, `symWalkMatrix_perturbed_eigenpair` |
