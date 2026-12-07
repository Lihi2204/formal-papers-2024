# Band-Limited Wavelets Beyond Gevrey Regularity (`arXiv:2402.16426v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Nenad Teofanov, Filip Tomić, and Stefan Tutić**, *Band-limited wavelets beyond Gevrey regularity* (`arXiv:2402.16426v1`, `main.tex`, compiled body lines 1–1163).

## Formalization Notes

### 1. Failure vs. Validity of Komatsu's `(M.2)'` for $M_p^{\tau,\sigma}$ (Remark 2.1, Subsection 2.3, `main.tex:375-378`)

- **Source statement** (Remark 2.1, `main.tex:375-378`, `arXiv:2402.16426v1`):
  > "The estimate $\widetilde{(M.2)}$ is sharp in the sense that $M_p^{\tau,\sigma}$ does not satisfy $(M.2)$ for any choice of $\tau > 0$ and $\sigma > 1$. More precisely, $\widetilde{(M.2)'}$ holds for $C > 1$ and therefore $M_p^{\tau,\sigma}$ fails to satisfy a weaker condition $(M.2)'$ (see [PTT-01])."
- **Note**: For the defining sequence $M_p^{\tau,\sigma} = p^{\tau p^\sigma}$ ($M_0^{\tau,\sigma} = 1$, $\tau > 0$, $\sigma \ge 1$) and Komatsu's moderate-growth condition `(M.2)'` ($\exists A, C > 0,\ \forall p \in \mathbb{N}_0,\ M_{p+1} \le A C^p M_p$), while $(M.2)$ indeed fails for all $\tau > 0$ and $\sigma > 1$ (`Papers.arxiv_2402_16426.extendedGevreyM_not_M2`), the weaker condition `(M.2)'` **holds** whenever $1 \le \sigma < 2$. Taking logarithms:
  $$\ln M_{p+1}^{\tau,\sigma} - \ln M_p^{\tau,\sigma} = \tau\bigl((p+1)^\sigma \ln(p+1) - p^\sigma \ln p\bigr) = O(p^{\sigma - 1} \ln p),$$
  which is $O(p)$ whenever $1 \le \sigma < 2$ and superlinear when $\sigma \ge 2$.
- **Formalization**:
  - Disproof of the blanket claim (using only standard Lean axioms): `Papers.arxiv_2402_16426.not_forall_not_satisfiesM2Prime_extendedGevreyM` (explicitly witnessed at $\tau = 1, \sigma = 3/2$) and `Papers.arxiv_2402_16426.extendedGevreyM_M2prime_of_lt_two` in `Papers/arxiv_2402_16426/LambertAndSequences.lean` and `Papers/arxiv_2402_16426/WaveletDecay.lean`.
  - Sharp threshold repair: `Papers.arxiv_2402_16426.extendedGevreyM_not_M2prime_of_two_le` ($\sigma \ge 2$) and `Papers.arxiv_2402_16426.extendedGevreyM_satisfiesM2Prime_iff` ($\forall \tau > 0,\, \sigma \ge 1,\ \mathrm{SatisfiesM2Prime}(M^{\tau,\sigma}) \iff \sigma < 2$).
- **Downstream impact**: None. Every downstream result in the paper (Propositions 2.5 and 3.4, Lemmas 2.4, 3.1, and 3.3, Remark 3.6, and Theorem 3.7) uses only `(M.1)`, $\widetilde{(M.2)'}$, $\widetilde{(M.2)}$, or `(M.3)'` and holds unconditionally as proved.

## Source & Attribution

- **Title**: *Band-limited wavelets beyond Gevrey regularity*
- **Author(s)**: Nenad Teofanov, Filip Tomić, Stefan Tutić
- **Copyright**: Copyright © 2024 Nenad Teofanov, Filip Tomić, Stefan Tutić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16426v1 (`arXiv:2402.16426v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions and proofs in `Papers/arxiv_2402_16426/` live strictly in `namespace Papers.arxiv_2402_16426` and are verified `sorry`-free using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- All cited analytical prerequisites in the paper (Proposition 2.2, Lemma 2.4, Proposition 2.5, Gelfand–Shilov Leibniz Lemma 3.5, generalized Meyer MRA construction, and extended-Gevrey Paley–Wiener Proposition 3.4) are formally proved from first principles using only standard Lean axioms.
- One mathematical discrepancy in Remark 2.1 (Subsection 2.3, `main.tex:375-378`, asserting failure of Komatsu's `(M.2)'` for $M_p^{\tau,\sigma}$ across all $\tau > 0, \sigma > 1$) is formally refuted for $1 \le \sigma < 2$ and sharply characterized (`(M.2)'` holds iff $\sigma < 2$); see [Formalization Notes](#formalization-notes). None of the downstream lemmas, propositions, or theorems depend on `(M.2)'` for $M_p^{\tau,\sigma}$, so every numbered result of the paper holds unconditionally as proved.

## Paper-to-Module Map

| Paper Section / Result | `main.tex` Label / Location | Lean Module & Key Declarations |
| --- | --- | --- |
| Sec. 1 eq. (1) Exponential decay obstruction (`[Dau, Cor. 5.5.3]`) | `Eq:exp-decay`, line 164 | `ExpDecayObstruction`: `not_orthonormal_of_bounded_iteratedDeriv_of_exp_decay`, `not_orthonormal_of_bounded_iteratedDeriv_of_exp_decay_complex`, `memLp_two_of_continuous_of_exp_decay` (plus band-limited special case `WaveletDecay`: `not_orthonormal_of_isBandLimited_of_exp_decay`) |
| Sec. 1 Subexponential decay obstruction | `Eq:subexp-decay`, line 176 | `WaveletObstructions`: `gevreyClass_angularInvFourier_of_subexp_decay`, `not_subexp_decay_of_fourier_not_gevrey` |
| Sec. 1 Moritoh–Tomoeda decay obstruction | `Eq:moritoh-decay`, lines 184–194 | `WaveletObstructions`: `moritohLog`, `moritohWeight`, `not_moritoh_decay_of_fourier_not_gevrey` |
| Sec. 1 eq. (2) Lambert decay ($\sigma = 2$) | `Eq:Lambert-decay`, line 202 | `WaveletDecay`: `lambertAssocFunc_two`, `exists_extendedGevrey_orthonormal_wavelet_lambert_decay_sq` |
| Sec. 1 Non-Gevrey Fourier transform & optimality | `main.tex:254` | `WaveletObstructions`: `not_gevreyClass_fourier_wavelet_of_deriv_at_zero`; `WaveletDecay`: `exists_nonGevrey_cutoff_and_extendedGevrey_wavelet` |
| Sec. 2.2 Lambert $W$ inequalities | `(W1)`–`(W3)`, eq. (3), lines 291–323 | `LambertAndSequences`: `lambertW_sharp_bounds`, `lambertW_mul_log_eq_log`, `lambertW_isEquivalent_log`, `lambertW_const_mul_isEquivalent` |
| Sec. 2.3 Defining sequences, Komatsu conditions & Remark 2.1 | `(M.1)`–`(M.3)'`, $\widetilde{(M.2)'}$, $\widetilde{(M.2)}$, eq. (4), Remark 2.1, lines 327–378 | `LambertAndSequences`: `extendedGevreyM`, `extendedGevreyM_logConvex`, `extendedGevreyM_moderate_growth_prime`, `extendedGevreyM_moderate_growth`, `extendedGevreyM_ratio_le`, `summable_extendedGevreyM_ratio`, `extendedGevreyM_not_M2`, `extendedGevreyM_M2prime_of_lt_two`, `extendedGevreyM_not_M2prime_of_two_le`; `WaveletDecay`: `not_forall_not_satisfiesM2Prime_extendedGevreyM`, `extendedGevreyM_satisfiesM2Prime_iff` |
| Sec. 2.4 Associated functions & Prop. 2.2 | `asocirana`, `TeoremaAsocirana` (eq. (7)), `AlmostIncreasing` (eq. (8)), lines 381–431 | `AssociatedFunctions`: `assocFunc`, `lambertAssocFunc`, `assocFunc_asymptotic_bounds`, `lambertAssocFunc_monoOn`, `lambertAssocFunc_almost_increasing`; `WaveletDecay`: `lambertAssocFunc_add_le` |
| Sec. 2.5 Def. 2.3 Extended Gevrey classes | `def:extendedGervey`, eqs. (9)–(12), lines 527–604 | `ExtendedGevrey`: `GevreyClass`, `ExtendedGevreyRoumieu`, `ExtendedGevreyBeurling`, `CompactExtendedGevreyRoumieu`, `CompactExtendedGevreyBeurling`, `ExtendedGevreyRoumieuInter`, `ExtendedGevreyBeurlingInter`, `CompactExtendedGevreyRoumieuInter`, `CompactExtendedGevreyBeurlingInter`, class embeddings & $\mathcal{E}_{\{\tau,1\}} = \mathcal{G}_\tau$ |
| Sec. 2.5 Lemma 2.4 Compactly supported cutoffs | `teoremaKompaktannosac`, lines 609–611 | `CutoffConstruction`: `exists_compactExtendedGevrey_prod` |
| Sec. 2.5 Prop. 2.5 Algebra, deriv., superpos., affine | `OsobineKlasa` `i)`–`iv)`, lines 627–643 | `ExtendedGevrey` (`i)`, `ii)`, `iv)` via `mul`, `partialDerivVec`, `comp_add_right`, `comp_smul`) & `ExtendedGevreySuperposition` (`iii)` entire-function composition) |
| Sec. 3 Lemma 3.1 Extended Gevrey cutoff | `NasaCutoff`, lines 685–769 | `CutoffConstruction`: `exists_compactExtendedGevreyInter_cutoff` |
| Sec. 3 Remark 3.2 Sharp non-Gevrey cutoff | `rem-sharp`, lines 771–773 | `CutoffConstruction`: `exists_cutoff_extendedGevrey_not_gevrey`; `WaveletDecay`: `exists_nonGevrey_cutoff_and_extendedGevrey_wavelet` |
| Sec. 3 Generalized Meyer MRA & Lemma 3.3 | `Prop:F-of-psi`, `ba`, `psi`, lines 778–837 | `PaperLib/Analysis/WaveletMRA/GeneralizedMeyer.lean` + `WaveletConstruction`: `thetaCutoff`, `ExtendedGevreyMeyerWaveletData`, `exists_extendedGevrey_orthonormal_wavelet` |
| Sec. 3 Prop. 3.4 Extended Gevrey Paley–Wiener | `NASPW`, eq. (25)–(26), lines 842–879 | `PaleyWiener`: `angularInvFourier_norm_le_exp_neg_assocFunc`, `paleyWiener_extendedGevrey`, `paleyWiener_extendedGevrey_roumieu` |
| Sec. 3 Lemma 3.5 & Remark 3.6 Gelfand–Shilov | `LemaNejednakost`, `RemarkNejednakost`, lines 884–909 | `PaleyWiener`: `gelfandShilov_mul_pow_iteratedDeriv_bound`, `remarkWeight`, `remarkWeight_satisfies_cond`, `gelfandShilov_remarkWeight_bound_uniform` |
| Sec. 3 Theorem 3.7 Wavelet decay estimates | `Th:first-estimate` `i)`–`ii)`, eqs. (27)–(28), lines 917–1022 | `WaveletDecay`: `ExtendedGevreyMeyerWaveletData.psi_decay_zero_via_profile`, `ExtendedGevreyMeyerWaveletData.iteratedDeriv_psi_decay`, `ExtendedGevreyMeyerWaveletData.iteratedDeriv_psi_decay_uniform`, `exists_extendedGevrey_orthonormal_wavelet_decay` |

## Upstream Reusable Additions (`PaperLib/`)

- `PaperLib/Analysis/WaveletMRA/GeneralizedMeyer.lean`: constructs generalized Meyer scaling functions, multiresolution analyses $(V_k)_{k \in \mathbb{Z}}$, low-pass/high-pass filters, orthonormal wavelet Hilbert bases $\{\psi_{k, n}\}_{(k, n) \in \mathbb{Z}^2}$ of $L^2(\mathbb{R}, \mathbb{C})$ from any continuous cutoff $\theta$ satisfying `MeasureTheory.IsGeneralizedMeyerCutoff a θ` ($0 < a < \pi / 3$), and explicit pointwise `angularFourierScaled` / `angularInvFourier` formulas.

## Notes on Proof Formalization

- **Fourier shift convention**: Under the paper's convention $\widehat{f}(\xi) = \int f(x) e^{i x \xi}\,dx$ (`main.tex:286`) together with $\widehat{\psi}(\xi) = e^{i\xi/2} b_a(\xi)$ (`main.tex:823`), Fourier inversion gives $\psi(x) = (2\pi)^{-1} \widehat{b_a}(x - 1/2)$ (`ExtendedGevreyMeyerWaveletData.psi_coe_eq_inv_two_pi_mul_angularInvFourier_profile`), rather than $x + 1/2$ as printed in `main.tex:945`. The shift estimate `lambertAssocFunc_add_le` handles $|x| \le |x - 1/2| + 1/2$ directly.
- **Uniformity in $s \in (0, 1]$ in Theorem 3.7 `ii)`**: In the proof of `iteratedDeriv_psi_decay_uniform`, the polynomial factor $|\xi|^k \le R_K^k$ is passed directly as $A = R_K$ to the uniform Gelfand–Shilov bound `gelfandShilov_remarkWeight_bound_uniform` (with $(k!)^s \ge 1$ for $0 \le s \le 1$), ensuring that the resulting constants $C > 0$ and $R > 1$ are genuinely independent of $s \in (0, 1]$, $n \in \mathbb{N}_0$, and $x$.
- **Non-Gevrey cutoff in Remark 3.2**: In Lemma 3.1's infinite convolution construction, choosing a Gevrey-regular seed function yields a limit that remains in the same Gevrey class (`cutoff_from_gevreySeed_mem_gevrey` in `Papers/arxiv_2402_16426/CutoffConstruction.lean`). Obtaining a genuinely non-Gevrey cutoff $\phi \in \mathcal{D}_\sigma(\mathbb{R}) \setminus \bigcup_{t > 1} \mathcal{G}_t(\mathbb{R})$ as stated in Remark 3.2 therefore requires avoiding a Gevrey seed, as formally verified by `exists_cutoff_extendedGevrey_not_gevrey`.
