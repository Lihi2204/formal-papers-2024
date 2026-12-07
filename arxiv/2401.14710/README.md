# Lower Bounds on Mutual Information for Linear Codes Transmitted over Binary Input Channels, and for Information Combining

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of `arXiv:2401.14710v1` by Uri Erez, Or Ordentlich, and Shlomo Shamai (Shitz), *"Lower Bounds on Mutual Information for Linear Codes Transmitted over Binary Input Channels, and for Information Combining"* (2024).

## Source & Attribution

- **Title**: *Lower Bounds on Mutual Information for Linear Codes Transmitted over Binary Input Channels, and for Information Combining*
- **Author(s)**: Uri Erez, Or Ordentlich, Shlomo Shamai
- **Copyright**: Copyright © 2024 Uri Erez, Or Ordentlich, Shlomo Shamai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14710 (`arXiv:2401.14710v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, and quantitative remarks of `arXiv:2401.14710v1` (Sections I–IV and Appendix) are formalized inside `namespace Papers.arxiv_2401_14710` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization is stated directly on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- Discrete probability mass functions `PMF`, uniform finite distributions `PMF.uniformFintype`, mixtures `PMF.mix`, and conditional distributions `PMF.fiberCond`.
- Discrete memoryless channels `InformationTheory.DiscreteChannel`, $n$-fold channel extensions `InformationTheory.dmcExtend`, channel output distributions `InformationTheory.channelOutputPMF`, and channel mutual information `InformationTheory.channelMutualInfo`.
- Linear codes `TauCeti.LinearCode (ZMod 2) (Fin n)` (submodules of `Fin n → ZMod 2`).
- Base-2 Shannon entropy and polymatroid rank inequalities `InformationTheory.IsPolymatroidRank`.

## Formalization Notes

- **Finite-alphabet BMS channels (`Papers/arxiv-2401.14710/Applications.lean`)**: `BmsChannel` (**Definition 1**, `LessCapable.tex:273–276`) models binary-input memoryless output-symmetric channels with finite output alphabet `Y` and finite noise-index alphabet `A` (`[Fintype Y] [Fintype A]`), representing channel transitions and subchannel mixtures as discrete `PMF`s.
- **Domain of $\alpha_t = t / \eta_t$ at $t = 0$ (`Papers/arxiv-2401.14710/Basic.lean`)**: Section II (`LessCapable.tex:227`) writes $\alpha_t \le 1$ for $0 \le t \le 1$, whereas $\eta_0 = 0$ makes $t / \eta_t$ indeterminate ($0/0$) at $t = 0$ (with right limit $\lim_{t \to 0^+} \alpha_t = \frac{\log_2 e}{2} \approx 0.7213$). Accordingly, `bscCapSdpiRatio_le_one` and `bscCapSdpiRatio_nonneg` are stated on $0 < t \le 1$, while `le_bscSdpiCoeff` holds on $[0, 1]$ and `thm_main`, `cor_bms1`, `cor_bec_t_bound`, and `remark4_bsc_bec_repetition_bounds` also hold at $t = 0$ where the mutual informations vanish.
- **Definition 2 and Theorem 3 (`Papers/arxiv-2401.14710/Applications.lean`)**: In Definition 2 (`LessCapable.tex:481–483`), because BEC capacity $t$ ranges over $[0, 1]$, `IsEpsInfoCapAchievingBEC` applies to any nonempty binary code $C \subseteq \{0, 1\}^n$ (`codePMF`) with $0 < n$, rate `Real.logb 2 (Nat.card C : ℝ) / n = R`, and $R < 1$ so that $t \in (R, 1]$ is non-empty and matches Theorem 3 (while `isEpsInfoCapAchievingBEC_linearCode_iff` connects this directly to `LinearCode (ZMod 2) (Fin n)` with `(Module.finrank (ZMod 2) C : ℝ) / n = R`). In the informal proof of Theorem 3 (`LessCapable.tex:510–512`), the displayed bound prints $n R (1 - \varepsilon)$ where the theorem statement (`LessCapable.tex:489`) and `LessCapable.tex:500` have $n(R - \varepsilon) = n R (1 - \varepsilon / R)$; `thm_applications_bsc_lower_bound` proves the exact statement with $n(1 - \varepsilon / R)$.

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Key Formalized Declarations |
|:--- |:--- |:--- |
| Section I & II Preliminaries (Entropy, SDPI coefficient $\eta_t$, ratio $\alpha_t$, Mrs. Gerber functions $\varphi(p,u)$ and $\psi(p,x)$) | `Papers/arxiv-2401.14710/Basic.lean` | `binEntropy2`, `invBinEntropy2`, `bscSdpiCoeff` (Eq. (6)), `bscCapSdpiRatio` (Eq. (7)), `le_bscSdpiCoeff`, `bscCapSdpiRatio_le_one`, `half_logb_exp_lt_bscCapSdpiRatio`, `binConv`, `mglPhi`, `mglPsi`, `mglPsiEnvelope` |
| Section I & II Channels (BEC, BSC, Erasure channels, Degraded / More-Noisy / Less-Capable orderings, Single-coordinate SDPI) | `Papers/arxiv-2401.14710/Channels.lean` | `erasureChannel`, `becChannel`, `bscChannel`, `becMutualInfo`, `bscMutualInfo`, `channelComp`, `IsDegraded`, `IsMoreNoisy`, `IsLessCapable`, `channelMutualInfo_channelComp_erasureChannel`, `channelMutualInfo_channelComp_bscChannel_le`, `isMoreNoisy_bscChannel_becChannel` |
| Section II Main Result (Shifted linear code $X \sim \mathrm{Unif}(\mathcal{C}+c)$, Recursive mutual information step, Theorem 1, Remark 1) | `Papers/arxiv-2401.14710/MainResult.lean` | `shiftedLinearCodePMF`, `channelMutualInfo_coord_shiftedLinearCodePMF_ge` (Eq. (9)), `posteriorSndChannel`, `channelMutualInfo_dmcExtend_succ` (Eq. (11)), `becMutualInfo_succ` (Eq. (12)), `bscMutualInfo_succ_ge` (Eqs. (13)/(15)), `bscMutualInfo_shiftedLinearCodePMF_ge` / `thm_main` (**Theorem 1**, Eq. (8)), `remark1_capacity_fraction_ge` (**Remark 1**) |
| Section II Remark 2 & Appendix (Polymatroid subset entropy, Shearer's lemma, Lemma 1 BEC ratio monotonicity, Mrs. Gerber comparison) | `Papers/arxiv-2401.14710/GerberAndAppendix.lean` | `subsetEntropyBits`, `isPolymatroidRank_subsetEntropyBits`, `becMutualInfo_eq_sum_subsetEntropyBits`, `mul_le_sum_bernoulliSubsetWeight_inter` (Eq. (32)), `becMutualInfo_div_le_becMutualInfo_div` (**Appendix Lemma 1**), `becMutualInfo_div_antitoneOn`, `mul_mglPsi_becMutualInfo_le` (**Remark 2**, Eq. (10)), `bscMutualInfo_bernoulliProdPMF_div_lt` (**Remark 2**, Eq. (11)) |
| Section II BMS Channels & Section IV Applications (Tensorized channel orderings, Definition 1 BMS channels, Corollaries 1–2, Definition 2, Theorem 3) | `Papers/arxiv-2401.14710/Applications.lean` | `IsDegraded.dmcExtend`, `IsLessCapable.dmcExtend`, `binEntropy2_binConv_invBinEntropy2_sum_le` (Mrs. Gerber's Lemma), `BmsChannel` (**Definition 1**), `cor_bms1` (**Corollary 1**), `cor_bec_t_bound` (**Corollary 2**), `codePMF`, `IsEpsInfoCapAchievingBEC` (**Definition 2**), `isEpsInfoCapAchievingBEC_linearCode_iff`, `thm_applications_bsc_lower_bound` (**Theorem 3**, Eq. (29)) |
| Section III Information Combining (Multi-look repetition channel $W^{\otimes n}$, Theorem 2, Remarks 3–4) | `Papers/arxiv-2401.14710/InformationCombining.lean` | `repetitionChannel`, `channelMutualInfo_repetitionChannel_succ`, `channelMutualInfo_repetitionChannel_erasureChannel` (Eq. (20)), `HasInputSdpiBound`, `inputSdpiCoeff` (Eq. (4)), `infoCombiningAlpha` (Eq. (22)), `thm_combining_div` / `thm_combining` (**Theorem 2**, Eqs. (3), (21)–(22)), `exp_bound_repetitionChannel_of_hasInputSdpiBound` (Eq. (5)), `div_pmfEntropyBase_le_inputSdpiCoeff` (**Remark 3**, Eq. (26)), `remark4_bsc_bec_repetition_bounds` & `remark4_universal_bsc_repetition_lower_bound` (**Remark 4**, Eqs. (27)–(28)) |
