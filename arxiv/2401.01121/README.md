# The Crystalline Measure That Is Not a Fourier Quasicrystal

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. Yu. Favorov (*Serhii Favorov*), *"The crystalline measure that is not a Fourier Quasicrystal"* (`arXiv:2401.01121v1`).

## Source & Attribution

- **Title**: *The crystalline measure that is not a Fourier Quasicrystal*
- **Author(s)**: Serhii Favorov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.01121 (`arXiv:2401.01121v1`); arXiv math.FA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

A tempered distribution $\mu \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ is a **crystalline measure** if both $\mu$ and its distributional Fourier transform $\widehat{\mu} = \mathcal{F}\mu$ are discrete measures (order-zero distributions supported on locally finite subsets of $\mathbb{R}$), and a **Fourier quasicrystal** if in addition the total variation measures $|\mu|$ and $|\widehat{\mu}|$ have temperate growth (belong to $\mathcal{S}'(\mathbb{R})$).

Favorov constructs an explicit crystalline measure $\mu \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ that is not a Fourier quasicrystal:

1. **Lemma 1 (`Papers.arxiv_2401_01121.UnboundedConvolution`)**: If $u \in \mathcal{S}'(\mathbb{R}^d, \mathbb{C})$ is a discrete measure whose variation measure $|u|$ has temperate growth, then $|u|(B(0, r)) \le C r^T$ for $r \ge 1$ and the Schwartz convolution $(\mathcal{F}u * \varphi)(t)$ is bounded on $\mathbb{R}^d$ for every $\varphi \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$.
2. **Lemma 2 (`Papers.arxiv_2401_01121.DipoleWavePacket`, `Papers.arxiv_2401_01121.UnboundedConvolution`)**: If $u \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ restricts on each window $(\lambda_n - \frac{1}{2\lambda_n}, \lambda_n + \frac{1}{2\lambda_n})$ to the dipole $\tau_n^{-2/3}(\delta_{\lambda_n + \tau_n} - \delta_{\lambda_n})$ where $\tau_n \to 0^+$, $\lambda_n \to \infty$, and $\log \tau_n / \log \lambda_n \to -\infty$, then there exists $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ such that $(\mathcal{F}u * \varphi)(t)$ is unbounded on $\mathbb{R}$.
3. **Lemmas 3 & 4 and Spectral-Gap Grid (`Papers.arxiv_2401_01121.SpectralGapGrid`)**: Using Meyer–Kolountzakis $M_n$-periodic grid distributions $\sigma_{M_n}$ ($M_n = 32^{n+1}$) whose support and spectrum both miss $[-M_n/8, M_n/8]$, along with the shift-difference estimate $\|(\sigma_{M_n}^{h+\tau} - \sigma_{M_n}^h)(\varphi)\| \le 6 M_n^2 \|\varphi\|_{2,1} \|c\|_\infty \tau$ and super-exponentially decaying steps $\tau_n = (8 M_n \cdot 2^{(n+1)^2})^{-1}$, an inductive pigeonhole argument selects shifts $h_n \in (-M_n/32, M_n/32)$ and centers $\lambda_n \in [M_n, 2M_n)$ isolating each shifted peak $\lambda_n$ and $\lambda_n + \tau_n$ from all other grids.
4. **Main Theorem & Remark (`Papers.arxiv_2401_01121.CrystallineCounterexample`)**: The series $\mu = \sum_{n=0}^\infty \tau_n^{-2/3}(\sigma_{M_n}^{h_n + \tau_n} - \sigma_{M_n}^{h_n})$ converges in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$, defines a crystalline measure $\mu$, satisfies the local dipole hypothesis of Lemma 2 at $(\lambda_n, \tau_n)$, and therefore is not a Fourier quasicrystal. Moreover, $\mathcal{F}\mu$ is a crystalline measure whose convolution with a Schwartz test function is unbounded on $\mathbb{R}$ (hence not Bohr almost periodic).

## Module Map

- [`Papers/arxiv_2401_01121.lean`](Papers/arxiv_2401_01121/): Root umbrella re-exporting all submodules under `namespace Papers.arxiv_2401_01121`.
- [`Papers/arxiv_2401_01121/DipoleWavePacket.lean`](Papers/arxiv_2401_01121/DipoleWavePacket.lean): Thinned separation sequence (`exists_thinned_dipole_seq`), smooth compactly supported cutoff (`dipoleSmoothCutoff`), and Schwartz dipole wave packet series (`dipolePacket`, `dipoleTestFunction`).
- [`Papers/arxiv_2401_01121/UnboundedConvolution.lean`](Papers/arxiv_2401_01121/UnboundedConvolution.lean): Lemma 1 (`ball_variation_bound`, `bounded_fourier_conv_of_discrete_temperate`, `bounded_fourier_conv_of_discrete_temperate_euclid`) and Lemma 2 (`unbounded_fourier_conv_of_dipole_seq`).
- [`Papers/arxiv_2401_01121/SpectralGapGrid.lean`](Papers/arxiv_2401_01121/SpectralGapGrid.lean): Lemma 3 (`meyer_kolountzakis_grid_exists`), Lemma 4 (`period_grid_shift_sub_bound`), dyadic scales `scaleSeq`, step sequence `tauSeq`, Meyer–Kolountzakis grids `mkGrid`, and inductive pigeonhole construction of `shiftSeq` and `centerSeq` (`disjoint_shifted_mkGrid_of_ne`, `shifted_mkGrid_local_dipole`).
- [`Papers/arxiv_2401_01121/CrystallineCounterexample.lean`](Papers/arxiv_2401_01121/CrystallineCounterexample.lean): Counterexample distribution (`counterexampleTerm`, `counterexampleDistribution`), proof that `μ` is crystalline (`isCrystallineMeasure_counterexampleDistribution`), local dipole restriction (`counterexampleDistribution_local_dipole`), Main Theorem (`not_isFourierQuasicrystal_counterexampleDistribution`, `exists_crystallineMeasure_not_fourierQuasicrystal`), and Remark on `𝓕 μ` (`fourier_counterexample_crystalline_unbounded_conv`).
- Reusable foundational libraries in `PaperLib/`:
  - [`PaperLib/Analysis/Fourier/CrystallineMeasure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/CrystallineMeasure.lean): Ball-finite sets (`Set.BallFinite`), distributional support (`TemperedDistribution.distSupport`), order-zero distributions (`TemperedDistribution.IsOrderZero`), discrete measures (`TemperedDistribution.IsDiscreteMeasure`), crystalline measures (`TemperedDistribution.IsCrystallineMeasure`), outer-regular variation measure (`TemperedDistribution.variationMeasure`), Fourier quasicrystals (`TemperedDistribution.IsFourierQuasicrystal`), and Schwartz convolutions (`TemperedDistribution.schwartzConv`).
  - [`PaperLib/Analysis/Fourier/MeyerKolountzakis.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/MeyerKolountzakis.lean): Weighted Schwartz seminorms (`SchwartzMap.weightedSeminorm`), spatial translation (`TemperedDistribution.translate`), $M$-periodic grid distributions and distributional Poisson summation (`SchwartzMap.periodGridTemperedDistribution`, `SchwartzMap.fourier_periodGridTemperedDistribution`), Meyer–Kolountzakis spectral-gap grids (`SchwartzMap.exists_meyerKolountzakis_periodGrid`), and shift-difference estimates (`SchwartzMap.norm_periodGrid_shift_sub_le`).

## Verification Scope

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
