# Exponential Decay Property for Eigenfunctions of Quantum Walks (`arXiv:2403.04214v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kazuyuki Wada, *"Exponential decay property for eigenfunctions of quantum walks"* (`arXiv:2403.04214v2`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproven hypotheses. In addition to the paper's main exponential decay results, the cited Segawa–Suzuki spectral mapping principle and the Fuda–Funakawa–Suzuki discrete-spectrum existence theorem for multi-dimensional split-step quantum walks with a single-site coin defect are formalized from first principles under standard Lean axioms.

## Source & Attribution

- **Title**: *Exponential decay property for eigenfunctions of quantum walks*
- **Author(s)**: Kazuyuki Wada
- **Copyright**: Copyright © 2024 Kazuyuki Wada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04214 (`arXiv:2403.04214v2`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2403_04214` and are exported by [Papers/arxiv-2403.04214.lean](Papers/arxiv_2403_04214/):

| Module | Source correspondence | Key declarations |
| :--- | :--- | :--- |
| [Setup.lean](Papers/arxiv_2403_04214/Setup.lean) | Section 2 (`Def:propagate`, `Ass:main`, $d(\lambda)$, `Lem:spec`) | `FinitelyPropagatesAt`, `FinitelyPropagates`, `spectralGap`, `spectralDist`, `norm_sub_smul_ge_of_proj_Ico_eq_zero`, `norm_sub_smul_ge_of_proj_Ico_eq_zero_dist` |
| [SpectralCutoff.lean](Papers/arxiv_2403_04214/SpectralCutoff.lean) | Section 2 (`\Lambda`, `\Lambda_N`, `Lem:cutoff1`, `Lem:cutoff2`) | `stepBin`, `ceilStep`, `stepWeight`, `stepWeightCutoff`, `expStepWeightOp`, `expCutoffOp`, `expNegCutoffOp`, `norm_expStepWeightOpCommCLM_le`, `norm_comm_expCutoffOp_mul_expNegCutoffOp_le` |
| [MainTheorem.lean](Papers/arxiv_2403_04214/MainTheorem.lean) | Section 2 (`thm:main`) | `expMulOp`, `expStepWeightOp_domain_le_expMulOp_domain`, `mem_domain_exp_of_mem_ker_discreteSpectrum`, `mem_domain_exp_of_mem_ker_discreteSpectrum_dist`, `exists_unitary_finitelyPropagates_discreteSpectrum` |
| [QuantumWalk.lean](Papers/arxiv_2403_04214/QuantumWalk.lean) | Section 3 ($\mathcal{H}$, $S$, $C$, $U$, $\lvert Q \rvert$) | `WalkCell`, `WalkHilbert`, `ScalarLatticeHilbert`, `shiftOp`, `coinOp`, `walkOp`, `absPosOp`, `walkOp_finitelyPropagatesAt_one` |
| [SpectralMapping.lean](Papers/arxiv_2403_04214/SpectralMapping.lean) | Section 3 (Segawa–Suzuki spectral mapping) | `coinReflection`, `walkUnitary`, `reducedOp`, `ker_walkUnitary_equiv_ker_reducedOp`, `isFredholm_walkUnitary_sub_of_isFredholm_reducedOp_sub`, `mem_discreteSpectrum_walkUnitary_of_mem_realDiscreteSpectrum` (via `Complex.joukowsky`) |
| [DiscreteSpectrum.lean](Papers/arxiv_2403_04214/DiscreteSpectrum.lean) | Section 3 (`D`, `Ass:coin`, `Ass:FFS2`, `a_\Omega`, `a_\Phi`, `Ass:FFS3`, `D_l`, `Thm:FFS`) | `UnitShiftDomain`, `DirUnitShiftDomain`, `IsCoinAssump`, `IsFFS2Assump`, `IsFFS3Assump`, `siteSpinExpect`, `coinCoiso`, `notMem_pointSpectrum_reducedOp_one_and_neg_one`, `exists_discreteSpectrum_near_unperturbed`, `exists_discreteSpectrum_near_unperturbed_euclid` |
| [Application.lean](Papers/arxiv_2403_04214/Application.lean) | Section 3 (`Thm:exp`, `Coro:FFS`) | `mem_domain_exp_absPosOp_of_mem_ker_discreteSpectrum`, `mem_domain_exp_absPosOp_of_mem_ker_discreteSpectrum_dist`, `pointwise_exp_decay_of_mem_domain_exp_absPosOp`, `coro_FFS_pointwise_exp_decay`, `coro_FFS_pointwise_exp_decay_dist`, `coro_FFS_pointwise_exp_decay_euclid`, `exists_concrete_quantumWalk_exp_decay` |

## Formalization Notes

- **Spectral gap and finite dimensions**: In finite dimensions the essential spectrum is empty; `spectralGap` uses `Metric.infEDist lam (essentialSpectrum ℂ U)` (which equals `⊤` when `essentialSpectrum ℂ U = ∅`), and `ofReal_spectralDist_eq_spectralGap` identifies `ENNReal.ofReal (spectralDist U lam)` with `spectralGap U lam` whenever `(essentialSpectrum ℂ U).Nonempty` (e.g., on `WalkHilbert d` for `d ≥ 1`).
- **Source proof notes**: None — every compiled theorem, lemma, and corollary statement holds without substantive divergence. Minor typographical and proof-internal details in the source (`ExpdecayQW2.tex`) are handled transparently:
  - In Theorem 3.5 (`ExpdecayQW2.tex:449`), the radius inequality `< \delta` omitted after $\|(p, q) - (p_0, 0)\|_{\mathbb{R}^d \times \mathbb{C}^d}$ is restored in `exists_discreteSpectrum_near_unperturbed_euclid` (with the corresponding coordinate-wise box neighborhood in `exists_discreteSpectrum_near_unperturbed`).
  - In the definition of $\mathrm{Dom}(|Q|)$ (`ExpdecayQW2.tex:453`), the omitted square on $\|u(x)\|_{\mathbb{C}^{2d}}$ is supplied in `absPosOp` (`QuantumWalk.lean`), ensuring self-adjointness.
  - In the proof of Lemma 2.6 (`ExpdecayQW2.tex:188`), the spectral cutoff set `X` is taken to be the closed disk `dist μ λ ≤ a'` inside `spectrum ℂ U` rather than a circle arc $\mathrm{Arc}(\lambda, \theta)$ (whose distance $a$ from $\sigma_{\mathrm{ess}}(U)$ does not alone keep points in $S^1 \setminus X$ at distance $> a$ from $\lambda$); this choice is still finite, yields a finite-rank spectral projection, and ensures $|\mu - \lambda| > a'$ on `spectrum ℂ U \ X`.
  - In the proof of Lemma 2.8 (`ExpdecayQW2.tex:248-335`), the commutator bound is derived directly on the spectral step decomposition without invoking Duhamel's formula or dropping the boundary bin $B_{N+1}$.

### Non-Vacuity Witnesses

- `exists_unitary_finitelyPropagates_discreteSpectrum` (`MainTheorem.lean`) constructs a rank-1 Householder reflection on $\ell^2(\mathbb{N}, \mathbb{C})$ with respect to the nonnegative position operator, exhibiting a discrete eigenvalue `-1`, nonempty essential spectrum `{1}`, and exponential domain membership at decay rate `1 / 2`.
- `exists_concrete_quantumWalk_exp_decay` (`Application.lean`) constructs an explicit `d = 2` split-step quantum walk on `WalkHilbert 2` with defect coin `C₀` and background coin `C₁` satisfying `IsCoinAssump`, `IsFFS2Assump`, and `IsFFS3Assump` jointly, together with shift parameters `(p, q) ∈ DirUnitShiftDomain 2 0`, a discrete eigenvalue `lam`, a nonzero eigenfunction `ψ`, and a decay rate `δ > 0` satisfying `2 * Real.sinh δ < spectralDist U lam` and pointwise decay $\|\psi(x)\| \le C e^{-\delta |x|}$.
