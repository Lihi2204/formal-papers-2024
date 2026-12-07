# Shadowing and Hyperbolicity for Linear Delay Difference Equations (`arXiv:2401.10767v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of:

> Lucas Backes, Davor Dragičević, and Mihály Pituk, *Shadowing and hyperbolicity for linear delay difference equations*, `arXiv:2401.10767v2`, *Proceedings of the Royal Society of Edinburgh Section A: Mathematics* (2024), DOI: `10.1017/prm.2024.124`.

All definitions, intermediate lemmas, claims, and main theorems from `main.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- Section 2 (`theorem_mainresult1` and all supporting claims) is formalized over an arbitrary real or complex Banach space `[RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]`, proving Schäffer's lemma directly via the open mapping theorem and compactness approximation rather than invoking an external lemma.
- Section 3 uses the standard $\ell_2$-norm on $\mathbb{C}^d$ (`EuclideanSpace ℂ (Fin d)`) and its induced operator norm `matOpNorm`, which satisfies the compatibility condition `|x^* y| ≤ |x^*| |y|` with constant $1$ and matches $|\cdot|_2$ in the quadratic identity $c = |(v\Psi(0))^*|_2^2$. Because all norms on $\mathbb{C}^d$ are equivalent, the exponential kernel decay condition and shadowing property are norm-invariant.
- Two minor typographical slips appear in the source prose (`main.tex` line 1074 writes $n - m \ge N'$ where $m - n \ge N'$ is meant, and lines 1310–1311 refer to Theorem 3 while proving Theorem 4); no compiled mathematical statement is affected.

## Source & Attribution

- **Title**: *Shadowing and hyperbolicity for linear delay difference equations*
- **Author(s)**: Lucas Backes, Davor Dragicevic, Mihaly Pituk
- **Copyright**: Copyright © 2024 Lucas Backes, Davor Dragicevic, Mihaly Pituk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10767v2 (`arXiv:2401.10767v2`); DOI: https://doi.org/10.1017/prm.2024.124; Proceedings of the Royal Society of Edinburgh Section A: Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory

- `Papers/arxiv_2401_10767.lean`: top-level module re-exporting all submodules below.
- `Papers/arxiv_2401_10767/Defs.lean`: finite-delay phase space $\mathcal{B}_r$, linear functional $L_n$, solution operator $T(n,m)$, shadowing (Definition 1), exponential dichotomy (Definition 2), and stable subspaces $\mathcal{S}(m)$.
- `Papers/arxiv_2401_10767/SchafferLemma.lean`: subcompleteness, transition operators $U(n,m)$, covariant sequences, algebraic regularity, and Schäffer's lemma (Lemma 1).
- `Papers/arxiv_2401_10767/SchafferAndSubspace.lean`: Perron property (Claim 1), backward invariance (Claim 2), algebraic decomposition (Claim 3), subcompleteness (Claim 4), eventual compactness (Claim 5), closedness and finite codimension of $\mathcal{S}(0)$ (Claim 6), and complementation of $\mathcal{S}(0)$.
- `Papers/arxiv_2401_10767/FiniteDelayDichotomy.lean`: uniqueness and norm control in the complement $\mathcal{U}$ (Claim 7), propagated unstable subspaces $\mathcal{U}(n)$, forward invariance of $\mathcal{S}(n)$ and $\mathcal{U}(n)$, invertibility (Claim 8), direct-sum splitting (Claim 9), bounded dichotomy projections $P_n$, and backward unstable inverse `unstableEvolInv`.
- `Papers/arxiv_2401_10767/FiniteDelayBounds.lean`: uniform bounds and exponential decay on $\mathcal{S}(n)$ (Claim 10, Claim 11) and $\mathcal{U}(n)$ (Claim 12, Claim 13), uniform projection bounds (Claim 14), and necessity `(i) ⇒ (ii)` of Theorem 3.
- `Papers/arxiv_2401_10767/SpectralDichotomy.lean`: Riesz-projection exponential dichotomy (`exists_discreteDichotomy_of_disjoint_sphere`) and discrete Green's function orbit shadowing (`exists_orbit_shadowing_of_disjoint_sphere`) for bounded linear operators on complex Banach spaces whose spectrum is disjoint from the unit circle.
- `Papers/arxiv_2401_10767/FiniteDelayShadowing.lean`: sufficiency `(ii) ⇒ (i)` and full equivalence (Theorem 3), plus the autonomous characterizations (Theorem 1, Remark 1, Theorem 2).
- `Papers/arxiv_2401_10767/VolterraDefs.lean`: exponential kernel decay condition, weighted phase spaces $\mathcal{B}_\gamma$ and $\mathcal{B}_{\tilde\gamma}^\sharp$, shift operator $T$, impulse map $\Gamma$, characteristic matrix $\Delta(\lambda)$, and shadowing (Definition 3).
- `Papers/arxiv_2401_10767/VolterraDuality.lean`: phase-space variation of constants, formal adjoint operator $T^\sharp$, bounded duality pairing and duality relation, Volterra Perron property (Claim 15), and necessity `(i) ⇒ (ii)` of Theorem 4.
- `Papers/arxiv_2401_10767/VolterraSpectral.lean`: explicit resolvent construction for $T$ when $|\lambda| > e^{-\gamma}$ and $\det \Delta(\lambda) \neq 0$, and spectral equivalence $\det \Delta(\lambda) = 0 \iff \lambda \in \sigma(T)$.
- `Papers/arxiv_2401_10767/VolterraShadowing.lean`: sufficiency `(ii) ⇒ (i)` and full characterization (Theorem 4).

## Source-to-Lean Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2401_10767`.

### Section 1: Introduction

| Source item (`main.tex`) | Lean declaration | Notes |
|:--- |:--- |:--- |
| Autonomous shadowing | `IsAutoShadowable` | Real or complex Banach space `X`. |
| Hyperbolicity (`σ(A) ∩ S¹ = ∅`) | `IsAutoHyperbolic` | Complex Banach space `X`. |
| Remark 1 (`(ii) ⇒ (i)` without compactness) | `isAutoShadowable_of_isAutoHyperbolic` | Uses Riesz projection dichotomy (`SpectralDichotomy.lean`). |
| Theorem 1 | `isAutoHyperbolic_of_isAutoShadowable`, `theorem_motivthm1` | Compact operators on complex Banach spaces. |
| Theorem 2 | `theorem_motivthm2` | Holds for all `d : ℕ` on `EuclideanSpace ℂ (Fin d)` (generalizing `d ≥ 1`). |

### Section 2: Nonautonomous Finite-Delay Equations

| Source item (`main.tex`) | Lean declaration | Notes |
|:--- |:--- |:--- |
| Phase space $\mathcal{B}_r$, segment $x_n$ | `DelayIndex`, `DelayPhaseSpace`, `delaySegment` | `[-r, 0] ∩ ℤ → X` with supremum norm over any `[RCLike 𝕜]` Banach space `X`. |
| Delay difference equation, functional $L_n$ | `delayFunctional`, `IsDelaySol`, `IsNonhomDelaySol` | `x(n + 1) = L_n(x_n)` and forced variant. |
| Uniform coefficient bound | `HasUniformCoeffBound`, `norm_delayFunctional_le` | `1 ≤ K` and `‖A_j(n)‖ ≤ K`; `‖L_n‖ ≤ (r + 1) K`. |
| Solution operator $T(n,m)$ | `solveDelayFrom`, `delayEvolOp`, `delayEvolOp_self`, `delayEvolOp_comp`, `norm_delayEvolOp_le` | Forward solution from `x_m = φ` and two-parameter semigroup. |
| Definition 1 | `IsDelayShadowable` | Positive shadowing on $\mathbb{Z}_0^+$. |
| Definition 2 | `HasDelayExponentialDichotomy` | Bounded projections $P_n$ and backward unstable inverse `Uinv n m` on `ℬ_r`. |
| Stable subspace $\mathcal{S}(m)$ | `delayStableSubspace` | Submodule `{φ ∈ ℬ_r : sup_{k ≥ 0} ‖T(m + k, m) φ‖ < ∞}`. |
| Claim 1 | `perron_exists` | Existence of bounded nonhomogeneous solutions. |
| Claim 2 | `delayEvolOp_preimage_stableSubspace` | `[T(n, m)]⁻¹(𝒮(n)) = 𝒮(m)` for `m ≤ n`. |
| Claim 3 | `algebraic_sum_stableSubspace` | `range T(n, m) ⊔ 𝒮(n) = ⊤` for `m ≤ n`. |
| Claim 4 | `isSubcomplete_stableSubspace` | Subcompleteness of `𝒮(m)`. |
| Claim 5 | `isCompactOperator_delayEvolOp` | Compactness of `T(n, m)` for `n ≥ m + r + 1`. |
| Lemma 1 (Schäffer 1970, Lemma 3.4) | `IsSubcompleteSubspace`, `transitionOp`, `schaeffers_lemma` | Closedness and constant finite codimension for subcomplete algebraically regular covariant sequences. |
| Claim 6 | `stableSubspace_zero_closed_finiteCodim`, `exists_stableSubspace_zero_complement` | Closedness, finite codimension, and finite-dimensional complement `𝒰` of `𝒮(0)`. |
| Claim 7 | `perron_unique_in_complement` | Unique bounded solution with `x_0 ∈ 𝒰` and linear `sup`-norm bound. |
| Unstable subspaces $\mathcal{U}(n)$ | `delayUnstableSubspace`, `delayEvolOp_mapsTo_stableSubspace`, `delayEvolOp_map_unstableSubspace` | Propagated subspaces `𝒰(n) = T(n, 0) 𝒰`. |
| Claim 8 | `delayEvolOp_bijOn_unstableSubspace`, `unstableEvolInv` | Bijectivity on `𝒰(m) → 𝒰(n)` and bounded backward inverse. |
| Claim 9 | `isCompl_stable_unstable`, `delayDichotomyProj` | Direct-sum splitting `ℬ_r = 𝒮(n) ⊕ 𝒰(n)` and bounded projection `P_n`. |
| Claim 10 | `uniform_bound_stable` | Uniform bound `‖T(n, m) φ‖ ≤ Q ‖φ‖` for `φ ∈ 𝒮(m)`. |
| Claim 11 | `exp_est_stable` | Exponential decay on `𝒮(m)`. |
| Claim 12 | `uniform_bound_unstable` | Uniform bound on `T(n, m)|_{𝒰(m)}` for `n ≤ m`. |
| Claim 13 | `exp_est_unstable` | Backward exponential decay on `𝒰(m)`. |
| Claim 14 | `uniform_bound_delayDichotomyProj` | Uniform operator-norm bound `‖P_n‖ ≤ C_P`. |
| Theorem 3 | `hasDelayExponentialDichotomy_of_isDelayShadowable`, `isDelayShadowable_of_hasDelayExponentialDichotomy`, `theorem_mainresult1` | `(i) ⇔ (ii)` under compactness and uniform coefficient bounds. |

### Section 3: Linear Volterra Difference Equations

| Source item (`main.tex`) | Lean declaration | Notes |
|:--- |:--- |:--- |
| Exponential kernel decay | `HasExponentialKernelDecay`, `matOpNorm` | Uses `VolterraVec d := EuclideanSpace ℂ (Fin d)` and its induced matrix operator norm. |
| Weighted phase spaces $\mathcal{B}_\gamma$, $\mathcal{B}_{\tilde\gamma}^\sharp$ | `VolterraPhaseSpace`, `AdjointPhaseSpace` | Represented isometrically as `ℕ →ᵇ VolterraVec d` via `evalNeg` / `evalPos`. |
| Functional $L$, operator $T$, impulse $\Gamma$ | `volterraFunctional`, `volterraOp`, `volterraGamma`, `norm_volterraGamma_apply` | Bounded linear operators on $\mathcal{B}_\gamma$ and isometric `‖Γ x‖ = ‖x‖`. |
| Characteristic matrix $\Delta(\lambda)$ | `charMatrix` | `λ I - ∑' j, λ^{-j} A(j)`. |
| Definition 3 | `IsVolterraShadowable` | Positive shadowing on $\mathbb{Z}_0^+$ in $\mathcal{B}_\gamma$. |
| Variation of constants | `volterra_variation_of_constants`, `exists_volterraNonhomSol` | Semigroup and impulse expansion for the forced equation. |
| Formal adjoint $T^\sharp$, pairing | `adjointVolterraOp`, `volterraDuality`, `volterraDuality_bounded`, `volterraDuality_adjoint` | Bounded duality form and `⟨ψ, T φ⟩ = ⟨T^♯ ψ, φ⟩`. |
| Claim 15 | `volterra_perron_exists` | Bounded forcing yields a solution bounded in $\mathcal{B}_\gamma$. |
| Spectrum of $T$ (`Σ = {λ : |λ| > e^{-γ}, det Δ(λ) = 0}`) | `mem_resolventSet_volterraOp_of_det_ne_zero`, `det_charMatrix_eq_zero_iff_mem_spectrum` | Explicit resolvent operator for `|λ| > e^{-γ}` and `det Δ(λ) ≠ 0`. |
| Theorem 4 | `not_det_charMatrix_eq_zero_of_isVolterraShadowable`, `isVolterraShadowable_of_not_det_charMatrix_eq_zero`, `theorem_mainresult2` | `(i) ⇔ (ii)` characterizing Volterra shadowing via `det Δ(λ) ≠ 0` on `|λ| = 1`. |
