# Stochastic identities for random isotropic fields (`arXiv:2409.04131v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. S. Il'yn, A. V. Kopyev, V. A. Sirota, and K. P. Zybin, *Stochastic
identities for random isotropic fields* (`arXiv:2409.04131v2`, *Phys. Rev. Fluids* **10**,
L022602). All theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Stochastic identities for random isotropic fields*
- **Author(s)**: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K. P. Zybin
- **Copyright**: Copyright © 2024 A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K. P. Zybin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04131 (`arXiv:2409.04131v2`); DOI: https://doi.org/10.1103/PhysRevFluids.10.L022602; arXiv physics.flu-dyn (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

Every analytical and algebraic result in `png-PRFluids-Let_2024_invariants_v-arx.tex`
(`arXiv:2409.04131v2`) is formalized in full generality under standard Lean axioms:

- **LDU / Jacobi Decomposition & Trivial Vector Identity (`Defs.lean`)**:
  - Coordinate-axis permutation invariance implies `⟨(δu_i / ‖δu‖)^2⟩ = 1 / d` (Eq. (1)), and
    an explicit discrete coordinate-sign/permutation measure separates axis-permutation symmetry
    from `O(3)` isotropy.
  - Existence and uniqueness of the Jacobi / LDU decomposition `Γ = Aᵀ A = Zᵀ D^2 Z` for
    positive-definite `Γ` (Eq. (2)), the leading-principal-minor ratio formula
    `D_k^2 = s_k^2 / s_{k-1}^2` (Eq. (3)), and a `2 × 2` witness showing that Jacobi
    coefficients differ from eigenvalues and depend on the chosen orthonormal basis.
- **`SO(2)` Integral Duality & `S_d` Correlator Symmetry (`PlanarIntegral.lean`, `PlanarSymmetry.lean`)**:
  - Direct elementary trigonometric proof (`u = arctan(r / tan θ)`) of the `2π`-periodic
    quadratic-form integral duality underlying Eq. (5).
  - Adjacent-index swap symmetry `m_p ↔ m_{p+1}` of the generalized Jacobi correlator
    `C(m_1, ..., m_d) = ⟨D_1^{m_1+1} ⋯ D_d^{m_d+d}⟩` under `(p, p + 1)` planar rotation
    invariance, density-to-measure bridges for Eqs. (4) and (6), and full `S_d` permutation
    symmetry of `C(m_1, ..., m_d)` under `SO(d)` or `O(d)` isotropy.
- **Stochastic Identities, Table 1 & Linear Independence (`StochasticIdentities.lean`, `StochasticIndependence.lean`)**:
  - Setting `m_k = -k` yields `⟨D_1^{1-σ(1)} ⋯ D_d^{d-σ(d)}⟩ = 1` (Eq. (7)) and
    `⟨s_1^{σ(2)-σ(1)-1} ⋯ s_{d-1}^{σ(d)-σ(d-1)-1} s_d^{d-σ(d)}⟩ = 1` (Eq. (8)) for every
    `σ ∈ S_d`.
  - All five nontrivial 3D identities of Table 1 (`132`, `213`, `321`, `231`, `312`), together with
    continuous `d(d-1)/2`-parameter rotated-frame families, `ℝ`-linear independence of the five
    Table 1 integrands on nonsingular matrices, functional independence under `π / 4` frame
    rotation, and separation from discrete `S_3` axis-permutation symmetry.
- **Axial Symmetry & Table 2 (`AxialSymmetry.lean`, `AxialTable.lean`, `AxialCounterexample.lean`)**:
  - Axial symmetry around an arbitrary unit axis `u ∈ ℝ^3`, frame transport under `SO(3)`, the
    two continuous one-parameter families around `u`, all twelve expectation-equals-one identities
    across the six `SO(3)` coordinate frames of Table 2, and an explicit `y`-axially symmetric
    probability law violating both Table 1 identities in `(e₁, e₂, e₃)` simultaneously.
- **Anisotropic Scalar Multipliers, Flag Hypervolumes & Distortions (`ApplicationsAndGeometry.lean`)**:
  - Invariance of Eq. (8) under `B = f(A) A` for any nonvanishing scalar function `f(A)` (even
    when `f` breaks `O(d)` isotropy, demonstrated by an explicit `O(3)` Haar-orbit witness).
  - Geometric interpretation of `s_k` as `k`-parallelotope hypervolumes of orthonormal flags
    (`S = ‖(A e₁) × (A e₂)‖` in `ℝ^3`) and `O(d)`-invariance of their joint distribution
    (Supplemental Material §1).
  - Preservation of axial symmetry and the corresponding Table 2 identities under traceless
    axisymmetric cylindrical stretches `Diag(a, -a/2, -a/2)`, `Diag(-a/2, a, -a/2)`, and
    `Diag(-a/2, -a/2, a)` (Supplemental Material §2).
  - Joint intended-domain non-vacuity witness on the Haar orbit of `diag(1, 2, 4)` in `O(3)`.

*(Empirical DNS plots from the Johns Hopkins Turbulence Databases in Figs. 1–3 and the Supplemental
Material figure (Fig. 4) illustrate the analytical identities numerically and are outside theorem
scope.)*
