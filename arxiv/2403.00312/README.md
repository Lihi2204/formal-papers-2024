# Discrete Dynamics on Locally Conformal Framework (`arXiv:2403.00312v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Oğul Esen, Ayten Gezici, and Hasan Gümral, *Discrete Dynamics on Locally Conformal Framework* (`arXiv:2403.00312v1`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Discrete Dynamics on Locally Conformal Framework*
- **Author(s)**: Oğul Esen, Ayten Gezici, Hasan Gümral
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.00312 (`arXiv:2403.00312v1`); arXiv math-ph (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

All compiled definitions, constructions, propositions, commutative diagram relations, and proofs in Sections 2 and 3 of `arXiv:2403.00312v1` are formalized inside `namespace Papers.arxiv_2403_00312` under **standard Lean axioms**:

- **Section 2.1 (Continuous LCS geometry & Hamiltonian dynamics)**: LCS volume forms, open-cover conformal gluing of symplectic forms, Hamiltonians, and Hamiltonian vector fields, cotangent-bundle LCS structures, Darboux twist coordinates, continuous LCS Hamilton's equations, constant-$\sigma$ reduction, and the repaired LCS divergence identity ($\mathrm{div}(\xi_H) = n \langle \varphi, \xi_H \rangle$).
- **Section 2.2 (Continuous LCEL dynamics)**: vertical Liouville vector field, tangent-bundle conformal gluing of local Lagrangians and Cartan forms, locally conformally Poincaré–Cartan two-form $\omega_\varphi = -d_\varphi \theta_L$, global/local LCEL covariance equivalence, Banach and Darboux coordinate realizations, and constant-$\sigma$ reduction to Euler–Lagrange.
- **Section 3.1 (Classical discrete dynamics)**: discrete variational principle, discrete Euler–Lagrange equations, discrete Legendre maps, discrete Poincaré–Cartan forms $\theta^\pm$ and $\omega^d$, regularity/symplecticity equivalences, and right/left discrete Hamilton's equations.
- **Section 3.2 (Discrete LCEL dynamics)**: open-cover conformal gluing of discrete Lagrangians, discrete action variation and dLCEL equations, constant-$\sigma$ reduction to dEL, $r$- and $p$-momentum realizations, and discrete locally conformally Poincaré–Cartan two-forms $\omega_\varphi^{d+}$.
- **Section 3.3 (Discrete LCS Hamiltonian dynamics)**: local and global right/left discrete LCS Hamiltonians, open-cover gluing, repaired right and left discrete LCS Hamilton's equations, and constant-$\sigma$ reduction.

Three statement discrepancies in the source preprint (Eq. (2.24), Proposition 3.9, and Proposition 3.11) are refuted by formal counterexamples and proved in repaired form; see [Formalization Notes](#formalization-notes).

## Modules

- [`Papers/arxiv_2403_00312.lean`](Papers/arxiv_2403_00312/): top-level umbrella importing all seven modules.
- [`ContinuousLCS.lean`](Papers/arxiv_2403_00312/ContinuousLCS.lean): LCS volume forms, local-to-global conformal gluing, cotangent-bundle LCS geometry, Darboux coordinates, LCS Hamilton's equations, repaired divergence theorem, and `counterexample_div_ne_half`.
- [`ContinuousLCSGluing.lean`](Papers/arxiv_2403_00312/ContinuousLCSGluing.lean): open-cover conformal gluing of local Hamiltonians and vector fields, equivalence between global LCS and local Hamilton's equations, and a multi-chart witness on $T^*\mathbb{R}$.
- [`ContinuousLCEL.lean`](Papers/arxiv_2403_00312/ContinuousLCEL.lean): manifold-level tangent-bundle LCEL geometry, open-cover Lagrangian gluing, locally conformally Poincaré–Cartan two-form, and LCEL covariance equivalence.
- [`ContinuousLCELCoordinates.lean`](Papers/arxiv_2403_00312/ContinuousLCELCoordinates.lean): Banach and Darboux coordinate realizations of Euler–Lagrange and LCEL equations, constant-$\sigma$ reduction, and a joint non-vacuity witness on $\mathbb{R}$.
- [`DiscreteClassical.lean`](Papers/arxiv_2403_00312/DiscreteClassical.lean): classical discrete Euler–Lagrange equations, discrete Legendre transformations, Poincaré–Cartan forms, regularity/symplecticity equivalences, and discrete Hamilton's equations.
- [`DiscreteLCEL.lean`](Papers/arxiv_2403_00312/DiscreteLCEL.lean): discrete conformal Lagrangian gluing, dLCEL variational principle, constant-$\sigma$ reduction, $r$/$p$-momenta, discrete LCS Poincaré–Cartan forms, and a joint non-vacuity witness on $\mathbb{R}$.
- [`DiscreteLCSHamiltonian.lean`](Papers/arxiv_2403_00312/DiscreteLCSHamiltonian.lean): local/global discrete LCS Hamiltonians, open-cover gluing, repaired right/left discrete LCS Hamilton's equations, constant-$\sigma$ reduction, and literal refutations `counterexample_r_dLCH_literal` and `counterexample_l_dLCH_literal`.

## Building

```bash
lake build
```

## Formalization Notes

All three mathematical statement discrepancies identified during formalization of `arXiv:2403.00312v1` have been verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with explicit counterexamples and proved sharp repairs in `Papers.arxiv_2403_00312`.

### 1. Divergence of an LCS Hamiltonian Vector Field (Eq. (2.24))

- **Source location**: Section 2.1, Eq. (2.24) (`arXiv:2403.00312v1`), with manifold dimension $2n$.
- **Printed statement**: $\mathrm{div}(\xi_H) = \frac{1}{2} n \langle \varphi, \xi_H \rangle$.
- **Discrepancy & repair**: On a $2n$-dimensional LCS manifold $(M, \Omega, \varphi)$ with $d_\varphi \Omega = 0$ and $\iota_{\xi_H} \Omega = d_\varphi H$, Cartan's formula yields $\mathcal{L}_{\xi_H}\Omega = \langle \varphi, \xi_H \rangle \Omega$, and therefore for the $2n$-form $d\mu = \frac{(-1)^{n(n-1)/2}}{n!} \Omega^{\wedge n}$ one obtains
  $$\mathcal{L}_{\xi_H}(d\mu) = n \langle \varphi, \xi_H \rangle\, d\mu = \frac{1}{2} (\dim M) \langle \varphi, \xi_H \rangle\, d\mu,$$
  so the factor $\frac{1}{2} n$ in Eq. (2.24) misses a factor of $2$ (presumably from substituting $n$ where $\dim M = 2n$ was intended).
- **Lean formalization**:
  - Counterexample (`T*ℝ`, $n = 1$, $\sigma(q) = q$, $H(q, p) = p$, $\xi_H(q, p) = (1, p)$, giving $\mathrm{div}(\xi_H) = 1 \neq \frac{1}{2}$): `Papers.arxiv_2403_00312.counterexample_div_ne_half` (`ContinuousLCS.lean`).
  - Repaired theorems: `Papers.arxiv_2403_00312.lieDeriv_lcsVolumeForm_of_isLCSHamiltonian` and `Papers.arxiv_2403_00312.darbouxLCSHamiltonianField_div_eq` (`ContinuousLCS.lean`).

### 2. Right Discrete LCS Hamilton's Equations (Proposition 3.9)

- **Source location**: Section 3.3, Proposition 3.9 (`arXiv:2403.00312v1`).
- **Printed statement**:
  $$\mathbf{q}_{\kappa+1} = e^{\sigma_\alpha(\mathbf{q}_{\kappa+1}) - \sigma_\alpha(\mathbf{q}_\kappa)} D_2 H^{d+}|_\alpha(\mathbf{q}_\kappa, \mathbf{p}_{\kappa+1}), \qquad \mathbf{p}_\kappa = D_1 H^{d+}|_\alpha(\mathbf{q}_\kappa, \mathbf{p}_{\kappa+1}) - D\sigma_\alpha(\mathbf{q}_\kappa) \cdot H^{d+}|_\alpha(\mathbf{q}_\kappa, \mathbf{p}_{\kappa+1}).$$
- **Discrepancy & repair**: Differentiating the defining identity in the proof of Proposition 3.9,
  $$e^{-\sigma_\alpha(\mathbf{q}_\kappa)} H^{d+}|_\alpha(\mathbf{q}_\kappa, \mathbf{p}_{\kappa+1}) = e^{-\sigma_\alpha(\mathbf{q}_{\kappa+1})} \mathbf{p}_{\kappa+1} \cdot \mathbf{q}_{\kappa+1} - e^{-\sigma_\alpha(\mathbf{q}_\kappa)} L^d|_\alpha(\mathbf{q}_\kappa, \mathbf{q}_{\kappa+1}),$$
  with respect to $\mathbf{p}_{\kappa+1}$ and $\mathbf{q}_\kappa$ along the inverse map $\mathbf{q}_{\kappa+1} = \mathbf{q}_{\kappa+1}(\mathbf{q}_\kappa, \mathbf{p}_{\kappa+1})$ produces an additional chain-rule contribution from $e^{-\sigma_\alpha(\mathbf{q}_{\kappa+1})}$. The exact identities are
  $$\mathbf{q}_{\kappa+1} = e^{\sigma_\alpha(\mathbf{q}_{\kappa+1}) - \sigma_\alpha(\mathbf{q}_\kappa)} D_2 H^{d+}|_\alpha(\mathbf{q}_\kappa, \mathbf{p}_{\kappa+1}) + (\mathbf{p}_{\kappa+1} \cdot \mathbf{q}_{\kappa+1})(D_2 \mathbf{q}_{\kappa+1})^* D\sigma_\alpha(\mathbf{q}_{\kappa+1}),$$
  $$\mathbf{p}_\kappa = D_1 H^{d+}|_\alpha(\mathbf{q}_\kappa, \mathbf{p}_{\kappa+1}) - H^{d+}|_\alpha(\mathbf{q}_\kappa, \mathbf{p}_{\kappa+1}) D\sigma_\alpha(\mathbf{q}_\kappa) + e^{\sigma_\alpha(\mathbf{q}_\kappa) - \sigma_\alpha(\mathbf{q}_{\kappa+1})}(\mathbf{p}_{\kappa+1} \cdot \mathbf{q}_{\kappa+1})(D_1 \mathbf{q}_{\kappa+1})^* D\sigma_\alpha(\mathbf{q}_{\kappa+1}).$$
- **Lean formalization**:
  - Counterexample on $\mathbb{R}$ ($\sigma(q) = q$, $L^d(q_0, q_1) = e^{q_0 - q_1}(q_0 - q_1 - 1)$, globally smooth and regular with $q_1(q_0, p_1) = q_0 + p_1(1)$, refuting both literal equations at $(0, 2\,\mathrm{id})$): `Papers.arxiv_2403_00312.counterexample_r_dLCH_literal` (`DiscreteLCSHamiltonian.lean`).
  - Repaired theorems: `Papers.arxiv_2403_00312.fderiv_discreteLCSRightHamiltonian_snd` and `Papers.arxiv_2403_00312.fderiv_discreteLCSRightHamiltonian_fst` (`DiscreteLCSHamiltonian.lean`).

### 3. Left Discrete LCS Hamilton's Equations (Proposition 3.11)

- **Source location**: Section 3.3, Proposition 3.11 (`arXiv:2403.00312v1`).
- **Printed statement**:
  $$\mathbf{q}_\kappa = -e^{\sigma_\alpha(\mathbf{q}_\kappa) - \sigma_\alpha(\mathbf{q}_{\kappa+1})} D_2 H^{d-}|_\alpha(\mathbf{q}_{\kappa+1}, \mathbf{p}_\kappa), \qquad \mathbf{p}_{\kappa+1} = e^{\sigma_\alpha(\mathbf{q}_\kappa) - \sigma_\alpha(\mathbf{q}_{\kappa+1})}\big(D\sigma_\alpha(\mathbf{q}_{\kappa+1}) \cdot H^{d-}|_\alpha(\mathbf{q}_{\kappa+1}, \mathbf{p}_\kappa) - D_1 H^{d-}|_\alpha(\mathbf{q}_{\kappa+1}, \mathbf{p}_\kappa)\big).$$
- **Discrepancy & repair**: Differentiating the defining identity preceding Proposition 3.11,
  $$e^{-\sigma_\alpha(\mathbf{q}_{\kappa+1})} H^{d-}|_\alpha(\mathbf{q}_{\kappa+1}, \mathbf{p}_\kappa) = -e^{-\sigma_\alpha(\mathbf{q}_\kappa)} \mathbf{p}_\kappa \cdot \mathbf{q}_\kappa - e^{-\sigma_\alpha(\mathbf{q}_\kappa)} L^d|_\alpha(\mathbf{q}_\kappa, \mathbf{q}_{\kappa+1}),$$
  along $\mathbf{q}_\kappa = \mathbf{q}_\kappa(\mathbf{q}_{\kappa+1}, \mathbf{p}_\kappa)$ omits the chain-rule contribution of $e^{-\sigma_\alpha(\mathbf{q}_\kappa)}$ in both equations, and the second equation additionally carries a spurious prefactor $e^{\sigma_\alpha(\mathbf{q}_\kappa) - \sigma_\alpha(\mathbf{q}_{\kappa+1})}$ (since $\mathbf{p}_{\kappa+1} = e^{\sigma_\alpha(\mathbf{q}_{\kappa+1}) - \sigma_\alpha(\mathbf{q}_\kappa)} D_2 L^d|_\alpha(\mathbf{q}_\kappa, \mathbf{q}_{\kappa+1})$ already incorporates the exponential factor after multiplying by $-e^{\sigma_\alpha(\mathbf{q}_{\kappa+1})}$). The exact identities are
  $$\mathbf{q}_\kappa = -e^{\sigma_\alpha(\mathbf{q}_\kappa) - \sigma_\alpha(\mathbf{q}_{\kappa+1})} D_2 H^{d-}|_\alpha(\mathbf{q}_{\kappa+1}, \mathbf{p}_\kappa) + (\mathbf{p}_\kappa \cdot \mathbf{q}_\kappa)(D_2 \mathbf{q}_\kappa)^* D\sigma_\alpha(\mathbf{q}_\kappa),$$
  $$\mathbf{p}_{\kappa+1} = H^{d-}|_\alpha(\mathbf{q}_{\kappa+1}, \mathbf{p}_\kappa) D\sigma_\alpha(\mathbf{q}_{\kappa+1}) - D_1 H^{d-}|_\alpha(\mathbf{q}_{\kappa+1}, \mathbf{p}_\kappa) + e^{\sigma_\alpha(\mathbf{q}_{\kappa+1}) - \sigma_\alpha(\mathbf{q}_\kappa)}(\mathbf{p}_\kappa \cdot \mathbf{q}_\kappa)(D_1 \mathbf{q}_\kappa)^* D\sigma_\alpha(\mathbf{q}_\kappa).$$
- **Lean formalization**:
  - Counterexample on $\mathbb{R}$ ($\sigma(q) = q$, $L^d(q_0, q_1) = q_1 - q_0 - 1$, globally smooth and regular with $q_0(q_1, p_0) = q_1 - p_0(1)$, refuting eq. 2 at $(1, \mathrm{id})$ and both eqs. 1 and 2 at $(2, \mathrm{id})$): `Papers.arxiv_2403_00312.counterexample_l_dLCH_literal` (`DiscreteLCSHamiltonian.lean`).
  - Repaired theorems: `Papers.arxiv_2403_00312.neg_fderiv_discreteLCSLeftHamiltonian_snd` and `Papers.arxiv_2403_00312.neg_fderiv_discreteLCSLeftHamiltonian_fst` (`DiscreteLCSHamiltonian.lean`).

### Formalization Notes (Minor Notational Clarifications)

- In the local left discrete Hamilton display in Section 3.3, the arguments of ${H_\alpha^d}^-$ are written with $\mathbf{p}_\kappa$ where $\mathbf{r}_\kappa$ (as in the preceding definition of ${H_\alpha^d}^-$) is intended; `neg_fderiv_discreteLCSLocalLeftHamiltonian_snd` and `neg_fderiv_discreteLCSLocalLeftHamiltonian_fst` (`DiscreteLCSHamiltonian.lean`) state the local left equations in terms of $\mathbf{r}_0$.
- In the proof of Proposition 3.7 (Section 3.2), the middle term $-\frac{\partial^2 L^d|_\alpha}{\partial \mathbf{q}^i_{\kappa+1}\partial \mathbf{q}^j_{\kappa+1}} d\mathbf{q}^i_{\kappa+1} \wedge d\mathbf{q}^j_{\kappa+1}$ in the coordinate expansion of $\omega_\varphi^{d+}\vert_\alpha$ vanishes identically by symmetry of mixed partial derivatives (`eval₂_discreteLCSPoincareCartanTwo_fin` in `DiscreteLCEL.lean`).
