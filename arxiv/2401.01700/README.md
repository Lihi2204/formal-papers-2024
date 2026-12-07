# Tulczyjew Triple on the Atiyah Algebroid with Connection (`arXiv:2401.01700`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Katarzyna Grabowska, Paweł Korzeb, and Kuba Krawczyk**, *"Tulczyjew triple on the Atiyah algebroid with connection"* (`arXiv:2401.01700v1`).

## Formalization Notes

### Mathematical Errata & Formalization Repairs (`arXiv:2401.01700v1`)

While formalizing Katarzyna Grabowska, Paweł Korzeb, and Kuba Krawczyk, *"Tulczyjew triple on the Atiyah algebroid with connection"* (`arXiv:2401.01700v1`), we identified six local sign, component-order, or norm-characterization slips in `main.tex`. None of these affect the conceptual validity of the paper's main results; in several places the authors' own downstream formulas already reflect the corrected signs.

Each item below records the source location in `arXiv:2401.01700v1` (`main.tex`), a mathematical derivation of the correction, a public Lean counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) refuting the literal un-repaired formula on genuine manifold/bundle carriers, and the sharp repaired definition or theorem used downstream.

---

### 1. Sign of the Curvature Term in `[v^H, w^H] - [v, w]^H` (`main.tex` lines 312 & 435)

- **Source location**: Section 3, Remark 3.1, Eq. (5) (`main.tex:312`), repeated in Section 4.3 (`main.tex:435`).
- **Preprint text**: Writes $[v^H, w^H] - [v, w]^H = +\sigma(\Omega(v, w))$ alongside the Cartan convention $\Omega_p(X, Y) = \mathrm{d}\omega_p(X^H, Y^H)$ (`main.tex:296`) and Palais exterior derivative convention $\mathrm{d}\alpha(X, Y) = X(\alpha(Y)) - Y(\alpha(X)) - \alpha([X, Y])$.
- **Mathematical analysis**: Because $\omega(v^H) = 0$ and $\omega(w^H) = 0$ identically, Cartan's formula gives
  $$\Omega(v^H, w^H) = \mathrm{d}\omega(v^H, w^H) = 0 - 0 - \omega([v^H, w^H]) = -\omega([v^H, w^H]).$$
  Since $[v^H, w^H] - [v, w]^H$ is vertical and $\omega(\sigma(\xi)) = \xi$, we have $[v^H, w^H] - [v, w]^H = -\sigma(\Omega(v, w))$. Notably, in Section 4.3 (`main.tex:435–461`), applying Proposition 4.3 gives $\tilde{\kappa}_P(p, \mathrm{T}\eta(\chi(q)), Y, X, 0)$ with core shift $-\Omega_p(\chi, \eta) + [X, Y]_{\mathfrak{g}}$ (whereas `main.tex:445` prints $+\Omega_p(\chi, \eta) + [X, Y]_{\mathfrak{g}}$ using Eq. (5)); at `main.tex:451`, substituting $(\chi, \eta)$ with $(\tau_{\mathrm{T}M}(\mathcal{V}), \mathrm{T}\tau_M(\mathcal{V})) = (\eta, \chi)$ swaps the arguments of the skew-symmetric 2-form $\Omega_p$, cancelling the sign error so that the paper's final formula Eq. (11) (`main.tex:461`, $Z + \Omega_p(\tau_{\mathrm{T}M}(\mathcal{V}), \mathrm{T}\tau_M(\mathcal{V})) + [X, Y]_{\mathfrak{g}}$) is **exact as printed**.
- **Public counterexample**: `Papers.arxiv_2401_01700.erratum1_curvature_bracket_counterexample` (`SphereFrameBundle.lean`), evaluated on `magneticPrincipalConnection` ($\omega = x\,\mathrm{d}y + \mathrm{d}t$, $\Omega = \mathrm{d}x \wedge \mathrm{d}y \neq 0$) at $p_0 = ((0, 0), 1)$ with $\chi = \partial_x$, $\eta = \partial_y$.
- **Repaired theorem**: `Papers.arxiv_2401_01700.PrincipalConnection.mlieBracket_horizontalLiftField_sub` (`PrincipalConnection.lean`), proving $[v^H, w^H] - [v, w]^H = -\sigma(\Omega(v, w))$ and feeding into the exact formula Eq. (11) in `PrincipalConnection.trivTTP_canonicalFlip_eq_trivKappaP` (`PrincipalTulczyjew.lean`).

---

### 2. Sign of $\partial_G \tilde{H}_{\mathfrak{A}}$ in Trivialized Hamiltonian Dynamics (`main.tex` line 683)

- **Source location**: Section 4.12, Eq. (26) (`main.tex:683`).
- **Preprint text**: States that $\tilde{\beta}_P^{-1}(p, \partial_{T^*M}\tilde{H}_{\mathfrak{A}}, A, \partial_G\tilde{H}_{\mathfrak{A}}, \partial_{\mathfrak{g}^*}\tilde{H}_{\mathfrak{A}})$ has final $\mathfrak{g}^*$-velocity component $\partial_G\tilde{H}_{\mathfrak{A}} + \mathrm{ad}^*_{\partial_{\mathfrak{g}^*}\tilde{H}_{\mathfrak{A}}}(A)$.
- **Mathematical analysis**: By Eq. (23) (`main.tex:652`), $\tilde{\beta}_P(p, \varphi, A, Y, B) = (p, \beta_M(\varphi) \dot{-} \Omega^*_\varphi(A), A, \mathrm{ad}^*_Y(A) - B, Y)$. Setting the fourth slot equal to $C_1 = \partial_G\tilde{H}_{\mathfrak{A}}$ and the fifth slot equal to $Y = \partial_{\mathfrak{g}^*}\tilde{H}_{\mathfrak{A}}$ yields $\mathrm{ad}^*_{\partial_{\mathfrak{g}^*}\tilde{H}_{\mathfrak{A}}}(A) - B = \partial_G\tilde{H}_{\mathfrak{A}}$, hence
  $$B = -\partial_G\tilde{H}_{\mathfrak{A}} + \mathrm{ad}^*_{\partial_{\mathfrak{g}^*}\tilde{H}_{\mathfrak{A}}}(A).$$
  Note that on the coadjoint-invariant coisotropic locus $\tilde{L}$ where $\partial_G\tilde{H}_{\mathfrak{A}} = \mathrm{ad}^*_{\partial_{\mathfrak{g}^*}\tilde{H}_{\mathfrak{A}}}(A)$ (`main.tex:1185`), this repaired formula gives $B = 0$ and therefore $B - \mathrm{ad}^*_Y(A) = -\mathrm{ad}^*_{\partial_{\mathfrak{g}^*}\tilde{H}_{\mathfrak{A}}}(A)$, which is **required** to match the paper's own reduced Hamiltonian dynamics formula `main.tex:1191` (whereas $+\partial_G\tilde{H}_{\mathfrak{A}} + \mathrm{ad}^*(A)$ would have produced $+2\,\mathrm{ad}^*$ before subtracting $\mathrm{ad}^*$, i.e. $+\mathrm{ad}^*$ instead of $-\mathrm{ad}^*$).
- **Public counterexample**: `Papers.arxiv_2401_01700.erratum2_hamiltonian_dynamics_counterexample` (`SphereFrameBundle.lean`), using the smooth group-coordinate Hamiltonian $H(\alpha) = t(\pi(\alpha))$ on `magneticPrincipalConnection` at $\mathfrak{A}_0 = (p_0, 0, 0)$ where $\partial_G\tilde{H}_{\mathfrak{A}_0}(1) = 1 \neq 0$.
- **Repaired theorem**: `Papers.arxiv_2401_01700.PrincipalConnection.mem_trivHamiltonianDynamics_iff` (`PrincipalTulczyjewTriple.lean`), used downstream in `PrincipalConnection.mem_reducedHamiltonianDynamics_iff` (`AtiyahTulczyjewTriple.lean`).

---

### 3. Inversion Sign in the Right $SO(2)$-Action on $P_{S^2}$ (`main.tex` lines 725–729, 765)

- **Source location**: Section 4.13 (`main.tex:725–729`, `765`) vs. Section 3 (`main.tex:283`).
- **Preprint text**: Defines the right $SO(2)$-action via $p \triangleleft \lambda := \lambda_{\vec{n}}^{-1} \cdot p$ (`main.tex:725`), differentiates it to obtain the fundamental vector field $\sigma(x)_p = -x N p$ (`main.tex:729`, corresponding to $\vec{x} = -x\vec{n}$), and defines the connection 1-form $\omega_{P_{S^2}}(p, \vec{x}) = \langle \vec{n} \mid \vec{x} \rangle$ (`main.tex:765`), alongside the principal connection axiom $\omega(\sigma(x)) = x$ (`main.tex:283`).
- **Mathematical analysis**: Evaluating $\omega_{P_{S^2}}(p, \vec{x}) = \langle \vec{n} \mid \vec{x} \rangle$ (`main.tex:765`) on the fundamental vector field $\sigma(x)_p = -x N p$ (`main.tex:729`) gives $\omega_{P_{S^2}}(\sigma(x)_p) = \langle \vec{n} \mid -x\vec{n} \rangle = -x \neq x$, contradicting $\omega(\sigma(x)) = x$ (`main.tex:283`). Because $\lambda \mapsto \lambda_{\vec{n}} \cdot p = p \cdot \iota(\lambda)$ (right multiplication by the block-diagonal rotation around $e_0$, since $p e_0 = \vec{n}$) is already a genuine right $SO(2)$-action ($SO(2)$ is abelian), removing the inverse in $p \triangleleft \lambda := \lambda_{\vec{n}} \cdot p$ gives $\sigma(x)_p = x N p$ and restores $\omega_{P_{S^2}}(\sigma(x)_p) = x$.
- **Public counterexample**: `Papers.arxiv_2401_01700.erratum3_fundamental_sign_counterexample` (`SphereGeometry.lean`), showing at $p = I_3 \in SO(3)$ and $x = 1$ that the inverted action yields connection pairing $-1 \neq 1$.
- **Repaired definitions & theorems**: `Papers.arxiv_2401_01700.sphereFrameRightAct`, `hasDerivAt_sphereFrameRightAct_so2Exp_entry`, and `sphereConnForm_fundamental` (`SphereGeometry.lean`).

---

### 4. Absolute Value in the Norm Characterization of Verticality on $P_{S^2}$ (`main.tex` lines 754–756)

- **Source location**: Section 4.13 (`main.tex:754–756`).
- **Preprint text**: Writes *"vertical vectors are those for which $\vec{x}$ is parallel to $\vec{n}$ — or in other words $\langle \vec{n} \mid \vec{x} \rangle = \|\vec{x}\|$"*.
- **Mathematical analysis**: By Cauchy–Schwarz on unit $\vec{n} \in S^2$, $\vec{x} \times \vec{n} = 0$ (collinearity with $\vec{n}$) is equivalent to $|\langle \vec{n} \mid \vec{x} \rangle| = \|\vec{x}\|$; anti-parallel vectors $\vec{x} = c \vec{n}$ with $c < 0$ are vertical ($\vec{x} \times \vec{n} = 0$) yet satisfy $\langle \vec{n} \mid \vec{x} \rangle = -\|\vec{x}\| < \|\vec{x}\|$.
- **Public counterexample**: `Papers.arxiv_2401_01700.erratum4_vertical_counterexample` (`SphereGeometry.lean`), exhibiting $p = I_3$ and $\vec{x} = -\vec{n} = (-1, 0, 0)$ which is vertical ($\vec{x} \times \vec{n} = 0$) with $\langle \vec{n} \mid \vec{x} \rangle = -1 \neq 1 = \|\vec{x}\|$.
- **Repaired theorem**: `Papers.arxiv_2401_01700.isVerticalSphereFrame_iff_abs_dot_eq_norm` (`SphereGeometry.lean`).

---

### 5. Swapped Fiber Slots in $\tilde{\beta}_{P_{S^2}}$ (`main.tex` line 851)

- **Source location**: Section 4.13 (`main.tex:851`).
- **Preprint text**: Writes $\tilde{\beta}_{P_{S^2}}(p, \Phi, a, y, b) = (p, \beta_{S^2}(\Phi) \dot{-} a(\vec{v} \times \vec{n}), -b, a, y)$.
- **Mathematical analysis**: Specifying Eq. (23) (`main.tex:652`, $(p, \beta_M(\varphi) \dot{-} \Omega^*_\varphi(A), A, \mathrm{ad}^*_Y(A) - B, Y)$) to abelian $\mathfrak{g} = \mathfrak{so}(2) \simeq \mathbb{R}$ ($\mathrm{ad}^* = 0$) gives fiber coordinates $(a, -b, y)$, not $(-b, a, y)$. Indeed, the first $\mathfrak{so}(2)^*$ slot of $i_{T^*T^*P}$ is the base-covector fiber coordinate of $\pi_{T^*P} : T^*(T^*P) \to T^*P$, which must equal $a$ by $\pi_{T^*P} \circ \beta_P = \tau_{T^*P}$, and $\tilde{\gamma}_{TP}^{-1} \circ \tilde{\alpha}_P$ sends $(y, b, a) \mapsto (a, -b, y)$.
- **Public counterexample**: `Papers.arxiv_2401_01700.erratum5_sphere_beta_swap_counterexample` (`SphereFrameBundle.lean`), showing at $p = I_3$, $a = 1$, $b = 0$, $y = 0$ that $(-b, a, y)$ violates $\mathrm{coad}_1 = a$ and $\tilde{\beta}_{P_{S^2}} = \tilde{\gamma}_{TP_{S^2}}^{-1} \circ \tilde{\alpha}_{P_{S^2}}$.
- **Repaired definition & theorem**: `Papers.arxiv_2401_01700.trivBetaSphereFrame` and `trivBetaSphereFrame_eq_gammaInv_comp_alpha` (`SphereFrameBundle.lean`).

---

### 6. Core Subtraction Sign in $\tilde{\eta}_{A(P_{S^2})}$ (`main.tex` line 1228)

- **Source location**: Section 5.10 (`main.tex:1228`).
- **Preprint text**: Writes $\tilde{\eta}_{A(P_{S^2})}(\Theta, a, z) = (\beta_{S^2}^{-1}(\Theta) \dot{+} a(\vec{\eta} \times \vec{n}), a, 0)$ with core addition $\dot{+}$ instead of core subtraction $\dot{-}$.
- **Mathematical analysis**: Specializing the general formula `main.tex:1155` ($\tilde{\eta}_{A(P)}(\Theta, \mathcal{A}, \mathcal{Z}) = (\beta_M^{-1}(\Theta) \dot{-} \Omega^*_{(m, \xi_{TM}(\Theta))}(\mathcal{A}), \mathcal{A}, -\mathrm{ad}^*_{\mathcal{Z}}(\mathcal{A}))$) to $P_{S^2}$ where $\Omega^*_{(p, \vec{\eta})}(a) = a(\vec{\eta} \times \vec{n})$ (`main.tex:838`, used with $\dot{-}$ in $\tilde{\varepsilon}_{A(P_{S^2})}$ right above at `main.tex:1223`) requires $\dot{-}$, so that the symplectic reduction square $\mu_{TA^*(P_{S^2})} \circ \tilde{\beta}_{P_{S^2}}^{-1}|_{\tilde{L}} = \tilde{\eta}_{A(P_{S^2})} \circ \mu_{T^*A^*(P_{S^2})}$ commutes.
- **Public counterexample**: `Papers.arxiv_2401_01700.erratum6_sphere_eta_sign_counterexample` (`SphereFrameBundle.lean`), showing at $p = I_3$ ($\vec{n} = e_0$), $\vec{\eta} = e_1 \in T_{e_0} S^2$, $a = 1$, $z = 0$ that the $\dot{+}$ candidate differs from $\mu_{TA^*} \circ \tilde{\beta}_{P_{S^2}}^{-1}|_{\tilde{L}}$ (`-1 ≠ +1` in the third coordinate of $\beta$).
- **Repaired definition & theorem**: `Papers.arxiv_2401_01700.trivEtaASphereFrame` and `muTAStarSphereFrame_trivBetaInv_eq_eta` (`SphereFrameBundle.lean`).

## Source & Attribution

- **Title**: *Tulczyjew triple on the Atiyah algebroid with connection*
- **Author(s)**: Katarzyna Grabowska, Paweł Korzeb, Kuba Krawczyk
- **Copyright**: Copyright © 2024 Katarzyna Grabowska, Paweł Korzeb, Kuba Krawczyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01700 (`arXiv:2401.01700v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For a smooth right principal bundle $\pi : P \to B$ with structure Lie group $G$ and principal Ehresmann connection $\omega \in \Omega^1(P, \mathfrak{g})$ of curvature $\Omega \in \Omega^2(P, \mathfrak{g})$, the connection splits the tangent and cotangent bundles via smooth diffeomorphisms $i_{TP} : TP \xrightarrow{\sim} P \times_B TB \times \mathfrak{g}$ and $i_{T^*P} : T^*P \xrightarrow{\sim} P \times_B T^*B \times \mathfrak{g}^*$. Passing to iterated tangent and cotangent bundles produces connection-dependent trivializations of all three spaces of the Tulczyjew triple on $P$, in which curvature $\Omega$ and the Lie bracket $[\cdot,\cdot]_{\mathfrak{g}}$ appear as explicit double-vector-bundle core shifts in the canonical flip $\tilde{\kappa}_P$, the Tulczyjew isomorphism $\tilde{\alpha}_P$, and the symplectic isomorphism $\tilde{\beta}_P$.

Quotienting by the prolonged actions of $TG \simeq G \ltimes \mathfrak{g}$ and the coisotropic reductions of $T^*(TP)$ and $T^*(T^*P)$ by $G$ descends the trivialized triple on $P$ to the split Atiyah algebroid $A(P) \simeq TB \oplus_B \mathrm{ad}\,P$ and its dual $A^*(P) \simeq T^*B \oplus_B \mathrm{ad}^*\,P$: the canonical flip becomes a curvature-shifted relation $\tilde{\kappa}_{A(P)}$, whereas both the reduced Tulczyjew map $\tilde{\varepsilon}_{A(P)} : T^*A(P) \to TA^*(P)$ and the reduced symplectic map $\tilde{\eta}_{A(P)} : T^*A^*(P) \to TA^*(P)$ remain single-valued double vector bundle morphisms generating reduced Euler–Lagrange–Poincaré and Lie–Poisson–Wong equations. Both levels of the theory are illustrated on the $SO(2)$-frame bundle $P_{S^2} = SO(3) \to S^2$ with its mechanical connection and axially symmetric rigid-body Lagrangian.

## Scope & Source Repairs

- All definitions, constructions, propositions, commutative diagrams, and examples of `arXiv:2401.01700v1` (`main.tex`) are formalized in Lean 4 on Mathlib and TauCeti smooth manifolds and principal bundles.
- Six local sign, component-order, or norm-characterization discrepancies in `arXiv:2401.01700v1` were identified during formalization; each is paired with a public Lean counterexample theorem on genuine manifold/bundle carriers alongside the sharp repaired statement and documented in `README.md` (`## Formalization Notes`).

## Module & TeX↔Lean Coverage Map

All declarations live in `namespace Papers.arxiv_2401_01700` and are re-exported by the root umbrella `Papers/arxiv_2401_01700.lean`.

| Paper Section (`main.tex`) | Mathematical Content | Lean Module (`Papers/arxiv_2401_01700/`) | Key Declarations |
| :--- | :--- | :--- | :--- |
| §2 (`L119–226`) | Double vector bundle `T(TM)`, primary/secondary operations, canonical flip `κ_M` | `CanonicalFlip.lean` | `tauTM`, `tangentTauM`, `coreAdd`, `canonicalFlip`, `canonicalFlip_involutive` |
| §2 (`L119–226`, Eq. (1)) | Classical Tulczyjew map `α_M`, symplectic map `β_M`, Dufour map `γ_{TM}` | `TulczyjewClassical.lean` | `tulczyjewAlpha`, `tulczyjewBeta`, `dufourGamma`, `tulczyjewAlpha_pairing`, `eq_dufourGamma_iff`, `tulczyjewTriple_comm` |
| §2 (`L200–226`) | Unreduced Lagrangian (`𝒟`) and Hamiltonian (`𝒟_H`) dynamics, Legendre transform | `TulczyjewDynamics.lean` | `lagrangianDifferential`, `lagrangianDynamics`, `hamiltonianDifferential`, `hamiltonianDynamics`, `mem_lagrangianDynamics_iff`, `mem_hamiltonianDynamics_iff` |
| §3 (`L228–317`) | Adjoint (`ad P`) & coadjoint (`ad^* P`) associated bundles, bracket, pairing | `AdjointBundle.lean` | `AdjointBundle`, `CoadjointBundle`, `AdDual`, `adDual`, `adjointBundleBracket`, `adjointCoadjointPairing` |
| §3 (`L228–317`, Eq. (5)) | Principal Ehresmann connection `ω`, horizontal lift `χ^H`, curvature `Ω`, horizontal bracket | `PrincipalConnection.lean` | `PrincipalConnection`, `PrincipalConnection.horizontalLift`, `PrincipalConnection.curvature`, `PrincipalConnection.mlieBracket_horizontalLiftField_sub` |
| §4.1 (`L320–369`) | Connection diffeomorphisms `i_{TP} : TP ≃ P ×_B TB × 𝔤` and `i_{T^*P} : T^*P ≃ P ×_B T^*B × 𝔤^*` | `BundleTrivializations.lean` | `TrivTangent`, `TrivCotangent`, `PrincipalConnection.trivTP`, `PrincipalConnection.trivTPDiffeomorph`, `PrincipalConnection.trivTStarP`, `PrincipalConnection.trivTStarPDiffeomorph` |
| §§4.2, 4.4, 4.6 (`L370–547`) | Iterated tangent trivializations `i_{TTP}`, `i_{TT^*P}` and pairing Eq. (12) | `TangentBundleTrivializations.lean` | `TrivDoubleTangent`, `TrivTangentCotangent`, `PrincipalConnection.trivTTP`, `PrincipalConnection.trivTTStarP`, `PrincipalConnection.hasDerivAt_trivTTStarP_pairing` |
| §§4.5, 4.7 (`L497–547`, `L586–604`) | Iterated cotangent trivializations `i_{T^*TP}` and `i_{T^*T^*P}` | `CotangentBundleTrivializations.lean` | `TrivCotangentTangent`, `TrivDoubleCotangent`, `PrincipalConnection.trivTStarTP`, `PrincipalConnection.trivTStarTStarP` |
| §§4.3, 4.8–4.9 (`L418–462`, `L549–604`) | Prop. 4.3, trivialized flip `κ̃_P` (Eq. (11)), dual curvature `Ω^*`, `α̃_P` (Eq. (18)) | `PrincipalTulczyjew.lean` | `prop_canonicalFlip_mlieBracket`, `PrincipalConnection.trivKappaP`, `PrincipalConnection.trivTTP_canonicalFlip_eq_trivKappaP`, `PrincipalConnection.trivAlphaP`, `PrincipalConnection.trivTStarTP_tulczyjewAlpha_eq_trivAlphaP` |
| §§4.10–4.12 (`L605–686`) | Trivialized `γ̃_{TP}` (Eq. (22)), `β̃_P` (Eq. (23)), Eq. (24), dynamics (Eqs. (25)–(26)) | `PrincipalTulczyjewTriple.lean` | `PrincipalConnection.trivGammaTP`, `PrincipalConnection.trivBetaP`, `PrincipalConnection.trivPrincipalTriple_comm`, `PrincipalConnection.mem_trivLagrangianDynamics_iff`, `PrincipalConnection.mem_trivHamiltonianDynamics_iff` |
| §§5.0–5.3 (`L879–1030`) | `G ⋉ 𝔤`, split `A(P)` & `A^*(P)`, flatness criterion, `μ_{TA(P)}`, `μ_{TA^*(P)}`, relation `κ̃_{A(P)}` | `AtiyahReduction.lean` | `TangentLieGroup`, `muAP`, `muAStarP`, `PrincipalConnection.quo_trivTP_mlieBracket_horizontalLiftField`, `muTAP`, `PrincipalConnection.trivKappaAPRel_iff`, `muTAStarP` |
| §§5.4–5.9 (`L1031–1194`) | Coisotropic loci `K̃`, `L̃`, `μ_{T^*A(P)}`, `μ_{T^*A^*(P)}`, `ε̃_{A(P)}`, `η̃_{A(P)}`, Eq. (34), reduced dynamics | `AtiyahTulczyjewTriple.lean` | `coisotropicSubmanifoldK`, `muTStarAP`, `PrincipalConnection.trivEpsilonAP`, `coisotropicSubmanifoldL`, `muTStarAStarP`, `PrincipalConnection.trivEtaAP`, `PrincipalConnection.trivAtiyahTriple_comm`, `PrincipalConnection.mem_reducedLagrangianDynamics_iff`, `PrincipalConnection.mem_reducedHamiltonianDynamics_iff` |
| §4.13 (`L688–816`) | Frame bundle `P_{S²} = SO(3) → S²`, mechanical connection `ω`, curvature `Ω`, magnetic bundle, Errata #3 & #4 | `SphereGeometry.lean` | `SphereFrameBundle`, `sphereConnForm`, `sphereCurvatureHor_eq`, `magneticPrincipalConnection`, `erratum3_fundamental_sign_counterexample`, `erratum4_vertical_counterexample` |
| §§4.13–4.14, 5.10–5.11 (`L731–734`, `L817–878`, `L1196–1243`) | Sphere frame triple (`κ̃_{P_{S²}}`, `α̃_{P_{S²}}`, `β̃_{P_{S²}}`), rigid-body Euler–Lagrange Eq. (30), reduced `A(P_{S²})` triple & dynamics, Errata #1, #2, #5, #6 | `SphereFrameBundle.lean` | `trivKappaSphereFrame`, `trivAlphaSphereFrame`, `trivBetaSphereFrame`, `mem_sphereFrameDynamics_iff_eulerLagrange`, `trivKappaASphereFrameRel_iff`, `trivEpsilonASphereFrame`, `trivEtaASphereFrame`, `sphereReducedDynamics_eq_image_sphereFrameDynamics`, `erratum1_curvature_bracket_counterexample`, `erratum2_hamiltonian_dynamics_counterexample`, `erratum5_sphere_beta_swap_counterexample`, `erratum6_sphere_eta_sign_counterexample` |
