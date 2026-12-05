# Formalization of *Some Hardy and Rellich type inequalities for affine connections* (`arXiv:2402.01101v1`)

Lean 4 formalization of the definitions, lemmas, theorems, and corollaries of Pengyan Wang and Huiting Chang, *Some Hardy and Rellich type inequalities for affine connections* (`arXiv:2402.01101v1`).

## Formalization Notes

**Paper**: Pengyan Wang, Huiting Chang, *Some Hardy and Rellich type inequalities for affine connections*, `arXiv:2402.01101v1` (`arXiv:2402.01101`, submitted 2024-02-01).

All counterexamples and amended statements referenced below are proved in Lean 4 inside `namespace Papers.arxiv_2402_01101` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on Euclidean $3$-space $E_3 = \mathbb{R}^3$ equipped with its standard flat Riemannian metric (`TauCeti.riemannianVolume 𝓘(ℝ, E3) E3`) and smooth compactly supported test functions in $C^\infty_c(E_3 \setminus \{0\})$.

---

### 1. Exponent Range $0 < q < 1$ in Theorem 3.2(ii) (Eq. (3.32))

- **Compiled source statement**: Theorem 3.2 assumes $1 < p < +\infty$ and $0 \leq q \leq p$, and asserts in part (ii) (Eq. (3.32)) that whenever $|\nabla^D \rho| = 1$ and $\Delta^D \rho \geq \frac{C}{\rho} V^{\lambda-\mu}$ in the sense of distributions with $C + 1 - q > 0$, every $\phi \in C^\infty_0(M \setminus \rho^{-1}\{0\})$ satisfies
  $$\int_M \frac{|\phi|^p}{\rho^q} V^{\tau+\lambda-\mu}\,dv_g \leq \left(\frac{p}{C+1-q}\right)^q \left(\int_M |\nabla^D \phi|^p V^{\tau+\lambda-\mu}\,dv_g\right)^{\frac{q}{p}} \left(\int_M |\phi|^p V^{\tau+\lambda-\mu}\,dv_g\right)^{\frac{p-q}{p}}.$$
- **Source of discrepancy**: In the proof of part (ii) (Eq. (3.41)), Hölder's inequality is applied with exponents $\frac{(p-1)q}{p(q-1)}$ and $\left(1 - \frac{p(q-1)}{(p-1)q}\right)^{-1}$ to bound $\int_M |\phi|^p \rho^{-\frac{p(q-1)}{p-1}} V^{\tau+\lambda-\mu}\,dv_g$. When $0 < q < 1$, the first exponent $\frac{(p-1)q}{p(q-1)}$ is negative, so the Hölder inequality reverses direction. (In contrast, part (i) (Eq. (3.31)) requires $q - C - 1 > 0$; when $C \leq -1$ and $0 < q < 1$, `thm2_le` remains valid via interpolation between $q = 0$ and $q = 1$, where $(p / (1 - C - 1))^q \leq (p / (q - C - 1))^q$ holds because $1 - C - 1 \geq q - C - 1 > 0$. In part (ii), $C > C + 1 - q$, so the constant inequality goes the opposite way.)
- **Counterexample**: Formalized in `thm2_ge_counterexample_on_euclidean3` and `thm2_ge_unrestricted_q_false` (`Papers/arxiv_2402_01101/ErrataCounterexamples.lean`). On $(E_3, g_{\mathrm{Euc}}, 1)$ with $\lambda = \mu = 0$, $u \equiv 0$, $\rho(x) = \|x\|$, $C = 2 > 0$, $p = 2$, and $q = 1/2 \in (0, 1)$ (so $C + 1 - q = 5/2 > 0$, $|\nabla^D \rho| = 1$, and $\Delta^D \rho = 2 / \rho$ on $\Omega = E_3 \setminus \{0\}$), smooth radial cutoffs $\phi_\delta(x) = g_\delta(\|x\|) \in C^\infty_c(\Omega)$ approximating $(1 - \|x\|)^2 \mathbf{1}_{B_1(0)}$ violate Eq. (3.32) strictly for small $\delta > 0$.
- **Formalized statement**: `thm2_ge` (`Papers/arxiv_2402_01101/LpHardy.lean`) replaces $0 \leq q \leq p$ by $(q = 0 \lor 1 \leq q) \land q \leq p$.

---

### 2. Exponential Potential Weights in Theorem 5.1 (Eqs. (5.1)–(5.2))

- **Compiled source statement**: Both part (i) (Eq. (5.1)) and part (ii) (Eq. (5.2)) of Theorem 5.1 display the inequality with $V^{\tau + (1 - 2p)(\mu - \lambda)}$ on the left-hand side and $V^{\tau + \mu - \lambda}$ on the right-hand side:
  $$\int_M \rho^{\alpha+p} |\langle \nabla^D \rho, \nabla^D \phi \rangle|^p V^{\tau + (1-2p)(\mu-\lambda)}\,dv_g \geq \left(\frac{|C+\alpha+1|}{p}\right)^p \int_M \rho^\alpha |\phi|^p V^{\tau+\mu-\lambda}\,dv_g.$$
- **Source of discrepancy**: Since $\nabla^D f = V^{\mu-\lambda} \nabla f$ (Eq. (2.2)), one has $|\langle \nabla^D \rho, \nabla^D \phi \rangle|^p = V^{2p(\mu-\lambda)} |\langle \nabla\rho, \nabla\phi \rangle|^p$, so the integral $\int_M \rho^{\alpha+p} |\langle \nabla\rho, \nabla\phi \rangle|^p V^{\tau + (1-2p)(\lambda-\mu)}\,dv_g$ derived in the proofs of Theorem 5.1(i) and Theorem 5.1(ii) rewrites to $\int_M \rho^{\alpha+p} |\langle \nabla^D \rho, \nabla^D \phi \rangle|^p V^{\tau + \lambda - \mu}\,dv_g$. Likewise, every step of those proofs carries $V^{\tau+\lambda-\mu}$ on the $\int_M \rho^\alpha |\phi|^p$ term, matching Theorem 5.2 at $a \equiv 1$. When $\lambda \neq \mu$, scaling $u \mapsto u + c$ scales the printed left- and right-hand sides by different powers of $e^c$.
- **Counterexample**: Formalized in `thm9_le_printed_counterexample_on_euclidean3`, `thm9_le_printed_weights_false`, `thm9_ge_printed_counterexample_on_euclidean3`, and `thm9_ge_printed_weights_false` (`Papers/arxiv_2402_01101/ErrataCounterexamples.lean`). On $E_3$ with $\lambda = 0$, $\mu = 1$, constant potential $u \equiv c$, $\rho(x) = e^{-c}\|x\|$, $C = 2$, $p = 2$, and $\alpha = -4$ (part (i), $C + \alpha + 1 = -1 < 0$) or $\alpha = 0$ (part (ii), $C + \alpha + 1 = 3 > 0$), all standing hypotheses hold on $\Omega = E_3 \setminus \{0\}$, while for sufficiently large $c \in \mathbb{R}$ a fixed bump function $\phi \in C^\infty_c(\Omega)$ violates both printed inequalities strictly.
- **Amended statements**: `thm9_le` and `thm9_ge` (`Papers/arxiv_2402_01101/HardyPoincare.lean`) use the weight $V^{\tau + \lambda - \mu}$ on both sides.

---

### 3. Intermediate Rellich Step Eq. (5.29) in the Proof of Theorem 5.3(2)

- **Compiled source step**: In the proof of the second-order Heisenberg–Pauli–Weyl inequality (Theorem 5.3(2)) under the hypothesis $C > 1$, the proof sets $\alpha = 0$ in Theorem 4.2(ii) (Eq. (4.10)) to assert Eq. (5.29):
  $$\int_M (\Delta^D \phi)^2 V^{\tau+\mu-\lambda}\,dv_g \geq \frac{(C+1)^2}{4} \int_M \frac{|\nabla^D \phi|^2}{\rho^2} V^{\tau+\lambda-\mu}\,dv_g.$$
- **Source of discrepancy**: Theorem 4.2(ii) (Eq. (4.10)) requires $\frac{7 - C}{3} < \alpha < 2$. Specializing to $\alpha = 0$ therefore requires $C > 7$, not merely $C > 1$.
- **Counterexample to Eq. (5.29) under $C > 1$**: Formalized in `eq_07Sec2thm10_counterexample_on_euclidean3` and `eq_07Sec2thm10_unrestricted_C_false` (`Papers/arxiv_2402_01101/Erratum3Counterexample.lean`). On $(E_3, g_{\mathrm{Euc}}, 1)$ with $\lambda = \mu = 0$, $u \equiv 0$, $\rho(x) = \|x\|$, and $C = 2 > 1$, using $\ell = 1$ spherical-harmonic logarithmic cutoffs $\phi_L(x) = x_0 \|x\|^{-1/2} f_3(\ln \|x\| / L) \in C^\infty_c(E_3 \setminus \{0\})$, the normalized gradient and Laplacian integrals converge as $L \to +\infty$ with $\frac{(C+1)^2}{4} \cdot \frac{3}{4} = \frac{27}{16} = \frac{81}{48} > \frac{25}{48}$, strictly violating Eq. (5.29) for large $L$.
- **Validity of Theorem 5.3(2)**: Theorem 5.3(2) itself holds without needing $C > 7$ (and generalizes from $C > 1$ to all $C + 1 > 0$): combining the first-order uncertainty inequality `thm10_one` (Theorem 5.3(1)) with affine Green's first identity $\int_M |\nabla^D \phi|^2 V^{\tau+\lambda-\mu}\,dv_g = -\int_M V^\tau \phi\,\Delta^D \phi\,dv_g$ and Cauchy–Schwarz directly yields `thm10_two` (`Papers/arxiv_2402_01101/HeisenbergImprovedHardy.lean`).

## Source & Attribution

- **Title**: *Some Hardy and Rellich type inequalities for affine connections*
- **Author(s)**: Pengyan Wang, Huiting Chang
- **Copyright**: Copyright © 2024 Pengyan Wang, Huiting Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01101 (`arXiv:2402.01101`, version `arXiv:2402.01101v1`, submitted 2024-02-01); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live inside `namespace Papers.arxiv_2402_01101` (exported via `Papers/arxiv_2402_01101.lean`) and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero conditional conjecture hypotheses.

- **Geometric & measure-theoretic carriers**: Smooth finite-dimensional Riemannian manifolds $(M, g)$ are modeled using `Mathlib` and `TauCeti` carriers (`ModelWithCorners ℝ E H`, `[IsManifold I ∞ M]`, `[RiemannianBundle (fun x : M ↦ TangentSpace I x)]`, `TauCeti.riemannianVolume I M`, `CovariantDerivative.leviCivitaConnection I M`, and `TauCeti.Manifold.{mgradient, divergence, hessian, laplaceBeltrami}`), with `[I.Boundaryless]` included where divergence/Green identities are invoked on $C^2_c$ functions.
- **Distributional differential inequalities**: Following Sections 3–5, the hypotheses $\Delta^D \rho \leq \frac{C}{\rho} V^{\lambda-\mu}$, $\Delta^D \rho \geq \frac{C}{\rho} V^{\lambda-\mu}$, and $-V^\tau \mathrm{div}^D(a \nabla^D w) \geq g$ in the sense of distributions on an open domain $\Omega \subseteq M$ (such as $M \setminus \rho^{-1}\{0\}$) are formalized by pairing against nonnegative compactly supported $C^1$ test functions $\eta$ with $\mathrm{tsupport}\,\eta \subseteq \Omega$ (`IsWeakAffineLaplacianLe`, `IsWeakAffineLaplacianGe`, `IsWeakNegAffineDivWeightedGradGe`), accompanied by $C^2(\Omega)$ pointwise-to-weak bridges (`isWeakAffineLaplacianLe_of_le`, `isWeakAffineLaplacianGe_of_ge`, `isWeakNegAffineDivWeightedGradGe_of_ge`).
- **Statement discrepancies & repairs**: Three discrepancies in `arXiv:2402.01101v1` are documented in `## Formalization Notes` alongside compiling counterexamples on Euclidean $3$-space $E_3 = \mathbb{R}^3$:
  1. Theorem 3.2(ii) (Eq. (3.32)) fails for $0 < q < 1$ and is proved in `thm2_ge` for $(q = 0 \lor 1 \leq q) \land q \leq p$.
  2. Theorem 5.1 (Eqs. (5.1)–(5.2)) prints $V^{\tau+(1-2p)(\mu-\lambda)}$ and $V^{\tau+\mu-\lambda}$ in place of $V^{\tau+\lambda-\mu}$ on both sides; `thm9_le` and `thm9_ge` prove the amended inequalities with $V^{\tau+\lambda-\mu}$.
  3. The intermediate step Eq. (5.29) in the proof of Theorem 5.3(2) applies Theorem 4.2(ii) (Eq. (4.10)) at $\alpha = 0$ under $C > 1$ (which requires $C > 7$), whereas Theorem 5.3(2) itself (`thm10_two`) holds for all $C + 1 > 0$ via `thm10_one`, affine Green's first identity, and Cauchy–Schwarz.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2402_01101.lean` | Umbrella module re-exporting all modules of `Papers.arxiv_2402_01101`. |
| `Papers/arxiv_2402_01101/AffineConnection.lean` | Section 2: `affineTau`, `affineOneForm`, `affineConnection` ($D^{\lambda,\mu}$, Eq. (2.1)), torsion-freeness (`isTorsionFree_affineConnection`), smoothness, `affineGrad` (Eq. (2.2)), `affineLaplacian` (Eq. (2.3)), `affineDiv` (Eq. (2.4)), Lemma 2.1 (`exp_mul_affineDiv_eq_divergence`, Eq. (2.7)), and affine integration by parts (`integral_exp_mul_mul_affineLaplacian_left`, `_symm`, Eq. (2.6)). |
| `Papers/arxiv_2402_01101/AffineRicci.lean` | Section 2.2(4): `affineRicci` (Eq. (2.5)), symmetry (`affineRicci_comm`), and identification with the connection Ricci tensor (`affineConnection_ricciTensor_eq_affineRicci`). |
| `Papers/arxiv_2402_01101/DistributionalCalculus.lean` | Distributional inequality predicates (`IsWeakAffineLaplacianLe`, `IsWeakAffineLaplacianGe`, `IsWeakNegAffineDivWeightedGradGe`), chain rules for $|\phi|^p$, $\rho^s$, $\ln\rho$, integrability, and smooth cutoffs. |
| `Papers/arxiv_2402_01101/WeakBridges.lean` | Open-domain continuity of `mgradient`, `affineGrad`, and `affineLaplacian`, $C^2(\Omega)$ pointwise-to-weak bridges, and open-support affine Green identities. |
| `Papers/arxiv_2402_01101/RadialIdentities.lean` | Ground-state expansion (`weighted_affineGrad_sq_decomposition`) and radial test-function weak identities (`neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_le`, `_ge`). |
| `Papers/arxiv_2402_01101/Hardy.lean` | Section 3: $L^2$ affine Hardy inequalities (`thm1_le`, `thm1_ge`, Theorem 3.1) and two-weight $L^2$ affine Hardy inequalities (`thm4`, `thm4_drop_remainder`, Theorem 3.3). |
| `Papers/arxiv_2402_01101/LpHardy.lean` | Section 3: $L^p$ affine Hardy inequalities (`thm2_le`, `thm2_ge`, Theorem 3.2). |
| `Papers/arxiv_2402_01101/WeightedHardy.lean` | Section 3: weighted $L^2$ affine Hardy corollaries (`cor01`, `cor02`, `cor03`, `cor04`, Corollaries 3.4, 3.6, 3.8, and 3.10). |
| `Papers/arxiv_2402_01101/Rellich.lean` | Section 4: weighted $L^2$ affine Rellich inequality (`thm6`, Theorem 4.1) and gradient-to-Laplacian affine Rellich inequalities (`thm7_le`, `thm7_ge`, Theorem 4.2). |
| `Papers/arxiv_2402_01101/HardyPoincare.lean` | Section 5: single-weight (`thm9_le`, `thm9_ge`, Theorem 5.1) and two-weight (`thm5`, `thm5_drop_remainder`, Theorem 5.2) $L^p$ affine Hardy–Poincaré inequalities. |
| `Papers/arxiv_2402_01101/HeisenbergImprovedHardy.lean` | Section 5: first- and second-order affine Heisenberg–Pauli–Weyl uncertainty inequalities (`thm10_one`, `thm10_two`, Theorem 5.3) and improved weighted $L^2$ affine Hardy inequalities (`thm11`, `thm11_drop_remainder`, Theorem 5.4). |
| `Papers/arxiv_2402_01101/Euclidean3Model.lean` | Flat Riemannian model on $E_3 = \mathbb{R}^3$, agreement of `TauCeti.riemannianVolume` with Lebesgue measure, radial calculus, and scaled radial witnesses. |
| `Papers/arxiv_2402_01101/Witnesses.lean` | Joint non-vacuity witnesses on $E_3$ for non-Levi-Civita connections ($\lambda \neq 0$, $\lambda \neq -\mu$), non-constant potential $u(x) = \|x\|^2$, asymmetric exponential weights, and strictly positive integrals across all theorem and corollary families. |
| `Papers/arxiv_2402_01101/ErrataCounterexamples.lean` | Compiling $C^\infty_c(E_3 \setminus \{0\})$ counterexamples for Theorem 3.2(ii) (Eq. (3.32), $0 < q < 1$) and the printed weights of Theorem 5.1(i)–(ii) (Eqs. (5.1)–(5.2)). |
| `Papers/arxiv_2402_01101/Erratum3Counterexample.lean` | Compiling $C^\infty_c(E_3 \setminus \{0\})$ counterexample for the intermediate step Eq. (5.29) in the proof of Theorem 5.3(2) at $C = 2 > 1$. |
