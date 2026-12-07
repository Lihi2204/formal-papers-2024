# Formalization of `arXiv:2410.08322v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Extendibility of fermionic states and rigorous ground state approximations of interacting fermionic systems* by Christian Krumnow, Zoltán Zimborás, and Jens Eisert (`arXiv:2410.08322v1`).

## Source & Attribution

- **Title**: *Extendibility of fermionic states and rigorous ground state approximations of interacting fermionic systems*
- **Author(s)**: Christian Krumnow, Zoltán Zimborás, Jens Eisert
- **Copyright**: Copyright © 2024 Christian Krumnow, Zoltán Zimborás, Jens Eisert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08322 (`arXiv:2410.08322v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems, lemmas, corollaries, and counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Every formal mathematical statement in Sections 2–6 and Appendices A–B of `FermionicDeFinetti.tex` is formalized. Physical fermionic states (`IsFermionicState`) incorporate global parity superselection (`Commute ρ totalParity`), as used implicitly in Section 3 (`FermionicDeFinetti.tex:436`) and Ref. `[Krumnow2017]`. Section 1 (Introduction), Section 7 (Outlook), and the qualitative discussion of spinful Hubbard and quantum-chemistry models at the end of Section 5 are informal physics commentary and contain no formal theorems. Two minor statement discrepancies in `arXiv:2410.08322v1` were identified during formalization and are documented with compiling counterexamples and sharp repaired bounds under `## Formalization Notes` below.

## Module Map

| Module | Contents |
| :--- | :--- |
| `QuantumDefs.lean` | Multipartite density matrices, trace norm, partial trace, two-site RDMs, separable states, simple-graph vertex covers and star graphs |
| `SamplingWithoutReplacement.lean` | Sampling without replacement (`sworProb`), marginalization identity, Kochar–Korwar inclusion majorization, and Brandão–Harrow `bhWrongSworProb` counterexample |
| `FermionicAlgebra.lean` | Fermionic Fock space (`FockConfig`), Jordan–Wigner Majorana operators and CAR, parity operators, `parityChannel`, `IsTotallyEven`/`IsTotallyOdd`, fermionic swaps |
| `FermionicTwoSite.lean` | Two-site Majorana algebra, `fermionicTwoSiteLift`, `fermionicTwoSiteRdm`, parity-channel commutation, and `IsTotallyEven` spin–fermion RDM equivalence |
| `FermionicMonogamy.lean` | Odd-operator norm lemma (Lemma 2), fermionic monogamy (Theorem 1, Corollaries 3–5), complete bipartite suppression (Theorem 6), and optimality witness (Comment 7) |
| `FermionicExtendibility.lean` | Quantum de Finetti bridge and one-/two-sided fermionic symmetric extendibility bounds (Section 6, Corollaries 14–15) |
| `FermionicHamiltonians.lean` | Parity-channel trace-norm contractivity, mode-product states (`IsFermionicModeProductState`), two-local fermionic Hamiltonians, and ground state energy existence |
| `QuantumDeFinetti.lean` | Quantum de Finetti / informationally complete extendibility approximation (supporting Section 6) |
| `HolevoBound.lean` | Quantum Pinsker inequality and Holevo bound for local POVMs |
| `DecouplingLemma.lean` | Mutual-information decoupling lemma (Appendix B, Lemma `lm:decoupling_star`) and literal-statement counterexample (`decoupling_lemma_literal_counterexample`) |
| `ICPOVM.lean` | Explicit complex spherical 4-design POVM construction and distortion identity |
| `ICPOVMDistortion.lean` | Carathéodory cardinality pruning (`≤ d^8` outcomes) and one-/two-sided IC-POVM distortion inequalities |
| `PostMeasurementState.lean` | Conditional post-measurement states, separable approximations (`sepApproxState`), and two-site RDM comparisons |
| `QCDecoupling.lean` | One-sided quantum-classical Pinsker + decoupling inequalities |
| `DistinguishableSpecialPSA.lean` | Distinguishable product-state approximations on regular, star, and complete bipartite graphs (Theorem 10, Appendix B.1, Appendix B.3) |
| `DistinguishableGeneralPSA.lean` | General weighted product-state approximation (Theorem 8), general graphs (Corollary 9), and Brandão–Harrow bound (Appendix A Theorem 9) |
| `GroundStateApprox.lean` | Fermionic ground-state mode-product approximations (Theorem 11, Corollary 12, Corollary 13 including `D`-dimensional spinless Fermi–Hubbard) and literal-sign counterexamples |

## Paper-to-Lean Correspondence

| Paper Result (`FermionicDeFinetti.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Sec. 2: Majorana CAR, `P_j`, `Ξ`, `IsTotallyEven`, `IsTotallyOdd` | `majoranaOp_anticommute`, `parityChannel`, `IsTotallyEven`, `IsTotallyOdd`, `trace_parityChannel_mul_of_isTotallyEven` |
| Sec. 2 (Eq. 7–8): SWOR distribution and marginal property | `sworProb`, `sworProb_marginal`, `sum_sworProb_eq_one` |
| Thm. 1 (`thm:monogamy`) | `fermionic_monogamy_site_avg`, `fermionic_monogamy_site_avg_parseval` |
| Lem. 2 (`lm:norm_of_linear_ferm_combinations`) | `l2_opNorm_sum_real_siteMonomial`, `l2_opNorm_sum_bipartite_siteMonomial` |
| Cor. 3 (`cor:full_edge1`) | `fermionic_monogamy_edge_avg` |
| Cor. 4 (`cor:full_edge2`) | `fermionic_monogamy_vertex_cover` |
| Cor. 5 (`cor:full_edge_special`) | `fermionic_monogamy_regular`, `fermionic_monogamy_star` |
| Thm. 6 (`thm:suppression_complete_bipartite`) | `fermionic_complete_bipartite_suppression`, `fermionic_complete_bipartite_suppression_pair` |
| Com. 7 (`com:opt`) | `optimalityState_twoSite_dist`, `optimalityState_star_avg`, `optimalityState_star_edgeAvg` |
| Thm. 8 (`thm:gen_distinguish_psa`) & App. B.2 | `distinguishable_psa_general`, `distinguishable_psa_general_sharp` |
| Cor. 9 (general graphs) | `distinguishable_psa_general_graph` |
| Thm. 10 (`thm:special_distinguish_psa`) & App. B.1 | `distinguishable_psa_regular`, `distinguishable_psa_star`, `distinguishable_psa_star_eighteen` |
| Thm. 11 (repaired sign) | `fermionic_ground_state_product_approx`, `fermionic_ground_state_product_approx_quarter` |
| Cor. 12 (`cor:energy_full_edge`, repaired sign) | `fermionic_ground_state_general_graph`, `fermionic_ground_state_general_graph_sharp` |
| Cor. 13 (repaired sign): regular, spinless Fermi–Hubbard, star | `fermionic_ground_state_regular`, `fermionic_ground_state_spinless_fermi_hubbard`, `fermionic_ground_state_star` |
| Cor. 14 (`cor:symm_extendibility`, `(1, k)`) | `fermionic_extendibility_one_sided`, `fermionic_extendibility_one_sided_parseval` |
| Cor. 15 (`cor:symm_extendibility`, `(n, k)` & `(k, k)`) | `fermionic_extendibility_two_sided`, `fermionic_extendibility_equal_sides` |
| App. A Thm. 9 (Brandão–Harrow bound & SWOR discrepancy) | `distinguishable_psa_brandao_harrow`, `exists_bhWrongSworProb_marginal_ne` |
| App. B Lem. `lm:decoupling_star` (repaired `a ≠ b`) | `decoupling_lemma_expectation`, `decoupling_lemma_exists` |
| App. B.3 Thm. (complete bipartite graphs) | `distinguishable_psa_complete_bipartite`, `distinguishable_psa_complete_bipartite_max` |

## Formalization Notes

### 1. Missing `a ≠ b` Restriction in the First Inequality of Lemma `lm:decoupling_star` (Appendix B)

- **Source location**: `FermionicDeFinetti.tex` (`arXiv:2410.08322v1`), Appendix B, Lemma `lm:decoupling_star`, line 1048.
- **Discrepancy**: The first displayed inequality writes
  $$\mathbb{E}_{0 \le k' < k}\,\mathbb{E}_{(c_1,\dots,c_{k'}) \sim \mu^{\ast k'}} \sum_{a, b} \pi(a)\mu(b)\, I(X_a : X_b \mid X_{c_1}\dots X_{c_{k'}}) \le \frac{1}{k}\,\mathbb{E}_{i \sim \pi} I(X_i : X_{-i}),$$
  omitting the restriction `a ≠ b` that appears in the second inequality (line 1053) and is used in the proof (lines 1089–1091). When `a = b` and `a ∉ C`, `I(X_a : X_a | X_C) = H(X_a | X_C)` can remain positive even for mutually independent random variables, for which the right-hand side is `0`.
- **Counterexample**: `Papers.arxiv_2410_08322.decoupling_lemma_literal_counterexample` (`Papers/arxiv_2410_08322/DecouplingLemma.lean`) takes `n = 3`, `k = 2`, uniform distributions `π = μ = (1/3, 1/3, 1/3)`, and three independent uniform binary random variables (`d = 2`), satisfying every hypothesis (`k < |supp(μ)| = 3`). The literal right-hand side equals `0`, whereas the literal left-hand side with unrestricted `∑_{a, b}` equals `(5 / 18) * ln 2 > 0`.
- **Sharp repair**: Restricting the inner sum to `a ≠ b` (`b ∈ Finset.univ.erase a`) makes both the expectation bound and the existential bound hold as stated in `Papers.arxiv_2410_08322.decoupling_lemma_expectation` and `Papers.arxiv_2410_08322.decoupling_lemma_exists` (`Papers/arxiv_2410_08322/DecouplingLemma.lean`).

### 2. Reversed Sign of the Energy-Density Approximation Error in Section 5

- **Source location**: `FermionicDeFinetti.tex` (`arXiv:2410.08322v1`), Section 5: Theorem 11 (line 669 and proof step at line 694), Corollary 12 (line 717), the definition of `δ` (Eq. (24), line 725), and Corollary 13 (lines 733, 741, 745).
- **Discrepancy**: By definition of the ground state energy `E_GS = inf_ρ tr(H ρ)` over physical fermionic states, every mode-product state `σ` satisfies `E_GS ≤ tr(H σ)`, so `(E_GS - tr(H σ)) / |E| ≤ 0` holds trivially and `δ = (E_GS - min_σ tr(H σ)) / |E| ≤ 0` has the opposite sign to the positive upper bounds in Corollary 13. Moreover, in the proof of Theorem 11 (line 694), after picking `σ = argmin_i tr(H ω_i)` for a convex combination `ω` of mode-product states `ω_i`, one has `tr(H σ) ≤ tr(H ω)`, which implies `tr(H ρ) - tr(H σ) ≥ tr(H ρ) - tr(H ω)` rather than the displayed `tr(H ρ) - tr(H σ) ≤ tr(H ρ) - tr(H ω)`. The true variational upper bound bounds the nonnegative gap `(tr(H σ) - E_GS) / |E| = (tr(H σ) - tr(H ρ)) / |E| ≤ (tr(H ω) - tr(H ρ)) / |E|`.
- **Counterexamples**:
  - `Papers.arxiv_2410_08322.ground_state_approx_literal_sign_counterexample` (`Papers/arxiv_2410_08322/GroundStateApprox.lean`) exhibits a valid Hermitian, parity-preserving two-local interaction `h` with `‖h_{0,1}‖ ≤ 1` on the two-site graph (`p = 1`) where `E_GS = -1` while `tr(H σ) = 0` for every fermionic mode-product state `σ`, so `(E_GS - tr(H σ)) / |E| = -1 < 0` and `(tr(H σ) - E_GS) / |E| = 1 > 0`.
  - `Papers.arxiv_2410_08322.argmin_step_literal_sign_counterexample` (`Papers/arxiv_2410_08322/GroundStateApprox.lean`) exhibits a valid parity-preserving Hamiltonian `H`, ground state `ρ = σ₁`, and convex mixture `ω = (1/2) σ₁ + (1/2) σ₂` of mode-product states with `σ₁` minimizing energy among `{σ₁, σ₂}`, where `tr(H ρ) - tr(H σ₁) = 0 > -1/2 = tr(H ρ) - tr(H ω)`, reversing line 694.
- **Sharp repair**: Defining `modeProductEnergyError G H = (minModeProductEnergy H - groundStateEnergy H) / |E|` (`Papers/arxiv_2410_08322/GroundStateApprox.lean`), we prove the two-sided error bounds `0 ≤ (energyExpectation H σ - groundStateEnergy H) / |E| ≤ ...` and `0 ≤ modeProductEnergyError G H ≤ ...` in `Papers.arxiv_2410_08322.fermionic_ground_state_product_approx` (Theorem 11), `Papers.arxiv_2410_08322.fermionic_ground_state_general_graph` (Corollary 12), and `Papers.arxiv_2410_08322.fermionic_ground_state_regular`, `Papers.arxiv_2410_08322.fermionic_ground_state_spinless_fermi_hubbard`, `Papers.arxiv_2410_08322.fermionic_ground_state_star` (Corollary 13).
