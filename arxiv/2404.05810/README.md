# Ground State Preparation via Dynamical Cooling (`arXiv:2404.05810`)

Lean 4 formalization of *Ground State Preparation via Dynamical Cooling* by Danial Motlagh, Modjtaba Shokrian Zini, Juan Miguel Arrazola, and Nathan Wiebe (`arXiv:2404.05810`). All definitions, theorems, lemmas, and corollaries in the compiled source are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with a compiling counterexample and sharp repair for the omitted interaction-picture phase in Theorem 6 (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Ground State Preparation via Dynamical Cooling*
- **Author(s)**: Danial Motlagh, Modjtaba Shokrian Zini, Juan Miguel Arrazola, Nathan Wiebe
- **Copyright**: Copyright © 2024 Danial Motlagh, Modjtaba Shokrian Zini, Juan Miguel Arrazola, Nathan Wiebe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.05810 (`arXiv:2404.05810`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2404_05810` and are exported through [`Papers/arxiv_2404_05810.lean`](Papers/arxiv_2404_05810/):

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2404_05810/Defs.lean) | SU(2) rotations `su2Rotation` (Eq. 1), ancilla rotations `gqspRotation`, controlled-unitary blocks `ctrlU`/`ctrlUAdj`, subspace reflections `reflection` (Eq. 2), spectral threshold projectors `thresholdProjector` (Eq. 3), coherent shift operator `shiftHamiltonian` (Eq. 4), perturbed Hamiltonian `perturbedHamiltonian`, and interaction-picture Dyson series terms `dysonOrderTerm`. |
| [`GQSP.lean`](Papers/arxiv_2404_05810/GQSP.lean) | Laurent evaluation `evalLaurentAtUnitary`/`evalLaurentUnitCircle`, GQSP circuit `gqspCircuit`, Fejér–Riesz factorization on the unit circle (`fejer_riesz_unitCircle`), polynomial GQSP synthesis (`gqsp_poly_pair`), and **Theorem 1** (`gqsp_laurent_representation`). |
| [`SignApproximation.lean`](Papers/arxiv_2404_05810/SignApproximation.lean) | Gaussian tail bound, modified Bessel tail & Jacobi–Anger Chebyshev expansion, **Lemma 2** (`poly_approximation_of_sign`, `poly_approximation_of_sign_le_half`), and **Lemma 3** (`fourier_approximation_of_sign`, `fourier_approximation_of_sign_le_half`). |
| [`ShiftExponential.lean`](Papers/arxiv_2404_05810/ShiftExponential.lean) | Orthogonal projection & outer-product spectral decomposition of `thresholdProjector` (Eq. 3) and **Lemma 4** (`shift_exponential`). |
| [`DysonLeakage.lean`](Papers/arxiv_2404_05810/DysonLeakage.lean) | Interaction-picture Dyson series via `TauCeti.Analysis.ODE.DysonSeries`, **Lemmas 5–7** (`per_term_bound`, `per_term_violation`, `first_term_violation`), and **Theorem 5** (`evolution_leakage_bound_forall_time`, `evolution_leakage_bound`, `evolution_leakage_bound_matrix`). |
| [`EffectiveEvolution.lean`](Papers/arxiv_2404_05810/EffectiveEvolution.lean) | Interaction-picture effective evolution (`effective_evolution_interaction`), sharp repaired **Theorem 6** (`effective_evolution_bound`, `effective_evolution_bound_matrix`), unphased corollary at `t ∈ 2π ℕ` (`effective_evolution_bound_unphased_of_two_pi_mul`), counterexample to the literal unphased statement (`effective_evolution_literal_counterexample`), and §3.4 Eq. 11 (`first_order_effective_evolution`). |
| [`Complexity.lean`](Papers/arxiv_2404_05810/Complexity.lean) | Bernoulli retention bound (`one_sub_inv_pow_ge_quarter`), GQSP sign synthesis (`sign_circuit_synthesis`), **Theorem 7** (`complexity_analysis`, `complexity_analysis_le_half`), and non-degenerate 2×2 joint non-vacuity witness (`intended_domain_nonvacuity`). |

## Formalized Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2404_05810.*`) | Notes |
| :--- | :--- | :--- |
| Theorem 1 (`thm:GQSP`, L142–159) | `gqsp_laurent_representation` | Proved unconditionally from first principles via Fejér–Riesz factorization on the unit circle (`fejer_riesz_unitCircle`). |
| Lemma 2 (`lem:Poly_Approximation_of_sign`, L161–166) | `poly_approximation_of_sign`, `poly_approximation_of_sign_le_half` | Explicit degree `≤ (60 / ε) log(2 / δ)` for all `ε, δ ∈ (0, 1)` and `≤ (120 / ε) log(1 / δ)` for `δ ∈ (0, 1/2]`. |
| Lemma 3 (`lem:Fourier_Approximation_of_sign`, L169–185) | `fourier_approximation_of_sign`, `fourier_approximation_of_sign_le_half` | Explicit odd Laurent polynomial `S(e^{ix}) = P(sin x, ε/2, δ)` of degree `≤ (120 / ε) log(2 / δ)` (`≤ (240 / ε) log(1 / δ)` for `δ ≤ 1/2`). |
| Lemma 4 (`lem:Shift_exponential`, L200–216) | `shift_exponential` | Exact Kronecker factorization `exp(i SHIFT_n(H)) = (⨂ Phase(2^m · 2π / 2^n)) ⊗ exp(i H)` for all `n : ℕ` and `H : Matrix ι ι ℂ`. |
| Theorem 5 (`thm:hamLeak`, L286–292, App. A) | `evolution_leakage_bound`, `evolution_leakage_bound_matrix`, `evolution_leakage_bound_forall_time` | Proved in full generality for any C⋆-algebra `B` (and all `t : ℝ`), specialized to Hermitian matrices. |
| Lemma 5 (`lem:per_term_bound`, L400–406) | `per_term_bound` | `‖U_k(t, 0)‖ ≤ t^k δ^{k/2} / (k! · 2^k)` for all `k : ℕ`, `t ≥ 0`, `δ > 0`. |
| Lemma 6 (`lem:per_term_violation`, L408–477) | `per_term_violation` | `‖(1 - P) U_k(t, 0) P‖ ≤ t^{k-1} δ^{k/2} / ((k - 1)! · 2)` for all `k ≥ 1`, `t ≥ 0`, `δ > 0`. |
| Lemma 7 (`lem:first_term_violation`, L479–500) | `first_term_violation` | `‖(1 - P) U_1(k π, 0) P‖ = 0` for all `k : ℕ`. |
| Theorem 6 (`thm:how_it_be`, L296–302, App. B) | `effective_evolution_bound`, `effective_evolution_bound_matrix`, `effective_evolution_literal_counterexample` | Repaired with the interaction-picture phase `e^{i t}` (see `## Formalization Notes`), with unphased corollary at `t ∈ 2π ℕ` and §3.4 Eq. 11 (`first_order_effective_evolution`). |
| Theorem 7 (`claim:com_analysis`, L305–315) | `complexity_analysis`, `complexity_analysis_le_half`, `one_sub_inv_pow_ge_quarter` | Wires Theorem 1, Lemma 3, Lemma 4, and Theorem 5 to establish success probability `≥ 1/4`, `Õ(d^{3/2}/ε)` queries to `e^{±iH}`, `Õ(d^{3/2})` queries to `U_A`, `O(1)` incoherent ancillas, and `O(d log(2/ε))` coherent ancillas (`O(d log(1/ε))` for `ε ≤ 1/2`). |

## Formalization Notes

### Interaction-picture phase in Theorem 6 (`thm:how_it_be`, `main.tex:296-302`, `arXiv:2404.05810`)

In Theorem 6 (`thm:how_it_be`, `main.tex:296-302`) and its proof in Appendix B (`main.tex:532-554`), the Schrödinger-picture time-evolution operator $e^{-i \tilde{H} t}$ is identified with the interaction-picture propagator $U(t, 0) = \sum_{k=0}^\infty U_k(t, 0)$, omitting the leading free-evolution factor $e^{-i H_0 t}$ where $H_0 = \mathrm{REF}(\Pi) = \mathbb{I} - 2\Pi$. Because $\mathrm{REF}(\Pi)$ acts as $-1$ on the range of $\Pi$, we have
$$\Pi e^{-i \tilde{H} t} \Pi = \Pi e^{-i t\,\mathrm{REF}(\Pi)} U(t, 0) \Pi = e^{i t} \Pi U(t, 0) \Pi.$$
The literal unphased inequality $\lVert \Pi e^{-i \tilde{H} t} \Pi - e^{-i \Pi (A/2) \Pi} \Pi \rVert^2 \le \delta$ at $t = 1/\sqrt{\delta}$ therefore does not hold when $e^{i t} \neq 1$:

- **Counterexample (`Papers.arxiv_2404_05810.effective_evolution_literal_counterexample`)**: Taking $\Pi = \mathrm{diag}(1, 0)$ and $A = \mathbb{I} - \Pi = \mathrm{diag}(0, 1)$ in $\mathbb{C}^{2 \times 2}$ (with $\lVert A \rVert = 1$) and $\delta = 1/\pi^2 \in (0, 1)$ (so $t = 1/\sqrt{\delta} = \pi$), we have $\Pi e^{-i \tilde{H} \pi} \Pi = -\Pi$ while $e^{-i \Pi (A/2) \Pi} \Pi = \Pi$, giving $\lVert \Pi e^{-i \tilde{H} \pi} \Pi - e^{-i \Pi (A/2) \Pi} \Pi \rVert^2 = \lVert -2\Pi \rVert^2 = 4 > 1/\pi^2 = \delta$.
- **Sharp repair (`Papers.arxiv_2404_05810.effective_evolution_bound`, `effective_evolution_bound_matrix`)**: Restoring the interaction-picture phase $e^{i t}$, we prove unconditionally in any C⋆-algebra that
  $$\left\lVert \Pi e^{-i \tilde{H} t} \Pi - e^{i t} e^{-i \Pi (A/2) \Pi} \Pi \right\rVert^2 \le \delta$$
  for all $\delta > 0$ at $t = 1/\sqrt{\delta}$. When $t \in 2\pi\mathbb{N}$, $e^{i t} = 1$ and the unphased bound holds verbatim (`Papers.arxiv_2404_05810.effective_evolution_bound_unphased_of_two_pi_mul`). Moreover, the global phase $e^{i t}$ leaves all physical transition probabilities $|\langle \lambda_i | \Pi e^{-i \tilde{H} t} \Pi | \lambda_j \rangle|^2$ in Section 3.4 invariant.

## Upstream Libraries Reused

- **Mathlib**: `Matrix.IsHermitian.cfc`, `Matrix.IsHermitian.spectral_theorem`, `Matrix.unitaryGroup`, `Matrix.Norms.L2Operator`, `CStarAlgebra`, `IsStarProjection`, `NormedSpace.exp`, `LaurentPolynomial`, `Polynomial.Chebyshev`, `AddCircle` Fourier series (`has_pointwise_sum_fourier_series_of_summable`), and Bochner / interval integration (`MeasureTheory.integral_tsum_of_summable_integral_norm`).
- **TauCeti**: `TauCeti.Analysis.ODE.DysonSeries` (Picard–Dyson series expansion `hasSum_dysonSeriesLeft`, `op_dysonSeriesLeft`), `TauCeti.Real.erf` / `TauCeti.Real.erfc`, and `TauCeti.Real.besselI` / `TauCeti.Real.integral_exp_mul_cos_mul_cexp`.
