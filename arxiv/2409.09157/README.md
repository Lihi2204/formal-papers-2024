# Exact Solution for a Discrete-Time SIR Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors:** Márcia Lemos-Silva, Sandra Vaz, and Delfim F. M. Torres
- **Source:** `arXiv:2409.09157v1` (published in *Applied Numerical Mathematics* **207** (2025), 339–347, DOI: `10.1016/j.apnum.2024.09.014`)
- **Lean Entrypoint:** `Papers/arxiv_2409_09157.lean` (`Papers.arxiv_2409_09157`)

## Formalization Notes

**Paper:** Márcia Lemos-Silva, Sandra Vaz, and Delfim F. M. Torres, *Exact solution for a discrete-time SIR model*, Applied Numerical Mathematics **207** (2025), 339–347 (`arXiv:2409.09157v1`, DOI: `10.1016/j.apnum.2024.09.014`).

All results proposed by the authors in Sections 3 and 4 (Proposition 2, the equilibrium classification, Theorem 1, Theorem 2, Theorem 3, and the illustrative examples in Figures 1–3) hold as stated. In the state-of-the-art review of prior literature in Section 2 of `arXiv:2409.09157v1`, two statement discrepancies arise when formalizing Equation (3) and Proposition 1; both are documented below together with compiling counterexamples satisfying all standing assumptions and sharp amended theorems in `Papers/arxiv_2409_09157/PriorModels.lean`.

---

### 1. Inner-Integral Sign in `y(t)` in Equation (3)

- **Source location:** `arXiv:2409.09157v1`, `Lemos-Silva_Vaz_Torres-final.tex`, Section 2, Equation (3) (lines 215–216).
- **Printed statement:** For positive time-dependent rates $b, c : \mathbb{R} \to \mathbb{R}^+$ and $\kappa = y_0 / x_0$, the second equation of (3) writes the infected trajectory as
  $$y(t) = y_0 \exp\left\{\int_{t_0}^{t} \left(b(s)\left(1 + \kappa e^{\int_{t_0}^{s} (c-b)(\tau)\,d\tau}\right)^{-1} - c(s)\right) ds\right\},$$
  and line 222 states that (3) is identical to Gleissner's closed-form solution (2) when $b, c \in \mathbb{R}^+$ are constant.
- **Discrepancy:** Along any positive solution of the continuous-time SIR system, $(y/x)' = (b - c)(y/x)$, so $y(s) / x(s) = \kappa \exp\bigl(\int_{t_0}^s (b(\tau) - c(\tau))\,d\tau\bigr)$ and hence
  $$\frac{b(s) x(s)}{x(s) + y(s)} = b(s)\left(1 + \frac{y(s)}{x(s)}\right)^{-1} = b(s)\left(1 + \kappa e^{\int_{t_0}^{s} (b-c)(\tau)\,d\tau}\right)^{-1}.$$
  Whereas $x(t)$ and $z(t)$ in lines 213–214 and 217–219 properly use $(c - b)(\tau)$ inside $(\kappa + e^{\int_{t_0}^s (c-b)(\tau)\,d\tau})^{-1}$, the inner integral in $y(t)$ requires $(b - c)(\tau)$ rather than $(c - b)(\tau)$.
- **Counterexample (`Papers.arxiv_2409_09157.DiscreteSIR.nonautoInfectedLiteral_counterexample`):** With constant positive rates $b(t) \equiv 2$ and $c(t) \equiv 1$ ($b \ne c$) and admissible initial data $t_0 = 0 \ge 0$, $x_0 = 1 > 0$, $y_0 = 1 > 0$, $z_0 = 0 \ge 0$, the literal printed formula `Papers.arxiv_2409_09157.DiscreteSIR.nonautoInfectedLiteral` satisfies `nonautoInfectedLiteral b c 0 1 1 1 ≠ gleissnerInfected 2 1 0 1 1 1` and the triple `(nonautoSusceptible, nonautoInfectedLiteral, nonautoRemoved)` fails to satisfy `Papers.arxiv_2409_09157.DiscreteSIR.IsAutonomousContinuousSIRSol 2 1 0`.
- **Amended statements (`Papers.arxiv_2409_09157.DiscreteSIR.nonauto_eq_gleissner_of_const`, `Papers.arxiv_2409_09157.DiscreteSIR.nonauto_isNonautonomousContinuousSIRSol`):** Replacing the inner integrand in $y(t)$ by $b(\tau) - c(\tau)$ (`Papers.arxiv_2409_09157.DiscreteSIR.nonautoInfected`) recovers Gleissner's closed-form expressions identically for all constant distinct positive parameters $b \ne c$ and solves `Papers.arxiv_2409_09157.DiscreteSIR.IsNonautonomousContinuousSIRSol b c t₀` on $[t_0, \infty)$ for all continuous positive rate functions $b, c$.

---

### 2. Denominator-Sign Distinction in Proposition 1

- **Source location:** `arXiv:2409.09157v1`, `Lemos-Silva_Vaz_Torres-final.tex`, Section 2, Proposition 1 and its proof (lines 245–262).
- **Printed statement:** Let $x_0 > 0$, $y_0 > 0$, and $z_0 \ge 0$. If $b(t) > 1 + c(t)$ for all $t$, then there exists $\tau > t_0$ such that the susceptible component $x$ of system (4) satisfies $x(\tau) < 0$.
- **Discrepancy:** Eliminating $y(t + 1)$ in system (4) yields
  $$y(t + 1) = \frac{y(t)(x(t) + y(t))}{(1 + c(t))(x(t) + y(t)) - b(t) x(t)}, \qquad x(t + 1) = \frac{x(t)(x(t) + y(t))(1 + c(t) - b(t))}{(1 + c(t))(x(t) + y(t)) - b(t) x(t)}.$$
  When $b(t_0) > 1 + c(t_0)$, the numerator factor $1 + c(t_0) - b(t_0)$ is negative, so $x(t_0 + 1) < 0$ holds whenever the denominator $D_0 := (1 + c(t_0))(x_0 + y_0) - b(t_0) x_0$ is positive (as in the paper's numerical illustration $x_0 = 0.6$, $y_0 = 0.4$, $b \equiv 1.5$, $c \equiv 0.1$, where $D_0 = 0.2 > 0$ and $x(1) = -1.2 < 0$). However, when $D_0 < 0$, both the numerator and denominator of $x(t_0 + 1)$ are negative, giving $x(t_0 + 1) > 0$ while $y(t_0 + 1) < 0$; for suitable parameter choices, $x(\tau)$ remains strictly positive across the entire discrete time grid $\mathbb{Z}_{t_0}$.
- **Counterexample (`Papers.arxiv_2409_09157.DiscreteSIR.priorDiscrete_prop1_counterexample`):** Taking $t_0 = 0 \ge 0$, $x_0 = 1 > 0$, $y_0 = 1/10 > 0$, $z_0 = 0 \ge 0$, $b(t) \equiv 5 > 0$, and $c(t) \equiv 1 > 0$ satisfies all standing and local hypotheses ($b(t) = 5 > 2 = 1 + c(t)$ for all $t$), admits a global solution of `Papers.arxiv_2409_09157.DiscreteSIR.IsPriorDiscreteSIRSol` on $\mathbb{Z}_0$, and satisfies $x(\tau) > 0$ for every solution and every $\tau \in \mathbb{Z}_0$.
- **Amended statements (`Papers.arxiv_2409_09157.DiscreteSIR.priorDiscrete_exists_neg_susceptible_of_pos_denom`, `Papers.arxiv_2409_09157.DiscreteSIR.priorDiscrete_neg_susceptible_or_infected_of_gt_one_add`):**
  1. Adding the positive-denominator condition $(1 + c(t_0))(x_0 + y_0) - b(t_0) x_0 > 0$ guarantees $x(t_0 + 1) < 0$ (`Papers.arxiv_2409_09157.DiscreteSIR.priorDiscrete_exists_neg_susceptible_of_pos_denom`).
  2. Under the unmodified hypotheses $x_0 > 0$, $y_0 > 0$, $z_0 \ge 0$, and $\forall t,\; b(t) > 1 + c(t)$, the product $x(t_0 + 1) y(t_0 + 1)$ is unconditionally negative (`Papers.arxiv_2409_09157.DiscreteSIR.priorDiscrete_neg_susceptible_or_infected_of_gt_one_add`), so $x(t_0 + 1) < 0$ or $y(t_0 + 1) < 0$, confirming that system (4) always violates compartment non-negativity at the first step.

## Source & Attribution

- **Title**: *Exact solution for a discrete-time SIR model*
- **Author(s)**: Márcia Lemos-Silva, Sandra Vaz, Delfim F. M. Torres
- **Copyright**: Copyright © 2024 Márcia Lemos-Silva, Sandra Vaz, Delfim F. M. Torres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09157v1 (`arXiv:2409.09157v1`); DOI: https://doi.org/10.1016/j.apnum.2024.09.014; Appl. Numer. Math. 207 (2025) 339--347
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a complete formalization of `arXiv:2409.09157v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero additional external axioms or unproven hypotheses. Every formalizable mathematical definition, proposition, theorem, equilibrium classification, stability claim, and illustrative example from Sections 2–4 of the paper is formalized on Mathlib's real analysis and calculus types:

- Continuous-time trajectories `ℝ → ℝ` on $[t_0, \infty)$ (`Set.Ici t₀`) using `HasDerivWithinAt` and `intervalIntegral`.
- Prior unit-step discrete-time trajectories on $\mathbb{Z}_{t_0} = \{t_0 + n \mid n \in \mathbb{N}\}$ (`Papers.arxiv_2409_09157.DiscreteSIR.discreteTimeGrid t₀`).
- Nonstandard finite-difference (NSFD) discrete-time trajectories `ℕ → ℝ` and state-space evolution `Papers.arxiv_2409_09157.DiscreteSIR.nsfdStep : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ`.

Two statement discrepancies in the Section 2 literature review (an inner-integral sign in the recalled non-autonomous formula for $y(t)$ and a denominator-sign case split in Proposition 1) are documented with counterexamples and sharp amended theorems in `## Formalization Notes`. All results in Sections 3 and 4 hold unconditionally under the paper's standing assumptions.

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Contents |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2409_09157/PriorModels.lean` | Autonomous Bailey SIR system (`IsAutonomousContinuousSIRSol`) and Gleissner's closed-form solution (`gleissner_isAutonomousContinuousSIRSol` for $b \ne c$); non-autonomous continuous-time SIR system (`IsNonautonomousContinuousSIRSol`) and integral solution (`nonauto_isNonautonomousContinuousSIRSol`, `nonauto_eq_gleissner_of_const`); prior unit-step discrete-time SIR model (`IsPriorDiscreteSIRSol`), numerical negativity witness $x(1) = -6/5$ (`priorDiscrete_example_x_one_eq`), and repaired negativity analysis (`priorDiscrete_exists_neg_susceptible_of_pos_denom`, `priorDiscrete_neg_susceptible_or_infected_of_gt_one_add`). |
| Section 3, intro & Subsections 3.1–3.3 | `Papers/arxiv_2409_09157/Scheme.lean` | Mickens' difference quotient and first-order derivative consistency (`mickensDiffQuotient`, `tendsto_mickensDiffQuotient_one_id`); implicit and explicit NSFD SIR schemes and their equivalence (`IsImplicitNSFDSIRSol`, `IsExplicitNSFDSIRSol`, `isImplicitNSFDSIRSol_iff_isExplicitNSFDSIRSol`); positivity, non-negativity, conservation $x_n + y_n + z_n = N$, monotonicity, and upper bounds (`nonneg_and_sum_eq_of_isImplicitNSFDSIRSol`, `bounded_of_isImplicitNSFDSIRSol`); continuity of `nsfdStep` across $(0, 0, z)$ and equilibrium classification $(\alpha, 0, N - \alpha)$ (`continuousOn_nsfdStep`, `nsfdStep_eq_self_iff`, `nsfdStep_eq_self_iff_mem_Icc`); closed-form product solution and trajectory uniqueness (`exactSusceptible`, `exactInfected`, `exactRemoved`, `exactSolution_isImplicitNSFDSIRSol`, `isImplicitNSFDSIRSol_iff_eq_exactSolution`). |
| Subsection 3.4 | `Papers/arxiv_2409_09157/LongTerm.lean` | Basic reproduction number $\mathcal{R}_0 = b / c$ (`reproductionNumber`), one-step factors $a_i, \tilde{a}_i$ (`susceptibleFactor`, `infectedFactor`) and decay thresholds (`infectedFactor_one_lt_one_iff`, `infectedFactor_lt_one_iff`, `exists_infectedFactor_lt_one`); global convergence to $(0, 0, N)$ when $\mathcal{R}_0 \ge 1$ (`tendsto_exactSolution_equilibrium_of_one_le_reproductionNumber`, `tendsto_equilibrium_of_isImplicitNSFDSIRSol_of_one_le_reproductionNumber`); limiting susceptible count `limitingSusceptible`, exponential lower bound, and global convergence to $(\alpha, 0, N - \alpha)$ with $\alpha \in (0, N]$ when $\mathcal{R}_0 < 1$ (`exists_equilibrium_tendsto_exactSolution_of_reproductionNumber_lt_one`, `exists_equilibrium_tendsto_of_isImplicitNSFDSIRSol_of_reproductionNumber_lt_one`); Lyapunov stability and instability of equilibria (`lyapunovStable_extinction_equilibrium`, `lyapunovStable_diseaseFree_of_reproductionNumber_lt_one`, `not_lyapunovStable_diseaseFree_of_one_le_reproductionNumber`). |
| Section 4 | `Papers/arxiv_2409_09157/Examples.lean` | Long-term convergence of Gleissner's continuous-time solution (`tendsto_gleissner_equilibrium_of_one_lt_reproductionNumber`, `tendsto_gleissner_equilibrium_of_reproductionNumber_lt_one`), integral/Euler–Maclaurin sandwich bounds, and step-size consistency $\lim_{h \to 0^+} \alpha(h) = x_0 (1 + y_0 / x_0)^{b / (b - c)}$ (`tendsto_limitingSusceptible_gleissner_nhdsWithin_zero`); supercritical (`b = 0.3, c = 0.1`), recovery-sweep (`c ∈ {0.05, 0.1, 0.2}`), critical (`b = c = 0.3`), and subcritical (`b = 0.3, c = 0.6`) benchmarks with $h = 0.05$, $x_0 = 0.8$, $y_0 = 0.2$, $z_0 = 0$, including the certified three-decimal enclosure $|\alpha - 0.636| < 5 \times 10^{-4}$ (`subcritical_limitingSusceptible_abs_sub_lt`, `subcritical_benchmark_discrete`). |
