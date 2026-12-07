# Verification of Quantum Circuits through Discrete-Time Barrier Certificates

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Marco Lewis, Sadegh Soudjani, and Paolo Zuliani, *Verification of Quantum Circuits through Discrete-Time Barrier Certificates* (`arXiv:2408.07591v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Verification of Quantum Circuits through Discrete-Time Barrier Certificates*
- **Author(s)**: Marco Lewis, Sadegh Soudjani, Paolo Zuliani
- **Copyright**: Copyright © 2024 Marco Lewis, Sadegh Soudjani, Paolo Zuliani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07591v1 (`arXiv:2408.07591v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The paper develops safety verification for discrete-time complex-space dynamical systems modeling quantum circuits via time-varying $k$-inductive hybrid barrier certificates and Hermitian Sum of Squares (HSOS) optimization. Every mathematical definition, proposition, lemma, theorem, algorithm soundness claim, and quantum circuit case study from the compiled source (`main.tex`) is formalized inside `namespace Papers.arxiv_2408_07591` using canonical `Mathlib` carriers (`MvPolynomial`, `Matrix.PosSemidef`, `unitaryGroup`) and `CslibFrontier` quantum circuit/gate carriers (`Cslib.Quantum.Circuit`, `Cslib.Quantum.Qubits`, `Cslib.Quantum.pauliZPow`, `Cslib.Quantum.pauliXPow`, `Cslib.BitString`).

Empirical solver runtime measurements in Section 6.1 and Table 1 (`main.tex:529-557`, `717-797`) are computational benchmark reports rather than mathematical theorems and are not formalized.

## Module Structure

- `Papers/arxiv_2408_07591.lean`: umbrella module re-exporting all submodules.
- `Papers/arxiv_2408_07591/Defs.lean`: discrete-time complex-space systems, unitary and `Cslib.Quantum.Circuit` conversions, safety, $k$-inductive hybrid barrier certificates, Theorem 1 (`thm:timesafe`), and Remark 2 (`rmk:condimply`).
- `Papers/arxiv_2408_07591/ConjugateFlattening.lean`: conjugate-flattening functions and polynomials, Wirtinger uniqueness, Hermitian Sum of Squares (`def:hsos`), Proposition 1 (`prop:hsos:positive`), complex positive semidefinite matrix equivalence, Proposition 2 (`prop:hsos:semidefinite`), and complex semi-algebraic sets.
- `Papers/arxiv_2408_07591/HSOSBarrier.lean`: Lemma 1 (`lem:hsossafe`) HSOS barrier constraints, Algorithm 1 (`alg:barrier`) SDP soundness, and the Section 5.4 coefficient-count identity.
- `Papers/arxiv_2408_07591/CaseStudies.lean`: Section 6 and Appendix A quantum circuit case studies (`Z` gate, `X` gate, alternating `X`/`Z` gates, Grover's algorithm) and unconditional non-degenerate joint-hypothesis witnesses.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2408_07591.*`) | Notes |
| :--- | :--- | :--- |
| Def. Discrete-time complex-space system (`L178–190`) | `DiscreteTimeComplexSystem`, `traceFrom`, `trace` | Universe-polymorphic over coordinate index `ι` |
| Quantum circuit conversion (`L192–225`) | `unitSphere`, `ofUnitarySequence`, `ofQuantumCircuit`, `trace_ofQuantumCircuit_eq_eval` | Bridges directly to `Cslib.Quantum.Circuit` |
| Def. Safety (`L230–233`) | `DiscreteTimeComplexSystem.IsSafe` | Exact match |
| Thm. 1 / `thm:timesafe` (`L244–283`) | `IsKInductiveBarrierCertificate`, `kInductiveBarrier_safe`, `theorem_kInductive_barrier_safe` | Proves safety from `(1a)`–`(1e)` |
| Rmk. 2 / `rmk:condimply` (`L284–291`) | `remark_condimply_counterexample`, `remark_condimply_of_timeInvariant`, `k_eq_one_safe_of_ind` | Counterexample + sharp repairs (see Formalization Notes) |
| Def. Conjugate-flattening function (`L303–305`) | `IsConjugateFlattening` | Plus Remark examples (`normSq`, `re`, `im`) |
| Def. Conjugate-flattening polynomial (`L306–308`) | `evalConj`, `IsConjugateFlatteningPoly`, `evalConj_injective` | Includes Wirtinger uniqueness of `p(z, u)` |
| Def. `def:hsos` (`L345–348`) | `IsHSOS`, `isHSOS_iff_exists_fin`, `hsos_real_eq_sum_sq` | Exact match + real SOS specialization (`L350–353`) |
| Prop. 1 / `prop:hsos:positive` (`L357–368`) | `hsos_real_and_nonneg`, `IsHSOS.nonneg` | Real and nonnegative on `ℂ^ι` |
| Def. Positive semidefinite (`L372–374`) | `Matrix.PosSemidef`, `posSemidef_iff_forall_quadForm_nonneg` | Complex polarization bridges to `Matrix.PosSemidef` |
| Prop. 2 / `prop:hsos:semidefinite` (`L378–420`) | `hsos_iff_exists_posSemidef`, `isHSOS_of_posSemidef_quadForm`, `hsos_semidefinite_strict_lt_counterexample` | Repaired `< d` to `≤ d`; generalized to deg `≤ 2d` |
| Def. Complex semi-algebraic set (`L435–441`) | `semialgebraicSet`, `IsComplexSemialgebraic`, `unitSphere_isComplexSemialgebraic` | Exact match |
| Lem. 1 / `lem:hsossafe` (`L447–475`) | `IsHSOSBarrierCertificate`, `hsos_barrier_satisfies_timesafe`, `hsos_barrier_safe`, `hsos_barrier_k_zero_counterexample` | Clarified `1 ≤ k` with `k = 0` counterexample |
| Alg. 1 / `alg:barrier` (`L485–508`) | `sdp_barrier_sound`, `coeffCount_geom_sum` | End-to-end SDP soundness via Prop. 2 + Lem. 1 |
| Sec. 6.2 & App. A: Phase (`Z`) Gate (`L558–581`, `L834–848`) | `zGateSystem`, `zGate_hsos_barrier_certificate`, `zGate_safe`, `zGate_joint_nonvacuity`, `zGate_printed_barrier_counterexample` | Verified for all `n, p` via exact degree-2 HSOS barrier |
| Sec. 6.3: NOT (`X`) Gate (`L582–610`) | `xGateSystem`, `xGate_barrier_certificate`, `xGate_safe` | Verified for all `n, p` via Theorem 1 |
| Sec. 6.4: Alternating `X`/`Z` Gates (`L611–653`) | `xzAltSystem`, `xzAlt_barrier_certificate`, `xzAlt_safe` | Verified for all `n ≥ 1, p` via Theorem 1 |
| Sec. 6.5: Grover's Algorithm (`L655–715`) | `groverOracle`, `groverDiffusion`, `groverSystem`, `groverTheta_spec`, `grover_geometric_evolution`, `grover_unmarked_prob_le`, `grover_noisy_spec_unsafe` | Exact geometric evolution, unmarked bound, and 2-step unsafety of noisy spec |

## Formalization Notes

During formalization of `arXiv:2408.07591v1` (`main.tex`), we identified and resolved three statement discrepancies in the compiled source, together with two factual observations on the Section 6 case studies. Each discrepancy is accompanied by a compiling counterexample and sharp repair proved under standard Lean axioms:

1. **Monomial basis degree bound in Proposition 2 (`prop:hsos:semidefinite`, `main.tex:380`)**: The theorem statement defines `v(z)` as the vector of all monomials of degree *less than* `d` (`< d`), whereas the proof (`main.tex:386`) uses monomials of degree *up to* `d` (`≤ d`). Under strict `< d`, the equivalence fails: `Papers.arxiv_2408_07591.hsos_semidefinite_strict_lt_counterexample` proves that for `n = 1, d = 1`, the degree-2 HSOS polynomial `p(z) = z_0 \overline{z_0}` cannot be written as `v(z)ᴴ Q v(z)` using only monomials of degree `< 1`. `Papers.arxiv_2408_07591.hsos_iff_exists_posSemidef` proves the full equivalence using `monomialsLE ι d` (monomials of degree `≤ d`) for every conjugate-flattening polynomial of degree `≤ 2d`, including an algebraic proof that every HSOS summand `p_k` has degree `≤ d` (`hsos_component_totalDegree_le`).

2. **Positivity of `k` in Lemma 1 (`lem:hsossafe`, `main.tex:450`)**: The statement refers in prose to "positive numbers" while writing `k ∈ ℤ_{≥ 0}` (in contrast to `k ≥ 1` in Theorem 1, `main.tex:247`). Allowing `k = 0` makes Equation `(2e)` vacuous and invalidates safety: `Papers.arxiv_2408_07591.hsos_barrier_k_zero_counterexample` constructs an unsafe 1-qubit Pauli-`X` system satisfying all five HSOS constraints `(2a)`–`(2e)` with `k = 0, ε = 1, γ = 0, d = 1`. Requiring `1 ≤ k` (matching both the prose and Theorem 1) restores Lemma 1 unconditionally (`hsos_barrier_satisfies_timesafe`, `hsos_barrier_safe`).

3. **Implication for `k = 1, γ = 0` in Remark 2 (`rmk:condimply`, `main.tex:288`)**: The remark states that when `k = 1` and `γ = 0`, Equations `(1d)` (`B_{t+1}(z) - B_t(z) ≤ 0`) and `(1e)` (`B_{t+1}(f_t(z)) - B_t(z) ≤ 0`) imply Equation `(1c)` (`B_t(f_t(z)) - B_t(z) ≤ ε`) for any `ε`. For time-varying barriers, the two inequalities point in the same direction and do not bound `B_t(f_t(z))` from above: `Papers.arxiv_2408_07591.remark_condimply_counterexample` constructs a 1-dimensional unitary system violating `(1c)` for every `ε ≥ 0`. When `B` is time-invariant (`B_{t+1} = B_t`), the implication holds (`remark_condimply_of_timeInvariant`); moreover, for `k = 1`, Equations `(1a)`, `(1b)`, and `(1e)` with `d > 0` already guarantee safety directly without needing `(1c)` or `(1d)` (`k_eq_one_safe_of_ind`).

4. **Case-study observations (`main.tex:578`, `693-704`)**:
   - In Section 6.2 (`main.tex:578`), the 3-decimal-place rounded polynomial barrier printed for the 1-qubit `Z` gate takes value `2.278 > 0` at the valid initial state `(i, 0) ∈ Z₀` (`zGate_printed_barrier_counterexample`), violating `(1a)`. The exact degree-2 polynomial `B(z) = 0.9 - |z_p|^2` provides a verified HSOS barrier certificate for all `n` qubits and all target states `p` (`zGate_hsos_barrier_certificate`, `zGate_safe`).
   - In Section 6.5 (`main.tex:693-704`), where the paper reports that no barrier certificate could be found by the HSOS solver for noisy Grover's algorithm, the initial region `Z₀` bounds `|z_j|^2` and `Im(z_j)` without constraining the sign of `Re(z_j)`. `Papers.arxiv_2408_07591.grover_noisy_spec_unsafe` proves that for `n = 2`, the state `z₀ = (1/2, 1/2, -1/2, -1/2) ∈ Z₀` reaches an unmarked basis state with probability `1 ≥ 0.9` in two steps (`t = 2`), so no barrier certificate can exist for that specification as written.
