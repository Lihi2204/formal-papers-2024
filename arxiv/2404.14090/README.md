# Well-posedness and long-term behaviour of buffered flows in infinite networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Dobrick and Florian G. Martin, *Well-posedness and long-term
behaviour of buffered flows in infinite networks* (`arXiv:2404.14090v2`, 2025-05-09).

## Formalization Notes

During the formalization of Alexander Dobrick and Florian G. Martin, *Well-posedness and long-term
behaviour of buffered flows in infinite networks* (`arXiv:2404.14090v2`, 2025-05-09,
`network_flow.tex`), three statements in the compiled preprint were
found to require an additional edge-case hypothesis to hold in full generality. Each discrepancy
is recorded below together with a compiling Lean counterexample on canonical carriers and the
amended theorem proved in the formalization.

---

### 1. Positivity Hypothesis in Corollary 3.6

- **Source location**: `arXiv:2404.14090v2` (`network_flow.tex`), Section 3, Corollary 3.6
  (lines 435–437).
- **Note**: Corollary 3.6 states that if `(T(t))_{t ≥ 0}` is a `C₀`-semigroup on
  an AL-space `X` with generator `A`, `B : D(A) → X` is a compact operator, and `𝟏 ∈ ker(A + B)'`,
  then `A + B` generates a stochastic `C₀`-semigroup on `X`. In the proof (line 440), the authors
  apply Theorem 3.5 to `A + B`, which requires
  `A + B` to be resolvent-positive (equivalently, `(T(t))_{t ≥ 0}` to be positive and `B` to be
  positive, or `A + B` to be dispersive in the sense of Arendt–Chernoff–Kato). Without positivity
  of `(T(t))_{t ≥ 0}` and `B` (or dispersivity of `A + B`), the condition `𝟏 ∈ ker(A + B)'` alone
  does not imply positivity or stochasticity of the perturbed semigroup.
- **Counterexample (`PositiveCompactPerturbation.lean`)**:
  `Papers.arxiv_2404_14090.counterexample_compact_perturbation_stochastic_without_positivity`
  takes `X = ℓ¹({0, 1})` (`PiLp 1 (fun _ : Fin 2 ↦ ℝ)`), the identity stochastic semigroup
  `T(t) = I` (`A = 0`), and the rank-one compact operator `B(x₀, x₁) = (x₀, -x₀)`. Here
  `⟨(A + B)x, 𝟏⟩ = x₀ + (-x₀) = 0` for all `x ∈ X`, yet `e^{tB}(1, 0) = (e^t, 1 - e^t)` has
  negative second coordinate for every `t > 0`, so the generated semigroup is neither positive nor
  stochastic.
- **Amended statements**:
  - `exists_stochastic_contractionSemigroup_perturbByGraphCLM_of_positive`: assumes `T` is
    positive, `B` is compact and positive, and `⟨(A + B)f, 𝟏⟩ = 0` for all `f ∈ D(A)`.
  - `exists_stochastic_semigroup_perturbByGraphCLM_of_dispersive`: assumes `T` is a
    `C₀`-semigroup, `B` is compact, and `A + B` is dispersive with `⟨(A + B)f, 𝟏⟩ = 0` on `D(A)`.

---

### 2. Finiteness of the Buffered Vertex Set `B` in Lemma 4.9

- **Source location**: `arXiv:2404.14090v2` (`network_flow.tex`), Section 4, Lemma 4.9
  (lines 682–684).
- **Note**: Lemma 4.9 states that the perturbation
  `(A - C)f = (0, (∑_{e ∈ E} φ^+_{ve} c_e(0) u_e(0))_{v ∈ B})` from `D(A)` (with the graph norm)
  to `X = ℓ¹(E; L¹(0, 1)) × ℓ¹(B)` is compact for an arbitrary locally finite network. In the proof
  (lines 687–703), local finiteness of `G` ensures that for each *fixed* edge `e ∈ E`,
  `∑_{v ∈ B_{n+1}} φ^+_{ve} = 0` for all sufficiently large `n ∈ ℕ`. However, when `B` is
  infinite, the threshold `n` depends on `e ∈ E`: the operator norms
  `‖(A - C) - K_n‖_{D(A) → X}` need not converge to `0` as `n → ∞`, and `A - C` need not be
  compact.
- **Counterexample (`WellPosedness.lean`)**:
  `Papers.arxiv_2404_14090.not_isCompactOperator_bufferInflowGraphCLM_bilateralPath` constructs
  the locally finite, strongly connected bilateral path network `bilateralPathBufferedNetwork`
  (`V = B = ℤ`, unit edge lengths and velocities `c_e ≡ 1`, unit buffer release rates `k_v ≡ 1`,
  and uniform routing weights `1/2`). Testing `A - C` on the graph-norm-bounded sequence
  `x_n = ((δ_{e, (n, n+1)} φ)_{e ∈ E}, 0)` where `φ ∈ W^{1,1}((0, 1))` satisfies `φ(0) = 1` and
  `φ(1) = 0` yields `(A - C)x_n = (0, e_{n+1}) ∈ X`, whose images form an infinite sequence at
  pairwise `ℓ¹` distance `2`, disproving compactness of `A - C`.
- **Amended statements**:
  - `isCompactOperator_bufferInflowGraphCLM_of_finite_buffered`: proves compactness of `A - C`
    under `[Finite net.Buf]` (finitely many buffered vertices).
  - `exists_stochastic_contractionSemigroup_flowGenerator` (`Theorem 4.10`): proves that `A`
    nevertheless generates a stochastic contraction `C₀`-semigroup on `X` unconditionally for
    every locally finite buffered network (including infinite `B`) by solving the full resolvent
    system `(λ - A)f = g` directly via the convergent Neumann series of
    `𝔹_{NB} + 𝔹_B diag(k_v / (λ + k_v)) (Φ^+)_B` on `ℓ¹(E)`.

---

### 3. Uniform Positive Lower Bound on Buffer Release Rates in Section 5 (`inf_{v ∈ B} k_v > 0`)

- **Source location**: `arXiv:2404.14090v2` (`network_flow.tex`), Section 5, Theorem 5.2
  (lines 728–734), Lemma 5.4 (lines 742–744), Proposition 5.5 (lines 760–762), and
  Proposition 5.6 (lines 776–778).
- **Note**: In Lemma 5.4 and Proposition 5.5 (lines 749 and 769), an eigenvector
  `w = (w_e)_{e ∈ E} ∈ ℓ¹(E)` of `𝔹` for the eigenvalue `1` is lifted to a steady state
  `f = ((w_e / c_e)_{e ∈ E}, (k_v⁻¹ ∑_{e ∈ E} φ^+_{ve} w_e)_{v ∈ B})` of `A`. While `c_e(x) ≥ c_min > 0`
  is assumed uniformly bounded away from `0` (Section 2), the buffer release rates `k_v > 0` are
  only assumed strictly positive at each vertex `v ∈ B`. When `B` is infinite and
  `inf_{v ∈ B} k_v = 0`, the vector `(k_v⁻¹ ∑_{e ∈ E} φ^+_{ve} w_e)_{v ∈ B}` need not lie in
  `ℓ¹(B)`, so `1 ∈ σ_p(𝔹)` does not imply `0 ∈ σ_p(A)` or strong convergence of `T(t)`.
- **Counterexample (`LongTermBehaviour.lean`)**:
  `Papers.arxiv_2404_14090.not_hasZeroEigenvalue_flowGenerator_recurrentRay_decayRate`
  instantiates the strongly connected infinite recurrent ray network `recurrentRayBufferedNetwork`
  (`V = B = ℕ`, `c_e ≡ 1`, `w_{0, (0, 1)} = 1`, and for `n ≥ 1`, `(n, 0)` with weight `2/3` and
  `(n, n+1)` with weight `1/3`) with release rates `k_n = 3^{-n} > 0`. Here `𝔹` admits the
  strictly positive summable `1`-eigenvector with coordinates `1` on `(0, 1)`, `2 · 3^{-n}` on
  `(n, 0)`, and `3^{-n}` on `(n, n+1)` (`n ≥ 1`), so its normalized positive generator `w₀`
  satisfies `w₀((m, m+1)) = 3^{-m} w₀((0, 1))`. Consequently, every solution to `Af = 0` must
  have constant buffer coordinate `b_{m+1} = 3 · c · w₀((0, 1))` for all `m ∈ ℕ`, which is not
  summable in `ℓ¹(ℕ)` unless `c = 0`; hence `ker A = ⊥` and `0 ∉ σ_p(A)`.
- **Amended statements**:
  - `hasZeroEigenvalue_flowGenerator_iff_hasOneEigenvalue_adjOp` (`Lemma 5.4`),
    `exists_quasiInterior_fixedPoint_flowSemigroup` (`Proposition 5.5`),
    `isIrreducibleSemigroup_flowSemigroup` (`Proposition 5.6`), and
    `tendsto_strong_flowSemigroup_iff_hasOneEigenvalue_adjOp` (`Theorem 5.2`) hold under
    `∃ kMin > 0, ∀ v : net.Buf, kMin ≤ net.rate v` (and unconditionally whenever `[Finite net.Buf]`,
    e.g. `hasZeroEigenvalue_flowGenerator_iff_hasOneEigenvalue_adjOp_of_finite_buffered`).

## Source & Attribution

- **Title**: *Well-posedness and long-term behaviour of buffered flows in infinite networks*
- **Author(s)**: Alexander Dobrick, Florian G. Martin
- **Copyright**: Copyright © 2025 Alexander Dobrick, Florian G. Martin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14090 (`arXiv:2404.14090v2`); arXiv math.AP (2025-05-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries of `arXiv:2404.14090v2`
are formalized in `Papers/arxiv-2404.14090/` inside `namespace Papers.arxiv_2404_14090` and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s
and zero additional axioms.

Three subtle edge-case hypotheses omitted in the preprint statements (positivity in Corollary 3.6,
finiteness of the buffered vertex set `B` for compactness of `A - C` in Lemma 4.9, and a uniform
positive lower bound `inf_{v ∈ B} k_v > 0` on buffer release rates in Section 5 for infinite `B`)
are documented in `## Formalization Notes` alongside compiling Lean counterexamples and sharp
amended theorems. In particular, unconditional stochastic well-posedness of the network flow
generator `A` on arbitrary infinite networks (`Theorem 4.10`) holds without compactness of `A - C`.

## Section-to-Module Map

| Paper section | Source items | Lean module |
|:--- |:--- |:--- |
| Section 3 (Perturbations of semigroup generators) | Prop. 3.1, Lemma 3.2, Thm. 3.3 | [`CompactPerturbation.lean`](Papers/arxiv_2404_14090/CompactPerturbation.lean) |
| Section 3 (Positive & stochastic perturbations) | Thm. 3.5, Cor. 3.6 (+ counterexample), Thm. 3.7 | [`PositiveCompactPerturbation.lean`](Papers/arxiv_2404_14090/PositiveCompactPerturbation.lean) |
| Section 2 & Section 4 (`ℓ¹` diagonal lemma) | Network model, `𝔹`, `X`, Lemma 4.4 | [`BufferedNetwork.lean`](Papers/arxiv_2404_14090/BufferedNetwork.lean) |
| Section 5 (Adjacency matrix irreducibility) | Prop. 5.1, Keicher fixed-space theorem | [`AdjacencyIrreducibility.lean`](Papers/arxiv_2404_14090/AdjacencyIrreducibility.lean) |
| Sections 2, 4, 5 (Concrete network benchmarks) | Finite 2-vertex, bilateral path, recurrent ray | [`ConcreteNetworks.lean`](Papers/arxiv_2404_14090/ConcreteNetworks.lean) |
| Section 4 (`W^{1,1}((0, 1))` & ODE resolvents) | Sobolev calculus, Stampacchia, ODE resolvent | [`IntervalSobolevCalculus.lean`](Papers/arxiv_2404_14090/IntervalSobolevCalculus.lean) |
| Section 2 & Section 4 (Generator `A` & dispersivity) | Lemma 4.1, Rem. 4.2, Lemma 4.3, Lemma 4.8 | [`FlowOperator.lean`](Papers/arxiv_2404_14090/FlowOperator.lean) |
| Section 4 (Well-posedness of the transport problem) | Lemma 4.5, Prop. 4.7, Lemma 4.9 (+ counterexample), Thm. 4.10 | [`WellPosedness.lean`](Papers/arxiv_2404_14090/WellPosedness.lean) |
| Section 5 (Ergodic & irreducible `C₀`-semigroups) | Prop. 5.7, Lemma 5.8, Gerlach–Glück & Yosida–Kakutani convergence | [`ErgodicSemigroup.lean`](Papers/arxiv_2404_14090/ErgodicSemigroup.lean) |
| Section 5 (Characteristic equation & strong convergence) | Lemma 5.4 (+ counterexample), Prop. 5.5, Prop. 5.6, Thm. 5.2 | [`LongTermBehaviour.lean`](Papers/arxiv_2404_14090/LongTermBehaviour.lean) |
| Section 5 (Compact resolvent & unperturbed decay) | Lemma 5.10, Rellich–Kondrachov compactness, exponential decay of `S₀(t)` | [`FiniteNetworkDecay.lean`](Papers/arxiv_2404_14090/FiniteNetworkDecay.lean) |
| Section 5 (Operator-norm convergence on finite networks) | Duhamel quasi-compactness, Thm. 5.9, benchmarks | [`NormConvergence.lean`](Papers/arxiv_2404_14090/NormConvergence.lean) |
