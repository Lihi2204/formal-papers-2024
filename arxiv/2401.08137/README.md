# Dynamics of a Class of Time-Periodic Strongly 2-Cooperative Systems (`arXiv:2401.08137v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Machine-checked Lean 4 (`v4.36.0`) formalization of Mengmeng Gao and Dun Zhou, *"Dynamics of a class of time-period strongly 2-cooperative system: integer-valued Lyapunov function and embedding property of limit sets"* (`arXiv:2401.08137v1`, published in *Journal of Differential Equations*, 2025), verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Formalization Notes

- **Paper**: Mengmeng Gao and Dun Zhou, *"Dynamics of a class of time-period strongly 2-cooperative system: integer-valued Lyapunov function and embedding property of limit sets"*, `arXiv:2401.08137v1` (published in *Journal of Differential Equations*, DOI: `10.1016/j.jde.2025.01.004`, 2025).

Every item below corresponds to a compiled statement or proof step in `main.tex` (`arXiv:2401.08137v1`), with genuine-carrier counterexamples in `Papers/arxiv_2401_08137/Counterexamples.lean` and sharp amended theorems proved under standard Lean axioms.

---

### 1. Superdiagonal index range in Equations (1.4) and (1.8) and Section 5.1 gauge reduction
- **Source location**: Section 1, Equation (1.4) (`main.tex` L156–161) and Equation (1.8) (`main.tex` L194–200), used in Section 5.1 (`main.tex` L1393–1430).
- **Statement as printed**: Equation (1.4) imposes $\delta_{i+1} \frac{\partial f_i}{\partial x_{i+1}}(t, x) \ge 0$ only for $2 \le i \le n - 1$ (omitting $i = 1$ and $i = n$), and Equation (1.8) imposes $\frac{\partial f_i}{\partial x_{i+1}} \ge 0$ only for $2 \le i \le n - 1$ (omitting $i = 1$), whereas Section 5.1 (`main.tex` L1398, L1405, L1413, L1423) asserts $\frac{\partial g_1}{\partial y_2} \ge 0$ and $\Delta \frac{\partial g_n}{\partial y_1} \ge 0$ after diagonal sign conjugation $y_i = \mu_i x_i$.
- **Counterexample**: `Papers.arxiv_2401_08137.counterexample_omitted_superdiag_gauge` (`Counterexamples.lean`): on $\mathbb{R}^3$ with $\delta = (1, -1, 1)$ and $f(t, x) = A x$ for $A = \begin{pmatrix} 0 & 1 & 1 \\ -1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix}$, all conditions of (1.4) for $1 \le i \le 3$ (subdiagonal) and $2 \le i \le 2$ (superdiagonal, as well as $i = 3$) hold, yet the gauge-transformed field $g$ satisfies $\frac{\partial g_1}{\partial y_2} = \mu_1 \mu_2 A_{1,2} = -1 < 0$.
- **Formalization**: `Papers.arxiv_2401_08137.IsCyclicFeedbackField` and `Papers.arxiv_2401_08137.IsSimpleCyclicFeedbackField` (`CyclicVectorFields.lean`) impose $\delta_{\mathrm{next}(i)} \frac{\partial f_i}{\partial x_{\mathrm{next}(i)}}(t, x) \ge 0$ for all $i \in \mathrm{Fin}\,n$ (with cyclic wrap $x_{n+1} = x_1$), under which `Papers.arxiv_2401_08137.isSimpleCyclicFeedbackField_gaugeTransformField` (`GaugeTransform.lean`) holds unconditionally.

---

### 2. Second-countability in Lemma 2.1
- **Source location**: Section 2.1, Lemma 2.1 (`main.tex` L304–306).
- **Statement as printed**: For an arbitrary Baire topological space $X$ and homeomorphism $T : X \to X$, $T$ has a dense $\omega$-limit orbit ($\exists x \in X,\, \omega^T(x) = X$) if and only if $T^{-1}$ does (citing Mañé, Corollary I.11.5, where $X$ is a compact metric space).
- **Counterexample**: `Papers.arxiv_2401_08137.counterexample_inverse_omegaTransitive_baire` (`Counterexamples.lean`): constructs a non-second-countable Baire space $X$ ($\mathbb{Z} \sqcup \mathcal{P}(\mathbb{N})$, where nonempty open sets contain a forward ray $\{k \in \mathbb{Z} \mid k \ge M\}$ and all but countably many subsets of $\mathbb{N}$) and a self-homeomorphism $T : X \simeq_t X$ shifting $\mathbb{Z}$ by $+1$ and fixing $\mathcal{P}(\mathbb{N})$ pointwise; $T$ satisfies $\omega^T(\mathrm{inl}\,0) = X$, while $\omega^{T^{-1}}(x) \ne X$ for every $x \in X$.
- **Formalization**: `Papers.arxiv_2401_08137.isOmegaTransitive_symm_iff` (`InvariantEmbedding.lean`) proves the equivalence on every `[BaireSpace X] [SecondCountableTopology X]` (requiring no separation axioms), which applies directly to all compact pseudometric $\alpha$-limit sets in `Papers.arxiv_2401_08137.exists_discreteOmegaLimit_eq_alphaLimit` (`InvariantEmbedding.lean`) and Proposition 4.5 (`LimitSetConstancy.lean`).

---

### 3. Upper bound on asymptotic sign-variation constants in Corollary 3.2(v)
- **Source location**: Section 3, Corollary 3.2(v) (`main.tex` L421).
- **Statement as printed**: Asserts that for distinct bounded solutions $\phi_1, \phi_2$ of the negative cyclic feedback system, the asymptotic sign-variation constants $C_1, C_2$ satisfy $C_1, C_2 \in \{0, \dots, n - 1\}$.
- **Counterexample**: `Papers.arxiv_2401_08137.counterexample_cor3_2_constant_bound` (`Counterexamples.lean`): for $n = 3$ and $A = \begin{pmatrix} 1 & 0 & -1 \\ 1 & 1 & 0 \\ 0 & 1 & 1 \end{pmatrix}$, the constant bounded trajectories $\phi_1(t) \equiv (1, -1, 1)$ and $\phi_2(t) \equiv (0, 0, 0)$ solve the $1$-periodic negative cyclic feedback system $\dot{x} = A x$, yet $\phi_1(t) - \phi_2(t) \in \Lambda$ has $\sigma(\phi_1(t) - \phi_2(t)) = 3 = \widetilde{N}(3) > n - 1 = 2$ for all $t \in \mathbb{R}$ (and oddness of $\sigma$ on $\Lambda$ also excludes $0$).
- **Formalization**: `Papers.arxiv_2401_08137.cor3_2_nonlinear_system` and `Papers.arxiv_2401_08137.cor3_2_with` (`GlobalSignVariation.lean`) establish the sharp odd range $1 \le C_1 \le C_2 \le \widetilde{N}(n)$ (where $\widetilde{N}(n) = n$ for odd $n$ and $n - 1$ for even $n$) for $\Delta = -1$ and even range $0 \le C_1 \le C_2 \le n$ for $\Delta = 1$.

---

### 4. Stratum definition and $q \ge 1$ condition in Lemma 3.6
- **Source location**: Section 3, $N_{h, q}$ definition (`main.tex` L549–565) and Lemma 3.6 (`main.tex` L596–616).
- **Statement as printed**: Defines $N_{h, 0} = \operatorname{Int} m_h$, defines $N_{h, q} \subset m_h$ for $1 \le q \le \tilde{n} - h - 2$ via zero-block sign constraints on runs $x_i = \dots = x_{i+q} = 0$ rather than $\#\{i \mid x_i = 0\} = q$, and asserts in Lemma 3.6 (`main.tex` L597) that for any $q \in \{0, \dots, \tilde{n} - h - 1\}$ and $x, x' \in N_{h, q}$ with $|x - x'| \ll 1$, one has $I_x \cap I_{x'} \ne \varnothing$.
- **Counterexamples**:
  1. `Papers.arxiv_2401_08137.counterexample_lemma3_6_q_zero` (`Counterexamples.lean`): when $q = 0$, for $h = 1 \in \{1, 3, \dots, \tilde{n} - 2\} = \{1\}$ on $\mathbb{R}^3$, $x = (1, 1, 1) \in N_{1, 0} = \operatorname{Int} m_1$ has no zero coordinates, so $I_x = \varnothing$ and $I_x \cap I_{x'} = \varnothing$ for every $x'$.
  2. `Papers.arxiv_2401_08137.counterexample_lemma3_6_printedStratum_q_one` (`Counterexamples.lean`): even for $q = 1$, defining $N_{h, q}$ via the printed formula (`printedStratum` in `SignVariationStrata.lean`) rather than the zero-coordinate count $\#\{i \mid x_i = 0\} = q$ fails on $\mathbb{R}^6$: $x = (1, 0, 0, -1, -1, -1) \in N_{1, 1}^{\text{printed}}$ satisfies $\sigma_m(x) = 1$, $\sigma_M(x) = 3$, $\#\{i \mid x_i = 0\} = 2$, and $I_x = \{1\}$ (0-indexed), while for every $r > 0$, $x' = (1, -\min(r/2, 1/2), 0, -1, -1, -1) \in B(x, r) \cap N_{1, 1}^{\text{printed}}$ has $I_{x'} = \{2\}$, so $I_x \cap I_{x'} = \varnothing$.
- **Formalization**: `Papers.arxiv_2401_08137.activeZeroSet_inter_nonempty_on_zeroCountStratum` (`SignVariationStrata.lean`) proves local equality `activeZeroSet x' = activeZeroSet x` and nonempty intersection `(activeZeroSet x ∩ activeZeroSet x').Nonempty` on the zero-count stratum `zeroCountStratum h q` ($\sigma_m(x) = h$, $x \in \partial m_h$, and $\#\{i \mid x_i = 0\} = q$) for all $q \ge 1$.

---

### 5. Single-zero wrap sign and converse implication `(ii) ⇒ (i)` in Proposition 3.3
- **Source location**: Section 3, Proposition 3.3 (`main.tex` L436–448, single-zero characterization at L789, and converse proof `(ii) ⇒ (i)` at L840–866).
- **Statement as printed**:
  1. At `main.tex` L789, a vector $x$ with a single zero coordinate $x_i = 0$ is asserted to satisfy $x \notin \Lambda$ if and only if $x_{i-1} x_{i+1} > 0$ for all $1 \le i \le n$, omitting the negative feedback wrap sign at $i \in \{1, n\}$.
  2. Proposition 3.3 `(ii) ⇒ (i)` asserts for a single fixed continuous $2$-positive family $A(t)$ on $(a, b)$ that if every nontrivial solution $\varphi$ of $\dot{x} = A(t) x$ enters $\Lambda$ in a punctured neighborhood of every crossing outside $\Lambda$ with strictly decreasing $\sigma$ ($\sigma_m(x^0) = \sigma(\varphi(t_0 + \varepsilon)) < \sigma(\varphi(t_0 - \varepsilon)) = \sigma_M(x^0)$), then $\mathcal{G} = \{t \in (a, b) \mid \prod_{i=1}^n \tilde{a}_{i, i-1}(t) + \prod_{i=1}^n \tilde{a}_{i, i+1}(t) < 0\}$ (`main.tex` L842) is dense in $(a, b)$, claiming at L858–861 that if $\mathcal{G} \cap (\bar{a}, \bar{b}) = \varnothing$ then trajectories with $x_j = 0$ on $\mathcal{I}_{hk}$ remain zero there on $(\bar{a}, \bar{b})$.
- **Counterexamples**:
  1. `Papers.arxiv_2401_08137.counterexample_prop3_3_single_zero_wrap_sign` (`Counterexamples.lean`): on $\mathbb{R}^3$, $x = (0, 1, 1)$ has its sole zero at index $0$ with $x_2 x_1 = 1 > 0$, yet $x \in \Lambda$ with $\sigma_m(x) = \sigma_M(x) = \sigma(x) = 1$.
  2. `Papers.arxiv_2401_08137.counterexample_prop3_3_converse_literal` (`Counterexamples.lean`): on $\mathbb{R}^3$, the constant $2$-positive matrix $A = \begin{pmatrix} 0 & 0 & -1 \\ 0 & 0 & 1 \\ -1 & 1 & 0 \end{pmatrix}$ satisfies $\prod_i A_{i, i-1} + \prod_i A_{i, i+1} = 0$ identically ($\mathcal{G} = \varnothing$), pushes $x_0 = (0, 0, 1) \in \text{zeroCountStratum}(1, 2)$ immediately into $\mathcal{O} \subseteq \Lambda$ for all $t > 0$, and yet satisfies condition `(ii)` (finitely many crossings outside $\Lambda$ and strict $\sigma$-drop across every crossing) for every nontrivial solution on $(-1, 1)$.
- **Formalization**:
  1. `Papers.arxiv_2401_08137.single_zero_perturbation` (`SingleZeroPerturbation.lean`) includes the exact cyclic wrap sign factor $\delta_i \delta_{i+1}$ (and guards $n \ge 2$).
  2. `Papers.arxiv_2401_08137.prop3_3_converse` and `Papers.arxiv_2401_08137.prop3_3_converse_feedbackSign` (`MonotonicityConverse.lean`) prove for $3 \le n$ that local punctured $\Lambda$-entry with $\sigma_m / \sigma_M$ constancy implies non-strict `2`-positivity (`IsTwoPositiveWith` / `IsTwoPositiveMatrix`) at every $t \in (a, b)$ together with open dense irreducibility (`{t ∈ (a, b) | ∃ i ∈ S, ∃ j ∉ S, A t i j ≠ 0}` is open and dense in $(a, b)$ for every proper nonempty $S : \mathrm{Finset}\,(\mathrm{Fin}\,n)$).

---

### 6. Domain containment for global forward trapping in Section 5.2 (Theorem 5.1)
- **Source location**: Section 5.2, Theorem 5.1 (`main.tex` L1437–1448).
- **Statement as printed**: For an arbitrary nonempty open convex domain $\Omega \subseteq \mathbb{R}^n$ on which system (1.3)+(1.4) satisfies dissipative condition **(H)** with constant $C > 0$, asserts that for any $x \in \Omega$, the forward solution $\phi(t, x)$ enters $[-C, C]^n$ in finite time, remains there, and has $\omega^P(x)$ continuously embedded into a compact subset of $\mathbb{R}^2$.
- **Counterexample**: `Papers.arxiv_2401_08137.counterexample_thm5_1_unbalanced_domain` (`Counterexamples.lean`): on the open convex half-space $\Omega = \{x \in \mathbb{R}^3 \mid x_0 > -2\}$ (which contains the absorbing box $[-1, 1]^3$), the $1$-periodic negative cyclic feedback field $f(t, x) = (-3 x_0 - x_2,\, -3 x_1 + x_0,\, -3 x_2 + x_1)$ satisfies **(H)** on all of $\mathbb{R}^3$ with $C = 1$, yet the trajectory starting at $x_0 = (0, 0, 30) \in \Omega$ exits $\Omega$ in finite time $t \le 1/3$ before reaching $[-1, 1]^3$.
- **Formalization**: `Papers.arxiv_2401_08137.exists_global_sol_and_finite_time_entry_of_isDissipativeCyclic` (`DissipativeTrapping.lean`) and `Papers.arxiv_2401_08137.thm5_1_dissipative_embedding` (`DissipativeSystems.lean`) prove global forward existence, $L^\infty$-ball invariance, finite-time entry into $[-C, C]^n$, and planar dynamical embedding whenever the balanced $L^\infty$ box `Metric.closedBall 0 (max ‖x₀‖ C)` is contained in $\Omega$, and `Papers.arxiv_2401_08137.thm5_1_dissipative_embedding_univ` proves the unconditional global result on $\Omega = \mathbb{R}^n$.

---

### 7. Distinct-edge vanishing in the Section 5.3 tridiagonal reduction
- **Source location**: Section 5.3 (`main.tex` L1457–1461).
- **Statement as printed**: Asserts that if there exist $i, j \in \{1, \dots, n\}$ such that $a_{i-1, i}(t) \equiv a_{j, j+1}(t) \equiv 0$, then permuting $x_1, \dots, x_n$ and applying a diagonal sign transformation converts a $2$-cooperative system into a tridiagonal Metzler ($1$-cooperative) system.
- **Counterexample**: `Papers.arxiv_2401_08137.counterexample_tridiagonal_distinct_edges` (`Counterexamples.lean`): on $\mathbb{R}^4$, the $2$-cooperative matrix $A = \begin{pmatrix} 0 & 0 & 0 & -1 \\ 1 & 0 & 1 & 0 \\ 0 & 1 & 0 & 0 \\ -1 & 0 & 1 & 0 \end{pmatrix}$ satisfies $A_{0, 1} = 0$ and $A_{2, 3} = 0$ on two distinct cycle edges, yet all four undirected cycle edges carry a nonzero entry, so no coordinate permutation and nonzero diagonal scaling conjugates $A$ into a tridiagonal matrix.
- **Formalization**: `Papers.arxiv_2401_08137.tridiagonal_metzler_of_cut_cycle_edge` (`TridiagonalReduction.lean`) proves that vanishing of both directions $A_{k, \mathrm{next}(k)} = A_{\mathrm{next}(k), k} = 0$ of a single cycle edge $\{k, \mathrm{next}(k)\}$ conjugates any $2$-cooperative matrix via an explicit cyclic shift permutation and sign gauge into `IsTridiagonalMetzlerMatrix` (matching the Lotka-Volterra specialization $a_{1,4} = a_{4,1} = 0$ in `main.tex` L1476 and L1490, formalized in `BiologicalModels.lean`).

---

### 8. Linear-combination identity in Lemma 2.2
- **Source location**: Section 2.3, Lemma 2.2 (`main.tex` L327–342).
- **Statement as printed**: The second displayed equation of Lemma 2.2 (`main.tex` L336) prints $m_3 = l_1 n_1 + l_2 l_2 + n_3 - k_1 m_1 + k_2 m_2$ (with $l_2 l_2$ in place of $l_2 n_2$ and $+ k_2 m_2$ in place of $- k_2 m_2$ relative to Tereščák 1994, Lemma 3.4, and the downstream Section 4 argument at `main.tex` L1205–1282).
- **Formalization**: Both Tereščák's intended identity (`Papers.arxiv_2401_08137.exist_k`, with $l_2 n_2$ and $- k_2 m_2$) and the verbatim printed identity (`Papers.arxiv_2401_08137.exist_k_literal`, with $l_2^2$ and $+ k_2 m_2$) are unconditionally true for arbitrary infinite subsets $M, N \subseteq \mathbb{N}$ and are proved in `Papers/arxiv_2401_08137/NaturalSubsets.lean`.

## Source & Attribution

- **Title**: *Dynamics of a class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and embedding property of limit sets*
- **Author(s)**: Mengmeng Gao, Dun Zhou
- **Copyright**: Copyright © 2025 Mengmeng Gao, Dun Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08137 (`arXiv:2401.08137v1`); DOI: https://doi.org/10.1016/j.jde.2025.01.004; Journal of Differential Equations
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every numbered definition, lemma, proposition, theorem, corollary, and biological/model application in `main.tex` (`arXiv:2401.08137v1`, up to `\end{document}`) is formalized inside `namespace Papers.arxiv_2401_08137` on shared canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`PaperLib.Dynamics.Topological.Embedding`, `PaperLib.Analysis.ODE.CyclicPartition`, `PaperLib.Analysis.ODE.ParametricLinear`, `PaperLib.Analysis.ODE.PeriodicPoincare`, `TauCeti.Analysis.ODE.Gronwall.Interior`).

Source discrepancies found during formalization are documented in `## Formalization Notes`, disproved on genuine mathematical carriers in `Papers/arxiv_2401_08137/Counterexamples.lean`, and paired with sharp amended statements throughout the modules below. All modules depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map & Source Correspondence

| Module | Source Location (`main.tex`) | Key Formalized Contents |
|:--- |:--- |:--- |
| `DiscreteOrbits.lean` | Sec. 2.1 (`L255–286`) | Continuous `ℤ`-actions (`vaddHomeomorph`, `homeomorphIntAction`), `fullOrbit`, `backwardOrbit`, `alphaLimit`, sequential characterizations, compactness, invariance, attraction |
| `InvariantEmbedding.lean` | Sec. 2.1 (`L287–311`, Def. 2.4, Def. 2.5, Lem. 2.1) | `invariantSetHomeomorph`, `compactInjOnHomeomorph`, `inducedImageHomeomorph`, `dynamicalEmbedsIn_of_injOn_compact_invariant`, `IsOmegaTransitive`, amended Lemma 2.1 (`isOmegaTransitive_symm_iff` on second-countable Baire spaces), `exists_discreteOmegaLimit_eq_alphaLimit` |
| `CyclicSignHelpers.lean` | Sec. 1–3 (`Fin n` cyclic indexing) | `finLast`, `cyclicAdd`, `feedbackSign`, `tildeN`, `reversePerm`, cyclic symmetry helpers |
| `TwoPositiveMatrices.lean` | Sec. 2.2 & Sec. 3 (`L313–326`, `L347–365`, `L568–575`) | `IsKPositiveMatrix`, `IsTwoPositiveMatrix`, `IsStrictPrevTwoPositiveMatrix`, `IsStrictNextTwoPositiveMatrix`, `IsStronglyTwoPositiveMatrix`, `strictPrevPerturb` |
| `NaturalSubsets.lean` | Sec. 2.3 (`L327–342`, Lem. 2.2) | `exist_k`, `exist_k_literal`, even/odd witness |
| `SignVariation.lean` | Sec. 3 (`L345–391`, Def. 3.1) | `nonZeroSet`, `lambdaSet`, `perturbToO`, `sigma`, openness and density of `lambdaSet`, local constancy, oddness, `1 ≤ sigma x ≤ tildeN n` |
| `ExtremalSignVariation.lean` | Sec. 3 (`L392–400`, Def. 3.2) | `PreservesNonzeroSigns`, `sigmaMin`, `sigmaMax`, `mem_lambdaSet_iff_sigmaMin_eq_sigmaMax`, `sigmaMin_le_sigmaMin_of_mem_ball`, semicontinuity |
| `SingleZeroPerturbation.lean` | Sec. 3 (Prop. 3.3 proof, `L785–809`) | Repaired single-zero perturbation formula `single_zero_perturbation` with exact cyclic wrap signs (`n ≥ 2`) |
| `SignVariationStrata.lean` | Sec. 3 (Lem. 3.4–3.6, `L478–616`) | `minStratum`, `maxStratum`, `boundaryStratum`, `upperOpenSet`, `isOpen_upperOpenSet`, `frontier_minStratum_locally_subset_boundaryStratum`, `zeroCount`, `zeroCountStratum`, `activeZeroSet`, `printedStratum`, amended Lemma 3.6 (`activeZeroSet_inter_nonempty_on_zeroCountStratum`) |
| `GeneralizedSignStrata.lean` | Sec. 3 & 5.1 (signed strata) | Sign-parameterized `IsTwoPositiveWith`, `IsStronglyTwoPositiveWith`, `lambdaSetWith`, `sigmaWith`, `sigmaMinWith`, `sigmaMaxWith`, `activeZeroSetWith` |
| `LinearPropagatorSymmetries.lean` | Sec. 3 (`TauCeti.linearPropagator` bridge) | `linearPropagatorSol`, existence/uniqueness, time-reversal and spatial-reversal symmetries |
| `LinearODESolutions.lean` | Sec. 3 (`L620–781`) | Local punctured `lambdaSetWith` entry and `sigmaMinWith`/`sigmaMaxWith` drop for strongly 2-positive linear ODEs |
| `LinearMonotonicity.lean` | Sec. 3 (Prop. 3.3, `(i) ⇒ (ii)`) | `prop3_3_forward_Ioo`, `prop3_3_forward`, `locally_constant_sigmaWith_Ioo`, `ne_zero_on_Ioo_of_linearODE` |
| `MonotonicityConverse.lean` | Sec. 3 (Prop. 3.3, `(ii) ⇒ (i)`) | `prop3_3_converse`, `prop3_3_converse_feedbackSign` (`IsTwoPositiveWith` everywhere plus open dense irreducibility on `(a, b)` for `3 ≤ n`) |
| `CyclicVectorFields.lean` | Sec. 1 (Eqs. `(1.3)`–`(1.8)`) | `partialDeriv`, `jacobianMatrix`, `IsCyclicFeedbackField`, `simpleSign`, `IsSimpleCyclicFeedbackField` |
| `GaugeTransform.lean` | Sec. 5.1 | `feedbackProduct`, `gaugeWeight`, `gaugeLinearEquiv`, `gaugeTransformField`, `isSimpleCyclicFeedbackField_gaugeTransformField`, `hasDerivAt_gaugeTransform_iff` |
| `MeanValueLinearization.lean` | Sec. 3 (difference ODE) | `avgJacobian`, `continuous_avgJacobian`, `hasDerivAt_sub_eq_avgJacobian_mulVec`, strict-subdiagonal 2-positivity |
| `GlobalSignVariation.lean` | Sec. 3 (Thm. 3.1, Cor. 3.2) | `even_sigmaWith_of_simpleSign_one`, `thm3_1_with`, `thm3_1_linear_system`, `cor3_2_with`, `cor3_2_nonlinear_system`, joint `Fin 4` witness |
| `NonautPeriodicFlow.lean` | Sec. 4 & 5 (`cutoffField`, Poincaré flow) | `cutoffWeight`, `cutoffField`, `exists_lipschitzWith_cutoffField`, `nonautFlow`, `poincareHomeomorph`, `omega_limit_global_sol_of_compact_forwardOrbit`, `eventually_nonautFlow_mem_open_of_mem_omegaLimit` |
| `LimitSetOrbitClosure.lean` | Sec. 4 (Prop. 4.3, Prop. 4.4, Lem. 4.6) | `sigmaMinWith_sub_antitoneOn_Ioo`, `cor3_2_forward_Ioi`, `prop4_3_orbitClosure_with`, `prop4_3_orbitClosure`, `prop4_4_nonAlphaRecurrent_with`, `prop4_4_nonAlphaRecurrent`, `lemma4_6_large_xy_with`, `lemma4_6_large_xy` |
| `LimitSetConstancy.lean` | Sec. 4 (Prop. 4.5, Thm. 4.1) | `prop4_5_alphaRecurrent_with`, `prop4_5_alphaRecurrent`, `thm4_1_limitSet_constancy_with`, `thm4_1_limitSet_constancy`, `thm4_1_limitSet_constancy_intrinsic`, `Fin 4` oscillatory witness |
| `PlanarProjection.lean` | Sec. 4.2 (Rem. 4.1 & planar `ℤ`-dynamics) | `firstTwoProj`, `firstTwoProjCLM`, `lipschitzWith_one_firstTwoProj`, `lipschitzWith_one_firstTwoProjEuclidean`, `injOn_firstTwoProj_of_sub_mem_lambdaSetWith`, `planarSubsetHomeomorph`, `planarInducedHomeomorph`, `planar_int_dynamical_system`, `exists_continuous_dynamicalEmbedsIn_plane` |
| `LimitSetEmbedding.lean` | Sec. 4.2 (Thm. 4.2) | `omegaLimit_sub_mem_lambdaSet`, `thm4_2_limitSet_embedding_with`, `thm4_2_limitSet_embedding`, `omegaLimit_euclidean_planarHomeomorph_with`, `thm4_2_limitSet_embedding_intrinsic`, `thm4_2_limitSet_embedding_of_isBounded`, `exists_fin4_periodic_limitSet_embedding_witness` |
| `DissipativeTrapping.lean` | Sec. 5.2 (`(H)`, trapping) | `IsDissipativeCyclic`, `isDissipativeCyclic_gaugeTransformField_iff`, `exists_neg_margin_of_isDissipativeCyclic`, `exists_global_sol_and_finite_time_entry_of_isDissipativeCyclic`, `exists_global_sol_and_finite_time_entry_of_isDissipativeCyclic_univ` |
| `DissipativeSystems.lean` | Sec. 5.2 (Thm. 5.1) | `omegaLimit_subset_closedBall_of_finite_time_entry`, `gauge_limitSet_constancy_intrinsic`, `thm5_1_dissipative_embedding`, `thm5_1_dissipative_embedding_univ`, non-reduced `Fin 4` witnesses |
| `TridiagonalReduction.lean` | Sec. 5.3 | `IsTwoCooperativeMatrix`, `IsTridiagonalMetzlerMatrix`, `cutEdgePerm`, `cutEdgeSign`, `tridiagonal_metzler_of_cut_cycle_edge` |
| `BiologicalModels.lean` | Sec. 1 (`L165–176`) & Sec. 5.3 (Eqs. `(5.3)`, `(5.4)`) | `antitheticField`, `isSimpleCyclicFeedbackField_antitheticField`, `lotkaVolterraField`, all 3 Lotka–Volterra coupling regimes (`a₁₄ > 0`, `a₁₄ = 0`, `a₁₄ < 0`), nonautonomous `T`-periodic Lotka–Volterra |
| `Counterexamples.lean` | Sec. 1, 2.1, 3, 5.1–5.3 formalization notes | Genuine-carrier compiling counterexamples for the formalization notes |
