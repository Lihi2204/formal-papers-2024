# First and Second-Order Cucker–Smale Models with Non-Universal Interaction, Time Delay, and Communication Failures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of:

- **Title**: *First and second-order Cucker-Smale models with non-universal interaction, time delay and communication failures*
- **Authors**: Chiara Cicolani, Elisa Continelli, Cristina Pignotti
- **Source**: `arXiv:2407.06647v1` (2024-07-09; `main.tex`, also published as DOI `10.1007/s10884-025-10452-4`)

## Formalization Notes

Source: C. Cicolani, E. Continelli, C. Pignotti, *First and second-order Cucker-Smale models with non-universal interaction, time delay and communication failures* (`arXiv:2407.06647`, 2024-07-09; `main.tex`).

None of the items below invalidate the main theorem conclusions (`Theorem \ref{consgenonoff}` and `Theorem \ref{uf}`); each occurs in an intermediate proof step and admits a direct repair without strengthening any hypotheses of the paper. Every discrepancy is accompanied by a compiling Carathéodory counterexample satisfying all standing and local assumptions of the paper and a proof of the sharp amended bound in [`ErrataWitnesses.lean`](Papers/arxiv_2407_06647/ErrataWitnesses.lean).

### 1. First-Order Lower Bound `\eqref{Rinequalityonoff}` and Maximizer Selection (Section 2.2)

- **Source location**: `main.tex`, Proof of Proposition `\ref{lemma 3onoff}`, lines 405–408 (`arXiv:2407.06647`).
- **Note**:
  1. Line 405 writes $\tilde{M}_0^v = \langle x_R(\gamma(T+\tau)-\tau), v \rangle$, whereas Definition `\ref{quantonoff}` (line 182) defines $\tilde{M}_0^v := \max_{j=1,\dots,N} \langle x_j(0), v \rangle$ at $t = 0$.
  2. Equation `\eqref{Rinequalityonoff}` (lines 406–408) writes
     $$\langle x_R(t), v \rangle \geq m_0^v\bigl(1 + e^{-K(\gamma(T+\tau)+\tau)}(\tilde{M}_0^v - m_0^v)\bigr)$$
     for all $t \in [0, \gamma(T+\tau)+\tau]$, multiplying the entire parenthesized expression by $m_0^v$ instead of adding $m_0^v$ to the exponential term. Whenever $m_0^v > 1$ and $\tilde{M}_0^v - m_0^v$ is not tiny, the written right-hand side exceeds $\tilde{M}_0^v$ (and even $M_0^v$).
- **Counterexample (`fo_Rinequality_erratum_witness`)**: On the 3-vertex bidirectional path `soWitnessDigraph` ($0 \leftrightarrow 1 \leftrightarrow 2$, loopless, strongly connected, $\gamma = 2$) with $\alpha_{ij}(t) = \frac{1 + \cos(8\pi t)}{2}$ ($T = \frac{1}{4}$, $\tilde\alpha = \frac{1}{8}$), $\psi \equiv 1$ ($K = 1$, satisfying $\tilde\alpha K = \frac{1}{8} \le 1$), and $\tau_{ij} \equiv \frac{1}{8}$ ($L = \gamma(T+\tau)+\tau = \frac{7}{8}$), the shifted trajectory `foErratumTraj` defined by $x_0(t) = (100 + p(t)) e_0$, $x_1(t) = 100 e_0$, $x_2(t) = (100 - p(t)) e_0$ with $p(t) = \exp(-t/4 - \sin(8\pi t)/(32\pi))$ is a genuine smooth Carathéodory solution to `\eqref{onoff}` (`foErratum_sol`). For $v = e_0$, $\tilde{M}_0^{e_0} = 101$ is attained uniquely at $R = 0$ at $t = 0$, whereas $\langle x_j(\frac{3}{4}), e_0 \rangle < 101$ for all $j$ (counterexample to line 405 at $t = \gamma(T+\tau)-\tau = \frac{3}{4}$), and $m_0^{e_0} \in [98, 99]$ yields
  $$m_0^{e_0}\bigl(1 + e^{-7/8}(\tilde{M}_0^{e_0} - m_0^{e_0})\bigr) > 98\left(1 + \frac{2}{3}\right) > 163 > 102 \ge \langle x_0(t), e_0 \rangle$$
  for every $t \in [0, \frac{7}{8}]$.
- **Amended statement (`fo_Rinequality_repaired`)**: Selecting $R$ with $\langle x_R(0), v \rangle = \tilde{M}_0^v$, the additive Grönwall estimate
  $$\langle x_R(t), v \rangle \geq m_0^v + e^{-K(\gamma(T+\tau)+\tau)}(\tilde{M}_0^v - m_0^v)$$
  holds for all $t \in [0, \gamma(T+\tau)+\tau]$, matching line 410 and Proposition `\ref{lemma 3onoff}` (`\eqref{Bonoff}`).

### 2. Comparison Between `\tilde\Gamma_{n+1}` and `\Gamma_{n+1}` (Section 3)

- **Source location**: `main.tex`, Proof of Theorem `\ref{uf}`, lines 801–802 (`arXiv:2407.06647`).
- **Note**: Defining $\tilde{\Gamma}_{n+1} := \frac{\Gamma_{n+1}}{\gamma(T+\tau)+\tau}$, line 802 asserts that $\tilde{\Gamma}_{n+1} < \Gamma_{n+1}$ for all $n \in \mathbb{N}_0$. Because $\Gamma_{n+1} > 0$, this inequality holds only when $\gamma(T+\tau)+\tau > 1$, and reverses whenever $\gamma(T+\tau)+\tau < 1$ (and becomes equality when $\gamma(T+\tau)+\tau = 1$).
- **Counterexample (`so_gammaTilde_erratum_witness`)**: Along the non-universal 3-vertex path second-order Carathéodory solution `(soWitnessPos, soWitnessVel)` on `soWitnessDigraph` with $\gamma = 2$, $T = \frac{1}{4}$, and $\tau = \frac{1}{8}$ (satisfying every hypothesis of Theorem `\ref{uf}`), the period length is $L = \gamma(T+\tau)+\tau = \frac{7}{8} < 1$, so $\Gamma_{n+1} < \tilde{\Gamma}_{n+1}$ for every $n \in \mathbb{N}_0$.
- **Amended statement (`so_gammaTilde_repaired`)**: The subsequent construction and monotonicity of $\mathcal{E}$ require only $0 < \tilde{\Gamma}_{n+1}(\gamma(T+\tau)+\tau) = \Gamma_{n+1} < 1$, which holds unconditionally for all $T > 0$ and $\tau > 0$ (`soShrinkage_mem_Ioo`).

### 3. Energy Equality Claim in the Induction for `\eqref{boundIn}` (Section 3)

- **Source location**: `main.tex`, Proof of Theorem `\ref{uf}`, line 813 (`arXiv:2407.06647`).
- **Note**: Line 813 writes
  $$\mathcal{E}(n(\gamma(T+\tau)+\tau))(1 - \tilde\Gamma_{n+1}(\gamma(T+\tau)+\tau)) = (1 - \Gamma_{n+1}) F_n,$$
  implicitly replacing $\mathcal{E}(n(\gamma(T+\tau)+\tau))$ by $F_n$. While $\mathcal{E}(L) = F_0$, at $n = 1$ one has $\mathcal{E}(L) = F_0 > (1 - \Gamma_1) F_0 \ge F_1$ whenever $F_0 > 0$, so equality fails.
- **Counterexample (`so_energy_equality_erratum_witness`)**: Along the second-order Carathéodory solution `(soWitnessPos, soWitnessVel)` (`soWitness_sol`), $F_0 > 0$ and $\Gamma_1, \Gamma_2 \in (0, 1)$, so $F_1 < F_0 = \mathcal{E}(L)$ and $(1 - \Gamma_2) F_1 \ne \mathcal{E}(L)(1 - \tilde{\Gamma}_2 L)$.
- **Amended statement (`so_energy_inequality_repaired`)**: Replacing the middle equality by the induction inequality $\mathcal{E}(n L) \ge F_n$ (`soVelPeriodDiam_le_soEnergyNode`), one obtains $\mathcal{E}(n L)(1 - \tilde{\Gamma}_{n+1} L) \ge (1 - \Gamma_{n+1}) F_n \ge F_{n+1}$ for all $n \ge 1$, completing the induction for `\eqref{boundIn}` and Theorem `\ref{uf}`.

## Source & Attribution

- **Title**: *First and second-order Cucker-Smale models with non-universal interaction, time delay and communication failures*
- **Author(s)**: Chiara Cicolani, Elisa Continelli, Cristina Pignotti
- **Copyright**: Copyright © 2024 Chiara Cicolani, Elisa Continelli, Cristina Pignotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06647 (`arXiv:2407.06647`); DOI: https://doi.org/10.1007/s10884-025-10452-4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable definitions, auxiliary lemmas, propositions, and main exponential alignment theorems in Sections 2 and 3 of `main.tex` are proved for Carathéodory / a.e.-differentiable solutions on finite strongly connected loopless digraphs (`N ≥ 2`), including the nonincreasing universal-interaction remark in Section 3.
- **Modeling conventions & slight generalizations**:
  - Solutions on `[-τ, ∞)` are characterized by `IsFirstOrderSolution` and `IsSecondOrderSolution` (continuity on `[-τ, ∞)`, local absolute continuity on `[0, b]`, matching initial history on `[-τ, 0]`, and `HasDerivAt` a.e. on `(0, ∞)`). As in the paper, global well-posedness/existence for arbitrary initial histories is assumed when considering an arbitrary solution, and explicit global non-universal solutions are constructed and verified in `fo_cycleFinThree_consensus_witness` and `so_pathFinThree_flocking_witness`.
  - Continuity of the time delays `τᵢⱼ` is not required by any of the a priori bounds, contraction steps, or exponential alignment proofs and is omitted from those theorem hypotheses (strictly generalizing the paper statements, while keeping `τᵢⱼ` constant/continuous in the explicit witnesses).
  - Similarly, the optional normalization `\tilde\alpha K ≤ 1` in `(PE)` is not needed to conclude `\Gamma \in (0, 1)` (`stepShrinkage_gamma_mem_Ioo` proves `< 1` unconditionally via `e^{-u} u ≤ 1`), while the explicit witnesses satisfy `\tilde\alpha K ≤ 1`.
  - In Section 3, the manuscript writes `K` instead of `\tilde{K} := ‖\tilde\psi‖_∞` in `\eqref{Gammacs}`, `\eqref{Gammancs}`, and `C^*`; the second-order modules consistently use `\tilde{K} = influenceSup ψtilde`.
  - The closing remark of Section 2.2 cites `[ContPi]` (Continelli–Pignotti 2024) for `N`-independent decay constants in the universal symmetric regime without proof in this manuscript and is therefore outside the paper's proved results.
  - Three proof-step discrepancies in `main.tex` are documented with compiling Carathéodory counterexamples and sharp amended bounds in `## Formalization Notes` and [`ErrataWitnesses.lean`](Papers/arxiv_2407_06647/ErrataWitnesses.lean); all main theorem statements hold under the paper's exact hypotheses.

## Module Structure

| Module | Contents | Source correspondence |
|:--- |:--- |:--- |
| [`Papers/arxiv_2407_06647.lean`](Papers/arxiv_2407_06647/) | Public umbrella re-exporting all modules | Sections 1–3 (`arXiv:2407.06647`) |
| [`Models.lean`](Papers/arxiv_2407_06647/Models.lean) | Digraph indicators, `(PE)`, influence extrema, Carathéodory ODEs, AC Grönwall, path-contraction engine | `\eqref{chiij}`, `\eqref{gamma}`, `\eqref{PE}`, `\eqref{onoff}`, `\eqref{csp}`, `Propositions \ref{lemma 3onoff}, \ref{lemma 3cs}` |
| [`FirstOrderBounds.lean`](Papers/arxiv_2407_06647/FirstOrderBounds.lean) | Initial norm/influence bounds, period directional extrema, period diameters `Dₙ`, invariant bounds | `\eqref{M0}`, `\eqref{psi0}`, `Def. \ref{quantonoff}`, `Lemmas \ref{L1}, \ref{L1onoff}`, `Def. \ref{Dn}`, `Lemmas \ref{lemmadiamonoff}, \ref{L3onoff}`, `Remark \ref{R1onoff}` |
| [`FirstOrderConsensus.lean`](Papers/arxiv_2407_06647/FirstOrderConsensus.lean) | Consensus predicate, first-order contraction & exponential consensus, 3-cycle witness | `Def. \ref{consensus}`, `Props. \ref{lemma 3onoff}, \ref{lemma3'onoff}`, `Theorem \ref{consgenonoff}` |
| [`SecondOrderBounds.lean`](Papers/arxiv_2407_06647/SecondOrderBounds.lean) | Initial velocity/position bounds, velocity period diameters `Fₙ`, delayed distance estimate | `\eqref{C0}`, `\eqref{MX}`, `Def. \ref{quantcs}`, `Lemma \ref{L1cs}`, `Def. \ref{Dncs}`, `Lemmas \ref{lemmadiamcs}, \ref{L3cs}`, `\eqref{dist}` |
| [`SecondOrderContraction.lean`](Papers/arxiv_2407_06647/SecondOrderContraction.lean) | Asymptotic flocking predicate, `\tilde\phi`, `C^*`, `\Gamma_n`, directional velocity contraction | `Def. \ref{unflock}`, `\eqref{weightlowerbound}`, `Props. \ref{lemma 3cs}, \ref{lemma3'cs}`, `\eqref{claim1}`, `\eqref{F_n}`, `\eqref{gammaneq}` |
| [`SecondOrderFlocking.lean`](Papers/arxiv_2407_06647/SecondOrderFlocking.lean) | Energy `\mathcal{E}`, Lyapunov functional `\mathcal{W}`, spatial boundedness, exponential flocking, `P₃` witness | `\mathcal{E}`, `\mathcal{W}`, `\eqref{boundIn}`, `\eqref{2tau1}`, `\eqref{firstcond}`, `Theorem \ref{uf}`, universal antitone remark |
| [`ErrataWitnesses.lean`](Papers/arxiv_2407_06647/ErrataWitnesses.lean) | Carathéodory counterexamples and amended inequalities for source proof-step discrepancies | Proof of `Prop. \ref{lemma 3onoff}` (`\eqref{Rinequalityonoff}`), proof of `Theorem \ref{uf}` |
