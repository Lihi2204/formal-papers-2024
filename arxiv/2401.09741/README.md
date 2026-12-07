# Formalization of `arXiv:2401.09741v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhongxuan Yang and Xiaojun Huang, *"A note on weak mean equicontinuity and strong mean sensitivity"* (`arXiv:2401.09741v2`, 2024-01-18).

## Formalization Notes

Recorded discrepancies between compiled statements/steps in Zhongxuan Yang and Xiaojun Huang, *"A note on weak mean equicontinuity and strong mean sensitivity"* (`arXiv:2401.09741v2`, `main.tex`), and what holds under the paper's standing assumptions. Each entry references a compiling counterexample on genuine dynamical carriers in this formalization alongside the amended theorem.

### 1. Lemma 2.1(2): Typographical Denominator $\frac{1}{n-m}$ (`main.tex:200`)

- **Compiled claim**: Lemma 2.1(2) (`main.tex:200`) writes
  $$\inf_{\sigma \in S_n} \frac{1}{n - m} \sum_{k=0}^{n-1} d(T^k x, T^{\sigma(k)} z) \le \inf_{\sigma \in S_n} \frac{1}{n} \sum_{k=0}^{n-1} d(T^k x, T^{\sigma(k)} y) + \inf_{\sigma \in S_n} \frac{1}{n} \sum_{k=0}^{n-1} d(T^k y, T^{\sigma(k)} z),$$
  with an undefined parameter $m$ in the left-hand denominator instead of $\frac{1}{n}$.
- **Counterexample**: `Papers.arxiv_2401_09741.lemma2_1_part2_counterexample` in [WeakMeanMetric.lean](Papers/arxiv_2401_09741/WeakMeanMetric.lean) exhibits the failure on the discrete two-point space `Bool` under `id` with $n = 2$, $m = 1$, $x = y = \mathrm{false}$, $z = \mathrm{true}$ (giving LHS $2 > 1 = 0 + 1$ RHS).
- **Formalization**: `weakMeanStepZero_triangle` in [WeakMeanMetric.lean](Papers/arxiv_2401_09741/WeakMeanMetric.lean) proves the intended $\frac{1}{n}$ triangle inequality.

### 2. Point-Transitivity vs. Topological Transitivity and Residuality (`main.tex:245, 523, 545, 1282, 1532, 1550`)

- **Compiled claims**:
  - Section 3 (`main.tex:245`) defines $(X, T)$ to be *transitive* when some point has dense forward orbit (`Dynamics.IsPointTransitive T`), and claims that $\mathrm{Trans}(X, T)$ is a dense $G_\delta$ set.
  - Under this convention (and with transitivity omitted altogether in Proposition 4.4(2)), the paper states:
    - Proposition 4.2(1) (`main.tex:523`): $\mathscr{E} = \emptyset$ or $\mathscr{E}$ is residual;
    - Proposition 4.4(2) (`main.tex:545`): $\mathscr{E}^* = \emptyset$ or $\mathscr{E}^*$ is residual (unconditionally);
    - Proposition 7.2(2) (`main.tex:1282`): $D_{\overline{F}} = \emptyset$ or $D_{\overline{F}}$ is residual;
    - Theorem 8.9(1) (`main.tex:1532`): transitive $(X, T)$ is $f$-almost weakly mean equicontinuous ($E^f$ residual) or $f$-strong mean sensitive;
    - Theorem 8.10(1) (`main.tex:1550`): transitive $(X, T)$ is $f$-almost weakly equicontinuous in the mean ($E^{f,*}$ residual) or $f$-strong sensitive in the mean.
- **Mathematical gap**: On a compact metric space, a continuous point-transitive map is either topologically transitive or has an isolated, non-returning transitive point (`{x₀}` open, as formalized in `isTopologicallyTransitive_or_isolated_transitivePoint`). In the isolated case, $\mathrm{Trans}(X, T) = \{x_0\}$ is not dense, and an isolated point $\{x_0\}$ can be a singleton equicontinuity locus (`= {x₀}` nonempty yet non-residual) while blocking sensitivity on the open neighborhood `{x₀}`.
- **Counterexamples**:
  - `main_tex_245_bool_counterexample` in [AlmostWeakMeanEquicontinuity.lean](Papers/arxiv_2401_09741/AlmostWeakMeanEquicontinuity.lean): on discrete `Bool`, `T _ := true` satisfies `Dynamics.IsPointTransitive T` (with `false ∈ Trans(Bool, T)`), yet `Trans(Bool, T) = {false}` is not dense and `¬ Dynamics.IsTopologicallyTransitive T`.
  - `prop4_4_part2_counterexample` in [AlmostWeakMeanEquicontinuity.lean](Papers/arxiv_2401_09741/AlmostWeakMeanEquicontinuity.lean): on `Option (ℕ → Bool)` with `{none}` isolated at distance `1` (`none ↦ none` and the full $2$-shift on `some`), $\mathscr{E}^* = \{\mathrm{none}\} \neq \emptyset$ is not residual.
  - Under `optionPiBoolPtShift` on the same compact metric space (`none ↦ some x₀` for a transitive point `x₀` of the $2$-shift, so `(Option (ℕ → Bool), optionPiBoolPtShift)` is continuous and `Dynamics.IsPointTransitive`):
    - `prop4_2_part1_counterexample` ([AlmostWeakMeanEquicontinuity.lean](Papers/arxiv_2401_09741/AlmostWeakMeanEquicontinuity.lean)): $\mathscr{E} = \{\mathrm{none}\} \neq \emptyset$ is not residual;
    - `prop4_4_part2_pointTransitive_counterexample` ([AlmostWeakMeanEquicontinuity.lean](Papers/arxiv_2401_09741/AlmostWeakMeanEquicontinuity.lean)): $\mathscr{E}^* = \{\mathrm{none}\} \neq \emptyset$ is not residual;
    - `prop7_2_part2_counterexample` ([DensityEquicontinuity.lean](Papers/arxiv_2401_09741/DensityEquicontinuity.lean)): $D_{\overline{F}} = \{\mathrm{none}\} \neq \emptyset$ is not residual;
    - `thm8_9_part1_counterexample` and `thm8_10_part1_counterexample` ([FunctionEquicontinuity.lean](Papers/arxiv_2401_09741/FunctionEquicontinuity.lean)): with the continuous observable `none ↦ 0`, `some s ↦ if s 0 then 1 else 0`, both $E^f = \{\mathrm{none}\}$ and $E^{f,*} = \{\mathrm{none}\}$ are non-residual while open `{none}` prevents both $f$-strong mean sensitivity and $f$-strong sensitivity in the mean.
- **Repairs**:
  - Adding `Dynamics.IsTopologicallyTransitive T` makes all six claims true, proved in `IsTopologicallyTransitive.residual_isTransitivePoint`, `weakMeanEquicontinuousSet_eq_empty_or_residual`, `weakEquicontinuousInMeanSet_eq_empty_or_residual`, `weakDensityEquicontinuousSet_eq_empty_or_residual`, `isFuncAlmostWeaklyMeanEquicontinuous_or_isFuncStrongMeanSensitive`, and `isFuncAlmostWeaklyEquicontinuousInMean_or_isFuncStrongSensitiveInMean`.
  - Meanwhile, all claims that genuinely hold under point-transitivity (`Prop 4.2(1)` pt 2, `Prop 4.4(2)` pt 2, `Thm 4.8`, `Thms 5.5, 5.7, 5.14`, `Prop 5.15`, `Prop 7.5(1)`, `Appendix Thms 4, 5, 7`, and unconditional `Appendix Thm 6`) are proved directly under `Dynamics.IsPointTransitive T`.

### 3. Sections 6–7: Sensitive Tuple Equivalences and Factor Lifts (`main.tex:912, 975, 1013, 1063, 1184, 1319`)

- **Compiled claims**: Under compact metric (and, where stated, transitive) hypotheses:
  - Theorem 6.3 (`main.tex:912`, forward): strong mean sensitivity $\implies MS_{\overline{F}}(X, T) \neq \emptyset$.
  - Theorem 6.5 (`main.tex:975`, forward): strong sensitivity in the mean $\implies SM_{\overline{F}}(X, T) \neq \emptyset$.
  - Theorem 6.10 (`main.tex:1013`, forward): weak $\overline{F}$-sensitivity in the mean $\implies WSM_{\overline{F}}(X, T) \neq \emptyset$.
  - Corollary 6.11 (`main.tex:1063`, backward): $WSM_{\overline{F}}(X, T) = \emptyset \implies$ $(X, T)$ is weakly mean equicontinuous.
  - Theorem 6.16(2) (`main.tex:1184`): if $\pi : (X, T) \to (Y, S)$ is a factor map and $WSM_{\overline{F}}(Y, S) \neq \emptyset$, then $WSM_{\overline{F}}(X, T) \neq \emptyset$ and some $(x_1, x_2) \in WSM_{\overline{F}}(X, T)$ projects into $WSM_{\overline{F}}(Y, S)$.
  - Proposition 7.6 (`main.tex:1319`, forward): density $\overline{F}$-sensitivity $\implies DS_{\overline{F}}(X, T) \neq \emptyset$.
- **Mathematical gap**: The proofs at `main.tex:941, 1040, 1205, 1339` assume that covering a compact subset $X_\delta \subset X \times X$ by finitely many sets $A_1, \dots, A_{N_1}$ distributes a positive lower bound across $\inf_{\sigma \in S_n}$. However, for a single permutation $\sigma$, hits may occur in different $A_j$ along the orbit, and $\inf_{\sigma \in S_n}$ over a union need not lower-bound $\max_j \inf_{\sigma \in S_n}$ on the pieces.
- **Counterexamples**: Constructed on the compact, nonempty, continuous, topologically transitive product $X_3 = \mathbb{Z}/3\mathbb{Z} \times \{0, 1\}^{\mathbb{N}}$ with $T_3(k, s) = (k + 1, n \mapsto s(n+1))$ in [DensityEquicontinuity.lean](Papers/arxiv_2401_09741/DensityEquicontinuity.lean):
  - `thm6_3_forward_counterexample` (`IsStrongMeanSensitive T_3` yet `fMeanSensitiveTuples T_3 = ∅`),
  - `thm6_5_forward_counterexample` (`IsStrongSensitiveInMean T_3` yet `fSensitiveInMeanTuples T_3 = ∅`),
  - `thm6_10_forward_counterexample` (`IsWeaklyFSensitiveInMean T_3` yet `weaklyFSensitiveInMeanTuples T_3 = ∅`),
  - `cor6_11_backward_counterexample` (`weaklyFSensitiveInMeanTuples T_3 = ∅` yet `¬ IsWeaklyMeanEquicontinuous T_3`),
  - `prop7_6_forward_counterexample` (`IsDensityFSensitive T_3` yet `densityFSensitiveTuples T_3 = ∅`),
  - `thm6_16_part2_counterexample` (`Prod.snd : (X_3, T_3) → ({0,1}^ℕ, S)` is a topological semiconjugacy with `(weaklyFSensitiveInMeanTuples S).Nonempty` while `weaklyFSensitiveInMeanTuples T_3 = ∅`).
- **Repairs / valid scope**: The converse/backward implications (`isStrongMeanSensitive_of_nonempty_fMeanSensitiveTuples`, `isStrongSensitiveInMean_of_nonempty_fSensitiveInMeanTuples`, `isWeaklyFSensitiveInMean_of_nonempty_weaklyFSensitiveInMeanTuples`, forward Corollary 6.11, `isDensityFSensitive_of_nonempty_densityFSensitiveTuples`), Theorem 6.16(1), and all minimal-system formulations (Proposition 6.12, Corollary 6.13, Theorem 6.14, Theorem 6.15(2), Theorem 7.7(2)) hold unconditionally as proved in [MeanTuples.lean](Papers/arxiv_2401_09741/MeanTuples.lean) and [DensityEquicontinuity.lean](Papers/arxiv_2401_09741/DensityEquicontinuity.lean). Moreover, Appendix Theorem 4 (`SM_F ≠ ∅ ↔ MS_F ≠ ∅` for point-transitive systems) remains true (`IsPointTransitive.fSensitiveInMeanTuples_eq_fMeanSensitiveTuples` in [AppendixEquivalences.lean](Papers/arxiv_2401_09741/AppendixEquivalences.lean)) without using Theorems 6.3 or 6.5.

### 4. Section 8: Literal $\inf_\sigma$ Count Formula in Definition 8.7 and Theorem 8.13 (`main.tex:1512, 1515, 1593`)

- **Compiled claims**: Definition 8.7 (`main.tex:1512, 1515`) defines
  $$E_\varepsilon^f := \left\{x \in X : \exists \delta > 0,\; \forall y, z \in B(x, \delta),\; \liminf_{n \to \infty} \frac{1}{n} \inf_{\sigma \in S_n} \#\{1 \le i \le n : |f(T^i y) - f(T^{\sigma(i)} z)| \le \varepsilon\} \ge 1 - \varepsilon\right\}$$
  and states $E^f = \bigcap_{\varepsilon > 0} E_\varepsilon^f$ (`main.tex:1515`), and the proof of Theorem 8.13 (`main.tex:1593`) similarly writes $\liminf_{n \to \infty} \frac{1}{n} \inf_{\sigma \in S_n} \#\{d(T^i x, T^{\sigma(i)} y) \le \delta'\} \ge 1 - \delta'$ instead of $\sup_{\sigma \in S_n} \#\{\le \cdot\} = n - \inf_{\sigma \in S_n} \#\{> \cdot\} \ge 1 - \cdot$.
- **Counterexample**: `Papers.arxiv_2401_09741.zmodTwo_funcWeakMeanEquicontinuousSetEps_counterexample` in [FunctionEquicontinuity.lean](Papers/arxiv_2401_09741/FunctionEquicontinuity.lean) evaluates the literal $\inf_\sigma$ formulas on the minimal finite rotation `(ZMod 2, fun x ↦ x + 1)` with discrete metric and `f(0) = 0, f(1) = 1`: here `funcWeakMeanEquicontinuousSet T f = Set.univ` and `IsWeaklyMeanEquicontinuous T`, yet `funcWeakMeanEquicontinuousSetEps T f (1 / 2) = ∅` and the literal `inf_σ` `liminf` on `ZMod 2` is $0 < 1 - 1/2$ for every $(x, y)$ (taking the bit-reversal permutation on $n = 2m$).
- **Formalization**: Using the complementary $\sup_\sigma \#\{\le \varepsilon\} = n - \inf_\sigma \#\{> \varepsilon\}$ formulation (`funcEpsSet` and `funcSupCountEpsSet`), [FunctionEquicontinuity.lean](Papers/arxiv_2401_09741/FunctionEquicontinuity.lean) proves `funcWeakMeanEquicontinuousSet_eq_iInter` and `IsWeaklyMeanEquicontinuous.isFuncWeaklyMeanEquicontinuous` (Theorem 8.13).

## Source & Attribution

- **Title**: *A note on weak mean equicontinuity and strong mean sensitivity*
- **Author(s)**: Zhongxuan Yang, Xiaojun Huang
- **Copyright**: Copyright © 2024 Zhongxuan Yang, Xiaojun Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.09741 (`arXiv:2401.09741v2`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2401_09741/` live inside `namespace Papers.arxiv_2401_09741` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra axioms or conjecture hypotheses.

Every formalizable compiled definition, remark, lemma, proposition, theorem, corollary, and appendix claim across Sections 1–9 of `main.tex` (`arXiv:2401.09741v2`) is formalized on canonical `Mathlib` and `PaperLib` carriers. Where a compiled claim or step in `arXiv:2401.09741v2` fails under the paper's standing assumptions, this formalization provides both a compiling counterexample on genuine dynamical systems and the sharp amended theorem (detailed in `## Formalization Notes`). In addition, true theorems whose informal arguments omit technical hypotheses or shift-error estimates—specifically Propositions 3.1–3.2 (Borel measurability of both `WMAsym`/`WMProx` and `SMProx`), Proposition 5.15 (proved under point-transitivity of `(Y, S)` alone), Theorems 4.5 and 8.11 (boundary shift error), Appendix Theorem 4 (`SM_F = MS_F` under point-transitivity via nested balls without invoking Theorems 6.3 or 6.5), and Appendix Theorem 6 (proved both unconditionally without transitivity and under point-transitivity)—are proved cleanly from standard topological-dynamics arguments.

## Module Map

| Module | Source Coverage | Key Highlights |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2401_09741/Defs.lean) | Sections 1–9 definitions | `permDistSum`, `weakMeanStep`, `upperWeakMeanDist`, equicontinuity/sensitivity loci (`IsPointTransitive` in `IsAlmost*`), sensitive tuple sets, `IsWeaklyDensityTEquicontinuous`, `upperFuncWeakMeanDist`, `meanOrbitalStep` |
| [WeakMeanMetric.lean](Papers/arxiv_2401_09741/WeakMeanMetric.lean) | Sec 2.1, Lemma 2.1–2.2, Props 8.3–8.4 | Density bridge (`upperAsymptoticDensity` / `HasAsymptoticDensity`), pseudometric symmetries, triangle inequalities, iterate invariance, Markov exceedance estimates, hit-count identity, and `lemma2_1_part2_counterexample` |
| [WeakMeanEquicontinuity.lean](Papers/arxiv_2401_09741/WeakMeanEquicontinuity.lean) | Sec 2.2 (`M_x`), Section 3 | `nonempty_empiricalLimitMeasures`, `empiricalLimitMeasures_subset_invariantProbMeasures`, `isGenericObsPt_iff_exists_isGenericPoint`, Borel measurability, `IsTopologicalSemiconj` / product descent (`Thms 3.5–3.6`), `Remark 3.7` (`exists_isWeaklyMeanEquicontinuous_not_prod_self`), `Thm 3.8`, unique ergodicity & minimal supports (`Lemmas 3.9–3.11`) |
| [AlmostWeakMeanEquicontinuity.lean](Papers/arxiv_2401_09741/AlmostWeakMeanEquicontinuity.lean) | Section 4 (except Rem 4.6) | `isTopologicallyTransitive_or_isolated_transitivePoint`, `main_tex_245_bool_counterexample`, open/`Gδ` loci, `prop4_2_part1_counterexample` / `prop4_4_part2_pointTransitive_counterexample` (`Option (ℕ → Bool)`), `Thm 4.5`, semi-open & open-at-point semiconjugacy preservation (`Thms 4.7–4.8`) |
| [StrongMeanSensitivity.lean](Papers/arxiv_2401_09741/StrongMeanSensitivity.lean) | Section 5 | Borel measurability & four-way characterization (`Prop 5.1`), `IsPointTransitive` Auslander–Yorke dichotomies (`Thms 5.5, 5.7, 5.9`), two full-support ergodic measures (`Thm 5.10`), semiconjugacy lifting (`Prop 5.12, Thms 5.13–5.14, Prop 5.15`), invertible minimal (`Thm 5.16`), products (`Thm 5.17`) |
| [MeanTuples.lean](Papers/arxiv_2401_09741/MeanTuples.lean) | Section 6, Remark 4.6 | Exceedance lemma (`6.1`), tuple inclusions, `WSM_F` equivalence with WME (`Prop 6.8`), `Rem 4.6`, valid tuple directions (`6.3, 6.5, 6.10, 6.11`), minimal tuple triviality (`6.12–6.14`), semiconjugacy theorems (`6.15(1)–(2), 6.16(1)`) |
| [DensityEquicontinuity.lean](Papers/arxiv_2401_09741/DensityEquicontinuity.lean) | Section 7 & §§6–7 formalization notes | Weak density-`t`-equicontinuity (`Prop 7.1`), `Gδ`/Baire (`Prop 7.2`, `prop7_2_part2_counterexample`), `IsPointTransitive` & minimal dichotomies (`Prop 7.5`), minimal `DS_F = ∅`, semiconjugacies (`Thm 7.7`), and `ZMod 3 × (ℕ → Bool)` counterexamples |
| [FunctionEquicontinuity.lean](Papers/arxiv_2401_09741/FunctionEquicontinuity.lean) | Section 8 | Observable pseudometrics `d_f`, `d_{\widetilde{f}}` (`Lemma 8.5`), compatible-metric invariance (`Remark 8.6`), `zmodTwo_funcWeakMeanEquicontinuousSetEps_counterexample`, `thm8_9_part1_counterexample`, `thm8_10_part1_counterexample`, dichotomies (`Thms 8.9–8.10`), minimal equivalences (`Thms 8.11–8.12`), `Thm 8.13` |
| [AppendixEquivalences.lean](Papers/arxiv_2401_09741/AppendixEquivalences.lean) | Section 9 Appendix & benchmarks | Appendix Claim, `Thms 1–7` (`IsPointTransitive` `Thms 4–7`, unconditional `Thm 6`), and intended-domain benchmarks (`UnitAddCircle` irrational rotations and full `ℕ → Bool` 2-shift) |
