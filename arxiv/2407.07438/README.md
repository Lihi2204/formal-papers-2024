# Near-Order Relation of Power Means (`arXiv:2407.07438v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jinmi Hwang and Sejong Kim, *Near-order relation of power means* (`arXiv:2407.07438v1`, 2024-07-10), proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero non-standard axioms.

## Source & Attribution

- **Title**: *Near-order relation of power means*
- **Author(s)**: Jinmi Hwang, Sejong Kim
- **Copyright**: Copyright © 2024 Jinmi Hwang, Sejong Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07438 (`arXiv:2407.07438`, formalized from `arXiv:2407.07438v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Compiled scope**: Formalizes all compiled definitions, propositions, lemmas, theorems, corollaries, and remarks in `main.tex` (lines 1–899, ending at `\end{document}`). Uncompiled draft text after `\end{document}` (`main.tex:901–1034`) and the unproved Section 6 open question $\mathrm{LE}(\omega; \mathbb{A}) \preceq \Omega(\omega; \mathbb{A})$ (`main.tex:808–811`, along with the background `[BJL-2]` reference (4.13) for the multi-variable Cartan and Wasserstein means $\Lambda, \Omega$) are excluded from theorem obligations.
- **Carriers**: General results on $\mathbb{P} \subset S(\mathcal{H})$ are stated on `{A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]` with `IsStrictlyPositive`, bridged on finite dimensions $\mathbb{P}_m$ to `Matrix (Fin m) (Fin m) ℂ` (`PosDef` via `isStrictlyPositive_iff_posDef_complex`), and instantiated on `EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)` in counterexamples.
- **Axioms**: Every declaration depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Repaired statement discrepancies**: Five statement discrepancies in the compiled preprint (Equation (2.2), `wassersteinMean` / Theorem 3.4 outside $[0, 1]$, Remark 3.8(2)(b) commutativity reversals, Remark 4.6 $Q_{1/p} \le \mathcal{A}$ for $p > 2$, and Theorem 6.1 / Corollary 6.2 Lie–Trotter differentiability, RHS, and $\prec_{w\log}$ inversion) are refuted with explicit counterexamples and formalized with sharp repairs in [Formalization Notes](#formalization-notes). Additionally, Remark 5.5 (`main.tex:680–685`) linking Theorem 5.4 to $\mathrm{LE}(\omega; \mathbb{A}) \preceq \mathcal{R}_{t,z}(\omega; \mathbb{A})^{1/(1-t)}$ is proved directly via the chaotic order and operator concavity of $\log$ (`logEuclidMean_nearOrder_renyiMean_rpow_of_one_le`) without assuming transitivity of $\preceq$.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2407_07438.lean](Papers/arxiv_2407_07438/) | Top-level module re-exporting all 10 submodules |
| [Defs.lean](Papers/arxiv_2407_07438/Defs.lean) | `IsStrictlyPositive` / CFC identities, `ThompsonPoint A` (`CompleteSpace`), Lemma 2.1 |
| [TwoVarDefs.lean](Papers/arxiv_2407_07438/TwoVarDefs.lean) | `arithMean₂` ($\nabla_t$), `metricGeomMean` ($\#_t$), joint continuity, Note 1 disproof & repaired (2.2) bounds |
| [MeansDefs.lean](Papers/arxiv_2407_07438/MeansDefs.lean) | `spectralGeomMean` ($\natural_t$), `wassersteinMean` ($\diamond_t$), `[HK19, Thm 5.1]`, `opFidelity`, `nearOrder` ($\preceq$) |
| [MultiMeansDefs.lean](Papers/arxiv_2407_07438/MultiMeansDefs.lean) | `IsPosProbVec` ($\Delta_n$), block replication, `arithMean`, `harmMean`, `logEuclidMean`, `quasiArithMean`, duality (4.11) |
| [NearOrder.lean](Papers/arxiv_2407_07438/NearOrder.lean) | Furuta & Ando–Hiai inequalities, Proposition 3.1, `chaoticOrder` ((3.6)), Theorem 3.2 (7-way `nearOrder_tfae`), Lemma 3.3, in-betweenness, geodesic monotonicity, Lemma 4.3 |
| [TwoVariableMeans.lean](Papers/arxiv_2407_07438/TwoVariableMeans.lean) | Theorem 3.4 + Note 2 disproofs & repairs, Proposition 3.5 (variable monotonicity), (3.7), Corollary 3.6(1)–(2), Proposition 3.7 (operator fidelity dyadic iterations) |
| [MatrixRelations.lean](Papers/arxiv_2407_07438/MatrixRelations.lean) | `entrywiseEigenvalueLE` / `entrywiseEigenvalueEq`, (3.9), Remark 3.8(1)–(2) + Note 3, complex `log det` Jensen, Bures–Wasserstein barycenter optimality, fidelity trace symmetry & non-commutativity |
| [QuasiArithmetic.lean](Papers/arxiv_2407_07438/QuasiArithmetic.lean) | Operator convexity on $[1, 2]$, Theorem 4.1 (`[Kim18]` Loewner chain), norm limit (4.10), Theorem 4.2 / (4.12), Theorem 4.4, Corollary 4.5 (one-sided limits), Remark 4.6 combined chain + Note 4 |
| [RenyiMean.lean](Papers/arxiv_2407_07438/RenyiMean.lean) | Rényi contraction (Remark 5.1), Proposition 5.2(1)–(7), Remark 5.3 / (5.17) + equality iff all $A_j$ equal, Theorem 5.4, Remark 5.5, Theorem 5.6 |
| [LieTrotter.lean](Papers/arxiv_2407_07438/LieTrotter.lean) | Direct (6.21) & (4.14), sandwich norm bound, Note 5 disproofs, repaired Theorem 6.1 and Corollary 6.2 |

## Formalization Notes

All entries below concern compiled text in `main.tex` (lines 1–899, ending at `\end{document}`) of Jinmi Hwang and Sejong Kim, *Near-order relation of power means* (`arXiv:2407.07438v1`, 2024-07-10). Each formal counterexample is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and each item is accompanied by a sharp repair formalized in full.

### 1. Index Mismatch in Thompson-Metric Continuity Bound ((2.2))

* **Source location**: `main.tex:166–168` (Equation (2.2), `arXiv:2407.07438v1`).
* **Statement discrepancy**: The paper states for $A, B, C, D \in \mathbb{P}$ and $s, t \in [0, 1]$ that
  $$d_T(A \#_s B, C \#_t D) \le (1 - t)\,d_T(A, C) + t\,d_T(B, D) + |s - t|\,d_T(C, D).$$
  Taking $A = 1$, $B = 2 \cdot 1$, $C = D = 1$, $s = 1$, and $t = 0$ on `Matrix (Fin 1) (Fin 1) ℂ` gives $d_T(2 \cdot 1, 1) = \log 2 > 0$ on the left-hand side and $0$ on the right-hand side.
* **Formal disproof and repairs** (`Papers/arxiv_2407_07438/TwoVarDefs.lean`):
  * Disproof: `Papers.arxiv_2407_07438.not_literal_eq_continuity`.
  * Repaired bounds: `Papers.arxiv_2407_07438.thompsonDist_metricGeomMean_le_right` (replacing $d_T(C, D)$ with $d_T(A, B)$) and `Papers.arxiv_2407_07438.thompsonDist_metricGeomMean_le_left` (replacing $(1 - t), t$ with $(1 - s), s$), either of which yields joint continuity `Papers.arxiv_2407_07438.continuous_metricGeomMean_Icc` on $[0, 1] \times \mathbb{P}^2$.

### 2. Wasserstein Mean Domain and Parameter Monotonicity Outside $[0, 1]$ (Theorem 3.4)

* **Source location**: `main.tex:194` (extension of $A \diamond_t B$ to $t \in \mathbb{R}$) and `main.tex:288–314` (Theorem 3.4, `(i) ⇔ (iii)` for $s < t \in \mathbb{R}$, `arXiv:2407.07438v1`).
* **Statement discrepancy**:
  1. For $t \notin [0, 1]$, the weight factor $I \nabla_t (A^{-1} \# B) = (1 - t) I + t (A^{-1} \# B)$ need not be positive or invertible, so $A \diamond_t B = [I \nabla_t (A^{-1} \# B)] A [I \nabla_t (A^{-1} \# B)]$ can vanish and leave $\mathbb{P}$ (for example $a = 1$, $b = 4 \cdot 1$, $t = -1$ gives $a \diamond_{-1} b = 0$).
  2. Even when $I \nabla_s (a^{-1} \# b)$ and $I \nabla_t (a^{-1} \# b)$ are invertible and both $a \diamond_s b$ and $a \diamond_t b$ lie in $\mathbb{P}$, the equivalence $a \preceq b \iff a \diamond_s b \preceq a \diamond_t b$ in Theorem 3.4 fails outside $[0, 1]$: for $(a, b, s, t) = (1, 4 \cdot 1, -3, 0)$, $a \preceq b$ holds while $a \diamond_{-3} b = 4 \cdot 1 \npreceq 1 = a \diamond_0 b$; for $(a, b, s, t) = (4 \cdot 1, 1, 3, 4)$, $a \diamond_3 b = 1 \preceq 4 \cdot 1 = a \diamond_4 b$ holds while $a \npreceq b$. (In the proof at `main.tex:313`, reducing $(I \nabla_s C)^2 \le (I \nabla_s C)(I \nabla_t C)$ to $I \nabla_s C \le I \nabla_t C$ requires $I \nabla_s C > 0$, not merely invertibility.)
* **Formal disproofs and repairs** (`Papers/arxiv_2407_07438/TwoVariableMeans.lean`):
  * Disproofs: `Papers.arxiv_2407_07438.exists_not_isStrictlyPositive_wassersteinMean_finOne`, `Papers.arxiv_2407_07438.not_isStrictlyPositive_wassersteinMean_real`, `Papers.arxiv_2407_07438.exists_nearOrder_not_mono_wasserstein_finOne`, `Papers.arxiv_2407_07438.not_mono_wasserstein_of_nearOrder_real`, `Papers.arxiv_2407_07438.exists_mono_wasserstein_not_nearOrder_finOne`, and `Papers.arxiv_2407_07438.not_nearOrder_of_mono_wasserstein_real`.
  * Sharp repairs: `Papers.arxiv_2407_07438.spectralGeomMean_nearOrder_iff` proves `(i) ⇔ (ii)` unconditionally for all $s < t$ in $\mathbb{R}$; `Papers.arxiv_2407_07438.nearOrder_iff_wasserstein_mono_of_isStrictlyPositive` and `Papers.arxiv_2407_07438.nearOrder_spectral_wasserstein_tfae_of_isStrictlyPositive` prove `(i) ⇔ (ii) ⇔ (iii)` for all $s < t$ in $\mathbb{R}$ whenever $I \nabla_s (a^{-1} \# b)$ and $I \nabla_t (a^{-1} \# b)$ are strictly positive; `Papers.arxiv_2407_07438.nearOrder_spectral_wasserstein_tfae_Icc` establishes the unconditional 3-way equivalence for $0 \le s < t \le 1$.

### 3. Reverse Implications Under Commutativity (Remark 3.8(2)(b))

* **Source location**: `main.tex:429–436` (Remark 3.8(2)(b), `arXiv:2407.07438v1`).
* **Statement discrepancy**: Remark 3.8(2) states that $AB = BA$ is a sufficient condition for the reverse implications of (3.9) ($A \le B \implies A \preceq B \implies A \le_\lambda B \implies A \prec_{w\log} B$) on $\mathbb{P}_m$. While commutativity reverses the first implication ($A \preceq B \iff A \le B$), it does not reverse $A \preceq B \implies A \le_\lambda B$ or $A \le_\lambda B \implies A \prec_{w\log} B$:
  * $A = \mathrm{diag}(2, 1)$ and $B = \mathrm{diag}(1, 3)$ commute in $\mathbb{P}_2$ and satisfy $A \le_\lambda B$, yet $A \npreceq B$.
  * $A = \mathrm{diag}(2, 2)$ and $B = \mathrm{diag}(4, 1)$ commute in $\mathbb{P}_2$ and satisfy $A \prec_{w\log} B$, yet $A \nle_\lambda B$.
* **Formal disproofs and verified scope** (`Papers/arxiv_2407_07438/MatrixRelations.lean`):
  * Disproofs: `Papers.arxiv_2407_07438.exists_commute_entrywiseEigenvalueLE_not_nearOrder`, `Papers.arxiv_2407_07438.not_nearOrder_of_entrywiseEigenvalueLE_of_commute`, `Papers.arxiv_2407_07438.exists_commute_isWeaklyLogMajorizedBy_not_entrywiseEigenvalueLE`, and `Papers.arxiv_2407_07438.not_entrywiseEigenvalueLE_of_isWeaklyLogMajorizedBy_of_commute`.
  * Verified scope: `Papers.arxiv_2407_07438.relations_tfae_of_le_one_of_one_le` under `(2)(a)` ($A \le I \le B$), and `Papers.arxiv_2407_07438.nearOrder_iff_le_of_commute` under `(2)(b)` ($AB = BA$).

### 4. Combined Power-Mean Chain at $Q_{1/p}$ vs. $\mathcal{A}$ (Remark 4.6)

* **Source location**: `main.tex:577–582` (Remark 4.6; cf. `main.tex:125`, `arXiv:2407.07438v1`).
* **Statement discrepancy**: For $1 \le p \le q$, Remark 4.6 writes $Q_{1/p} \le \mathcal{A}$ in the Loewner order (while already writing $\mathcal{H} \preceq Q_{-1/p}$ in the near-order). Because $x \mapsto x^p$ is operator convex on $[1, 2]$ and not operator convex for $p > 2$, the Loewner inequality $Q_{1/p}(\omega; \mathbb{A}) \le \mathcal{A}(\omega; \mathbb{A})$ holds for all $1 \le p \le 2$, but fails in general for $p = 3$ on two $2 \times 2$ positive definite operators with equal weights $\omega = (1/2, 1/2)$.
* **Formal disproof and repairs** (`Papers/arxiv_2407_07438/QuasiArithmetic.lean`):
  * Disproof: `Papers.arxiv_2407_07438.not_quasiArithMean_inv_le_arithMean`.
  * Sharp $1 \le p \le 2$ bounds: `Papers.arxiv_2407_07438.quasiArithMean_inv_le_arithMean_of_one_le_two` and `Papers.arxiv_2407_07438.harmMean_le_quasiArithMean_neg_inv_of_one_le_two`.
  * Repaired universal chain for all $1 \le p \le q$: `Papers.arxiv_2407_07438.quasiArithMean_combined_chain` using `nearOrder` ($\preceq$) at $\mathcal{H} \preceq Q_{-1/p}$ and $Q_{1/p} \preceq \mathcal{A}$.

### 5. Multivariable Lie–Trotter RHS, Global Differentiability, and $\prec_{w\log}$ Inversion (Theorem 6.1 and Corollary 6.2)

* **Source location**: `main.tex:752–755` (Equation (6.22)), `main.tex:761–783` (Theorem 6.1), and `main.tex:788–805` (Corollary 6.2, `arXiv:2407.07438v1`).
* **Statement discrepancies**:
  1. Equation (6.22) writes the limit of $G_n(\omega; \gamma_1(s), \dots, \gamma_n(s))^{1/s}$ as $\mathrm{LE}(\omega; \gamma_1'(0), \dots, \gamma_n'(0))$. However, for differentiable curves $\gamma_j : (-\varepsilon, \varepsilon) \to \mathbb{P}$ with $\gamma_j(0) = I$, the tangent vector $\gamma_j'(0)$ lies in $S(\mathcal{H})$ and need not be positive definite (e.g. $\gamma(s) = e^{-s} I$ has $\gamma'(0) = -I \notin \mathbb{P}$); moreover, even when every $\gamma_j'(0) \in \mathbb{P}$, $\mathrm{LE}(\omega; \gamma'(0)) = \exp(\sum_j w_j \log \gamma_j'(0))$ disagrees with the true limit $\exp(\sum_j w_j \gamma_j'(0))$ (for $\gamma_j(s) = e^s I$ and $G_2 = \mathcal{A}$, the limit is $e I$ while $\mathrm{LE}(\omega; I, I) = I$).
  2. The proof of Theorem 6.1 (`main.tex:770`) claims that $\mathcal{H} \preceq G_n \preceq \mathcal{A}$ guarantees differentiability of $G_n$ on $\mathbb{P}^n$. An explicit continuous idempotent weighted 2-mean satisfying $\mathcal{H} \le G \le \mathcal{A}$ on $\mathbb{P}_1^2$ fails to be differentiable at $(4 \cdot 1, 1)$. Only Fréchet differentiability at $(I, \dots, I)$ follows from the sandwich condition, which already suffices for the Lie–Trotter formula.
  3. The proof of Corollary 6.2 (`main.tex:804`) invokes the same argument for $-1 < s < 0$ by inversion, whereas weak log-majorization does not reverse under inversion ($X = \mathrm{diag}(2, 2) \prec_{w\log} \mathrm{diag}(5, 1) = Y$ while $Y^{-1} \not\prec_{w\log} X^{-1}$). Because Corollary 6.2 assumes the two-sided limit as $s \to 0$ exists, restricting to $s \to 0^+$ already yields the stated conclusion $L =_\lambda \exp(\sum_j w_j \gamma_j'(0))$ soundly.
* **Formal disproofs and repairs** (`Papers/arxiv_2407_07438/LieTrotter.lean`):
  * Disproofs: `Papers.arxiv_2407_07438.exists_curve_one_deriv_not_isStrictlyPositive`, `Papers.arxiv_2407_07438.not_literal_eq_LieTrotter_rhs`, `Papers.arxiv_2407_07438.exists_continuous_nearOrder_sandwich_not_differentiableAt`, `Papers.arxiv_2407_07438.not_global_differentiable_of_nearOrder_sandwich`, `Papers.arxiv_2407_07438.exists_isWeaklyLogMajorizedBy_not_ringInverse`, and `Papers.arxiv_2407_07438.not_ringInverse_of_isWeaklyLogMajorizedBy`.
  * Repaired theorems: `Papers.arxiv_2407_07438.hasFDerivAt_one_of_nearOrder_sandwich`, `Papers.arxiv_2407_07438.lieTrotter_of_nearOrder_sandwich`, `Papers.arxiv_2407_07438.lieTrotter_weakLog_of_tendsto_nhdsGT`, and `Papers.arxiv_2407_07438.lieTrotter_weakLog_of_tendsto`.
