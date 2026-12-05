# Fluid Antenna for Mobile Edge Computing (`arXiv:2403.11806v1`)

Lean 4 formalization of Yiping Zuo, Jiajia Guo, Biyun Sheng, Chen Dai, Fu Xiao, and Shi Jin, *"Fluid Antenna for Mobile Edge Computing"* (`arXiv:2403.11806v1`, `MA_MEC.tex`), proving all sound definitions, formulations, zero-forcing repairs, and blockwise convexity results **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) while formally disproving the paper's joint convexity claim (Theorem 1, `Theorem:p2-1` at `MA_MEC.tex:158-174`) and omitting its strictly dependent downstream interior-point optimality claims (`MA_MEC.tex:175` and `Algorithm_IPPSO` Step 4 at `MA_MEC.tex:223`).

## Source & Attribution

- **Title**: *Fluid Antenna for Mobile Edge Computing*
- **Author(s)**: Yiping Zuo, Jiajia Guo, Biyun Sheng, Chen Dai, Fu Xiao, Shi Jin
- **Copyright**: Copyright © 2024 Yiping Zuo, Jiajia Guo, Biyun Sheng, Chen Dai, Fu Xiao, Shi Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.11806 (`arXiv:2403.11806v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 1 (MA_MEC.tex:158, arXiv:2403.11806v1)** (LaTeX label `Theorem:p2-1`, proof `ProofTheorem:p2-1`, and Hessian identity `equ:HessianMatrix` at `MA_MEC.tex:158-174`): The claim that subproblem $\mathcal{P}2\text{-}1$ is a convex optimization problem (derived from the diagonal truncation $\mathcal{H}_n = \mathrm{diag}(0, 2 C_M D_n \varepsilon_M \iota_M \beta_n / (f_n^M)^3)$) is disproved under standard Lean axioms by `Papers.arxiv_2403_11806.refute_theorem_p2_1_concrete`, `Papers.arxiv_2403_11806.refute_p2_1_feasibleSet_concrete`, `Papers.arxiv_2403_11806.refute_p2_1_objective_concrete`, `Papers.arxiv_2403_11806.objectiveP2_1_not_convexOn_unconstrained`, `Papers.arxiv_2403_11806.trueHessian_not_posSemidef`, `Papers.arxiv_2403_11806.trueHessian_det`, `Papers.arxiv_2403_11806.trueHessian_ne_claimedHessian`, and `Papers.arxiv_2403_11806.trueHessian_eq_secondFDeriv`, paired with the joint Table-1-scale standing-hypothesis non-vacuity witness `Papers.arxiv_2403_11806.concreteSystem_nonvacuity` ($M = 4, N = 3, L = 3, \lambda = 0.1\,\mathrm{m}, A = 1.5\lambda, d_0 = \lambda, \bar{f}_M = 10$, both at $\bar{T}_n = 55/12$ where feasible-set and objective convexity fail and at $\bar{T}_n = 5$ where the midpoint remains feasible while objective convexity fails). Positive blockwise convexity results (`Papers.arxiv_2403_11806.convexOn_objectiveP2_1_beta_fixed_freq` and `Papers.arxiv_2403_11806.convexOn_objectiveP2_1_freq_fixed_beta`) and full derivations appear in [Formalization Notes](#formalization-notes).

Downstream results not formalized (depend on refuted Theorem 1): `MA_MEC.tex:175` (interior-point and standard gradient-projection global optimality claim for $\mathcal{P}2\text{-}1$), and `Algorithm_IPPSO` Step 4 (`MA_MEC.tex:223`, solving $\mathcal{P}2\text{-}1$ to global optimality $(\bm{\beta}^*, \mathbf{f}^{M*})$ inside the alternating outer loop).

## Module Map

| File | Scope | Source Correspondence |
| :--- | :--- | :--- |
| [../arxiv-2403.11806.lean](Papers/arxiv_2403_11806/) | Root package re-export | `MA_MEC.tex` |
| [SystemModel.lean](Papers/arxiv_2403_11806/SystemModel.lean) | Antenna domain $\mathcal{D}_r$, field-response channel $\mathbf{h}_n(\mathbf{d}) = \mathbf{F}_n^H(\mathbf{d})\mathbf{G}_n$, received signal $\mathbf{y}$, ZF combining & rate analysis, mixed FL offloading latency $T_n$ | §2 (`MA_MEC.tex:63-113`), `fig:SystemModel` |
| [Optimization.lean](Papers/arxiv_2403_11806/Optimization.lean) | Constraints $\mathrm{C}1$–$\mathrm{C}5$, problems $\mathcal{P}1$, $\mathcal{P}2$, $\mathcal{P}2\text{-}1$, $\mathcal{P}2\text{-}2$, relaxation & decomposition theorems, convexity of $\mathrm{C}2' \times \mathrm{C}3$, PSO clamping, velocity/position updates, inertia schedule, penalty & fitness functions | §3 (`MA_MEC.tex:114-155`, `MA_MEC.tex:177-214`, `MA_MEC.tex:225-242`) |
| [ConvexityAnalysis.lean](Papers/arxiv_2403_11806/ConvexityAnalysis.lean) | Claimed vs. true Hessian of $T_n$, exact second Fréchet derivative, Hessian indefiniteness, blockwise convexity in $\bm{\beta}$ and $\mathbf{f}^M$, general non-convexity theorems | §3 (`MA_MEC.tex:157-174`) |
| [Counterexample.lean](Papers/arxiv_2403_11806/Counterexample.lean) | Concrete Table-1-scale ($M=4, N=3, L=3$) non-vacuity witness and concrete disproofs of Theorem 1 (`Theorem:p2-1`) | §3 & §4 Table 1 (`MA_MEC.tex:158-174`, `246-315`) |
| [Formalization Notes](#formalization-notes) | Statement discrepancies, counterexamples, and repairs | `arXiv:2403.11806v1` |

## Scope, Figures, and Empirical Content

- **Communication model (`SystemModel.lean`)**: Formalizes the literal uplink SINR expression (`equ:TransmissionRate_Rn`), the per-user combiner `equ:wn_zf`, and `equ:TransmissionRate_Rn_v2`. Proves exact equivalence for $N = 1$ (`literalSinrRate_eq_zfRate_of_singleUser`), the sharp matrix zero-forcing repair $\mathbf{W}^H \mathbf{H} = \mathbf{I}_N$ (`multiUserSinrRate_eq_zfRate_of_zfMatrix`), and a counterexample showing the literal `equ:TransmissionRate_Rn` with `equ:wn_zf` yields strictly smaller rate than `equ:TransmissionRate_Rn_v2` for $N \ge 2$ (`literalSinrRate_lt_zfRate_of_twoUsers`). See [Formalization Notes](#formalization-notes).
- **System diagram and empirical figures**: `figs/SystemModel.pdf` (`MA_MEC.tex:80-85`) matches the formalized $N$-user, $M$-FA uplink model with $M$ RF chains and MEC server. Section 4 (`MA_MEC.tex:245-344`, `fig:Convergence`, `fig:ComparisonTotalLatency`) reports numerical convergence and latency comparisons, and Section 5 (`MA_MEC.tex:345-348`) summarizes conclusions; empirical simulation plots and prose conclusions are non-theorem content.

## Formalization Notes

This document records mathematical statement discrepancies and repairs observed while formalizing Yiping Zuo, Jiajia Guo, Biyun Sheng, Chen Dai, Fu Xiao, and Shi Jin, *"Fluid Antenna for Mobile Edge Computing"* (`arXiv:2403.11806v1`, `MA_MEC.tex`). All counterexamples, refutations, and repairs below are formalized strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Joint Non-Convexity of Subproblem $\mathcal{P}2\text{-}1$ (Theorem 1, `Theorem:p2-1`, `ProofTheorem:p2-1`, `equ:HessianMatrix`, `MA_MEC.tex:158-174`)

### Discrepancy

Theorem 1 (`Theorem:p2-1`, `MA_MEC.tex:158-160`) states that subproblem $\mathcal{P}2\text{-}1$ (`equ:P2-1`) is a convex optimization problem over $(\bm{\beta}, \mathbf{f}^M)$, and `ProofTheorem:p2-1` (`MA_MEC.tex:162-174`) computes the per-user Hessian `equ:HessianMatrix` as the diagonal positive semidefinite matrix
$$\mathcal{H}_n = \begin{bmatrix} 0 & 0 \\ 0 & \dfrac{2 C_M D_n \varepsilon_M \iota_M \beta_n}{(f_n^M)^3} \end{bmatrix} \succeq 0.$$

However, the mixed training latency
$$T_n(\beta_n, f_n^M) = (1 - \beta_n)(T_n^{\mathrm{loc}} + T_n^{\mathrm{up}}) + \beta_n \left(T_n^{\mathrm{off}} + \frac{C_M D_n \varepsilon_M \iota_M}{f_n^M}\right)$$
couples $\beta_n$ and $1 / f_n^M$, so its mixed second partial derivative does not vanish:
$$\frac{\partial^2 T_n}{\partial \beta_n \partial f_n^M} = -\frac{C_M D_n \varepsilon_M \iota_M}{(f_n^M)^2} < 0.$$
Consequently, the true $2 \times 2$ Hessian has determinant $-\bigl(C_M D_n \varepsilon_M \iota_M / (f_n^M)^2\bigr)^2 < 0$ and is strictly indefinite for all positive server and user parameters whenever $f_n^M \ne 0$. Furthermore, the per-user latency constraints $\mathrm{C}5$ ($T_n(\beta_n, f_n^M) \le \bar{T}_n$) can fail convexity as well because $T_n$ is non-convex in $(\beta_n, f_n^M)$.

### Formal Disproofs and Positive Blockwise Results

- **Exact Hessian mismatch and indefiniteness** (`ConvexityAnalysis.lean`):
  - `Papers.arxiv_2403_11806.trueHessian_eq_secondFDeriv`: identifies `trueHessian` with the exact second Fréchet derivative `iteratedFDeriv ℝ 2` of $T_n(\beta_n, f_n^M)$.
  - `Papers.arxiv_2403_11806.trueHessian_det`, `Papers.arxiv_2403_11806.trueHessian_not_posSemidef`, `Papers.arxiv_2403_11806.trueHessian_ne_claimedHessian`: proves the off-diagonal entry is strictly negative (differs from `claimedHessian` in `equ:HessianMatrix`, while `claimedHessian_posSemidef` confirms the diagonal truncation is PSD), the determinant is strictly negative, and `trueHessian` is never positive semidefinite.
- **Universal unconstrained non-convexity** (`ConvexityAnalysis.lean`):
  - `Papers.arxiv_2403_11806.objectiveP2_1_not_convexOn_unconstrained`: for every $N \ge 1$ and every positive system configuration, `objectiveP2_1` fails `ConvexOn` on the box-simplex domain $\mathrm{C}2' \times \mathrm{C}3$.
- **Concrete Table-1-scale non-vacuity and disproofs** (`Counterexample.lean`):
  - `Papers.arxiv_2403_11806.concreteSystem_nonvacuity`: constructs an explicit 4-FA, 3-user, 3-path configuration matching Table 1 scales ($\lambda = 0.1\,\mathrm{m}, A = 1.5\lambda, d_0 = \lambda, \bar{f}_M = 10, \sigma^2 = 1$) satisfying all standing hypotheses ($N \le M$, positivity, AoAs in $[-\pi/2, \pi/2]$, $\mathrm{C}1$, $\mathrm{C}4$, nonzero orthogonal channels with matrix zero-forcing $\mathbf{W}^H \mathbf{H} = \mathbf{I}_3$, and nonempty $\mathcal{P}1$/$\mathcal{P}2$ feasible sets for $\bar{T}_n \ge 55/12$).
  - `Papers.arxiv_2403_11806.refute_p2_1_feasibleSet_concrete`: for $\bar{T}_n = 55/12$, the feasible points `witnessPt1` and `witnessPt2` have midpoint exceeding $\bar{T}_0$, refuting convexity of `feasibleSetP2_1`.
  - `Papers.arxiv_2403_11806.refute_p2_1_objective_concrete`: for $\bar{T}_n = 5$, `witnessPt1`, `witnessPt2`, and their midpoint all lie in `feasibleSetP2_1`, yet `objectiveP2_1` violates midpoint convexity on `feasibleSetP2_1`.
  - `Papers.arxiv_2403_11806.refute_theorem_p2_1_concrete`: combines both witnesses into a standard-Lean-axioms disproof of `Papers.arxiv_2403_11806.IsConvexP2_1`.
- **What remains true (blockwise convexity)** (`ConvexityAnalysis.lean`):
  - `Papers.arxiv_2403_11806.convexOn_objectiveP2_1_beta_fixed_freq`: for any fixed $\mathbf{f}^M$, $T$ is affine (hence convex) in $\bm{\beta}$ on $\mathrm{C}2'$.
  - `Papers.arxiv_2403_11806.convexOn_objectiveP2_1_freq_fixed_beta`: for any fixed $\bm{\beta} \ge 0$, $T$ is convex in $\mathbf{f}^M$ on the positive CPU budget set $\mathrm{C}3$.

### Omitted Downstream Results

Because `Theorem:p2-1` fails on both feasible-set convexity and objective convexity, the following downstream claims relying on global convexity of $\mathcal{P}2\text{-}1$ are not formalized:
- `MA_MEC.tex:175`: the claim that interior-point or gradient-projection algorithms recover globally optimal strategies for $\mathcal{P}2\text{-}1$ on the basis of `Theorem:p2-1`.
- `Algorithm_IPPSO` Step 4 (`MA_MEC.tex:223`): finding optimal solutions $(\bm{\beta}^*, \mathbf{f}^{M*})$ of $\mathcal{P}2\text{-}1$ via the interior-point algorithm.

---

### 2. Uplink Interference Index and Zero-Forcing Normalization (`equ:TransmissionRate_Rn`, `equ:wn_zf`, `equ:TransmissionRate_Rn_v2`, `MA_MEC.tex:91-101`)

### Discrepancy

In Section 2.2 (`MA_MEC.tex:91-101`):
1. `equ:TransmissionRate_Rn` writes the multi-user interference denominator as $\sum_{k \in \mathcal{N}, k \ne n} |\mathbf{w}_k^H \mathbf{h}_k(\mathbf{d})|^2 p_k + \|\mathbf{w}_n\|_2^2 \sigma^2$, using $\mathbf{w}_k^H \mathbf{h}_k$ instead of the cross-user projection $\mathbf{w}_n^H \mathbf{h}_k$.
2. `equ:wn_zf` specifies the per-user normalized matched-filter combiner $\mathbf{w}_n = \mathbf{h}_n(\mathbf{d})(\mathbf{h}_n(\mathbf{d})^H \mathbf{h}_n(\mathbf{d}))^{-1}$ rather than the multi-user zero-forcing pseudoinverse $\mathbf{W} = \mathbf{H}(\mathbf{H}^H \mathbf{H})^{-1}$ satisfying $\mathbf{W}^H \mathbf{H} = \mathbf{I}_N$.

Substituting `equ:wn_zf` yields $|\mathbf{w}_k^H \mathbf{h}_k|^2 = 1$ for every $k$, so the literal expression `equ:TransmissionRate_Rn` leaves positive interference $\sum_{k \ne n} p_k > 0$ whenever $N \ge 2$ and is strictly smaller than `equ:TransmissionRate_Rn_v2`.

### Formal Counterexample and Repair (`SystemModel.lean`)

- **Counterexample**: `Papers.arxiv_2403_11806.literalSinrRate_lt_zfRate_of_twoUsers` proves that for every $N \ge 2$, every family of nonzero channel vectors $\mathbf{h}_k$, positive powers $p_k > 0$, and $\sigma^2 > 0$, substituting `zfCombinerVec` (`equ:wn_zf`) into `literalSinrRate` (`equ:TransmissionRate_Rn`) gives a rate strictly less than `zfRate` (`equ:TransmissionRate_Rn_v2`).
- **Single-user exactness and sharp multi-user repair**: `Papers.arxiv_2403_11806.literalSinrRate_eq_zfRate_of_singleUser` proves exact equality for $N = 1$, and `Papers.arxiv_2403_11806.multiUserSinrRate_eq_zfRate_of_zfMatrix` proves that using the cross-user interference index $\mathbf{w}_n^H \mathbf{h}_k$ together with any matrix zero-forcing combiner satisfying $\mathbf{W}^H \mathbf{H} = \mathbf{I}_N$ reduces the SINR rate cleanly to `equ:TransmissionRate_Rn_v2` for all $N$.

---

### 3. Continuous Relaxation vs. Problem Equivalence (`MA_MEC.tex:138`, `equ:P1`, `equ:P2`)

### Discrepancy and Formalization Note

At `MA_MEC.tex:138`, the prose states that under continuous relaxation `0 ≤ β_n ≤ 1` (`Relaxation_Betan`), problem $\mathcal{P}1$ "can be equivalent to $\mathcal{P}2$". Since the relaxed feasible domain $\mathrm{C}2'$ strictly contains the binary constraint $\mathrm{C}2$, $\mathcal{P}2$ is a relaxation rather than an equivalent formulation in general.

- **Formalized relation (`Optimization.lean`)**: `Papers.arxiv_2403_11806.feasibleSetP1_subset_feasibleSetP2` establishes $\mathcal{F}(\mathcal{P}1) \subseteq \mathcal{F}(\mathcal{P}2)$ and `Papers.arxiv_2403_11806.sInf_P2_le_sInf_P1` proves the corresponding relaxation lower bound $\inf_{\mathcal{P}2} T \le \inf_{\mathcal{P}1} T$.
- **Typographic note on PSO update (`MA_MEC.tex:194`, `equ:ViDi`)**: the displayed velocity update writes $\mathbf{v}_i(t + 1) = w \mathbf{v}_i(t + 1) + \cdots$ with $(t + 1)$ on the right-hand side instead of $\mathbf{v}_i(t)$; `Papers.arxiv_2403_11806.psoVelocityUpdate` takes the prior-step velocity $\mathbf{v}$ directly.
