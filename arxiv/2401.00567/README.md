# Mean Ergodic Theorems in $L^r(\mu)$ and $H^r(\mathbb{T})$, $0 < r < 1$ (`arXiv:2401.00567`)

Lean 4 formalization of the definitions, constructions, ergodic theorems, counterexamples, and
rates-of-convergence results from el Houcein el Abdalaoui and Michael Lin, *Mean ergodic theorems
in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$* (`arXiv:2401.00567`, compiled `main.tex` lines 1–1323
through `\end{document}`).

All formalized theorems, amended statements, and source refutations are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). **Upfront scope disclosure**: while all
Section 2 ($L^r$), Section 4 (Appendix by Guy Cohen), and inner-circle / direct-sum / Conze-type
Section 3 ($H^r$) results hold and are formalized in full (`Proposition \ref{kv}` repaired with
`[StandardBorelSpace X]` plus a cocountable counterexample without it), five boundary $H^r(\mathbb{T})$
claims in Section 3 are false for $g(t) = (1 - e^{it})^{-1} \in H^r(\mathbb{T})$ and coboundaries of
$(1 - e^{it})^{-s}$ ($1 < s < 1/r$, specifically $s = \frac{1}{2}(1 + 1/r)$). Counterexamples to those statements are formalized under standard
Lean axioms (see [Refuted Key Results](#refuted-key-results) and
`## Formalization Notes`), and their strictly dependent downstream deductions are omitted.

## Formalization Notes

All notes below refer to the compiled LaTeX source (`main.tex`,
lines 1–1323 up to `\end{document}`) of el Houcein el Abdalaoui and Michael Lin, *Mean ergodic
theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$* (`arXiv:2401.00567`). All formal proofs,
repairs, and refutations are machine-checked under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 3 Boundary Hardy-Space Claims (Refuted; `main.tex:669–672, 691–695, 801–825, 1016–1017, 1046–1068`)

Several boundary $H^r(\mathbb{T})$ statements in Section 3 ($0 < r < 1$, irrational circle
rotation $\theta_\alpha(t) \equiv t + 2\pi\alpha \pmod{2\pi}$ on $(0, 2\pi]$) fail for the explicit
boundary function
$$g(t) = (1 - e^{it})^{-1} \in H^r(\mathbb{T}) \qquad (0 < r < 1)$$
and for coboundaries of $g_s(t) = (1 - e^{it})^{-s}$ ($1 < s < 1/r$, specifically
$s = \frac{1}{2}(1 + 1/r)$). All refuted claims below are formally disproved under standard Lean
axioms in
`Papers/arxiv_2401_00567/HardyCounterexamples.lean` and
`Papers/arxiv_2401_00567/HardySatoCounterexample.lean`.

### 1.1 Taylor Partial Sums in $L^r(\mathbb{T})$ (`main.tex:669–672`, `arXiv:2401.00567`)

- **Source statement**: Lines 669–672 assert that for every $f(z) = \sum_{k=0}^\infty a_k z^k \in
  H^r(\mathbb{D})$ ($0 < r < 1$), the trigonometric partial sums $\sum_{k=0}^n a_k e^{ikt}$
  converge to $f(e^{it})$ in the $L^r(\mathbb{T})$ metric (citing Zygmund, Ch. VII, p. 284).
- **Note**: For $g(z) = (1 - z)^{-1} = \sum_{k=0}^\infty z^k \in H^r(\mathbb{D})$ ($0 < r <
  1$), the Taylor partial sums $P_n(t) = \sum_{k=0}^n e^{ikt}$ satisfy
  $$P_n(t) - g(e^{it}) = -\frac{e^{i(n+1)t}}{1 - e^{it}} \qquad (t \notin 2\pi\mathbb{Z}),$$
  so $|P_n(t) - g(e^{it})| \ge 1/2$ a.e. and
  $$\frac{1}{2\pi}\int_0^{2\pi} |P_n(t) - g(e^{it})|^r\,dt \ge 2^{-r} > 0 \qquad \forall n \ge 0.$$
  Note that $g$ *is* approximated in $L^r(\mathbb{T})$ by its Cesàro (Fejér) means, so
  $g(e^{it}) \in H^r(\mathbb{T})$, even though its Taylor partial sums diverge in $L^r(\mathbb{T})$.
- **Counterexample and formalization**: `Papers.arxiv_2401_00567.taylor_partial_sums_not_tendstoLr_one_sub_exp_inv`
  (`Papers/arxiv_2401_00567/HardyCounterexamples.lean`).

### 1.2 Boundary `Theorem \ref{Hp}` and `Remark 4` (`main.tex:691–695, 1046–1068`, `arXiv:2401.00567`)

- **Source statements**:
  - `Theorem \ref{Hp}` (`main.tex:691–695`) asserts that for $0 < r < 1$, irrational $\alpha$, and
    every $f \in H^r(\mathbb{T})$, there is a constant $a(f) \in \mathbb{C}$ such that
    $M_N(T_\alpha)f \to a(f)$ in $L^r(\mathbb{T})$.
  - `Remark 4` (`main.tex:1046–1068`) applies `Theorem \ref{Hp}` to $g(t) = (1 - e^{it})^{-1} \in
    H^r(\mathbb{T})$ to claim $M_n(T_\alpha)g \to 1$ in $L^r(\mathbb{T})$, hence $\lambda(E_{n,\alpha}) \to 0$
    and $(\lambda \times \lambda)(E_n) \to 0$ for every $\varepsilon > 0$, concluding that a
    subsequence converges to $1$ $\lambda \times \lambda$-a.e. and that the limiting distribution
    in Sinai–Ulcigrai [SU, Theorem 1] is $\delta_1$.
- **Note**: Because $|e^{it}| = 1$ implies $\mathrm{Re}((1 - e^{it})^{-1}) = 1/2$ whenever
  $e^{it} \neq 1$, every Cesàro average $M_N(T_\alpha)g$ ($N \ge 1$) satisfies
  $\mathrm{Re}(M_N(T_\alpha)g(t)) = 1/2$ a.e. Hence $|M_N(T_\alpha)g(t) - 1| \ge 1/2$ a.e., giving
  $$\frac{1}{2\pi}\int_0^{2\pi} |M_N(T_\alpha)g(t) - 1|^r\,dt \ge 2^{-r} > 0 \qquad \forall N \ge 1.$$
  Moreover, if $M_n(T_\alpha)g \to a$ in $L^r(\mathbb{T})$ for any constant $a \in \mathbb{C}$,
  continuity of $f \mapsto F(0)$ forces $a = g(0) = 1$, which is impossible. Consequently, for
  every $\varepsilon \in (0, 1/2)$ and $n \ge 1$, the `Remark 4` sets have full Lebesgue measure
  $\lambda(E_{n,\alpha}) = 1$ and $(\lambda \times \lambda)(E_n) = 1$, and for every strictly
  increasing subsequence $(n_j)$, $M_{n_j}(T_\alpha)g(e^{2\pi i x})$ fails to converge to $1$
  for $(\lambda \times \lambda)$-a.e. $(\alpha, x) \in [0, 1)^2$.
- **Scope note**: What the proof at `main.tex:758–797` establishes is the inner-circle mean
  ergodic theorem on $|z| = R < 1$ (`Papers.arxiv_2401_00567.hardy_inner_circle_tendstoUniformly`
  and `Papers.arxiv_2401_00567.hardy_inner_circle_mean_ergodic` in `HardyErgodic.lean`). In
  `Theorem \ref{Key}` (`main.tex:727–737`), replacing Taylor partial sums by $R < 1$ radial dilations
  gives a sound proof of the direct sum
  $H^r(\mathbb{T}) = \mathbb{C} \oplus \overline{(I - T_\alpha)H^r(\mathbb{T})}$
  (`Papers.arxiv_2401_00567.hardy_coboundary_direct_sum`).
- **Counterexample and formalization**: `Papers.arxiv_2401_00567.refute_hardy_boundary_mean_ergodic_and_remark4`
  (`Papers/arxiv_2401_00567/HardyCounterexamples.lean`).

### 1.3 `Corollary \ref{MET}` ($\Rightarrow$) and `Remark 1` on Closure (`main.tex:801–807, 1016–1017`, `arXiv:2401.00567`)

- **Source statements**: `Corollary \ref{MET}` (`main.tex:801–807`) claims that for $f \in
  H^r(\mathbb{T})$, $f \in \overline{(I - T_\alpha)H^r(\mathbb{T})}$ iff $M_n(T_\alpha)f \to 0$ in
  $L^r(\mathbb{T})$. `Remark 1` (`main.tex:1016–1017`) cites `Corollary \ref{MET}` to claim that
  every $f \in \overline{(I - T_\alpha)H^r(\mathbb{T})}$ satisfies $\liminf_{n\to\infty}
  |M_n(T_\alpha)f| = 0$ a.e.
- **Note**: For $0 < r < 1$ and irrational $\alpha$, $f(t) = (1 - e^{it})^{-1} - 1$ belongs
  to $\overline{(I - T_\alpha)H^r(\mathbb{T})}$ (as shown via `sub_eval_zero_inHardycoboundaryClosure`),
  yet $\mathrm{Re}(M_N(T_\alpha)f(t)) = -1/2$ a.e. for every $N \ge 1$. Therefore
  $$\frac{1}{2\pi}\int_0^{2\pi} |M_N(T_\alpha)f(t)|^r\,dt \ge 2^{-r} > 0 \quad (\forall N \ge 1),
    \qquad \liminf_{n\to\infty} |M_n(T_\alpha)f(t)| \ge \frac{1}{2} \quad \text{a.e.}$$
- **Scope note**: The reverse implication `Corollary \ref{MET}` ($\Leftarrow$) is sound and proved in
  `Papers.arxiv_2401_00567.inHardycoboundaryClosure_of_tendstoLr_cesaroAvg_zero_hardy`, and
  `Remark 1` is sound on the coboundary range $(I - T_\alpha)H^r(\mathbb{T})$
  (`Papers.arxiv_2401_00567.ae_liminf_norm_cesaroAvg_eq_zero_hardy`).
- **Counterexample and formalization**: `Papers.arxiv_2401_00567.refute_hardy_met_forward_and_remark1`
  (`Papers/arxiv_2401_00567/HardyCounterexamples.lean`).

### 1.4 `Theorem \ref{sato2}` ($\Rightarrow$) (`main.tex:818–825`, `arXiv:2401.00567`)

- **Source statement**: `Theorem \ref{sato2}` (`main.tex:818–825`) asserts that $f \in (I -
  T_\alpha)H^r(\mathbb{T})$ implies
  $$\sup_{N \ge 1} \int_0^{2\pi} \Big|\frac{1}{N}\sum_{n=1}^N \sum_{k=0}^{n-1}
    T_\alpha^k f(e^{it})\Big|^r\,dt < \infty \qquad \text{\eqref{gh}},$$
  deduced in `main.tex:924–933` from the refuted boundary `Theorem \ref{Hp}`.
- **Note**: For any $0 < r < 1$ and irrational $\alpha$, take $s = \frac{1}{2}(1 + 1/r) \in (1, 1/r)$ and
  let $g_s(z) = (1 - z)^{-s} \in H^r(\mathbb{D})$ with boundary value $g_s(e^{it})$ and
  coboundary $f = (I - T_\alpha)g_s \in (I - T_\alpha)H^r(\mathbb{T})$. Since
  $$\frac{1}{N}\sum_{n=1}^N \sum_{k=0}^{n-1} T_\alpha^k f = g_s - T_\alpha M_N(T_\alpha)g_s,$$
  along $N_m = \lfloor q_m / 2 \rfloor$ (with $q_m$ the continued-fraction convergent denominators
  of $\alpha$), Diophantine phase alignment on arcs of measure $\asymp q_m^{-1}$ yields
  $\int_0^{2\pi} |M_{N_m}(T_\alpha)g_s|^r\,dt \ge c \, q_m^{r(s-1)} \to \infty$, giving a counterexample to uniform
  $L^r$-boundedness under both $\frac{1}{N}\sum_{n=1}^N$ and $\frac{1}{N+1}\sum_{n=0}^N$.
- **Scope note**: The reverse implication `Theorem \ref{sato2}` ($\Leftarrow$) holds unconditionally
  (`Papers.arxiv_2401_00567.mem_hardyCoboundarySet_of_bddAbove_doubleBirkhoffSum`,
  `mem_hardyCoboundarySet_of_bddAbove_doubleBirkhoffSum'`), as does `Remark \eqref{Cob}`
  (`main.tex:935–945`) for single Birkhoff sums
  (`Papers.arxiv_2401_00567.remark_cob_birkhoff_of_mem_hardyCoboundarySet`,
  `Papers.arxiv_2401_00567.remark_cob_properties`).
- **Counterexample and formalization**: `Papers.arxiv_2401_00567.refute_hardy_sato2_forward`
  (`Papers/arxiv_2401_00567/HardySatoCounterexample.lean`), with standing non-vacuity witness
  `Papers.arxiv_2401_00567.exists_irrational_and_r_in_Ioo`.

---

### 2. Omitted Lebesgue / Standard Borel Hypothesis in `Proposition \ref{kv}` (`main.tex:395–399`)

- **Source statement**: `Proposition \ref{kv}` (`main.tex:395–399`) states the existence of
  $f \in \overline{(I - T)L^r}$ with $L^r$-divergent Cesàro averages for "an ergodic aperiodic
  measure preserving transformation $\theta$ of a probability space $(X, \Sigma, \mu)$", omitting the
  Lebesgue / standard Borel space assumption required by Kosloff–Volný [KV] (explicitly stated in
  `No-ae`, `conze2`, `delB`, `guy`, `no-rate`, and `delB1`).
- **Counterexample without standard Borel space**: On $(\mathbb{R},
  \mathrm{countableCocountable}\ \mathbb{R}, \mathrm{cocountableMeasure}\ \mathbb{R})$ with unit
  shift $\theta(x) = x + 1$, the system is an ergodic, aperiodic, measure-preserving probability
  space, yet every measurable function is a.e. constant. Hence every $f \in \overline{(I - T)L^r}$
  vanishes a.e. and satisfies $M_n(T)f \to 0$ both in $L^r$ and a.e.
- **Formal resolution**:
  - Amended statement with `[StandardBorelSpace X]`:
    `Papers.arxiv_2401_00567.exists_inCoboundaryClosure_cesaroAvg_not_lr_or_ae_convergent`
    (`Papers/arxiv_2401_00567/LrKosloffVolny.lean`).
  - Cocountable counterexample:
    `Papers.arxiv_2401_00567.cocountable_real_shift_inCoboundaryClosure_eq_zero` and
    `Papers.arxiv_2401_00567.cocountable_real_shift_counterexample_kv`
    (`Papers/arxiv_2401_00567/LrKosloffVolny.lean`).

---

### 3. Minor Indexing and Notation Notes in Proofs (`main.tex`)

- **`Proof of Proposition \ref{major}` (`main.tex:274–275`)**: Line 275 writes
  $\mu(\hat X_j) > 1 - 2\varepsilon_{2j+1}$ alongside $\hat X_{2j+1}$; the Lean proof in
  `LrMajorTower.lean` / `LrMajorExample.lean` maintains consistent stage indexing throughout.
- **`Proof of Theorem \ref{Key}` (`main.tex:735–736`)**: Line 735 writes
  $\frac{1}{N}\sum_{n=1}^{N-1}$ with $n$ starting at $1$ rather than $0$; the Cesàro average
  `cesaroAvg` uses the $N$-term sum $\frac{1}{N}\sum_{k=0}^{N-1}$ (a difference of $O(1/N) \to 0$).
- **`Proof of Theorem \ref{sato2}` (`main.tex:901`)**: Line 901 writes $-\frac{N+1}{2}a_0$ after
  substituting $(I - T)g + a_0 = f$, whereas telescoping produces $+\frac{N+1}{2}a_0$; the triangle
  inequality in lines 906–915 uses only $|a_0|$, leaving the estimate unaffected.
- **`Proof of Proposition \ref{Hr-ConzeII}` (`main.tex:1007`)**: Line 1007 drops the $2\pi$ factor in
  $|1 - e^{i(\ell_n(x)\alpha + x)}|$ (using the $2\pi$-scaled phase from line 1002) and writes
  $\ell_n(x) \in [0, q_n]$ instead of $[1, q_n]$ when dividing by $\ell_n(x)$; the formalization
  proves $1 \le \ell_n(x) \le q_n$ (`exists_convergent_hit_Ico` in `HardyConzeExamples.lean`).

## Source & Attribution

- **Title**: *Mean ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$*
- **Author(s)**: el Houcein el Abdalaoui, Michael Lin
- **Copyright**: Copyright © 2023 el Houcein el Abdalaoui, Michael Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.00567 (`arXiv:2401.00567`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the following compiled
Section 3 claims in `arXiv:2401.00567` are disproved on canonical $H^r(\mathbb{T})$ carriers under
all standing hypotheses. See `## Formalization Notes` for full details.

- **Section 3 claim on Taylor partial sums (main.tex:670)** (`arXiv:2401.00567`): refuted by `Papers.arxiv_2401_00567.taylor_partial_sums_not_tendstoLr_one_sub_exp_inv` (`Papers/arxiv_2401_00567/HardyCounterexamples.lean`), proving that $(1 - z)^{-1} \in H^r(\mathbb{D})$ ($0 < r < 1$) has Taylor partial sums bounded away from its radial boundary limit in $L^r(\mathbb{T})$ by $2^{-r} > 0$.
  - Downstream results not formalized (depend on refuted Taylor partial sum claim at main.tex:670): the Taylor-partial-sum approximation step in Proof of `\ref{Key}` (main.tex:727–737; proved unconditionally instead via $R < 1$ radial approximation by `sub_eval_zero_inHardycoboundaryClosure`) and the boundary derivation in Proof of `\ref{Hp}` (main.tex:758–797; the sound inner-circle $|z| = R < 1$ result is proved by `hardy_inner_circle_mean_ergodic`).

- **Theorem 3.2 (main.tex:691)** (`\ref{Hp}`, `arXiv:2401.00567`): refuted on the boundary $\mathbb{T}$ by `Papers.arxiv_2401_00567.refute_hardy_boundary_mean_ergodic_and_remark4` (`Papers/arxiv_2401_00567/HardyCounterexamples.lean`), proving for every $0 < r < 1$ and irrational $\alpha$ that $g(t) = (1 - e^{it})^{-1} \in H^r(\mathbb{T})$ satisfies $d_r(M_N(T_\alpha)g, 1) \ge 2^{-r}$ for all $N \ge 1$ and $(M_n(T_\alpha)g)$ converges to no constant in $L^r(\mathbb{T})$.
  - Downstream results not formalized (depend on refuted `\ref{Hp}` at main.tex:691): the boundary $L^r(\mathbb{T})$ mean ergodic claim (`\ref{Hp}`, main.tex:691–695) and its invocation in Remark `\eqref{Cob}` (main.tex:942–943; proved directly via `\ref{sato}` in `remark_cob_properties`).

- **Remark 4 (main.tex:1046)** (`arXiv:2401.00567`): refuted by `Papers.arxiv_2401_00567.refute_hardy_boundary_mean_ergodic_and_remark4` (`Papers/arxiv_2401_00567/HardyCounterexamples.lean`), proving for every $0 < r < 1$, irrational $\alpha$, $\varepsilon \in (0, 1/2)$, and $n \ge 1$ that $\lambda(E_{n,\alpha}) = 1$ and $(\lambda\times\lambda)(E_n) = 1$, and that every strictly increasing subsequence fails to converge to $1$ a.e. on $[0, 1)^2$.
  - Downstream results not formalized (depend on refuted Remark 4 at main.tex:1046): the claims $\lambda(E_{n,\alpha}) \to 0$, $(\lambda\times\lambda)(E_n) \to 0$, and the deduction that the Sinai–Ulcigrai limiting distribution is $\delta_1$ (main.tex:1056–1068).

- **Corollary 3.4 (main.tex:801)** (`\ref{MET}`, $\Rightarrow$) and **Remark 1 (main.tex:1016)** (`arXiv:2401.00567`): refuted by `Papers.arxiv_2401_00567.refute_hardy_met_forward_and_remark1` (`Papers/arxiv_2401_00567/HardyCounterexamples.lean`), proving that $f(t) = (1 - e^{it})^{-1} - 1$ lies in $\overline{(I - T_\alpha)H^r(\mathbb{T})}$ yet satisfies $d_r(M_N(T_\alpha)f, 0) \ge 2^{-r}$ for all $N \ge 1$ and $\liminf_{n\to\infty} |M_n(T_\alpha)f| \ge 1/2$ a.e.
  - Downstream results not formalized (depend on refuted `\ref{MET}` at main.tex:801 and Remark 1 at main.tex:1016): the ($\Rightarrow$) implication of `\ref{MET}` (main.tex:803–806) and the extension of Remark 1 (main.tex:1016–1017) to the closure $\overline{(I - T_\alpha)H^r(\mathbb{T})}$ (both `\ref{MET}` ($\Leftarrow$) and Remark 1 on the non-closed range $(I - T_\alpha)H^r(\mathbb{T})$ are proved).

- **Theorem 3.5 (main.tex:818)** (`\ref{sato2}`, $\Rightarrow$, `arXiv:2401.00567`): refuted by `Papers.arxiv_2401_00567.refute_hardy_sato2_forward` (`Papers/arxiv_2401_00567/HardySatoCounterexample.lean`), proving for every $0 < r < 1$ and irrational $\alpha$ the existence of $f \in (I - T_\alpha)H^r(\mathbb{T})$ whose double Birkhoff averages have unbounded $L^r(\mathbb{T})$ moments (`\eqref{gh}`).
  - Downstream results not formalized (depend on refuted `\ref{sato2}` at main.tex:818): the ($\Rightarrow$) implication of `\ref{sato2}` (main.tex:820–824; the reverse implication `\ref{sato2}` ($\Leftarrow$) and Remark `\eqref{Cob}` are proved).

## Mathematical Scope

### Section 2 ($L^r(\mu)$, $0 < r < 1$) and Section 4 (Appendix by Guy Cohen)
- **Metric & ergodic basics (`Defs.lean`, `LrErgodic.lean`)**: `MemLr`, `lrDist`, `TendstoLr`,
  `koopman`, `cesaroAvg`, `coboundarySet`, `InCoboundaryClosure`; `Lemma \ref{limit}`
  (`tendstoLr_cesaroAvg_invariant`, `tendstoLr_cesaroAvg_ae_const_of_ergodic`), Corollary
  (`tendstoLr_cesaroAvg_sub_limit_zero`), `Theorem \ref{main1}`
  (`tendstoLr_cesaroAvg_zero_of_mem_coboundary`, `inCoboundaryClosure_of_tendstoLr_cesaroAvg_zero`),
  a.e. `liminf` remark (`ae_liminf_norm_cesaroAvg_eq_zero`, with `IsCoboundedUnder (· ≥ ·)`), and
  `Proposition \ref{rho-powers}` (`ae_tendsto_cesaroAvg_geom_zero`).
- **Sato's characterization (`LrSatoHelpers.lean`, `LrSato.lean`)**: `Theorem \ref{sato}` (`\label{GH}`,
  `mem_coboundarySet_iff_bddAbove_birkhoffSum`).
- **Non-invertible Rokhlin towers and a.e. divergence (`RokhlinNoninvertible.lean`,
  `LrDivergence.lean`)**: `exists_noninvertible_rokhlin_tower` (via `BilateralExtension`),
  `Proposition \ref{conze2}` (`exists_integrable_rpow_limsup_infinite`), `Proposition \ref{No-ae}`
  (`exists_coboundary_cesaroAvg_not_ae_convergent`), `Theorem \ref{LJB}`
  (`delJunco_rosenblatt_dense_gdelta`), `Proposition \ref{delB}`
  (`dense_gdelta_rpow_limsup_infinite`), and `Proposition \ref{conze}`
  (`exists_integrable_rpow_limsup_infinite_irrational`).
- **Appendix by Guy Cohen (`LrRates.lean`)**: `Proposition \ref{guy}`
  (`exists_integrable_weighted_limsup_infinite`), `Corollary \ref{no-rate}`
  (`exists_l1_coboundary_no_rate`), and `Proposition \ref{delB1}`
  (`dense_gdelta_weighted_limsup_infinite`).
- **Kosloff–Volný counterexample (`LrKosloffVolny.lean`)**: repaired `Proposition \ref{kv}` + Remark
  with `[StandardBorelSpace X]` (`exists_inCoboundaryClosure_cesaroAvg_not_lr_or_ae_convergent`),
  plus the sharpness counterexample showing failure on
  $(\mathbb{R}, \mathrm{countableCocountable}\ \mathbb{R}, \mathrm{cocountableMeasure}\ \mathbb{R})$
  with $\theta(x) = x + 1$ (`cocountable_real_shift_inCoboundaryClosure_eq_zero`,
  `cocountable_real_shift_counterexample_kv`; see `## Formalization Notes`).
- **Buczolich–Major and circle coboundaries (`LrMajorTower.lean`, `LrMajorExample.lean`,
  `LrCircleExamples.lean`)**: `Proposition \ref{major}` + Remark
  (`exists_irrational_rotations_tendstoLr_one_zero`, `_complex`), `Lemma \ref{WCT}`
  (`inCoboundaryClosure_circle_eq_of_irrational`), `Proposition \ref{example}`
  (`one_mem_inCoboundaryClosure_unitAddCircle`, `_complex`, `_circleRot`), and non-degeneracy
  (`one_notMem_coboundarySet_circleRot`, `one_notMem_inCoboundaryClosure_circleRot_one`).

### Section 3 ($H^r(\mathbb{T})$, $0 < r < 1$)
- **Foundations (`HardyRadial.lean`, `HardyMajorant.lean`, `HardyH2Boundary.lean`,
  `HardyConvergence.lean`, `HardyFatou.lean`, `HardyCircleAux.lean`, `HardyCobounded.lean`)**:
  `Lemma \ref{MSO}` (`hardy_pointwise_bound`), `H^2` holomorphic majorants
  (`exists_h2_majorant_on_ball`), Duren Theorem 2.6 radial $L^r$ convergence
  (`hardy_radial_tendstoLr`, `hardy_disk_mean_le_boundary`), Fatou radial limits
  (`hardy_ae_radial_limit_of`, `hardy_ae_radial_limit`), `Remark 3` (`one_sub_inv_inHardySpace`,
  `one_sub_exp_inv_memCircleHardy`), and `cobounded_cesaroAvg_ae`.
- **Sound Section 3 theorems (`HardyErgodic.lean`, `HardyConzeExamples.lean`)**: `Theorem \ref{Key}`
  (`one_notMem_inHardycoboundaryClosure`, `sub_eval_zero_inHardycoboundaryClosure`,
  `hardy_coboundary_direct_sum`), inner-circle `Theorem \ref{Hp}`
  (`hardy_inner_circle_tendstoUniformly`, `hardy_inner_circle_mean_ergodic`), `Corollary \ref{MET}`
  ($\Leftarrow$, `inHardycoboundaryClosure_of_tendstoLr_cesaroAvg_zero_hardy`), `Theorem \ref{sato2}`
  ($\Leftarrow$, `mem_hardyCoboundarySet_of_bddAbove_doubleBirkhoffSum`, `_'`), `Remark \eqref{Cob}`
  (`remark_cob_birkhoff_of_mem_hardyCoboundarySet`, `remark_cob_properties`,
  `remark_cob_properties_periodic`), `Remark 1` on
  $(I - T_\alpha)H^r(\mathbb{T})$ (`ae_liminf_norm_cesaroAvg_eq_zero_hardy`, with
  `IsCoboundedUnder (· ≥ ·)`), `Remark 2`
  (`ae_tendsto_cesaroAvg_geom_zero_hardy`), `Proposition \ref{Hr-ConzeII}`
  (`exists_hardyCoboundary_cesaroAvg_not_ae_convergent`), and `Proposition \ref{Hr-Conze}`
  (`exists_hardyCoboundary_half_cesaroAvg_not_ae_convergent`).
- **Boundary refutations (`HardyCounterexamples.lean`, `HardySatoCounterexample.lean`)**: listed in
  [Refuted Key Results](#refuted-key-results) and `## Formalization Notes` (with
  standing non-vacuity witness `exists_irrational_and_r_in_Ioo`).

## Module Structure

- `Papers/arxiv_2401_00567.lean`: root barrel module re-exporting all 22 modules in
  `namespace Papers.arxiv_2401_00567`.
- `Papers/arxiv_2401_00567/Defs.lean`: core $L^r(\mu)$, Koopman, Cesàro, coboundary, and
  $H^r(\mathbb{T})$ definitions.
- `Papers/arxiv_2401_00567/LrErgodic.lean`: `Lemma \ref{limit}`, Corollary, `Theorem \ref{main1}`,
  a.e. `liminf`, and `Proposition \ref{rho-powers}`.
- `Papers/arxiv_2401_00567/LrSatoHelpers.lean`, `LrSato.lean`: `Theorem \ref{sato}`.
- `Papers/arxiv_2401_00567/RokhlinNoninvertible.lean`: non-invertible Rokhlin lemma,
  `Proposition \ref{conze2}`, `Proposition \ref{No-ae}`.
- `Papers/arxiv_2401_00567/LrDivergence.lean`: `Proposition \ref{conze}`, `Theorem \ref{LJB}`,
  `Proposition \ref{delB}`.
- `Papers/arxiv_2401_00567/LrRates.lean`: Guy Cohen Appendix (`Proposition \ref{guy}`,
  `Corollary \ref{no-rate}`, `Proposition \ref{delB1}`).
- `Papers/arxiv_2401_00567/LrKosloffVolny.lean`: repaired `Proposition \ref{kv}` + cocountable
  sharpness counterexample.
- `Papers/arxiv_2401_00567/LrMajorTower.lean`, `LrMajorExample.lean`, `LrCircleExamples.lean`:
  `Proposition \ref{major}`, `Lemma \ref{WCT}`, `Proposition \ref{example}`.
- `Papers/arxiv_2401_00567/HardyRadial.lean`, `HardyMajorant.lean`, `HardyH2Boundary.lean`,
  `HardyConvergence.lean`, `HardyFatou.lean`, `HardyCircleAux.lean`, `HardyCobounded.lean`:
  `Lemma \ref{MSO}`, Fatou limits, Duren radial $L^r$ convergence, circle transport, `Remark 3`,
  and coboundedness.
- `Papers/arxiv_2401_00567/HardyCounterexamples.lean`, `HardySatoCounterexample.lean`:
  boundary refutations of Section 3 claims and `Theorem \ref{sato2}` ($\Rightarrow$).
- `Papers/arxiv_2401_00567/HardyErgodic.lean`: `Theorem \ref{Key}`, inner-circle
  `Theorem \ref{Hp}`, `Corollary \ref{MET}` ($\Leftarrow$), `Theorem \ref{sato2}` ($\Leftarrow$),
  `Remark \eqref{Cob}`.
- `Papers/arxiv_2401_00567/HardyConzeExamples.lean`: `Remark 1` (on coboundary range),
  `Remark 2`, `Proposition \ref{Hr-ConzeII}`, `Proposition \ref{Hr-Conze}`.
- `## Formalization Notes`: statement discrepancies and formalization notes.
