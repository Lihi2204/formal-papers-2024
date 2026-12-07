# The Riemann–Liouville Fractional Integral in Bochner–Lebesgue Spaces III (`arXiv:2408.10180`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of P. M. de Carvalho-Neto and R. Fehlberg Júnior, *The Riemann-Liouville
fractional integral in Bochner-Lebesgue spaces III* (`arXiv:2408.10180`), in `namespace
Papers.arxiv_2408_10180` and exported via `Papers/arxiv-2408.10180.lean`. Every compiled
definition, remark, proposition, lemma, theorem, and corollary of
`main.tex` is formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external or custom axioms (`0`
megatheorems). In addition, Section 6's first question (`main.tex:644`) is answered constructively
by exhibiting an explicit function in $L^p(t_0, t_1; X)$ whose critical fractional integral
$J_{t_0, t}^{1/p} f$ is essentially unbounded on $(t_0, t_1)$, while Section 6's second open
question (`main.tex:646`, whether $J_{t_0, t}^{1/p}(L^p(t_0, t_1; X)) \not\subset K_\gamma(t_0, t_1; X)$
for $0 \le \gamma < (p - 1)/p$) remains open in the source paper and is not claimed here.

## Formalization Notes

The notes below record statement discrepancies, notational clarifications, and proof adjustments
encountered while formalizing P. M. de Carvalho-Neto and R. Fehlberg Júnior, *The
Riemann-Liouville fractional integral in Bochner-Lebesgue spaces III* (`arXiv:2408.10180`, DOI
`10.1016/j.jmaa.2024.129023`, compiled source `main.tex`) in Lean 4
under standard Lean axioms. All counterexample witnesses below are constructed on bounded open
intervals $(t_0, t_1)$ with $t_0 < t_1$ and Banach-space targets $X$ satisfying the manuscript's
standing assumptions (`main.tex:90`).

### 1. Ceiling Notation $[\alpha]$ in Definition 5 and the $\alpha = 0$ Case of Remark 9 (`main.tex:149, 188`)

- **Source statement**: Definition 5 (`main.tex:145–150`) defines the weak Riemann–Liouville
  fractional derivative as $D_{t_0, t}^\alpha f = \frac{\mathrm{d}^{[\alpha]}}{\mathrm{d}t^{[\alpha]}}[J_{t_0, t}^{[\alpha] - \alpha} f]$
  and states in prose (`main.tex:149`) that $[\cdot]$ denotes "the least integer greater than
  $\alpha$" (i.e., $\lfloor \alpha \rfloor + 1$). Remark 6(i) (`main.tex:156–160`) then writes
  $D_{t_0, t}^k f = \frac{\mathrm{d}^k}{\mathrm{d}t^k}[J_{t_0, t}^0 f] = f^{(k)}$
  for $k \in \mathbb{N}$, and Remark 9 (`main.tex:187–190`) states that for $\alpha \in \mathbb{N}$
  and $p \ge 1$, $W_{RL}^{\alpha, p}(t_0, t_1; X) = W^{\alpha, p}(t_0, t_1; X)$ with equal norms.
- **Note**:
  1. If $[\alpha]$ were $\lfloor \alpha \rfloor + 1$, then at integer order $\alpha = 1$ one would
     have $[1] = 2$ and $[1] - 1 = 1 \ne 0$, so $J_{0, t}^{[1] - 1} 1(1/2) = 1/2 \ne 1 = J_{0, t}^0 1(1/2)$,
     contradicting Remark 6(i), Remark 9, and Theorem 10 (`main.tex:200–206`). Every mathematical
     argument in Sections 2 and 3 uses the standard ceiling $\lceil \alpha \rceil$ (the least
     integer greater than or equal to $\alpha$).
  2. Whereas Definition 2 (`main.tex:104`) writes $\mathbb{N}^* := \{1, 2, \ldots\}$ and
     Definition 7 (`main.tex:175`) restricts $W_{RL}^{\alpha, p}$ to
     $\alpha > 0$, Remark 9 (`main.tex:188`) writes $\alpha \in \mathbb{N}$. If $0 \in \mathbb{N}$
     is included, the norm formula of Proposition 8 (`main.tex:180`) evaluates at $\alpha = 0$ to
     $\|f\|_{W^{0, p}} + \|D_{t_0, t}^0 f\|_{L^p} = 2\|f\|_{L^p} \ne \|f\|_{W^{0, p}}$ for any
     nonzero $f$.
- **Lean witnesses and resolution**:
  - `Papers.arxiv_2408_10180.riemannLiouvilleIntegralExt_floor_add_one_sub_ne_zero` (on $(0, 1)$
    with $X = \mathbb{R}$) and
    `Papers.arxiv_2408_10180.bochnerRLSobolev_zero_norm_ne_bochnerWkp_zero_norm` (showing
    $\|1\|_{W_{RL}^{0, 1}(0, 1; \mathbb{R})} = 2 \ne 1 = \|1\|_{W^{0, 1}(0, 1; \mathbb{R})}$).
  - `Papers.arxiv_2408_10180.HasWeakRLDerivOn` and `Papers.arxiv_2408_10180.MemRLSobolev` use
    `⌈α⌉₊`, and `Papers.arxiv_2408_10180.bochnerRLSobolevNatLinearIsometryEquiv` establishes the
    linear isometric isomorphism $W_{RL}^{k, p}(t_0, t_1; X) \simeq_{li} W^{k, p}(t_0, t_1; X)$ for
    all $k \ge 1$ and $1 \le p \le \infty$.

### 2. Case Split for $\alpha \ge 2$ in the Proof of Theorem 11 (`main.tex:234, 253`)

- **Source argument**: In the proof of Theorem 11 (`main.tex:224–260`), item (ii) treats
  $\alpha < \eta_1 \le 2$ and item (iii) treats $\max\{\alpha, 2\} < \eta_1$, arguing that
  $J_{0, t}^\alpha(L^1(0, 1; \mathbb{R})) \subseteq W_{RL}^{\eta_1, 1}(0, 1; \mathbb{R})$ would
  imply $J_{0, t}^\alpha(L^1(0, 1; \mathbb{R})) \subseteq W_{RL}^{2, 1}(0, 1; \mathbb{R})$,
  "which would contradicts item (ii)".
- **Note**: When $\alpha \ge 2$, the range $\alpha < \eta_1 \le 2$ of item (ii) is empty,
  and $J_{0, t}^\alpha(L^1(0, 1; \mathbb{R})) \subseteq W_{RL}^{2, 1}(0, 1; \mathbb{R})$ actually
  holds by Theorem 10 (`main.tex:197`) combined with Remark 9 (`main.tex:188`) and Sobolev order
  monotonicity ($2 \le \lceil \alpha \rceil - 1$ for $\alpha > 2$, or $\alpha = 2$ directly).
- **Lean resolution**: Theorem 11 itself holds for all $\alpha \ge 1$, $\eta_1 \ge \alpha$,
  $\eta_2 \ge 1$ with $\eta_1 + \eta_2 > \alpha + 1$ (on nontrivial $X$ with $t_0 < t_1$). In
  `Papers.arxiv_2408_10180.exists_lp_one_not_memRLSobolev_riemannLiouvilleIntegral` and
  `Papers.arxiv_2408_10180.not_range_riemannLiouvilleLpCLM_subset_rlSobolevSubmodule`, the
  $\eta_1 > \alpha$ branch is proved uniformly for all $\alpha \ge 1$ via a shifted power witness
  $(t - t_0)^\gamma$ with $-1 < \gamma < \min(0, \lceil \eta_1 \rceil - 1 - \alpha)$ when
  $\eta_1 > \lceil \alpha \rceil$ and $-1 < \gamma < \eta_1 - \alpha - 1$ when
  $\alpha < \eta_1 \le \lceil \alpha \rceil$.

### 3. Interior Pole of the Johnson–Neugebauer Expression and Bounded-Interval $BMO \subseteq L^p$ in Remark 15 (`main.tex:313–319`)

- **Source statement**: Remark 15 (`main.tex:313–319`), citing R. L. Johnson and C. J. Neugebauer,
  *Properties of BMO functions whose reciprocals are also BMO*, Z. Anal. Anwendungen 12(1) (1993),
  3–11, Remark (2) of Theorem 3, defines
  $$\phi(t) = \max\{\log(1/t), 1/\log(t e^2)\}$$
  on $(0, 1)$, states that $\phi \in BMO(0, 1; \mathbb{R})$ while $\phi \notin L^p(0, 1; \mathbb{R})$,
  and concludes that $BMO(t_0, t_1; X) \not\subseteq L^p(t_0, t_1; X)$ for $1 \le p < \infty$.
- **Note**:
  1. In Johnson and Neugebauer (1993), the reciprocal-logarithm construction is restricted away from
     the zero of $\log$ (or taken on $\mathbb{R}_+$ with truncation). On $(0, 1)$, the argument
     $t e^2$ crosses $1$ at the interior point $t = e^{-2} \in (0, 1)$, where
     $1/\log(t e^2) \sim e^{-2}/(t - e^{-2})$ has a non-integrable first-order pole. Consequently
     $\phi \notin L^1_{\mathrm{loc}}(0, 1)$ and therefore $\phi \notin BMO(0, 1; \mathbb{R})$ by
     Definition 12 (`main.tex:270`).
  2. On any bounded open interval $(t_0, t_1)$, every $f \in BMO(t_0, t_1; X)$ is globally
     integrable on $(t_0, t_1)$ and, by the John–Nirenberg inequality, satisfies
     $BMO(t_0, t_1; X) \subseteq \bigcap_{r \ge 1} L^r(t_0, t_1; X)$, so
     $BMO(t_0, t_1; X) \subseteq L^p(t_0, t_1; X)$ in fact *holds* for every finite exponent
     $1 \le p < \infty$ (unlike $BMO(\mathbb{R})$, where $\log\lvert t\rvert$ fails global $L^p$
     integrability at infinity). Non-inclusion on $(t_0, t_1)$ holds at $p = \infty$.
- **Lean witnesses and resolution**:
  - `Papers.arxiv_2408_10180.not_locallyIntegrableOn_johnsonNeugebauerFun` and
    `Papers.arxiv_2408_10180.not_memIntervalBMO_johnsonNeugebauerFun` prove that
    $\max\{\log(1/t), 1/\log(t e^2)\}$ is neither locally integrable nor in $BMO(0, 1; \mathbb{R})$.
  - `Papers.arxiv_2408_10180.intervalBMOSubmodule_le_interAllLpSubmodule` and
    `Papers.arxiv_2408_10180.intervalBMOSubmodule_le_lpSubmodule` prove
    $BMO(t_0, t_1; X) \subseteq L^p(t_0, t_1; X)$ for all $1 \le p < \infty$, while
    `Papers.arxiv_2408_10180.not_intervalBMOSubmodule_le_lpSubmodule_top` records
    $BMO(t_0, t_1; X) \not\subseteq L^\infty(t_0, t_1; X)$ on nontrivial Banach spaces for
    $t_0 < t_1$.

### 4. Seminorm $[\cdot]_{BMO}$ versus Norm $\|\cdot\|_{BMO}$ and Uniform Constant in Proposition 16, Theorem 17, Theorem 25, and Theorem 27 (`main.tex:329–350, 474, 500`)

- **Source statements**: Definition 12 (`main.tex:272`) defines only the oscillation seminorm
  $[f]_{BMO(t_0, t_1; X)}$, which vanishes on constants (`main.tex:286`). Proposition 16
  (Eq. (3), `main.tex:329, 333, 338`), Theorem 17 (Eq. (4), `main.tex:350`),
  Theorem 25 (`main.tex:470, 474`), and Theorem 27 (`main.tex:500`) write
  $\|f\|_{BMO(t_0, t_1; X)}$. In particular, Theorem 17 states that for any $r \ge 1$ and
  $f \in BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X)$, there exists $C > 0$ (citing J. Chen and X. Zhu,
  *A note on BMO and its application*, J. Math. Anal. Appl. 303 (2005), 696–698, Theorem 2) such
  that
  $$\|f\|_{L^r(t_0, t_1; X)} \le C r \|f\|_{L^1(t_0, t_1; X)}^{1/r} \|f\|_{BMO(t_0, t_1; X)}^{1 - 1/r}.$$
- **Note**:
  1. On $\mathbb{R}^n$ (the setting of Chen and Zhu 2005), $f \in L^1(\mathbb{R}^n)$ forces the
     only constant function in $BMO(\mathbb{R}^n) \cap L^1(\mathbb{R}^n)$ to be $0$. On a bounded
     interval $(t_0, t_1)$ with $t_0 < t_1$, nonzero constant functions $f(t) \equiv x \ne 0$ belong
     to $BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X)$ and satisfy $[x]_{BMO(t_0, t_1; X)} = 0$ while
     $\|x\|_{L^r(t_0, t_1; X)} = (t_1 - t_0)^{1/r}\|x\|_X > 0$, so replacing $\|f\|_{BMO}$ by
     $[f]_{BMO}$ makes Eq. (4) fail for every $r > 1$ and every $C \in \mathbb{R}$.
  2. In Theorem 17 (`main.tex:348`), writing "for any $r \ge 1$ and $f \in BMO \cap L^1$, there
     exists $C > 0$" places $\exists C$ after $\forall r, f$, whereas the proof of Theorem 25
     (`main.tex:468–475`) takes the supremum over $r \ge 1$ with a single constant $C$ independent
     of $r$.
- **Lean witnesses and resolution**:
  - `Papers.arxiv_2408_10180.exists_const_not_norm_toLp_le_mul_intervalBMOSeminorm` and
    `Papers.arxiv_2408_10180.not_exists_norm_toLp_le_mul_intervalBMOSeminorm` refute the
    bare-seminorm version of Eq. (4) for all $r > 1$ when $t_0 < t_1$ and `[Nontrivial X]`.
  - Proposition 16 (Eq. (3)) is formalized directly in terms of `[f]_{BMO}` (`intervalBMOSeminorm`) in
    `Papers.arxiv_2408_10180.measure_lt_norm_sub_intervalAvg_le` and
    `Papers.arxiv_2408_10180.setIntegral_norm_sub_intervalAvg_rpow_le` (handling $[f]_{BMO} = 0$
    without division by zero).
  - Defining the full norm $\|f\|_{BMO(t_0, t_1; X)} := \|f\|_{L^1(t_0, t_1; X)} + [f]_{BMO(t_0, t_1; X)}$
    (`Papers.arxiv_2408_10180.intervalBMONorm`), `Papers.arxiv_2408_10180.norm_toLp_le_chenZhu`
    and `Papers.arxiv_2408_10180.exists_pos_chenZhu_ineq` prove Eq. (4) with an explicit
    constant `chenZhuConst t₀ t₁ > 0` uniform in all $r \ge 1$ and all $f \in BMO \cap L^1$, which
    then feeds directly into Theorem 25 (`Papers.arxiv_2408_10180.krNorm_le_chenZhuConst_mul_intervalBMONorm`
    and `Papers.arxiv_2408_10180.krNorm_le_chenZhuConst_mul_one_add_mul_one_add`).
  - In Theorem 27 (`Papers.arxiv_2408_10180.BMOInterKR`), since $\|\phi\|_{L^1} \le \|\phi\|_{K_\gamma}$,
    $[\phi]_{BMO} + \|\phi\|_{K_\gamma}$ is already a complete Banach-space norm equivalent within
    factor $2$ to $\|\phi\|_{BMO} + \|\phi\|_{K_\gamma}$
    (`Papers.arxiv_2408_10180.BMOInterKR.norm_le_intervalBMONorm_add_krNorm`,
    `Papers.arxiv_2408_10180.BMOInterKR.intervalBMONorm_add_krNorm_le_two_mul_norm`).

### 5. Vector Norm Factor $\|x\|_X$ and Nonzero Condition $x \ne 0$ in Lemma 23 (`main.tex:430–437`)

- **Source statement**: Lemma 23 (`main.tex:430–437`) lets $x \in X$ and
  $\gamma > 0$, defines $\phi_\gamma(t) = [\log(1/t)]^\gamma x$ on $(0, 1)$, and states
  $\|\phi_\gamma\|_{K_\sigma(0, 1; X)} = \Gamma(\gamma + 1)$ if $\sigma \ge \gamma$ and $\infty$ if
  $0 < \sigma < \gamma$ (in `main.tex:443`, the factor $\|x\|_X$ appears on the middle expression
  $\|x\|_X \sup\{r^{-\sigma}[\Gamma(r\gamma + 1)]^{1/r} : r \ge 1\}$ and is dropped after the final
  equals sign).
- **Note**: For $\sigma \ge \gamma$, $\|\phi_\gamma\|_{K_\sigma(0, 1; X)} = \Gamma(\gamma + 1)\|x\|_X$,
  which differs from $\Gamma(\gamma + 1)$ whenever $\|x\|_X \ne 1$; for $0 < \sigma < \gamma$,
  divergence requires $x \ne 0$, since at $x = 0$ one has $\phi_\gamma \equiv 0$ and
  $\|\phi_\gamma\|_{K_\sigma(0, 1; X)} = 0 < \infty$.
- **Lean witnesses and resolution**:
  - `Papers.arxiv_2408_10180.krNorm_logInvPowVec_ne_Gamma` (taking $X = \mathbb{R}$, $x = 2$) and
    `Papers.arxiv_2408_10180.krENorm_logInvPowVec_zero_ne_top` (taking $x = 0$).
  - `Papers.arxiv_2408_10180.krNorm_logInvPowVec_of_ge` proves
    $\|\phi_\gamma\|_{K_\sigma(0, 1; X)} = \Gamma(\gamma + 1)\|x\|_X$ for $\sigma \ge \gamma$, and
    `Papers.arxiv_2408_10180.krENorm_logInvPowVec_of_lt` proves divergence for $0 < \sigma < \gamma$
    under $x \ne 0$.

### 6. Subinterval Mean-Oscillation Estimate in the Proof of Theorem 29 (`main.tex:578, 590–591`)

- **Source argument**: Theorem 29 (`main.tex:567–572`) states that for $p > 1$
  and $f \in L^p(t_0, t_1; X)$,
  $$[J_{t_0, t}^{1/p} f]_{BMO(t_0, t_1; X)} \le \frac{4}{\Gamma(1/p + 1)} \|f\|_{L^p(t_0, t_1; X)}.$$
  In its proof, line 578 bounds $\frac{1}{b - a} \int_a^b \|J_{t_0, t}^{1/p} f(t) - \mathrm{avg}_{[a, b]}(J_{t_0, \cdot}^{1/p} f)\|_X\,\mathrm{d}t$
  by $\frac{2}{b - a} \int_a^b \|J_{t_0, t}^{1/p} f(t)\|_X\,\mathrm{d}t$, and lines 590–591 bound
  the far integral $\int_{t_0}^a [(b - s)^{1/p} - (a - s)^{1/p}] \|f(s)\|_X\,\mathrm{d}s$ by
  $(b - a)^{1/p} \|f\|_{L^1(a, b; X)}$.
- **Note**: Comparing $J_{t_0, t}^{1/p} f$ with $0$ instead of a suitable constant on $[a, b]$
  produces $\frac{2}{b - a} \int_a^b \|J_{t_0, t}^{1/p} f(t)\|_X\,\mathrm{d}t$, which tends to
  $2\|J_{t_0, a}^{1/p} f(a)\|_X > 0$ rather than remaining bounded uniformly only when divided, and
  more critically, $\int_{t_0}^a \|f(s)\|_X\,\mathrm{d}s$ integrates over $(t_0, a)$, which is
  disjoint from $(a, b)$ (for $f = \mathbf{1}_{(t_0, a)} x$, $\|f\|_{L^1(a, b; X)} = 0$ while the
  integral over $(t_0, a)$ is positive).
- **Lean resolution**: Theorem 29's statement and exact constant $4/\Gamma(1/p + 1)$ hold without
  modification. In `Papers.arxiv_2408_10180.setLAverage_Icc_riemannLiouvilleIntegral_inv_le` and
  `Papers.arxiv_2408_10180.intervalBMOSeminorm_riemannLiouvilleIntegral_inv_le`, we center
  $J_{t_0, t}^{1/p} f(t)$ on $[a, b]$ around the constant vector
  $c = \frac{1}{\Gamma(1/p)} \int_{t_0}^a (b - s)^{1/p - 1} f(s)\,\mathrm{d}s$ before applying the
  factor-$2$ mean-oscillation bound, estimating the $(t_0, a)$ difference kernel by Hölder's
  inequality on $(t_0, a)$ and the $(a, t)$ local fractional integral on $(a, b)$ to recover the
  exact constant $4 / \Gamma(1/p + 1)$.

### 7. Swapped Domain and Codomain Norms in Theorem 31 (`main.tex:637`)

- **Source statement**: The final theorem of Section 5 (`main.tex:635–640`) states that for $p > 1$
  and $\gamma \ge (p - 1)/p$,
  $J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ is a
  bounded linear operator, "i.e., there exists $K > 0$ such that
  $\|J_{t_0, t}^{1/p} f\|_{K_\gamma(t_0, t_1; X)} \le K \|f\|_\gamma$ for every
  $f \in L^p(t_0, t_1; X)$."
- **Note**: Display `main.tex:637` swaps the domain norm $\|\cdot\|_{L^p(t_0, t_1; X)}$ and
  the codomain norm $\|\cdot\|_\gamma = [\cdot]_{BMO} + \|\cdot\|_{K_\gamma}$: for general inputs
  $f \in L^p(t_0, t_1; X)$, $f$ need not belong to $BMO(t_0, t_1; X)$ or $K_\gamma(t_0, t_1; X)$, so
  both $[f]_{BMO}$ and $\|f\|_{K_\gamma}$ can be infinite while $\|J_{t_0, t}^{1/p} f\|_{K_\gamma} > 0$.
- **Lean witnesses and resolution**:
  - `Papers.arxiv_2408_10180.criticalErratumWitness`,
    `Papers.arxiv_2408_10180.exists_memLp_bmoENorm_and_krENorm_eq_top`, and
    `Papers.arxiv_2408_10180.not_lpSubmodule_le_intervalBMOSubmodule_inf_krSubmodule` exhibit
    $f_p(s) = \mathbf{1}_{(1/2, 1)}(s)(s - 1/2)^{-1/(2p)} \in L^p(0, 1; \mathbb{R})$ with
    $[f_p]_{BMO(0, 1; \mathbb{R})} = \infty$, $\|f_p\|_{K_\gamma(0, 1; \mathbb{R})} = \infty$ for
    all $\gamma \in \mathbb{R}$, and $\|J_{0, t}^{1/p} f_p\|_{K_\gamma(0, 1; \mathbb{R})} > 0$ for
    all $\gamma \ge (p - 1)/p$.
  - The intended bounded linear operator
    $J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ and its
    operator-norm inequality $\|J_{t_0, t}^{1/p} f\|_\gamma \le K \|f\|_{L^p(t_0, t_1; X)}$ are
    formalized in `Papers.arxiv_2408_10180.criticalRLToBMOInterKRCLM`,
    `Papers.arxiv_2408_10180.norm_criticalRLToBMOInterKRCLM_le`, and
    `Papers.arxiv_2408_10180.exists_pos_norm_criticalRLToBMOInterKRCLM_le`.

### 8. Implicit Nontriviality of the Banach Space $X$ and Minor Typographical Notes

- **Explicit `[Nontrivial X]` in strict inclusions and range non-inclusions**: Under the standing
  assumption that $X$ is a Banach space (`main.tex:90`), the zero space $X = \{0\}$ (`Subsingleton X`,
  e.g. `PUnit`) is a Banach space on which every function space on $(t_0, t_1)$ reduces to $\{0\}$.
  Accordingly, strict inclusions and non-inclusions (Theorem 11, Proposition 14, Theorem 17,
  Remark 18, Theorem 21, Theorem 24, Theorem 25, Corollary 26, and Theorem 28) make `[Nontrivial X]`
  explicit alongside $t_0 < t_1$, paired with `[Subsingleton X]` contrast lemmas:
  `memRLSobolev_riemannLiouvilleIntegral_of_subsingleton`,
  `lpSubmodule_top_eq_intervalBMOSubmodule_subsingleton`,
  `intervalBMOSubmodule_eq_interAllLpSubmodule_subsingleton`,
  `krSubmodule_eq_subsingleton`,
  `lpSubmodule_top_eq_krSubmodule_subsingleton`,
  `intervalBMOSubmodule_inf_lpSubmodule_one_eq_krSubmodule_subsingleton`, and
  `forall_memLp_top_riemannLiouvilleIntegral_subsingleton`.
- **Minor typographical slips in `main.tex`**:
  - Lines 115 and 147 reuse the same equation label (`fracinit`, Eqs. (1) and (2)) in Definitions 3 and 5.
  - Remark 18 (`main.tex:365`) and Corollary 26 (`main.tex:493`) write
    $BMO(0, 1; X) \cap L^1(t_0, t_1; X)$ for $BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X)$.
  - Lemma 22 (`main.tex:424`) writes "for every $t > 1$" in place of
    "for every $s > 1$".
  - Lemma 23 (`main.tex:434`) writes $\bigcap_{r \ge 1} L^r(t_0, t_1; X)$ for
    $\phi_\gamma : (0, 1) \to X$; both $(0, 1)$ and rescaled $(t_0, t_1)$ versions are formalized.
  - Theorem 25 (`main.tex:479`) and Corollary 26 (`main.tex:490`) write $\psi_\gamma : [0, 1] \to \mathbb{R}$
    for the $X$-valued function $\psi_\gamma(t) = [\chi_{(1/2, 1]}(t)\log(1/(t - 1/2))]^\gamma x$.
  - Section 6 (`main.tex:644`) notes that the manuscript did not exhibit an explicit function in
    $L^p(t_0, t_1; X)$ whose critical fractional integral $J_{t_0, t}^{1/p} f$ is essentially
    unbounded; `Papers.arxiv_2408_10180.exists_lp_not_memLp_top_riemannLiouvilleIntegral_inv`
    provides a constructive logarithmic-power witness in $L^p(t_0, t_1; X)$ for all $p > 1$,
    $t_0 < t_1$, and nontrivial $X$.

## Source & Attribution

- **Title**: *The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces III*
- **Author(s)**: Paulo M. de Carvalho-Neto, Renato Fehlberg Júnior
- **Copyright**: Copyright © 2024 Paulo M. de Carvalho-Neto, Renato Fehlberg Júnior (arXiv:2408.10180; published in J. Math. Anal. Appl. 2025, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.10180 (`arXiv:2408.10180v1`); DOI: https://doi.org/10.1016/j.jmaa.2024.129023; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Mathematical Carriers

All paper spaces and operators are built directly on shared carriers from `Mathlib`, `TauCeti`, and
`PaperLib`:

- **Bochner–Lebesgue and equivalence-class spaces (`Mathlib`)**: `MeasureTheory.Lp`,
  `MeasureTheory.MemLp`, `MeasureTheory.Lp.LpSubmodule`, `MeasureTheory.AEEqFun`,
  `MeasureTheory.LocallyIntegrableOn`, and Bochner set averages `MeasureTheory.average` /
  `MeasureTheory.laverage` over `volume.restrict (Set.Ioo t₀ t₁)`.
- **Riemann–Liouville fractional integrals & polygamma functions (`PaperLib`)**:
  `MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.RiemannLiouvilleIntegrable`,
  `Real.polygamma`, and `Real.digamma` from
  `PaperLib.Analysis.SpecialFunctions.{RiemannLiouville,Polygamma}`.
- **Weak derivatives, $C_0$-semigroups, John–Nirenberg, Calderón–Zygmund & Young convolution (`TauCeti`)**:
  `TauCeti.HasWeakLineDerivOn`, `TauCeti.Semigroups.StronglyContinuousSemigroup`,
  `MeasureTheory.measure_lt_norm_sub_setAverage_closedBall_le`,
  `MeasureTheory.calderonZygmundCubes`, and Young's convolution inequality on Bochner spaces.

## Module Architecture (`Papers/arxiv-2408.10180/`)

| Module | Contents |
|:--- |:--- |
| `LocalLebesgue.lean` | Definition 1: `LocallyMemLpOn`, `locallyMemLpSubmodule`, `interAllLpSubmodule`, `interAllLocallyMemLpSubmodule` |
| `BochnerSobolev.lean` | Definition 2: `HasIteratedWeakDerivOn`, `bochnerSobolevSubmodule`, Banach space `BochnerWkp`, $W^{0, p} \simeq_{li} L^p$ |
| `FractionalSemigroup.lean` | Definition 3 & Remark 4: `riemannLiouvilleIntegralExt`, `riemannLiouvilleLpCLM`, `riemannLiouvilleC0Semigroup` |
| `WeakRLDeriv.lean` | Definition 5 & Remark 6: `HasWeakRLDerivOn`, integer-order coincidence, fractional fundamental theorem of calculus, 1D weak-derivative closure |
| `RLSobolev.lean` | Definition 7 & Proposition 8: `MemRLSobolev`, `rlSobolevSubmodule`, Banach space `BochnerRLSobolev` ($W_{RL}^{\alpha, p}$) |
| `RegularCase.lean` | Remark 9, Theorem 10, Theorem 11: $W_{RL}^{k, p} \simeq_{li} W^{k, p}$ ($k \ge 1$), `riemannLiouvilleRLSobolevCLM` ($L^1 \to W_{RL}^{\alpha, 1}$), sharpness non-inclusion |
| `IntervalBMO.lean` | Definition 12, Remark 13, Proposition 14 (inclusion): `intervalAvg`, `intervalBMOSeminorm`, `MemIntervalBMO`, `intervalBMOSubmodule`, $L^\infty \subseteq BMO$ |
| `BMOMosna.lean` | Proposition 14 (Mosna benchmark) & Remark 15: $[\log(\cdot)x]_{BMO} = (2/e)\Vert x\Vert$, $L^\infty \subsetneq BMO$, interior-pole analysis of $\max\{\log(1/t), 1/\log(te^2)\}$ |
| `BMOJohnNirenberg.lean` | Proposition 16 & Remark 15: interval John–Nirenberg inequality, $L^r$ oscillation moments, $BMO \subseteq \bigcap_{r \ge 1} L^r \subseteq \bigcap_{r \ge 1} L^r_{\mathrm{loc}}$ |
| `BMOChenZhu.lean` | Theorem 17: full norm `intervalBMONorm`, vector-valued Chen–Zhu inequality via Calderón–Zygmund decomposition, $\psi_\gamma$ witness for $BMO \cap L^1 \subsetneq \bigcap_{r \ge 1} L^r$ |
| `KarapetyantsRubin.lean` | Definition 19, Theorem 20, Theorem 21 (inclusion), Theorem 24 (inclusion): `krNorm`, `MemKR`, Banach space `KarapetyantsRubin` ($K_\gamma$), `inclusionCLM` |
| `LogPowerBenchmark.lean` | Lemma 22, Lemma 23, Theorem 21 (strictness), Theorem 24 (strictness): digamma–Gamma positivity, exact $K_\sigma$ norms of $[\log(1/t)]^\gamma x$, $K_{\gamma_1} \subsetneq K_{\gamma_2}$, $L^\infty \subsetneq K_\gamma$ |
| `BMOKRComparison.lean` | Remark 18, Theorem 25, Corollary 26, Theorem 27: $BMO \cap L^1 \subsetneq K_\gamma$ ($\gamma \ge 1$), mutual non-inclusion ($0 < \gamma < 1$), Banach space `BMOInterKR` ($BMO \cap K_\gamma$) |
| `CriticalWeakBound.lean` | Theorem 28 (weak-type core): exact constant `criticalRLConst`, `criticalRLWeakFactor`, off-diagonal weak-$L^{pq/(p-1)}$ tail bound |
| `CriticalEstimates.lean` | Theorem 28 ($L^p \to L^q$) & Theorem 30 ($L^p \to K_\gamma$): `criticalRLLpToLqCLM`, `criticalRLToKRCLM`, explicit norm bounds |
| `CriticalLInfCounterexample.lean` | Theorem 28 ($L^\infty$ non-inclusion) & Section 6: constructive witness $f \in L^p(t_0, t_1; X)$ with $J_{t_0, t}^{1/p} f \notin L^\infty(t_0, t_1; X)$ |
| `CriticalOscillation.lean` | Theorem 29 (oscillation core): subinterval mean-oscillation bound with exact constant $4/\Gamma(1/p + 1)$ |
| `CriticalCase.lean` | Theorem 28 (range form), Theorem 29, Theorem 31, non-vacuity: `criticalRLToIntervalBMOLinearMap`, `criticalRLToBMOInterKRCLM`, infinite-dimensional $L^2(\mathbb{R})$ non-vacuity |
| `CriticalErratum.lean` | Theorem 31 (`main.tex:637` note): singular power witness in $L^p(0, 1; \mathbb{R})$ with infinite $BMO$ and $K_\gamma$ seminorms and $L^p \not\subseteq BMO \cap K_\gamma$ |

## Source-to-Lean Fidelity Table

See `## Formalization Notes` for detailed explanations and counterexample witnesses for every row
marked `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)`.

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Def. 1 (`main.tex:92–98`) | `LocallyMemLpOn`, `locallyMemLpSubmodule`, `locallyMemLpOn_one_iff_locallyIntegrableOn` | General topological measurable space $\alpha$ and normed group/space $X$ with $1 \le p \le \infty$; inferable typeclasses only | $L^p(t_0, t_1; X)$ via `MeasureTheory.Lp` on `volume.restrict (Ioo t₀ t₁)` and $L^p_{\mathrm{loc}}(t_0, t_1; X)$ via compact-subset `MemLp` | `MeasureTheory.Lp`, `MeasureTheory.MemLp`, `IsCompact` | Genuine Bochner `Lp` and compact-subset restriction; endpoint null sets match Lebesgue measure on $(t_0, t_1)$ | `GENERALIZES` |
| Def. 2 (`main.tex:104–109`) | `HasIteratedWeakDerivOn`, `bochnerSobolevSubmodule`, `BochnerWkp`, `BochnerWkp.instCompleteSpace`, `bochnerWkpZeroLinearIsometryEquiv` | Real Banach space `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]`, $k \in \mathbb{N}$, `[Fact (1 ≤ p)]` | $W^{k, p}(t_0, t_1; X)$ is a Banach space under $\sum_{j=0}^k \Vert f^{(j)}\Vert_{L^p}$ with $W^{0, p} \simeq_{li} L^p$ | `TauCeti.HasWeakLineDerivOn`, `MeasureTheory.Lp` | Built on shared `TauCeti` 1D weak derivative; sum norm and $k = 0$ isometric identification match lines 106–108 | `FAITHFUL` |
| Def. 3 (Eq. (1), `main.tex:113–118`) | `MeasureTheory.riemannLiouvilleIntegral`, `riemannLiouvilleIntegralExt` | `[NormedAddCommGroup X] [NormedSpace ℝ X]`, $\alpha \in \mathbb{R}$, $t_0 \in \mathbb{R}$ | $J_{t_0, t}^\alpha f(t) = \frac{1}{\Gamma(\alpha)} \int_{t_0}^t (t - s)^{\alpha - 1} f(s)\,\mathrm{d}s$ for $\alpha > 0$, extended by $J_{t_0, t}^0 f = f$ | `MeasureTheory.riemannLiouvilleIntegral` | Directly reuses canonical `PaperLib` Bochner Riemann–Liouville integral with order-$0$ identity extension from line 134 | `FAITHFUL` |
| Rem. 4 (`main.tex:120–143`) | `eLpNorm_riemannLiouvilleIntegral_le`, `riemannLiouvilleLpCLM`, `norm_riemannLiouvilleLpCLM_le`, `tendsto_riemannLiouvilleLpCLM_nhdsWithin_zero_right`, `riemannLiouvilleC0Semigroup` | `[NormedAddCommGroup X] [NormedSpace ℝ X]` (no completeness needed for CLM), $\alpha > 0$, `[Fact (1 ≤ p)]`, plus $p \ne \top$ and $t_0 \le t_1$ where required for norm/strong continuity | (i) $\Vert J_{t_0, t}^\alpha f\Vert_{L^p} \le \frac{(t_1 - t_0)^\alpha}{\Gamma(\alpha + 1)} \Vert f\Vert_{L^p}$; (ii) $\lim_{\alpha \to 0^+} \Vert J_{t_0, t}^\alpha f - f\Vert_{L^p} = 0$ ($p < \infty$); (iii) bundled $C_0$-semigroup on $L^p(t_0, t_1; X)$ | `MeasureTheory.riemannLiouvilleIntegral`, `TauCeti.Semigroups.StronglyContinuousSemigroup` | Proved from first principles via Young's convolution inequality and continuous-function density; exact constant $(t_1 - t_0)^\alpha / \Gamma(\alpha + 1)$ | `GENERALIZES` |
| Def. 5 (Eq. (2), `main.tex:145–150`) | `HasWeakRLDerivOn` | `[NormedAddCommGroup X] [NormedSpace ℝ X]`, $\alpha, t_0, t_1 \in \mathbb{R}$ | Weak $\lceil \alpha \rceil$-th derivative of $J_{t_0, t}^{\lceil \alpha \rceil - \alpha} f$ on $(t_0, t_1)$ using ceiling `⌈α⌉₊` | `HasIteratedWeakDerivOn`, `riemannLiouvilleIntegralExt` | Repairs prose slip "least integer greater than $\alpha$" (`## Formalization Notes` §1) with counterexample `riemannLiouvilleIntegralExt_floor_add_one_sub_ne_zero` | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Rem. 6 (`main.tex:152–169`) | `hasWeakRLDerivOn_natCast_iff`, `BochnerWkp.hasWeakRLDerivOn_natCast`, `hasWeakRLDerivOn_riemannLiouvilleIntegral` | (i) $k \in \mathbb{N}$ and $f \in W^{k, p}(t_0, t_1; X)$ ($1 \le p \le \infty$, generalizing $p < \infty$); (ii) $0 < \beta \le \alpha$ and $f \in L^1(t_0, t_1; X)$ | (i) $D_{t_0, t}^k f = f^{(k)}$ in the weak sense on $(t_0, t_1)$; (ii) $D_{t_0, t}^\beta [J_{t_0, t}^\alpha f] = J_{t_0, t}^{\alpha - \beta} f$ on $(t_0, t_1)$ | `HasWeakRLDerivOn`, `BochnerWkp`, `riemannLiouvilleIntegralExt` | Weak-derivative equality on $(t_0, t_1)$ proved for arbitrary Banach spaces $X$ including $\beta = \alpha$ via `riemannLiouvilleIntegralExt` | `GENERALIZES` |
| Def. 7 & Prop. 8 (`main.tex:175–185`) | `MemRLSobolev`, `rlSobolevSubmodule`, `BochnerRLSobolev`, `BochnerRLSobolev.instCompleteSpace`, `completeSpace_bochnerRLSobolev` | `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]`, $\alpha > 0$, `[Fact (1 ≤ p)]` | $W_{RL}^{\alpha, p}(t_0, t_1; X)$ with norm $\Vert f\Vert_{W^{\lceil \alpha \rceil - 1, p}} + \Vert D_{t_0, t}^\alpha f\Vert_{L^p}$ is a Banach space | `BochnerWkp`, `HasWeakRLDerivOn`, `MeasureTheory.Lp` | Cauchy completeness proved via `riemannLiouvilleLpCLM` continuity and 1D weak-derivative closure (`hasIteratedWeakDerivOn_of_tendsto_setIntegral_norm`) | `FAITHFUL` |
| Rem. 9 (`main.tex:187–190`) | `rlSobolevSubmodule_natCast_eq_bochnerSobolevSubmodule`, `bochnerRLSobolevNatLinearIsometryEquiv` | `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]`, $k \in \mathbb{N}$ with $1 \le k$, `[Fact (1 ≤ p)]` | Submodule equality and linear isometric equivalence $W_{RL}^{k, p}(t_0, t_1; X) \simeq_{li} W^{k, p}(t_0, t_1; X)$ | `BochnerRLSobolev`, `BochnerWkp`, `LinearIsometryEquiv` | Excludes $k = 0$ where norm doubles (`bochnerRLSobolev_zero_norm_ne_bochnerWkp_zero_norm`, `## Formalization Notes` §1) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Thm. 10 (`main.tex:197–217`) | `riemannLiouvilleRLSobolevCLM`, `norm_riemannLiouvilleRLSobolevCLM_apply_le`, `norm_riemannLiouvilleRLSobolevCLM_le` | `[NormedAddCommGroup X] [NormedSpace ℝ X]`, $\alpha \ge 1$ (`1 ≤ α`), $t_0 \le t_1$ for explicit norm bound | Continuous linear operator $J_{t_0, t}^\alpha : L^1(t_0, t_1; X) \to W_{RL}^{\alpha, 1}(t_0, t_1; X)$ with norm $\le 1 + \sum_{k = 0}^{\lceil \alpha \rceil - 1} \frac{(t_1 - t_0)^{\alpha - k}}{\Gamma(\alpha - k + 1)}$ | `BochnerRLSobolev`, `MeasureTheory.riemannLiouvilleIntegral` | Exact operator norm bound from line 213 verified; inhabited with positive output norm on $E = L^2(\mathbb{R})$ in `infinite_dim_intended_domain_nonvacuity` | `FAITHFUL` |
| Thm. 11 (`main.tex:221–260`) | `exists_lp_one_not_memRLSobolev_riemannLiouvilleIntegral`, `not_range_riemannLiouvilleLpCLM_subset_rlSobolevSubmodule` | `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]`, $1 \le \alpha \le \eta_1$, $1 \le \eta_2$, $\alpha + 1 < \eta_1 + \eta_2$, $t_0 < t_1$ | $J_{t_0, t}^\alpha(L^1(t_0, t_1; X)) \not\subseteq W_{RL}^{\eta_1, \eta_2}(t_0, t_1; X)$ (both witness and operator-range forms) | `MemRLSobolev`, `rlSobolevSubmodule`, `riemannLiouvilleLpCLM` | Adds explicit `[Nontrivial X]` (`memRLSobolev_riemannLiouvilleIntegral_of_subsingleton`) and repairs $\alpha \ge 2$ proof split (`## Formalization Notes` §§2, 8) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Def. 12 & Rem. 13 (`main.tex:270–288`) | `intervalAvg`, `intervalBMOENorm`, `intervalBMOSeminorm`, `MemIntervalBMO`, `intervalBMOSubmodule`, `intervalBMOSeminorm_const`, `exists_ne_zero_intervalBMOSeminorm_eq_zero` | `[NormedAddCommGroup X] [NormedSpace ℝ X]`, $t_0, t_1 \in \mathbb{R}$ (plus `[CompleteSpace X] [Nontrivial X]` and $t_0 < t_1$ for nonzero constant witness) | $BMO(t_0, t_1; X)$ via supremum of subinterval $L^1$ mean oscillations over $[a, b] \subset (t_0, t_1)$; $[x]_{BMO} = 0$ so $[\cdot]_{BMO}$ is not a norm | `MeasureTheory.average`, `MeasureTheory.laverage`, `LocallyIntegrableOn` | Compact subintervals $[a, b] \subset (t_0, t_1)$ (`t₀ < a`, `a < b`, `b < t₁`) guarded; global $L^1(t_0, t_1; X)$ integrability proved via dyadic exhaustion | `FAITHFUL` |
| Prop. 14 (`main.tex:292–309`) | `memIntervalBMO_of_memLp_top`, `intervalBMOSeminorm_le_two_mul_norm_lp_top`, `lpSubmodule_top_le_intervalBMOSubmodule`, `intervalBMOSeminorm_logVec`, `lpSubmodule_top_lt_intervalBMOSubmodule` | Inclusion holds for all `[NormedAddCommGroup X] [NormedSpace ℝ X]`; strictness adds `[CompleteSpace X] [Nontrivial X]` and $t_0 < t_1$ | $[f]_{BMO} \le 2\Vert f\Vert_{L^\infty}$, $[\log(\cdot) x]_{BMO(0, 1; X)} = (2/e)\Vert x\Vert$, and $L^\infty(t_0, t_1; X) \subsetneq BMO(t_0, t_1; X)$ | `MemIntervalBMO`, `intervalBMOSubmodule`, `mosnaEta`, `logVec` | Full Mosna oscillation formula $\eta(\varepsilon)$ and limit $2/e$ proved; `[Nontrivial X]` necessity shown by `lpSubmodule_top_eq_intervalBMOSubmodule_subsingleton` (`## Formalization Notes` §8) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Rem. 15 (`main.tex:313–319`) | `not_locallyIntegrableOn_johnsonNeugebauerFun`, `not_memIntervalBMO_johnsonNeugebauerFun`, `intervalBMOSubmodule_le_lpSubmodule`, `not_intervalBMOSubmodule_le_lpSubmodule_top` | `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]` (plus `[Nontrivial X]`, $t_0 < t_1$ at $p = \infty$) | $\max\{\log(1/t), 1/\log(te^2)\} \notin BMO(0, 1; \mathbb{R})$; on bounded $(t_0, t_1)$, $BMO \subseteq L^p$ holds for $1 \le p < \infty$, whereas $BMO \not\subseteq L^\infty$ | `johnsonNeugebauerFun`, `intervalBMOSubmodule`, `Lp.LpSubmodule` | Interior pole at $t = e^{-2} \in (0, 1)$ and bounded-interval $BMO \subseteq L^p$ proved (`## Formalization Notes` §3) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Prop. 16 (Eq. (3), `main.tex:324–341`) | `measure_lt_norm_sub_intervalAvg_le`, `setIntegral_norm_sub_intervalAvg_rpow_le`, `intervalBMOSubmodule_le_interAllLpSubmodule`, `intervalBMOSubmodule_le_interAllLocallyMemLpSubmodule` | `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]`, $r \ge 1$, $[a, b] \subset (t_0, t_1)$ | Subinterval John–Nirenberg tail and $\Gamma(r + 1)$ moment bounds in terms of $[f]_{BMO}$, and $BMO(t_0, t_1; X) \subseteq \bigcap_{r \ge 1} L^r(t_0, t_1; X) \subseteq \bigcap_{r \ge 1} L^r_{\mathrm{loc}}(t_0, t_1; X)$ | `MeasureTheory.measure_lt_norm_sub_setAverage_closedBall_le`, `intervalBMOSeminorm`, `interAllLocallyMemLpSubmodule` | Uses defined seminorm $[f]_{BMO}$ (`## Formalization Notes` §4), guarding $[f]_{BMO} = 0$, and strengthens local $L^r_{\mathrm{loc}}$ conclusion to global $\bigcap_{r \ge 1} L^r$ | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Thm. 17 (Eq. (4), `main.tex:347–361`) | `intervalBMONorm`, `norm_toLp_le_chenZhu`, `exists_pos_chenZhu_ineq`, `halfIntervalLogInvPowVec`, `intervalBMOSubmodule_inf_lpSubmodule_one_lt_interAllLpSubmodule` | `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]`, $t_0 < t_1$, $r \ge 1$ (plus `[Nontrivial X]` for strict inclusion) | Uniform $C > 0$ with $\Vert f\Vert_{L^r} \le C r \Vert f\Vert_{L^1}^{1/r} \Vert f\Vert_{BMO}^{1 - 1/r}$ for $\Vert f\Vert_{BMO} = \Vert f\Vert_{L^1} + [f]_{BMO}$, and $BMO \cap L^1 \subsetneq \bigcap_{r \ge 1} L^r$ | `MeasureTheory.calderonZygmundCubes`, `intervalBMONorm`, `interAllLpSubmodule` | Proved via 1D Calderón–Zygmund decomposition; bare $[f]_{BMO}$ disproved on nonzero constants (`exists_const_not_norm_toLp_le_mul_intervalBMOSeminorm`, `## Formalization Notes` §§4, 8) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Rem. 18 (`main.tex:363–367`) | `lpSubmodule_top_lt_intervalBMOSubmodule_inf_lpSubmodule_one`, `lpSubmodule_top_lt_and_lt_interAllLpSubmodule` | `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]`, $t_0 < t_1$ | $L^\infty(t_0, t_1; X) \subsetneq BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) \subsetneq \bigcap_{r \ge 1} L^r(t_0, t_1; X)$ | `Lp.LpSubmodule`, `intervalBMOSubmodule`, `interAllLpSubmodule` | Aligns interval $(0, 1)$ typo on line 365 to $(t_0, t_1)$ and makes `[Nontrivial X]` explicit (`## Formalization Notes` §8) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Def. 19 & Thm. 20 (`main.tex:373–410`) | `krENorm`, `krNorm`, `MemKR`, `krSubmodule`, `KarapetyantsRubin`, `KarapetyantsRubin.instCompleteSpace`, `completeSpace_karapetyantsRubin` | `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]`, arbitrary $\gamma \in \mathbb{R}$ (generalizing $\gamma > 0$) | $K_\gamma(t_0, t_1; X)$ with $\Vert f\Vert_{K_\gamma} = \sup_{r \ge 1} r^{-\gamma} \Vert f\Vert_{L^r(t_0, t_1; X)}$ is a Banach space | `MeasureTheory.eLpNorm`, `MeasureTheory.AEEqFun` | Completeness proved via uniform convergence of $r \mapsto r^{-\gamma} \Vert f_j\Vert_{L^r}$ across all $L^r(t_0, t_1; X)$ | `GENERALIZES` |
| Thm. 21 (`main.tex:412–416`) | `krSubmodule_mono`, `KarapetyantsRubin.inclusionCLM`, `KarapetyantsRubin.norm_inclusionCLM_le`, `krSubmodule_strictMono` | Continuous inclusion holds for all $\gamma_1 \le \gamma_2$ (`0 ≤ t₁ - t₀` not even needed for norm $\le 1$); strictness uses $0 < \gamma_1 < \gamma_2$, $t_0 < t_1$, `[Nontrivial X]` | Continuous norm-$\le 1$ injection $K_{\gamma_1}(t_0, t_1; X) \hookrightarrow K_{\gamma_2}(t_0, t_1; X)$, strict when $0 < \gamma_1 < \gamma_2$, $t_0 < t_1$, `[Nontrivial X]` | `KarapetyantsRubin`, `krSubmodule`, `ContinuousLinearMap` | Explicit `[Nontrivial X]` paired with `[Subsingleton X]` equality `krSubmodule_eq_subsingleton` (`## Formalization Notes` §8) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Lem. 22 (`main.tex:420–428`) | `digammaGammaAux`, `polygamma_one_lt_one_div_sub_one`, `digammaGammaAux_pos`, `rpow_mul_Gamma_rpow_inv_le_Gamma` | $1 \le \zeta$ and $1 < s$ (correcting variable typo $t > 1$ on line 424) | $\rho_\zeta(s) = \log \Gamma(s) - (s - 1)(\psi_0(s) - \zeta) > 0$ for $s > 1$, hence $r^{-\sigma} \Gamma(r\gamma + 1)^{1/r} \le \Gamma(\gamma + 1)$ for $\sigma \ge \gamma > 0$, $r \ge 1$ | `Real.Gamma`, `Real.digamma`, `Real.polygamma` | Trigamma bound $\psi_1(s) < 1/(s - 1)$ proved directly from `Real.hasSum_polygamma_of_pos` by telescoping series comparison | `FAITHFUL` |
| Lem. 23 (`main.tex:430–451`) | `logInvPowVec`, `intervalLogInvPowVec`, `mem_interAllLpSubmodule_logInvPowVec`, `krNorm_logInvPowVec_of_ge`, `krENorm_logInvPowVec_of_lt` | `[NormedAddCommGroup X] [NormedSpace ℝ X]`, $\gamma > 0$, $x \in X$, plus $x \ne 0$ for $0 < \sigma < \gamma$ divergence | $\phi_\gamma \in \bigcap_{r \ge 1} L^r(0, 1; X)$, $\Vert \phi_\gamma\Vert_{K_\sigma(0, 1; X)} = \Gamma(\gamma + 1)\Vert x\Vert_X$ ($\sigma \ge \gamma$), and `krENorm σ 0 1 (logInvPowVec γ x) = ⊤` ($0 < \sigma < \gamma$, $x \ne 0$) | `logInvPowVec`, `krNorm`, `krENorm`, `Real.Gamma` | Restores $\Vert x\Vert_X$ factor (`krNorm_logInvPowVec_ne_Gamma`) and $x \ne 0$ guard (`krENorm_logInvPowVec_zero_ne_top`, `## Formalization Notes` §5) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Thm. 24 (`main.tex:457–461`) | `memKR_of_memLp_top`, `lpSubmodule_top_le_krSubmodule`, `lpSubmodule_top_lt_krSubmodule` | Inclusion holds for all $\gamma \ge 0$; strictness uses $\gamma > 0$, $t_0 < t_1$, `[Nontrivial X]` | $L^\infty(t_0, t_1; X) \subsetneq K_\gamma(t_0, t_1; X)$ | `Lp.LpSubmodule`, `krSubmodule` | Explicit `[Nontrivial X]` paired with `[Subsingleton X]` equality `lpSubmodule_top_eq_krSubmodule_subsingleton` (`## Formalization Notes` §8) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Thm. 25 (`main.tex:465–484`) | `krNorm_le_chenZhuConst_mul_intervalBMONorm`, `krNorm_le_chenZhuConst_mul_one_add_mul_one_add`, `MemIntervalBMO.memKR`, `intervalBMOSubmodule_inf_lpSubmodule_one_lt_krSubmodule` | `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]`, $\gamma \ge 1$, $t_0 < t_1$ (plus `[Nontrivial X]` for strictness) | Quantitative $\Vert f\Vert_{K_\gamma} \le C \Vert f\Vert_{BMO}$ bound and strict inclusion $BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) \subsetneq K_\gamma(t_0, t_1; X)$ | `intervalBMOSubmodule`, `krSubmodule`, `halfIntervalLogInvPowVec` | Uses repaired full norm `intervalBMONorm` and explicit `[Nontrivial X]` (`intervalBMOSubmodule_inf_lpSubmodule_one_eq_krSubmodule_subsingleton`, `## Formalization Notes` §§4, 8) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Cor. 26 (`main.tex:486–496`) | `const_mem_krSubmodule_and_intervalBMOSubmodule_inf_lpSubmodule_one`, `not_intervalBMOSubmodule_inf_lpSubmodule_one_le_krSubmodule`, `not_krSubmodule_le_intervalBMOSubmodule_inf_lpSubmodule_one`, `incomparable_intervalBMOSubmodule_inf_lpSubmodule_one_krSubmodule` | `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]`, $0 < \gamma < 1$, $t_0 < t_1$ | Constants lie in both $K_\gamma$ and $BMO \cap L^1$, while $BMO \cap L^1 \not\subseteq K_\gamma$ and $K_\gamma \not\subseteq BMO \cap L^1$ | `intervalBMOSubmodule`, `krSubmodule`, `intervalLogVec`, `halfIntervalLogInvPowVec` | Explicit `[Nontrivial X]` (`## Formalization Notes` §8) and rescaled witnesses on general $(t_0, t_1)$ | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Thm. 27 (`main.tex:498–521`) | `bmoInterKRSubmodule`, `BMOInterKR`, `BMOInterKR.instCompleteSpace`, `completeSpace_bmoInterKR`, `BMOInterKR.norm_le_intervalBMONorm_add_krNorm`, `BMOInterKR.intervalBMONorm_add_krNorm_le_two_mul_norm` | `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]`, arbitrary $\gamma, t_0, t_1 \in \mathbb{R}$ (generalizing $0 < \gamma < 1$) | $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ is a Banach space under $\Vert \phi\Vert_\gamma = [\phi]_{BMO} + \Vert \phi\Vert_{K_\gamma}$ (2-equivalent to $\Vert \phi\Vert_{BMO} + \Vert \phi\Vert_{K_\gamma}$) | `intervalBMOSubmodule`, `krSubmodule`, `intervalBMOSeminorm`, `krNorm` | Clarifies $[\phi]_{BMO}$ vs $\Vert \phi\Vert_{BMO}$ (`## Formalization Notes` §4) and proves completeness directly on Bochner equivalence classes for all $\gamma \in \mathbb{R}$ | `GENERALIZES` |
| Thm. 28 (`main.tex:538–562`) & Sec. 6 (`main.tex:644`) | `criticalRLConst`, `measure_lt_enorm_riemannLiouvilleIntegral_inv_le`, `norm_riemannLiouvilleIntegral_inv_lp_le`, `criticalRLLpToLqCLM`, `exists_lp_not_memLp_top_riemannLiouvilleIntegral_inv`, `not_range_riemannLiouvilleLpCLM_inv_subset_lpSubmodule_top` | $L^p \to L^q$ bound holds for all `[NormedAddCommGroup X] [NormedSpace ℝ X]`, $p > 1$, $q \ge 1$, $t_0 \le t_1$; $L^\infty$ non-inclusion adds `[CompleteSpace X] [Nontrivial X]`, $t_0 < t_1$ | $\Vert J_{t_0, t}^{1/p} f\Vert_{L^q} \le C(p, q)(t_1 - t_0)^{1/q} \Vert f\Vert_{L^p}$ with exact $C(p, q)$ of line 544, and $J_{t_0, t}^{1/p}(L^p(t_0, t_1; X)) \not\subseteq L^\infty(t_0, t_1; X)$ via an explicit witness | `MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.Lp` | Exact formula $C(p, q)$ including $q = 1$ ($0^0 = 1$), constructive $L^\infty$ counterexample answering `main.tex:644`, and `[Subsingleton X]` contrast `forall_memLp_top_riemannLiouvilleIntegral_subsingleton` (`## Formalization Notes` §8) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Thm. 29 (`main.tex:567–604`) | `setLAverage_Icc_riemannLiouvilleIntegral_inv_le`, `memIntervalBMO_riemannLiouvilleIntegral_inv`, `intervalBMOSeminorm_riemannLiouvilleIntegral_inv_le`, `criticalRLToIntervalBMOLinearMap` | `[NormedAddCommGroup X] [NormedSpace ℝ X]`, $p > 1$ (no completeness or $t_0 < t_1$ required) | $J_{t_0, t}^{1/p}$ maps $L^p(t_0, t_1; X)$ into $BMO(t_0, t_1; X)$ with $[J_{t_0, t}^{1/p} f]_{BMO} \le \frac{4}{\Gamma(1/p + 1)} \Vert f\Vert_{L^p}$ | `MeasureTheory.riemannLiouvilleIntegral`, `intervalBMOSeminorm`, `intervalBMOSubmodule` | Exact constant $4/\Gamma(1/p + 1)$ proved by centering on the $(t_0, a)$ far-part constant (`## Formalization Notes` §6) | `FAITHFUL` |
| Thm. 30 (`main.tex:606–631`) | `memKR_riemannLiouvilleIntegral_inv`, `krNorm_riemannLiouvilleIntegral_inv_le`, `criticalRLToKRCLM`, `exists_pos_norm_criticalRLToKRCLM_le` | `[NormedAddCommGroup X] [NormedSpace ℝ X]`, $p > 1$, $\gamma \ge (p - 1)/p$ | Continuous linear operator $J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to K_\gamma(t_0, t_1; X)$ with explicit $M > 0$ such that $\Vert J_{t_0, t}^{1/p} f\Vert_{K_\gamma} \le M \Vert f\Vert_{L^p}$ | `KarapetyantsRubin`, `MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.Lp` | Explicit bound $M = 2 p^2 \max(1, t_1 - t_0) / \Gamma(1/p) > 0$ proved uniformly over $r \ge 1$ | `FAITHFUL` |
| Thm. 31 (`main.tex:635–640`) | `criticalRLToBMOInterKRCLM`, `norm_criticalRLToBMOInterKRCLM_apply_le`, `norm_criticalRLToBMOInterKRCLM_le`, `exists_pos_norm_criticalRLToBMOInterKRCLM_le` | `[NormedAddCommGroup X] [NormedSpace ℝ X]`, $p > 1$, $\gamma \ge (p - 1)/p$, `[Fact (1 ≤ ENNReal.ofReal p)]` | Continuous linear operator $J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ and $\exists K > 0,\, \forall f \in L^p,\, \Vert J_{t_0, t}^{1/p} f\Vert_\gamma \le K \Vert f\Vert_{L^p}$ | `BMOInterKR`, `MeasureTheory.Lp`, `criticalRLToKRCLM` | Repairs swapped norm subscripts on line 637 (`exists_memLp_bmoENorm_and_krENorm_eq_top`, `## Formalization Notes` §7) and verified non-vacuous on infinite-dimensional $E = L^2(\mathbb{R})$ (`infinite_dim_intended_domain_nonvacuity`) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
