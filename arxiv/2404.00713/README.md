# Computing Proximity Operators of Scale and Signed Permutation Invariant Functions (`arXiv:2404.00713v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jianqing Jia, Ashley Prater-Bennette, and Lixin Shen, *Computing Proximity Operators of Scale and Signed Permutation Invariant Functions* (`arXiv:2404.00713v1`, source `MP_Main.tex`, submitted 2024-03-31).

## Formalization Notes

The notes below record statement discrepancies found while formalizing Jianqing Jia, Ashley Prater-Bennette, and Lixin Shen, *Computing Proximity Operators of Scale and Signed Permutation Invariant Functions* (`arXiv:2404.00713v1`, `MP_Main.tex`, submitted 2024-03-31). Every discrepancy below is backed by compiling Lean counterexamples on concrete Euclidean spaces satisfying all standing assumptions of the paper (properness, lower semicontinuity / $\Gamma(\mathbb{R}^n)$, the stated invariance hypotheses, and nonempty compact proximity sets).

### 1. Orthant inclusion (Lemma 2.2) and WRD characterization (Theorem 2.3) at zero coordinates

- **Source location**: `MP_Main.tex` (`arXiv:2404.00713v1`), Lemma 2.2 (lines 407–409) and Theorem 2.3 (lines 437–456).
- **Note**: Lemma 2.2 asserts $\mathrm{prox}_{\lambda f}(\mathbf{x}) \subseteq \mathbb{R}^n_+$ for every $\mathbf{x} \in \mathbb{R}^n_\downarrow$ and signed permutation invariant $f \in \Gamma(\mathbb{R}^n)$, and Theorem 2.3 characterizes all $\mathbf{x}^\star \in \mathrm{prox}_{\frac{1}{\rho}f}(\mathbf{x})$ via nonnegative unit directions $\mathbf{w}^\star \in \mathbb{S}^{n-1}_+$ for scale and signed permutation invariant $f \in \Gamma(\mathbb{R}^n)$. When $\mathbf{x}$ has a zero coordinate $x_i = 0$, reflecting the $i$-th coordinate of any proximal point $\mathbf{u}$ preserves both $f(\mathbf{u})$ (by signed permutation invariance) and $\|\mathbf{u} - \mathbf{x}\|_2^2$. Consequently, whenever $\mathrm{prox}_{\lambda f}(\mathbf{x})$ contains a point with $u_i > 0$, it also contains the reflected point with $-u_i < 0$ outside $\mathbb{R}^n_+$, which cannot be written as $\mathbf{0}$ or $\langle \mathbf{x}, \mathbf{w}^\star \rangle \mathbf{w}^\star$ for any $\mathbf{w}^\star \in \mathbb{S}^{n-1}_+$.
- **Compiling counterexamples** (`ErrataCounterexamples.lean`):
  - `erratum_prox_orthant_negL1`: for `negL1EReal` ($u \mapsto -\|u\|_1$) on $\mathbb{R}^2$ at $\mathbf{x} = (1, 0) \in \mathbb{R}^2_\downarrow$ and $\lambda = 1$, `negL1EReal` is signed permutation invariant and in $\Gamma(\mathbb{R}^2)$ with nonempty compact proximity set $\{(2, 1), (2, -1)\}$, yet $(2, -1) \in \mathrm{prox}_f(\mathbf{x})$ has negative second entry.
  - `erratum_prox_orthant_negH1Sqrt2`: for `negH1Sqrt2EReal` ($u \mapsto -\sqrt{2}$ at $\mathbf{0}$, $-h_1(u)$ for $u \ne \mathbf{0}$) on $\mathbb{R}^2$ at $\mathbf{x} = (1, 0) \in \mathbb{R}^2_\downarrow$ and $\rho = 1$, `negH1Sqrt2EReal` is both scale invariant and signed permutation invariant in $\Gamma(\mathbb{R}^2)$ with nonempty compact proximity set, yet admits $\mathbf{u} \in \mathrm{prox}_f(\mathbf{x})$ satisfying $\mathbf{u} \notin \mathbb{R}^2_+$, $\mathbf{u} \ne \mathbf{0}$, and $\mathbf{u} \ne \langle \mathbf{x}, \mathbf{w}^\star \rangle \mathbf{w}^\star$ for every $\mathbf{w}^\star \in \mathbb{S}^1_+$.
- **Repaired formalization** (`WRD.lean`):
  - `nonneg_apply_of_mem_proxOp` proves $0 \le u_i$ whenever $0 < x_i$, and `proxOp_subset_nonnegOrthant_of_pos` establishes full inclusion $\mathrm{prox}_{\lambda f}(\mathbf{x}) \subseteq \mathbb{R}^n_+$ when $\forall i,\, 0 < x_i$ (while `absVec_mem_proxOp` and `exists_mem_proxOp_monotoneCone` continue to hold for all $\mathbf{x} \in \mathbb{R}^n_\downarrow$).
  - `mem_proxOp_inter_nonneg_iff_wrd` proves the exact WRD equivalence for $\mathrm{prox}_{\frac{1}{\rho}f}(\mathbf{x}) \cap \mathbb{R}^n_+$, and `mem_proxOp_iff_wrd_of_pos` recovers the full equivalence for $\mathrm{prox}_{\frac{1}{\rho}f}(\mathbf{x})$ when $\forall i,\, 0 < x_i$.

### 2. Branch 4 indexing and boundary cases in the $\ell_0$ WRD example (Example 2.4)

- **Source location**: `MP_Main.tex` (`arXiv:2404.00713v1`), Example 2.4 (lines 519–539; specifically lines 522, 524, 527, 529–530, and 537).
- **Note**: In the $\mathbf{w}$-step characterization of $\arg\min_{\mathbf{w} \in \mathbb{S}^{n-1}_+} G(\mathbf{w})$ for $f = \|\cdot\|_0$:
  - Branch 4 (lines 529–530) writes the minimizer set as $\left\{\frac{\mathbf{x}_{[k]\cup S}}{\|\mathbf{x}_{[k]\cup S}\|_2} : S \subseteq [p],\, |S| \ge 1\right\}$ under $x_k > \sqrt{2/\rho} = x_{k+1} = x_{k+p} > x_{k+p+1}$. Literally, $S \subseteq [p]$ ranges over $\{1, \dots, p\}$ rather than the plateau $\{k + 1, \dots, k + p\}$, the condition $|S| \ge 1$ excludes $S = \emptyset$ (which corresponds to the genuine minimizer $\mathbf{x}_{[k]}/\|\mathbf{x}_{[k]}\|_2$), and the strict comparison $x_{k+p} > x_{k+p+1}$ omits the boundary $k + p = n$.
  - Branch 1 (line 522) gives $\{\mathbf{x}_{[1]}/\|\mathbf{x}_{[1]}\|_2\}$ when $x_1 < \sqrt{2/\rho}$, omitting tied maximal entries $x_i = x_1$ (at $\mathbf{x} = \mathbf{0}$, every $\mathbf{e}_i$ minimizes $G$); branches 2 and 3 (lines 524, 527) reference $x_{p+1}$ and $x_{k+1}$ without guarding $p = n$ or $k = n$; and the $d$-step formula (line 537) evaluates to $1$ instead of $0$ at $\mathbf{x} = \mathbf{0}$ (where $F(\langle \mathbf{x}, \mathbf{w}^\star \rangle \mathbf{w}^\star) - F(\mathbf{0}) = F(\mathbf{0}) - F(\mathbf{0}) = 0$).
- **Compiling counterexamples** (`ErrataCounterexamples.lean`):
  - `erratum_example_haar_fin2` ($\mathbf{x} = (2, \sqrt{2}) \in \mathbb{R}^2_\downarrow$, $\rho = 1$, $k = p = 1$, $k + p = n = 2$) and `erratum_example_haar_fin3` ($\mathbf{x} = (2, \sqrt{2}, 0) \in \mathbb{R}^3_\downarrow$, $\rho = 1$, $k = p = 1$, $x_3 = 0 < \sqrt{2}$) show that both $\mathbf{w}_{\mathrm{head}} = \mathbf{e}_1$ ($S = \emptyset$) and $\mathbf{w}_{\mathrm{full}} = \mathbf{x} / \|\mathbf{x}\|_2$ ($S = \{2\}$) minimize $G$ over $\mathbb{S}^{n-1}_+$, whereas literal $S \subseteq [p],\, |S| \ge 1$ yields only $\mathbf{w}_{\mathrm{head}}$ and plateau indexing with $|S| \ge 1$ yields only $\mathbf{w}_{\mathrm{full}}$.
- **Repaired formalization** (`L0Example.lean`): `isMinOn_wrdG_l0Norm_iff`, `isMinOn_wrdG_l0Norm_lt_iff`, `isMinOn_wrdG_l0Norm_eq_head_iff`, `isMinOn_wrdG_l0Norm_gt_no_eq_iff`, `isMinOn_wrdG_l0Norm_gt_with_eq_iff`, and `wrdF_l0Norm_dStep_diff`.

### 3. Last-coordinate vanishing for $h_2$ at positive multiples of $\mathbf{e}$ (Theorem 3.7)

- **Source location**: `MP_Main.tex` (`arXiv:2404.00713v1`), Theorem 3.7 (Section 3.2, lines 814–816; proof lines 817–823).
- **Note**: The theorem states that for $\rho > 0$ and $\mathbf{x} \in \mathbb{R}^n_\downarrow$, if $\mathbf{w}^\star$ is an optimal solution to (3) and $x_n \le \underline{\alpha}/(\rho\|\mathbf{x}\|_1)$, then $(\mathbf{w}^\star)_n = 0$. When $\mathbf{x} = \alpha\mathbf{e}$ ($\alpha > 0$) with $\rho\alpha^2 \le 2$, the inequality $x_n \le \underline{\alpha}/(\rho\|\mathbf{x}\|_1)$ holds, yet minimizers of $G$ over $\mathbb{S}^{n-1}_+$ need not vanish in the last coordinate (and when $\rho\alpha^2 = 2$, $G \equiv 0$ on $\mathbb{S}^{n-1}_+$ so strictly positive unit vectors are optimal).
- **Compiling counterexamples**:
  - `erratum_h2_last_coord_zero` (`ErrataCounterexamples.lean`): at $\mathbf{x} = (1, 1) \in \mathbb{R}^2_\downarrow$ and $\rho = 2$, $x_2 = 1 \le \underline{\alpha}/(\rho\|\mathbf{x}\|_1) = 1$, yet $\mathbf{w}^\star = (1/\sqrt{2}, 1/\sqrt{2}) \in \mathbb{S}^1_+$ has strictly positive entries and minimizes $G$ on $\mathbb{S}^1_+$ with $(\mathbf{w}^\star)_2 \ne 0$.
  - `counterexample_zero_entry_smul_onesVec` (`ProxH2.lean`): at $\mathbf{x} = (1, 1) \in \mathbb{R}^2_\downarrow$ and $\rho = 1$, $x_2 = 1 \le \underline{\alpha}/(\rho\|\mathbf{x}\|_1) = 1$, yet $\mathbf{w}^\star = (0, 1) \in \mathbb{S}^1_+$ minimizes $G$ on $\mathbb{S}^1_+$ with $(\mathbf{w}^\star)_2 = 1 \ne 0$.
- **Repaired formalization** (`ProxH2.lean`): `wStar_last_eq_zero_of_le`, adding the hypothesis `hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n`.

### 4. Zero-tail vanishing for $h_1$ without $\mathbf{x} \ne \mathbf{0}$ (Theorem 4.9)

- **Source location**: `MP_Main.tex` (`arXiv:2404.00713v1`), Theorem 4.9 (lines 1433–1440; proof lines 1442–1467).
- **Note**: Theorem 4.9 asserts that whenever $\rho > 0$ and the last $k \ge 1$ entries of $\mathbf{x} \in \mathbb{R}^n_\downarrow$ are zero, the last $k$ entries of an optimal solution $\mathbf{w}^\star$ to (3) are zero. This omits the condition $\mathbf{x} \ne \mathbf{0}$ (used in the proof at line 1456 to obtain $H(\mathbf{e}_1) = -\frac{1}{2}\rho x_1^2 + 1 < 1$, which requires $x_1 > 0$). When $\mathbf{x} = \mathbf{0}$, $G(\mathbf{w}) = \|\mathbf{w}\|_1$ achieves its minimum $1$ over $\mathbb{S}^{n-1}_+$ at every standard basis vector $\mathbf{e}_i$, including $\mathbf{e}_n$.
- **Compiling counterexample** (`ErrataCounterexamples.lean`): `erratum_h1_zero_tail` takes $\mathbf{x} = \mathbf{0} \in \mathbb{R}^2_\downarrow$ and $\rho = 1$; then $x_2 = 0$, yet $\mathbf{w}^\star = \mathbf{e}_2 = (0, 1) \in \mathbb{S}^1_+$ minimizes `wrdG (hpEReal 1) 1 0` on $\mathbb{S}^1_+$ with $(\mathbf{w}^\star)_2 = 1 \ne 0$.
- **Repaired formalization** (`ProxH1.lean`): `wStar_tail_eq_zero_of_tail_zero` and `isMinOn_wrdG_h1_iff_padTailH1`, both carrying `hx0 : x ≠ 0`.

### 5. Global-optimality requirement in Step 7 of Algorithm 2

- **Source location**: `MP_Main.tex` (`arXiv:2404.00713v1`), Algorithm 2 (lines 1510–1527; Step 7 line 1523; discussion lines 1501–1506 and 1529–1530).
- **Note**: Algorithm 2 takes any vector $\mathbf{x} \in \mathbb{R}^n$, parameter $\rho > 0$, and initial guess $\mathbf{w}^{(0)}$, generates the projected-gradient sequence in Section 4.3 with limit $\mathbf{w}^\star$, forms $\mathbf{u} \leftarrow \langle \mathbf{x}, \mathbf{w}^\star \rangle \mathbf{w}^\star$ citing Theorem 4.10, and asserts at Step 7 (line 1523) that $\mathsf{P}^{-1}\mathbf{u} \in \mathrm{prox}_{\frac{1}{\rho} h_1}(\mathbf{x})$. As noted by the authors immediately below Algorithm 2 (lines 1529–1530), the ball-relaxed problem minimizes a concave quadratic over the convex ball $\mathbb{B}^m_\downarrow(\mathbf{0}, 1)$, so projected gradient guarantees convergence to a critical fixed point rather than a global minimizer; for unfavorable initializations $\mathbf{w}^{(0)}$, the limit $\mathbf{w}^\star$ need not globally minimize the ball-relaxed problem, and $\mathsf{P}^{-1}\mathbf{u}$ need not belong to $\mathrm{prox}_{\frac{1}{\rho} h_1}(\mathbf{x})$.
- **Compiling counterexample** (`ProxH1.lean`): `witness_projGrad_zero_trapped` proves that $\mathbf{w} = \mathbf{0} \in \mathbb{B}^n_\downarrow(\mathbf{0}, 1)$ is a fixed point of `projGradStepH1` for every $\rho > 0$; at $\mathbf{x} = (10, 10) \in \mathbb{R}^2_\downarrow$, $\rho = 1$, and $\mathbf{w}^{(0)} = \mathbf{0}$, `algProxH1 1 x 0 = 0`, whereas `0 ∉ proxOp (hpEReal 1) 1 x`.
- **Repaired formalization** (`ProxH1.lean`): `projGradSeqH1_converges` and `algProxH1_inner_tendsto` prove unconditional finite-length Kurdyka–Łojasiewicz convergence of the projected-gradient iteration to a limiting-subdifferential critical fixed point on $\mathbb{B}^m_\downarrow(\mathbf{0}, 1)$; `algProxH1Exact_mem_proxOp` proves unconditional proximal membership for the exact ball-minimization counterpart `algProxH1Exact`; and `algProxH1_mem_proxOp` proves `algProxH1 ρ x w0 ∈ proxOp (hpEReal 1) (1 / ρ) x` under the explicit global-optimality hypothesis `hmin` on the projected-gradient limit (inhabited on $\mathbb{R}^3$ by `witness_fin3_zero_tail_proxOp`).

## Source & Attribution

- **Title**: *Computing Proximity Operators of Scale and Signed Permutation Invariant Functions*
- **Author(s)**: Jianqing Jia, Ashley Prater-Bennette, Lixin Shen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2404.00713 (`arXiv:2404.00713v1`); arXiv math.OC (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions and theorems are formalized on `EuclideanSpace ℝ (Fin n)` inside `namespace Papers.arxiv_2404_00713` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external pillar axioms or open-conjecture hypotheses.

Important scope notes and disclosures:

1. **Projected gradient convergence vs. global optimality in Section 4.3 (Algorithm 2 and the projected-gradient iteration)**:
   - `projGradSeqH1_converges` and `algProxH1_inner_tendsto` prove unconditional finite-length Kurdyka–Łojasiewicz convergence of the projected-gradient iteration to a limiting-subdifferential critical fixed point of `h1BallERealObj` on the reduced monotone closed unit ball $\mathbb{B}^m_\downarrow(\mathbf{0}, 1)$.
   - Because the ball-relaxed problem minimizes a concave quadratic over a convex set, an arbitrary starting point can remain trapped at a non-optimal critical point (for instance $\mathbf{w}^{(0)} = \mathbf{0}$, witnessed by `witness_projGrad_zero_trapped`). Accordingly, `algProxH1_mem_proxOp` proves `algProxH1 ρ x w0 ∈ proxOp (hpEReal 1) (1 / ρ) x` conditionally on global optimality of the projected-gradient limit over $\mathbb{B}^m_\downarrow(\mathbf{0}, 1)$, alongside the unconditional exact-minimization algorithm `algProxH1Exact` (`algProxH1Exact_mem_proxOp`).
2. **Figure assets**:
   - Six `.eps` files referenced via `\includegraphics` in `MP_Main.tex` (`ProxHaar2.eps`, `ProxH2D2S.eps`, `ProxH2D2G.eps`, `ProxH1_Non_Sparse.eps`, `ProxH1_SparseRegion.eps`, `ProxH1_Numerical_Sparse.eps`) are not present in the source archive. Every plotted partition, curve, and region described in the text (`regionIL0`–`regionIIIL0`, `regionIH2`–`regionIIIH2`, `S1H1`, `S2H1`, `h1I1`–`h1I3`, `h1I11`–`h1I24`) is formalized analytically.
3. **Minor display-equation typography and statement repairs**:
   - Two intermediate proof displays in `MP_Main.tex` contain typographical extra factors that do not affect the theorem statements: line 639 in the proof of Theorem 3.2 contains a duplicate $\rho$ in $\frac{\rho}{4}\rho(x_2^2 - x_1^2)\cos(2\theta)$ (while the derivative $Q'(\theta)$ on line 645 is exact), and line 1307 in the proof of Lemma 4.6 carries an extra $1/\rho$ factor in $L'(0)$ (the true expression $2\sqrt{2}/\|\mathbf{x}\|_2^2 \cdot (x_1^2 - x_2^2 - x_1 x_2)$ is proved in `LH1Deriv_zero_val` and yields Lemma 4.6(ii) as stated).
   - Five unqualified statement discrepancies in `MP_Main.tex` are repaired with explicit hypotheses and documented with compiling counterexamples in `## Formalization Notes`, [`ErrataCounterexamples.lean`](Papers/arxiv_2404_00713/ErrataCounterexamples.lean), [`ProxH2.lean`](Papers/arxiv_2404_00713/ProxH2.lean), and [`ProxH1.lean`](Papers/arxiv_2404_00713/ProxH1.lean).

## Section-to-Module Mapping

| Source section / results | Lean module | Main declarations |
|:--- |:--- |:--- |
| Root entry module | [`Papers/arxiv_2404_00713.lean`](Papers/arxiv_2404_00713/) | Re-exports all paper modules |
| Section 2: Cones, $\mathcal{P}_n$, invariance, $\Gamma(\mathbb{R}^n)$, $\mathrm{prox}$ | [`Geometry.lean`](Papers/arxiv_2404_00713/Geometry.lean) | `nonnegOrthant`, `monotoneCone`, `unitSpherePlus`, `unitBallMonotone`, `IsSignedPermMatrix`, `exists_signedPerm_mem_monotoneCone`, `IsScaleInvariant`, `IsSignedPermInvariant`, `IsProperLsc`, `proxOp` |
| Section 2: Lemma 2.1, Lemma 2.2, Theorem 2.3 | [`WRD.lean`](Papers/arxiv_2404_00713/WRD.lean) | `proxOp_signedPermInvariant`, `proxOp_scaleInvariant`, `proxOp_subset_nonnegOrthant_of_pos`, `exists_mem_proxOp_monotoneCone`, `wrdF`, `wrdG`, `wrd_mem_proxOp_of_isMinOn`, `mem_proxOp_inter_nonneg_iff_wrd`, `mem_proxOp_iff_wrd_of_pos` |
| Section 2: Example 2.4 | [`L0Example.lean`](Papers/arxiv_2404_00713/L0Example.lean) | `l0EReal`, `isProperLsc_l0EReal`, `mem_proxOp_l0Norm_iff`, `isMinOn_wrdG_l0Norm_iff`, `wrdF_l0Norm_dStep_diff` |
| Section 2: Equation (6) | [`Basic.lean`](Papers/arxiv_2404_00713/Basic.lean) | `hpFun`, `h1Fun`, `h2Fun`, `hpEReal`, `isProperLsc_hpEReal`, `nonempty_proxOp_hpEReal`, `hpFun_fin_one_eq_l0Norm` |
| Section 3.2: Lemma 3.3, Lemma 3.4 | [`SphereQuadratic.lean`](Papers/arxiv_2404_00713/SphereQuadratic.lean) | `sphereQuadObj`, `isMinOn_sphereQuadObj_iff`, `taoAn_multiplier_unique`, `exists_smallest_eigenpair_of_isHermitian`, `isMinOn_sphereQuadObj_of_isLocalMinOn` |
| Section 3.1: Equation (7), Theorem 3.1, Theorem 3.2, regions | [`ProxH2Dim2.lean`](Papers/arxiv_2404_00713/ProxH2Dim2.lean) | `onesVecH2`, `A2`, `proxOp_h2_smul_onesVecH2_eq`, `thetaStarH2`, `wStarH2`, `mem_proxOp_h2_finTwo_iff`, `regionIL0`–`regionIIIL0`, `regionIH2`–`regionIIIH2` |
| Sections 3.2–3.4: Proposition 3.5, Theorem 3.6, Theorem 3.7, Theorem 3.8, Theorem 3.10, Algorithm 1 | [`ProxH2.lean`](Papers/arxiv_2404_00713/ProxH2.lean) | `delta2`, `alphaUnder`, `lamUnder`, `wUnder`, `propA_eig_iff`, `propA_smul_onesVecH2_zero_iff`, `propA_smul_onesVecH2_eigenpair`, `mem_proxOp_h2_of_wUnder_last_pos`, `wStar_last_eq_zero_of_le`, `mu2`, `isMinOn_wrdG_h2_iff_padZeroVec_of_mu2`, `zero_mem_proxOp_h2_of_norm_inf_le`, `algProxH2_mem_proxOp` |
| Section 4.1 & 4.2: Proposition 4.1, Theorem 4.2, Theorem 4.3, Proposition 4.4 | [`ProxH1Dim2/Sphere.lean`](Papers/arxiv_2404_00713/ProxH1Dim2/Sphere.lean) | `A1`, `optQuarticPoly`, `existsUnique_isMinOn_sphereQuadObj_A1`, `forall_lt_zero_of_isMinOn_sphereQuadObj_A1`, `proxOp_h1_smul_onesVec`, `zero_mem_proxOp_h1_of_norm_le`, `S1H1`, `S2H1`, `zero_notMem_proxOp_h1_of_mem_S1_union_S2` |
| Section 4.2: Lemma 4.6, Proposition 4.7 | [`ProxH1Dim2/Region.lean`](Papers/arxiv_2404_00713/ProxH1Dim2/Region.lean) | `alphaH1`, `wThetaH1`, `QH1`, `LH1`, `strictConvexOn_LH1`, `LH1_at_most_two_roots`, `thetaStarH1`, `wStarH1`, `isMinOn_wrdG_h1_finTwo` |
| Section 4.2: Theorem 4.8, Proposition 4.5 | [`ProxH1Dim2/Explicit.lean`](Papers/arxiv_2404_00713/ProxH1Dim2/Explicit.lean), [`ProxH1Dim2.lean`](Papers/arxiv_2404_00713/ProxH1Dim2.lean) | `h1I1`–`h1I3`, `h1I11`–`h1I24`, `proxOp_h1_finTwo_explicit`, `proxOp_h1_axis_two` |
| Section 4.3: Theorem 4.9, Theorem 4.10, projected-gradient iteration, Algorithm 2 | [`ProxH1.lean`](Papers/arxiv_2404_00713/ProxH1.lean) | `trimPrefixH1`, `padTailH1`, `posCoordCountH1`, `wStar_tail_eq_zero_of_tail_zero`, `eq_zero_or_isMinOn_sphere_of_isMinOn_ball`, `inner_smul_mem_proxOp_h1_of_isMinOn_ball`, `projGradSeqH1_converges`, `algProxH1Exact_mem_proxOp`, `algProxH1_mem_proxOp`, `witness_projGrad_zero_trapped` |
| Statement-discrepancy witnesses | [`ErrataCounterexamples.lean`](Papers/arxiv_2404_00713/ErrataCounterexamples.lean), [`ProxH2.lean`](Papers/arxiv_2404_00713/ProxH2.lean), [`ProxH1.lean`](Papers/arxiv_2404_00713/ProxH1.lean) | `erratum_prox_orthant_negL1`, `erratum_prox_orthant_negH1Sqrt2`, `erratum_example_haar_fin2`, `erratum_example_haar_fin3`, `erratum_h2_last_coord_zero`, `counterexample_zero_entry_smul_onesVec`, `erratum_h1_zero_tail`, `witness_projGrad_zero_trapped` |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2404_00713
lake exe axioms --module Papers.arxiv_2404_00713
```
