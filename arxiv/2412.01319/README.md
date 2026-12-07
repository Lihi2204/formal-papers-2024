# Formalization of `arXiv:2412.01319v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yuma Furuta, *On the classification of duality defects in $c=2$ compact boson CFTs with a discrete group orbifold* (`arXiv:2412.01319v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record mathematical statement discrepancies found in `Furuta2411.tex` (`arXiv:2412.01319v1`) during formalization in Lean 4, together with the corrected definitions/theorems and compiling counterexamples in `Papers/arxiv_2412_01319/Counterexamples.lean`.

### 1. Omitted Imaginary Unit in Torus Moduli (Equation (3.2), `Furuta2411.tex:284-287`)

- **Source statement**: Line 283 states that $\tau$ and $\rho$ are complex numbers with positive imaginary part, and Equation (3.2) prints
  $$\tau = \frac{G_{12}}{G_{11}} + \frac{\sqrt{\det G}}{G_{11}}, \qquad \rho = b + \sqrt{\det G}.$$
- **Note**: Without the imaginary unit $i$ before $\sqrt{\det G}/G_{11}$ and $\sqrt{\det G}$, both expressions are purely real ($\mathrm{Im}\,\tau = \mathrm{Im}\,\rho = 0$).
- **Counterexample and formalization**: `counterexample_eq_3_2_not_upperHalfPlane` (`Counterexamples.lean`) checks on the unit square torus (`standardUnitTorusBackground`, $\Lambda = I_2, B = 0$) that the printed expressions evaluate to $1$ with imaginary part $0$. `TorusBackground.complexModulus` and `TorusBackground.kahlerModulus` (`Defs.lean`) include the factor $i$, ensuring $\tau, \rho \in \mathbb{H}$.

### 2. Entry Typo in $\mathrm{SL}(2, \mathbb{Z})_\rho$ Charge Matrix (Equation (3.19), `Furuta2411.tex:407`)

- **Source statement**: Equation (3.19) prints the $4 \times 4$ charge matrix for $\begin{pmatrix} a' & b' \\ c' & d' \end{pmatrix} \in \mathrm{SL}(2, \mathbb{Z})_\rho$ with $(2, 3)$ entry $-c$ instead of $-c'$.
- **Note**: Substituting $-c$ (from the $\tau$-sector matrix $g$) makes the $4 \times 4$ matrix fail to preserve the Narain pairing $\eta$ and become singular when $c \neq c'$.
- **Counterexample and formalization**: `counterexample_eq_3_20_fails_narainEta` (`Counterexamples.lean`) verifies at $(g, g') = (1, S)$ that the printed matrix has determinant $0$ and $M^\top \eta M \neq \eta$. `tDualityChargeSLRho` (`Defs.lean`) uses $-g'_{10}$ (`-c'`) and preserves `narainEta` for all $g' \in \mathrm{SL}(2, \mathbb{Z})$.

### 3. Matrix-Entry Swap in Theorem 3.3 (Equation (3.26), `Furuta2411.tex:504`)

- **Source statement**: In Theorem 3.3, Equation (3.26) prints $\beta' = z_0$ instead of $\beta' = z'_0$.
- **Note**: Setting $\beta' = z_0$ uses the $\tau$-sector parameter $z_0$ rather than the $\rho$-sector parameter $z'_0$.
- **Counterexample and formalization**: `counterexample_eq_3_26_beta_prime_swap` (`Counterexamples.lean`) shows at $(\tau, \rho) = (i, i)$, $(N_1, N_2, W_1, W_2) = (1, 1, 1, 1)$, and $(x_0, y_0, x'_0, y'_0) = (0, 1, 1, 0)$ that $z_0 = -1 \neq 0 = z'_0$, and the printed matrix $\begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$ maps $i$ to $i - 1 \neq i$, whereas `thm_3_1_matrix_reconstruction` (`QuadraticCharacterization.lean`) uses `z0PrimeType00` and reconstructs $(1, 1)$.

### 4. Matrix-Entry Integrality Formulas for Type $(0, 1)$ (Theorem 3.5, Equation (3.49), `Furuta2411.tex:758-765`)

- **Source statement**: For $(m, i) = (0, 1)$, Theorem 3.5 sets $p = q = 1$ (`Furuta2411.tex:739`) and states in Equation (3.49) that
  $$z_0 = -\frac{2\Re\rho}{q}x_0 - \frac{p N_1 W_2}{q N_2 W_1}|\tau|^2 y_0, \qquad w_0 = -\left(2(\Re\rho) - \frac{2\Re\rho}{q}\right)y_0 + \frac{N_2 W_1}{N_1 W_2}x_0,$$
  $$z'_0 = \frac{2\Re\tau}{p}x'_0 - \frac{q W_1 W_2}{p N_1 N_2}|\rho|^2 y'_0, \qquad w'_0 = -\left(2(\Re\tau) + \frac{2\Re\tau}{p}\right)y'_0 + \frac{N_1 N_2}{W_1 W_2}x'_0.$$
- **Note**: Because $(m, i) = (0, 1)$ decouples $\tau$ and $\rho$ via $-\bar\tau = \tau - 2\mathrm{Re}\,\tau$ and $-\bar\rho = \rho - 2\mathrm{Re}\,\rho$ (with $\mathrm{Re}(-\bar\tau) = -\mathrm{Re}\,\tau$), the resulting formulas do not involve $p, q$ or interchange $\mathrm{Re}\,\tau \leftrightarrow \mathrm{Re}\,\rho$, and the shift signs in $z_0, z'_0, w'_0$ differ from those printed. The exact integrality expressions are
  $$z_0 = 2(\mathrm{Re}\,\tau) x_0 - \frac{N_1 W_2}{N_2 W_1}|\tau|^2 y_0, \qquad w_0 = \frac{N_2 W_1}{N_1 W_2} x_0,$$
  $$z'_0 = 2(\mathrm{Re}\,\rho) x'_0 - \frac{W_1 W_2}{N_1 N_2}|\rho|^2 y'_0, \qquad w'_0 = \frac{N_1 N_2}{W_1 W_2} x'_0.$$
- **Counterexample and formalization**: `counterexample_eq_3_44_type01_fails` (`Counterexamples.lean`) exhibits $(\tau, \rho) = (\frac{1}{3} + \frac{2\sqrt{2}}{3}i, i)$, $(N_1, N_2, W_1, W_2) = (1, 1, 1, 1)$, and $p = q = 1$: type-$(0, 1)$ self-duality holds via $(S, 1)$, whereas no integer tuple satisfies Equation (3.48) together with integrality of the printed Equation (3.49). `thm_3_3` (`QuadraticCharacterization.lean`) proves the exact equivalence using `z0Type01`–`w0PrimeType01` (`QuadraticEquations.lean`).

### 5. Type $(1, 1)$ Equations (Theorem 3.6, Equations (3.52) and (3.54), `Furuta2411.tex:782-783, 803-810`)

- **Source statement**: For $(m, i) = (1, 1)$ with $p\tau = q\rho + t$, Equation (3.52) writes $\frac{N_1 W_2}{N_2 W_1}(-\bar\rho) = g(\tau)$ and $\frac{W_1 W_2}{N_1 N_2}(-\bar\tau) = g'(\rho)$, and Equation (3.54) prints
  $$z_0 = \frac{t}{q}x_0 - \frac{p N_1 W_2}{q N_2 W_1}|\tau|^2 y_0, \qquad w_0 = -\left(2(\Re\rho) + \frac{t + 2q\Re\rho}{q}\right)y_0 + \frac{N_2 W_1}{N_1 W_2}x_0,$$
  $$z'_0 = -\frac{t}{p}x'_0 - \frac{q W_1 W_2}{p N_1 N_2}|\rho|^2 y'_0, \qquad w'_0 = -\left(2(\Re\tau) - \frac{t - 2p\Re\tau}{p}\right)y'_0 + \frac{N_1 N_2}{W_1 W_2}x'_0.$$
- **Note**: In Equation (3.52), the orbifold factors are applied to $(-\bar\rho, -\bar\tau)$ instead of $(\tau, \rho)$ in $\frac{N_1 W_2}{N_2 W_1}\tau = g(-\bar\rho)$ and $\frac{W_1 W_2}{N_1 N_2}\rho = g'(-\bar\tau)$. In Equation (3.54), $w_0$ and $w'_0$ omit the factors $p/q$ and $q/p$ on $x_0$ and $x'_0$, $z_0$ and $z'_0$ omit the shifts $+2\mathrm{Re}\,\rho$ and $+2\mathrm{Re}\,\tau$, and $w_0, w'_0$ mis-sign $\mathrm{Re}(-\bar\rho) = -\mathrm{Re}\,\rho$ and $\mathrm{Re}(-\bar\tau) = -\mathrm{Re}\,\tau$. The exact expressions are
  $$z_0 = \left(2\mathrm{Re}\,\rho + \frac{t}{q}\right)x_0 - \frac{p N_1 W_2}{q N_2 W_1}|\tau|^2 y_0, \qquad w_0 = -\frac{t}{q}y_0 + \frac{p N_2 W_1}{q N_1 W_2}x_0,$$
  $$z'_0 = \left(2\mathrm{Re}\,\tau - \frac{t}{p}\right)x'_0 - \frac{q W_1 W_2}{p N_1 N_2}|\rho|^2 y'_0, \qquad w'_0 = \frac{t}{p}y'_0 + \frac{q N_1 N_2}{p W_1 W_2}x'_0.$$
- **Counterexample and formalization**: `counterexample_eq_3_49_type11_fails` (`Counterexamples.lean`) exhibits $(\tau, \rho) = (i, 2i)$, $(p, q, t) = (2, 1, 0)$, and $(2, 1, 1, 1)$, where type-$(1, 1)$ self-duality holds via $(1, 1)$ while no integer solution satisfies printed Equation (3.54) (and Equation (3.52) at the same point requires $4i = g \cdot i$, which has no solution in $\mathrm{SL}(2, \mathbb{Z})$). `thm_3_4` (`QuadraticCharacterization.lean`) proves the exact equivalence via `z0Type11`–`w0PrimeType11`.

### 6. Bicritical Point Solutions at $(\tau, \rho) = (\omega, \alpha)$ (`Furuta2411.tex:881-892`)

- **Source statement**: At $(\omega, \alpha) = (e^{2\pi i/3}, -\frac{1}{2} + \frac{3\sqrt{3}}{2}i)$:
  1. For $(m, i) = (0, 0)$, lines 881–884 claim that $x_0 y_0 = 1$ introduces $(1, 1)$ into the complete solution set $\{(1, 0), (0, 1), (1, 1)\}$ for $\tau = \omega$.
  2. For $(m, i) = (1, 0)$ with $(p, q, t) = (3, 1, -1)$, lines 888–892 claim $x'_0 y'_0 \le p/q = 3$ and list $(x', y') \in \{(1, 0), (0, 1), (1, 1), (2, 1), (1, 2)\}$.
- **Note**:
  1. At $\tau = \omega$ ($\mathrm{Re}\,\omega = -1/2$, $|\omega| = 1$), the quadratic equation for $N_1 = N_2 = W_1 = W_2 = 1$ is $x^2 + xy + y^2 = 1$. Its integer solutions are $\pm(1, 0), \pm(0, 1), \pm(1, -1)$ ($x_0 y_0 = -1$), whereas $(1, 1)$ evaluates to $3 \neq 1$ (and fails for all positive $(N_1, N_2, W_1, W_2)$).
  2. At $\rho = \alpha$ with $(p, q) = (3, 1)$, `quadEqRhoScaled_product_bound` gives $2(|\alpha| - |\mathrm{Re}\,\alpha|)|x'_0 y'_0| = (2\sqrt{7} - 1)|x'_0 y'_0| \le 3$, forcing $|x'_0 y'_0| < 1$ and hence $x'_0 = 0 \vee y'_0 = 0$ for every positive $(N_1, N_2, W_1, W_2)$. Moreover, `not_isSelfDualModuli_one_zero_bicritical` shows that no positive orbifold orders admit type-$(1, 0)$ self-duality at $(\omega, \alpha)$.
- **Counterexample and formalization**: Verified in `counterexample_bicritical_one_one_fails`, `counterexample_bicritical_scaled_rho_fails` (`Counterexamples.lean`), and `quadEqTau00_one_rho_iff`, `bicritical_type00_coprime_iff`, `bicritical_order_three_witness`, `not_isSelfDualModuli_one_zero_bicritical` (`MulticriticalPoints.lean`).

### 7. Multicritical Line $(\tau, \rho) = (it, \frac{1}{2} + it)$ (`Furuta2411.tex:917-934`)

- **Source statement**:
  1. Equations (4.1) and (4.4) (`Furuta2411.tex:918, 932`) print $(N_1 W_2)$ and $(W_1 W_2)$ without exponents ${}^2$.
  2. Line 934 claims that Proposition 3.7 applies to $\rho = \frac{1}{2} + it$ whenever $t \neq \frac{\sqrt{3}}{2}$.
- **Note**:
  1. The coefficients of $y^2$ and $y'^2$ in `quadEqTau00` and `quadEqRho00` are $(N_1 W_2)^2 |\tau|^2$ and $(W_1 W_2)^2 |\rho|^2$.
  2. At $\rho = \frac{1}{2} + it$, `Prop32Domain` requires $t^2 > \frac{1}{2} + \frac{1}{4}$, i.e., $t > \frac{\sqrt{3}}{2}$ (not $t \neq \frac{\sqrt{3}}{2}$). For $0 < t < \frac{\sqrt{3}}{2}$, Proposition 3.7 does not apply; in particular, at $t = 1/2$, $(x', y') = (1, 2)$ solves the $\rho$-quadratic equation at $(1, 1, 1, 1)$ with integral $(z'_0, w'_0) = (-1, -1)$, and $(2, 1, 1, 1)$ admits type-$(1, 0)$ self-duality.
- **Counterexample and formalization**: Verified in `counterexample_eq_4_1_missing_square`, `counterexample_eq_4_4_missing_square`, `counterexample_multicritical_t_ne_sqrt3_half` (`Counterexamples.lean`), and `prop32Domain_multicriticalRho_iff`, `quadEqRho00_multicriticalRho_half_one_two`, `multicritical_type00_branches_iff`, `multicritical_sqrt_three_div_two_type00_iff`, `isSelfDualModuli_one_zero_multicritical_half` (`MulticriticalPoints.lean`).

## Source & Attribution

- **Title**: *On the classification of duality defects in $c=2$ compact boson CFTs with a discrete group orbifold*
- **Author(s)**: Yuma Furuta
- **Copyright**: Copyright © 2024 Yuma Furuta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.01319 (`arXiv:2412.01319v1`); DOI: https://doi.org/10.1007/JHEP06(2025)219; arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, propositions, lemmas, theorems, worked examples, and appendix proofs in `Furuta2411.tex` (`arXiv:2412.01319v1`), verified under standard Lean axioms:

- **Section 2 ($c=1$ shift orbifolds and $\mathrm{TY}(\mathbb{Z}_k)$)**: Momentum spectrum `(p_L, p_R)`, shift-invariance character condition (`exp_theta_shift_eq_iff_dvd`), orbifold radius scaling `(W/N)R`, self-duality (`isCircleSelfDual_iff_eq_sqrt`), defect matrix `circleDefectMatrix`, and the commutative Tambara–Yamagami fusion ring `TambaraYamagamiZ k` (`CommRing`, fusion rules, and non-invertibility for `k ≥ 2`).
- **Section 3.1 ($c=2$ moduli, T-duality, and generalized metric)**: Target-torus backgrounds `TorusBackground` (`GL (Fin 2) ℝ × Skew(2, ℝ)`), moduli `(τ, ρ) ∈ ℍ × ℍ` (`moduli_surjective`), Proposition 3.1 (`prop_3_1`), $\mathrm{O}(2,2;\mathbb{Z})$ charge generators, semidirect conjugation relations, generalized metric congruence (`shiftOrbifold_generalizedMetric_iff`), and end-to-end `shiftOrbifold` self-duality bridges.
- **Section 3.2 (Quadratic equation characterizations)**: Lemma 3.2 (`lemma_3_1`), real and imaginary-quadratic linear relations $p\tau = q\rho + t$, and complete `↔` characterizations (`thm_3_1`–`thm_3_4`, corresponding to Theorems 3.3–3.6) for all four T-duality types $(m, i) \in (\mathbb{Z}/2\mathbb{Z})^2$ with explicit $\mathrm{SL}(2, \mathbb{Z})$ matrix reconstruction and consistency checks.
- **Section 3.3 & Appendix A (Solution bounds and examples)**: Proposition 3.7 (`prop_3_2`, `quadEqTauScaled_product_bound`, `quadEqRhoScaled_product_bound`), $S$/$T$ generator factorizations, modular fundamental domain coverage (`prop32Domain_of_mem_fdo`, `prop32Domain_iff_of_mem_fd`), the $4$- and $16$-element projective classification at $(\tau, \rho) = (i, i)$, and the corrected analysis at the bicritical point $(\omega, \alpha)$.
- **Section 4 (Multicritical line)**: Exact four-branch classification along $(\tau, \rho) = (it, \frac{1}{2} + it)$ (`multicritical_type00_branches_iff`), unique coprime orbifold parameters for Branches 1–3, concrete rational realization of Branch 4 at $t = 6/5$, the boundary corner $t = \sqrt{3}/2$, and classification of types $(1, 0)$, $(0, 1)$, and $(1, 1)$.

Physical motivations phrased in path-integral or quantum-field-theoretic prose (such as half-space gauging boundary conditions in Section 2.2 and open future directions in Section 5) are represented through their explicit algebraic, lattice, and modular-group formulations. Several statement typos and false parameter claims in the source preprint are corrected in the theorem statements and documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2412_01319.lean` | Root module importing and exporting all submodules |
| `Papers/arxiv_2412_01319/Defs.lean` | Core carriers, `TorusBackground`, moduli actions, $\mathrm{O}(2,2;\mathbb{Z})$ charges, and generalized metric |
| `Papers/arxiv_2412_01319/QuadraticEquations.lean` | `IsIntReal`, unscaled/scaled quadratic predicates, matrix-entry expressions, and `Prop32Domain` |
| `Papers/arxiv_2412_01319/ShiftOrbifold.lean` | Section 2 $c=1$ shift orbifold, `TambaraYamagamiZ`, `TorusBackground.ofModuli`, and `prop_3_1` |
| `Papers/arxiv_2412_01319/TorusTDuality.lean` | $\mathrm{O}(2,2;\mathbb{Z})$ Narain-form preservation, semidirect relations, generalized metric, and bridges |
| `Papers/arxiv_2412_01319/QuadraticCharacterization.lean` | Section 3.2 (`lemma_3_1`, `thm_3_1`–`thm_3_4`, matrix reconstruction, linear relations) |
| `Papers/arxiv_2412_01319/SolutionBounds.lean` | Section 3.3 & Appendix A (`prop_3_2`, $S$/$T$ factorizations, fundamental domain, $(i, i)$ counts) |
| `Papers/arxiv_2412_01319/MulticriticalPoints.lean` | Section 3.3 bicritical point $(\omega, \alpha)$ and Section 4 multicritical line $(it, \frac{1}{2}+it)$ |
| `Papers/arxiv_2412_01319/Counterexamples.lean` | Non-trivial $B \neq 0$ joint non-vacuity across all four types and formalization notes counterexamples |
| `## Formalization Notes` | Formalization notes and counterexamples for source statement discrepancies |
