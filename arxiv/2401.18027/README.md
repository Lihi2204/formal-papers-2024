# Affine Toda Field Theories Related to $\mathbf{D}_r$ Algebras and Their Real Hamiltonian Forms

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir S. Gerdjikov and Georgi G. Grahovski, *"On affine Toda field theories related to ${\bf D}_r$ algebras and their real Hamiltonian forms"*, `arXiv:2401.18027v2`, *J. Phys.: Conf. Ser.* **2719** (2024) 012004, DOI `10.1088/1742-6596/2719/1/012004`.

## Scope

All declarations live inside `namespace Papers.arxiv_2401_18027` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers every mathematical definition, algebraic identity, symplectic and Hamiltonian reduction, Remark 1 (Eq. (10)), and Proposition 1 (Eqs. (31)–(32)) in Sections 1–4 of `main.tex` (up to `\end{document}` at line 920). Section 5 consists of concluding remarks on future generalizations (compositions $\mathcal{C}_0 \circ \mathcal{C}^\#$ and inverse scattering continuous-spectrum rays) without formal theorem statements. Minor typographical discrepancies in the source equations are documented with compiling counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2401_18027.lean`](Papers/arxiv_2401_18027/) — root re-export module importing all submodules below.
- [`Papers/arxiv_2401_18027/Basic.lean`](Papers/arxiv_2401_18027/Basic.lean) — ATFT Hamiltonian densities (Eq. (7)), Lax pair zero-curvature relations (Eqs. (2)–(5)), canonical symplectic structure (`TauCeti.stdSymplecticForm`) and Poisson brackets (`TauCeti.SymplecticForm.poissonBracket`, Eqs. (8)–(9)), admissible roots, Kac marks (Eq. (6) and Remark 1, Eq. (10), linked to `TauCeti.AffineDynkinType.D`), and fundamental weights of $\mathbf{D}_r^{(1)}$ and $\mathbf{B}_r^{(1)}$ (Eqs. (21), (24), (25), (28)).
- [`Papers/arxiv_2401_18027/Complexification.lean`](Papers/arxiv_2401_18027/Complexification.lean) — complexification of the ATFT phase space and Hamiltonian density (Eqs. (12)–(15)), involution compatibility (Eqs. (11), (17)), and real Hamiltonian form (RHF) eigenspace decomposition (Eqs. (16), (18)–(20)).
- [`Papers/arxiv_2401_18027/ReductionDB.lean`](Papers/arxiv_2401_18027/ReductionDB.lean) — $\mathbb{Z}_2$ external automorphism reduction $\mathbf{D}_{r+1}^{(1)} \to \mathbf{B}_r^{(1)}$ ($r \ge 3$; Section 4.1, `main.tex:454-497`, Eqs. (22)–(24)) and special case $\mathbf{D}_4^{(1)} \to \mathbf{B}_3^{(1)}$ (Section 4.2, `main.tex:642-671`, Eqs. (26)–(28)), together with compiling counterexamples (`counterexample_eq_E4_2a`, `counterexample_eq_H4H`) to literal coordinate misprints in the source.
- [`Papers/arxiv_2401_18027/ReductionDG2.lean`](Papers/arxiv_2401_18027/ReductionDG2.lean) — $\mathbb{Z}_3$ triality outer automorphism $\mathcal{W}^\#$ of $\mathbf{D}_4^{(1)}$ (Eqs. (29)–(30), linked to `TauCeti.trialityPermD4`), $\mathbb{Z}_3$-averaged admissible roots and Kac marks $(1, 3, 2)$ of $\mathbf{G}_2^{(1)}$, fixed-point subspace $\ker(\mathcal{W}^\# - \mathrm{id})$, reduction $\mathcal{H}_{\mathbf{D}_4^{(1)}} \to \mathcal{H}_{\mathbf{G}_2^{(1)}}$ (Section 4.3, unnumbered Hamiltonian display at `main.tex:694-696`), bundled Proposition 1 (`proposition_1_rhf_reductions`, Eqs. (31)–(32)), and non-vacuity checks (`proposition_1_nonvacuous`).

## Formalization Notes

The notes below record minor typographical and indexing discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2401.18027v2`) during formalization, together with their exact amended statements and compiling counterexamples in Lean 4.

1. **Kinetic summation upper limit and potential index shift in Eq. (21) (`main.tex:347-348`)**
   - *Source text*: Writes $H_{\mathbf{D}_r^{(1)}} = \int_{-\infty}^{\infty} \mathrm{d}x\,\bigl(\sum_{k=1}^r p_k^2/2 + \sum_{k=1}^r n_k e^{2(q_k - q_{k-1})} + e^{2(q_{r+1} - q_r)} + e^{-2(q_{r+1} + q_r)} + e^{2(q_1 + q_2)}\bigr)$ on the $(r+1)$-dimensional phase space $\mathbf{q} = \sum_{k=1}^{r+1} q_k e_k$ (`main.tex:335`).
   - *Discrepancy*: The kinetic sum runs over $1 \le k \le r$ instead of $1 \le k \le r+1$ (omitting $\frac{1}{2} p_{r+1}^2$), and the interior potential sum $\sum_{k=1}^r n_k e^{2(q_k - q_{k-1})}$ references an undefined coordinate $q_0$ at $k=1$ while duplicating the $k=r$ root $\alpha_r = e_r - e_{r+1}$ already written explicitly as $e^{2(q_{r+1}-q_r)}$ (and inverting the sign in the exponent since $\langle e_k - e_{k+1}, \mathbf{q}\rangle = q_k - q_{k+1}$, so $-2\langle \alpha_k, \mathbf{q}\rangle = 2(q_{k+1} - q_k)$).
   - *Repair*: In `Papers.arxiv_2401_18027.dAffineHamiltonianDensity_eq` (`Basic.lean`), the kinetic term is $\frac{1}{2}\sum_{k=1}^{r+1} p_k^2$ and the interior sum is $\sum_{k=1}^{r-1} n_k e^{2(q_{k+1} - q_k)}$ with $n_1 = 1$ and $n_k = 2$ ($2 \le k \le r-1$), matching Eq. (7) (`main.tex:197-200`, at exponent scale $c = 2$ as in Eq. (2) at `main.tex:155`).

2. **Mixed $0$-based and $1$-based indexing in Eq. (25) (`main.tex:634-635`)**
   - *Source text*: Writes $\sum_{k=0}^3 p_k^2/2$ alongside coordinates $q_1, q_2, q_3, q_4$ in the potential terms (and has a duplicate `+` sign before $e^{2(q_2 - q_1)}$).
   - *Repair*: In `Papers.arxiv_2401_18027.d4AffineHamiltonianDensity_eq` (`Basic.lean`), both $\mathbf{q}$ and $\mathbf{p}$ use consistent $4$-component indexing $(p_1^2 + p_2^2 + p_3^2 + p_4^2)/2$.

3. **Potential index shift in Eq. (24) (`main.tex:496`) and omitted affine term in Eq. (28) (`main.tex:669-670`)**
   - *Source text*: Eq. (24) writes $\sum_{k=1}^{r-1} n_k e^{2(q_k - q_{k-1})}$, referencing an undefined $q_0$ instead of $\sum_{k=1}^{r-1} n_k e^{2(q_{k+1} - q_k)}$ for $\beta_k = e_k - e_{k+1}$. Eq. (28) omits the affine root term $e^{2(q_1^+ + q_2^+)}$ corresponding to $\beta_0 = -(e_1 + e_2)$.
   - *Repair*: Amended in `Papers.arxiv_2401_18027.bAffineHamiltonianDensity_eq` and `Papers.arxiv_2401_18027.b3AffineHamiltonianDensity_eq` (`Basic.lean`).

4. **Cosine argument, sign/index, and omitted affine term in Eq. (22) (`main.tex:490`) and Eq. (26) (`main.tex:663`)**
   - *Source text*: Eq. (22) writes $\mathcal{H}^{\mathbb{R}} = \frac{1}{2}\sum_{k=1}^r (p_k^+)^2 - \frac{1}{2}(p_{r+1}^-)^2 + \sum_{k=1}^r n_k e^{2(q_{k+1}^+ - q_k^+)} + e^{2 q_{r+1}^+} \cos q_{r+1}^-$, and Eq. (26) specializes this to $+ 2 e^{-2 q_3^+} \cos q_4^-$.
   - *Discrepancy*: For the two tail roots $\alpha_r = e_r - e_{r+1}$ and $\alpha_{r+1} = e_r + e_{r+1}$ of $\mathbf{D}_{r+1}^{(1)}$, the Kac marks are $n_r = n_{r+1} = 1$, their projections onto $\mathbb{E}_+$ and $\mathbb{E}_-$ are $\beta_r = e_r$ and $\gamma_r = -e_{r+1}$ (unnumbered displays in Section 4.1, `main.tex:479-486`), and the exponential factor in Eq. (14) (`main.tex:258-261`, at exponent scale $c = 2$ as in Eq. (2) at `main.tex:155`) is $e^{-2\langle \alpha_j, \mathbf{q}^{\mathbb{C}}\rangle}$, which yields
     $$e^{-2(q_r^+ - i q_{r+1}^-)} + e^{-2(q_r^+ + i q_{r+1}^-)} = 2 e^{-2 q_r^+} \cos(2 q_{r+1}^-),$$
     with argument $2 q_{r+1}^-$ (not $q_{r+1}^-$), exponent $-2 q_r^+$ (not $+2 q_{r+1}^+$), and the affine root term $e^{2(q_1^+ + q_2^+)}$ from $\alpha_0 = -(e_1 + e_2)$ retained.
   - *Counterexample & Repair*: `Papers.arxiv_2401_18027.counterexample_eq_H4H` (`ReductionDB.lean`) exhibits an explicit phase-space configuration in $\mathcal{M}_+^{\mathbb{C}}$ where the literal formula in Eq. (22) disagrees with the complexified Hamiltonian density Eq. (14); `dExternalRHFHamiltonianDensity_eq` and `d4ExternalRHFHamiltonianDensity_eq` prove the exact reduced densities.

5. **Basis action of $\mathcal{C}^\#$ in Section 4.2 (unnumbered display at `main.tex:642-645`)**
   - *Source text*: Writes $\mathcal{C}^\#(e_3) = e_4$ and $\mathcal{C}^\#(e_4) = e_3$ while simultaneously stating $\mathcal{C}^\#(\alpha_2) = \alpha_2$, $\mathcal{C}^\#(\alpha_3) = \alpha_4$, and $\mathcal{C}^\#(\alpha_4) = \alpha_3$.
   - *Discrepancy*: For $\alpha_2 = e_2 - e_3$, $\alpha_3 = e_3 - e_4$, and $\alpha_4 = e_3 + e_4$, swapping $e_3 \leftrightarrow e_4$ sends $\alpha_2 \mapsto e_2 - e_4 \neq \alpha_2$ and $\alpha_3 \mapsto -\alpha_3 \neq \alpha_4$. The unique orthogonal reflection inducing $\alpha_3 \leftrightarrow \alpha_4$ while fixing $\alpha_0, \alpha_1, \alpha_2$ is $\mathcal{C}^\#(e_3) = e_3$, $\mathcal{C}^\#(e_4) = -e_4$ (matching the unnumbered display in Section 4.1 at `main.tex:466-469` for $r = 3$).
   - *Counterexample & Repair*: `Papers.arxiv_2401_18027.counterexample_eq_E4_2a` (`ReductionDB.lean`) provides a counterexample to the literal swap $e_3 \leftrightarrow e_4$, and `dExternalInvolution 3` formalizes the exact $\mathbb{Z}_2$ automorphism (`dExternalInvolution_dAffineRoot_le`, `dExternalInvolution_dAffineRoot_penultimate`, `dExternalInvolution_dAffineRoot_last`).

6. **Transposed Kac marks in the $\mathbf{G}_2^{(1)}$ Hamiltonian (unnumbered display at `main.tex:694-696`) and fixed-point constraint (`main.tex:697`)**
   - *Source text*: Writes $H_{\mathbf{G}_2^{(1)}} = \int_{-\infty}^{\infty} \mathrm{d}x\,\bigl(\frac{1}{2}((p_1^+)^2 + (p_2^+)^2 + (p_3^+)^2) + e^{-2(\beta_0, \mathbf{q})} + 2 e^{-2(\beta_1, \mathbf{q})} + 3 e^{-2(\beta_2, \mathbf{q})}\bigr)$ with $\beta_0 = -(e_1 + e_2)$, $\beta_1 = \frac{1}{3}(e_1 - e_2 + 2 e_3)$, and $\beta_2 = e_2 - e_3$, and states at `main.tex:697` that $\mathbf{q}, \mathbf{p}$ satisfy $q_1 + q_2 + q_3 = 0$ and $p_1 + p_2 + p_3 = 0$.
   - *Discrepancy*: With $\beta_0 = -(e_1 + e_2)$, $\beta_1 = \frac{1}{3}(e_1 - e_2 + 2 e_3)$, and $\beta_2 = e_2 - e_3$, the null-root relation $\sum_{k=0}^2 n_k \beta_k = 0$ (Eq. (6), `main.tex:192-194`) requires $(n_0, n_1, n_2) = (1, 3, 2)$ (Kac mark $3$ on the short root $\beta_1$ and $2$ on the long root $\beta_2$, so the potential is $e^{-2\langle \beta_0, \mathbf{q}\rangle} + 3 e^{-2\langle \beta_1, \mathbf{q}\rangle} + 2 e^{-2\langle \beta_2, \mathbf{q}\rangle}$). Moreover, the fixed-point equations $\mathcal{W}^\#(\mathbf{q}) = \mathbf{q}$ of Eq. (29) (`main.tex:680-681`) are $q_4 = 0$ and $-q_1 + q_2 + q_3 = 0$ (whereas $q_1 + q_2 + q_3 = 0$ is not $\mathcal{W}^\#$-invariant).
   - *Repair*: Proved in `Papers.arxiv_2401_18027.sum_g2AffineMark_smul_g2AffineRoot`, `d4TrialityOperator_fixed_iff`, `g2AffineHamiltonianDensity_eq`, and `d4TrialityHamiltonianDensity_eq_g2Affine` (`ReductionDG2.lean`).

7. **Sign of the minimal root $\alpha_0$ in Section 4 (unnumbered displays at `main.tex:327` and `main.tex:639`)**
   - *Source text*: Lists $\alpha_0 = e_1 + e_2$ in the admissible roots of $\mathbf{D}_{r+1}^{(1)}$ (`main.tex:327`) and in $\overline{\pi}(\mathbf{D}_4^{(1)})$ (`main.tex:639`).
   - *Discrepancy*: The minimal root satisfies $-\alpha_0 = \sum_{k=1}^{r+1} n_k \alpha_k$ (Eq. (6), `main.tex:192-194`), which requires the leading minus sign $\alpha_0 = -(e_1 + e_2)$ (consistent with the affine potential term $e^{2(q_1 + q_2)} = e^{-2\langle \alpha_0, \mathbf{q}\rangle}$ in Eqs. (21), (24), and (25), and with $\beta_0 = -(e_1 + e_2)$ in Section 4.3 at `main.tex:688`).
   - *Repair*: In `Papers.arxiv_2401_18027.dAffineRoot` and `Papers.arxiv_2401_18027.bAffineRoot` (`Basic.lean`), $\alpha_0 = -(e_1 + e_2)$ and $\beta_0 = -(e_1 + e_2)$, satisfying the null-root relations `sum_dAffineMark_smul_dAffineRoot` and `sum_bAffineMark_smul_bAffineRoot`.

8. **Lower summation index in Eq. (14) (`main.tex:258`) and stray factor $i$ in Eq. (15) (`main.tex:262`)**
   - *Source text*: Eq. (14) writes the complexified potential sum as $\sum_{k=1}^r n_k e^{-(\mathbf{q}^0, \alpha_k)} \cos((\mathbf{q}^1, \alpha_k))$ (starting at $k = 1$), and Eq. (15) writes the complexified symplectic form as $\omega^{\mathbb{C}} = (d\mathbf{p}^0 \wedge i\, d\mathbf{q}^0) - (d\mathbf{p}^1 \wedge d\mathbf{q}^1)$.
   - *Discrepancy*: The affine Toda Hamiltonian Eq. (7) sums over all admissible roots $k = 0, \dots, r$ including the minimal root $\alpha_0$ (as also noted after Eq. (20)), and the factor $i$ in the first term of Eq. (15) is a typographical slip inconsistent with the real canonical Poisson brackets $\{q_k^0, p_j^0\} = -\{q_k^1, p_j^1\} = \delta_{kj}$ in Eq. (13) and the reduced real symplectic forms in Eqs. (23) and (27).
   - *Repair*: In `Papers/arxiv_2401_18027/Complexification.lean`, the complexified Hamiltonian density sums over the full admissible root index set (including $k = 0$), and the complexified symplectic form drops the stray factor $i$ so that it induces the canonical Poisson brackets of Eq. (13).

## Source & Attribution

- **Title**: *On affine Toda field theories related to ${\bf D}_r$ algebras and their real Hamiltonian forms*
- **Authors / Creators**: Vladimir S. Gerdjikov, Georgi G. Grahovski
- **Copyright**: Copyright © 2024 the author(s)
- **Source & Publication**: `arXiv:2401.18027v2` (<https://arxiv.org/abs/2401.18027>), published in *J. Phys.: Conf. Ser.* **2719** (2024) 012004, DOI <https://doi.org/10.1088/1742-6596/2719/1/012004>
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: As provided under Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work and this adapted formalization are provided as-is without warranties of any kind.
- **Adaptation / Modification Notice**: This repository directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint (`main.tex`), translating definitions, equations, and proofs into Lean 4 and repairing minor index and coefficient misprints documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement of this formalization by Vladimir S. Gerdjikov, Georgi G. Grahovski, or the publisher is implied.
