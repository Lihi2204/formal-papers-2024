# Formalization of *An Infinite Family of Real Quadratic Fields with Three Classes of Perfect Unary Forms* (`arXiv:2404.01538`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Infinite Family of Real Quadratic Fields with Three Classes of Perfect Unary Forms*
- **Author(s)**: Christian Porter
- **Copyright**: Copyright © 2024 Christian Porter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01538 (`arXiv:2404.01538v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes Christian Porter's *"An Infinite Family of Real Quadratic Fields with Three Classes of Perfect Unary Forms"* (`arXiv:2404.01538`, `main.tex`) in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using no external megatheorem axioms and assuming no open conjectures:

1. **General Theory of Positive Unary Forms (Section 1 & Section 2)**: Over a totally real number field $K$, we formalize positive definite quadratic forms, positive unary forms $a x^2$ ($a \in K_{>>0}$), the rational trace form $\mathrm{Tr}_{K/\mathbb{Q}}(a x^2)$ on $\mathcal{O}_K$, the minimum $\mu(a)$, the set of minimal vectors $\mathcal{M}(a)$, perfection (`IsPerfectUnaryForm`), Koecher's trace-orthogonality criterion (`isPerfectUnaryForm_iff_trace_orthogonal_eq_zero`), homothety and $GL_1(\mathcal{O}_K)$-equivalence, the class count $n_K$ (`perfectFormClassCount`), and neighbouring perfect forms.
2. **Base Forms $a_1 x^2$ and $a_2 x^2$ (Section 2, Lemma 2)**: For $K = \mathbb{Q}(\sqrt{d})$ with $d > 0$ squarefree, $d \equiv 2, 3 \pmod 4$, and $d = n^2 + r$ ($-n < r \le n$, $r \neq \pm 1$), we construct $a_1, a_2 = \frac{1}{2} \pm \frac{2n^2+r-1}{4n(n^2+r)}\sqrt{d}$, prove total positivity, establish $\mu(a_1) = \mu(a_2) = 1$, determine $\mathcal{M}(a_1)$ and $\mathcal{M}(a_2)$ in both regimes $r > -(n - 1)$ and $r = -(n - 1)$, and prove that $a_1 x^2$ and $a_2 x^2$ are neighbouring perfect unary forms.
3. **Total Positivity and Gauss Reduction of $a_3 x^2$ (Section 2)**: When the fundamental unit $u = \alpha + \beta\sqrt{d}$ satisfies $\beta = m(m + 2)$ for an odd integer $m \ge 3$, we prove that some prime $p \equiv 3 \pmod 4$ divides $\beta$, forcing $\alpha^2 - d\beta^2 = +1$ and hence $a_3 \in K_{>>0}$. Applying unimodular Gauss reduction in both congruence regimes $\alpha = k\beta^2 + \delta(\frac{m-1}{2}(m+2)^2 + 1)$ ($\delta \in \{1, -1\}$), we determine $\mu(a_3) = 2\varepsilon$, prove $\mathcal{M}(a_3) = \{\pm(n - \sqrt{d}), \pm(\alpha - \beta\sqrt{d})(n + \sqrt{d})\}$, and deduce that $a_3 x^2$ is a perfect unary form.
4. **Main Classification Theorem (Section 1, Theorem 1, both bullets)**: Under the hypotheses above:
   - **First bullet** ($\alpha \equiv \pm 1 \pmod{\beta^2}$, cited in `main.tex` line 99 from Leibak, Porter, and Ling, *J. Théor. Nombres Bordeaux* 35 (2024), Theorem 1.3): we also formalize a self-contained proof (`theorem_1_first_part`), showing $\mathcal{M}(a_3) = \{\pm(n - \sqrt{d})\}$, exhausting the fundamental interval $[-\frac{\beta}{2\alpha}, \frac{\beta}{2\alpha}]$, and concluding $n_K = 2$ with representatives $a_1, a_2$.
   - **Second bullet** ($\alpha \equiv \pm(\frac{m-1}{2}(m+2)^2 + 1) \pmod{\beta^2}$): we prove that $a_1, a_2, a_3$ represent three distinct equivalence classes, show that the conjugate form $a_4 = \alpha - \beta\sqrt{d}$ satisfies $a_3 = a_4 u^2$, exhaust all perfect unary forms over $K$ on $[-\frac{\beta}{2\alpha}, \frac{\beta}{2\alpha}]$, and conclude $n_K = 3$ (`theorem_1_second_part`).

## Formalization Notes

- **Theorem 1, fundamental unit qualifier (`main.tex` line 86 vs. Section 2 line 134)**: The statement of Theorem 1 in `main.tex` line 86 writes *"Let $\alpha + \beta \sqrt{d}$, and suppose $\beta = m(m+2)$..."*, omitting the qualifier that $u = \alpha + \beta\sqrt{d}$ is the fundamental unit of $K$, which is stated in Section 2 (`main.tex` line 134). Both `theorem_1_first_part` and `theorem_1_second_part` restore this via `hfu : IsFundamentalUnit u`.
- **Theorem 1, form $a_2$ misprint (`main.tex` line 90)**: `main.tex` line 90 writes $a_1 = \frac{1}{2} - \frac{2n^2+r-1}{4(n^2+r)n}\sqrt{d}$ instead of $a_2$; the formalization uses `formA2 θ n r` as in Lemma 2.
- **Section 2, $\mathcal{M}(a_2)$ boundary sign misprint (`main.tex` line 133)**: In the boundary case $r = -(n - 1)$, `main.tex` line 133 writes $n - \sqrt{d}$ instead of $n + \sqrt{d}$ in $\mathcal{M}(a_2)$; `BaseForms.lean` (`minimalVectors_formA2_of_eq`) proves the mathematically valid set $\{\pm 1, \pm(n + \theta), \pm(n - 1 + \theta)\}$.
- **Implicit squarefree hypothesis (`main.tex` lines 76, 85)**: In Lemma 2 (`BaseForms.lean`), `hd_sf : Squarefree d` is made explicit from the paper's quadratic-field context ($K = \mathbb{Q}(\sqrt{d})$ with $d$ squarefree) so that $\mathcal{O}_K = \mathbb{Z}[\sqrt{d}]$ when $d \equiv 2, 3 \pmod 4$.

## Module Structure & Source Correspondence

| Module | Source Location (`main.tex`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2404.01538/Defs.lean` | §1 (lines 61–74), §2 (lines 135, 211) | `IsPositiveDefiniteForm`, `IsPositiveUnaryForm`, `unaryTraceForm`, `unaryMin`, `minimalVectors`, `IsPerfectUnaryForm`, `isPerfectUnaryForm_iff_trace_orthogonal_eq_zero`, `HomotheticEquiv`, `UnitEquiv`, `PerfectFormEquiv`, `perfectFormClassCount`, `IsUnnormalizedNeighbour`, `IsNeighbouringForm`, `IsFundamentalUnit` |
| `Papers/arxiv-2404.01538/QuadraticFieldSetup.lean` | §1 (lines 61–74, 85–98), §2 (lines 102–127, 211–231) | `posRealHom`, `negRealHom`, `realRingHom_eq_pos_or_neg`, `isTotallyPositive_iff_pos_and_neg`, `isTotallyPositive_add_mul_gen_iff`, `isPerfectUnaryForm_quadraticConj`, `isPerfectUnaryForm_of_two_mem_coords`, `quadFormAt`, `minimalVectors_quadFormAt_eq_inter_of_mem_Ioo`, `exists_mem_Icc_perfectFormEquiv_quadFormAt`, `isFundamentalUnit_iff_eq_fundX_fundY`, `sq_add_rem_unique` |
| `Papers/arxiv-2404.01538/BaseForms.lean` | §2 Lemma 2 (lines 102–135) | `formA1`, `formA2`, `formA1_isTotallyPositive`, `formA2_isTotallyPositive`, `unaryMin_formA1`, `unaryMin_formA2`, `minimalVectors_formA1_of_gt`, `minimalVectors_formA1_of_eq`, `minimalVectors_formA2_of_gt`, `minimalVectors_formA2_of_eq`, `formA1_isPerfectUnaryForm`, `formA2_isPerfectUnaryForm`, `formA1_formA2_isNeighbouringForm` |
| `Papers/arxiv-2404.01538/GaussReduction.lean` | §2 (lines 137–231) | `formA3`, `gaussEps`, `exists_prime_dvd_mod_four_eq_three_of_odd_mul_add_two`, `norm_unit_eq_one_of_beta_eq`, `formA3_isTotallyPositive`, `unaryTraceForm_formA3_gaussReduced`, `unaryMin_formA3`, `minimalVectors_formA3`, `formA3_isPerfectUnaryForm` |
| `Papers/arxiv-2404.01538/MainTheorem.lean` | §1 Theorem 1 (lines 85–99), §2 (lines 128–231) | `recover_family_params`, `mainTheorem_minimalVectors_formA1`, `mainTheorem_minimalVectors_formA2`, `formA1_formA3_isUnnormalizedNeighbour`, `formA4`, `unitEquiv_formA4_formA3`, `formA1_not_perfectFormEquiv_formA2`, `formA1_not_perfectFormEquiv_formA3`, `formA2_not_perfectFormEquiv_formA3`, `exists_perfectFormEquiv_three_forms`, `theorem_1_first_part`, `theorem_1_second_part` |
| `Papers/arxiv-2404.01538.lean` | Paper umbrella re-exporting all modules | Re-exports all modules above |
