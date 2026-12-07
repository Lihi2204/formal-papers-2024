# New Averaged Type Algorithms for Solving Split Common Fixed-Point Problem for Demicontractive Mappings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Vasile Berinde and Khairul Saleh, *"New averaged type algorithms for solving split common fixed-point problem for demicontractive mappings"* (`arXiv:2406.15366v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the mathematical statement discrepancies found while formalizing the compiled LaTeX text (`\begin{document}` through `\end{document}`) of Vasile Berinde and Khairul Saleh, *"New averaged type algorithms for solving split common fixed-point problem for demicontractive mappings"*, `arXiv:2406.15366v1` (`main.tex`). Every mathematical defect below is substantiated by a machine-checked Lean counterexample satisfying all standing hypotheses of the paper, paired with the sharp amended statement (with Note 5 also recording the omitted domain-compatibility assumption $A(D) \subseteq E$ needed to apply $G$ on its domain $E$).

### 1. Missing positivity restriction on $\nu$ in Lemma 2.1

- **Source location**: `arXiv:2406.15366v1`, `main.tex`, Lemma 2.1 (lines 134–136).
- **Note**: The lemma states that if $G : D \to D$ is $\beta$-demicontractive, then $G_\nu = (1 - \nu) I + \nu G$ is $(1 + \beta/\nu - 1/\nu)$-demicontractive without restricting the sign of $\nu$. When $\nu < 0$, one obtains $1 + \beta/\nu - 1/\nu > 1$ for any $\beta < 1$, violating the demicontractive bound $< 1$, and the defining norm-square inequality itself fails (even with $\nu \ne 0$; at $\nu = 0$, $1 + \beta/\nu - 1/\nu$ is undefined).
- **Lean counterexample**: `Papers.arxiv_2406_15366.counterexample_lemma2_1_nonpos_nu` in [Preliminaries.lean](Papers/arxiv_2406_15366/Preliminaries.lean) ($H = D = \mathbb{R}$, $G \equiv 0$, $\beta = \frac{1}{2} \in (0, 1)$, $\nu = -1$, evaluated at $u = 1$ and $v = 0$).
- **Amended formalization**: `Papers.arxiv_2406_15366.isDemicontractiveOn_krasnoselskiiAvg` and `Papers.arxiv_2406_15366.mapsTo_and_isDemicontractiveOn_krasnoselskiiAvg` in [Preliminaries.lean](Papers/arxiv_2406_15366/Preliminaries.lean), assuming `0 < ν` (respectively `ν ∈ Set.Ioc 0 1`).

### 2. Omitted common fixed-point nonemptiness in Lemma 2.5

- **Source location**: `arXiv:2406.15366v1`, `main.tex`, Lemma 2.5 (lines 157–160).
- **Note**: Each $F_i$ being quasi-nonexpansive individually guarantees $\mathrm{Fix}(F_i) \ne \emptyset$, but does not ensure $\bigcap_{i=1}^n \mathrm{Fix}(F_i) \ne \emptyset$. Without nonemptiness of the common fixed-point set, $T = \sum_{i=1}^n b_i F_{a_i}$ can acquire fixed points while $\bigcap_{i=1}^n \mathrm{Fix}(F_i) = \emptyset$, so $\mathrm{Fix}(T) = \bigcap_{i=1}^n \mathrm{Fix}(F_i)$ fails (and the standard proof that $T$ is quasi-nonexpansive relies on $\bigcap_{i=1}^n \mathrm{Fix}(F_i) \ne \emptyset$).
- **Lean counterexample**: `Papers.arxiv_2406_15366.counterexample_lemma2_5_disjoint_fixedPoints` in [Preliminaries.lean](Papers/arxiv_2406_15366/Preliminaries.lean) ($H = \mathbb{R}$, $n = 2$, $F_0 \equiv 0$, $F_1 \equiv 2$, $a_i = b_i = \frac{1}{2}$, giving $\mathrm{Fix}(T) = \{1\} \ne \emptyset = \bigcap_{i=1}^2 \mathrm{Fix}(F_i)$).
- **Amended formalization**: `Papers.arxiv_2406_15366.convexCombKrasnoselskiiAvg_properties` and `Papers.arxiv_2406_15366.convexCombKrasnoselskiiAvg_univ_fin_properties` in [Preliminaries.lean](Papers/arxiv_2406_15366/Preliminaries.lean), assuming nonemptiness of the intersection of fixed-point sets.

### 3. Missing exponent $2$ on $\|u - S u\|$ in Lemma 2.6(1)–(2)

- **Source location**: `arXiv:2406.15366v1`, `main.tex`, Lemma 2.6 (lines 171–172).
- **Note**: In item (1), the second inequality prints $\langle u - S u, v - S u \rangle \le \frac{1}{2} \|u - S u\|$ instead of $\frac{1}{2} \|u - S u\|^2$; in item (2), the conclusion prints $\|S_a u - v\|^2 \le \|u - v\|^2 - a (1 - a) \|u - S u\|$ instead of subtracting $a (1 - a) \|u - S u\|^2$. Both inequalities fail without the square, for large $\|u - S u\|$ in (1) and small $\|u - S u\|$ in (2).
- **Lean counterexamples**: `Papers.arxiv_2406_15366.counterexample_lemma2_6_part1_missing_sq` ($H = \mathbb{R}$, $S(u) = -u$, $u = 2$, $v = 0$) and `Papers.arxiv_2406_15366.counterexample_lemma2_6_part2_missing_sq` ($H = \mathbb{R}$, $S \equiv 0$, $a = \frac{1}{2}$, $u = \frac{1}{10}$, $v = 0$) in [Preliminaries.lean](Papers/arxiv_2406_15366/Preliminaries.lean).
- **Amended formalization**: `Papers.arxiv_2406_15366.quasiNonexpansive_krasnoselskiiAvg_properties` and `Papers.arxiv_2406_15366.quasiNonexpansive_univ_krasnoselskiiAvg_properties` in [Preliminaries.lean](Papers/arxiv_2406_15366/Preliminaries.lean), with `‖u - S u‖ ^ 2` throughout.

### 4. Omitted $\Gamma \ne \emptyset$ and step-size interval upper bound in Theorem 3.1

- **Source location**: `arXiv:2406.15366v1`, `main.tex`, Theorem 3.1 (Algorithm (3.1), lines 201–217 and proof line 290).
- **Note**:
  1. Theorem 3.1 assumes $\mathrm{Fix}(F) \ne \emptyset$ and $\mathrm{Fix}(G) \ne \emptyset$ (via demicontractivity) but omits $\Gamma = \{u \in \mathrm{Fix}(F) \mid A u \in \mathrm{Fix}(G)\} \ne \emptyset$, even though the proof (line 233) picks $v \in \Gamma$. When $\Gamma = \emptyset$, no limit in $\Gamma$ can exist.
  2. Line 213 assumes $\{\alpha_p\} \subset (\delta, 1 - \delta)$ and line 290 writes that reparametrizing $\alpha_p = a t_p$ with $a \in (0, 1 - \beta)$ and $\{t_p\} \subset (\delta, 1 - \delta)$ keeps $\{\alpha_p\} \subset (\delta, 1 - \delta)$. In fact $\alpha_p$ must lie strictly below $1 - \beta$ (e.g. $(\delta, 1 - \beta - \delta)$ or $(\delta, \eta)$ with $\eta < 1 - \beta$), since an unscaled sequence $\{\alpha_p\} \subset (\delta, 1 - \delta)$ allowing values in $[1 - \beta, 1 - \delta)$ can break Fejér monotonicity and diverge.
- **Lean counterexamples**: `Papers.arxiv_2406_15366.counterexample_thm3_1_empty_gamma` ($\Gamma = \emptyset$ for $F \equiv 0$, $G \equiv 1$, $A = \mathrm{id}_{\mathbb{R}}$) and `Papers.arxiv_2406_15366.counterexample_thm3_1_alpha_exceeds_one_sub_beta` ($F(u) = -2 u$, $G \equiv 0$, $A = \mathrm{id}_{\mathbb{R}}$, $\beta = \frac{1}{3}$, $\alpha_p = \frac{4}{5} \in (\frac{1}{10}, \frac{9}{10})$, giving $u_p = (-77/60)^p$) in [WeakConvergence.lean](Papers/arxiv_2406_15366/WeakConvergence.lean).
- **Amended formalization**: `Papers.arxiv_2406_15366.avgSplitWeakSeq_weak_convergence`, `avgSplitWeakSeq_weak_convergence_of_ne_zero`, and `avgSplitWeakSeq_weak_convergence_of_bdd_below_above` in [WeakConvergence.lean](Papers/arxiv_2406_15366/WeakConvergence.lean).

### 5. Step-size exponent, sign slip in (3.6), lower bound $\alpha_p \ge \beta$, and domain compatibility $A(D) \subseteq E$ in Theorems 3.2 and 3.4

- **Source location**: `arXiv:2406.15366v1`, `main.tex`, Theorem 3.2 (Eq. (3.5), lines 297–313; Eq. (3.6), line 348) and Theorem 3.4 (Eq. (3.8), lines 428–444).
- **Note**:
  1. Both theorems state $\lambda \in (0, 1 / \|A^*\|)$ instead of $\lambda \in (0, 1 / \|A^*\|^2)$, whereas line 364 requires $\lambda (1 - \lambda \|A^*\|^2) > 0$. When $\|A^*\| > 1$, choosing $\lambda \in [1 / \|A^*\|^2, 1 / \|A^*\|)$ can violate the $z_p$-descent bound and cause $D_1 = \emptyset$. Also, line 348 prints `+ \lambda (1 - \lambda \|A^*\|^2) \|G_b A u_p - A u_p\|^2` with a `+` sign rather than `-`.
  2. In Eqs. (3.5) and (3.8), $y_p = \alpha_p z_p + (1 - \alpha_p) F z_p = F_{1 - \alpha_p} z_p$, so ensuring quasi-nonexpansiveness of $F_{1 - \alpha_p}$ requires $1 - \alpha_p \in (0, 1 - \beta]$ (respectively $(0, 1 - \alpha_F]$), i.e. $\alpha_p \ge \beta$ (respectively $\alpha_p \ge \alpha_F$, so $\alpha_p \in [\alpha_F, \eta)$ with $\eta < 1$). Without this lower bound, $\{\alpha_p\} \subset (0, \eta)$ allows $y_p$ to overshoot the fixed-point set, excluding $\Gamma$ from $D_1$ and preventing convergence to $\Gamma$.
  3. Both theorems specify $G : E \to \mathcal{H}_2$ on a nonempty closed convex subset $E \subseteq \mathcal{H}_2$ while evaluating $G(A u_p)$ for iterates $u_p \in D_p \subseteq D$ (Eqs. (3.5) and (3.8)) and invoking demicontractivity and demiclosedness of $G$ on $E$, without stating $A(D) \subseteq E$. The amended formalization explicitly adds the domain-compatibility hypothesis `Set.MapsTo A D E` ($A(D) \subseteq E$).
- **Lean counterexamples**: `Papers.arxiv_2406_15366.counterexample_thm3_2_lambda_inv_norm` ($A = 4\,\mathrm{id}_{\mathbb{R}}$, $\lambda = \frac{1}{5} \in (0, \frac{1}{4})$, yielding $D_1 = \emptyset$) and `Papers.arxiv_2406_15366.counterexample_thm3_2_alpha_le_beta` ($A = \mathrm{id}_{\mathbb{R}}$, $F(u) = 3 - 2 u$, $\beta = \frac{1}{3}$, $\alpha_p = \frac{1}{6}$, yielding $1 \notin D_1$ and $u_p \le \frac{3}{4}$ for all $p \ge 1$) in [StrongConvergenceExamples.lean](Papers/arxiv_2406_15366/StrongConvergenceExamples.lean).
- **Amended formalization**: `Papers.arxiv_2406_15366.avgSplitStrongSet_invariant`, `norm_avgSplitStrongZSeq_sub_sq_le`, `avgSplitStrongSeq_strong_convergence_general`, `avgSplitStrongSeq_strong_convergence_two_const`, `avgSplitStrongSeq_strong_convergence`, and `avgSplitStrongSeq_strong_convergence_of_ne_zero` in [StrongConvergence.lean](Papers/arxiv_2406_15366/StrongConvergence.lean) (all incorporating `Set.MapsTo A D E` and sharp lower bound $\alpha_p \ge \alpha_F$, respectively $\alpha_p \ge \beta$).

### 6. Weight upper bound $a_i, b_j < 1 - \beta$ and missing $\Omega \ne \emptyset$ in Theorem 3.3

- **Source location**: `arXiv:2406.15366v1`, `main.tex`, Theorem 3.3 (Eq. (3.7), lines 384 and 389–403).
- **Note**:
  1. Line 384 takes $a_i, b_j \in (0, 1)$ when defining $\hat{F}_i = (1 - a_i) I + a_i F_i$ and $\hat{G}_j = (1 - b_j) I + b_j G_j$ for $\beta$-demicontractive families $F_i, G_j$, and lines 405–407 apply Lemma 2.5 assuming $\hat{F}_i, \hat{G}_j$ are quasi-nonexpansive. By Lemma 2.2 this holds under $a_i, b_j \in (0, 1 - \beta)$ (not all of $(0, 1)$); allowing $a_i > 1 - \beta$ can cause $T_1$ to fail quasi-nonexpansiveness and exclude $\Omega$ from $D_1$.
  2. The theorem assumes $\bigcap_{i=1}^n \mathrm{Fix}(F_i) \ne \emptyset$ and $\bigcap_{j=1}^k \mathrm{Fix}(G_j) \ne \emptyset$ without assuming $\Omega = \{u \in \bigcap_{i=1}^n \mathrm{Fix}(F_i) \mid A u \in \bigcap_{j=1}^k \mathrm{Fix}(G_j)\} \ne \emptyset$. When $\Omega = \emptyset$, no convergent point $u^* \in \Omega$ exists.
- **Lean counterexamples**: `Papers.arxiv_2406_15366.counterexample_thm3_3_unconstrained_a_b` ($n = k = 2$, $F_i(u) = 3 - 2 u$, $\beta = \frac{1}{3}$, $a_i = \frac{9}{10} \in (0, 1)$, yielding $\Omega = \{1\}$ yet $1 \notin D_1$) and `Papers.arxiv_2406_15366.counterexample_thm3_3_empty_omega` ($n = k = 2$, $A = \mathrm{id}_{\mathbb{R}}$, $F_i \equiv 0$, $G_j \equiv 1$, giving $\Omega = \emptyset$) in [StrongConvergenceExamples.lean](Papers/arxiv_2406_15366/StrongConvergenceExamples.lean).
- **Amended formalization**: `Papers.arxiv_2406_15366.familySplitStrongSeq_strong_convergence` and `familySplitStrongSeq_strong_convergence_of_ne_zero` in [StrongConvergence.lean](Papers/arxiv_2406_15366/StrongConvergence.lean).

### 7. Missing coefficient $a$ on $G$ and missing lower bound $\alpha_p \ge \beta$ in Corollary 3.1

- **Source location**: `arXiv:2406.15366v1`, `main.tex`, Corollary 3.1 (lines 414–426).
- **Note**: As a direct consequence of Theorem 3.2 with $A = I$ and $\mathcal{H}_1 = \mathcal{H}_2 = \mathcal{H}$, line 419 prints $z_p = P_D((1 - \lambda) u_p + \lambda ((1 - a) I + G) u_p)$ omitting the scalar $a$ before $G$ in $G_a = (1 - a) I + a G$, and line 420 inherits the omitted lower bound $\alpha_p \ge \beta$ (i.e. $\alpha_p \in [\beta, \eta)$). Without the coefficient $a$ before $G$, $(1 - a) u + G u$ fails to preserve common fixed points even for constant maps $F = G \equiv 1$ starting at $u_0 = 1$.
- **Lean counterexamples**: `Papers.arxiv_2406_15366.counterexample_cor3_1_missing_a_on_G` ($F = G \equiv 1$, $\beta = \frac{1}{2}$, $a = \frac{1}{4}$, $u_0 = 1$, where $1 \notin D_1$ under the unscaled formula) and `Papers.arxiv_2406_15366.counterexample_thm3_2_alpha_le_beta` (which also applies to Corollary 3.1 since $A = \mathrm{id}_{\mathbb{R}}$ and $D = E = \mathbb{R}$) in [StrongConvergenceExamples.lean](Papers/arxiv_2406_15366/StrongConvergenceExamples.lean).
- **Amended formalization**: `Papers.arxiv_2406_15366.commonFixedPtStrongSeq` and `Papers.arxiv_2406_15366.commonFixedPtStrongSeq_strong_convergence` in [StrongConvergence.lean](Papers/arxiv_2406_15366/StrongConvergence.lean).

## Source & Attribution

- **Title**: *New averaged type algorithms for solving split common fixed-point problem for demicontractive mappings*
- **Author(s)**: Vasile Berinde, Khairul Saleh
- **Copyright**: Copyright © 2024 Vasile Berinde, Khairul Saleh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15366 (`arXiv:2406.15366v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every formalizable definition, example, lemma, theorem, and corollary in the compiled LaTeX source (`main.tex`, `arXiv:2406.15366v1`, `\begin{document}` through `\end{document}`):

- **Operator hierarchy & strictness example (Section 1)**: real-Hilbert nonexpansive, quasi-nonexpansive, and $\beta$-demicontractive maps (`IsDemicontractive`, `isDemicontractive_iff_exists_lt_one`), split common fixed-point sets (`splitCommonFixedPointsOn`, `splitCommonFixedPoints`, `familySplitCommonFixedPointsOn`), and the discontinuous interval self-map `example1Map` on $[0, 1] \subseteq \mathbb{R}$ (`Example 1.1`) demonstrating strictness of the demicontractive class.
- **Krasnoselskii perturbations & Opial/Moudafi/Li–He tools (Section 2)**: $(1 + \beta/\nu - 1/\nu)$-demicontractivity (`Lemma 2.1`) and quasi-nonexpansiveness (`Lemma 2.2`) of Krasnoselskii averages $G_\nu = (1 - \nu) I + \nu G$, fixed-point invariance (`Lemma 2.3`), demiclosedness transfer at zero, Opial's weak convergence lemma (`Lemma 2.4`), convex combinations of averaged quasi-nonexpansive maps (`Lemma 2.5`) together with demiclosedness at zero for averaged demicontractive families, and Moudafi's inner-product and norm-square bounds (`Lemma 2.6`).
- **Weak convergence (Section 1 & Section 3)**: norm characterization of Fejér monotonicity (`Definition 3.1`), identification of the spectral radius $\lambda$ of $A^* A$ with $\|A\|^2$ (`normalSpectralRadius_eq_norm_sq`), Moudafi's iteration (`Eq. (1.6)`), the averaged split algorithm (`Eq. (3.1)`), one-step squared-norm descent, asymptotic regularity, and weak convergence (`Theorem 3.1`) via `toWeakSpace`, accompanied by a non-degenerate witness on $\ell^2(\mathbb{N}, \mathbb{R})$ (`lp_two_avgSplitWeakSeq_witness`).
- **Strong convergence (Section 3)**: hybrid shrinking-projection averaged split algorithms (`Eq. (3.5)`, `Eq. (3.7)`, `Eq. (3.8)`), closedness/convexity/inclusion invariants for $(D_p)$, quadratic step estimate (`Eq. (3.6)`), and strong convergence for two-constant (`Theorem 3.4`), single-constant (`Theorem 3.2`), finite-family (`Theorem 3.3`), and common fixed-point (`Corollary 3.1`) settings, accompanied by a non-degenerate closed-ball witness on $\ell^2(\mathbb{N}, \mathbb{R})$ (`lp_two_avgSplitStrongSeq_witness`).

Commented-out post-`\end{document}` draft material in `main.tex` is excluded. Several hypotheses and formulas printed with omissions or typographical slips in `arXiv:2406.15366v1` are amended in the main theorems and substantiated by explicit Lean counterexamples in `## Formalization Notes`.

## Module Map

| Source section / items | Module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1.1)–(1.3), Example 1.1, Eqs. (1.4)–(1.5)) & Section 2 (Lemmas 2.1–2.6) | [Preliminaries.lean](Papers/arxiv_2406_15366/Preliminaries.lean) | `IsDemicontractive`, `example1Map`, `splitCommonFixedPoints`, `splitCommonFixedPointsOn`, `familySplitCommonFixedPointsOn`, `isDemicontractiveOn_krasnoselskiiAvg`, `isQuasiNonexpansiveOn_krasnoselskiiAvg_of_lt`, `fixedPointsOn_krasnoselskiiAvg_of_mem_Ioo`, `opial_weak_convergence`, `convexCombKrasnoselskiiAvg_properties`, `isDemiclosedAtOn_convexComb_sub_id`, `quasiNonexpansive_krasnoselskiiAvg_properties` |
| Section 1 (Eq. (1.6)) & Section 3 (Definition 3.1, Theorem 3.1, Eqs. (3.1)–(3.4)) | [WeakConvergence.lean](Papers/arxiv_2406_15366/WeakConvergence.lean) | `normalSpectralRadius_eq_norm_sq`, `avgSplitWeakSeq`, `moudafiSplitSeq`, `norm_avgSplitWeakSeq_succ_sub_sq_le`, `isFejerMonotone_avgSplitWeakSeq`, `tendsto_avgSplitWeakSeq_residuals_zero`, `avgSplitWeakSeq_weak_convergence`, `avgSplitWeakSeq_weak_convergence_exists`, `avgSplitWeakSeq_weak_convergence_of_ne_zero`, `avgSplitWeakSeq_weak_convergence_of_bdd_below_above`, `moudafi_split_weak_convergence`, `lp_two_avgSplitWeakSeq_witness` |
| Section 3 (Theorem 3.2, Eqs. (3.5)–(3.6), Theorem 3.3, Eq. (3.7), Corollary 3.1, Theorem 3.4, Eq. (3.8)) | [StrongConvergence.lean](Papers/arxiv_2406_15366/StrongConvergence.lean) | `avgSplitStrongSeq`, `familySplitStrongSeq`, `commonFixedPtStrongSeq`, `avgSplitStrongSet_invariant`, `norm_avgSplitStrongZSeq_sub_sq_le`, `avgSplitStrongSeq_strong_convergence_general`, `avgSplitStrongSeq_strong_convergence`, `familySplitStrongSeq_strong_convergence`, `commonFixedPtStrongSeq_strong_convergence` |
| Section 3 counterexamples (Theorems 3.2–3.4, Corollary 3.1) & $\ell^2$ witness | [StrongConvergenceExamples.lean](Papers/arxiv_2406_15366/StrongConvergenceExamples.lean) | `counterexample_thm3_2_lambda_inv_norm`, `counterexample_thm3_2_alpha_le_beta`, `counterexample_thm3_3_unconstrained_a_b`, `counterexample_thm3_3_empty_omega`, `counterexample_cor3_1_missing_a_on_G`, `lp_two_avgSplitStrongSeq_witness` |
