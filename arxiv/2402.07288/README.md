# On Large Submodules in Hilbert $C^*$-Modules (`arxiv-2402.07288`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two discrepancies in the source preprint are formally documented in [Formalization Notes](#formalization-notes):

1. **Section 2, Lemma 2.2 (`main.tex:249–252`)**: When $1 \in \{t_i\}$, $\chi_{[0, 1]} \equiv 1$ is
   continuous at $1$ (`Papers.arxiv_2402_07288.mem_jumpIdeal_projBasis_of_eq_one`,
   `Papers.arxiv_2402_07288.exists_dense_seq_eq_one_mem_jumpIdeal`). Restricting to a countable
   dense subset of $[0, 1)$ repairs Lemma 2.2 and preserves all downstream results in Sections 2–3.
2. **Section 8, Example 2 (`main.tex:697–702`)**: For $A = C([0, 1])$ and $M = l_2(A)$, the
   formal theorems `Papers.arxiv_2402_07288.M0_eq_range_embed_L2C01`,
   `Papers.arxiv_2402_07288.Mtilde_eq_range_embed_L2C01`, and
   `Papers.arxiv_2402_07288.ex2F_notMem_Mtilde` establish that $M_0 = \widetilde{M} = j(M)$ and
   hence $f \notin \widetilde{M}$ (while confirming $g \notin \widetilde{M}$ and the general $M_1$
   criterion on $C(X)$). All theorems in Sections 1–7 and Section 8, Example 1 are unaffected.

Source: V. Manuilov, *On large submodules in Hilbert $C^*$-modules*, `arXiv:2402.07288`
(DOI: `10.1016/j.jmaa.2024.128781`), `main.tex`.

---

### 1. Endpoint `t_i = 1` in Section 2, Lemma 2.2 (`main.tex:235, 241, 249–255`)

- **Compiled statement**: With $X = [0, 1]$, $\{t_i\}_{i \in \mathbb{N}}$ a countable dense subset
  (e.g. the rational points in $[0, 1]$), and
  $f(t) = \sum_{i \in \mathbb{N}} 2^{-i} \chi_{[0, t_i]}(t) p_i$, Lemma 2.2 (,
  `main.tex:249–252`) asserts that $J = \{x \in C(X, \mathbb{K}) : fx \in C(X, \mathbb{K})\}$
  consists of those matrix functions $x = (x_{ij})$ such that $x_{ij}$ vanishes at $t_i$ for all
  $i, j \in \mathbb{N}$ (the text writes $r_i$ for $t_i$).
- **Note**: If $t_i = 1$ for some index $i$ (for instance when $\{t_i\} = \mathbb{Q} \cap
  [0, 1]$), then $\chi_{[0, 1]} \equiv 1$ on $[0, 1]$ is continuous at $1$, so the constant
  function $x(t) \equiv p_i$ belongs to $J$ even though $x_{ii}(1) = 1 \neq 0$.
- **Formalized counterexample**: `Papers.arxiv_2402_07288.mem_jumpIdeal_projBasis_of_eq_one` and
  `Papers.arxiv_2402_07288.exists_dense_seq_eq_one_mem_jumpIdeal`
  (`Papers/arxiv_2402_07288/IdealExamples.lean`) prove that there exists a countable dense sequence
  `seq` in `[0, 1]` with `seq 0 = 1` for which the constant projection `projBasis 0` lies in
  `jumpIdeal seq` with `(0, 0)` entry equal to `1`.
- **Formalization**: Requiring `∀ i, (seq i : ℝ) < 1` (e.g. a countable dense subset of $[0, 1)$
  such as dyadic rationals in $(0, 1)$ or $\mathbb{Q} \cap [0, 1)$) makes every
  $\chi_{[0, t_i]}$ discontinuous at $t_i$. Under this hypothesis, Lemma 2.2
  (`Papers.arxiv_2402_07288.mem_jumpIdeal_iff`) and all downstream results in Sections 2 and 3
  (`isThick_jumpIdeal`, `not_isTopEssential_jumpIdeal`, `exists_thick_not_topEssential_rightIdeal`,
  `not_isThick_inf_twistedIdeal`, `exists_thick_rightIdeals_inf_not_thick`) hold as stated.

---

### 2. Characterization of $M_0$ and Membership $f \in \widetilde{M}$ in Section 8, Example 2 (`main.tex:697–702`)

- **Compiled statement**: For $A = C(X)$ ($X$ compact Hausdorff) and $M = l_2(A)$, Section 8,
  Example 2 (`main.tex:700`) states that a functional $f = (f_i) \in M'$ lies in $M_0$ if
  $\sum_{i \in \mathbb{N}} |f_i|^2$ converges pointwise on $X \setminus F$ (for some closed nowhere
  dense $F \subset X$) to a function continuous on all of $X$. On $X = [0, 1]$, taking $f_n$ to be
  the piecewise linear tent function supported on $[\frac{1}{n+1}, \frac{1}{n-1}]$ with
  $f_n(\frac{1}{n}) = 1$ and setting $f = (f_i)$, $g = (f_{2i})$, it concludes that
  $f \in \widetilde{M}$ while $g \notin \widetilde{M}$.
- **Note**: Both the general characterization of $M_0$ and the concrete assertion
  $f \in \widetilde{M}$ are false:
  1. For the literal piecewise linear tent functions $f_n$ on $[0, 1]$, on each interval
     $[\frac{1}{n+1}, \frac{1}{n}]$ the sum $\sum_k |f_k(t)|^2$ equals $s^2 + (1 - s)^2$ for
     $s \in [0, 1]$, which equals $1$ at $t = \frac{1}{n}$ and $\frac{1}{2}$ at the midpoint
     $\frac{1}{2}(\frac{1}{n+1} + \frac{1}{n})$. Hence $\sum_k |f_k(t)|^2$ oscillates between
     $\frac{1}{2}$ and $1$ as $t \to 0^+$ and has no continuous extension to $0$.
  2. More fundamentally, membership $f \in M_0$ (`main.tex:547`) requires
     $B^{f, h} \in \iota(A)$ for *every* $h \in M_1$, not just $h = f$. Whenever $f = (f_n) \in M_1$
     with essential closed ideal $J$, any sign twist $h = (\sigma_n f_n)$ with
     $\sigma_n \in \{-1, 1\}$ satisfies $|h_n u|^2 = |f_n u|^2$ for all $u \in J$ and therefore
     also lies in $M_1$. On $X = [0, 1]$, if $\sum_n |f_n(x_0)|^2 < c(x_0)$ at some point $x_0$
     (where $c = \langle f, f \rangle \in C([0, 1])$), one can choose signs $\sigma_n = \pm 1$ on
     blocks so that $\sum_n \sigma_n |f_n(t)|^2$ oscillates along points $x_k \to x_0$ outside
     the zero set of $J$, contradicting $B^{f, h} \in \iota(C([0, 1]))$; otherwise Dini's theorem
     forces uniform convergence of $\sum_n |f_n|^2$ to $c$, so $f \in j(M)$. Consequently,
     $M_0 = \widetilde{M} = j(M)$ for $M = l_2(C([0, 1]))$.
- **Formalized disproofs** (`Papers/arxiv_2402_07288/ExampleContinuous.lean`, proved under
  standard Lean axioms):
  - `Papers.arxiv_2402_07288.M0_eq_range_embed_L2C01` and
    `Papers.arxiv_2402_07288.Mtilde_eq_range_embed_L2C01` prove that
    $M_0 = \widetilde{M} = j(M)$ for $A = C([0, 1])$ and $M = l_2(A)$.
  - `Papers.arxiv_2402_07288.ex2F_notMem_Mtilde` proves $f \notin \widetilde{M}$ (while
    `ex2G_notMem_Mtilde` confirms the valid claim $g \notin \widetilde{M}$,
    `ex2F_sq_sum_oscillates` witnesses the explicit $1$ vs. $\frac{1}{2}$ oscillation of
    $\sum_k |f_k(t)|^2$, and `mem_M1_of_continuousOn_tsum_norm_sq` in
    `ExampleContinuousM1.lean` establishes the valid general $M_1$ criterion on $C(X)$).
- **Impact**: None of the theorems, propositions, or lemmas in Sections 1–7 are affected; all of
  them are proved in full generality, and Section 8, Example 1 (`A = B(H)`,
  `Papers.arxiv_2402_07288.example1_BH_strict_extension`) provides a verified example where
  $j(M) \subsetneq \widetilde{M} = M'$.

## Source & Attribution

- **Title**: *On large submodules in Hilbert C⁎-modules*
- **Author(s)**: V. Manuilov
- **Copyright**: Copyright © 2025 V. Manuilov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.07288 (`arXiv:2402.07288v2`); DOI: https://doi.org/10.1016/j.jmaa.2024.128781; Journal of Mathematical Analysis and Applications (Rank #118)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a Lean 4 formalization of V. Manuilov, *On large submodules in Hilbert
$C^*$-modules* (`arXiv:2402.07288`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`NonUnitalCStarAlgebra`, `CStarModule Aᵐᵒᵖ N`, `CStarModule.L2`,
`CStarModule.AdjointableEnd`, `CStarModule.AdjointableEnd.compactSubalgebra`, and
`CStarModule.orthoCompl`). All declarations live inside `namespace Papers.arxiv_2402_07288` and
are proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
external axiomatized theorems or conjectures.

Every proposition, lemma, claim, and theorem in Sections 1–7 is formalized (with one minor
endpoint repair `t_i < 1` in Section 2, Lemma 2.2), together with Section 8, Example 1 and the
valid parts (including the general `M₁` criterion on `C(X)`) plus a formal disproof for Section 8,
Example 2 (see [Formalization Notes](#formalization-notes)).

## Module Map

| Module | Sections | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_07288/Defs.lean` | §§1, 2, 5 | `RightIdeal`, `(i1)`–`(i4)`, `(i1) ↔ (i1')` (`isEssentialRightIdeal_iff_prime`), Prop. 2.1 (`isThick_of_isTopEssential`), `CStarSubmodule`, `DualModule`, `(m1)`/`(m3)`/`(m5)`, Prop. 5.1 (`isEssentialSubmodule_trans`, `isFunctionallyThickSubmodule_trans`). |
| `Papers/arxiv_2402_07288/IdealExamples.lean` | §§2–3 | Counterexample at `t_i = 1` (`mem_jumpIdeal_projBasis_of_eq_one`, `exists_dense_seq_eq_one_mem_jumpIdeal`), amended Lemma 2.2 (`mem_jumpIdeal_iff`), Lemma 2.3 (`isThick_jumpIdeal`), Lemma 2.4 (`not_isTopEssential_jumpIdeal`, `exists_thick_not_topEssential_rightIdeal`), and Section 3 Lemma 3.1 (`not_isThick_inf_twistedIdeal`, `exists_thick_rightIdeals_inf_not_thick`). |
| `Papers/arxiv_2402_07288/SubmoduleHierarchy.lean` | §§4–5 | Lemma 4.2 (`isEssentialRightIdeal_colonRightIdeal`), `(m1) → (m5) → (m3)`, Claims 1 & 2 (`not_isEssential_vanishingSubmodule`, `isFunctionallyThick_vanishingSubmodule`), explicit constructive Kaad–Skeide/Manuilov functional (`ksFunc`, `ksFunc_eq_embed_imp_zero`), Lemma 5.3 (`CompleteSpace TwistedSum`), Lemma 5.4 (`isThick_K_in_M`), Theorem 4.1 (`submodule_largeness_hierarchy`), and Theorem 5.2 (`exists_nontransitive_thick_submodules`). |
| `Papers/arxiv_2402_07288/CompactIdeals.lean` | §6 | Compact-operator right ideal `compactRangeIdeal`, approximation lemma (`exists_rankOne_approx`), and Theorem 6.1 (`isEssentialSubmodule_iff_isEssential_compactRangeIdeal`, `isThickSubmodule_iff_isThick_compactRangeIdeal`). |
| `Papers/arxiv_2402_07288/InnerProductExtension.lean` | §7 | Lemma 7.1 (`M1Submodule`), Lemma 7.2 (`BForm_repr_unique`), Lemma 7.3 (`MtildeSubmodule`, `op_smul_mem_Mtilde`), Lemma 7.4 (`M0Inner` axioms), Lemma 7.5 (`nonneg_of_forall_conj_nonneg`), Lemma 7.6 (`norm_eq_sSup_conj_rightIdeal`, `norm_eq_one_of_sSup_conj_eq_one`), Theorem 7.7 (`norm_M0_eq_dualNorm`), and Theorem 7.8 (`Mtilde.instCStarModule`, `Mtilde.instCompleteSpace`, `MtildeInner_embed`, `Mtilde_inner_unique`). |
| `Papers/arxiv_2402_07288/ExampleBoundedOps.lean` | §8 (Ex. 1) | Essentiality of $\mathbb{K}(H)$ in $\mathbb{K}(H) \subseteq A \subseteq \mathbb{B}(H)$ (`isEssential_compactInSubalgebra`), $M_1 = M'$ (`example1_M1_eq_univ`), $M_0 = \widetilde{M} = M'$ for $A = \mathbb{B}(H)$ (`example1_BH_M0_eq_univ`, `example1_BH_Mtilde_eq_univ`), and strict extension witness $j(M) \subsetneq \widetilde{M}$ (`example1_BH_strict_extension`). |
| `Papers/arxiv_2402_07288/ExampleContinuous.lean` | §8 (Ex. 2) | Essential closed ideals in $C(X)$ (`isEssential_vanishingIdeal_of_isClosed_interior_empty`, `interior_zeroSet_eq_empty_of_isEssential`), tent functionals `ex2F`/`ex2G`, valid claim `ex2G_notMem_Mtilde`, and Note 2 disproofs `M0_eq_range_embed_L2C01`, `Mtilde_eq_range_embed_L2C01`, `ex2F_notMem_Mtilde`, `ex2F_sq_sum_oscillates`. |
| `Papers/arxiv_2402_07288/ExampleContinuousM1.lean` | §8 (Ex. 2) | General sufficient criterion for $f \in M_1$ on $\ell^2(C(X, \mathbb{C}))$ (`mem_M1_of_continuousOn_tsum_norm_sq`) and pointwise Bessel bound (`sum_norm_sq_dualCoeffCX_le`). |
| `Papers/arxiv_2402_07288.lean` | Umbrella | Re-exports all eight modules above. |
