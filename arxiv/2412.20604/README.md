# Error Estimates and Higher Order Trotter Product Formulas in Jordan–Banach Algebras

Lean 4 formalization of *Error estimates and higher order Trotter product formulas in
Jordan-Banach algebras* by Sarah Chehade, Andrea Delgado, Shuzhou Wang, and Zhenhua Wang
(`arXiv:2412.20604`, *Linear Algebra and its Applications*, DOI
`https://doi.org/10.1016/j.laa.2025.10.032`), compiled from
`main_20251030.tex`.

## Scope

All results in Sections 2–5 (`main_20251030.tex`) are proved inside
`namespace Papers.arxiv_2412_20604` strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra axioms.

- **Theorem 4.6 discrepancy and formal refutation**: Theorem 4.6
  (`\label{thm:Trotter:higher:symmetry:JordanBanach}`, `main_20251030.tex:983–992`) correctly
  asserts the parity accuracy boost
  $\exp\bigl(t \sum_{k=1}^m A_k\bigr) = \widetilde{Q}_{2l-1}(t) + O(t^{2l+1})$
  (proved in `Papers.arxiv_2412_20604.isBigO_odd_of_isJordanInverse_neg`,
  `Papers.arxiv_2412_20604.symmTrotter_odd_isBigO`,
  `Papers.arxiv_2412_20604.symmTrotter_trotterS2_odd_isBigO`, and
  `Papers.arxiv_2412_20604.assocSymmTrotter_odd_isBigO`), whereas its concluding literal
  equality $\widetilde{Q}_{2l-1}(t) = \widetilde{Q}_{2l}(t)$ fails already at $l = 2$. We prove a
  concrete counterexample on $2\times 2$ Pauli operators $X, Z$ in `NormSymAlg ℂ (Matrix (Fin 2)
  (Fin 2) ℂ)` (`Papers.arxiv_2412_20604.exists_symmTrotter_three_ne_four` and
  `Papers.arxiv_2412_20604.not_symmTrotter_odd_eq_even`). See [Formalization Notes](#formalization-notes).
- **Numerical figures (Section 5)**: Figures 1 and 2
  (`spin_procession_contour_plots_jan725.png`, `comparison_v7_Jan825.png`) render external
  numerical grids; all mathematical objects and qualitative properties discussed around them—Frobenius
  unitary errors, Pauli sinusoidal exponentials, $2\pi$/$4\pi$-periodicity, axis exactness along
  $td_1 = 0$ and $td_2 = 0$, the closed-form formula for $\exp(-it(\alpha Z + \beta X))$
  (Eq. 5.7), state errors on $|0\rangle$, $O(t^2)$–$O(t^5)$ asymptotic orders, and the strict
  small-time separation $\varepsilon(S_3, t) < \varepsilon(Q_3, t) < \varepsilon(S_2, t) <
  \varepsilon(J_1, t)$ near $t = 0$—are formally proved in `PauliSimulation.lean`.
- **Minor manuscript notation typos**: Several harmless TeX indexing slips—such as $A_j$ for
  $A_k$ under $\sum_{k=1}^m$ (`main_20251030.tex:304–306`), $\widetilde{S}_3$ / $T_3^s$ for
  $\widetilde{S}_2$ / $\widetilde{T}_3^s$ (lines 587 and 604), $d_{nk}$ for $d_{nj}$ (line
  928), and $A = aZ$ for $A = \alpha Z$ (line 1079)—are formalized with the unambiguous
  intended indices.

## Source & Attribution

- **Title**: *Error estimates and higher order Trotter product formulas in Jordan-Banach algebras*
- **Author(s)**: Sarah Chehade, Andrea Delgado, Shuzhou Wang, Zhenhua Wang
- **Copyright**: Copyright © 2026 Sarah Chehade, Andrea Delgado, Shuzhou Wang, Zhenhua Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20604 (`arXiv:2412.20604`); DOI: https://doi.org/10.1016/j.laa.2025.10.032; Linear Algebra and its Applications (Rank #116)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- **`PaperLib/Analysis/JordanBanach/JBStar.lean`** (shared reusable foundation): defines
  `JordanBanach.NonUnitalJBStarAlgebra`, `JordanBanach.JBStarAlgebra`, and
  `CommJordan.IsJordanUnitary`; proves automatic involution continuity (`‖star a‖ ≤ 3 * ‖a‖`),
  `‖(1 : A)‖ ≤ 1`, `‖JordanBanach.exp ℂ a‖ ≤ Real.exp ‖a‖`, unitary norm contraction and
  `quadOpCLM` isometry, `NormSymAlg.ofNormSym_exp`, `NormSymAlg.instJBStarAlgebra` for every
  complex $C^*$-algebra, `Complex.instJBStarAlgebra`, and a concrete non-associative
  $2\times 2$ Pauli JB*-algebra witness (`CStarAlgebra.pauli_jbStar_nonassoc_witness`).
- **[`Papers/arxiv_2412_20604.lean`](Papers/arxiv_2412_20604/)**: umbrella export module.
- **[`Defs.lean`](Papers/arxiv_2412_20604/Defs.lean)**: Section 2 operator bounds (`prop:uopmop`), special Jordan
  triple formula (`notion:specialJ`), and definitions plus algebraic identities for all
  second-, third-, and higher-order Jordan–Trotter formulas (`trotterTarget`, `trotterJ2`,
  `trotterS2`, `trotterT2`, `trotterQS2Prefix`, `trotterQS2`, `trotterWTilde`, `trotterQ3`,
  `trotterT3O`, `trotterT3S`, `trotterT3STilde`, `trotterT3J`, `nonsymmTrotter`,
  `symmTrotter`), Jordan-inverse symmetry, and Jordan-unitary preservation.
- **[`TaylorSeries.lean`](Papers/arxiv_2412_20604/TaylorSeries.lean)**: entire 1D power series (`oneDimSeries`,
  `HasEntireCoeffSeries`), normalized exponential majorization (`IsNormalizedExpMajorized`)
  without assuming `‖1‖ ≤ 1`, unconditional bounds on `mulLeftCLM 𝕜 (trotterTarget 𝕜 a z)` and
  `mulLeftCLM 𝕜 (trotterJ2 𝕜 a z)`, and global analyticity of all approximants.
- **[`SecondOrder.lean`](Papers/arxiv_2412_20604/SecondOrder.lean)**: Section 3 explicit cubic remainder bounds,
  non-associative telescoping (Theorem 3.1), real-parameter $O(t^3)$ bounds (Proposition 3.2,
  Theorem 3.3, Corollary 3.4), sharp complex JB*-algebra unitary estimates (Theorems 3.5–3.6),
  and genuine non-JC spin-factor (`spinFactor_nonJC_trotter_witness`) and non-associative
  Pauli JB*-algebra (`pauli_jbStar_nonassoc_trotter_witness`) witnesses.
- **[`HigherOrder.lean`](Papers/arxiv_2412_20604/HigherOrder.lean)**: Section 4 third-order combination bounds
  (Theorem 4.1, Corollary 4.2), recursive non-symmetric and symmetric higher-order theorems
  with Suzuki solutions (Theorems 4.3–4.4, Remark 4.5), time-reversal parity boost and
  Theorem 4.6 equality counterexample (`exists_symmTrotter_three_ne_four`,
  `not_symmTrotter_odd_eq_even`), and associative Banach-algebra specializations (Remark 4.7).
- **[`PauliSimulation.lean`](Papers/arxiv_2412_20604/PauliSimulation.lean)**: Section 5 associative product formulas
  (`assocExactEvol`, `assocJ1`, `assocS2Ham`, `assocS3`, `assocQ3Ham`), Frobenius unitary error
  scalings $O(t^2)$–$O(t^5)$, Pauli sinusoidal exponentials, $2\pi$/$4\pi$-periodicity and axis
  exactness for $H = d_1 X + d_2 Y$, closed-form evolution for $H = \alpha Z + \beta X$, state
  errors on $|0\rangle$, and strict error separation near $t = 0$.

## Source Correspondence

| Source label (`main_20251030.tex`) | Formalized declarations (`Papers.arxiv_2412_20604.*`) |
| :--- | :--- |
| Sec. 2 (`defn:ja`, `defn:triple`, `defn:uop`, `defn:JB*`) | Upstream `JordanBanachAlgebra` + `JBStar.lean` (`JBStarAlgebra`, `IsJordanUnitary`) |
| `notion:specialJ`, `prop:uopmop` (lines 201–243) | `ofNormSym_jordanTriple`, `norm_jordanTripleMidCLM_le`, `uopMop_norm_bounds` |
| `notion:G`, `J2`, `S2`, `T2`, `QS2` (lines 281–296) | `trotterTarget`, `trotterJ2`, `trotterS2`, `trotterT2`, `trotterQS2` |
| `thm:Trotter:first:JordanBanach` (lines 301–348) | `unitalMulPow_sub_unitalMulPow_eq_sum_mulLeftCLM`, `norm_trotterTarget_sub_pow_trotterJ2_le` |
| `prop:Trotter:first:JordanBanach` (lines 353–361) | `trotterTarget_sub_trotterJ2_isBigO` |
| `thm:Trotter:quasisymmetric:JordanBanach` (lines 364–427) | `norm_trotterTarget_sub_trotterQS2_le`, `trotterTarget_sub_trotterQS2_isBigO` |
| `coro:Trotter:second:JordanBanach` (lines 430–444) | `norm_trotterTarget_sub_trotterS2_le`, `trotterTarget_sub_trotterS2_isBigO` |
| `thm:Trotter:first:JB*` (lines 448–484) | `norm_trotterJ2_I_le_one`, `norm_trotterTarget_I_sub_pow_trotterJ2_le` |
| `thm:Trotter:second:JB*` (lines 497–522) | `norm_trotterS2_I_le_one`, `norm_trotterTarget_I_sub_pow_trotterS2_le` |
| `notion:Q3`, `eqt:T3o:relation` (lines 541–568) | `trotterS2Tilde`, `trotterQ3`, `trotterT3O`, `trotterT3S`, `trotterT3STilde`, `trotterT3J`, `trotterT3O_eq` |
| `thm:3order:product:JordanBanach` (lines 551–607) | `norm_exp_add_sub_trotterQ3_le`, `exp_add_sub_trotterQ3_isBigO` |
| `cor:3order:product:associative` (lines 610–617) | `assocQ3`, `norm_exp_add_sub_assocQ3_le`, `exp_add_sub_assocQ3_isBigO` |
| `thm:Trotter:higher:JordanBanach` (lines 807–863) | `nonsymmTrotter`, `nonsymmTrotter_isBigO`, `suzukiRealParam`, `suzukiRealCoeff` |
| `thm:Trotter:higher:symmetric:JordanBanach` (lines 917–958) | `symmTrotter`, `symmTrotter_isBigO`, `suzukiSymmRealCoeff` |
| `rmk:inverterbility:symmetric` (lines 960–971) | `isJordanInverse_trotterS2_neg`, `isJordanInverse_symmTrotter_neg`, `symmTrotter_trotterJ2_isBigO`, `symmTrotter_trotterQS2_isBigO` |
| `thm:Trotter:higher:symmetry:JordanBanach` (lines 983–1014) | `isBigO_odd_of_isJordanInverse_neg`, `symmTrotter_odd_isBigO`; equality refuted by `exists_symmTrotter_three_ne_four`, `not_symmTrotter_odd_eq_even` |
| `rmk:product:new` (line 1017) | `assocNonsymmTrotter_isBigO`, `assocSymmTrotter_isBigO`, `assocSymmTrotter_odd_isBigO` |
| Sec. 5.1 (`eq:trotter:1`–`3`, `eq:error:unitaries`, Fig. 1) | `assocJ1`, `assocS2Ham`, `assocS3`, `assocQ3Ham`, `frobeniusUnitaryError_*_isBigO`, `*_periodic_*`, `*_eq_zero_of_axis` |
| Sec. 5.2 (`eqt:error:state`, Eq. (5.7), Fig. 2) | `exp_neg_I_smul_pauliZX`, `stateError`, `stateError_*_isBigO`, `stateError_pauliZ_add_pauliX_ketZero_strict_order` |

## Verification

Verified under Lean `v4.36.0` (`module` system) via scoped `lake build`, `lake exe runLinter --no-build`,
scoped `lake exe module-system`, and `lake exe axioms --module`.

## Formalization Notes

Notes on mathematical discrepancies identified during the formalization of Sarah Chehade,
Andrea Delgado, Shuzhou Wang, and Zhenhua Wang, *"Error estimates and higher order Trotter
product formulas in Jordan-Banach algebras"* (`arXiv:2412.20604`, *Linear Algebra and its
Applications*, DOI `https://doi.org/10.1016/j.laa.2025.10.032`), compiled from
`main_20251030.tex`.

### 1. Theorem 4.6 (`\label{thm:Trotter:higher:symmetry:JordanBanach}`, `main_20251030.tex:983–992`)

- **Compiled source statement**: Theorem 4.6 states that the symmetric $(2l-1)$-th order
  approximation $\widetilde{Q}_{2l-1}(t)$ satisfying
  $$
  \exp\left(t\sum_{k=1}^m A_k\right) = \widetilde{Q}_{2l-1}(t) + O(t^{2l})
  $$
  is accurate up to order $t^{2l}$, and literally concludes
  $$
  \widetilde{Q}_{2l-1}(t) = \widetilde{Q}_{2l}(t)
  $$
  (`main_20251030.tex:989–991`).
- **Nature of the discrepancy**: The parity-boost error bound
  $$
  \exp\left(t\sum_{k=1}^m A_k\right) = \widetilde{Q}_{2l-1}(t) + O(t^{2l+1})
  $$
  (i.e., accuracy through degree $2l$, leaving an $O(t^{2l+1})$ remainder) is mathematically
  sound and follows from the time-reversal symmetry
  $\widetilde{Q}_{2l-1}(t) \circ \widetilde{Q}_{2l-1}(-t) = I$ (modulo dividing the $t^{2l}$
  remainder equation `main_20251030.tex:1005` by $t^{2l}$, where line 1009 drops $t^{2l}$ from
  $O(t^{2l+1})$ to $O(t)$). However, the literal identity $\widetilde{Q}_{2l-1}(t) =
  \widetilde{Q}_{2l}(t)$ is false in general because $\widetilde{Q}_{2l-1}$ and
  $\widetilde{Q}_{2l}$ differ at degree $2l+1$ (and have distinct recursive factor counts).
- **Formal counterexample (standard Lean axioms only)**:
  At $l = 2$, taking $A_1 = X$ and $A_2 = Z$ (the $2\times 2$ Pauli operators) inside the
  unital complex special Jordan–Banach algebra `NormSymAlg ℂ (Matrix (Fin 2) (Fin 2) ℂ)`,
  with the real Suzuki triple weights `suzukiSymmRealCoeff 3` at step $n = 3$ and admissible
  complex Suzuki solutions `counterD k` at all steps $k \ge 4$, we prove that all standing
  hypotheses of Theorems 4.4 and 4.6 are satisfied while the $t^5$ Taylor coefficients of
  $\widetilde{Q}_3(t)$ and $\widetilde{Q}_4(t)$ disagree in the $(0,0)$ matrix entry:
  - `Papers.arxiv_2412_20604.exists_symmTrotter_three_ne_four`: exhibits a concrete unital
    Jordan–Banach algebra $A$, elements $a_0, a_1 \in A$, step counts $s_k = 2$, and
    weights $d_k$ satisfying $2\sum_j d_{kj} - d_{k0} = 1$ and $2\sum_j d_{kj}^k - d_{k0}^k = 0$
    for every $k \ge 3$, such that
    `symmTrotter ℂ (trotterS2 ℂ a) s d 3 ≠ symmTrotter ℂ (trotterS2 ℂ a) s d 4`.
  - `Papers.arxiv_2412_20604.not_symmTrotter_odd_eq_even`: refutes the universal equality
    statement for $l \ge 2$ under standard Lean axioms.
- **Standing-hypothesis non-vacuity witnesses**:
  Non-vacuity of the general Jordan–Banach and JB*-algebra hypotheses on genuine non-JC and
  non-associative carriers is verified in
  `Papers.arxiv_2412_20604.spinFactor_nonJC_trotter_witness` (3-dimensional non-JC spin
  factor) and `Papers.arxiv_2412_20604.pauli_jbStar_nonassoc_trotter_witness`
  (non-associative Pauli JB*-algebra in `NormSymAlg ℂ`).
- **Repaired theorem formalized**:
  The intended $O(t^{2l+1})$ parity boost is proved in full generality under standard Lean
  axioms in `Papers.arxiv_2412_20604.isBigO_odd_of_isJordanInverse_neg`,
  `Papers.arxiv_2412_20604.symmTrotter_odd_isBigO`,
  `Papers.arxiv_2412_20604.symmTrotter_odd_isBigO_real`,
  `Papers.arxiv_2412_20604.symmTrotter_trotterS2_odd_isBigO`,
  `Papers.arxiv_2412_20604.assocSymmTrotter_odd_isBigO`, and
  `Papers.arxiv_2412_20604.assocSymmTrotter_assocS2_odd_isBigO` (along with its Section 5
  specialization `Papers.arxiv_2412_20604.assocExactEvol_sub_assocS3_isBigO_pow_five`).
