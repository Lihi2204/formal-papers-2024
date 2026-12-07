# Formalization of Bagarello–Kużel (`arXiv:2411.04247v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Fabio Bagarello and Sergiusz Kużel,
*"On Positive Vectors in Indefinite Inner Product Spaces"* (`arXiv:2411.04247v1`,
`main.tex`), inside `namespace Papers.arxiv_2411_04247`.

## Formalization Notes

Source: Fabio Bagarello, Sergiusz Kużel, *"On Positive Vectors in Indefinite Inner Product
Spaces"*, `arXiv:2411.04247v1` (`main.tex`).

All counterexamples, literal disproofs, and repaired formalizations listed below are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2411_04247`.

1. **Scalar domain in $\mathcal{F}_{++}$ scaling and linearity (`main.tex:290, 308`, Section 2.1)**
   - **Compiled text**: Line 290 states that if $f \in \mathcal{F}_{++}$ (or $\mathcal{F}_{--}$),
     then $cf \in \mathcal{F}_{++}$ (or $\mathcal{F}_{--}$) for any $c \in \mathbb{C}$; line 308
     defines linearity of $W$ on $\mathcal{F}_{++}$ using $W(cf) = cWf$ for $c \in \mathbb{C}$.
   - **Note**: For $c = 0$, $[cf, cf] = [0, 0] = 0$, so $0 \notin \mathcal{F}_{++}$ and
     $0 \notin \mathcal{F}_{--}$; homogeneity on $\mathcal{F}_{++}$ requires $c \neq 0$.
   - **Formal verification & repair**:
     - `Papers.arxiv_2411_04247.zero_notMem_posVecSet`,
       `Papers.arxiv_2411_04247.zero_notMem_negVecSet`,
       `Papers.arxiv_2411_04247.posVecSet_smul_iff`, and
       `Papers.arxiv_2411_04247.negVecSet_smul_iff` prove $c \cdot f \in \mathcal{F}_{++}
       \iff c \neq 0$ for $f \in \mathcal{F}_{++}$.
     - `Papers.arxiv_2411_04247.IsLinearOnPos` (`isLinearOnPos_iff`) explicitly includes
       `c ≠ 0` in the scalar-multiplication condition.

2. **Omitted time factor $t$ in Example 8 (`main.tex:544`, Equation (2.12))**
   - **Compiled text**: Prints
     $U(t) f_n = e^{-\alpha/2} W(t) f_n = e^{-\mathrm{Re}\,\lambda_n} W(t) f_n = e^{i\,\mathrm{Im}\,\lambda_n t} f_n$
     for $t \ge 0$, omitting the factor $t$ in the first two exponents (compare Equation (2.9) at
     `main.tex:494`, where $\theta(t) = e^{\alpha t}$ gives $\theta(t)^{-1/2} = e^{-(\alpha/2) t}$).
   - **Counterexample**: `Papers.arxiv_2411_04247.uman63_ff1_literal_false` proves that on any
     orthogonal spanning family $\{f_n\}$ with $|[f_n, f_n]| = 1$ and $\mathrm{Re}\,\lambda_n = \alpha/2$,
     whenever $\alpha \neq 0$ and $t \neq 1$, $e^{-\alpha/2} W(t) f_n \neq e^{i(\mathrm{Im}\,\lambda_n) t} f_n$.
   - **Formalization**: `Papers.arxiv_2411_04247.uman63_rescaled_semigroup_apply_basis` and
     `Papers.arxiv_2411_04247.uman63_unitaryGroupOfSemigroup_eq` prove the $t$-dependent
     formula $U(t) f_n = e^{-(\alpha/2) t} W(t) f_n = e^{i(\mathrm{Im}\,\lambda_n) t} f_n$ for all $t \in \mathbb{R}$.

3. **Missing exponent in quadratic bound for `[·,·]` (`main.tex:650`, proof of Theorem 9)**
   - **Compiled text**: Writes *"Since $|[f,f]| \leq \|f\|_{\mathcal{X}}$ for $f \in \mathcal{H}$,
     the indefinite inner product $[\cdot,\cdot]$ can also be extended on $\mathcal{H}_{\mathcal{X}}$
     by the continuity."*
   - **Counterexample**: `Papers.arxiv_2411_04247.not_forall_norm_form_self_le_decompNorm` proves
     that whenever $\exists f \in \mathcal{H},\ [f, f] \neq 0$, the linear bound
     $\forall f \in \mathcal{H},\ \|[f, f]\| \le \|f\|_{\mathcal{L}}$ fails (scaling $f$ by $t$ makes
     the left side quadratic in $t$ and the right side linear).
   - **Formalization**: `Papers.arxiv_2411_04247.norm_form_le_decompNorm_mul` and
     `Papers.arxiv_2411_04247.norm_form_self_le_decompNorm_sq` prove the true quadratic
     Cauchy–Schwarz bounds $\|[f, g]\| \le \|f\|_{\mathcal{L}} \|g\|_{\mathcal{L}}$ and
     $\|[f, f]\| \le \|f\|_{\mathcal{L}}^2$, yielding the continuous extension
     `Papers.arxiv_2411_04247.formExt` on $\mathcal{H}_{\mathcal{L}}$.

4. **Sign/branch discrepancy in the $\mathbb{C}^2$ polar parameterization (`main.tex:757-759`, Example 11)**
   - **Compiled text**: Parameterizes $Q = q_2 \sigma_2 + q_3 \sigma_3 = \rho(\cos\xi\,\sigma_2 + \sin\xi\,\sigma_3)$
     for $\xi \in [0, \pi]$ via $\rho = (\mathrm{sgn}\,q_3)\sqrt{q_2^2 + q_3^2}$,
     $\cos\xi = q_2/\sqrt{q_2^2 + q_3^2}$, and $\sin\xi = |q_3|/\sqrt{q_2^2 + q_3^2}$.
   - **Counterexample**: `Papers.arxiv_2411_04247.disproof_uuu1_polar_param` proves this
     literal parameterization false (witnessed at $(q_2, q_3) = (1, -1)$: for $q_3 < 0$,
     $\rho < 0$ flips the sign of $\rho \cos\xi$ to $-q_2$, while for $q_3 = 0, q_2 \neq 0$,
     $\mathrm{sgn}(0) = 0$ forces $\rho = 0$).
   - **Formalization**: `Papers.arxiv_2411_04247.pauli_polar_param` proves that for every
     $(q_2, q_3) \neq (0, 0)$, there exist $\rho \in \mathbb{R}$ and $\xi \in [0, \pi]$
     satisfying $q_2 \sigma_2 + q_3 \sigma_3 = \rho(\cos\xi\,\sigma_2 + \sin\xi\,\sigma_3)$.

5. **Pauli matrix index typo in $J_{\mathcal{M}}$ (`main.tex:765`, Example 11)**
   - **Compiled text**: Prints
     $J_{\mathcal{M}} = \sigma_1 e^Q = \sigma_1 \cosh\rho - i \sigma_1 \sinh\rho \sin\xi + i \sigma_3 \sinh\rho \cos\xi$.
   - **Counterexample**: `Papers.arxiv_2411_04247.disproof_uuu1_JM_formula` proves this literal
     equality false (witnessed at $\rho = 1, \xi = \pi/2$), because $\sigma_1 \sigma_3 = -i \sigma_2$
     rather than $-i \sigma_1$.
   - **Formalization**: `Papers.arxiv_2411_04247.pauliRotatedSymm_eq` proves the exact identity
     $J_{\mathcal{M}} = \sigma_1 \cosh\rho - i \sigma_2 \sinh\rho \sin\xi + i \sigma_3 \sinh\rho \cos\xi$,
     and `Papers.arxiv_2411_04247.pauliRotatedDecomp` verifies the resulting fundamental
     decomposition $\mathbb{C}^2 = \mathcal{M}_+ [\dot{+}] \mathcal{M}_-$.

6. **Strict inequality at $f = 0$ and completeness gap in Theorem 16 (`main.tex:938-952, 983-986`)**
   - **Compiled text**:
     - Equation (3.14) (`main.tex:941`) writes $\|J_t f\|_{\mathcal{L}} < c \|f\|_{\mathcal{L}}$
       for all $t > 0$ and all $f \in \mathcal{H}$.
     - Theorem 16 (`main.tex:943-951, 983-986`) concludes on an arbitrary pre-Hilbert
       space $(\mathcal{H}, \langle\cdot,\cdot\rangle_{\mathcal{L}})$ (not assumed complete) that
       $\mathcal{H}$ itself admits a $U$-invariant fundamental decomposition
       $\mathcal{H} = \mathcal{M}_+ [\dot{+}] \mathcal{M}_-$.
   - **Counterexamples**:
     - `Papers.arxiv_2411_04247.uf53_strict_ineq_vacuous` proves that strict inequality `<` cannot
       hold for all $f \in \mathcal{H}$ since $f = 0$ yields $0 < 0$.
     - `Papers.arxiv_2411_04247.jumpGroup_no_invariant_decomp` and
       `Papers.arxiv_2411_04247.disproof_uf53_incomplete` construct the pre-Hilbert Krein space
       `JumpSpace` ($C([0,1], \mathbb{C}) \times C([0,1], \mathbb{C})$), `jumpForm`,
       `jumpDecomp`, and the `jumpForm`-unitary group `jumpGroup` satisfying the uniform non-strict
       bound $\|J_t f\|_{\mathcal{L}} \le 16 \|f\|_{\mathcal{L}}$ for all $t > 0$ and $f$, yet
       `JumpSpace` admits no `jumpGroup`-invariant fundamental decomposition (the averaged symmetry
       $J_{\mathcal{M}}$ introduces a jump discontinuity at $x = 1/2$, so $\mathcal{M}_\pm^{ext}
       \cap \mathcal{H}$ fails to span $\mathcal{H}$).
   - **Repairs**:
     - `Papers.arxiv_2411_04247.uf53_ext` proves the full result on the Hilbert completion
       $\mathcal{H}_{ext}$ (`DecompExt hB L`) under the non-strict bound `≤ c * ‖f‖_L`.
     - `Papers.arxiv_2411_04247.uf53_of_invariant_symm` and
       `Papers.arxiv_2411_04247.uf53_of_completeSpace` recover the invariant decomposition on
       $\mathcal{H}$ itself whenever $J_{\mathcal{M}}(\mathcal{H}) \subseteq \mathcal{H}$
       (in particular, always when $(\mathcal{H}, \langle\cdot,\cdot\rangle_{\mathcal{L}})$ is complete).

7. **Missing non-neutrality hypothesis in the Conclusions spectral statement (`main.tex:1182-1186`)**
   - **Compiled text**: Section 5 states that if a one-parameter semigroup $W_+$ acts on an
     indefinite inner product space $\mathcal{H}$ mapping $\mathcal{F}_{++}$ bijectively onto itself
     and has infinitesimal generator $H$, then each discrete-spectrum eigenvalue $\lambda_n$ of $H$
     satisfies $\lambda_n = \frac{\alpha}{2} + i\,\mathrm{Im}\,\lambda_n$ for a constant $\alpha$
     independent of $\lambda_n$, without explicitly carrying over $[f_n, f_n] \neq 0$ from
     Example 8.
   - **Counterexample**: `Papers.arxiv_2411_04247.neutral_eigenvector_sharpness` constructs a
     2-dimensional non-degenerate indefinite inner product space and semigroup $W(t)$ bijective on
     $\mathcal{F}_{++}$ with $\theta(t) = e^{3t}$ ($\alpha = 3$), where the neutral eigenvector
     $f = (1, 0)$ ($[f, f] = 0$) has generator eigenvalue $\lambda = 1$ ($2\,\mathrm{Re}\,\lambda = 2 \neq 3$).
   - **Formalization**: `Papers.arxiv_2411_04247.generator_eigenvalue_re_eq_of_form_tendsto` and
     `Papers.arxiv_2411_04247.generator_eigenvalue_re_eq` prove $2\,\mathrm{Re}\,\lambda = \alpha$
     under the explicit non-neutrality hypothesis `[f, f] ≠ 0`.

## Source & Attribution

- **Title**: *On Positive Vectors in Indefinite Inner Product Spaces*
- **Author(s)**: Fabio Bagarello, Sergiusz Kuzel
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.04247 (`arXiv:2411.04247v1`); arXiv math.FA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All Lean 4 definitions, lemmas, theorems, counterexamples, and amended statements in
  `Papers/arxiv_2411_04247.lean` and `Papers/arxiv_2411_04247/*.lean` compile with zero `sorry`s
  under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — zero custom axioms.
- Every compiled claim in `main.tex` (`L1–1223`) is formalized,
  with literal discrepancies documented in `## Formalization Notes`, disproved by explicit
  counterexamples under standard Lean axioms, and proved in sharp/amended form together with all
  downstream results (no omitted downstream claims).
- Section 5 (`Conclusions`, `main.tex:1187-1189`) briefly remarks on literature analogies between
  line spectra and nontrivial Riemann zeta zeros (citing Edwards, Berry–Keating, Bender–Brody–Müller,
  Bellisard, and Kalauni–Milton); no theorem in the paper asserts or assumes the Riemann Hypothesis.

## Module & Source Inventory

1. **`Papers/arxiv_2411_04247.lean`**
   Root module re-exporting all 13 paper modules.

2. **`Papers/arxiv_2411_04247/Defs.lean`** (*Sections 2.1 & 3.1 basics*)
   - Hermitian sesquilinear forms `B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ`, `posVecSet` ($\mathcal{F}_{++}$),
     `negVecSet` ($\mathcal{F}_{--}$), `neutralVecSet`, `IsIndefiniteForm`, `IsNondegenerateForm`,
     `IsLinearOnPos` (with repaired `c ≠ 0` scalar guard), and `IsFormUnitary`.
   - `FundamentalDecomp`, projections `posProj`/`negProj`, fundamental symmetry `toSymm`
     ($J_{\mathcal{L}}$), definite inner product `decompInner`, pre-Hilbert space wrapper
     `DecompSpace`, and Minkowski spacetime $\mathbb{R}^4$ (`minkowskiForm`,
     `zero_lt_minkowskiForm_self_iff`).

3. **`Papers/arxiv_2411_04247/PositiveOperators.lean`** (*Sections 2.1–2.3 & Section 5*)
   - **Lemma 2**: `exists_add_posVecSet`, `linearExtOfPos`,
     `existsUnique_linearMap_of_isLinearOnPos`, `eigenvector_neg_determined_by_posVecSet`.
   - **Theorem 3 & Remark (`L388-392`)**: `set_bijOn_posVecSet_iff_linearEquiv_mapsTo`,
     `ups30_bijective`, `ups30_posScale_pos`, `ups30_form_eq`, `ups30_bijOn_negVecSet`,
     `ups30_isFormUnitary_rescaled`.
   - **Proposition 5 & Remark (`L459-460`)**: `isNondegenerateForm_of_orthogonal_span`,
     `exists_pos_and_neg_of_orthogonal_span`, `bijOn_posVecSet_iff_norm_const_of_orthogonal_span`,
     `definite_counterexample_uf46`.
   - **Theorem 6 & Negative-Vector Duality (`L548`)**: `linearExtSemigroup`,
     `posScale_eq_exp_of_continuous`, `unitaryGroupOfSemigroup`,
     `unitaryGroupOfSemigroup_isFormUnitary`, `isLinearOnNeg_iff_isLinearOnPos_neg`,
     `ups30_negVecSet_form_eq`.
   - **Section 5 spectral conclusion (`L1178-1186`)**: `generator_eigenvalue_re_eq_of_form_tendsto`,
     `generator_eigenvalue_re_eq`, and 2×2 sharpness `neutral_eigenvector_sharpness`.

4. **`Papers/arxiv_2411_04247/Decompositions.lean`** (*Section 3.1*)
   - Hilbert completion `DecompExt`, Krein fundamental symmetry `symmExtCLM`
     (`PaperLib.Analysis.InnerProductSpace.KreinSpace`), quadratic form bound
     `norm_form_self_le_decompNorm_sq` + counterexample `not_forall_norm_form_self_le_decompNorm`
     (`L650`).
   - **Theorem 9**: `EquivalentDecompNorms`, `metricOp`,
     `isStrictlyPositive_metricOp`, `ups131b_tfae`, and `metricAmendedEquivDecompExt`
     (`PaperLib.Analysis.InnerProductSpace.MetricAmended`).
   - **Proposition 10**: `polarLogOp`, `exp_polarLogOp`, `ups1`.
   - **Example 11**: `pauliForm`, `pauliDecomp`, `disproof_uuu1_polar_param`,
     `pauli_polar_param`, `disproof_uuu1_JM_formula`, `pauliRotatedSymm_eq`, `pauliRotatedDecomp`.

5. **`Papers/arxiv_2411_04247/Nondecomposable.lean`** (*Section 3.1 non-decomposable spaces*)
   - **Theorem 12**: `uf4` (direct sum of two non-isomorphic neutral subspaces admits no
     fundamental decomposition).
   - **Savage's sequence space (`L780-784`)**: `savageSpace`, `savageForm`,
     `savageForm_nondecomposable`.
   - **Polynomial / $L^2(0, a)$ $\mathcal{PT}$-space on $[-a, a]$ (`L789-795`)**: `polyL2Space`,
     `ptIntervalForm`, `ptIntervalForm_nondecomposable`.

6. **`Papers/arxiv_2411_04247/UnitaryGroups.lean`** (*Section 3.2*)
   - **Evolved decompositions & Lemma 13**: `evolvedDecomp`,
     `evolvedSymm_comp`, `evolvedDecomp_decompNorm_apply`, `lemma_new1`.
   - **Corollary 14 & Proposition 15**: `cor_uf64b`, `unitaryGroupExt`,
     `unitaryGroupExt_preserves_form`, `prop_uf50`, `norm_unitaryGroupExt_le_sqrt`.

7. **`Papers/arxiv_2411_04247/UnitaryGroupsCounterexample.lean`** &
   **`Papers/arxiv_2411_04247/JumpGroupImpossibility.lean`** (*Section 3.3 worst-case & counterexample*)
   - `exists_unbounded_of_evolvedSymm_unbounded` (`L924-929`), `uf53_strict_ineq_vacuous` (`L941`).
   - `JumpSpace`, `jumpForm`, `jumpDecomp`, `jumpGroup`, `jumpGroup_evolvedSymm_uniform_bound`,
     `jumpGroup_no_invariant_decomp`, `disproof_uf53_incomplete`.

8. **`Papers/arxiv_2411_04247/UnitaryGroupsTheorem.lean`** (*Section 3.3 main theorem & corollary*)
   - **Theorem 16 (sharp forms)**: `formExt`, `uf53_ext` (via `TauCeti.Amenable.of_commGroup`
     on discrete `Multiplicative ℝ` and polar sign `cfc Real.sign`), `uf53_of_invariant_symm`,
     `uf53_of_completeSpace`.
   - **Corollary 17 (`L990-997`)**: `unitaryGroupAmended`, `unitaryGroupAmended_isUnitary`,
     `unitaryGroupExt_continuousAt_zero_of_pointwise`, `cor_uf53_stoneGenerator`.

9. **`Papers/arxiv_2411_04247/ExamplesSchwartz.lean`** (*Examples 4, 7, & Section 4.1*)
   - $\mathcal{PT}$-symmetric Schwartz space: `paritySchwartz`, `ptSchwartzForm`,
     `scaleSchwartz_bijOn_posVecSet`, `posScale_scaleSchwartz`.
   - Dilation semigroup & group: `dilSemigroup`, `dilGroup`, `ptSchwartzDecomp`,
     `evolved_ptSchwartzDecomp_eq`, `dilL2Group`, `berryKeatingSchwartzOp_toLp_eq_neg_stoneGenerator`,
     `isSelfAdjoint_stoneGenerator_dilL2Group`.

10. **`Papers/arxiv_2411_04247/ExamplesOscillator.lean`** (*Example 8 & Section 4.2*)
    - Diagonal exponential semigroups (Example 8, Equations (2.11)–(2.12)):
      `orthogonalSpanBasis`, `diagExpSemigroup`, `uman63_bijOn_posVecSet_iff`,
      `uman63_posScale_eq`, `diagUnitaryGroup`, `uman63_rescaled_semigroup_apply_basis`,
      `uman63_ff1_literal_false`.
    - Generalized QHO: `polyGaussianSpace`, `ptPolyForm`, `evenOddDecomp`, `qhoDecompExtEquivL2`,
      `qhoSemigroup`, `qhoUnitaryGroup`, `qhoUnitaryGroupL2`,
      `qhoUnitaryGroupL2_qhoEigen_stoneGenerator`, `hermiteSchwartzMapC_toLp_harmonicOscillator1D`.

11. **`Papers/arxiv_2411_04247/ShiftedOscillator.lean`**,
    **`Papers/arxiv_2411_04247/ShiftedOscillatorGroup.lean`**, &
    **`Papers/arxiv_2411_04247/ShiftedOscillatorFourier.lean`** (*Section 4.3a*)
    - Complex-shifted Hermite functions: `hermiteEntire`, `modulateSchwartz`,
      `shiftedHermiteSchwartz`, `shiftedHermiteSchwartz_oscillator`,
      `integral_shiftedHermite_cexp_mul`, `shiftedSpace`, `ptShiftedForm_hermite`.
    - Unitary group, parity/$L^2$ obstruction, & Stone generator: `shiftedSemigroup`,
      `shiftedUnitaryGroup`, `no_evenOdd_fundamentalDecomp`, `no_fundamentalDecomp_l2_inner`,
      `shiftedDecomp`, `shiftedEvolvedDecomp_eq`, `shiftedDecompExtEquiv`,
      `shiftedUnitaryGroupExt`, `shiftedDecompBasis_stoneGenerator_shiftedEigen`.
    - Fourier representation & norm non-equivalence: `physFourierCLM`,
      `physFourier_hermiteSchwartzMapC`, `physFourier_shiftedHermite`,
      `physFourier_parity_toSymm`, `shiftedDecomp_toSymm_fourier_factor`,
      `shiftedDecomp_toSymm_fourier_eq`, `shiftedDecomp_decompInner_eq_fourier`,
      `shifted_norms_not_equivalent`, `no_clm_decompExt_to_L2`, `no_clm_L2_to_decompExt`.
