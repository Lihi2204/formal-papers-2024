# Lean 4 Formalization of `arXiv:2406.07569v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a complete, zero-`sorry` Lean 4 formalization of V. V. Bavula,
*"$\Delta$-locally nilpotent algebras, their ideal structure and simplicity criteria"*,
`arXiv:2406.07569v1` (`main.tex`), verified under standard Lean
axioms.

## Source & Attribution

- **Title**: *$\Delta$-locally nilpotent algebras, their ideal structure and simplicity criteria*
- **Author(s)**: V. V. Bavula
- **Copyright**: Copyright © 2024 V. V. Bavula (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07569 (`arXiv:2406.07569v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary & Scope

Every compiled definition, example, numbered equation, lemma, proposition, theorem, and corollary
in `main.tex` is formalized in `namespace Papers.arxiv_2406_07569`.
Four minor statement discrepancies in `arXiv:2406.07569v1` are recorded with verified counterexamples
and sharp repairs under `## Formalization Notes` below.

In Section 3 (`main.tex:1661`), the defining prime ideal $I \subset P_n$ of $\mathcal{A}$ is
assumed non-maximal (equivalently
$0 < \dim_{\mathrm{Frac}(\mathcal{A})} \Omega_{\mathrm{Frac}(\mathcal{A})/K}$);
under this standing hypothesis Proposition 3.5 holds
(`exists_jacobianIdeal_pow_le_diffOpAnnOneActIdeal`), whereas for a maximal ideal such as
$\mathcal{A} = \mathbb{Q}$ one has $\mathfrak{a}_r = \mathbb{Q}$ and
$\mathcal{D}(\mathbb{Q})_{[0]} * \mathbb{Q} = 0$
(`not_exists_jacobianIdeal_pow_le_diffOpAnnOneActIdeal_rat`).

In addition, `SubalgebraSimplicity.lean` constructs an explicit intended-domain witness
$R_{1/2} = \mathbb{Q}\langle x, x\partial, (x\partial + \tfrac{1}{2})\partial \rangle \subsetneq \mathcal{D}(\mathbb{Q}[x])$
(`halfShiftSubalgebra` and `isSimpleRing_halfShiftSubalgebra`) satisfying all standing hypotheses
of Theorems 1.10, 1.11, and 1.12 as a strict simple essential subalgebra of $\mathcal{D}(\mathbb{Q}[x])$.

## Formalization Notes

1. **Theorem 1.7(1) (label `23Dec19`, `main.tex:1253`, `arXiv:2406.07569v1`)**:
   For a nonzero ideal $\mathfrak{a}$ of $N_\Delta(E)$ and
   $\mathfrak{a}_0 := \mathfrak{a} \cap N_\Delta(E)_0$, the display for
   $\mathfrak{a}' = N_\Delta(E)\mathfrak{a}_0 N_\Delta(E)$ writes
   $\mathfrak{a}' \cap N_\Delta(E) = \mathfrak{a}_0$, omitting the subscript $0$ on $N_\Delta(E)_0$
   (cf. Theorem 1.6(1), label `B23Dec19`, at `main.tex:1243`, and the proof at `main.tex:1381–1383`).
   Over $K = \mathbb{Q}$, $E = \mathrm{End}_{\mathbb{Q}}(\mathbb{Q}[X])$, $A = A' = \mathbb{Q}[X]$,
   $\Delta = \{\mathrm{ad}_a \mid a \in \mathbb{Q}[X]\}$, and $\mathfrak{a} = \top$, we have
   $\mathfrak{a}' = \top$, which contains $\frac{d}{dX} \notin N_\Delta(E)_0$
   (`Papers.arxiv_2406_07569.not_sandwich_ideal_inter_full_eq_zero_ratPoly`).
   Restoring the subscript yields the sharp identity $\mathfrak{a}' \cap N_\Delta(E)_0 = \mathfrak{a}_0$
   (`Papers.arxiv_2406_07569.ideal_zero_ne_bot_of_comm_inner`).

2. **Corollary 2.2 (label `aC23Dec19`, `main.tex:1415`, `arXiv:2406.07569v1`)**:
   The final sentence asserts without a characteristic assumption that if $A$ is Noetherian and
   $R = K\langle A, \Xi \rangle \subseteq \mathcal{D}(A)$ is simple (equivalently $A$ is $\Xi$-simple),
   then $A$ is a domain; the proof (`main.tex:1422`) uses derivation-stability of minimal primes,
   which requires $\mathrm{char}(K) = 0$. Over $K = \mathbb{F}_2$, $A = \mathbb{F}_2[X]/(X^2)$ with
   $\Xi = \{d/dX\}$ is Artinian, Noetherian, and $\Xi$-simple (with $R \cong M_2(\mathbb{F}_2)$ simple),
   yet $A$ is not a domain
   (`Papers.arxiv_2406_07569.charTwo_dualNumbers_adjoin_derivation_isSimpleRing_not_isDomain`).
   Assuming $\mathrm{char}(K) = 0$ (`[CharZero K]`), the conclusion holds
   (`Papers.arxiv_2406_07569.isDomain_of_isSimpleRing_adjoin_derivation_charZero`).

3. **Lemma 3.2(3)–(4) (label `a27Dec19`, `main.tex:1761–1762`, `arXiv:2406.07569v1`)**:
   Conditions (3) and (4) of the 10-way equivalence state unfiltered $Q$-dimension equalities
   $\dim_Q(Q \otimes_{\mathcal{A}} R) = \dim_Q(Q \otimes_{\mathcal{A}} \mathcal{D}(\mathcal{A}))$ and
   $\dim_Q(R \otimes_{\mathcal{A}} Q) = \dim_Q(\mathcal{D}(\mathcal{A}) \otimes_{\mathcal{A}} Q)$.
   For $\mathcal{A} = \mathbb{Q}[x, y]$ and $R = \mathcal{A}[\partial_x] \subset \mathcal{D}(\mathcal{A})$,
   both sides have countable $Q$-dimension $\aleph_0$ while $R_1$ is not an essential left
   $\mathcal{A}$-submodule of $\mathcal{D}(\mathcal{A})_1$
   (`Papers.arxiv_2406_07569.lemma_a27Dec19_unfiltered_dim_counterexample`).
   Restricting conditions (3) and (4) to every filtration level $i \ge 0$, i.e.
   $\forall i \ge 0,\; \dim_Q(Q \otimes_{\mathcal{A}} R_i) = \dim_Q(Q \otimes_{\mathcal{A}} \mathcal{D}(\mathcal{A})_i)$
   and symmetrically on the right, recovers the full 10-way equivalence
   (`Papers.arxiv_2406_07569.lemma_a27Dec19_tfae`).

4. **Equation (7) (label `DD0D`) & Proposition 3.4(3) (label `A3Jan20`, `main.tex:1864, 1869, 1878`, `arXiv:2406.07569v1`)**:
   The statement writes $\mathcal{D}(A)\mathcal{D}(A)_{[0]}\mathcal{D}(A) = \mathcal{D}(A) * A + \mathcal{D}(A)_{[0]}$
   and $\mathcal{D}(A) * A = A \cap \mathcal{D}(A)\mathcal{D}(A)_{[0]}\mathcal{D}(A)$, omitting the
   subscript ${}_{[0]}$ present in the proof (`main.tex:1886`: $\mathfrak{b} = \mathcal{D}_{[0]} * A$).
   Since $1 \in \mathcal{D}(A)$ acts as the identity, $\mathcal{D}(A) * A = A$, and for $K = A = \mathbb{Q}$
   one has $\mathcal{D}(\mathbb{Q}) * \mathbb{Q} = \mathbb{Q} \neq 0 = \mathcal{D}(\mathbb{Q})_{[0]} * \mathbb{Q}$
   (`Papers.arxiv_2406_07569.diffOp_act_ne_diffOpAnnOneActIdeal_rat`).
   Replacing $\mathcal{D}(A) * A$ by $\mathcal{D}(A)_{[0]} * A$ yields the exact identity
   (`Papers.arxiv_2406_07569.mem_span_diffOpAnnOne_iff`, `Papers.arxiv_2406_07569.span_diffOpAnnOne_comap_eq`)
   and order isomorphism
   (`Papers.arxiv_2406_07569.diffOpIdealContainingAnnOneOrderIso`).

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2406.07569.lean` | Top-level re-export umbrella for `Papers.arxiv_2406_07569` |
| `Papers/arxiv-2406.07569/LocallyNilpotent.lean` | §1.1–1.2 $\Delta$-locally nilpotent modules and algebras, shift counterexample, Lemma 1.4, Eq. (2) (`dnab`), Prop. 1.5 |
| `Papers/arxiv-2406.07569/IdealStructure.lean` | §1.3–1.4, §2 Eq. (1) (`NDE=CDA`), Weyl & nilpotent UEA examples, Thms. 1.6–1.8, Thm. 1.3(1–2), Cors. 1.9, 2.1, 2.2 |
| `Papers/arxiv-2406.07569/Localization.lean` | §2 Eqs. (3)–(5) (`smr=mi`, `smr=mi1`, `snr=ads`), Props. 2.5–2.7 on Ore localizations |
| `Papers/arxiv-2406.07569/GeneralizedWeyl.lean` | §2 Rank-$n$ generalized Weyl algebras, PBW basis, Weyl algebra GWA isomorphisms, Lemma 2.3 |
| `Papers/arxiv-2406.07569/FirstWeylSubalgebras.lean` | §2 Subalgebras $R_0 \subset R_1 \subset R_2 \subset A_1(K)$, Prop. 2.4 parts (1)–(2) |
| `Papers/arxiv-2406.07569/FirstWeylSubalgebrasR1R2.lean` | §2 Prop. 2.4 parts (3)–(4), maximal ideals and prime spectra of $R_1$ and $R_2$ |
| `Papers/arxiv-2406.07569/CanonicalForm.lean` | §3 Thm. 3.6, Eqs. (6)–(7) (`DA=ADA0`, `DD0D`), Prop. 3.4 |
| `Papers/arxiv-2406.07569/EssentialSubalgebras.lean` | §3 Bimodule filtrations, Lemma 3.1, Lemma 3.3 |
| `Papers/arxiv-2406.07569/EssentialCriteria.lean` | §3 Lemma 3.2 (counterexample + repaired 10-way `List.TFAE`) |
| `Papers/arxiv-2406.07569/JacobianIdeal.lean` | §3 Multivariate Hasse derivatives, simplicity of $\mathcal{D}(K[\sigma])$, Jacobian ideal $\mathfrak{a}_r$, Jacobi minors |
| `Papers/arxiv-2406.07569/JacobianSimplicity.lean` | §3 Étale coordinate chart on $\mathcal{A}_{\Delta(\mathbf{i}, \mathbf{j})}$ |
| `Papers/arxiv-2406.07569/JacobianCriteria.lean` | §3 Jacobian criterion of regularity, Thm. 1.3(3), Thm. 1.1 |
| `Papers/arxiv-2406.07569/SubalgebraSimplicity.lean` | §1 & §3 Thm. 1.2, Thms. 1.10–1.12, Prop. 3.5, and strict simple witness $R_{1/2} \subsetneq \mathcal{D}(\mathbb{Q}[x])$ |

## Statement Correspondence

| Paper Item | Source Location (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2406_07569` |
| :--- | :--- | :--- |
| Theorem 1.1 (label `CX9Jul19`) | lines 1130–1137 | `isSimpleRing_diffOpSubalgebra_tfae_of_presentation`, `isSimpleRing_diffOpSubalgebra_iff_forall_jacobianIdeal_pow`, `isSimpleRing_diffOpSubalgebra_of_isRegularRing` |
| Theorem 1.2 (label `1Jan20`) | lines 1143–1150 | `isSimpleRing_diffOpSubalgebra_iff_forall_maximal_atPrime`, `isSimpleRing_diffOpSubalgebra_iff_forall_maximal_ore` |
| Theorem 1.3(1)–(2) (label `CXA9Jul19`) | lines 1158–1162 | `diffOp_ideal_zero_ne_bot`, `isSimpleRing_iff_not_exists_proper_diffOp` |
| Theorem 1.3(3) (label `CXA9Jul19`) | line 1163 | `exists_jacobianIdeal_pow_le_of_ideal_ne_bot` |
| Shift Example | lines 1176–1177 | `shiftDeltaPlus`, `shiftDeltaMinus`, `not_isLocNilpotentModule_shiftPair` |
| Lemma 1.4 (label `b1Jan20`) | lines 1179–1181 | `isLocNilpotentModule_iff_forall_isLocNilpotentEnd_of_finite` |
| Proposition 1.5 (label `A23Dec19`) | lines 1188–1194 | `locNilpotentAlg`, `locNilpotentAlgFiltration_zero_eq_algConstants`, `mul_mem_locNilpotentAlgFiltration`, `apply_mem_locNilpotentAlgFiltration_of_succ` |
| Equation (1) (label `NDE=CDA`) | lines 1203–1205 | `locNilpotentAlgFiltration_end_eq_diffOpFiltration`, `locNilpotentAlg_end_eq_diffOpSubalgebra` |
| Theorem 1.6 (label `B23Dec19`) | lines 1240–1246 | `ideal_zero_ne_bot_of_isDeltaStable`, `sandwich_ideal_inter_zero_of_isDeltaStable`, `lie_locNilpotentAlgFiltration_one_mem_of_comm` |
| Theorem 1.7 (label `23Dec19`) | lines 1250–1256 | `ideal_zero_ne_bot_of_comm_inner`, `comm_inner_lie_one_mem_of_comm`, `not_sandwich_ideal_inter_full_eq_zero_ratPoly` |
| Theorem 1.8 (label `C23Dec19`) | lines 1261–1263 | `diffOpSubalgebra_ideal_zero_ne_bot`, `diffOpSubalgebra_lie_one_mem_iff_lie_der` |
| Corollary 1.9 (label `a5Jan20`) | lines 1267–1269 | `ideal_meets_center_of_ad_locNilpotent` |
| Theorem 1.10 (label `27Dec19`) | lines 1280–1292 | `isSimpleRing_subalgebra_tfae_27Dec19` |
| Theorem 1.11 (label `28Dec19`) | lines 1297–1309 | `isSimpleRing_subalgebra_tfae_28Dec19` |
| Theorem 1.12 (label `8Jan20`) | lines 1314–1328 | `isSimpleRing_subalgebra_tfae_8Jan20` |
| Equation (2) (label `dnab`) | lines 1361–1363 | `derivation_pow_mul` |
| Corollary 2.1 (label `a23Dec19`) | lines 1394–1401 | `subalgebra_locNilpotent`, `subalgebra_ideal_zero_ne_bot`, `subalgebra_lie_one_mem_of_comm` |
| Corollary 2.2 (label `aC23Dec19`) | lines 1412–1416 | `isSimpleRing_adjoin_derivation_iff_isXiSimple`, `isDomain_of_isSimpleRing_adjoin_derivation_charZero`, `charTwo_dualNumbers_adjoin_derivation_isSimpleRing_not_isDomain` |
| Lemma 2.3 (label `a1Jan20`) | lines 1458–1464 | `GWA.isUniformlyLocallyNilpotentSet_deltaX_iff`, `GWA.isUniformlyLocallyNilpotentSet_deltaY_iff` |
| Proposition 2.4 (label `A25Dec19`) | lines 1480–1488 | `FirstWeylSubalgebras.not_isSimpleRing_R0`, `FirstWeylSubalgebras.not_isSimpleRing_R1`, `FirstWeylSubalgebras.not_isSimpleRing_R2`, `FirstWeylSubalgebras.isPrime_R0_iff`, `FirstWeylSubalgebras.isPrime_R1_iff`, `FirstWeylSubalgebras.R2_isMaximal_subalgebra`, `FirstWeylSubalgebras.isPrime_R2_iff` |
| Proposition 2.5 (label `A2Jan20`) | lines 1532–1540 | `isLeftDenominatorSetWith_bot_deltaNilpotentSubalgebra`, `locDeltaNilpotentAlgEquivOfBot`, `locDeltaNilpotentCompLinearEquivOfBot` |
| Proposition 2.6 (label `B2Jan20`) | lines 1559–1568 | `isLeftDenominatorSetWith_deltaNilpotentSubalgebra_of_finite`, `locDeltaNilpotentAlgEquivOfFinite`, `locDeltaNilpotentCompLinearEquivOfFinite`, `quotLocDeltaNilpotentAlgEquiv`, `quotDeltaNilpotentAlgEquivLoc` |
| Equations (3)–(5) (labels `smr=mi`, `smr=mi1`, `snr=ads`) | lines 1591–1602 | `pow_mul_eq_sum_adLeft`, `mul_pow_eq_sum_neg_adLeft`, `pow_mul_eq_adLeft_pow_of_mul_eq_zero`, `mul_pow_eq_neg_adLeft_pow_of_mul_eq_zero` |
| Proposition 2.7 (label `C2Jan20`) | lines 1606–1613 | `isDenominatorSet_of_closure_adLeft_nilpotent`, `sSaturatedIdealOrderIso`, `isSimpleRing_oreLocalization` |
| Lemma 3.1 (label `b28Dec19`) | lines 1747–1749 | `isNoetherian_subalgFiltrationLeft`, `moduleFinite_subalgFiltrationLeft`, `isNoetherian_subalgFiltrationRight`, `moduleFinite_subalgFiltrationRight` |
| Lemma 3.2 (label `a27Dec19`) | lines 1756–1770 | `lemma_a27Dec19_tfae`, `lemma_a27Dec19_unfiltered_dim_counterexample` |
| Lemma 3.3 (label `a28Dec19`) | lines 1775–1778 | `isDenominatorSet_subalgSubmonoid`, `localizationToSubalgOreAlgHom_injective`, `subalgOreToDiffOpOreAlgHom_injective`, `diffOpOreAlgEquiv`, `isEssential_subalg_of_surjective_subalgOreToDiffOpOreAlgHom` |
| Equations (6)–(7) (labels `DA=ADA0`, `DD0D`) | lines 1858–1865 | `isCompl_diffOpConstSubmodule_diffOpAnnOne`, `mem_span_diffOpAnnOne_iff`, `span_diffOpAnnOne_comap_eq` |
| Proposition 3.4 (label `A3Jan20`) | lines 1873–1880 | `diffOpSubmoduleOrderIso`, `isSimpleModule_diffOpSubalgebra_iff`, `diffOpIdealContainingAnnOneOrderIso`, `diffOp_act_ne_diffOpAnnOneActIdeal_rat` |
| Proposition 3.5 (label `B3Jan20`) | lines 1898–1900 | `exists_jacobianIdeal_pow_le_diffOpAnnOneActIdeal`, `not_exists_jacobianIdeal_pow_le_diffOpAnnOneActIdeal_rat` |
| Theorem 3.6 (label `4Jan20`) | lines 1911–1919 | `diffOp_eq_iff_adMulti_apply_one_eq`, `diffOp_canonical_form` |
