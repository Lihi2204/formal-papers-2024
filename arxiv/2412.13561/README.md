# Formalization of `arXiv:2412.13561v1`: Higher Rank Elliptic Partition Functions and Multisymmetric Elliptic Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Allan John Gerrard, Kohei Motegi, and Kazumitsu Sakai, *"Higher rank elliptic partition functions and multisymmetric elliptic functions"* (`arXiv:2412.13561v1`, *Nuclear Physics B* **1011** (2025), 116805), including all rational, trigonometric, and elliptic $\mathfrak{gl}_{M+1}$ partition functions, nested Izergin–Korepin characterizations, multisymmetric weight-function identities, specializations to Konno and Rimányi–Tarasov–Varchenko (RTV) elliptic weight functions, and verified counterexamples + adjusted formulations for five minor typographical formalization notes in the source preprint.

## Formalization Notes

Five minor typographical/index formalization notes in `IKhigherrank-arxiv.tex` (`arXiv:2412.13561v1`) were identified, disproved via explicit counterexamples on genuine carriers under standard Lean axioms, and repaired with complete downstream proofs (detailed below):

1. **Double-subtracted offset on $\widetilde{I}_a^{(p)}$** (`IKhigherrank-arxiv.tex:637–643, 1160–1166, 1584–1596`): disproved by `erratum1_doubleOffset_counterexample_rat` and `erratum1_doubleOffset_counterexample_trig`; repaired in `W_rat`, `W_trig`, and `W_ell`.
2. **Missing sign in $[z+\tau]$ and missing $2\pi i$ in Proposition 3.1** (`IKhigherrank-arxiv.tex:1229, 1246`): disproved by `erratum2_theta_add_tau_missing_neg` and `erratum2_prop3_1_missing_two_pi_i`; repaired in `EllipticGamma.jacobiOddSeries_add_tau`, `ellipticTheta_add_tau`, and `EllipticGamma.eq_of_mem_thetaSpace_of_eval_eq`.
3. **Middle RHS dynamical shift in the dYBE** (`IKhigherrank-arxiv.tex:1305`): disproved by `erratum3_dybe_rhs_middle_shift_counterexample`; repaired in `ellipticR_dybe`.
4. **Missing $+1$ on $L_{M-1}^{\mathrm{II}}$ in Case A** (`IKhigherrank-arxiv.tex:1416`): disproved by `erratum4_caseA_missing_succ_LII`; repaired in `psiEll_caseA_succ` and `W_ell_caseA_succ`.
5. **Dummy index $i$ for $\widetilde{I}_a^{(p)}$ in specialized weight functions** (`IKhigherrank-arxiv.tex:1703, 1744`): repaired in `W_ellZeroOffsets` and `psiEllNorm`.

The notes below detail these five minor typographical and index discrepancies in the compiled TeX source `IKhigherrank-arxiv.tex` (`arXiv:2412.13561v1`), each disproved via explicit counterexamples under standard Lean axioms and repaired with full downstream proofs in `Papers/arxiv_2412_13561/`.

---

### 1. Double-Subtracted Left Offset on Squeezed Lower-Layer Indices $\widetilde{I}_a^{(p)}$

- **Source location**: `IKhigherrank-arxiv.tex:637–643` (Definition 2.2, eq. (8)), `IKhigherrank-arxiv.tex:1160–1166` (Definition 2.8, eq. (19)), and `IKhigherrank-arxiv.tex:1584–1596` (Definition 3.3, eq. (35)).
- **Note**: For lower layers $1 \le p \le M-1$, the induced coordinates $\widetilde{I}_a^{(p)} \in \{1, \dots, L_p^{\mathrm{I}} + k_{p+1} + L_p^{\mathrm{II}}\}$ are already squeezed into the local index range of layer $p$ (`IKhigherrank-arxiv.tex:339–343`). However, the product bounds and middle lookup in the displayed formulas subtract $L_1^{\mathrm{I}} + \cdots + L_{p-1}^{\mathrm{I}}$ a second time (writing $\widetilde{I}_a^{(p)} - 1 - L_1^{\mathrm{I}} - \cdots - L_{p-1}^{\mathrm{I}}$ and $\widetilde{I}_a^{(p)} + 1 - L_1^{\mathrm{I}} - \cdots - L_{p-1}^{\mathrm{I}}$). Whenever $L_1^{\mathrm{I}} + \cdots + L_{p-1}^{\mathrm{I}} > 0$, this underflows below $1$ (e.g. for $\widetilde{I}_a^{(p)} = 1$, the upper product inaccurately includes $i = 0$ and $i = 1$, breaking the partition-function identity $\psi = W$).
- **Counterexample and formalization**:
  - Literal formulas formalized as `Papers.arxiv_2412_13561.paperLiteralWRat` and `Papers.arxiv_2412_13561.paperLiteralWTrig` (`Papers/arxiv_2412_13561/ErrataCounterexamples.lean:95, 156`).
  - Explicit $\mathfrak{gl}_4$ ($M = 3$, $L_1^{\mathrm{I}} = 1$) counterexamples disproving equality with `psiRat` and `psiTrig` under all standing hypotheses: `Papers.arxiv_2412_13561.erratum1_doubleOffset_counterexample_rat` (`ErrataCounterexamples.lean:253`) and `Papers.arxiv_2412_13561.erratum1_doubleOffset_counterexample_trig` (`ErrataCounterexamples.lean:326`).
  - Adjusted formulation: omit $- L_1^{\mathrm{I}} - \cdots - L_{p-1}^{\mathrm{I}}$ on the already-local indices $\widetilde{I}_a^{(p)}$ (while retaining $- L_1^{\mathrm{I}} - \cdots - L_{M-1}^{\mathrm{I}}$ on the global top-layer indices $I_a^{(M)}$), formalized in `W_rat`, `W_trig`, and `W_ell`, and proved equal to `psiRat`, `psiTrig`, and `psiEll` in `psiRat_eq_W_rat`, `psiTrig_eq_W_trig`, and `psiEll_eq_W_ell`.

---

### 2. Omitted Sign in Theta Quasi-Periodicity and Omitted $2\pi i$ in Felder–Schorr Character

- **Source location**: `IKhigherrank-arxiv.tex:1229` (Section 3, eq. (22)) and `IKhigherrank-arxiv.tex:1244–1250` (Proposition 3.1, citing Felder–Schorr).
- **Note**:
  1. Equation (22) writes $[z + \tau] = e^{-2\pi i z - \pi i \tau}[z]$, omitting the leading minus sign in $[z + \tau] = -e^{-2\pi i z - \pi i \tau}[z]$.
  2. Proposition 3.1 writes the character condition at $\tau$ as $\chi(\tau) = (-1)^n e^\alpha$ rather than $\chi(\tau) = (-1)^n e^{2\pi i \alpha}$ (while simultaneously keeping the zero-sum non-lattice hypothesis $\sum_k y_k - \alpha \notin \Gamma = \mathbb{Z} + \tau\mathbb{Z}$).
- **Counterexample and formalization**:
  - Disproofs under all standing hypotheses: `Papers.arxiv_2412_13561.erratum2_theta_add_tau_missing_neg` (`ErrataCounterexamples.lean:412`, with positive witness `erratum2_theta_add_tau_valid_at_counterexample_point` at line 427) and `Papers.arxiv_2412_13561.erratum2_prop3_1_missing_two_pi_i` (`ErrataCounterexamples.lean:440`, with positive witness `erratum2_prop3_1_valid_at_same_char` at line 497).
  - Adjusted formulation: $[z + \tau] = -e^{-2\pi i z - \pi i \tau}[z]$ (`EllipticGamma.jacobiOddSeries_add_tau`, `ellipticTheta_add_tau`) and $\chi(\tau) = (-1)^n e^{2\pi i \alpha}$ (`EllipticGamma.eq_of_mem_thetaSpace_of_eval_eq`, `felder_schorr_uniqueness`).

---

### 3. Dynamical Shift on the Middle $R$-Matrix on the Right-Hand Side of the dYBE

- **Source location**: `IKhigherrank-arxiv.tex:1303–1306` (Section 3, dynamical Yang–Baxter equation, eq. (25)).
- **Note**: The right-hand side of eq. (25) prints $R_{12}(z_1 - z_2, \lambda - \gamma h_3)\, R_{13}(z_1 - z_3, \lambda - \gamma h_2)\, R_{23}(z_2 - z_3, \lambda - \gamma h_1)$, shifting the middle factor $R_{13}$ by $\lambda - \gamma h_2$ on both sides. In the $\mathfrak{gl}_{M+1}$ dynamical Yang–Baxter equation, the middle factor on the right-hand side is evaluated at the unshifted parameter $\lambda$ (whereas the left-hand side shifts $R_{13}$ by $\lambda - \gamma h_2$).
- **Counterexample and formalization**:
  - Literal RHS middle-shifted operator (using `EllipticDynamicalRMatrix.embed13Shifted`, the same $(1,3)$-shifted operator as on the LHS) disproved on $\mathfrak{gl}_2$ ($N = 2$) under all generic dynamical hypotheses in `Papers.arxiv_2412_13561.erratum3_dybe_rhs_middle_shift_counterexample` (`ErrataCounterexamples.lean:672`), alongside the positive witness `dybe_valid_at_counterexample_point` (`ErrataCounterexamples.lean:805`).
  - Adjusted formulation: unshifted middle factor `embed13 (ellipticR τ γ z₁ z₃ lam)` on the right-hand side, proved in `Papers.arxiv_2412_13561.ellipticR_dybe` (`EllipticRMatrix.lean:950`).

---

### 4. Omitted $+ 1$ on $L_{M-1}^{\mathrm{II}}$ in the Elliptic Case A Recurrence

- **Source location**: `IKhigherrank-arxiv.tex:1416` (Proposition 3.2, item 3, Case A recurrence, eq. (31)).
- **Note**: In the Case A specialization $w_{L_M}^{(M)} = z_{k_M}^{(M)} - \gamma$, the spectral parameter $z_{k_M}^{(M)}$ is prepended to $\bm{w}_{\mathrm{II}}^{(M-1)}$ (writing $\{z_{k_M}^{(M)}\} \cup \bm{w}_{\mathrm{II}}^{(M-1)}$), which increases the length of the $(M-1)$-st right quantum space from $L_{M-1}^{\mathrm{II}}$ to $L_{M-1}^{\mathrm{II}} + 1$ (as written in the rational and trigonometric analogues at lines 458 and 1092). Line 1416 omits the $+ 1$ on $L_{M-1}^{\mathrm{II}}$, creating a length mismatch with $\{z_{k_M}^{(M)}\} \cup \bm{w}_{\mathrm{II}}^{(M-1)}$.
- **Counterexample and formalization**:
  - Explicit $\mathfrak{gl}_3$ ($M = 2$) counterexample proving the unincremented RHS disagrees with the LHS while the incremented `caseAL_II L_II` RHS equals the LHS: `Papers.arxiv_2412_13561.erratum4_caseA_missing_succ_LII` (`ErrataCounterexamples.lean:983`) and `Papers.arxiv_2412_13561.erratum4_caseA_valid_at_counterexample_point` (`ErrataCounterexamples.lean:905`).
  - Adjusted formulation: increment $L_{M-1}^{\mathrm{II}} \mapsto L_{M-1}^{\mathrm{II}} + 1$ (`caseAL_II L_II`), proved in `psiEll_caseA_succ` (`EllipticWeight.lean:968`) and `W_ell_caseA_succ` (`EllipticMultisymmetric.lean:407`).

---

### 5. Subscript Typo $i$ for $\widetilde{I}_a^{(p)}$ in Specialized Elliptic Weight Functions

- **Source location**: `IKhigherrank-arxiv.tex:1703` (Section 4, specialized elliptic weight function, eq. (37)) and `IKhigherrank-arxiv.tex:1744` (Section 4, normalized elliptic weight function, eq. (38)).
- **Note**: In the zero-offset specialization $L_q^{\mathrm{I}} = L_q^{\mathrm{II}} = 0$, the middle factor of the $(p, a)$ product prints $z_{\sigma_{p+1}(i)}^{(p+1)}$ with dummy index $i$ instead of $z_{\sigma_{p+1}(\widetilde{I}_a^{(p)})}^{(p+1)}$ (compare line 1588 in Definition 3.3, eq. (35), which correctly uses $\widetilde{I}_a^{(p)}$).
- **Formalization**: Uses the true index $\widetilde{I}_a^{(p)}$ (`posExt L_top I p a`) in `W_ellZeroOffsets` and `psiEllNorm` (`Papers/arxiv_2412_13561/SpecialCases.lean:151, 287`), proved equal to `psiEllZeroOffsets` in `psiEllZeroOffsets_eq_W_ellZeroOffsets` and `psiEllZeroOffsets_eq_norm` (`SpecialCases.lean:185, 413`).

## Source & Attribution

- **Title**: *Higher rank elliptic partition functions and multisymmetric elliptic functions*
- **Author(s)**: Allan John Gerrard, Kohei Motegi, Kazumitsu Sakai
- **Copyright**: Copyright © 2024 Allan John Gerrard, Kohei Motegi, Kazumitsu Sakai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.13561 (`arXiv:2412.13561v1`); DOI: https://doi.org/10.1016/j.nuclphysb.2025.116805; Nucl. Phys. B 1011 (2025) 116805
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Package Structure

- **Root module**: `Papers/arxiv_2412_13561.lean` (re-exports all 19 modules in `namespace Papers.arxiv_2412_13561`).
- **Reusable `PaperLib` library module**: `PaperLib/Analysis/EllipticGamma/ThetaSpace.lean`, formalizing the normalized period lattice $\Gamma_\tau = \mathbb{Z} + \mathbb{Z}\tau$, the classical odd Jacobi theta series $\theta_1(z \mid \tau)$, theta spaces $\Theta_n(\chi)$, and Felder–Schorr elliptic Lagrange interpolation and dimension theorems.
- **Combinatorial & vertex-model infrastructure**:
  - `Papers/arxiv_2412_13561/Defs.lean`: multi-layer coordinate geometry (`hatI`, `coordLayer`, `leftSiteCoord`, `topSiteCoord`, `rightSiteCoord`), naive colors and Foda–Manabe labels (`IsFodaManabeLabel`, `colorOfLabel`, `fodaManabeSet`, `inducedSet`, `elemI`, `elemTildeI`), merged layer variables (`mergedVarFin`, `mergedVar`), color counts (`colorCount`), and shifted dynamical weights (`shiftedLambda`, `shiftedLambdaOfColor`).
  - `Papers/arxiv_2412_13561/TransferMatrix.lean`: ice-rule vertex matrices (`IsIceVertex`), column/row/grid contraction operators (`singleCol`, `layerGrid`, `singleRow`, `layerGridRow`), row–column equivalence (`layerGrid_eq_layerGridRow`), dynamical shift conservation, freezing lemmas, and rank restriction (`restrictR`).
  - `Papers/arxiv_2412_13561/MultiLayerPsi.lean`: general multi-layer partition function (`lowerLayersWeight`, `multiLayerPsiColor`, `multiLayerPsi`) and structural hook-freezing / Case B identities.
  - `Papers/arxiv_2412_13561/LabelTransitions.lean`: Foda–Manabe label transformations under Case A (`caseALabel`), Case B (`caseBLabel`), Initial Condition (`initCondLabel`), empty top layer (`topZeroLabel`), and zero boundary offsets ($L_q^{\mathrm{I}} = L_q^{\mathrm{II}} = 0$).
  - `Papers/arxiv_2412_13561/LayerRecursions.lean`: unified Case A, Case B, Initial Condition, and $L_{\mathrm{top}} = 0$ recursion theorems for `multiLayerPsi` of any `IsIceVertex` $R$-matrix.
  - `Papers/arxiv_2412_13561/TrainSymmetry.lean`: dynamical Yang–Baxter train-argument symmetry (`SatisfiesDYBEAt`, `layerGrid_twoRow_push`, `layerGrid_twoCol_push`, `multiLayerPsi_perm_top`).
- **Rational, trigonometric, and elliptic specializations**:
  - `Papers/arxiv_2412_13561/RationalRMatrix.lean`, `Rational.lean`, `RationalWeight.lean`: Yangian $Y(\mathfrak{gl}_{M+1})$ $R$-matrix (`rationalR`), YBE (`rationalR_ybe`), partition function (`psiRat`), Proposition 2.1 (`eq_of_korepin_rat`), Definition 2.2 (`W_rat`), Theorem 2.3 (`psiRat_eq_W_rat`), and Propositions 2.4–2.6.
  - `Papers/arxiv_2412_13561/TrigonometricRMatrix.lean`, `Trigonometric.lean`, `TrigonometricWeight.lean`: stochastic $U_q(\widehat{\mathfrak{sl}}_{M+1})$ $R$-matrix (`trigR`), YBE (`trigR_ybe`), partition function (`psiTrig`), Proposition 2.7 (`eq_of_korepin_trig`), Definition 2.8 (`W_trig`), and Theorem 2.9 (`psiTrig_eq_W_trig`).
  - `Papers/arxiv_2412_13561/EllipticRMatrix.lean`, `EllipticWeight.lean`, `Elliptic.lean`, `EllipticMultisymmetricDefs.lean`, `EllipticMultisymmetric.lean`: dynamical $E_{\tau,\gamma}(\mathfrak{gl}_{M+1})$ $R$-matrix (`ellipticR`), dYBE (`ellipticR_dybe`), Proposition 3.1 (`felder_schorr_uniqueness`), elliptic partition function (`psiEll`), Proposition 3.2 (`eq_of_korepin_ell`), Definition 3.3 (`W_ell`), and Theorem 3.4 (`psiEll_eq_W_ell`).
- **Section 4 special cases & formalization notes verification**:
  - `Papers/arxiv_2412_13561/SpecialCases.lean`: zero-offset elliptic weight function (`psiEllZeroOffsets`, `W_ellZeroOffsets`), normalized weight function (`psiEllNorm`), equivalence with Konno's elliptic weight functions (`konnoW`, `konnoWNorm`, `konnoW_mul_denom_eq_konnoWNorm`, `konnoWNormRev_eq_psiEllNorm`), and equivalence with Rimányi–Tarasov–Varchenko's multiplicative elliptic weight functions (`rtvW_ellNorm`, `psiEllNorm_eq_mul_rtvW_ellNorm`).
  - `Papers/arxiv_2412_13561/ErrataCounterexamples.lean`: explicit counterexamples and positive witnesses for the formalization notes documented in `## Formalization Notes`.

## Statement-by-Statement Fidelity Table

| Paper Label / Ref | TeX Location | Informal Statement / Formula | Lean 4 Declaration | Module | Fidelity | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| §2.1 eq. (1) | `IKhigherrank-arxiv.tex:207–210` | Rational $Y(\mathfrak{gl}_{M+1})$ $R$-matrix $R(x,y)$ | `rationalR`, `rationalR_eq_sum_kronecker` | `RationalRMatrix` | Faithful | Universe-polymorphic over any `[CommRing K]` |
| §2.1 eq. (2) | `IKhigherrank-arxiv.tex:241–245` | Rational Yang–Baxter equation on $V_1 \otimes V_2 \otimes V_3$ | `rationalR_ybe`, `satisfiesDYBE_rationalR` | `RationalRMatrix` | Faithful | Proved via Kronecker product & matrix entry algebra |
| §2.2 eqs. (3)–(4) | `IKhigherrank-arxiv.tex:331–422` | Coordinate sets $\widehat{\bm{I}}^{(j)}, \bm{I}^{(j)}, \widetilde{\bm{I}}^{(j)}$ and rational partition function $\psi$ | `hatI`, `IsFodaManabeLabel`, `inducedSet`, `psiRat` | `Defs`, `RationalRMatrix` | Faithful | Bijection between naive colors and Foda–Manabe labels proved (`fodaManabeSet_colorOfLabel`) |
| Proposition 2.1 (eqs. (5)–(7)) | `IKhigherrank-arxiv.tex:439–507` | Nested Korepin characterization of $\psi_{\mathrm{rat}}$ (degree bound, $\bm{x}^{(M)}$-symmetry, Case A, Case B, initial condition, uniqueness) | `psiRat_natDegree_le`, `psiRat_perm_top`, `psiRat_caseA_succ`, `psiRat_caseB`, `psiRat_initCond`, `eq_of_korepin_rat` | `RationalRMatrix`, `Rational` | Faithful | Complete Lagrange interpolation uniqueness (`eq_of_korepin_rat`) |
| Definition 2.2 (eq. (8)) | `IKhigherrank-arxiv.tex:626–669` | Extended rational weight function $W_{\mathrm{rat}}$ | `W_rat`, `W_rat_def`, `mergedVar` | `RationalRMatrix`, `Defs` | Repaired (Note 1) | Removes double-subtracted $L_1^{\mathrm{I}}+\cdots+L_{p-1}^{\mathrm{I}}$ on local $\widetilde{I}_a^{(p)}$ (`## Formalization Notes` §1) |
| Theorem 2.3 (eq. (9)) | `IKhigherrank-arxiv.tex:672–684` | Identity $\psi_{\mathrm{rat}} = W_{\mathrm{rat}}$ | `psiRat_eq_W_rat` | `RationalWeight` | Faithful | Proved by lexicographic induction on $(M, L_M)$ |
| Proposition 2.4 (eq. (10)) | `IKhigherrank-arxiv.tex:692–716` | Case A recursion for $W_{\mathrm{rat}}$ ($i_{L^{\mathrm{I}}} \neq M+1$) | `W_rat_caseA_succ`, `W_rat_caseA_zero` | `RationalWeight` | Faithful | Covers both $M \ge 2$ and $M = 1$ |
| Proposition 2.5 (eq. (12)) | `IKhigherrank-arxiv.tex:878–901` | Case B recursion for $W_{\mathrm{rat}}$ ($i_{L^{\mathrm{I}}} = M+1$) | `W_rat_caseB` | `RationalWeight` | Faithful | Matches eq. (12) |
| Proposition 2.6 | `IKhigherrank-arxiv.tex:935–955` | Initial condition ($k_M = 1$, $i_{L^{\mathrm{I}}} \neq M+1$) for $W_{\mathrm{rat}}$ | `W_rat_initCond`, `W_rat_zero_initCond` | `RationalWeight` | Faithful | Also includes $L_M = 0$ boundary `W_rat_topZero` |
| §2.5 eqs. (13)–(15) | `IKhigherrank-arxiv.tex:1028–1048` | Trigonometric $U_q(\widehat{\mathfrak{sl}}_{M+1})$ partition function $\psi_{\mathrm{trig}}$, $R$-matrix, and YBE | `trigR`, `trigR_ybe`, `psiTrig` | `TrigonometricRMatrix` | Faithful | Over any `[CommRing K]` / `[Field K]` |
| Proposition 2.7 (eqs. (16)–(18)) | `IKhigherrank-arxiv.tex:1073–1143` | Nested Korepin characterization of $\psi_{\mathrm{trig}}$ | `psiTrig_natDegree_le`, `psiTrig_perm_top`, `psiTrig_caseA_succ`, `psiTrig_caseB`, `psiTrig_initCond`, `eq_of_korepin_trig` | `TrigonometricRMatrix`, `Trigonometric` | Faithful | Complete uniqueness proof (`eq_of_korepin_trig`) |
| Definition 2.8 (eq. (19)) | `IKhigherrank-arxiv.tex:1150–1191` | Extended trigonometric weight function $W_{\mathrm{trig}}$ | `W_trig`, `W_trig_def` | `TrigonometricRMatrix` | Repaired (Note 1) | Removes double-subtracted offset on local $\widetilde{I}_a^{(p)}$ (`## Formalization Notes` §1) |
| Theorem 2.9 (eq. (20)) | `IKhigherrank-arxiv.tex:1197–1209` | Identity $\psi_{\mathrm{trig}} = W_{\mathrm{trig}}$ | `psiTrig_eq_W_trig` | `TrigonometricWeight` | Faithful | Proved via Korepin uniqueness (`eq_of_korepin_trig`) |
| §3 eqs. (21)–(22) | `IKhigherrank-arxiv.tex:1223–1230` | Odd theta function $[z]$ and quasi-periodicities | `EllipticGamma.jacobiOddSeries`, `ellipticTheta`, `ellipticTheta_add_tau` | `ThetaSpace`, `EllipticRMatrix` | Repaired (Note 2) | Includes leading minus sign in $[z+\tau] = -e^{-2\pi i z - \pi i \tau}[z]$ (`## Formalization Notes` §2) |
| Proposition 3.1 | `IKhigherrank-arxiv.tex:1244–1250` | Felder–Schorr elliptic Lagrange interpolation uniqueness in $\Theta_n(\chi)$ | `EllipticGamma.eq_of_mem_thetaSpace_of_eval_eq`, `felder_schorr_uniqueness` | `ThetaSpace`, `EllipticRMatrix` | Repaired (Note 2) | Uses $\chi(\tau) = (-1)^n e^{2\pi i \alpha}$ (`## Formalization Notes` §2) |
| §3 eqs. (23)–(29) | `IKhigherrank-arxiv.tex:1263–1360` | Dynamical $R$-matrix $R(z,w,\lambda)$, $\alpha/\beta$, dYBE (eq. (25)), elliptic partition function $\psi_{\mathrm{ell}}$ (eq. (27)), $\lambda^{[p]}$ (eq. (28)), $C^{(p)}(k,l)$ (eq. (29)) | `ellipticR`, `ellipticR_dybe`, `psiEll`, `shiftedLambdaOfColor`, `colorCount` | `EllipticRMatrix`, `EllipticWeight`, `Defs` | Repaired (Note 3) | Unshifted middle factor on dYBE RHS (`## Formalization Notes` §3) |
| Proposition 3.2 | `IKhigherrank-arxiv.tex:1374–1474` | Nested Korepin characterization of $\psi_{\mathrm{ell}}$ (incl. Case A eq. (31) and Case B eq. (32)) | `psiEll_mem_thetaSpace`, `psiEll_perm_top`, `psiEll_caseA_succ`, `psiEll_caseB`, `psiEll_initCond`, `eq_of_korepin_ell` | `EllipticWeight`, `Elliptic` | Repaired (Note 4) | Increments $L_{M-1}^{\mathrm{II}} \mapsto L_{M-1}^{\mathrm{II}} + 1$ in Case A, eq. (31) (`## Formalization Notes` §4) |
| Definition 3.3 (eq. (35)) | `IKhigherrank-arxiv.tex:1574–1629` | Extended elliptic weight function $W_{\mathrm{ell}}$ | `W_ell`, `W_ell_def` | `EllipticMultisymmetricDefs` | Repaired (Note 1) | Removes double-subtracted offset on local $\widetilde{I}_a^{(p)}$ (`## Formalization Notes` §1) |
| Theorem 3.4 (eq. (36)) | `IKhigherrank-arxiv.tex:1633–1644` | Identity $\psi_{\mathrm{ell}} = W_{\mathrm{ell}}$ | `psiEll_eq_W_ell` | `EllipticMultisymmetric` | Faithful | Proved via `eq_of_korepin_ell` and hook-freezing recursions |
| §4 eqs. (37)–(38) | `IKhigherrank-arxiv.tex:1690–1755` | Specialization to $L_q^{\mathrm{I}} = L_q^{\mathrm{II}} = 0$ and normalized elliptic weight function $\psi^{\mathrm{norm}}$ | `psiEllZeroOffsets`, `W_ellZeroOffsets`, `psiEllNorm`, `psiEllZeroOffsets_eq_norm`, `specialCases_nonvacuity` | `SpecialCases` | Repaired (Note 5) | Uses true index $\widetilde{I}_a^{(p)}$ in middle factor (`## Formalization Notes` §5) |
| §4 (Konno equivalence) | `IKhigherrank-arxiv.tex:1771–1940` | Equivalence with Konno's elliptic weight functions $\widetilde{W}_I, \widetilde{W}_I^{\mathrm{norm}}$ | `konnoW`, `konnoWNorm`, `konnoW_mul_denom_eq_konnoWNorm`, `konnoWNorm_eq_konnoWNormRev`, `konnoWNormRev_eq_psiEllNorm` | `SpecialCases` | Faithful | Full proof of normalization and label-reversal equivalence |
| §4 (RTV equivalence) | `IKhigherrank-arxiv.tex:1951–2014` | Equivalence with Rimányi–Tarasov–Varchenko multiplicative elliptic weight functions $W_I^{\mathrm{ell,norm}}$ | `rtvTheta`, `rtvW_ellNorm`, `psiEllNorm_eq_mul_rtvW_ellNorm` | `SpecialCases` | Faithful | Exact multiplicative prefactor (`c ≠ 0` depending only on `τ`) and theta-function bridge |
