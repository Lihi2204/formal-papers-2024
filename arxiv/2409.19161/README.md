# Toda Field Theories and Calogero Models Associated to Infinite Weyl Groups (`arXiv:2409.19161v1`)

Lean 4 formalization of Andreas Fring, *Toda field theories and Calogero models associated to infinite Weyl groups* (`arXiv:2409.19161v1`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axioms.

## Source & Attribution

- **Title**: *Toda field theories and Calogero models associated to infinite Weyl groups*
- **Author(s)**: Andreas Fring
- **Copyright**: Copyright © 2024 Andreas Fring (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19161 (`arXiv:2409.19161v1`); DOI: https://doi.org/10.1088/1742-6596/2912/1/012021; Journal of Physics: Conference Series. Vol. 2912, 012021 IOP Publishing, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all formalizable mathematical definitions, algebraic and analytic identities, Dynkin diagram classifications and decompositions, spectral/integrability results, and Calogero potential evaluations across Sections 1–4 of `AFringProceeding.tex` (including both embedded spectral figures `masses.png` and `eigenv.png` and all inline LaTeX Dynkin diagrams). Section 5 (*Conclusions and many open questions*) consists solely of expository discussion of open research problems and future directions.

Three statement discrepancies in `arXiv:2409.19161v1`—the $j = 1$ boundary value of the closed-form negative fundamental weight formula, the sign convention of $\hat{J}_3$ in the Lorentzian $\mathfrak{so}(2,1)$ principal subalgebra brackets, and the reversed Weyl composition order in two terms of the 9-orbit affine Calogero sum—are formally refuted under standard Lean axioms and repaired with full downstream proofs; see [Formalization Notes](#formalization-notes).

## Formalization & Notation Notes

Minor typographical conventions clarified during formalization (not mathematical errata):
- In Eq. (6) (Section 2), the ellipsis between $\alpha_0 = k_1 - \theta$ and $\alpha_{-j} = k_{j-1} - (k_j + \bar{k}_j)$ ($j \ge 2$) includes $\alpha_{-1} = -(k_1 + \bar{k}_1)$, matching the explicit $A_2^{(2)}$ roots in Section 4 and the $E_{10}/E_{11}$ diagrams.
- In the $D_{25}^{(2)}$ LaTeX picture (Section 2), the two horizontal edges linking the zero node $-\ell$ (`D_9 = 0`) to $\gamma_{-1}$ and $\beta_1$ are visually omitted from the picture environment; `d25TwoCartan` implements the exact algebraic $D_{25}^{(2)}$ Cartan matrix matching $D_{25}^{(2)} = E_7^{(1)} \diamond L \diamond D_{18}$.
- In Eq. (21) (Section 4), the parameter list $p, q, q, m, n \in \mathbb{Z}$ stands for $(p, q, l, m, n) \in \mathbb{Z}^5$ matching the root expansion immediately preceding it.

## Module Map

### Paper Modules (`Papers/arxiv_2409_19161/`)

* [`Papers/arxiv_2409_19161.lean`](Papers/arxiv_2409_19161/): Top-level umbrella module re-exporting all six formalization modules inside `Papers.arxiv_2409_19161`.
* [`Defs.lean`](Papers/arxiv_2409_19161/Defs.lean): Euclidean and Lorentzian bilinear forms (`eucDot`, `lorentzDot`, Eq. (5)), null basis pairs (`nullK`, `nullKBar`), `n`-extended root systems (`ExtendedRootDatum`, `ExtRootIdx`, `extRoot`, `extCartanMatrix`, Eq. (6)), Weyl reflections and Coxeter elements (`weylRefl`, `extWeylRefl`, `coxeterElem`, Eq. (17)), and concrete realizations `a2RootDatum` ($A_2 \subset \mathbb{R}^3$) and `e8RootDatum` ($E_8 \subset \mathbb{R}^8$).
* [`LorentzianRoots.lean`](Papers/arxiv_2409_19161/LorentzianRoots.lean): Repaired `n`-extended fundamental weights (`extWeight`, Eqs. (8)–(9)), duality (`lorentzDot_extWeight_extRoot`), inverse-Cartan expansion (`extWeight_eq_sum_extRoot`, `extWeight_gram_mul_cartan`), Weyl vector (`extWeylVec_eq`, Eq. (11)), Freudenthal--de Vries strange formula (`extWeylVec_dot_self`, Eq. (13), and `n = -1` specialization), concrete evaluations for $A_2^{(2)}$, $E_{10}$, $E_{11}$, and Erratum 1 (`erratum_eq162_at_one_fails`).
* [`DynkinDecompositions.lean`](Papers/arxiv_2409_19161/DynkinDecompositions.lean): Chevalley--Serre relations (`serre_relations_of_isSerreSystem`), hyperbolic vs. Lorentzian diagram definitions (`IsHyperbolicDiagram`, `IsLorentzianDiagram`) with full verification for $E_{10}$ and $E_{11}$, principal $\mathfrak{so}(3)$ and $\mathfrak{so}(1,2)$ subalgebra criteria (`so3_principal_of_generalizedCartan`, `so12_principal_of_generalizedCartan`), Erratum 2 (`erratum_eq194_sign_mismatch`) and repair (`lorentzianHyperbolicA1_repaired`), $\rho^2 < 0$ necessity (`extWeylVec_dot_self_lt_zero_of_dVec_neg`, `e10_necessity_witness`, `e11_necessity_witness`), and the $D_k = 0$ decompositions `d25Two_decomposition` ($D_{25}^{(2)} = E_7^{(1)} \diamond L \diamond D_{18}$) and `a24Ten_decomposition` ($A_{24}^{(10)} = E_6^{(3)} \diamond L \diamond A_4 \diamond L^2 \diamond A_{18}$).
* [`LorentzianToda.lean`](Papers/arxiv_2409_19161/LorentzianToda.lean): Toda Lagrangian (`todaLagrangian`, Eq. (1)) and equilibrium criteria, alternating massless $\mathring{\mathbf{g}}_{1-2n}$ and massive $\mathring{\mathbf{g}}_{-2n}$ series with exact Cartan/Gram entries matching all solid, dotted, circle, and bullet Dynkin links, $E_8$ integrability spectrum `integrabilityMatE8_charpoly` and all-$n$ ($n \ge 1$) non-integrability (`integrabilityMatE8Ext_trace_lt_zero`, `integrabilityMatE8Ext_not_pos_int_spectrum`, `eigenv.png`), and positive-definite mass Hessians `massMatrixE8_posDef`, exact trace `60 + 4n`, and $H_4$ golden-ratio doublet pairing (`massMatrixE8_zero_charpoly_doublets`, `h4Quartic_exists_four_positive_doublets`, `masses.png`).
* [`CalogeroDiophantine.lean`](Papers/arxiv_2409_19161/CalogeroDiophantine.lean): Calogero Hamiltonian and Coxeter-orbit equivalence (`calogeroHamiltonian_eq_orbitSum_succ`, Eq. (2)) with explicit $A_2$ specialization (`a2CalogeroHamiltonian_eq_orbitSum`), 7D realization and $5 \times 5$ Cartan matrix of $A_2^{(2)}$, root-length Diophantine equation `a22Diophantine` (Eq. (22)) and its five Weyl symmetries (Eqs. (23)–(24)), closed-form integer powers of $\sigma_a = \sigma_0 \sigma_1 \sigma_2$ (`sigmaAffPow_apply`, Eq. (26)), and complete classification of affine $A_2^{(0)}$ Diophantine solutions (`affineDiophantine_iff`).
* [`CalogeroPotential.lean`](Papers/arxiv_2409_19161/CalogeroPotential.lean): Exact evaluation of $V_2(q)$ via parity splitting (`calogeroV2_eq`, Eq. (29), `AFringProceeding.tex:545-548`), nine-term trigonometric closed form `closedFormPotential9` (Eq. (31), `AFringProceeding.tex:564`), complete verification of the affine Weyl swap table (Eq. (33), `AFringProceeding.tex:573-580`) and `closedFormPotential9_affineWeyl`, Erratum 3 (`literalPotential9_eq`, `erratum_eq560_fails`), repaired 9-orbit bijection `affineRootOrbitEquiv` equating the full affine root sum to Eq. (31) (`affineRootTsum_eq_closedForm`), and the $q_5 \to \pm \infty$ recovery of the $A_2$-Calogero potential (`tendsto_closedFormPotential9_atTop`, `tendsto_closedFormPotential9_atBot`, Eq. (34), `AFringProceeding.tex:584`).

### Reusable Library Modules (`PaperLib/`)

* [`PaperLib/Analysis/SpecialFunctions/CotangentSeriesExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/CotangentSeries.lean): Unconditional summability and Mittag-Leffler inverse-square series identities $\sum_{k \in \mathbb{Z}} (z + k)^{-2} = \pi^2 / \sin^2(\pi z)$ over $\mathbb{C} \setminus \mathbb{Z}$ and $\mathbb{R} \setminus \mathbb{Z}$, rescaled progression series $\sum_{k \in \mathbb{Z}} (a + b k)^{-2}$, and asymptotic limits as $|b| \to \infty$.
* [`PaperLib/Algebra/Lie/PrincipalSubalgebra.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Lie/PrincipalSubalgebra.lean): Compact $\mathfrak{sl}_2$ ($\mathfrak{so}(3)$) and Lorentzian $\mathfrak{so}(1,2)$ principal subalgebras of Chevalley--Serre systems (`TauCeti.IsSerreSystem`), necessity converses, Cartan $D$-vector identities and $D_k = 0$ submatrix splitting, $R$-linear independence of `TauCeti.serreH` for arbitrary generalized Cartan matrices via a Verma word-module quotient, and concrete $A_2$ and $HA_1^{(1)}$ witnesses.

## Formalization Notes

The following mathematical statement discrepancies were identified while formalizing Andreas Fring, *Toda field theories and Calogero models associated to infinite Weyl groups*, `arXiv:2409.19161v1` (`AFringProceeding.tex`). Each entry is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and repaired so that all downstream results in the paper hold cleanly.

### 1. Negative Fundamental Weight Formula at $j = 1$ (Section 2, Eq. (10), `AFringProceeding.tex:160-163`)

- **Source statement**: Following Eq. (9), the closed-form formula for the negative-index fundamental weights (Eq. (10)) is stated for $j = 1, \dots, n$ as
  $$\lambda_{-j}^{(n)} = \frac{1-j}{n}\sum_{i=2}^n \bigl[k_i + (1-i)\bar{k}_i\bigr] + \sum_{i=2}^{j-1}\bigl[k_i + (1-i)\bar{k}_i\bigr] + (1-j)\sum_{i=j}^n \bar{k}_i.$$
- **Discrepancy**: Evaluating this expression literally at $j = 1$ makes both factors $(1 - j)$ vanish and the middle sum empty, giving $\lambda_{-1}^{(n)} = 0$, which violates the defining duality $\lambda_{-1}^{(n)} \cdot \alpha_{-1}^{(n)} = 1$ (it evaluates to $0 \neq 1$).
- **Counterexample**: `Papers.arxiv_2409_19161.erratum_eq162_at_one_fails` proves for every `ExtendedRootDatum` and every $n \ge 1$ that `paperNaiveExtWeightNegOne D n = 0` and `lorentzDot ℓ n (paperNaiveExtWeightNegOne D n) (extRoot D n (.lorentz 0)) = 0 ≠ 1`.
- **Repair**: Setting $\lambda_{-1}^{(n)} = -k_1$ while keeping the closed formula verbatim for $j = 2, \dots, n$ (`Papers.arxiv_2409_19161.extWeight`) restores full duality $\lambda_i^{(n)} \cdot \alpha_k^{(n)} = \delta_{ik}$ for all indices (`lorentzDot_extWeight_extRoot`), the Weyl vector expansion Eq. (11) (`extWeylVec_eq`), and the extended Freudenthal--de Vries strange formula Eq. (13) (`extWeylVec_dot_self`).

### 2. Sign Convention in the Lorentzian $\mathfrak{so}(2,1)$ Principal Subalgebra (Section 2, Eq. (16), `AFringProceeding.tex:187-194`)

- **Source statement**: The Lorentzian principal $\mathfrak{so}(2,1)$ ($\mathfrak{so}(1,2)$) subalgebra generators are defined as
  $$\hat{J}_3 = -\sum_{i=1}^r \hat{D}_i H_i, \qquad \hat{J}_+ = \sum_{i=1}^r p_i E_i, \qquad \hat{J}_- = \sum_{i=1}^r q_i F_i, \qquad p_i q_i = |p_i|^2 = -\hat{D}_i,$$
  and simultaneously claimed to satisfy
  $$[\hat{J}_+, \hat{J}_-] = -\hat{J}_3, \qquad [\hat{J}_3, \hat{J}_\pm] = \pm \hat{J}_\pm.$$
- **Discrepancy**: Substituting $\hat{J}_3 = -\sum_{i=1}^r \hat{D}_i H_i$ and $p_i q_i = -\hat{D}_i$ with $\hat{D} K = \mathbf{1}$ yields all three brackets with the opposite signs:
  $$[\hat{J}_+, \hat{J}_-] = \sum_{i=1}^r p_i q_i H_i = -\sum_{i=1}^r \hat{D}_i H_i = +\hat{J}_3, \qquad [\hat{J}_3, \hat{J}_+] = -\hat{J}_+, \qquad [\hat{J}_3, \hat{J}_-] = +\hat{J}_-.$$
- **Counterexample**: `Papers.arxiv_2409_19161.erratum_eq194_sign_mismatch` proves on the concrete hyperbolic Serre-presented algebra `Matrix.ToLieAlgebra ℝ Matrix.lorentzianHyperbolicA1` (with `D = (-9/2, -5, -2)`) that the literal definition `Jhat3 = -principalH D H` satisfies `[Ĵ₊, Ĵ₋] = +Ĵ₃ ≠ -Ĵ₃`, `[Ĵ₃, Ĵ₊] = -Ĵ₊ ≠ +Ĵ₊`, and `[Ĵ₃, Ĵ₋] = +Ĵ₋ ≠ -Ĵ₋`. The general sign flip is also proved in `LieAlgebra.lorentzianPrincipal_brackets_neg`.
- **Repair**: Taking $\hat{J}_3 = +\sum_{i=1}^r \hat{D}_i H_i$ (as in Nicolai--Olive 2001) while keeping $\hat{J}_+ = \sum p_i E_i$, $\hat{J}_- = \sum q_i F_i$, and $p_i q_i = -\hat{D}_i$ restores $[\hat{J}_+, \hat{J}_-] = -\hat{J}_3$ and $[\hat{J}_3, \hat{J}_\pm] = \pm \hat{J}_\pm$ (`lorentzianHyperbolicA1_repaired`, `so12_principal_of_generalizedCartan`, `LieAlgebra.lorentzianPrincipal_brackets`, and `LieAlgebra.isSl2Triple_of_lorentzianPrincipal`).

### 3. Reversed Composition Order in Two Terms of the 9-Orbit Affine Calogero Sum (Section 4, Eq. (30), `AFringProceeding.tex:552-560`)

- **Source statement**: Eq. (30) writes the nine-term affine orbit expansion of $V(q)$ using $\sigma_2 \sigma_0(q)$ in the seventh term (`AFringProceeding.tex:558`) and $\sigma_2 \sigma_1(q)$ in the eighth term (`AFringProceeding.tex:559`), and denotes the affine Coxeter element $\sigma_a$ by $\sigma$.
- **Discrepancy**: With $\sigma_a$ in place of $\sigma$, evaluating the literal nine-term expression with $\sigma_2 \sigma_0(q)$ and $\sigma_2 \sigma_1(q)$ yields
  $$\frac{\pi^2 g}{9 q_5^2}\bigl(3 V_{13} + 2 V_{23} + 4 V_{125}^+ + 2 V_{125}^- + V_{135}^+ + 2 V_{135}^- + V_{235}^+ + 3 V_{235}^-\bigr)$$
  (`Papers.arxiv_2409_19161.literalPotential9_eq`), which omits $V_{12}$ entirely, fails to equal the closed form in Eq. (31) (`AFringProceeding.tex:564`), and is not invariant under $\sigma_2$.
- **Counterexample**: `Papers.arxiv_2409_19161.erratum_eq560_fails` proves on the explicit regular configuration $q_0 = (1/2, 1/4, 0, 0, 1, 0, 0)$ (verified in `erratum_eq560_q0_regular` to satisfy $q_5 \neq 0$ and avoid every affine real-root hyperplane $\alpha \cdot q_0 = 0$) at $g = 1$ that `literalPotential9 1 erratum_eq560_q0 ≠ closedFormPotential9 1 erratum_eq560_q0` and `literalPotential9 1 (σ₂ q₀) ≠ literalPotential9 1 q₀`.
- **Repair**: Reversing the composition order on the seventh and eighth terms to $\sigma_0 \sigma_2(q)$ and $\sigma_1 \sigma_2(q)$ (`Papers.arxiv_2409_19161.repairedWeylOps`, `repairedPotential9`) yields a bijection between `Fin 9 × ℤ` and the affine real roots (`affineRootOrbitEquiv`), equals the full affine real-root sum (`affineRootTsum_eq_repairedPotential9`), evaluates exactly to the closed-form potential Eq. (31) (`repairedPotential9_eq_closedForm`, `affineRootTsum_eq_closedForm`), and is invariant under the entire affine Weyl group (`closedFormPotential9_affineWeyl`).
