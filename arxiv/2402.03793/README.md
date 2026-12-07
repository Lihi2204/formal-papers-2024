# Quantum Heisenberg Enveloping Algebras at Roots of Unity (`arXiv:2402.03793v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sanu Bera, Sugata Mandal, and Soumendu Nandy, *Quantum Heisenberg Enveloping Algebras at roots of unity* (`arXiv:2402.03793v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum Heisenberg Enveloping Algebra*
- **Author(s)**: Sanu Bera, Sugata Mandal, Soumendu Nandy
- **Copyright**: Copyright © 2024 Sanu Bera, Sugata Mandal, Soumendu Nandy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03793 (`arXiv:2402.03793`); arXiv math.RT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalized theorem, lemma, proposition, and corollary in `Papers/arxiv_2402_03793/` (Sections 2–9 of `arXiv:2402.03793v1`) is proved under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero open-conjecture hypotheses.
- Three statement discrepancies in the source preprint (Theorem 4.1, Proposition 7.2, and an auxiliary annihilator remark in Section 9, Case 2) are witnessed by formalized counterexamples and proved in sharp repaired form; see [Formalization Notes](#formalization-notes).
- Reusable Polynomial Identity ring foundations promoted to shared modules (`PaperLib/Algebra/PolynomialIdentity/{MinimalDegree,JacobsonPrime,Rowen,Posner}.lean`) are also proved under standard Lean axioms only.

## Module Inventory

| Module | Content (Source Sections) | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2402_03793` (`Papers/arxiv_2402_03793.lean`) | Entry module re-exporting all paper leaves | — |
| `Papers.arxiv_2402_03793.Defs` | Right Ore torsion, normal dichotomy, $\mathcal{H}_{p,q}$, iterated Ore ring, PBW basis, $z, \theta$, $[r]_{p,q}$ (Sec. 2.1–2.2) | `QuantumHeisenberg`, `qhOreExtensionAlgEquiv`, `qhPBWBasis`, `isSimpleModule_normal_dichotomy`, `qhTheta`, `pqNumber`, `qh{Z,Theta,X,Y}_pow_mem_center` |
| `Papers.arxiv_2402_03793.QuantumPlanePI` | Domain, prime ring, center, and PI equivalence for $\mathcal{O}_c(k^2)$ (Sec. 2.3, 6.1–6.2) | `quantumPlane_isDomain`, `quantumPlane_isPrimeRing`, `quantumPlane_isPI_iff` |
| `Papers.arxiv_2402_03793.QuantumPlaneMod` | PI degree and Min–Oh simple-module dimension theorem for $\mathcal{O}_c(k^2)$ (Sec. 2.3, 6.1–6.2) | `qpSimpleMod`, `quantumPlane_piDegree_eq`, `quantumPlane_isSimpleModule_finrank` |
| `Papers.arxiv_2402_03793.QuotientsAndPI` | $\mathcal{H}_{p,q}$ PI characterization, Posner's theorem, $\dim \le \mathrm{PI\text{-}deg}$, quotients $\mathcal{H}_{p,q}/\langle z\rangle$, $\mathcal{H}_{p,q}/\langle \theta\rangle$, torsion simple modules (Sec. 2.3, 6.1–6.2) | `qh_isPI_iff`, `qh_posner_theorem`, `qh_isSimpleModule_finrank_le_piDegree`, `qhQuotientZAlgEquiv`, `qhQuotientThetaAlgEquiv`, `qh_zTorsion_isSimpleModule_finrank`, `qh_thetaTorsion_isSimpleModule_finrank` |
| `Papers.arxiv_2402_03793.MaxOrder` | Cyclic subgroup $\Gamma = \langle p, q\rangle$ parameterization, $\mathrm{ord}(pq)$ formulas and maximality/non-maximality criteria (Sec. 3 Steps 2–3, Sec. 6, Sec. 8) | `existsUnique_param_of_isPrimitiveRoot_lcm`, `orderOf_mul_eq_addOrderOf_zmod`, `forall_orderOf_mul_eq_lcm_iff`, `forall_orderOf_mul_lt_lcm_iff`, `exists_roots_nondividing_maxOrder` |
| `Papers.arxiv_2402_03793.PIDegree` | Derivation erasing to $\mathcal{O}_\Lambda(k^3)$, invariant factor $h_1$, base change, $\mathrm{PI\text{-}deg}(\mathcal{H}_{p,q}) = \mathrm{lcm}(m, n)$ (Sec. 3) | `qhSecondDeriv_qhSecondTwist`, `qhLambda`, `quantumAffineSpace_qhLambda_piDegree`, `qh_piDegree_eq` |
| `Papers.arxiv_2402_03793.Center` | Expansion of $\theta^k$, $\mathbb{F}_{11}$ counterexample, repaired Theorem 4.1, Corollary 4.1(1)–(3) (Sec. 4) | `erratum_center_counterexample`, `qhCenter_eq_adjoin`, `qhCenter_eq_adjoin_gcd`, `qhCenter_eq_adjoin_of_coprime`, `qhCenterOneLeftEquivMvPolynomial`, `qhCenterOneRightEquivMvPolynomial` |
| `Papers.arxiv_2402_03793.SimpleModuleHelpers` | Cyclic `Fin d` shifts, endomorphism builders, simplicity/torsion helpers (Sec. 5, 7) | `qhRightLinearMapOfGenerators`, `isSimpleModule_of_basis_diag`, `isSimpleModule_of_cyclicNext`, `sep_pow_pair_lcm` |
| `Papers.arxiv_2402_03793.SimpleModules` | Simple modules $\mathcal{V}_1(\mu, \lambda, \gamma)$ and $\mathcal{V}_2(\mu, \lambda)$ (Sec. 5.1–5.2) | `qhV1`, `qhV1_isSimpleModule`, `qhV2`, `qhV2_isSimpleModule` |
| `Papers.arxiv_2402_03793.SimpleModuleV3` | Simple modules $\mathcal{V}_3(\lambda)$ of dimension $\mathrm{ord}(pq)$ (Sec. 5.3) | `qhV3`, `qhV3_finrank`, `qhV3_isSimpleModule` |
| `Papers.arxiv_2402_03793.Classification` | Complete simple-module classification and maximal-dimension equivalence (Sec. 6.3, Thms. 6.1–6.2, Cor. 6.1) | `qh_zTorsionFree_thetaTorsionFree_classification`, `qh_simpleModule_complete_classification`, `qh_finrank_eq_piDegree_iff_z_theta_torsionFree`, `qh_exists_zTorsion_maximal_of_dvd`, `qh_exists_thetaTorsion_maximal_of_dvd` |
| `Papers.arxiv_2402_03793.SimpleModuleIso` | Cross-family non-isomorphism, isomorphism criteria for $\mathcal{V}_1, \mathcal{V}_2, \mathcal{V}_3$, $\overline{\mathbb{F}}_5$ counterexample (Sec. 7) | `qhV1_not_iso_qhV2`, `qhV1_iso_iff`, `erratum_v2_iso_counterexample`, `qhV2_iso_iff`, `qhV3_iso_iff` |
| `Papers.arxiv_2402_03793.InverseParameter` | Inverse parameter $\mathcal{H}'_q = \mathcal{H}_{q^{-1},q}$, pos-char PI degree & simple modules, char-0 $\mathbb{k}[t]$, annihilator counterexample, Prop. 9.1 (Sec. 9) | `qhInv_piDegree_eq_of_posChar`, `qhInvV1`, `qhInvV3`, `qhInvPolyMod_isSimpleModule`, `qhInv_no_finiteDimensional_zTorsionFree_simpleModule`, `erratum_inv_poly_annihilator_counterexample`, `qhInv_isPI_iff_posChar` |

## Formalization Notes

During formalization of Sanu Bera, Sugata Mandal, and Soumendu Nandy, *Quantum Heisenberg Enveloping Algebras at roots of unity* (`arXiv:2402.03793v1`, `main.tex`), three statement discrepancies in the source text were identified, witnessed by explicit counterexamples under standard Lean axioms, and proved in sharp repaired form.

### 1. Center Generators in Theorem 4.1 (`main.tex:246-256`)

- **Source statement** (`main.tex:254-256`, using Equations `(4.2)`–`(4.3)` at `main.tex:246-252`): The paper states that $Z(\mathcal{H}_{p,q})$ is generated as a $\mathbb{k}$-algebra by $z^m, \theta^n, x^l, y^l$, and $\Omega := z^r \theta^s$, where
  $$r := \frac{s_2 k_2}{\gcd(k_1, k_2)} \bmod m, \qquad s := \frac{s_1 k_1}{\gcd(k_1, k_2)} \bmod n,$$
  asserting in `(4.3)` that every nonnegative integer solution $(a, b)$ of $p^a = q^b$ has the form $(rt + m\mathbb{Z}_{\ge 0},\, st + n\mathbb{Z}_{\ge 0})$ for some $t \in \mathbb{Z}_{\ge 0}$.
- **Discrepancy**: Once $r$ and $s$ are reduced modulo $m$ and $n$, taking nonnegative multiples $(rt, st)$ and adding multiples of $(m, n)$ does not recover $(rt \bmod m,\, st \bmod n)$ when $rt \ge m$ or $st \ge n$, because reducing $(rt, st)$ modulo $(m, n)$ subtracts different multiples of $m$ and $n$ rather than adding positive multiples.
- **Formalized counterexample**: `Papers.arxiv_2402_03793.erratum_center_counterexample` (`Papers/arxiv_2402_03793/Center.lean`) over $\mathbb{F}_{11}$ (`ZMod 11`) with $p = 3$, $q = 9$ ($m = n = l = 5$, $pq \ne 1$, $p^2 = q^1$, so $(r, s) = (2, 1)$ gives $\Omega = z^2 \theta$). The element $z \theta^3$ (corresponding to $t = 3$, $(6 \bmod 5, 3 \bmod 5) = (1, 3)$) lies in $Z(\mathcal{H}_{3,9})$, yet $z \theta^3 \notin \mathbb{F}_{11}[z^5, \theta^5, x^5, y^5, z^2\theta]$.
- **Repaired formalization**:
  - `Papers.arxiv_2402_03793.qhCenter_eq_adjoin` proves that $Z(\mathcal{H}_{p,q})$ is generated over $k$ by $z^m, \theta^n, x^l, y^l$ together with $\{ z^a \theta^b \mid a < m,\, b < n,\, p^a = q^b \}$.
  - `Papers.arxiv_2402_03793.qhCenter_eq_adjoin_gcd` gives the equivalent cyclic form indexed by $t < \gcd(m, n)$ using $z^{(r t) \bmod m} \theta^{(s t) \bmod n}$.
  - All parts of Corollary 4.1 (`qhCenter_eq_adjoin_of_coprime`, `qhCenter_one_left_eq_adjoin_three`, `qhCenterOneLeftEquivMvPolynomial`, `qhCenter_one_right_eq_adjoin_three`, `qhCenterOneRightEquivMvPolynomial`) follow from the repaired theorem.

### 2. Isomorphism Criterion for $\mathcal{V}_2(\mu, \lambda)$ in Proposition 7.2 (`main.tex:447-449`)

- **Source statement** (`main.tex:447-449`, Proposition 7.2): Proposition 7.2 asserts that for $(\mu, \lambda), (\mu', \lambda') \in (\mathbb{k}^*)^2$,
  $$\mathcal{V}_2(\mu, \lambda) \cong \mathcal{V}_2(\mu', \lambda') \iff \mu^l = (\mu')^l \text{ and } \lambda = \lambda'.$$
- **Discrepancy**: In the proof (`main.tex:451`), the condition $\phi(v_0 x) = \phi(v_0)x$ yields $0 = \xi v_k x = \xi (\mu')^{-1} \lambda' [k]_{p,q} v_{k-1}$ (for $k > 0$), which vanishes whenever $[k]_{p,q} = 0$, i.e., whenever $(pq)^k = 1$, not only when $k = 0$. When $\mathrm{ord}(pq) < l = \mathrm{lcm}(m, n)$, nonzero shifts $0 < k < l$ with $(pq)^k = 1$ induce nontrivial isomorphisms whenever $\lambda = q^k \lambda'$.
- **Formalized counterexample**: `Papers.arxiv_2402_03793.erratum_v2_iso_counterexample` (`Papers/arxiv_2402_03793/SimpleModuleIso.lean`) over $\overline{\mathbb{F}}_5$ (`AlgebraicClosure (ZMod 5)`) with $p = q = 2$ ($m = n = l = 4$, $pq = 4 \ne 1$, $\mathrm{ord}(pq) = 2 < 4$), showing $\mathcal{V}_2(1, -1) \cong \mathcal{V}_2(1, 1)$ even though $-1 \ne 1$.
- **Repaired formalization**:
  - `Papers.arxiv_2402_03793.qhV2_iso_iff` proves the sharp criterion: $\mathcal{V}_2(\mu, \lambda) \cong \mathcal{V}_2(\mu', \lambda')$ if and only if $\mu^l = (\mu')^l$ and there exists $j < l$ with $(pq)^j = 1$ and $\lambda = q^j \lambda'$.
  - `Papers.arxiv_2402_03793.qhV2_iso_iff_of_orderOf_eq_lcm` recovers the paper's exact condition $\mu^l = (\mu')^l \land \lambda = \lambda'$ under the additional assumption $\mathrm{ord}(pq) = \mathrm{lcm}(m, n)$.

### 3. Annihilator of $\mathbb{k}[t]$ in Section 9, Case 2 (`main.tex:549`)

- **Source statement** (`main.tex:549`): Under Section 9's standing assumption that $q$ is a primitive $n$-th root of unity (`main.tex:538`) and $\mathrm{ch}(\mathbb{k}) = 0$, Case 2 asserts that the annihilator of the simple $\mathcal{H}'_q$-module $\mathbb{k}[t]$ in $\mathcal{H}'_q$ is $(0)$ by citing Gaddis's Proposition 4.1 (that every nonzero prime ideal contains $z$).
- **Discrepancy**: Gaddis's Proposition 4.1 requires $q$ not to be a root of unity. When $q$ is a primitive $n$-th root of unity, $z^n$ is central in $\mathcal{H}'_q$ and acts on $\mathbb{k}[t]$ as multiplication by the scalar $\lambda^n$, so $z^n - \lambda^n \ne 0$ annihilates $\mathbb{k}[t]$.
- **Formalized counterexample**: `Papers.arxiv_2402_03793.erratum_inv_poly_annihilator_counterexample` (`Papers/arxiv_2402_03793/InverseParameter.lean`) over $\overline{\mathbb{Q}}$ (`AlgebraicClosure ℚ`) with $q = -1$ ($n = 2$), $\lambda = 1$, proving $z^2 - 1 \ne 0$ and $(z^2 - 1)$ annihilates `qhInvPolyMod (AlgebraicClosure ℚ) (-1) 1`.
- **Repaired formalization**:
  - `Papers.arxiv_2402_03793.qhInvPolyMod_isSimpleModule` and `qhInvPolyMod_not_finiteDimensional` establish that $\mathbb{k}[t]$ is an infinite-dimensional simple right $\mathcal{H}'_q$-module in characteristic zero for any $q \ne 0, \lambda \ne 0$.
  - `Papers.arxiv_2402_03793.qhInv_no_finiteDimensional_zTorsionFree_simpleModule` proves directly (via linear-map trace, for any $q \ne 0$ in characteristic zero) that no finite-dimensional $z$-torsionfree simple right $\mathcal{H}'_q$-module exists.
  - `Papers.arxiv_2402_03793.qhInv_not_isPI_of_charZero` and `Papers.arxiv_2402_03793.qhInv_isPI_iff_posChar` prove Proposition 9.1 unconditionally via algebraic closure base change and Kaplansky's simple-module dimension bound without assuming $\mathrm{ann}_{\mathcal{H}'_q}(\mathbb{k}[t]) = (0)$.
