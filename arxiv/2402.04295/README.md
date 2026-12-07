# Constructions of Abelian Codes Multiplying Dimension of Cyclic Codes (`arXiv:2402.04295v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the paper:

- **Authors**: José Joaquín Bernal, Diana H. Bueno-Carreño, and Juan Jacobo Simón
- **Title**: *Constructions of Abelian Codes multiplying dimension of cyclic codes*
- **Preprint**: `arXiv:2402.04295v1` (`https://arxiv.org/abs/2402.04295`)

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and worked examples in
Sections 2–4 of `arXiv:2402.04295v1` (`main.tex`) are formalized
inside `namespace Papers.arxiv_2402_04295` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). No external megatheorems or open-conjecture hypotheses are used.
Section 1 (Introduction), Section 5 (Conclusion), and the open research remarks (unknown existence
of MDS abelian codes with $d > 1$, `main.tex:310`, and decoding methods, `main.tex:316`) are
expository prose with no formal claims.

For Corollary 4.6 (`main.tex`, Section 4, lines 280–284), the equality $d(C) = sd^*(C) = \delta$
cited from MacWilliams and Sloane (*The Theory of Error-Correcting Codes*, Chapter 9, §3, Theorem
5) for a primitive BCH code $C = B_q(\alpha_2, \delta, b)$ of length $r = q^m - 1$ and designed
distance $\delta = q^h - 1$ requires the narrow-sense hypothesis $b = 1$; see
[Formalization Notes](#formalization-notes) for the narrow-sense theorem
`Papers.arxiv_2402_04295.minDist2D_eq_strongApparentDistCode2D_bchCode_pow_sub_one`, its
non-vacuity witnesses `Papers.arxiv_2402_04295.corollary_4_6_non_vacuous_not_dvd` ($n = 5 \nmid
2^2 - 1$) and `Papers.arxiv_2402_04295.corollary_4_6_strict_intermediate_witness` ($m = 3,
h = 2, r = 7, \delta = 3, n = 5$), and the genuine-carrier non-narrow-sense counterexample
`Papers.arxiv_2402_04295.bchCode1D_non_narrow_sense_counterexample` (and concrete witness
`Papers.arxiv_2402_04295.exists_bchCode1D_non_narrow_sense_counterexample`) for $q = 2, m = 4,
r = 15, h = 2, \delta = 3, b = 5$.

## Formalization Notes

### Source Statement Notes for `arXiv:2402.04295v1`

This section records a statement note encountered while formalizing José Joaquín Bernal,
Diana H. Bueno-Carreño, and Juan Jacobo Simón, *"Constructions of Abelian Codes multiplying
dimension of cyclic codes"*, `arXiv:2402.04295v1` (compiled source
`main.tex`).

---

### 1. Narrow-Sense Hypothesis ($b = 1$) in Corollary 4.6

- **Source location**: `main.tex`, Section 4, lines 280–284 (`arXiv:2402.04295v1`,
  Corollary 4.6 and the preceding paragraph).
- **Source statement**:
  > *"Let us multiply dimension of some famous BCH codes. It is known (see [8]) for any
  > $h, m \in \mathbb{N}$, if $C$ is a BCH code of length $r = q^m - 1$ and designed distance
  > $\delta = q^h - 1$ over $\mathbb{F}_q$ then $d(C) = \Delta(C)$. As a direct consequence we
  > have*
  >
  > **Corollary 4.6**: *Let $h, m \in \mathbb{N}$. If $C$ is a BCH code of length $r = q^m - 1$
  > and designed distance $\delta = q^h - 1$ over $\mathbb{F}_q$ then $d(C_n) = sd^*(C_n)$, for
  > any $n \in \mathbb{N}$, with $\gcd(n, q) = 1$."*
- **Mathematical note**:
  The cited theorem in MacWilliams and Sloane (*The Theory of Error-Correcting Codes*, Chapter 9,
  §3, Theorem 5, p. 260: *"A primitive narrow-sense BCH code of length $n = q^m - 1$ and designed
  distance $\delta = q^h - 1$ has minimum distance $d = \delta$"*) applies to **narrow-sense**
  primitive BCH codes ($b = 1$, or more generally starting exponents $b$ whose defining set is a
  unit rescaling of the narrow-sense defining set $\bigcup_{l = 0}^{\delta - 2} C_q(1 + l)$).
  Without the narrow-sense restriction ($b = 1$), the true minimum distance $d(C)$ of
  $C = B_q(\alpha_2, \delta, b)$ can be strictly larger than $\delta = sd^*(C)$, in which case
  $d(C_n) = d(C) > \delta = sd^*(C_n)$.

  Concretely, let $q = 2, m = 4, r = 2^4 - 1 = 15, h = 2, \delta = 2^2 - 1 = 3$, and $b = 5$,
  with any odd positive integer $n$ (so $\gcd(2, 15 n) = 1$). Then:
  1. The defining set of $C = B_2(\alpha_2, 3, 5)$ is
     $$D = C_2(5) \cup C_2(6) = \{5, 10\} \cup \{6, 12, 9, 3\} = \{3, 5, 6, 9, 10, 12\} \subseteq \mathbb{Z}_{15}.$$
  2. Because $D = \{x \in \mathbb{Z}_{15} \setminus \{0\} \mid 3 \mid x \text{ or } 5 \mid x\}$,
     $D$ is invariant under multiplication by every unit $u \in (\mathbb{Z}_{15})^\times$, so
     changing the primitive $15$-th root of unity $\alpha_2 \in U_{15}$ leaves $D$ unchanged.
  3. The longest cyclically consecutive run of elements in $D$ has length $2$ (namely $\{5, 6\}$
     or $\{9, 10\}$), so $sd^*(M(D)) = 2 + 1 = 3$ and therefore
     $sd^*(C) = sd_{\alpha_2}^*(C) = sd^*(C_n) = 3 = \delta$.
  4. However, for any codeword $c = \sum_{i \in \mathbb{Z}_{15}} c_i X^i \in C$ over $\mathbb{F}_2$
     with support $S = \{i \in \mathbb{Z}_{15} \mid c_i = 1\}$, vanishing at $\alpha_2^5$ (order
     $3$) forces $|S \cap (x + \{0, 3, 6, 9, 12\})| \equiv |S| \pmod 2$ for every coset of
     $\{0, 3, 6, 9, 12\}$ (residues mod $3$), and vanishing at $\alpha_2^3$ (order $5$) forces
     $|S \cap (x + \{0, 5, 10\})| \equiv |S| \pmod 2$ for every coset of $\{0, 5, 10\}$
     (residues mod $5$). Every nonempty subset $S \subseteq \mathbb{Z}_{15}$ satisfying these
     two coset-parity conditions has $|S| \ge 4$ (attained e.g. by $S = \{0, 3, 5, 8\}$ for
     $c(X) = (1 + X^3)(1 + X^5)$), so $d(C_n) = d(C) = 4 > 3 = \delta = sd^*(C_n)$.
- **Formalized counterexample, concrete witness, and repaired narrow-sense theorem** (all proved
  under standard Lean axioms):
  - Genuine-carrier counterexample for $q = 2, m = 4, r = 15, h = 2, \delta = 3, b = 5$ and any
    odd $n \ge 1$:
    `Papers.arxiv_2402_04295.bchCode1D_non_narrow_sense_counterexample` in
    `Papers/arxiv_2402_04295/BCHCounterexample.lean`.
  - Concrete non-vacuity witness for the counterexample over $F = \mathbb{Z}_2$,
    $L = \mathbb{F}_{16}$ (`GaloisField 2 4`), and $n = 3$:
    `Papers.arxiv_2402_04295.exists_bchCode1D_non_narrow_sense_counterexample` in
    `Papers/arxiv_2402_04295/BCHCounterexample.lean`.
  - Repaired narrow-sense ($b = 1$) theorem proving
    $d(C) = sd^*(C) = sd_{\alpha_2}^*(C) = q^h - 1$ and
    $d(C_n) = sd^*(C_n) = sd_{(\alpha_1, \alpha_2)}^*(C_n) = q^h - 1$ in any extension field
    $L / \mathbb{F}_q$ (with non-vacuity witnesses
    `Papers.arxiv_2402_04295.corollary_4_6_non_vacuous_not_dvd` for $n = 5 \nmid 3 = 2^2 - 1$ and
    `Papers.arxiv_2402_04295.corollary_4_6_strict_intermediate_witness` for $q = 2, m = 3,
    h = 2, r = 7, \delta = 3, n = 5$):
    `Papers.arxiv_2402_04295.minDist1D_eq_strongApparentDistCode1D_bchCode1D_pow_sub_one` and
    `Papers.arxiv_2402_04295.minDist2D_eq_strongApparentDistCode2D_bchCode_pow_sub_one` in
    `Papers/arxiv_2402_04295/NarrowSenseBCH.lean`.

## Source & Attribution

- **Title**: *Constructions of Abelian Codes multiplying dimension of cyclic codes*
- **Author(s)**: José Joaquín Bernal, Diana H. Bueno-Carreño, Juan Jacobo Simón
- **Copyright**: Copyright © 2024 José Joaquín Bernal, Diana H. Bueno-Carreño, Juan Jacobo Simón
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.04295 (`arXiv:2402.04295v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules under `Papers/arxiv_2402_04295/` and
  `Papers/arxiv_2402_04295.lean`, together with this `README.md`, are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Section-to-Module Mapping

| Paper Section (`main.tex`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2 (lines 103–109) | `Papers/arxiv_2402_04295/GroupAlgebras.lean` | Group algebras `AddMonoidAlgebra R (ZMod r)` and `AddMonoidAlgebra R (ZMod r₁ × ZMod r₂)`, ideal codes, canonical `TauCeti.LinearCode`, `TauCeti.IsCyclicCode`, `InformationTheory.groupAlgebraEquivFun`, `InformationTheory.bivariateQuotAlgEquiv`, and `TauCeti.cyclicQuotLinearEquiv` bridges, Hamming weight and minimum distance, and polynomial quotient algebra isomorphisms. |
| Section 2 (lines 110–118) | `Papers/arxiv_2402_04295/RootsAndOrbits.lean` | Primitive roots of unity, `exists_isPrimitiveRoot_of_dvd_card_sub_one`, character orthogonality, root evaluations, defining sets, $q$-orbits bridged to `ZMod.cyclotomicCoset`, and Frobenius equivariance. |
| Section 2 (lines 119–131) | `Papers/arxiv_2402_04295/FourierTransform.lean` | 1D/2D discrete Fourier transforms and inverses, DFT algebra isomorphisms, rows $H_M(1, i)$ and columns $H_M(2, j)$, afforded matrices $M(D)$, supports, and partial ordering on $q$-orbit matrices. |
| Section 2 (lines 110–133) & Section 3 (line 184) | `Papers/arxiv_2402_04295/GaloisDescent.lean` | Defining-set codes (`codeOfDefiningSet1D`, `codeOfDefiningSet2D`), Galois descent of Frobenius-equivariant spectra, injectivity of evaluation, and idempotent–$q$-orbit correspondence (`dft1D_idempotent_eq_affordedVector_definingSet_span`, `dft2D_idempotent_eq_affordedMatrix_definingSet_span`). |
| Section 2 (lines 110–131) & Section 3 (lines 184–195) | `Papers/arxiv_2402_04295/SemisimpleCodes.lean` | Idempotents of $q$-orbit closed sets, order-reversing bijection between semisimple codes and $q$-orbit closed defining sets, and exact dimension formulas. |
| Section 3 (lines 134–179) | `Papers/arxiv_2402_04295/HypermatrixDistance.lean` | Consecutive zero hypercolumns (Definition 3.1), strong apparent distance of vectors and matrices (Definition 3.2), and 1D/2D spectral weight lower bounds ($\omega(f) \ge sd^*(\varphi_{\hat\alpha, f})$). |
| Section 3 (lines 172–202) | `Papers/arxiv_2402_04295/ApparentDistance.lean` | Strong apparent distance of codes and optimized roots $\mathcal{R}(C)$ (Definition 3.3), codeword-infimum characterization (`main.tex:178`), Theorem 3.4 ($sd^*(C) \le d(C)$), minimum strong apparent distance $msd(M)$ (Definition 3.5), Equation (3.1), and Proposition 3.6. |
| Section 3 (lines 204–221) | `Papers/arxiv_2402_04295/BCHDefinitions.lean` | Univariate and bivariate BCH codes (Definition 3.7), strong apparent distance and dimension bounds, maximality, bridges to canonical `Coding.bchDefiningSet`, `Coding.definingSet`, and `Coding.bchCode`, Example 3.8 (defining-set and code-level), and witness `exists_example_3_8_witness`. |
| Sections 2–3 ($s$-variate foundation) | `Papers/arxiv_2402_04295/MultivariateAlgebras.lean` | General $s$-variate abelian group algebras, DFT, Galois descent, semisimple bijection, exact dimension formula, and canonical $s = 1, 2$ bridges (`multivariateAlgFin1Equiv`, `multivariateAlgFin2Equiv`, `map_codeOfDefiningSetMD_fin2`). |
| Section 3 (lines 140–202, $s$-variate) | `Papers/arxiv_2402_04295/HypermatrixGeneral.lean` | Recursive $s$-variate hypermatrix `strongApparentDistHypermatrix`, Equation (3.1), $s$-variate Proposition 3.6, and exact $s = 1, 2$ bridges (`strongApparentDistHypermatrix_fin1_eq_vec`, `strongApparentDistHypermatrix_fin2_eq_matrix2D`). |
| Sections 3–4 (lines 206–218 & 288–298) | `Papers/arxiv_2402_04295/MultivariateBCH.lean` | General $s$-variate BCH codes `bchCodeMD`, full $s$-variate Proposition 4.7, and exact $s = 1, 2$ BCH bridges (`bchConsecSetMD_fin1_eq_bchConsecSet1D`, `bchDefiningSetMD_fin2_eq_bchDefiningSet2D`, `map_bchCodeMD_fin2_eq_bchCode2D`). |
| Section 4 (lines 224–266) | `Papers/arxiv_2402_04295/MultiplyingDimension.lean` | Lemma 4.1 and row analogue, multiplied-dimension abelian codes $C_n$, Theorem 4.2, Corollary 4.3, Example 4.4 (defining-set and full code-level with $sd^*(C_3) = 7$), and witness `exists_example_4_4_witness`. |
| Section 4 (lines 270–276) | `Papers/arxiv_2402_04295/MinDistPreservation.lean` | Row embedding `embedRowZero2D`, row slicing `sliceRow1D_mem_of_mem_multipliedCode`, and Proposition 4.5 (`minDist2D_multipliedCode_eq_minDist1D`, `exists_multipliedCode_minDist_eq`). |
| Section 4 (lines 278–284) | `Papers/arxiv_2402_04295/NarrowSenseBCH.lean` | MacWilliams–Sloane theorem and narrow-sense Corollary 4.6 (arbitrary extension $L / F$, non-vacuity witnesses `corollary_4_6_non_vacuous_not_dvd` and `corollary_4_6_strict_intermediate_witness`), and binary $r = 2^m - 1$ family of cardinality $\ge \phi(r) / m$. |
| Section 4 (lines 288–314) | `Papers/arxiv_2402_04295/ReedSolomonAndMDS.lean` | 1D Singleton bound via `TauCeti.finrank_add_hammingMinDist_le_card_add_one`, bivariate Proposition 4.7, Corollary 4.8, canonical `TauCeti.grsCode` / `TauCeti.reedSolomonCode` / `TauCeti.IsMDS` bridges, and Example 4.9 with witness `exists_example_4_9_witness` in `GaloisField 2 8`. |
| Section 4 (lines 280–284) | `Papers/arxiv_2402_04295/BCHCounterexample.lean` | Genuine-carrier counterexample to the non-narrow-sense reading of Corollary 4.6 on `bchCode1D F 15 α₂ 5 3` and `multipliedCode F n (α₁, α₂) C`, plus concrete witness in `GaloisField 2 4`. |
| Umbrella | `Papers/arxiv_2402_04295.lean` | Re-exports all sixteen modules above. |

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 2 group algebras, ideals, Hamming weight & minimum distance (`main.tex:105-109`) | `CyclicGroupAlg`, `AbelianGroupAlg`, `CyclicIdealCode`, `AbelianCode`, `toLinearCode1D`, `toFinLinearCode1D`, `isCyclicCode_toFinLinearCode1D`, `toLinearCode2D`, `univariateQuotAlgEquiv`, `bivariateQuotAlgEquiv`, `hammingWeight1D`, `hammingWeight2D`, `minDist1D`, `minDist2D` | Commutative ring or field $F$ and positive lengths $r, r_1, r_2$ with `[NeZero r]`, matching the paper's positive integers $r_1, r_2$. | Group algebras $\mathbb{F}_q(r) \cong \mathbb{F}_q[X]/(X^r - 1)$ and $\mathbb{F}_q(r_1, r_2) \cong \mathbb{F}_q[X, Y]/(X^{r_1} - 1, Y^{r_2} - 1)$, ideals as codes bridged to `TauCeti.LinearCode` and `TauCeti.IsCyclicCode`, and Hamming weight/minimum distance via `Set.hammingMinDist` and `hammingNorm`. | `AddMonoidAlgebra R (ZMod r)`, `Ideal`, `Polynomial`, `MvPolynomial`, `InformationTheory.groupAlgebraEquivFun`, `InformationTheory.bivariateQuotAlgEquiv`, `TauCeti.LinearCode`, `TauCeti.IsCyclicCode`, `TauCeti.cyclicQuotLinearEquiv`, `Set.hammingMinDist`. | Canonical group-algebra, polynomial-quotient, `TauCeti.LinearCode`, and `TauCeti.IsCyclicCode` carriers with explicit bridges; non-vacuous for all positive lengths. | `FAITHFUL` |
| Section 2 roots of unity, defining sets & $q$-orbits (`main.tex:110-118`) | `IsBivariatePrimitiveRoot`, `exists_isPrimitiveRoot_of_dvd_card_sub_one`, `evalAtRoot1D`, `evalAtRoot2D`, `definingSet1D`, `definingSet2D`, `polyDefiningSet1D`, `polyDefiningSet2D`, `qOrbit1D`, `qOrbit2D`, `qOrbit1D_eq_cyclotomicCoset`, `IsQOrbitClosed1D`, `IsQOrbitClosed2D`, `isQOrbitClosed1D_definingSet1D`, `isQOrbitClosed2D_definingSet2D` | Field extension $L / F$, finite field $F$ of cardinality $q = \mathrm{Fintype.card}\ F$, and primitive roots $\alpha_k \in U_{r_k}$. | Defining sets $\mathcal{D}_{\hat\alpha}(C)$ and $\mathcal{D}_{\hat\alpha}(f)$ are closed under $q$-orbits $Q(\mathbf{a})$ (`ZMod.cyclotomicCoset` in 1D). | `IsPrimitiveRoot`, `ZMod.cyclotomicCoset`, `zmodPow`, `Finset`. | Genuine root evaluations via `algebraMap F L`, canonical cyclotomic coset bridge, and Frobenius invariance. | `FAITHFUL` |
| Section 2 DFT, afforded matrices, partial order, idempotents & dimension (`main.tex:119-131`, `main.tex:184-185`) | `dftAlgEquiv1D`, `dftAlgEquiv2D`, `affordedVector1D`, `affordedMatrix2D`, `matrixRow`, `matrixCol`, `dft1D_idempotent_eq_affordedVector_definingSet_span`, `dft2D_idempotent_eq_affordedMatrix_definingSet_span`, `idempotentOfOrbitSet2D_mem_of_subset`, `definingSet2D_codeOfDefiningSet2D`, `codeOfDefiningSet2D_definingSet2D`, `finrank_cyclicIdealCode`, `finrank_abelianCode` | Semisimple lengths $\gcd(r_k, q) = 1$ (`Nat.Coprime r_k (Fintype.card F)`) and primitive roots $\alpha_k \in U_{r_k}$ in $L / F$. | Explicit DFT algebra isomorphisms $\varphi_{\hat\alpha}$, order-reversing bijection between abelian codes and $q$-orbit closed sets, idempotent correspondence $M(\varphi_{\hat\alpha, e}) = M(\mathcal{D}_{\hat\alpha}(\langle e \rangle))$ and converse, and $\dim_{\mathbb{F}_q}(C) = \lvert I \setminus \mathcal{D}_{\hat\alpha}(C) \rvert$. | `AlgEquiv`, `IsIdempotentElem`, `Ideal.span`, `Module.finrank`. | Proved via character orthogonality and Galois descent from $L$ to $F$; non-vacuous on all coprime code lengths. | `FAITHFUL` |
| Definition 3.1 (`main.tex:140-146`) | `consecZeroLen1D`, `consecZeroIndices1D`, `consecZeroRowLen2D`, `consecZeroColLen2D` | Nonzero matrix $M : \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2} \to R$ (or vector $v : \mathbb{Z}_r \to R$), direction $k \in \{1, 2\}$, and starting index $b \in \mathbb{Z}_{r_k}$. | Maximal cyclic run of consecutive zero rows/columns starting at $b$ of length $\omega_M(k, b) < r_k$ followed by a nonzero hypercolumn ($\omega_M(k, b) = 0$ if $H_M(k, b) \ne 0$). | `Nat.find`, `matrixRow`, `matrixCol`, `Finset.image`. | Totalized to $0$ on zero matrices/vectors and characterized exactly on all nonzero matrices/vectors via `consecZeroLen1D_eq_iff`. | `FAITHFUL` |
| Definition 3.2 (`main.tex:148-168`) | `strongApparentDistVec`, `epsMatrixRow2D`, `epsMatrixCol2D`, `maxConsecZeroRow2D`, `maxConsecZeroCol2D`, `strongApparentDistMatrixVar1`, `strongApparentDistMatrixVar2`, `strongApparentDistMatrix2D`, `strongApparentDistHypermatrix`, `strongApparentDistHypermatrix_fin1_eq_vec`, `strongApparentDistHypermatrix_fin2_eq_matrix2D` | Hypermatrix $M$ over $I = \prod_j \mathbb{Z}_{r_j}$ (in particular 1D vectors and 2D matrices). | $sd^*(0) = 0$; $sd^*(v) = \max_b (\omega_v(b) + 1)$ for $v \ne 0$; $sd^*(M) = \max_k \epsilon_M(k)(\omega_M(k) + 1)$, bridged to `strongApparentDistHypermatrix` for $s = 1, 2$. | `Finset.sup`, `consecZeroRowLen2D`, `consecZeroColLen2D`, `hypercolumnMD`. | Matches the recursive hypermatrix definition for $s = 1$, $s = 2$, and arbitrary $s \ge 1$. | `FAITHFUL` |
| Definition 3.3 & Optimized Roots (`main.tex:172-176`) | `strongApparentDistCodeAt1D`, `strongApparentDistCode1D`, `optimizedRoots1D`, `strongApparentDistCodeAt2D`, `strongApparentDistCode2D`, `optimizedRoots2D`, `optimizedRoots1D_nonempty`, `optimizedRoots2D_nonempty` | Abelian code $C$ in $\mathbb{F}_q(r_1, r_2)$ (or cyclic code in $\mathbb{F}_q(r)$) and $\hat\alpha \in U$. | $sd_{\hat\alpha}^*(C) = \min \{sd^*(M(\varphi_{\hat\alpha, e})) \mid 0 \ne e^2 = e \in C\}$, $sd^*(C) = \max_{\hat\beta \in U} sd_{\hat\beta}^*(C)$, and $\mathcal{R}(C) = \{\hat\beta \in U \mid sd_{\hat\beta}^*(C) = sd^*(C)\}$ is nonempty whenever $U$ is nonempty. | `sInf`, `sSup`, `IsIdempotentElem`, `dft1D`, `dft2D`. | Defined directly on nonzero idempotents and Fourier transforms over $L / F$. | `FAITHFUL` |
| Section 3 spectral bounds & Theorem 3.4 (`main.tex:178-182`) | `strongApparentDistVec_dft1D_le_hammingWeight1D`, `strongApparentDistMatrix2D_dft2D_le_hammingWeight2D`, `strongApparentDistCodeAt1D_eq_sInf_codewords`, `strongApparentDistCodeAt2D_eq_sInf_codewords`, `strongApparentDistCode1D_le_minDist1D`, `strongApparentDistCode2D_le_minDist2D` | Semisimple lengths $\gcd(r_k, q) = 1$ and any abelian code $C$ in $\mathbb{F}_q(r_1, r_2)$ (or cyclic code in $\mathbb{F}_q(r)$). | $\omega(f) \ge sd^*(M(\varphi_{\hat\alpha, f}))$, $sd_{\hat\alpha}^*(C) = \min\{sd^*(M(\varphi_{\hat\alpha, c})) \mid 0 \ne c \in C\}$, and $sd^*(C) \le d(C)$. | `strongApparentDistCode1D`, `strongApparentDistCode2D`, `minDist1D`, `minDist2D`. | Proved unconditionally from polynomial root bounds and 2D DFT row/column decomposition. | `FAITHFUL` |
| Definition 3.5 & Equation (3.1) (`main.tex:187-195`) | `minStrongApparentDistVec1D`, `minStrongApparentDistMatrix2D`, `strongApparentDistCodeAt1D_eq_minStrongApparentDist`, `strongApparentDistCodeAt2D_eq_minStrongApparentDist`, `strongApparentDistCode2D_eq_sSup_minStrongApparentDist` | Semisimple lengths $\gcd(r_k, q) = 1$, $\hat\alpha \in U$, and code $C$. | $msd(M) = \min \{sd^*(P) \mid 0 \ne P \le M\}$, $sd_{\hat\alpha}^*(C) = msd(M(\mathcal{D}_{\hat\alpha}(C)))$, and $sd^*(C) = \max_{\hat\alpha \in U} msd(M(\mathcal{D}_{\hat\alpha}(C)))$. | `IsQOrbitClosed2D`, `affordedMatrix2D`, `idempotentOfOrbitSet2D`. | Proved via the bijection between nonzero idempotents in $C$ and proper $q$-orbit closed supersets of $\mathcal{D}_{\hat\alpha}(C)$. | `FAITHFUL` |
| Proposition 3.6 (`main.tex:200-202`) | `minStrongApparentDistMatrix2D_eq_of_row_eq_one`, `minStrongApparentDistMatrix2D_eq_of_col_eq_one`, `minStrongApparentDistHypermatrix_eq_of_hypercolumn_eq_one` | Proper $q$-orbit closed hypermatrix $M = M(D) \ne 0$ and index $b$ with $sd^*(M) = (\omega_M(k) + 1) sd^*(H_M(k, b))$ and $sd^*(H_M(k, b)) = 1$. | $msd(M) = sd^*(M)$. | `minStrongApparentDistMatrix2D`, `minStrongApparentDistHypermatrix`, `strongApparentDistHypermatrix`. | Proved for 2D rows ($k = 1$), 2D columns ($k = 2$), and general $s$-variate hypermatrices. | `FAITHFUL` |
| Definition 3.7 & BCH properties (`main.tex:206-218`) | `bchCode1D`, `bchCode2D`, `bchCodeMD`, `bchDefiningSet1D_eq_bchDefiningSet`, `toFinLinearCode1D_bchCode1D`, `map_bchCodeMD_fin2_eq_bchCode2D`, `prod_le_strongApparentDistCode2D_bchCode2D`, `le_finrank_bchCode2D`, `bchCode2D_maximal`, `finrank_le_finrank_bchCode2D` | Semisimple lengths $\gcd(r_k, q) = 1$, $\hat\alpha \in U$, $\gamma \subseteq \{1, 2\}$, $2 \le \delta_k \le r_k$, and proper defining set $D \ne I$. | $\prod_{k \in \gamma} \delta_k \le sd_{\hat\alpha}^*(B_q(\hat\alpha, \gamma, \delta, b)) \le sd^*(B_q) \le d(B_q)$, $\dim B_q \ge r_1 r_2 - \mathrm{lcm}(\mathcal{O}_{r_1}(q), \mathcal{O}_{r_2}(q)) \sum_{k \in \gamma} (\delta_k - 1) r_{3 - k}$, maximality among codes containing the consecutive slices, and exact bridges to `Coding.bchCode` and `bchCodeMD`. | `codeOfDefiningSet2D`, `Coding.bchDefiningSet`, `Coding.bchCode`, `strongApparentDistCodeAt2D`, `Module.finrank`. | Distance bound, dimension lower bound, maximality, and canonical bridges proved in full generality. | `FAITHFUL` |
| Example 3.8 (`main.tex:219-221`) | `example_3_8_C1`, `example_3_8_C2`, `example_3_8_codes`, `exists_example_3_8_witness` | Finite field $F$ with $|F| = 4$, extension $L / F$, $\hat\alpha \in U_7 \times U_9$, and $C_1, C_2 \subseteq F(7, 9)$ with the specified defining sets. | $C_1 = B_{2^2}(\hat\alpha, \{2\}, \{3\}, \{0\})$ and $C_2 = B_{2^2}(\hat\alpha, \{1, 2\}, \{2, 3\}, \{0, 0\})$, with concrete existence witness in `GaloisField 2 2`. | `bchCode2D`, `bchDefiningSet2D`, `qOrbit2D`, `GaloisField 2 2`. | Verified at the defining-set level, ideal code level, and via an explicit non-vacuity witness. | `FAITHFUL` |
| Lemma 4.1 & Row Analogue (`main.tex:228-240`) | `column_zero_or_const_one_iff`, `row_zero_or_const_one_iff` | Any ring/type $R$ with $0 \ne 1$ and subset $D \subseteq \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$. | Each column $H_M(2, j)$ (resp. row $H_M(1, i)$) of $M(D)$ is $0$ or constant $1$ iff $(i, j) \in D \leftrightarrow \forall x, (x, j) \in D$ (resp. $\forall y, (i, y) \in D$). | `matrixCol`, `matrixRow`, `affordedMatrix2D`. | Proved in both column and row directions without extra hypotheses. | `FAITHFUL` |
| Theorem 4.2 (`main.tex:242-252`) | `multipliedDefiningSet`, `multipliedCode`, `definingSet2D_multipliedCode_of_isBivariatePrimitiveRoot`, `strongApparentDistCodeAt2D_multipliedCode`, `multipliedCode_strongApparentDist_and_finrank` | $\gcd(q, nr) = 1$, nonzero cyclic code $C$ in $\mathbb{F}_q(r)$, and $\hat\alpha = (\alpha_1, \alpha_2) \in U_n \times \mathcal{R}(C)$ (source also notes $sd^*(C) > 1$; Lean proves for all nonzero $C$). | $C_n$ with $\mathcal{D}_{\hat\alpha}(C_n) = \mathbb{Z}_n \times \mathcal{D}_{\alpha_2}(C)$ satisfies $sd_{\hat\alpha}^*(C_n) = sd^*(C_n) = sd^*(C)$ and $\dim_{\mathbb{F}_q}(C_n) = n \cdot \dim_{\mathbb{F}_q}(C)$. | `codeOfDefiningSet2D`, `strongApparentDistCode2D`, `optimizedRoots1D`, `Module.finrank`. | Proved over all $\hat\beta \in U_n \times U_r$ via root-reindexing and Proposition 3.6. | `GENERALIZES` |
| Corollary 4.3 (`main.tex:256-261`) | `bchDefiningSet2D_singleton_one_eq_multipliedDefiningSet`, `multipliedCode_bchCode1D` | $\gcd(q, nr) = 1$, $\alpha_2 \in U_r$, and 1D BCH code $C = B_q(\alpha_2, \delta, b)$. | $C_n = B_q((\alpha_1, \alpha_2), \{2\}, \{\delta\}, \{b\})$. | `multipliedCode`, `bchCode1D`, `bchCode2D`. | Exact equality of ideals in $\mathbb{F}_q(n, r)$ via 2D $q$-orbit factorization. | `FAITHFUL` |
| Example 4.4 (`main.tex:264-266`) | `example_4_4_definingSet_and_params`, `example_4_4_codes`, `exists_example_4_4_witness` | Binary field $F$ ($|F| = 2$), extension $L / F$, $\hat\alpha \in U_3 \times U_{55}$, and $C \subseteq F(55)$ with $\mathcal{D}_{\alpha_2}(C) = C_2(1) \cup C_2(5)$. | $C = B_2(\alpha_2, 7, 13)$, $\dim(C) = 25$, $C_3 = B_2(\hat\alpha, \{2\}, \{7\}, \{13\})$, $sd_{\hat\alpha}^*(C_3) = sd^*(C_3) = 7$, $\dim(C_3) = 75$, and $d(C_3) \ge 7$, with concrete witness over $\mathbb{Z}_2$ inside `GaloisField 2 20`. | `bchCode1D`, `bchCode2D`, `multipliedCode`, `strongApparentDistCode2D`, `GaloisField 2 20`. | Full code-level $sd^*(C_3) = 7$ proved over all primitive roots $\beta \in U_{55}$, plus explicit non-vacuity witness. | `FAITHFUL` |
| Proposition 4.5 (`main.tex:270-276`) | `minDist2D_multipliedCode_eq_minDist1D`, `exists_multipliedCode_minDist_eq` | $\gcd(q, nr) = 1$, nonempty $U_n, U_r \subseteq L$, and nonzero cyclic code $C$ with $sd^*(C) = d(C)$. | $d(C_n) = d(C)$ for every $\hat\alpha \in U_n \times U_r$, and $\exists \hat\alpha \in U_n \times \mathcal{R}(C)$ with $d(C_n) = d(C)$ and $sd^*(C_n) = d(C_n)$. | `minDist2D`, `minDist1D`, `multipliedCode`, `optimizedRoots1D`. | Stronger equality $d(C_n) = d(C)$ proved for all nonzero cyclic codes $C$, yielding Proposition 4.5 immediately. | `GENERALIZES` |
| Binary $r = 2^m - 1$ family (`main.tex:278-279`) | `unitQOrbits1D`, `totient_div_le_card_unitQOrbits1D`, `exists_family_multipliedCodes_eq_minDist_ge_totient_div` | $q = 2$, $r = 2^m - 1$ ($m \ge 1$), odd $n \ge 1$, and $(\alpha_1, \alpha_2) \in U_n \times U_r$ in any extension $L / F$ (no finiteness or $|L| = 2^m$ restriction). | There exists a family $\mathcal{F}$ of binary multiplied-dimension codes $C_n$ in $\mathbb{F}_2(n, r)$ with $\lvert \mathcal{F} \rvert \ge \phi(r)/m$ and $sd^*(C_n) = d(C_n)$ (and $d(C_n) = 3$ for $m \ge 2$). | `Nat.totient`, `unitQOrbits1D`, `multipliedCode`. | Constructed from unit $2$-orbits $C_2(u)$ ($u \in (\mathbb{Z}_r)^\times$) for $m \ge 2$ and $\top$ for $m = 1$; works for every odd $n \ge 1$. | `FAITHFUL` |
| Corollary 4.6 & MacWilliams–Sloane Theorem (`main.tex:280-284`) | `minDist1D_eq_strongApparentDistCode1D_bchCode1D_pow_sub_one`, `minDist2D_eq_strongApparentDistCode2D_bchCode_pow_sub_one`, `corollary_4_6_non_vacuous_not_dvd`, `corollary_4_6_strict_intermediate_witness`, `bchCode1D_non_narrow_sense_counterexample`, `exists_bchCode1D_non_narrow_sense_counterexample` | Source omits the narrow-sense condition $b = 1$ from MacWilliams–Sloane (Ch. 9, §3, Theorem 5) for $r = q^m - 1$, $\delta = q^h - 1$ ($1 \le h \le m$). Lean proves the $b = 1$ repair in any extension $L / F$ (no $n \mid q^m - 1$ restriction) and refutes $b \ne 1$. | For $b = 1$, $d(C) = sd^*(C) = sd_{\alpha_2}^*(C) = q^h - 1$ and $d(C_n) = sd^*(C_n) = sd_{(\alpha_1, \alpha_2)}^*(C_n) = q^h - 1$ (with witnesses $n = 5 \nmid 3 = 2^2 - 1$ and strict intermediate $m = 3, h = 2, r = 7, \delta = 3, n = 5$); for $q = 2, m = 4, r = 15, h = 2, \delta = 3, b = 5$, $sd^*(C_n) = 3 < 4 = d(C_n)$ (with concrete witness in `GaloisField 2 4`). | `bchCode1D`, `multipliedCode`, `exists_subspace_finset_card_eq_pow_of_isPrimitiveRoot`, `sum_pow_eq_zero_of_sub_closed`. | Narrow-sense case proved via $\mathbb{F}_q$-subspaces inside $\{0\} \cup \{\alpha_2^i\} \subseteq L$; genuine-carrier counterexample and witness logged in [Formalization Notes](#formalization-notes). | `SOURCE_ERRATA_REPAIRED` (with counterexample in [Formalization Notes](#formalization-notes)) |
| Proposition 4.7 (`main.tex:288-298`) | `multivariate_bchCode_singleton_of_eq_sub_one`, `bchCode2D_singleton_one_of_eq_sub_one`, `qOrbit1D_eq_singleton_of_eq_sub_one`, `bchDefiningSet1D_eq_bchConsecSet1D_of_eq_sub_one` | General $s$-variate lengths $r : \mathrm{Fin}\ s \to \mathbb{N}$ with $\gcd(r_j, q) = 1$, $r_k = q - 1$, $1 \le \delta_k \le r_k$, and $\hat\alpha \in \prod_j U_{r_j}$ (plus bivariate $k = 2$ specialization). | $\mathcal{D}_{\hat\alpha}(B_q(\hat\alpha, \{k\}, \{\delta_k\}, \{b_k\})) = \{\mathbf{x} \mid x_k \in \{\overline{b_k}, \dots, \overline{b_k + \delta_k - 2}\}\}$, $sd_{\hat\alpha}^*(B_q) = \delta_k$, and $\dim_{\mathbb{F}_q}(B_q) = (r_k - \delta_k + 1) \prod_{j \ne k} r_j$. | `bchCodeMD`, `strongApparentDistCodeAtMD`, `strongApparentDistHypermatrix`, `Module.finrank`. | Proved in full $s$-variate generality directly on `MultivariateAbelianCode` and recursive `strongApparentDistHypermatrix`. | `FAITHFUL` |
| Corollary 4.8 & Non-MDS Consequence (`main.tex:303-310`) | `minDist1D_le_sub_finrank_add_one`, `reedSolomon1D_finrank_and_minDist`, `toFinLinearCode1D_bchCode1D_eq_grsCode`, `toFinLinearCode1D_bchCode1D_one_eq_reedSolomonCode`, `multiplied_reedSolomon_finrank_and_minDist`, `isMDS_toLinearCode1D_reedSolomon`, `isMDS_toFinLinearCode1D_reedSolomon`, `not_isMDS_toLinearCode2D_multiplied_reedSolomon` | Reed–Solomon code $R = B_q(\alpha, \delta, b)$ of length $r = q - 1$ ($1 \le \delta \le r$), $\gcd(n, q) = 1$, and $(\alpha', \alpha) \in U_n \times U_r$. | $C = B_q((\alpha', \alpha), \{2\}, \{\delta\}, \{b\}) = R_n$ satisfies $\dim_{\mathbb{F}_q}(C) = (r - \delta + 1) n = n \cdot \dim_{\mathbb{F}_q}(R)$ and $d(C) = sd_{(\alpha', \alpha)}^*(C) = sd^*(C) = \delta$; $R$ coincides with `TauCeti.grsCode` (`TauCeti.reedSolomonCode` for $b = 1$) and is MDS (`TauCeti.IsMDS`), while $C$ is never MDS for $n > 1, \delta > 1$. | `bchCode1D`, `bchCode2D`, `multipliedCode`, `TauCeti.grsCode`, `TauCeti.reedSolomonCode`, `TauCeti.IsMDS`, `TauCeti.finrank_add_hammingMinDist_le_card_add_one`. | Uses canonical `TauCeti.grsCode`, `TauCeti.reedSolomonCode`, `TauCeti.IsMDS`, and `PaperLib.InformationTheory.Coding.SingletonBound`. | `FAITHFUL` |
| Example 4.9 (`main.tex:312-314`) | `example_4_9_reedSolomon_255_223`, `exists_example_4_9_witness` | $q = 2^8 = 256, r = 255, n = 5, \delta = 33, b = 0$, $(\alpha', \alpha) \in U_5 \times U_{255}$ (plus concrete witness in `GaloisField 2 8`). | $R = RS(255, 223) = B_{256}(\alpha, 33, 0)$ has $\dim(R) = 223, d(R) = 33$, and $C_5 = B_{256}((\alpha', \alpha), \{2\}, \{33\}, \{0\})$ has $\dim(C_5) = 1115$, $d(C_5) = sd_{(\alpha', \alpha)}^*(C_5) = sd^*(C_5) = 33$, and `¬ TauCeti.IsMDS (toLinearCode2D C5)`. | `bchCode1D`, `bchCode2D`, `multipliedCode`, `TauCeti.IsMDS`, `GaloisField 2 8`. | Instantiates Corollary 4.8 and proves non-vacuity on `GaloisField 2 8`. | `FAITHFUL` |
