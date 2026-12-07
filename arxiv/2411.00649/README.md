# Geometric Aspects to Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chris Busenhart, *Geometric Aspects to Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings* (`arXiv:2411.00649v1`), inside `namespace Papers.arxiv_2411_00649` under standard Lean axioms.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Chris Busenhart, *Geometric Aspects to Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings*, `arXiv:2411.00649v1` (`Geometry_and_Diophantine_equations_Maximal_rat_circ_point_sets_Chris_Busenhart.tex`). Each item below cites its location in the compiled TeX source, gives a compiling Lean 4 counterexample on the paper's canonical carriers satisfying all standing and local hypotheses, and points to the repaired declaration proved under standard Lean axioms.

---

### 1. Boundary Vanishing at $n = 0, \gamma = \alpha$ in Lemma 4.22

- **Source location**: Section 4.3, Lemma 4.22 (`Geometry_and_Diophantine_equations_Maximal_rat_circ_point_sets_Chris_Busenhart.tex`, lines 1685–1691, `arXiv:2411.00649v1`).
- **Source statement**: For $z \in \mathbb{N} \setminus \{0, 1\}$, $M \in \mathbb{Z} \setminus \{0\}$, a branch $B \subseteq S_M$, $\alpha \in B$, and $\gamma \in B_\alpha$, the first part restricts to $n \in \mathbb{N} \setminus \{0\}$ and asserts strict sign persistence of $\langle \mathrm{I}_+^n(\alpha), \gamma \rangle$, while the second part quantifies over all $n \in \mathbb{N}$ (note $0 \in \mathbb{N}$ throughout `arXiv:2411.00649v1`, cf. $\mathbb{N} \setminus \{0\}$ on lines 1686 and 1688) and states that the terms $\langle \mathrm{I}_+^{-n}(\alpha), \gamma \rangle$ "have the same (strictly positive or negative) sign opposite to the terms above."
- **Note**: By definition of the subbranch $B_\alpha$ (lines 1279–1290), $\alpha \in B_\alpha$. Taking $n = 0 \in \mathbb{N}$ and $\gamma = \alpha \in B_\alpha$ gives $\langle \mathrm{I}_+^{-0}(\alpha), \alpha \rangle = \langle \alpha, \alpha \rangle = 0$, which vanishes rather than having strictly positive or negative sign.
- **Counterexample**: `Papers.arxiv_2411_00649.counterexample_lem_orientation_and_approx_zero` (`Papers/arxiv-2411.00649/BranchPartitions.lean`) verifies at $z = 2$, $M = 1$, and $\alpha = \gamma = 1 \in \mathbb{R}[i_2]$ that $B = \mathrm{branchOf}\,2\,1\,\alpha$ is a branch of $S_1$ with $\alpha \in B$ and $\alpha \in B_\alpha$, while $\langle \mathrm{I}_+^{-0}(\alpha), \alpha \rangle = 0$.
- **Amended formalization**: `Papers.arxiv_2411_00649.lem_orientation_and_approx` (`Papers/arxiv-2411.00649/BranchPartitions.lean`) proves the inductive growth inequality $|\langle \mathrm{I}_+^{-(n+1)}(\alpha), \gamma \rangle| \ge |\langle \mathrm{I}_+^{-n}(\alpha), \gamma \rangle| + |\mathrm{N}(\alpha)|$ and non-strict opposite sign for all $n \in \mathbb{N}$, together with strict opposite sign whenever $n \ge 1$ or $\gamma \ne \alpha$.

---

### 2. Boundary Non-Uniqueness of the Unit $\varepsilon$ on Square Norms in Corollary 4.31

- **Source location**: Section 4.3, Corollary 4.31 (`Geometry_and_Diophantine_equations_Maximal_rat_circ_point_sets_Chris_Busenhart.tex`, lines 1967–1969, `arXiv:2411.00649v1`).
- **Source statement**: For $z \in \mathbb{N}$ and $M \in \mathbb{N} \setminus \{0\}$, positive solutions are defined by $x, y \ge 0$ (line 1965). The second sentence of Corollary 4.31 states: "Moreover, if $\alpha \in \mathbb{Z}[i_z]$ is a solution to $x^2 + zxy + y^2 = M$, then there is a unique unit $\varepsilon \in \mathbb{Z}[i_z]$ such that $\varepsilon \alpha$ is a positive solution to the Diophantine equation above."
- **Note**: Geometrically, the subbranch $B_{\sqrt{M}}$ is half-open ($x > 0, y \ge 0$), whereas the closed first quadrant meets $S_M$ in $B_{\sqrt{M}} \cup \{\sqrt{M} i_z\}$ (line 1974). Whenever $\alpha$ is associated in $\mathbb{Z}[i_z]$ to a positive integer $k \ge 1$ (so $M = k^2$), both $k = (k, 0)$ and $k i_z = (0, k)$ have non-negative coordinates and solve $x^2 + zxy + y^2 = k^2$, producing two distinct units $\varepsilon_1 \ne \varepsilon_2$ for which $\varepsilon_j \alpha$ is a positive solution.
- **Counterexample**: `Papers.arxiv_2411_00649.counterexample_coro_pos_sol_square` (`Papers/arxiv-2411.00649/LocalSolutions.lean`) exhibits $z = 3$, $M = 4$, and $\alpha = 2 \in \mathbb{Z}[i_3]$, for which the distinct units $\varepsilon_1 = 1$ and $\varepsilon_2 = i_3$ both yield positive solutions $1 \cdot \alpha = (2, 0)$ and $i_3 \cdot \alpha = (0, 2)$ of $x^2 + 3xy + y^2 = 4$.
- **Amended formalization**: `Papers.arxiv_2411_00649.coro_pos_sol` (`Papers/arxiv-2411.00649/LocalSolutions.lean`) proves equivalence of integer solvability with existence of a positive solution, unconditional existence and uniqueness of $\varepsilon \in (\mathbb{Z}[i_z])^\times$ placing $\varepsilon \alpha \in B_{\sqrt{M}}$, existence of $\varepsilon$ making $\varepsilon \alpha$ a positive solution, and uniqueness of $\varepsilon$ among all positive solutions whenever $\alpha$ is not associated to any positive integer $k \ge 1$ (in particular whenever $M$ is non-square, or $M > 1$ and $\alpha$ is primitive).

---

### 3. Arithmetic and Type-Classification Statements in Section 4.8 Examples ($z = 4$ and $z = 39$)

- **Source location**: Section 4.8, `Geometry_and_Diophantine_equations_Maximal_rat_circ_point_sets_Chris_Busenhart.tex`, line 3160 (unlabelled example at $z = 4$) and lines 3173–3180 (Example at $z = 39$, `arXiv:2411.00649v1`).
- **Discrepancy (a) ($z = 4$, line 3160)**: To show that $|z| \ge 6$ is necessary in the non-factoriality theorem of Section 4.8 (`theo_not_uniqe_factor_domain`), line 3160 writes: "Consider the case $z = 4$, then both, $2 - z = -4 \in \mathbb{Z}$ and $2 + z = 8 \in \mathbb{Z}$ are not primes" (carrying over the values from $z = 6$). At $z = 4$, one has $2 - 4 = -2$, which is prime in $\mathbb{Z}$, and $2 + 4 = 6$, which is composite (as used on line 3161 in $(1 + i_4)^2 = 6 i_4$). Because $2 + 4 = 6$ is composite, $2 \pm 4$ are still not both prime, so $\mathbb{Z}[i_4]$ genuinely witnesses sharpness of $|z| \ge 6$.
  - **Counterexample / verification**: `Papers.arxiv_2411_00649.counterexample_example_z4_two_sub_prime` (`Papers/arxiv-2411.00649/NonFactorial.lean`) proves $2 - 4 = -2$, `Prime (2 - (4 : ℤ))`, $2 + 4 = 6$, and `¬Prime (2 + (4 : ℤ))`.
  - **Amended formalization**: `Papers.arxiv_2411_00649.example_z4_not_irred` and `Papers.arxiv_2411_00649.uniqueFactorizationMonoid_zRing_four` (`Papers/arxiv-2411.00649/NonFactorial.lean`) establish all explicit factorizations in $\mathbb{Z}[i_4]$ and prove via Euclidean norm division that $\mathbb{Z}[i_4]$ is a unique factorization domain.
- **Discrepancy (b) ($z = 39$, Section 4.8 Example, line 3179)**: From $|\pm 13| < 39 - 2 = 37$, line 3179 writes that "$-13, 13 \in \mathbb{Z}[i_{39}]$ are of type II by" the central-interval lemma of Section 4.7 (`lem_represented_M`, and writes $34 + i_{39}$ for $-34 + i_{39}$). By Definition 4.38 (lines 2421–2423), Type II primes are irregular (reducible in $\mathbb{Z}[i_z]$), whereas the central-interval lemma of Section 4.7 shows that primes $p$ with $|p| < |z| - 2$ are *regular* (irreducible in $\mathbb{Z}[i_z]$, cf. line 2428). Regularity of $\pm 13$ is what entails irreducibility of elements of norm $-169$ and non-factoriality of $\mathbb{Z}[i_{39}]$.
  - **Counterexample**: `Papers.arxiv_2411_00649.not_isTypeIIElem_z39_thirteen` (`Papers/arxiv-2411.00649/NonFactorial.lean`) proves `¬IsTypeIIElem 39 13 ∧ ¬IsTypeIIElem 39 (-13)`.
  - **Amended formalization**: `Papers.arxiv_2411_00649.ex_prime_neq_irreducible` (`Papers/arxiv-2411.00649/NonFactorial.lean`) proves `IsRegularElem 39 13`, `IsRegularElem 39 (-13)`, irreducibility of $5 - i_{39}$, $-34 + i_{39}$, and $13$, non-primality of $13$, and `¬UniqueFactorizationMonoid (ZRing 39)`.

---

### 4. Missing Positivity Condition $0 < \prod_{l=1}^n p_l^{k_l}$ in Proposition 5.3

- **Source location**: Section 5.1, Proposition 5.3 (`Geometry_and_Diophantine_equations_Maximal_rat_circ_point_sets_Chris_Busenhart.tex`, lines 3333–3335, `arXiv:2411.00649v1`).
- **Source statement**: For $z \in \mathbb{N}$, integers $n, k_l > 0$, and pairwise $|p_l|$-distinct non-special irregular primes $p_l = \alpha_l \overline{\alpha_l} \in \mathbb{Z}[i_z]$, let $M = \prod_{l=1}^n p_l^{k_l}$. The proposition asserts that there exists a unit $\varepsilon \in \mathbb{Z}[i_z]$ such that $\varepsilon \prod_{l=1}^n \alpha_l^{k_l}$ is a positive, primitive solution to $x^2 + zxy + y^2 = M$.
- **Note**: Irregular primes $p_l \in \mathbb{Z}$ in the paper include negative primes (for example $p_1 = -7 = (4 - i_6)\overline{(4 - i_6)}$ in $\mathbb{Z}[i_6]$, line 2454; see also line 3357). Without requiring $M = \prod_{l=1}^n p_l^{k_l} > 0$ (which is implicitly needed when line 3340 applies Corollary 4.31), $M$ can be negative while $z \ge 0$, in which case $x^2 + zxy + y^2 \ge 0 > M$ for all $x, y \ge 0$, so no positive solution exists.
- **Counterexample**: `Papers.arxiv_2411_00649.counterexample_theo_4_miniatur_neg_M` (`Papers/arxiv-2411.00649/PrimitiveSolutions.lean`) verifies at $z = 6$, $n = 1$, $k_1 = 1$, $p_1 = -7$, and $\alpha_1 = 4 - i_6 \in \mathbb{Z}[i_6]$ that all hypotheses of Proposition 5.3 hold while $x^2 + 6xy + y^2 = -7$ admits no positive solution.
- **Amended formalization**: `Papers.arxiv_2411_00649.theo_4_miniatur_prim` (`Papers/arxiv-2411.00649/PrimitiveSolutions.lean`) proves primitivity of $\prod_i \alpha_i^{k_i}$ unconditionally for all $z \in \mathbb{Z}$, and `Papers.arxiv_2411_00649.theo_4_miniatur` proves existence (and uniqueness of $\varepsilon$ when $n \ge 1$) of a positive primitive solution under $0 < \prod_{l=1}^n p_l^{k_l}$.

---

### 5. Opposite-Sign Primes $p_j = 5 n_j \pm 1$ in the Section 5.2 Corollary

- **Source location**: Section 5.2, `Geometry_and_Diophantine_equations_Maximal_rat_circ_point_sets_Chris_Busenhart.tex`, lines 3600–3602 (unlabelled Corollary, `arXiv:2411.00649v1`).
- **Source statement**: For $M = 5^r (\prod_{l=1}^n p_l^{k_l}) \in \mathbb{N} \setminus \{0, 1\}$ with $n \in \mathbb{N}$, $k_j \in \mathbb{N} \setminus \{0\}$, $r \in \{0, 1\}$, and "pairwise different primes" $p_j \in \mathbb{Z}$ of the form $5 n_j + 1$ or $5 n_j - 1$ ($n_j \in \mathbb{Z}$), the corollary asserts that there are $\lceil 2^{n-1} \rceil$ positive, primitive solutions to $x^2 + 3xy + y^2 = M$.
- **Note**: Throughout Section 5.2 (the prime characterization theorem, line 3548; `theo_char_primes_3`), primes $p \in \mathbb{Z}$ include negative primes, and both $p$ and $-p$ have the form $5m \pm 1$ whenever $p \equiv \pm 1 \pmod{5}$. Requiring $p_1, \dots, p_n$ only to be pairwise distinct in $\mathbb{Z}$ rather than having pairwise distinct absolute values $|p_i| \ne |p_j|$ (as required in Theorem 5.4, line 3351, or equivalently restricting to positive primes $p_j > 0$) allows opposite-sign pairs $(p, -p)$ that represent the same prime up to sign in $\mathbb{Z}[i_3]$ and merge into a single prime-power factor.
- **Counterexample**: `Papers.arxiv_2411_00649.counterexample_coro_z3_signed_primes` (`Papers/arxiv-2411.00649/ZRingThree.lean`) takes $r = 0$, $n = 2$, $p = ![11, -11]$ ($11 = 5 \cdot 2 + 1$, $-11 = 5 \cdot (-2) - 1$), and $k = ![2, 2]$, giving $M = 14641 > 1$, where all stated hypotheses hold with $p_1 \ne p_2$, yet `(posPrimSolPairs 3 14641).ncard = 1 ≠ 2 = ⌈2^(2-1)⌉`.
- **Amended formalization**: `Papers.arxiv_2411_00649.coro_z3_solutions` (`Papers/arxiv-2411.00649/ZRingThree.lean`) adds `Pairwise (fun i j ↦ |p i| ≠ |p j|)` (which holds automatically for pairwise distinct positive primes), and `Papers.arxiv_2411_00649.coro_z3_solutions_complete` provides the intrinsic classification for every integer $M > 1$ in terms of its positive prime divisors.

## Source & Attribution

- **Title**: *Geometric Aspects to Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings*
- **Author(s)**: Chris Busenhart
- **Copyright**: Copyright © 2024 Chris Busenhart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.00649 (`arXiv:2411.00649v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage (`arXiv:2411.00649v1`)**: Formalizes Sections 2 through 6 of the preprint, including the algebraic theory of $z$-rings $\mathbb{Z}[i_z]$ and their real extensions $\mathbb{R}[i_z]$, level sets $S_M$ and path-connected branches, imaginary-unit multiplication operators $\mathrm{I}_+$ and $\mathrm{I}_-$, subbranch partitions and local Diophantine solvability criteria, the classification of unit groups $(\mathbb{Z}[i_z])^\times$ for all $z \in \mathbb{Z}$, regular/irregular/Type I/Type II/special prime classifications, non-factoriality criteria and Euclidean factoriality of $\mathbb{Z}[i_4]$ and $\mathbb{Z}[i_3]$, exact counts $\lceil 2^{n-1} \rceil$ and obstructions for unordered positive primitive solution pairs of $x^2 + zxy + y^2 = M$ (and the specialization $z = 3$), and the elementary congruence arguments of Section 6.
- **Statement discrepancies & closing remark**:
  - Five minor statement/example discrepancies in `arXiv:2411.00649v1` (boundary vanishing at $n = 0, \gamma = \alpha$ in Lemma 4.22, square-norm unit non-uniqueness on the axes in Corollary 4.31, arithmetic/type-label slips in the Section 4.8 examples at $z = 4$ and $z = 39$, missing positivity $0 < \prod_{l=1}^n p_l^{k_l}$ in Proposition 5.3, and opposite-sign primes $p_j = 5n_j \pm 1$ in the Section 5.2 corollary) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.
  - In the closing prose remark of Section 4.8 (lines 3191–3192), the paper observes that infinitely many unique factorization domains $\mathbb{Z}[i_z]$ would require infinitely many cousin prime pairs $(p, p + 4)$ and cites an unrefereed 2005 manuscript for the infinitude of cousin primes. Because the infinitude of cousin primes remains an open special case of Polignac's conjecture, `NonFactorial.lean` proves the unconditional necessary implication `{z : ℤ | UniqueFactorizationMonoid (ZRing z)}.Infinite → {p : ℤ | Prime p ∧ Prime (p + 4)}.Infinite` (`infinite_cousin_primes_of_infinite_ufd_zRing`) without assuming cousin-prime infinitude.

## Mathematical Carriers

- **Integer and real $z$-rings**: `ZRing (z : ℤ) := QuadraticAlgebra ℤ (-1) z` and `RealZRing (z : ℤ) := QuadraticAlgebra ℝ (-1) (z : ℝ)`, equipped with `star` conjugation, `QuadraticAlgebra.norm` ($a^2 + z ab + b^2$), faithful $2 \times 2$ real matrix embedding `matrixEmbed`, and coordinate plane equivalence `toPlane (z : ℤ) : RealZRing z ≃ ℝ × ℝ`.
- **Unordered Diophantine solution pairs**: `Sym2 ℤ` (`solPair α = s(α.re, α.im)`), identifying $(x, y)$ with $(y, x)$ via mirror conjugation $\widetilde{\alpha} = i_z \overline{\alpha}$ in `posSolPairs z M` and `posPrimSolPairs z M`.
- **Factoriality hypotheses**: Stated directly on Mathlib's `UniqueFactorizationMonoid (ZRing z)`, instantiated unconditionally on `ZRing 4` (`uniqueFactorizationMonoid_zRing_four`) and `ZRing 3` (`uniqueFactorizationMonoid_zRing_three`), and refuted for `ZRing 39` (`ex_prime_neq_irreducible`) and whenever $|z| \ge 6$ with $2 \pm z$ not both prime (`theo_not_uniqe_factor_domain`).

## Module Map

- [`Papers/arxiv-2411.00649.lean`](Papers/arxiv_2411_00649/) — Umbrella module re-exporting all 10 leaf modules.
- [`ZRings.lean`](Papers/arxiv_2411_00649/ZRings.lean) — Sections 2, 3, 4.1, and Section 4.2 definitions (`ZRing`, `prop_ring`, `conj_properties`, `Nz_lemma`, `matrixEmbed`, `isDomain_zRing_iff`, `mirrorConj`, `lemma_mirror`, `orientedArea`, `lemma_oriented_area`, `lem_isomorphy`, `zRing_iso_quotient_poly`, `RealZRing`, `levelSet`, `IsBranch`, `ex_non_neg_sol`, `ex_level_set`, `ex_unit_ellipse`, `lem_orient_prod_zero`, `lem_at_most_two_solutions`, `Ipos`, `Ineg`).
- [`Subbranches.lean`](Papers/arxiv_2411_00649/Subbranches.lean) — Sections 4.2 and 4.3 (first half) (`fact_area`, `proposition_prop_iz`, `ex_mult_with_imaginary_unit`, `ex_properties_In`, `coro_In`, `subbranch`, `closedBranch`, `fact_ineq_concave`, `lem_branch_rules`, `lem_sub_closed_branch`).
- [`BranchPartitions.lean`](Papers/arxiv_2411_00649/BranchPartitions.lean) — Section 4.3 (second half) (`lem_orientation_and_approx`, `lem_dist1`, `lem_uniqueness`, `lem_dist2`, `lem_construct_containing_subbranch`, `prop_part_of_branches`, `coro_neg_partition`).
- [`LocalSolutions.lean`](Papers/arxiv_2411_00649/LocalSolutions.lean) — Section 4.3 local solution theorems and Section 4.4 (`theo_local_branch`, `theo_no_solution`, `coro_pos_sol`, `example_exist_sol`, `theorem_units`, `example_units_z3`, `coro_z_eq_three_sol_neg_one`, `exa_z39`).
- [`IrregularPrimes.lean`](Papers/arxiv_2411_00649/IrregularPrimes.lean) — Sections 4.5 and 4.6 (`IsRegularElem`, `IsIrregularElem`, `IsTypeIElem`, `IsTypeIIElem`, `IsSpecialElem`, `lemma_ir_and_reg_primes`, `example_primes_Gaussian`, `example_z6_pm3_pm7`, `example_primes_z123`, `lem_trinity_divisability`, `prop_norm_prime_argument`, `coro_solvability_pm_p`, `theo_prime_type_I`, `primes_if_uniq_factor_domain`).
- [`SpecialPrimes.lean`](Papers/arxiv_2411_00649/SpecialPrimes.lean) — Section 4.7 (`lemma_associate`, `lem_represented_M`, `example_z6_range_not_represented`, `coro_regular_p`, `theorem_special_primes`).
- [`NonFactorial.lean`](Papers/arxiv_2411_00649/NonFactorial.lean) — Section 4.8 (`lemma_irred_elem`, `theo_not_uniqe_factor_domain`, `example_z4_not_irred`, `uniqueFactorizationMonoid_zRing_four`, `ex_prime_neq_irreducible`, `not_isTypeIIElem_z39_thirteen`, `infinite_cousin_primes_of_infinite_ufd_zRing`).
- [`PrimitiveSolutions.lean`](Papers/arxiv_2411_00649/PrimitiveSolutions.lean) — Section 5.1 (`prop_3_miniatur`, `example_pos_sol_49`, `theo_4_miniatur_prim`, `theo_4_miniatur`, `not_isPrimSolution_of_isRegularElem_dvd`, `theo_main_count`, `theo_main`).
- [`ZRingThree.lean`](Papers/arxiv_2411_00649/ZRingThree.lean) — Section 5.2 (`uniqueFactorizationMonoid_zRing_three`, `theo_char_primes_3`, `isRegularElem_three_iff`, `coro_z3_solutions`, `coro_z3_solutions_complete`).
- [`Attachment.lean`](Papers/arxiv_2411_00649/Attachment.lean) — Section 6 (`lem_represent_p_neg_p`, `prop_mod_sol`, `prop_mod_sol_prod`).
