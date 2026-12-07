# A question of Erdős on $3$-powerful numbers and an elliptic curve analogue of the Ankeny-Artin-Chowla conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of P. G. Walsh, *A question of Erdős on $3$-powerful numbers and an elliptic curve analogue of the Ankeny-Artin-Chowla conjecture* (`arXiv:2404.03970`).

## Source & Attribution

- **Title**: *A question of Erd\"{o}s on $3$-powerful numbers and an elliptic curve analogue of the Ankeny-Artin-Chowla conjecture*
- **Author(s)**: P. G. Walsh
- **Copyright**: Copyright © 2024 P. G. Walsh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03970 (`arXiv:2404.03970v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical theorems in the paper—including the equivalence between pairwise coprime $3$-powerful solutions to $a + b = c$ and radical-divisibility cubic equations, the explicit lowest-terms rational-point descent on $Y^2 = X^3 - 432 m^2$ and its birational injectivity, the $p$-adic reduction order $(3p) P \in E_1(\mathbb{Q}, p)$ on $E_{p,2} : Y^2 = X^3 - 432 p^2$, Theorem 1.1 producing infinitely many pairwise coprime integer solutions to $x^3 + y^3 = p^4 z^3$ from $(3pk) P$ ($k \ge 1$) when $E_{p,2}$ has positive Mordell–Weil rank, the squarefree gluing extension (including $m = 35$), the equivalence between the classical Ankeny–Artin–Chowla conjecture and its unit-power and arbitrary quadratic-unit formulations, and the composite discriminant verification $d = 46$—are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Open conjectures discussed in Section 3 (the 1952 Ankeny–Artin–Chowla conjecture, Mordell's $p \equiv 3 \pmod 4$ extension, and Conjecture 3.1 EC-AAC for $E_{p,2}$ and $E_{p,4}$) are formalized as explicit `Prop` definitions rather than axioms. Historical remarks and computational heuristics in Sections 1 and 3 (Adam Logan's $3$-Selmer heuristic for $p \equiv 4, 7, 8 \pmod 9$, Reinhart's counterexample prime to Mordell's extension—noted on `MordellAACConjecture`—and the numerical search on $E_{1349,4}$) are unproved prose remarks and numerical observations in the paper.

## Module Structure

| Paper Section / Result | Lean 4 Module | Key Declarations |
|---|---|---|
| Section 1: $3$-powerful triples $a + b = c$ and $a x^3 + b y^3 = c z^3$ | [`PowerfulNumbers.lean`](Papers/arxiv_2404_03970/PowerfulNumbers.lean) | `IsThreePowerfulTriple`, `exists_threePowerfulTriple_iff_cubic`, `isThreePowerfulTriple_of_prime_pow_cubic` |
| Sections 1–2: Lowest-terms descent $(u/d^2, v/d^3) \mapsto (x, y, z_0)$ and birational inverse | [`PowerfulNumbers.lean`](Papers/arxiv_2404_03970/PowerfulNumbers.lean) | `walshR1`, `walshR2`, `walshTriple`, `walshTriple_spec_of_cubeFree`, `walshTriple_prime_pow_four`, `walshTriple_prime_pow_five`, `walshTriple_squarefree_pow_four`, `walshBirationalX`, `walshBirationalY`, `walshTriple_injective` |
| Sections 1–3: Short Weierstrass denominators $(u/d^2, v/d^3)$ and kernel of reduction $E_1(\mathbb{Q}, p)$ | [`WeierstrassDenominators.lean`](Papers/arxiv_2404_03970/WeierstrassDenominators.lean) | `shortWeierstrassCurve`, `walshCurve2`, `walshCurve4`, `pointDenom`, `pointNumX`, `pointNumY`, `point_coords_lowest_terms`, `inKernelOfReduction`, `inKernelOfReduction_add`, `inKernelOfReduction_zsmul` |
| Section 2 ($p = 2$ extension): Kernel closure for all primes and $2$-adic reduction order | [`TwoAdicKernel.lean`](Papers/arxiv_2404_03970/TwoAdicKernel.lean) | `inKernelOfReduction_add_of_prime`, `inKernelOfReduction_zsmul_of_prime`, `two_smul_inKernel_of_two_dvd_squarefree` |
| Section 2: Reduction order $(3p)P \in E_1(\mathbb{Q}, p)$ and squarefree divisibility | [`ReductionOrder.lean`](Papers/arxiv_2404_03970/ReductionOrder.lean) | `walshCurve2_nat_eq`, `inKernelOfReduction_three_mul_prime_smul`, `inKernelOfReduction_three_mul_squarefree_smul`, `squarefree_dvd_pointDenom_three_mul_smul` |
| Theorem 1.1 & Section 2: Infinitely many coprime solutions and squarefree gluing ($m = 35$) | [`TheoremOneOne.lean`](Papers/arxiv_2404_03970/TheoremOneOne.lean) | `walsh_theorem_1_1_from_point`, `walsh_theorem_1_1`, `walsh_squarefree_solutions`, `walsh_squarefree_thirty_five` |
| Section 3: Classical AAC conjecture, unit equivalences, Conjecture 3.1 (EC-AAC), and $d = 46$ | [`AnkenyArtinChowla.lean`](Papers/arxiv_2404_03970/AnkenyArtinChowla.lean) | `AnkenyArtinChowlaConjecture`, `MordellAACConjecture`, `prime_dvd_pellFourSeqN_iff`, `ankenyArtinChowla_iff_unit_power`, `ankenyArtinChowla_iff_quadratic_unit`, `ECAACForCurve2`, `ECAACForCurve4`, `EllipticCurveAACConjecture`, `walsh_ec_aac_diophantine_solutions`, `composite_discr_forty_six_fundamental_unit` |
