module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh, "A question of Erd\"{o}s on
   $3$-powerful numbers and an elliptic curve analogue of the Ankeny-Artin-Chowla conjecture",
   arXiv:2404.03970, https://arxiv.org/abs/2404.03970. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03970.AnkenyArtinChowla
public import Papers.arxiv_2404_03970.PowerfulNumbers
public import Papers.arxiv_2404_03970.ReductionOrder
public import Papers.arxiv_2404_03970.TheoremOneOne
public import Papers.arxiv_2404_03970.WeierstrassDenominators

/-!
# Formalization of P. G. Walsh (`arXiv:2404.03970`)

This top-level module re-exports the Lean 4 formalization of P. G. Walsh,
*A question of Erd\H{o}s on $3$-powerful numbers and an elliptic curve analogue of the
Ankeny-Artin-Chowla conjecture* (`arXiv:2404.03970`):

- `Papers.arxiv_2404_03970.PowerfulNumbers` (Section 1 & Section 2): equivalence between
  pairwise coprime $3$-powerful solutions to $a + b = c$ and cubic equations
  $a x^3 + b y^3 = c z^3$ with radical divisibility (`IsThreePowerfulTriple`,
  `exists_threePowerfulTriple_iff_cubic`, `isThreePowerfulTriple_of_prime_pow_cubic`), explicit
  lowest-terms descent `(x, y, z_0)` from $(u/d^2, v/d^3)$ on $Y^2 = X^3 - 432 m^2$
  (`walshR1`, `walshR2`, `walshTriple`, `walshTriple_spec_of_cubeFree`,
  `walshTriple_prime_pow_four`, `walshTriple_prime_pow_five`, `walshTriple_squarefree_pow_four`),
  and birational inversion proving injectivity (`walshBirationalX`, `walshBirationalY`,
  `walshTriple_injective`).
- `Papers.arxiv_2404_03970.WeierstrassDenominators` (Sections 1–3): canonical lowest-terms
  rational coordinate representation $(u/d^2, v/d^3)$ on $Y^2 = X^3 + B$ (`shortWeierstrassCurve`,
  `walshCurve2`, `walshCurve4`, `pointDenom`, `pointNumX`, `pointNumY`,
  `point_coords_lowest_terms`),
  characterization via $p$-adic valuations, and subgroup closure of the kernel of reduction
  $E_1(\mathbb{Q}, p)$ (`inKernelOfReduction`, `inKernelOfReduction_add`,
  `inKernelOfReduction_zsmul`).
- `Papers.arxiv_2404_03970.ReductionOrder` (Section 2): proof that $(3 p) P \in
  E_1(\mathbb{Q}, p)$ for every odd prime $p$ and every rational point $P$ on
  $E_{p,2} : Y^2 = X^3 - 432 p^2$ (`inKernelOfReduction_three_mul_prime_smul`), and the squarefree
  gluing extension (`inKernelOfReduction_three_mul_squarefree_smul`).
- `Papers.arxiv_2404_03970.TheoremOneOne` (Theorem 1.1 & Section 2): Theorem 1.1 constructing
  infinitely many pairwise distinct, pairwise coprime integer solutions to
  $x^3 + y^3 = p^4 z^3$ and pairwise coprime $3$-powerful triples from $(3 p k) P$ ($k \ge 1$)
  whenever $E_{p,2}$ has positive Mordell--Weil rank (`walsh_theorem_1_1_from_point`,
  `walsh_theorem_1_1`), and the squarefree gluing extension including $m = 35$
  (`walsh_squarefree_solutions`, `walsh_squarefree_thirty_five`).
- `Papers.arxiv_2404_03970.AnkenyArtinChowla` (Section 3): the classical Ankeny--Artin--Chowla
  conjecture (`AnkenyArtinChowlaConjecture`), Mordell's $p \equiv 3 \pmod 4$ extension
  (`MordellAACConjecture`), the unit-power equivalence (`prime_dvd_pellFourSeqN_iff`,
  `ankenyArtinChowla_iff_unit_power`), Conjecture 3.1 (EC-AAC) for $E_{p,2}$ and $E_{p,4}$
  (`ECAACForCurve2`, `ECAACForCurve4`, `EllipticCurveAACConjecture`), Diophantine descent to
  $x^3 + y^3 = p^4 z^3$ and $x^3 + y^3 = p^5 z^3$ (`walsh_ec_aac_diophantine_solutions`), and
  verification of the composite discriminant example $d = 46$
  (`composite_discr_forty_six_fundamental_unit`).

All theorems in this formalization are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`); open conjectures (classical AAC, Mordell's
extension, and Conjecture 3.1 EC-AAC) are formalized as explicit `Prop` definitions.
-/

@[expose] public section

namespace Papers.arxiv_2404_03970

end Papers.arxiv_2404_03970
