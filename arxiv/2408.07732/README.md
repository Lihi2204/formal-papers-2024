# A Note About Solvable and Non-Solvable Finite Groups of the Same Order Type (`arXiv:2408.07732v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Peter Müller's paper *A note about solvable and non-solvable finite groups of the same order type* (`arXiv:2408.07732v1`), constructing a solvable finite group $G$ and a non-solvable finite group $H$ of common order $2^{13} \cdot 3^4 \cdot 7^3 = 227{,}598{,}336$ and exponent $168$ with identical element-order multiplicity functions (*order types*), answering negatively John G. Thompson's 1987 question (Kourovka Notebook, Problem 12.37).

## Formalization Notes

None.

All definitions, group descriptions and orders in Table 1, exact group exponents ($42, 168, 84, 21, 12, 84, 168$, with $\mathrm{exp}(G) = \mathrm{exp}(H) = 168$), perfection of the derived subgroup $S_7' \cong \mathrm{PSL}_2(\mathbb{F}_7)$, divisor-by-divisor exponent-type identities across all sixteen positive divisors of $168$, and the common cardinality $2^{13} \cdot 3^4 \cdot 7^3 = 227{,}598{,}336$ in `order_type.tex` (`arXiv:2408.07732v1`) were verified in Lean 4 without requiring any statement modifications.

## Source & Attribution

- **Title**: *A note about solvable and non-solvable finite groups of the same order type*
- **Author(s)**: Peter Müller (Institute of Mathematics, University of Würzburg)
- **Source**: [https://arxiv.org/abs/2408.07732](https://arxiv.org/abs/2408.07732) (formalized version: [`arXiv:2408.07732v1`](https://arxiv.org/abs/2408.07732v1), 2024-08-14; compiled source `order_type.tex`)
- **Copyright**: Copyright © 2024 Peter Müller (retained by the original author under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2408_07732.lean` and `Papers/arxiv_2408_07732/*.lean`) and accompanying `README.md` files are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, group constructions, computer-algebra checks, and theorems were translated into Lean 4 declarations with machine-checked proofs. Nothing in this formalization implies endorsement by, or affiliation with, the original author or copyright holder.

## Scope

Every formalizable definition, finite group construction, structural property, computer-assisted calculation (`verification.sage`), and theorem in the compiled manuscript `order_type.tex` (stopping strictly at `\end{document}`) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no axiomatized external pillars, and no open-conjecture hypotheses.

- **Canonical algebraic realizations of $S_1, \dots, S_7$**: All seven small groups in Table 1 are realized explicitly as concrete semidirect products, direct products, and projective matrix groups over finite fields and modular rings (`TauCeti.AffineGroup (GaloisField 2 3)`, `SplitMetacyclicGroup`, `SemidirectProduct`, `DihedralGroup 4`, `QuaternionGroup 2`, `QuaternionGroup 4`, `alternatingGroup (Fin 4)`, and `PGL(2, ZMod 7)`), with machine-checked cardinalities, solvability or non-solvability, exact group exponents ($42, 168, 84, 21, 12, 84, 168$), and closed-form exponent types $e_{S_i}(n) = |\{g \in S_i \mid g^n = 1\}|$ across all $n \in \mathbb{N}$.
- **In-kernel verification of the computer-algebra computation**: Rather than assuming external SageMath/GAP/Magma output, the exact values of $e_{S_1}(d), \dots, e_{S_7}(d)$ across all sixteen positive divisors $d \mid 168$, the exponent $\mathrm{lcm}$ checks, and the divisor product identity
  $$e_{S_1}(n) \cdot e_{S_2}(n) \cdot e_{S_3}(n) = e_{S_4}(n) \cdot e_{S_5}(n) \cdot e_{S_6}(n) \cdot e_{S_7}(n)$$
  are proved directly inside Lean 4.
- **Möbius-inversion transfer and Thompson's problem**: Combining the divisor product identity with `Monoid.exponentType_prod`, `Group.orderType_eq_iff_exponentType_eq`, and the perfection of $[S_7, S_7] \simeq^* \mathrm{PSL}_2(\mathbb{F}_7)$ yields $o_G = o_H$, solvability of $G$, non-solvability of $H$, and the negative resolution `MullerOrderType.not_forall_isSolvable_of_orderType_eq` of Thompson's 1987 problem.

## Module Organization

General order-type, exponent-type, Möbius-inversion, and semidirect-product counting infrastructure is imported from `PaperLib.GroupTheory.Order.OrderType` and `PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic`. Paper-specific constructions and theorems live in namespace `MullerOrderType` under `Papers/arxiv_2408_07732/` (exported via [`Papers/arxiv_2408_07732.lean`](Papers/arxiv_2408_07732/)):

| Module | Contents |
|:--- |:--- |
| [`FactorsS1S2.lean`](Papers/arxiv_2408_07732/FactorsS1S2.lean) | Constructions, cardinalities ($168$ and $1008$), solvability, exact exponents ($42$ and $168$), and exponent types of $S_1 = C_2^3 \rtimes (C_7 \rtimes C_3)$ (`SmallGroup(168, 43)`) and $S_2 = C_7 \rtimes (C_3 \times (C_3 \rtimes Q_{16}))$ (`SmallGroup(1008, 289)`). |
| [`FactorS3.lean`](Papers/arxiv_2408_07732/FactorS3.lean) | Construction, cardinality ($1344$), solvability, exact exponent ($84$), and exponent type of $S_3 = C_7 \rtimes (((C_4 \times D_8) \rtimes C_2) \rtimes C_3)$ (`SmallGroup(1344, 6967)`). |
| [`FactorsH.lean`](Papers/arxiv_2408_07732/FactorsH.lean) | Constructions, cardinalities ($21$, $96$, and $336$), solvability, exact exponents ($21$, $12$, and $84$), and exponent types of $S_4 = C_7 \rtimes C_3$ (`SmallGroup(21, 1)`), $S_5 = C_{12} \times Q_8$ (`SmallGroup(96, 166)`), and $S_6 = C_7 \rtimes (C_4 \times A_4)$ (`SmallGroup(336, 136)`). |
| [`S7PGL27.lean`](Papers/arxiv_2408_07732/S7PGL27.lean) | Cardinality ($336$), derived-subgroup isomorphism $[S_7, S_7] \simeq^* \mathrm{PSL}_2(\mathbb{F}_7)$, perfection of $[S_7, S_7]$, non-solvability, Cayley–Hamilton Lucas-alpha parametrization, exact exponent ($168$), and exponent type of $S_7 = \mathrm{PGL}_2(\mathbb{F}_7)$ (`SmallGroup(336, 208)`). |
| [`Main.lean`](Papers/arxiv_2408_07732/Main.lean) | Direct products $G = S_1 \times S_2 \times S_3$ and $H = S_4 \times S_5 \times S_6 \times S_7$, order $2^{13} \cdot 3^4 \cdot 7^3 = 227{,}598{,}336$, exact exponents $168$, residue-modulo-exponent and positive-integer order-type characterizations, solvability of $G$, non-solvability of $H$, divisor product identity, $o_G = o_H$, `muller_main_theorem`, and `not_forall_isSolvable_of_orderType_eq`. |

## Source-to-Lean Correspondence

| Source Location (`order_type.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Abstract (lines 25–39): common order $2^{13} \cdot 3^4 \cdot 7^3 = 227{,}598{,}336$, solvable $G$, non-solvable $H$, $o_G = o_H$ | `MullerOrderType.mullerG_natCard`, `MullerOrderType.mullerG_natCard_factored`, `MullerOrderType.mullerH_natCard`, `MullerOrderType.mullerH_natCard_factored`, `MullerOrderType.muller_counterexample_summary` | `Main.lean` |
| §1 (lines 42–44): order type $o_G : \mathbb{N}_{>0} \to \mathbb{N}$ | `Monoid.orderType`, `MullerOrderType.orderType_pos_eq_iff_orderType_eq` | `PaperLib.GroupTheory.Order.OrderType`, `Main.lean` |
| §1 (lines 46–50): Thompson's 1987 question (Kourovka Problem 12.37) | `MullerOrderType.not_forall_isSolvable_of_orderType_eq` | `Main.lean` |
| §1, Table 1 (lines 67–81): groups $S_1, \dots, S_7$ and orders | `MullerOrderType.S1`–`MullerOrderType.S7`, `MullerOrderType.s1_natCard`–`MullerOrderType.s7_natCard` | `FactorsS1S2.lean`, `FactorS3.lean`, `FactorsH.lean`, `S7PGL27.lean` |
| §1, Theorem 1 (lines 83–87): $G = S_1 \times S_2 \times S_3$, $H = S_4 \times S_5 \times S_6 \times S_7$, $o_G = o_H$, $G$ solvable, $H$ not solvable | `MullerOrderType.MullerG`, `MullerOrderType.MullerH`, `MullerOrderType.mullerG_orderType_eq_mullerH`, `MullerOrderType.mullerG_orderType_pos_eq_mullerH`, `MullerOrderType.mullerG_isSolvable`, `MullerOrderType.mullerH_not_isSolvable`, `MullerOrderType.muller_main_theorem` | `Main.lean` |
| §2 (lines 89–95): exponent type $e_X$, $o_X = o_Y \iff e_X = e_Y$, $e_{X \times Y} = e_X \cdot e_Y$ | `Monoid.exponentType`, `Group.orderType_eq_iff_exponentType_eq`, `MullerOrderType.orderType_pos_eq_iff_exponentType_pos_eq`, `Monoid.exponentType_prod` | `PaperLib.GroupTheory.Order.OrderType`, `Main.lean` |
| §2 (lines 96–98): $e_X(n)$ depends only on $n \bmod \mathrm{exp}(X)$ and $e_X(n) = e_X(\gcd(n, \mathrm{exp}(X)))$ | `MullerOrderType.exponentType_eq_mod_exponent`, `Monoid.exponentType_eq_gcd_exponent` | `Main.lean`, `PaperLib.GroupTheory.Order.OrderType` |
| §2 (lines 100–102): $G$ solvable; $H$ not solvable since $S_7' = \mathrm{PSL}_2(7)$ is perfect | `MullerOrderType.s1_isSolvable`–`MullerOrderType.s3_isSolvable`, `MullerOrderType.mullerG_isSolvable`, `MullerOrderType.s7_commutator_eq_range_toPGL`, `MullerOrderType.s7DerivedEquivPSL`, `MullerOrderType.s7_derived_isPerfect`, `MullerOrderType.s7DerivedToMullerHDerived`, `MullerOrderType.s7DerivedToMullerHDerived_injective`, `MullerOrderType.mullerH_not_isSolvable` | `FactorsS1S2.lean`, `FactorS3.lean`, `S7PGL27.lean`, `Main.lean` |
| §2 (lines 104–110, 120–136): exponents $168$ and divisor-by-divisor equality $\prod_{i=1}^3 e_{S_i}(n) = \prod_{j=4}^7 e_{S_j}(n)$ | `MullerOrderType.s1_exponent`–`MullerOrderType.s7_exponent`, `MullerOrderType.lcm_exponents_G`, `MullerOrderType.lcm_exponents_H`, `MullerOrderType.mullerG_exponent`, `MullerOrderType.mullerH_exponent`, `MullerOrderType.prod_exponentType_factors_eq_of_dvd`, `MullerOrderType.prod_exponentType_factors_eq`, `MullerOrderType.mullerG_exponentType_eq_mullerH` | `FactorsS1S2.lean`, `FactorS3.lean`, `FactorsH.lean`, `S7PGL27.lean`, `Main.lean` |
