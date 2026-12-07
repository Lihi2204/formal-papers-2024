# The Structure of Rough Sets Defined by Reflexive Relations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Jouni Järvinen, Sándor Radeleczki
- **Source**: `arXiv:2412.10863v2` (*International Journal of Approximate Reasoning* 185 (2025), 109471)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only

## Formalization Notes

All references below are to the compiled LaTeX text of `main.tex` (`arXiv:2412.10863`)
(`arXiv:2412.10863`, *The structure of rough sets defined by reflexive relations*, by Jouni
Järvinen and Sándor Radeleczki).

---

### 1. Section 2, `Exa:set_operations` (line 413): Meet Formula Second Coordinate

- **Source location**: `main.tex` (`arXiv:2412.10863`), lines 411–414.
- **Note**: The meet equation writes
  $$((X^\DOWN, X^\UP) \wedge (Y^\DOWN, Y^\UP)) = (X^\DOWN \cap Y^\DOWN, (X^\UP \cap Y^\UP)^{\Down\UP}) = ((X \cap Y)^\DOWN, (X^{\UP\Down} \cup Y^{\UP\Down})^\UP),$$
  using union (`\cup`) instead of intersection (`\cap`) inside the second coordinate on line 413.
- **Formal counterexample**: Let $U = \mathrm{Bool}$ with the equality relation `R x y := (x = y)`
  (which is reflexive, symmetric, and transitive), $X = \{\mathrm{true}\}$, and
  $Y = \{\mathrm{false}\}$. Then $(X^{\UP\Down} \cup Y^{\UP\Down})^\UP = \mathrm{Bool}$, whereas
  $(X^\UP \cap Y^\UP)^{\Down\UP} = \emptyset$. This is proved in
  `RoughSet.errata_exa_set_operations_meet_counterexample` (`RoughCompletion.lean`).
- **Formalized statement**: Replacing `\cup` by `\cap` yields
  $(X^\DOWN \cap Y^\DOWN, (X^\UP \cap Y^\UP)^{\Down\UP}) = ((X \cap Y)^\DOWN, (X^{\UP\Down} \cap Y^{\UP\Down})^\UP)$,
  proved for every binary relation `R` in `RoughSet.roughSet_inf_eq_repaired`
  (`RoughCompletion.lean`).

---

### 2. Section 3, `exa:no_join_irreducibles` (lines 992–993): Dyadic Neighborhood Splitting

- **Source location**: `main.tex` (`arXiv:2412.10863`), lines 992–993.
- **Note**: For $U = \mathbb{N}_+ = \{1, 2, 3, \dots\}$ and $R(n) = [n]_{2^{\lfloor \lg n \rfloor}}$,
  the text states that each $R(n)$ splits into $R(2n) \cup R(2n+2)$ when $n$ is even and into
  $R(2n-1) \cup R(2n+1)$ when $n$ is odd. At $n = 1$ (odd), $2n - 1 = 1$, so the formula yields
  $R(1) \cup R(3)$ rather than a strict partition into smaller classes. Moreover, for every $n \ge 4$,
  $2n$ and $2n+2$ (respectively $2n-1$ and $2n+1$) lie in modulus $2^{\lfloor \lg n \rfloor + 1}$,
  whereas the congruence classes do not match $[n]_{2^{\lfloor \lg n \rfloor}}$. For instance,
  $R(4) = [4]_4$ omits $10 \in R(10)$, and $R(5) = [1]_4$ omits $11 \in R(11)$.
- **Formal counterexample**: `RoughSet.errata_exa_no_join_irreducibles_split_false`
  (`IrreduciblesAndAtoms.lean`) proves
  `relNbh noJoinIrredRel 4 ≠ relNbh noJoinIrredRel 8 ∪ relNbh noJoinIrredRel 10` and
  `relNbh noJoinIrredRel 5 ≠ relNbh noJoinIrredRel 9 ∪ relNbh noJoinIrredRel 11`.
- **Formalized statement**: Setting $k = 2^{\lfloor \lg n \rfloor}$, every $n \in \mathbb{N}_+$
  satisfies $2k \le n + k < n + 2k < 4k$, so $R(n)$ splits strictly into
  $R(n + k) \cup R(n + 2k)$ (`RoughSet.relNbh_noJoinIrredRel_eq_union` in
  `IrreduciblesAndAtoms.lean`). Consequently, the main conclusion of `exa:no_join_irreducibles`—that
  $\wp(\mathbb{N}_+)^\Up$ has no completely join-irreducible elements—remains true and is proved in
  `RoughSet.setOf_completeSupIrred_upperApproxSet_flip_noJoinIrredRel_eq_empty`.

---

### 3. Section 1, Introduction Summary of `exa:no_join_irreducibles` (lines 178–180)

- **Source location**: `main.tex` (`arXiv:2412.10863`), lines 176–180.
- **Note**: The introduction writes that in `exa:no_join_irreducibles` the emptiness of
  completely join-irreducible elements in $\wp(U)^\Up$ implies that the set of completely
  join-irreducible elements of $\mathrm{DM(RS)}$ is also empty. On the exact relation `noJoinIrredRel`
  of `exa:no_join_irreducibles`, $\{1\}^\UP = \breve{R}(1) = \{1\} \cup \{2^j + 1 \mid j \ge 1\}$ is
  an atom (hence completely join-irreducible) in $\wp(\mathbb{N}_+)^\UP$, and $1 \notin \mathcal{S}$,
  so $(\{1\}^\DOWN, \{1\}^\UP) = (\emptyset, \{1\}^\UP)$ is both an atom and completely
  join-irreducible in $\mathrm{DM(RS)}$.
- **Formal counterexample**: `RoughSet.isAtom_upperApproxSet_noJoinIrredRel_singleton_one` and
  `RoughSet.errata_intro_no_join_irreducibles_roughDM_atom` (`IrreduciblesAndAtoms.lean`) prove
  that `RoughDM.ofSet noJoinIrredRel {1}` is an atom and completely join-irreducible in
  `RoughDM noJoinIrredRel`.
- **Formalized statement**: To obtain a reflexive relation for which $\mathrm{DM(RS)}$ itself has no
  completely join-irreducible elements and no atoms (as noted in Section 3, lines 1103–1108), one
  may take $U = \mathrm{List}\,\mathrm{Bool}$ with the symmetric prefix-comparability relation
  `prefixRel x y := x <+: y ∨ y <+: x`, where both $\wp(U)^\Up$ and $\wp(U)^\UP$ have no completely
  join-irreducible elements (`RoughSet.setOf_completeSupIrred_roughDM_prefixRel_eq_empty`,
  `RoughSet.setOf_isAtom_roughDM_prefixRel_eq_empty`, `RoughSet.not_isAtomic_roughDM_prefixRel`).

---

### Minor Typographical Notes

The following typographical slips in `main.tex` (`arXiv:2412.10863`) do not affect the
statements formalized and are handled directly in the Lean proofs:

- `lem:rule` (line 533): proof writes $c \in R$ for $c \in \mathsf{R}$.
- `cor:irreducible` (line 651): header writes "for any $x \in U$" where $X \subseteq U$ is meant.
- `lem:singleton_join_irr` (line 689): proof writes $\{x\}^\UP = \{a\}^\UP$ for $\{s\}^\UP = \{a\}^\UP$.
- `exa:no_join_irreducibles`: line 981 writes $R(7) = [4]_4$ for $[7]_4$, and line 987 writes
  $k = 2^3 = 16$ for $k = 2^4 = 16$.
- `prop:spatial` (lines 1261–1285, 1302, 1328): proof indices write $y \in U$ for $y \in Y$,
  $(\{x\}^{\Up\DOWN}, \{x\}^{\Down\UP})$ and $(\{x\}^{\Up\DOWN}, \{x\}^{\Up\DOWN})$ for
  $(\{x\}^{\Up\DOWN}, \{x\}^{\Up\UP})$, and a stray opening parenthesis precedes $\wp(U)^\DOWN$.
- `lem:order_reversing` (lines 1727, 1766–1770): proof writes $\phi$ for $\psi$ and
  $\breve{R}(w_2) \subseteq \breve{R}(x_2)$ for $\breve{R}(w_2) \subseteq \breve{R}(w_1)$.
- `prop:partition_of_J` (line 1946): proof writes $(B \setminus A)^{\Up\DOWN}$ for
  $(B \setminus A)^{\Down\UP}$.
- `thm:characterization` (line 2183): proof writes $\{z\}$ for $\{z\}^\UP$ and $p, g \le g(k)$ for
  $p, q \le g(k)$.
- `Exa:NelsonSimilar` (lines 2301, 2308): display writes $\{124\}$ and $\{1,2\,4\}$ for
  $\{1, 2, 4\}$.

## Source & Attribution

- **Title**: *The structure of rough sets defined by reflexive relations*
- **Author(s)**: Jouni Järvinen, Sándor Radeleczki
- **Copyright**: Copyright © 2025 Jouni Järvinen, Sándor Radeleczki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10863 (`arXiv:2412.10863`); DOI: https://doi.org/10.1016/j.ijar.2025.109471; International Journal of Approximate Reasoning 185 (2025) Article ID 109471
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical definitions, propositions, lemmas, theorems,
corollaries, and separating examples in Sections 2–5 of `arXiv:2412.10863` (as well as the Section 1
claim concerning Example 3.8). Section 6 consists solely of prose concluding remarks.

In addition to the rough-set results themselves, all cited lattice- and order-theoretic foundations
used in the paper are proved directly under standard Lean axioms:

- Completely join-prime elements, Balachandran's theorem in frames, surjective complete-homomorphic
  preservation of complete distributivity, Raney's characterization via Alexandroff-discrete
  topologies, and Davey–Priestley Theorem 10.29 for self-dual algebraic distributive lattices.
- Quasi-Nelson and Nelson algebras, Monteiro's involution `g`, the `J⁻ / J⁰ / J⁺` partition of
  completely join-irreducible elements, and the Järvinen–Radeleczki Kleene interpolation
  characterization of Nelson algebras (together with separating models on the 3-element Kleene
  chain and Cignoli's 7-element butterfly lower-set lattice).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 (Part I): Approximations & `(GC1)`–`(GC7)`, `(2.1)`–`(2.2)`, `(Ref1)`–`(Ref2)` | [`RoughApprox.lean`](Papers/arxiv_2412_10863/RoughApprox.lean) | `RoughSet.relNbh`, `RoughSet.lowerApprox`, `RoughSet.upperApprox`, `RoughSet.LowerApproxSet`, `RoughSet.UpperApproxSet`, `RoughSet.upperApproxSetOrderIsoLowerApproxSetFlip`, `RoughSet.upperApproxSetOrderIsoDualLowerApproxSet` |
| §2 (Part II): `RS`, `S`, `DM(RS)` (`prop:uma_operations`), `Prop:Completion`, `lem:helper`, `lem:rule` | [`RoughCompletion.lean`](Papers/arxiv_2412_10863/RoughCompletion.lean) | `RoughSet.RoughSet`, `RoughSet.singletonSet`, `RoughSet.RoughDM`, `RoughSet.rsToDM`, `RoughSet.RoughDM.orderIsoDedekindCut`, `RoughSet.RoughDM.toProdHom`, `RoughSet.RoughDM.eq_biSup_of_refl` |
| §3 & §1 (lines 176–180): Join-irreducibles, atoms, Examples `exa:JoinRS` & `exa:no_join_irreducibles` | [`IrreduciblesAndAtoms.lean`](Papers/arxiv_2412_10863/IrreduciblesAndAtoms.lean) | `RoughSet.completeSupIrred_upperApproxSet_flip_iff`, `RoughSet.setOf_completeSupIrred_roughDM_eq`, `RoughSet.setOf_isAtom_roughDM_eq`, `RoughSet.joinRSMulOrderIso`, `RoughSet.relNbh_noJoinIrredRel_eq_union`, `RoughSet.not_isAtomic_roughDM_prefixRel` |
| §4 (Part I): Complete distributivity (`prop:completely_distributive`), join-primality, & `nbhdCore` | [`RoughCore.lean`](Papers/arxiv_2412_10863/RoughCore.lean) | `RoughSet.roughDM_completelyDistrib_tfae`, `RoughSet.completeSupPrime_relNbh_tfae`, `RoughSet.nbhdCore`, `RoughSet.completeSupPrimeFlipOrderIsoDualCompleteSupPrime`, `RoughSet.n5TolRel`, `RoughSet.complDistrRel` |
| §4 (Part II): Alexandroff remarks, quasiorder examples, spatiality (`prop:spatial`, `cor:spatial_reflexive`) | [`CompleteDistributivity.lean`](Papers/arxiv_2412_10863/CompleteDistributivity.lean) | `RoughSet.alexandrovDiscrete_isSupSpatial`, `RoughSet.quasiorderTopology`, `RoughSet.isSupSpatial_roughDM_iff`, `RoughSet.isSupSpatial_and_completelyDistrib_roughDM_iff` |
| §5: Pseudo-Kleene, Kleene, quasi-Nelson, & Nelson algebra characterization (`thm:characterization`, `prop:impl_Nelson`) | [`NelsonStructure.lean`](Papers/arxiv_2412_10863/NelsonStructure.lean) | `RoughSet.RoughDM.instPseudoKleeneAlgebra`, `RoughSet.kleeneIrredNeg_roughDM_eq`, `RoughSet.isNelson_roughDM_iff`, `RoughSet.joinRSRelNelsonAlgebra`, `RoughSet.complDistrRel_not_isNelson`, `RoughSet.isNelson_roughDM_of_nonempty_nbhdCore`, `RoughSet.isNelson_roughDM_and_flip_of_nonempty_nbhdCore` |
