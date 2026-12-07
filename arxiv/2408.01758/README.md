# Lean 4 Formalization of `arXiv:2408.01758v1`: "On weakly $S$-primary hyperideals"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This folder formalizes Mahdi Anbarloei, *"On weakly $S$-primary hyperideals"* (`arXiv:2408.01758v1`, `main.tex`), in Lean 4 inside `namespace Papers.arxiv_2408_01758`, exported via [`Papers/arxiv_2408_01758.lean`](Papers/arxiv_2408_01758/) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using shared canonical `PaperLib` Krasner $(m, n)$-hyperring carriers (`CommKrasnerMNHyperring`, `MNHyperideal`, `MNModule`, `LocalizationMN`, `KrasnerQuotient`).

Every compiled definition, example, proposition, theorem, and corollary of `arXiv:2408.01758v1` is formalized. Five statements in the preprint (Example 3.2, Theorem 3.8 for $n \ge 3$, Theorem 3.13(ii), Theorem 3.16 for $n \ge 3$, and Theorem 3.17 for $n \ge 3$) are false as literally stated under the existential $n$-tuple definition or misprinted set; for each, both the sharp repair (binary `n = 2` and/or strict universal `IsStrictWeaklyNArySPrimary` / `S = {1}`) and an explicit genuine-carrier counterexample in [`Errata.lean`](Papers/arxiv_2408_01758/Errata.lean) are proved (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *On weakly S-primary hyyperideals*
- **Author(s)**: Mahdi Anbarloei
- **Copyright**: Copyright © 2024 Mahdi Anbarloei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01758 (`arXiv:2408.01758v1`); arXiv math.AC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2408_01758.lean`](Papers/arxiv_2408_01758/) | Umbrella module re-exporting all six formalization submodules |
| [`Defs.lean`](Papers/arxiv_2408_01758/Defs.lean) | Invertibility (`IsInvertibleElem`, `IsInvertibleSubset`), weakly and strictly weakly $n$-ary $S$-primary, primary, and $S$-prime hyperideals, strongly weakly $n$-ary $S$-primary hyperideals, and separating witnesses |
| [`Examples.lean`](Papers/arxiv_2408_01758/Examples.lean) | Unit-interval $(2, 3)$-hyperring `unitIntervalMN` on `[0, 1]` and modular quotient `mod12MN` on `ZMod 12 / (ZMod 12)ˣ` (Examples 3.2 repaired, 3.3, 3.4, 3.7) |
| [`ClosureAndRadical.lean`](Papers/arxiv_2408_01758/ClosureAndRadical.lean) | Intersection (Props 3.5, 3.9), $n$-ary hyperideal product (Prop 3.6), radical $S$-primeness (Thm 3.8 at `n = 2` and strict `n ≥ 2`), subset transfer (Prop 3.10), and colon sufficient criterion (Prop 3.12) |
| [`StronglyWeaklyAndNakayama.lean`](Papers/arxiv_2408_01758/StronglyWeaklyAndNakayama.lean) | Strongly weakly $n$-ary primary hyperideals, replacement vanishing (Thm 3.18), primarity reduction (Thm 3.19), radical nilpotence (Thm 3.20), Nakayama's Lemma (Thm 3.21), and non-degenerate `Q ≠ ⊥` witnesses (`WitnessRing`, `WitnessRingN`) |
| [`FractionsAndProducts.lean`](Papers/arxiv_2408_01758/FractionsAndProducts.lean) | Localization saturation (Thm 3.11), extension and sharp strict contraction to $S_2^{-1}A$ under `[IsLocalizableZeroUnique S₂]` (Thm 3.13), monomorphisms and subhyperrings (Thm 3.14, Cor 3.15), and binary / finite Cartesian products (Thms 3.16, 3.17) |
| [`Errata.lean`](Papers/arxiv_2408_01758/Errata.lean) | Counterexamples on genuine carriers for Ex 3.2, Thm 3.8 ($n \ge 3$), Thm 3.13(ii), Thms 3.16–3.17 ($n \ge 3$), and necessity of `IsLocalizableZeroUnique` at $m = 3$ (`[mah5]`) |

## Source-to-Lean Correspondence

All paper results are formalized inside `namespace Papers.arxiv_2408_01758`, using upstream canonical hyperring structures (`CommKrasnerMNHyperring`, `MNHyperideal`, `MNModule`, `LocalizationMN`, `KrasnerQuotient`) from `PaperLib`:

| Paper Item (`main.tex`) | Lean Declarations (`Papers.arxiv_2408_01758`) | Module / Notes |
| :--- | :--- | :--- |
| Section 2 preliminaries (L101–190) | `PaperLib` carriers + `IsInvertibleElem`, `IsInvertibleSubset` | `Defs.lean` |
| Definition 3.1 (L197–199) | `IsWeaklyNArySPrimary`, `IsStrictWeaklyNArySPrimary`, `IsWeaklyNAryPrimary`, `IsStrictWeaklyNAryPrimary` | `Defs.lean` |
| Example 3.2 (`\label{hanieh2}`, L200–203) | `unitIntervalMN`, `Q_half`, `Q_half_isStrictNArySPrimary`, `Q_half_isWeaklyNArySPrimary` (repaired $S = \{1\}$); `Q_half_not_isWeaklyNArySPrimary_S_ex_3_2` (counterexample) | `Examples.lean`, `Errata.lean` |
| Example 3.3 (`\label{hanieh}`, L204–207) | `mod12MN`, `S_mod12`, `Q_mod12`, `Q_mod12_rad_eq`, `Q_mod12_isStrictWeaklyNArySPrimary`, `Q_mod12_isWeaklyNArySPrimary` (L206 drops `*`; $\{0,2,4,6\}\mathbb{Z}_{12}^* = \{0,2,4,6,8,10\}\mathbb{Z}_{12}^*$) | `Examples.lean` |
| Weakly $S$-prime def (L208) & Example 3.4 (L209–211) | `IsWeaklyNArySPrime`, `IsWeaklyNArySPrime.isWeaklyNArySPrimary`; `Q_half_not_isWeaklyNArySPrime` | `Defs.lean`, `Examples.lean` |
| Proposition 3.5 (`\label{21}`, L212–217) | `inf_isWeaklyNArySPrimary`, `inf_isStrictWeaklyNArySPrimary` | `ClosureAndRadical.lean` |
| Proposition 3.6 (`\label{22}`, L218–224) | `naryProd_isWeaklyNArySPrimary`, `naryProd_isStrictWeaklyNArySPrimary`, `_snoc_` variants | `ClosureAndRadical.lean` |
| Example 3.7 (L226–228) | `Q_mod12_not_isNArySPrime`, `Q_mod12_not_isWeaklyNArySPrime` | `Examples.lean` |
| Theorem 3.8 (`\label{bidi}`, L229–302) | `IsWeaklyNArySPrimary.rad_isNArySPrime_of_eq_two` (`n = 2`), `IsStrictWeaklyNArySPrimary.rad_isNArySPrime` (strict `n ≥ 2`); `thm_3_8_counterexample_*` (`n ≥ 3` counterexamples) | `ClosureAndRadical.lean`, `Errata.lean` |
| Proposition 3.9 (`\label{23}`, L303–308) | `iInf_isWeaklyNArySPrimary`, `iInf_isStrictWeaklyNArySPrimary` | `ClosureAndRadical.lean` |
| Proposition 3.10 (`\label{2pezeshk}`, L309–316) | `isWeaklyNArySPrimary_of_subset`, `isStrictWeaklyNArySPrimary_of_subset` | `ClosureAndRadical.lean` |
| Theorem 3.11 (`\label{24}`, L318–327) | `isWeaklyNArySPrimary_iff_saturation`, `isStrictWeaklyNArySPrimary_iff_saturation`; under `[IsLocalizableZeroUnique S]`: `invertiblePreimage`, `isWeaklyNArySPrimary_iff_invertiblePreimage`, `isStrictWeaklyNArySPrimary_iff_invertiblePreimage` | `FractionsAndProducts.lean` |
| Proposition 3.12 (`\label{25}`, L328–333) | `isWeaklyNArySPrimary_of_colon`, `isStrictWeaklyNArySPrimary_of_colon` | `ClosureAndRadical.lean` |
| Theorem 3.13 (L335–346) | Under `[IsLocalizableZeroUnique S₂]` (automatic at `m = 2`, proved under `[FiniteHyperAdd A m]` with `1 ∈ S₂`): `fracMultiplicativeSet_isNAryMultiplicative`, `map_mkHom_isWeaklyNArySPrimary`, `map_mkHom_isStrictWeaklyNArySPrimary`, `comap_map_mkHom_eq_colon_union_zero` (strict); `thm_3_13_ii_counterexample`, `localization_three_not_isLocalizableZeroUnique` | `FractionsAndProducts.lean`, `Errata.lean` |
| Theorem 3.14 (`\label{26}`, L355–363) | `comap_isWeaklyNArySPrimary`, `comap_isStrictWeaklyNArySPrimary`, `zero_not_mem_image_of_disjoint` | `FractionsAndProducts.lean` |
| Corollary 3.15 (L364–369) | `subhyperring_comap_isWeaklyNArySPrimary`, `subhyperring_comap_isStrictWeaklyNArySPrimary`, `subhyperring_preimage_isWeaklyNArySPrimary`, `subhyperring_preimage_isStrictWeaklyNArySPrimary` | `FractionsAndProducts.lean` |
| Theorem 3.16 (`\label{cart1}`, L379–395) | `prod_isStrictWeaklyNArySPrimary_tfae` (`m, n ≥ 2`), `prod_isWeaklyNArySPrimary_tfae_of_eq_two` (`n = 2`), `prod_is*NArySPrimary_of_{left,right}`; `thm_3_16_counterexample` (`n ≥ 3` counterexample) | `FractionsAndProducts.lean`, `Errata.lean` |
| Theorem 3.17 (`\label{cart2}`, L397–399) | `pi_isStrictWeaklyNArySPrimary_tfae` (`k, m, n ≥ 2`), `pi_isWeaklyNArySPrimary_tfae_of_eq_two` (`n = 2`, `k ≥ 2`), `pi_is*NArySPrimary_of_exists`; `thm_3_17_counterexample` (`n ≥ k + 1` counterexample) | `FractionsAndProducts.lean`, `Errata.lean` |
| Strongly weakly $S$-primary def (L400) | `IsStronglyWeaklySPrimaryElem`, `IsStronglyWeaklyNArySPrimary`, `IsStronglyWeaklyNAryPrimary` | `Defs.lean`, `StronglyWeaklyAndNakayama.lean` |
| Theorem 3.18 (`\label{27}`, L401–407) | `naryProd_ite_principal_eq_bot_of_isStronglyWeaklySPrimaryElem`, `naryProd_update_subset_zero_of_isStronglyWeaklySPrimaryElem`, `naryProd_const_eq_bot_of_isStronglyWeaklySPrimaryElem` | `StronglyWeaklyAndNakayama.lean` |
| Theorem 3.19 (`\label{28}`, L408–415) | `IsStronglyWeaklyNArySPrimary.isNArySPrimary_of_naryProd_ne_bot`, `IsStronglyWeaklyNAryPrimary.isNAryPrimary_of_naryProd_ne_bot` | `StronglyWeaklyAndNakayama.lean` |
| Theorem 3.20 (L417–419) | `IsStronglyWeaklyNArySPrimary.rad_eq_rad_bot_of_not_isNArySPrimary`, `IsStronglyWeaklyNAryPrimary.rad_eq_rad_bot_of_not_isNAryPrimary` | `StronglyWeaklyAndNakayama.lean` |
| Theorem 3.21 (`\label{29}`, Nakayama, L436–442) | `eq_zero_of_univ_eq_smulTwoSet_of_isStronglyWeaklyNArySPrimary`, `subsingleton_of_univ_eq_smulTwoSet_of_isStronglyWeaklyNArySPrimary`, `eq_zero_of_univ_eq_smulTwoSet_of_isStronglyWeaklyNAryPrimary` | `StronglyWeaklyAndNakayama.lean` |
| Non-degenerate separating witnesses | `WitnessRing`, `WitnessRingN`, `exists_nonzero_stronglyWeaklyNArySPrimary_not_isNArySPrimary` | `StronglyWeaklyAndNakayama.lean` |

## Build & Verification

All Lean modules compile under Lean 4 (`v4.36.0`, `module` system) and depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2408_01758'
lake exe axioms --module 'Papers.arxiv_2408_01758'
```

## Formalization Notes

This document records the mathematical discrepancies found in Mahdi Anbarloei, *"On weakly $S$-primary hyperideals"* (`arXiv:2408.01758v1`, `main.tex`), together with the corresponding genuine-carrier counterexamples formalized in [`Papers/arxiv_2408_01758/Errata.lean`](Papers/arxiv_2408_01758/Errata.lean) and the sharp repaired theorems proved across [`Papers/arxiv_2408_01758/`](.) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Example 3.2 (`\label{hanieh2}`, `main.tex:200–203`, `arXiv:2408.01758v1`)

- **Statement in source**: On the unit-interval Krasner $(2, 3)$-hyperring $([0, 1], \boxplus, \cdot)$, Example 3.2 sets $S = (0, 0.1] \cup \{1\}$ (typeset `(0.0.1] \cup \{1\}`) and claims $Q = [0, 0.5]$ is a weakly $3$-ary $S$-primary hyperideal.
- **Discrepancy**: $0.1 \in Q \cap S$, so $Q \cap S \neq \varnothing$, violating the disjointness hypothesis $Q \cap S = \varnothing$ required in Definition 3.1 (`main.tex:198`).
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2408_01758.S_ex_3_2_isNAryMultiplicative` confirms that $S = (0, 1/10] \cup \{1\}$ is indeed $3$-ary multiplicative in `unitIntervalMN`.
  - `Papers.arxiv_2408_01758.not_disjoint_Q_half_S_ex_3_2` witnesses `1 / 10 ∈ Q_half ∩ S_ex_3_2`.
  - `Papers.arxiv_2408_01758.Q_half_not_isWeaklyNArySPrimary_S_ex_3_2` and `Papers.arxiv_2408_01758.Q_half_not_isStrictWeaklyNArySPrimary_S_ex_3_2` refute both existential and strict weakly $3$-ary `S_ex_3_2`-primarity for `Q_half`.
- **Repair (`Examples.lean`)**: Replacing $S$ by $S = \{1\}$ (matching Example 3.4 at `main.tex:210`) makes `Q_half` strictly $3$-ary $\{1\}$-primary, strictly weakly $3$-ary $\{1\}$-primary, and weakly $3$-ary $\{1\}$-primary (`Q_half_isStrictNArySPrimary`, `Q_half_isStrictWeaklyNArySPrimary`, `Q_half_isWeaklyNArySPrimary`).

---

### 2. Theorem 3.8 (`\label{bidi}`, `main.tex:229–302`, `arXiv:2408.01758v1`)

- **Statement in source**: If $S \subseteq A$ is an $n$-ary multiplicative set, $\{0\}$ is an $n$-ary $S$-primary hyperideal of $A$, and $Q$ is a weakly $n$-ary $S$-primary hyperideal of $A$, then $\mathrm{rad}(Q)$ is an $n$-ary $S$-prime hyperideal of $A$.
- **Discrepancy**: Under the paper's literal existential definition (`main.tex:198`), a product $0 \neq g(a_1^n) \in Q$ only requires the witness condition at *some* index $i \in \{1, \dots, n\}$. When $n \ge 3$, an index $i_0$ distinct from two indices carrying non-radical prime factors can be placed in $\mathrm{rad}(Q)$ by substituting $s$ at $i_0$, allowing $Q$ to be weakly $n$-ary $S$-primary (and $\{0\}$ to be $n$-ary $S$-primary) even when $\mathrm{rad}(Q)$ fails $n$-ary $S$-primeness. (In addition, the proof at `main.tex:233–301` attempts to pass sequentially from $a_i$ to $a_1, \dots, a_n$ and slips to $t \in S$ vs $s \in S$ at line 266.)
- **Counterexamples for every $m \ge 2$ and $n \ge 3$ (`Errata.lean`)**:
  - `Papers.arxiv_2408_01758.thm_3_8_counterexample_strict_primary_not_sprime_rad`: On `DiscreteMN ℤ m n` with $S = \{1\}$ and $Q = \langle 6 \rangle$, $\{0\}$ is even *strictly* $n$-ary $\{1\}$-primary and $Q$ is weakly $n$-ary $\{1\}$-primary, yet `mulTwo ⟨2⟩ ⟨3⟩ = ⟨6⟩ ∈ Q.rad` with `⟨2⟩, ⟨3⟩ ∉ Q.rad`, so `¬ Q.rad.IsNArySPrime S`.
  - `Papers.arxiv_2408_01758.thm_3_8_counterexample_bot_sprimary_not_sprime_rad`: On `DiscreteMN (ℤ × ℤ) m n` with $S = \{1\}$ and $Q = \perp$, $\{0\}$ is both existentially $n$-ary $\{1\}$-primary and strictly weakly $n$-ary $\{1\}$-primary, yet `mulTwo ⟨(1, 0)⟩ ⟨(0, 1)⟩ = 0 ∈ (⊥).rad` with `⟨(1, 0)⟩, ⟨(0, 1)⟩ ∉ (⊥).rad`, so `¬ (⊥).rad.IsNArySPrime S`.
- **Sharp repairs (`ClosureAndRadical.lean`)**:
  - Binary multiplication ($n = 2$, all $m \ge 2$): `IsWeaklyNArySPrimary.rad_isNArySPrime_of_eq_two` holds verbatim under the existential definitions.
  - Arbitrary arity ($m, n \ge 2$): `IsStrictWeaklyNArySPrimary.isStrictNArySPrimary` and `IsStrictWeaklyNArySPrimary.rad_isNArySPrime` hold under the strict definitions (`IsStrictNArySPrimary` for $\perp$ and `IsStrictWeaklyNArySPrimary` for $Q$).

---

### 3. Theorem 3.13(ii) (`main.tex:335–346`, `arXiv:2408.01758v1`) and Localization Zero-Uniqueness (`[mah5]`, `main.tex:334`)

- **Statement in source**: If $S_1 \subseteq S_2 \subseteq A$ are $n$-ary multiplicative sets with $1_A \in S_1$, $S_2 \cap Q = \varnothing$, and $Q$ is weakly $n$-ary $S_1$-primary, then (ii) $S_2^{-1}Q \cap A = (Q : s) \cup 0_{S_2}$ for some $s \in S_1$.
- **Discrepancy**: In the proof at `main.tex:345`, starting from $0 \neq g(t, a, 1_A^{(n-2)}) \in Q$ with $t \in S_2$, weak $S_1$-primarity yields either $g(s, a, 1_A^{(n-2)}) \in Q$ (so $a \in (Q : s)$), or $g(s, t, 1_A^{(n-2)}) \in \mathrm{rad}(Q)$ (contradicting $S_2 \cap \mathrm{rad}(Q) = \varnothing$), **or**—at the other factor of the binary product under the existential definition—$g(s, a, 1_A^{(n-2)}) \in \mathrm{rad}(Q)$ (while $g(s, t, 1_A^{(n-2)}) \notin Q$). The third branch does not force $a \in (Q : s) \cup 0_{S_2}$, even when $n = 2$.
- **Counterexample for all $m, n \ge 2$ (`Errata.lean`)**:
  - `Papers.arxiv_2408_01758.thm_3_13_ii_counterexample`: Over `DiscreteMN (Polynomial (Polynomial ℚ)) m n` ($\mathbb{Q}[y][x]$) with $Q = (x^2, xy)$ (`Q_x2_xy m n`), $S_1 = \{1\}$, and $S_2 = \{y^k \mid k \in \mathbb{N}\}$, $Q$ is $n$-ary primary, $n$-ary $S_1$-primary, weakly $n$-ary $S_1$-primary, and disjoint from $S_2$, yet $x \in (S_2^{-1}Q) \cap A$ (via $y \cdot x = xy \in Q$) while $x \notin (Q : s) \cup 0_{S_2}$ for every $s \in S_1$.
- **Sharp repairs (`FractionsAndProducts.lean`)**:
  - Under `[IsLocalizableZeroUnique S₂]` (the canonical zero-uniqueness condition ensuring `LocalizationMN` is a Krasner $(m, n)$-hyperring), Theorem 3.13(i) holds for all $m, n \ge 2$ in both the existential (`map_mkHom_isWeaklyNArySPrimary`) and strict (`map_mkHom_isStrictWeaklyNArySPrimary`) formulations, and Theorem 3.13(ii) holds for all $m, n \ge 2$ under `IsStrictWeaklyNArySPrimary` (`comap_map_mkHom_eq_colon_union_zero`).
- **Clarification on Krasner $(m, n)$-localization (`[mah5]`, `main.tex:334`)**: For $m = 2$ (`CommKrasnerHyperring`), `IsLocalizableZeroUnique.ofTwo` is an automatic typeclass instance. For $m \ge 3$, the quotient relation on $S^{-1}A$ satisfies the canonical scalar-zero uniqueness axiom `zero_unique` (`NAryHyperAdd.hadd (oneSlot m 0 e) = {0} → e = 0`) under `IsLocalizableZeroUnique S`, which is proved by `isLocalizableZeroUnique_of_finiteHyperAdd hS h1` whenever `[FiniteHyperAdd A m]` (e.g. `DiscreteMN` over any commutative ring via `DiscreteMN.instFiniteHyperAdd`, or finite hyperrings such as `KrasnerQuotient` of finite rings via `FiniteHyperAdd.ofFinite`), `IsNAryMultiplicative S`, and `1 ∈ S`. `Papers.arxiv_2408_01758.localization_three_not_isLocalizableZeroUnique` constructs, for every $n \ge 2$, an explicit multivalued commutative Krasner $(3, n)$-hyperring over characteristic $2$ (`KrasnerQuotient` of finitely-away-from-1 units in $\mathbb{N} \to \mathbb{F}_4$) and an $n$-ary multiplicative set $S$ with $1 \in S$ where `IsLocalizableZeroUnique S` fails and $e = 1/1 \neq 0$ in `LocalizationMN` acts as a scalar additive identity (`hadd (oneSlot 3 x e) = {x}`).

---

### 4. Theorem 3.16 (`\label{cart1}`, `main.tex:379–395`, `arXiv:2408.01758v1`)

- **Statement in source**: For nonzero hyperideals $Q_1, Q_2$ and $n$-ary multiplicative sets $S_1, S_2$, (i) $Q_1 \times Q_2$ is weakly $n$-ary $(S_1 \times S_2)$-primary iff (ii) one factor $Q_i$ is $n$-ary $S_i$-primary and $S_j \cap Q_j \neq \varnothing$ for the other iff (iii) $Q_1 \times Q_2$ is $n$-ary $(S_1 \times S_2)$-primary.
- **Discrepancy**: Implications `(i) → (ii)` and `(iii) → (ii)` fail in the existential formulation for every $m \ge 2$ and $n \ge 3$. The proof at `main.tex:389–390` tests $((x_1, a), (x_2, 1), \dots, (x_n, 1)) \in Q_1 \times Q_2$ and silently writes binary-projected conclusions rather than existential $n$-tuple conclusions; when $n \ge 3$, an existential witness index can isolate an unused $1$-coordinate on one factor whenever at least two coordinates contribute to $Q_1 \times Q_2$.
- **Counterexample for every $m \ge 2$ and $n \ge 3$ (`Errata.lean`)**:
  - `Papers.arxiv_2408_01758.thm_3_16_counterexample`: On `DiscreteMN ℤ m n × DiscreteMN ℤ m n` with $Q_1 = \langle 2 \rangle$, $Q_2 = \langle 3 \rangle$, and $S_1 = S_2 = \{1\}$, both $Q_1$ and $Q_2$ are nonzero and disjoint from $S_1, S_2$ (so `(ii)` fails), yet $Q_1 \times Q_2$ is both $n$-ary $(S_1 \times S_2)$-primary and weakly $n$-ary $(S_1 \times S_2)$-primary.
- **Sharp repairs (`FractionsAndProducts.lean`)**:
  - Strict formulation (all $m, n \ge 2$): `prod_isStrictWeaklyNArySPrimary_tfae`.
  - Existential formulation ($n = 2$, all $m \ge 2$): `prod_isWeaklyNArySPrimary_tfae_of_eq_two`.
  - Unconditional sufficient `(ii) → (iii)` (all $m, n \ge 2$): `prod_isNArySPrimary_of_left`, `prod_isNArySPrimary_of_right`, `prod_isStrictNArySPrimary_of_left`, and `prod_isStrictNArySPrimary_of_right`.

---

### 5. Theorem 3.17 (`\label{cart2}`, `main.tex:397–399`, `arXiv:2408.01758v1`)

- **Statement in source**: Extends Theorem 3.16 to $k$-fold Cartesian products $\prod_{j=1}^k Q_j$ (implicitly for $k \ge 2$, matching the induction from $k = 2$ at `main.tex:396`; at $k = 1$, `witnessIdealN m 2` shows `(i) → (ii)`/`(iii)` fails).
- **Discrepancy**: Because Theorem 3.17 is proved by induction from Theorem 3.16, the necessity direction (`(i) → (ii)` / `(iii) → (ii)`) likewise fails in the existential formulation for $n \ge 3$ (specifically for all $k \ge 2$ and $n \ge k + 1$).
- **Counterexample for all $m \ge 2, k \ge 2, n \ge k + 1$ (`Errata.lean`)**:
  - `Papers.arxiv_2408_01758.thm_3_17_counterexample`: On `Fin k → DiscreteMN ℤ m n` with $Q_j = \langle 2 \rangle$ and $S_j = \{1\}$ for every $j$, all $Q_j$ are nonzero and disjoint from $S_j$, yet $\prod_j Q_j$ is $n$-ary $(\prod_j S_j)$-primary and weakly $n$-ary $(\prod_j S_j)$-primary.
- **Sharp repairs (`FractionsAndProducts.lean`)**:
  - Strict formulation (all $k, m, n \ge 2$): `pi_isStrictWeaklyNArySPrimary_tfae`.
  - Existential formulation ($n = 2$, all $k, m \ge 2$): `pi_isWeaklyNArySPrimary_tfae_of_eq_two`.
  - Unconditional sufficient `(ii) → (iii)` (all $k$, $m, n \ge 2$): `pi_isNArySPrimary_of_exists` and `pi_isStrictNArySPrimary_of_exists`.
