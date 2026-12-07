# Pseudocentralizers and the Chermak Delgado Measure of the Mod $p^n$ Heisenberg Group (`arXiv:2405.07080`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement and proof discrepancies identified while formalizing Allen, La Luz, Majewicz, and Zyman, *"Pseudocentralizers and the Chermak Delgado Measure of the Mod $p^{n}$ Heisenberg Group"* (`arXiv:2405.07080`, compiled source `main.tex`). Every discrepancy listed below is accompanied by compiling Lean 4 counterexamples on `ModHeisenberg` / `GroupExtension` carriers in [`Errata.lean`](Papers/arxiv_2405_07080/Errata.lean) and [`ErrataSpecial.lean`](Papers/arxiv_2405_07080/ErrataSpecial.lean), together with sharp amended statements used in the main formalization.

---

### 1. Short Exact Sequence at $n = 1$ (Section 1 and Lemma 4.8)

- **Source location**: `main.tex`, Section 1 (lines 96, 102–110) and Section 4, Lemma 4.8 / eq. (2) (lines 379–389).
- **Note**: Section 1 fixes $n > 0$ (and Section 4 states "when $r = p^n$ for any fixed $n \in \mathbb{N}$ and prime $p$") and asserts a short exact sequence of groups
  $$1 \to \mathbb{Z}_p^3 \xrightarrow{f} \mathcal{H}(p^n) \xrightarrow{q} \mathcal{H}(p^{n-1}) \to 1$$
  with $f(a_1, a_2, a_3) = (a_1 p^{n-1}, a_2 p^{n-1}, a_3 p^{n-1})$. At $n = 1$, $p^{n-1} = 1$, so $f(a_1, a_2, a_3) = (a_1, a_2, a_3)$ is not a group homomorphism into $\mathcal{H}(p)$: for instance, $(1, 0, 0)(0, 0, 1) = (1, 1, 1) \neq (1, 0, 1)$ in $\mathcal{H}(p)$. Moreover, no short exact sequence $1 \to \mathbb{Z}_p^3 \to \mathcal{H}(p) \to \mathcal{H}(1) \to 1$ can exist for any homomorphism $f$, because $|\mathbb{Z}_p^3| = |\mathcal{H}(p)| = p^3$ while $\mathbb{Z}_p^3$ is abelian and $\mathcal{H}(p)$ is non-abelian. (Notice also that the main theorem's induction base $n = 1$ in Lemma 7.3 computes $m^*(\mathcal{H}(p)) = p^4$ directly without invoking Lemma 4.8, while for $n = 1$ the projection $q : \mathcal{H}(p) \to \mathcal{H}(1)$ still has $|\ker q| = p^3$ and satisfies $|P(H)| = p^3 |C(q(H))|$.)
- **Lean counterexamples** ([`Errata.lean`](Papers/arxiv_2405_07080/Errata.lean)):
  - `heisenbergInclAtOne_not_mul`, `heisenbergInclAtOne_not_hom`, `heisenbergInclRaw_at_one_not_mul`, and concrete `p = 2, n = 1` witness `heisenbergInclAtOne_two_witness`.
  - `not_exists_injective_hom_zmod_cube_to_modHeisenberg`, `not_exists_groupExtension_at_one`, `not_exists_groupExtension_at_two_one`, and `ker_heisenbergProj_at_one`.
- **Adjusted formulation** ([`Heisenberg.lean`](Papers/arxiv_2405_07080/Heisenberg.lean), [`Errata.lean`](Papers/arxiv_2405_07080/Errata.lean)):
  - `heisenbergExtension` constructs the exact sequence iff $n \ge 2$ (`heisenbergExtension_iff_two_le`).
  - `heisenbergProj_surjective`, `card_ker_heisenbergProj`, and `card_pseudocentralizer_heisenbergProj` establish the surjectivity, kernel order $p^3$, and pseudocentralizer order formula for all $n \ge 1$ via `GroupExtension.ofSurjective`.

---

### 2. Centralizer Kernel Lifting at $p = 2$ (Lemma 5.23)

- **Source location**: `main.tex`, Section 5, Lemma 5.23 (lines 765–780).
- **Note**: Lemma 5.23 asserts that if $x, y \in C(h)$ satisfy $\alpha(x) \sim \alpha(y)$ in $\mathcal{H}(p^{n - \nu(h)})$, then there exists an element in $C(h) \cap \ker \alpha$ of the form $(r'_1, 0, r'_3)^{p^{n - \nu(h)}}$ with $0 \le r'_1, r'_3 < p^{\nu(h)}$ and $x \sim y (r'_1, 0, r'_3)^{p^{n - \nu(h)}}$ in $\mathcal{H}(p^n)$. When $p = 2$, $n \ge 2$, and $1 \le \nu(h) < n$, Lemma 4.4 gives
  $$(r'_1, 0, r'_3)^{2^{n - \nu(h)}} = \Bigl(r'_1 2^{n - \nu(h)},\, \tbinom{2^{n - \nu(h)}}{2} r'_1 r'_3,\, r'_3 2^{n - \nu(h)}\Bigr).$$
  Whenever $r'_1$ and $r'_3$ are both odd (forced, for example, when $x_1 - y_1 \equiv x_3 - y_3 \equiv 2^{n - \nu(h)} \pmod{2^{n - \nu(h) + 1}}$), the middle entry $\binom{2^{n - \nu(h)}}{2} r'_1 r'_3 \equiv 2^{n - \nu(h) - 1} \not\equiv 0 \pmod{2^{n - \nu(h)}}$ prevents $(r'_1, 0, r'_3)^{2^{n - \nu(h)}}$ from lying in $\ker \alpha$. (In the proof on line 778, Lemma 5.15 preserves membership in $C(h)$—which depends only on components $1$ and $3$—but does not preserve membership in $\ker \alpha$.)
- **Lean counterexamples** ([`Errata.lean`](Papers/arxiv_2405_07080/Errata.lean)):
  - `betaEquiv_pow_two_not_mem_ker`: general $2$-adic obstruction for all $m = n - \nu \ge 1$ and odd $r'_1, r'_3$.
  - `betaEquiv_false_at_prime_two`: concrete counterexample in $\mathcal{H}(2^2)$ with $h = (2, 0, 0)$, $x = (2, 0, 2)$, and $y = (0, 0, 0)$.
  - `betaEquiv_false_at_prime_two_general`: counterexample family for every $n \ge 2$ and $1 \le \nu < n$.
- **Adjusted formulations** ([`Representation.lean`](Papers/arxiv_2405_07080/Representation.lean), [`Errata.lean`](Papers/arxiv_2405_07080/Errata.lean)):
  1. Dropping the $\in \ker \alpha$ requirement holds for all primes $p$ (`betaEquiv_all_primes`, `betaEquiv_repair_drop_ker`), which is all that Lemma 5.24 uses.
  2. Replacing $(r'_1, 0, r'_3)^{p^{n - \nu(h)}}$ with $(r'_1 p^{n - \nu(h)}, 0, r'_3 p^{n - \nu(h)})$ yields an element of $C(h) \cap \ker \alpha$ for all primes $p$ (`betaEquiv_ker_mkVec`, `betaEquiv_repair_mkVec`).
  3. The literal conclusion including $(r'_1, 0, r'_3)^{p^{n - \nu(h)}} \in C(h) \cap \ker \alpha$ holds for every odd prime $p \neq 2$ (`betaEquiv_odd_prime`, `betaEquiv_repair_odd_prime`).

---

### 3. Special-Witness Generator & Supercommuting Hypotheses in Section 5 (Lemmas 5.32(1), 5.36, and 5.44)

- **Source location**: `main.tex`, Section 5:
  - Lemma 5.32 part (1) (lines 876–883);
  - Remark 5.33 and setup before Definition 5.35 (lines 918–934);
  - Lemma 5.36 (lines 936–955);
  - Lemma 5.44 (lines 1180–1186).
- **Statement discrepancies**:
  1. **Minimal-$\nu$ generator vs. special-witness generator (Lemmas 5.32(1), 5.36, 5.44)**: A generating set $S$ is defined to be special when *there exists* $h_0 \in S^\dagger$ with $\nu(h_0) = \nu(S^\dagger)$ and $\forall x \in S^\dagger - \{h_0\},\, \forall w \ge 0,\, x \not\sim h_0^w$ (lines 826–832). Another element $h \in S^\dagger$ can share the minimal valuation $\nu(h) = \nu(S^\dagger)$ without being the special witness $h_0$. Both Lemma 5.32(1) (line 877) and Lemma 5.36 (line 937) omit the assumption that $h$ (resp. $h_1$) is the special-witness generator, even though their proofs apply the special-generator condition to $h$ / $h_1$ (lines 904 and 954). In Lemma 5.44 (line 1181), an injective set $I = \{h_1, h_2\}$ with $\nu(S^\dagger) = \nu(I) = \nu(h_1)$ likewise need not have $h_1$ as the special-witness generator. (In Lemma 5.32(1), the proof at lines 899–905 also yields $0 \le r'_1, r'_3 < p^{\nu(h)} \le p^{\nu(h_1)}$.)
  2. **Supercommuting normalization before proper commutativity (Lemma 5.44 vs. Remark 5.33)**: Even when $h_1$ *is* the special-witness generator (`IsSpecialGenSetAt H S h₁`) and $I = S$, a commuting element $h_2 \in S^\dagger - \{h_1\}$ need not be supercommuting with $h_1$, hence need not commute properly with $h_1$ until Lemma 5.32(2) replaces $h_2$ by a supercommuting generator $h_1^{-w} h_2$ (as noted in Remark 5.33, lines 918–920).
- **Lean counterexamples** ([`ErrataSpecial.lean`](Papers/arxiv_2405_07080/ErrataSpecial.lean), [`Errata.lean`](Papers/arxiv_2405_07080/Errata.lean)):
  - `super_one_literal_false_example` and `super_one_repair_contrast_example`: in $\mathcal{H}(3^2)$, $S = \{h_0, h, h_1\}$ with $h_0 = (1, 0, 0)$, $h = (0, 0, 1)$, $h_1 = (0, 0, 2)$ is special at $h_0$, satisfies $\nu(h) = \nu(S^\dagger) = 0$ and $[h_1, h] = 1$, yet $h_1 \sim h^2$ and $\nu(h_1) = 0$ make $0 \le r'_1, r'_3 < 3^0 = 1$ with $r'_1 + r'_3 > 0$ impossible.
  - `properly_literal_false_example`: in $\mathcal{H}(3^4)$, $S = \{h_0, h_1, h_2\}$ with $h_0 = (3, 0, 0)$, $h_1 = (0, 0, 3)$, $h_2 = (0, 0, 27)$ is special at $h_0$ with $\nu(h_1) = \nu(S^\dagger) = 1$, while $h_2$ commutes and is supercommuting with $h_1$ (via $(0, 1)$) yet commutes improperly with $h_1$ (while commuting properly with $h_0$).
  - `special_literal_false_example`: in the same $\mathcal{H}(3^4)$ example, $I = \{h_1, h_0\}$ satisfies every clause of Definition 5.40 (including maximal cardinality $\le 2$, $\nu(I) = \nu(S^\dagger) = \nu(h_1)$, $\mu(h_1, h_0) = 1 \le 4 = \mu(h_1, h_2)$, and $\mu(h_0, h_1) = 1 \le 3 = \mu(h_0, h_2)$), yet $h_2 \in S^\dagger - \{h_1\}$ commutes improperly with $h_1$.
  - `special_at_non_supercommuting_improper_example` ([`ErrataSpecial.lean`](Papers/arxiv_2405_07080/ErrataSpecial.lean)) and `non_supercommuting_special_example` ([`Errata.lean`](Papers/arxiv_2405_07080/Errata.lean)): in $\mathcal{H}(3^3)$, $S = \{h_1, h_2\}$ with $h_1 = (3, 0, 0)$ and $h_2 = (3, 0, 9)$ is special at $h_1$ (`IsSpecialGenSetAt`) with `IsInjectiveSet S S`, yet $h_2$ commutes with $h_1$ without being supercommuting or commuting properly until Lemma 5.32(2) replaces $h_2$ by $h_1^{-1} h_2 = (0, 0, 9)$.
- **Adjusted formulations** ([`Representation.lean`](Papers/arxiv_2405_07080/Representation.lean), [`InjectiveSets.lean`](Papers/arxiv_2405_07080/InjectiveSets.lean), [`ErrataSpecial.lean`](Papers/arxiv_2405_07080/ErrataSpecial.lean)):
  - `IsSpecialGenSetAt H S h` isolates the special-witness condition; `super_one`, `super_one_of_isSpecialGenSetAt`, and `commutesProperly_of_isSpecialGenSetAt` prove Lemmas 5.32(1) and 5.36 under that hypothesis.
  - `special_injectiveSet_comm_or_commutesProperly` and `exists_special_injectiveSet_comm_or_commutesProperly` supply Lemma 5.44 via Lemma 5.32(2).

---

### 4. Proof-Only Unit Claims in Theorems 5.39 and 5.45

- **Source location**: `main.tex`, Section 5:
  - Proof of Theorem 5.39, Case I (lines 1005–1009) and Case II (lines 1076–1083);
  - Proof of Theorem 5.45 (lines 1249–1251 and 1288–1298).
- **Note**: The statements of Theorems 5.39 and 5.45 themselves are unconditionally true. However, in Case I of the proof of Theorem 5.39, the paper defines
  $$r_2 = r_{13} r_{21} p^{k_{13} + k_{21} - k_{11} - \mu(2)} - r_{11} r_{23} p^{k_{23} - \mu(2)}$$
  and asserts that *"r₂ is a unit in ℤ_{p^n} by definition of μ(2)"* (and similarly for $\widehat{r}_2$ in Case II, and $r_j, \widehat{r}_j$ in Theorem 5.45). When both exponents $k_{13} + k_{21}$ and $k_{11} + k_{23}$ attain the same minimum $k_{11} + \mu(2)$, their leading coefficients can cancel modulo $p$, making $p \mid r_2$.
- **Lean counterexamples** ([`Errata.lean`](Papers/arxiv_2405_07080/Errata.lean)):
  - `proof_r2_not_unit_example`: in $\mathcal{H}(3^2)$, $h_1 = (1, 0, 1)$ and $h_2 = (1, 0, 4)$ form a non-commuting special generating set $\{h_1, h_2\}$ with $\mu(h_1, h_2) = 0$, yet $r_2 = 1 \cdot 1 - 1 \cdot 4 = -3 \equiv 6 \pmod{9}$ is not a unit in $\mathbb{Z}/9\mathbb{Z}$ (while $|P(H)| = 243 = 3^2 \cdot 27 = 3^2 |C(H)|$ holds as asserted by Theorem 5.39).
  - `proof_rHat2_not_unit_example`: in $\mathcal{H}(3^4)$, $h_1 = (9, 0, 9)$ and $h_2 = (1, 0, 4)^9$ satisfy Case II's proper-commutativity setup with $\mu(h_1, h_2) = 2$, yet $\widehat{r}_2 = -3$ is not a unit in $\mathbb{Z}/81\mathbb{Z}$.
- **Resolution in formalization** ([`InjectiveSets.lean`](Papers/arxiv_2405_07080/InjectiveSets.lean)): `exists_two_generators_of_isSpecialGenSet`, `pseudocentralizer_quotient_centralizer_of_isSpecialGenSet_two_le`, `pseudocentralizer_quotient_two_gen`, and `card_pseudocentralizer_of_isInjectiveSet` prove Theorems 5.39 and 5.45 directly via linear forms $d(h)$ and $p$-adic valuation minimization without inverting $r_2$ or $\widehat{r}_2$.

## Source & Attribution

- **Title**: *Pseudocentralizers and the Chermak Delgado Measure of the Mod $p^{n}$ Heisenberg Group*
- **Author(s)**: David Allen, José J. La Luz, Stephen Majewicz, Marcos Zyman
- **Copyright**: Copyright © 2024 David Allen, José J. La Luz, Stephen Majewicz, Marcos Zyman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07080 (`arXiv:2405.07080v1`, publication date 2024-05-11); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete Lean 4 formalization of Allen, La Luz, Majewicz, and Zyman (`arXiv:2405.07080`, compiled source `main.tex`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero unproved external axioms.

- **Main Theorem (Theorem 7.4)**: For every prime $p$ and $n \ge 1$, the Chermak–Delgado measure of the mod-$p^n$ Heisenberg group $\mathcal{H}(p^n)$ satisfies
  $$m^*(\mathcal{H}(p^n)) = p^{4n},$$
  formalized in `maxChermakDelgadoMeasure_modHeisenberg_pow` (and extended to all $n \in \mathbb{N}$ in `maxChermakDelgadoMeasure_modHeisenberg_pow_all`), alongside the maximum pseudo Chermak–Delgado measure $m_s^*(\mathcal{H}(p^n)) = p^{4n + 2}$ (`maxPseudoChermakDelgadoMeasure_heisenbergProj`), the containment $\mathcal{PCD}(\mathcal{H}(p^n)) \subseteq \mathcal{CD}(\mathcal{H}(p^n))$ (`isChermakDelgado_of_isPseudoChermakDelgado_heisenbergProj`), its strictness witnessed by $Z(\mathcal{H}(p^n))$ (`center_isChermakDelgado_and_not_isPseudoChermakDelgado_modHeisenberg_pow`), and the contrasting $S_3$ quotient witness where $\top \in \mathcal{PCD}_{\mathrm{sign}}(S_3) \setminus \mathcal{CD}(S_3)$ (`permFinThreeExtension_chermakDelgado_and_pseudo_witness`).
- **Discrepancies documented during formalization**: Several statements and proof steps in `arXiv:2405.07080` require sharpened hypotheses (e.g., $n \ge 2$ for the short exact sequence $1 \to \mathbb{Z}_p^3 \to \mathcal{H}(p^n) \to \mathcal{H}(p^{n-1}) \to 1$ in Lemma 4.8; odd primes $p \neq 2$ or adjusted kernel form in Lemma 5.23; identifying the special-witness generator and applying the Lemma 5.32(2) normalization in Section 5; and bypassing proof-only unit claims for $r_2, \widehat{r}_2$ in Theorems 5.39 and 5.45). Every discrepancy is documented in `## Formalization Notes` with compiling counterexamples and sharp amended theorems.
- **Coordinate convention**: `ModHeisenberg r` reuses `TauCeti.HeisenbergGroup (ZMod r)`, where `⟨x, y, z⟩` represents the unipotent $3 \times 3$ matrix with superdiagonal entries `x, y` and upper-right entry `z`. Accordingly, the paper's vector `(a₁, a₂, a₃)` corresponds to `mkVec a₁ a₂ a₃ := ⟨a₁, a₃, a₂⟩`.

All paper-specific definitions, lemmas, theorems, and instances reside inside `namespace Papers.arxiv_2405_07080`. Reusable finite-group pseudocentralizer, pseudo Chermak–Delgado measure, and modular lattice results live in `PaperLib.GroupTheory.Finite.Pseudocentralizer`.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 3 (Def. 3.1, Lemmas 3.2, 3.5, 3.7, Thm. 3.6) | `PaperLib.GroupTheory.Finite.Pseudocentralizer` & [`Measure.lean`](Papers/arxiv_2405_07080/Measure.lean) | `Subgroup.pseudocentralizer`, `Subgroup.pseudocentralizer_normal_of_normal`, `GroupExtension.natCard_subgroup_eq_mul`, `GroupExtension.natCard_pseudocentralizer`, `Subgroup.pseudocentralizer_eq_top_of_isMulCommutative`, `pseudocentralizer_extension_trivial_target`, `pseudocentralizer_extension_id`, `heisenbergExtension_natCard_subgroup` |
| Sec. 4 (Def. 4.1, Lemmas 4.4–4.5, 4.7–4.8, Cors. 4.6, 4.9) | [`Heisenberg.lean`](Papers/arxiv_2405_07080/Heisenberg.lean) | `ModHeisenberg`, `toGLHom`, `equivMatrixSubgroup`, `pow_eq_mkVec`, `paperComm_eq_mkVec`, `center_eq_zAxis`, `centerMulEquiv`, `center_isCyclic`, `nilpotencyClass_eq_two`, `heisenbergProj`, `heisenbergKernelIncl`, `heisenbergExtension` ($n \ge 2$), `mem_pseudocentralizer_heisenberg_iff` |
| Sec. 5 (Lemmas 5.1, 5.3, 5.5, 5.9–5.10, 5.13, Thm. 5.7, Rem. 5.11, Cor. 5.12) | [`Heisenberg.lean`](Papers/arxiv_2405_07080/Heisenberg.lean) | `normal_centralizer_heisenberg`, `pseudocentralizer_eq_centralizer_singleton_iff`, `pLayerEquivCentralizer`, `card_pseudocentralizer_singleton_of_not_mem_center`, `pseudocentralizerQuotientCentralizerMulEquiv`, `zmodPartR`, `zmodPartK`, `card_centralizer_singleton_eq_sq_mul`, `exists_genSet_atMostOne_central`, `exists_subgroup_genSet_atMostOne_central`, `pseudocentralizer_quotient_centralizer_le_two_gen` |
| Sec. 5 (Not. 5.14, 5.21, Lemmas 5.15, 5.17, 5.20, 5.22–5.24, Cor. 5.18, Def. 5.19, Rem. 5.25) | [`Representation.lean`](Papers/arxiv_2405_07080/Representation.lean) | `equivModCenter` (`~ₕ`), `IsNonDegenerate`, `mem_centralizer_singleton_iff_existsUnique_pow_equivModCenter`, `mem_pLayer_nonDegenerate_x`, `nuElt`, `nuSet`, `nuRed`, `nuReduceHom`, `alphaHom_surjective`, `betaEquiv_all_primes`, `betaEquiv_ker_mkVec`, `betaEquiv_odd_prime`, `mem_pseudocentralizer_singleton_iff_x`, `mem_centralizer_iff_layer_eq_zero_x` |
| Sec. 5 (Defs. 5.26, 5.28, 5.35, 5.37, Lemmas 5.27, 5.30, 5.32, 5.36, 5.38, Not. 5.34) | [`Representation.lean`](Papers/arxiv_2405_07080/Representation.lean) | `IsSpecialGenSet`, `IsSpecialGenSetAt`, `exists_specialGenSet`, `IsSupercommuting`, `not_mem_center_and_commute_of_isSupercommuting`, `not_isSupercommuting_of_isNonDegenerate`, `super_one`, `super_two`, `phiVal`, `CommutesProperly`, `commutesProperly_of_isSpecialGenSetAt`, `muPair`, `commute_of_le_muPair` |
| Sec. 5 (Thms. 5.39, 5.45, Defs. 5.40, 5.50, Lemmas 5.2, 5.41–5.44, 5.49, 5.51, Cor. 5.46) | [`InjectiveSets.lean`](Papers/arxiv_2405_07080/InjectiveSets.lean) | `pseudocentralizer_quotient_centralizer_of_isSpecialGenSet_two_le`, `pseudocentralizer_quotient_two_gen`, `IsInjectiveCandidate`, `IsInjectiveSet`, `exists_isInjectiveSet`, `le_center_iff_injectiveSet_eq_empty`, `injectiveSet_ncard_of_nonCentral_ncard`, `special_injectiveSet_comm_or_commutesProperly`, `card_pseudocentralizer_of_isInjectiveSet`, `pseudocentralizer_eq_centralizer_iff`, `injectiveSet_comap_heisenbergProj_ncard`, `delta`, `card_centralizer_eq_pow_delta_mul` |
| Sec. 6 (Lemmas 6.2, 6.5–6.6, 6.8–6.9, Cor. 6.7) | `PaperLib.GroupTheory.Finite.Pseudocentralizer` & [`Measure.lean`](Papers/arxiv_2405_07080/Measure.lean) | `Subgroup.pseudoChermakDelgadoMeasure`, `chermakDelgadoMeasure_comap_heisenbergProj`, `chermakDelgadoMeasure_le_pseudo_heisenbergProj`, `pseudoChermakDelgadoMeasure_heisenbergProj`, `pseudoChermakDelgadoMeasure_eq_pow_mul_chermakDelgadoMeasure`, `pseudoChermakDelgadoMeasure_comap_heisenbergProj` |
| Sec. 7 (Thms. 7.1–7.2, 7.4, Lemma 7.3, $\mathcal{PCD} \subsetneq \mathcal{CD}$, $S_3$ remark) & benchmarks | `PaperLib.GroupTheory.Finite.Pseudocentralizer` & [`Measure.lean`](Papers/arxiv_2405_07080/Measure.lean) | `PseudoChermakDelgado.instIsModularLattice`, `PseudoChermakDelgado.comapOrderIso`, `heisenbergPseudoDuality`, `isPseudoChermakDelgado_heisenbergProj_iff_exists_comap`, `pseudoChermakDelgadoOrderIso_heisenbergProj`, `maxChermakDelgadoMeasure_modHeisenberg_prime`, `maxChermakDelgadoMeasure_modHeisenberg_pow`, `isChermakDelgado_of_isPseudoChermakDelgado_heisenbergProj`, `center_isChermakDelgado_and_not_isPseudoChermakDelgado_modHeisenberg_pow`, `permFinThreeExtension_chermakDelgado_and_pseudo_witness`, `nonvacuity_witness_delta_three_mod4`, `nonvacuity_witness_delta_two_mod4`, `nonvacuity_witness_delta_one_mod4` |
| Formalization notes & repairs | [`Errata.lean`](Papers/arxiv_2405_07080/Errata.lean) & [`ErrataSpecial.lean`](Papers/arxiv_2405_07080/ErrataSpecial.lean) | `heisenbergInclAtOne_not_mul`, `not_exists_groupExtension_at_one`, `heisenbergExtension_iff_two_le`, `betaEquiv_false_at_prime_two`, `betaEquiv_repair_odd_prime`, `proof_r2_not_unit_example`, `proof_rHat2_not_unit_example`, `super_one_literal_false_example`, `properly_literal_false_example`, `special_literal_false_example`, `special_at_non_supercommuting_improper_example` |

## Umbrella Entrypoint

Import `Papers.arxiv_2405_07080` ([`Papers/arxiv_2405_07080.lean`](Papers/arxiv_2405_07080/)) to bring all six modules into scope.
