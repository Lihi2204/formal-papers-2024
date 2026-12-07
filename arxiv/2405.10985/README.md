# Formalization of arXiv:2405.10985 — *Reflections and quotients in Coxeter groups*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Paolo Sentinelli, *Reflections and quotients in Coxeter groups*, *Comptes Rendus. Mathématique* (2025), DOI `10.5802/crmath.714` ([arXiv:2405.10985](https://arxiv.org/abs/2405.10985))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv_2405_10985.lean` (`Papers.arxiv_2405_10985`)
- **Reused foundations**:
  - `PaperLib.Combinatorics.CoxeterPoset.{WeakOrder,WeakLattice,BhzOrder}`
  - `PaperLib.GroupTheory.Coxeter.ParabolicLattice`
  - `TauCeti.GroupTheory.Coxeter.{Parabolic,Bruhat,Restriction}`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

None (`## Formalization Notes`).

## Source & Attribution

- **Title**: *Reflections and quotients in Coxeter groups*
- **Author(s)**: Paolo Sentinelli
- **Copyright**: Copyright © 2024 Paolo Sentinelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10985 (`arXiv:2405.10985v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

All general theorems are proved unconditionally for arbitrary (possibly infinite-rank) Coxeter systems `cs : CoxeterSystem M W` without `[Fintype]`, `[Finite]`, or `[DecidableEq]` assumptions:

1. **Simple Descent Sets, Maximal Parabolic Projections & Deodhar's Bruhat Splitting (`ParabolicBruhat.lean`)**:
   - Defines `CoxeterSystem.rightDescents` ($D_R(w)$), `CoxeterSystem.leftDescents` ($D_L(w)$), and `CoxeterSystem.maxParabolicProj` ($P^{(s)}(w) = w^{S \setminus \{s\}}$), proving unconditional finiteness via parabolic support (`finite_rightDescents`), nested projection absorption $I \subseteq J \implies P^J \circ P^I = P^J$ (`minimalCosetRep_minimalCosetRep_of_subset`), and $w^{S \setminus D_R(w)} = w$ (`minimalCosetRep_compl_rightDescents`).
   - Proves Deodhar's Bruhat-splitting theorem $u^{I \cap J} \le v^{I \cap J} \iff u^I \le v^I \land u^J \le v^J$ (`bruhatLE_minimalCosetRep_inter_iff`) and deduces Proposition `\label{deodhar}` (`bruhatLE_iff_forall_maxParabolicProj`): $u \le v \iff \forall s \in D_R(u),\, P^{(s)}(u) \le P^{(s)}(v)$.
   - Establishes unconditionally the parabolic reflection-inversion formulas (`\label{eq0}`–`\label{eq3}`), including $T_L(v^J) = T_L(v) \setminus v W_J v^{-1}$ (`leftInversions_minimalCosetRep`) and $w s w^{-1} \in T_L(w^J) \iff s \notin J$ for $s \in D_R(w)$ (`conj_simple_mem_leftInversions_minimalCosetRep_iff_notMem`).

2. **Parabolic Reflection-Inversion Unions, Right-Weak Joins & Reduced Words (`ReflectionQuotient.lean`)**:
   - Proves Theorem `\label{teorema riflessioni}` (`leftInversions_eq_union_biUnion_minimalCosetRep` and `leftInversions_eq_union_sInter_minimalCosetRep`): for $u \le_R v$ and $E \subseteq \mathcal{P}(S)$ with $\bigcap_{J \in E} J = S \setminus D_R(u^{-1} v)$, $T_L(v) = T_L(u) \cup \bigcup_{J \in E} T_L(v^J)$.
   - Deduces Corollary `\label{corollario teorema riflessioni}` (`leftInversions_eq_union_biUnion_maxParabolicProj`), injectivity of $w \mapsto \{w^{S \setminus \{s\}} : s \in D_R(w)\}$ (`maxParabolicProjSet_injective`), Corollary `\label{cor join}` (`isLUB_rightWeak_maxParabolicProj` and `isLUB_rightWeak_setOf_maxParabolicProj` in the bundled right weak meet-semilattice `cs.RightWeak`), the reduced-expression union formula (`leftInversions_wordProd_eq_biUnion_take_maxParabolicProj`, `leftInversions_eq_biUnion_take_maxParabolicProj`, `leftInversions_wordProd_eq_iUnion_fin_maxParabolicProj`), and Corollary `\label{corollario riflessioni}` (`rightWeakLE_of_maxParabolicProj_eq`).

3. **Boolean Poset Isomorphism, Atoms & Union Minimality (`BooleanPoset.lean`)**:
   - Formalizes $\mathcal{T}^K_w = \{T_L(w^{K \cup J}) : J \subseteq D_R(w)\}$ (`quotientInversionFamily`) ordered by subset inclusion and proves Proposition `\label{prop minimale}` (`quotientInversionOrderIsoBool` and `quotientInversionOrderIsoSetRightDescents`): $\mathcal{T}^K_w \simeq_o \mathcal{P}(\{1, \dots, n\})$ for $K \subseteq S \setminus D_R(w)$ and $n = |D_R(w)|$ (`ncard_quotientInversionFamily`).
   - Characterizes the atoms of $\mathcal{T}^{S \setminus D_R(w)}_w$ as the sets $T_L(w^{S \setminus \{s\}})$ for $s \in D_R(w)$ (`isAtom_quotientInversionFamily_compl_iff`) and proves the union-minimality witness $w s w^{-1} \in T_L(w^{S \setminus \{s\}}) \setminus \bigcup_{r \in D_R(w) \setminus \{s\}} T_L(w^{S \setminus \{r\}})$ (`conj_simple_mem_leftInversions_maxParabolicProj_sdiff`).

4. **Type $B_4$ Example & Intended-Domain Non-Vacuity (`TypeBFour.lean`)**:
   - Constructs the paper's type $B_4$ Coxeter matrix (`CoxeterMatrix.typeBFour`, with $m(s_0, s_1) = 4$ and $m(s_1, s_2) = m(s_2, s_3) = 3$) and verifies all identities of Example 2.3 for $u = s_2 s_3 s_2$ and $v = s_2 s_3 s_2 s_1 s_0 s_2 s_3$ across every `cs : CoxeterSystem CoxeterMatrix.typeBFour W`, together with the concrete intended-domain joint non-vacuity witness `exists_typeBFour_nonvacuity_witness` on `CoxeterMatrix.typeBFour.toCoxeterSystem`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Notation & Prop. `\label{deodhar}` (lines 120–179) | `ParabolicBruhat.lean` | `rightDescents`, `leftDescents`, `maxParabolicProj`, `minimalCosetRep_minimalCosetRep_of_subset`, `bruhatLE_minimalCosetRep_inter_iff`, `bruhatLE_iff_forall_maxParabolicProj` |
| Sec. 2, Eqs. `\label{eq0}`–`\label{eq3}` (lines 206–222) | `ParabolicBruhat.lean` | `rightInversions_eq_conj_leftInversions`, `disjoint_rightInversions_minimalCosetRep_parabolic`, `leftInversions_eq_union_minimalCosetRep_rightParabolicPart`, `leftInversions_minimalCosetRep` |
| Sec. 2, Thm. `\label{teorema riflessioni}` & Eq. `\label{eq5}` (lines 201–241) | `ReflectionQuotient.lean` | `conj_leftInversions_minimalCosetRep_inv_mul`, `conj_leftInversions_minimalCosetRep_inv_mul_subset`, `leftInversions_eq_union_biUnion_minimalCosetRep`, `leftInversions_eq_union_sInter_minimalCosetRep` |
| Sec. 2, Cor. `\label{corollario teorema riflessioni}` (lines 125, 243–246) | `ReflectionQuotient.lean` | `leftInversions_eq_union_biUnion_maxParabolicProj`, `leftInversions_eq_biUnion_maxParabolicProj` |
| Sec. 2, Type $B_4$ Example (lines 248–258) | `TypeBFour.lean` | `CoxeterMatrix.typeBFour`, `typeBFourElemU`, `typeBFourElemV`, `rightWeakLE_typeBFourElemU_typeBFourElemV`, `rightDescents_typeBFourElemV`, `rightDescents_inv_typeBFourElemU_mul_typeBFourElemV`, `leftInversions_typeBFourElemU`, `maxParabolicProj_three_typeBFourElemV`, `leftInversions_maxParabolicProj_three_typeBFourElemV`, `maxParabolicProj_zero_typeBFourElemV`, `leftInversions_maxParabolicProj_zero_typeBFourElemV`, `leftInversions_typeBFourElemV`, `exists_typeBFour_nonvacuity_witness` |
| Sec. 2, Uniqueness remark & Cor. `\label{cor join}` (lines 132, 261–269) | `ReflectionQuotient.lean` | `maxParabolicProjSet`, `maxParabolicProjSet_injective`, `isLUB_rightWeak_maxParabolicProj`, `isLUB_rightWeak_setOf_maxParabolicProj` |
| Sec. 2, Reduced-expression Corollary (lines 272–277) | `ReflectionQuotient.lean` | `leftInversions_wordProd_eq_biUnion_take_maxParabolicProj`, `leftInversions_eq_biUnion_take_maxParabolicProj`, `leftInversions_wordProd_eq_iUnion_fin_maxParabolicProj` |
| Sec. 2, Cor. `\label{corollario riflessioni}` (lines 281–286) | `ReflectionQuotient.lean` | `rightWeakLE_of_maxParabolicProj_eq` |
| Sec. 2, Prop. `\label{prop minimale}`, atoms & union minimality (lines 288–319) | `BooleanPoset.lean` | `quotientInversionFamily`, `quotientInversionOrderIsoSetRightDescents`, `quotientInversionOrderIsoBool`, `ncard_quotientInversionFamily`, `isAtom_quotientInversionFamily_compl_iff`, `conj_simple_mem_leftInversions_maxParabolicProj_sdiff` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2405_10985/ParabolicBruhat.lean` | 791 |
| `Papers/arxiv_2405_10985/ReflectionQuotient.lean` | 659 |
| `Papers/arxiv_2405_10985/BooleanPoset.lean` | 613 |
| `Papers/arxiv_2405_10985/TypeBFour.lean` | 860 |
| `Papers/arxiv_2405_10985.lean` | 118 |
| **Total (`Papers/arxiv-2405.10985*`)** | **3,041** |
