# Tropicalization through the Lens of {\L}ukasiewicz Logic, with a Topos-Theoretic Perspective (`arXiv:2409.08682v1`)

Lean 4 formalization of Antonio Di Nola, Giacomo Lenzi, and Brunella Gerla, *Tropicalization through the lens of {\L}ukasiewicz logic, with a topos theoretic perspective* (`arXiv:2409.08682v1`, 2024-09-13). All sound definitions, propositions, lemmas, theorems, and corollaries in Sections 2–4 are proved under standard Lean axioms, while Corollary 4.3 (`main.tex:614-617`) is formally refuted on canonical carriers (see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes) §5).

## Source & Attribution

- **Title**: *Tropicalization through the lens of {\L}ukasiewicz logic, with a topos theoretic perspective*
- **Author(s)**: Antonio Di Nola, Giacomo Lenzi, Brunella Gerla
- **Copyright**: Copyright © 2024 Antonio Di Nola, Giacomo Lenzi, Brunella Gerla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.08682 (`arXiv:2409.08682v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every sound definition, proposition, lemma, theorem, and corollary in Sections 2–4 of `main.tex` (`arXiv:2409.08682v1`, `main.tex:132-613`), together with sharp refinements and counterexamples for four local definitional/hypothetical discrepancies and a formal refutation of the Section 4 elementary-substructure corollary (`main.tex:614-617`), is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external megatheorems, and zero conjecture axioms. Section 5 (`main.tex:640-652`) consists solely of informal conclusions and open research directions.

## Refuted Key Results

- Refuted Corollary 4.3 (`main.tex:614-617`, `arXiv:2409.08682v1`): *"Every point $\mathbf{p}\in Pt(\widehat{\mathbb{N}^\times})$ is an elementary substructure of $\mathbf{p_{\mathbb{Q}}}$"* is disproved by `Papers.arxiv_2409_08682.not_exists_elementaryEmbedding_pInt_pRat`, `Papers.arxiv_2409_08682.not_elementarilyEquivalent_pInt_pRat`, `Papers.arxiv_2409_08682.not_isElementary_pIntSubstructure`, `Papers.arxiv_2409_08682.not_forall_flact_elementaryEmbedding_pRat`, `Papers.arxiv_2409_08682.not_forall_arithmeticPoint_elementaryEmbedding_pRat`, and `Papers.arxiv_2409_08682.refuted_corollary_point_not_elementary_substructure` (non-vacuity witnesses: `Papers.arxiv_2409_08682.nonvacuity_flat_points_refutation` and `Papers.arxiv_2409_08682.nonvacuity_pInt_pRat_flatPoints`; see [Formalization Notes](#formalization-notes) §5). Every flat point does embed into `pRat` (`Papers.arxiv_2409_08682.exists_embedding_pRat_of_isFlatAction`), and elementary embeddability into `pRat` holds if and only if every scaling map $F(n)$ is surjective (`Papers.arxiv_2409_08682.exists_elementaryEmbedding_pRat_iff`, `Papers.arxiv_2409_08682.elementarilyEquivalent_pRat_iff`, `Papers.arxiv_2409_08682.equivPRatOfSurjective`).

No downstream compiled theorem, proposition, lemma, or corollary depends on Corollary 4.3 (`main.tex:614-617`); Section 5 (`main.tex:640-652`) consists solely of informal conclusions and open directions, so every other compiled result in Sections 2–4 is proved in full.

## Module Map

### Paper Modules (`Papers/arxiv-2409.08682/`)

All declarations reside in `namespace Papers.arxiv_2409_08682`, re-exported via [`Papers/arxiv-2409.08682.lean`](Papers/arxiv_2409_08682/):

| Module | Section | Mathematical Content |
| :--- | :--- | :--- |
| [`SemifieldEquivalences.lean`](Papers/arxiv_2409_08682/SemifieldEquivalences.lean) | §2 (`main.tex:178-201`) | Idempotent semirings/semifields, strong units, Rump's equivalence, unital semifields $\simeq$ MV-algebras, idempotent semifields $\simeq$ perfect MV-algebras |
| [`ThetaInvariant.lean`](Papers/arxiv_2409_08682/ThetaInvariant.lean) | §3.1 (`main.tex:253-295`) | Varieties $\theta(A)$ and $\theta^*(A)$, homomorphism/isomorphism invariance, negation duality, Boolean + radical characterization, $\theta(C)$ |
| [`LBisemiring.lean`](Papers/arxiv_2409_08682/LBisemiring.lean) | §3.2 (`main.tex:299-336`) | $\ell$-Bisemirings (`LBisemiring`), sup/inf idempotent semiring reducts, category $\ell BS$, functors $\theta, \theta^*$, negation duality isomorphism |
| [`ThetaCharacterization.lean`](Papers/arxiv_2409_08682/ThetaCharacterization.lean) | §3.2 (`main.tex:345-364`) | Sharp Boolean–radical gluing (Lemma 3.2) and forward/repaired converse characterizations of $\theta(A)$ (Lemma 3.3) |
| [`PerfectTropicalization.lean`](Papers/arxiv_2409_08682/PerfectTropicalization.lean) | §3.3 (`main.tex:366-410`) | Positive cones with top (`IsTopCone`, `TopConeCat`, `TopConeCarrier`), Grothendieck $\ell$-group reconstruction, $Perf_{\mathbb{Q}}$, tropicalization equivalence $\mathbf{F} = \theta \circ \Delta \circ \mathrm{Detrop}$ |
| [`GeometricClasses.lean`](Papers/arxiv_2409_08682/GeometricClasses.lean) | §4 (`main.tex:490-531`) | Infinitary geometric axiomatizability of ordered subgroups of $\mathbb{Q}$ and $Perf^{\mathbb{Q}}$, plus directed-colimit obstruction for $Perf^{\mathbb{Q}}_{>0}$ |
| [`RationalSubgroupTheory.lean`](Papers/arxiv_2409_08682/RationalSubgroupTheory.lean) | §4 (`main.tex:459-488`) | Recursive enumerability of $T_{\mathbb{Q}}$ and $T_{\mathbb{Q}}^{+}$ via Robinson–Zakon theory and prescribed prime-index rational subgroups |
| [`ArithmeticToposPoints.lean`](Papers/arxiv_2409_08682/ArithmeticToposPoints.lean) | §4 (`main.tex:435-438, 539-605`) | Arithmetic topos $\widehat{\mathbb{N}^\times}$, points vs flat actions `FlactCat`, equivalences with $\mathrm{Ab}^{\mathbb{Q}}$ and $\mathrm{Perf}^{\mathbb{Q}}$, and $\Theta_{pt}$ functor |
| [`FlatPointsGeometric.lean`](Papers/arxiv_2409_08682/FlatPointsGeometric.lean) | §4 (`main.tex:606-617`) | Language $L_{Pt}$, geometric theory `ptGeomTheory`, embeddings into `pRat`, refutation of `main.tex:614-617`, exact surjectivity criterion |
| [`Errata.lean`](Papers/arxiv_2409_08682/Errata.lean) | All | Counterexamples (`OmegaThetaExt`, `mulPowRatFunctor`, `trivialActionFunctor`, `no_mvAlgebra_with_bool_punit_and_radical_changChain`), strong-unit edge cases, and non-vacuity witnesses |

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Algebra/Tropical/RumpSemifield.lean`: additively idempotent semirings/semifields, strong units, `RumpSemifield`, `DetropGroup`, Rump's equivalence, and unital Mundici–Rump equivalence.
- `PaperLib/Algebra/MVAlgebra/Perfect.lean`: MV-algebra radical/coradical, perfect MV-algebras, Chang's variety $V(C)$, Stone-splitting Boolean–radical gluing.
- `PaperLib/Algebra/MVAlgebra/DeltaEquivalence.lean`: Di Nola–Lettieri $\Delta$-functor and categorical equivalence between abelian $\ell$-groups and perfect MV-algebras, plus `ChangChain`/`Bool` instances.
- `PaperLib/ModelTheory/Geometric/GeometricTheory.lean`: countable/indexed infinitary geometric logic, theories, satisfaction, and directed colimit (`HomDirectLimit`) preservation.
- `PaperLib/ModelTheory/Algebra/RegularlyOrderedGroup.lean`: `GpIndex`, discretely/densely/regularly ordered abelian groups, Robinson–Zakon axioms, and recursive enumerability.
- `PaperLib/ModelTheory/Algebra/RegularlyOrderedEquivalence.lean`: elementary equivalence of regularly ordered abelian groups via $\kappa$-saturated extensions.

## Source Statement Coverage

| Source Claim (`main.tex`) | Lean Formalization | Status |
| :--- | :--- | :--- |
| §2 Thm 2.1 (`th:idemsemifields` / `thm:rump`, `L187-190`) | `rumpSemifieldEquivAbelianLGroup` | Proved |
| §2 Thm 2.2 (`thm:rumpmv`, `L192-195`) | `idempotentSemifield_isStrongUnit_iff`, `unitalIdempotentSemifieldEquivMVAlgebra` | Sharp strong-unit formulation (see [Formalization Notes](#formalization-notes) §1) |
| §2 Thm 2.3 (`thm:perf`, `L198-201`) | `idempotentSemifieldEquivPerfectMV` | Proved |
| §3.1 Def 3.1 & Chang example (`L253-260`) | `theta`, `thetaStar`, `theta_changChain_eq` | Proved |
| §3.1 Prop 3.1 (`L262-268`) | `mem_thetaStar_iff_mvNeg_mem_theta`, `theta_closed_mvNeg_iff_eq_thetaStar` | Proved |
| §3.1 Prop 3.2 (`L270-274`) | `IsBoolean.mem_theta`, `mem_theta_of_mem_radical`, `coradical_inter_theta_eq_singleton`, `mem_theta_iff_exists_isBoolean_add_mem_radical` | Proved |
| §3.1 Lemma 3.1 & negation remark (`L286-295`) | `mvAdd_mem_theta`, `mvMul_mem_theta`, `mvInf_mem_theta`, `mvSup_mem_theta`, `theta_closed_mvNeg_tfae` | Proved |
| §3.2 Def 3.2 (`L299-316`) | `LBisemiring`, `toSupAddIdempotentSemiring`, `toInfAddIdempotentSemiring`, `LBisemiringCat` | Proved |
| §3.2 Thm 3.1 (`L322-335`) | `ThetaSub`, `thetaLBisemiring`, `thetaFunctor`, `thetaStarFunctor`, `thetaNegDualLBisemiringEquiv` | Proved |
| §3.2 Lemma 3.2 (`L345-352`) | `boolean_radical_gluing_sharp` | Sharp `[Nontrivial B]` condition (see [Formalization Notes](#formalization-notes) §2) |
| §3.2 Lemma 3.3 (`lemma:nablageom`, `L356-363`) | `mem_Inf_thetaSub_iff`, `mem_Bool_thetaSub_iff`, `exists_isPerfect_lbisemiringEquiv_theta_of_bool_eq_bot_top`, `exists_isInVC_lbisemiringEquiv_theta_of_decomposable` | Literal converse refuted by `OmegaThetaExt`; sharp converses proved (see [Formalization Notes](#formalization-notes) §3) |
| §3.3 Def 3.3 (`L373-379`) | `IsTopCone`, `TopConeCat`, `TopConeCarrier`, `MVAlgebra.PerfectCat`, `Order.AbelianLGroupCat` | Proved |
| §3.3 Thm 3.2 (`L381-383`) | `thetaPerfectEquivalence`, `thetaCompDeltaEquivalence` | Proved |
| §3.3 Cor 3.1 (`L387-392`) | `isPerfectQ`, `PerfQCat`, `thetaQFunctor`, `thetaQEquivEssentialImage` | Proved |
| §3.3 Thm 3.3 (`L395-408`) | `tropFunctorF`, `tropEquivalenceF` | Proved |
| §4 Def 4.1 (`L435-438`) | `ArithmeticSite`, `ArithmeticPresheaf`, `ArithmeticPoint` | Proved (`ℕ+` monoid; see [Formalization Notes](#formalization-notes) §4) |
| §4 Thm 4.1 (`thm:tq`, `L461-488`) | `ratSubgroupsTheory`, `nontrivialRatSubgroupsTheory`, `isRE_ratSubgroupsTheory`, `isRE_nontrivialRatSubgroupsTheory` | Proved |
| §4 Thm 4.2 (`L500-511`) | `isGeometricAxiomatizable_ratSubgroups` | Proved |
| §4 Thm 4.3 (`L513-530`) | `isGeometricAxiomatizable_perfQ`, `not_isGeometricAxiomatizable_perfQPos` | Proved on `Perf^ℚ`; `Perf^ℚ_{>0}` colimit obstruction proved |
| §4 Thm 4.4 (`L539-541`) | `pointOpEquivNonzeroSubgroupQ`, `pointEquivNonzeroSubgroupQOp` | Proved with `Nontrivial H` and `StrictMono` homs (see [Formalization Notes](#formalization-notes) §4) |
| §4 Cor 4.1 (`L543-544`) | `pointOpEquivNonzeroPerfQ`, `pointEquivNonzeroPerfQOp`, `nonzeroSubgroupQEquivNonzeroPerfQ` | Proved with `Nontrivial H` and `strictOnRadical` homs |
| §4 Def 4.2 & Cor 4.2 (`L547-556`) | `PtQ`, `thetaPtFunctor`, `thetaFlactFunctor`, `thetaPtFunctor_obj_eq` | Proved |
| §4 Def 4.3 (`L587-594`) | `IsFlatAction`, `FlactCat`, `isFlatAction_iff_isCofiltered` | Proved |
| §4 Lemma 4.1 (`L600-601`) | `flactEquivNonzeroSubgroupQ` | Proved (`FlactCat` and nontrivial subgroups of $\mathbb{Q}$) |
| §4 Thm 4.5 (`L606-612`) | `ptLanguage`, `ptGeomTheory`, `realize_ptGeomTheory_iff`, `isGeometricAxiomatizable_pt` | Proved (with additive scaling $n \cdot q$; see [Formalization Notes](#formalization-notes) §4) |
| §4 Cor 4.3 (`L614-617`) | `not_exists_elementaryEmbedding_pInt_pRat`, `not_isElementary_pIntSubstructure`, `refuted_corollary_point_not_elementary_substructure`, `exists_elementaryEmbedding_pRat_iff` | **Refuted** (see `## Refuted Key Results` & [Formalization Notes](#formalization-notes) §5) |

## Formalization Notes

The five items below document verified mathematical clarifications between literal phrasings in `main.tex` (`arXiv:2409.08682v1`) and the corresponding statements on canonical carriers, together with formally verified counterexamples, non-vacuity witnesses, and sharp formulations in `namespace Papers.arxiv_2409_08682`.

### 1. Strong Unit Definition in Idempotent Semifields (`main.tex:192`, `arXiv:2409.08682v1`)

In `main.tex:192` (prior to Theorem 2.2), $u \in F$ is defined to be a strong unit when $u \neq 0$ and for every $x \in F$ with $x \neq 0$ there is $n$ such that $x^n \leq u$. Compared with Mundici's strong order unit condition ($0 \leq u$ and $\forall g \in G, \exists n \geq 1, g \leq n u$, `main.tex:141-145`) transferred along detropicalization $G = (F \setminus \{0\}, \cdot, 1)$, three adjustments are needed:
1. The positivity condition $1 \leq u$ is omitted (without it, $u = \mathrm{of}(-1)$ in `Tropical.RumpSemifield ℤ` satisfies $\neg (1 \leq u)$, witnessed by `Papers.arxiv_2409_08682.neg_one_int_not_strongUnit_order`).
2. Without $n \geq 1$, $x^0 = 1 \leq 1$ makes the non-strong-unit $u = 1$ in `Tropical.RumpSemifield ℤ` satisfy the literal quantified inequality (`Papers.arxiv_2409_08682.literal_strongUnit_holds_at_one_int`).
3. With $n \geq 1$, the inequality direction is reversed ($x^n \leq u$ instead of $x \leq u^n$): even at the genuine strong unit $u = \mathrm{of}(1)$ in `Tropical.RumpSemifield ℤ`, the element $x = \mathrm{of}(2)$ satisfies $\neg (x^n \leq u)$ for every $n \geq 1$ (`Papers.arxiv_2409_08682.strongUnit_of_one_int_counterexample_pos_exp`).

The sharp definition `Tropical.IdempotentSemifield.IsStrongUnit u` (`1 ≤ u ∧ ∀ x ≠ 0, ∃ n, x ≤ u ^ n`) restores Theorem 2.2 in `Papers.arxiv_2409_08682.unitalIdempotentSemifieldEquivMVAlgebra` (via `Papers.arxiv_2409_08682.idempotentSemifield_isStrongUnit_iff`).

### 2. Trivial Boolean Algebra in Lemma 3.2 (`main.tex:345-346`, `arXiv:2409.08682v1`)

In `main.tex:345-346`, Lemma 3.2 states that for any Boolean algebra $B$ and any perfect MV-algebra $P$, there exists $A \in V(C)$ with $B(A) = B$ and $Rad(A) = Rad(P)$. When $B$ is the one-element Boolean algebra (`PUnit`), $0 = 1$ forces $A$ itself to be trivial (`Subsingleton A`), so `radical A` has only one element and cannot be isomorphic to `radical ChangChain` (`Papers.arxiv_2409_08682.no_mvAlgebra_with_bool_punit_and_radical_changChain`). Requiring `[Nontrivial B]` yields the sharp statement `Papers.arxiv_2409_08682.boolean_radical_gluing_sharp`.

### 3. Characterization of $\theta(A)$ in Lemma 3.3 (`main.tex:356-361`, `arXiv:2409.08682v1`)

In `main.tex:356-361` (Lemma 3.3), the reverse direction states that an $\ell$-bisemiring $S$ equals $\theta(A)$ for some $A \in V(C)$ whenever `(Inf(S), ⊕, ⊙, ∧, ∨)` is the radical of an MV-algebra and `(Bool(S), ⊕, ⊙)` is a Boolean algebra with join `⊕` and meet `⊙`.

In any $A \in V(C)$ and every $x \in \theta(A)$, the decomposition $x = b \oplus \varepsilon$ ($b$ Boolean, $\varepsilon \in Rad(A)$) implies $x \odot x = b \in Bool(\theta(A))$ (`Papers.arxiv_2409_08682.thetaSub_mvMul_self_isBoolean`). On the other hand, we construct the $\ell$-bisemiring `Papers.arxiv_2409_08682.OmegaThetaExt` ($\mathrm{rad}(0) < \mathrm{rad}(1) < \cdots < \omega < \top$), extending $\theta(C)$ by one intermediate element $\omega$ with $\omega \oplus \mathrm{rad}(n) = \omega \oplus \omega = \omega$, $\omega \odot \omega = \mathrm{rad}(1)$, and $\top$ as multiplicative identity:
- `Papers.arxiv_2409_08682.bool_omegaThetaExt_eq_bot_top` proves `LBisemiring.Bool OmegaThetaExt = {⊥, ⊤}` with Boolean algebra operations `⊔ = ⊕` and `⊓ = ⊙` isomorphic to `Bool`.
- `Papers.arxiv_2409_08682.inf_omegaThetaExt_equiv_radical_changChain` constructs an explicit bijection from `LBisemiring.Inf OmegaThetaExt` onto `MVAlgebra.radical MVAlgebra.ChangChain` preserving `0`, `≤`, `⊕`, `⊙`, `∧`, and `∨`.
- `Papers.arxiv_2409_08682.not_exists_inVC_lbisemiringEquiv_omegaThetaExt` proves (in every universe) that there exists no `A ∈ V(C)` with `OmegaThetaExt ≃_ℓBS ThetaSub A`, because $\omega \odot \omega = \mathrm{rad}(1) \notin Bool(\mathrm{OmegaThetaExt})$.

Sharp converses for both the perfect case (`Papers.arxiv_2409_08682.exists_isPerfect_lbisemiringEquiv_theta_of_bool_eq_bot_top`) and the general $V(C)$ case (`Papers.arxiv_2409_08682.exists_isInVC_lbisemiringEquiv_theta_of_decomposable`, using `IsThetaGlued` together with non-vacuity witness `Papers.arxiv_2409_08682.isThetaGlued_booleanRadicalGlue`) are proved in `ThetaCharacterization.lean`.

### 4. Topos $\widehat{\mathbb{N}^\times}$ Monoid, Nontriviality, Morphisms, and Additive Action (`main.tex:436, 513-544, 600-606`, `arXiv:2409.08682v1`)

1. **Monoid $\mathbb{N}^\times$ (`main.tex:436`)**: Described informally as "the monoid of integers with multiplication"; following Connes–Consani (2016), the intended monoid is the positive integers $\mathbb{N}^+$ (`PNat`, formalized in `ArithmeticSite`).
2. **Nontriviality vs. geometric closure (`main.tex:513-514, 539-544, 600-601`)**:
   - The trivial `PNat`-action on `PUnit` (`Papers.arxiv_2409_08682.trivialActionFunctor`, corresponding to $\{0\} \leq \mathbb{Q}$) violates flatness condition (3) because $1 \cdot () = 2 \cdot ()$ admits no $p \in \mathbb{N}^+$ with $1 \cdot p = 2 \cdot p$ (`Papers.arxiv_2409_08682.trivialAction_not_isFlatAction`). Accordingly, Theorem 4.4, Corollary 4.1, and Lemma 4.1 hold on nontrivial subgroups `NonzeroSubgroupQCat` (`Nontrivial H`) and `NonzeroPerfQCat`.
   - Conversely, the full geometric class $Perf^{\mathbb{Q}}$ includes `Bool ≃_MV Delta ⊥` (`Papers.arxiv_2409_08682.isGeometricAxiomatizable_perfQ`), whereas restricting to nontrivial $H$ (`isInPerfQPos`) fails closure under directed colimits (`ChangChain` collapsing onto `Bool`) and is not geometrically axiomatizable (`Papers.arxiv_2409_08682.not_isGeometricAxiomatizable_perfQPos`).
3. **Morphisms of $Ab^{\mathbb{Q}}$ and $Perf^{\mathbb{Q}}$ (`main.tex:539-544`)**: Increasing (`Monotone`) homomorphisms include the zero homomorphism (`Papers.arxiv_2409_08682.zeroHom_not_strictMono`), and arbitrary `MVHom`s include `MVAlgebra.Delta.map 0` (`Papers.arxiv_2409_08682.deltaMap_zero_not_strictOnRadical`), whereas morphisms induced by points correspond to strictly monotone homomorphisms (`NonzeroSubgroupQHom`, `strictMono`) and strict-on-radical MV-homomorphisms (`NonzeroPerfQHom`, `strictOnRadical`).
4. **Action on $\mathbf{p_{\mathbb{Q}}}$ (`main.tex:606`)**: Written as $F_{\mathbb{Q}}(n, q) \to q^n$; multiplicative exponentiation `Papers.arxiv_2409_08682.mulPowRatFunctor` on $\mathbb{Q}_{>0}$ fails flatness condition (2) at $y = 2, z = 3$ since $2^n = 3^m$ has no solution in $\mathbb{N}^+$ (`Papers.arxiv_2409_08682.mulPowRat_fails_cone`, `Papers.arxiv_2409_08682.mulPowRat_not_isFlatAction`). The flat action representing $\mathbb{Q}$ is additive scaling $n \cdot q$ (`pRatFunctor`), matching Connes–Consani (2016).
5. **Minor notational clarifications**: `main.tex:516` writes $(\Delta(A))^+ \subseteq \mathbb{Q}$ for $(\Delta^{-1}(A))^+ \subseteq \mathbb{Q}$; `main.tex:548` writes $Pt(\mathbb{N}^\times)$ for $Pt(\widehat{\mathbb{N}^\times})$ and alternates $Pt_{\mathbb{Q}}/pt_{\mathbb{Q}}$; `main.tex:600` writes $Flact(X)$ for $Flact(\mathbb{N}^\times)$; `main.tex:540-544` uses the contravariant orientation `ArithmeticPoint.{0}ᵒᵖ ≌ NonzeroSubgroupQCat`.

### 5. Refutation of the Elementary-Substructure Corollary (`main.tex:614-617`, `arXiv:2409.08682v1`)

Corollary 4.3 (`main.tex:614-617`, `arXiv:2409.08682v1`) asserts that every point $\mathbf{p} \in Pt(\widehat{\mathbb{N}^\times})$ is an elementary substructure of $\mathbf{p_{\mathbb{Q}}}$.

While every flat point `F : FlactCat.{0}` does embed as a first-order substructure of `pRat` in `ptLanguage` (`Papers.arxiv_2409_08682.exists_embedding_pRat_of_isFlatAction`, `Papers.arxiv_2409_08682.exists_equiv_substructure_pRat_of_isFlatAction`), the embedding need not be elementary:
- Consider `pInt` ($\mathbb{Z}_{>0}$ with $F_n(k) = n k$, corresponding to $\mathbb{Z} \leq \mathbb{Q}$) and `pRat` ($\mathbb{Q}_{>0}$ with $F_n(q) = n q$). Both are genuine flat actions/points (`Papers.arxiv_2409_08682.nonvacuity_pInt_pRat_flatPoints`), and `pIntEquivSubstructure` identifies `pInt` with the substructure `pIntSubstructure` of `pRat` (`Papers.arxiv_2409_08682.nonvacuity_flat_points_refutation`).
- Let `divisibleByTwoSentence` be the first-order $L_{Pt}$-sentence $\forall x\,\exists y\,(F_2(y) = x)$. Then `pRat ⊨ divisibleByTwoSentence` (`Papers.arxiv_2409_08682.pRat_models_divisibleByTwo`), whereas `¬ (pInt ⊨ divisibleByTwoSentence)` (`Papers.arxiv_2409_08682.not_pInt_models_divisibleByTwo`, since $2y = 1$ has no solution in $\mathbb{Z}_{>0}$).
- Consequently, `Papers.arxiv_2409_08682.not_elementarilyEquivalent_pInt_pRat`, `Papers.arxiv_2409_08682.not_exists_elementaryEmbedding_pInt_pRat`, `Papers.arxiv_2409_08682.not_isElementary_pIntSubstructure`, `Papers.arxiv_2409_08682.not_forall_flact_elementaryEmbedding_pRat`, `Papers.arxiv_2409_08682.not_forall_arithmeticPoint_elementaryEmbedding_pRat`, and `Papers.arxiv_2409_08682.refuted_corollary_point_not_elementary_substructure` refute the corollary under standard Lean axioms.
- Conversely, `Papers.arxiv_2409_08682.elementarilyEquivalent_pRat_iff` and `Papers.arxiv_2409_08682.exists_elementaryEmbedding_pRat_iff` establish the exact criterion: a flat point $F$ embeds elementarily into `pRat` (equivalently, is elementarily equivalent to `pRat`) if and only if every scaling map $F(n)$ is surjective, in which case `Papers.arxiv_2409_08682.equivPRatOfSurjective` shows $F \simeq \mathbf{p_{\mathbb{Q}}}$.
