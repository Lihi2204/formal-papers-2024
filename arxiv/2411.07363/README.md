# Intuitionistic Logic, Dual Intuitionistic Logic, and Modality (`arXiv:2411.07363v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of the preprint *"Intuitionistic logic, dual
intuitionistic logic, and modality"* by Safal Raman Aryal (`arXiv:2411.07363v4`).

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies encountered while
formalizing Safal Raman Aryal, *"Intuitionistic logic, dual intuitionistic logic, and modality"*,
`arXiv:2411.07363v4` (2024-11-11). Each item cites the exact location in
`coheyting.tex`, gives the compiling counterexample on canonical
carriers, and records the corresponding amended statement proved under standard Lean axioms.

---

### 1. Ideal vs. Filter Quotients of Heyting Algebras (`coheyting.tex`, Definition 1.0.15 & Proposition 1.0.5, lines 309–335)

- **Source location (`arXiv:2411.07363v4`)**: Section 1, Definition 1.0.15 (lines 309–313) and
  Proposition 1.0.5 (lines 314–335).
- **Statement in source**: For a Heyting algebra $H$ and a lattice ideal $I \subseteq H$,
  Definition 1.0.15 defines $x R y$ by $x \to y \in I \iff y \to x \in I$, Proposition 1.0.5 writes
  $x R y \iff (x \to y) \wedge (y \to x) \in I$ with $[z]_R \le [x]_R \to [y]_R \iff z \to (x \to y) \in I$,
  and lines 333–335 state that $H / I$ is a Heyting algebra whose projection $\varphi : H \to H / I$
  is a surjective Heyting algebra homomorphism collapsing $I$ onto $0_H$.
- **Note**: Heyting algebras are $1$-regular rather than $0$-regular: congruences on a
  Heyting algebra correspond bijectively to *filters* (collapsing $F$ onto $1_H = \top$), whereas
  lattice ideals do not in general define Heyting congruences or zero-kernels of Heyting
  homomorphisms:
  1. For any proper ideal $I$ ($\top \notin I$), $(x \to x) \wedge (x \to x) = \top \notin I$, so
     the relation $(x \to y) \wedge (y \to x) \in I$ is irreflexive on all of $H$.
  2. On the three-element chain Heyting algebra $H = \mathrm{Fin}\, 3 = \{0 < 1 < 2\}$ with proper
     principal ideal $I = \{0, 1\}$, the relation $x \to y \in I \iff y \to x \in I$ reduces to
     equality on $\mathrm{Fin}\, 3$ (failing to identify $1 \in I$ with $0$). Moreover, since
     $1^{\mathrm{c}} = 0$ in $\mathrm{Fin}\, 3$, any Heyting algebra homomorphism
     $\varphi : \mathrm{Fin}\, 3 \to K$ with $\varphi(1) = \bot_K$ satisfies
     $\top_K = (\varphi(1))^{\mathrm{c}} = \varphi(1^{\mathrm{c}}) = \varphi(0) = \bot_K$, so no
     Heyting quotient into a nontrivial Heyting algebra can collapse $I = \{0, 1\}$ onto $\bot$.
- **Lean counterexamples**:
  - `Papers.arxiv_2411_07363.not_refl_idealInfHimpRel` (`HeytingOpenSets.lean`)
  - `Papers.arxiv_2411_07363.idealIffRel_fin3_eq` (`HeytingOpenSets.lean`)
  - `Papers.arxiv_2411_07363.heytingHom_fin3_one_ne_bot` and
    `Papers.arxiv_2411_07363.not_exists_heytingHom_fin3_zeroKer_superset` (`HeytingOpenSets.lean`)
- **Sharp amended statements**:
  - For any **filter** $F$ (`Order.PFilter H`) on a Heyting algebra $H$, the relation
    $(x \Rightarrow y) \sqcap (y \Rightarrow x) \in F$ is a Heyting congruence, $H \mathbin{\!/\!} F$ is a Heyting
    algebra, and `filterQuotientMk F : HeytingHom H (H ⧸ F)` is surjective with
    `filterQuotientMk_eq_iff`,
    `filterQuotientMk F z ≤ filterQuotientMk F x ⇨ filterQuotientMk F y ↔ z ⇨ (x ⇨ y) ∈ F`
    (`filterQuotientMk_le_himp_iff`), and `filterQuotientMk F x = ⊤ ↔ x ∈ F`
    (`HeytingOpenSets.lean`, alongside general congruence quotients `HeytingCongruence.Quotient`
    and the bijection `HeytingCongruence.equivPFilter`).
  - Dually, for any **ideal** $I$ (`Order.Ideal H`) on a **co-Heyting algebra** $H$, the relation
    $(x \setminus y) \sqcup (y \setminus x) \in I$ is a co-Heyting congruence,
    `CoheytingIdealQuotient I` is a co-Heyting algebra, and `coheytingIdealMk I` is a surjective
    co-Heyting homomorphism collapsing $I$ onto $\bot$ (`coheytingIdealMk_eq_bot_iff` in
    `CoheytingAlgebra.lean`).

---

### 2. Forward Direction of the Open-Map Criterion for Heyting Pullbacks (`coheyting.tex`, Proposition 2.0.2, lines 418–436)

- **Source location (`arXiv:2411.07363v4`)**: Section 2, Proposition 2.0.2 (lines 418–436).
- **Statement in source**: A continuous map $f : Y \to X$ induces a Heyting algebra homomorphism
  $\varphi = f^{-1} : \mathcal{O}(X) \to \mathcal{O}(Y)$ if and only if $f$ is an open map.
- **Note**: The reverse implication ($f$ continuous and open $\implies f^{-1}$ is a Heyting
  algebra homomorphism) holds unconditionally for all topological spaces. The forward implication
  (whose proof on lines 425–430 treats $U = f(V)$ as already open on line 427) fails without
  separation/Alexandrov hypotheses on $X$: on $Y = \mathrm{Bool}$ with the discrete topology
  ($\bot$) and $X = \mathrm{Bool}$ with the indiscrete topology ($\top$), $f = \mathrm{id} : Y \to X$
  is a continuous bijection whose open-set pullback $f^{-1} : \mathcal{O}(X) \to \mathcal{O}(Y)$ is
  an injective Heyting algebra homomorphism, yet $f$ is not an open map because $\{\mathrm{true}\}$
  is open in $Y$ and not open in $X$. In general, preservation of $\Rightarrow$ by `Opens.comap f`
  is equivalent to $f^{-1}(\mathrm{int}(U^{\mathrm{c}} \cup V)) = \mathrm{int}(f^{-1}(U^{\mathrm{c}} \cup V))$
  (equivalently $f^{-1}(\mathrm{cl}(U \setminus V)) = \mathrm{cl}(f^{-1}(U \setminus V))$) for all
  open $U, V \subseteq X$.
- **Lean counterexample**:
  `Papers.arxiv_2411_07363.exists_continuous_bijective_heytingPullback_not_isOpenMap`
  (`DualityFunctors.lean`).
- **Sharp amended statements**:
  - Unconditional $(\Leftarrow)$ direction: `opensComapHeytingHomOfIsOpenMap` (`DualityFunctors.lean`).
  - Exact topological characterization on arbitrary spaces: `opensComap_map_himp_iff` and
    `opensComap_map_himp_iff_preimage_closure` (`DualityFunctors.lean`).
  - Openness equivalence under `[AlexandrovDiscrete X] [T0Space X]` (in particular for every finite
    $T_0$ space `[Finite X] [T0Space X]`):
    `opensComap_preserves_himp_iff_isOpenMap_of_alexandrov_t0` and
    `opensComap_preserves_himp_iff_isOpenMap_of_finite_t0` (`DualityFunctors.lean`).

---

### 3. Ordinary Prime Filters vs. Completely Prime Filters in the $\mathbf{Top}$–$\mathbf{Frm}^{\mathrm{op}}$ Adjunction (`coheyting.tex`, Propositions 2.0.4 & 2.0.5, lines 486–548)

- **Source location (`arXiv:2411.07363v4`)**: Section 2, Proposition 2.0.4 (lines 486–504) and
  Proposition 2.0.5 (lines 516–548).
- **Statement in source**: Proposition 2.0.4 defines $G : \mathbf{Frm} \to \mathbf{Top}^{\mathrm{op}}$
  by sending a frame $H$ to the space of *all prime filters* on $H$, and Proposition 2.0.5 states
  that $F : \mathbf{Top} \to \mathbf{Frm}^{\mathrm{op}}$ ($X \mapsto \mathcal{O}(X)$) is left
  adjoint to $G$ (remarking on lines 545–546 that not every frame generates a space with points).
- **Note**: While prime-filter pullback does define a contravariant functor
  `frmPrimeSpecFunctor : Frm ⥤ TopCatᵒᵖ`, frame homomorphisms preserve *arbitrary* suprema rather
  than merely finite joins (and line 526 invokes $H \cong \mathcal{O}(G(H))$, which fails for
  non-spatial frames), so the right adjoint to $F : \mathbf{Top} \to \mathbf{Frm}^{\mathrm{op}}$
  must take **completely prime filters** (localic points `Locale.PT H = FrameHom H Prop`), not all
  prime filters. On the one-point space $X = \mathrm{PUnit}$ and the nontrivial pointless atomless
  Boolean frame $H = \mathrm{regularOpensSublocale}\, \mathbb{Q}$, the hom-type
  $\mathrm{Hom}_{\mathbf{Frm}^{\mathrm{op}}}(F(\mathrm{PUnit}), H) \simeq \mathrm{FrameHom}\, H\, \mathrm{Prop}$
  is empty, whereas $\mathrm{Hom}_{\mathbf{Top}}(\mathrm{PUnit}, \mathrm{PrimeFilterSpec}(H))$ is
  nonempty by Birkhoff's prime filter theorem.
- **Lean counterexample**: `Papers.arxiv_2411_07363.isEmpty_adjunction_topToFrmOp_primeSpec`
  (`DualityFunctors.lean`).
- **Sharp amended statements**:
  - Localic point adjunction on $\mathbf{Frm}$: `adjunctionTopToFrmOpPoint` and
    `topToFrmOpPointHomEquiv` (`DualityFunctors.lean`).
  - Full prime-filter adjunction on bounded distributive lattices $\mathbf{BddDistLat}$:
    `adjunctionTopToBddDistLatOpPrimeSpec` (`DualityFunctors.lean`), together with the finite-frame
    homeomorphism `homeomorphPTPrimeFilterSpecOfFinite` identifying localic points with prime
    filters when `[Finite H]`.

---

### 4. Co-Implication Argument Order on $H^{\mathrm{op}}$ and Covariant vs. Contravariant Equivalence of $\mathbf{Heyt}$ and $\mathbf{CoHeyt}$ (`coheyting.tex`, Propositions 3.0.1 & 3.0.3, lines 591–652)

- **Source location (`arXiv:2411.07363v4`)**: Section 3, Proposition 3.0.1 (lines 591–616) and
  Proposition 3.0.3 (lines 639–652).
- **Statement in source**:
  1. Proposition 3.0.1 states that in the order-dual co-Heyting algebra $H^{\mathrm{op}}$ of a
     Heyting algebra $H$, co-implication $\leftarrow$ characterized by
     $a \leftarrow b \le_{H^{\mathrm{op}}} z \iff a \le_{H^{\mathrm{op}}} b \vee_{H^{\mathrm{op}}} z$
     satisfies $a \to b = a \leftarrow b$.
  2. Proposition 3.0.3 denotes the category of co-Heyting algebras by $\mathbf{Heyt}^{\mathrm{op}}$
     and states that $\mathbf{Heyt}$ is *anti-isomorphic* to the category of co-Heyting algebras.
- **Note**:
  1. Reversing the order on $H$ translates
     $\tilde{a} \setminus \tilde{b} \le_{H^{\mathrm{op}}} \tilde{z} \iff \tilde{a} \le_{H^{\mathrm{op}}} \tilde{b} \sqcup_{H^{\mathrm{op}}} \tilde{z}$
     into $b \sqcap_H z \le_H a$, i.e., $z \le_H b \Rightarrow_H a$ rather than $a \Rightarrow_H b$.
     On $H = \mathrm{Bool}$ with $a = \mathrm{true}$ and $b = \mathrm{false}$,
     $\mathrm{ofDual}(\mathrm{toDual}\, \mathrm{true} \setminus \mathrm{toDual}\, \mathrm{false}) = (\mathrm{false} \Rightarrow \mathrm{true}) = \mathrm{true} \neq \mathrm{false} = (\mathrm{true} \Rightarrow \mathrm{false})$.
  2. Order-dualizing objects $H \mapsto H^{\mathrm{op}}$ preserves the direction of homomorphisms
     (Proposition 3.0.2), yielding a **covariant** equivalence $\mathbf{Heyt} \simeq \mathbf{CoHeyt}$.
     By contrast, $\mathbf{Heyt}^{\mathrm{op}}$ and $\mathbf{CoHeyt}$ are not equivalent as
     categories: in $\mathbf{Heyt}^{\mathrm{op}}$ every morphism into the initial object
     $\mathrm{op}(\mathrm{PUnit})$ is an isomorphism, whereas in $\mathbf{CoHeyt}$ the initial
     object $\mathrm{Bool}$ admits the non-injective co-Heyting homomorphism
     $\mathrm{Fin}\, 3 \to \mathrm{Bool}$ ($0, 1 \mapsto \mathrm{false}$, $2 \mapsto \mathrm{true}$).
- **Lean counterexamples**:
  - `Papers.arxiv_2411_07363.orderDual_sdiff_ne_himp_bool` (`CoheytingAlgebra.lean`)
  - `Papers.arxiv_2411_07363.isEmpty_heytAlgOpEquivCoheytAlg` (`CoheytingAlgebra.lean`)
- **Sharp amended statements**:
  - `ofDual_toDual_sdiff` (`ofDual (toDual a \ toDual b) = b ⇨ a`) and `ofDual_hnot_toDual`
    (`ofDual (￢toDual a) = aᶜ`) in `CoheytingAlgebra.lean`.
  - Covariant category equivalence `heytAlgEquivCoheytAlg : HeytAlg ≌ CoheytAlg` and opposite
    equivalence `heytAlgOpEquivCoheytAlgOp : HeytAlgᵒᵖ ≌ CoheytAlgᵒᵖ` in `CoheytingAlgebra.lean`.

---

### 5. Modal $\mathsf{S5}$ Schema, Alexandrov Specialization Exactness, and Three-World Fork Details (`coheyting.tex`, Definition 4.0.5(4), Proposition 4.0.1 proof, and Example 4.0.2, lines 1033–1038, 1119–1131, 1189–1199)

- **Source location (`arXiv:2411.07363v4`)**: Section 4, Definition 4.0.5(4) (lines 1033–1038),
  proof of Proposition 4.0.1 (lines 1119–1131), and Example 4.0.2 (lines 1189–1199).
- **Note**:
  1. Definition 4.0.5(4) states that symmetry of an $\mathsf{S4}$ accessibility relation (making $R$
     an equivalence relation for $\mathsf{S5}$) is equivalent to the schema $\varphi \to \Box\varphi$.
     Over $\mathsf{T}$, $\varphi \to \Box\varphi$ collapses modality ($\Box\varphi \leftrightarrow \varphi$)
     and characterizes partially functional frames ($w R v \implies w = v$); on the three-world
     parity equivalence relation $(\mathrm{Fin}\, 3, \mathrm{fin3ParityRel})$ with classes $\{0, 2\}$
     and $\{1\}$, $p \to \Box p$ fails at $0$ under $V(p) = \{0\}$ since $0 \equiv 2 \pmod 2$.
     Equivalence relations are characterized over $\mathsf{S4}$ by the Euclidean schema
     $\Diamond\varphi \to \Box\Diamond\varphi$ (or Brouwer's schema $\varphi \to \Box\Diamond\varphi$).
  2. In Proposition 4.0.1, defining $x R y :\iff \forall U \in \mathcal{O}(X), x \in U \implies y \in U$
     unconditionally yields a reflexive-transitive ($\mathsf{S4}$-sound) Kripke frame on every
     topological space $X$, as stated. However, the proof's step identifying $\mathrm{int}(A)$ with
     $\{x \mid \forall y, x R y \implies y \in A\}$ and $\mathrm{cl}(A)$ with
     $\{x \mid \exists y, x R y \wedge y \in A\}$ holds if and only if $X$ is Alexandrov-discrete
     (`AlexandrovDiscrete X`); on $\mathbb{N}$ with the cofinite topology, $x R y \iff x = y$, so
     for the set $E$ of even numbers, $\mathrm{int}(E) = \emptyset \neq E$.
  3. In Example 4.0.2 (line 1189), the explicit set
     $R = \{(w_0, w_1), (w_0, w_2), (w_1, w_1), (w_2, w_2)\}$ omits $(w_0, w_0)$ before claiming
     reflexivity in the next sentence, and lines 1194–1198 describe classical implication
     $\varphi \to \psi$ (true at $\{w_0, w_2\}$ for $\varphi = \Diamond p, \psi = \Diamond q$)
     rather than co-implication $\varphi \leftarrow \psi = \Diamond(\varphi \wedge \neg\psi)$ in the
     co-Heyting algebra of $\Diamond$-closed propositions.
- **Lean counterexamples**:
  - `Papers.arxiv_2411_07363.not_frameValid_imp_box_fin3ParityRel` (`ModalS4Semantics.lean`)
  - `Papers.arxiv_2411_07363.interior_cofiniteEvenSet_ne_boxRel` (`ModalS4Semantics.lean`)
  - `Papers.arxiv_2411_07363.not_reflexive_forkLiteralNonReflRel` (`ModalS4Semantics.lean`)
- **Sharp amended statements**:
  - `frameValid_s5_iff_equivalence`, `provableS5_iff_provableS4B`, and
    `frameValid_imp_box_iff_subsingleton_rel` (`ModalS4Semantics.lean`).
  - Unconditional $\mathsf{S4}$ soundness `sound_topAccessibilityRel_of_provableS4` together with
    exact Alexandrov characterization `topEval_eq_kripkeTruthSet_iff_alexandrovDiscrete` and
    `alexandrovDiscrete_tfae` (`ModalS4Semantics.lean`).
  - `forkRel_iff_insert_zero_zero`, `truthSet_fork2_diamond_imp`, `truthSet_fork2_coimp_p_q`, and
    `truthSet_fork2_coimp_q_p` (`ModalS4Semantics.lean`).

---

### 6. Implicational Characterization of Meet and Join (`coheyting.tex`, Definition 3.0.1, lines 575–579)

- **Source location (`arXiv:2411.07363v4`)**: Section 3, Definition 3.0.1 (lines 575–579).
- **Statement in source**: Defines the meet $a \wedge b$ in a Heyting algebra $H$ as the largest
  $x \in H$ such that $a \to x$ and $b \to x$ ("in other words, smallest $x$ such that $a \le x$
  and $b \le x$").
- **Note**: In a Heyting algebra $H$, $a \to x = \top$ encodes $a \le x$, so the least element
  $x \in H$ satisfying $a \to x = \top$ and $b \to x = \top$ is the join $a \vee b$, whereas the
  meet $a \wedge b$ is the greatest element $x \in H$ satisfying $x \to a = \top$ and
  $x \to b = \top$.
- **Lean declarations**:
  - `Papers.arxiv_2411_07363.isGreatest_himp_eq_top_inf` (`CoheytingAlgebra.lean`)
  - `Papers.arxiv_2411_07363.isLeast_himp_eq_top_sup` (`CoheytingAlgebra.lean`)

## Source & Attribution

- **Title**: *Intuitionistic logic, dual intuitionistic logic, and modality*
- **Author(s)**: Safal Raman Aryal
- **Copyright**: Copyright © 2024 Safal Raman Aryal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07363 (`arXiv:2411.07363v4`, 2024-11-11); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, and examples across Sections 1–4 of `arXiv:2411.07363v4`
(`coheyting.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms. Statement and proof-step discrepancies in
`arXiv:2411.07363v4` are documented in `## Formalization Notes` alongside compiling counterexamples
on canonical carriers and sharp amended theorems. All paper-specific declarations reside in
`namespace Papers.arxiv_2411_07363` and are re-exported by
[`Papers/arxiv_2411_07363.lean`](Papers/arxiv_2411_07363/).

## Section-to-Module Mapping

| Paper Section (`coheyting.tex`) | Lean Module | Mathematical Highlights |
|:--- |:--- |:--- |
| Section 1: *Open sets, Heyting algebras, and intuitionistic logic* (lines 60–373) | [`HeytingOpenSets.lean`](Papers/arxiv_2411_07363/HeytingOpenSets.lean) | Open-set lattice and Heyting implication on `TopologicalSpace.Opens X`; three-point counterexample to double-negation elimination (`threePointOpenA_ne_compl_compl`); algebraic models of intuitionistic propositional logic (`IntAlgebraicModel`); prime-filter spectrum `PrimeFilterSpec H` and Stone's representation theorem (`stoneHeytingHom`, `stoneHeytingHom_injective`, `stoneOrderIsoOfFinite`); truth-value assignments, zero-kernels, filter and congruence quotients (`filterQuotientMk`, `HeytingCongruence.equivPFilter`), and ideal-quotient counterexamples. |
| Section 2: *Abstract duality and functors* (lines 374–562) & closed-set Stone remarks (lines 677–720) | [`DualityFunctors.lean`](Papers/arxiv_2411_07363/DualityFunctors.lean) | Contravariant prime-filter pullback `heytSpecFunctor : HeytAlg ⥤ TopCatᵒᵖ`; open continuous maps (`opensComapHeytingHomOfIsOpenMap`), exact pullback criteria (`opensComap_map_himp_iff`), and Alexandrov/$T_0$ openness equivalence (`opensComap_preserves_himp_iff_isOpenMap_of_alexandrov_t0`); frame–space functors and adjunctions (`adjunctionTopToFrmOpPoint`, `adjunctionTopToBddDistLatOpPrimeSpec`); dual Stone representation of co-Heyting algebras into closed-set lattices (`coheytingStoneClosedsHom`). |
| Section 3: *Dual intuitionistic logic* (lines 563–947) | [`CoheytingAlgebra.lean`](Papers/arxiv_2411_07363/CoheytingAlgebra.lean) | Order-dual co-Heyting algebras (`ofDual_toDual_sdiff`), homomorphism duality (`heytingHomOrderDualEquiv`), bundled category `CoheytAlg` and covariant equivalence `heytAlgEquivCoheytAlg : HeytAlg ≌ CoheytAlg`; closed-set co-Heyting algebras (`TopologicalSpace.Closeds X`), co-Heyting negation and dual De Morgan law (`coheyting_hnot_inf`); co-Heyting boundary operator `∂ a`, paraconsistency, and excluded middle; Tarskian consequence relations and paraconsistent dual-intuitionistic semantics (`DualIntEntails`); the four Reyes–Zolfaghari boundary identities (`coheyting_boundary_inf`, `coheyting_boundary_sup_eq`, `coheyting_boundary_idem`, `coheyting_eq_hnot_hnot_sup_boundary`); Boolean characterization (`exists_booleanAlgebra_iff_forall_boundary_eq_bot`); and dual ideal quotients (`CoheytingIdealQuotient`). |
| Section 4: *Kripke semantics* (lines 948–1214) | [`ModalS4Semantics.lean`](Papers/arxiv_2411_07363/ModalS4Semantics.lean) | Spectral bijection `primeFilterSpecDualEquiv : PrimeFilterSpec Hᵒᵈ ≃ PrimeFilterSpec H`; Kripke frames, models, and normal modal hierarchy $\mathsf{K} \subseteq \mathsf{T} \subseteq \mathsf{S4} \subseteq \mathsf{S5}$; McKinsey–Tarski topological soundness and completeness of $\mathsf{S4}$ (`provableS4_iff_topologicalValid`, `provableS4_tfae`); Heyting algebras of $\Box$-open elements and co-Heyting algebras of $\Diamond$-closed elements (`ClosedElem`); dual modal translation (`DualIntFormula.toModalFormula`); specialization Kripke frames and Alexandrov exactness (`topAccessibilityRel`, `topEval_eq_kripkeTruthSet_iff_alexandrovDiscrete`); and three-world $\mathsf{S4}$ fork models (`fork_satisfies_diamond_and_diamond_neg`, `fork_satisfies_diamond_boundary`, `truthSet_fork2_coimp_p_q`). |
