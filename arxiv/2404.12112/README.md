# Generalized Derivations of BiHom-Supertrialgebras (`arXiv:2404.12112v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Nil Mansuroglu** and **Bouzid Mosbahi**, *"Generalized derivations of BiHom-supertrialgebras"*, `arXiv:2404.12112v1`.

## Formalization Notes

The notes below record statement discrepancies in the compiled text of Nil Mansuroglu and Bouzid Mosbahi, *"Generalized derivations of BiHom-supertrialgebras"*, `arXiv:2404.12112v1` (`main.tex`, lines 1–784), together with the corresponding counterexamples formalized in `Papers/arxiv_2404_12112/Errata.lean` (and `DerivationsProps.lean`) and the amended formulations proved under standard Lean axioms.

### Section 2

1. **Definition 2.2 (`\label{def2}`, `main.tex:166-178`) — BiHom-associative supertrialgebra axioms.**
   - *Source text*: Clause `(ii)` writes an unbound variable `r` in `\gamma(d)\dashv(q\vdash r)=\gamma(d)\dashv(q\bot y)` and omits `(d\dashv q)\dashv\xi(y)=\gamma(d)\dashv(q\dashv y)`; clause `(iii)` writes `(d\dashv q)\dashv\xi(y)=\gamma(d)\vdash(q\dashv y)` instead of `(d\vdash q)\dashv\xi(y)=\gamma(d)\vdash(q\dashv y)`; clause `(iv)` swaps `\gamma` and `\xi` in `(d\dashv q)\vdash\gamma(y)=\xi(d)\vdash(q\vdash y)` and omits `(d\vdash q)\vdash\xi(y)=\gamma(d)\vdash(q\vdash y)`; and `(d\bot q)\bot\xi(y)=\gamma(d)\bot(q\bot y)` is omitted.
   - *Counterexamples*: `IsLiteralDef2`, `not_isLiteralDef2_twistDualNumTrialgebra`, and `literalDef2_clause_iii_iv_counterexample` (`Errata.lean`) show that the Yau-twisted dual-number supertrialgebra `twistDualNumTrialgebra ℚ 2 3` refutes both the literal seven-clause predicate and the isolated swaps in clauses `(iii)` and `(iv)`.
   - *Formalization*: `BiHomSuperTrialgebra` (`Structures.lean`) uses the 11 BiHom-associative supertrialgebra axioms matching Definition 2.1 (`HomSuperTrialgebra` when `\gamma = \xi`) and the proofs throughout Sections 2 and 3.

2. **Proposition 2.4 (`\label{p1}`, `main.tex:214-221`) — First conjugated twist map.**
   - *Source text*: Line 216 writes `l\gamma\xi^{-1}` for the first twist of the transported structure, whereas the proof (`main.tex:226-260`) and Proposition 2.5 (`main.tex:271`) use `l\gamma l^{-1}`.
   - *Counterexample*: `conj_literal_xi_inv_not_bihomAssoc` (`Errata.lean`) shows on `twistDualNumTrialgebra ℚ 2 3` (where `\xi` is invertible) that replacing `l\gamma l^{-1}` by `l\gamma\xi^{-1}` violates BiHom-trialgebra associativity and fails to intertwine `\gamma`.
   - *Formalization*: `BiHomSuperTrialgebra.conj`, `conjEquiv`, and `conj_basis_repr_*` (`Constructions.lean`) use `l \circ \gamma \circ l^{-1}` and `l \circ \xi \circ l^{-1}` over an arbitrary module basis without requiring finite dimensionality or multiplicativity.

3. **Proposition 2.6 (`main.tex:296-315`) — Second-coordinate typo in direct-sum `\dashv`.**
   - *Source text*: Line 302 writes `(n_1+m_1)\dashv(n_2+m_2) := n_1\dashv_{\mathcal{N}} n_2 + m_2\dashv_{\mathcal{M}} m_2` (using `m_2` twice instead of `m_1 \dashv_{\mathcal{M}} m_2`, which is used in the proof at lines 322 and 338).
   - *Counterexample*: `directSum_literal_snd_not_additive` (`Errata.lean`) shows on `ratUnitAssocTrialgebra.toBiHomSuperTrialgebra` that `(n_1 \dashv n_2, m_2 \dashv m_2)` is not even additive in its first argument.
   - *Formalization*: `BiHomSuperTrialgebra.directSum` (`Morphisms.lean`) and `isLinearTrialgebraHom_iff_graph_isBiHomSubalgebra` / `nonempty_hom_iff_graph` (`Constructions.lean`) use `m_1 \dashv_{\mathcal{M}} m_2`.

4. **Definition 2.7 (`main.tex:353-362`) — Rota–Baxter operator identities.**
   - *Source text*: Lines 357–358 write `\lambda(d)\vdash\lambda(v)` on the left-hand side of the `\dashv` identity and `\lambda(d)\dashv\lambda\lambda(v)` on the left-hand side of the `\vdash` identity (and write weight `\rho` in prose for `c \in F`).
   - *Counterexample*: `isRotaBaxterOp_neg_id_not_isLiteralRotaBaxterOp` (`Errata.lean`) shows on `(nonCommAssocTrialgebra ℚ).toBiHomSuperTrialgebra` that `-\mathrm{id}` is a weight-`1` Rota–Baxter operator but refutes `IsLiteralRotaBaxterOp`.
   - *Formalization*: `BiHomSuperTrialgebra.IsRotaBaxterOp` and `BiHomSuperAlgebra.IsRotaBaxterOp` (`Structures.lean`) use `\lambda(d) \circ \lambda(v) = \lambda(\lambda(d) \circ v + d \circ \lambda(v) + c (d \circ v))` for each operation `\circ`.

5. **Propositions 2.8 (`main.tex:372-375`), 2.10 (`main.tex:404-407`), and 2.12 (`main.tex:452-455`) — Tridendriform and dendriform vs. trialgebra structures.**
   - *Source text*: Proposition 2.8 states that `d\dashv v = d\ast\lambda(v)`, `d\vdash v = \lambda(d)\ast v`, `d\bot v = c\, d\ast v` on a weight-`c` Rota–Baxter BiHom-associative superalgebra yields a BiHom-associative supertrialgebra; Proposition 2.10 states that folding `d\ast v = d\vdash v + d\bot v` on a BiHom-associative supertrialgebra yields a BiHom-associative supertrialgebra; and Proposition 2.12 states that `d\ast v = d\vdash v + d\dashv v + d\bot v` on a BiHom-associative supertrialgebra yields a BiHom-associative superalgebra. As in Loday–Ronco (`\bibitem{9}`), these three constructions belong to BiHom-tridendriform and BiHom-dendriform superalgebras rather than BiHom-associative supertrialgebras.
   - *Counterexamples*: `rotaBaxterTridendriform_not_trialgebra_axiom`, `rightFolding_not_trialgebra_axiom`, and `totalMul_not_bihomAssoc_nonCommAssocTrialgebra` (`Errata.lean`) refute all three literal trialgebra statements over `ℚ`.
   - *Formalization*: `BiHomSuperAlgebra.IsRotaBaxterOp.toBiHomSuperTridendriform`, `BiHomSuperTridendriform.toRightBiHomSuperDendriform`, `BiHomSuperTridendriform.toLeftBiHomSuperDendriform`, and `BiHomSuperTridendriform.toBiHomSuperAlgebra` (`Constructions.lean`) establish all three constructions on `BiHomSuperTridendriform` and `BiHomSuperDendriform`.

6. **Proposition 2.9 (`main.tex:389-392`) — Missing separator in `\gamma^2 = \xi^2 \gamma\circ\xi = \xi\circ\gamma = \mathrm{id}`.**
   - *Source text*: Line 390 omits a comma between `\xi^2` and `\gamma\circ\xi`; the proof (`main.tex:397-399`) uses `\gamma^2 = \mathrm{id}` and `\gamma\circ\xi = \mathrm{id}` (which already imply `\gamma = \xi` and `\xi^2 = \mathrm{id}`).
   - *Counterexample*: `swapProdTrialgebra_swapped_twists_not_trialgebra` (`Errata.lean`) shows that `\gamma^2 = \mathrm{id}`, `\xi^2 = \mathrm{id}`, and `\gamma\circ\xi = \xi\circ\gamma` alone (without `\gamma\circ\xi = \mathrm{id}`) do not make `(S, \dashv, \vdash, \bot, \xi, \gamma)` a BiHom-associative supertrialgebra.
   - *Formalization*: `BiHomSuperTrialgebra.swapTwistEquiv` (`Constructions.lean`) proves the isomorphism assuming only `\gamma\circ\gamma = \mathrm{id}` and `\gamma\circ\xi = \mathrm{id}`.

7. **Proposition 2.11 (`main.tex:418-451`) — Hom-Lie / right Hom-Leibniz compatibility and `\gamma = \xi`.**
   - *Source text*: For `d\ast v = d\dashv v - (-1)^{|d||v|} v\vdash d` and `[d,v] = d\bot v - (-1)^{|d||v|} v\bot d`, line 424 calls `(S, \ast, [,], \gamma, \xi)` a BiHom-associative supertrialgebra, while the proof (`main.tex:428-450`) computes the Leibniz–Poisson compatibility law and writes `[d,v]\ast\gamma\xi(r) = [d\ast r,\xi(v)] + [\gamma(d),v\ast r]` at line 449.
   - *Counterexamples*: `rightLeibnizOp_not_assoc_nonCommAssocTrialgebra` shows `\ast` is non-associative even when `\gamma = \xi = \mathrm{id}`, and `bihomBracket_star_literal_compat_counterexample` (`Errata.lean`) shows on `splitComplexBiHomTrialgebra` (`\gamma \neq \xi`) that `[d,v]\ast\gamma(\xi(r)) = [d\ast r,\xi(v)] + [\gamma(d),v\ast r]` fails even on homogeneous inputs where `(-1)^{|v||r|} = 1`.
   - *Formalization*: When `\gamma = \xi` (in particular on any `HomSuperTrialgebra` or `AssocSuperTrialgebra`), `bihomBracketOp_skew`, `bihomBracketOp_jacobi`, `bihomStarOp_hom_leibniz`, and `bihomBracketOp_bihomStarOp_compat` (`Constructions.lean`) establish the graded Hom-Lie superalgebra laws, the graded right Hom-Leibniz identity, and `[d,v]\ast\gamma(r) = [\gamma(d),v\ast r] + (-1)^{|v||r|}[d\ast r,\gamma(v)]` (specializing at `\gamma = \mathrm{id}` to `AssocSuperTrialgebra.toLieSuperalgebra` and `evenRightLeibnizAlgebra`).

### Section 3

8. **Definitions 3.1–3.3, 3.6, and 3.10 (`main.tex:506-554, 590-601, 668-673`) — Koszul parity signs, companion coupling in `GD(S)`, quadratic typo in `C(S)`, and twist powers in `QC(S)`.**
   - *Source text*:
     - The homogeneous parity-`k` operator equations omit the Koszul sign `(-1)^{k|d|}` when `\delta` moves past `d`, and line 525 writes `[\delta,\delta'] = \delta\bot\delta' - (-1)^{|\delta||\delta'|}\delta\bot\delta'` instead of the endomorphism supercommutator `\delta\circ\delta' - (-1)^{|\delta||\delta'|}\delta'\circ\delta` (calling `D(S)` a Lie supertrialgebra rather than a Lie superalgebra).
     - Definition 3.2 (`main.tex:532-535`) writes uncoupled `(γ^s ξ^r)`-derivation equations for `\delta^{(i)}` without referencing `\delta`, instead of a coupled triple `(\delta, \delta', \delta'')` satisfying `\delta''(u\circ v) = \delta(u)\circ\gamma^s\xi^r(v) + (-1)^{|\delta||u|}\gamma^s\xi^r(u)\circ\delta'(v)`.
     - Definition 3.6 (`main.tex:594-596`) writes `\delta(d)\circ\gamma\xi(v) = \delta(d)\circ\delta(v) = \gamma\xi(d)\circ\delta(v)` (quadratic in `\delta` with fixed `\gamma\xi`) instead of `\delta(d\circ v) = \delta(d)\circ\gamma^s\xi^r(v) = (-1)^{|\delta||d|}\gamma^s\xi^r(d)\circ\delta(v)` (needed for `C(S)` to be a linear space and for Proposition 3.8 and Lemma 3.11(ii)).
     - Definition 3.10 (`main.tex:668-673`) omits commutation with `\gamma, \xi` and the `\gamma^s\xi^r` twists in `QC_{(\gamma^s\xi^r)}(S)` (needed in Lemma 3.11(i, iii, iv)).
   - *Counterexamples*: `oddUnsignedLeibniz_supercommutator_counterexample`, `isLiteralGenBiHomDer_not_mem_gderSubmodule`, `two_smul_id_mem_centroid_not_literal_quad`, and `literalQuasiCentroid_not_mem_qcentroid_or_gder` (`Errata.lean`) refute each of these literal displays on concrete rational supertrialgebras.
   - *Formalization*: `IsBiHomDer`, `IsQuasiBiHomDer`, `IsGenBiHomDer`, `IsBiHomCentroid`, `IsBiHomQuasiCentroid`, and `derLieSuperalgebra` (`Derivations.lean`) incorporate the graded Koszul sign `koszulSign k i`, coupled generalized-derivation companions, linear `(γ^s ξ^r)`-centroid equations, and `(γ^s ξ^r)`-quasicentroid twist commutation.

9. **Definition 3.4 (`main.tex:560-567`) — Two-sided annihilation in central derivations `ZD(S)`.**
   - *Source text*: Lines 564–565 write `\delta(d\circ v) = \delta(d)\circ v = 0` (with a stray `g` in `\delta g(d)\bot v = 0`), omitting `\gamma, \xi`-commutation, `\gamma^s\xi^r` twists, and the right-hand annihilation `\gamma^s\xi^r(d)\circ\delta(v) = 0` used in Propositions 3.5 and 3.8 (`main.tex:621-622`).
   - *Counterexample*: `literalCentralDer_not_mem_der_or_centroid` (`Errata.lean`) constructs an endomorphism on `nilpotentStepTwoTrialgebra.toBiHomSuperTrialgebra` satisfying `\delta(d\circ v) = \delta(d)\circ v = 0` for all three operations that belongs to neither `D(S)` nor `C(S)`.
   - *Formalization*: `IsCentralBiHomDer` (`Derivations.lean`) includes `\delta(d\circ v) = 0`, `\delta(d)\circ\gamma^s\xi^r(v) = 0`, and `\gamma^s\xi^r(d)\circ\delta(v) = 0`, yielding `ZD(S)` as a graded Lie ideal of `D(S)` (`DerivationsProps.lean`) and `ZD_{(\gamma^s\xi^r)}(S) = D_{(\gamma^s\xi^r)}(S) \cap C_{(\gamma^s\xi^r)}(S)`.

10. **Lemma 3.9(ii) (`main.tex:638, 654-665`) — Composition `C(S) \cdot D(S) \subseteq D(S)` vs. `C(S) \oplus D(S) \subseteq D(S)`.**
    - *Source text*: Line 638 writes `C(S)\oplus D(S) \subseteq D(S)`, while the proof (`main.tex:654-664`) computes `\delta(c(v))` for `c \in C(S)` and `\delta \in D(S)`, i.e., operator composition `C(S)\cdot D(S) \subseteq D(S)`.
    - *Counterexample*: `id_mem_centroid_not_mem_derSubmodule` (`Errata.lean`) shows on `ratUnitAssocTrialgebra.toBiHomSuperTrialgebra` that `\mathrm{id} \in C(S)` whereas `\mathrm{id} \notin D(S)`, so `C(S) + D(S) \not\subseteq D(S)`.
    - *Formalization*: `comp_mem_derPiece_of_centroid_der` and `comp_mem_derSubmodule_of_centroid_der` (`DerivationsProps.lean`) prove `c \circ \delta \in D(S)` for all `c \in C(S)` and `\delta \in D(S)`.

11. **Proposition 3.12 (`main.tex:723-733`) — Fixed-weight vs. summed direct-sum intersection and twist surjectivity.**
    - *Source text*: States that if `S` has trivial center, then `D(S)\oplus C(S) \subseteq QD(S)`, arguing from `D \cap C = ZD` that `\delta \in D \cap C` satisfies `\delta(d) \in Z(S) = 0`.
    - *Counterexamples*:
      - Across distinct weights `(s, r)`, the summed submodules `D(S)` and `C(S)` need not be disjoint even when `\gamma, \xi` are bijective, `S` is multiplicative, and `Z(S) = Z_S(S) = 0`: proved both on the 4-dimensional Yau-twisted dual-number supertrialgebra (`not_disjoint_derSubmodule_centroidSubmodule_twistDualNumTrialgebra` in `DerivationsProps.lean`) and on `halfTwistRatTrialgebra` (`center_eq_bot_and_der_inf_centroid_ne_bot` in `Errata.lean`).
      - At a fixed non-zero weight `(s, r) = (1, 0)`, without surjectivity of `\gamma` and `\xi`, `D_{(\gamma^s\xi^r)}(S) \cap C_{(\gamma^s\xi^r)}(S)` can be non-zero even when `S` is multiplicative and `Z(S) = 0` (`zeroTwistDotTrialgebra_not_disjoint_derFixed_centroidFixed` in `Errata.lean`).
    - *Formalization*: `DerivationsProps.lean` proves `disjoint_derFixed_centroidFixed_zero_zero` unconditionally from `Z(S) = 0` at weight `(0, 0)`, `disjoint_derFixed_centroidFixed` (and `disjoint_derFixed_centroidFixed_of_bihomCenter_eq_bot`) at arbitrary fixed weight `(s, r)` for surjective `\gamma, \xi`, and `disjoint_derSubmodule_centroidSubmodule_of_id` globally when `\gamma = \xi = \mathrm{id}`.

## Source & Attribution

- **Title**: *Generalized derivations of BiHom-supertrialgebras*
- **Author(s)**: Nil Mansuroglu, Bouzid Mosbahi
- **Copyright**: Copyright © 2024 Nil Mansuroglu, Bouzid Mosbahi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.12112 (`arXiv:2404.12112v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source formalized**: Sections 2 and 3 of `main.tex` (`arXiv:2404.12112v1`, lines 1–784 up to `\end{document}`). Uncompiled text after `\end{document}` (lines 785–937) and `%`-commented blocks are excluded.
- **Namespace**: Every declaration in `Papers/arxiv_2404_12112/` is scoped inside `namespace Papers.arxiv_2404_12112`.
- **Statement discrepancies**: Where literal typographical formulas or carrier names in `main.tex` fail to hold as printed (such as Loday–Ronco trialgebra vs. tridendriform conflation in Propositions 2.8, 2.10, and 2.12, equal-twist requirements in Proposition 2.11, Koszul parity signs in Section 3, composition vs. sum in Lemma 3.9(ii), and fixed-weight vs. summed intersection and twist surjectivity in Proposition 3.12), the mathematically sound formulations are proved alongside explicit counterexamples on rational supertrialgebras in `Errata.lean`, documented in `## Formalization Notes`.

## Module Map

| Module | Contents | Source coverage (`main.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_12112.lean` | Top-level umbrella re-exporting all modules for `arXiv:2404.12112v1` | Sections 2–3 |
| `Papers/arxiv_2404_12112/Structures.lean` | Direct-product superspace grading (`directProdGrading`), `HomSuperTrialgebra`, `HomSuperDialgebra`, `AssocSuperTrialgebra`, `BiHomSuperAlgebra`, `BiHomSuperTrialgebra`, `BiHomSuperDendriform`, `BiHomSuperTridendriform`, and `IsMultiplicative`, `IsRotaBaxterOp`, `IsAveragingOp`, `IsBiHomSubalgebra` | Def. 2.1, Rem. 2.1, Def. 2.2, Rem. 2.2, Def. 2.7, Def. 2.13 |
| `Papers/arxiv_2404_12112/Morphisms.lean` | `IsLinearTrialgebraHom`, `BiHomSuperTrialgebraHom`, `BiHomSuperTrialgebraEquiv`, `AssocSuperTrialgebra.yauTwist` and identity bridges, and `BiHomSuperTrialgebra.directSum` | Rem. 2.1, Def. 2.3, Prop. 2.6 (direct sum) |
| `Papers/arxiv_2404_12112/Witnesses.lean` | Non-degenerate dual-number supertrialgebra (`stdDualNumTrialgebra`, `twistDualNumTrialgebra`), Rota–Baxter superalgebra (`prodBiHomSuperAlgebra`, `isRotaBaxterOp_fstProjProd`), and averaging-operator witnesses | Joint hypothesis and non-degeneracy witnesses |
| `Papers/arxiv_2404_12112/Constructions.lean` | Linear and graded transport (`conj`, `conjEven`, `conjEquiv`), basis structure-constant invariance (`conj_basis_repr_*`), automorphism conjugation (`conjAut`, `IsLinearTrialgebraHom.conj`), graph characterization (`isLinearTrialgebraHom_iff_graph_isBiHomSubalgebra`, `nonempty_hom_iff_graph`), Rota–Baxter to BiHom-tridendriform (`toBiHomSuperTridendriform`), dendriform and associative foldings (`toRightBiHomSuperDendriform`, `toLeftBiHomSuperDendriform`, `toBiHomSuperAlgebra`), involution twist swap (`swapTwistEquiv`), and Hom-Lie / right Hom-Leibniz structures (`bihomBracketOp`, `bihomStarOp`, `toLieSuperalgebra`, `evenRightLeibnizAlgebra`) | Props. 2.4, 2.5, 2.6, 2.8, 2.9, 2.10, 2.11, 2.12 |
| `Papers/arxiv_2404_12112/Derivations.lean` | `(γ^s ξ^r)`-derivations (`IsBiHomDer`, `derSubmodule`), quasiderivations (`qderSubmodule`), generalized derivations (`gderSubmodule`), central derivations (`zderSubmodule`), centroids (`centroidSubmodule`), quasicentroids (`qcentroidSubmodule`), centralizers and centers (`centralizerSet`, `bihomCentralizerSet`, `centerSubmodule`, `bihomCenterSubmodule`), hierarchy `D(S) ≤ QD(S) ≤ GD(S)`, and Lie superalgebra `derLieSuperalgebra` on `D(S)` | Defs. 3.1–3.4, Rem. 3.1, Defs. 3.6–3.7, Def. 3.10, `D(S)` Lie superalgebra (L523–526) |
| `Papers/arxiv_2404_12112/DerivationsProps.lean` | `ZD(S)` as a graded Lie ideal of `D(S)` (`bracket_mem_zderSubmodule_left`, `zderLieSuperalgebra`), `ZD_{(γ^s ξ^r)}(S) = D_{(γ^s ξ^r)}(S) ∩ C_{(γ^s ξ^r)}(S)` (`zderFixed_eq_derFixed_inf_centroidFixed`), `[D(S), C(S)] ≤ C(S)`, `C(S) · D(S) ≤ D(S)`, `[QD(S), QC(S)] ≤ QC(S)`, `C(S) ≤ QD(S)`, `[QC(S), QC(S)] ≤ QD(S)`, `QD(S) + QC(S) ≤ GD(S)`, direct-sum inclusions under trivial center (`disjoint_derFixed_centroidFixed`), and strictness/non-vacuity witnesses (`strict_tower_orthogNilpotentTrialgebra`, `zderSubmodule_orthogNilpotentTrialgebra_nontrivial`) | Prop. 3.5, Prop. 3.8, Lem. 3.9, Lem. 3.11, Prop. 3.12 |
| `Papers/arxiv_2404_12112/Errata.lean` | Explicit counterexamples over `ℚ` justifying each statement repair recorded in `## Formalization Notes` | Counterexamples for Sections 2–3 |
