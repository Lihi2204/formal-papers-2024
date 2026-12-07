# Generalized nonautonomous dynamics through groupoid morphisms (`arXiv:2406.16887v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Néstor Jara and Emir Molina, *Generalized nonautonomous dynamics
through groupoid morphisms*, under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Generalized nonautonomous dynamics through groupoid morphisms*
- **Author(s)**: Néstor Jara, Emir Molina
- **Copyright**: Copyright © 2024 Néstor Jara, Emir Molina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16887 (`arXiv:2406.16887v1`); arXiv math.DS (2024, dated
  2024-04-26)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Mathematical Scope

This formalization covers all compiled definitions, lemmas, propositions, theorems, corollaries,
and mathematical examples in `main.tex` (`arXiv:2406.16887v1`),
stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Compact-open & topological groupoid foundations**: `C(A, B)` (`ContinuousMap.compactOpen`),
  `X ≃ₜ X` (`Homeomorph`) with Arens's bilateral and forward compact-open topologies from
  `PaperLib.Topology.Homeomorph.CompactOpen`, and Mathlib's `CategoryTheory.ActionCategory`
  paired with Williams's arrows-only groupoid presentation.
- **Strong-operator differentiation & evolution operators**: Section 4 is formalized in the
  strong operator topology (`PointwiseConvergenceCLM`, `X →Lₚₜ[𝕜] X`) together with `LinearPMap`
  (`X →ₗ.[𝕜] X`) for the densely defined operator space `𝕃_X` and Banach–Steinhaus automatic
  boundedness on Banach spaces, accompanied by the concrete `ℓ²(ℕ, ℝ)` (`lp`) witness
  `lpTwoOscillatingCotranslation` that is strongly differentiable everywhere while failing
  operator-norm differentiability (`not_differentiableAt_lpTwoOscillating_norm`).
- **Explicit open conjecture parameter**: Conjecture 5.19 (continuous
  orthonormal diagonalization of continuous constant-rank matrix projectors) is formalized as a
  named `Prop` predicate `ContinuousProjectorOrthonormalDiagonalizationConjecture` and passed as an
  explicit hypothesis `(hConj : ContinuousProjectorOrthonormalDiagonalizationConjecture 𝕜 d G)` to
  Corollary 5.20 and the continuity parts of Theorem 5.22 and Corollary 5.23, with discrete-group
  non-vacuity verified in `continuousProjectorOrthonormalDiagonalizationConjecture_of_discreteTopology`.
  All theorems hold under standard Lean axioms with zero external axioms.
- **Source-statement refinements**: Theorem 3.7, Example 3.17, and Examples
  3.19–3.20 require minor sharp refinements verified with compiling counterexamples and repaired
  theorems in [`Errata.lean`](Papers/arxiv_2406_16887/Errata.lean); see `## Formalization Notes` below.

## Section-to-Module Map

| Paper section | Content | Lean module |
| :--- | :--- | :--- |
| §1.1, §3 (Def 3.1–3.6, Lem 3.9, Prop 3.10) | Arrows-only groupoids, action & left-translation groupoids, cotranslations, bilateral vs. forward compact-open continuity | [`GroupoidCotranslation.lean`](Papers/arxiv_2406_16887/GroupoidCotranslation.lean) |
| §2 (Def 2.1–2.2, Rem 2.3, Ex 2.4), §3 (Thm 3.7, Prop 3.12) | Evaluation maps, admissible hulls, skew-products, discrete cocycles (including `ℝ^d`), skew-product ↔ cotranslation and `G × X` group-hom correspondences | [`SkewProduct.lean`](Papers/arxiv_2406_16887/SkewProduct.lean) |
| §3 (Prop 3.13, Def 3.14, Prop 3.15, Prop 3.27) | `ℤ`-difference cocycles, presented-group relations, free-product & quotient presentation pullbacks | [`Presentations.lean`](Papers/arxiv_2406_16887/Presentations.lean) |
| §3.1 (`C_n`, Ex 3.16–3.20, `D_{2n}`) | Cyclic `C_n`, `C_3` on `ℝ`, multi-rotational on `ℝ^d`, disjoint circles, `D_{2n}` relations, repaired Ex 3.19–3.20 | [`CyclicDihedralExamples.lean`](Papers/arxiv_2406_16887/CyclicDihedralExamples.lean) |
| §3.1 (`D_∞`, `C_2 ∗ C_3`, `F_2`, `F_n`, Ex 3.21–3.26) | `D_∞` examples, `C_2 ∗ C_3` normal forms on `ℕ → Fin 3`, free groups on rooted trees | [`FreeAndTreeExamples.lean`](Papers/arxiv_2406_16887/FreeAndTreeExamples.lean) |
| §4 (Lem 4.1–4.5, Cor 4.6) | Strong-operator (`PointwiseConvergenceCLM`) & `LinearPMap` (`𝕃_X`) calculus, Banach–Steinhaus boundedness, partial-derivative & inversion rules | [`StrongOperatorDifferentiation.lean`](Papers/arxiv_2406_16887/StrongOperatorDifferentiation.lean) |
| §3 (Ex 3.5, Ex 3.11), §4 (Prop 4.7, Def 4.8–4.9, Thm 4.10) | Flow cotranslations & continuity, exponential shifts, SOT & `LinearPMap` evolution-operator correspondences, `ℓ²(ℕ, ℝ)` SOT-vs-norm witness | [`DifferentiableCotranslation.lean`](Papers/arxiv_2406_16887/DifferentiableCotranslation.lean) |
| §5 (Def 5.1–Thm 5.22, Cor 5.23) | Partial cotranslations, constant rank, invariant projectors, conjugation, Euclidean normal form, uniform bounds, Conjecture 5.19, completion & factorization | [`PartialCotranslation.lean`](Papers/arxiv_2406_16887/PartialCotranslation.lean) |
| §3 (Thm 3.7), §3.1 (Ex 3.17, Ex 3.19–3.20) | Compiling counterexamples and sharp repaired formulations | [`Errata.lean`](Papers/arxiv_2406_16887/Errata.lean) |

## Formalization Notes

All notes below refer to the compiled source `main.tex`
(`arXiv:2406.16887v1`, dated 2024-04-26), with compiling standard-Lean-axioms counterexamples and
sharp repaired theorems in [`Errata.lean`](Papers/arxiv_2406_16887/Errata.lean) and the corresponding section modules.

1. **Transitive skew-product / cotranslation correspondence (Section 3, Theorem 3.7, `main.tex:309-338`, `arXiv:2406.16887v1`)**:
   - *Source statement & proof*: Theorem 3.7 states a bijection between transitive skew-product
     dynamical systems `(X, G, Y, σ)` (over locally compact Hausdorff `X` and `G`, with the
     compact-open topology on function spaces including `𝔸_X`) and continuous cotranslations
     `Z : G × G → 𝔸_X`. The proof (`main.tex:317-321`) identifies `Y` with the quotient group
     `G / stab(σ)`, where `stab(σ) = {g ∈ G : σ(g, y) = y, ∀ y ∈ Y}` is the action kernel.
   - *Counterexamples*:
     - *Kernel vs. point-stabilizer quotient*: For a non-abelian group acting transitively with a
       non-normal point stabilizer, `G / stab(σ)` need not match `Y`. For `G = D_6`
       (`DihedralGroup 3`) acting transitively on `ZMod 3` (`dihedralThreeSkewProductSystem`),
       `|D_6 / stab(σ)| = 6` whereas `|Y| = |D_6 / Stab_G(ψ₀)| = 3`
       (`Papers.arxiv_2406_16887.dihedralThree_kernel_quotient_card_ne`,
       `Papers.arxiv_2406_16887.dihedralThree_skewProduct_hull_card_ne`).
     - *Arens compact-open coincidence*: On a locally compact Hausdorff space `X` where Arens's
       bilateral compact-open topology differs from the forward compact-open subspace topology, a
       continuous cotranslation into `𝔸_X` need not yield a continuous skew-product action. On
       `X = Homeomorph.dijkstraSet` and discrete `G = Multiplicative ℤ`,
       `Papers.arxiv_2406_16887.dijkstraCounterexampleCotranslation` is continuous into the
       bilateral compact-open topology (`continuous_dijkstraCounterexample`), yet no skew-product
       system `(S, ψ₀)` realizes it
       (`Papers.arxiv_2406_16887.not_exists_skewProduct_for_dijkstraCounterexample`).
     - *Basepoint dependence*: Passing from an unpointed transitive skew-product `(S, σ)` with
       nonempty hull `Y` to a cotranslation depends on a chosen basepoint `ψ₀ ∈ Y`: distinct
       continuous cotranslations `ex315Cotranslation ≠ ex315ShiftedCotranslation` on
       `(ℝ, Multiplicative (ZMod 3))` generate the same unpointed skew-product system
       (`Papers.arxiv_2406_16887.ex315Shifted_skewProduct_eq_and_ne`).
   - *Refinement*: Formalized in [`SkewProduct.lean`](Papers/arxiv_2406_16887/SkewProduct.lean) as the exact equivalence
     `Papers.arxiv_2406_16887.pointedTransitiveSkewProductEquivContinuousCotranslation` between
     pointed transitive skew-product systems `(S, ψ₀)` (with `IsTransitive` requiring
     `Nonempty S.Y`) and continuous cotranslations under Arens's coincidence
     `Homeomorph.bilateralCompactOpen = Homeomorph.forwardCompactOpen` (automatic when `X` is
     compact Hausdorff or locally connected and regular), together with the right-orbit
     characterization `Papers.arxiv_2406_16887.skewProductOfCotranslation_eq_iff`.

2. **Rotation planes in multi-rotational cotranslations (Section 3.1, Example 3.17, `main.tex:559-571`, `arXiv:2406.16887v1`)**:
   - *Source statement*: Chooses `k` planes `π₁, ..., π_k` through the origin in `ℝ^d` and asserts
     (`main.tex:567`) that rotations in distinct planes commute, so any bijection `A : C_n → Θ`
     defines a cotranslation of `C_n` on `ℝ^d`.
   - *Counterexample*: For `d ≥ 3`, rotations in distinct planes through the origin do not commute
     unless the planes are pairwise orthogonal. On `EuclideanSpace ℝ (Fin 3)`, taking the `XY` and
     `YZ` coordinate planes (`ex316R3RotXY`, `ex316R3RotYZ`), `R_{XY}(π/2) ∘ R_{YZ}(π/2)` and
     `R_{YZ}(π/2) ∘ R_{XY}(π/2)` disagree on `e₀`
     (`Papers.arxiv_2406_16887.example316_planes_do_not_commute`), and alternating
     `R₁ = R₂ = {π/2, 3π/2}` along `C_4` violates `A(a³) ∘ A(a²) ∘ A(a) ∘ A(e) = 1`
     (`Papers.arxiv_2406_16887.example316_r3_cycle_fails_one`).
   - *Refinement*: Requiring pairwise orthogonality of the spanned 2-planes ensures commutativity
     and yields a valid `C_n` cotranslation on `EuclideanSpace ℝ (Fin d)`
     (`Papers.arxiv_2406_16887.isCotranslation_euclideanMultiRotationalCotranslation` in
     [`CyclicDihedralExamples.lean`](Papers/arxiv_2406_16887/CyclicDihedralExamples.lean)).

3. **Reflection-index shift in dihedral examples (Section 3.1, Examples 3.19–3.20, `main.tex:653-702`, `arXiv:2406.16887v1`)**:
   - *Source statement*: Example 3.20 (`main.tex:698-700`) sets `B_r(r^i) = A_e(a^i)` and
     `B_r(s r^i) = (A_o(a^{n - 1 - i}))⁻¹` on `Y = ∐_{k ∈ ℤ} X` with shift `σ(y)_k = y_{k-1}`,
     specialized for `n = 3` in Example 3.19 (`main.tex:672-676`) to `A_r(s) = R_{o, -γ}`,
     `A_r(sr) = R_{o, -β}`, `A_r(sr²) = R_{o, -α}`.
   - *Counterexample*: Under the reversed reflection ordering `B_r(s r^i) = (A_o(a^{n - 1 - i}))⁻¹`,
     the dihedral compatibility relation (`main.tex:617`) fails for `(α, β, γ) = (0, π, π)` at
     `n = 3` on `(ℝ × ℝ) × ℤ` (`Papers.arxiv_2406_16887.paperExample318_fails_dihedral_rel`) and
     for every `n ≥ 3` on `ℝ × ℤ` with `paperEx319CounterexA n`
     (`Papers.arxiv_2406_16887.paperEx319CounterexA_cycle`,
     `Papers.arxiv_2406_16887.not_dihedralCotranslationConds_paperEx319`).
   - *Refinement*: Using the cyclic-shift reflection assignment `B_r(s r^i) = (A_o(a^{i - 1}))⁻¹` in
     `ZMod n` (for `n = 3`: `A_r(s) = R_{o, -γ}`, `A_r(sr) = R_{o, -α}`, `A_r(sr²) = R_{o, -β}`),
     all five dihedral cotranslation relations hold unconditionally for every `n ≥ 1`
     (`Papers.arxiv_2406_16887.ex319_dihedralConds` in
     [`CyclicDihedralExamples.lean`](Papers/arxiv_2406_16887/CyclicDihedralExamples.lean) and
     `Papers.arxiv_2406_16887.repairedExample318_satisfies_dihedral_rel` in
     [`Errata.lean`](Papers/arxiv_2406_16887/Errata.lean)).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2406_16887.ContinuousProjectorOrthonormalDiagonalizationConjecture` (Section 5, Conjecture 5.19), passed as an explicit hypothesis `(hConj : ContinuousProjectorOrthonormalDiagonalizationConjecture 𝕜 d G)` to `IsPartialCotranslation.exists_continuouslyConjugated_euclideanOrthogonalProj` (Corollary 5.20), `IsPartialCotranslation.exists_continuouslyAndBoundedlyConjugated_euclideanOrthogonalProj` (Corollary 5.20), `IsPartialCotranslation.exists_continuous_completion_cotranslation` (Theorem 5.22), and `IsPartialCotranslation.exists_continuous_cotranslation_mul_invariantProjector` (Corollary 5.23).
