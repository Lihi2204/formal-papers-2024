# Lattice Renormings of $C_0(X)$ Spaces (`arXiv:2405.11148v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Timur Oikhberg and Mary Angelica Tursi, *Lattice renormings of $C_0(X)$ spaces*
(`arXiv:2405.11148v1`, `main.tex` L1–2210), inside
`namespace Papers.arxiv_2405_11148` and exported via `Papers/arxiv_2405_11148.lean`.

## Formalization Notes

The notes below record minor hypotheses and literal statement discrepancies in the compiled TeX source of
Timur Oikhberg and Mary Angelica Tursi, *Lattice renormings of $C_0(X)$ spaces*
(`arXiv:2405.11148v1`, `main.tex` L1–2210), together with their
compiling Lean 4 counterexamples on locally compact Polish metric spaces in
`Papers/arxiv_2405_11148/{ErrataCounterexamples,CombinatorialErrata,ComparisonErrata}.lean` and
the corresponding amended statements in `SOTConvergence.lean`, `CombinatorialMap.lean`,
`TupleQuotients.lean`, `QuotientDualNorms.lean`, `DualComparison.lean`, and
`CbLatticeIsoGroups.lean`. None of these items affects the main display theorems
(Theorem 1.2, Theorem 5.2, Corollary 5.4, or Corollary 6.5), where either lattice isometries
(`a_g ≡ 1` and `‖g⁻¹‖ = 1`), orbit-closure equivalence (`[t] = [s]`), inductive application on
`t ∈ N` vs `s ∈ \widetilde{N}`, or uniformly bounded groups on `C₀(X, ℝ)` are used.

---

### 1. Inverse-norm bound in Proposition 2.1 `(→)(3)` (`arXiv:2405.11148v1`, Sec. 2, L318–331)

- **Source statement**: Proposition 2.1 (`main.tex` L318–331) states that for a sequence `(g_n)` in
  `LatticeEquiv C₀(X)` with `\sup_n \|g_n\| < \infty` and `g ∈ LatticeEquiv C₀(X)`, convergence
  `g_n \to g` in SOT is equivalent to:
  1. `\phi_{g_n}|_K \to \phi_g|_K` uniformly, for any compact `K \subset X`,
  2. `a_{g_n}|_K \to a_g|_K` uniformly, for any compact `K \subset X`, and
  3. for any compact `K \subset X` and `\varepsilon > 0`, there exists `N \in \mathbb{N}` such that
     `d(\phi_{g_n}^{-1}(t), \phi_g^{-1}(K)) \le \varepsilon` for any `t \in K` and `n \ge N`.
  In the proof of `(→)(3)` (`main.tex` L432–455), the argument writes
  `[gf](t_i) = a(t_i) f(\phi_g(t_i)) = 0` while substituting the limit weight `a(t_i)` for
  `a_{g_{n_i}}(t_i)` in `[g_{n_i} f](t_i) = a(t_i) f(\phi_{g_{n_i}}(t_i))` to deduce
  `\|gf - g_{n_i} f\| \ge |[gf](t_i) - [g_{n_i} f](t_i)| \ge \inf a > 0`.
- **Observation**: Because `[g_{n_i} f](t_i) = a_{g_{n_i}}(t_i) f(\phi_{g_{n_i}}(t_i)) =
  a_{g_{n_i}}(t_i)`, bounding `|[gf](t_i) - [g_{n_i} f](t_i)|` uniformly away from `0` requires a
  uniform positive lower bound on `a_{g_{n_i}}(t_i)` rather than `\inf a > 0`. Forward boundedness
  `\sup_n \|g_n\| = \sup_n \|a_{g_n}\|_\infty < \infty` only bounds `a_{g_n}` from above, whereas a
  uniform positive lower bound on `a_{g_n}` (even along points `t_i = \phi_{g_{n_i}}^{-1}(k_i)`
  escaping to `\infty`) is equivalent to `\sup_n \|g_n^{-1}\| < \infty`. On a noncompact locally
  compact Polish metric space `X`, a sequence `g_n \to 1` in SOT with `\|g_n\| = 1` for all `n` can
  have `\|g_n^{-1}\| = n + 1 \to \infty` and violate `(3)`.
- **Counterexample (`Papers.arxiv_2405_11148.exists_tendsto_sot_bddAbove_not_compactThickening`)**:
  On the countable locally compact Polish ultrametric space
  `ErratumOnePoint ≃ (ℕ ∪ {∞}) ⊔ ℕ`, let `\phi_n` swap `\mathrm{inl}(n)` with `\mathrm{inr}(n)`
  (shifting indices `< n` cyclically so `\phi_n^{-1}(\mathrm{inl}(n)) = \mathrm{inr}(n)` lies at
  distance `1` from `\mathrm{inl}(\mathbb{N} \cup \{\infty\})`), and set `a_n(\mathrm{inr}(n)) =
  (n + 1)^{-1}` and `a_n = 1` elsewhere. Then `\|g_n\| = 1` for all `n` and `g_n \to 1` in SOT
  (`tendsto_sot_erratumOneSeq`), while `\phi_n^{-1}(K)` is never contained in the `(1/2)`-thickening
  of `K := \mathrm{range}(\mathrm{inl})` (`not_compactThickening_symm_erratumOneSeq`).
- **Formalized statement**: Adding `BddAbove` on inverse operator norms (automatic in
  `LatticeIsometry C₀(X, ℝ)` and in bounded subgroups `IsBoundedLatticeEquivGroup G`) restores the
  equivalence (`tendsto_sot_iff_latticeEquiv`, `tendsto_sot_iff_latticeIsometry` in
  `SOTConvergence.lean`).

---

### 2. Weight convergence in the `"Consequently"` clause of Proposition 2.1 (`arXiv:2405.11148v1`, Sec. 2, L334–335)

- **Source statement**: At the end of Proposition 2.1, `main.tex` L334–335 states: *"Consequently,
  if `(\phi_{g_n}^{-1})` is locally equicontinuous, then `g_n \to g` in SOT if and only if
  `\phi_{g_n} \to \phi_g` uniformly on compact sets."*
- **Observation**: Local equicontinuity of `(\phi_{g_n}^{-1})` together with uniform convergence
  `\phi_{g_n} \to \phi_g` on compacts (condition `(1)`) implies condition `(3)` (proved in
  `SOTConvergence.lean`), and for lattice isometries (`a_{g_n} \equiv 1 \equiv a_g`) condition `(2)`
  holds trivially. For general lattice automorphisms in `LatticeEquiv C₀(X, ℝ)` (the ambient setting
  of Proposition 2.1), condition `(2)` (`a_{g_n} \to a_g` uniformly on compacts) must still be
  retained.
- **Counterexample (`Papers.arxiv_2405_11148.exists_not_tendsto_sot_of_locallyEquicontinuous_inv_without_weight`)**:
  On the compact Polish metric space `unitInterval = [0, 1]`, the constant sequence
  `erratumOneBSeq n := 2 • 1` vs. `g := 1` in `LatticeEquiv C₀([0, 1], ℝ)` has `\|u_n\| = 2`,
  `\|u_n^{-1}\| = 1/2`, `\phi_{u_n} = \phi_g = \mathrm{id}_{[0,1]}` (hence locally equicontinuous
  inverses and uniform convergence `\phi_{u_n} \to \phi_g` on compacts), yet `u_n \not\to 1` in SOT
  (`not_tendsto_sot_erratumOneBSeq`).
- **Amended statements**: `tendsto_sot_iff_of_isLocallyEquicontinuous_inv` retains condition `(2)`
  (uniform convergence of weights on compacts) for `LatticeEquiv C₀(X, ℝ)`, while
  `tendsto_sot_iff_latticeIsometry_of_isLocallyEquicontinuous_inv` gives the weight-free equivalence
  on `LatticeIsometry C₀(X, ℝ)`.

---

### 3. Closed `C₀`-SOT embedding in the `C_b(X)` displayability corollary (`arXiv:2405.11148v1`, Sec. 6, L2083)

- **Source statement**: After Proposition 6.6 (`main.tex` L2076–2080),
  L2082–2083 observes that if `X` is a locally compact metric space then every
  `T ∈ LatticeEquiv (C_b(X))` maps `C_0(X)` onto itself and is uniquely determined by its action on
  `C_0(X)`, and concludes: *"Consequently, if `X` is a locally compact Polish space, then, by
  Corollary 6.5, any relatively SOT-closed bounded group of lattice isomorphisms of `C_b(X)`
  satisfying the equicontinuity and density conditions mentioned in Corollary 6.5 can be displayed on
  `C_0(X)`."*
- **Observation**: Although the restriction homomorphism
  `restrictCbToC0 : LatticeEquiv (X →ᵇ ℝ) →* LatticeEquiv C₀(X, ℝ)` is injective
  (`restrictCbToC0_injective`) and continuous from `C_b`-SOT to `C_0`-SOT
  (`continuous_restrictCbToC0`), on a noncompact locally compact Polish space `X` the `C_b`-SOT
  topology is strictly finer than the pullback of the `C_0`-SOT topology (testing against
  `1_{X_n} ∈ C_b(X)` across infinitely many compact components `X_n` separates coordinates
  simultaneously at distance `1`, whereas functions in `C_0(X)` vanish at infinity). Consequently,
  a `C_b`-SOT-closed subgroup `G ≤ LatticeEquiv (X →ᵇ ℝ)` need not embed topologically into the
  second-countable space `LatticeIsometry (RenormedLattice N hN)`.
- **Counterexample (`Papers.arxiv_2405_11148.not_isDisplayableOn_erratumTwoGroup`)**:
  On the locally compact Polish metric space `ErratumTwoPoint ≃ ℕ × Bool × [0, 1]`, the group
  `erratumTwoGroup ≃ (\mathbb{N} \to \mathbb{Z}/2\mathbb{Z})` acting by independent fiberwise flips
  on the `Bool` coordinate of each component `{n} × Bool × [0, 1]` consists of surjective lattice
  isometries (`a_g \equiv 1`, so `IsBoundedLatticeEquivGroup` holds with `C = 1`), is relatively
  `C_b`-SOT-closed (`isClosed_erratumTwoGroup`), has locally equicontinuous weights and isometric
  homeomorphisms (`isLocallyEquicontinuous_weight_erratumTwoGroup`,
  `isLocallyEquicontinuous_homeomorph_erratumTwoGroup`), and has 2-point nowhere-dense orbits in
  `ErratumTwoPoint` (`isNowhereDense_orbit_erratumTwoGroup`), while its restriction to `C_0` is a
  continuous injective homomorphism (`erratumTwoGroup_exists_continuous_injective_hom_c0`). However,
  `erratumTwoGroup` is uncountable (`not_countable_erratumTwoGroup`) and discrete in `C_b`-SOT
  (`discreteTopology_erratumTwoGroup`), whereas `LatticeIsometry (RenormedLattice N hN)` is second
  countable for every equivalent lattice norm `N` on `C₀(ErratumTwoPoint, ℝ)`; hence no topological
  embedding or display exists (`not_exists_isEmbedding_renormedLattice_erratumTwoGroup`,
  `not_isDisplayableOn_erratumTwoGroup`).
- **Amended statements**: `isDisplayableOn_c0_of_cb_embedding` in `CbLatticeIsoGroups.lean` proves
  displayability on `C₀(X, ℝ)` whenever `g ↦ restrictCbToC0 g.1` is a closed SOT embedding on `G`,
  and `isDisplayableOn_c0_of_cb_compact` proves the unconditional statement when `X` is compact
  (via the SOT topological group isomorphism `restrictCbToC0Equiv`).

---

### 4. Orbit vs. orbit-closure equivalence in Lemma 3.3 (1) (`arXiv:2405.11148v1`, Sec. 3, L653 vs. L712)

- **Source statement**: Lemma 3.3 (1) (`main.tex` L653) states: *"For all
  `t, s \in N`, `b(t) = b(s) \iff gt = s` for some `g \in G`."* However, the proof (L711–712)
  explicitly partitions each `N_m` by `[t] = [s]` (`orbitClosure G t = orbitClosure G s`) to define
  `b'(t) = b'(s) \iff [t] = [s]`, and all Section 4 quotient and dual-norm constructions require `b`
  to be constant on `[t]` (and distinct on distinct `[t]`).
- **Observation**: Because `G`-orbits in `X^n` need not be closed, `[t] = [s]` can hold for pairs
  `t, s \in N` lying in distinct `G`-orbits. Whenever this happens, no function `b` can
  simultaneously satisfy literal item (1) (`b(t) = b(s) \iff \exists g \in G, g t = s`) and
  orbit-closure invariance (`[t] = [s] \to b(t) = b(s)`).
- **Counterexample (`Papers.arxiv_2405_11148.exists_orbitClosure_eq_not_tupleAct_on_polish`)**:
  On the locally compact Polish metric space
  `OrbitSheetPoint := SheetThree × ℝ × UnitAddCircle × unitInterval`, let
  `orbitSheetGroup ≃ ℤ` act by `n • √2` on sheet `0`, by `n • (1 / 2)` on sheet `1`, and by
  translation `x ↦ x + n` on sheet `2` (`G' = ⊤`, SOT-closed and locally equicontinuous with
  nowhere-dense orbits). Picking `t = (t₀ 0, t₀ 1)` and `s = (t₀ 0, g₁ (t₀ 1))` with
  `(t₀ 0).1 = 0`, `(t₀ 1).1 = 1`, and `g₁` the generator `n = 1`: along odd multiples `2k + 1` of
  `√2` (writing `(2k + 1) • √2 = k • (2 * √2) + √2`) we approximate `0` on sheet `0` while fixing
  `(1 / 2)` on sheet `1`, so `orbitClosure G s = orbitClosure G t`, yet any `n` fixing `t₀ 0` must
  satisfy `n • √2 = 0` in `ℝ / ℤ`, hence `n = 0`, contradicting `n • (1 / 2) = 1 / 2`
  (`¬ ∃ g : G, tupleAct g.1 t = s`).
- **Amended & standalone statements**: `IsCombinatorialMap` / `exists_combinatorialMap` in
  `CombinatorialMap.lean` formalize `b i s = b i t \iff orbitClosure G s = orbitClosure G t` as
  used in Section 4, while `IsOrbitCombinatorialMap` / `exists_orbitCombinatorialMap` prove the
  literal `G`-orbit statement standalone.

---

### 5. Necessity of `IsAlmostEquiv` in Corollary 4.10 `"Moreover"` (`arXiv:2405.11148v1`, Sec. 4, L1442)

- **Source statement**: Corollary 4.10 (`main.tex` L1442) concludes:
  *"Moreover, for `t, s \in N`, `a(t) = a(s)` iff `[t] = [s]`."*
- **Observation**: The back-substitution equation `\mathcal{M}(t) a(t) = \mathbf{1}` determines
  `a_n(t) = \lambda_{i+n}^{-1}` uniquely (identifying `i`), and for `n = 1` (length `2`) it also
  determines `b_i(t)` uniquely (`aVec_eq_iff_orbitClosure_length_two`). For `n \ge 2` (length
  `\ge 3`), however, row `0` has `n \ge 2` off-diagonal coefficients
  `b_i(t|_0^1)^{-1}, \ldots, b_i(t|_0^n)^{-1}`: distinct shorter-slice values `b_i(t|_0^1) \neq
  b_i(s|_0^1)` can cancel a compensating choice of `b_i(t) \neq b_i(s)` within the admissible
  enumeration interval `[L^{c(0,n)-1}, L^{c(0,n)}]` to give `a(t) = a(s)` while `[t] \neq [s]`.
- **Counterexample (`Papers.arxiv_2405_11148.exists_not_aVec_injective_without_almostEquiv`)**:
  On `ℝ` with the SOT-closed discrete integer-translation group `intTransGroup` (`G' = ⊤`), `C =
  11 / 10`, and `stdLam j = 1 + 1 / (40 * (j + 1))`, we start from `(b₀, cMap)` and modify block
  `(0, 2)` via `bOverride` (preserving every field of `IsCombinatorialMap`, including a strictly
  increasing enumeration converging to `L^{cMap 0 2}`) for two length-`3` tuples
  `t = (t₀ 0 + M_t, t₀ 1, t₀ 2)` and `s = (t₀ 0 + M_s, t₀ 1, t₀ 2)` whose `(0, 1)`-slices lie near
  the convergent tail of `b₀ 0`, canceling `(b₀ 0 (t|_0^1))^{-1} - (b₀ 0 (s|_0^1))^{-1}` against
  `(b 0 s)^{-1} - (b 0 t)^{-1}`. Then `[t] \neq [s]` while `aVec lam b 0 t = aVec lam b 0 s` and
  all dual norms `‖∑ β_k δ_{t_k}‖ = ‖∑ β_k δ_{s_k}‖` agree for `\beta \in [4 / 5, 1]^3`.
- **Amended statements**: `aVec_eq_iff_orbitClosure_of_almostEquiv` in `QuotientDualNorms.lean`
  adds `IsAlmostEquiv G t s` (matching every downstream application in `MainTheorem.lean`), while
  `aVec_eq_iff_orbitClosure_length_two` proves the unconditional equivalence at length `2`.

---

### 6. Strengthened exclusion in Lemmas 4.8 (2) and 4.12 (`arXiv:2405.11148v1`, Sec. 4, L1267, L1495)

- **Source statements**: Both Lemma 4.8 (2) (`main.tex` L1267, L1273) and
  Lemma 4.12 (`main.tex` L1494–1512) assume `t = (t_i^{\gamma_0}, \ldots,
  t_{i+n}^{\gamma_n}) \in N`, `s \in N` almost equivalent to `t`, and *"there is no `\gamma` so
  that `[(t_i^{\gamma_0}, \ldots, t_{i+n-1}^{\gamma_{n-1}}, t_{i+n}^\gamma)] = [s]`"*. Lemma
  4.8 (2) concludes there exist disjoint open neighborhoods `U_k \ni s_k`
  avoiding all `(p, q, \varepsilon)`-exceptional `t' \in N`, and Lemma 4.12
  concludes `‖∑ \beta_k \delta_{s_k}‖ = a_{\mathrm{Comp}}(t) \cdot \beta` with `\zeta_{0n} =
  L^{-c(t)}`.
- **Observation**: Because almost-equivalence `[s|_0^{n-1}] = [t|_0^{n-1}]` only places
  `s|_0^{n-1}` in the **orbit closure** of `t|_0^{n-1}` (not necessarily in the `G`- or `G'`-orbit),
  a tuple `s \in N` can satisfy `IsAlmostEquiv G t s` and have no `\gamma \in G'` matching `[s]`
  with the prefix `(t_i^{\gamma_0}, \ldots, t_{i+n-1}^{\gamma_{n-1}})` of `t`, yet lie in `N`
  itself! Whenever `s \in N`, `s` is its own `(0, n, \varepsilon)`-exceptional witness for small
  `\varepsilon > 0` (`b(s) < L^{c(t)}` since the `(0, n)` block is infinite, so `(1 + \varepsilon)
  b(s) < L^{c(t)}`), refuting Lemma 4.8 (2); moreover `s \in N` obeys
  Corollary 4.10 with `\zeta_{0n}(s) = b(s)^{-1} > L^{-c(t)}`, refuting
  Lemma 4.12.
- **Counterexample (`Papers.arxiv_2405_11148.exists_counterexample_printed_pqe_and_comparison`)**:
  On the compact Polish metric space `TorusSheetPoint := SheetThree × UnitAddCircle × unitInterval`
  with the SOT-closed compact 2-torus group `torusSheetGroup` acting on sheets `(0, 1, 2)` by
  `(α, β, α + β)` and dense rational subgroup `ratTorusHom.range` (`q ↦ (q, q * √2)`), take
  `t = ![t₀ 0, t₀ 1, t₀ 2] \in N` and `s = ![gHalf (t₀ 0), t₀ 1, t₀ 2] \in N` where `gHalf` adds
  `(1 / 2 : ℚ)` on sheet `0` (`IsAlmostEquiv G t s` holds via `(α, β) = (1 / 2, 0)`). Any
  `γ \in G'` of parameter `q \in ℚ` matching `![t 0, t 1, γ(t₀ 2)]` to `[s]` forces `α = 1 / 2`,
  `β = 0`, and `q + q * √2 + 1 / 2 ∈ ℤ`, contradicting irrationality of `√2`. Yet `s \in N` itself
  satisfies `IsPQEExceptional G' t₀ L b cMap 0 t ε 0 2 s` for small `ε > 0`, and testing
  `\beta₁ = ![1, 1, 1]` vs `\beta₂ = ![4 / 5, 1, 1]` yields
  `‖∑ \beta_k \delta_{s_k}‖ ≠ ∑ \beta_k * aVecComparison L lam b cMap 0 t k`.
- **Amended statements**: `exists_disjoint_nbhd_avoiding_pqeExceptional` (`TupleQuotients.lean`)
  and `norm_linearComb_evalRenormed_comparison` (`DualComparison.lean`) relax `s \in N` to
  `IsNTildeTuple G t₀ i n s` (`s \in \widetilde{N}`) and strengthen the exclusion hypothesis to
  `¬ ∃ t', IsNTuple G' t₀ i n t' ∧ orbitClosure G s = orbitClosure G t'`, which matches how Lemma
  4.14 invokes Lemma 4.12 (`MainTheorem.lean`).

## Source & Attribution

- **Title**: *Lattice renormings of $C_0(X)$ spaces*
- **Author(s)**: Timur Oikhberg, Mary Angelica Tursi
- **Copyright**: Copyright © 2024 Timur Oikhberg, Mary Angelica Tursi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11148 (`arXiv:2405.11148v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2405.11148v1` (`main.tex` through
  `\end{document}` at line 2210; commented-out `\begin{comment}...\end{comment}` blocks and trailing
  post-`\end{document}` notes are excluded).
- **Formalization notes**: Six minor omitted hypotheses and literal statement oversights in
  `arXiv:2405.11148v1` (Proposition 2.1 `(→)(3)` and its
  `"Consequently"` clause in Section 2, Lemma 3.3 (1) in Section 3, Corollary
  4.10 `"Moreover"` and Lemmas 4.8 (2) & 4.12 in Section 4, and the noncompact `C_b(X)`
  displayability corollary after Proposition 6.6 in Section 6) are documented in
  `## Formalization Notes` with compiling genuine-carrier counterexamples in
  `ErrataCounterexamples.lean`, `CombinatorialErrata.lean`, and `ComparisonErrata.lean`, plus sharp
  amended theorems in `SOTConvergence.lean`, `CombinatorialMap.lean`, `TupleQuotients.lean`,
  `QuotientDualNorms.lean`, `DualComparison.lean`, and `CbLatticeIsoGroups.lean`. All main display
  results (Theorem 1.2, Theorem 5.2, Corollary 5.4, and Corollary 6.5) hold as stated.

## Module Architecture

All paper-specific definitions, lemmas, propositions, theorems, and corollaries live in
`Papers/arxiv_2405_11148/` inside `namespace Papers.arxiv_2405_11148`, stated on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`ZeroAtInftyContinuousMap` `C₀(X, ℝ)`,
`BoundedContinuousFunction` `X →ᵇ ℝ`, `ContinuousMap` `C(X, ℝ)`, `PointwiseConvergenceCLM`,
`StrongDual ℝ E`, `Submodule.Quotient`, `Seminorm ℝ E`, `PolishSpace`, `IsNowhereDense`,
`PerfectSpace`, `Circle`, `unitInterval`, and `TopologicalGroup.MalickiSoleckiSpace`):

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Defs.lean` | `LatticeIsometry`, `LatticeEquiv`, strong operator topology, `IsLatticeEquivNorm`, `RenormedLattice`, `IsTopologicallyFaithful`, `HasDisplay`, `IsDisplayableOn` (Sec. 1) |
| `C0Cocycles.lean` | Banach–Stone & weighted-composition representation on `C₀(X, ℝ)` (Proposition 1.1; `latticeHomeomorph`, `latticeWeight`, `weightedBCFLatticeEquiv`), cocycle identities, `IsLocallyEquicontinuous` (Secs. 1–2) |
| `FiniteDimNorming.lean` | Finite-dimensional polyhedral norming approximations (Lemmas 4.6, 4.7, Sec. 4) |
| `SOTConvergence.lean` | Compact thickenings (Lemma 2.2), sharp SOT convergence characterizations (Proposition 2.1), equicontinuity counterexample (Remark 2.3), equicontinuous subgroup convergence (Lemma 2.4, Sec. 2) |
| `CombinatorialMap.lean` | Diagonal action on `Fin n → X`, orbit-closure/equicontinuity equivalences (Lemma 3.1), dense pairwise-disjoint orbit tuples (Lemma 3.2), SOT second-countability, combinatorial map `N` (Lemma 3.3), and standalone literal orbit map (`IsOrbitCombinatorialMap`, Sec. 3) |
| `RenormingConstruction.lean` | Tuple seminorms `ρ_t` and renormed lattice norm `⦀·⦀`, permutation/sign and `G`-invariance (Lemmas 4.1, 4.2, 4.3), atom limits (Lemma 4.4), unit evaluation bounds (Lemma 4.5, Sec. 4) |
| `TupleQuotients.lean` | Ideal quotients `Z_s = C₀(X, ℝ) ⧸ I_s` and `(p, q)`-exceptional tuples (Lemma 4.8, Sec. 4) |
| `QuotientDualNorms.lean` | Quotient and dual norm formulas (Lemma 4.9, Corollary 4.10) and finite-support dual invariance (Lemma 4.11, Sec. 4) |
| `DualComparison.lean` | Dual norm separation on distinct orbits (Lemma 4.12, Sec. 4) |
| `MainTheorem.lean` | Weight rigidity (Lemma 4.13), orbit preservation (Lemma 4.14), and main display theorem (Theorem 1.2, Sec. 4) |
| `DisplayApplications.lean` | SOT-compact subgroups (Proposition 5.1), lattice-isometry transfer, expanded Polish group criteria (Theorem 5.2), `Circle` action remark, universal Polish group displayability on `C₀(MalickiSoleckiSpace × [0, 1], ℝ)` (Corollary 5.4, Sec. 5) |
| `BoundedLatticeIsoGroups.lean` | Bounded subgroups & `‖·‖_G`, weighted norm formula (Theorem 6.1), multiplier continuity (Corollary 6.2), dyadic counterexample remark, isometric conjugation (Corollary 6.4), bounded-group displays (Corollary 6.5, Sec. 6) |
| `CbLatticeIsoGroups.lean` | `C_b(X, ℝ)` lattice automorphisms (Proposition 6.6), `restrictCbToC0`, `restrictCbToC0Equiv`, and `C_b` displayability on `C₀(X, ℝ)` (Sec. 6) |
| `ErrataCounterexamples.lean` | Compiling genuine-carrier counterexamples on locally compact Polish metric spaces for `## Formalization Notes` #1–#3 (Secs. 2, 6) |
| `CombinatorialErrata.lean` | Compiling genuine-carrier counterexamples for Lemma 3.3 (1) and Corollary 4.10 `"Moreover"` (`## Formalization Notes` #4–#5, Secs. 3–4) |
| `ComparisonErrata.lean` | Compiling genuine-carrier counterexample for printed Lemma 4.8 (2) and Lemma 4.12 (`## Formalization Notes` #6, Sec. 4) |

Reusable paper-independent background modules in `PaperLib/`:

- `PaperLib/Topology/ContinuousMap/LatticeIsomorphism/{Basic,Bounded}.lean`: Kaplansky–Banach–Stone
  weighted-composition representation on `C₀(X, ℝ)` and `C_b(X, ℝ)` (including Groenewegen–van Rooij
  Lemma 7.12 for `StoneCech X`).
- `PaperLib/Topology/Algebra/Group/MalickiSolecki.lean`: Malicki–Solecki locally compact Polish
  isometry-universal metric space (`MalickiSoleckiSpace`, `malickiSoleckiEquiv`).
