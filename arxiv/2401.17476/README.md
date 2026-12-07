# Maurer-Cartan Methods in Perturbative Quantum Mechanics (`arXiv:2401.17476v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrey Losev and Tim Sulimov, *"Maurer-Cartan methods in perturbative quantum mechanics"* (`arXiv:2401.17476v1`).

## Formalization Notes

The notes below record three mathematical statement discrepancies encountered while formalizing Andrey Losev and Tim Sulimov, *"Maurer-Cartan methods in perturbative quantum mechanics"* (`arXiv:2401.17476v1`, `main.tex`), together with the corresponding counterexamples and amended formulations proved under standard Lean axioms.

---

### 1. Periodicity Obstruction in the Complex Baker–Campbell–Hausdorff Gauge Group

- **Source location**: `main.tex`, Subsection 2.2, Definition 2 (lines 320–330) and Remark 2 (lines 332–352) in `arXiv:2401.17476v1`.
- **Statement in `arXiv:2401.17476v1`**: Definition 2 defines the gauge group $\Gamma$ on the complex degree-$0$ subspace $\hat{\mathscr{H}}_0 = \mathscr{H} \oplus \mathbb{C}$ via the Baker–Campbell–Hausdorff (BCH) product $\Psi \cdot \Phi = \ln(\mathrm{e}^\Psi \mathrm{e}^\Phi) = \Psi + \Phi + \tfrac{1}{2}\{\Psi, \Phi\} + \tfrac{1}{12}\{\Psi, \{\Psi, \Phi\}\} + \dots$, and Remark 2 writes the product of $(\psi, E)^{\mathrm{T}}, (\varphi, \mathcal{E})^{\mathrm{T}} \in \hat{\mathscr{H}}_0$ globally as $(f_1(E, \mathcal{E})\psi + f_2(E, \mathcal{E})\varphi,\; E + \mathcal{E})^{\mathrm{T}}$.
- **Mathematical note**: Because every Lie bracket in $\hat{\mathscr{H}}_0$ has zero scalar part and $\mathrm{ad}_{(\varphi, \mathcal{E})}$ acts with eigenvalues $0$ and $-\mathcal{E}$, the adjoint exponential $\Phi \mapsto \mathrm{e}^{\mathrm{ad}_\Phi}$ has kernel $\{(0, 2\pi\mathrm{i}n) : n \in \mathbb{Z}\}$ and the analytic BCH scalar coefficients
  $$f_1(E, \mathcal{E}) = \frac{\phi_1(-E)}{\phi_1(-(E + \mathcal{E}))}, \qquad f_2(E, \mathcal{E}) = \frac{\mathrm{e}^{-E}\phi_1(-\mathcal{E})}{\phi_1(-(E + \mathcal{E}))}, \qquad \phi_1(z) = \frac{\mathrm{e}^z - 1}{z}$$
  have poles along the nonzero periods $E + \mathcal{E} \in 2\pi\mathrm{i}(\mathbb{Z} \setminus \{0\})$. In particular, on $\mathscr{H} = \mathbb{C}$ with $\Phi_1 = (1, \pi\mathrm{i})$ and $\Phi_2 = (0, \pi\mathrm{i})$, $\phi_1(-\pi\mathrm{i}) = 2\mathrm{i}/\pi \neq 0$ while $\phi_1(-2\pi\mathrm{i}) = 0$, so there exists no $X \in \hat{\mathscr{H}}_0$ with scalar component $E + \mathcal{E} = 2\pi\mathrm{i}$ (and hence no pair $f_1, f_2 \in \mathbb{C}$) satisfying $\mathrm{e}^{\mathrm{ad}_X} = \mathrm{e}^{\mathrm{ad}_{\Phi_1}} \circ \mathrm{e}^{\mathrm{ad}_{\Phi_2}}$.
- **Counterexamples in Lean** (`Papers/arxiv_2401_17476/MaurerCartanGauge.lean`):
  - `Papers.arxiv_2401_17476.erratum1_expAd_noninjective`
  - `Papers.arxiv_2401_17476.erratum1_no_bch_with_additive_scalar`
  - `Papers.arxiv_2401_17476.erratum1_no_scalar_additive_bch_mul`
  - `Papers.arxiv_2401_17476.erratum1_no_bch_coeffs`
- **Amended formulations in Lean** (`Papers/arxiv_2401_17476/MaurerCartanGauge.lean`):
  1. On the real gauge subalgebra $\mathscr{H} \oplus \mathbb{R}$ (`RealGaugeElem ℋ`), $\phi_1(-E) > 0$ everywhere on $\mathbb{R}$, giving a global group structure (`instGroupRealGaugeElem`) satisfying `expAd_realGaugeElem_mul` (sufficient for norm normalization `gaugeAction_normalize_norm` and range cancellation `gaugeAction_cancel_range`).
  2. Over `PowerSeries ℂ`, the formal BCH series `bchSeries1`, `bchSeries2`, and `formalBCHVec` exist for all $E, \mathcal{E} \in \mathbb{C}$ (`formalBCH_mul_identity`, `formalBCHVec_low_orders`).
  3. Analytically on $\hat{\mathscr{H}}_0$, `expAd_comp_expAd_of_isBCHRegular` holds on the regular domain `IsBCHRegular (E + ℰ)` ($E + \mathcal{E} \notin 2\pi\mathrm{i}(\mathbb{Z} \setminus \{0\})$).
  4. Modulo $2\pi\mathrm{i}\mathbb{Z}$ periods, the complex gauge group is the semidirect product `GaugeGroup ℋ` ($\mathscr{H} \rtimes \mathbb{C}^\times$) with surjective exponential quotient map `gradeZeroToGaugeGroup` (`gradeZeroToGaugeGroup_surjective`, `gradeZeroToGaugeGroup_mul_of_isBCHRegular`) acting from the left on $\mathrm{MC}(\hat{\mathscr{H}})$ via `gaugeAction` (`gaugeAction_mem_eigensystemMCSet_iff`, `gaugeMulAction`).

---

### 2. Closed-Range Hypothesis for Twisted Cohomology and Bounded Green Operator

- **Source location**: `main.tex`, Subsection 2.3, Corollary 3 and proof (lines 499–527), and Subsection 2.4, Eq. (2.33) and Lemma 1 (lines 540–613) in `arXiv:2401.17476v1`.
- **Statement in `arXiv:2401.17476v1`**: For a self-adjoint Hamiltonian $H$ on a Hilbert space $\mathscr{H}$ and a non-degenerate eigenstate $\mathscr{K} = \ker(H - E) = \langle \psi \rangle$, Corollary 3 states $\mathcal{H}_{\widetilde{Q}} \cong \mathbb{C}[c] \otimes \mathscr{K}$ by asserting that $\mathrm{im}\,\widetilde{Q} = (\theta\mathscr{K} + c\mathscr{I} + c\theta\mathscr{H}, 0)$ where $\mathscr{I} = \mathrm{im}(H - E)$, and Subsection 2.4, Eq. (2.33) defines the Green operator $G$ by $G|_{\mathscr{K}} = 0$ and $G|_{\mathscr{H} \setminus \mathscr{K}} = (H - E)^{-1}$ (understood linearly on $\mathscr{K}^\perp$).
- **Mathematical note**: In infinite dimensions, a bounded self-adjoint operator $H$ can have a non-degenerate eigenvalue $E$ that is a limit point of the spectrum $\sigma(H)$, so that $\mathscr{I} = \mathrm{im}(H - E)$ is dense in $\mathscr{K}^\perp$ but not closed ($\mathscr{I} \subsetneq \mathscr{K}^\perp$). In that situation, the $c\theta$-component of $\mathrm{im}\,\widetilde{Q}$ is $\mathscr{I} \oplus \mathscr{K} \subsetneq \mathscr{H}$ rather than $\mathscr{H}$, leaving a nonzero quotient $\mathscr{H} / (\mathscr{I} \oplus \mathscr{K})$ inside $\mathcal{H}_{\widetilde{Q}}$ (so $\dim_{\mathbb{C}} \mathcal{H}_{\widetilde{Q}} > 2 = \dim_{\mathbb{C}}(\mathbb{C}[c] \otimes \mathscr{K})$), while $(H - E)|_{\mathscr{K}^\perp}^{-1}$ is defined only on the proper dense subspace $\mathscr{I} \subsetneq \mathscr{K}^\perp$ and admits no bounded linear extension to $\mathscr{H}$.
- **Counterexamples in Lean** (`Papers/arxiv_2401_17476/CohomologyHomotopy.lean`):
  On $\ell^2(\mathbb{N}, \mathbb{C})$ (`lp (fun _ : ℕ ↦ ℂ) 2`), `erratum2Op` acts by $x_0 \mapsto 0$ and $x_{n+1} \mapsto x_{n+1}/(n+1)$ with unit non-degenerate $0$-eigenvector `erratum2Psi` (`isSelfAdjoint_erratum2Op`, `ker_erratum2Op_eq_span`):
  - `Papers.arxiv_2401_17476.not_isClosed_range_erratum2Op`
  - `Papers.arxiv_2401_17476.isEmpty_twistedCohomologyEquiv_erratum2`
  - `Papers.arxiv_2401_17476.not_exists_bounded_generalizedInverse_erratum2`
  - `Papers.arxiv_2401_17476.not_exists_bounded_rightInverse_orthogonal_erratum2`
  - `Papers.arxiv_2401_17476.not_exists_bounded_moorePenrose_erratum2`
- **Amended formulations in Lean** (`Papers/arxiv_2401_17476/CohomologyHomotopy.lean`):
  - Without closed range, `mem_range_twistedDiff_iff_general` characterizes $\mathrm{im}\,\widetilde{Q}$ exactly using `(H - E • 1).range ⊔ span {ψ}` in the $c\theta$-slot.
  - Under the standard spectral-gap / closed-range hypothesis `IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)` (which holds automatically in finite dimensions and whenever $E$ is an isolated eigenvalue of $H$), $\mathscr{I} = \mathscr{K}^\perp$ (`range_sub_smul_eq_orthogonal_ker_of_isClosed`), yielding the linear isomorphism `twistedCohomologyEquiv`, the bounded Moore–Penrose Green operator `eigensystemGreen`, and the contracting homotopy anticommutator `eigensystemHomotopy_anticomm`.

---

### 3. Missing Prohibited Pair of Adjacent Binary Bracket Vertices in Tree-Diagram Rules

- **Source location**: `main.tex`, Subsection 3.4, Rules 1–3 (lines 1061–1111) compared with the third-order tree expansion of $\Psi^{(3)}$ (lines 938–1059) in `arXiv:2401.17476v1`.
- **Statement in `arXiv:2401.17476v1`**: Subsection 3.4 states that every perturbative sum of order $k$ contains all connected tree diagrams with $k$ contact ($Q_1$) vertices constructed according to Rules 1–3, where Rule 1 (lines 1069–1101) prohibits six local parent-child element combinations ($h_0$–$h_0$, $h_0$–$\Psi^{(0)}$, $Q_1$–$Q_1$, $\tfrac{1}{2}\{-,-\}$–$\Psi^{(0)}$, $Q_1$–$\tfrac{1}{2}\{-,-\}$, and $\tfrac{1}{2}\{-,-\}$–$Q_1$), Rule 2 requires root $h_0$, and Rule 3 requires $\Psi^{(0)}$ at every leaf.
- **Mathematical note**: None of the six prohibited combinations in Rule 1 forbids two directly adjacent binary bracket ($\tfrac{1}{2}\{-,-\}$) vertices. Consequently, at order $k = 3$, Rules 1–3 (`IsPaperValidDiagram`) admit $8$ planar ($5$ unordered) $3$-contact trees rather than the $6$ planar ($4$ unordered) trees generated by the recurrence relation $\Psi^{(k)} = -h_0 Q_1 \Psi^{(k-1)} - \tfrac{1}{2} h_0 \sum_{m=1}^{k-1} \{\Psi^{(m)}, \Psi^{(k-m)}\}$ and displayed in lines 938–1059: the two extra trees correspond to $\tfrac{1}{2} h_0 \{\tfrac{1}{2}\{\Psi^{(1)}, \Psi^{(1)}\}, \Psi^{(1)}\}$ (`erratum3TreeLeft`) and $\tfrac{1}{2} h_0 \{\Psi^{(1)}, \tfrac{1}{2}\{\Psi^{(1)}, \Psi^{(1)}\}\}$ (`erratum3TreeRight`). Algebraically, any Rule 1 diagram containing adjacent binary splits takes a bracket of Grassmann degrees $(2, 1)$ or $(2, 2)$, landing in degree $3$ or $4$ where $\hat{\mathscr{H}}$ vanishes, so its superspace evaluation is identically zero.
- **Counterexamples and vanishing theorems in Lean** (`Papers/arxiv_2401_17476/TreeDiagrams.lean`):
  - `Papers.arxiv_2401_17476.erratum3_spurious_trees_valid_and_absent`
  - `Papers.arxiv_2401_17476.nodup_and_length_paperValidDiagrams3`
  - `Papers.arxiv_2401_17476.mem_paperValidDiagrams3_iff`
  - `Papers.arxiv_2401_17476.evalDiagramRaw_eq_zero_of_not_noAdjacentSplits`
  - `Papers.arxiv_2401_17476.evalPertDiagram_erratum3TreeLeft_eq_zero`
  - `Papers.arxiv_2401_17476.evalPertDiagram_erratum3TreeRight_eq_zero`
- **Amended formulation in Lean** (`Papers/arxiv_2401_17476/TreeDiagrams.lean`):
  - Adjoining `NoAdjacentSplits` as the seventh prohibited local pair (`IsRepairedValidDiagram`) yields the exact all-orders equivalence `mem_recurrenceDiagrams_iff_repairedValid` ($t \in \text{recurrenceDiagrams } k \iff \text{IsRepairedValidDiagram } t \wedge t.\text{contactCount} = k$ for every $k \ge 1$).

## Source & Attribution

- **Title**: *Maurer-Cartan methods in perturbative quantum mechanics*
- **Author(s)**: Andrey Losev, Tim Sulimov
- **Copyright**: Copyright © 2024 Andrey Losev, Tim Sulimov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17476 (`arXiv:2401.17476v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, example, remark, statement, lemma, theorem, corollary, recurrence relation, and graphical tree-diagram expansion in Sections 2 and 3 of `arXiv:2401.17476v1` is formalized inside `namespace Papers.arxiv_2401_17476` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or unproved conjecture hypotheses.

The formalization builds on shared upstream carriers:
- Exterior Grassmann algebras and left superderivations (`ExteriorAlgebra`, `CliffordAlgebra.contractLeft`, `PaperLib.Algebra.Superalgebra.Exterior`).
- Differential graded Lie algebras, shifted Maurer–Cartan elements, twisted differentials, and DG cohomology (`TauCeti.IsDGLieAlgebra`, `TauCeti.IsShiftedMaurerCartan`, `TauCeti.shiftedTwistDiff`, `TauCeti.IsDGLieAlgebra.Cohomology`).
- Complex Hilbert spaces, bounded self-adjoint operators, orthogonal projections, and closed-range Moore–Penrose pseudoinverses (`InnerProductSpace ℂ ℋ`, `IsSelfAdjoint`, `Submodule.starProjection`, `ContinuousLinearMap.moorePenrose`, `lp (fun _ : ℕ ↦ ℂ) 2`).
- Formal power series (`PowerSeries ℂ`, `PowerSeries.exp`).

Three subtle statement discrepancies in `arXiv:2401.17476v1`—complex `2π i` periodicity in the Baker–Campbell–Hausdorff gauge group on `ℋ̂₀ = ℋ ⊕ ℂ`, the closed-range condition on `H - E • 1` needed in infinite dimensions for the twisted cohomology isomorphism and bounded Green operator `G`, and a seventh local prohibition disallowing adjacent binary bracket vertices in the Section 3.4 tree-diagram rules—are accompanied by explicit counterexamples on genuine carriers together with amended formulations; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2401_17476.lean` — Top-level umbrella re-exporting all modules of the paper.
- `Papers/arxiv_2401_17476/Grassmann.lean` — Two-variable Grassmann algebra `GrassmannAlg = ℂ[θ, c]` and ghost subalgebra `GhostAlg = ℂ[c]`, left derivatives `dTheta` (`∂_θ`) and `dGhost` (`∂_c`), canonical anticommutators `c ∂_c + ∂_c c = 1` and `θ ∂_θ + ∂_θ θ = 1`, and unique coordinate decompositions.
- `Papers/arxiv_2401_17476/Superspace.lean` — Section 2.1: superspace of eigensystems `EigensystemSuperspace ℋ = (ℂ[θ, c] ⊗ ℋ) × ℂ[c]`, `ℤ`-grading `eigensystemGrading` and `ℤ₂`-grading `eigensystemZ2Grading` with `DirectSum.Decomposition` instances, graded Lie bracket `eigensystemBracket` (Examples 1–2, Remark 1), differential `eigensystemDiff`, and `isDGLieAlgebra_eigensystem`.
- `Papers/arxiv_2401_17476/MaurerCartanGauge.lean` — Section 2.2: Maurer–Cartan set `eigensystemMCSet` and eigenproblem equivalence `mem_eigensystemMCSet_iff_exists` (Definition 1, Statement 1), analytic/formal/real/quotient Baker–Campbell–Hausdorff gauge structures (`RealGaugeElem`, `GaugeGroup`, `bchSeries1`, `bchSeries2`, `IsBCHRegular`, Definition 2, Remark 2) and periodicity counterexamples (`erratum1_no_bch_with_additive_scalar`, `erratum1_no_bch_coeffs`), adjoint series (`hasSum_eigensystemCoordEquiv_expAd`, `hasSum_eigensystemCoordEquiv_phiOneAd`), left gauge action `gaugeAction` on `MC(ℋ̂)` (Theorem 1) with gauge-fixing of norms and `im(H - E)`, and twisted differential `eigensystemTwistedDiff` (Corollaries 1–2).
- `Papers/arxiv_2401_17476/CohomologyHomotopy.lean` — Sections 2.3–2.4: kernel and range of `twistedDiff` (`mem_ker_twistedDiff_iff`, `mem_range_twistedDiff_iff`, Statement 2), twisted cohomology isomorphism `twistedCohomologyEquiv` (`H(ℋ̂, Q̃) ≃ₗ[ℂ] ℂ[c] ⊗ ker(H - E • 1)`, Corollary 3), non-closed-range counterexample `erratum2Op` on `ℓ²(ℕ, ℂ)` (`isEmpty_twistedCohomologyEquiv_erratum2`, `not_exists_bounded_moorePenrose_erratum2`), Moore–Penrose Green operator `eigensystemGreen`, nilpotent contracting homotopy `eigensystemHomotopy` (`eigensystemHomotopy_sq_zero`, Remark 3), and anticommutator `eigensystemHomotopy_anticomm` (`[Q̃, h]_+ = 1 - Π_{H_{Q̃}}`, Lemma 1).
- `Papers/arxiv_2401_17476/PerturbationRecurrence.lean` — Sections 3.1–3.3: deformed Maurer–Cartan equation `IsFormalPerturbedMC` and `PowerSeries ℂ` characterizations, obstruction vanishing in `Q̃₀`-cohomology, homotopy inversion on normalized ansätze, recursive Rayleigh–Schrödinger solution `pertCorrection` (`isFormalPerturbedMC_iff_eq_pertCorrection`, `rayleigh_schrodinger_order_eq`), `Y₀ G₀ = 0` eigenvalue reduction `pertEnergy_succ` (Remark 5), and explicit corrections at orders `k = 1, 2, 3`.
- `Papers/arxiv_2401_17476/TreeDiagrams.lean` — Section 3.4: planar circuit-tree syntax `CircuitDiagram` and signed evaluation `evalPertDiagram`, all-orders tree expansion `pertCorrection_eq_sum_recurrenceDiagrams`, explicit `1`-, `2`-, `6`-, and `4`-diagram expansions through order `k = 3`, Rules 1–3 (`IsPaperValidDiagram`, `RawCircuitTree`), repaired characterization `mem_recurrenceDiagrams_iff_repairedValid` with `NoAdjacentSplits` and third-order `8`-vs-`6` analysis (`mem_paperValidDiagrams3_iff`, `evalPertDiagram_eq_zero_of_not_noAdjacentSplits`), and split-rooted eigenvalue vanishing `compScalarGhost_evalPertDiagram_split_eq_zero` (Remark 6).
- `Papers/arxiv_2401_17476/NonVacuity.lean` — Joint finite- and infinite-dimensional quantum-mechanical benchmarks on `EuclideanSpace ℂ (Fin 2)` and `lp (fun _ : ℕ ↦ ℂ) 2` (`ℓ²(ℕ, ℂ)`) with non-commuting bounded self-adjoint operators `H₀` and `V` and nonzero perturbative corrections through third order.
