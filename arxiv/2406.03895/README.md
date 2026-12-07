# Formalization of `arxiv-2406.03895`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: *Lattice Lipschitz superposition operators on Banach function spaces*
**Authors**: Roger Arnau, Jose M. Calabuig, Ezgi Erdoğan, Enrique A. Sánchez Pérez
**Publication**: *Journal of Mathematical Analysis and Applications* (2025), DOI: `10.1016/j.jmaa.2025.129233`, `arXiv:2406.03895`
**Umbrella module**: `Papers.arxiv_2406_03895` (`Papers/arxiv_2406_03895.lean`)

## Formalization Notes

The notes below record formalization notes identified in `main.tex`
(*Lattice Lipschitz superposition operators on Banach function spaces*, by R. Arnau,
J. M. Calabuig, E. Erdoğan, and E. A. Sánchez Pérez) .

Because `main.tex` (line 134) globally assumes
*"We assume that all the measures in the current manuscript are complete"*, every compiling Lean
counterexample below is constructed over the completed finite Lebesgue probability measure
`Papers.arxiv_2406_03895.completedIccVolume` on `NullMeasurableSpace (Set.Icc (0: ℝ) 1)
(Measure.comap Subtype.val (volume: Measure ℝ))` and explicitly verifies `IsFiniteMeasure`,
`Measure.IsComplete`, and nonzero total mass alongside all remaining hypotheses of the source
statement.

---

### Note 1: Omission of Basepoint Normalization $T(0) = 0$ in Theorem 3.9

1. **Source location**: `main.tex`, Section 3, Theorem 3.9
   (lines 658–662):
   > "Let $(\Omega, \Sigma, \mu)$ a measure space and $X(\mu)$ a Banach function space. The
   > operator $T : X(\mu) \to L^0(\mu)$ is lattice Lipschitz if and only if there exists
   > $\Phi : \Omega \to \mathrm{Lip}_0(\mathbb{R})$ such that $T(f)(w) = \Phi(w)(f(w))$ (for almost
   > any $w \in \Omega$) and $p \circ \Phi : \Omega \to \mathbb{R}$ is $\mu$-measurable for any
   > $p \in \mathfrak{F}(\mathbb{R})$."
2. **Mathematical counterexample**:
   Every $\varphi \in \mathrm{Lip}_0(\mathbb{R})$ vanishes at $0$ ($\varphi(0) = 0$; lines 99, 379,
   530). Hence any operator representable as $T(f)(w) = \Phi(w)(f(w))$ $\mu$-almost everywhere with
   $\Phi : \Omega \to \mathrm{Lip}_0(\mathbb{R})$ satisfies $T(0) = 0$ in $L^0(\mu)$. However,
   Definition 2.1 (Section 2, lines 169–179) does not require $T(0) = 0$: on the
   complete finite Lebesgue measure space $([0, 1], \Sigma, \mu)$ with $X(\mu) = L^1(\mu)$, the
   authors' own Example 3.1 (Section 3, lines 344–361),
   $T(f)(w) = \frac{1}{1 + |f(w)|}$, is lattice Lipschitz with bound $K = \mathbf{1}$ yet satisfies
   $T(0) = \mathbf{1} \neq 0$, so no such $\Phi : \Omega \to \mathrm{Lip}_0(\mathbb{R})$ can exist.
   (Compare Proposition 2.2, line 206, which explicitly assumes $T(0) = 0$, and the commented draft
   Remark at lines 193–199.)
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2406_03895.not_exists_lipZero_rep_invOneAddAbsOp_Icc` in
   `Papers/arxiv_2406_03895/LatticeLipschitz.lean` constructs `μ_c := completedIccVolume` on
   `Ω₀ := NullMeasurableSpace (Set.Icc (0 : ℝ) 1) (Measure.comap Subtype.val (volume : Measure ℝ))`
   — jointly establishing `IsFiniteMeasure μ_c`, `μ_c.IsComplete` (`Measure.IsComplete`),
   `μ_c Set.univ ≠ 0`, and `IsBanachFunctionSpace μ_c (Lp ℝ 1 μ_c)` — and proves that
   `toAEEqFun ∘ invOneAddAbsOp μ_c (Lp ℝ 1 μ_c)` satisfies `IsLatticeLipschitzL0` while admitting
   no `Φ : Ω₀ → OptimalTransport.LipZero ℝ 0` with `(T f) ω = Φ ω (f ω)` `μ_c`-almost everywhere.
4. **Sharp amended theorems**:
   - `Papers.arxiv_2406_03895.isLatticeLipschitzL0_and_map_zero_iff_exists_lipZero`
     (`Papers/arxiv_2406_03895/LatticeLipschitz.lean`): restores `T 0 = 0`, establishing the exact
     equivalence across all Banach function spaces without assuming norm density of simple
     functions.
   - `Papers.arxiv_2406_03895.isLatticeLipschitzL0_iff_exists_add_lipZero`
     (`Papers/arxiv_2406_03895/LatticeLipschitz.lean`): characterizes arbitrary lattice Lipschitz
     maps `T : X → (Ω →ₘ[μ] ℝ)` via the shifted form `T f =ᵐ[μ] fun ω ↦ T 0 ω + Φ ω (f ω)`.

---

### Note 2: Endpoint Failure at $q = p$ ($r = \infty$) in Corollary 5.2 (`lines 1377–1387`)

1. **Source location**: `main.tex`, Section 5, second corollary
   (lines 1377–1387):
   > "Let $\mu$ be a finite measure, $1 \le q \le p < \infty$ and $1/q = 1/p + 1/r$. ... In other
   > words, we have the isometries
   > $\mathrm{Lip}_0(\mathbb{R}) \widehat{\otimes}_{\Delta_r} L^r(\mu) = L^r(\mu, \mathrm{Lip}_0(\mathbb{R})) = \mathrm{SLL}(L^p, L^q)$."
2. **Mathematical counterexample**:
   When $1 \le q = p < \infty$, the Hölder relation $1/q = 1/p + 1/r$ gives $r = \infty$. While the
   second isometric identification $L^\infty(\mu, \mathrm{Lip}_0(\mathbb{R})) \cong
   \mathrm{SLL}(L^p(\mu), L^p(\mu))$ holds for all $1 \le q \le p < \infty$, the first identification
   $\mathrm{Lip}_0(\mathbb{R}) \widehat{\otimes}_{\Delta_\infty} L^\infty(\mu) =
   L^\infty(\mu, \mathrm{Lip}_0(\mathbb{R}))$ fails on the complete finite Lebesgue probability
   space $([0, 1], \Sigma, \mu)$ because $\mathrm{Lip}_0(\mathbb{R})$ is infinite-dimensional: every
   element in the completed $\Delta_\infty$ tensor product is the essential-supremum limit of
   finite-rank measurable maps, whereas a countably supported dyadic step map taking $1$-separated
   values in $\mathrm{Lip}_0(\mathbb{R})$ on $(2^{-(k+1)}, 2^{-k}]$ cannot be approximated within
   $1/4$ in essential supremum by any finite-dimensional subspace (as noted by the authors
   themselves four lines earlier at line 1373).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2406_03895.not_surjective_completedDeltaTensor_to_sll_lp_two_completedIcc` in
   `Papers/arxiv_2406_03895/TensorApproximation.lean` proves on `μ_c := completedIccVolume` —
   jointly establishing `IsFiniteMeasure μ_c`, `μ_c.IsComplete` (`Measure.IsComplete`),
   `μ_c Set.univ ≠ 0`, and all exponent hypotheses at `p = q = 2`, `r = ∞` — that neither
   `completedDeltaTensorLpToSLL: CompletedDeltaTensor μ_c (LipZero ℝ 0) (Lp ℝ ∞ μ_c) →ₗᵢ[ℝ]
   StronglyLatticeLipschitz μ_c (Lp ℝ 2 μ_c) (Lp ℝ 2 μ_c)` nor
   `completedDeltaTensorToSLL: CompletedDeltaTensor μ_c (LipZero ℝ 0)
   (MultiplierSpace μ_c (Lp ℝ 2 μ_c) (Lp ℝ 2 μ_c)) →ₗᵢ[ℝ]
   StronglyLatticeLipschitz μ_c (Lp ℝ 2 μ_c) (Lp ℝ 2 μ_c)` is surjective.
4. **Sharp amended theorems**:
   - `Papers.arxiv_2406_03895.isStronglyLatticeLipschitz_lp_iff_exists_bochnerLp` and
     `Papers.arxiv_2406_03895.StronglyLatticeLipschitz.lpEquivBochnerLp`: prove the Bochner $L^r$
     characterization and surjective linear isometry $L^r(\mu, \mathrm{Lip}_0(\mathbb{R})) \cong
     \mathrm{SLL}(L^p(\mu), L^q(\mu))$ across the full range $1 \le q \le p < \infty$ (including
     $q = p$, $r = \infty$).
   - `Papers.arxiv_2406_03895.completedDeltaTensorLpEquivSLL` and
     `Papers.arxiv_2406_03895.completedDeltaTensorMultiplierLpEquivSLL`
     (`Papers/arxiv_2406_03895/TensorApproximation.lean`): establish the completed $\Delta_r$
     tensor isometries under the sharp strictness hypothesis $1 \le q < p < \infty$ ($r < \infty$).

---

### Note 3: Additional Constant-Evaluation Hypothesis in Corollary 5.3 (`lines 1395–1400`)

1. **Source location**: `main.tex`, Section 5, third corollary
   (lines 1395–1400):
   > "Let $\mu$ be a finite measure, $1 \le q \le p < \infty$ and $1/q = 1/p + 1/r$. Then an
   > operator $T : L^p(\mu) \to L^q(\mu)$ is strongly lattice Lipschitz if and only if there exists
   > a sequence of simple functions $(\Phi_n)_n \subset L^r(\mu, \mathrm{Lip}_0(\mathbb{R}))$ that
   > converges pointwise $\mu$-a.e. to the representing function $\Phi(w)(\lambda) =
   > T(\lambda \chi_\Omega)(w)$ and such that $\sup_n \|\mathrm{Lip}(\Phi_n(\cdot))\|_{L^r(\mu)} <
   > \infty$."
2. **Mathematical counterexample**:
   Unlike Theorem 4.4(ii) (Section 4, line 1165), which explicitly requires $T = T_\Phi$ on
   all of $X(\mu)$, the reverse implication of Corollary 5.3 prescribes $\Phi(w)(\lambda) =
   T(\lambda \chi_\Omega)(w)$ solely on constant functions without assuming either $T = T_\Phi$ or
   that $T$ is lattice Lipschitz with $T(0) = 0$. On the complete finite Lebesgue probability space
   $([0, 1], \Sigma, \mu)$ with $p = 2, q = 1, r = 2$, the continuous linear expectation operator
   $T(f) = \bigl(\int_{[0, 1]} f\,\mathrm{d}\mu\bigr)\mathbf{1}_{[0, 1]} : L^2(\mu) \to L^1(\mu)$
   satisfies $T(\lambda \chi_{[0, 1]})(w) = \lambda$ for all $\lambda \in \mathbb{R}$, so
   $\Phi(w) = \mathrm{id}_{\mathbb{R}}$ is approximated everywhere by the constant simple sequence
   $\Phi_n \equiv \mathrm{id}_{\mathbb{R}}$ with $\|\mathrm{Lip}(\Phi_n)\|_{L^2(\mu)} = 1 < \infty$,
   yet $T(\chi_{[0, 1/2]}) = \frac{1}{2}\mathbf{1}_{[0, 1]}$ does not vanish on $(1/2, 1]$, so $T$
   is not lattice Lipschitz (and hence not strongly lattice Lipschitz).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2406_03895.integralConstOp_counterexample_corollary_5_3` in
   `Papers/arxiv_2406_03895/TensorApproximation.lean` constructs
   `integralConstOp : Lp ℝ 2 μ_c →L[ℝ] Lp ℝ 1 μ_c` on `μ_c := completedIccVolume` — jointly
   establishing `IsFiniteMeasure μ_c`, `μ_c.IsComplete` (`Measure.IsComplete`), and
   `μ_c Set.univ ≠ 0` — and proves that `integralConstOp` satisfies every constant-evaluation and
   `L²`-bounded simple-function approximation hypothesis over the complete measurable space
   (`BddAbove (Set.range fun n ↦ (eLpNorm (fun ω ↦ ‖Φ_seq n ω‖) 2 μ_c).toReal)`) while failing both
   `IsLatticeLipschitz μ_c integralConstOp` and `IsStronglyLatticeLipschitz μ_c integralConstOp`.
4. **Sharp amended theorems**:
   - `Papers.arxiv_2406_03895.isStronglyLatticeLipschitz_lp_iff_isLatticeLipschitz_and_simpleFunc_approx`
     (`Papers/arxiv_2406_03895/TensorApproximation.lean`): restores `IsLatticeLipschitz μ T ∧
     T 0 = 0` alongside constant evaluation `T(c χ_Ω) = Φ(·)(c)`, valid for all
     $1 \le q \le p < \infty$ (including $q = p, r = \infty$ via radial truncation of simple
     approximants).
   - `Papers.arxiv_2406_03895.isStronglyLatticeLipschitz_lp_iff_exists_rep_and_simpleFunc_approx`
     (`Papers/arxiv_2406_03895/TensorApproximation.lean`): restores full representation
     $T = T_\Phi$ as in Theorem 4.4(ii), valid for all $1 \le q \le p < \infty$.

---

### Proof-Method Notes (Statements Validated Without Extra Hypotheses)

- **Proposition 2.3 (Section 2, line 260)**: The informal proof assumes $Y(\mu) \subseteq
  L^1(\mu)$ and applies Radon–Nikodym, whereas weighted Banach function spaces over $([0, 1],
  \mathrm{d}x)$ such as $L^1([0, 1], x^2\,\mathrm{d}x)$ need not embed into $L^1([0, 1],
  \mathrm{d}x)$. In `Papers.arxiv_2406_03895.isLatticeLipschitz_linearMap_iff_exists_multiplier` and
  `Papers.arxiv_2406_03895.isLatticeLipschitz_clm_iff_exists_multiplier`
  (`Papers/arxiv_2406_03895/MultiplierCharacterization.lean`), Proposition 2.3 is proved in full
  generality over arbitrary measure spaces and Banach function spaces (even without continuity of
  $T$) via level-set truncation and uniform simple-function approximation.
- **Theorem 4.4 (Section 4, lines 1285–1291)**: Line 148 defines the Fatou property in its
  weak membership form (without norm preservation $\|f\|_Y = \sup_n \|f_n\|_Y$), whereas line 1288
  invokes isometric Fatou norm preservation on $\mathcal{M}(X, Y)$. By adjusting the $n = 0$ term of
  the $L^\infty$ approximant sequence to a constant linear $\mathrm{Lip}_0(\mathbb{R})$ fiber of
  multiplier norm $\|T\|$, `Papers.arxiv_2406_03895.StronglyLatticeLipschitz.exists_lpTop_approx_ciSup_norm_eq`
  (`Papers/arxiv_2406_03895/StrongSuperposition.lean`) proves the exact norm-supremum conclusion of
  Theorem 4.4 unconditionally under weak `HasFatouProperty μ Y` alone.

## Source & Attribution

- **Title**: *Lattice Lipschitz superposition operators on Banach function spaces*
- **Author(s)**: Roger Arnau, Jose M. Calabuig, Ezgi Erdoğan, Enrique A. Sánchez Pérez
- **Copyright**: Copyright © 2024 Roger Arnau, Jose M. Calabuig, Ezgi Erdoğan, Enrique A. Sánchez Pérez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03895 (`arXiv:2406.03895v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Architecture

### Layer 3 Reusable Foundations (`PaperLib`)
- `PaperLib.MeasureTheory.OptimalTransport.LipschitzFree` (`PaperLib/MeasureTheory/OptimalTransport/ArensEells`):
  Banach completeness of pointed Lipschitz spaces `OptimalTransport.LipZero M o`, isometric linear
  embedding `linearEmbed : ℝ →ₗᵢ[ℝ] LipZero M o`, continuous radial norm truncation
  `radialTruncate`, the Arens–Eells (Lipschitz-free) Banach space `OptimalTransport.ArensEellsSpace`
  with isometric predual equivalence `arensEellsDualEquiv: StrongDual ℝ (ArensEellsSpace M) ≃ₗᵢ[ℝ]
  LipZero M o` and dual evaluation characterization `measurable_comp_toLipZeroDual_iff`, and
  non-separability of `LipZero ℝ 0` and bounded Lipschitz functions on `ℝ`.
- `PaperLib.MeasureTheory.Function.BanachFunctionSpace` (`PaperLib/MeasureTheory/BanachFunctionSpace`):
  - `Basic.lean`: Köthe function spaces (`KoetheFunctionSpace μ X`), Banach function spaces
    (`IsBanachFunctionSpace μ X`), weak and isometric Fatou properties (`HasFatouProperty`,
    `HasIsometricFatouProperty`), indicator/countable-infimum calculus, Riesz–Fischer almost-
    everywhere series and subsequential convergence, and canonical `Lp ℝ p μ` instances.
  - `Multiplier.lean`: automatic continuity of positive linear operators out of Banach lattices
    (`PositiveLinearMap.toContinuousLinearMapOfBanachLattice`), the multiplier space
    `MultiplierSpace μ X Y` and operator `MultiplierSpace.mulOp`, completeness and isometric Fatou
    inheritance, and the Maligranda–Persson endomorphism (`L^∞(μ)`) and finite-measure Lebesgue
    (`L^r(μ)` and atomless `p < q` triviality) multiplier theorems.
  - `KoetheBochner.lean`: norm profiles `AEEqFun.normProfile`, complete Köthe–Bochner spaces
    `KoetheBochner μ Z E`, dual pairing `evalDualCLM`, simple-fiber disjoint indicator tensor
    decomposition, the reasonable crossnorm `DeltaTensor μ E Z` (`ε ≤ Δ_Z ≤ π`) and completion
    `CompletedDeltaTensor μ E Z`, Bochner `Lp E r μ` isometries (`1 ≤ r < ∞`), and failure of
    completed `Δ_∞` tensor surjectivity into `L^∞([0, 1]; LipZero ℝ 0)`.

### Layer 4 Paper Modules (`Papers/arxiv-2406.03895/`)
- `LatticeLipschitz.lean`: Section 2 & Section 3 foundations — `IsLatticeLipschitzWith`,
  `IsLatticeLipschitz`, `IsLatticeLipschitzL0With`, `IsLatticeLipschitzL0` (Definition 2.1),
  indicator commutation and disjoint additivity (Proposition 2.2), Example 3.1 (`1 / (1 + |f|)`),
  simple-function and `L⁰(μ)` superposition (Lemma 3.3, Proposition 3.4(i), Corollary 3.10),
  McShane–rational lifting (Lemma 3.8), Theorem 3.9 basepoint disproof on `completedIccVolume` +
  sharp Arens–Eells predual characterizations, and Remark 3.6 / Examples 3.5, 3.7, 3.11.
- `MultiplierCharacterization.lean`: Proposition 2.3 (linear and continuous linear lattice Lipschitz
  characterization via `MultiplierSpace` with automatic continuity), Remark 3.2 (linear multiplier
  embedding into `KoetheBochner`), Proposition 3.4(ii) (constructive simple-function supremum
  superposition), and Section 4 non-Lipschitz (`min(f², 1 / √w)`) and discontinuous (`clamp`)
  lattice Lipschitz counterexamples on `[0, 1]`.
- `StrongSuperposition.lean`: Section 4 — Köthe–Bochner superposition, Lipschitz continuity,
  optimality of `ω ↦ ‖Φ ω‖` among lattice Lipschitz bounds, and kernel injectivity
  (Proposition 4.1), `IsStronglyLatticeLipschitz` and the Banach space
  `StronglyLatticeLipschitz μ X Y` with endomorphism and Lebesgue isometries (Definition 4.2),
  Remark 4.3, and the Fatou `L^∞`-approximation equivalence and exact norm supremum (Theorem 4.4).
- `TensorApproximation.lean`: Section 5 (`lines 1319–1400`) — algebraic and completed
  `Δ_{M(X,Y)}` tensor action, simple-function density isometries and disjoint-indicator
  simple-tensor norm approximation (Corollary 5.1), finite-measure Lebesgue characterizations,
  complete-measure `q = p` endpoint surjectivity disproof on `completedIccVolume`, and
  `1 ≤ q < p < ∞` completed tensor isometry (Corollary 5.2), plus the complete-measure
  expectation-operator disproof on `completedIccVolume` and sharp repaired simple-function `L^r`
  equivalences (Corollary 5.3).
- `NuclearApproximation.lean`: Section 5 (`lines 1401–1420`) — injective contractive nuclear
  operator map `nuclearOperators ℝ (ArensEellsSpace ℝ) (Lp ℝ r μ) →ₗ[ℝ]
  StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ)` with series compatibility and Dirac molecule
  constant evaluation, together with the complete-measure infinite-dimensional nonlinear joint
  witness `sinWeightedOp` and `intended_domain_nonlinear_sll_lp_two_one_Icc` on `completedIccVolume`.
