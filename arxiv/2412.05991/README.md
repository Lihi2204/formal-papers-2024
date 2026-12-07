# Nonlocal Coherent States in an Infinite Array of Boson Sites (`arXiv:2412.05991v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 (`v4.36.0`, `module` system) formalization of A. Sowa and J. Fransson,
*"Nonlocal coherent states in an infinite array of boson sites"* (`arXiv:2412.05991v1`), inside
`namespace Papers.arxiv_2412_05991` (`Papers/arxiv_2412_05991.lean`).

**Axiom & completeness summary.** Every mathematical definition, construction, lemma, proposition,
theorem, and corollary across Sections 2–6 of `main_submit.tex`
(together with the physical spectral phenomena plotted in
`SpectrumN5n3.jpg` and adjusted formulations + counterexamples for the ten
localized statement discrepancies recorded in `## Formalization Notes`) is formalized
with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero imported megatheorems and zero open-conjecture axioms.

## Formalization Notes

Ten localized statement discrepancies in `arXiv:2412.05991v1` are verified with explicit
counterexample theorems and sharp amended theorems under standard Lean axioms in
`## Formalization Notes`:

1. **Sec 2.5 (Theorem 1)**: `ncs '' S` has norm-1 vectors and is not dense
   (`not_dense_image_ncs_witness`); linear-span density holds for $S$ accumulating in
   $\{s : 1/2 < \mathrm{Re}(s)\}$ (`dense_span_ncs`).
2. **Sec 3 Remark (lines 557–561)**: `SymmetricFock.createOp (ampConj s hs)` matches
   `collectiveCreate s hs`, giving coefficient $q^{-s^*}$ rather than $\sqrt{n+1}\,q^{-s^*}$ on
   $|qp^n\rangle$ for $q \ne p$ (`remark_ideal_gas_creation_counterexample`).
3. **Sec 3 (line 571, displacement unitarity cross-reference)**: The source's prose citation to
   "pt. 4" of Theorem 2 corresponds to Corollary 1 (mutual adjointness and skew-adjointness of the
   closures), as Theorem 2 has parts 1–3.
4. **Sec 4.2 (Eqs. (55)–(56))**: Requires `P.coeff 0 = 0`
   (`hamilt_const_poly_not_summable`) and hopping-weight control (`wickHamiltonianExpectation_ncs`).
5. **Sec 5.4 (Eq. (79))**: Fails off `l1Domain` (`harmonicBosonState_notMem_l1Domain`);
   repaired a.e. on `l1Domain` (`bosonFourier_ae_eq_l1Functional_phaseUnitary`) and in $L^2$
   (`hasSum_bosonFourier`).
6. **Sec 6 & Sec 6.1 (Eqs. (80), (84), (87))**: The summability
   locus has `chiMeasure σ`-measure `0` (`chiMeasure_summable_eq_zero`,
   `resolution_of_identity_literal_null_counterexample`); repaired as a finite-prime cutoff limit
   (`resolution_of_identity`, `resolution_of_identity_z`).
7. **Sec 6.1 (Corollary 2)**: $\hat{a}_1 = I$ has spectrum $\{1\}$
   (`spectrum_annihilNat_one`); $\sigma(\hat{a}_n) = \mathbb{C}$ holds for $n \ge 2$
   (`spectrum_annihilNat_eq_univ`).
8. **Sec 6.3 (generalized $P_2$ identity)**: The diagonal term requires squared weights $z_p^2$
   (`weightedGenPrimeZeta_two_counterexample`, `weightedGenPrimeZeta_two`).
9. **Sec 6.4 (Bargmann site-operator formulas)**: Site formulas require
   `ψ ∈ siteDomain p` (`siteDomainCounterexample_notMem_siteDomain`), with weak adjoint forms on
   all of `BosonFock` (`inner_createSite_genNcs_eq_wirtinger`).
10. **Sec 6.5 (finite Bose–Hubbard eigenvalue pairing)**: $\gamma \hat{N} - \tau D$ has eigenvalue
    $\gamma n - 2\tau \sum_k \alpha_{p_k} \cos\frac{k\pi}{N+1}$ on $|\vec{\alpha}\rangle$
    (`finiteLinearHamiltonian_dimer_sign_counterexample`, `finiteLinearHamiltonian_modePoly`,
    `setOf_finiteLinearEigval_eq_add_cos`).

All notes below pertain strictly to the compiled LaTeX source
`main_submit.tex` of A. Sowa and J. Fransson,
*"Nonlocal coherent states in an infinite array of boson sites"* (`arXiv:2412.05991v1`). Every
mathematical claim in Sections 2–6 of the paper is formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2412_05991`, with
the ten localized statement discrepancies below documented alongside explicit counterexamples and
adjusted formulations.

### 1. Overcompleteness: linear-span density vs. raw set density (Theorem 1)

* **Source location**: Section 2.5, Theorem 1,
  `main_submit.tex:315–317` (`arXiv:2412.05991v1`).
* **Source statement**: For an infinite subset $S \subset \{s : \mathrm{Re}(s) > 1/2\}$ having an
  accumulation point, $\tilde{S} = \{|s\rangle : s \in S\}$ is stated to be a dense subset of
  $\ell_2(\mathbb{N})$.
* **Note**: Every nonlocal coherent state $|s\rangle$ is unit-normalized (`norm_ncs`), so
  $\||s\rangle - 0\| = 1$ for all $s \in S$; hence the raw image set `ncs '' S` is never dense in
  `BosonFock` (e.g., $0$ lies at distance $1$ from $\tilde{S}$). Additionally, the identity theorem
  step in the proof requires the accumulation point $z_0$ of $S$ to lie inside the open
  half-plane $\{s \in \mathbb{C} : 1/2 < \mathrm{Re}(s)\}$ (where the Dirichlet series $\Phi_v$ is
  holomorphic), rather than on the boundary $\mathrm{Re}(s) = 1/2$ or at $\infty$.
* **Lean counterexample & repair** (`Papers/arxiv_2412_05991/DirichletFockModel.lean`):
  * Counterexamples: `not_dense_image_ncs_of_subset`, `not_dense_image_ncs_witness` (using the
    concrete witness `overcompletenessWitnessSet`, $\{1 + (n + 1)^{-1} : n \in \mathbb{N}\}$
    accumulating at $1$).
  * Repairs: `eq_zero_of_inner_ncs_eq_zero`, `dense_span_ncs` (density of
    `Submodule.span ℂ (ncs '' S)` when $S \subseteq \{1/2 < \mathrm{Re}(s)\}$ has an accumulation
    point in $\{1/2 < \mathrm{Re}(s)\}$), and `dense_span_ncs_witness`.

### 2. Remark comparing $C_s^\dagger |p^n\rangle$ and ideal-gas creation $a^*(f)|p^n\rangle$

* **Source location**: Section 3, Remark following Corollary 1,
  `main_submit.tex:557–561` (`arXiv:2412.05991v1`).
* **Source statement**: For $f(p) = p^{-s^*}$, the remark contrasts
  $C_s^\dagger |p^n\rangle = \sqrt{n+1}\,p^{-s^*}|p^{n+1}\rangle + \sum_{q \ne p} q^{-s^*}|qp^n\rangle$
  with the ideal-gas formula $a^*(f)|p^n\rangle = \sqrt{n+1}\sum_q q^{-s^*}|qp^n\rangle$.
* **Note**: Under the canonical unitary equivalence `bosonFockSymFockEquiv` between
  `BosonFock = ℓ²(ℕ₊, ℂ)` and `SymmetricFock.SymFock (ℓ²(Primes, ℂ))`, the collective creation
  operator `collectiveCreate s hs` is unitarily conjugate to `SymmetricFock.createOp (ampConj s hs)`
  (`unitaryConj_collectiveCreate`). Evaluating `a^*(f)` on $|p^n\rangle$ yields the factor
  $\sqrt{n+1}$ only on the $p$-component $|p^{n+1}\rangle$ and coefficient $q^{-s^*}$ (without
  $\sqrt{n+1}$) on every off-diagonal mode $|qp^n\rangle$ ($q \ne p$).
* **Lean counterexample & exact identity** (`Papers/arxiv_2412_05991/CollectiveOperatorClosures.lean`):
  * Counterexample: `remark_ideal_gas_creation_counterexample` (at $s = 2$, $p = 2$, $q = 3$,
    $n = 1$, where the $|6\rangle$ coefficient of $a^*(f)|2\rangle$ is $3^{-2} \ne \sqrt{2}\,3^{-2}$).
  * Exact expansion: `hasSum_collectiveCreate_ket_prime_pow`,
    `collectiveCreate_ket_prime_pow_diag`, and `collectiveCreate_ket_prime_pow_offDiag`.

### 3. Cross-reference to part 4 of Theorem 2 for unitarity of $D_s$

* **Source location**: Section 3, `main_submit.tex:571`
  (`arXiv:2412.05991v1`), citing Theorem 2 (lines 383–425).
* **Source statement**: The text states that unitarity of $D_s = \exp(C_s^\dagger - C_s)$ follows
  from "Theorem 2 pt. 4".
* **Note**: Theorem 2 contains only parts 1–3; the mutual adjointness of $C_s^\dagger$ and $C_s$
  and the skew-adjointness of the closure of $C_s^\dagger - C_s$ appear immediately afterward in
  Corollary 1 (lines 527–529).
* **Lean formalization**:
  * Mutual adjointness of closures: `adjoint_closure_collectiveCreate`,
    `adjoint_closure_collectiveAnnihil` (`Papers/arxiv_2412_05991/CollectiveOperatorClosures.lean`).
  * Skew-adjointness of $C_s^\dagger - C_s$ and Stone unitarity of $D_s$:
    `adjoint_closure_collectiveCreate_sub_collectiveAnnihil`,
    `isEssentiallySelfAdjoint_neg_I_smul_collectiveCreate_sub_collectiveAnnihil`
    (`Papers/arxiv_2412_05991/GeneralizedDisplacement.lean`), and `displacementGroupOf_isUnitary`
    (`Papers/arxiv_2412_05991/DisplacementOperators.lean`).

### 4. Wick-ordered polynomial Hamiltonians: vanishing constant term and hopping convergence (Eqs. (55)–(56))

* **Source location**: Subsection 4.2, Eqs. (55)–(56),
  `main_submit.tex:689–697` (`arXiv:2412.05991v1`).
* **Source statement**: Allows `"any polynomial with real coefficients"` $\mathrm{Poly}$ and
  `"arbitrary"` $h_{n,k} \in \mathbb{C}$, writing
  $\langle s | \hat{H} | s\rangle = \sum_n \mathrm{Poly}(n^{-2\sigma}) +
  \sum_{n \ne k: \Omega(n) = \Omega(k)} (h_{n,k} n^{-s^*} k^{-s} + \mathrm{c.c.})$.
* **Note**: If $\mathrm{Poly}(0) \ne 0$, then $\mathrm{Poly}(n^{-2\sigma}) \to \mathrm{Poly}(0)
  \ne 0$ as $n \to \infty$, so the diagonal sum $\sum_{n \ge 1} \mathrm{Poly}(n^{-2\sigma})$
  diverges even when $h = 0$ and $\mathrm{Re}(s) > 1$. In addition, convergence of the hopping
  series requires weight-growth control on $h_{n,k}$ (for instance, uniform boundedness of
  $h_{n,k}$ together with $\mathrm{Re}(s) > 1$, or explicit summability of
  $\|h_{n,k}\| n^{-\sigma} k^{-\sigma}$).
* **Lean counterexample & repairs** (`Papers/arxiv_2412_05991/Hamiltonians.lean`):
  * Counterexample: `hamilt_const_poly_not_summable` (for `Polynomial.C 1` and $s = 2$).
  * Repairs: `wickHamiltonianExpectation_ncs` (assuming `P.coeff 0 = 0`, `1 / 2 < s.re`, and
    summability of $\|h_{n,k}\| n^{-\sigma} k^{-\sigma}$) and
    `wickHamiltonianExpectation_ncs_of_bounded` (for `P.coeff 0 = 0`, uniformly bounded $h_{n,k}$,
    and `1 < s.re`).

### 5. Domain of the $\ell_1$ functional in the Fourier–unitary duality (Eq. (79))

* **Source location**: Subsection 5.4, Eq. (79),
  `main_submit.tex:878–880` (`arXiv:2412.05991v1`).
* **Source statement**: States $\ell_1 \circ U_{\vec{\mu}}(f) = \hat{f}(\vec{\mu})$ `"for all f \in \ell_2(\mathbb{N})"`.
* **Note**: As noted earlier in the same subsection, $\ell_1$ is unbounded
  (`l1Functional_unbounded`) and defined only on the proper dense subspace
  $\ell_1(\mathbb{N}_+) \cap \ell_2(\mathbb{N}_+)$ (`l1Domain`), so the literal composition
  $\ell_1(U_{\vec{\mu}} f)$ diverges outside `l1Domain`.
* **Lean counterexamples & repairs** (`Papers/arxiv_2412_05991/FourierTorusDuality.lean`):
  * Counterexamples: `harmonicBosonState` ($f_k = 1/k$), `harmonicBosonState_notMem_l1Domain`, and
    `not_summable_phaseUnitary_zero_harmonicBosonState`.
  * Repairs: `continuous_l1Functional_phaseUnitary` and
    `bosonFourier_ae_eq_l1Functional_phaseUnitary` on `l1Domain`, together with unconditional
    $L^2(\mathbb{T}^\omega)$ Fourier expansion `hasSum_bosonFourier` for every `f : BosonFock`.

### 6. Measure-zero summability locus and cutoff limit for the resolution of the identity (Eqs. (80), (84), (87))

* **Source location**: Section 6 (Eq. (80), lines 886–888; Eq. (84), lines
  936–938) and Subsection 6.1 (Eq. (87), lines 969–971),
  `main_submit.tex` (`arXiv:2412.05991v1`).
* **Source statement**: Imposes the $\ell^2$-type constraint
  $\sum_p p^{-2\sigma} r_p^2 < \infty$ (Eq. (80)) and integrates
  $e^{P_1(2\sigma, |\vec{r}|^2)} \int_{\mathbb{T}^\omega} |s, \vec{r}, \vec{\mu}\rangle
  \langle s, \vec{r}, \vec{\mu}|\, d\vec{\mu}$ over $\mathbb{R}_+^\omega$ with respect to
  $d\vec{\chi} = \bigotimes_p d\chi_p$ to obtain $I$.
* **Note**: Because the independent site coordinates satisfy
  $\mathbb{E}_{\chi_p}[\exp(-p^{-2\sigma} r_p^2)] = 1/2$ for every prime $p$, the summability set
  $\{\vec{r} : \sum_p p^{-2\sigma} r_p^2 < \infty\}$ has `chiMeasure σ`-measure `0` for every
  $\sigma \in \mathbb{R}$. Consequently, literal Bochner integration of zero-totalized states on
  that summability locus evaluates to `0` rather than the identity operator.
* **Lean counterexamples & repairs** (`Papers/arxiv_2412_05991/ResolutionOfIdentity.lean`):
  * Counterexamples: `chiMeasure_summable_eq_zero` and
    `resolution_of_identity_literal_null_counterexample` (showing the unregularized integral is `0`
    while $\langle 1 | 1\rangle = 1$).
  * Repairs: finite-prime cutoff outer-product identity `resolution_of_identity_finset` and the
    weak $F \to \infty$ limits `resolution_of_identity` and `resolution_of_identity_z` (valid for
    all $s \in \mathbb{C}$ and $u, v \in \ell^2(\mathbb{N}_+)$), alongside the Parseval energy limit
    `tendsto_lintegral_cutoffPolarNcs_norm_sq`.

### 7. Spectrum of $\hat{a}_n$ at $n = 1$ (Corollary 2)

* **Source location**: Subsection 6.1, Corollary 2,
  `main_submit.tex:988–990` (`arXiv:2412.05991v1`).
* **Source statement**: `"For all n the spectrum of \hat{a}_n is the entire complex plane \mathbb{C}."`
* **Note**: By definition (Eq. (3), line 126), $\hat{a}_1 = I$ (`annihilNat_one`), so
  its point spectrum and spectrum are $\{1\} \ne \mathbb{C}$. The proof in lines 991–992 requires
  at least one prime multiplicity $a_p(n) > 0$, i.e., $n \ge 2$.
* **Lean counterexamples & repair** (`Papers/arxiv_2412_05991/GeneralizedNcsSpectrum.lean`):
  * Counterexamples: `pointSpectrum_annihilNat_one`, `spectrum_annihilNat_one`, and
    `zero_notMem_spectrum_annihilNat_one`.
  * Repair for $n \ge 2$: `pointSpectrum_annihilNat_eq_univ` and `spectrum_annihilNat_eq_univ`.

### 8. Squared weights in the generalized second prime zeta identity (Subsection 6.3)

* **Source location**: Subsection 6.3, generalized $P_2(s, \vec{z})$ identity,
  `main_submit.tex:1001–1003` (`arXiv:2412.05991v1`).
* **Source statement**: Writes
  $P_2(s, \vec{z}) = \frac{1}{2}\bigl(P_1(s, \vec{z})^2 + P_1(2s, \vec{z})\bigr)$.
* **Note**: In the diagonal prime-square contribution ($k = p^2$), the multiplicative
  weight factor is $\prod_q z_q^{a_q(p^2)} = z_p^2$, not $z_p$; thus the second term must be
  $P_1(2s, \vec{z}^2)$ where $(\vec{z}^2)_p = z_p^2$.
* **Lean counterexample & repair** (`Papers/arxiv_2412_05991/PrimeZetaSeries.lean`):
  * Counterexample: `weightedGenPrimeZeta_two_counterexample` (at $s = 2$ and constant weights
    $z_p = 2$).
  * Repair: `weightedGenPrimeZeta_two`.

### 9. Domain restriction in the Bargmann inner-product formulas (Subsection 6.4)

* **Source location**: Subsection 6.4, Bargmann site-operator formulas,
  `main_submit.tex:1019–1022, 1029–1032` (`arXiv:2412.05991v1`).
* **Source statement**: Writes $\langle s, \vec{z} | \hat{a}_p^\dagger | \psi\rangle =
  p^{-s^*} z_p^* \langle s, \vec{z} | \psi\rangle$ and
  $\langle s, \vec{z} | \hat{a}_p | \psi\rangle =
  (p^{s^*} \partial_{z_p^*} + p^{-s} z_p / 2) \langle s, \vec{z} | \psi\rangle$
  `"for any |\psi\rangle \in \ell_2(\mathbb{N})"`.
* **Note**: The site operators $\hat{a}_p$ and $\hat{a}_p^\dagger$ are unbounded operators
  defined on the proper dense domain `siteDomain p` (Eq. (8)), not on all of
  $\ell^2(\mathbb{N}_+)$. The literal formulas hold for all $\psi \in D(\hat{a}_p) = D(\hat{a}_p^\dagger)$,
  while weak adjoint formulations ($\langle \hat{a}_p |s,\vec{z}\rangle | \psi\rangle$ and
  $\langle \hat{a}_p^\dagger |s,\vec{z}\rangle | \psi\rangle$) hold for every $\psi \in \ell^2(\mathbb{N}_+)$.
* **Lean counterexamples & repairs** (`Papers/arxiv_2412_05991/DifferentialRep.lean`):
  * Counterexamples: `siteDomainCounterexample` ($\sum_{m \ge 1} m^{-1} |p^m\rangle$),
    `siteDomainCounterexample_notMem_siteDomain`, and `exists_notMem_siteDomain`.
  * Literal repairs on `siteDomain p`: `inner_genNcs_createSite`, `inner_genNcs_annihilSite`,
    `bargmannRep_createSite`, `bargmannRep_annihilSite`.
  * Weak forms for all `ψ : BosonFock`: `inner_annihilSite_genNcs`,
    `inner_createSite_genNcs_eq_wirtinger`, `bargmannRep_createSite_weak`.

### 10. Eigenvalue sign pairing on $|\vec{\alpha}\rangle$ for the finite Bose–Hubbard Hamiltonian (Subsection 6.5)

* **Source location**: Subsection 6.5, finite-chain eigenvalue formula,
  `main_submit.tex:1100–1106` (`arXiv:2412.05991v1`).
* **Source statement**: States that $\gamma \sum_{j=1}^N \hat{N}_{p_j} - \tau D$ has eigenvalues
  $\lambda_{\vec{\alpha}} = \gamma n + 2\tau \sum_{k=1}^N \alpha_{p_k} \cos\frac{k\pi}{N+1}$
  corresponding to the product state $|\vec{\alpha}\rangle$.
* **Note**: Since $D|\vec{\alpha}\rangle = \bigl(2\sum_{k=1}^N \alpha_{p_k}
  \cos\frac{k\pi}{N+1}\bigr)|\vec{\alpha}\rangle$ (Subsection 6.5, line 1087), the operator
  $\gamma \hat{N} - \tau D$ has eigenvalue $\gamma n - 2\tau \sum_{k=1}^N \alpha_{p_k}
  \cos\frac{k\pi}{N+1}$ on $|\vec{\alpha}\rangle$ (consistent with Subsection 6.6 and
  `SpectrumN5n3.jpg`, where the maximally delocalized ground state at $\delta = 0$ corresponds to
  mode $k = 1$ with $\cos\frac{\pi}{N+1} > 0$ minimal). Because $\cos\frac{k\pi}{N+1} =
  -\cos\frac{(N+1-k)\pi}{N+1}$, the overall $n$-particle spectrum set is unchanged, while the
  explicit pairing with $|\vec{\alpha}\rangle$ differs by the hopping sign.
* **Lean counterexample & repairs** (`Papers/arxiv_2412_05991/FiniteBoseHubbard.lean`):
  * Counterexample: `finiteLinearHamiltonian_dimer_sign_counterexample` (at $N = 2$, $n = 1$,
    $\gamma = \tau = 1$ on `modePoly 2 a ![1, 0]`, giving eigenvalue $0 \ne 2$).
  * Repairs & spectrum invariance: `finiteLinearEigval`, `finiteLinearHamiltonian_modePoly`,
    `eigenvalues_finiteLinearRestrict`, `finiteQuadraticEigval`,
    `finiteQuadraticHamiltonian_modePoly`, and `setOf_finiteLinearEigval_eq_add_cos`.

## Source & Attribution

- **Title**: *Nonlocal coherent states in an infinite array of boson sites*
- **Author(s)**: A. Sowa, J. Fransson
- **Copyright**: Copyright © 2024 A. Sowa, J. Fransson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05991 (`arXiv:2412.05991v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Canonical Carriers & Foundations

The formalization builds directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
rather than local surrogates:

* **Bosonic & symmetric Fock spaces**: `BosonFock = lp (fun _ : ℕ+ ↦ ℂ) 2` unitarily identified
  with `SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2)`
  (`PaperLib.Analysis.SymmetricFock.CreationAnnihilation`, `.Weyl`, `.WeylConjugation`) and
  with the weighted Dirichlet Hilbert space `DirichletFock = MeasureTheory.Lp ℂ 2
  dirichletWeightMeasure`.
* **Prime zeta & analytic Dirichlet theory**: `Complex.primeZeta` and `Real.primeZeta`
  (`PaperLib.NumberTheory.PrimeZeta.Basic`), `LSeries` / `LSeries.convolution` (`Mathlib`), and
  Perron inversion (`TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic`).
* **Unbounded operators, Stone generators & Friedrichs extensions**: `LinearPMap` adjoints,
  closures, essential self-adjointness, Weyl spectrum, resolvents, Stone's theorem, and
  Friedrichs extensions (`PaperLib.Analysis.UnboundedOperator.{EssentialSelfAdjoint,
  Multiplication,WeylSpectrum,Friedrichs}`, `TauCeti.Analysis.InnerProductSpace.LinearPMap.
  {Constructions,AdjointComp}`, `TauCeti.Analysis.Semigroups.Group.Stone.Unbounded`,
  `TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic`).
* **Harmonic analysis, Wirtinger calculus & finite-site hopping matrices**: `PontryaginDual`,
  `UnitAddCircle`, `AddCircle.haarAddCircle` (`TauCeti.Analysis.Fourier.AddCircle`), infinite
  product measures (`Measure.infinitePi`), `TauCeti.conjWirtingerDeriv`
  (`TauCeti.Analysis.Complex.Wirtinger.Basic`), and `poissonTridiag`
  (`PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson`).

## Module Map

Root barrel: `Papers/arxiv_2412_05991.lean` (re-exports all 26 modules below).

### Section 2: Prime-Indexed Boson Array, Number-Theoretic Series, and Nonlocal Coherent States

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `FockArithmetic.lean` | Sec 2 (Eqs. (5), (11)) | `BosonFock`, `ket`, `hilbertBasisKet`, `primeExp`, `primeOmega`, `factWeight` |
| `SiteOperators.lean` | Sec 2 (Eqs. (1)–(2), (8)–(9)) | `siteDomain`, `annihilSite`, `createSite`, `adjoint_annihilSite_eq_createSite`, CCR identities |
| `CompositeOperators.lean` | Sec 2 (Eqs. (3)–(4), (6)–(7)) | `annihilNat`, `createNat`, `annihilNat_mul_of_mem`, `comm_annihilNat_createNat_ne_delta` |
| `NumberAndSectors.lean` | Sec 2 (Eqs. (10), (12)–(13)) | `siteNumberOp`, `totalNumberOp`, `numberSqrtDomain`, `particleSector`, `sectorProj`, `bosonFockSectorEquiv` |
| `SymFockEquivalence.lean` | Sec 2.2 (Remark 1, Eq. (24)) | `bosonExpVec`, `bosonFockSymFockEquiv`, `bosonFockSymFockEquiv_bosonExpVec` |
| `FockBosonArray.lean` | Sec 2.1–2.4 | Re-export module for the Section 2 Fock-space modules |
| `PrimeZetaSeries.lean` | Sec 2.1 (Eqs. (14)–(16)), Sec 4.1, Sec 6.3 (generalized $P_n(s, \vec{z})$ identities) | `pnatFactSq`, `pnatPrimeProd`, `complexGenPrimeZeta`, `weightedGenPrimeZeta`, `complexGenPrimeZeta_two`, `weightedGenPrimeZeta_two`, `weightedGenPrimeZeta_two_counterexample` |
| `NumberTheoreticSeries.lean` | Sec 2.1 (Eqs. (17)–(18), Fröberg remark), Sec 2.4, Sec 4.1 | `tsum_eulerCoeffComplex`, `tsum_pnat_rpow_neg_div_pnatFactSq`, `tsum_froebergSeries_of_re_ge_two`, `complexPrimeZeta_ne_zero_of_re_ge` |
| `NonlocalCoherentStates.lean` | Sec 2.2–2.4 (Eqs. (19)–(28)) | `ncs`, `norm_ncs`, `norm_sq_sectorProj_ncs`, `annihilNat_ncs`, `sitePosOp`, `siteMomOp`, `sitePosVariance_ncs`, `siteMomVariance_ncs`, `inner_ncs`, `not_differentiableAt_norm_ncs_sub`, `isBigO_norm_ncs_sub` |
| `DirichletFockModel.lean` | Sec 2.5–2.6 (Theorem 1, Eqs. (29)–(35)) | `dirichletTransform`, `dense_span_ncs`, `not_dense_image_ncs_witness`, `tendsto_perron_dirichletTransform`, `DirichletFock`, `bosonToDirichletFock`, `dirichletCreateSite`, `dirichletAnnihilSite`, `dirichletSiteNumberOp`, `dirichletTotalNumberOp` |

### Section 3: Collective Operators, Displacement Groups, and Normal-Ordered BCH

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `CollectiveOperators.lean` | Sec 3 (Eqs. (36)–(37), (42)) | `particleSectorEquivSymSector`, `collectiveAnnihilOf`, `collectiveCreateOf`, `collectiveAnnihil`, `collectiveCreate`, `unitaryConj_collectiveAnnihil`, `collectiveCreate_coord` |
| `CollectiveOperatorSectors.lean` | Sec 3 (Theorem 2 pts. 1–3, Eq. (39)) & Sec 6.3 (weighted collective operators) | `weightedCollectiveAnnihil`, `weightedCollectiveCreate`, `norm_collectiveCreateSector_zero`, `norm_collectiveCreateSector_one`, `norm_collectiveCreateSector_le_of_one_lt`, `isClosable_collectiveCreate_sub_collectiveAnnihil` |
| `CollectiveOperatorClosures.lean` | Sec 3 (Corollary 1, Remark lines 557–561) | `mem_closure_collectiveAnnihil_domain_iff`, `adjoint_closure_collectiveCreate`, `hasSum_collectiveCreate_ket_prime_pow`, `remark_ideal_gas_creation_counterexample` |
| `GeneralizedDisplacement.lean` | Sec 3 (Corollary 1 self-/skew-adjointness) & Sec 6.3 | `weylLineGroup`, `adjoint_closure_collectiveCreate_sub_collectiveAnnihil`, `isEssentiallySelfAdjoint_neg_I_smul_collectiveCreate_sub_collectiveAnnihil` |
| `DisplacementOperators.lean` | Sec 3 (Eq. (45), Theorem 3, Eqs. (46), (48)) & Sec 6.3 | `displacementGroupOf`, `displacementOpOf`, `displacementOp`, `weightedDisplacementOp`, `displacementOp_ket_one`, `weightedDisplacementOp_ket_one`, `comm_collectiveCreate_neg_collectiveAnnihil`, `hasSum_exp_createSite_ket_one` |
| `DisplacementBCH.lean` | Sec 3 (Eq. (47), lines 590–611) | `iterCreate`, `hasSum_exp_collectiveCreate_ket_one`, `exp_neg_collectiveAnnihil_ket_one`, `displacementOp_eq_bch_ket_one`, `displacementOp_eq_bch_bosonExpVec` |

### Section 4 & Subsection 5.3: Hamiltonians, Dirichlet Ring Representation, and Self-Adjointness

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `Hamiltonians.lean` | Sec 4.1–4.2 (Eqs. (49)–(58)) | `inner_ncs_totalNumberOp`, `boseHubbardExpectation_ncs`, `comm_hoppingTerm_totalNumberCore_eq_zero`, `wickPoly`, `wickHamiltonianExpectation_ncs`, `hamilt_const_poly_not_summable`, `genHoppingExpectation_ncs` |
| `DirichletRingOperators.lean` | Sec 4.3 (Eqs. (59)–(60)), Sec 5.2–5.3 (Eqs. (65)–(66)) | `tendsto_finset_prod_ncsTorusPrimeFactor_lp`, `phaseNcs`, `annihilNat_phaseNcs`, `wickMonomialOp`, `wickPolyOp`, `dirichletRingEndo`, `dirichletRingEndo_comp` |
| `DirichletRingExpectations.lean` | Sec 4.3 (Eq. (61)) & Sec 5.3 (Eqs. (75)–(78)) | `dirichletRingOp`, `dirichletRingOp_ncs`, `dirichletRingOp_phaseNcs`, `inner_self_dirichletRingOp_phaseNcs`, `dirichletInteractionExpectation_phaseNcs` |
| `InteractionSelfAdjointness.lean` | Sec 5.3 (line 864 self-adjointness discussion) | `isSelfAdjoint_friedrichsExtension_dirichletInteractionFin`, `isEssentiallySelfAdjoint_wickPolyFinCore`, `isEssentiallySelfAdjoint_sectorDiagOp`, `isEssentiallySelfAdjoint_collectiveInteractionSectorOp`, `isEssentiallySelfAdjoint_homogDirichletSectorOp` |

### Section 5: Pontryagin Duality for $\mathbb{Q}_+$ and Torus Representation

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `PontryaginQPos.lean` | Sec 5.1 (Eq. (62)) | `QPos`, `PrimeTorus`, `torusMeasure`, `pontryaginDualQPosEquiv`, `torusChar`, `qposFourier`, `one_div_two_pi_I_mul_deriv_torusChar_coord`, `bosonToQPosL2` |
| `FourierTorusDuality.lean` | Sec 5.1–5.2, 5.4 (Eqs. (63)–(79)) | `hardyTorusSubmodule`, `bosonFourier`, `torusNumberOp`, `unitaryConj_createSite_eq_holsteinPrimakoff`, `phaseUnitary`, `l1Functional_unbounded`, `bosonFourier_ae_eq_l1Functional_phaseUnitary`, `harmonicBosonState_notMem_l1Domain` |

### Section 6: Generalized NCS, Resolution of Identity, Differential Calculus, and Bose–Hubbard Spectra

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `GeneralizedNcsSpectrum.lean` | Sec 6.1–6.2 (Eqs. (85)–(90), Corollary 2) | `IsPrimeWeightedL2`, `genNcs`, `polarNcs`, `inner_genNcs`, `annihilNat_genNcs`, `inner_genNcs_totalNumberOp`, `spectrum_annihilNat_eq_univ`, `spectrum_annihilNat_one` |
| `ResolutionOfIdentity.lean` | Sec 6 (Eqs. (80)–(84), Sec 6 Remark 2) & Sec 6.1 (Eq. (87)) | `chiMeasure`, `chiMeasure_summable_eq_zero`, `resolution_of_identity_literal_null_counterexample`, `resolution_of_identity_finset`, `resolution_of_identity`, `resolution_of_identity_z`, `dense_span_genNcs`, `remark2_no_halfplane_measure_ncs` |
| `DifferentialRep.lean` | Sec 6.4 (Bargmann site-operator formulas & dimer example) | `siteDomainCounterexample`, `bargmannRep`, `analyticOnNhd_bargmannRep_update`, `inner_genNcs_createSite`, `inner_genNcs_annihilSite`, `inner_createSite_genNcs_eq_wirtinger`, `bargmannRep_createSite`, `bargmannRep_annihilSite`, `dimerKet`, `bargmannRep_dimer_hopping_eq` |
| `FiniteBoseHubbard.lean` | Sec 6.5–6.6 & `SpectrumN5n3.jpg` (finite-chain hopping and Bose–Hubbard spectra) | `hoppingMatrix`, `charpoly_hoppingMatrix_primeRatioWeight`, `hoppingSingleEigval`, `modePoly`, `finiteLinearHamiltonian_modePoly`, `finiteQuadraticHamiltonian_modePoly`, `finiteLinearHamiltonian_dimer_sign_counterexample`, `not_monotoneOn_and_not_antitoneOn_delocalizedMode_five_three`, `exists_Ioo_subset_interacting_transition` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2412_05991
lake exe axioms --module Papers.arxiv_2412_05991
```
