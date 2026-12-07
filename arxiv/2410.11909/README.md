# Formalization of `arXiv:2410.11909v1`: *Stop using Landau gauge for Tight-binding Models*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Stop using Landau gauge for Tight-binding Models*
- **Author(s)**: Seungwon Jung
- **Copyright**: Copyright © 2024 Seungwon Jung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11909 (`arXiv:2410.11909v1`); arXiv cond-mat.mes-hall (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Paper Modules (`namespace Papers.arxiv_2410_11909`)

- [../arxiv-2410.11909.lean](Papers/arxiv_2410_11909/): Umbrella export module importing all six paper modules for `arXiv:2410.11909v1`.
- [LatticeFloor.lean](Papers/arxiv_2410_11909/LatticeFloor.lean): Lattice floor and remainder operators (`vecFloor`, `vecFract`, `latFloor`, `latRem`, `intLatFloor`, `intLatRem`), `ℤ`-span/rank (`zSpan`, `zRank`), and magnetic unit cell fundamental indices (`mucSet`, `mucFinset`, `mucQuotientEquiv`, `mucDecompEquiv`, `card_mucFinset`, `card_mucFinset_of_det_pos`).
- [CrystalModel.lean](Papers/arxiv_2410_11909/CrystalModel.lean): 2D tight-binding crystal model (`HoppingBond`, `TightBindingCrystal`), hopping displacements (`hopDisp`, `hopSet`), connectedness theorem (`stdBasis_mem_zSpan_of_connected`), reciprocal lattice (`recipMatrix`, `recipBasis`), Brillouin zone (`brillouinZone`, `isAddFundamentalDomain_brillouinZone`, `volume_real_brillouinZone`), and plane-wave orthogonality (`brillouinZone_planeWave_orthogonality`).
- [TightBindingHamiltonian.lean](Papers/arxiv_2410_11909/TightBindingHamiltonian.lean): Fermionic CAR operators on `ExteriorAlgebra`, Peierls line integrals, Bloch-Fourier inversion and Parseval identities (`blochTransform_inversion`, `blochTransform_parseval`), Fock/single-particle Hamiltonians (`realSpaceFockHamOn`, `realSpaceSingleHam`, `realSpaceFockHamOn_iota`, `inner_realSpaceSingleHam`), linear and nonlinear Bloch reduction theorems (`linear_kspace_iff`, `nonlinear_kspace_iff`, `nonlinear_kspace_iff_of_connected`), quadratic gauge cancellation, and `blochHamNonlinear_landauOptimal`.
- [LinearGaugeBounds.lean](Papers/arxiv_2410_11909/LinearGaugeBounds.lean): Appendix A–B Bézout, coprime-erasure, and preimage-sublattice arithmetic (`bezout_general_solution_iff`, `bezout_det_coprime`, `bezout_det_coprime_shift`, `bezout_det_coprime_gcdAB`, `linear_congruence_sublattice`, `rat_preimage_sublattice`, `exists_coprime_linear_progression`, `bilinear_gcd_eq_mul`), the main linear-gauge area lower bound and optimal `(A, T)` construction (`linear_gauge_main_lower_bound`, `linear_gauge_optimal_spec`, `real_linear_gauge_lower_bound`), Section 3 `D`-parameterization (`paramMatrixD`, `paramLinear_optimal_and_lower_bound`, `landau_gauge_spec`), and Table 1 crystals (`squareCrystal`, `triangularCrystal`, `honeycombCrystal`, `kagomeCrystal`).
- [NonlinearAndTBG.lean](Papers/arxiv_2410_11909/NonlinearAndTBG.lean): Flux quantization (`sub_entry_transpose_mul_mul`, `flux_quantization_rat_iff`, `flux_quantization_lower_bound`), MUC Stokes circulation (`loopCirculation_eq_doubleIntegral_curl2D`, `muc_loop_flux_eq_mul_det`, `aharonovBohm_single_valued_iff`), optimal nonlinear gauge (`nonlinearOptimalA`, `nonlinearOptimalT`), connected incommensurate crystal (`incommensurateCrystal` with unit-cell displacement `(√2 / 2, √3 / 2)`, `incommensurateCrystal_latFloor_atomPos`, `zRank_incommensurateCrystal_hopSet = 3`, `incommensurateCrystal_no_nonzero_linear_gauge`, `incommensurateCrystal_no_nonzero_flux_linear_gauge`, `incommensurateCrystal_no_landau_gauge`, `incommensurateCrystal_no_invertible_linear_gauge`), moiré-TBG superlattices (`tbgTheta`, `tbg_moire_superlattice_eq`, `det_tbg_moire_superlattice`), Table 2 Hamiltonian sizes (`tbg_table2_sizes_of_not_three_dvd`, `tbg_table2_sizes_of_three_dvd`), Figure 3 benchmarks (`tbg_fig3_benchmark_t_one`, `tbg_fig3_benchmark_magic_angle_t31`), and small-angle `1/θ²` vs `1/θ⁴` asymptotics.
- [ErrataWitnesses.lean](Papers/arxiv_2410_11909/ErrataWitnesses.lean): Concrete witnesses for all seven statement discrepancies documented in [## Formalization Notes](#formalization-notes) below.

### Reusable Library Modules (`PaperLib/NumberTheory/RationalMatrixLattice/`)

- [CoprimeErasure.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/IntegralLattice/RationalMatrixLattice/CoprimeErasure.lean): Coprime divisor erasure (`Nat.coprimePart`, `Int.coprimePart`), linear coprime progressions (`Int.bijOn_emod_sub_mul_of_coprime`, `Int.gcd_mul_one_add_mul_sub_eq_one`, `Int.gcd_mul_one_add_mul_gcdA_sub_eq_one`), determinant coprimality (`Int.gcd_det_mul_add_eq_one`), and bilinear GCD factorizations (`Nat.gcd_mul_left_mul_right`, `Int.gcd_mul_left_mul_right`, `Int.gcd_add_mul_dvd_mul`, `Int.gcd_add_mul_eq_mul_of_modEq`, `Int.gcd_add_mul_eq_mul`).
- [MatrixGcd.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/IntegralLattice/RationalMatrixLattice/MatrixGcd.lean): `2 × 2` symplectic conjugacy (`Matrix.stdSkewTwo`, `Matrix.mul_stdSkewTwo_mul_transpose`), integer/rational matrix GCDs (`Matrix.intGcd`, `Matrix.denLcm`, `Matrix.clearDen`, `Matrix.ratGcd`, `Matrix.primPart`), and integrality characterization `Matrix.mulVec_mem_int_iff_primPart`.
- [PreimageSublattice.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/IntegralLattice/RationalMatrixLattice/PreimageSublattice.lean): `GL₂(ℤ)`/`SL₂(ℤ)` uniqueness (`Matrix.range_mulVec_eq_iff_exists_unimodular`, `Matrix.range_mulVec_eq_and_det_pos_iff`), explicit linear-congruence lattice bases (`Matrix.linearCongruenceBasis`), and rational `2 × 2` preimage lattice bases (`Matrix.ratPreimageBasis`, `Matrix.det_ratPreimageBasis`, `Matrix.range_mulVec_ratPreimageBasis`).

## Paper-to-Lean Theorem Correspondence

| Paper Reference (`arXiv:2410.11909v1`) | Lean Declaration(s) |
| --- | --- |
| Appendix A, Notations 1–2 (`main.tex:305–325`) | `zSpan`, `zRank`, `latFloor`, `latRem`, `intLatFloor`, `intLatRem` |
| Section 2, MUC decomposition (`main.tex:80`) | `mucSet`, `mucFinset`, `mucDecompEquiv`, `card_mucFinset_of_det_pos` |
| Section 2, Connected crystal span (`main.tex:78`) | `TightBindingCrystal`, `hopGraph`, `stdBasis_mem_zSpan_of_connected` |
| Section 2, Bloch-Fourier & BZ (`main.tex:96–100`) | `brillouinZone`, `volume_real_brillouinZone`, `brillouinZone_planeWave_orthogonality`, `blochTransform_inversion`, `blochTransform_parseval` |
| Appendix B, Theorem 8.1 (1) (Linear, `main.tex:407–428`) | `linear_kspace_iff`, `linear_kspace_expectation_of_commensurable`, `linearKPhase_reverse_odd` |
| Appendix B, Theorem 8.1 (2) (Nonlinear, `main.tex:430–453`) | `nonlinear_kspace_iff`, `nonlinear_kspace_iff_of_connected`, `nonlinearKPhase_quad_gauge_cancel_and_sym_unique`, `blochHamNonlinear_landauOptimal`, `nonlinearKPhase_reverse_odd` |
| Appendix B, Lemmas 8.2–8.4 (`lemma:MMT`, `lemma:cx+dy`, `eq:ax+by=cZ`, `main.tex:628–687`) & Appendix A Notation 6 (`main.tex:360–374`) | `symplectic_conj_mat2`, `bezout_general_solution_iff`, `bezout_det_coprime`, `bezout_det_coprime_shift`, `bezout_det_coprime_gcdAB`, `linear_congruence_sublattice` |
| Appendix B, Theorem 8.5 (`theorem:\|T\|=q^2/(q,ad-bc)`, `main.tex:725–755`) | `rat_preimage_sublattice`, `det_ratPreimageBasis_dvd_of_mul_int` |
| Appendix B, Lemmas 8.6–8.8 (`lemma:(a,cx-b)`, `lemma:(ax,by)=...`, `lemma:(a,b,c)=...`, `main.tex:877–963`) | `linear_progression_mod_image`, `exists_coprime_linear_progression`, `gcd_mul_coprime_div`, `bilinear_gcd_dvd_mul`, `bilinear_gcd_eq_mul` |
| Appendix B, Theorem 8.9 (`theorem:main theorem for linear vector potential`, `main.tex:1002–1029`) | `linear_gauge_den_dvd_det`, `linear_gauge_main_lower_bound`, `linear_gauge_optimal_spec`, `real_linear_gauge_exists_rat`, `real_linear_gauge_lower_bound` |
| Section 3, General `D` & Landau bounds | `paramMatrixD_span_equiv`, `paramLinear_optimal_and_lower_bound`, `landau_gauge_spec` |
| Section 3, Table 1 & Figure 2 crystals | `squareCrystal`, `triangularCrystal`, `honeycombCrystal`, `kagomeCrystal`, `honeycomb_landau_threefold_penalty`, `kagome_linear_gauge_twofold_bound` |
| Section 4, Flux quantization & Stokes circulation | `flux_quantization_rat_iff`, `flux_quantization_lower_bound`, `loopCirculation_eq_doubleIntegral_curl2D`, `muc_loop_flux_eq_mul_det`, `aharonovBohm_single_valued_iff` |
| Section 4, Optimal nonlinear & incommensurate | `nonlinearOptimalA`, `nonlinearOptimalT`, `incommensurateCrystal`, `incommensurateCrystal_latFloor_atomPos`, `zRank_incommensurateCrystal_hopSet`, `incommensurateCrystal_no_nonzero_linear_gauge`, `incommensurateCrystal_no_nonzero_flux_linear_gauge`, `incommensurateCrystal_no_landau_gauge`, `incommensurateCrystal_no_invertible_linear_gauge` |
| Section 5, Moiré-TBG, Table 2, Figure 3, scaling | `tbgTheta`, `tbg_moire_superlattice_eq`, `det_tbg_moire_superlattice`, `tbg_table2_sizes_of_not_three_dvd`, `tbg_table2_sizes_of_three_dvd`, `tbg_fig3_benchmark_t_one`, `tbg_fig3_benchmark_magic_angle_t31`, `tendsto_tbgTheta_odd`, `tendsto_tbgNonlinearSize_mul_theta_sq`, `tendsto_tbgLinear_formula_mul_theta_pow_four`, `tendsto_tbgLandau_formula_mul_theta_pow_four` |

## Formalization Notes

Seven minor statement omissions, edge-case degenerations, and display typos identified in Seungwon Jung, *Stop using Landau gauge for Tight-binding Models*, `arXiv:2410.11909v1` (`main.tex`) are documented below, each accompanied by a compiled, machine-checked Lean 4 witness in [ErrataWitnesses.lean](Papers/arxiv_2410_11909/ErrataWitnesses.lean) under `namespace Papers.arxiv_2410_11909`, along with two benign modeling choices in the Hamiltonian formalization. Note in particular that the moiré-TBG superlattice matrix identity (`main.tex:250`) and Table 2 / Figure 3 counts verified cleanly with zero discrepancies.

### Formalization Modeling Choices

- **Generic-amplitude quantification (`∀ amps`) in Bloch-reduction equivalences (`linear_kspace_iff`, `nonlinear_kspace_iff`, `nonlinear_kspace_iff_of_connected`)**: In the converse ("only if") direction of Appendix B Theorem 8.1, the source derivation treats the hopping amplitudes `t_m` symbolically as generic parameters so that distinct hopping channels do not cancel accidentally (e.g., if `t_m = 0`). The formalized bi-implications in [TightBindingHamiltonian.lean](Papers/arxiv_2410_11909/TightBindingHamiltonian.lean) capture this faithfully by universally quantifying `∀ amps : Fin C.N_hop → ℂ` over `C.withAmps amps`, while the direct ("if") directions (`linear_kspace_expectation_of_commensurable` and `nonlinear_kspace_expectation_of_int`) hold for every fixed `C` as stated.
- **Single-particle (`OrbIdx →₀ ℂ`) vs. second-quantized (`FermionFock`) expectation formulation (bridged by `realSpaceFockHamOn_iota`)**: [TightBindingHamiltonian.lean](Papers/arxiv_2410_11909/TightBindingHamiltonian.lean) constructs both the second-quantized fermionic creation/annihilation operators (`fermionCreate`, `fermionAnnihilate` on `FermionFock ι := ExteriorAlgebra ℂ (ι →₀ ℂ)`) and the windowed Fock Hamiltonian `realSpaceFockHamOn`, as well as the untruncated single-particle `ℓ²` Hamiltonian `realSpaceSingleHam` on `OrbIdx C T hT →₀ ℂ`. The momentum-space reduction theorems (`realExpectation` vs. `blochExpectation`) are formulated via single-particle `ℓ²` matrix elements `inner ℂ (toLpState φ) (toLpState (realSpaceSingleHam ... ψ))` and are rigorously bridged back to the Fock-space operator on the one-particle sector by `realSpaceFockHamOn_iota` (`realSpaceFockHamOn C T hT θ W (ExteriorAlgebra.ι ℂ ψ) = ExteriorAlgebra.ι ℂ (realSpaceSingleHam C T hT θ ψ)`), which is used directly in the proof of `inner_realSpaceSingleHam`.

### Item 1 — Missing Imaginary Unit `i` in Nonlinear `H_k` Exponentials (`arXiv:2410.11909v1`)

- **Source location**: `main.tex:210–214`, `main.tex:234–238`, `main.tex:447–451` (`\label{Eq:Hk for nonlinear vector potential}` and its proof in Appendix B).
- **Discrepancy**: In the momentum-space Bloch Hamiltonian `H_k` expressions for the nonlinear vector potential, the exponent terms appear without the imaginary unit `i` (writing real exponentials `exp(...)` where `exp(i ...)` is required, unlike the preceding Section 3 linear-gauge display and the step at `main.tex:622`).
- **Mathematical consequence**: Omitting `i` produces non-unit-modulus real Peierls weights `exp(θ_fwd)` when `θ_fwd ≠ 0` and breaks the conjugate-reversal symmetry `exp(i θ_rev) = star (exp(i θ_fwd))` needed for Hermiticity of `H_k`.
- **Resolution in formalization & witness**:
  - Formalized with `Complex.I` restored in `blochHamFromBasePhase`, `blochHamNonlinear`, `nonlinear_kspace_iff`, and `nonlinearKPhase_reverse_odd` ([TightBindingHamiltonian.lean](Papers/arxiv_2410_11909/TightBindingHamiltonian.lean)).
  - Concrete 2-atom witness (`errataItem1Crystal`, `Φ = 1/2`, `θ_fwd = π/2`): `errata_item1_missing_I_nonunitary_and_nonhermitian` proves `‖Complex.exp (π / 2 : ℂ)‖ ≠ 1` and `Complex.exp (-π / 2 : ℂ) ≠ star (Complex.exp (π / 2 : ℂ))`, while restoring `Complex.I` gives unit modulus `1` and exact conjugation ([ErrataWitnesses.lean](Papers/arxiv_2410_11909/ErrataWitnesses.lean)).

### Item 2 — Non-Diagonal `T` vs. Literal `{r}_{VT}` in the Nonlinear Gauge Function (`arXiv:2410.11909v1`)

- **Source location**: `main.tex:194–195`, `main.tex:433–434`, `main.tex:531–541`.
- **Discrepancy**: The paper writes `{r}_{VT}` (the remainder of `r` with respect to the superlattice matrix `V T`) to represent the intra-MUC coordinate `r - V T i(r)` where `i(r) = ⌊j + V⁻¹ r_n⌋_T = intLatFloor T (latFloor V r)`. While these coincide for every positive diagonal `T = diag(d₀, d₁)`, they differ in general for non-diagonal `T` because the two-step lattice floor `⌊⌊V⁻¹ r⌋⌋_T` need not equal the single-step floor `⌊(V T)⁻¹ r⌋`.
- **Mathematical consequence**: For non-diagonal `T` (including the illustrative `T = !![5, 1; 1, 2]` of Figure 1, `main.tex:86`), literal `gaugeLambdaLiteral` does not reduce at crystal sites to `j + V⁻¹ r_n`, breaking the cancellation in the proof of `\label{theorem:k-space Hamiltonian}` (2).
- **Resolution in formalization & witness**:
  - Formalized the gauge function cleanly via `gaugeLambdaGeneral` (`r - V T i(r)` with `i(r) = intLatFloor T (latFloor V r)`) in `gaugeLambdaGeneral_sitePos` and `nonlinearRealPhase_eq_peierls_plus_gaugeGeneral`, and proved exact agreement with `gaugeLambdaLiteral` for all positive diagonal `T` in `gaugeLambdaLiteral_eq_gaugeLambdaGeneral_of_diagonal` ([TightBindingHamiltonian.lean](Papers/arxiv_2410_11909/TightBindingHamiltonian.lean)).
  - Concrete Figure 1 witness (`T = !![5, 1; 1, 2]`, `V = 1`, `j = ![5, 2] ∈ mucSet T`, `r_n = ![4/5, 1/10]`): `errata_item2_nondiagonal_latFloor_and_latRem` proves `latFloor (V * T) r = ![1, 0] ≠ 0 = intLatFloor T (latFloor V r)` and `V⁻¹ *ᵥ latRem (V * T) r ≠ j + V⁻¹ *ᵥ r_n` ([ErrataWitnesses.lean](Papers/arxiv_2410_11909/ErrataWitnesses.lean)).

### Item 3 — Implicit Non-Singularity (`det A ≠ 0`) and Connectedness Hypotheses (`arXiv:2410.11909v1`)

- **Source location**: `main.tex:119` (Section 3 commensurability rank bound), `main.tex:438, 576–578` (Appendix B `\label{theorem:k-space Hamiltonian}` part 2).
- **Discrepancy**:
  - **(3a)** Section 3 (`main.tex:119`) deduces `rank(S_hop) ≤ 2` from the linear commensurability condition `Tᵀ Aᵀ R ∈ ℤ²` (`∀ R ∈ S_hop`) without explicitly stating `det A ≠ 0` (the section deals with nonzero flux `Φ ≠ 0`, though Landau-like matrices can still be singular even when `Φ ≠ 0`).
  - **(3b)** As a standalone statement in Appendix B (`main.tex:438, 576–578`), part (2) of `\label{theorem:k-space Hamiltonian}` derives `Tᵀ A T ∈ ℤ^{2×2}` from the momentum-space reduction without restating the Section 2 crystal connectedness condition (`span_ℤ {Δ_m} = ℤ²`, `main.tex:78`).
- **Resolution in formalization & witness**:
  - **(3a)** Explicitly assumes `A.det ≠ 0` and `T.det ≠ 0` in `zRank_le_two_of_linear_commensurable` ([LinearGaugeBounds.lean](Papers/arxiv_2410_11909/LinearGaugeBounds.lean)); `errata_item3a_singular_linear_commensurable_rank_three` constructs singular Landau `A = !![0, 0; 1, 0]` (`Φ = 1`) and `T = I₂` satisfying `Tᵀ Aᵀ R ∈ ℤ²` on `S = {![1, 0], ![0, 1], ![√2, 0]}` with `zRank S = 3`.
  - **(3b)** Explicitly hypothesizes `ℤ² ⊆ span_ℤ {Δ_m}` in `nonlinear_kspace_iff` and derives it from `C.hopGraph.Connected` via `stdBasis_mem_zSpan_of_connected` in `nonlinear_kspace_iff_of_connected` ([TightBindingHamiltonian.lean](Papers/arxiv_2410_11909/TightBindingHamiltonian.lean)); `errata_item3b_intracell_nonlinear_commensurable_without_int_TAT` exhibits `disconnectedIntraCellCrystal` (`Δ_m = 0`, `hopSet` spanning `ℤ²`) where all MUC floor shifts vanish even for `A = !![0, 0; 1/2, 0]` (`Tᵀ A T ∉ ℤ^{2×2}`).

### Item 4 — Rank-1 Unsigned Column GCD Sign Loss and `SL₂(ℤ)` Positive Orientation (`arXiv:2410.11909v1`)

- **Source location**: `main.tex:676, 686, 740, 754, 766`.
- **Discrepancy**:
  - **(4a)** In the rank-1 (`det Q = 0`) case of finding a lattice basis for `{v ∈ ℤ² | Q v ∈ ℤ²}` (`main.tex:740, 766`), replacing each column by its nonnegative scalar GCD `c_j = gcd(Q̃₀ⱼ, Q̃₁ⱼ)` forgets relative signs between the two columns of `Q̃`.
  - **(4b)** Lattice-spanning equality `T(ℤ²) = T₀(ℤ²)` (`main.tex:686, 754`) determines `T` only up to right multiplication by `GL₂(ℤ)` (`|det M| = 1`); restricting to `SL₂(ℤ)` (`det M = 1`) requires positive determinant orientation `0 < det T` (and `0 < c` in `linearCongruenceBasis`).
- **Resolution in formalization & witness**:
  - **(4a)** Formalized using signed row extraction `Matrix.rankOneRowPrimitive` and `Matrix.ratPreimageBasis` ([PreimageSublattice.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/IntegralLattice/RationalMatrixLattice/PreimageSublattice.lean)) and `rat_preimage_sublattice` ([LinearGaugeBounds.lean](Papers/arxiv_2410_11909/LinearGaugeBounds.lean)); `errata_item4a_rank_one_unsigned_colGcd_mismatch` shows unsigned GCDs on `Q = !![1/3, -1/3; 0, 0]` miss `v = ![1, 1]` despite `Q v = 0 ∈ ℤ²`.
  - **(4b)** Formalized via `Matrix.range_mulVec_eq_and_det_pos_iff` with explicit `0 < T.det`; `errata_item4b_unimodular_orientation_sign` exhibits `T = !![-1, 0; 0, 1]` spanning `ℤ²` with no `M ∈ SL₂(ℤ)` satisfying `T = I₂ M` and negative determinant on `linearCongruenceBasis 1 0 (-2)`.

### Item 5 — Boundary Positivity and Solution-Set Completeness in `\label{lemma:(a,cx-b)}` (`arXiv:2410.11909v1`)

- **Source location**: `main.tex:877–890`.
- **Discrepancy**: The lemma omits explicit nonzero/positivity sign constraints (`0 < a`, or `a ≠ 0` when searching only for an integer `x`) and phrases the Bézout construction `x = 1 + b u` (where `u` satisfies `c u + coprimePart(c, a) v = 1`) as capturing all solutions (`main.tex:889`), whereas it exhibits *one* solution (or residue class).
- **Resolution in formalization & witness**:
  - Formalized constructively with explicit sign hypotheses in `Int.gcd_mul_one_add_mul_sub_eq_one` / `Int.gcd_mul_one_add_mul_gcdA_sub_eq_one` ([CoprimeErasure.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/IntegralLattice/RationalMatrixLattice/CoprimeErasure.lean)), `linear_progression_mod_image` (`0 < a`, `gcd(a, c) = 1`), and `exists_coprime_linear_progression` (`a ≠ 0`, `gcd(b, c) = 1`) ([LinearGaugeBounds.lean](Papers/arxiv_2410_11909/LinearGaugeBounds.lean)).
  - `errata_item5a_zero_and_neg_modulus` witnesses `a = -1` (`Finset.Ico 0 (-1) = ∅`) and `a = 0, b = 3, c = 2` (`Int.gcd 0 (2 (1 + 3 u) - 3) = 5`); `errata_item5b_coprime_progression_incompleteness` witnesses `(a, b, c) = (5, 1, 2)` where `x = 0` satisfies `Int.gcd 5 (2 * 0 - 1) = 1` yet `1 + 1 * u ≠ 0` for every Bézout coefficient `u`.

### Item 6 — Coprimality Hypothesis and Completeness in `\label{lemma:(a,b,c)=(x,y)=1=>(ax+by,cy)|ac and max is ac}` (`arXiv:2410.11909v1`)

- **Source location**: `main.tex:944–963`.
- **Discrepancy**:
  - **(6a)** In establishing achievement of the maximum `|ac|` (`main.tex:960`), the text states `gcd(k, b, c) = 1` rather than `gcd(k, c) = 1` (along with positivity `0 < a`, `0 < c`, `k ≠ 0`). When `gcd(k, b, c) = 1` holds only via `b`, `gcd(k, c)` can exceed `1` and keep `gcd(ax + by, cy) < |ac|`.
  - **(6b)** The construction `y = a k`, `x = c (1 + b k u) - b k` furnishes a witness achieving `|ac|` rather than all pairs `(x, y)` attaining `|ac|`.
- **Resolution in formalization & witness**:
  - Formalized cleanly with exact hypotheses (`0 < a`, `0 < c`, `k ≠ 0`, `Int.gcd a (Int.gcd b c) = 1`, `Int.gcd k c = 1`) in `Int.gcd_add_mul_eq_mul_of_modEq` / `Int.gcd_add_mul_eq_mul` ([CoprimeErasure.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/IntegralLattice/RationalMatrixLattice/CoprimeErasure.lean)) and `bilinear_gcd_eq_mul` ([LinearGaugeBounds.lean](Papers/arxiv_2410_11909/LinearGaugeBounds.lean)).
  - `errata_item6a_weaker_gcd_k_b_c_fails` shows at `(a, b, c, k) = (2, 1, 2, 2)` (`gcd(k, b, c) = 1`, `y = 4`) that `Int.gcd (2x + 4) 8 = 2 < 4` for all `x` coprime to `4`; `errata_item6b_bilinear_gcd_incompleteness` shows `(a, b, c, x, y) = (5, 1, 2, 1, 5)` attains `10 = |ac|` while failing `x = c (1 + b k u) - b k` for every Bézout `u`.

### Item 7 — Explicit `(A, T)` Formula Degeneration at `D = 0` (`arXiv:2410.11909v1`)

- **Source location**: `main.tex:1016–1028`.
- **Discrepancy**: Part (2) of `\label{theorem:main theorem for linear vector potential}` writes the optimal `(A, T)` formulas in terms of `D̃₁₁` and `δ` assuming `D` is nondegenerate (from the Section 3 `rank(S_hop) = 2` parameterization), without explicitly stating `det D ≠ 0` in the theorem box (`D 0 1 = 0` alone permits `D = 0`).
- **Resolution in formalization & witness**:
  - Explicitly assumes `hD_det : D.det ≠ 0` alongside `hD01 : D 0 1 = 0` in `linear_gauge_optimal_spec` ([LinearGaugeBounds.lean](Papers/arxiv_2410_11909/LinearGaugeBounds.lean)).
  - `errata_item7_zero_matrixD_formula_degenerate` verifies that at `D = 0` and `Φ = 1`, the explicit formulas evaluate to `δ = 0`, `A = 0` (violating `A 1 0 - A 0 1 = Φ`), and `T.det = 0` ([ErrataWitnesses.lean](Papers/arxiv_2410_11909/ErrataWitnesses.lean)).
