# Tolerant Testing of Stabilizer States with a Polynomial Gap via a Generalized Uncertainty Relation (`arXiv:2410.21811`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of:

> Zongbo Bao, Philippe van Dordrecht, Jonas Helsen,
> *"Tolerant testing of stabilizer states with a polynomial gap via a generalized uncertainty relation"*,
> `arXiv:2410.21811` (2025).

Every definition, fact, proposition, lemma, corollary, and theorem in `main.tex`—including the Lovász theta SDP duality and graph-product properties, symplectic graph theta evaluation, generalized Weyl uncertainty relation, Darboux symplectic decomposition, Leung et al. isotropic covers, stabilizer fidelity upper/lower bounds and `|0⟩`-padding invariance, entropic Balog–Szemerédi–Gowers and entropic Polynomial Freiman–Ruzsa (PFR) on finite elementary abelian `2`-groups, Appendix A nearly linear subset extraction, Appendix B Lagrangian fidelity proof, Appendix C modified BSG, Theorem 19, Corollary 21, Theorem 22, Lemma 23, and Theorem 1—is proved unconditionally from first principles inside `namespace Papers.arxiv_2410_21811`.

## Source & Attribution

- **Title**: *Tolerant testing of stabilizer states with a polynomial gap via a generalized uncertainty relation*
- **Author(s)**: Zongbo Bao, Philippe van Dordrecht, Jonas Helsen
- **Copyright**: Copyright © 2024 Zongbo Bao, Philippe van Dordrecht, Jonas Helsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.21811 (`arXiv:2410.21811v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_21811.lean` | Thin umbrella re-exporting all 11 submodules |
| `Papers/arxiv_2410_21811/LovaszTheta.lean` | Lovász theta SDP `ϑ(Γ)`, strong duality, monotonicity, disjoint-union additivity, strong-product multiplicativity |
| `Papers/arxiv_2410_21811/SymplecticGraph.lean` | Phase space `𝔽₂^{2n}`, symplectic form `[x, y]`, symplectic graph `Sp(2k, 2)`, and `ϑ(Sp(2k, 2)ᶜ) = 2^k - 1` |
| `Papers/arxiv_2410_21811/WeylOperators.lean` | `n`-qubit Weyl operators `W_x`, characteristic & Weyl distributions `p_ψ`, `q_ψ`, Corollary 4.11 coset shift inequality, isotropic/Lagrangian subspaces, stabilizer states & fidelity `F_S` |
| `Papers/arxiv_2410_21811/SymplecticSubspaces.lean` | Lagrangian extensions, canonical symplectic decompositions `V ≃ₗ 𝔽₂^{2k} × 𝔽₂^m`, and `2^k + 1` isotropic covers via `GF(2^k)` spreads (Leung et al. 2012, Lemma 12) |
| `Papers/arxiv_2410_21811/StabilizerFidelity.lean` | Density-matrix characterization of stabilizer states, fidelity upper bound `F_S(|ψ⟩) ≤ γ^{1/6}`, lower bound `F_S(|ψ⟩) ≥ ∑_{x ∈ L} p_ψ(x)` (Appendix B), and `|0⟩`-padding invariance |
| `Papers/arxiv_2410_21811/EntropicRuzsa.lean` | Entropic Ruzsa distance `d[X; Y]`, triangle/submodularity inequalities, fibring identity, entropic BSG, and `τ`-minimizer existence (reusing `CslibFrontier.Probability.*`) |
| `Papers/arxiv_2410_21811/PFR.lean` | Unconditional entropic Polynomial Freiman–Ruzsa theorem on finite elementary abelian `2`-groups (`d[X; U_H] + d[Y; U_H] ≤ 10 d[X; Y]`) |
| `Papers/arxiv_2410_21811/UncertaintyRelation.lean` | Anti-commutation graphs `Γ_A`, `Γ_V`, Hamiltonian norms `Ψ₀(A)`, `Ψ(Γ)`, Hastings–O'Donnell SDP bound `Ψ(Γ) ≤ ϑ(Γ)`, generalized uncertainty relation, and subspace bound `ϑ(Γ_V) ≤ |V| / 2^k` |
| `Papers/arxiv_2410_21811/NearlyLinearSubset.lean` | Product-Bernoulli Hoeffding tail bounds and Appendix A nearly linear subset extraction (`thm:refined-Theorem4.5`) |
| `Papers/arxiv_2410_21811/AdditiveComb.lean` | Appendix C modified Balog–Szemerédi–Gowers theorem and Theorem 19 (`thm:tol_test_main`) |
| `Papers/arxiv_2410_21811/TolerantTesting.lean` | Corollary 21, Theorem 22 (`fidelitysandwich`), Lemma 23 (`chernoffhoeffding`), Bell difference sampling `p_accept`, Theorem 1 (`theoremone`), and concrete non-vacuity witnesses |

## Paper-to-Lean Mapping

All Lean declarations below live in `namespace Papers.arxiv_2410_21811`.

| Paper Item (`main.tex`) | Lean Declaration | Module | Status |
| :--- | :--- | :--- | :--- |
| Theorem 1 (`theoremone`, `main.tex:337-343, 768-813`) | `theorem_one` | `TolerantTesting.lean` | Verified |
| Definition: Disjoint union `Γ₁ ⊔ Γ₂` (`main.tex:365-368`) | `disjointUnionGraph` | `LovaszTheta.lean` | Verified |
| Definition: Strong product `Γ₁ boxtimes Γ₂` (`main.tex:370-381`) | `SimpleGraph.strongProd` (Mathlib) | `LovaszTheta.lean` | Verified |
| Definition: Lovász theta `ϑ(Γ)` (`main.tex:385-399`) | `lovaszThetaSDP`, `IsLovaszFeasible` | `LovaszTheta.lean` | Verified |
| Fact: `ϑ(Γ₁ boxtimes Γ₂) = ϑ(Γ₁) ϑ(Γ₂)` (`fact:theta-product`, `main.tex:403-408`) | `lovaszThetaSDP_strongProd` | `LovaszTheta.lean` | Verified |
| Fact: `ϑ(Γ₁ ⊔ Γ₂) = ϑ(Γ₁) + ϑ(Γ₂)` (`fact:theta-sum`, `main.tex:410-415`) | `lovaszThetaSDP_disjointUnion` | `LovaszTheta.lean` | Verified |
| Fact: `Γ₁ ⊆ Γ₂ → ϑ(Γ₁) ≥ ϑ(Γ₂)` (`fact:theta-mono`, `main.tex:417-422`) | `lovaszThetaSDP_anti_of_le` | `LovaszTheta.lean` | Verified |
| Definition: Weyl operator `W_x` (`main.tex:427-432`) | `weylMatrix`, `weylAction` | `WeylOperators.lean` | Verified |
| Definition: Symplectic inner product `[x, y]` (`main.tex:436-441`) | `sympInner` | `SymplecticGraph.lean` | Verified |
| Proposition: `W_x W_y = (-1)^{[x, y]} W_y W_x` (`main.tex:443-447`) | `weylMatrix_mul_comm_symplectic` | `WeylOperators.lean` | Verified |
| Definition: Isotropic & Lagrangian subspaces (`main.tex:448-450`) | `IsIsotropic`, `IsLagrangian` | `WeylOperators.lean` | Verified |
| Proposition: `F_S(|ψ⟩) ≥ ∑_{x ∈ L} p_ψ(x)` (`prop:main-lowerbound`, `main.tex:452-461`, App. B `1084-1118`) | `stabilizerFidelity_ge_sum_lagrangian` | `StabilizerFidelity.lean` | Verified |
| Definition: Characteristic & Weyl distributions `p_ψ`, `q_ψ` (`main.tex:471-480`) | `charDist`, `weylDist`, `weylExpect` | `WeylOperators.lean` | Verified |
| Proposition: Properties of `p_ψ` (`prop:property-ppsi`, `main.tex:482-490`) | `sum_charDist_eq_one`, `charDist_le_inv_two_pow`, `weylExpect_le_charExpect`, `charExpect_sq_le_weylExpect` | `WeylOperators.lean` | Verified |
| Equation (`paccept`, `main.tex:501`) | `bellAcceptProb`, `bellAcceptProb_eq` | `TolerantTesting.lean` | Verified |
| Fact: `F_S(|ψ⟩) ≤ γ^{1/6}` (`fact:main-upperbound`, `main.tex:504-512`) | `stabilizerFidelity_le_weylExpect_rpow` | `StabilizerFidelity.lean` | Verified |
| Fact: Anti-commuting uncertainty relation (`fact:ur0`, `main.tex:520-525`) | `anticommuting_uncertainty_relation` | `UncertaintyRelation.lean` | Verified |
| Definition: Anti-commutation graph `Γ_A` and `Ψ₀(A)` (`main.tex:526-541`) | `anticommGraph`, `weylHamiltonianOp`, `psi0` | `UncertaintyRelation.lean` | Verified |
| Lemma: `∑_i Tr(ψ A_i)² ≤ Ψ₀(A)` (`lemma:ur-obversation`, `main.tex:543-573`) | `sum_weylExp_sq_le_psi0` | `UncertaintyRelation.lean` | Verified |
| Definition: `Ψ(Γ)` (Hastings–O'Donnell Def. 4.6, `main.tex:577-588`) | `AnticommRep`, `repHamiltonianOp`, `psi`, `psi0_le_psi` | `UncertaintyRelation.lean` | Verified |
| Proposition: `Ψ(Γ) ≤ ϑ(Γ)` (`prop:HOprop`, `main.tex:591-595`) | `psi_le_lovaszThetaSDP` | `UncertaintyRelation.lean` | Verified |
| Lemma: Generalized uncertainty relation (`lem:gen_unc`, `main.tex:599-614`) | `generalized_uncertainty_relation` | `UncertaintyRelation.lean` | Verified |
| Theorem: Dense subspace `V ≤ 𝔽₂^{2n}` (`thm:tol_test_main`, `main.tex:619-631, 1003-1083`) | `tol_test_main`, `tol_test_main_explicit` | `AdditiveComb.lean` | Verified |
| Symplectic decomposition `V ≃ₗ 𝔽₂^{2k} × 𝔽₂^m` (`main.tex:635-638`) | `exists_symplectic_decomp` | `SymplecticSubspaces.lean` | Verified |
| Symplectic graph `ϑ(Sp(2k, 2)ᶜ) = 2^k - 1` (`main.tex:679-680`) | `symplecticGraph`, `lovaszThetaSDP_compl_symplecticGraph` | `SymplecticGraph.lean` | Verified |
| Lemma: `∑_{x ∈ V} Tr(ψ W_x)² ≤ ϑ(Γ_V) ≤ |V| / 2^k = 2^{k+m}` (`lemma:ur-final`, `main.tex:641-685`) | `subspace_uncertainty_bound`, `lovaszThetaSDP_subspaceAnticommGraph_le` | `UncertaintyRelation.lean` | Verified |
| Isotropic cover by `2^k + 1` subspaces (`main.tex:710-712`) | `exists_isotropic_cover` | `SymplecticSubspaces.lean` | Verified |
| Corollary: Heavy isotropic subspace `V₀ ≤ V` (`coroll:main-lowerbound`, `main.tex:692-721`) | `isotropic_subspace_mass_lower_bound` | `TolerantTesting.lean` | Verified |
| Lagrangian extension & `|0⟩`-padding invariance (`main.tex:722, 733, 748`) | `exists_lagrangian_of_isotropic`, `padZeroStates`, `stabilizerFidelity_padZeroStates`, `weylExpect_padZeroStates` | `SymplecticSubspaces.lean`, `StabilizerFidelity.lean` | Verified |
| Theorem: Stabilizer fidelity sandwich (`fidelitysandwich`, `main.tex:723-762`) | `fidelity_sandwich`, `fidelity_sandwich_explicit` | `TolerantTesting.lean` | Verified |
| Lemma: Chernoff–Hoeffding (`chernoffhoeffding`, `main.tex:764-767`) | `chernoff_hoeffding` | `TolerantTesting.lean` | Verified |
| Theorem: Refined nearly linear subset (`thm:refined-Theorem4.5`, App. A `main.tex:828-1001`) | `exists_nearly_linear_subset`, `exists_nearly_linear_subset_explicit` | `NearlyLinearSubset.lean` | Verified |
| Theorem: Modified BSG (`main.tex:1011-1019, 1031`, App. C `1120-1183`) | `modified_bsg`, `modified_bsg_gamma_div_six` | `AdditiveComb.lean` | Verified |
| External tool: Entropic PFR (used to prove `thm:tol_test_main` unconditionally) | `entropic_pfr`, `entropic_bsg` | `PFR.lean`, `EntropicRuzsa.lean` | Verified |
| External tool: Coset-to-subspace shift (Arunachalam–Dutt Cor. 4.11, `main.tex:1051-1054`) | `sum_charDist_coset_le_subspace` | `WeylOperators.lean` | Verified |

## Formalization Notes

1. **Appendix C doubling constant (`main.tex:1175-1176`, `arXiv:2410.21811`)**: In the dependent-random-choice calculation of Appendix C, line 1175 states `|S' + S'| (|B|/2) ((ε²/16) |S|)² ≤ |S|⁴` with `|B| ≥ (ε / √2) |S|`. Expanding the coefficient `(1/2)(1/√2)(1/16)²` yields `1 / (512 √2)` rather than `1 / (2 √2)` (the factor `(1/16)² = 1/256` was omitted between lines 1175 and 1176), giving `|S' + S'| / |S'| ≤ 2048 ε⁻⁶` rather than `8 ε⁻⁶`. Our formalization proves the exact Appendix C proof with the restored constant `2048 ε⁻⁶` (`modified_bsg`) and records the arithmetic identity in `bsg_appendix_c_factor_witness`. Crucially, at `ε = γ / 6` (`main.tex:1031`), `2048 · 6⁶ = 95,551,488 ≤ 36⁶ = 2,176,782,336`, so the downstream bound `|S' + S'| / |S'| ≤ (36 / γ)⁶` still holds verbatim (`modified_bsg_gamma_div_six`).
2. **Sample-complexity constant in the proof of Theorem 1 (`main.tex:812`, `arXiv:2410.21811`)**: Line 812 sets `m ≥ 72 log(3) / ε₁¹²` to ensure `2 exp(-ε₁¹² m / 72) < 1/3`; at equality `2 exp(-log 3) = 2/3` rather than `1/3` (witnessed by `theorem_one_log_factor_witness`). Taking `m > 72 log(6) / ε₁¹²` makes the failure probability strictly less than `1/3` and preserves the asymptotic `O(ε₁⁻¹²)` bound of Theorem 1 (`theorem_one`) verbatim.
3. **Proof of Theorem 19 (`thm:tol_test_main`, `main.tex:1034-1076`, `arXiv:2410.21811`)**: Lines 1042, 1063, and 1066 write `(2K)⁻⁸` while lines 1044, 1048, and 1073 use `(2K)⁻⁹` (the `(2K)⁻⁹` exponent is what produces `γ⁵⁵` and `γ⁵⁷`). Rather than formalizing Liao's `(2K)⁹` constant refinement of combinatorial PFR, our formalization proves the Gowers–Green–Manners–Tao entropic PFR theorem unconditionally on finite elementary abelian `2`-groups (`entropic_pfr`: `d[X; U_H] + d[Y; U_H] ≤ 10 d[X; Y]`) and chains `exists_nearly_linear_subset_explicit`, `entropic_bsg`, `entropic_pfr`, and `sum_charDist_coset_le_subspace` directly. This yields the stronger intermediate exponents `γ³²` and `γ³³`, which immediately imply the verbatim `γ⁵⁵` and `γ⁵⁷` bounds of `thm:tol_test_main` for all `γ ∈ [0, 1]` on standard Lean axioms.

## Upstream Declarations Reused

- **`CslibFrontier`**: `CslibFrontier.Probability.Entropy`, `CslibFrontier.Probability.Conditioning`, `CslibFrontier.Probability.MutualInformation`, `CslibFrontier.Probability.PMF.{Bind,Map,ToReal}` (`Cslib.Probability.PMF.{entropy, conditionalEntropy, conditionalSnd, mutualInfo, condMutualInfo, surprisal, uniformOfFintype, ...}`).
- **`Mathlib`**: `SimpleGraph.strongProd`, `Matrix.PosSemidef` / `Matrix.IsHermitian.spectral_theorem`, `EuclideanSpace`, `ZMod 2`, `GaloisField`, `Submodule`, `PMF`, `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`, `ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`.

## Non-Vacuity Witnesses

- `basisZeroState_one_witness`: 1-qubit stabilizer state `|0⟩` with `‖ψ‖ = 1`, `IsStabilizerState ψ`, `weylExpect ψ = 1`, `stabilizerFidelity ψ = 1`, and `bellAcceptProb ψ = 1`.
- `magicTState_witness`: 1-qubit non-stabilizer magic state `|T⟩ = (1/√2)|0⟩ + ((1 + i)/2)|1⟩` with `‖|T⟩‖ = 1`, `weylExpect |T⟩ = 5/8`, `stabilizerFidelity |T⟩ < 1`, `¬ IsStabilizerState |T⟩`, and `bellAcceptProb |T⟩ = 13/16`.
- `tol_test_main_joint_witness`: joint satisfiability of all hypotheses of `exists_nearly_linear_subset_explicit` and `tol_test_main_explicit` at `n = 21`, `ψ = basisZeroState 21`, `γ = 1`.
