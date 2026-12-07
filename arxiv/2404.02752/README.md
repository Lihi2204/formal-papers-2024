# arXiv:2404.02752 — Non-Abelian Extensions of Relative Rota–Baxter Lie Algebras and Wells Type Exact Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qinxiu Sun and Qianwen Zhu, *Non-abelian extensions of relative Rota-Baxter Lie algebras and Wells type exact sequences* (`arXiv:2404.02752v1`, `Ws.tex`). All definitions, intermediate lemmas, propositions, theorems, and corollaries of the compiled source (including the cited external results Proposition 3.1 of Sun–Li `[131]` and the abelian-extension classification of Jiang–Sheng `[35]`) are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

## Formalization Notes

All references below refer to the compiled LaTeX source `Ws.tex` of Qinxiu Sun and Qianwen Zhu, *Non-abelian extensions of relative Rota-Baxter Lie algebras and Wells type exact sequences* (`arXiv:2404.02752v1`, dated `2024-04-03`). Under the paper's standing assumption (`Ws.tex:271-272`, all spaces and algebras over an arbitrary field $k$), the six mathematical discrepancies below arise in the stated definitions and theorems. Each item is amended in the Lean formalization and witnessed by compiling counterexamples over genuine fields (`ℚ` and `ZMod 2`) in [`ErrataWitnesses.lean`](Papers/arxiv_2404_02752/ErrataWitnesses.lean).

### 1. Degree-`2` coboundary formulas for `(\delta f)_M` and `\partial \theta` (`Ws.tex:467-472`)

- **Compiled source**: In the explicit expansion of `\mathcal{D_R}(f, \theta)` on `2`-cochains `(f_B, f_M, \theta)`, `Ws.tex:467-468` writes
  $$(\delta f)_M(x,y,v) = -f_M([x,y]_A,v) + \mu(v)f_B(x,y) + \rho_M(x)f_M(y,v) - \rho_M(y)f_M(x,v) - f_M(x,\rho_V(y)v) + f_M(y,\rho_V(x)v),$$
  and `Ws.tex:471` writes `-\theta(\rho_B(Tv_1)v_2 - \rho_B(Tv_2)v_1)` in `(\partial\theta + h_T f)(v_1, v_2)`.
- **Note**:
  1. Evaluating the general `n`-cochain formula `Ws.tex:401-403` at `n = 2` gives `(-1)^{1+1}(-\,f_M(x_2, \rho(x_1)v)) + (-1)^{2+1}(-\,f_M(x_1, \rho(x_2)v)) = +\,f_M(x, \rho(y)v) - f_M(y, \rho(x)v)` (matching `d² = 0` on `1`-coboundaries), opposite in sign on the last two terms to `Ws.tex:468`.
  2. In `Ws.tex:471`, `\rho_B` acts on `B`, whereas `v_1, v_2 \in V` require the `A`-action `\rho` on `V` (and `Ws.tex:468` writes `\rho_V` for `\rho`).
- **Formalization**: The cohomology complex and low-degree differential (`deltaM_one_apply`, `partialOp_one_apply`, `d12`, `IsTwoCocycle`) use `+ f_M(x, \rho(y)v) - f_M(y, \rho(x)v)` and `-\theta(\rho(Tv_1)v_2 - \rho(Tv_2)v_1)`.
- **Counterexamples**: [`erratum1_deltaM_sign_witness`](Papers/arxiv_2404_02752/ErrataWitnesses.lean) constructs over `ℚ` a coboundary `f = d12 rep φ` satisfying `IsTwoCocycle rep f` and `d rep 2 _ = 0` for which the flipped-sign expression in `Ws.tex:468` is nonzero; [`erratum1_partialOp_typo_witness`](Papers/arxiv_2404_02752/ErrataWitnesses.lean) exhibits over `ℚ` a cochain `(0, 0, id)` annihilated when `\rho_B` replaces `\rho` in `Ws.tex:471` while failing `IsTwoCocycle`.

### 2. Missing conditions in non-abelian `2`-cocycles (Definition 3.1, equations `(L1)`–`(L9)`, `Ws.tex:494-518`, and Proposition 3.4, `Ws.tex:569-576`)

- **Compiled source**: Definition 3.1 (`Ws.tex:494-518`) defines a non-abelian `2`-cocycle solely by equations `(L1)`–`(L9)`, and Proposition 3.4 (`Ws.tex:569-576`) states that `(A \oplus B, [\cdot,\cdot]_\omega, V \oplus M, \rho_\varpi, T_\chi)` is a relative Rota–Baxter Lie algebra if and only if `(L1)`–`(L9)` hold.
- **Note**:
  1. Over a field of characteristic `2`, skew-symmetry `(L1)` (`\omega(x, y) + \omega(y, x) = 0`) does not imply alternation `\omega(x, x) = 0`, so `[(x, 0), (x, 0)]_\omega` need not vanish.
  2. Equations `(L1)`–`(L9)` do not constrain `\rho_B(x)` to be a derivation of `B` (`\rho_B(x)[a,b]_B = [\rho_B(x)a, b]_B + [a, \rho_B(x)b]_B`), which is needed for the Jacobi identity on `(x, a, b) \in A \times B \times B` in `A \oplus B`.
  3. Equations `(L1)`–`(L9)` do not constrain `\mu(v)` to be a `1`-cocycle in `\mathcal{Z}^1(B, M)` (`\mu(v)[a,b]_B = \nu_M(a)(\mu(v)b) - \nu_M(b)(\mu(v)a)`), which is needed for the Lie-module identity on `(a, b, v) \in B \times B \times V`.
- **Formalization**: `IsNonAbelianTwoCocycle` and `NonAbelianTwoCocycle` in [`NonAbelianCocycle.lean`](Papers/arxiv_2404_02752/NonAbelianCocycle.lean) include `∀ x, ω x x = 0`, `∀ x a b, ρB x ⁅a, b⁆ = ⁅ρB x a, b⁆ + ⁅a, ρB x b⁆`, and `∀ v a b, μ v ⁅a, b⁆ = ⁅a, μ v b⁆ - ⁅b, μ v a⁆`, under which Proposition 3.4 (`twisted_isRelRotaBaxter_iff`) holds unconditionally.
- **Counterexamples**: [`erratum2a_char2_omega_witness`](Papers/arxiv_2404_02752/ErrataWitnesses.lean) (over the field `ZMod 2`, `erratum2a_field_zmod2`), [`erratum2b_rhoB_not_der_witness`](Papers/arxiv_2404_02752/ErrataWitnesses.lean) (over `ℚ` with `B = upperTriangular ℚ (Fin 2)`), and [`erratum2c_mu_not_cocycle_witness`](Papers/arxiv_2404_02752/ErrataWitnesses.lean) (over `ℚ` with `B = upperTriangular ℚ (Fin 2)`) each satisfy `(L1)`–`(L9)` while violating one of the three missing conditions and failing the relative Rota–Baxter Lie algebra axioms on `RawTwistedAlg`/`RawTwistedMod`.

### 3. Abelian-target decomposition of `\mathcal{H}^2_{nab}(\mathcal{A}, \mathcal{B})` and `\mathrm{Ext}_{nab}(\mathcal{A}, \mathcal{B})` (Remark 3.3, `Ws.tex:550-558`, and Theorem 3.11 `[35]`, `Ws.tex:819-824`)

- **Compiled source**: Remark 3.3 (`Ws.tex:557`) writes `\mathcal{H}_{nab}^2(\mathcal{A}, \mathcal{B}) = \mathcal{H}^2(\mathcal{A}, \mathcal{B})` when `\mathcal{B}` is abelian, and Theorem 3.11 (`[35]`, `Ws.tex:819-824`) states that abelian extensions of `\mathcal{A}` by `\mathcal{B}` are classified by `\mathcal{H}^2(\mathcal{A}, \mathcal{B})`.
- **Note**: A general non-abelian `2`-cocycle (or abelian extension of `\mathcal{A}` by `\mathcal{B}`) carries its own representation `(\rho_B, \rho_M, \mu)` as part of its data rather than referencing a single fixed representation. Thus `\mathcal{H}^2_{nab}(\mathcal{A}, \mathcal{B})` and `\mathrm{Ext}_{nab}(\mathcal{A}, \mathcal{B})` classify as a disjoint union `\Sigma_{rep} \mathcal{H}^2(\mathcal{A}, \mathcal{B}_{rep})` over all representations `rep : Rep T S`, rather than matching `\mathcal{H}^2(\mathcal{A}, \mathcal{B})` for a single representation.
- **Formalization**: [`nonAbelianSecondCohomologyEquivSigma`](Papers/arxiv_2404_02752/NonAbelianCocycle.lean) and [`extAbEquivSigma`](Papers/arxiv_2404_02752/NonAbelianExtension.lean) establish the bijections with `Σ rep : Rep T S, secondCohomology rep`, while [`extAbWithRepEquivSecondCohomology`](Papers/arxiv_2404_02752/NonAbelianExtension.lean) establishes the fixed-representation fiber equivalence `{ q : ExtNab T S // extNabRep q = rep } ≃ secondCohomology rep`.
- **Counterexample**: [`erratum3_abelian_sigma_witness`](Papers/arxiv_2404_02752/ErrataWitnesses.lean) constructs over `ℚ` (`A = V = B = M = ℚ`, `T = S = 0`) two cocycles `c₁, c₂` with distinct representations `rep₁ ≠ rep₂`, proving their classes in `NonAbelianSecondCohomology T S` and `ExtNab T S` lie in distinct `Rep` fibers and that `[c₂]` does not come from `secondCohomology rep₁`.

### 4. Preservation conditions for `\mathrm{Aut}_{\mathcal{B}}(\mathcal{E})` (`Ws.tex:843-846`) and `\mathrm{Der}_{\mathcal{B}}(\mathcal{E})` (`Ws.tex:1404-1405`)

- **Compiled source**: `Ws.tex:843-846` defines `\mathrm{Aut}_{\mathcal{B}}(\mathcal{E})` by forward invariance `\gamma_1(B) \subseteq B` and `\gamma_2(M) \subseteq M`, while `Ws.tex:1404-1405` defines `\mathrm{Der}_{\mathcal{B}}(\mathcal{E})` with `d_{\hat{A}}(B) \subseteq B` and `d_{\hat{V}}(M) = M`.
- **Note**:
  1. For infinite-dimensional spaces over a field, an automorphism `\gamma = (\gamma_1, \gamma_2)` of `\mathcal{E}` can map `B` or `M` strictly into itself (`\gamma_2(M) \subsetneq M`), so `\gamma|_M` is not bijective (failing `\gamma|_{\mathcal{B}} \in \mathrm{Aut}(\mathcal{B})` in Proposition 4.1, `Ws.tex:847-854`) and `\gamma^{-1}` need not preserve `M`.
  2. Conversely, requiring `d_{\hat{V}}(M) = M` excludes the zero derivation whenever `M \neq 0` and is not closed under addition, scalar multiplication, or Lie brackets, so the resulting subset is not a Lie subalgebra of `\mathrm{Der}(\mathcal{E})`.
- **Formalization**: [`autSub`](Papers/arxiv_2404_02752/AutomorphismInducibility.lean) requires both forward invariance and surjectivity on `B` and `M` (`mem_autSub_iff`), and [`mem_autSub_iff_of_finiteDimensional`](Papers/arxiv_2404_02752/AutomorphismInducibility.lean) shows that forward invariance suffices in the finite-dimensional case over a field. [`derSub`](Papers/arxiv_2404_02752/DerivationInducibility.lean) uses forward invariance `d_{\hat{V}}(M) \subseteq M` matching `d_{\hat{A}}(B) \subseteq B`.
- **Counterexamples**: [`erratum4a_autSub_witness`](Papers/arxiv_2404_02752/ErrataWitnesses.lean) constructs over `ℚ` on `A = B = PUnit`, `V = M = (ℕ → ℚ)`, `T = S = 0` a shift automorphism `erratum4aAut` preserving `B` and `M` forward while failing surjectivity on `M` and forward invariance of `γ⁻¹`; [`erratum4b_derSub_witness`](Papers/arxiv_2404_02752/ErrataWitnesses.lean) shows over `ℚ` on `V = M = ℚ` that `0 ∈ derSub E` fails `d_{\hat{V}}(M) = M`.

### 5. Missing `\beta_1^{-1}` and `\beta_2^{-1}` in the automorphism action `(Inc3)` (`Ws.tex:1025-1026`)

- **Compiled source**: `Ws.tex:1025-1026` (`(Inc3)`) writes `\rho_{(B,(\alpha,\beta))}(x)(a) = \beta_1(\rho(\alpha_1^{-1}(x))a)` and `\rho_{(M,(\alpha,\beta))}(x)(a) = \beta_2(\rho(\alpha_1^{-1}(x))a)`.
- **Note**: Omitting `\beta_1^{-1}` on `a \in B` and `\beta_2^{-1}` on `m \in M` (along with writing `\rho` and `a` in place of `\rho_B`, `\rho_M`, and `m`) breaks the representation compatibility identities `(L2)`, `(L5)`, `(L6)`, `(L7)`, `(L8)`, and `(L9)` needed for Proposition 4.3 (`Ws.tex:1030-1034`) and Theorem 4.4 (`Ws.tex:1060-1074`).
- **Formalization**: [`NonAbelianTwoCocycle.act`](Papers/arxiv_2404_02752/AutomorphismInducibility.lean) defines `ρ_{B,(α,β)}(x)(a) = β₁(ρ_B(α₁⁻¹ x)(β₁⁻¹ a))` and `ρ_{M,(α,β)}(x)(m) = β₂(ρ_M(α₁⁻¹ x)(β₂⁻¹ m))`, which defines a valid cocycle and a left group action on `NonAbelianTwoCocycle T S` and `NonAbelianSecondCohomology T S`.
- **Counterexample**: [`erratum5_inc3_witness`](Papers/arxiv_2404_02752/ErrataWitnesses.lean) takes over `ℚ` `A = B = ℚ × ℚ`, `\alpha = 1`, and `\beta_1(a_1, a_2) = (a_2, a_1)`, proving the unpatched formula without `\beta_1^{-1}` violates `(L2)` while `c.act α β` satisfies `IsNonAbelianTwoCocycle`.

### 6. Difference formula for the non-abelian Wells map `(W1)` (`Ws.tex:1181-1189`) and `Ker W` in Theorem 5.1 (`Ws.tex:1191-1212`)

- **Compiled source**: `Ws.tex:1183-1187` (`(W1)`) defines the non-abelian Wells map by
  $$W(\alpha,\beta) = [(\omega_{(\alpha,\beta)}, \varpi_{(\alpha,\beta)}, \chi_{(\alpha,\beta)}, \mu_{(\alpha,\beta)}, \rho_{(B,(\alpha,\beta))}, \rho_{(M,(\alpha,\beta))}) - (\omega, \varpi, \chi, \mu, \rho_B, \rho_M)] \in \mathcal{H}^2_{nab}(\mathcal{A}, \mathcal{B}),$$
  and Theorem 5.1 (`Ws.tex:1191-1212`) uses `Ker W = Im K`.
- **Note**: In the non-abelian case, `\mathcal{H}^2_{nab}(\mathcal{A}, \mathcal{B})` is a pointed set with basepoint `[\mathcal{E}]` rather than a group, and the componentwise difference `(c \cdot (\alpha, \beta)) - c` of two non-abelian `2`-cocycles does not generally satisfy the cocycle equations `(L2)`–`(L9)` (so no difference class is defined in `\mathcal{H}^2_{nab}(\mathcal{A}, \mathcal{B})`).
- **Formalization**: [`wellsMapOfSection`](Papers/arxiv_2404_02752/WellsAutomorphisms.lean) and [`wellsMap`](Papers/arxiv_2404_02752/WellsAutomorphisms.lean) formalize the non-abelian Wells map as the pointed map `(\alpha, \beta) \mapsto (\alpha, \beta) \cdot [\mathcal{E}] \in \mathcal{H}^2_{nab}(\mathcal{A}, \mathcal{B})` with distinguished basepoint `E.extensionClass = [\mathcal{E}]`, and [`wells_exact_wellsMap_eq_extensionClass`](Papers/arxiv_2404_02752/WellsAutomorphisms.lean) establishes pointed exactness `(\alpha, \beta) \in \mathrm{Im}\,K \iff W(\alpha, \beta) = [\mathcal{E}]`. (In the abelian specialization [`abelianWellsMap`](Papers/arxiv_2404_02752/WellsAutomorphisms.lean), differences of `2`-cocycles in `\mathcal{H}^2(\mathcal{A}, \mathcal{B})` are well-defined and the difference formulation holds.)
- **Counterexample**: [`erratum6_wells_diff_witness`](Papers/arxiv_2404_02752/ErrataWitnesses.lean) proves on `upperTriangularOp ℚ` with `c = adjointSplitCocycle`, `\alpha = 1`, and `\beta = upperTriangularScaleEquiv` that the componentwise difference `(c.act α β) - c` fails `(L2)` at `(E_{00}, E_{01}, E_{11})` and is not a non-abelian `2`-cocycle.

## Source & Attribution

- **Title**: *Non-abelian extensions of relative Rota-Baxter Lie algebras and Wells type exact sequences*
- **Author(s)**: Qinxiu Sun, Qianwen Zhu
- **Copyright**: Copyright © 2024 Qinxiu Sun, Qianwen Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02752 (`arXiv:2404.02752v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every theorem and witness builds under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Shared carriers**: Relative Rota–Baxter Lie algebras, their representations, derivations, semidirect products, low-degree cochains, coboundary operators, and `1`-/`2`-cocycles/cohomology (`RelRotaBaxter` and `RotaBaxterCohomology`) are imported directly from `PaperLib.Algebra.Lie.RelRotaBaxter` and `PaperLib.Algebra.Lie.RotaBaxterCohomology.{Modules,Complex,LowDegree}` on top of `Mathlib` and `TauCeti`.
- **Generality**: Although the source preprint states `[Field k]` globally (`Ws.tex:271`), the formalized constructions and theorems hold over general commutative rings `[CommRing R]` (with `[Module.Projective R A]` and `[Module.Projective R V]` wherever a section is selected without an explicit `ExtensionSection` parameter, together with explicit `[Field k]` corollaries).
- **Repairs and counterexamples**: Six mathematical discrepancies in the compiled source are amended in the formalization and accompanied by compiling counterexamples over fields (`ℚ` and `ZMod 2`) in [`ErrataWitnesses.lean`](Papers/arxiv_2404_02752/ErrataWitnesses.lean); see `## Formalization Notes`.

## Module Map

- [`../arxiv_2404_02752.lean`](Papers/arxiv_2404_02752/): root import module exporting the entire formalization (`Papers.arxiv_2404_02752`).
- [`NonAbelianCocycle.lean`](Papers/arxiv_2404_02752/NonAbelianCocycle.lean): `IsNonAbelianTwoCocycle`, `NonAbelianTwoCocycle`, `NonAbelianTwoCocycle.Equiv`, `NonAbelianSecondCohomology` (`ℋ²_nab(𝒜, ℬ)`), and `nonAbelianSecondCohomologyEquivSigma` (Remark 3.3).
- [`TwistedSum.lean`](Papers/arxiv_2404_02752/TwistedSum.lean): `RawTwistedAlg`, `RawTwistedMod`, `rawTwistedOp`, Proposition 3.4 (`twisted_isRelRotaBaxter_iff`), `TwistedAlg`, `TwistedMod`, `twistedOp`, and `twistedEquivOfCocycleEquiv`.
- [`NonAbelianExtension.lean`](Papers/arxiv_2404_02752/NonAbelianExtension.lean): `NonAbelianExtension`, `ExtensionSection`, `exists_section`, `cocycleOfSection` (Proposition 3.7), `cocycleOfSection_equiv` (Lemma 3.9), `ExtensionEquiv`, `ExtNab`, `extNabEquivH2Nab` (Proposition 3.10), and `extAbEquivSigma` / `extAbWithRepEquivSecondCohomology` (Theorem 3.11 `[35]`).
- [`AutomorphismInducibility.lean`](Papers/arxiv_2404_02752/AutomorphismInducibility.lean): `autSub`, `mem_autSub_iff_of_finiteDimensional`, `autInduceHom` (Proposition 4.1), `IsInduciblePair`, `isInduciblePair_iff` (Theorem 4.2), `NonAbelianTwoCocycle.act` / `NonAbelianSecondCohomology.act` (Proposition 4.3), `isInduciblePair_iff_equiv_act` (Theorem 4.4), `isInduciblePair_abelian_iff` (Corollary 4.5), `compatibleAutPairs`, and `isInduciblePair_compatible_iff` (Theorem 4.6).
- [`DerivationAction.lean`](Papers/arxiv_2404_02752/DerivationAction.lean): `IsCompatibleDerivPair`, `semidirectDerivation_iff_isCompatibleDerivPair` (Lemma 6.1, `(Bd1)`–`(Bd4)`), `CompatibleDerivPair` (`𝔤(𝒜, ℬ)` with `LieAlgebra R` structure, Lemma 6.2), `cochainOneDerivAction`, `cochainTwoDerivAction`, `twoCocycleDerivAction`, and `cohomologyDerivAction` (Proposition 3.1 `[131]`).
- [`WellsAutomorphisms.lean`](Papers/arxiv_2404_02752/WellsAutomorphisms.lean): `wellsMapOfSection`, `wellsMap`, `autRelativeSub`, `wells_exact_wellsMap_eq_extensionClass` (Theorem 5.1), `nonAbelianOneCocycle` (`𝒵¹_nab(𝒜, ℬ)`), `kerAutInduceEquivOneCocycle` (Proposition 5.2), `wells_nonAbelian_exact_seq` (Theorem 5.3), and the abelian Wells exact sequence (Theorem 5.4: `wells_abelian_exact_seq`, `wells_abelian_exact_seq_of_projective`).
- [`DerivationInducibility.lean`](Papers/arxiv_2404_02752/DerivationInducibility.lean): `derSub`, `derInduceHom` (`digamma`), `derivWellsMap`, `isDerivInducible_iff_wells_eq_zero` (Theorem 6.3), `kerDerInduceEquivOneCocycle` (`Ker digamma ≃ₗ[R] 𝒵¹(𝒜, ℬ)`), `derInduceHom_range_eq_ker_derivWellsMap` (Proposition 6.4), and `deriv_wells_exact_seq{,_of_projective,_of_field}` (Theorem 6.5).
- [`ErrataWitnesses.lean`](Papers/arxiv_2404_02752/ErrataWitnesses.lean): joint non-vacuity witnesses (`nonAbelianWitness_joint`, `abWitness_joint`) on extensions of the `2 × 2` upper-triangular relative Rota–Baxter Lie algebra `upperTriangularOp ℚ`, and compiling counterexamples for every item in `## Formalization Notes`.
