# Merging N-hyperideals and J-hyperideals in one frame (`arXiv:2405.01294v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mahdi Anbarloei, *"Merging N-hyperideals and J-hyperideals in one frame"* (`arXiv:2405.01294v1`, `main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of Mahdi Anbarloei, *"Merging N-hyperideals and J-hyperideals in one frame"* (`arXiv:2405.01294v1`, `main.tex`), seven statement discrepancies and index/proof gaps were identified. Each item below cites the exact line numbers in `main.tex`, records a verified Lean counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) where a literal claim fails, and points to the sharp amended theorem formalized in `Papers.arxiv_2405_01294`.

### 1. Local Hyperring Equivalence Requires `δ(0) ≠ G` (`main.tex:439-448`)

- **Source statement (`main.tex:439-448`, `arXiv:2405.01294v1`)**: Claims without restriction on `δ` that (i) `G` is a local Krasner `(m, n)`-hyperring with maximal hyperideal `δ(0)`, (ii) every proper principal hyperideal of `G` is an `n`-ary `δ(0)`-hyperideal, and (iii) every proper hyperideal of `G` is an `n`-ary `δ(0)`-hyperideal are equivalent.
- **Note**: `(iii) ⇒ (i)` fails when `δ(0) = G`. Every proper hyperideal of `G` is vacuously an `n`-ary `δ_G(0)`-hyperideal for the top expansion `δ_G(I) = G`, yet `δ_G(0) = G` is not a maximal hyperideal.
- **Counterexample**: `Papers.arxiv_2405_01294.local_hyperring_counterexample_rat` exhibits `DiscreteHyper ℚ` (which is local with unique maximal hyperideal `⊥`) and `δ = NaryHyper.HyperidealExpansion.top`, where `(iii)` holds while `(δ ⊥).IsMaximal` fails.
- **Formalization**: `Papers.arxiv_2405_01294.local_hyperring_equiv_of_delta_bot_ne_top` proves `(i) ↔ (ii) ↔ (iii)` under the sharp necessary hypothesis `δ ⊥ ≠ ⊤`.

### 2. Quotient Lifting Corollary Requires `δ(A) ≤ δ(0)` (`main.tex:482-487`)

- **Source statement (`main.tex:482-487`, `arXiv:2405.01294v1`)**: Assumes `A ⊆ B` are hyperideals of `G` and `B/A` is an `n`-ary `δ_q(0)`-hyperideal of `G/A`, and concludes that `B` is an `n`-ary `δ(0)`-hyperideal of `G` under either (i) `A ⊆ δ(0)` or (ii) `A` is an `n`-ary `δ(0)`-hyperideal.
- **Note**: Both (i) and (ii) fail because `δ_q(0) = δ(A)/A` depends on `δ(A)` rather than `δ(0)`. Even when `A` is an `n`-ary `δ(0)`-hyperideal (forcing `A ⊆ δ(0)`), one can have `δ(0) = A < B ≤ δ(A)`, in which case `B` violates `B ⊆ δ(0)`.
- **Counterexample**: `Papers.arxiv_2405_01294.quotient_lift_counterexample` constructs `G = DiscreteHyper (ℤ × ZMod 2)`, `A = {0} × ZMod 2`, `B = 2ℤ × ZMod 2`, and the expansion `δ(I) = A` for `I < A`, `δ(I) = B` for `A ≤ I ≤ B`, and `δ(I) = ⊤` otherwise. Here `A ≤ B`, `A ≤ δ ⊥ = A`, `A` is an `n`-ary `δ(0)`-hyperideal, and `B/A` is an `n`-ary `δ_q(0)`-hyperideal, yet `¬ IsDeltaZeroHyperideal δ B`.
- **Formalization**: `Papers.arxiv_2405_01294.isDeltaZeroHyperideal_of_quotient_map` proves the lifting theorem under `δ A ≤ δ ⊥` (and `isDeltaZeroHyperideal_of_quotient_map_of_idem` gives the corollary under `A ≤ δ ⊥` and `δ (δ ⊥) ≤ δ ⊥`).

### 3. Monotonicity Parameter Condition in `(s, n) → (k, n)`-Absorbing (`main.tex:592-594`)

- **Source statement (`main.tex:592-594`, `arXiv:2405.01294v1`)**: States that if `A` is an `(s, n)`-absorbing `δ(0)`-hyperideal, then `A` is a `(k, n)`-absorbing `δ(0)`-hyperideal `"for k > n"`, whereas the proof (`main.tex:595-597`) inducts `s ↦ s + 1`, requiring `k > s` (`s ≤ k`).
- **Note**: For `n < k < s`, the literal condition `k > n` fails.
- **Counterexample**: `Papers.arxiv_2405_01294.counterexample_absorbingDeltaZero_gt_arity` (via `discreteInt_span16_isFourAbsorbingDeltaZero` and `discreteInt_span16_not_threeAbsorbingDeltaZero`) shows that in `DiscreteHyper ℤ` at `n = 2`, with `δ(I) = I ⊔ spanSingleton ⟨16⟩`, `A = spanSingleton ⟨16⟩` is `(4, 2)`-absorbing `δ(0)` (`s = 4`) while not `(3, 2)`-absorbing `δ(0)` (`k = 3 > 2 = n`).
- **Formalization**: `Papers.arxiv_2405_01294.IsSAbsorbingDeltaZero.of_le` and `IsSAbsorbingDeltaZero.of_lt` prove `(s, n)`-absorbing `δ(0)` implies `(k, n)`-absorbing `δ(0)` for all `s ≤ k`.

### 4. Localized Expansion Formula `δ_S(S⁻¹A) = S⁻¹(δ(A))` (`main.tex:416-422`)

- **Source statement (`main.tex:416`, `arXiv:2405.01294v1`)**: States that for any hyperideal expansion `δ` on `G` and `n`-ary multiplicative subset `S`, `δ_S` is a hyperideal expansion on `S⁻¹G` satisfying `δ_S(S⁻¹A) = S⁻¹(δ(A))` (citing `[mah6]`), and applies this in `main.tex:417-422`.
- **Note**: When `S⁻¹ A₁ = S⁻¹ A₂` for distinct hyperideals `A₁, A₂` of `G`, an arbitrary expansion `δ` need not satisfy `S⁻¹(δ(A₁)) = S⁻¹(δ(A₂))`, so no expansion `δ_S` on `S⁻¹G` can satisfy `δ_S(S⁻¹ A) = S⁻¹(δ(A))` for all `A`.
- **Counterexample**: `Papers.arxiv_2405_01294.localization_expansion_counterexample` and `not_exists_localization_expansion_formula` construct `G = DiscreteHyper ℤ`, `S = {2^k | k : ℕ}`, `A₁ = 6ℤ`, `A₂ = 3ℤ`, and `δ(I) = I` for `I ≤ A₁` (`⊤` otherwise), showing `A₁.loc hS = A₂.loc hS` while `(δ A₁).loc hS ≠ (δ A₂).loc hS`.
- **Resolution**: `NaryHyper.HyperidealExpansion.loc` defines `δ_S(J) = (δ (J.comap locHom)).loc hS`, which is always a well-defined hyperideal expansion on `NaryHyper.NaryLocalization G m n S hS` satisfying `(δ ⊥).loc hS ≤ δ_S ⊥` (`NaryHyper.HyperidealExpansion.loc_bot_le`), and `Papers.arxiv_2405_01294.isDeltaZeroHyperideal_loc` (generalized by `isDeltaZeroHyperideal_loc_of_le`) proves the localization theorem (`main.tex:417-419`) unconditionally for `δ.loc S hS`.

### 5. Existential (`for some i`) vs. Universal (`for all i`) Primary Definitions (`main.tex:366, 393`)

- **Source quotes (`main.tex:366, 393`, `arXiv:2405.01294v1`)**: Recalls `n`-ary primary hyperideals (`main.tex:366`) as requiring `g(x_1^n) ∈ A ⟹ x_i ∈ A` or `g(x_1^{i-1}, 1_G, x_{i+1}^n) ∈ rad(A)` `"for some i ∈ {1, ..., n}"`, and similarly quotes `n`-ary `δ`-primary hyperideals (`main.tex:393`, with index typo `x_{i-1}^n` for `x_{i+1}^n`) `"for some i ∈ {1, ..., n}"`.
- **Note**: In `Theorem \ref{2}` (`main.tex:367-372`) and the `δ`-primary equivalence (`main.tex:394-408`), the proof fixes an arbitrary index `i` with `g(x_1^{i-1}, 1_G, x_{i+1}^n) ∉ δ(0)` and eliminates that index `i`, which fails under the existential `"∃ i"` quantifier.
- **Counterexample**: `Papers.arxiv_2405_01294.existential_primary_counterexample` exhibits `G = DiscreteHyper ℤ` at `n = 3` with `A = spanSingleton ⟨6⟩` and `δ(I) = I ⊔ A`: here `A.radical = A ≤ δ ⊥ = A` and `δ(δ ⊥) ≤ δ ⊥`, and `A` satisfies both the literal `∃ i : Fin 3` primary and `δ`-primary conditions, yet `A` is neither an `n`-ary `δ(0)`-hyperideal nor canonically `n`-ary primary (at `w = (2, 3, 1)` and `i = 0`).
- **Resolution**: `NaryHyper.NaryHyperideal.IsPrimary` and `NaryHyper.NaryHyperideal.IsDeltaPrimary` use the canonical `∀ i` (equivalently binary `nmulBin`) definitions matching the proofs, under which `Papers.arxiv_2405_01294.isDeltaZeroHyperideal_of_isPrimary` and `isDeltaZeroHyperideal_iff_isDeltaPrimary_and_le` hold in full generality.

### 6. Scalar Identity Parameters for `[α, ∞) ∪ {0}` and `[0, a]`, and `1_G^{(n-2)}` Typos (`main.tex:152, 254-265, 536-545, 658-688`)

- **Source statements (`main.tex:254-265, 536-545`, `arXiv:2405.01294v1`)**: Presents `([α, ∞) ∪ {0}, +, ·)` for all `α ≥ 1` and `([0, a], +, ·)` for all `0 < a ≤ 1` in a setting assuming a scalar multiplicative identity `1_G`.
- **Note**: Under ordinary real multiplication, `[α, ∞) ∪ {0}` admits an `n`-ary scalar identity if and only if `α = 1` (`Papers.arxiv_2405_01294.iciOrZero_not_unital_of_one_lt`), and `[0, a]` admits an `n`-ary scalar identity if and only if `a = 1` (`Papers.arxiv_2405_01294.iccUnit_not_unital_of_lt_one`). Both hyperstructures are unital Krasner `(m, n)`-hyperrings at the boundary value `1` (`bot_isDeltaZeroHyperideal_rad_iciOrZero_one`, `bot_isSAbsorbingDeltaZero_rad_iccUnit_one`).
- **Arity-exponent typos**: `main.tex:152` writes `g(a, 1_G^{(n-2)}) = a` (an `(n - 1)`-tuple instead of `g(a, 1_G^{(n-1)}) = a`; formalized as `NaryHyper.NaryMonoidWithZero.nmul_one_pad`), and `main.tex:671-686` alternates between `1_G^{(n-2)}` and `1_G^{(n-1)}` in the Nakayama `(ii)` chain starting from `M = k(A, 1_G^{(n-2)}, M)` (`main.tex:658`).

### 7. Range of `u` in Theorem `\ref{1/9}` (`main.tex:632-634`) and Nakayama's Lemma (`main.tex:654-688`)

- **Source statement (`main.tex:632-634`, `arXiv:2405.01294v1`)**: Theorem `\ref{1/9}` states the annihilation identity only for `u ∈ {1, ..., (s - 1)n - s + 2}` (i.e., `u ≤ (s - 1)(n - 1) + 1`), whereas `main.tex:664` in the proof of Nakayama's lemma `(i)` applies Theorem `\ref{1/9}` to `s(n - 1) + 1` factors `f(x_j, a_j, 0^{(m-2)})`, which corresponds to `u = s(n - 1) + 1 > (s - 1)(n - 1) + 1` for all `n ≥ 2`.
- **Typographic notes**: `main.tex:617` writes `x_1^{sn-t+1}` for `x_1^{sn-s+1}`, and `main.tex:631` writes `A_1^{sn-n+1}` for `A_1^{sn-s+1}`.
- **Resolution**: `Papers.arxiv_2405_01294.stronglyWeaklySAbsorbing_zero_of_isDeltaZeroZero_all` proves the annihilation identity for every coordinate subset `I : Finset (Fin (s * (n - 1) + 1))` (hence all `0 ≤ u ≤ s(n - 1) + 1`), closing the proof gap in `Papers.arxiv_2405_01294.stronglyWeaklySAbsorbing_iterNmul_eq_zero_of_not_isSAbsorbingDeltaZero`, and `Papers.arxiv_2405_01294.nakayama_eq_zero_of_univ_eq_smulSetN` proves Nakayama `(ii)`.

## Source & Attribution

- **Title**: *Merging N-hyperideals and J-hyperideals in one frame*
- **Author(s)**: Mahdi Anbarloei
- **Copyright**: Copyright © 2024 Mahdi Anbarloei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.01294 (`arXiv:2405.01294v1`, pinned version `arXiv:2405.01294v1`); arXiv math.AC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes every definition, concrete example, lemma, proposition, theorem, and corollary in compiled Sections 2–5 of `main.tex`, including concrete multivalued upper-ray `[α, ∞) ∪ {0}` and unit-interval `[0, a]` models, discrete `ZMod`/`ℤ`/`ℤ × ZMod 2`/`MvPolynomial` quotient examples, Zorn maximality, local hyperrings, homomorphisms, quotients, localizations, Cartesian products, `(s, n)`-absorbing `δ(0)`-hyperideals, and Nakayama's lemma for strongly weakly `(s, n)`-absorbing `δ(0)`-hyperideals.
- **Formalization notes & Repairs**: Seven statement discrepancies and index/proof gaps identified during formalization are documented in `## Formalization Notes`, together with verified counterexamples and sharp amended theorems.

## Module Architecture

### Paper Modules (`Papers.arxiv_2405_01294`)

| Module | Content |
|:--- |:--- |
| [Papers/arxiv_2405_01294.lean](Papers/arxiv_2405_01294/) | Root export importing all four submodules |
| [DeltaZeroHyperideals.lean](Papers/arxiv_2405_01294/DeltaZeroHyperideals.lean) | Section 3 through Zorn maximality: `IsDeltaZeroHyperideal`, `theorem_deltaZero_equiv`, `hyperidealProd`, `zmod6Mod3ColonExpansion`, `IciOrZero` models, stability, primality, domains, nilradical, `δ`-primary correspondence, `exists_maximal_deltaZeroHyperideal` |
| [ConstructionsAndErrata.lean](Papers/arxiv_2405_01294/ConstructionsAndErrata.lean) | Section 3 constructions & formalization notes: `IsDeltaZeroMultiplicative`, localization, local hyperring equivalence & `ℚ` counterexample, homomorphism push-pull, quotient pushforward, repaired lifting & `ℤ × ZMod 2` counterexample, Cartesian products, existential primary `6ℤ` counterexample |
| [AbsorbingDeltaZero.lean](Papers/arxiv_2405_01294/AbsorbingDeltaZero.lean) | Section 4: `IsSAbsorbingDeltaZero`, `IsSAbsorbingDeltaPrimary`, `IccUnit` (`[0, 1/2] ⊆ [0, 1]`) separation, `IsDeltaZeroHyperideal.to_twoAbsorbing`, `s → k` monotonicity repair (`IsSAbsorbingDeltaZero.of_le`) & `k > n` counterexample |
| [WeaklyAbsorbingDeltaZero.lean](Papers/arxiv_2405_01294/WeaklyAbsorbingDeltaZero.lean) | Section 5: `IsWeaklySAbsorbingDeltaZero`, `ℤ/3ℤ[X,Y,Z]/⟨X^3Y^3Z^3⟩` separation, `IsStronglyWeaklySAbsorbingDeltaZero`, `IsDeltaZeroZero`, generalized annihilation `stronglyWeaklySAbsorbing_zero_of_isDeltaZeroZero_all`, Nakayama's lemma, and joint non-vacuity witness |

### Shared Foundations (`PaperLib.Algebra.NaryHyperstructure.*`)

All hyperring, hypermodule, hyperideal, expansion, quotient, and localization infrastructure is built on reusable, universe-polymorphic `PaperLib` modules (principally under `namespace NaryHyper`):
- `PaperLib.Algebra.NaryHyperstructure.Defs` & `Basic`: canonical `m`-ary hypergroups, commutative Krasner `(m, n)`-hyperrings, `NaryHyper.KrasnerMnHom`, `NaryHyper.KrasnerMnEquiv`, and `NaryHyper.NaryHypermodule`.
- `PaperLib.Algebra.NaryHyperstructure.Instances` & `Examples`: `DiscreteHyper R`, `Prod`, upper-ray `NaryHyper.IciOrZero α`, and unit-interval `NaryHyper.IccUnit a` models.
- `PaperLib.Algebra.NaryHyperstructure.Hyperideal` & `MaximalPrime`: `NaryHyper.CommKrasnerMnHyperring.nmulFinset`, `NaryHyper.NaryHyperideal` lattice, maximal/prime hyperideals, Jacobson radical, local hyperrings, and `NaryHyper.IsNaryHyperdomain`.
- `PaperLib.Algebra.NaryHyperstructure.Expansion` & `RadicalPrimary`: `NaryHyper.HyperidealExpansion`, `IsCompatHom`, `IsJHyperideal`, `NaryHyper.NaryHyperideal.radical`, `IsPrimary`, `IsNHyperideal`, `IsDeltaPrimary`, and `NaryHyper.HyperidealExpansion.isCompatHom_rad`.
- `PaperLib.Algebra.NaryHyperstructure.Quotient` & `Localization`: `NaryHyper.HyperQuotient`, quotient correspondence, `NaryHyper.HyperidealExpansion.quotient`, `NaryHyper.NaryLocalization`, `NaryHyper.NaryHyperideal.loc`, and `NaryHyper.HyperidealExpansion.loc`.
