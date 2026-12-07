# Distribution-Free Normal Modal Logics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chrysafis Hartonas, *Distribution-Free Normal Modal Logics* (`arXiv:2412.15736v1`; *Logics* 3(2) 2025, DOI `10.3390/logics3020003`).

All definitions, propositions, lemmas, and theorems in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions. Four minor discrepancies identified in `arXiv:2412.15736v1` are documented with compiling counterexamples and repairs in `## Formalization Notes`.

## Formalization Notes

The notes below record four discrepancies encountered while formalizing Chrysafis Hartonas, *Distribution-Free Normal Modal Logics* (`arXiv:2412.15736v1`, `main.tex`). Each item is paired with a compiling counterexample and its repaired formal statement under standard Lean axioms.

### 1. Co-distribution axioms in Table 1 (`main.tex`, lines 305 and 307)

- **Printed statement**: In Table 1, the co-distribution axioms for antitone coordinates (`j_k ≠ j_{n(j)+1}`) are printed as:
  - `f_j(φ⃗[ψ ∨ χ]_k) ⊢ f_j(φ⃗[ψ]_k) ∧ f_j(φ⃗[χ]_k)` when `j_k = 1` and `j_{n(j)+1} = ∂`;
  - `f_j(φ⃗[ψ]_k) ∨ f_j(φ⃗[χ]_k) ⊢ f_j(φ⃗[ψ ∧ χ]_k)` when `j_k = ∂` and `j_{n(j)+1} = 1`.
- **Note**: Both printed sequents already follow from the antitonicity rule of Table 1 together with the lattice axioms. Without their converses, the proof system `Λ_τ` is incomplete for normal lattice expansions, contrary to Theorem `minimal algebraic completeness` (`main.tex`, lines 328–331).
- **Counterexamples**: In `Papers/arxiv_2412_15736/Logics.lean`, `printedTable1_incomplete_one_dual` and `printedTable1_incomplete_dual_one` verify on the four-element Boolean algebra `Bool × Bool` (equipped with an antitone non-co-distributive operation) that the valid co-distribution sequents `f(p₀) ∧ f(p₁) ⊢ f(p₀ ∨ p₁)` (for type `(1; ∂)`) and `g(p₀ ∧ p₁) ⊢ g(p₀) ∨ g(p₁)` (for type `(∂; 1)`) are unprovable in `PrintedTable1Derives`.
- **Formalization**: `Derives` in `Papers/arxiv_2412_15736/Logics.lean` uses the converse co-distribution sequents (`f_j(φ⃗[ψ]_k) ∧ f_j(φ⃗[χ]_k) ⊢ f_j(φ⃗[ψ ∨ χ]_k)` for `1 → ∂` and `f_j(φ⃗[ψ ∧ χ]_k) ⊢ f_j(φ⃗[ψ]_k) ∨ f_j(φ⃗[χ]_k)` for `∂ → 1`), under which `minimal_algebraic_completeness` is proved.

### 2. Galois intent closure identity `λ(ρ V) = (⊥ V)⊥` (Section 3.1, `main.tex`, lines 385 and 387)

- **Printed statement**: In Section 3.1, the text states that `λ ρ V = (⊥ V)⊥` and `V'' = (⊥ V)⊥ = λ ρ V` for subsets `V ⊆ Z_∂`.
- **Note**: Because `λ ⊣ ρ` is a Galois connection (`λ(U) ⊆ V ↔ U ⊆ ρ(V)`), the composite `λ ∘ ρ` is an interior operator (`λ(ρ V) ⊆ V`), whereas `V ↦ (⊥ V)⊥` is a closure operator (`V ⊆ (⊥ V)⊥`). The correct identity relating the two is `(⊥ V)⊥ = (λ(ρ(Vᶜ)))ᶜ`.
- **Counterexample**: In `Papers/arxiv_2412_15736/Frames.lean`, `lambda_rho_ne_intentClosure_exists` constructs a separated two-point polarity frame `(Fin 2, Fin 2, ≤)` and `V = {1}` with `λ(ρ V) ≠ (⊥ V)⊥`.
- **Formalization**: `PolarityFrame.intentClosure_eq_compl_lambda_rho_compl` in `Papers/arxiv_2412_15736/Frames.lean` proves `(⊥ V)⊥ = (λ(ρ(Vᶜ)))ᶜ` (alongside `PolarityFrame.rho_lambda_eq_extentClosure` for the first-sort closure `ρ(λ U) = ⊥(U⊥)`).

### 3. Pointwise membership condition for `⟐ (Γ x)` (Section 4.1, `main.tex`, line 756)

- **Printed statement**: In Section 4.1, membership in `⟐ (Γ x)` is displayed as `z ∈ ⟐ Γ x` iff `∀ y (y R''_◇ ⊆ Γ x → z ⊥ y)`.
- **Note**: Since `y R''_◇ ⊆ Z_∂` while `Γ x ⊆ Z_1`, the inclusion `y R''_◇ ⊆ Γ x` is ill-sorted in a general two-sorted polarity frame and false even in the single-sorted classical Kripke setting (`Z_1 = Z_∂`). Because `y ∈ (⟐ (Γ x))'` holds iff `y R''_◇ ⊆ (Γ x)' = {x}'`, the antecedent must compare `y R''_◇` against `{x}' = {v ∈ Z_∂ | x ⊥ v}` rather than `Γ x`.
- **Counterexample**: In `Papers/arxiv_2412_15736/RefinedKFrames.lean`, `diaOp_gamma₁_printed_formula_false` exhibits a two-point classical Kripke K-frame (`Z_1 = Z_∂ = Bool`, `I = (=)`, `R_□ = R_◇ = (=)`, `v T x y ↔ v = y`) and `x = z = true` where `z ∈ ⟐ (Γ x)` while `∀ y, y R''_◇ ⊆ Γ x → z ⊥ y` fails at `y = true`.
- **Formalization**: `ModalFrame.mem_diaOp_gamma₁_iff` in `Papers/arxiv_2412_15736/RefinedKFrames.lean` proves the sorted characterization `z ∈ (⟐ (Γ x)).extent ↔ ∀ y, ({v | y R''_◇ v} ⊆ {v | x ⊥ v}) → z ⊥ y`.

### 4. Smoothness of `R_≤` and complete distributivity (Section 7, Proposition `upper bound rel prop`, `main.tex`, lines 1177–1180)

- **Printed statement**: Proposition `upper bound rel prop` states that if all sections of the Galois dual `R'_≤` of the upper bound relation `R_≤` are Galois sets (i.e., `R_≤` is smooth), then the complete lattice `𝒢(Z_1)` of stable sets is completely distributive.
- **Note**: Smoothness of `R_≤` guarantees that binary meet distributes over arbitrary joins (`A ⊓ ⨆ᵢ Bᵢ = ⨆ᵢ (A ⊓ Bᵢ)`), making `𝒢(Z_1)` a frame (`Order.Frame` / complete Heyting algebra, hence a distributive complete lattice), but does not guarantee the coframe law (`Order.Coframe`), `CompleteDistribLattice`, or `CompletelyDistribLattice`.
- **Counterexamples**: In `Papers/arxiv_2412_15736/DistributiveHeyting.lean`, `exists_smooth_upperBoundRel_not_coframe_law`, `exists_smooth_upperBoundRel_not_completeDistrib`, and `exists_heytingFrame_not_completeDistrib` use the polarity and Heyting modal frame associated to the frame of open sets of `ℕ` with the cofinite topology: `R_≤` is smooth (and the modal frame is a Heyting frame), yet `𝒢(Z_1)` fails the coframe law and admits no `CompleteDistribLattice` or `CompletelyDistribLattice` structure.
- **Formalization**: In `Papers/arxiv_2412_15736/DistributiveHeyting.lean`, `inf_iSup_of_isSmooth_upperBoundRel` and `PolarityFrame.toOrderFrame` establish the sharp frame (`Order.Frame`) conclusion for arbitrary frames with smooth `R_≤`, while `canonicalDistribCompletelyDistribLattice` proves full complete distributivity (`CompletelyDistribLattice`) for the canonical polarity frame of any bounded distributive lattice.

## Source & Attribution

- **Title**: *Distribution-Free Normal Modal Logics*
- **Author(s)**: Chrysafis Hartonas
- **Copyright**: Copyright © 2024 Chrysafis Hartonas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.15736 (`arXiv:2412.15736v1`); DOI: https://doi.org/10.3390/logics3020003; Logics 3(2) 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2412_15736` and are exported via `Papers/arxiv_2412_15736.lean`.

| Module | Sections | Key Formalized Content |
|:--- |:--- |:--- |
| `Algebras.lean` | §2.1 | Distribution types, normal lattice expansions, implicative lattices and Heyting equivalence, implicative modal lattices, modal axiom predicates (`K`, `D`, `T`, `B`, `S4`, `S5`), canonical extensions (`σ`/`π`), and the non-distributive `M₃` witness. |
| `Logics.lean` | §2.2 | Minimal proof system `Λ_τ` (with repaired co-distribution axioms and counterexamples to the printed Table 1 proof system), Lindenbaum–Tarski algebraic completeness, logic–subvariety definability/completeness/dual isomorphism, and modal axiom sets. |
| `Frames.lean` | §3.1–§3.2 | Polarity frames, `λ ⊣ ρ` vs. Galois closure (with counterexample to `λ(ρ V) = (⊥V)⊥`), stable and co-stable sets (`Concept`), smooth sorted relations, `dist_from_section_stability`, `preservation_of_residuals`, full complex algebras, and classical Kripke frames. |
| `RelationalSemantics.lean` | §3.3 | Modal frames and models, derived relations (`T'`, `R^{111}`, `R''_□`, `R''_◇`), implication residuation (`overtOp_le_iff_le_impOp`, `extent_impOp_eq_impPowOp`), box and dual-box restriction theorems, monotonicity of `R''_□`, satisfaction/co-satisfaction clauses, and soundness of `Λ^→`, `Λ_□`, `Λ_◇`, and `Λ^→_{□◇}`. |
| `CanonicalNLE.lean` | §6.1 | Canonical polarity frames `(Filt(L), Idl(L), I)`, representation embedding `ζ₁`, density and compactness, canonical sorted relations and smoothness, Theorem `realizing_distribution_types` (`((L_τ)_+)⁺` as a canonical extension with `σ`/`π`-extensions), and Birkhoff–Stone prime-filter separation. |
| `RefinedKFrames.lean` | §4 | Intermediate structure `Q = Q₁ ∪ Q∂` and Dedekind–MacNeille isomorphism (`DedekindCut`), pointwise membership formulas (with counterexample to the printed `⟐(Γ x)` formula), `S^{11}_□`, lower/upper box approximations, refined frames `(F1)`–`(F6)`, point operators, K-frames, `k_prop`, and soundness of `K^→_{□◇}`. |
| `StandardExtensions.lean` | §5 | D-frames (`d_lemma`, `d_prop`), T/S4 correspondence (`reflexive_transitive_prop`, `reflexive_box`, `transitive_box`, `reflexive_diamond`, `transitive_diamond`, RS-frame comparison), B-frames and residuated `◇ ⊣ □` (`b_prop_in_frames`), S5-frames (`five_lemma`, `five_prop`, `five_prop_dual`), and soundness. |
| `CanonicalModal.lean` | §6.1–§6.2 | Canonical modal frames, explicit canonical point operators, verification of `(F1)`–`(F6)`, canonicity of `K`, `D`, `T`, `S4`, `B`, and `S5`, relational soundness and completeness for the minimal fusion logic and all standard extensions, and a non-distributive `M₃` joint witness. |
| `DistributiveHeyting.lean` | §7 | Upper bound relation `R_≤`, frame distributivity (`Order.Frame`) with cofinite-topology opens counterexample to complete distributivity, complete distributivity of canonical frames of distributive lattices, Heyting frame characterization (`isHeytingFrame_iff_R111_eq_upperBoundRel`), upper-set residuation, automatic `(K)` validity (`heyting_K`), and soundness/completeness of minimal intuitionistic modal logic. |
