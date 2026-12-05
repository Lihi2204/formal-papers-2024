# Bisequent Calculi for Neutral Free Logic with Definite Descriptions

Lean 4 (`v4.36.0`) formalization of Andrzej Indrzejczak and Yaroslav Petrukhin, *"Bisequent Calculi for Neutral Free Logic with Definite Descriptions"* (`arXiv:2412.01712`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Scope & Findings

This formalization covers all definitions, syntactic derivations, lemmas (Lemmas 1–8), and theorems (Theorems 1–2) of `arXiv:2412.01712` for both strong Kleene (`K₃`) and weak Kleene (`K₃^w`) neutral free logic with identity and definite descriptions, reusing the upstream Kleene three-valued truth type `Cslib.Logic.Kleene.Value` (`Cslib.Logics.Kleene.Basic`).

- **Proved faithfully**: Lemmas 2, 3, 4, 5, 8; syntactic derivations of Lambert's principles `(L→)` and `(L←)` and the cut-based derivation of `(⇒ ι |)` from `(L←)`; and **Theorem 2 (Cut Admissibility)** for all six cut rules `(E-Cut)`, `(L-Cut)`, `(O-Cut)`, `(I-Cut)`, `(R-Cut)`, and `(3-Cut)` in both `K₃` and `K₃^w`.
- **Repaired with compiling height counterexamples**: **Lemma 6** (all four weakenings are height-preserving and all four contractions are admissible; height-preserving `(⇒ C |)` is refuted at height 4 in `K₃`) and **Lemma 7** (all propositional, quantifier, and existence rules are height-preserving invertible; `(⇒ ι |)` and `(| ⇒ ι)` fail height-preserving invertibility at height 0 and are proved plainly invertible).
- **Refuted under all standing hypotheses**: **Lemma 1** (validity of `(L→)` and `(L←)`) and **Theorem 1** (soundness of the full 31-rule bisequent calculus) do not hold literally as stated in `arXiv:2412.01712`; both are formally disproved alongside their sharp positive counterparts (`valid_lambertConv_strong_of_param_free` and `soundness_soundFragment` for the 28-rule sound fragment). No downstream results in the paper depend on Lemma 1 or Theorem 1.

## Source & Attribution

- **Title**: *Bisequent Calculi for Neutral Free Logic with Definite Descriptions*
- **Author(s)**: Andrzej Indrzejczak, Yaroslav Petrukhin
- **Copyright**: Copyright © 2024 Andrzej Indrzejczak, Yaroslav Petrukhin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.01712 (`arXiv:2412.01712`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2412_01712` | Root export module re-exporting all submodules |
| `SyntaxCore` | Core syntax `L^=` / `L_ι^=`, bisequents, and constructor equation API |
| `Syntax` | Substitution commutation, freshness, and complexity metatheory |
| `Semantics` | `K₃` / `K₃^w` neutral free semantics, Lemma 1 disproofs and sharp `(L←)` |
| `Calculus` | Figures 1–5 bisequent calculi, Lemma 2, height-preserving weakening |
| `DerivedRules` | Lemmas 3, 4, 5, and syntactic derivations of `(L→)` and `(L←)` |
| `Soundness` | Theorem 1 disproofs (`idSubst`, `ddPi1`, `ddPi2`) and 28-rule soundness |
| `Transfer` | Lemma 8 (`(LTr)`, `(RTr)`) and cut-free `E`-transfer for `c = ιx φ` |
| `DDInvertibility` | Lemma 7 height-0 counterexamples and plain invertibility for `(⇒ ι \|)`, `(\| ⇒ ι)` |
| `PropInvertibilityLeft` | Eigenvariable renamers and height-preserving left-side invertibility |
| `PropInvertibilityRight` | Height-preserving right-side propositional and quantifier invertibility |
| `Structural` | Plain contraction for all four positions and bundled Lemma 6 repair |
| `ContractionModel` | Witness bisequents `contrB₂`/`contrB` and 3-valued countermodel carrier |
| `ContractionSoundness` | Semantic height-`≤ 3` soundness filter for `contrB` |
| `ContractionFinite` | Finite height-1/2 analysis for `(E ι ⇒ \|)` on `contrB` |
| `StructuralCounterexample` | Height-4 refutation `not_hp_contrDelta` of height-preserving `(⇒ C \|)` |
| `CutBasic` | Multiset contraction combinators, `(E-Cut)`, and `(L-Cut)` |
| `CutOCut` | Simultaneous cut predicates, `(O-Cut)` step, and `(R-Cut)` from `(O-Cut)` |
| `CutICut` | Complexity-inductive step for `(I-Cut)` |
| `CutAdmissibility` | `(3-Cut)` step, Theorem 2 (`cut_admissibility`), `(⇒ ι \|)` from `(L←)` |

## Formalization Map

| Source label (`main.tex`:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Lemma 1 (`main.tex:258-260`) | `not_valid_lambertImp`, `not_valid_lambertConv_weak`, `not_valid_lambertConv_strong`, `valid_lambertConv_strong_of_param_free` | Source quantifies over all `φ` in `K₃` and `K₃^w`; Lean refutes `(L→)` in both logics, `(L←)` in `K₃^w`, and `(L←)` with free parameters in `K₃`, and proves `(L←)` in `K₃` for parameter-free `φ` | Literal validity of `(L→)` and `(L←)` is disproved; parameter-free `(L←)` in `K₃` is proved | `NeutralStructure`, `eval`, `ValidSentence`, `lambertImp`, `lambertConv`, `Cslib.Logic.Kleene.Value` | Non-vacuity witness `nonvacuous_neutralStructure`; genuine 3-valued Kleene semantics | `SOURCE_REFUTED` (disproved by `Papers.arxiv_2412_01712.not_valid_lambertImp`, `not_valid_lambertConv_weak`, `not_valid_lambertConv_strong`; logged in `## Formalization Notes`) |
| Theorem 1 (`main.tex:570-572`) | `not_soundness`, `not_sound_idSubst`, `not_sound_ddPi1`, `not_sound_ddPi2`, `soundness_soundFragment` | Source quantifies over all derivable bisequents `B` in `K₃` and `K₃^w`; Lean refutes full soundness and proves soundness for the 28-rule fragment `DerivableSound` | Literal soundness of `Derivable` is disproved; `DerivableSound v B → Valid v B` is proved for both `K₃` and `K₃^w` | `Derivable`, `DerivableSound`, `Valid`, `Satisfies` | Non-vacuity witnesses `nonvacuous_neutralStructure` and `nonvacuous_derivableSound`; 1-step counterexamples on genuine models | `SOURCE_REFUTED` (disproved by `Papers.arxiv_2412_01712.not_soundness`; logged in `## Formalization Notes`) |
| Lemma 2 (`main.tex:616-620`) | `substitution_hp`, `mapParam_hp` | Exact match: height-bounded derivation `⊢_n B` and parameters `b, c` | Exact match: `⊢_n B[b/c]` preserving height `n` (`mapParam_hp` generalizes to any `f : ℕ → ℕ`) | `DerivableH`, `Bisequent.substParam`, `Bisequent.mapParam` | Height-preserving structural induction across all 31 rules in `K₃` and `K₃^w` | `FAITHFUL` |
| Lemma 3 (`main.tex:624-628`) | `lem_exists_bisequent` | Exact match: `E t ∈ Γ` for every top-level term `t` of `φ` | Exact match: `⊢ Γ ⇒ φ, Δ \| φ, Π ⇒ Σ` | `Derivable`, `Formula.topTerms` | Induction on formula complexity covering all connectives, `∀`, atoms, and `ι`-terms | `FAITHFUL` |
| Lemma 4 (`main.tex:633-635`) | `leibniz_law` | Exact match: arbitrary `v`, `φ : Formula 1`, closed terms `t₁, t₂`, and right sequent `Π ⇒ Σ` | Exact match: `⊢ t₁ = t₂, φ[x/t₁] ⇒ φ[x/t₂] \| Π ⇒ Σ` | `Derivable`, `Formula.open₀` | Simultaneous 4-part complexity induction in both `K₃` and `K₃^w` | `FAITHFUL` |
| Sec. 3 Lambert proofs (`main.tex:640-690`) | `derivable_lambertImp`, `derivable_lambertImp_of_params`, `derivable_lambertConv`, `derivable_lambertConv_of_params` | Parameter-free `φ` (`φ.params = ∅`) or `∀ p ∈ φ.params, E p ∈ Γ` for arbitrary `v ∈ {K₃, K₃^w}` | Exact match: `⊢ Γ ⇒ (L→) \| ⇒` and `⊢ Γ ⇒ (L←) \| ⇒` | `Derivable`, `lambertImp`, `lambertConv` | Directly follows paper trees in both `K₃` and `K₃^w` | `FAITHFUL` |
| Sec. 3 `(⇒ ι \|)` from `(L←)` (`main.tex:692-708`) | `derivable_ddDelta_of_lambertConv` | Exact match: `E c ∈ Γ`, fresh `a`, both premises of `(⇒ ι \|)` (with `c = a` as in `main.tex:697`), and `⊢ ⇒ (L←) \| ⇒` in `K₃` | Exact match: `⊢ Γ ⇒ c = ιx φ, Δ \| Π ⇒ Σ` derived via `(⇒ → \|)`, `(⇒ ∀ \|)`, `(⇒ ∧ \|)`, and `(O-Cut)` without calling `ddDelta` | `Derivable`, `lambertConv`, `oCut_admissible` | Faithful step-for-step match to `main.tex:694-707` | `FAITHFUL` |
| Lemma 5 (`main.tex:717-724`) | `generalised_axiom_1`, `generalised_axiom_2`, `generalised_axiom_3`, `generalised_axiom_4` | Exact match: arbitrary `v`, `φ`, contexts `Γ, Δ, Π, Σ` (plus `∀ t ∈ φ.topTerms, E t ∈ Γ` in part 4) | Exact match: all four generalized axiom schemas derivable | `Derivable`, `Formula.topTerms` | Simultaneous complexity induction in `K₃` and `K₃^w` | `FAITHFUL` |
| Lemma 6 (`main.tex:731-733`) | `weaken_hp`, `weakenGamma_hp`–`weakenSigma_hp`, `contrGamma`–`contrSigma`, `structural_rules_admissible`, `not_hp_contrDelta` | Source claims height-preserving admissibility for all 8 structural rules; Lean proves HP weakening, plain contraction for all 4 positions, and refutes HP `(⇒ C \|)` at height 4 | Sharp repair proved in `structural_rules_admissible`; HP `(⇒ C \|)` disproved in `not_hp_contrDelta` | `DerivableH`, `Derivable`, `contrB₂`, `contrB` | Explicit height-4 witness `contrB₂`/`contrB` verified via finite and semantic analysis | `SOURCE_NOTE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Lemma 7 (`main.tex:740-742`) | `inv_*_hp`, `invert_ddDelta`, `invert_ddSigma`, `not_hp_invertible_ddDelta`, `not_hp_invertible_ddSigma` | Source claims height-preserving invertibility for all rules; Lean proves HP invertibility for all propositional, quantifier, and existence rules, refutes HP invertibility of `(⇒ ι \|)` and `(\| ⇒ ι)` at height 0, and proves plain invertibility of both DD rules | Sharp repair proved; height-0 counterexamples proved for both DD rules | `DerivableH`, `Derivable`, `ddInvBody` | Complete invertibility coverage across `K₃` and `K₃^w` | `SOURCE_NOTE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Lemma 8 (`main.tex:749-760`) | `transferLeft_hp`, `transferRight_hp`, `transferLeft`, `transferRight` | Exact match: `⊢_n Γ ⇒ Δ \| φ, Π ⇒ Σ` and `⊢_n Γ ⇒ Δ, φ \| Π ⇒ Σ` | Exact match: height-preserving `(LTr)` and `(RTr)` in both `K₃` and `K₃^w` | `DerivableH`, `Derivable` | Mutual height induction across all 31 rules | `FAITHFUL` |
| Theorem 2 (`main.tex:842-844`) | `cut_admissibility`, `eCut_admissible`, `lCut_admissible`, `lCut_admissible_shared`, `oCut_admissible`, `iCut_admissible`, `rCut_admissible`, `threeCut_admissible` | Exact match: premises of each of the six Figure 7 cut rules in both `K₃` and `K₃^w` | Exact match: admissibility of `(E-Cut)`, `(L-Cut)`, `(O-Cut)`, `(I-Cut)`, `(R-Cut)`, and `(3-Cut)` | `Derivable`, `OCut`, `ICut`, `RCut`, `ThreeCut`, `CutAt` | Genuine double induction on cut-formula complexity and derivation height | `FAITHFUL` |

## Refuted Key Results

- **Lemma 1 (`main.tex:258-260`, `arXiv:2412.01712`)** — Validity of Lambert's principles `(L→)` ($L^\rightarrow$) and `(L←)` ($L^\leftarrow$) in `K₃` and `K₃^w`: disproved under standard Lean axioms by `Papers.arxiv_2412_01712.not_valid_lambertImp`, `Papers.arxiv_2412_01712.not_valid_lambertConv_weak`, and `Papers.arxiv_2412_01712.not_valid_lambertConv_strong` (with non-vacuity witness `Papers.arxiv_2412_01712.nonvacuous_neutralStructure` and sharp positive counterpart `Papers.arxiv_2412_01712.valid_lambertConv_strong_of_param_free`). Downstream results not formalized (depend on refuted Lemma 1): None (all subsequent proof-theoretic lemmas and Theorem 2 are purely syntactic and formalized in full).
- **Theorem 1 (`main.tex:570-572`, `arXiv:2412.01712`)** — Soundness of the full 31-rule bisequent calculus (`∀ B, Derivable v B → Valid v B`) in `K₃` and `K₃^w`: disproved under standard Lean axioms by `Papers.arxiv_2412_01712.not_soundness`, backed by 1-step counterexamples `Papers.arxiv_2412_01712.not_sound_idSubst`, `Papers.arxiv_2412_01712.not_sound_ddPi1`, and `Papers.arxiv_2412_01712.not_sound_ddPi2` (with non-vacuity witnesses `Papers.arxiv_2412_01712.nonvacuous_neutralStructure`, `Papers.arxiv_2412_01712.nonvacuous_derivableSound`, and sharp 28-rule soundness `Papers.arxiv_2412_01712.soundness_soundFragment`). Downstream results not formalized (depend on refuted Theorem 1): None (Lemmas 2–8 and Theorem 2 are purely syntactic and formalized in full).

## Formalization Notes

1. **Lemma 1 (`main.tex:258-260`, `arXiv:2412.01712`)**: Under the paper's neutral free semantics (`main.tex:195-253`; non-vacuity witness `Papers.arxiv_2412_01712.nonvacuous_neutralStructure`), a definite description `ιx φ` with no unique denotation makes `t = ιx φ` evaluate to `½` (`unknown`). In `emptyPredStructure` (where `I(E) = {0}` and `I(P₀) = ∅`), `0 = ιx P₀(x)` has value `½` while `P₀(0)` has value `0`. Consequently:
   - `(L→)` evaluates to `½ → 0 = ½ ≠ 1` in both `K₃` and `K₃^w` (`Papers.arxiv_2412_01712.not_valid_lambertImp`).
   - `(L←)` evaluates to `0 → ½ = ½ ≠ 1` in `K₃^w` (`Papers.arxiv_2412_01712.not_valid_lambertConv_weak`).
   - When `φ` contains a non-denoting free parameter (e.g. `paramBody = R₀(x, 1)` with `1 ∉ I(E)`), `(L←)` evaluates to `½ → ½ = ½ ≠ 1` even in `K₃` (`Papers.arxiv_2412_01712.not_valid_lambertConv_strong`).
   - In the remaining case — `(L←)` in `K₃` with parameter-free `φ` (or all free parameters denoting in `I(E)`) — validity holds and is proved in `Papers.arxiv_2412_01712.evalStrong_lambertConv_of_params_mem` and `Papers.arxiv_2412_01712.valid_lambertConv_strong_of_param_free`.

2. **Theorem 1 (`main.tex:570-572`, `arXiv:2412.01712`)**: Three primitive rules of Figures 4–5 do not preserve bisequent validity (`main.tex:333-342`), refuting literal soundness (`Papers.arxiv_2412_01712.not_soundness`), because bisequents allow `½` formulas simultaneously in `Δ` and `Π`:
   - `(| ⇒ =)` (`main.tex:468-471`) derives `⇒ P₀(1) | 0 = 1, P₀(0) ⇒` in 1 step from axioms, falsified on `emptyDomStructure` where all three atoms take value `½` (`Papers.arxiv_2412_01712.not_sound_idSubst`).
   - `(| ι ⇒ 1)` (`main.tex:512-514`) derives `E 0 ⇒ P₀(0) | 0 = ιx P₀(x) ⇒` in 1 step from Axiom 4, falsified on `emptyPredStructure` where `E 0 = 1`, `P₀(0) = 0`, and `0 = ιx P₀(x) = ½` (`Papers.arxiv_2412_01712.not_sound_ddPi1`).
   - `(| ι ⇒ 2)` (`main.tex:525-528`) derives `E 0, E 1 ⇒ 0 = 1 | P₀(0), 1 = ιx P₀(x) ⇒` in 1 step from Axiom 4, falsified on `twoElemTruePredStructure` where `0 = 1 = 0`, `P₀(0) = 1`, and `1 = ιx P₀(x) = ½` (`Papers.arxiv_2412_01712.not_sound_ddPi2`).
   - Omitting these three rules yields the 28-rule fragment `DerivableSound` (non-vacuity witness `Papers.arxiv_2412_01712.nonvacuous_derivableSound`), which is proved sound in both `K₃` and `K₃^w` (`Papers.arxiv_2412_01712.soundness_soundFragment`).

3. **Lemma 6 (`main.tex:731-733`, `arXiv:2412.01712`)**: While all four weakening rules are height-preserving admissible (`weaken_hp`) and all four contraction rules are admissible (`structural_rules_admissible`), right contraction `(⇒ C |)` is not height-preserving in `K₃`: the witness `contrB₂` is derivable at height 4 (`derivableH_contrB₂`), whereas its contraction `contrB` has no derivation of height `≤ 4` (`Papers.arxiv_2412_01712.not_hp_contrDelta`). The height loss stems from the non-height-preserving invertibility of `(⇒ ι |)` (Note 4).

4. **Lemma 7 (`main.tex:740-742`, `arXiv:2412.01712`)**: All propositional rules, `(⇒ ∀ |)`, `(| ⇒ ∀)`, `(| E ⇒)`, `(⇒ E |)`, `(E Tr₁)`, and `(E Tr₂)` are height-preserving invertible (`PropInvertibilityLeft`, `PropInvertibilityRight`). The two definite-description introduction rules `(⇒ ι |)` and `(| ⇒ ι)` are not height-preserving invertible because `c = ιx φ` is an atomic formula eligible for Axioms 1–2: both `0 = ιx P₀(x), E 0 ⇒ 0 = ιx P₀(x) | ⇒` and `0 = ιx P₀(x), E 0 ⇒ | ⇒ 0 = ιx P₀(x)` are derivable at height 0, whereas their first premises have no height-0 derivation (`Papers.arxiv_2412_01712.not_hp_invertible_ddDelta`, `Papers.arxiv_2412_01712.not_hp_invertible_ddSigma`). Both rules are plainly invertible (`invert_ddDelta`, `invert_ddSigma`), which suffices for plain contraction (Lemma 6) and cut admissibility (Theorem 2).
