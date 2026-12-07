# Formalization of `arXiv:2402.19012`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Algorithmically Expressive, Always-Terminating Model for Reversible Computation* by Matteo Palazzo and Luca Roversi (`arXiv:2402.19012`), introducing the always-terminating reversible computational model `For_est` and proving its termination, reversibility, completeness with respect to Matos' `M-SRL` and primitive recursive functions ($\mathsf{PRF}$), and strict algorithmic expressiveness over `M-SRL`.

## Source & Attribution

- **Title**: *Algorithmically Expressive, Always-Terminating Model for Reversible Computation*
- **Author(s)**: Matteo Palazzo, Luca Roversi
- **Copyright**: Copyright © 2024 Matteo Palazzo, Luca Roversi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.19012 (`arXiv:2402.19012v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2402_19012` and are exported via `Papers/arxiv_2402_19012.lean`:

- `Papers/arxiv_2402_19012/Defs.lean`: Arithmetic and boolean expressions (`AExpr`, `BExpr`, Definition 1), `For_est` terms (`ForestTerm`, `dom`, `wdom`, `IsLiteralWF`, `IsWF`, Definition 2), syntactic inversion (`ForestTerm.inv`, Definition 3), states (`State`, `Config`, Definition 4), expression evaluation (`evalA`, `evalB`, Definition 5), extended syntax (`FExtBExpr`, `FExtTerm`, `evalExtB`, Definition 6), and leading variables (`ForestTerm.lead`, Notation 1).
- `Papers/arxiv_2402_19012/Semantics.lean`: Big-step operational semantics (`EvalFExt`, `EvalF`, Definitions 7–8 and Figure 3), derivation-size step-counted semantics (`EvalFExtStep`, `EvalFStep`), determinism (`evalFExt_deterministic`, `evalF_deterministic`, Remark 2.2), and introduction/inversion/induction lemmas for `fromTo` loops.
- `Papers/arxiv_2402_19012/Properties.lean`: Read-only variable preservation (`read_only_preservation`, Fact 1), termination (`forest_termination`, Theorem 1), reversibility (`forest_reversibility`, Theorem 2), and compiling witnesses for the literal source-formula edge cases documented below (`literal_fact1_counterexample`, `literal_termination_counterexample`, `literal_reversibility_counterexample`).
- `Papers/arxiv_2402_19012/MSRL.lean`: Matos' `M-SRL` syntax (`MSRLTerm`), semantics (`evalMSRLDir`, `evalMSRL`), step counts (`stepsMSRLDir`, `stepsMSRL`), reversibility (`msrl_reversibility`), translation into `For_est` (`IsTranslation`, `translateMSRLAvoid`, `translateMSRL`, Definition 9), simulation relation (`StateEquivOn`, `IsClean`, `Simulates`, `LiteralSimulates`, Notation 2, plus `literal_simulates_counterexample`), and completeness of `For_est` with respect to `M-SRL` (`forest_complete_wrt_msrl`, `forest_complete_wrt_msrl_translate`, Theorem 3).
- `Papers/arxiv_2402_19012/MSRLGadgets.lean`: Zero-garbage reversible `M-SRL` arithmetic and history-stack gadgets (`msrlMove`, `msrlRot90`, `msrlNeg2`, `msrlFlip`, `msrlDiv2`, `msrlShift`, `msrlCountTZBody`, `msrlCountTZFwd`, `msrlPushStack`) and Bennett uncomputation (`evalMSRL_bennett`), used to prove $\mathsf{PRF}$-completeness directly without external axioms.
- `Papers/arxiv_2402_19012/PRFCompleteness.lean`: Unconditional $\mathsf{PRF}$-completeness of `M-SRL` (`msrl_prf_complete`) and `For_est` (`forest_prf_complete` over Mathlib's multi-ary `Nat.Primrec'`, and `forest_prf_complete_unary` over Mathlib's unary `Primrec`, Corollary 1), plus the definition of weak $\mathsf{PRF}$-soundness (`IsWeaklyPRFSound`, Remark after Corollary 1).
- `Papers/arxiv_2402_19012/Expressiveness.lean`: Concrete Remark 2.3 inversion witness (`remark23_example_fwd_and_bwd`), `O(1)`-time and `O(1)`-space sign computation (`signTerm`, Definition 10; `fact2_sign_complexity`, Fact 2), `minPosTerm` (Listing 1), `minNegTerm` (Listing 2), `minGenTerm` and `O(min(|m|, |n|))` minimum in `For_est` (`forest_optimal_minimum`, Proposition 1), single-variable obstinacy for `M-SRL` (`msrl_bounded_steps_is_translation`, `msrl_no_optimal_minimum_general`, `msrl_no_optimal_minimum`, Proposition 2), strict algorithmic expressiveness of `For_est` over `M-SRL` (`forest_strictly_more_expressive_than_msrl`, Theorem 4), and concrete non-degenerate witnesses (`minGen_witness_neg`, `minGen_witness_pos`).

## Result Correspondence

| Paper Item (`arXiv:2402.19012`) | Lean 4 Declaration (`Papers.arxiv_2402_19012.*`) |
| --- | --- |
| Def. 1 (`main.tex:530-540`) | `AExpr`, `BExpr`, `AExpr.dom`, `BExpr.dom` |
| Def. 2 (`main.tex:544-583`) | `ForestTerm`, `ForestTerm.dom`, `ForestTerm.wdom`, `ForestTerm.IsWF` |
| Def. 3 (`main.tex:589-608`) | `ForestTerm.inv`, `ForestTerm.inv_inv`, `ForestTerm.IsWF.inv` |
| Def. 4–5 (`main.tex:634-679`) | `State`, `Config`, `evalA`, `evalB` |
| Def. 6–8 (`main.tex:685-1011`) | `FExtBExpr`, `FExtTerm`, `EvalFExt`, `EvalF`, `EvalFStep` |
| Remark 2.2 (`main.tex:1019-1022`) | `evalFExt_deterministic`, `evalF_deterministic` |
| Remark 2.3 (`main.tex:1027-1030`) | `remark23Term`, `remark23_example_fwd_and_bwd` |
| Fact 1 (`main.tex:1048-1053`) | `read_only_preservation` |
| Theorem 1 (`main.tex:1055-1058`) | `forest_termination` |
| Theorem 2 (`main.tex:1077-1081`) | `forest_reversibility` |
| Notation 1 (`main.tex:1125-1135`) | `ForestTerm.lead`, `ForestTerm.lead_subset_wdom` |
| Def. 9 (`main.tex:1140-1154`) | `IsTranslation`, `translateMSRLAvoid`, `translateMSRL` |
| Notation 2 (`main.tex:1161-1174`) | `StateEquivOn`, `IsClean`, `Simulates` |
| Theorem 3 (`main.tex:1176-1179`) | `forest_complete_wrt_msrl`, `forest_complete_wrt_msrl_translate` |
| Corollary 1 (`main.tex:1216-1219`) | `forest_prf_complete`, `forest_prf_complete_unary` |
| Remark (`main.tex:1225-1227`) | `IsWeaklyPRFSound` |
| Theorem 4 (`main.tex:1237-1240`) | `forest_strictly_more_expressive_than_msrl` |
| Def. 10 & Fact 2 (`main.tex:1249-1275`) | `signTerm`, `signTerm_spec_steps`, `fact2_sign_complexity` |
| Listing 1 & Listing 2 (`main.tex:432-443, 1281-1291`) | `minPosTerm`, `minPosTerm_spec_steps`, `minNegTerm`, `minNegTerm_spec_steps` |
| Proposition 1 (`main.tex:1309-1312`) | `minGenTerm`, `forest_optimal_minimum` |
| Proposition 2 (`main.tex:1326-1329`) | `msrl_bounded_steps_is_translation`, `msrl_no_optimal_minimum` |

## Formalization Notes

Three minor formal discrepancies in `arXiv:2402.19012` (`main.tex`) were encountered during formalization. Each is repairable while preserving the intended mathematics and all examples in the paper; for each, we commit both a compiling counterexample to the literal formula and the proved repaired theorem:

1. **Loop bound independence in Definition 2 (`main.tex:570-582`)**: Clause 5 of Definition 2 requires `({i} ∪ Dom(e_u) ∪ Dom(e_v)) ∩ WDom(P) = ∅` (formalized literally as `ForestTerm.IsLiteralWF`), which does not exclude the loop counter `i` itself from appearing in the bound expressions `e_u` or `e_v` (for instance, when `WDom(P) = ∅`). Under the literal condition alone:
   - `from (i = 0 or 0) to (i = i + 1 or 0) { skip }` satisfies `IsLiteralWF` yet diverges from `i = 0`, contradicting the literal statement of Theorem 1 (`main.tex:1055-1058`); see `Papers.arxiv_2402_19012.literal_termination_counterexample`.
   - `from (i = i or 0) to (i = 2 or 0) { skip }` satisfies `IsLiteralWF` and maps `i = 0` to `i = 2`, while its syntactic inverse maps `i = 2` to `i = 2 ≠ 0`, contradicting the literal statement of Theorem 2 (`main.tex:1077-1081`); see `Papers.arxiv_2402_19012.literal_reversibility_counterexample`.
   - **Repair**: `ForestTerm.IsWF` adds the intended side condition `i ∉ e_u.dom ∧ i ∉ e_v.dom`. All programs in the paper (`sign`, `minPos`, `minNeg`, `minGen`, Remark 2.3, and the `M-SRL` translation) satisfy `ForestTerm.IsWF`, under which Theorems 1–4 and Corollary 1 hold unconditionally.

2. **Membership sign in Fact 1 (`main.tex:1051`)**: The prose of Fact 1 states that every non-failing interpretation preserves read-only variables (`x ∈ V \ WDom(P)`), whereas the displayed formula writes `∀ x ∉ (V \ WDom(P)), τ(x) = σ(x)` (which quantifies over `WDom(P)` instead of `V \ WDom(P)`). `Papers.arxiv_2402_19012.literal_fact1_counterexample` refutes the literal formula via `x += 1`, and `Papers.arxiv_2402_19012.read_only_preservation` proves the intended statement for `x ∉ P.wdom`.

3. **State name in Notation 2 (`main.tex:1171`)**: Clause 3 of Notation 2 (`σ ≃_P σ̂`) states that "`σ` is `⟦P⟧`-clean" rather than "`σ̂` is `⟦P⟧`-clean", whereas the proof of Theorem 3 (`main.tex:1187`) explicitly uses cleanliness of `σ̂` (`σ̂(i) = 0`). `Papers.arxiv_2402_19012.literal_simulates_counterexample` shows that Theorem 3 fails under `LiteralSimulates` (requiring cleanliness of `σ` instead of `σ̂`) for `for 0 { INC 1 }` when `σ = 0` and `σ̂(i) = 1`. Requiring cleanliness of `σ̂` (`Simulates`) yields Theorem 3 (`Papers.arxiv_2402_19012.forest_complete_wrt_msrl`).
