# Lower Bounds for Set-Blocked Clauses Proofs (`arXiv:2401.11266`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emre Yolcu, *"Lower bounds for set-blocked clauses proofs"*
(`arXiv:2401.11266`), proved completely and unconditionally under standard Lean axioms.

## Main Results

All definitions, lemmas, claims, and theorems from the compiled source (`main.tex`), including all
cited supporting lemmas (`[BT21, Lemma 5.2]`, `[YH23, Lemma 3.15]`, `[YH23, Lemma 5.1]`, and
Cook's / Buss–Thapen's polynomial-size `ER` upper bound for `BPHP_n`), are proved unconditionally
in `namespace Papers.arxiv_2401_11266` built directly on `Cslib.Logic.PL.Literal` and
`Cslib.Logic.PL.ClauseSet`:

1. **Theorem 1 (`sbc_lower_bound_bphp`, `thm:SBC-lower-bound`)**: The bit pigeonhole principle
   `BPHP_n` requires `SBC⁻` proofs of size at least `2^(n / 128)`.
2. **Theorem 2 (`rat_separated_from_sbc`, `thm:RAT-from-SBC`)**: There exists a family of
   unsatisfiable formulas `Γ_n = 𝒢(BPHP_{max 2 n})` of polynomial size admitting `RAT⁻` proofs of
   size `≤ 40 * (max 2 n)^4` while requiring `SBC⁻` proofs of size `≥ 2^(n / 128)`.
3. **Theorem 3 (`ger_separated_from_sbc`, `thm:GER-from-SBC`)**: There exists a family of
   unsatisfiable formulas `Δ_n = 𝒦(BPHP_{max 2 n})` of polynomial size admitting `GER⁻` proofs of
   size `≤ 40 * (max 2 n)^4` while requiring `SBC⁻` proofs of size `≥ 2^(n / 128)`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2401_11266` | Root export module |
| `Papers.arxiv_2401_11266.Defs` | Clause sets, partial assignments, projections, `Res`, `ER`, `BC`, `RAT`, `SBC`, `GER`, `⁻` variants, proof sizes |
| `Papers.arxiv_2401_11266.ProofSystems` | Soundness, `SBC⁻` preprocessing (`wlog_sbc_preprocesses`), `BC` and `SBC` projection lemmas |
| `Papers.arxiv_2401_11266.Restrictions` | Resolution under restrictions (`resolution_under_restrictions`), `2^(|var(Γ)| + 1)` completeness bound |
| `Papers.arxiv_2401_11266.ERNormalization` | Variable-normalized clean `ER` proofs (`er_normalize`) |
| `Papers.arxiv_2401_11266.BitPigeonhole` | `BPHP_n`, resolution and `SBC⁻` width lower bounds, `SBC⁻` exponential size lower bound (Theorem 1) |
| `Papers.arxiv_2401_11266.CookPHP` | Cook's polynomial-size `ER` refutation of unary `PHP_{m+1, m}` |
| `Papers.arxiv_2401_11266.BitPigeonholeER` | Binary-to-unary encoding and `sizeER (bphp n) ≤ 40 * n^4` |
| `Papers.arxiv_2401_11266.RATSeparation` | Transformation `𝒢(Γ)`, `RAT⁻` upper bound, `SBC⁻` lower bound, Theorem 2 |
| `Papers.arxiv_2401_11266.GERSeparation` | Transformations `ℐ_m(Γ)` and `𝒦(Γ)`, `GER⁻` upper bound, Claim `beta'_satisfies_xu_sbcs`, `SBC⁻` lower bound, Theorem 3, non-vacuity witnesses |

## Statement Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2401_11266.*`) |
| :--- | :--- |
| Definition: Resolution proof (`L508-516`) | `IsResProof`, `sizeRes` |
| Lemma `thm:resolution-under-restrictions` (`L526-529`) | `resolution_under_restrictions` |
| Definition `def:extension-clauses` (`L544-551`) | `extensionClauses` |
| Definition: Extension (`L553-559`) | `IsExtensionSeq`, `IsExtension` |
| Definition: Extended resolution proof (`L561-567`) | `IsERProof`, `sizeER` |
| Definition `def:blocked-clause` (`L576-581`) | `IsBC`, `IsBlockedClause` |
| Definition `def:resolution-asymmetric-tautology` (`L583-588`) | `IsRAT`, `IsRATClause` |
| Definition `def:set-blocked-clause` (`L590-596`) | `IsSBC`, `IsSBCClause` |
| Definition: `BC` / `RAT` / `SBC` proofs (`L606-615`) | `IsBCProof`, `IsRATProof`, `IsSBCProof`, `Is*NoNewVarProof`, `size*NoNew` |
| Definition `def:blocked-extension` (`L636-643`) | `IsBlockedExtension` |
| Definition: `GER` proof (`L645-651`) | `IsGERProof`, `IsGERNoNewVarProof`, `sizeGERNoNew` |
| Lemma `thm:WLOG-SBC-preprocesses` (`L711-715`) | `wlog_sbc_preprocesses`, `wlog_sbc_preprocesses_proof` |
| Lemma `thm:resolution-width-lower-bound-for-BPHP` (`L748-752`) | `resolution_width_lower_bound_bphp` |
| Lemma `thm:SBC-width-lower-bound-for-BPHP` (`L758-761`) | `sbc_width_lower_bound_bphp` |
| Theorem `thm:SBC-size-lower-bound-for-BPHP` (`L792-794`) | `sbc_size_lower_bound_bphpPow` |
| Theorem 1 `thm:SBC-lower-bound` (`L379-382`) | `sbc_lower_bound_bphp` |
| Lemma `thm:projection-easy-for-RAT` (`L887-890`) | `projection_easy_for_rat` |
| Definition `def:projection` (`L895-901`) | `proj` |
| Lemma `thm:BC-characterization-projection` (`L908-911`) | `isBC_iff_satisfiesFormula_proj` |
| Lemma `thm:SBC-projection-onto-literal` (`L917-922`) | `IsSBC.satisfiesFormula_proj` |
| Lemma `thm:projection-hard-for-SBC` (`L974-977`) | `projection_hard_for_sbc` |
| Theorem `thm:separation-RAT-from-SBC` (`L1073-1076`) | `separation_rat_from_sbc` |
| Theorem 2 `thm:RAT-from-SBC` (`L388-392`) | `rat_separated_from_sbc` |
| Lemma `thm:guarding-blocked-pair-easy-for-GER` (`L1132-1135`) | `guarding_blocked_pair_easy_for_ger` |
| Claim `thm:beta'-satisfies-XU-SBCs` (`L1279-1285`) | `beta'_satisfies_xu_sbcs` |
| Lemma `thm:guarding-blocked-pair-hard-for-SBC` (`L1198-1203`) | `guarding_blocked_pair_hard_for_sbc` |
| Theorem `thm:separation-GER-from-SBC` (`L1390-1396`) | `separation_ger_from_sbc` |
| Theorem 3 `thm:GER-from-SBC` (`L394-398`) | `ger_separated_from_sbc` |

Non-degenerate joint-hypothesis witnesses are proved unconditionally in `nonvacuity_bphp4` and
`nonvacuity_sbc_and_matching`.

## Source & Attribution

- **Title**: *Lower bounds for set-blocked clauses proofs*
- **Author(s)**: Emre Yolcu
- **Copyright**: Copyright © 2024 Emre Yolcu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.11266 (`arXiv:2401.11266v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
