# Conway's Cosmological Theorem and Automata Theory (`arXiv:2409.20341`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization of every definition, lemma, theorem, automaton table,
and periodic-table entry in Pierre Lairez and Aleksandr Storozhenko, *"Conway's cosmological
theorem and automata theory"* (`arXiv:2409.20341v1`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero `native_decide`.

## Source & Attribution

- **Title**: *Conway's cosmological theorem and automata theory*
- **Author(s)**: Pierre Lairez, Aleksandr Storozhenko
- **Copyright**: Copyright © 2024 Pierre Lairez, Aleksandr Storozhenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.20341v1 (`arXiv:2409.20341v1`); DOI: https://doi.org/10.1080/00029890.2025.2549225
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

| Paper item | Lean declaration (`Papers.arxiv_2409_20341.*`) | Summary |
| :--- | :--- | :--- |
| Section 2 (`FST`, composition, powers, filters, `Multi`, `Mark`, `Scissors`, `Cnt_k`) | `FST`, `FST.comp`, `FST.pow`, `FST.translates_comp_iff`, `FST.translates_multi_iff`, `FST.translates_mark_iff`, `FST.translates_scissors_iff`, `FST.translates_counter_iff` | Finite-state transducer semantics and `Cslib` bridges (`Transducer.lean`). |
| Theorem 1 (One-Day Theorem) | `one_day_theorem` | No word in the image of `audioactivePNat` contains `aaaa` (`Audioactive.lean`). |
| Section 3.1–3.2 (projection, splittings, atoms, uniqueness) | `audioactivePNat_iterate_projSym_comm`, `exists_atomic_splitting`, `atomic_splitting_unique`, `existsUnique_atomic_splitting` | Day-two `ℕ+ → A` commutation and unique atomic splitting (`Audioactive.lean`). |
| Figures 6–7 (`Audio`, `Audio_+`) & Lemma 2 | `audioTransducer`, `audioPlusTransducer`, `translates_audio_iff`, `translates_audioPlus_iff`, `isSplitting_iff_mem_inputLang_pow` | 28-state transducers and splitting characterization via `Audio_+^n` (`AudioTransducer.lean`). |
| Theorem 3 (Splitting Theorem), Tables 1–2, optimality witness `3 ◇ 133` | `splitting_theorem`, `splittingDFA`, `splittingRecognizer_equiv`, `isSplitting_iff_mem_splittingDFA`, `optimalityWitness_mem_pow_eight`, `optimalityWitness_not_mem_pow_nine` | Exact 21-state splitting recognizer `Splitting`, fixed point at `n = 9`, and optimality witness (`Splitting.lean`). |
| Lemma 4, Table 3 (`Atom`), infinitude of atoms, `AtomicF` identity | `atom_recognizer_correct`, `atomDFA`, `atomDFA_toRecognizer_equiv`, `infinitely_many_atoms`, `atomicFactorTransducer`, `atomicFactor_comp_audio_equiv` | Exact 26-state atom recognizer `Atom`, `(332)^n` family, and `AtomicF ∘ Audio ≡ AtomicF ∘ Audio ∘ AtomicF` (`Atoms.lean`). |
| Figure 8 minimal DFAs `D_1`–`D_9` (sizes `43, 138, 266, 409, 534, 592, 570, 513, 430`) | `cosmoDFA_1`–`cosmoDFA_9`, `cosmoStep_1_sound`–`cosmoStep_9_sound` | Kernel-verified Day 1–9 over-approximation chain via 3-phase bucketed Cuckoo certificates (`CosmoDFAs1.lean`–`CosmoCert9.lean`). |
| Appendix: 94-element periodic table `E` | `Element`, `periodicElements`, `commonElements`, `transuranicElements`, `periodicElements_card`, `element_word_isAtom`, `element_derivation_splits`, `periodicElements_surjective_atomicFactor` | All 92 common (`H`–`U`) and 2 transuranic (`Np`, `Pu`) elements with kernel-verified Appendix derivations (`PeriodicTable.lean`). |
| Equation (2) & `E_n = E` stabilization | `dayNAtomicFactors_eq_periodicElements`, `atomicFactor_audio_25_equiv_24`, `atomicFactor_audio_ge_24_equiv` | Exhaustive acyclic `D_9` 15-step collapse into `E` (`D9Collapse.lean`) and `AtomicF ∘ Audio^25 ∘ Src ≡ AtomicF ∘ Audio^24 ∘ Src` (`Cosmological.lean`). |
| Theorem 5 (Cosmological Theorem) & Section 1 `ℕ+^*` statement | `cosmological_theorem`, `cosmological_theorem_pnat`, `intro_example_55555` | Every word `x ∈ DayOne` after `n ≥ 24` derivations (and every `w : List ℕ+` after `n ≥ 26` derivations) splits into atoms in `E` (`Cosmological.lean`). |

## Module Structure

- `Papers/arxiv_2409_20341.lean`: top-level umbrella re-exporting all submodules.
- `Papers/arxiv_2409_20341/Transducer.lean`: general `FST` algebra and `Cslib` automata bridges.
- `Papers/arxiv_2409_20341/Audioactive.lean`: audioactive sequences, One-Day Theorem, splittings, and unique atomic decomposition.
- `Papers/arxiv_2409_20341/AudioTransducer.lean`: 28-state `Audio` and `Audio_+` transducers and Lemma 2.
- `Papers/arxiv_2409_20341/CertEngine.lean`: bit-packed `NatTree` compact DFAs and 17-state Mealy step verifier.
- `Papers/arxiv_2409_20341/SplittingCerts1.lean`, `SplittingCerts2.lean`, `Splitting.lean`: Table 1–2 DFAs, fixed-point bisimulation certificates, and Theorem 3.
- `Papers/arxiv_2409_20341/Atoms.lean`: Table 3 `Atom` recognizer, 58-state bisimulation proof, Lemma 4, and `AtomicF`.
- `Papers/arxiv_2409_20341/CosmoStepEngine.lean`: 4-slot-per-bucket 2-choice Cuckoo hash set (`Bucket4Set`) and 3-phase `CosmoStepCert` soundness theorem.
- `Papers/arxiv_2409_20341/CosmoDFAs1.lean`, `CosmoDFAs2.lean`: exact Figure 8 minimal DFAs `D_1`–`D_9`.
- `Papers/arxiv_2409_20341/CosmoCert12.lean`, `CosmoCert3.lean`–`CosmoCert9.lean`: kernel-verified Day 1–9 step certificates.
- `Papers/arxiv_2409_20341/PeriodicTable.lean`: 94-element periodic table and Appendix derivation proofs.
- `Papers/arxiv_2409_20341/D9Collapse.lean`: acyclic DFS exhaustion of all 439 words of `D_9` and 15-step decay into `E`.
- `Papers/arxiv_2409_20341/Cosmological.lean`: Equation (2), Theorem 5, `ℕ+^*` Cosmological Theorem, and ground witnesses.

## Upstream Dependencies

- **Mathlib**: `Language`, `List`, `Finset`, `PNat`, `Fintype`, and standard finite/combinatorial APIs.
- **Cslib**: `Cslib.Computability.Automata.Transducers.Transducer`, `Cslib.Computability.Automata.Acceptors.Acceptor`, `Cslib.Computability.Automata.DA.Basic`, `Cslib.Computability.Languages.MyhillNerode` (bridged directly in `Transducer.lean` via `FST.instCslibTransducer`, `FST.instCslibAcceptor`, `FST.toEpsilonNFA`, and `FST.dfaToCslib`).
