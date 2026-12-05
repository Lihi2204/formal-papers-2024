# Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way (`arXiv:2402.13324`)

A complete, self-contained Lean 4 (`v4.36.0`) formalization of Samuel Bouaziz--Ermann and Garazi
Muguruza, *"Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way"* (`arXiv:2402.13324`),
proving every compiled definition, lemma, proposition, and theorem in `main.tex`
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including
full self-contained proofs of both imported pillars cited by the paper (Theorem 2 from
Barhoush–Salvail 2023 and Theorem 3 from Kretschmer 2021).

## Source & Attribution

- **Title**: *Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way*
- **Author(s)**: Samuel Bouaziz--Ermann, Garazi Muguruza
- **Copyright**: Copyright © 2024 Samuel Bouaziz--Ermann, Garazi Muguruza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13324 (`arXiv:2402.13324`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Off-Promise Queries in Algorithm 2 (`main.tex:475-501`, `arXiv:2402.13324`)

In the proof of Lemma 2 (`main.tex:443-558`, `arXiv:2402.13324`), Proposition 1 defines the
fixed-threshold preimage promise language `ℒ = (ℒ_yes, ℒ_no)` (Equations (3)–(4),
`main.tex:375-381`) with completeness threshold `1 - negl(λ)` and soundness threshold `1 - 1/λ`,
and Algorithm 2 (`main.tex:475-487`) performs a bit-by-bit prefix search querying a `PromiseBQP`
decider `A` on `(1^{ℓ(λ)}, x₀ || 0, y)` at each step to conclude Equation (5) (`main.tex:498-501`).

Because `ℒ` is a promise problem with a non-empty off-promise gap `ℒ_⊥` (prefixes whose best
extension hits `y` with probability strictly between `1 - 1/λ` and `1 - negl(λ)`), an arbitrary
`PromiseBQP` decider `A` for `ℒ` is unconstrained on `ℒ_⊥`. In particular, a valid zero-error
decider can accept an off-promise prefix `(1^λ, 0, y) ∈ ℒ_⊥` whose only moderate-probability
extension (`00`) is itself off-promise, and then reject `(1^λ, 00, y) ∈ ℒ_⊥`, steering Algorithm 2
onto a leaf (`01`) whose output probability for `y` is `0`.

- **Compiling counterexample (standard Lean axioms):**
  `Papers.arxiv_2402_13324.algorithm2_offPromise_counterexample` in
  `Papers/arxiv_2402_13324/PDOWFLanguage.lean` constructs concrete QPT algorithms
  `counterexampleOWF` (with `Pr[F_λ(00) = 1] = 1 - 2^{-(λ+1)}`, `Pr[F_λ(01) = 1] = 0`,
  `Pr[F_λ(10) = 1] = Pr[F_λ(11) = 1] = 1`) and `counterexampleDecider` such that for every `λ ≥ 2`:
  1. `counterexampleDecider` decides `preimageLanguage trivialOracle (fun _ => 2) (fun _ => 1) counterexampleOWF 0`
     with zero error (`1` on `ℒ_yes`, `0` on `ℒ_no`),
  2. `(λ, ε, [true]) ∈ ℒ_yes`, while `(λ, [false], [true])` and `(λ, [false, false], [true])` both
     lie in `ℒ_⊥`,
  3. `counterexampleDecider` deterministically accepts `(λ, ε, [true])` and `(λ, [false], [true])`
     and deterministically rejects `(λ, [false, false], [true])`, so Algorithm 2 outputs
     `[false, true]`, for which `Pr[F_λ([false, true]) = [true]] = 0`, refuting Equation (5).
- **Repaired separation proving Proposition 1:**
  Replacing the fixed threshold pair `(1 - negl(λ), 1 - 1/λ)` with prefix-length-dependent sliding
  thresholds `a_i = 1 - (2i + 1)/(8 m(λ))` and `b_i = 1 - (2i + 3)/(8 m(λ)) = a_{i+1}` yields the
  repaired promise language `slidingPreimageLanguage` (`ℒ^step` in `Defs.lean`). Because
  `b_i = a_{i+1}`, every query step either preserves a `b_i`-good preimage in the `0`-branch or
  keeps the `1`-branch at least `a_i`-good (so every off-promise answer still maintains the sliding
  invariant), and the gap `a_i - b_i = 1/(4 m(λ))` remains inverse-polynomial so `ℒ^step` still
  belongs to `PromiseQMA^O`. Both halves are proved in `Papers/arxiv_2402_13324/PDOWFToSeparation.lean`:
  - `Papers.arxiv_2402_13324.slidingPreimageLanguage_mem_promiseQMA` (`ℒ^step ∈ PromiseQMA^O`),
  - `Papers.arxiv_2402_13324.slidingPreimageLanguage_not_mem_promiseBQP` (`ℒ^step ∉ PromiseBQP^O`),
  establishing **Proposition 1** (`promiseBQPOracle_ne_promiseQMAOracle_of_existsPDOWF` and
  `promiseBQP_ne_promiseQMA_of_existsPDOWF`) unconditionally without any weakening.

## Module Structure

| Module | Role |
| :--- | :--- |
| `QuantumOracle.lean` | Uniform hybrid quantum oracle algorithms (`QPTAlgorithm`), pure-state generators (`QPTStateGenerator`), `QuantumOracle`, and branch-distance / unitary-stability bounds. |
| `Defs.lean` | Paper definitions: Haar state measure `haarStateMeasure`, `IsPRS` / `ExistsPRS` (Definition 1), `IsLogOutput` / `ExistsShortPRS`, `IsPDOWF` / `ExistsPDOWF` (Definition 2), `PromiseQMAOracle` (Definition 3), `PromiseBQPOracle` (Definition 4), `preimageLanguage` (`ℒ`), and `slidingPreimageLanguage` (`ℒ^step`). |
| `Concentration.lean` | Bernoulli Hoeffding bounds, bounded i.i.d. Chebyshev bound, and Haar coordinate anti-concentration / box-probability bounds (`haar_box_prob_le`). |
| `GaussianConcentration.lean` | Pisier's Gaussian Lipschitz concentration and dimension-free product-of-spheres concentration (`product_sphere_lipschitz_concentration`). |
| `Combinators.lean`, `CombinatorsRep.lean`, `CombinatorsSeq.lean` | Uniform QPT combinators: register sanitization, measure-and-reset, `measureInputThenRun`, `repeatCall` / `amplifyBQP`, `seqTwoCalls`, `adaptiveBitLoop`, and `singleSampleGen`. |
| `PDOWFLanguage.lean` | Lemma 1 (`preimageLanguage_mem_promiseQMA`) and the Algorithm 2 off-promise counterexample (`algorithm2_offPromise_counterexample`). |
| `PDOWFToSeparation.lean` | Repaired sliding-threshold `PromiseQMA` membership, `PromiseBQP` non-membership, and Proposition 1. |
| `ShortPRSToPDOWFHelpers.lean`, `ShortPRSToPDOWFPseudo.lean`, `ShortPRSToPDOWF.lean` | Full proof of Theorem 2 (`exists_pdowf_of_existsShortPRS`, `existsPDOWF_of_existsShortPRS`, adapted from Barhoush–Salvail 2023). |
| `KretschmerOracleDefs.lean`, `KretschmerOracleBounds.lean`, `KretschmerOracleGadgets.lean`, `KretschmerOracleHadamard.lean`, `KretschmerOracleQMA.lean` | Kretschmer's state-reflection + classical-decision quantum oracle, finite-level Lipschitz bounds, Hadamard-test tomography, and almost-sure `PromiseBQP^O = PromiseQMA^O`. |
| `KretschmerOraclePRS.lean`, `KretschmerOracle.lean` | Uniform PRS state generator `kretschmerPRSGen`, BBBV single-key query-weight bound, level-`λ` concentration, and Theorem 3 (`exists_kretschmer_oracle`). |
| `Main.lean` | Theorem 4 (`main_theorem`), Theorem 1 (`main_theorem_informal`), and non-degenerate non-vacuity witnesses. |

## Paper-to-Lean Correspondence

| Source statement (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 1 (`main.tex:277-289`) | `IsPRS`, `ExistsPRS`, `IsLogOutput`, `ExistsShortPRS` (`Defs.lean`) | Source parameterizes by `n(λ)`-qubit keyed family `{|φ_k⟩}_{k ∈ {0,1}^λ}` and oracle `O`; Lean binds `(O : QuantumOracle) (n : ℕ → ℕ) (φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (n lam))` with zero extra hypotheses. | Efficient uniform QPT generation (`QPTStateGenerator.Prepares`) plus negligible multi-copy distinguishing advantage against Haar-random `|ν⟩ ← ℋ_{n(λ)}` for all polynomials `t` and QPT adversaries `A`; `IsLogOutput c n` captures `n(λ) = ⌊c log₂ λ⌋` (`2^{n(λ)} ∈ [λ^c/2, λ^c]`). | `Qubits` (`Cslib`), `Negligible` (`Cslib`), `haarStateMeasure`, `QPTAlgorithm`, `QPTStateGenerator`, `stateTensorPow`. | Non-vacuous via `nonvacuity_isLogOutput`, `nonvacuity_kretschmerPRSGen_bell`, and `nonvacuity_existsPRS`; genuine Haar measure on `Qubits n`. | `FAITHFUL` |
| Definition 2 (`main.tex:294-313`) | `IsPDOWF`, `ExistsPDOWF`, `evalOWF`, `owfOutputProb`, `owfInversionProb` (`Defs.lean`) | Source specifies QPT `F : {0,1}^{m(λ)} → {0,1}^{ℓ(λ)}` with `μ(λ) = O(λ^{-c})` (`c > 0`); Lean binds `O m ℓ μ F` plus standard unary-polytime domain/range schedule conditions `polyTime_m`, `polyTime_ℓ`, `m_pos_eventually`, `qWidth_zero`, `output_length`. | Existence of `K_λ ⊆ {0,1}^{m(λ)}` of density `≥ 1 - μ(λ)` with `1 - negl(λ)` output concentration and negligible inversion probability against all classical-input QPT inverters. | `QPTAlgorithm`, `Negligible` (`Cslib`), `ComputableInPolyTime` (`CslibFrontier`), `PMF.uniformOfFintype` (`CslibFrontier`). | Matches Equations (1) and (2) verbatim; `IsPDOWF` constructed genuinely from any short PRS in `exists_pdowf_of_existsShortPRS`. | `FAITHFUL` |
| Theorem 2 (`main.tex:319-322`) | `exists_pdowf_of_existsShortPRS`, `existsPDOWF_of_existsShortPRS` (`ShortPRSToPDOWF.lean`) | Source assumes `(c log λ)`-PRSs with `c > 12`; Lean binds `(O : QuantumOracle) {c : ℝ} (hc : 12 < c) (h : ExistsShortPRS O c)`. | Produces a `μ`-PD-OWF `F : {0,1}^{ℓ(λ)} → {0,1}^{ℓ(λ)}` with `λ^{c/6}/2 ≤ ℓ(λ) ≤ λ^{c/6}` eventually and `μ(λ) = O(λ^{-(c/12 - 1)})`, proved unconditionally from Barhoush–Salvail's construction. | `ExistsShortPRS`, `IsPDOWF`, `ExistsPDOWF`, `haar_box_prob_le`, `bs23OWF`. | Relativizes cleanly to arbitrary `O : QuantumOracle`; proved completely under standard Lean axioms without megatheorems. | `GENERALIZES` |
| Definition 3 (`main.tex:327-334`) | `PromiseQMAOracle`, `PromiseQMA` (`Defs.lean`) | Source defines `PromiseQMA` on `{0,1}^*` promise problems; Lean generalizes to any `(O : QuantumOracle) {α : Type} (enc : α ↪ List Bool)` with `PromiseProblem α` from `Cslib`. | Existence of a QPT verifier `V` achieving completeness `≥ 2/3` on some unit witness `|ψ⟩` for `yes` instances and soundness `≤ 1/3` for all unit witnesses on `no` instances. | `Cslib.Complexity.PromiseProblem`, `QPTAlgorithm`, `Qubits`. | Non-vacuous via `nonvacuity_promiseBQP_and_promiseQMA` on a binary promise problem with nonempty `yes`, `no`, and off-promise sets. | `GENERALIZES` |
| Definition 4 (`main.tex:336-343`) | `PromiseBQPOracle`, `PromiseBQP` (`Defs.lean`) | Source defines `PromiseBQP` on `{0,1}^*` promise problems; Lean generalizes to any `(O : QuantumOracle) {α : Type} (enc : α ↪ List Bool)`. | Existence of a classical-input QPT algorithm `A` (`A.qWidth = 0`) accepting `yes` instances with probability `≥ 2/3` and `no` instances with probability `≤ 1/3`. | `Cslib.Complexity.PromiseProblem`, `QPTAlgorithm`. | Non-vacuous via `nonvacuity_promiseBQP_and_promiseQMA`; `promiseBQPOracle_subset_promiseQMAOracle` holds unconditionally. | `GENERALIZES` |
| Theorem 3 (`main.tex:345-353`) | `exists_kretschmer_oracle`, `ae_promiseBQP_eq_promiseQMA_kretschmerOracle`, `ae_existsPRS_kretschmerOracle` (`KretschmerOracleQMA.lean`, `KretschmerOracle.lean`) | No external hypotheses; pure existential theorem. | Existence of a quantum oracle `O` such that `PromiseBQPOracle O enc = PromiseQMAOracle O enc` for every type `α` and encoding `enc : α ↪ List Bool`, and `ExistsPRS O id`. | `QuantumOracle`, `PromiseBQPOracle`, `PromiseQMAOracle`, `ExistsPRS`, `kretschmerOracle`, `kretschmerPRSGen`, `product_sphere_lipschitz_concentration`. | Proved in full under standard Lean axioms via Pisier's Gaussian concentration, Hadamard-test tomography, and BBBV sensitivity bounds. | `GENERALIZES` |
| Lemma 1 (`main.tex:388-441`) | `preimageLanguage_mem_promiseQMA` (`PDOWFLanguage.lean`) | Source assumes a PD-OWF `F` and its fixed-threshold preimage language `ℒ`; Lean binds `(O : QuantumOracle) (m ℓ : ℕ → ℕ) (μ : ℕ → ℝ) (F : QPTAlgorithm)`, `IsPDOWF O m ℓ μ F`, and `(ε : ℕ → NNReal)` with `Negligible ε`. | `preimageLanguage O m ℓ F ε ∈ PromiseQMAOracle O encPreimageInstance`, witnessed by the `2λ`-repetition verifier (`Algorithm 1`). | `preimageLanguage`, `PromiseQMAOracle`, `repeatCall`, `measureInputThenRun`. | Handles all small `λ` via finite-table / `2λ`-repetition verification with genuine completeness `≥ 2/3` and soundness `≤ 1/3`; relativizes to arbitrary `O`. | `GENERALIZES` |
| Lemma 2 & Equation (5) (`main.tex:443-558`) | `algorithm2_offPromise_counterexample` (`PDOWFLanguage.lean`), `slidingPreimageLanguage_mem_promiseQMA`, `slidingPreimageLanguage_not_mem_promiseBQP` (`PDOWFToSeparation.lean`) | Source assumes `F` is a PD-OWF and claims Algorithm 2 inverts `F` using any `PromiseBQP` decider for `ℒ` (Equation (5)). | Counterexample disproves Equation (5) on `ℒ` via off-promise `ℒ_⊥` queries; repaired `slidingPreimageLanguage` (`ℒ^step`) satisfies both `ℒ^step ∈ PromiseQMA^O` and `ℒ^step ∉ PromiseBQP^O` for every `IsPDOWF`. | `preimageLanguage`, `slidingPreimageLanguage`, `IsPDOWF`, `counterexampleOWF`, `counterexampleDecider`, `adaptiveBitLoop`, `amplifyBQP`. | Disproof and repair both proved strictly under standard Lean axioms with concrete QPT witnesses; see `## Formalization Notes`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Proposition 1 (`main.tex:369-372`) | `promiseBQPOracle_ne_promiseQMAOracle_of_existsPDOWF`, `promiseBQP_ne_promiseQMA_of_existsPDOWF` (`PDOWFToSeparation.lean`) | Source assumes existence of a PD-OWF; Lean binds `(O : QuantumOracle) (h : ExistsPDOWF O)` (and specializes to `trivialOracle`). | `PromiseBQPOracle O encBits ≠ PromiseQMAOracle O encBits` (and `PromiseBQP encBits ≠ PromiseQMA encBits`), via `pushforwardPromise encPreimageInstance (slidingPreimageLanguage O m ℓ F)`. | `ExistsPDOWF`, `PromiseBQPOracle`, `PromiseQMAOracle`, `slidingPreimageLanguage`, `pushforwardPromise`. | Unconditional consequence of repaired `ℒ^step` separation; relativizes cleanly to arbitrary `O`. | `GENERALIZES` |
| Theorem 4 (`main.tex:359-363`) | `main_theorem` (`Main.lean`) | No hypotheses. | `∃ O : QuantumOracle, ExistsPRS O id ∧ ∀ c : ℝ, 12 < c → ¬ ExistsShortPRS O c`. | `QuantumOracle`, `ExistsPRS`, `ExistsShortPRS`. | Combines `exists_kretschmer_oracle`, `existsPDOWF_of_existsShortPRS`, and `promiseBQPOracle_ne_promiseQMAOracle_of_existsPDOWF` directly under standard Lean axioms. | `FAITHFUL` |
| Theorem 1 (`main.tex:216-221`) | `main_theorem_informal` (`Main.lean`) | No hypotheses. | `∃ O : QuantumOracle, ExistsPRS O id ∧ (∀ c : ℝ, 12 < c → ¬ ExistsShortPRS O c) ∧ ¬ ExistsPDOWF O`. | `QuantumOracle`, `ExistsPRS`, `ExistsShortPRS`, `ExistsPDOWF`. | Captures both the informal theorem statement (`main.tex:218-221`) and the PD-OWF non-existence claim in §1 (`main.tex:216`). | `FAITHFUL` |
