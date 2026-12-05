module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kahlil Dozier, Justin Beltran, Kylie Berg,
   Hugo Matousek, Loqman Salamatian, Ethan Katz-Bassett, Dan Rubenstein, "Technical Report:
   Toward Applying Quantum Computing to Network Verification", arXiv:2410.17184,
   https://arxiv.org/abs/2410.17184, DOI: https://doi.org/10.1145/3696348.3696891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.PhaseOracle
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Papers.arxiv_2410_17184.Defs
import CslibFrontier.Computability.QueryComplexity.Randomized.Nisan
import CslibFrontier.Computability.QueryComplexity.Threshold
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Grover Unstructured Search for Network Verification

Formalization of Sections 3, 4, and 5.1 of `arXiv:2410.17184` (*Technical Report: Toward
Applying Quantum Computing to Network Verification*):

- **Quadratic speedup for arbitrary NWV instances** (`main.tex:206, 215, 235`): for any `n`-bit
  `NWVInstance` with `k ≥ 1` violating inputs, `T = ⌊π / (4θ)⌋ ≤ (π / 4) √(2^n / k)` Grover
  iterates achieve success probability at least `1 - k / 2^n`, and unknown-count search
  (`Cslib.Quantum.randomGrover` / `Cslib.Quantum.orSearch`) succeeds in `O(2^(n/2))` queries
  without knowing `k`.
- **Classical vs. quantum unstructured search separation** (`main.tex:206`): exact deterministic
  complexity `2^n` and bounded-error randomized lower bound `2^n / 3` for deciding unstructured
  search (`Cslib.BitString.threshold (2 ^ n) 1`), contrasted with the `8 √(2^n) + 8` quantum
  upper bound and BBBV `Ω(√(2^n))` lower bound.
- **Reversible verifier-to-phase-oracle compilation** (`main.tex:215, 235`): any classical
  reversible circuit computing `P.oracle` compiles via `Cslib.Quantum.GateCode.phaseOracleCodes`
  to the quantum phase-marking oracle `(-1)^{P.oracle x}` in superposition.
- **Concrete numerical speedup comparisons** (`main.tex:206`): exact verification of the paper's
  `n = 32` and `n = 48` runtime bounds.
- **Small-input Grover analysis and Footnote 1** (`main.tex:315, 334`): monotonicity of the
  Grover rotation angle in the solution ratio `k / N` (with concrete refutation of inverse
  proportionality) and exact success probability `1 / 2` for `N = 4, k = 2` (contrasted with
  `1` for `N = 4, k = 1`).

## Main results

- `Papers.arxiv_2410_17184.NWVInstance.grover_multi_solution_success`
- `Papers.arxiv_2410_17184.NWVInstance.grover_unique_solution_success`
- `Papers.arxiv_2410_17184.NWVInstance.unknownCount_randomGrover_success`
- `Papers.arxiv_2410_17184.NWVInstance.unknownCount_orSearch_spec`
- `Papers.arxiv_2410_17184.NWVInstance.eval_phaseOracleCodes_of_verifier`
- `Papers.arxiv_2410_17184.classical_unstructured_search_lower_bound`
- `Papers.arxiv_2410_17184.quantum_unstructured_search_lower_bound`
- `Papers.arxiv_2410_17184.groverRotationAngle_strictMono_ratio`
- `Papers.arxiv_2410_17184.groverRotationAngle_not_antitone`
- `Papers.arxiv_2410_17184.grover_four_two_successProb`
-/

public section

namespace Papers.arxiv_2410_17184

open Cslib.BitString Cslib.Quantum Cslib.QueryComplexity Finset Real

namespace NWVInstance

variable {Net Exec : Type*} {n : ℕ}

/-- **Multi-solution Grover speedup for NWV** (Sections 3 and 4, `main.tex:206, 215, 235`):
for any `n`-bit NWV instance with `k = P.solutionCount ≥ 1` violating inputs, running
`T = P.optimalGroverIterates` Grover iterates achieves success probability at least
`1 - k / 2^n` using `T ≤ (π / 4) * √(2^n / k)` oracle evaluations. -/
theorem grover_multi_solution_success (P : NWVInstance Net Exec n)
    (hk : 1 ≤ P.solutionCount) :
    1 - (P.solutionCount : ℝ) / (2 ^ n : ℝ) ≤ P.groverSuccessProb P.optimalGroverIterates ∧
      (P.optimalGroverIterates : ℝ) ≤
        Real.pi / 4 * Real.sqrt ((2 ^ n : ℝ) / (P.solutionCount : ℝ)) := by
  set θ := P.groverAngle
  set T := P.optimalGroverIterates
  have hN0 : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hk0 : (0 : ℝ) < P.solutionCount := by exact_mod_cast hk
  have hs : Real.sin θ = Real.sqrt ((P.solutionCount : ℝ) / (2 ^ n : ℕ)) := P.sin_groverAngle
  have hθ0 : 0 < θ := P.groverAngle_pos hk
  have hθpi : θ ≤ Real.pi / 2 := P.groverAngle_le_pi_div_two
  have hsinθ : Real.sin θ ≤ θ := Real.sin_le hθ0.le
  have hT1 : (T : ℝ) ≤ Real.pi / (4 * θ) := P.optimalGroverIterates_le
  have hT2 : Real.pi / (4 * θ) < (T : ℝ) + 1 := P.lt_optimalGroverIterates_add_one
  refine ⟨?_, ?_⟩
  · rw [P.groverSuccessProb_eq_sin_sq]
    set y := (2 * (T : ℝ) + 1) * θ
    have hy1 : y ≤ Real.pi / 2 + θ := by
      have hmul : (T : ℝ) * (4 * θ) ≤ Real.pi := (le_div_iff₀ (by positivity)).mp hT1
      nlinarith
    have hy2 : Real.pi / 2 - θ < y := by
      have hmul : Real.pi < ((T : ℝ) + 1) * (4 * θ) := (div_lt_iff₀ (by positivity)).mp hT2
      nlinarith
    have hcos : Real.cos y ^ 2 ≤ Real.sin θ ^ 2 := by
      rw [← Real.sin_pi_div_two_sub]
      have h1 : Real.sin (Real.pi / 2 - y) ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθpi (by linarith)
      have h2 : -Real.sin θ ≤ Real.sin (Real.pi / 2 - y) := by
        rw [← Real.sin_neg]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      nlinarith
    have hsin_sq : Real.sin θ ^ 2 = (P.solutionCount : ℝ) / (2 ^ n : ℝ) := by
      rw [hs, Real.sq_sqrt (by positivity)]
      norm_cast
    rw [hsin_sq] at hcos
    nlinarith [Real.sin_sq_add_cos_sq y]
  · have hsin_pos : 0 < Real.sin θ := by
      rw [hs]
      exact Real.sqrt_pos.mpr (by positivity)
    calc
      (T : ℝ) ≤ Real.pi / (4 * θ) := hT1
      _ ≤ Real.pi / (4 * Real.sin θ) := by gcongr
      _ = Real.pi / 4 * Real.sqrt ((2 ^ n : ℝ) / (P.solutionCount : ℝ)) := by
        rw [hs]
        have hinv : (Real.sqrt ((P.solutionCount : ℝ) / (2 ^ n : ℕ)))⁻¹ =
            Real.sqrt ((2 ^ n : ℝ) / (P.solutionCount : ℝ)) := by
          rw [← Real.sqrt_inv, inv_div]
          norm_cast
        calc
          Real.pi / (4 * Real.sqrt ((P.solutionCount : ℝ) / (2 ^ n : ℕ)))
              = Real.pi / 4 * (Real.sqrt ((P.solutionCount : ℝ) / (2 ^ n : ℕ)))⁻¹ := by
                ring
          _ = Real.pi / 4 * Real.sqrt ((2 ^ n : ℝ) / (P.solutionCount : ℝ)) := by
                rw [hinv]

/-- **Unique-solution Grover speedup for NWV** (`main.tex:206`): when `n ≥ 1` and `x` is the
unique violating `n`-bit input, `Cslib.Quantum.grover` finds `equivFin n x` with probability at
least `1 - 2^(-n)` in at most `(π / 4) √(2^n)` queries, recalling `Cslib.Quantum.grover_success`. -/
theorem grover_unique_solution_success (P : NWVInstance Net Exec n) (hn : 1 ≤ n)
    {x : Cslib.BitString n} (hx : P.oracle x = true) (huniq : P.solutionCount = 1) :
    1 - ((2 ^ n : ℕ) : ℝ)⁻¹ ≤
      Cslib.Quantum.regProb
        (Cslib.Quantum.run (Cslib.Quantum.grover (2 ^ n)) (Cslib.Quantum.uniform (2 ^ n))
          P.indexedOracle ⌊Real.pi / (4 * Cslib.Quantum.groverAngle (2 ^ n))⌋₊)
        (Cslib.BitString.equivFin n x) ∧
      (⌊Real.pi / (4 * Cslib.Quantum.groverAngle (2 ^ n))⌋₊ : ℝ) ≤
        Real.pi * Real.sqrt (2 ^ n : ℕ) / 4 := by
  have h2 : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  rw [P.indexedOracle_eq_marked_of_unique hx huniq]
  exact Cslib.Quantum.grover_success h2 (Cslib.BitString.equivFin n x)

/-- **Unknown-count Grover search for NWV** (`main.tex:215, 235`): without prior knowledge of the
number of violating inputs `k`, `Cslib.Quantum.randomGrover` uses at most `√(2^n)` queries and
returns a violating input with probability at least `1 / 4` whenever at least one violation
exists. -/
theorem unknownCount_randomGrover_success (P : NWVInstance Net Exec n)
    (hex : ∃ x : Cslib.BitString n, P.oracle x = true) :
    ‖Cslib.Quantum.randomGroverInit (2 ^ n) (Nat.sqrt (2 ^ n) + 1)‖ = 1 ∧
      (Nat.sqrt (2 ^ n) : ℝ) ≤ Real.sqrt (2 ^ n : ℕ) ∧
      (1 / 4 : ℝ) ≤ ∑ i with P.indexedOracle i = true,
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (Cslib.Quantum.randomGrover (2 ^ n) (Nat.sqrt (2 ^ n) + 1))
            (Cslib.Quantum.randomGroverInit (2 ^ n) (Nat.sqrt (2 ^ n) + 1))
            P.indexedOracle (Nat.sqrt (2 ^ n)))
          i := by
  have hN : 0 < 2 ^ n := by positivity
  obtain ⟨hnorm, hq, hprob⟩ := Cslib.Quantum.randomGrover_search hN
  exact ⟨hnorm, hq, hprob P.indexedOracle (P.exists_indexedOracle_iff.mpr hex)⟩

/-- **Unknown-count quantum decision for NWV** (`main.tex:215, 235`): `Cslib.Quantum.orSearch`
decides whether an `n`-bit NWV instance has any violating input with two-sided error at most
`1 / 3` using at most `8 √(2^n) + 8` oracle queries. -/
theorem unknownCount_orSearch_spec (P : NWVInstance Net Exec n) :
    ‖Cslib.Quantum.orSearchInit (2 ^ n)‖ = 1 ∧
      ((Cslib.Quantum.orRange (2 ^ n) + Cslib.Quantum.orRange (2 ^ n) : ℕ) : ℝ) ≤
        8 * Real.sqrt (2 ^ n : ℕ) + 8 ∧
      |Cslib.Quantum.measureProb
          (Cslib.Quantum.run (Cslib.Quantum.orSearch (2 ^ n)) (Cslib.Quantum.orSearchInit (2 ^ n))
            P.indexedOracle (Cslib.Quantum.orRange (2 ^ n) + Cslib.Quantum.orRange (2 ^ n)))
          (Cslib.Quantum.orAccept (2 ^ n)) -
        Cslib.BitString.bitVal ℝ (Cslib.threshold (2 ^ n) 1 P.indexedOracle)| ≤ 1 / 3 := by
  have hN : 0 < 2 ^ n := by positivity
  obtain ⟨hnorm, hq, herr⟩ := Cslib.Quantum.orSearch_spec hN
  exact ⟨hnorm, hq, herr P.indexedOracle⟩

/-- **Phase-oracle compilation of a reversible NWV verifier circuit** (Sections 3 and 4,
`main.tex:215, 235`): if a classical reversible gate sequence `gs` on `m ≥ n` qubits computes
`P.oracle` into output qubit `t < m` (with zero-initialized ancilla qubits `j ≥ n`), then the
compiled quantum circuit `GateCode.phaseOracleCodes gs t` applies the phase `(-1)^{P.oracle x}`
in superposition across all `2^n` inputs. -/
theorem eval_phaseOracleCodes_of_verifier (P : NWVInstance Net Exec n) {m t : ℕ}
    (hnm : n ≤ m) (ht : t < m) {gs : List Cslib.Quantum.GateCode}
    (hcls : Cslib.Quantum.GateCode.IsClassical m gs)
    (hcomp : ∀ y : Fin m → Bool, (∀ j, n ≤ j → Cslib.Quantum.readBit y j = false) →
      Cslib.Quantum.readBit (Cslib.Quantum.GateCode.classicalRun gs y) t =
        P.oracle (fun i : Fin n => y ⟨i.1, lt_of_lt_of_le i.2 hnm⟩))
    (ψ : Cslib.Quantum.Qubits m) (y : Fin m → Bool)
    (hanc : ∀ j, n ≤ j → Cslib.Quantum.readBit y j = false) :
    (Cslib.Quantum.Circuit.eval
        (Cslib.Quantum.Circuit.ofCodes m (Cslib.Quantum.GateCode.phaseOracleCodes gs t)) ψ).ofLp y =
      (if P.oracle (fun i : Fin n => y ⟨i.1, lt_of_lt_of_le i.2 hnm⟩) then -1 else 1) *
        ψ.ofLp y := by
  rw [Cslib.Quantum.Circuit.eval_ofCodes_phaseOracleCodes hcls ht ψ y, hcomp y hanc]

end NWVInstance

/-- **Classical vs. quantum unstructured search complexity** (Section 3, `main.tex:206`):
for an `n`-bit unstructured search space (`N = 2^n` inputs), deciding whether any input evaluates
to `1` (`Cslib.threshold (2 ^ n) 1`) has:
1. exact deterministic query complexity `2^n`,
2. bounded-error (`ε = 1/3`) classical randomized query complexity at least `2^n / 3`, and
3. quantum query complexity at most `8 √(2^n) + 8` via `Cslib.Quantum.orSearch`. -/
theorem classical_unstructured_search_lower_bound (n : ℕ) :
    Cslib.DecisionTree.complexity (Cslib.threshold (2 ^ n) 1) = 2 ^ n ∧
      2 ^ n ≤ 3 * Cslib.QueryComplexity.randomizedComplexity (1 / 3)
        (Cslib.threshold (2 ^ n) 1) ∧
      ((Cslib.Quantum.orRange (2 ^ n) + Cslib.Quantum.orRange (2 ^ n) : ℕ) : ℝ) ≤
        8 * Real.sqrt (2 ^ n : ℕ) + 8 := by
  have hbs : Cslib.QueryComplexity.blockSensitivity (Cslib.threshold (2 ^ n) 1) = 2 ^ n :=
    Cslib.QueryComplexity.blockSensitivity_threshold_one_right
  have hdet_le : Cslib.DecisionTree.complexity (Cslib.threshold (2 ^ n) 1) ≤ 2 ^ n := by
    simpa [Fintype.card_fin] using
      Cslib.DecisionTree.complexity_le_card (Cslib.threshold (2 ^ n) 1)
  have hdet_ge : 2 ^ n ≤ Cslib.DecisionTree.complexity (Cslib.threshold (2 ^ n) 1) := by
    have h0 := Cslib.QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_randomizedComplexity
      (ε := 0) (Cslib.threshold (2 ^ n) 1)
    rw [hbs, Cslib.QueryComplexity.randomizedComplexity_zero] at h0
    norm_num at h0
    exact_mod_cast h0
  have hrand : 2 ^ n ≤ 3 * Cslib.QueryComplexity.randomizedComplexity (1 / 3)
      (Cslib.threshold (2 ^ n) 1) := by
    calc
      2 ^ n = Cslib.QueryComplexity.blockSensitivity (Cslib.threshold (2 ^ n) 1) := hbs.symm
      _ ≤ 3 * Cslib.QueryComplexity.randomizedComplexity (1 / 3) (Cslib.threshold (2 ^ n) 1) :=
        Cslib.QueryComplexity.blockSensitivity_le_three_mul_randomizedComplexity
          (Cslib.threshold (2 ^ n) 1)
  have hN : 0 < 2 ^ n := by positivity
  obtain ⟨_, hq, _⟩ := Cslib.Quantum.orSearch_spec hN
  exact ⟨le_antisymm hdet_le hdet_ge, hrand, hq⟩

/-- **BBBV quantum optimality for `n`-bit unstructured search**: any quantum query algorithm
identifying a unique marked `n`-bit input with probability `≥ 2/3` requires `Ω(2^(n/2))` queries
(`(2^n - 2) ≤ 144 T^2`), recalling `Cslib.Quantum.card_sub_two_le`. -/
theorem quantum_unstructured_search_lower_bound {W : Type*} [Fintype W] (n : ℕ)
    (U : ℕ → Cslib.Quantum.State (2 ^ n) W →ₗᵢ[ℂ] Cslib.Quantum.State (2 ^ n) W)
    {ψ₀ : Cslib.Quantum.State (2 ^ n) W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z : Fin (2 ^ n),
      (2 / 3 : ℝ) ≤ Cslib.Quantum.regProb (Cslib.Quantum.run U ψ₀ (Cslib.Quantum.marked z) T) z) :
    ((2 ^ n : ℕ) : ℝ) - 2 ≤ 144 * (T : ℝ) ^ 2 :=
  Cslib.Quantum.card_sub_two_le U hψ₀ T hsucc

/-- **Section 3 numerical speedup comparison for `n = 32`** (`main.tex:206`):
with `10 ms` per classical check, testing half of the `2^32` inputs takes `2^31 / 100` seconds
(between 248 and 250 days, "just under 250 days"), while `2^16` quantum iterations at `1 s` each
take strictly between 18 and 19 hours ("slightly over 18 hours"), and `(π / 4) √(2^32) < 2^16`. -/
theorem speedup_example_n32 :
    (248 * 86400 : ℝ) < (2 ^ 31 : ℝ) / 100 ∧
      (2 ^ 31 : ℝ) / 100 < (250 * 86400 : ℝ) ∧
      (18 * 3600 : ℝ) < (2 ^ 16 : ℝ) ∧
      (2 ^ 16 : ℝ) < (19 * 3600 : ℝ) ∧
      Real.pi / 4 * Real.sqrt (2 ^ 32 : ℝ) < (2 ^ 16 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hsq : Real.sqrt (2 ^ 32 : ℝ) = (2 ^ 16 : ℝ) := by
    rw [show (2 ^ 32 : ℝ) = (2 ^ 16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  have hpi : Real.pi < 4 := by linarith [Real.pi_lt_four]
  nlinarith

/-- **Section 3 numerical speedup comparison for `n = 48`** (`main.tex:206`):
with `10 ms` per classical check, testing half of the `2^48` inputs takes `2^47 / 100` seconds,
which lies strictly between `44,627` and `44,628` 365-day years (roughly a factor of 10 smaller
than the "just under 450,000 years" printed on `main.tex:206`, which corresponds to `100 ms` per
check), while `2^24` quantum iterations at `1 s` each take between 194 and 195 days ("194 days"),
and `(π / 4) √(2^48) < 2^24`. -/
theorem speedup_example_n48 :
    (44627 * 365 * 86400 : ℝ) < (2 ^ 47 : ℝ) / 100 ∧
      (2 ^ 47 : ℝ) / 100 < (44628 * 365 * 86400 : ℝ) ∧
      (194 * 86400 : ℝ) < (2 ^ 24 : ℝ) ∧
      (2 ^ 24 : ℝ) < (195 * 86400 : ℝ) ∧
      Real.pi / 4 * Real.sqrt (2 ^ 48 : ℝ) < (2 ^ 24 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hsq : Real.sqrt (2 ^ 48 : ℝ) = (2 ^ 24 : ℝ) := by
    rw [show (2 ^ 48 : ℝ) = (2 ^ 24 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  nlinarith

/-- **Grover rotation angle is strictly increasing in the solution ratio `k / N`**
(Section 5.1, Footnote 1, `main.tex:334`): if `k₁ / N₁ < k₂ / N₂` with `k₁ ≤ N₁`, `k₂ ≤ N₂`,
and `0 < N₁, N₂`, then `2 * searchAngle N₁ k₁ < 2 * searchAngle N₂ k₂`. -/
theorem groverRotationAngle_strictMono_ratio {N₁ N₂ k₁ k₂ : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hk₁ : k₁ ≤ N₁) (hk₂ : k₂ ≤ N₂)
    (hratio : (k₁ : ℝ) / (N₁ : ℝ) < (k₂ : ℝ) / (N₂ : ℝ)) :
    2 * Cslib.Quantum.searchAngle N₁ k₁ < 2 * Cslib.Quantum.searchAngle N₂ k₂ := by
  have h1 : (k₁ : ℝ) / (N₁ : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hk₁) (Nat.cast_nonneg _)
  have h2 : (k₂ : ℝ) / (N₂ : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hk₂) (Nat.cast_nonneg _)
  have hsq : Real.sqrt ((k₁ : ℝ) / N₁) < Real.sqrt ((k₂ : ℝ) / N₂) :=
    Real.sqrt_lt_sqrt (by positivity) hratio
  have hlt : Real.arcsin (Real.sqrt ((k₁ : ℝ) / N₁)) <
      Real.arcsin (Real.sqrt ((k₂ : ℝ) / N₂)) := by
    apply Real.arcsin_lt_arcsin
    · linarith [Real.sqrt_nonneg ((k₁ : ℝ) / N₁)]
    · exact hsq
    · exact Real.sqrt_le_one.mpr h2
  have _ : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
  have _ : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
  simpa [Cslib.Quantum.searchAngle] using mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 2)

/-- **Formalization note on Section 5.1, Footnote 1** (`main.tex:334`):
Footnote 1 states that the Grover rotation angle is "inversely proportional to the ratio of
solution inputs to the space of all inputs." In fact, `2 * searchAngle N k = 2 arcsin √(k / N)`
is strictly increasing in `k / N` (while the optimal iteration count `≈ (π / 4) √(N / k)` is
inversely proportional to `√(k / N)`). Concrete counterexample at `N = 4`: raising the ratio
from `1 / 4` to `2 / 4` strictly increases the rotation angle from `π / 3` to `π / 2`. -/
theorem groverRotationAngle_not_antitone :
    ((1 : ℝ) / 4 < (2 : ℝ) / 4) ∧
      2 * Cslib.Quantum.searchAngle 4 1 = Real.pi / 3 ∧
      2 * Cslib.Quantum.searchAngle 4 2 = Real.pi / 2 ∧
      2 * Cslib.Quantum.searchAngle 4 1 < 2 * Cslib.Quantum.searchAngle 4 2 := by
  have h1 : Cslib.Quantum.searchAngle 4 1 = Real.pi / 6 := by
    rw [Cslib.Quantum.searchAngle]
    have hval : Real.sqrt ((1 : ℕ) / (4 : ℕ) : ℝ) = Real.sin (Real.pi / 6) := by
      rw [Real.sin_pi_div_six]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hval, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have h2 : Cslib.Quantum.searchAngle 4 2 = Real.pi / 4 := by
    rw [Cslib.Quantum.searchAngle]
    have hval : Real.sqrt ((2 : ℕ) / (4 : ℕ) : ℝ) = Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      have hsq : ((2 : ℕ) / (4 : ℕ) : ℝ) = (Real.sqrt 2 / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hsq, Real.sqrt_sq (by positivity)]
    rw [hval, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  refine ⟨by norm_num, by linarith, by linarith, by linarith [Real.pi_pos]⟩

/-- **Exact standard Grover probability for `N = 4, k = 2`** (Section 5.1, `main.tex:315, 334`):
for any 2-bit NWV instance (`N = 4` headers) with `k = 2` marked solutions (such as `"00"` and
`"10"` in `main.tex:315`), the Grover half-angle is `π / 4`, so after EVERY iterate count
`t : ℕ` (including `t = 1`), exact standard Grover yields success probability `1 / 2` (`50%`,
rather than `75%`). -/
theorem grover_four_two_successProb {Net Exec : Type*} (P : NWVInstance Net Exec 2)
    (hk : P.solutionCount = 2) (t : ℕ) :
    P.groverSuccessProb t = 1 / 2 := by
  rw [P.groverSuccessProb_eq_sin_sq]
  have hang : P.groverAngle = Real.pi / 4 := by
    have hsin : Real.sin P.groverAngle = Real.sin (Real.pi / 4) := by
      rw [P.sin_groverAngle, hk, Real.sin_pi_div_four]
      have hsq : ((2 : ℕ) : ℝ) / ((2 ^ 2 : ℕ) : ℝ) = (Real.sqrt 2 / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hsq, Real.sqrt_sq (by positivity)]
    exact Real.injOn_sin
      ⟨by linarith [P.groverAngle_nonneg, Real.pi_pos], P.groverAngle_le_pi_div_two⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      hsin
  rw [hang]
  have hcos : Real.cos (2 * ((2 * (t : ℝ) + 1) * (Real.pi / 4))) = 0 := by
    have hrew : 2 * ((2 * (t : ℝ) + 1) * (Real.pi / 4)) = (t : ℝ) * Real.pi + Real.pi / 2 := by
      ring
    rw [hrew, Real.cos_add_pi_div_two]
    simp [Real.sin_nat_mul_pi]
  have hdouble := Real.cos_two_mul' ((2 * (t : ℝ) + 1) * (Real.pi / 4))
  have hpyth := Real.sin_sq_add_cos_sq ((2 * (t : ℝ) + 1) * (Real.pi / 4))
  linarith

/-- **Exact standard Grover probability for `N = 4, k = 1`**: in contrast to `k = 2`, a unique
marked 2-bit header has half-angle `π / 6` and reaches exact success probability `1` (`100%`)
after `t = 1` Grover iterate. -/
theorem grover_four_one_successProb_one {Net Exec : Type*} (P : NWVInstance Net Exec 2)
    (hk : P.solutionCount = 1) :
    P.groverSuccessProb 1 = 1 := by
  rw [P.groverSuccessProb_eq_sin_sq]
  have hang : P.groverAngle = Real.pi / 6 := by
    have hsin : Real.sin P.groverAngle = Real.sin (Real.pi / 6) := by
      rw [P.sin_groverAngle, hk, Real.sin_pi_div_six]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    exact Real.injOn_sin
      ⟨by linarith [P.groverAngle_nonneg, Real.pi_pos], P.groverAngle_le_pi_div_two⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      hsin
  rw [hang]
  have harg : (2 * (1 : ℕ) + 1) * (Real.pi / 6) = Real.pi / 2 := by norm_num; ring
  rw [harg, Real.sin_pi_div_two]
  norm_num

end Papers.arxiv_2410_17184
