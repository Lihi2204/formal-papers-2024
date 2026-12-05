module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Everett, "On the use of dynamical
   systems in cryptography", arXiv:2405.03038, https://arxiv.org/abs/2405.03038. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Primitives.PRG.NextBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Crypto.Computational.OneWayToPRG
import CslibFrontier.Crypto.Computational.Stretch
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Tactic.PolyTime

/-!
# Section 2: Cryptographic Definitions and Foundational Reductions

Formalizes the cryptographic definitions and foundational statements of Section 2 (,
`main.tex:164-258`) of *On the use of dynamical systems in cryptography* (`arXiv:2405.03038`),
reusing the canonical uniform Turing-machine and game-based cryptography carriers from `Cslib` and
`CslibFrontier`:

- Definition 2.1 (`main.tex:189-193`): deterministic polynomial-time (`IsPolyTime`) and
  probabilistic polynomial-time (`IsPPTAlgorithm`) algorithms.
- Definition 2.2 (`main.tex:197-199`): negligible functions (`IsNegligible`), together with their
  equivalence to inverse-polynomial decay (`isNegligible_iff_inv_poly`).
- Definition 2.3 (, `main.tex:208-219`): pseudorandom generators
  (`IsPRG`), Yao's next-bit prediction bounds (`yao_distinguisher_le_sum_nextBit`,
  `yao_nextBit_to_distinguisher`, `main.tex:220`), and computational security of PRG-based XOR
  stream encryption (`main.tex:222`).
- Definition 2.4 (, `main.tex:230-240`): one-way functions (`IsOWF`), one-way
  permutations (`IsOWP`), and the existence of PRGs from any OWF/OWP (`main.tex:244`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_03038

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Definition 2.1: Polynomial-time and PPT algorithms (`main.tex:189-193`) -/

/-- A deterministic polynomial-time algorithm on binary strings `{0, 1}*`
(Definition 2.1, `main.tex:189-193`). -/
public abbrev IsPolyTime (f : List Bool → List Bool) : Prop :=
  ComputableInPolyTime f encBits encBits

/-- A probabilistic polynomial-time (PPT) algorithm indexed by the unary security parameter `n`
and a binary input string (Definition 2.1, `main.tex:192-193`). -/
public abbrev IsPPTAlgorithm {β : Type} (encOut : β ↪ List Bool)
    (A : ℕ → List Bool → ProbComp β) : Prop :=
  IsPPT encOut A

/-! ### Definition 2.2: Negligible functions (`main.tex:197-199`) -/

/-- A function `ε : ℕ → ℝ≥0` is negligible if it decays faster than every inverse polynomial
in the security parameter `n` (Definition 2.2, `main.tex:197-199`). -/
public abbrev IsNegligible (ε : ℕ → ℝ≥0) : Prop :=
  Cslib.Crypto.Negligible ε

/-- Equivalence between `IsNegligible` (superpolynomial decay) and the standard inverse-polynomial
characterization: for every positive polynomially bounded function `p`, eventually
`ε n < 1 / p n` (Definition 2.2, `main.tex:197-199`). -/
theorem isNegligible_iff_inv_poly (ε : ℕ → ℝ≥0) :
    IsNegligible ε ↔
      ∀ p : ℕ → ℕ, Cslib.PolynomiallyBounded p → (∀ n, 0 < p n) →
        ∃ N : ℕ, ∀ n > N, (ε n : ℝ) < 1 / (p n : ℝ) := by
  constructor
  · intro hε p hp hpos
    have hp2 : Cslib.PolynomiallyBounded (fun n => 2 * p n) := by fun_prop
    have hpos2 : ∀ n, 0 < 2 * p n := fun n => Nat.mul_pos (by decide) (hpos n)
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (hε.eventually_le_inv_polynomial hp2 hpos2)
    refine ⟨N, fun n hn => ?_⟩
    have hle := hN n (Nat.le_of_lt hn)
    have hpn : (0 : ℝ) < (p n : ℝ) := Nat.cast_pos.mpr (hpos n)
    have hlt : (1 : ℝ) / ((2 * p n : ℕ) : ℝ) < 1 / (p n : ℝ) := by
      push_cast
      rw [div_lt_div_iff₀ (by positivity) hpn]
      linarith
    exact lt_of_le_of_lt hle hlt
  · intro h
    rw [IsNegligible, negligible_iff]
    intro k δ hδ
    obtain ⟨m, hm⟩ := exists_nat_gt (δ⁻¹ : ℝ)
    let c : ℕ := max 1 m
    have hcpos : 0 < c := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m)
    let p : ℕ → ℕ := fun n => c * (n + 1) ^ k
    have hp : Cslib.PolynomiallyBounded p := by
      change Cslib.PolynomiallyBounded (fun n => c * (n + 1) ^ k)
      fun_prop
    have hpos : ∀ n, 0 < p n := fun n =>
      Nat.mul_pos hcpos (pow_pos (Nat.succ_pos n) k)
    obtain ⟨N, hN⟩ := h p hp hpos
    refine ⟨N + 1, fun n hn => ?_⟩
    have hlt := hN n (Nat.lt_of_succ_le hn)
    have hpn : (0 : ℝ) < (p n : ℝ) := Nat.cast_pos.mpr (hpos n)
    have hmul : (p n : ℝ) * (ε n : ℝ) < 1 := by
      rwa [lt_div_iff₀ hpn, mul_comm] at hlt
    have hnk : ((n : ℝ) ^ k) ≤ ((n + 1 : ℕ) : ℝ) ^ k := by
      gcongr
      exact_mod_cast Nat.le_succ n
    have hδpos : (0 : ℝ) < (δ : ℝ) := hδ
    have hc_gt : (δ : ℝ)⁻¹ < (c : ℝ) :=
      lt_of_lt_of_le hm (by exact_mod_cast le_max_right 1 m)
    have hstep : (c : ℝ) * ((n : ℝ) ^ k * (ε n : ℝ)) < 1 := by
      have h1 : (c : ℝ) * ((n : ℝ) ^ k * (ε n : ℝ)) ≤ (p n : ℝ) * (ε n : ℝ) := by
        have hpeq : (p n : ℝ) = (c : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k := by
          simp only [p, Nat.cast_mul, Nat.cast_pow]
        rw [hpeq, mul_assoc]
        gcongr
      exact lt_of_le_of_lt h1 hmul
    have hres : (n : ℝ) ^ k * (ε n : ℝ) < (δ : ℝ) := by
      have hc_real : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hcpos
      have h1 : (1 : ℝ) < (c : ℝ) * (δ : ℝ) := by
        have := (inv_lt_iff_one_lt_mul₀ hδpos).mp hc_gt
        linarith
      nlinarith
    exact_mod_cast hres

/-! ### Definition 2.3: Pseudorandom generators (`main.tex:208-222`) -/

/-- A pseudorandom generator with expansion factor `l` (Definition 2.3,
, `main.tex:208-219`). -/
public abbrev IsPRG (G : List Bool → List Bool) (l : ℕ → ℕ) : Prop :=
  Cslib.Crypto.PseudorandomGenerator G l

/-- A PRG's output distribution on uniform `n`-bit seeds is computationally indistinguishable from
the uniform distribution on `{0, 1}^{l(n)}` (`main.tex:212-216`). -/
theorem isPRG_indistinguishable {G : List Bool → List Bool} {l : ℕ → ℕ}
    (hG : IsPRG G l) :
    ComputationallyIndistinguishable (generatorEnsemble G)
      (fun n => Cslib.BitString.uniformList (l n)) :=
  hG.indistinguishable

/-- The expansion factor `l` of a PRG is polynomially bounded (`main.tex:209`). -/
theorem isPRG_expansion_polyBounded {G : List Bool → List Bool} {l : ℕ → ℕ}
    (hG : IsPRG G l) :
    ∃ c d : ℕ, ∀ n, l n ≤ c * (n + 1) ^ d :=
  hG.length_le

/-- Yao's next-bit characterization (distinguisher-to-predictor direction, `main.tex:220`):
any distinguisher's advantage is at most the sum of the next-bit prediction advantages across
positions. -/
theorem yao_distinguisher_le_sum_nextBit {Seed : Type*} [Fintype Seed] [Nonempty Seed] {m : ℕ}
    (G : PRG.Generator Seed (Fin m → Bool)) (D : PRG.Adversary (Fin m → Bool)) :
    G.advantage D ≤ ∑ i : Fin m, G.predictionAdvantage i (PRG.nextBitPredictor D i) :=
  G.advantage_le_sum_predictionAdvantage D

/-- Yao's next-bit characterization (predictor-to-distinguisher direction, `main.tex:220`):
any predictor for bit `i` induces a distinguisher with the same advantage. -/
theorem yao_nextBit_to_distinguisher {Seed : Type*} [Fintype Seed] [Nonempty Seed] {m : ℕ}
    (G : PRG.Generator Seed (Fin m → Bool)) (i : Fin m)
    (P : PRG.Adversary (Fin i → Bool)) :
    G.advantage (PRG.predictionTest i P) = G.predictionAdvantage i P :=
  G.advantage_predictionTest i P

/-- PRG-based XOR stream encryption (`main.tex:222`): XOR the PRG output `G s` bitwise with the
plaintext `msg`. -/
@[expose]
def prgXorEncrypt (G : List Bool → List Bool) (s msg : List Bool) : List Bool :=
  List.zipWith Bool.xor (G s) msg

/-- XOR stream encryption with `G s` is its own decryption when `msg.length ≤ (G s).length`. -/
theorem prgXorEncrypt_involutive (G : List Bool → List Bool) (s msg : List Bool)
    (hlen : msg.length ≤ (G s).length) :
    prgXorEncrypt G s (prgXorEncrypt G s msg) = msg := by
  apply List.ext_getElem
  · simp [prgXorEncrypt, hlen]
  · intro i hi₁ hi₂
    have hiG : i < (G s).length := lt_of_lt_of_le hi₂ hlen
    simp [prgXorEncrypt, List.getElem_zipWith]

/-- One-time ciphertext indistinguishability of PRG-based XOR encryption (`main.tex:222`):
under a PRG `G` with expansion `l`, encryptions of any two polynomial-time message families `m₀`,
`m₁` of length `l n` are computationally indistinguishable. -/
theorem prgXorEncrypt_indistinguishable {G : List Bool → List Bool} {l : ℕ → ℕ}
    (hG : IsPRG G l) {m₀ m₁ : ℕ → List Bool}
    (hm₀_poly : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁_poly : ComputableInPolyTime m₁ encUnary encBits)
    (hm₀_len : ∀ n, (m₀ n).length = l n)
    (hm₁_len : ∀ n, (m₁ n).length = l n) :
    ComputationallyIndistinguishable
      (fun n => (Cslib.BitString.uniformList n).map fun s => prgXorEncrypt G s (m₀ n))
      (fun n => (Cslib.BitString.uniformList n).map fun s => prgXorEncrypt G s (m₁ n)) := by
  have hind := hG.indistinguishable
  have hxor (m : ℕ → List Bool) (hm : ComputableInPolyTime m encUnary encBits) :
      ComputableInPolyTime (fun p : ℕ × List Bool => List.zipWith Bool.xor p.2 (m p.1))
        (encPair encUnary encBits) encBits := by
    have hp := ComputableInPolyTime.id' (encIn := encPair encUnary encBits)
    exact ComputableInPolyTime.bitsZipWithInput Bool.xor hp.snd' (hm.comp hp.fst')
  have h0 := hind.map (f := fun n pad => List.zipWith Bool.xor pad (m₀ n)) (hxor m₀ hm₀_poly)
  have h1 := hind.map (f := fun n pad => List.zipWith Bool.xor pad (m₁ n)) (hxor m₁ hm₁_poly)
  have heq0 :
      (fun n => (generatorEnsemble G n).map (fun pad => List.zipWith Bool.xor pad (m₀ n))) =
        (fun n => (Cslib.BitString.uniformList n).map fun s => prgXorEncrypt G s (m₀ n)) := by
    funext n
    simp [generatorEnsemble, prgXorEncrypt, PMF.map_comp, Function.comp_def]
  have heq1 :
      (fun n => (generatorEnsemble G n).map (fun pad => List.zipWith Bool.xor pad (m₁ n))) =
        (fun n => (Cslib.BitString.uniformList n).map fun s => prgXorEncrypt G s (m₁ n)) := by
    funext n
    simp [generatorEnsemble, prgXorEncrypt, PMF.map_comp, Function.comp_def]
  have hunif0 :
      (fun n => (Cslib.BitString.uniformList (l n)).map
        (fun pad => List.zipWith Bool.xor pad (m₀ n))) =
        (fun n => Cslib.BitString.uniformList (l n)) := by
    funext n
    rw [← hm₀_len n, Cslib.BitString.uniformList_map_zipWith_xor]
  have hunif1 :
      (fun n => (Cslib.BitString.uniformList (l n)).map
        (fun pad => List.zipWith Bool.xor pad (m₁ n))) =
        (fun n => Cslib.BitString.uniformList (l n)) := by
    funext n
    rw [← hm₁_len n, Cslib.BitString.uniformList_map_zipWith_xor]
  rw [heq0, hunif0] at h0
  rw [heq1, hunif1] at h1
  exact h0.trans h1.symm

/-! ### Definition 2.4: One-way functions and permutations (`main.tex:230-244`) -/

/-- A one-way function `f : {0, 1}* → {0, 1}*` (Definition 2.4, ,
`main.tex:230-240`). -/
public abbrev IsOWF (f : List Bool → List Bool) : Prop :=
  Cslib.Crypto.OneWay f

/-- A one-way permutation (bijective length-preserving OWF, `main.tex:244`). -/
public abbrev IsOWP (f : List Bool → List Bool) : Prop :=
  Cslib.Crypto.OneWayPermutation f

/-- Every one-way function implies the existence of a pseudorandom generator with arbitrary
polynomial-time stretch `n + k(n)` (HILL theorem; strengthens `main.tex:244`). -/
theorem exists_prg_of_owf {f : List Bool → List Bool} (hf : IsOWF f)
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary)
    (hpos : ∀ n, 0 < count n) :
    ∃ G : List Bool → List Bool, IsPRG G (fun n => n + count n) := by
  obtain ⟨G₁, hG₁⟩ := hf.exists_pseudorandomGenerator
  exact ⟨_, PRGStretch.pseudorandomGenerator hG₁ hcount hpos⟩

/-- If there exists a one-way permutation, then there exists a pseudorandom generator
(`main.tex:244`). -/
theorem exists_prg_of_owp {f : List Bool → List Bool} (hf : IsOWP f) :
    ∃ G : List Bool → List Bool, IsPRG G (fun n => n + 1) :=
  hf.oneWay.exists_pseudorandomGenerator

end Papers.arxiv_2405_03038
