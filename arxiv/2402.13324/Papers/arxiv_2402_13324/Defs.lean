module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2402_13324.QuantumOracle

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Definitions for arXiv:2402.13324

Core mathematical definitions from Samuel Bouaziz--Ermann and Garazi Muguruza,
*"Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way"* (`arXiv:2402.13324`, Section 2
and Section 3):

* `haarStateMeasure`: the Haar probability measure `ℋ_n` on `n`-qubit unit states (`main.tex:274`),
  constructed as the radial normalization pushforward of standard complex Gaussian vectors.
* `IsPRS`, `ExistsPRS`, `IsLogOutput`, `ExistsShortPRS`: pseudorandom quantum states and
  logarithmic-length short-PRSs (`def:prs`, `main.tex:277-291`).
* `IsPDOWF`, `ExistsPDOWF`: quantum pseudo-deterministic one-way functions (`def:QPD-OWF`,
  `main.tex:294-313`).
* `PromiseQMAOracle`, `PromiseQMA`, `PromiseBQPOracle`, `PromiseBQP`: relativized and
  unrelativized quantum promise complexity classes (`def:promiseQMA`, `def:promiseBQP`,
  `main.tex:327-343`).
* `preimageLanguage` and `slidingPreimageLanguage`: the fixed-threshold promise language of
  Proposition `pro:owf` (`main.tex:375-381`) and its sliding-threshold repair used to eliminate
  off-promise traps in Algorithm 2.
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib.Quantum Cslib.Complexity Cslib.Crypto Turing.MultiTapeTM
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal BigOperators

/-! ### Casting qubit registers and Haar measure on `n`-qubit states -/

/-- Linear isometric equivalence transporting qubit registers along an equality of widths. -/
noncomputable def castQubits {a b : ℕ} (h : a = b) : Qubits a ≃ₗᵢ[ℂ] Qubits b := by
  subst h
  exact LinearIsometryEquiv.refl ℂ (Qubits a)

theorem castQubits_refl (a : ℕ) (ψ : Qubits a) : castQubits rfl ψ = ψ := by
  rfl

/-- Product of i.i.d. standard real Gaussian pairs representing a standard complex Gaussian vector
on `ℂ^{2^n}`. -/
noncomputable def gaussCoordMeasure (n : ℕ) : Measure ((Fin n → Bool) → ℝ × ℝ) :=
  Measure.pi fun _ : Fin n → Bool => (gaussianReal 0 1).prod (gaussianReal 0 1)

theorem gaussCoordMeasure_eq (n : ℕ) :
    gaussCoordMeasure n =
      Measure.pi fun _ : Fin n → Bool => (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rfl

instance instIsProbabilityMeasureGaussCoord (n : ℕ) :
    IsProbabilityMeasure (gaussCoordMeasure n) := by
  unfold gaussCoordMeasure
  infer_instance

/-- Interpret real-imaginary coordinate pairs as a vector in `Qubits n`. -/
noncomputable def gaussToQubits (n : ℕ) (z : (Fin n → Bool) → ℝ × ℝ) : Qubits n :=
  WithLp.toLp 2 fun j => ((z j).1 : ℂ) + ((z j).2 : ℂ) * Complex.I

theorem gaussToQubits_ofLp (n : ℕ) (z : (Fin n → Bool) → ℝ × ℝ) (j : Fin n → Bool) :
    (gaussToQubits n z).ofLp j = ((z j).1 : ℂ) + ((z j).2 : ℂ) * Complex.I := by
  rfl

theorem continuous_gaussToQubits (n : ℕ) : Continuous (gaussToQubits n) := by
  unfold gaussToQubits
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n → Bool => ℂ)).comp ?_
  refine continuous_pi fun j => ?_
  have h1 : Continuous fun z : (Fin n → Bool) → ℝ × ℝ => ((z j).1 : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_fst.comp (continuous_apply j))
  have h2 : Continuous fun z : (Fin n → Bool) → ℝ × ℝ => ((z j).2 : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp (continuous_snd.comp (continuous_apply j))).mul continuous_const
  exact h1.add h2

/-- Normalize a vector in `Qubits n` to unit norm, mapping `0` to `|0^n⟩`. -/
noncomputable def normalizeQubits (n : ℕ) (v : Qubits n) : Qubits n :=
  if ‖v‖ = 0 then ket fun _ => false else (‖v‖⁻¹ : ℂ) • v

theorem normalizeQubits_of_norm_ne_zero {n : ℕ} {v : Qubits n} (hv : ‖v‖ ≠ 0) :
    normalizeQubits n v = (‖v‖⁻¹ : ℂ) • v := by
  simp [normalizeQubits, hv]

theorem norm_normalizeQubits (n : ℕ) (v : Qubits n) : ‖normalizeQubits n v‖ = 1 := by
  unfold normalizeQubits
  split_ifs with h
  · exact norm_ket _
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ h]

theorem measurable_normalizeQubits (n : ℕ) : Measurable (normalizeQubits n) := by
  unfold normalizeQubits
  have hnorm : Measurable (fun v : Qubits n => ‖v‖) := continuous_norm.measurable
  refine Measurable.ite (measurableSet_eq_fun hnorm measurable_const) measurable_const ?_
  exact ((Complex.continuous_ofReal.measurable.comp hnorm).inv).smul measurable_id

/-- The **Haar probability measure** `ℋ_n` on `n`-qubit pure states (`main.tex:274`): the uniform
unitarily invariant measure on the unit sphere of `Qubits n`, constructed via radial normalization
of standard complex Gaussian vectors. -/
noncomputable def haarStateMeasure (n : ℕ) : Measure (Qubits n) :=
  (gaussCoordMeasure n).map (normalizeQubits n ∘ gaussToQubits n)

theorem haarStateMeasure_eq (n : ℕ) :
    haarStateMeasure n = (gaussCoordMeasure n).map (normalizeQubits n ∘ gaussToQubits n) := by
  rfl

instance instIsProbabilityMeasureHaarState (n : ℕ) :
    IsProbabilityMeasure (haarStateMeasure n) :=
  ⟨by
    unfold haarStateMeasure
    rw [Measure.map_apply
      ((measurable_normalizeQubits n).comp (continuous_gaussToQubits n).measurable)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Every draw from `haarStateMeasure n` has unit norm almost surely. -/
theorem ae_norm_eq_one_haarStateMeasure (n : ℕ) :
    ∀ᵐ ψ ∂haarStateMeasure n, ‖ψ‖ = 1 := by
  unfold haarStateMeasure
  have hnorm : Measurable (fun v : Qubits n => ‖v‖) := continuous_norm.measurable
  rw [ae_map_iff ((measurable_normalizeQubits n).comp
      (continuous_gaussToQubits n).measurable).aemeasurable
    (measurableSet_eq_fun hnorm measurable_const)]
  exact Filter.Eventually.of_forall fun z => norm_normalizeQubits n (gaussToQubits n z)

/-! ### Definition `def:prs`: Pseudorandom Quantum States (`main.tex:277-291`) -/

/-- Acceptance probability of adversary `A` on `t(λ)` copies of a randomly keyed state `φ_k`. -/
noncomputable def prsRealProb (O : QuantumOracle) (n : ℕ → ℕ)
    (φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (n lam))
    (t : Polynomial ℕ) (A : QPTAlgorithm)
    (hq : ∀ lam, A.qWidth (encUnary lam).length = t.eval lam * n lam) (lam : ℕ) : ℝ :=
  ((2 : ℝ) ^ lam)⁻¹ *
    ∑ k : Fin lam → Bool,
      A.acceptProb O (encUnary lam)
        (castQubits (hq lam).symm (stateTensorPow (t.eval lam) (φ lam k)))

theorem prsRealProb_eq (O : QuantumOracle) (n : ℕ → ℕ)
    (φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (n lam))
    (t : Polynomial ℕ) (A : QPTAlgorithm)
    (hq : ∀ lam, A.qWidth (encUnary lam).length = t.eval lam * n lam) (lam : ℕ) :
    prsRealProb O n φ t A hq lam =
      ((2 : ℝ) ^ lam)⁻¹ *
        ∑ k : Fin lam → Bool,
          A.acceptProb O (encUnary lam)
            (castQubits (hq lam).symm (stateTensorPow (t.eval lam) (φ lam k))) := by
  rfl

/-- Acceptance probability of adversary `A` on `t(λ)` copies of a Haar-random `n(λ)`-qubit
state `|ν⟩ ← ℋ_{n(λ)}`. -/
noncomputable def prsIdealProb (O : QuantumOracle) (n : ℕ → ℕ)
    (t : Polynomial ℕ) (A : QPTAlgorithm)
    (hq : ∀ lam, A.qWidth (encUnary lam).length = t.eval lam * n lam) (lam : ℕ) : ℝ :=
  ∫ ν, A.acceptProb O (encUnary lam)
    (castQubits (hq lam).symm (stateTensorPow (t.eval lam) ν)) ∂(haarStateMeasure (n lam))

theorem prsIdealProb_eq (O : QuantumOracle) (n : ℕ → ℕ)
    (t : Polynomial ℕ) (A : QPTAlgorithm)
    (hq : ∀ lam, A.qWidth (encUnary lam).length = t.eval lam * n lam) (lam : ℕ) :
    prsIdealProb O n t A hq lam =
      ∫ ν, A.acceptProb O (encUnary lam)
        (castQubits (hq lam).symm (stateTensorPow (t.eval lam) ν)) ∂(haarStateMeasure (n lam)) := by
  rfl

/-- Distinguishing advantage between the PRS ensemble `φ` and Haar-random states. -/
noncomputable def prsAdvantage (O : QuantumOracle) (n : ℕ → ℕ)
    (φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (n lam))
    (t : Polynomial ℕ) (A : QPTAlgorithm)
    (hq : ∀ lam, A.qWidth (encUnary lam).length = t.eval lam * n lam) (lam : ℕ) : ℝ≥0 :=
  Real.toNNReal |prsRealProb O n φ t A hq lam - prsIdealProb O n t A hq lam|

theorem prsAdvantage_eq (O : QuantumOracle) (n : ℕ → ℕ)
    (φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (n lam))
    (t : Polynomial ℕ) (A : QPTAlgorithm)
    (hq : ∀ lam, A.qWidth (encUnary lam).length = t.eval lam * n lam) (lam : ℕ) :
    prsAdvantage O n φ t A hq lam =
      Real.toNNReal |prsRealProb O n φ t A hq lam - prsIdealProb O n t A hq lam| := by
  rfl

/-- **Definition `def:prs` (`main.tex:277-289`, Ji–Liu–Song 2018)**: a keyed family of `n(λ)`-qubit
states `{|φ_k⟩}_{k ∈ {0,1}^λ}` is a pseudorandom quantum state (PRS) relative to quantum oracle `O`
if it is efficiently preparable by a QPT state generator `G` and computationally indistinguishable
from `t(λ)` copies of a Haar-random `n(λ)`-qubit state for every polynomial `t` and QPT adversary
`A`. -/
structure IsPRS (O : QuantumOracle) (n : ℕ → ℕ)
    (φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (n lam)) : Prop where
  /-- Efficient generation by a uniform QPT state generator. -/
  efficient : ∃ (G : QPTStateGenerator) (hn : G.outQubits = n),
    G.Prepares O fun lam k => castQubits (congrFun hn lam).symm (φ lam k)
  /-- Multi-copy computational indistinguishability from Haar-random states. -/
  pseudorandom : ∀ (t : Polynomial ℕ) (A : QPTAlgorithm)
    (hq : ∀ lam, A.qWidth (encUnary lam).length = t.eval lam * n lam),
    Negligible (prsAdvantage O n φ t A hq)

/-- Existence of an `n(λ)`-qubit PRS relative to quantum oracle `O`. -/
def ExistsPRS (O : QuantumOracle) (n : ℕ → ℕ) : Prop :=
  ∃ φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (n lam), IsPRS O n φ

theorem existsPRS_iff (O : QuantumOracle) (n : ℕ → ℕ) :
    ExistsPRS O n ↔ ∃ φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (n lam), IsPRS O n φ := by
  rfl

/-- An output-qubit schedule `n(λ)` satisfies the `(c log₂ λ)`-qubit regime
(`2^{n(λ)} ∈ [λ^c/2, λ^c]` eventually, capturing `n(λ) = ⌊c log₂ λ⌋` and equivalent logarithmic
scalings). -/
def IsLogOutput (c : ℝ) (n : ℕ → ℕ) : Prop :=
  ∀ᶠ lam : ℕ in Filter.atTop,
    (lam : ℝ) ^ c / 2 ≤ (2 : ℝ) ^ (n lam) ∧ (2 : ℝ) ^ (n lam) ≤ (lam : ℝ) ^ c

theorem isLogOutput_iff (c : ℝ) (n : ℕ → ℕ) :
    IsLogOutput c n ↔
      ∀ᶠ lam : ℕ in Filter.atTop,
        (lam : ℝ) ^ c / 2 ≤ (2 : ℝ) ^ (n lam) ∧ (2 : ℝ) ^ (n lam) ≤ (lam : ℝ) ^ c := by
  rfl

/-- The canonical floor schedule `n(λ) = ⌊c log₂ λ⌋` satisfies `IsLogOutput c` for `c > 0`. -/
theorem isLogOutput_floor_logb {c : ℝ} (hc : 0 < c) :
    IsLogOutput c (fun lam => Nat.floor (c * Real.logb 2 lam)) := by
  filter_upwards [Filter.eventually_ge_atTop 2] with lam hlam
  have hlam1 : (1 : ℝ) ≤ lam := by exact_mod_cast (show 1 ≤ lam by omega)
  have hlam0 : (0 : ℝ) < lam := by linarith
  have hlog_nonneg : 0 ≤ c * Real.logb 2 lam :=
    mul_nonneg hc.le (Real.logb_nonneg (by norm_num) hlam1)
  have hfl_le : (Nat.floor (c * Real.logb 2 lam) : ℝ) ≤ c * Real.logb 2 lam :=
    Nat.floor_le hlog_nonneg
  have hfl_gt : c * Real.logb 2 lam - 1 < (Nat.floor (c * Real.logb 2 lam) : ℝ) := by
    linarith [Nat.lt_floor_add_one (c * Real.logb 2 lam)]
  have hrpow_eq : (2 : ℝ) ^ (c * Real.logb 2 lam) = (lam : ℝ) ^ c := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hlam0]
  constructor
  · have h1 : (2 : ℝ) ^ (c * Real.logb 2 lam - 1) ≤
        (2 : ℝ) ^ (Nat.floor (c * Real.logb 2 lam) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl_gt.le
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, hrpow_eq,
      Real.rpow_natCast] at h1
    exact h1
  · have h2 : (2 : ℝ) ^ (Nat.floor (c * Real.logb 2 lam) : ℝ) ≤
        (2 : ℝ) ^ (c * Real.logb 2 lam) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl_le
    rwa [hrpow_eq, Real.rpow_natCast] at h2

/-- Existence of a `(c log λ)`-short PRS relative to quantum oracle `O`
(`main.tex:291, 321, 362`). -/
def ExistsShortPRS (O : QuantumOracle) (c : ℝ) : Prop :=
  ∃ n : ℕ → ℕ, IsLogOutput c n ∧ ExistsPRS O n

theorem existsShortPRS_iff (O : QuantumOracle) (c : ℝ) :
    ExistsShortPRS O c ↔ ∃ n : ℕ → ℕ, IsLogOutput c n ∧ ExistsPRS O n := by
  rfl

/-! ### Definition `def:QPD-OWF`: Quantum PD-OWFs (`main.tex:294-313`) -/

/-- Run a classical-input QPT algorithm `F` at security parameter `lam` on input word `x`. -/
noncomputable def evalOWF (O : QuantumOracle) (F : QPTAlgorithm) (lam : ℕ) (x : List Bool) :
    PMF (List Bool) :=
  F.classicalOutputPMF O (encPair encUnary encBits (lam, x))

theorem evalOWF_eq (O : QuantumOracle) (F : QPTAlgorithm) (lam : ℕ) (x : List Bool) :
    evalOWF O F lam x = F.classicalOutputPMF O (encPair encUnary encBits (lam, x)) := by
  rfl

/-- Probability that `F_λ(x)` outputs `y`. -/
noncomputable def owfOutputProb (O : QuantumOracle) (F : QPTAlgorithm) (lam : ℕ)
    (x y : List Bool) : ℝ :=
  (evalOWF O F lam x y).toReal

theorem owfOutputProb_eq (O : QuantumOracle) (F : QPTAlgorithm) (lam : ℕ)
    (x y : List Bool) :
    owfOutputProb O F lam x y = (evalOWF O F lam x y).toReal := by
  rfl

theorem owfOutputProb_nonneg (O : QuantumOracle) (F : QPTAlgorithm) (lam : ℕ)
    (x y : List Bool) : 0 ≤ owfOutputProb O F lam x y :=
  ENNReal.toReal_nonneg

theorem owfOutputProb_le_one (O : QuantumOracle) (F : QPTAlgorithm) (lam : ℕ)
    (x y : List Bool) : owfOutputProb O F lam x y ≤ 1 := by
  unfold owfOutputProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ y)

/-- Inversion experiment probability `Pr_{x ← {0,1}^{m(λ)}}[F_λ(A(1^λ, F_λ(x))) = F_λ(x)]`
(`eq:sec`, `main.tex:309`). -/
noncomputable def owfInversionProb (O : QuantumOracle) (m : ℕ → ℕ)
    (F A : QPTAlgorithm) (lam : ℕ) : ℝ≥0 :=
  Real.toNNReal <|
    ((Cslib.Probability.PMF.uniformOfFintype (Fin (m lam) → Bool)).bind fun x =>
      (evalOWF O F lam (List.ofFn x)).bind fun y =>
        (A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
          (evalOWF O F lam x').map fun y' => decide (y' = y)) true |>.toReal

theorem owfInversionProb_eq (O : QuantumOracle) (m : ℕ → ℕ)
    (F A : QPTAlgorithm) (lam : ℕ) :
    owfInversionProb O m F A lam =
      Real.toNNReal
        (((Cslib.Probability.PMF.uniformOfFintype (Fin (m lam) → Bool)).bind fun x =>
          (evalOWF O F lam (List.ofFn x)).bind fun y =>
            (A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
              (evalOWF O F lam x').map fun y' => decide (y' = y)) true).toReal := by
  rfl

/-- **Definition `def:QPD-OWF` (`main.tex:294-313`, Barhoush et al. 2023, Definition 9)**:
a QPT algorithm `F : {0,1}^{m(λ)} → {0,1}^{ℓ(λ)}` is a `μ`-quantum pseudo-deterministic one-way
function (PD-OWF) relative to `O` if `μ(λ) = O(λ^{-c})` for some `c > 0`, there is a good key set
`K_λ ⊆ {0,1}^{m(λ)}` of density at least `1 - μ(λ)` on which `F_λ(x)` concentrates with probability
`1 - negl(λ)` on a single output, and no QPT inverter succeeds with non-negligible probability. -/
structure IsPDOWF (O : QuantumOracle) (m ℓ : ℕ → ℕ) (μ : ℕ → ℝ) (F : QPTAlgorithm) : Prop where
  /-- Input length `m(λ)` is computable in polynomial time in unary. -/
  polyTime_m : ComputableInPolyTime m encUnary encUnary
  /-- Output length `ℓ(λ)` is computable in polynomial time in unary. -/
  polyTime_ℓ : ComputableInPolyTime ℓ encUnary encUnary
  /-- Input length is eventually positive. -/
  m_pos_eventually : ∀ᶠ lam in Filter.atTop, 1 ≤ m lam
  /-- `F` takes no quantum input. -/
  qWidth_zero : ∀ n, F.qWidth n = 0
  /-- Every output of `F_λ` on an `m(λ)`-bit input has length `ℓ(λ)`. -/
  output_length : ∀ lam (x : List Bool), x.length = m lam →
    ∀ y ∈ (evalOWF O F lam x).support, y.length = ℓ lam
  /-- Inverse-polynomial pseudodeterminism error `μ(λ) = O(λ^{-c})` with `c > 0`. -/
  mu_bound : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ lam : ℕ in Filter.atTop,
    0 ≤ μ lam ∧ μ lam ≤ C * (lam : ℝ) ^ (-c)
  /-- Pseudodeterminism on a good key space `K_λ` of density at least `1 - μ(λ)`. -/
  pseudodet : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
    ∀ lam, ∃ K : Finset (Fin (m lam) → Bool),
      (1 - μ lam) * (2 : ℝ) ^ (m lam) ≤ (K.card : ℝ) ∧
      ∀ x ∈ K, ∃ y : Fin (ℓ lam) → Bool,
        1 - (ε lam : ℝ) ≤ owfOutputProb O F lam (List.ofFn x) (List.ofFn y)
  /-- One-wayness against all QPT inverters with access to `O`. -/
  secure : ∀ A : QPTAlgorithm, (∀ n, A.qWidth n = 0) →
    Negligible (owfInversionProb O m F A)

/-- Existence of a quantum pseudo-deterministic one-way function relative to `O`. -/
def ExistsPDOWF (O : QuantumOracle) : Prop :=
  ∃ (m ℓ : ℕ → ℕ) (μ : ℕ → ℝ) (F : QPTAlgorithm), IsPDOWF O m ℓ μ F

theorem existsPDOWF_iff (O : QuantumOracle) :
    ExistsPDOWF O ↔ ∃ (m ℓ : ℕ → ℕ) (μ : ℕ → ℝ) (F : QPTAlgorithm), IsPDOWF O m ℓ μ F := by
  rfl

/-! ### Definitions `def:promiseQMA` and `def:promiseBQP` (`main.tex:327-343`) -/

/-- **Definition `def:promiseQMA` (`main.tex:327-334`)**: the class `PromiseQMA^O` of promise
problems verifiable by a polynomial-time quantum oracle algorithm `V^O(x, |ψ⟩)` with completeness
`2 / 3` and soundness `1 / 3`. -/
def PromiseQMAOracle (O : QuantumOracle) {α : Type} (enc : α ↪ List Bool) :
    Set (PromiseProblem α) :=
  {Q | ∃ V : QPTAlgorithm, ∀ a,
    (a ∈ Q.yes → ∃ ψ : Qubits (V.qWidth (enc a).length), ‖ψ‖ = 1 ∧
      (2 / 3 : ℝ) ≤ V.acceptProb O (enc a) ψ) ∧
    (a ∈ Q.no → ∀ ψ : Qubits (V.qWidth (enc a).length), ‖ψ‖ = 1 →
      V.acceptProb O (enc a) ψ ≤ (1 / 3 : ℝ))}

theorem mem_promiseQMAOracle_iff (O : QuantumOracle) {α : Type} (enc : α ↪ List Bool)
    (Q : PromiseProblem α) :
    Q ∈ PromiseQMAOracle O enc ↔
      ∃ V : QPTAlgorithm, ∀ a,
        (a ∈ Q.yes → ∃ ψ : Qubits (V.qWidth (enc a).length), ‖ψ‖ = 1 ∧
          (2 / 3 : ℝ) ≤ V.acceptProb O (enc a) ψ) ∧
        (a ∈ Q.no → ∀ ψ : Qubits (V.qWidth (enc a).length), ‖ψ‖ = 1 →
          V.acceptProb O (enc a) ψ ≤ (1 / 3 : ℝ)) := by
  rfl

/-- **Definition `def:promiseBQP` (`main.tex:336-343`)**: the class `PromiseBQP^O` of promise
problems decidable by a polynomial-time quantum oracle algorithm `A^O(x)` with completeness `2 / 3`
and soundness `1 / 3`. -/
def PromiseBQPOracle (O : QuantumOracle) {α : Type} (enc : α ↪ List Bool) :
    Set (PromiseProblem α) :=
  {Q | ∃ A : QPTAlgorithm, (∀ n, A.qWidth n = 0) ∧ ∀ a,
    (a ∈ Q.yes → (2 / 3 : ℝ) ≤ A.classicalAcceptProb O (enc a)) ∧
    (a ∈ Q.no → A.classicalAcceptProb O (enc a) ≤ (1 / 3 : ℝ))}

theorem mem_promiseBQPOracle_iff (O : QuantumOracle) {α : Type} (enc : α ↪ List Bool)
    (Q : PromiseProblem α) :
    Q ∈ PromiseBQPOracle O enc ↔
      ∃ A : QPTAlgorithm, (∀ n, A.qWidth n = 0) ∧ ∀ a,
        (a ∈ Q.yes → (2 / 3 : ℝ) ≤ A.classicalAcceptProb O (enc a)) ∧
        (a ∈ Q.no → A.classicalAcceptProb O (enc a) ≤ (1 / 3 : ℝ)) := by
  rfl

/-- Unrelativized `PromiseQMA` (`O = trivialOracle`). -/
noncomputable abbrev PromiseQMA {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  PromiseQMAOracle trivialOracle enc

/-- Unrelativized `PromiseBQP` (`O = trivialOracle`). -/
noncomputable abbrev PromiseBQP {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  PromiseBQPOracle trivialOracle enc

/-- Every problem in `PromiseBQP^O` belongs to `PromiseQMA^O` (witness length `0`). -/
theorem promiseBQPOracle_subset_promiseQMAOracle (O : QuantumOracle) {α : Type}
    (enc : α ↪ List Bool) : PromiseBQPOracle O enc ⊆ PromiseQMAOracle O enc := by
  rintro Q ⟨A, hq, hA⟩
  refine ⟨A, fun a => ⟨fun ha => ⟨ket fun _ => false, norm_ket _, ?_⟩,
    fun ha ψ hψ => ?_⟩⟩
  · rw [← A.classicalAcceptProb_eq]
    exact (hA a).1 ha
  · have hsub : Subsingleton (Fin (A.qWidth (enc a).length) → Bool) := by
      rw [hq]; infer_instance
    have hψeq : ψ = ψ.ofLp (fun _ => false) • ket (fun _ => false) := by
      ext z
      rw [Subsingleton.elim z (fun _ => false)]
      simp
    have hnorm_c : ‖ψ.ofLp (fun _ => false)‖ = 1 := by
      have h1 := congrArg norm hψeq
      rw [hψ, norm_smul, norm_ket, mul_one] at h1
      exact h1.symm
    rw [hψeq, A.acceptProb_smul, hnorm_c, one_pow, one_mul, ← A.classicalAcceptProb_eq]
    exact (hA a).2 ha

/-! ### Promise languages for Proposition `pro:owf` (`main.tex:375-381`) -/

/-- Instance type `(λ, x', y)` for the preimage promise problem. -/
abbrev PreimageInstance := ℕ × List Bool × List Bool

/-- Canonical binary encoding of `(λ, x', y)` with `λ` in unary. -/
abbrev encPreimageInstance : PreimageInstance ↪ List Bool :=
  encPair encUnary (encPair encBits encBits)

/-- **Original fixed-threshold preimage promise language `ℒ`** from Proposition `pro:owf`
(`eq:langyes` and `eq:langno`, `main.tex:375-381`), restricted to security parameters `λ ≥ 1` where
the completeness threshold `1 - ε(λ)` strictly exceeds the soundness threshold `1 - 1 / λ`. -/
def preimageLanguage (O : QuantumOracle) (m ℓ : ℕ → ℕ) (F : QPTAlgorithm)
    (ε : ℕ → ℝ≥0) : PromiseProblem PreimageInstance where
  yes := {p | 1 ≤ p.1 ∧ (ε p.1 : ℝ) < (p.1 : ℝ)⁻¹ ∧ p.2.2.length = ℓ p.1 ∧
    ∃ x : Fin (m p.1) → Bool,
      p.2.1 <+: List.ofFn x ∧ 1 - (ε p.1 : ℝ) ≤ owfOutputProb O F p.1 (List.ofFn x) p.2.2}
  no := {p | 1 ≤ p.1 ∧ (ε p.1 : ℝ) < (p.1 : ℝ)⁻¹ ∧ p.2.2.length = ℓ p.1 ∧
    ∀ x : Fin (m p.1) → Bool,
      ¬ (p.2.1 <+: List.ofFn x) ∨ owfOutputProb O F p.1 (List.ofFn x) p.2.2 ≤ 1 - (p.1 : ℝ)⁻¹}
  disjoint := by
    rw [Set.disjoint_left]
    rintro p ⟨_, hlt, _, x, hpre, hyes⟩ ⟨_, _, _, hno⟩
    rcases hno x with hnpre | hle
    · exact hnpre hpre
    · linarith

theorem mem_preimageLanguage_yes (O : QuantumOracle) (m ℓ : ℕ → ℕ) (F : QPTAlgorithm)
    (ε : ℕ → ℝ≥0) (p : PreimageInstance) :
    p ∈ (preimageLanguage O m ℓ F ε).yes ↔
      1 ≤ p.1 ∧ (ε p.1 : ℝ) < (p.1 : ℝ)⁻¹ ∧ p.2.2.length = ℓ p.1 ∧
        ∃ x : Fin (m p.1) → Bool,
          p.2.1 <+: List.ofFn x ∧
            1 - (ε p.1 : ℝ) ≤ owfOutputProb O F p.1 (List.ofFn x) p.2.2 := by
  rfl

theorem mem_preimageLanguage_no (O : QuantumOracle) (m ℓ : ℕ → ℕ) (F : QPTAlgorithm)
    (ε : ℕ → ℝ≥0) (p : PreimageInstance) :
    p ∈ (preimageLanguage O m ℓ F ε).no ↔
      1 ≤ p.1 ∧ (ε p.1 : ℝ) < (p.1 : ℝ)⁻¹ ∧ p.2.2.length = ℓ p.1 ∧
        ∀ x : Fin (m p.1) → Bool,
          ¬ (p.2.1 <+: List.ofFn x) ∨
            owfOutputProb O F p.1 (List.ofFn x) p.2.2 ≤ 1 - (p.1 : ℝ)⁻¹ := by
  rfl

/-- Sliding completeness threshold `a_i = 1 - (2i + 1) / (8M)` for prefix length `i` and domain
width `M`. -/
noncomputable def slidingYesThreshold (M i : ℕ) : ℝ :=
  1 - ((2 * i + 1 : ℕ) : ℝ) / (8 * (M : ℝ))

theorem slidingYesThreshold_eq (M i : ℕ) :
    slidingYesThreshold M i = 1 - ((2 * i + 1 : ℕ) : ℝ) / (8 * (M : ℝ)) := by
  rfl

/-- Sliding soundness threshold `b_i = 1 - (2i + 3) / (8M)`, equal to
`slidingYesThreshold M (i + 1)`. -/
noncomputable def slidingNoThreshold (M i : ℕ) : ℝ :=
  1 - ((2 * i + 3 : ℕ) : ℝ) / (8 * (M : ℝ))

theorem slidingNoThreshold_eq (M i : ℕ) :
    slidingNoThreshold M i = 1 - ((2 * i + 3 : ℕ) : ℝ) / (8 * (M : ℝ)) := by
  rfl

theorem slidingNoThreshold_eq_yesThreshold_succ (M i : ℕ) :
    slidingNoThreshold M i = slidingYesThreshold M (i + 1) := by
  rfl

theorem slidingYesThreshold_sub_noThreshold {M : ℕ} (hM : 1 ≤ M) (i : ℕ) :
    slidingYesThreshold M i - slidingNoThreshold M i = 1 / (4 * (M : ℝ)) := by
  unfold slidingYesThreshold slidingNoThreshold
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  field_simp [hM0]
  push_cast
  ring

theorem three_eighths_le_slidingNoThreshold {M : ℕ} (hM : 1 ≤ M) :
    (3 / 8 : ℝ) ≤ slidingNoThreshold M M := by
  unfold slidingNoThreshold
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < 8 * (M : ℝ) := by positivity
  have hdiv : ((2 * M + 3 : ℕ) : ℝ) / (8 * (M : ℝ)) ≤ 5 / 8 := by
    rw [div_le_iff₀ hMpos]
    push_cast
    linarith
  linarith

/-- **Repaired sliding-threshold preimage promise language `ℒ^step`** eliminating the off-promise
trap in Algorithm 2 (`main.tex:475-501`) by chaining `b_i = a_{i+1}` with gap `1 / (4 m(λ))`. -/
def slidingPreimageLanguage (O : QuantumOracle) (m ℓ : ℕ → ℕ) (F : QPTAlgorithm) :
    PromiseProblem PreimageInstance where
  yes := {p | 1 ≤ m p.1 ∧ p.2.1.length ≤ m p.1 ∧ p.2.2.length = ℓ p.1 ∧
    ∃ x : Fin (m p.1) → Bool,
      p.2.1 <+: List.ofFn x ∧
      slidingYesThreshold (m p.1) p.2.1.length ≤ owfOutputProb O F p.1 (List.ofFn x) p.2.2}
  no := {p | 1 ≤ m p.1 ∧ p.2.1.length ≤ m p.1 ∧ p.2.2.length = ℓ p.1 ∧
    ∀ x : Fin (m p.1) → Bool,
      ¬ (p.2.1 <+: List.ofFn x) ∨
      owfOutputProb O F p.1 (List.ofFn x) p.2.2 ≤ slidingNoThreshold (m p.1) p.2.1.length}
  disjoint := by
    rw [Set.disjoint_left]
    rintro p ⟨hm, _, _, x, hpre, hyes⟩ ⟨_, _, _, hno⟩
    rcases hno x with hnpre | hle
    · exact hnpre hpre
    · have hgap := slidingYesThreshold_sub_noThreshold hm p.2.1.length
      have hpos : (0 : ℝ) < 1 / (4 * (m p.1 : ℝ)) := by
        have : (0 : ℝ) < m p.1 := by exact_mod_cast (show 0 < m p.1 by omega)
        positivity
      linarith

theorem mem_slidingPreimageLanguage_yes (O : QuantumOracle) (m ℓ : ℕ → ℕ) (F : QPTAlgorithm)
    (p : PreimageInstance) :
    p ∈ (slidingPreimageLanguage O m ℓ F).yes ↔
      1 ≤ m p.1 ∧ p.2.1.length ≤ m p.1 ∧ p.2.2.length = ℓ p.1 ∧
        ∃ x : Fin (m p.1) → Bool,
          p.2.1 <+: List.ofFn x ∧
            slidingYesThreshold (m p.1) p.2.1.length ≤
              owfOutputProb O F p.1 (List.ofFn x) p.2.2 := by
  rfl

theorem mem_slidingPreimageLanguage_no (O : QuantumOracle) (m ℓ : ℕ → ℕ) (F : QPTAlgorithm)
    (p : PreimageInstance) :
    p ∈ (slidingPreimageLanguage O m ℓ F).no ↔
      1 ≤ m p.1 ∧ p.2.1.length ≤ m p.1 ∧ p.2.2.length = ℓ p.1 ∧
        ∀ x : Fin (m p.1) → Bool,
          ¬ (p.2.1 <+: List.ofFn x) ∨
            owfOutputProb O F p.1 (List.ofFn x) p.2.2 ≤
              slidingNoThreshold (m p.1) p.2.1.length := by
  rfl

end Papers.arxiv_2402_13324
