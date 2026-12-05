module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Sykot, Md Shawmoon Azad, Wahida
   Rahman Tanha, BM Monjur Morshed, Syed Emad Uddin Shubha, M. R. C. Mahdy, "Multi-Layered
   Security System: Integrating Quantum Key Distribution with Classical Cryptography to Enhance
   Steganographic Security", arXiv:2408.06964, https://arxiv.org/abs/2408.06964, DOI:
   https://doi.org/10.1016/j.aej.2025.02.056. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.Pauli
public import Papers.arxiv_2408_06964.QuantumStates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# E91 Quantum Key Distribution Protocol, CHSH Inequality, and Depolarizing Noise

Formalizes the E91 QKD measurement bases, singlet anti-correlation, classical and Tsirelson CHSH
bounds, isotropic/Werner depolarizing mixed state, and basis-sifting rates of Sykot et al.
(`arXiv:2408.06964`, `main.tex` Sections 3.2, 5, and 7.3) using `Cslib.Quantum` and `Cslib.PCP`.

## Main definitions

* `Papers.arxiv_2408_06964.spinObs`: planar spin observable `cos θ · Z + sin θ · X`.
* `Papers.arxiv_2408_06964.spinPOVM`: projective binary `POVM Bool Bool` of `spinObs θ`.
* `Papers.arxiv_2408_06964.e91AliceAngle`, `e91BobAngle`: E91 measurement angles for Alice
  (`0, π/4, π/2`) and Bob (`π/4, π/2, 3π/4`).
* `Papers.arxiv_2408_06964.isotropicSinglet`: depolarizing mixed state
  `ρ_ψ(p) = p |Ψ⁻⟩⟨Ψ⁻| + ((1 - p)/4) I` (`main.tex:617`).
* `Papers.arxiv_2408_06964.e91CHSH`: CHSH correlation combination
  `⟨a₁b₁⟩ - ⟨a₁b₃⟩ + ⟨a₃b₁⟩ + ⟨a₃b₃⟩` (`main.tex:612`).

## Main results

* `Papers.arxiv_2408_06964.singlet_spin_correlation`: `⟨Ψ⁻| O(α) ⊗ O(β) |Ψ⁻⟩ = -cos(α - β)`.
* `Papers.arxiv_2408_06964.singlet_matched_anticorrelation`: measuring the singlet in any common
  basis yields perfectly anti-correlated outcomes (`main.tex:596, 620`).
* `Papers.arxiv_2408_06964.isDensityMatrix_isotropicSinglet`: `ρ_ψ(p)` is a valid density matrix
  for `-1/3 ≤ p ≤ 1` (in particular `0 ≤ p ≤ 1`).
* `Papers.arxiv_2408_06964.e91CHSH_isotropicSinglet`: `E(p) = -2√2 · p`, achieving maximal
  violation `-2√2` at `p = 1` (`main.tex:614, 619`).
* `Papers.arxiv_2408_06964.e91CHSH_lhv_bounds`: every local hidden variable strategy
  satisfies `-2 ≤ E ≤ 2` (`main.tex:614`).
* `Papers.arxiv_2408_06964.e91CHSH_quantum_bounds`: every quantum strategy satisfies
  `-2√2 ≤ E ≤ 2√2`, proved via `Cslib.PCP.QuantumStrategy.chsh_correlation_le`.
* `Papers.arxiv_2408_06964.e91CHSH_literal_three_pi_div_two`, `e91CHSH_bellPsiPlus`: formal
  witnesses documenting the compiled-source angle typo `b₃ = 3π/2` (`main.tex:606`) and singlet
  sign choice `ψ_±` (`main.tex:594`).
-/

public section

namespace Papers.arxiv_2408_06964

open Cslib.Quantum Cslib.PCP Matrix
open scoped Kronecker ComplexOrder

/-! ### Spin observables in the XZ plane and their projective POVMs -/

/-- Planar spin observable `O(θ) = cos θ · Z + sin θ · X` on one qubit (`main.tex:601-608`). -/
noncomputable def spinObs (θ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cos θ : ℝ) : ℂ) • pauliZ + ((Real.sin θ : ℝ) : ℂ) • pauliX

theorem spinObs_isHermitian (θ : ℝ) : (spinObs θ).IsHermitian :=
  (pauliZ_isHermitian.smul (Complex.conj_ofReal _)).add
    (pauliX_isHermitian.smul (Complex.conj_ofReal _))

theorem spinObs_mul_self (θ : ℝ) : spinObs θ * spinObs θ = 1 := by
  have hanti : pauliZ * pauliX + pauliX * pauliZ = 0 := by
    rw [pauliZ_mul_pauliX, neg_add_cancel]
  have hcs : (((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) +
      ((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) = 1 := by
    norm_cast
    simpa only [sq] using Real.cos_sq_add_sin_sq θ
  have hcomm : (((Real.sin θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ)) =
      (((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) := mul_comm _ _
  calc
    spinObs θ * spinObs θ
      = (((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ)) • (pauliZ * pauliZ) +
          (((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) •
            (pauliZ * pauliX + pauliX * pauliZ) +
          (((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) • (pauliX * pauliX) := by
          simp only [spinObs, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
            hcomm]
          abel
    _ = (((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) +
          ((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) • (1 : Matrix Bool Bool ℂ) := by
          rw [pauliZ_mul_self, pauliX_mul_self, hanti, smul_zero, add_zero, add_smul]
    _ = 1 := by rw [hcs, one_smul]

theorem spinObs_trace (θ : ℝ) : (spinObs θ).trace = 0 := by
  simp [spinObs, Matrix.trace, pauliZ_apply, pauliX_apply]

theorem spinObs_zero : spinObs 0 = pauliZ := by
  simp [spinObs]

theorem spinObs_pi_div_two : spinObs (Real.pi / 2) = pauliX := by
  simp [spinObs]

theorem spinObs_pi_div_four :
    spinObs (Real.pi / 4) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliX + pauliZ) := by
  have hsqrt : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [h2.ne']
    exact Real.sq_sqrt (by norm_num)
  simp only [spinObs, Real.cos_pi_div_four, Real.sin_pi_div_four, hsqrt, smul_add, add_comm]

theorem spinObs_three_pi_div_four :
    spinObs (3 * Real.pi / 4) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliX - pauliZ) := by
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2)⁻¹ := by
    have h1 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_four]
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [h2.ne']
    rw [Real.sq_sqrt (by norm_num)]
  have hsin : Real.sin (3 * Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    have h1 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h1, Real.sin_pi_sub, Real.sin_pi_div_four]
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [h2.ne']
    exact Real.sq_sqrt (by norm_num)
  simp only [spinObs, hcos, hsin, Complex.ofReal_neg, neg_smul, smul_sub]
  abel

theorem spinObs_three_pi_div_two : spinObs (3 * Real.pi / 2) = -pauliX := by
  have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
    have h1 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h1, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    have h1 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h1, Real.sin_add_pi, Real.sin_pi_div_two]
  simp only [spinObs, hcos, hsin, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_neg,
    Complex.ofReal_one, neg_smul, one_smul]

/-- The projective binary measurement `POVM Bool Bool` associated with `spinObs θ`. -/
noncomputable def spinPOVM (θ : ℝ) : POVM Bool Bool :=
  POVM.ofObservable (spinObs θ) (spinObs_isHermitian θ) (spinObs_mul_self θ)

@[simp] theorem observable_spinPOVM (θ : ℝ) : (spinPOVM θ).observable = spinObs θ :=
  POVM.observable_ofObservable _ _ _

/-! ### Singlet-state correlations and perfect anti-correlation on matched bases -/

/-- Pure-state expectation value `Re ⟨Ψ| A ⊗ B |Ψ⟩`. -/
noncomputable def pureCorrelation (Ψ : EuclideanSpace ℂ (Bool × Bool))
    (A B : Matrix Bool Bool ℂ) : ℝ :=
  (star Ψ.ofLp ⬝ᵥ ((A ⊗ₖ B) *ᵥ Ψ.ofLp)).re

private theorem bellPsiMinus_inner_kronecker (A B : Matrix Bool Bool ℂ) :
    star bellPsiMinus.ofLp ⬝ᵥ ((A ⊗ₖ B) *ᵥ bellPsiMinus.ofLp) =
      (2 : ℂ)⁻¹ * (A false false * B true true - A false true * B true false -
        A true false * B false true + A true true * B false false) := by
  have hsq : (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply,
    bellPsiMinus_apply, kroneckerMap_apply, ne_eq, Bool.false_eq_true, Bool.true_eq_false,
    not_false_eq_true, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
    Complex.star_def, map_zero, map_neg, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
  linear_combination
    (A false false * B true true - A false true * B true false -
      A true false * B false true + A true true * B false false) * hsq

private theorem bellPsiPlus_inner_kronecker (A B : Matrix Bool Bool ℂ) :
    star bellPsiPlus.ofLp ⬝ᵥ ((A ⊗ₖ B) *ᵥ bellPsiPlus.ofLp) =
      (2 : ℂ)⁻¹ * (A false false * B true true + A false true * B true false +
        A true false * B false true + A true true * B false false) := by
  have hsq : (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply,
    bellPsiPlus_apply, kroneckerMap_apply, ne_eq, Bool.false_eq_true, Bool.true_eq_false,
    not_false_eq_true, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
    Complex.star_def, map_zero, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
  linear_combination
    (A false false * B true true + A false true * B true false +
      A true false * B false true + A true true * B false false) * hsq

/-- Complex singlet expectation identity `⟨Ψ⁻| O(α) ⊗ O(β) |Ψ⁻⟩ = -cos(α - β)`. -/
theorem singlet_spin_inner (α β : ℝ) :
    star bellPsiMinus.ofLp ⬝ᵥ ((spinObs α ⊗ₖ spinObs β) *ᵥ bellPsiMinus.ofLp) =
      ((-Real.cos (α - β) : ℝ) : ℂ) := by
  rw [bellPsiMinus_inner_kronecker, Real.cos_sub]
  simp only [spinObs, Matrix.add_apply, Matrix.smul_apply, pauliZ_apply, pauliX_apply,
    smul_eq_mul, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  push_cast
  ring

/-- Real correlation on the singlet state: `⟨Ψ⁻| O(α) ⊗ O(β) |Ψ⁻⟩ = -cos(α - β)`. -/
theorem singlet_spin_correlation (α β : ℝ) :
    pureCorrelation bellPsiMinus (spinObs α) (spinObs β) = -Real.cos (α - β) := by
  rw [pureCorrelation, singlet_spin_inner, Complex.ofReal_re]

/-- Exact joint outcome probabilities when Alice measures `spinPOVM α` and Bob measures
`spinPOVM β` on the singlet state `|Ψ⁻⟩`. -/
theorem singlet_spinPOVM_prob (α β : ℝ) (a b : Bool) :
    (POVM.kronecker (spinPOVM α) (spinPOVM β)).prob bellPsiMinus (a, b) =
      (1 + (if a = b then -Real.cos (α - β) else Real.cos (α - β))) / 4 := by
  have h1 : star bellPsiMinus.ofLp ⬝ᵥ
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ bellPsiMinus.ofLp) = 1 := by
    rw [one_kronecker_one, one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, norm_bellPsiMinus]
    norm_num
  have hA : star bellPsiMinus.ofLp ⬝ᵥ
      ((spinObs α ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ bellPsiMinus.ofLp) = 0 := by
    rw [bellPsiMinus_inner_kronecker]
    simp only [spinObs, Matrix.add_apply, Matrix.smul_apply, pauliZ_apply, pauliX_apply,
      Matrix.one_apply, smul_eq_mul, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte]
    ring
  have hB : star bellPsiMinus.ofLp ⬝ᵥ
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ spinObs β) *ᵥ bellPsiMinus.ofLp) = 0 := by
    rw [bellPsiMinus_inner_kronecker]
    simp only [spinObs, Matrix.add_apply, Matrix.smul_apply, pauliZ_apply, pauliX_apply,
      Matrix.one_apply, smul_eq_mul, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte]
    ring
  have heff : (POVM.kronecker (spinPOVM α) (spinPOVM β)).effect (a, b) =
      (4⁻¹ : ℂ) • (((1 : Matrix Bool Bool ℂ) + (if a then (-1 : ℂ) • spinObs α else spinObs α)) ⊗ₖ
        ((1 : Matrix Bool Bool ℂ) + (if b then (-1 : ℂ) • spinObs β else spinObs β))) := by
    simp only [POVM.kronecker, spinPOVM, POVM.ofObservable_effect]
    cases a <;> cases b <;>
      simp only [Bool.cond_false, Bool.cond_true, ↓reduceIte, Bool.false_eq_true, smul_kronecker,
        kronecker_smul, smul_smul, sub_eq_add_neg, neg_one_smul] <;>
      norm_num
  have hval : ((POVM.kronecker (spinPOVM α) (spinPOVM β)).prob bellPsiMinus (a, b) : ℂ) =
      star bellPsiMinus.ofLp ⬝ᵥ
        ((POVM.kronecker (spinPOVM α) (spinPOVM β)).effect (a, b) *ᵥ bellPsiMinus.ofLp) :=
    POVM.ofReal_prob _ _ _
  have hlin : star bellPsiMinus.ofLp ⬝ᵥ
      ((POVM.kronecker (spinPOVM α) (spinPOVM β)).effect (a, b) *ᵥ bellPsiMinus.ofLp) =
      ((1 + (if a = b then -Real.cos (α - β) else Real.cos (α - β))) / 4 : ℝ) := by
    rw [heff, smul_mulVec, dotProduct_smul, smul_eq_mul]
    cases a <;> cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, add_kronecker, kronecker_add, smul_kronecker,
        kronecker_smul, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        h1, hA, hB, singlet_spin_inner] <;>
      (push_cast; ring)
  exact Complex.ofReal_injective (hval.trans hlin)

/-- On any matched measurement basis `θ`, Alice and Bob obtain perfectly anti-correlated outcomes
on the singlet state: equal outcomes occur with probability `0` and opposite outcomes with
probability `1/2` each (`main.tex:596, 620`). -/
theorem singlet_matched_anticorrelation (θ : ℝ) (a b : Bool) :
    (POVM.kronecker (spinPOVM θ) (spinPOVM θ)).prob bellPsiMinus (a, b) =
      if a = b then 0 else (2 : ℝ)⁻¹ := by
  rw [singlet_spinPOVM_prob, sub_self, Real.cos_zero]
  split_ifs <;> norm_num

/-! ### Isotropic / Werner depolarizing mixed state (`main.tex:615-619`) -/

/-- Resolution of the 2-qubit identity matrix in the Bell basis. -/
theorem sum_pureState_bellBasis :
    pureState bellPhiPlus + pureState bellPhiMinus +
      pureState bellPsiPlus + pureState bellPsiMinus =
      (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
  have hsq : (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Matrix.add_apply, pureState_apply, bell_apply, bellPhiMinus_apply, bellPsiPlus_apply,
      bellPsiMinus_apply] <;>
    norm_num [hsq]

/-- The isotropic / Werner mixed state `ρ_ψ(p) = p |Ψ⁻⟩⟨Ψ⁻| + ((1 - p)/4) I` describing entangled
photons passing through a depolarizing channel (`main.tex:615-619`). -/
noncomputable def isotropicSinglet (p : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (p : ℂ) • pureState bellPsiMinus +
    (((1 - p) / 4 : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)

/-- `isotropicSinglet 1` is the pure singlet density matrix `|Ψ⁻⟩⟨Ψ⁻|`. -/
@[simp] theorem isotropicSinglet_one :
    isotropicSinglet 1 = pureState bellPsiMinus := by
  simp [isotropicSinglet]

/-- `isotropicSinglet p` is a valid density matrix for all `-1/3 ≤ p ≤ 1` (in particular for
every noise parameter `p ∈ [0, 1]`; `main.tex:617`). -/
theorem isDensityMatrix_isotropicSinglet {p : ℝ} (hp0 : -(1 / 3 : ℝ) ≤ p) (hp1 : p ≤ 1) :
    IsDensityMatrix (isotropicSinglet p) := by
  have hdecomp : isotropicSinglet p =
      (((1 + 3 * p) / 4 : ℝ) : ℂ) • pureState bellPsiMinus +
        (((1 - p) / 4 : ℝ) : ℂ) •
          (pureState bellPhiPlus + pureState bellPhiMinus + pureState bellPsiPlus) := by
    have h1 : (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
        pureState bellPhiPlus + pureState bellPhiMinus + pureState bellPsiPlus +
          pureState bellPsiMinus := sum_pureState_bellBasis.symm
    rw [isotropicSinglet, h1, smul_add]
    have hcoef : (p : ℂ) + (((1 - p) / 4 : ℝ) : ℂ) = (((1 + 3 * p) / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [← add_assoc, add_comm ((p : ℂ) • _), add_assoc, ← add_smul, add_comm, hcoef, add_comm]
  have hsmul : ∀ (r : ℝ) (M : Matrix (Bool × Bool) (Bool × Bool) ℂ), (r : ℂ) • M = r • M := by
    intro r M
    ext i j
    simp [Complex.real_smul]
  have hc1 : 0 ≤ (1 + 3 * p) / 4 := by linarith
  have hc2 : 0 ≤ (1 - p) / 4 := by linarith
  refine ⟨?_, ?_⟩
  · rw [hdecomp, hsmul, hsmul]
    have hpsd1 : (((1 + 3 * p) / 4 : ℝ) • pureState bellPsiMinus).PosSemidef :=
      (posSemidef_pureState bellPsiMinus).smul hc1
    have hpsd2 : (((1 - p) / 4 : ℝ) •
        (pureState bellPhiPlus + pureState bellPhiMinus + pureState bellPsiPlus)).PosSemidef :=
      (((posSemidef_pureState bellPhiPlus).add (posSemidef_pureState bellPhiMinus)).add
        (posSemidef_pureState bellPsiPlus)).smul hc2
    exact hpsd1.add hpsd2
  · rw [isotropicSinglet, trace_add, trace_smul, trace_smul, trace_pureState, norm_bellPsiMinus,
      trace_one]
    simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, smul_eq_mul]
    push_cast
    ring

/-- Density-matrix expectation value `Re Tr(ρ (A ⊗ B))`. -/
noncomputable def densityCorrelation (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (A B : Matrix Bool Bool ℂ) : ℝ :=
  (ρ * (A ⊗ₖ B)).trace.re

/-- For any pure state `Ψ`, `Tr(|Ψ⟩⟨Ψ| M) = ⟨Ψ| M |Ψ⟩`. -/
theorem trace_pureState_mul {ι : Type*} [Fintype ι] (Ψ : EuclideanSpace ℂ ι)
    (M : Matrix ι ι ℂ) :
    (pureState Ψ * M).trace = star Ψ.ofLp ⬝ᵥ (M *ᵥ Ψ.ofLp) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, dotProduct,
    mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- On the isotropic mixed state `ρ_ψ(p)`, the correlation of spin observables `O(α)` and `O(β)`
scales linearly with visibility `p`: `⟨O(α) ⊗ O(β)⟩_{ρ_ψ(p)} = -p cos(α - β)`. -/
theorem densityCorrelation_isotropicSinglet (p α β : ℝ) :
    densityCorrelation (isotropicSinglet p) (spinObs α) (spinObs β) =
      -p * Real.cos (α - β) := by
  rw [densityCorrelation, isotropicSinglet, add_mul, trace_add, smul_mul_assoc, smul_mul_assoc,
    trace_smul, trace_smul, one_mul, trace_kronecker, spinObs_trace, spinObs_trace, mul_zero,
    smul_zero, add_zero, trace_pureState_mul, singlet_spin_inner, smul_eq_mul]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-! ### E91 measurement bases and the CHSH test (`main.tex:599-620`) -/

/-- Alice's three E91 measurement angles `a₁ = 0, a₂ = π/4, a₃ = π/2` corresponding to
`Z, (X+Z)/√2, X` (`main.tex:601-603`). -/
noncomputable def e91AliceAngle : Fin 3 → ℝ
  | 0 => 0
  | 1 => Real.pi / 4
  | 2 => Real.pi / 2

/-- Bob's three E91 measurement angles `b₁ = π/4, b₂ = π/2, b₃ = 3π/4` corresponding to
`(X+Z)/√2, X, (X-Z)/√2` (`main.tex:606-608`, using `3π/4` to match `(X-Z)/√2`). -/
noncomputable def e91BobAngle : Fin 3 → ℝ
  | 0 => Real.pi / 4
  | 1 => Real.pi / 2
  | 2 => 3 * Real.pi / 4

/-- Verification that Alice's angles yield the three operators `Z`, `(X+Z)/√2`, `X`
(`main.tex:603`). -/
theorem e91AliceObs_eq :
    spinObs (e91AliceAngle 0) = pauliZ ∧
    spinObs (e91AliceAngle 1) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliX + pauliZ) ∧
    spinObs (e91AliceAngle 2) = pauliX :=
  ⟨spinObs_zero, spinObs_pi_div_four, spinObs_pi_div_two⟩

/-- Verification that Bob's angles yield the three operators `(X+Z)/√2`, `X`, `(X-Z)/√2`
(`main.tex:608`). -/
theorem e91BobObs_eq :
    spinObs (e91BobAngle 0) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliX + pauliZ) ∧
    spinObs (e91BobAngle 1) = pauliX ∧
    spinObs (e91BobAngle 2) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliX - pauliZ) :=
  ⟨spinObs_pi_div_four, spinObs_pi_div_two, spinObs_three_pi_div_four⟩

/-- The E91 CHSH correlation expression `E = ⟨a₁b₁⟩ - ⟨a₁b₃⟩ + ⟨a₃b₁⟩ + ⟨a₃b₃⟩`
(`main.tex:612`). -/
def e91CHSH (E : Fin 3 → Fin 3 → ℝ) : ℝ :=
  E 0 0 - E 0 2 + E 2 0 + E 2 2

/-- In the isotropic depolarizing channel `ρ_ψ(p)`, the E91 CHSH value is `E(p) = -2√2 · p`
(`main.tex:612-619`). -/
theorem e91CHSH_isotropicSinglet (p : ℝ) :
    e91CHSH (fun i j =>
      densityCorrelation (isotropicSinglet p) (spinObs (e91AliceAngle i))
        (spinObs (e91BobAngle j))) = -(2 * Real.sqrt 2) * p := by
  simp only [e91CHSH, densityCorrelation_isotropicSinglet, e91AliceAngle, e91BobAngle]
  have h00 : Real.cos (0 - Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [zero_sub, Real.cos_neg, Real.cos_pi_div_four]
  have h02 : Real.cos (0 - 3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [zero_sub, Real.cos_neg]
    have h1 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_four]
  have h20 : Real.cos (Real.pi / 2 - Real.pi / 4) = Real.sqrt 2 / 2 := by
    have h1 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    rw [h1, Real.cos_pi_div_four]
  have h22 : Real.cos (Real.pi / 2 - 3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have h1 : Real.pi / 2 - 3 * Real.pi / 4 = -(Real.pi / 4) := by ring
    rw [h1, Real.cos_neg, Real.cos_pi_div_four]
  rw [h00, h02, h20, h22]
  ring

/-- In the eavesdropper-free pure singlet channel (`p = 1`), the E91 CHSH parameter achieves the
maximal quantum violation `-2√2` (`main.tex:614, 619`). -/
theorem e91CHSH_singlet :
    e91CHSH (fun i j =>
      pureCorrelation bellPsiMinus (spinObs (e91AliceAngle i)) (spinObs (e91BobAngle j))) =
      -(2 * Real.sqrt 2) := by
  have h := e91CHSH_isotropicSinglet 1
  simp only [isotropicSinglet_one, mul_one] at h
  have hEq : ∀ i j,
      densityCorrelation (pureState bellPsiMinus) (spinObs (e91AliceAngle i))
        (spinObs (e91BobAngle j)) =
      pureCorrelation bellPsiMinus (spinObs (e91AliceAngle i)) (spinObs (e91BobAngle j)) := by
    intro i j
    rw [densityCorrelation, trace_pureState_mul, pureCorrelation]
  simpa only [e91CHSH, hEq] using h

/-- For visibility `p ≥ 0`, the isotropic singlet state violates the classical CHSH bound
(`|E(p)| > 2`) if and only if `p > 1 / √2` (`main.tex:614-619`). -/
theorem e91CHSH_isotropicSinglet_violates_iff {p : ℝ} (hp : 0 ≤ p) :
    2 < |-(2 * Real.sqrt 2) * p| ↔ (Real.sqrt 2)⁻¹ < p := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have habs : |-(2 * Real.sqrt 2) * p| = 2 * Real.sqrt 2 * p := by
    rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
  rw [habs]
  constructor
  · intro h
    have h1 : 1 < Real.sqrt 2 * p := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hpos)
    rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h2
  · intro h
    have h1 : 1 < Real.sqrt 2 * p := by
      have := mul_lt_mul_of_pos_left h hpos
      rwa [mul_inv_cancel₀ hpos.ne'] at this
    nlinarith

/-- On the two matched E91 key-generation pairs `(a₂, b₁)` and `(a₃, b₂)`, the isotropic channel
has correlation `-p` (so `-1` when `p = 1`; `main.tex:620`). -/
theorem e91_matched_correlations_isotropic (p : ℝ) :
    densityCorrelation (isotropicSinglet p) (spinObs (e91AliceAngle 1))
        (spinObs (e91BobAngle 0)) = -p ∧
    densityCorrelation (isotropicSinglet p) (spinObs (e91AliceAngle 2))
        (spinObs (e91BobAngle 1)) = -p := by
  simp [densityCorrelation_isotropicSinglet, e91AliceAngle, e91BobAngle]

/-! ### Classical LHV CHSH bound (`-2 ≤ E ≤ 2`) and Quantum Tsirelson optimality (`|E| ≤ 2√2`) -/

/-- Deterministic local hidden variable CHSH bound: for any `a₁, a₃, b₁, b₃ ∈ {-1, 1}`,
`-2 ≤ a₁ b₁ - a₁ b₃ + a₃ b₁ + a₃ b₃ ≤ 2` (`main.tex:614`). -/
theorem e91CHSH_deterministic_bounds {a₁ a₃ b₁ b₃ : ℝ}
    (ha₁ : a₁ = 1 ∨ a₁ = -1) (ha₃ : a₃ = 1 ∨ a₃ = -1)
    (hb₁ : b₁ = 1 ∨ b₁ = -1) (hb₃ : b₃ = 1 ∨ b₃ = -1) :
    -2 ≤ a₁ * b₁ - a₁ * b₃ + a₃ * b₁ + a₃ * b₃ ∧
      a₁ * b₁ - a₁ * b₃ + a₃ * b₁ + a₃ * b₃ ≤ 2 := by
  rcases ha₁ with rfl | rfl <;> rcases ha₃ with rfl | rfl <;>
    rcases hb₁ with rfl | rfl <;> rcases hb₃ with rfl | rfl <;>
    norm_num

/-- Local hidden variable (LHV) CHSH inequality: any probability mixture over local deterministic
`±1` response functions satisfies `-2 ≤ E ≤ 2` (`main.tex:614`). -/
theorem e91CHSH_lhv_bounds {Λ : Type*} [Fintype Λ] (μ : PMF Λ)
    (A : Λ → Fin 3 → ℝ) (B : Λ → Fin 3 → ℝ)
    (hA : ∀ l i, A l i = 1 ∨ A l i = -1) (hB : ∀ l j, B l j = 1 ∨ B l j = -1) :
    -2 ≤ e91CHSH (fun i j => ∑ l, (μ l).toReal * (A l i * B l j)) ∧
      e91CHSH (fun i j => ∑ l, (μ l).toReal * (A l i * B l j)) ≤ 2 := by
  have hsum_one : ∑ l : Λ, (μ l).toReal = 1 := by
    have ht := μ.tsum_coe
    rw [tsum_fintype] at ht
    have hne : ∀ l : Λ, μ l ≠ ⊤ := fun l => PMF.apply_ne_top μ l
    have hto : ENNReal.toReal (∑ l : Λ, μ l) = 1 := by rw [ht]; simp
    rwa [ENNReal.toReal_sum (fun l _ => hne l)] at hto
  have hrewrite :
      e91CHSH (fun i j => ∑ l, (μ l).toReal * (A l i * B l j)) =
        ∑ l, (μ l).toReal *
          (A l 0 * B l 0 - A l 0 * B l 2 + A l 2 * B l 0 + A l 2 * B l 2) := by
    simp only [e91CHSH, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hrewrite]
  constructor
  · calc
      (-2 : ℝ) = ∑ l : Λ, (μ l).toReal * (-2) := by rw [← Finset.sum_mul, hsum_one, one_mul]
      _ ≤ ∑ l : Λ, (μ l).toReal *
          (A l 0 * B l 0 - A l 0 * B l 2 + A l 2 * B l 0 + A l 2 * B l 2) := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact (e91CHSH_deterministic_bounds (hA l 0) (hA l 2) (hB l 0) (hB l 2)).1
  · calc
      ∑ l : Λ, (μ l).toReal *
          (A l 0 * B l 0 - A l 0 * B l 2 + A l 2 * B l 0 + A l 2 * B l 2)
        ≤ ∑ l : Λ, (μ l).toReal * 2 := by
          refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact (e91CHSH_deterministic_bounds (hA l 0) (hA l 2) (hB l 0) (hB l 2)).2
      _ = 2 := by rw [← Finset.sum_mul, hsum_one, one_mul]

/-- The E91 quantum strategy packaged as a `Cslib.PCP.QuantumStrategy` on `Fin 3 × Fin 3`. -/
noncomputable def e91QuantumStrategy : QuantumStrategy (Fin 3) (Fin 3) Bool Bool Bool Bool where
  state := bellPsiMinus
  norm_state := norm_bellPsiMinus
  alice i := spinPOVM (e91AliceAngle i)
  bob j := spinPOVM (e91BobAngle j)

/-- The `QuantumStrategy.correlation` of `e91QuantumStrategy` matches `pureCorrelation`. -/
theorem correlation_e91QuantumStrategy (i j : Fin 3) :
    e91QuantumStrategy.correlation i j =
      pureCorrelation bellPsiMinus (spinObs (e91AliceAngle i)) (spinObs (e91BobAngle j)) := by
  simp [QuantumStrategy.correlation, e91QuantumStrategy, pureCorrelation]

/-- Quantum Tsirelson optimality for E91: every `QuantumStrategy` satisfies
`-2√2 ≤ E ≤ 2√2`, proving that `-2√2` attained by `e91QuantumStrategy` is genuinely maximal
(`main.tex:614, 619`). Proved directly from `Cslib.PCP.QuantumStrategy.chsh_correlation_le`. -/
theorem e91CHSH_quantum_bounds {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : QuantumStrategy (Fin 3) (Fin 3) Bool Bool ι κ) :
    -(2 * Real.sqrt 2) ≤ e91CHSH S.correlation ∧ e91CHSH S.correlation ≤ 2 * Real.sqrt 2 := by
  constructor
  · let Sflip : QuantumStrategy (Fin 3) (Fin 3) Bool Bool ι κ :=
      { state := S.state
        norm_state := S.norm_state
        alice := fun i =>
          { effect := fun a => (S.alice i).effect (!a)
            posSemidef := fun a => (S.alice i).posSemidef (!a)
            sum_effect := by
              simpa [Fintype.sum_bool, add_comm] using (S.alice i).sum_effect }
        bob := S.bob }
    have hflip : ∀ x y, Sflip.correlation x y = -S.correlation x y := by
      intro x y
      rw [QuantumStrategy.correlation_eq, QuantumStrategy.correlation_eq]
      simp only [QuantumStrategy.prob_eq, Sflip, Bool.not_false, Bool.not_true]
      ring
    have hle := QuantumStrategy.chsh_correlation_le Sflip 2 0 0 2
    simp only [hflip] at hle
    simp only [e91CHSH]
    linarith
  · have hle := QuantumStrategy.chsh_correlation_le S 2 0 0 2
    simp only [e91CHSH]
    linarith

/-! ### Basis-sifting partition of the 9 E91 basis pairs (`main.tex:547`) -/

/-- Whether Alice's basis `i` and Bob's basis `j` coincide in E91 (`(a₂, b₁)` or `(a₃, b₂)`). -/
def e91IsMatchedPair (p : Fin 3 × Fin 3) : Bool :=
  (p.1 == 1 && p.2 == 0) || (p.1 == 2 && p.2 == 1)

/-- Whether `(i, j)` participates in the E91 CHSH inequality
(`(a₁,b₁), (a₁,b₃), (a₃,b₁), (a₃,b₃)`). -/
def e91IsChshPair (p : Fin 3 × Fin 3) : Bool :=
  (p.1 == 0 || p.1 == 2) && (p.2 == 0 || p.2 == 2)

/-- Under independent uniform basis selection over `Fin 3 × Fin 3`, exactly `2/9` of pairs match
for key sifting, `4/9` are used in the CHSH test, and `3/9 = 1/3` are discarded (disjoint
partition of all `9` pairs; cf. `main.tex:547`). -/
theorem e91_basis_pair_counts :
    ((Finset.univ.filter fun p : Fin 3 × Fin 3 => e91IsMatchedPair p = true).card = 2) ∧
    ((Finset.univ.filter fun p : Fin 3 × Fin 3 => e91IsChshPair p = true).card = 4) ∧
    (∀ p : Fin 3 × Fin 3, ¬(e91IsMatchedPair p = true ∧ e91IsChshPair p = true)) := by
  decide

/-! ### Formalization Note witnesses for compiled-source discrepancies (`main.tex:594, 606`) -/

/-- Source-discrepancy witness (`main.tex:606`): if Bob's third angle is taken literally as
`b₃ = 3π/2` (giving `O(3π/2) = -X` instead of `(X - Z)/√2 = O(3π/4)` from `main.tex:608`), the
CHSH value on the singlet state is `1 - √2`, which lies inside the classical interval `[-2, 2]`
and does not equal `-2√2`. -/
theorem e91CHSH_literal_three_pi_div_two :
    let bobLiteral : Fin 3 → ℝ := ![Real.pi / 4, Real.pi / 2, 3 * Real.pi / 2]
    let E := e91CHSH (fun i j =>
      pureCorrelation bellPsiMinus (spinObs (e91AliceAngle i)) (spinObs (bobLiteral j)))
    E = 1 - Real.sqrt 2 ∧ (-2 ≤ E ∧ E ≤ 2) ∧ E ≠ -(2 * Real.sqrt 2) := by
  dsimp only
  have hval : e91CHSH (fun i j =>
      pureCorrelation bellPsiMinus (spinObs (e91AliceAngle i))
        (spinObs ((![Real.pi / 4, Real.pi / 2, 3 * Real.pi / 2] : Fin 3 → ℝ) j))) =
      1 - Real.sqrt 2 := by
    simp only [e91CHSH, singlet_spin_correlation, e91AliceAngle, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have h00 : Real.cos (0 - Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [zero_sub, Real.cos_neg, Real.cos_pi_div_four]
    have h02 : Real.cos (0 - 3 * Real.pi / 2) = 0 := by
      rw [zero_sub, Real.cos_neg]
      have h1 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [h1, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    have h20 : Real.cos (Real.pi / 2 - Real.pi / 4) = Real.sqrt 2 / 2 := by
      have h1 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
      rw [h1, Real.cos_pi_div_four]
    have h22 : Real.cos (Real.pi / 2 - 3 * Real.pi / 2) = -1 := by
      have h1 : Real.pi / 2 - 3 * Real.pi / 2 = -Real.pi := by ring
      rw [h1, Real.cos_neg, Real.cos_pi]
    rw [h00, h02, h20, h22]
    ring
  rw [hval]
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨rfl, ⟨by linarith, by linarith⟩, by linarith⟩

/-- Source-discrepancy witness (`main.tex:594`): using `|Ψ⁺⟩` instead of the singlet `|Ψ⁻⟩` yields
CHSH value `E = 0` (inside `[-2, 2]`, failing to violate CHSH) and positive correlation `+1` rather
than anti-correlation `-1` on the matched `X` basis `(a₃, b₂)`. -/
theorem e91CHSH_bellPsiPlus :
    e91CHSH (fun i j =>
      pureCorrelation bellPsiPlus (spinObs (e91AliceAngle i)) (spinObs (e91BobAngle j))) = 0 ∧
    pureCorrelation bellPsiPlus (spinObs (e91AliceAngle 2)) (spinObs (e91BobAngle 1)) = 1 := by
  have hcorr (α β : ℝ) :
      pureCorrelation bellPsiPlus (spinObs α) (spinObs β) = -Real.cos (α + β) := by
    have hinner :
        star bellPsiPlus.ofLp ⬝ᵥ ((spinObs α ⊗ₖ spinObs β) *ᵥ bellPsiPlus.ofLp) =
          ((-Real.cos (α + β) : ℝ) : ℂ) := by
      rw [bellPsiPlus_inner_kronecker, Real.cos_add]
      simp only [spinObs, Matrix.add_apply, Matrix.smul_apply, pauliZ_apply, pauliX_apply,
        smul_eq_mul, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte]
      push_cast
      ring
    rw [pureCorrelation, hinner, Complex.ofReal_re]
  constructor
  · simp only [e91CHSH, hcorr, e91AliceAngle, e91BobAngle]
    have h00 : Real.cos (0 + Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [zero_add, Real.cos_pi_div_four]
    have h02 : Real.cos (0 + 3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [zero_add]
      have h1 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [h1, Real.cos_pi_sub, Real.cos_pi_div_four]
    have h20 : Real.cos (Real.pi / 2 + Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      have h1 : Real.pi / 2 + Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [h1, Real.cos_pi_sub, Real.cos_pi_div_four]
    have h22 : Real.cos (Real.pi / 2 + 3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      have h1 : Real.pi / 2 + 3 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
      rw [h1, Real.cos_add_pi, Real.cos_pi_div_four]
    rw [h00, h02, h20, h22]
    ring
  · rw [hcorr]
    simp only [e91AliceAngle, e91BobAngle]
    have hpi : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
    rw [hpi, Real.cos_pi]
    norm_num

end Papers.arxiv_2408_06964
