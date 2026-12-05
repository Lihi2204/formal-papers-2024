module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Sutcliffe, "Smarter k-Partitioning
   of ZX-Diagrams for Improved Quantum Circuit Simulation", arXiv:2409.00828,
   https://arxiv.org/abs/2409.00828. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ZX-Calculus Spiders, Cutting Decompositions, and Partitionability Rewrite Rules

This module formalizes the linear-algebraic ZX-calculus background from Section 2 and the
partitionability-improving rewrite rules from Appendix E of Matthew Sutcliffe,
*"Smarter k-Partitioning of ZX-Diagrams for Improved Quantum Circuit Simulation"*
(`arXiv:2409.00828`, `main.tex:50-116`, `main.tex:574-602`).

## Main definitions

* `Papers.arxiv_2409_00828.zSpider`: `n`-input, `m`-output green Z-spider `Z_n^m(α)`.
* `Papers.arxiv_2409_00828.hadamardTensor`: `n`-qubit tensor power `H^{⊗ n}` of the Hadamard
  gate, matching `Cslib.Quantum.Gate.hadamard` at `n = 1`.
* `Papers.arxiv_2409_00828.xSpider`: `n`-input, `m`-output red X-spider `X_n^m(α)`.
* `Papers.arxiv_2409_00828.xSpiderCutTerm`, `Papers.arxiv_2409_00828.zSpiderCutTerm`:
  rank-one Clifford spider terms appearing in the cutting decomposition (`fig:cutting`).
* `Papers.arxiv_2409_00828.bialgebraLHS`, `Papers.arxiv_2409_00828.bialgebraRHS`: the
  complete bipartite `K_{n,m}` and single-bridge ZX-diagrams of the generalized bialgebra rule
  (`app:improvingPartitionability`).
* `Papers.arxiv_2409_00828.hadamardCliquePhase`: phase factor `∏_{i < j} (-1)^{x_i ∧ x_j}`
  toggling all Hadamard edges among `n` like-colored spiders (`main.tex:591-595`).

## Main results

* `Papers.arxiv_2409_00828.hadamardTensor_mul_self`: `H^{⊗ n} * H^{⊗ n} = 1`.
* `Papers.arxiv_2409_00828.hadamard_euler_decomp`: Euler decomposition of `H` into `Z(π/2)`
  and `X(π/2)` spiders (`main.tex:58-60`).
* `Papers.arxiv_2409_00828.zSpider_fusion`, `Papers.arxiv_2409_00828.xSpider_fusion`,
  `Papers.arxiv_2409_00828.color_change_x_to_z`: fundamental ZX rewrite rules (`fig:zxrules`).
* `Papers.arxiv_2409_00828.strongSim_measure_eq_norm_sq`: strong simulation Born-rule
  relation `P = |A|^2` via `Cslib.Quantum.Circuit.measure` (`main.tex:76`).
* `Papers.arxiv_2409_00828.twoTState_eq_sum_two_stabilizer`: exact 2-to-2 stabilizer
  decomposition of two T-spiders (`main.tex:82-86`).
* `Papers.arxiv_2409_00828.zSpider_cutting_decomp`,
  `Papers.arxiv_2409_00828.xSpider_cutting_decomp`,
  `Papers.arxiv_2409_00828.wire_cutting_decomp`: exact spider and edge cutting decompositions
  (`fig:cutting`, `main.tex:95-99`).
* `Papers.arxiv_2409_00828.bialgebra_eq` and
  `Papers.arxiv_2409_00828.completeBipartite_vertex_cut_ge_min`: generalized bialgebra identity
  and `min(n, m)`-to-`1` cut reduction (`main.tex:585-589`).
* `Papers.arxiv_2409_00828.hadamard_clique_toggle_one_cut`: exact 1-cut (2-term) Clifford
  decomposition of toggling all Hadamard edges among `n` Z-spiders (`main.tex:591-595`).
-/

public section

namespace Papers.arxiv_2409_00828

open Cslib.Quantum Matrix Real
open scoped BigOperators Finset

/-! ### Z-spiders, Hadamard tensor powers, and X-spiders -/

/-- The `n`-input, `m`-output green Z-spider
`Z_n^m(α) = |0⟩^{⊗m}⟨0|^{⊗n} + e^{iα}|1⟩^{⊗m}⟨1|^{⊗n}` (`main.tex:52-56`). -/
noncomputable def zSpider (n m : ℕ) (α : ℝ) : Matrix (Fin m → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦
    (if (∀ i, y i = false) ∧ (∀ j, x j = false) then (1 : ℂ) else 0) +
    (if (∀ i, y i = true) ∧ (∀ j, x j = true) then Complex.exp (Complex.I * α) else 0)

/-- Entry formula for a Z-spider `zSpider n m α`. -/
theorem zSpider_apply (n m : ℕ) (α : ℝ) (y : Fin m → Bool) (x : Fin n → Bool) :
    zSpider n m α y x =
      (if (∀ i, y i = false) ∧ (∀ j, x j = false) then (1 : ℂ) else 0) +
      (if (∀ i, y i = true) ∧ (∀ j, x j = true) then
        Complex.exp (Complex.I * α) else 0) := by
  rfl

/-- The `n`-qubit tensor power `H^{⊗ n}` of the single-qubit Hadamard gate (`main.tex:58-60`). -/
noncomputable def hadamardTensor (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦
    ((Real.sqrt 2 : ℂ)⁻¹ ^ n) * ∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1

/-- Entry formula for the `n`-qubit Hadamard tensor `hadamardTensor n`. -/
theorem hadamardTensor_apply (n : ℕ) (y x : Fin n → Bool) :
    hadamardTensor n y x =
      ((Real.sqrt 2 : ℂ)⁻¹ ^ n) * ∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1 := by
  rfl

/-- The `n`-input, `m`-output red X-spider `X_n^m(α) = H^{⊗m} Z_n^m(α) H^{⊗n}`
(`main.tex:52-56`). -/
noncomputable def xSpider (n m : ℕ) (α : ℝ) : Matrix (Fin m → Bool) (Fin n → Bool) ℂ :=
  hadamardTensor m * zSpider n m α * hadamardTensor n

/-- A spider phase is Clifford if it is an integer multiple of `π / 2` (`main.tex:78`). -/
def IsCliffordPhase (α : ℝ) : Prop :=
  ∃ k : ℤ, α = k * (Real.pi / 2)

/-- A spider phase is a T-spider phase if it is an odd integer multiple of `π / 4`
(`main.tex:78`). -/
def IsTSpiderPhase (α : ℝ) : Prop :=
  ∃ k : ℤ, Odd k ∧ α = k * (Real.pi / 4)

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv]
  congr 1
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma inv_sqrt_two_sq_pow_mul_two_pow (n : ℕ) :
    ((Real.sqrt 2 : ℂ)⁻¹ ^ n) * ((Real.sqrt 2 : ℂ)⁻¹ ^ n) * (2 : ℂ) ^ n = 1 := by
  rw [← mul_pow, inv_sqrt_two_mul_self, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]

private lemma exp_I_mul_pi_div_two : Complex.exp (Complex.I * (Real.pi / 2 : ℂ)) = Complex.I := by
  have h : Complex.I * (Real.pi / 2 : ℂ) = ↑(Real.pi / 2) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma exp_I_mul_neg_pi_div_two :
    Complex.exp (Complex.I * (-(Real.pi / 2 : ℂ))) = -Complex.I := by
  have h : Complex.I * (-(Real.pi / 2 : ℂ)) = ↑(-(Real.pi / 2)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- At `n = 1`, `hadamardTensor 1` agrees with `Cslib.Quantum.Gate.hadamard`. -/
theorem hadamardTensor_one_eq_gate :
    hadamardTensor 1 = (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  rw [hadamardTensor_apply, Gate.hadamard_apply, pow_one, Fin.prod_univ_one, mul_comm]
  simp only [Complex.ofReal_inv]

/-- `H^{⊗ n}` is self-inverse: `H^{⊗ n} * H^{⊗ n} = 1`. -/
theorem hadamardTensor_mul_self (n : ℕ) : hadamardTensor n * hadamardTensor n = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hfactor :
      (∑ z : Fin n → Bool, hadamardTensor n y z * hadamardTensor n z x) =
        ((Real.sqrt 2 : ℂ)⁻¹ ^ n) * ((Real.sqrt 2 : ℂ)⁻¹ ^ n) *
          ∑ z : Fin n → Bool,
            ∏ i : Fin n,
              (if y i && z i then (-1 : ℂ) else 1) * (if z i && x i then (-1 : ℂ) else 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hadamardTensor_apply, hadamardTensor_apply, Finset.prod_mul_distrib]
    ring
  rw [hfactor]
  have hswap :
      (∑ z : Fin n → Bool,
          ∏ i : Fin n,
            (if y i && z i then (-1 : ℂ) else 1) * (if z i && x i then (-1 : ℂ) else 1)) =
        ∏ i : Fin n,
          ∑ b : Bool,
            (if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1) := by
    symm
    exact Fintype.prod_sum (fun i b ↦
      (if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1))
  rw [hswap]
  have hterm :
      (∏ i : Fin n,
          ∑ b : Bool,
            (if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1)) =
        if y = x then (2 : ℂ) ^ n else 0 := by
    have hinner : ∀ i : Fin n,
        (∑ b : Bool,
            (if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1)) =
          if y i = x i then (2 : ℂ) else 0 := fun i ↦ by
      rw [Fintype.sum_bool]
      cases y i <;> cases x i <;> norm_num
    simp_rw [hinner]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · have hne : ∃ i, y i ≠ x i := by
        by_contra h
        push Not at h
        exact hyx (funext h)
      rcases hne with ⟨i, hi⟩
      rw [ite_eq_right hyx]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [hterm]
  split_ifs with hyx
  · exact inv_sqrt_two_sq_pow_mul_two_pow n
  · simp

/-- Color change rule: conjugating an X-spider by Hadamard tensors yields a Z-spider
(`fig:zxrules`, `main.tex:64-70`). -/
theorem color_change_x_to_z (n m : ℕ) (α : ℝ) :
    hadamardTensor m * xSpider n m α * hadamardTensor n = zSpider n m α := by
  simp only [xSpider, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hadamardTensor m), hadamardTensor_mul_self, Matrix.one_mul,
    hadamardTensor_mul_self, Matrix.mul_one]

/-- Z-spider phase periodicity modulo `2π` (`main.tex:56`). -/
theorem zSpider_phase_periodic (n m : ℕ) (α : ℝ) (k : ℤ) :
    zSpider n m (α + 2 * Real.pi * k) = zSpider n m α := by
  ext y x
  simp only [zSpider_apply]
  have hexp :
      Complex.exp (Complex.I * ↑(α + 2 * Real.pi * k)) = Complex.exp (Complex.I * ↑α) := by
    push_cast
    rw [mul_add, Complex.exp_add]
    have h1 : Complex.exp (Complex.I * (2 * ↑Real.pi * ↑k)) = 1 := by
      have harg : Complex.I * (2 * ↑Real.pi * ↑k) = ↑k * (2 * ↑Real.pi * Complex.I) := by
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1, mul_one]
  rw [hexp]

/-- X-spider phase periodicity modulo `2π` (`main.tex:56`). -/
theorem xSpider_phase_periodic (n m : ℕ) (α : ℝ) (k : ℤ) :
    xSpider n m (α + 2 * Real.pi * k) = xSpider n m α := by
  simp only [xSpider, zSpider_phase_periodic]

/-- The 1-input, 1-output zero-phase Z-spider is the identity (`fig:zxrules`). -/
theorem zSpider_one_one_zero : zSpider 1 1 0 = 1 := by
  ext y x
  rw [zSpider_apply, Matrix.one_apply]
  have hyx : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  simp only [hyx, Fin.forall_fin_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  cases y 0 <;> cases x 0 <;> simp

/-- The 1-input, 1-output zero-phase X-spider is the identity (`fig:zxrules`). -/
theorem xSpider_one_one_zero : xSpider 1 1 0 = 1 := by
  rw [xSpider, zSpider_one_one_zero, Matrix.mul_one, hadamardTensor_mul_self]

/-- The Z-spider `Z_1^1(π)` equals `Cslib.Quantum.Gate.pauliZ`. -/
theorem zSpider_one_one_pi :
    zSpider 1 1 Real.pi = (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  rw [zSpider_apply, Gate.pauliZ_apply]
  simp only [Fin.forall_fin_one]
  have hpi : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  rw [hpi]
  cases y 0 <;> cases x 0 <;> simp

/-- The Z-spider `Z_1^1(π/4)` equals `Cslib.Quantum.Gate.phaseT`. -/
theorem zSpider_one_one_pi_div_four :
    zSpider 1 1 (Real.pi / 4) = (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  rw [zSpider_apply, Gate.phaseT_apply]
  simp only [Fin.forall_fin_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  cases y 0 <;> cases x 0 <;> simp

/-- Explicit closed-form entry formula for any X-spider `X_n^m(α)`. -/
theorem xSpider_apply (n m : ℕ) (α : ℝ) (y : Fin m → Bool) (x : Fin n → Bool) :
    xSpider n m α y x =
      ((Real.sqrt 2 : ℂ)⁻¹ ^ (m + n)) *
        (1 + Complex.exp (Complex.I * α) *
          (∏ i : Fin m, if y i then (-1 : ℂ) else 1) *
          (∏ j : Fin n, if x j then (-1 : ℂ) else 1)) := by
  rw [xSpider, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, zSpider_apply, hadamardTensor_apply]
  have hsplit :
      (∑ v : Fin n → Bool,
          (∑ u : Fin m → Bool,
            ((Real.sqrt 2 : ℂ)⁻¹ ^ m * ∏ i : Fin m, if y i && u i then (-1 : ℂ) else 1) *
              ((if (∀ i, u i = false) ∧ (∀ j, v j = false) then (1 : ℂ) else 0) +
                if (∀ i, u i = true) ∧ (∀ j, v j = true) then
                  Complex.exp (Complex.I * α) else 0)) *
            ((Real.sqrt 2 : ℂ)⁻¹ ^ n * ∏ j : Fin n, if v j && x j then (-1 : ℂ) else 1)) =
        (∑ v : Fin n → Bool, ∑ u : Fin m → Bool,
          if u = (fun _ ↦ false) ∧ v = (fun _ ↦ false) then
            ((Real.sqrt 2 : ℂ)⁻¹ ^ m * ∏ i : Fin m, if y i && u i then (-1 : ℂ) else 1) *
              ((Real.sqrt 2 : ℂ)⁻¹ ^ n * ∏ j : Fin n, if v j && x j then (-1 : ℂ) else 1)
          else 0) +
        (∑ v : Fin n → Bool, ∑ u : Fin m → Bool,
          if u = (fun _ ↦ true) ∧ v = (fun _ ↦ true) then
            ((Real.sqrt 2 : ℂ)⁻¹ ^ m * ∏ i : Fin m, if y i && u i then (-1 : ℂ) else 1) *
              Complex.exp (Complex.I * α) *
              ((Real.sqrt 2 : ℂ)⁻¹ ^ n * ∏ j : Fin n, if v j && x j then (-1 : ℂ) else 1)
          else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hf : ((∀ i, u i = false) ∧ (∀ j, v j = false)) ↔
        (u = (fun _ ↦ false) ∧ v = (fun _ ↦ false)) := by
      simp only [funext_iff]
    have ht : ((∀ i, u i = true) ∧ (∀ j, v j = true)) ↔
        (u = (fun _ ↦ true) ∧ v = (fun _ ↦ true)) := by
      simp only [funext_iff]
    simp only [hf, ht]
    split_ifs <;> ring
  rw [hsplit]
  have hfalse :
      (∑ v : Fin n → Bool, ∑ u : Fin m → Bool,
          if u = (fun _ ↦ false) ∧ v = (fun _ ↦ false) then
            ((Real.sqrt 2 : ℂ)⁻¹ ^ m * ∏ i : Fin m, if y i && u i then (-1 : ℂ) else 1) *
              ((Real.sqrt 2 : ℂ)⁻¹ ^ n * ∏ j : Fin n, if v j && x j then (-1 : ℂ) else 1)
          else 0) = (Real.sqrt 2 : ℂ)⁻¹ ^ (m + n) := by
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · rw [Finset.sum_eq_single (fun _ ↦ false)]
      · simp [pow_add]
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htrue :
      (∑ v : Fin n → Bool, ∑ u : Fin m → Bool,
          if u = (fun _ ↦ true) ∧ v = (fun _ ↦ true) then
            ((Real.sqrt 2 : ℂ)⁻¹ ^ m * ∏ i : Fin m, if y i && u i then (-1 : ℂ) else 1) *
              Complex.exp (Complex.I * α) *
              ((Real.sqrt 2 : ℂ)⁻¹ ^ n * ∏ j : Fin n, if v j && x j then (-1 : ℂ) else 1)
          else 0) =
        ((Real.sqrt 2 : ℂ)⁻¹ ^ (m + n)) *
          (Complex.exp (Complex.I * α) *
            (∏ i : Fin m, if y i then (-1 : ℂ) else 1) *
            (∏ j : Fin n, if x j then (-1 : ℂ) else 1)) := by
    rw [Finset.sum_eq_single (fun _ ↦ true)]
    · rw [Finset.sum_eq_single (fun _ ↦ true)]
      · simp only [Bool.and_true, Bool.true_and, and_self, ↓reduceIte, pow_add]
        ring
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfalse, htrue]
  ring

/-- The X-spider `X_1^1(π)` equals `Cslib.Quantum.Gate.not` (the Pauli-X gate). -/
theorem xSpider_one_one_pi :
    xSpider 1 1 Real.pi = (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  rw [xSpider_apply, Gate.not_apply]
  have hiff : (y = fun _ ↦ !x 0) ↔ y 0 = !x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  simp only [hiff, Fin.prod_univ_one]
  have hpi : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹ ^ (1 + 1)) = (2 : ℂ)⁻¹ := by
    rw [pow_succ, pow_one, inv_sqrt_two_mul_self]
  rw [hpi, hsq]
  cases y 0 <;> cases x 0 <;> norm_num

/-- Euler decomposition of the Hadamard gate into `Z(π/2)` and `X(π/2)` spiders
(`main.tex:58-60`, `hadDef`). -/
theorem hadamard_euler_decomp :
    hadamardTensor 1 =
      Complex.exp (-Complex.I * (Real.pi / 4)) •
        (zSpider 1 1 (Real.pi / 2) * xSpider 1 1 (Real.pi / 2) * zSpider 1 1 (Real.pi / 2)) := by
  have hexp_pi2 : Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I := by
    simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using exp_I_mul_pi_div_two
  have hexp_neg_pi4 :
      Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) =
        (Real.sqrt 2 : ℂ)⁻¹ * (1 - Complex.I) := by
    have h : -Complex.I * (Real.pi / 4 : ℂ) = ↑(-(Real.pi / 4)) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hinv : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hne]
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    push_cast
    rw [hinv]
    ring
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹ ^ (1 + 1)) = (2 : ℂ)⁻¹ := by
    rw [pow_succ, pow_one, inv_sqrt_two_mul_self]
  ext y x
  rw [hadamardTensor_apply, Matrix.smul_apply, smul_eq_mul, pow_one, Fin.prod_univ_one]
  simp only [Matrix.mul_apply, zSpider_apply, xSpider_apply, Fin.forall_fin_one,
    Fin.prod_univ_one, hexp_pi2, hsq]
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      (∑ z : Fin 1 → Bool, f z) = f (fun _ ↦ true) + f (fun _ ↦ false) := fun f ↦ by
    let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv e (fun b ↦ f (fun _ ↦ b)) f (fun _ ↦ rfl), Fintype.sum_bool]
  simp_rw [hsum]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  rw [hexp_neg_pi4]
  cases y 0 <;> cases x 0 <;> simp <;> ring_nf <;> simp only [Complex.I_sq, hI3, hI4] <;> ring

/-- Z-spider fusion rule: two Z-spiders connected by `k ≥ 1` wires fuse and sum their phases
(`fig:zxrules`, `main.tex:64-70`). -/
theorem zSpider_fusion (n k m : ℕ) (hk : 1 ≤ k) (α β : ℝ) :
    zSpider k m α * zSpider n k β = zSpider n m (α + β) := by
  ext y x
  rw [Matrix.mul_apply, zSpider_apply]
  simp_rw [zSpider_apply]
  have hk_ne : (fun _ : Fin k ↦ false) ≠ (fun _ : Fin k ↦ true) := fun h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩
    simp at h0
  have hexp : Complex.exp (Complex.I * ↑(α + β)) =
      Complex.exp (Complex.I * ↑α) * Complex.exp (Complex.I * ↑β) := by
    push_cast
    rw [mul_add, Complex.exp_add]
  rw [hexp]
  have hsum :
      (∑ z : Fin k → Bool,
          ((if (∀ i, y i = false) ∧ (∀ j, z j = false) then (1 : ℂ) else 0) +
            if (∀ i, y i = true) ∧ (∀ j, z j = true) then
              Complex.exp (Complex.I * ↑α) else 0) *
          ((if (∀ i, z i = false) ∧ (∀ j, x j = false) then (1 : ℂ) else 0) +
            if (∀ i, z i = true) ∧ (∀ j, x j = true) then
              Complex.exp (Complex.I * ↑β) else 0)) =
        (∑ z : Fin k → Bool,
          if z = (fun _ ↦ false) then
            if (∀ i, y i = false) ∧ (∀ j, x j = false) then (1 : ℂ) else 0
          else 0) +
        (∑ z : Fin k → Bool,
          if z = (fun _ ↦ true) then
            if (∀ i, y i = true) ∧ (∀ j, x j = true) then
              Complex.exp (Complex.I * ↑α) * Complex.exp (Complex.I * ↑β)
            else 0
          else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hzf : z = (fun _ ↦ false)
    · subst hzf
      have hnot : ¬ (∀ i : Fin k, false = true) := fun h ↦ by
        have := h ⟨0, by omega⟩
        simp at this
      simp only [hnot, and_false, false_and, ↓reduceIte, add_zero, hk_ne]
      by_cases hy : ∀ i, y i = false <;> by_cases hx : ∀ j, x j = false <;> simp [hy, hx]
    · by_cases hzt : z = (fun _ ↦ true)
      · subst hzt
        have hnot : ¬ (∀ i : Fin k, true = false) := fun h ↦ by
          have := h ⟨0, by omega⟩
          simp at this
        simp only [hnot, and_false, false_and, ↓reduceIte, zero_add, hzf]
        by_cases hy : ∀ i, y i = true <;> by_cases hx : ∀ j, x j = true <;> simp [hy, hx]
      · have hnf : ¬ (∀ i, z i = false) := fun h ↦ hzf (funext h)
        have hnt : ¬ (∀ i, z i = true) := fun h ↦ hzt (funext h)
        simp [hzf, hzt, hnf, hnt]
  rw [hsum, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- X-spider fusion rule: two X-spiders connected by `k ≥ 1` wires fuse and sum their phases
(`fig:zxrules`, `main.tex:64-70`). -/
theorem xSpider_fusion (n k m : ℕ) (hk : 1 ≤ k) (α β : ℝ) :
    xSpider k m α * xSpider n k β = xSpider n m (α + β) := by
  simp only [xSpider, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hadamardTensor k), hadamardTensor_mul_self, Matrix.one_mul,
    ← Matrix.mul_assoc (zSpider k m α), zSpider_fusion n k m hk α β]

/-! ### Strong simulation and 2-to-2 stabilizer state decomposition -/

/-- The strong simulation probability amplitude `⟨y | C | x⟩` of a quantum circuit `C` on input
bitstring `x` and output bitstring `y` (`main.tex:76`). -/
noncomputable def strongSimAmplitude {n : ℕ} (C : Circuit n) (x y : Fin n → Bool) : ℂ :=
  (C.run x).ofLp y

/-- Strong simulation amplitude equals the `(y, x)` matrix entry of `C.matrix`, obtained by
plugging input `x` and output `y` with normalized X-spiders `X_0^1(x_i π)` and `X_1^0(y_i π)`
(`main.tex:76`). -/
theorem strongSimAmplitude_eq_matrix_entry {n : ℕ} (C : Circuit n) (x y : Fin n → Bool) :
    strongSimAmplitude C x y = (C.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x := by
  rw [strongSimAmplitude, Circuit.run, Circuit.eval, unitaryEquiv_apply, Matrix.mulVec]
  simp only [dotProduct, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Born-rule probability for strong simulation: measuring `C |x⟩` yields `y` with probability
`|A|^2` (`main.tex:76`), directly reusing `Cslib.Quantum.Circuit.measure`. -/
theorem strongSim_measure_eq_norm_sq {n : ℕ} (C : Circuit n) (x y : Fin n → Bool) :
    C.measure x y = ENNReal.ofReal (‖strongSimAmplitude C x y‖ ^ 2) :=
  Circuit.measure_apply C x y

/-- Unnormalized magic T-state `|0⟩ + e^{iπ/4}|1⟩ = Z_0^1(π/4)` (`main.tex:82-86`). -/
noncomputable def tState : (Fin 1 → Bool) → ℂ :=
  fun b ↦ zSpider 0 1 (Real.pi / 4) b Fin.elim0

/-- Two-qubit tensor product of magic T-states `|T⟩ ⊗ |T⟩` (`main.tex:82-86`). -/
noncomputable def twoTState : (Fin 2 → Bool) → ℂ :=
  fun b ↦ tState (fun _ ↦ b 0) * tState (fun _ ↦ b 1)

/-- First Clifford stabilizer term `|00⟩ + i|11⟩` in the 2-to-2 T-spider decomposition
(`main.tex:82-86`, `2to2decomp`). -/
noncomputable def stabTermZero : (Fin 2 → Bool) → ℂ :=
  fun b ↦ if b 0 = b 1 then (if b 0 then Complex.I else 1) else 0

/-- Second Clifford stabilizer term `e^{iπ/4}(|01⟩ + |10⟩)` in the 2-to-2 T-spider
decomposition (`main.tex:82-86`, `2to2decomp`). -/
noncomputable def stabTermOne : (Fin 2 → Bool) → ℂ :=
  fun b ↦ if b 0 ≠ b 1 then Complex.exp (Complex.I * (Real.pi / 4)) else 0

/-- Exact 2-to-2 stabilizer decomposition: two T-spiders decompose into a sum of 2 Clifford
stabilizer terms (`main.tex:82-86`, `2to2decomp`), giving decomposition efficiency `α = 1/2`. -/
theorem twoTState_eq_sum_two_stabilizer :
    twoTState = stabTermZero + stabTermOne := by
  have hexp_sq :
      Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) *
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) = Complex.I := by
    rw [← Complex.exp_add]
    have h : Complex.I * (Real.pi / 4 : ℂ) + Complex.I * (Real.pi / 4 : ℂ) =
        Complex.I * (Real.pi / 2 : ℂ) := by ring
    rw [h]
    exact exp_I_mul_pi_div_two
  ext b
  simp only [Pi.add_apply, twoTState, tState, zSpider_apply, stabTermZero, stabTermOne,
    Fin.forall_fin_one, IsEmpty.forall_iff, and_true, Complex.ofReal_div, Complex.ofReal_ofNat]
  cases h0 : b 0 <;> cases h1 : b 1
  · simp
  · simp
  · simp
  · simp [hexp_sq]

/-- Tensor product of `2k` magic T-states decomposes as a sum of `2 ^ k` tensor-product
stabilizer states (`α = 0.5`, `main.tex:86`). -/
theorem two_k_tStates_eq_sum_two_pow_k (k : ℕ) (b : Fin k → Fin 2 → Bool) :
    (∏ i : Fin k, twoTState (b i)) =
      ∑ s : Fin k → Bool,
        ∏ i : Fin k, if s i = true then stabTermOne (b i) else stabTermZero (b i) := by
  have h1 : ∀ i : Fin k,
      twoTState (b i) =
        ∑ c : Bool, if c = true then stabTermOne (b i) else stabTermZero (b i) := by
    intro i
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [add_comm]
    exact congrFun twoTState_eq_sum_two_stabilizer (b i)
  simp_rw [h1]
  exact Fintype.prod_sum (fun i c ↦ if c = true then stabTermOne (b i) else stabTermZero (b i))

/-! ### Exact spider and edge cutting decompositions (`fig:cutting`) -/

/-- Exact value of an X-spider state `X_0^1(bπ)`: equals `√2 |b⟩`. -/
theorem xSpider_zero_one_bit (b : Bool) (y : Fin 1 → Bool) (x : Fin 0 → Bool) :
    xSpider 0 1 (if b then Real.pi else 0) y x =
      if y 0 = b then (Real.sqrt 2 : ℂ) else 0 := by
  rw [xSpider_apply, add_zero, pow_one, Fin.prod_univ_one, Finset.univ_eq_empty, Finset.prod_empty,
    mul_one]
  have hpi : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  have htwo : (Real.sqrt 2 : ℂ)⁻¹ * 2 = (Real.sqrt 2 : ℂ) := by
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne]
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
  cases b <;> cases y 0 <;> simp [hpi] <;> simpa [one_add_one_eq_two] using htwo

/-- Exact value of an X-spider effect `X_1^0(bπ)`: equals `√2 ⟨b|`. -/
theorem xSpider_one_zero_bit (b : Bool) (y : Fin 0 → Bool) (x : Fin 1 → Bool) :
    xSpider 1 0 (if b then Real.pi else 0) y x =
      if x 0 = b then (Real.sqrt 2 : ℂ) else 0 := by
  rw [xSpider_apply, zero_add, pow_one, Fin.prod_univ_one, Finset.univ_eq_empty, Finset.prod_empty,
    mul_one]
  have hpi : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  have htwo : (Real.sqrt 2 : ℂ)⁻¹ * 2 = (Real.sqrt 2 : ℂ) := by
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne]
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
  cases b <;> cases x 0 <;> simp [hpi] <;> simpa [one_add_one_eq_two] using htwo

/-- The rank-one Clifford X-spider product `(X_0^1(bπ))^{⊗m} ⊗ (X_1^0(bπ))^{⊗n}` appearing
as branch `b ∈ {0, 1}` in the cutting decomposition of a Z-spider (`fig:cutting`). -/
noncomputable def xSpiderCutTerm (n m : ℕ) (b : Bool) :
    Matrix (Fin m → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦
    (∏ i : Fin m, xSpider 0 1 (if b then Real.pi else 0) (fun _ ↦ y i) Fin.elim0) *
    (∏ j : Fin n, xSpider 1 0 (if b then Real.pi else 0) Fin.elim0 (fun _ ↦ x j))

/-- The rank-one Clifford Z-spider product `H^{⊗m} (xSpiderCutTerm n m b) H^{⊗n}` appearing as
branch `b ∈ {0, 1}` in the cutting decomposition of an X-spider (`fig:cutting`). -/
noncomputable def zSpiderCutTerm (n m : ℕ) (b : Bool) :
    Matrix (Fin m → Bool) (Fin n → Bool) ℂ :=
  hadamardTensor m * xSpiderCutTerm n m b * hadamardTensor n

private lemma xSpiderCutTerm_apply (n m : ℕ) (b : Bool) (y : Fin m → Bool)
    (x : Fin n → Bool) :
    xSpiderCutTerm n m b y x =
      if (∀ i, y i = b) ∧ (∀ j, x j = b) then (Real.sqrt 2 : ℂ) ^ (m + n) else 0 := by
  simp only [xSpiderCutTerm, Matrix.of_apply, xSpider_zero_one_bit, xSpider_one_zero_bit]
  by_cases h : (∀ i, y i = b) ∧ (∀ j, x j = b)
  · rw [ite_eq_left h]
    rcases h with ⟨hy, hx⟩
    simp only [hy, hx, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_add]
  · rw [ite_eq_right h]
    rw [not_and_or] at h
    rcases h with hy | hx
    · push Not at hy
      rcases hy with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul]
    · push Not at hx
      rcases hx with ⟨j, hj⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), mul_zero]

/-- **Z-spider cutting decomposition** (`fig:cutting`, `main.tex:95-99`): any `n`-input,
`m`-output Z-spider decomposes into a sum of two Clifford X-spider product terms, with exact
global scalar `(√2)^{-(m+n)}`. -/
theorem zSpider_cutting_decomp (n m : ℕ) (α : ℝ) :
    zSpider n m α =
      ((Real.sqrt 2 : ℂ)⁻¹ ^ (m + n)) •
        (xSpiderCutTerm n m false + Complex.exp (Complex.I * α) • xSpiderCutTerm n m true) := by
  have hcancel : (Real.sqrt 2 : ℂ)⁻¹ ^ (m + n) * (Real.sqrt 2 : ℂ) ^ (m + n) = 1 := by
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [← mul_pow, inv_mul_cancel₀ hne, one_pow]
  have hcancel_mul (z : ℂ) :
      (Real.sqrt 2 : ℂ)⁻¹ ^ (m + n) * (z * (Real.sqrt 2 : ℂ) ^ (m + n)) = z := by
    calc (Real.sqrt 2 : ℂ)⁻¹ ^ (m + n) * (z * (Real.sqrt 2 : ℂ) ^ (m + n))
        = z * ((Real.sqrt 2 : ℂ)⁻¹ ^ (m + n) * (Real.sqrt 2 : ℂ) ^ (m + n)) := by ring
      _ = z := by rw [hcancel, mul_one]
  ext y x
  simp only [zSpider_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    xSpiderCutTerm_apply]
  split_ifs
  · rw [mul_add, hcancel, hcancel_mul]
  · rw [add_zero, mul_zero, add_zero, hcancel]
  · rw [zero_add, zero_add, hcancel_mul]
  · simp

/-- **X-spider cutting decomposition** (`fig:cutting`, `main.tex:95-99`): by color symmetry, any
X-spider decomposes into a sum of two Clifford Z-spider product terms. -/
theorem xSpider_cutting_decomp (n m : ℕ) (α : ℝ) :
    xSpider n m α =
      ((Real.sqrt 2 : ℂ)⁻¹ ^ (m + n)) •
        (zSpiderCutTerm n m false + Complex.exp (Complex.I * α) • zSpiderCutTerm n m true) := by
  rw [xSpider, zSpider_cutting_decomp n m α]
  simp only [zSpiderCutTerm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

/-- **Edge cutting decomposition** (`fig:cutting`, `main.tex:97`): inserting a `0`-phase Z-spider
on a wire and cutting yields a 2-term Clifford decomposition of the identity wire. -/
theorem wire_cutting_decomp :
    (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (2 : ℂ)⁻¹ • (xSpiderCutTerm 1 1 false + xSpiderCutTerm 1 1 true) := by
  rw [← zSpider_one_one_zero, zSpider_cutting_decomp 1 1 0]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹ ^ (1 + 1)) = (2 : ℂ)⁻¹ := by
    rw [pow_succ, pow_one, inv_sqrt_two_mul_self]
  simp [hsq]

/-! ### Appendix E: Generalized bialgebra and Hadamard-connectivity toggle rules -/

/-- Left-hand side of the generalized bialgebra rule (`main.tex:585-589`): `n` zero-phase
Z-spiders connected in complete bipartite fashion `K_{n,m}` to `m` zero-phase X-spiders. -/
noncomputable def bialgebraLHS (n m : ℕ) : Matrix (Fin m → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦ ∏ i : Fin m, xSpider n 1 0 (fun _ ↦ y i) x

/-- Right-hand side of the generalized bialgebra rule (`main.tex:585-589`): a single `n`-to-`1`
X-spider composed across one bridge edge with a single `1`-to-`m` Z-spider. -/
noncomputable def bialgebraRHS (n m : ℕ) : Matrix (Fin m → Bool) (Fin n → Bool) ℂ :=
  zSpider 1 m 0 * xSpider n 1 0

private lemma sign_prod_eq_one_or_neg_one {n : ℕ} (x : Fin n → Bool) :
    (∏ j : Fin n, if x j then (-1 : ℂ) else 1) = 1 ∨
    (∏ j : Fin n, if x j then (-1 : ℂ) else 1) = -1 := by
  have hpm : ∀ s : Finset (Fin n),
      (∏ j ∈ s, if x j then (-1 : ℂ) else 1) = 1 ∨
      (∏ j ∈ s, if x j then (-1 : ℂ) else 1) = -1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => left; simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      rcases ih with h | h <;> cases x a <;> simp [h]
  exact hpm Finset.univ

private lemma xSpider_n_one_zero_apply (n : ℕ) (hn : 1 ≤ n) (b : Bool) (x : Fin n → Bool) :
    xSpider n 1 0 (fun _ ↦ b) x =
      if (if b then (-1 : ℂ) else 1) = (∏ j : Fin n, if x j then (-1 : ℂ) else 1) then
        (Real.sqrt 2 : ℂ)⁻¹ ^ (n - 1)
      else 0 := by
  rw [xSpider_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Fin.prod_univ_one]
  have hpow : (Real.sqrt 2 : ℂ)⁻¹ ^ (1 + n) * 2 = (Real.sqrt 2 : ℂ)⁻¹ ^ (n - 1) := by
    have hsplit : 1 + n = 2 + (n - 1) := by omega
    rw [hsplit, pow_add, pow_two, inv_sqrt_two_mul_self]
    ring
  have h1ne : (1 : ℂ) ≠ -1 := by norm_num
  have h1ne' : (-1 : ℂ) ≠ 1 := by norm_num
  rcases sign_prod_eq_one_or_neg_one x with hp | hp <;> cases b
  · rw [hp]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_add_one_eq_two]
    exact hpow
  · rw [hp]
    simp only [↓reduceIte, mul_one, h1ne', add_neg_cancel, mul_zero]
  · rw [hp]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, h1ne, add_neg_cancel, mul_zero]
  · rw [hp]
    simp only [↓reduceIte]
    have h2 : (1 : ℂ) + (-1 : ℂ) * (-1 : ℂ) = 2 := by norm_num
    rw [h2]
    exact hpow

/-- **Generalized bialgebra identity** (`app:improvingPartitionability`, `main.tex:585-589`):
for all `n ≥ 1` and `m ≥ 1`, the complete bipartite `K_{n,m}` spider diagram equals the
single-bridge `Z_1^m(0) ∘ X_n^1(0)` diagram up to the exact scalar `(√2)^{-(n-1)(m-1)}`. -/
theorem bialgebra_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    bialgebraLHS n m =
      ((Real.sqrt 2 : ℂ)⁻¹ ^ ((n - 1) * (m - 1))) • bialgebraRHS n m := by
  ext y x
  rw [bialgebraLHS, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, bialgebraRHS,
    Matrix.mul_apply]
  have hsum :
      (∑ b : Fin 1 → Bool, zSpider 1 m 0 y b * xSpider n 1 0 b x) =
        (if ∀ i, y i = false then xSpider n 1 0 (fun _ ↦ false) x else 0) +
        (if ∀ i, y i = true then xSpider n 1 0 (fun _ ↦ true) x else 0) := by
    let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv e
      (fun b ↦ zSpider 1 m 0 y (fun _ ↦ b) * xSpider n 1 0 (fun _ ↦ b) x) _ (fun _ ↦ rfl),
      Fintype.sum_bool, add_comm]
    simp only [zSpider_apply, Fin.forall_fin_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    simp
  rw [hsum]
  simp_rw [xSpider_n_one_zero_apply n hn]
  have hexp_mul :
      (Real.sqrt 2 : ℂ)⁻¹ ^ ((n - 1) * (m - 1)) * (Real.sqrt 2 : ℂ)⁻¹ ^ (n - 1) =
        ((Real.sqrt 2 : ℂ)⁻¹ ^ (n - 1)) ^ m := by
    rw [← pow_add, ← pow_mul]
    congr 1
    have h1 : (n - 1) * (m - 1) + (n - 1) = (n - 1) * ((m - 1) + 1) := by ring
    rw [h1, Nat.sub_add_cancel hm]
  have h1ne : (1 : ℂ) ≠ -1 := by norm_num
  have h1ne' : (-1 : ℂ) ≠ 1 := by norm_num
  rcases sign_prod_eq_one_or_neg_one x with hp | hp
  · rw [hp]
    simp only [↓reduceIte, Bool.false_eq_true, h1ne', ite_self, add_zero]
    by_cases hyf : ∀ i, y i = false
    · have hprod :
          (∏ i : Fin m, if (if y i = true then (-1 : ℂ) else 1) = 1 then
            (Real.sqrt 2 : ℂ)⁻¹ ^ (n - 1) else 0) =
            ((Real.sqrt 2 : ℂ)⁻¹ ^ (n - 1)) ^ m := by
        simp [hyf]
      rw [hprod, ite_eq_left hyf]
      exact hexp_mul.symm
    · have hne : ∃ i, y i = true := by
        by_contra h
        push Not at h
        exact hyf fun i ↦ Bool.eq_false_iff.mpr (h i)
      rcases hne with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, h1ne']),
        ite_eq_right hyf, mul_zero]
  · rw [hp]
    simp only [↓reduceIte, Bool.false_eq_true, h1ne, ite_self, zero_add]
    by_cases hyt : ∀ i, y i = true
    · have hprod :
          (∏ i : Fin m, if (if y i = true then (-1 : ℂ) else 1) = -1 then
            (Real.sqrt 2 : ℂ)⁻¹ ^ (n - 1) else 0) =
            ((Real.sqrt 2 : ℂ)⁻¹ ^ (n - 1)) ^ m := by
        simp [hyt]
      rw [hprod, ite_eq_left hyt]
      exact hexp_mul.symm
    · have hne : ∃ i, y i = false := by
        by_contra h
        push Not at h
        exact hyt fun i ↦ Bool.eq_true_of_not_eq_false (h i)
      rcases hne with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, h1ne]),
        ite_eq_right hyt, mul_zero]

/-- **Bipartite vertex-cut lower bound** (`main.tex:589`): any vertex set `S` separating all
remaining left vertices from all remaining right vertices in `K_{n,m}` has size at least
`min n m`. (Reversing bialgebra replaces this `min(n, m)`-cut bottleneck with a `1`-cut bridge.) -/
theorem completeBipartite_vertex_cut_ge_min {n m : ℕ} (S : Finset (Fin n ⊕ Fin m))
    (hsep : ∀ (a : Fin n) (b : Fin m), Sum.inl a ∉ S → Sum.inr b ∉ S → False) :
    min n m ≤ S.card := by
  by_cases hL : ∀ a : Fin n, Sum.inl a ∈ S
  · have hsub : Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ S := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact hL a
    have hcard : n ≤ S.card := by
      simpa using Finset.card_le_card hsub
    exact le_trans (min_le_left n m) hcard
  · push Not at hL
    rcases hL with ⟨a, ha⟩
    have hR : ∀ b : Fin m, Sum.inr b ∈ S := fun b ↦ by
      by_contra hb
      exact hsep a b ha hb
    have hsub : Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ S := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨b, _, rfl⟩
      exact hR b
    have hcard : m ≤ S.card := by
      simpa using Finset.card_le_card hsub
    exact le_trans (min_le_right n m) hcard

/-- Hamming weight (number of `true` entries) of a Boolean vector `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

/-- The phase factor `∏_{i < j} (-1)^{x_i ∧ x_j}` introduced by toggling all Hadamard edges
among `n` like-colored spiders (`main.tex:591-595`). -/
def hadamardCliquePhase {n : ℕ} (x : Fin n → Bool) : ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    if x p.1 && x p.2 then (-1 : ℂ) else 1

/-- The Hadamard clique phase equals `(-1)^{C(w, 2)}`, where `w = hammingWeight x`. -/
theorem hadamardCliquePhase_eq_neg_one_pow_choose {n : ℕ} (x : Fin n → Bool) :
    hadamardCliquePhase x = (-1 : ℂ) ^ (Nat.choose (hammingWeight x) 2) := by
  rw [hadamardCliquePhase]
  set S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = true
  have hprod_filter :
      (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          if x p.1 && x p.2 then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^
          ((Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).filter
            fun p ↦ x p.1 = true ∧ x p.2 = true).card := by
    rw [Finset.prod_ite]
    simp only [Bool.and_eq_true, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [hprod_filter]
  congr 1
  have hset :
      ((Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).filter
          fun p ↦ x p.1 = true ∧ x p.2 = true) =
        S.offDiag.filter (fun p ↦ p.1 < p.2) := by
    ext ⟨i, j⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
    constructor
    · rintro ⟨hij, hi, hj⟩
      exact ⟨⟨hi, hj, ne_of_lt hij⟩, hij⟩
    · rintro ⟨⟨hi, hj, _⟩, hij⟩
      exact ⟨hij, hi, hj⟩
  rw [hset]
  have htwo : 2 * (S.offDiag.filter (fun p ↦ p.1 < p.2)).card = S.card * (S.card - 1) := by
    have hdisj : Disjoint (S.offDiag.filter (fun p ↦ p.1 < p.2))
        (S.offDiag.filter (fun p ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact lt_asymm hp1.2 hp2.2
    have hunion :
        (S.offDiag.filter (fun p ↦ p.1 < p.2)) ∪ (S.offDiag.filter (fun p ↦ p.2 < p.1)) =
          S.offDiag := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · rintro ⟨hi, hj, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · left; exact ⟨⟨hi, hj, hne⟩, h⟩
        · right; exact ⟨⟨hi, hj, hne⟩, h⟩
    have hswap_card :
        (S.offDiag.filter (fun p ↦ p.2 < p.1)).card =
          (S.offDiag.filter (fun p ↦ p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    have hcard_sum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hswap_card, Finset.offDiag_card] at hcard_sum
    have hmul : S.card * S.card - S.card = S.card * (S.card - 1) := by
      cases S.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  rw [hammingWeight, Nat.choose_two_right, ← htwo, mul_comm 2, Nat.mul_div_left _ (by decide)]

private lemma neg_one_pow_choose_two_eq (w : ℕ) :
    (-1 : ℂ) ^ (Nat.choose w 2) =
      ((1 - Complex.I) / 2) * Complex.I ^ w + ((1 + Complex.I) / 2) * (-Complex.I) ^ w := by
  induction w with
  | zero =>
    simp only [Nat.choose_zero_succ, pow_zero, mul_one]
    ring
  | succ k ih =>
    have hchoose : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hchoose, pow_add, ih, pow_succ, pow_succ]
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    have hnI4 : (-Complex.I) ^ 4 = 1 := by
      calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [neg_sq, Complex.I_sq]
        _ = 1 := by norm_num
    have h14 : (-1 : ℂ) ^ 4 = 1 := by norm_num
    have hq : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
    have hstep : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rw [hq]
    simp only [pow_add, pow_mul, hI4, hnI4, h14, one_pow, one_mul]
    rcases hstep with h0 | h1 | h2 | h3
    · rw [h0]; ring_nf; rw [Complex.I_sq]; ring
    · rw [h1]; ring_nf
    · rw [h2]; ring_nf; rw [hI4, Complex.I_sq]
    · rw [h3]; ring_nf

/-- **Derived Hadamard-connectivity toggle rule** (`app:improvingPartitionability`,
`main.tex:591-595`): toggling all Hadamard edges among any `n` like-colored spiders decomposes
into a sum of just 2 product-phase Clifford terms (at the cost of a single cut, independent of
`n`), shifting each spider's phase by `+π/2` in branch `0` and `-π/2` in branch `1`. -/
theorem hadamard_clique_toggle_one_cut (n : ℕ) (x : Fin n → Bool) :
    hadamardCliquePhase x =
      ((1 - Complex.I) / 2) *
        (∏ k : Fin n, Complex.exp (Complex.I * ↑(if x k then Real.pi / 2 else 0))) +
      ((1 + Complex.I) / 2) *
        (∏ k : Fin n, Complex.exp (Complex.I * ↑(if x k then -(Real.pi / 2) else 0))) := by
  have hprod_pos :
      (∏ k : Fin n, Complex.exp (Complex.I * ↑(if x k then Real.pi / 2 else 0))) =
        Complex.I ^ hammingWeight x := by
    have hterm : ∀ k : Fin n,
        Complex.exp (Complex.I * ↑(if x k then Real.pi / 2 else 0)) =
          if x k = true then Complex.I else 1 := fun k ↦ by
      cases hx : x k
      · simp
      · simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using exp_I_mul_pi_div_two
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hammingWeight]
  have hprod_neg :
      (∏ k : Fin n, Complex.exp (Complex.I * ↑(if x k then -(Real.pi / 2) else 0))) =
        (-Complex.I) ^ hammingWeight x := by
    have hterm : ∀ k : Fin n,
        Complex.exp (Complex.I * ↑(if x k then -(Real.pi / 2) else 0)) =
          if x k = true then -Complex.I else 1 := fun k ↦ by
      cases hx : x k
      · simp
      · simpa [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using
          exp_I_mul_neg_pi_div_two
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hammingWeight]
  rw [hadamardCliquePhase_eq_neg_one_pow_choose, hprod_pos, hprod_neg]
  exact neg_one_pow_choose_two_eq (hammingWeight x)

/-- Non-degenerate intended-domain witness for the Hadamard-clique toggle rule at `n = 4`
(`main.tex:595`): toggling a 4-spider clique on a weight-3 bitstring `(1,1,1,0)` gives `-1`
and matches the 2-term Clifford decomposition. -/
theorem hadamard_clique_toggle_four_witness :
    let x : Fin 4 → Bool := ![true, true, true, false]
    hammingWeight x = 3 ∧
      hadamardCliquePhase x = -1 ∧
      hadamardCliquePhase x =
        ((1 - Complex.I) / 2) *
          (∏ k : Fin 4, Complex.exp (Complex.I * ↑(if x k then Real.pi / 2 else 0))) +
        ((1 + Complex.I) / 2) *
          (∏ k : Fin 4, Complex.exp (Complex.I * ↑(if x k then -(Real.pi / 2) else 0))) := by
  refine ⟨?_, ?_, hadamard_clique_toggle_one_cut 4 ![true, true, true, false]⟩
  · decide
  · rw [hadamardCliquePhase_eq_neg_one_pow_choose]
    have hw : hammingWeight ![true, true, true, false] = 3 := by decide
    rw [hw]
    norm_num

end Papers.arxiv_2409_00828
