module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Genis Mendoza, Pablo R.
   Baldivieso-Monasterios, Dario Bauso, George Konstantopoulos, "A Coalitional Game for
   Demand-Side Management in a Low-Voltage Resistive Micro-Grid with Multiple Electricity
   Retailers", arXiv:2407.10144v1, https://arxiv.org/abs/2407.10144. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10144.PhysicalDynamics
public import PaperLib.Analysis.Matrix.BlockTriangularHurwitz
public import PaperLib.Analysis.ODE.RouthHurwitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical Micro-Grid Stability and Counterexamples (`arXiv:2407.10144` Section V)

Formalizes the stability analysis of Section V of Genis Mendoza, Baldivieso-Monasterios,
Bauso, and Konstantopoulos (`arXiv:2407.10144v1`):

* **Counterexamples to literal Assumption 5 & Proposition 2 (`CounterexamplesToLiteralProp2`)**:
  `boundaryEquilibrium_counterexample`, `boundaryEquilibrium_coupled_counterexample`,
  `undervoltageInterior_counterexample`, and `undervoltageInterior_coupled_counterexample`.
* **Sharp repair of Proposition 2 (`RepairedProposition2`)**:
  `voltageJacobian_isHurwitzStable`, `coupledMicrogridJacobian_isHurwitzStable`,
  `coupledMicrogrid_localExpStability`, `coupledMicrogrid_asymptoticStability`, and
  `exists_repairedProp2_joint_witness`.

## Source correspondence

* `root.tex`: Section V (`p4sec:alltogether`, lines 669–780),
  Assumption 5 (`p4ass:voltcond`), Proposition 2 (`p4prop:stabV`), and `p4eq:conddiscq`.
-/

public section

open Filter Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2407_10144

section CounterexamplesToLiteralProp2

/-- **Boundary counterexample to literal Assumption 5 & Proposition 2**:
on `Fin 1` with `B = ∅`, `V_star = 10`, `ΔV = 1`, `gLine = 0`, `gShunt = 1 / 10`, `P_set_R = 0`,
and boundary equilibrium `xbar = 11`: `|Vbar_0 - V^*| = ΔV`, `p4eq:conddiscq` holds strictly,
the Jacobian has eigenvalue `+26.2 > 0`, and trajectories from `11 - δ` never converge to `11`. -/
theorem boundaryEquilibrium_counterexample :
    let B : Finset (Fin 1) := ∅
    let gLine : Fin 1 → Fin 1 → ℝ := 0
    let gShunt : Fin 1 → ℝ := fun _ ↦ 1 / 10
    let G := conductanceMatrix gLine gShunt
    let τ_v : Fin 1 → ℝ := fun _ ↦ 1
    let k : Fin 1 → ℝ := fun _ ↦ 1
    let τ_b : ↥B → ℝ := fun b ↦ absurd b.2 (Finset.notMem_empty b.1)
    let V_star : ℝ := 10
    let ΔV : ℝ := 1
    let P_set_R : Fin 1 → ℝ := fun _ ↦ 0
    let P_d : ↥B → ℝ := fun b ↦ absurd b.2 (Finset.notMem_empty b.1)
    let xbar : Fin 1 ⊕ ↥B → ℝ :=
      Sum.elim (fun _ ↦ 11) (fun b ↦ absurd b.2 (Finset.notMem_empty b.1))
    (∀ i, |xbar (Sum.inl i) - V_star| = ΔV) ∧
    (∀ i, k i * ΔV * (gShunt i + ∑ j ∈ Finset.univ.erase i, gLine i j) <
      1 / 2 + k i * V_star * gShunt i) ∧
    coupledMicrogridRhs B G τ_v k τ_b V_star ΔV P_set_R P_d xbar = 0 ∧
    ¬ (coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar).IsHurwitzStable ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ V : ℝ → Fin 1 → ℝ, ContinuousOn V (Set.Ici 0) →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ V s 0)
          (voltageRhs G τ_v k V_star ΔV (fun _ ↦ 0) (V t) 0) (Set.Ici 0) t) →
      V 0 0 = 11 - δ →
      (∀ t ≥ (0 : ℝ), V t 0 ≤ 11 - δ) ∧ ¬ Filter.Tendsto (fun t ↦ V t 0) Filter.atTop (𝓝 11)) := by
  intro B gLine gShunt G τ_v k τ_b V_star ΔV P_set_R P_d xbar
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i; dsimp only [xbar, V_star, ΔV]; simp; norm_num
  · intro i; fin_cases i; dsimp only [gLine]; simp; norm_num
  · ext z; rcases z with i | b
    · fin_cases i
      dsimp only [xbar, V_star, τ_v, k, P_set_R]
      simp only [coupledMicrogridRhs_apply_inl, voltageRhs_apply, Pi.zero_apply, Sum.elim_inl]
      rw [mul_eq_zero]; right; norm_num
    · exact absurd b.2 (Finset.notMem_empty b.1)
  · intro hhur
    let e : Fin 1 ⊕ ↥B ≃ Fin 1 :=
      { toFun := Sum.elim id (fun b ↦ absurd b.2 (Finset.notMem_empty b.1))
        invFun := Sum.inl
        left_inv := fun | Sum.inl _ => rfl | Sum.inr b => absurd b.2 (Finset.notMem_empty b.1)
        right_inv := fun _ ↦ rfl }
    have hre := (Matrix.isHurwitzStable_reindex_iff e _).mpr hhur
    rw [show Matrix.reindex e e (coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar) =
        Matrix.diagonal (fun _ : Fin 1 ↦ (262 / 10 : ℝ)) by
      ext i j; fin_cases i; fin_cases j
      simp [e, G, τ_v, k, V_star, ΔV, P_set_R, xbar, gLine, gShunt, B]; norm_num,
      Matrix.isHurwitzStable_diagonal_iff] at hre
    have hneg := hre 0; norm_num at hneg
  · intro δ hδ V hV_cont hV_deriv hV0
    have hIoo : ∀ t ≥ (0 : ℝ), ∀ i : Fin 1, V t i ∈ Set.Ioo (V_star - ΔV) (V_star + ΔV) := by
      refine voltage_mem_Ioo_of_droop_ode (G := G) (τ_v := τ_v) (k := k)
        (P_set := fun _ _ ↦ (0 : ℝ)) (by norm_num : (0 : ℝ) < ΔV)
        continuousOn_const hV_cont (fun i t ht ↦ ?_) (fun i ↦ ?_)
      · fin_cases i; exact hV_deriv t ht
      · fin_cases i; change V 0 0 ∈ Set.Ioo (V_star - ΔV) (V_star + ΔV); rw [hV0]
        constructor <;> linarith [hδ.1, hδ.2]
    have hanti : AntitoneOn (fun s ↦ V s 0) (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (f' := fun s ↦ voltageRhs G τ_v k V_star ΔV (fun _ ↦ 0) (V s) 0)
        ((continuous_apply (0 : Fin 1)).comp_continuousOn hV_cont) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Ici] at hs; exact (hV_deriv s hs.le).mono interior_subset
      · rw [interior_Ici] at hs
        have hmem := hIoo s hs.le 0
        simp only [V_star, ΔV, Set.mem_Ioo] at hmem
        have hbr : 10 - V s 0 - (1 / 10 : ℝ) * (V s 0) ^ 2 < 0 := by nlinarith [hmem.1, hmem.2]
        have hξ : 0 < 1 - (V s 0 - 10) ^ 2 := by nlinarith [hmem.1, hmem.2]
        rw [voltageRhs_apply, Finset.sum_eq_single (0 : Fin 1)
          (fun j _ hj ↦ absurd (Fin.eq_zero j) hj) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        dsimp only [G, τ_v, k, V_star, ΔV, gLine, gShunt]; rw [conductanceMatrix_apply_self]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
          Finset.sum_empty, Pi.zero_apply, zero_add, inv_one, one_mul, mul_zero, add_zero,
          one_pow, div_one]
        convert mul_nonpos_of_nonpos_of_nonneg hbr.le hξ.le using 1; ring
    refine ⟨fun t ht ↦ hV0 ▸ hanti (Set.mem_Ici.mpr le_rfl) ht ht, fun htend ↦ ?_⟩
    have hlim : 11 ≤ 11 - δ := le_of_tendsto htend (Filter.eventually_atTop.mpr
      ⟨0, fun t ht ↦ hV0 ▸ hanti (Set.mem_Ici.mpr le_rfl) ht ht⟩)
    linarith [hδ.1]

/-- **Coupled nonempty-consumer boundary counterexample**:
on `Fin 2` with `R = {0}`, `B = {1}`, `0 < τ_b b`, `gLine = 0`, `gShunt = 1 / 10`, `V_star = 10`,
`ΔV = 1`, `P_set_R = 0`, `P_d = 0`, and boundary equilibrium `xbar = Sum.elim (fun _ ↦ 11) 0`,
`p4eq:conddiscq` holds strictly yet the coupled Jacobian is not Hurwitz stable and trajectories
from `x 0 (Sum.inl i) = 11 - δ` satisfy `x t (Sum.inl 0) ≤ 11 - δ` and fail to converge. -/
theorem boundaryEquilibrium_coupled_counterexample :
    let R : Finset (Fin 2) := {0}
    let B : Finset (Fin 2) := {1}
    let gLine : Fin 2 → Fin 2 → ℝ := 0
    let gShunt : Fin 2 → ℝ := fun _ ↦ 1 / 10
    let G := conductanceMatrix gLine gShunt
    let τ_v : Fin 2 → ℝ := fun _ ↦ 1
    let k : Fin 2 → ℝ := fun _ ↦ 1
    let τ_b : ↥B → ℝ := fun _ ↦ 1
    let V_star : ℝ := 10
    let ΔV : ℝ := 1
    let P_set_R : Fin 2 → ℝ := fun _ ↦ 0
    let P_d : ↥B → ℝ := fun _ ↦ 0
    let xbar : Fin 2 ⊕ ↥B → ℝ := Sum.elim (fun _ ↦ 11) (fun _ ↦ 0)
    IsRetailerConsumerPartition R B ∧
    R.Nonempty ∧
    B.Nonempty ∧
    (∀ b, 0 < τ_b b) ∧
    (∀ i, |xbar (Sum.inl i) - V_star| = ΔV) ∧
    (∀ i, k i * ΔV * (gShunt i + ∑ j ∈ Finset.univ.erase i, gLine i j) <
      1 / 2 + k i * V_star * gShunt i) ∧
    coupledMicrogridRhs B G τ_v k τ_b V_star ΔV P_set_R P_d xbar = 0 ∧
    ¬ (coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar).IsHurwitzStable ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ → Fin 2 ⊕ ↥B → ℝ, ContinuousOn x (Set.Ici 0) →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x
          (coupledMicrogridRhs B G τ_v k τ_b V_star ΔV P_set_R P_d (x t)) (Set.Ici 0) t) →
      x 0 (Sum.inl 0) = 11 - δ → x 0 (Sum.inl 1) = 11 - δ →
      (∀ t ≥ (0 : ℝ), x t (Sum.inl 0) ≤ 11 - δ) ∧ ¬ Filter.Tendsto x Filter.atTop (𝓝 xbar)) := by
  intro R B gLine gShunt G τ_v k τ_b V_star ΔV P_set_R P_d xbar
  have hpart : IsRetailerConsumerPartition R B := by rw [isRetailerConsumerPartition_iff]; decide
  refine ⟨hpart, ⟨0, Finset.mem_singleton_self 0⟩, ⟨1, Finset.mem_singleton_self 1⟩,
    fun _ ↦ one_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> dsimp only [xbar, V_star, ΔV] <;> simp <;> norm_num
  · intro i; fin_cases i <;> dsimp only [gLine] <;> simp <;> norm_num
  · ext z; rcases z with i | b
    · fin_cases i <;>
      · dsimp only [xbar, V_star, τ_v, k, P_set_R]
        simp only [coupledMicrogridRhs_apply_inl, voltageRhs_apply, Pi.zero_apply, Sum.elim_inl]
        rw [mul_eq_zero]; right; norm_num
    · simp [xbar, P_d, τ_b]
  · intro hhur
    have hdiag : coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar =
        Matrix.diagonal (Sum.elim (fun _ : Fin 2 ↦ (262 / 10 : ℝ)) (fun _ : ↥B ↦ -1)) := by
      ext z w; rcases z with i | b <;> rcases w with j | b'
      · fin_cases i <;> fin_cases j <;>
          simp [G, τ_v, k, V_star, ΔV, P_set_R, xbar, gLine, gShunt, B] <;> norm_num
      · simp [τ_v, k, V_star, ΔV, xbar]; norm_num
      · simp
      · have hb : b = b' := Subtype.ext
          ((Finset.mem_singleton.mp b.2).trans (Finset.mem_singleton.mp b'.2).symm)
        subst hb; simp [τ_b]
    rw [hdiag, Matrix.isHurwitzStable_diagonal_iff] at hhur
    have hneg := hhur (Sum.inl 0); norm_num at hneg
  · intro δ hδ x hx_cont hx_deriv hx0 hx1
    have hIoo : ∀ t ≥ (0 : ℝ), ∀ i : Fin 2,
        x t (Sum.inl i) ∈ Set.Ioo (V_star - ΔV) (V_star + ΔV) := by
      refine coupledMicrogrid_voltage_mem_Ioo (B := B) (G := G) (τ_v := τ_v) (k := k)
        (τ_b := τ_b) (P_set_R := P_set_R) (P_d := P_d) (by norm_num : (0 : ℝ) < ΔV)
        hx_cont hx_deriv (fun i ↦ ?_)
      fin_cases i
      · change x 0 (Sum.inl 0) ∈ Set.Ioo (V_star - ΔV) (V_star + ΔV); rw [hx0]
        constructor <;> linarith [hδ.1, hδ.2]
      · change x 0 (Sum.inl 1) ∈ Set.Ioo (V_star - ΔV) (V_star + ΔV); rw [hx1]
        constructor <;> linarith [hδ.1, hδ.2]
    have h0_notin : (0 : Fin 2) ∉ B := by decide
    have hanti : AntitoneOn (fun s ↦ x s (Sum.inl 0)) (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (f' := fun s ↦ coupledMicrogridRhs B G τ_v k τ_b V_star ΔV P_set_R P_d (x s) (Sum.inl 0))
        ((continuous_apply (Sum.inl (0 : Fin 2))).comp_continuousOn hx_cont)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Ici] at hs
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
          (Sum.inl (0 : Fin 2))).hasFDerivAt.comp_hasDerivWithinAt s
          (hx_deriv s hs.le)).mono interior_subset
      · rw [interior_Ici] at hs
        have hmem := hIoo s hs.le 0
        simp only [V_star, ΔV, Set.mem_Ioo] at hmem
        have hbr : 10 - x s (Sum.inl 0) - (1 / 10 : ℝ) * (x s (Sum.inl 0)) ^ 2 < 0 := by
          nlinarith [hmem.1, hmem.2]
        have hξ : 0 < 1 - (x s (Sum.inl 0) - 10) ^ 2 := by nlinarith [hmem.1, hmem.2]
        rw [coupledMicrogridRhs_apply_inl, voltageRhs_apply,
          dite_eq_right (fun hm ↦ absurd hm h0_notin), Fin.sum_univ_two]
        have hG00 : G 0 0 = 1 / 10 := by simp [G, gLine, gShunt]
        have hG01 : G 0 1 = 0 := by simp [G, gLine]
        rw [hG00, hG01]; dsimp only [τ_v, k, V_star, ΔV, P_set_R]
        have hmul : (1 : ℝ)⁻¹ * (10 - x s (Sum.inl 0) - 1 * ((1 / 10) * x s (Sum.inl 0) *
            x s (Sum.inl 0) + 0 * x s (Sum.inl 0) * x s (Sum.inl 1)) + 1 * 0) *
            (1 - (x s (Sum.inl 0) - 10) ^ 2 / 1 ^ 2) =
            (10 - x s (Sum.inl 0) - (1 / 10 : ℝ) * (x s (Sum.inl 0)) ^ 2) *
              (1 - (x s (Sum.inl 0) - 10) ^ 2) := by ring
        rw [hmul]; exact mul_nonpos_of_nonpos_of_nonneg hbr.le hξ.le
    refine ⟨fun t ht ↦ hx0 ▸ hanti (Set.mem_Ici.mpr le_rfl) ht ht, fun htend ↦ ?_⟩
    have htend0 : Filter.Tendsto (fun t ↦ x t (Sum.inl 0)) Filter.atTop (𝓝 11) :=
      tendsto_pi_nhds.mp htend (Sum.inl 0)
    have hlim : 11 ≤ 11 - δ := le_of_tendsto htend0 (Filter.eventually_atTop.mpr
      ⟨0, fun t ht ↦ hx0 ▸ hanti (Set.mem_Ici.mpr le_rfl) ht ht⟩)
    linarith [hδ.1]

private lemma undervoltageInterior_voltageJacobian_det_neg :
    let gLine : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i ≠ j then 49 / 1000 else 0
    let G := conductanceMatrix gLine (fun _ ↦ 0)
    let Vbar : Fin 2 → ℝ := ![-9, 9]
    (voltageJacobian G (fun _ ↦ 1) (fun _ ↦ 1) 0 10
      (fun i ↦ Vbar i + (G *ᵥ Vbar) i * Vbar i) Vbar).det < 0 := by
  intro gLine G Vbar
  have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [Matrix.det_fin_two]
  have h00 : voltageJacobian G (fun _ ↦ 1) (fun _ ↦ 1) 0 10
      (fun i ↦ Vbar i + (G *ᵥ Vbar) i * Vbar i) Vbar 0 0 = (19 / 100) * (323 / 1000) := by
    simp [voltageJacobian_apply_self, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      G, her0, gLine, Vbar]; norm_num
  have h11 : voltageJacobian G (fun _ ↦ 1) (fun _ ↦ 1) 0 10
      (fun i ↦ Vbar i + (G *ᵥ Vbar) i * Vbar i) Vbar 1 1 = (19 / 100) * (-2323 / 1000) := by
    simp [voltageJacobian_apply_self, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      G, her1, gLine, Vbar]; norm_num
  have h01 : voltageJacobian G (fun _ ↦ 1) (fun _ ↦ 1) 0 10
      (fun i ↦ Vbar i + (G *ᵥ Vbar) i * Vbar i) Vbar 0 1 = (19 / 100) * (-441 / 1000) := by
    simp [G, gLine, Vbar]; norm_num
  have h10 : voltageJacobian G (fun _ ↦ 1) (fun _ ↦ 1) 0 10
      (fun i ↦ Vbar i + (G *ᵥ Vbar) i * Vbar i) Vbar 1 0 = (19 / 100) * (441 / 1000) := by
    simp [G, gLine, Vbar]; norm_num
  rw [h00, h11, h01, h10]; norm_num

/-- **Undervoltage interior counterexample to literal Assumption 5 & Proposition 2**:
on `Fin 2` with `B = ∅`, `V_star = 0 < ΔV = 10`, `gLine i j = if i ≠ j then 49 / 1000 else 0`,
`gShunt = 0`, and interior equilibrium `Vbar = ![-9, 9]`: `|Vbar_i - V^*| = 9 < ΔV` and
`p4eq:conddiscq` holds strictly, yet `det (Upsilon) < 0` and the Jacobian is not Hurwitz. -/
theorem undervoltageInterior_counterexample :
    let B : Finset (Fin 2) := ∅
    let gLine : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i ≠ j then 49 / 1000 else 0
    let gShunt : Fin 2 → ℝ := fun _ ↦ 0
    let G := conductanceMatrix gLine gShunt
    let τ_v : Fin 2 → ℝ := fun _ ↦ 1
    let k : Fin 2 → ℝ := fun _ ↦ 1
    let τ_b : ↥B → ℝ := fun b ↦ absurd b.2 (Finset.notMem_empty b.1)
    let V_star : ℝ := 0
    let ΔV : ℝ := 10
    let Vbar : Fin 2 → ℝ := ![-9, 9]
    let P_set_R : Fin 2 → ℝ := fun i ↦ Vbar i + (G *ᵥ Vbar) i * Vbar i
    let P_d : ↥B → ℝ := fun b ↦ absurd b.2 (Finset.notMem_empty b.1)
    let xbar : Fin 2 ⊕ ↥B → ℝ := Sum.elim Vbar (fun b ↦ absurd b.2 (Finset.notMem_empty b.1))
    (∀ i, |xbar (Sum.inl i) - V_star| < ΔV) ∧
    (∀ i, k i * ΔV * (gShunt i + ∑ j ∈ Finset.univ.erase i, gLine i j) <
      1 / 2 + k i * V_star * gShunt i) ∧
    coupledMicrogridRhs B G τ_v k τ_b V_star ΔV P_set_R P_d xbar = 0 ∧
    (voltageJacobian G τ_v k V_star ΔV P_set_R Vbar).det < 0 ∧
    ¬ (coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar).IsHurwitzStable := by
  intro B gLine gShunt G τ_v k τ_b V_star ΔV Vbar P_set_R P_d xbar
  have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hdet : (voltageJacobian G τ_v k V_star ΔV P_set_R Vbar).det < 0 :=
    undervoltageInterior_voltageJacobian_det_neg
  refine ⟨?_, ?_, ?_, hdet, ?_⟩
  · intro i; fin_cases i <;> dsimp only [xbar, Vbar] <;> simp <;> norm_num
  · intro i; fin_cases i <;> dsimp only [gLine] <;> simp [her0, her1] <;> norm_num
  · ext z; rcases z with i | b
    · rw [coupledMicrogridRhs_apply_inl, voltageRhs_apply,
        show (if hm : i ∈ B then xbar (Sum.inr ⟨i, hm⟩) else P_set_R i) = P_set_R i by simp [B],
        show ∑ j : Fin 2, G i j * xbar (Sum.inl i) * xbar (Sum.inl j) = (G *ᵥ Vbar) i * Vbar i by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [xbar]; simp only [Sum.elim_inl]; ring]
      dsimp only [xbar, P_set_R, V_star, τ_v, k]; simp only [Sum.elim_inl, Pi.zero_apply]; ring
    · exact absurd b.2 (Finset.notMem_empty b.1)
  · intro hhur
    let e : Fin 2 ⊕ ↥B ≃ Fin 2 :=
      { toFun := Sum.elim id (fun b ↦ absurd b.2 (Finset.notMem_empty b.1))
        invFun := Sum.inl
        left_inv := fun | Sum.inl _ => rfl | Sum.inr b => absurd b.2 (Finset.notMem_empty b.1)
        right_inv := fun _ ↦ rfl }
    have hre := (Matrix.isHurwitzStable_reindex_iff e _).mpr hhur
    have heq : Matrix.reindex e e
        (coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar) =
        voltageJacobian G τ_v k V_star ΔV P_set_R Vbar := by ext i j; simp [e, xbar, P_set_R, B]
    rw [heq, Matrix.isHurwitzStable_fin_two_iff] at hre
    linarith [hre.2, hdet]

/-- **Coupled nonempty-consumer undervoltage interior counterexample**:
on `Fin 2` with `R = {0}`, `B = {1}`, `0 < τ_b b`, `V_star = 0 < ΔV = 10`,
`gLine i j = if i ≠ j then 49 / 1000 else 0`, `gShunt = 0`, and `Vbar = ![-9, 9]`,
`det (Upsilon) < 0` and block-triangular reduction refutes Hurwitz stability of the coupled
Jacobian. -/
theorem undervoltageInterior_coupled_counterexample :
    let R : Finset (Fin 2) := {0}
    let B : Finset (Fin 2) := {1}
    let gLine : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i ≠ j then 49 / 1000 else 0
    let gShunt : Fin 2 → ℝ := fun _ ↦ 0
    let G := conductanceMatrix gLine gShunt
    let τ_v : Fin 2 → ℝ := fun _ ↦ 1
    let k : Fin 2 → ℝ := fun _ ↦ 1
    let τ_b : ↥B → ℝ := fun _ ↦ 1
    let V_star : ℝ := 0
    let ΔV : ℝ := 10
    let Vbar : Fin 2 → ℝ := ![-9, 9]
    let Pbar : Fin 2 → ℝ := fun i ↦ Vbar i + (G *ᵥ Vbar) i * Vbar i
    let P_set_R : Fin 2 → ℝ := Pbar
    let P_d : ↥B → ℝ := fun b ↦ Pbar b.1
    let xbar : Fin 2 ⊕ ↥B → ℝ := Sum.elim Vbar P_d
    IsRetailerConsumerPartition R B ∧
    R.Nonempty ∧
    B.Nonempty ∧
    (∀ b, 0 < τ_b b) ∧
    (∀ i, |xbar (Sum.inl i) - V_star| < ΔV) ∧
    (∀ i, k i * ΔV * (gShunt i + ∑ j ∈ Finset.univ.erase i, gLine i j) <
      1 / 2 + k i * V_star * gShunt i) ∧
    coupledMicrogridRhs B G τ_v k τ_b V_star ΔV P_set_R P_d xbar = 0 ∧
    (voltageJacobian G τ_v k V_star ΔV Pbar Vbar).det < 0 ∧
    ¬ (coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar).IsHurwitzStable := by
  intro R B gLine gShunt G τ_v k τ_b V_star ΔV Vbar Pbar P_set_R P_d xbar
  have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hpart : IsRetailerConsumerPartition R B := by rw [isRetailerConsumerPartition_iff]; decide
  have hdet : (voltageJacobian G τ_v k V_star ΔV Pbar Vbar).det < 0 :=
    undervoltageInterior_voltageJacobian_det_neg
  refine ⟨hpart, ⟨0, Finset.mem_singleton_self 0⟩, ⟨1, Finset.mem_singleton_self 1⟩,
    fun _ ↦ one_pos, ?_, ?_, ?_, hdet, ?_⟩
  · intro i; fin_cases i <;> dsimp only [xbar, Vbar] <;> simp <;> norm_num
  · intro i; fin_cases i <;> dsimp only [gLine] <;> simp [her0, her1] <;> norm_num
  · ext z; rcases z with i | b
    · rw [coupledMicrogridRhs_apply_inl, voltageRhs_apply,
        show (if hm : i ∈ B then xbar (Sum.inr ⟨i, hm⟩) else P_set_R i) = Pbar i by
          by_cases hm : i ∈ B <;> simp [hm, xbar, P_d, P_set_R],
        show ∑ j : Fin 2, G i j * xbar (Sum.inl i) * xbar (Sum.inl j) = (G *ᵥ Vbar) i * Vbar i by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [xbar]; simp only [Sum.elim_inl]; ring]
      dsimp only [xbar, Pbar, V_star, τ_v, k]; simp only [Sum.elim_inl, Pi.zero_apply]; ring
    · simp [xbar, P_d]
  · intro hhur
    let grp : Fin 2 ⊕ ↥B → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    let J := coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar
    have htri : J.IsUpperBlockTriangularBy grp grp := by
      rintro (i | b) (j | b') hlt <;> simp [grp] at hlt
      exact coupledMicrogridJacobian_apply_inr_inl B _ τ_v k τ_b V_star ΔV P_set_R xbar _ _
    let e₀ : {w : Fin 2 ⊕ ↥B // grp w = 0} ≃ Fin 2 :=
      ⟨fun | ⟨Sum.inl i, _⟩ => i | ⟨Sum.inr _, hw⟩ => absurd hw (by simp [grp]),
       fun i ↦ ⟨Sum.inl i, rfl⟩,
       fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, hw⟩ => absurd hw (by simp [grp]), fun _ ↦ rfl⟩
    have hre := (Matrix.isHurwitzStable_reindex_iff e₀ _).mpr ((htri.isHurwitzStable_iff.mp hhur) 0)
    have heq : Matrix.reindex e₀ e₀ (J.diagFiberBlock grp grp 0) =
        voltageJacobian G τ_v k V_star ΔV Pbar Vbar := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagFiberBlock_apply,
        e₀, Equiv.coe_fn_symm_mk, J, coupledMicrogridJacobian_apply_inl_inl]
      congr 1; ext m; by_cases hm : m ∈ B <;> simp [hm, xbar, P_d, P_set_R]
    rw [heq, Matrix.isHurwitzStable_fin_two_iff] at hre
    linarith [hre.2, hdet]

end CounterexamplesToLiteralProp2

section RepairedProposition2

variable {N : Type*}

/-- **Sharp repair of Proposition 2 (voltage block Hurwitz stability)**:
under `0 < τ_v i`, `0 < k i`, `0 < ΔV ≤ V_star`, `0 ≤ gLine i j`, `0 ≤ gShunt i`,
strict interior equilibrium `|Vbar i - V_star| < ΔV`, and `p4eq:conddiscq`, the voltage
Jacobian `voltageJacobian` is Hurwitz stable by Gershgorin's theorem. -/
theorem voltageJacobian_isHurwitzStable [Fintype N] [DecidableEq N]
    {gLine : N → N → ℝ} {gShunt τ_v k Pbar Vbar : N → ℝ} {V_star ΔV : ℝ}
    (hτ : ∀ i, 0 < τ_v i) (hk : ∀ i, 0 < k i) (hΔV : 0 < ΔV) (hVstar : ΔV ≤ V_star)
    (hgLine : ∀ i j, 0 ≤ gLine i j) (hgShunt : ∀ i, 0 ≤ gShunt i)
    (hband : ∀ i, |Vbar i - V_star| < ΔV)
    (heq : ∀ i, voltageRhs (conductanceMatrix gLine gShunt) τ_v k V_star ΔV Pbar Vbar i = 0)
    (hcond : ∀ i, k i * ΔV * (gShunt i + ∑ j ∈ Finset.univ.erase i, gLine i j) <
      1 / 2 + k i * V_star * gShunt i) :
    (voltageJacobian (conductanceMatrix gLine gShunt) τ_v k V_star ΔV Pbar Vbar).IsHurwitzStable :=
  by
  refine Matrix.isHurwitzStable_of_add_offDiagRowSum_neg fun i ↦ ?_
  let ξ : ℝ := 1 - (Vbar i - V_star) ^ 2 / ΔV ^ 2
  let c : ℝ := (τ_v i)⁻¹ * ξ
  have hξ_pos : 0 < ξ := by
    rw [show ξ = 1 - (Vbar i - V_star) ^ 2 / ΔV ^ 2 from rfl,
      sub_pos, div_lt_one (sq_pos_of_pos hΔV), sq_lt_sq, abs_of_pos hΔV]
    exact hband i
  have hc_pos : 0 < c := mul_pos (inv_pos.mpr (hτ i)) hξ_pos
  have hV_pos (m) : 0 < Vbar m := by linarith [(abs_sub_lt_iff.mp (hband m)).2]
  have hV_lower : V_star - ΔV < Vbar i := by linarith [(abs_sub_lt_iff.mp (hband i)).2]
  have hV_diff (m) : Vbar m - Vbar i ≤ 2 * ΔV := by
    linarith [(abs_sub_lt_iff.mp (hband m)).1, (abs_sub_lt_iff.mp (hband i)).2]
  have hdiag : voltageJacobian (conductanceMatrix gLine gShunt) τ_v k V_star ΔV Pbar Vbar i i =
      c * (-1 - 2 * k i * gShunt i * Vbar i - 2 * k i * (∑ j ∈ Finset.univ.erase i, gLine i j) *
        Vbar i + k i * ∑ j ∈ Finset.univ.erase i, gLine i j * Vbar j) := by
    rw [voltageJacobian_apply_self_of_equilibrium (hτ i) hΔV (hband i) (heq i),
      conductanceMatrix_apply_self, show ∑ j ∈ Finset.univ.erase i, conductanceMatrix gLine gShunt
        i j * Vbar j = -(∑ j ∈ Finset.univ.erase i, gLine i j * Vbar j) from by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by
          rw [conductanceMatrix_apply_of_ne gLine gShunt (Finset.ne_of_mem_erase hj).symm]; ring]
    simp only [c, ξ]; ring
  have hoff : (voltageJacobian (conductanceMatrix gLine gShunt) τ_v k V_star ΔV Pbar
      Vbar).offDiagRowSum i = c * (k i * ∑ j ∈ Finset.univ.erase i, gLine i j * Vbar i) := by
    rw [Matrix.offDiagRowSum_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [voltageJacobian_apply_of_ne _ τ_v k V_star ΔV Pbar Vbar hne,
      conductanceMatrix_apply_of_ne gLine gShunt hne,
      show (τ_v i)⁻¹ * (-k i * -gLine i j * Vbar i) * ξ = c * (k i * (gLine i j * Vbar i)) from by
        simp only [c, ξ]; ring,
      Real.norm_of_nonneg (mul_nonneg hc_pos.le
        (mul_nonneg (hk i).le (mul_nonneg (hgLine i j) (hV_pos i).le)))]
  have hsum_eq : voltageJacobian (conductanceMatrix gLine gShunt) τ_v k V_star ΔV Pbar Vbar i i +
      (voltageJacobian (conductanceMatrix gLine gShunt) τ_v k V_star ΔV Pbar Vbar).offDiagRowSum i =
      c * (-1 - 2 * k i * gShunt i * Vbar i +
        k i * ∑ j ∈ Finset.univ.erase i, gLine i j * (Vbar j - Vbar i)) := by
    rw [hdiag, hoff, show ∑ j ∈ Finset.univ.erase i, gLine i j * (Vbar j - Vbar i) =
      (∑ j ∈ Finset.univ.erase i, gLine i j * Vbar j) -
        ∑ j ∈ Finset.univ.erase i, gLine i j * Vbar i by simp_rw [mul_sub, Finset.sum_sub_distrib],
      ← Finset.sum_mul]; ring
  have hshunt_le : -2 * k i * gShunt i * Vbar i ≤ -2 * k i * gShunt i * (V_star - ΔV) := by
    have : 0 ≤ 2 * k i * gShunt i := by positivity [hk i, hgShunt i]
    nlinarith
  have hline_le : k i * ∑ j ∈ Finset.univ.erase i, gLine i j * (Vbar j - Vbar i) ≤
      2 * k i * ΔV * ∑ j ∈ Finset.univ.erase i, gLine i j :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hV_diff j) (hgLine i j)) (hk i).le).trans_eq
      (by rw [← Finset.sum_mul]; ring)
  have hlt := hcond i
  rw [hsum_eq]; exact mul_neg_of_pos_of_neg hc_pos (by linarith)

/-- **Sharp repair of Proposition 2 (full coupled block-triangular Jacobian Hurwitz stability)**:
if the voltage block is Hurwitz stable and `0 < τ_b b`, then `coupledMicrogridJacobian` is
Hurwitz stable. -/
theorem coupledMicrogridJacobian_isHurwitzStable [Fintype N] [DecidableEq N] {B : Finset N}
    {gLine : N → N → ℝ} {gShunt τ_v k P_set_R : N → ℝ} {τ_b : ↥B → ℝ} {P_d : ↥B → ℝ}
    {V_star ΔV : ℝ} {xbar : N ⊕ ↥B → ℝ}
    (hτv : ∀ i, 0 < τ_v i) (hk : ∀ i, 0 < k i) (hτb : ∀ b, 0 < τ_b b)
    (hΔV : 0 < ΔV) (hVstar : ΔV ≤ V_star)
    (hgLine : ∀ i j, 0 ≤ gLine i j) (hgShunt : ∀ i, 0 ≤ gShunt i)
    (hband : ∀ i, |xbar (Sum.inl i) - V_star| < ΔV)
    (heq : coupledMicrogridRhs B (conductanceMatrix gLine gShunt) τ_v k τ_b V_star ΔV
      P_set_R P_d xbar = 0)
    (hcond : ∀ i, k i * ΔV * (gShunt i + ∑ j ∈ Finset.univ.erase i, gLine i j) <
      1 / 2 + k i * V_star * gShunt i) :
    (coupledMicrogridJacobian B (conductanceMatrix gLine gShunt) τ_v k τ_b V_star ΔV
      P_set_R xbar).IsHurwitzStable := by
  let grp : N ⊕ ↥B → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let J := coupledMicrogridJacobian B (conductanceMatrix gLine gShunt) τ_v k τ_b V_star ΔV
    P_set_R xbar
  have htri : J.IsUpperBlockTriangularBy grp grp := by
    rintro (i | b) (j | b') hlt <;> simp [grp] at hlt
    exact coupledMicrogridJacobian_apply_inr_inl B _ τ_v k τ_b V_star ΔV P_set_R xbar _ _
  rw [htri.isHurwitzStable_iff]
  intro a; fin_cases a <;> dsimp only
  · let e₀ : {w : N ⊕ ↥B // grp w = 0} ≃ N :=
      ⟨fun | ⟨Sum.inl i, _⟩ => i | ⟨Sum.inr _, hw⟩ => absurd hw (by simp [grp]),
       fun i ↦ ⟨Sum.inl i, rfl⟩,
       fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, hw⟩ => absurd hw (by simp [grp]), fun _ ↦ rfl⟩
    rw [← Matrix.isHurwitzStable_reindex_iff e₀]
    change (Matrix.reindex e₀ e₀ (J.diagFiberBlock grp grp 0)).IsHurwitzStable
    rw [show Matrix.reindex e₀ e₀ (J.diagFiberBlock grp grp 0) =
      voltageJacobian (conductanceMatrix gLine gShunt) τ_v k V_star ΔV
        (fun m ↦ if hm : m ∈ B then xbar (Sum.inr ⟨m, hm⟩) else P_set_R m)
        (fun m ↦ xbar (Sum.inl m)) by ext i j; simp [e₀, J]]
    refine voltageJacobian_isHurwitzStable hτv hk hΔV hVstar hgLine hgShunt hband (fun i ↦ ?_) hcond
    have hi := congrFun heq (Sum.inl i)
    simp only [coupledMicrogridRhs_apply_inl, Pi.zero_apply] at hi; exact hi
  · let e₁ : {w : N ⊕ ↥B // grp w = 1} ≃ ↥B :=
      ⟨fun | ⟨Sum.inl _, hw⟩ => absurd hw (by simp [grp]) | ⟨Sum.inr b, _⟩ => b,
       fun b ↦ ⟨Sum.inr b, rfl⟩,
       fun | ⟨Sum.inl _, hw⟩ => absurd hw (by simp [grp]) | ⟨Sum.inr _, _⟩ => rfl, fun _ ↦ rfl⟩
    rw [← Matrix.isHurwitzStable_reindex_iff e₁]
    change (Matrix.reindex e₁ e₁ (J.diagFiberBlock grp grp 1)).IsHurwitzStable
    rw [show Matrix.reindex e₁ e₁ (J.diagFiberBlock grp grp 1) = Matrix.diagonal fun b ↦ -(τ_b b)⁻¹
        by ext b b'; simp [e₁, J, Matrix.diagonal_apply], Matrix.isHurwitzStable_diagonal_iff]
    exact fun b ↦ neg_lt_zero.mpr (inv_pos.mpr (hτb b))

/-- **Sharp repair of Proposition 2 (`p4eq:conddiscq`, local exponential stability & convergence)**:
under the repaired hypotheses, every trajectory starting sufficiently close to `xbar` stays in the
`r`-ball, decays exponentially to `xbar`, and satisfies `Filter.Tendsto x Filter.atTop (𝓝 xbar)`. -/
theorem coupledMicrogrid_localExpStability [Fintype N] [DecidableEq N] {B : Finset N}
    {gLine : N → N → ℝ} {gShunt τ_v k P_set_R : N → ℝ} {τ_b : ↥B → ℝ} {P_d : ↥B → ℝ}
    {V_star ΔV r : ℝ} (hr : 0 < r) {xbar : N ⊕ ↥B → ℝ}
    (hτv : ∀ i, 0 < τ_v i) (hk : ∀ i, 0 < k i) (hτb : ∀ b, 0 < τ_b b)
    (hΔV : 0 < ΔV) (hVstar : ΔV ≤ V_star)
    (hgLine : ∀ i j, 0 ≤ gLine i j) (hgShunt : ∀ i, 0 ≤ gShunt i)
    (hband : ∀ i, |xbar (Sum.inl i) - V_star| < ΔV)
    (heq : coupledMicrogridRhs B (conductanceMatrix gLine gShunt) τ_v k τ_b V_star ΔV
      P_set_R P_d xbar = 0)
    (hcond : ∀ i, k i * ΔV * (gShunt i + ∑ j ∈ Finset.univ.erase i, gLine i j) <
      1 / 2 + k i * V_star * gShunt i) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → N ⊕ ↥B → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            (coupledMicrogridRhs B (conductanceMatrix gLine gShunt) τ_v k τ_b V_star ΔV
              P_set_R P_d (x t))
            (Set.Ici 0) t) →
        ‖x 0 - xbar‖ < δ →
        (∀ t ≥ (0 : ℝ), ‖x t - xbar‖ < r ∧
          ‖x t - xbar‖ ≤ K * Real.exp (-α * t) * ‖x 0 - xbar‖) ∧
          Filter.Tendsto x Filter.atTop (𝓝 xbar) := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdecay⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr heq
      (hasFDerivAt_coupledMicrogridRhs B _ τ_v k τ_b V_star ΔV P_set_R P_d xbar)
      (coupledMicrogridJacobian_isHurwitzStable hτv hk hτb hΔV hVstar hgLine hgShunt hband
        heq hcond)
  refine ⟨δ, hδ, K, hK, α, hα, fun x hx_cont hx_deriv hx0 ↦
    ⟨hdecay x hx_cont hx_deriv hx0, ?_⟩⟩
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - xbar‖)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (hdecay x hx_cont hx_deriv hx0 t ht).2) ?_
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα))
  simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x 0 - xbar‖

/-- **Sharp repair of Proposition 2 (`p4eq:conddiscq`, asymptotic convergence form)**:
corresponds directly to Proposition 2's conclusion `lim_{t → ∞} |x(t) - xbar| = 0` for initial
states in a neighborhood of `xbar`. -/
theorem coupledMicrogrid_asymptoticStability [Fintype N] [DecidableEq N] {B : Finset N}
    {gLine : N → N → ℝ} {gShunt τ_v k P_set_R : N → ℝ} {τ_b : ↥B → ℝ} {P_d : ↥B → ℝ}
    {V_star ΔV : ℝ} {xbar : N ⊕ ↥B → ℝ}
    (hτv : ∀ i, 0 < τ_v i) (hk : ∀ i, 0 < k i) (hτb : ∀ b, 0 < τ_b b)
    (hΔV : 0 < ΔV) (hVstar : ΔV ≤ V_star)
    (hgLine : ∀ i j, 0 ≤ gLine i j) (hgShunt : ∀ i, 0 ≤ gShunt i)
    (hband : ∀ i, |xbar (Sum.inl i) - V_star| < ΔV)
    (heq : coupledMicrogridRhs B (conductanceMatrix gLine gShunt) τ_v k τ_b V_star ΔV
      P_set_R P_d xbar = 0)
    (hcond : ∀ i, k i * ΔV * (gShunt i + ∑ j ∈ Finset.univ.erase i, gLine i j) <
      1 / 2 + k i * V_star * gShunt i) :
    ∃ δ > (0 : ℝ),
      ∀ x : ℝ → N ⊕ ↥B → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            (coupledMicrogridRhs B (conductanceMatrix gLine gShunt) τ_v k τ_b V_star ΔV
              P_set_R P_d (x t))
            (Set.Ici 0) t) →
        ‖x 0 - xbar‖ < δ → Filter.Tendsto x Filter.atTop (𝓝 xbar) := by
  obtain ⟨δ, hδ, _, _, _, _, hstab⟩ :=
    coupledMicrogrid_localExpStability (r := 1) one_pos hτv hk hτb hΔV hVstar hgLine hgShunt
      hband heq hcond
  exact ⟨δ, hδ.1, fun x hx_cont hx_deriv hx0 ↦ (hstab x hx_cont hx_deriv hx0).2⟩

/-- **Joint non-vacuity witness for the repaired Proposition 2**: on `Fin 2` with retailer
`R = {0}`, consumer `B = {1}`, `V_star = 220`, `ΔV = 11`, symmetric line conductances
`1 / 10000`, shunt conductances `1 / 10000`, and `Vbar = ![220, 219]`, all hypotheses of
`coupledMicrogrid_localExpStability` hold simultaneously. -/
theorem exists_repairedProp2_joint_witness :
    let R : Finset (Fin 2) := {0}
    let B : Finset (Fin 2) := {1}
    let gLine : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i ≠ j then 1 / 10000 else 0
    let gShunt : Fin 2 → ℝ := fun _ ↦ 1 / 10000
    let G := conductanceMatrix gLine gShunt
    let τ_v : Fin 2 → ℝ := fun _ ↦ 1
    let k : Fin 2 → ℝ := fun _ ↦ 1
    let τ_b : ↥B → ℝ := fun _ ↦ 1
    let V_star : ℝ := 220
    let ΔV : ℝ := 11
    let Vbar : Fin 2 → ℝ := ![220, 219]
    let Pbar : Fin 2 → ℝ := fun i ↦ Vbar i - V_star + (G *ᵥ Vbar) i * Vbar i
    let P_d : ↥B → ℝ := fun b ↦ Pbar b.1
    let xbar : Fin 2 ⊕ ↥B → ℝ := Sum.elim Vbar P_d
    IsRetailerConsumerPartition R B ∧
    G.IsSymm ∧
    (∀ i, |xbar (Sum.inl i) - V_star| < ΔV) ∧
    (∀ i, k i * ΔV * (gShunt i + ∑ j ∈ Finset.univ.erase i, gLine i j) <
      1 / 2 + k i * V_star * gShunt i) ∧
    coupledMicrogridRhs B G τ_v k τ_b V_star ΔV Pbar P_d xbar = 0 ∧
    (coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV Pbar xbar).IsHurwitzStable ∧
    (∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 2 ⊕ ↥B → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            (coupledMicrogridRhs B G τ_v k τ_b V_star ΔV Pbar P_d (x t)) (Set.Ici 0) t) →
        ‖x 0 - xbar‖ < δ →
        (∀ t ≥ (0 : ℝ), ‖x t - xbar‖ < 1 ∧
          ‖x t - xbar‖ ≤ K * Real.exp (-α * t) * ‖x 0 - xbar‖) ∧
          Filter.Tendsto x Filter.atTop (𝓝 xbar)) := by
  intro R B gLine gShunt G τ_v k τ_b V_star ΔV Vbar Pbar P_d xbar
  have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hpart : IsRetailerConsumerPartition R B := by rw [isRetailerConsumerPartition_iff]; decide
  have hsymm : G.IsSymm := isSymm_conductanceMatrix
    (fun i j ↦ by by_cases hij : i = j <;> simp [gLine, hij, ne_comm]) gShunt
  have hband : ∀ i, |xbar (Sum.inl i) - V_star| < ΔV := fun i ↦ by
    fin_cases i <;> dsimp only [xbar, Vbar] <;> simp <;> norm_num
  have hcond : ∀ i, k i * ΔV * (gShunt i + ∑ j ∈ Finset.univ.erase i, gLine i j) <
      1 / 2 + k i * V_star * gShunt i := fun i ↦ by
    fin_cases i <;> dsimp only [gLine] <;> simp [her0, her1] <;> norm_num
  have heq : coupledMicrogridRhs B G τ_v k τ_b V_star ΔV Pbar P_d xbar = 0 := by
    ext z; rcases z with i | b
    · rw [coupledMicrogridRhs_apply_inl, voltageRhs_apply,
        show (if hm : i ∈ B then xbar (Sum.inr ⟨i, hm⟩) else Pbar i) = Pbar i by
          by_cases hm : i ∈ B <;> simp [hm, xbar, P_d],
        show ∑ j : Fin 2, G i j * xbar (Sum.inl i) * xbar (Sum.inl j) = (G *ᵥ Vbar) i * Vbar i by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [xbar]; simp only [Sum.elim_inl]; ring]
      dsimp only [xbar, Pbar, τ_v, k]; simp only [Sum.elim_inl, Pi.zero_apply]; ring
    · simp [xbar, P_d]
  have hgLine : ∀ i j, 0 ≤ gLine i j := fun i j ↦ by by_cases hij : i = j <;> simp [gLine, hij]
  have hgShunt : ∀ i, 0 ≤ gShunt i := fun _ ↦ by norm_num [gShunt]
  have h1v : ∀ i : Fin 2, (0 : ℝ) < 1 := fun _ ↦ one_pos
  have h1b : ∀ b : ↥B, (0 : ℝ) < 1 := fun _ ↦ one_pos
  exact ⟨hpart, hsymm, hband, hcond, heq,
    coupledMicrogridJacobian_isHurwitzStable h1v h1v h1b (by norm_num [ΔV])
      (by norm_num [ΔV, V_star]) hgLine hgShunt hband heq hcond,
    coupledMicrogrid_localExpStability (r := 1) one_pos h1v h1v h1b (by norm_num [ΔV])
      (by norm_num [ΔV, V_star]) hgLine hgShunt hband heq hcond⟩

end RepairedProposition2

end Papers.arxiv_2407_10144
