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

public import Papers.arxiv_2407_10144.Defs
public import PaperLib.Combinatorics.SimpleGraph.WeightedLaplacian
public import PaperLib.Analysis.ODE.LocalStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical Micro-Grid Dynamics (`arXiv:2407.10144` Section V)

Formalizes the physical network dynamics of Section V of Genis Mendoza, Baldivieso-Monasterios,
Bauso, and Konstantopoulos (`arXiv:2407.10144v1`): the network conductance matrix (`root.tex:584`),
droop and demand-response ODEs (`p4eq:droopy2`, `p4eq:fodyn`), voltage constraint invariance
(Lemma 2, `lem:constraints`) for both the decoupled droop ODE and the coupled micro-grid ODE, and
the coupled Jacobian and Fréchet differentiability (`p4eq:jacobianBIC`).

## Main declarations

* `conductanceMatrix`, `isSymm_conductanceMatrix`, `voltageRhs`, `coupledMicrogridRhs`.
* `voltage_mem_Ioo_of_droop_ode`, `voltage_mem_Icc_of_droop_ode`,
  `coupledMicrogrid_voltage_mem_Ioo`, `coupledMicrogrid_voltage_mem_Icc`.
* `voltageJacobian`, `coupledMicrogridJacobian`, `hasFDerivAt_coupledMicrogridRhs`.

## Source correspondence

* `root.tex`: Section V (`p4sec:alltogether`, lines 581–735),
  Eqs. (15)–(18), Lemma 2 (`lem:constraints`), and the coupled Jacobian (`p4eq:jacobianBIC`).
-/

public section

open Filter Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2407_10144

section ConductanceMatrix

variable {N : Type*}

/-- Network conductance matrix `G = L + diag(gShunt)` for line conductances `gLine` and shunt
conductances `gShunt` (Section V, `root.tex:584`). -/
noncomputable def conductanceMatrix [Fintype N] [DecidableEq N]
    (gLine : N → N → ℝ) (gShunt : N → ℝ) : Matrix N N ℝ :=
  SimpleGraph.edgeWeightLapMatrix gLine + Matrix.diagonal gShunt

/-- Definitional unfolding of `conductanceMatrix`. -/
lemma conductanceMatrix_def [Fintype N] [DecidableEq N]
    (gLine : N → N → ℝ) (gShunt : N → ℝ) :
    conductanceMatrix gLine gShunt =
      SimpleGraph.edgeWeightLapMatrix gLine + Matrix.diagonal gShunt := by rfl

/-- Diagonal entries of `conductanceMatrix gLine gShunt`. -/
@[simp]
lemma conductanceMatrix_apply_self [Fintype N] [DecidableEq N]
    (gLine : N → N → ℝ) (gShunt : N → ℝ) (i : N) :
    conductanceMatrix gLine gShunt i i =
      (∑ j ∈ Finset.univ.erase i, gLine i j) + gShunt i := by
  simp [conductanceMatrix_def, SimpleGraph.edgeWeightLapMatrix_apply_self]

/-- Off-diagonal entries of `conductanceMatrix gLine gShunt`. -/
@[simp]
lemma conductanceMatrix_apply_of_ne [Fintype N] [DecidableEq N]
    (gLine : N → N → ℝ) (gShunt : N → ℝ) {i j : N} (hij : i ≠ j) :
    conductanceMatrix gLine gShunt i j = -gLine i j := by
  simp [conductanceMatrix_def, hij, SimpleGraph.edgeWeightLapMatrix_apply_of_ne]

/-- Symmetry of `conductanceMatrix gLine gShunt` when `gLine` is symmetric. -/
theorem isSymm_conductanceMatrix [Fintype N] [DecidableEq N]
    {gLine : N → N → ℝ} (hg : ∀ i j, gLine i j = gLine j i) (gShunt : N → ℝ) :
    (conductanceMatrix gLine gShunt).IsSymm :=
  (SimpleGraph.isSymm_edgeWeightLapMatrix hg).add (Matrix.isSymm_diagonal gShunt)

end ConductanceMatrix

section DroopDynamics

variable {N : Type*}

/-- Right-hand side of the bounded-integrator `P ~ V` droop voltage dynamics (`p4eq:droopy2`,
`root.tex:675-681`). -/
noncomputable def voltageRhs [Fintype N] (G : Matrix N N ℝ) (τ_v k : N → ℝ)
    (V_star ΔV : ℝ) (P_set V : N → ℝ) (i : N) : ℝ :=
  (τ_v i)⁻¹ * (V_star - V i - k i * (∑ j : N, G i j * V i * V j) + k i * P_set i) *
    (1 - (V i - V_star) ^ 2 / ΔV ^ 2)

/-- Definitional unfolding of `voltageRhs`. -/
lemma voltageRhs_def [Fintype N] (G : Matrix N N ℝ) (τ_v k : N → ℝ)
    (V_star ΔV : ℝ) (P_set V : N → ℝ) :
    voltageRhs G τ_v k V_star ΔV P_set V = fun i ↦
      (τ_v i)⁻¹ * (V_star - V i - k i * (∑ j : N, G i j * V i * V j) + k i * P_set i) *
        (1 - (V i - V_star) ^ 2 / ΔV ^ 2) := by rfl

/-- Coordinate evaluation of `voltageRhs`. -/
@[simp]
lemma voltageRhs_apply [Fintype N] (G : Matrix N N ℝ) (τ_v k : N → ℝ)
    (V_star ΔV : ℝ) (P_set V : N → ℝ) (i : N) :
    voltageRhs G τ_v k V_star ΔV P_set V i =
      (τ_v i)⁻¹ * (V_star - V i - k i * (∑ j : N, G i j * V i * V j) + k i * P_set i) *
        (1 - (V i - V_star) ^ 2 / ΔV ^ 2) := by rfl

/-- Coupled micro-grid vector field combining the droop voltage dynamics (`p4eq:droopy2`) on
`N` and the first-order consumer demand-response dynamics (`p4eq:fodyn`) on `↥B`. -/
noncomputable def coupledMicrogridRhs [Fintype N] [DecidableEq N] (B : Finset N)
    (G : Matrix N N ℝ) (τ_v k : N → ℝ) (τ_b : ↥B → ℝ) (V_star ΔV : ℝ)
    (P_set_R : N → ℝ) (P_d : ↥B → ℝ) (x : N ⊕ ↥B → ℝ) : N ⊕ ↥B → ℝ :=
  Sum.elim
    (fun i ↦ voltageRhs G τ_v k V_star ΔV
      (fun m ↦ if hm : m ∈ B then x (Sum.inr ⟨m, hm⟩) else P_set_R m)
      (fun m ↦ x (Sum.inl m)) i)
    (fun b ↦ (τ_b b)⁻¹ * (P_d b - x (Sum.inr b)))

/-- Definitional unfolding of `coupledMicrogridRhs`. -/
lemma coupledMicrogridRhs_def [Fintype N] [DecidableEq N] (B : Finset N)
    (G : Matrix N N ℝ) (τ_v k : N → ℝ) (τ_b : ↥B → ℝ) (V_star ΔV : ℝ)
    (P_set_R : N → ℝ) (P_d : ↥B → ℝ) (x : N ⊕ ↥B → ℝ) :
    coupledMicrogridRhs B G τ_v k τ_b V_star ΔV P_set_R P_d x =
      Sum.elim
        (fun i ↦ voltageRhs G τ_v k V_star ΔV
          (fun m ↦ if hm : m ∈ B then x (Sum.inr ⟨m, hm⟩) else P_set_R m)
          (fun m ↦ x (Sum.inl m)) i)
        (fun b ↦ (τ_b b)⁻¹ * (P_d b - x (Sum.inr b))) := by rfl

/-- Voltage coordinate of `coupledMicrogridRhs`. -/
@[simp]
lemma coupledMicrogridRhs_apply_inl [Fintype N] [DecidableEq N] (B : Finset N)
    (G : Matrix N N ℝ) (τ_v k : N → ℝ) (τ_b : ↥B → ℝ) (V_star ΔV : ℝ)
    (P_set_R : N → ℝ) (P_d : ↥B → ℝ) (x : N ⊕ ↥B → ℝ) (i : N) :
    coupledMicrogridRhs B G τ_v k τ_b V_star ΔV P_set_R P_d x (Sum.inl i) =
      voltageRhs G τ_v k V_star ΔV
        (fun m ↦ if hm : m ∈ B then x (Sum.inr ⟨m, hm⟩) else P_set_R m)
        (fun m ↦ x (Sum.inl m)) i := by rfl

/-- Demand-response coordinate of `coupledMicrogridRhs`. -/
@[simp]
lemma coupledMicrogridRhs_apply_inr [Fintype N] [DecidableEq N] (B : Finset N)
    (G : Matrix N N ℝ) (τ_v k : N → ℝ) (τ_b : ↥B → ℝ) (V_star ΔV : ℝ)
    (P_set_R : N → ℝ) (P_d : ↥B → ℝ) (x : N ⊕ ↥B → ℝ) (b : ↥B) :
    coupledMicrogridRhs B G τ_v k τ_b V_star ΔV P_set_R P_d x (Sum.inr b) =
      (τ_b b)⁻¹ * (P_d b - x (Sum.inr b)) := by rfl

end DroopDynamics

section VoltageConstraintLemma2

variable {N : Type*}

/-- **Lemma 2 (`lem:constraints`, open-interval form)**: any continuous solution `V` on `[0, ∞)`
to the droop dynamics `p4eq:droopy2` with continuous `P_set` and initial voltages in
`(V^* - ΔV, V^* + ΔV)` remains strictly inside `(V^* - ΔV, V^* + ΔV)` for all `t ≥ 0`. -/
theorem voltage_mem_Ioo_of_droop_ode [Fintype N] {G : Matrix N N ℝ} {τ_v k : N → ℝ}
    {V_star ΔV : ℝ} (hΔV : 0 < ΔV) {P_set V : ℝ → N → ℝ}
    (hP_cont : ContinuousOn P_set (Set.Ici 0)) (hV_cont : ContinuousOn V (Set.Ici 0))
    (hderiv : ∀ i, ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ V s i) (voltageRhs G τ_v k V_star ΔV (P_set t) (V t) i)
        (Set.Ici 0) t)
    (hinit : ∀ i, V 0 i ∈ Set.Ioo (V_star - ΔV) (V_star + ΔV)) :
    ∀ t ≥ (0 : ℝ), ∀ i, V t i ∈ Set.Ioo (V_star - ΔV) (V_star + ΔV) := by
  intro t ht i
  by_contra hnot
  let φ : ℝ → ℝ := fun s ↦ ΔV ^ 2 - (V s i - V_star) ^ 2
  have hmem_Ioo_iff (x : ℝ) : x ∈ Set.Ioo (V_star - ΔV) (V_star + ΔV) ↔
      0 < ΔV ^ 2 - (x - V_star) ^ 2 := by
    rw [Set.mem_Ioo, sub_pos, sq_lt_sq, abs_of_pos hΔV, abs_sub_lt_iff]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hφ0 : 0 < φ 0 := (hmem_Ioo_iff (V 0 i)).mp (hinit i)
  have hφt : φ t ≤ 0 := not_lt.mp fun hpos ↦ hnot ((hmem_Ioo_iff (V t i)).mpr hpos)
  have hV_coord (j : N) : ContinuousOn (fun s ↦ V s j) (Set.Ici 0) :=
    (continuous_apply j).comp_continuousOn hV_cont
  have hP_coord : ContinuousOn (fun s ↦ P_set s i) (Set.Ici 0) :=
    (continuous_apply i).comp_continuousOn hP_cont
  have hφ_cont : ContinuousOn φ (Set.Ici 0) :=
    continuousOn_const.sub (((hV_coord i).sub continuousOn_const).pow 2)
  let S : Set ℝ := {s ∈ Set.Icc 0 t | φ s ≤ 0}
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hS_closed : IsClosed S :=
    (hφ_cont.mono fun s (hs : s ∈ Set.Icc 0 t) ↦ hs.1).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  set t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨t, ⟨⟨ht, le_rfl⟩, hφt⟩⟩ hS_bdd
  have hφ_pos_lt : ∀ s ∈ Set.Ico 0 t₁, 0 < φ s := fun s hs ↦ by
    by_contra hle
    exact not_le.mpr hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, not_lt.mp hle⟩)
  let A : ℝ → ℝ := fun s ↦
    (τ_v i)⁻¹ * (V_star - V s i - k i * (∑ j : N, G i j * V s i * V s j) + k i * P_set s i)
  have hA_cont : ContinuousOn A (Set.Icc 0 t₁) := by
    have hsub : Set.Icc (0 : ℝ) t₁ ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
    have hsum : ContinuousOn (fun s ↦ ∑ j : N, G i j * V s i * V s j) (Set.Icc 0 t₁) := by
      classical
      induction (Finset.univ : Finset N) using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact ((continuousOn_const.mul ((hV_coord i).mono hsub)).mul
          ((hV_coord j).mono hsub)).add ih
    exact continuousOn_const.mul (((continuousOn_const.sub ((hV_coord i).mono hsub)).sub
      (continuousOn_const.mul hsum)).add (continuousOn_const.mul (hP_coord.mono hsub)))
  obtain ⟨sM, _, hsM⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht₁_mem.1.1) hA_cont.norm
  let M : ℝ := ‖A sM‖
  let K : ℝ := 2 * M / ΔV
  let g : ℝ → ℝ := fun s ↦ Real.exp (K * s) * φ s
  have hg_cont : ContinuousOn g (Set.Icc 0 t₁) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hφ_cont.mono fun _ hs ↦ hs.1)
  have hg_deriv : ∀ s ∈ interior (Set.Icc (0 : ℝ) t₁), HasDerivWithinAt g
      (Real.exp (K * s) * (K * φ s - 2 * (V s i - V_star) * (A s * (φ s / ΔV ^ 2))))
      (interior (Set.Icc (0 : ℝ) t₁)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hV_deriv : HasDerivAt (fun u ↦ V u i) (A s * (φ s / ΔV ^ 2)) s := by
      refine ((hderiv i s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).congr_deriv ?_
      simp only [A, φ, voltageRhs_apply]; field_simp [hΔV.ne']
    have hφ_deriv : HasDerivAt φ (-(2 * (V s i - V_star) * (A s * (φ s / ΔV ^ 2)))) s :=
      ((hasDerivAt_const s (ΔV ^ 2)).fun_sub ((hV_deriv.sub_const V_star).pow 2)).congr_deriv
        (by norm_num)
    have hexp_deriv : HasDerivAt (fun u ↦ Real.exp (K * u)) (K * Real.exp (K * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul K).exp
    exact (by convert hexp_deriv.mul hφ_deriv using 1; ring :
      HasDerivAt g (Real.exp (K * s) *
        (K * φ s - 2 * (V s i - V_star) * (A s * (φ s / ΔV ^ 2)))) s).hasDerivWithinAt
  have hg_nonneg : ∀ s ∈ interior (Set.Icc (0 : ℝ) t₁),
      0 ≤ Real.exp (K * s) * (K * φ s - 2 * (V s i - V_star) * (A s * (φ s / ΔV ^ 2))) := by
    intro s hs; rw [interior_Icc] at hs
    refine mul_nonneg (Real.exp_pos _).le ?_
    have hφ_pos : 0 < φ s := hφ_pos_lt s ⟨hs.1.le, hs.2⟩
    have hV_abs : |V s i - V_star| ≤ ΔV := abs_le.mpr (abs_le_of_sq_le_sq'
      (by have : 0 < ΔV ^ 2 - (V s i - V_star) ^ 2 := hφ_pos; linarith) hΔV.le)
    have hA_abs : |A s| ≤ M := by rw [← Real.norm_eq_abs]; exact hsM ⟨hs.1.le, hs.2.le⟩
    have h1 : 2 * (V s i - V_star) * (A s * (φ s / ΔV ^ 2)) ≤
        2 * |V s i - V_star| * |A s| * (φ s / ΔV ^ 2) := (le_abs_self _).trans_eq (by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (div_nonneg hφ_pos.le (sq_nonneg ΔV))]; ring)
    have h2 : 2 * |V s i - V_star| * |A s| * (φ s / ΔV ^ 2) ≤ 2 * ΔV * M * (φ s / ΔV ^ 2) := by
      gcongr
    have h3 : 2 * ΔV * M * (φ s / ΔV ^ 2) = K * φ s := by simp only [K]; field_simp [hΔV.ne']
    linarith
  have hle : g 0 ≤ g t₁ := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₁) hg_cont
    hg_deriv hg_nonneg ⟨le_rfl, ht₁_mem.1.1⟩ ⟨ht₁_mem.1.1, le_rfl⟩ ht₁_mem.1.1
  linarith [show 0 < g 0 by simpa only [g, mul_zero, Real.exp_zero, one_mul] using hφ0,
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (K * t₁)).le ht₁_mem.2]

/-- **Lemma 2 (`lem:constraints`, closed-interval form)**: voltages starting in
`(V^* - ΔV, V^* + ΔV)` remain in `[V^* - ΔV, V^* + ΔV]` for all `t ≥ 0`. -/
theorem voltage_mem_Icc_of_droop_ode [Fintype N] {G : Matrix N N ℝ} {τ_v k : N → ℝ}
    {V_star ΔV : ℝ} (hΔV : 0 < ΔV) {P_set V : ℝ → N → ℝ}
    (hP_cont : ContinuousOn P_set (Set.Ici 0)) (hV_cont : ContinuousOn V (Set.Ici 0))
    (hderiv : ∀ i, ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ V s i) (voltageRhs G τ_v k V_star ΔV (P_set t) (V t) i)
        (Set.Ici 0) t)
    (hinit : ∀ i, V 0 i ∈ Set.Ioo (V_star - ΔV) (V_star + ΔV)) :
    ∀ t ≥ (0 : ℝ), ∀ i, V t i ∈ Set.Icc (V_star - ΔV) (V_star + ΔV) :=
  fun t ht i ↦ Set.Ioo_subset_Icc_self (voltage_mem_Ioo_of_droop_ode hΔV hP_cont hV_cont
    hderiv hinit t ht i)

/-- **Lemma 2 (`lem:constraints`, coupled open-interval form)**: any continuous solution `x` on
`[0, ∞)` to the coupled micro-grid ODE `coupledMicrogridRhs` with initial voltages in
`(V^* - ΔV, V^* + ΔV)` maintains all node voltages strictly inside `(V^* - ΔV, V^* + ΔV)` for
all `t ≥ 0`. -/
theorem coupledMicrogrid_voltage_mem_Ioo [Fintype N] [DecidableEq N] {B : Finset N}
    {G : Matrix N N ℝ} {τ_v k : N → ℝ} {τ_b : ↥B → ℝ} {V_star ΔV : ℝ} (hΔV : 0 < ΔV)
    {P_set_R : N → ℝ} {P_d : ↥B → ℝ} {x : ℝ → N ⊕ ↥B → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (coupledMicrogridRhs B G τ_v k τ_b V_star ΔV P_set_R P_d (x t))
        (Set.Ici 0) t)
    (hinit : ∀ i, x 0 (Sum.inl i) ∈ Set.Ioo (V_star - ΔV) (V_star + ΔV)) :
    ∀ t ≥ (0 : ℝ), ∀ i, x t (Sum.inl i) ∈ Set.Ioo (V_star - ΔV) (V_star + ΔV) := by
  let P_set : ℝ → N → ℝ := fun s m ↦ if hm : m ∈ B then x s (Sum.inr ⟨m, hm⟩) else P_set_R m
  let V : ℝ → N → ℝ := fun s m ↦ x s (Sum.inl m)
  refine voltage_mem_Ioo_of_droop_ode (G := G) (τ_v := τ_v) (k := k)
    (P_set := P_set) (V := V) hΔV ?_ ?_ (fun i t ht ↦ ?_) hinit
  · refine continuousOn_pi.mpr fun m ↦ ?_
    by_cases hm : m ∈ B
    · simp only [P_set, hm, ↓reduceDIte]
      exact (continuous_apply (Sum.inr ⟨m, hm⟩)).comp_continuousOn hx_cont
    · simp only [P_set, hm, ↓reduceDIte]
      exact continuousOn_const
  · exact continuousOn_pi.mpr fun m ↦ (continuous_apply (Sum.inl m)).comp_continuousOn hx_cont
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inl i)).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hx_deriv t ht)

/-- **Lemma 2 (`lem:constraints`, coupled closed-interval form)**: any continuous solution `x` on
`[0, ∞)` to the coupled micro-grid ODE `coupledMicrogridRhs` with initial voltages in
`(V^* - ΔV, V^* + ΔV)` maintains all node voltages in `[V^* - ΔV, V^* + ΔV]` for all `t ≥ 0`. -/
theorem coupledMicrogrid_voltage_mem_Icc [Fintype N] [DecidableEq N] {B : Finset N}
    {G : Matrix N N ℝ} {τ_v k : N → ℝ} {τ_b : ↥B → ℝ} {V_star ΔV : ℝ} (hΔV : 0 < ΔV)
    {P_set_R : N → ℝ} {P_d : ↥B → ℝ} {x : ℝ → N ⊕ ↥B → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (coupledMicrogridRhs B G τ_v k τ_b V_star ΔV P_set_R P_d (x t))
        (Set.Ici 0) t)
    (hinit : ∀ i, x 0 (Sum.inl i) ∈ Set.Ioo (V_star - ΔV) (V_star + ΔV)) :
    ∀ t ≥ (0 : ℝ), ∀ i, x t (Sum.inl i) ∈ Set.Icc (V_star - ΔV) (V_star + ΔV) :=
  fun t ht i ↦ Set.Ioo_subset_Icc_self
    (coupledMicrogrid_voltage_mem_Ioo hΔV hx_cont hx_deriv hinit t ht i)

end VoltageConstraintLemma2

section JacobianAndFrechet

variable {N : Type*}

/-- Exact voltage-block Jacobian `∂f_v/∂V` of `voltageRhs` at `(Pbar, Vbar)`. -/
noncomputable def voltageJacobian [Fintype N] [DecidableEq N] (G : Matrix N N ℝ)
    (τ_v k : N → ℝ) (V_star ΔV : ℝ) (Pbar Vbar : N → ℝ) : Matrix N N ℝ :=
  Matrix.of fun i j ↦
    let ξ := 1 - (Vbar i - V_star) ^ 2 / ΔV ^ 2
    let bracket := V_star - Vbar i - k i * (∑ m : N, G i m * Vbar i * Vbar m) + k i * Pbar i
    if i = j then
      (τ_v i)⁻¹ *
        ((-1 - k i * (G i i * Vbar i + ∑ m : N, G i m * Vbar m)) * ξ +
          bracket * (-(2 * (Vbar i - V_star) / ΔV ^ 2)))
    else
      (τ_v i)⁻¹ * (-k i * G i j * Vbar i) * ξ

/-- Definitional unfolding of `voltageJacobian`. -/
lemma voltageJacobian_def [Fintype N] [DecidableEq N] (G : Matrix N N ℝ)
    (τ_v k : N → ℝ) (V_star ΔV : ℝ) (Pbar Vbar : N → ℝ) :
    voltageJacobian G τ_v k V_star ΔV Pbar Vbar =
      Matrix.of fun i j ↦
        let ξ := 1 - (Vbar i - V_star) ^ 2 / ΔV ^ 2
        let bracket := V_star - Vbar i - k i * (∑ m : N, G i m * Vbar i * Vbar m) + k i * Pbar i
        if i = j then
          (τ_v i)⁻¹ *
            ((-1 - k i * (G i i * Vbar i + ∑ m : N, G i m * Vbar m)) * ξ +
              bracket * (-(2 * (Vbar i - V_star) / ΔV ^ 2)))
        else
          (τ_v i)⁻¹ * (-k i * G i j * Vbar i) * ξ := by rfl

/-- Diagonal entry of `voltageJacobian`. -/
@[simp]
lemma voltageJacobian_apply_self [Fintype N] [DecidableEq N] (G : Matrix N N ℝ)
    (τ_v k : N → ℝ) (V_star ΔV : ℝ) (Pbar Vbar : N → ℝ) (i : N) :
    voltageJacobian G τ_v k V_star ΔV Pbar Vbar i i =
      (τ_v i)⁻¹ *
        ((-1 - k i * (G i i * Vbar i + ∑ m : N, G i m * Vbar m)) *
            (1 - (Vbar i - V_star) ^ 2 / ΔV ^ 2) +
          (V_star - Vbar i - k i * (∑ m : N, G i m * Vbar i * Vbar m) + k i * Pbar i) *
            (-(2 * (Vbar i - V_star) / ΔV ^ 2))) := by simp [voltageJacobian_def]

/-- Off-diagonal entry of `voltageJacobian`. -/
@[simp]
lemma voltageJacobian_apply_of_ne [Fintype N] [DecidableEq N] (G : Matrix N N ℝ)
    (τ_v k : N → ℝ) (V_star ΔV : ℝ) (Pbar Vbar : N → ℝ) {i j : N} (hij : i ≠ j) :
    voltageJacobian G τ_v k V_star ΔV Pbar Vbar i j =
      (τ_v i)⁻¹ * (-k i * G i j * Vbar i) * (1 - (Vbar i - V_star) ^ 2 / ΔV ^ 2) := by
  simp [voltageJacobian_def, hij]

/-- Simplification of the diagonal entry of `voltageJacobian` at an interior equilibrium. -/
lemma voltageJacobian_apply_self_of_equilibrium [Fintype N] [DecidableEq N]
    {G : Matrix N N ℝ} {τ_v k : N → ℝ} {V_star ΔV : ℝ} {Pbar Vbar : N → ℝ} {i : N}
    (hτ : 0 < τ_v i) (hΔV : 0 < ΔV) (hband : |Vbar i - V_star| < ΔV)
    (heq : voltageRhs G τ_v k V_star ΔV Pbar Vbar i = 0) :
    voltageJacobian G τ_v k V_star ΔV Pbar Vbar i i =
      (τ_v i)⁻¹ * (1 - (Vbar i - V_star) ^ 2 / ΔV ^ 2) *
        (-1 - k i * (2 * G i i * Vbar i + ∑ m ∈ Finset.univ.erase i, G i m * Vbar m)) := by
  have hξ : 0 < 1 - (Vbar i - V_star) ^ 2 / ΔV ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hΔV), sq_lt_sq, abs_of_pos hΔV]; exact hband
  rw [voltageRhs_apply] at heq
  simp only [mul_eq_zero, inv_eq_zero, hτ.ne', false_or, hξ.ne', or_false] at heq
  rw [voltageJacobian_apply_self, heq, zero_mul, add_zero,
    ← Finset.add_sum_erase Finset.univ (fun m ↦ G i m * Vbar m) (Finset.mem_univ i)]; ring

/-- Full block-triangular Jacobian `J(xbar)` (`p4eq:jacobianBIC`, `root.tex:726-729`) of
`coupledMicrogridRhs` at `xbar`. -/
noncomputable def coupledMicrogridJacobian [Fintype N] [DecidableEq N] (B : Finset N)
    (G : Matrix N N ℝ) (τ_v k : N → ℝ) (τ_b : ↥B → ℝ) (V_star ΔV : ℝ)
    (P_set_R : N → ℝ) (xbar : N ⊕ ↥B → ℝ) : Matrix (N ⊕ ↥B) (N ⊕ ↥B) ℝ :=
  Matrix.fromBlocks
    (voltageJacobian G τ_v k V_star ΔV
      (fun m ↦ if hm : m ∈ B then xbar (Sum.inr ⟨m, hm⟩) else P_set_R m)
      (fun m ↦ xbar (Sum.inl m)))
    (Matrix.of fun i (b : ↥B) ↦
      if i = b.1 then (τ_v i)⁻¹ * k i * (1 - (xbar (Sum.inl i) - V_star) ^ 2 / ΔV ^ 2) else 0)
    (0 : Matrix ↥B N ℝ)
    (Matrix.diagonal fun b ↦ -(τ_b b)⁻¹)

/-- Definitional unfolding of `coupledMicrogridJacobian`. -/
lemma coupledMicrogridJacobian_def [Fintype N] [DecidableEq N] (B : Finset N)
    (G : Matrix N N ℝ) (τ_v k : N → ℝ) (τ_b : ↥B → ℝ) (V_star ΔV : ℝ)
    (P_set_R : N → ℝ) (xbar : N ⊕ ↥B → ℝ) :
    coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar =
      Matrix.fromBlocks
        (voltageJacobian G τ_v k V_star ΔV
          (fun m ↦ if hm : m ∈ B then xbar (Sum.inr ⟨m, hm⟩) else P_set_R m)
          (fun m ↦ xbar (Sum.inl m)))
        (Matrix.of fun i (b : ↥B) ↦ if i = b.1 then
          (τ_v i)⁻¹ * k i * (1 - (xbar (Sum.inl i) - V_star) ^ 2 / ΔV ^ 2) else 0)
        (0 : Matrix ↥B N ℝ)
        (Matrix.diagonal fun b ↦ -(τ_b b)⁻¹) := by rfl

/-- Top-left voltage-voltage block entry of `coupledMicrogridJacobian`. -/
@[simp]
lemma coupledMicrogridJacobian_apply_inl_inl [Fintype N] [DecidableEq N] (B : Finset N)
    (G : Matrix N N ℝ) (τ_v k : N → ℝ) (τ_b : ↥B → ℝ) (V_star ΔV : ℝ)
    (P_set_R : N → ℝ) (xbar : N ⊕ ↥B → ℝ) (i j : N) :
    coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar (Sum.inl i) (Sum.inl j) =
      voltageJacobian G τ_v k V_star ΔV
        (fun m ↦ if hm : m ∈ B then xbar (Sum.inr ⟨m, hm⟩) else P_set_R m)
        (fun m ↦ xbar (Sum.inl m)) i j := by rfl

/-- Top-right voltage-demand coupling entry of `coupledMicrogridJacobian`. -/
@[simp]
lemma coupledMicrogridJacobian_apply_inl_inr [Fintype N] [DecidableEq N] (B : Finset N)
    (G : Matrix N N ℝ) (τ_v k : N → ℝ) (τ_b : ↥B → ℝ) (V_star ΔV : ℝ)
    (P_set_R : N → ℝ) (xbar : N ⊕ ↥B → ℝ) (i : N) (b : ↥B) :
    coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar (Sum.inl i) (Sum.inr b) =
      if i = b.1 then
        (τ_v i)⁻¹ * k i * (1 - (xbar (Sum.inl i) - V_star) ^ 2 / ΔV ^ 2)
      else 0 := by rfl

/-- Bottom-left zero block entry of `coupledMicrogridJacobian`. -/
@[simp]
lemma coupledMicrogridJacobian_apply_inr_inl [Fintype N] [DecidableEq N] (B : Finset N)
    (G : Matrix N N ℝ) (τ_v k : N → ℝ) (τ_b : ↥B → ℝ) (V_star ΔV : ℝ)
    (P_set_R : N → ℝ) (xbar : N ⊕ ↥B → ℝ) (b : ↥B) (j : N) :
    coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar (Sum.inr b) (Sum.inl j) = 0 := by
  rfl

/-- Bottom-right diagonal demand-response block entry of `coupledMicrogridJacobian`. -/
@[simp]
lemma coupledMicrogridJacobian_apply_inr_inr [Fintype N] [DecidableEq N] (B : Finset N)
    (G : Matrix N N ℝ) (τ_v k : N → ℝ) (τ_b : ↥B → ℝ) (V_star ΔV : ℝ)
    (P_set_R : N → ℝ) (xbar : N ⊕ ↥B → ℝ) (b b' : ↥B) :
    coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar (Sum.inr b) (Sum.inr b') =
      if b = b' then -(τ_b b)⁻¹ else 0 := by
  simp [coupledMicrogridJacobian_def, Matrix.diagonal_apply]

/-- Exact Fréchet differentiability of `coupledMicrogridRhs` at `xbar` with Jacobian matrix
`coupledMicrogridJacobian`. -/
theorem hasFDerivAt_coupledMicrogridRhs [Fintype N] [DecidableEq N] (B : Finset N)
    (G : Matrix N N ℝ) (τ_v k : N → ℝ) (τ_b : ↥B → ℝ) (V_star ΔV : ℝ)
    (P_set_R : N → ℝ) (P_d : ↥B → ℝ) (xbar : N ⊕ ↥B → ℝ) :
    HasFDerivAt (coupledMicrogridRhs B G τ_v k τ_b V_star ΔV P_set_R P_d)
      (LinearMap.toContinuousLinearMap
        (coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar).mulVecLin)
      xbar := by
  refine hasFDerivAt_pi'' fun z ↦ ?_
  let pr := fun w : N ⊕ ↥B ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) w
  have hpr : ∀ w, HasFDerivAt (fun x : N ⊕ ↥B → ℝ ↦ x w) (pr w) xbar := fun w ↦
    (pr w).hasFDerivAt
  cases z with
  | inr b =>
    refine (((hasFDerivAt_const (P_d b) xbar).fun_sub (hpr (Sum.inr b))).const_mul
      (τ_b b)⁻¹).congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, coupledMicrogridJacobian_apply_inr_inl, zero_mul,
      Finset.sum_const_zero, coupledMicrogridJacobian_apply_inr_inr, ite_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, zero_add, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_zero,
      Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, pr]
    ring
  | inl i =>
    let ξ : ℝ := 1 - (xbar (Sum.inl i) - V_star) ^ 2 / ΔV ^ 2
    let Pbar : N → ℝ := fun m ↦ if hm : m ∈ B then xbar (Sum.inr ⟨m, hm⟩) else P_set_R m
    let Vbar : N → ℝ := fun m ↦ xbar (Sum.inl m)
    let bracket : ℝ := V_star - Vbar i - k i * (∑ m : N, G i m * Vbar i * Vbar m) + k i * Pbar i
    let dξ : (N ⊕ ↥B → ℝ) →L[ℝ] ℝ := (-(2 * (Vbar i - V_star) / ΔV ^ 2)) • pr (Sum.inl i)
    have hξ : HasFDerivAt
        (fun x : N ⊕ ↥B → ℝ ↦ 1 - (x (Sum.inl i) - V_star) ^ 2 / ΔV ^ 2) dξ xbar := by
      have h1 := (hasFDerivAt_const (1 : ℝ) xbar).fun_sub
        ((((hpr (Sum.inl i)).fun_sub (hasFDerivAt_const V_star xbar)).pow 2).const_mul (ΔV ^ 2)⁻¹)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        simp [div_eq_mul_inv, mul_comm])).congr_fderiv ?_
      ext h; simp [dξ, Vbar, pr]; ring
    have hsum : HasFDerivAt (fun x : N ⊕ ↥B → ℝ ↦ ∑ m : N, G i m * x (Sum.inl i) * x (Sum.inl m))
        (∑ m : N, ((G i m * Vbar m) • pr (Sum.inl i) + (G i m * Vbar i) • pr (Sum.inl m)))
        xbar :=
      HasFDerivAt.fun_sum fun m _ ↦
        (((hpr (Sum.inl i)).const_mul (G i m)).mul (hpr (Sum.inl m))).congr_fderiv
          (by ext h; simp [pr, Vbar]; ring)
    let dP : (N ⊕ ↥B → ℝ) →L[ℝ] ℝ := if hi : i ∈ B then pr (Sum.inr ⟨i, hi⟩) else 0
    have hP : HasFDerivAt (fun x : N ⊕ ↥B → ℝ ↦
        if hm : i ∈ B then x (Sum.inr ⟨i, hm⟩) else P_set_R i) dP xbar :=
      if hi : i ∈ B then by simpa only [dP, hi, ↓reduceDIte] using hpr (Sum.inr ⟨i, hi⟩)
      else by simpa only [dP, hi, ↓reduceDIte] using hasFDerivAt_const (P_set_R i) xbar
    let dBracket : (N ⊕ ↥B → ℝ) →L[ℝ] ℝ := -(pr (Sum.inl i)) - k i • (∑ m : N,
      ((G i m * Vbar m) • pr (Sum.inl i) + (G i m * Vbar i) • pr (Sum.inl m))) + k i • dP
    have hbracket : HasFDerivAt (fun x : N ⊕ ↥B → ℝ ↦ V_star - x (Sum.inl i) -
        k i * (∑ m : N, G i m * x (Sum.inl i) * x (Sum.inl m)) +
        k i * (if hm : i ∈ B then x (Sum.inr ⟨i, hm⟩) else P_set_R i)) dBracket xbar :=
      ((((hasFDerivAt_const V_star xbar).fun_sub (hpr (Sum.inl i))).fun_sub
        (hsum.const_mul (k i))).fun_add (hP.const_mul (k i))).congr_fderiv
          (by ext h; simp [dBracket])
    refine (((hbracket.mul hξ).const_mul (τ_v i)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [coupledMicrogridRhs_apply_inl, voltageRhs_apply, Pi.mul_apply,
          mul_assoc])).congr_fderiv ?_
    ext h
    have hRHS : ((pr (Sum.inl i)).comp (LinearMap.toContinuousLinearMap
          (coupledMicrogridJacobian B G τ_v k τ_b V_star ΔV P_set_R xbar).mulVecLin)) h =
        (∑ j : N, voltageJacobian G τ_v k V_star ΔV Pbar Vbar i j * h (Sum.inl j)) +
        (∑ b : ↥B, (if i = b.1 then (τ_v i)⁻¹ * k i * ξ else 0) * h (Sum.inr b)) := by
      simp [pr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pbar, Vbar, ξ]
    have hN : ∑ j : N, voltageJacobian G τ_v k V_star ΔV Pbar Vbar i j * h (Sum.inl j) =
        voltageJacobian G τ_v k V_star ΔV Pbar Vbar i i * h (Sum.inl i) +
          (τ_v i)⁻¹ * ξ * (-k i * ∑ m ∈ Finset.univ.erase i, G i m * Vbar i * h (Sum.inl m)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.mul_sum, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [voltageJacobian_apply_of_ne G τ_v k V_star ΔV Pbar Vbar
          (Finset.ne_of_mem_erase hj).symm]; ring
    have hB : (∑ b : ↥B, (if i = b.1 then (τ_v i)⁻¹ * k i * ξ else 0) * h (Sum.inr b)) =
        (τ_v i)⁻¹ * ξ * (k i * dP h) := by
      by_cases hi : i ∈ B
      · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb ↦ by
          have hne : i ≠ b.1 := fun h1 ↦ hb (Subtype.ext h1.symm); simp [hne])
          fun hm ↦ absurd (Finset.mem_univ _) hm]
        simp only [↓reduceIte, dP, hi, ↓reduceDIte, ContinuousLinearMap.proj_apply, pr]; ring
      · have hzero : ∀ b : ↥B, i ≠ b.1 := fun b h1 ↦ hi (h1 ▸ b.2); simp [dP, hi, hzero]
    rw [hRHS, hN, hB, voltageJacobian_apply_self]
    dsimp only [pr, dξ, dBracket]
    simp only [add_apply, sub_apply, neg_apply, smul_apply, sum_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply]
    rw [show (∑ m : N, (G i m * Vbar m * h (Sum.inl i) + G i m * Vbar i * h (Sum.inl m))) =
        (∑ m : N, G i m * Vbar m) * h (Sum.inl i) + G i i * Vbar i * h (Sum.inl i) +
          ∑ m ∈ Finset.univ.erase i, G i m * Vbar i * h (Sum.inl m) by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.add_sum_erase Finset.univ
        (fun m ↦ G i m * Vbar i * h (Sum.inl m)) (Finset.mem_univ i)]; ring]
    change _ = _; ring

end JacobianAndFrechet

end Papers.arxiv_2407_10144
