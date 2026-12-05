module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Richter, Abhishek Y. Dubey, Axel
   Plinge, Christopher Mutschler, Daniel D. Scherer, Michael J. Hartmann, "Quantum Wasserstein
   Compilation: Unitary Compilation using the Quantum Earth Mover's Distance", arXiv:2409.05849,
   https://arxiv.org/abs/2409.05849. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05849.Gradients
import Papers.arxiv_2409_05849.DiscriminatorLP
import Papers.arxiv_2409_05849.WassersteinProperties
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gradient Counterexamples and Joint Non-Vacuity Witness

This module provides explicit standard-Lean-axioms counterexamples and a non-degenerate joint
non-vacuity witness for Propositions 1–4 of arXiv:2409.05849:

- **Source discrepancy counterexamples (`prop:EM_grad`, `prop:gradients`, `main.tex:438-445`,
  `675-694`)**:
  - `not_differentiableAt_quantumW1Dist_without_uniqueness`: smooth 1-qubit pure-state curve
    yielding `W₁(ρ(θ), σ) = |sin θ|`, non-differentiable at `θ = 0`.
  - `not_differentiableAt_quantumW1Dist_sq_nonzero`: smooth 2-qubit unitary curve
    `U(t) = R_Y(2t) ⊗ X`, target `V = I ⊗ I`, probe `|00⟩` yielding `W₁(t) = 1 + |sin t|`. At
    `t = 0`, `ρ(0) ≠ σ` (`W₁(0) = 1 > 0`), yet neither `W₁(t)` nor `W₁(t)² = empiricalQwcCostFull`
    is differentiable at `t = 0`.
- **Joint non-vacuity witness**:
  - `joint_nonvacuity_witness`: smooth 1-qubit unitary curve `U(t) = R_Y(2t + π/2)`, target
    `V = I`, probe `|0⟩`, jointly witnessing strictly positive `W₁(0) = 1 / √2`, strictly positive
    `qwcCost (U 0) V`, unique traceless optimal observable `H_W = (1 / (2√2)) (X - Z)`, and
    nonzero derivatives `1 / √2` (Prop. 3) and `1` (Prop. 4).
-/

public section

namespace Papers.arxiv_2409_05849

open Filter Metric
open scoped Matrix Topology ComplexOrder

/-! ### Part 1: Counterexamples without differentiability or uniqueness -/

private theorem sum_qubitIndex_one {α : Type*} [AddCommMonoid α] (f : QubitIndex 1 → α) :
    ∑ x : QubitIndex 1, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  let e : QubitIndex 1 ≃ Bool :=
    { toFun := fun x ↦ x 0
      invFun := fun b _ ↦ b
      left_inv := fun x ↦ by funext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_bool]
  simp [e, add_comm]

private theorem quantumW1Dist_one_qubit_pure {ψ φ : QubitSpace 1} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    quantumW1Dist (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) =
      Real.sqrt (1 - pureFidelity ψ φ) := by
  have hρ := Cslib.Quantum.isDensityMatrix_pureState hψ
  have hσ := Cslib.Quantum.isDensityMatrix_pureState hφ
  have hbounds := half_traceNorm_le_quantumW1Dist_le hρ hσ
  have heq : quantumW1Dist (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) =
      (1 / 2 : ℝ) * (Cslib.Quantum.pureState ψ - Cslib.Quantum.pureState φ).traceNorm := by
    have h1 := hbounds.1
    have h2 := hbounds.2
    simp only [Nat.cast_one] at h2
    linarith
  rw [heq, traceNorm_pureState_sub_eq hψ hφ]
  ring

private theorem not_differentiableAt_abs_sin_zero :
    ¬ DifferentiableAt ℝ (fun θ : ℝ ↦ |Real.sin θ|) 0 := by
  intro hdiff
  have hd : HasDerivAt (fun θ : ℝ ↦ |Real.sin θ|) (deriv (fun θ : ℝ ↦ |Real.sin θ|) 0) 0 :=
    hdiff.hasDerivAt
  set d := deriv (fun θ : ℝ ↦ |Real.sin θ|) 0
  have hright : Tendsto (fun t : ℝ ↦ t⁻¹ * |Real.sin t|) (𝓝[>] 0) (𝓝 1) := by
    have hsin : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.sin t) (𝓝[≠] 0) (𝓝 1) := by
      have h := Real.hasDerivAt_sin 0
      rw [Real.cos_zero] at h
      refine h.tendsto_slope.congr fun t ↦ ?_
      simp [slope, smul_eq_mul]
    have hsin_r : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.sin t) (𝓝[>] 0) (𝓝 1) :=
      hsin.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
    refine hsin_r.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) Real.pi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT Real.pi_pos
    filter_upwards [hmem] with t ht
    rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)]
  have hleft : Tendsto (fun t : ℝ ↦ t⁻¹ * |Real.sin t|) (𝓝[<] 0) (𝓝 (-1)) := by
    have hsin : Tendsto (fun t : ℝ ↦ -(t⁻¹ * Real.sin t)) (𝓝[≠] 0) (𝓝 (-1)) := by
      have h := Real.hasDerivAt_sin 0
      rw [Real.cos_zero] at h
      refine h.tendsto_slope.neg.congr fun t ↦ ?_
      simp [slope, smul_eq_mul]
    have hsin_l : Tendsto (fun t : ℝ ↦ -(t⁻¹ * Real.sin t)) (𝓝[<] 0) (𝓝 (-1)) :=
      hsin.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_lt hx)
    refine hsin_l.congr' ?_
    have hmem : Set.Ioo (-Real.pi) (0 : ℝ) ∈ 𝓝[<] (0 : ℝ) :=
      Ioo_mem_nhdsLT (neg_lt_zero.mpr Real.pi_pos)
    filter_upwards [hmem] with t ht
    have hneg : Real.sin t < 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ht.2) (by linarith [ht.1])
      rw [Real.sin_neg] at hpos
      linarith
    rw [abs_of_neg hneg]
    ring
  have hd_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * |Real.sin t|) (𝓝[≠] 0) (𝓝 d) := by
    refine hd.tendsto_slope.congr fun t ↦ ?_
    simp [slope, smul_eq_mul]
  have hd_r : Tendsto (fun t : ℝ ↦ t⁻¹ * |Real.sin t|) (𝓝[>] 0) (𝓝 d) :=
    hd_slope.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
  have hd_l : Tendsto (fun t : ℝ ↦ t⁻¹ * |Real.sin t|) (𝓝[<] 0) (𝓝 d) :=
    hd_slope.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_lt hx)
  have h1 : d = 1 := tendsto_nhds_unique hd_r hright
  have h2 : d = -1 := tendsto_nhds_unique hd_l hleft
  linarith

private theorem hasDerivAt_ofReal_cos (a b : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.cos (s + b) : ℂ)) (-(Real.sin (a + b) : ℂ)) a := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos (s + b)) (-Real.sin (a + b)) a := by
    have harg : HasDerivAt (fun s : ℝ ↦ s + b) 1 a := by
      simpa using (hasDerivAt_id a).add_const b
    have h := (Real.hasDerivAt_cos (a + b)).comp a harg
    rwa [mul_one] at h
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a h1).congr_deriv (by simp)

private theorem hasDerivAt_ofReal_sin (a b : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.sin (s + b) : ℂ)) (Real.cos (a + b) : ℂ) a := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (s + b)) (Real.cos (a + b)) a := by
    have harg : HasDerivAt (fun s : ℝ ↦ s + b) 1 a := by
      simpa using (hasDerivAt_id a).add_const b
    have h := (Real.hasDerivAt_sin (a + b)).comp a harg
    rwa [mul_one] at h
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a h1).congr_deriv (by simp)

/-- **Source discrepancy witness (`prop:EM_grad`, `main.tex:438-445`)**:
without differentiability or uniqueness of the optimal observable, a smooth 1-qubit pure-state
curve `ρ(θ)` yields `W₁(ρ(θ), σ) = |sin θ|`, which is non-differentiable at `θ = 0`. -/
theorem not_differentiableAt_quantumW1Dist_without_uniqueness :
    ∃ (ρ : ℝ → QubitMatrix 1) (ρ' σ : QubitMatrix 1),
      (∀ θ, Cslib.Quantum.IsDensityMatrix (ρ θ)) ∧
      Cslib.Quantum.IsDensityMatrix σ ∧
      HasMatrixDerivAt ρ ρ' 0 ∧
      (∀ θ, quantumW1Dist (ρ θ) σ = |Real.sin θ|) ∧
      ¬ DifferentiableAt ℝ (fun θ ↦ quantumW1Dist (ρ θ) σ) 0 := by
  let ψ : ℝ → QubitSpace 1 := fun θ ↦
    WithLp.toLp 2 fun x : QubitIndex 1 ↦
      if x 0 = false then (Real.cos θ : ℂ) else (Real.sin θ : ℂ)
  let φ : QubitSpace 1 :=
    WithLp.toLp 2 fun x : QubitIndex 1 ↦ if x 0 = false then 1 else 0
  have hψ_norm : ∀ θ, ‖ψ θ‖ = 1 := fun θ ↦ by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg (ψ θ)])
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ x : QubitIndex 1, ‖(ψ θ).ofLp x‖ ^ 2 = 1
    rw [sum_qubitIndex_one]
    simp only [ψ, ↓reduceIte, Bool.true_eq_false, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ
  have hφ_norm : ‖φ‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg φ])
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ x : QubitIndex 1, ‖φ.ofLp x‖ ^ 2 = 1
    rw [sum_qubitIndex_one]
    simp [φ]
  let ρ : ℝ → QubitMatrix 1 := fun θ ↦ Cslib.Quantum.pureState (ψ θ)
  let σ : QubitMatrix 1 := Cslib.Quantum.pureState φ
  have hW : ∀ θ, quantumW1Dist (ρ θ) σ = |Real.sin θ| := fun θ ↦ by
    rw [quantumW1Dist_one_qubit_pure (hψ_norm θ) hφ_norm, pureFidelity_eq_norm_inner_sq]
    have hinner : @inner ℂ _ _ (ψ θ) φ = (Real.cos θ : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_qubitIndex_one]
      simp only [ψ, φ, Pi.star_apply, ↓reduceIte, Bool.true_eq_false, zero_mul, add_zero, one_mul,
        Complex.star_def, Complex.conj_ofReal]
    rw [hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
    rw [h1, Real.sqrt_sq_eq_abs]
  let ρ' : QubitMatrix 1 := fun x y ↦
    if x 0 = false ∧ y 0 = true then 1 else if x 0 = true ∧ y 0 = false then 1 else 0
  have hderiv : HasMatrixDerivAt ρ ρ' 0 := by
    rw [hasMatrixDerivAt_iff]
    intro x y
    have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) 0 0 := by
      have h := hasDerivAt_ofReal_cos 0 0
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        dsimp only; rw [add_zero])).congr_deriv (by simp)
    have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) 1 0 := by
      have h := hasDerivAt_ofReal_sin 0 0
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        dsimp only; rw [add_zero])).congr_deriv (by simp)
    have hfun : ∀ z : QubitIndex 1, HasDerivAt (fun s ↦ (ψ s).ofLp z)
        (if z 0 = false then (0 : ℂ) else 1) 0 := fun z ↦ by
      cases hz : z 0
      · exact hcos.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [ψ, hz])
      · exact hsin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [ψ, hz])
    have hconj : HasDerivAt (fun s ↦ star ((ψ s).ofLp y))
        (star (if y 0 = false then (0 : ℂ) else 1)) 0 :=
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hfun y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hprod := (hfun x).mul hconj
    have heq_f : (fun s ↦ ρ s x y) = fun s ↦ (ψ s).ofLp x * star ((ψ s).ofLp y) := by
      funext s; dsimp only [ρ]; rw [Cslib.Quantum.pureState_apply]
    have heq_d : (if x 0 = false then (0 : ℂ) else 1) * star ((ψ 0).ofLp y) +
        (ψ 0).ofLp x * star (if y 0 = false then (0 : ℂ) else 1) = ρ' x y := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [ρ', ψ, hx, hy]
    rw [heq_f, ← heq_d]
    exact hprod
  refine ⟨ρ, ρ', σ, fun θ ↦ Cslib.Quantum.isDensityMatrix_pureState (hψ_norm θ),
    Cslib.Quantum.isDensityMatrix_pureState hφ_norm, hderiv, hW, ?_⟩
  simpa [hW] using not_differentiableAt_abs_sin_zero

private theorem sum_qubitIndex_two {α : Type*} [AddCommMonoid α] (f : QubitIndex 2 → α) :
    ∑ x : QubitIndex 2, f x =
      f (fun i ↦ if i = 0 then false else false) +
      f (fun i ↦ if i = 0 then false else true) +
      f (fun i ↦ if i = 0 then true else false) +
      f (fun i ↦ if i = 0 then true else true) := by
  let e : QubitIndex 2 ≃ Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun x ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by rcases p with ⟨a, b⟩; rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
  abel

/-- **Source discrepancy witness (`prop:EM_grad` & `prop:gradients`, `main.tex:438-445, 675-694`)**:
on 2 qubits, the smooth unitary family `U(t) = R_Y(2t) ⊗ X`, target `V = I ⊗ I`, and probe state
`|00⟩` satisfy `W₁(U(t)|00⟩, V|00⟩) = 1 + |sin t|` for all `t`. At `t = 0`, the states are
strictly distinct (`ρ(0) ≠ σ`, `W₁(0) = 1 > 0`), yet **neither** `t ↦ W₁(t)` **nor**
`t ↦ W₁(t)² = empiricalQwcCostFull (U t) V {|00⟩}` is differentiable at `t = 0`. -/
theorem not_differentiableAt_quantumW1Dist_sq_nonzero :
    ∃ (U : ℝ → Matrix.unitaryGroup (QubitIndex 2) ℂ)
      (U' : QubitMatrix 2)
      (V : Matrix.unitaryGroup (QubitIndex 2) ℂ)
      (ψ₀ : sphere (0 : QubitSpace 2) 1),
      HasMatrixDerivAt (fun s ↦ (U s : QubitMatrix 2)) U' 0 ∧
      Cslib.Quantum.pureState (applyUnitary (U 0) ψ₀.1) ≠
        Cslib.Quantum.pureState (applyUnitary V ψ₀.1) ∧
      (∀ t, quantumW1Dist (Cslib.Quantum.pureState (applyUnitary (U t) ψ₀.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ₀.1)) = 1 + |Real.sin t|) ∧
      ¬ DifferentiableAt ℝ
        (fun t ↦ quantumW1Dist (Cslib.Quantum.pureState (applyUnitary (U t) ψ₀.1))
          (Cslib.Quantum.pureState (applyUnitary V ψ₀.1))) 0 ∧
      ¬ DifferentiableAt ℝ (fun t ↦ empiricalQwcCostFull (U t) V {ψ₀}) 0 := by
  let Umat : ℝ → QubitMatrix 2 := fun t x y ↦
    rotY (2 * t) (x 0) (y 0) * Cslib.Quantum.pauliX (x 1) (y 1)
  have hU_mem : ∀ t, Umat t ∈ Matrix.unitaryGroup (QubitIndex 2) ℂ := fun t ↦ by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hY : (rotY (2 * t))ᴴ * rotY (2 * t) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp
        (Matrix.mem_specialUnitaryGroup_iff.mp (rotY_mem_specialUnitaryGroup (2 * t))).1
    have hX : Cslib.Quantum.pauliXᴴ * Cslib.Quantum.pauliX = 1 := by
      rw [Cslib.Quantum.pauliX_isHermitian.eq, Cslib.Quantum.pauliX_mul_self]
    ext x y
    rw [Matrix.mul_apply, sum_qubitIndex_two, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    dsimp only [Umat]
    simp only [star_mul', ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    have hYxy := congrFun (congrFun hY (x 0)) (y 0)
    have hXxy := congrFun (congrFun hX (x 1)) (y 1)
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply] at hYxy hXxy
    simp only [Matrix.conjTranspose_apply] at hYxy hXxy
    have hfac :
        star (rotY (2 * t) false (x 0)) * star (Cslib.Quantum.pauliX false (x 1)) *
            (rotY (2 * t) false (y 0) * Cslib.Quantum.pauliX false (y 1)) +
          star (rotY (2 * t) false (x 0)) * star (Cslib.Quantum.pauliX true (x 1)) *
            (rotY (2 * t) false (y 0) * Cslib.Quantum.pauliX true (y 1)) +
          star (rotY (2 * t) true (x 0)) * star (Cslib.Quantum.pauliX false (x 1)) *
            (rotY (2 * t) true (y 0) * Cslib.Quantum.pauliX false (y 1)) +
          star (rotY (2 * t) true (x 0)) * star (Cslib.Quantum.pauliX true (x 1)) *
            (rotY (2 * t) true (y 0) * Cslib.Quantum.pauliX true (y 1)) =
        (star (rotY (2 * t) true (x 0)) * rotY (2 * t) true (y 0) +
          star (rotY (2 * t) false (x 0)) * rotY (2 * t) false (y 0)) *
        (star (Cslib.Quantum.pauliX true (x 1)) * Cslib.Quantum.pauliX true (y 1) +
          star (Cslib.Quantum.pauliX false (x 1)) * Cslib.Quantum.pauliX false (y 1)) := by ring
    rw [hfac, hYxy, hXxy]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
        by_contra h
        push Not at h
        apply hxy; funext i; fin_cases i <;> [exact h.1; exact h.2]
      rcases hne with h0 | h1
      · simp [hxy, h0]
      · simp [hxy, h1]
  let U : ℝ → Matrix.unitaryGroup (QubitIndex 2) ℂ := fun t ↦ ⟨Umat t, hU_mem t⟩
  let V : Matrix.unitaryGroup (QubitIndex 2) ℂ := 1
  let v00 : QubitSpace 2 :=
    WithLp.toLp 2 fun x : QubitIndex 2 ↦ if x 0 = false ∧ x 1 = false then 1 else 0
  have hv00 : ‖v00‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg v00])
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ x : QubitIndex 2, ‖v00.ofLp x‖ ^ 2 = 1
    rw [sum_qubitIndex_two]; simp [v00]
  let ψ₀ : sphere (0 : QubitSpace 2) 1 := ⟨v00, by simpa using hv00⟩
  let v_t : ℝ → QubitSpace 2 := fun t ↦
    WithLp.toLp 2 fun x : QubitIndex 2 ↦
      if x 1 = true then (if x 0 = false then (Real.cos t : ℂ) else (Real.sin t : ℂ)) else 0
  let v01 : QubitSpace 2 :=
    WithLp.toLp 2 fun x : QubitIndex 2 ↦ if x 0 = false ∧ x 1 = true then 1 else 0
  have hUv : ∀ t, applyUnitary (U t) ψ₀.1 = v_t t := fun t ↦ by
    ext x
    change ((Umat t) *ᵥ v00.ofLp) x = (v_t t).ofLp x
    rw [Matrix.mulVec, dotProduct, sum_qubitIndex_two]
    simp only [Umat, v00, v_t, rotY_apply, Cslib.Quantum.pauliX_apply, show (2 * t) / 2 = t by ring]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp
  have hVv : applyUnitary V ψ₀.1 = v00 := by
    ext x
    change ((1 : QubitMatrix 2) *ᵥ v00.ofLp) x = v00.ofLp x
    simp
  have hv_t_norm : ∀ t, ‖v_t t‖ = 1 := fun t ↦ by
    rw [← hUv t, norm_applyUnitary]; exact hv00
  have hv01_norm : ‖v01‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg v01])
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ x : QubitIndex 2, ‖v01.ofLp x‖ ^ 2 = 1
    rw [sum_qubitIndex_two]; simp [v01]
  have hW_eq : ∀ t,
      quantumW1Dist (Cslib.Quantum.pureState (applyUnitary (U t) ψ₀.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ₀.1)) = 1 + |Real.sin t| := fun t ↦ by
    rw [hUv t, hVv]
    let ρ := Cslib.Quantum.pureState (v_t t)
    let τ := Cslib.Quantum.pureState v01
    let σ := Cslib.Quantum.pureState v00
    have hρ := Cslib.Quantum.isDensityMatrix_pureState (hv_t_norm t)
    have hτ := Cslib.Quantum.isDensityMatrix_pureState hv01_norm
    have hσ := Cslib.Quantum.isDensityMatrix_pureState hv00
    have hpt0 : partialTraceQubit 0 (ρ - τ) = 0 := by
      ext u v
      rw [partialTraceQubit_apply, Matrix.zero_apply, Fintype.sum_bool]
      simp only [ρ, τ, Matrix.sub_apply, Cslib.Quantum.pureState_apply, v_t, v01]
      have h0 : ∀ (b : Bool) (w : {j : Fin 2 // j ≠ 0} → Bool),
          (qubitSplitEquiv (0 : Fin 2)).symm (b, w) 0 = b := fun _ _ ↦ rfl
      have h1 : ∀ (b : Bool) (w : {j : Fin 2 // j ≠ 0} → Bool),
          (qubitSplitEquiv (0 : Fin 2)).symm (b, w) 1 = w ⟨1, by decide⟩ := fun _ _ ↦ rfl
      have hcs : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq t
      rw [h0, h1, h0, h1, h0, h1, h0, h1]
      cases hu : u ⟨1, by decide⟩ <;> cases hv' : v ⟨1, by decide⟩
      · simp
      · simp
      · simp
      · simp only [↓reduceIte, Bool.true_eq_false, and_true, and_self, zero_mul,
          sub_zero, star_one, mul_one, Complex.star_def, Complex.conj_ofReal]
        linear_combination hcs
    have hpt1 : partialTraceQubit 1 (τ - σ) = 0 := by
      ext u v
      rw [partialTraceQubit_apply, Matrix.zero_apply, Fintype.sum_bool]
      simp only [τ, σ, Matrix.sub_apply, Cslib.Quantum.pureState_apply, v01, v00]
      have h0 : ∀ (b : Bool) (w : {j : Fin 2 // j ≠ 1} → Bool),
          (qubitSplitEquiv (1 : Fin 2)).symm (b, w) 0 = w ⟨0, by decide⟩ := fun _ _ ↦ rfl
      have h1 : ∀ (b : Bool) (w : {j : Fin 2 // j ≠ 1} → Bool),
          (qubitSplitEquiv (1 : Fin 2)).symm (b, w) 1 = b := fun _ _ ↦ rfl
      rw [h0, h1, h0, h1, h0, h1, h0, h1]
      cases hu : u ⟨0, by decide⟩ <;> cases hv' : v ⟨0, by decide⟩ <;> simp
    have hW_ρτ : quantumW1Dist ρ τ ≤ |Real.sin t| := by
      rw [quantumW1Dist_eq_norm_sub]
      let D : Fin 2 → QubitMatrix 2 := fun i ↦ if i = 0 then ρ - τ else 0
      have hD : IsW1Decomposition (ρ - τ) D := by
        rw [isW1Decomposition_iff]
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i
          · exact ⟨hρ.posSemidef.isHermitian.sub hτ.posSemidef.isHermitian, hpt0⟩
          · refine ⟨by simp [D], ?_⟩
            ext u v
            simp [D, partialTraceQubit_apply]
        · rw [Fin.sum_univ_two]; simp [D]
      have hle := quantumW1Norm_le_of_decomp hD
      rw [Fin.sum_univ_two] at hle
      simp only [D, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Matrix.traceNorm_zero,
        add_zero] at hle
      have htn : (ρ - τ).traceNorm = 2 * |Real.sin t| := by
        rw [traceNorm_pureState_sub_eq (hv_t_norm t) hv01_norm, pureFidelity_eq_norm_inner_sq]
        have hinner : @inner ℂ _ _ (v_t t) v01 = (Real.cos t : ℂ) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_qubitIndex_two]
          simp only [v_t, v01, Pi.star_apply, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
            Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, and_self, zero_mul,
            add_zero, zero_add, one_mul, Complex.star_def, Complex.conj_ofReal]
        rw [hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have h1 : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
        rw [h1, Real.sqrt_sq_eq_abs]
      linarith
    have hW_τσ : quantumW1Dist τ σ ≤ 1 := by
      rw [quantumW1Dist_eq_norm_sub]
      let D : Fin 2 → QubitMatrix 2 := fun i ↦ if i = 1 then τ - σ else 0
      have hD : IsW1Decomposition (τ - σ) D := by
        rw [isW1Decomposition_iff]
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i
          · refine ⟨by simp [D], ?_⟩
            ext u v
            simp [D, partialTraceQubit_apply]
          · exact ⟨hτ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian, hpt1⟩
        · rw [Fin.sum_univ_two]; simp [D]
      have hle := quantumW1Norm_le_of_decomp hD
      rw [Fin.sum_univ_two] at hle
      simp only [D, ↓reduceIte, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, Matrix.traceNorm_zero,
        zero_add] at hle
      have htn : (τ - σ).traceNorm = 2 := by
        rw [traceNorm_pureState_sub_eq hv01_norm hv00, pureFidelity_eq_norm_inner_sq]
        have hinner : @inner ℂ _ _ v01 v00 = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_qubitIndex_two]
          simp [v01, v00]
        rw [hinner, norm_zero, sq, mul_zero, sub_zero, Real.sqrt_one, mul_one]
      linarith
    have hub : quantumW1Dist ρ σ ≤ 1 + |Real.sin t| := by
      have htri := quantumW1Norm_add_le
        (hρ.posSemidef.isHermitian.sub hτ.posSemidef.isHermitian)
        (by rw [Matrix.trace_sub, hρ.trace_eq_one, hτ.trace_eq_one, sub_self])
        (hτ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian)
        (by rw [Matrix.trace_sub, hτ.trace_eq_one, hσ.trace_eq_one, sub_self])
      have hsplit : (ρ - τ) + (τ - σ) = ρ - σ := by abel
      rw [hsplit] at htri
      rw [quantumW1Dist_eq_norm_sub] at hW_ρτ hW_τσ ⊢
      linarith
    have hlb : 1 + |Real.sin t| ≤ quantumW1Dist ρ σ := by
      have hsup := quantumW1Dist_superadditive (n := 2) (k := 1) (by omega) hρ hσ
      let ψ₁ : QubitSpace 1 := WithLp.toLp 2 fun x : QubitIndex 1 ↦
        if x 0 = false then (Real.cos t : ℂ) else (Real.sin t : ℂ)
      let φ₀ : QubitSpace 1 := WithLp.toLp 2 fun x : QubitIndex 1 ↦
        if x 0 = false then 1 else 0
      let φ₁ : QubitSpace 1 := WithLp.toLp 2 fun x : QubitIndex 1 ↦
        if x 0 = true then 1 else 0
      have hψ₁_norm : ‖ψ₁‖ = 1 := by
        refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg ψ₁])
        rw [EuclideanSpace.norm_sq_eq]
        change ∑ x : QubitIndex 1, ‖ψ₁.ofLp x‖ ^ 2 = 1
        rw [sum_qubitIndex_one]
        simp only [ψ₁, ↓reduceIte, Bool.true_eq_false, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact Real.cos_sq_add_sin_sq t
      have hφ₀_norm : ‖φ₀‖ = 1 := by
        refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg φ₀])
        rw [EuclideanSpace.norm_sq_eq]
        change ∑ x : QubitIndex 1, ‖φ₀.ofLp x‖ ^ 2 = 1
        rw [sum_qubitIndex_one]; simp [φ₀]
      have hφ₁_norm : ‖φ₁‖ = 1 := by
        refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg φ₁])
        rw [EuclideanSpace.norm_sq_eq]
        change ∑ x : QubitIndex 1, ‖φ₁.ofLp x‖ ^ 2 = 1
        rw [sum_qubitIndex_one]; simp [φ₁]
      have hs0 : ∀ (a : QubitIndex 1) (b : QubitIndex (2 - 1)),
          (subsystemSplitEquiv 1 (by omega : 1 ≤ 2)).symm (a, b) 0 = a 0 := fun _ _ ↦ rfl
      have hs1 : ∀ (a : QubitIndex 1) (b : QubitIndex (2 - 1)),
          (subsystemSplitEquiv 1 (by omega : 1 ≤ 2)).symm (a, b) 1 = b 0 := fun _ _ ↦ rfl
      have hptL_ρ : partialTraceLast 1 (by omega : 1 ≤ 2) ρ = Cslib.Quantum.pureState ψ₁ := by
        ext a a'
        rw [partialTraceLast_eq, Cslib.Quantum.partialTraceRight_apply, sum_qubitIndex_one]
        simp only [Matrix.submatrix_apply, ρ, Cslib.Quantum.pureState_apply, v_t, ψ₁]
        rw [hs0, hs1, hs0, hs1, hs0, hs1, hs0, hs1]
        cases ha : a 0 <;> cases ha' : a' 0 <;> simp
      have hptL_σ : partialTraceLast 1 (by omega : 1 ≤ 2) σ = Cslib.Quantum.pureState φ₀ := by
        ext a a'
        rw [partialTraceLast_eq, Cslib.Quantum.partialTraceRight_apply, sum_qubitIndex_one]
        simp only [Matrix.submatrix_apply, σ, Cslib.Quantum.pureState_apply, v00, φ₀]
        rw [hs0, hs1, hs0, hs1, hs0, hs1, hs0, hs1]
        cases ha : a 0 <;> cases ha' : a' 0 <;> simp
      have hptF_ρ : partialTraceFirst 1 (by omega : 1 ≤ 2) ρ = Cslib.Quantum.pureState φ₁ := by
        ext b b'
        rw [partialTraceFirst_eq, Cslib.Quantum.partialTraceLeft_apply, sum_qubitIndex_one]
        simp only [Matrix.submatrix_apply, ρ, Cslib.Quantum.pureState_apply, v_t, φ₁]
        rw [hs0, hs1, hs0, hs1, hs0, hs1, hs0, hs1]
        have hcs : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq t
        cases hb : b 0 <;> cases hb' : b' 0
        · simp
        · simp
        · simp
        · simp only [↓reduceIte, Bool.true_eq_false, star_one, mul_one,
            Complex.star_def, Complex.conj_ofReal]
          linear_combination hcs
      have hptF_σ : partialTraceFirst 1 (by omega : 1 ≤ 2) σ = Cslib.Quantum.pureState φ₀ := by
        ext b b'
        rw [partialTraceFirst_eq, Cslib.Quantum.partialTraceLeft_apply, sum_qubitIndex_one]
        simp only [Matrix.submatrix_apply, σ, Cslib.Quantum.pureState_apply, v00, φ₀]
        rw [hs0, hs1, hs0, hs1, hs0, hs1, hs0, hs1]
        cases hb : b 0 <;> cases hb' : b' 0 <;> simp
      rw [hptL_ρ, hptL_σ, hptF_ρ, hptF_σ,
        quantumW1Dist_one_qubit_pure hψ₁_norm hφ₀_norm,
        quantumW1Dist_one_qubit_pure hφ₁_norm hφ₀_norm] at hsup
      have hF1 : pureFidelity ψ₁ φ₀ = Real.cos t ^ 2 := by
        rw [pureFidelity_eq_norm_inner_sq]
        have hi : @inner ℂ _ _ ψ₁ φ₀ = (Real.cos t : ℂ) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_qubitIndex_one]
          simp only [ψ₁, φ₀, Pi.star_apply, ↓reduceIte, Bool.true_eq_false, zero_mul, add_zero,
            one_mul, Complex.star_def, Complex.conj_ofReal]
        rw [hi, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hF2 : pureFidelity φ₁ φ₀ = 0 := by
        rw [pureFidelity_eq_norm_inner_sq]
        have hi : @inner ℂ _ _ φ₁ φ₀ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_qubitIndex_one]
          simp [φ₁, φ₀]
        rw [hi, norm_zero, sq, mul_zero]
      have hsq : Real.sqrt (1 - Real.cos t ^ 2) = |Real.sin t| := by
        have h1 : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
        rw [h1, Real.sqrt_sq_eq_abs]
      rw [hF1, hF2, hsq, sub_zero, Real.sqrt_one] at hsup
      linarith
    exact le_antisymm hub hlb
  let U' : QubitMatrix 2 := fun x y ↦
    (match x 0, y 0 with
      | false, false => (0 : ℂ)
      | false, true => -1
      | true, false => 1
      | true, true => 0) * Cslib.Quantum.pauliX (x 1) (y 1)
  have hU_deriv : HasMatrixDerivAt (fun s ↦ (U s : QubitMatrix 2)) U' 0 := by
    rw [hasMatrixDerivAt_iff]
    intro x y
    have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) 0 0 := by
      have h := hasDerivAt_ofReal_cos 0 0
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        dsimp only; rw [add_zero])).congr_deriv (by simp)
    have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) 1 0 := by
      have h := hasDerivAt_ofReal_sin 0 0
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        dsimp only; rw [add_zero])).congr_deriv (by simp)
    have hY : HasDerivAt (fun s : ℝ ↦ rotY (2 * s) (x 0) (y 0))
        (match x 0, y 0 with
          | false, false => (0 : ℂ)
          | false, true => -1
          | true, false => 1
          | true, true => 0) 0 := by
      have hfn : (fun s : ℝ ↦ rotY (2 * s) (x 0) (y 0)) =
          match x 0, y 0 with
          | false, false => fun s ↦ (Real.cos s : ℂ)
          | false, true => fun s ↦ -(Real.sin s : ℂ)
          | true, false => fun s ↦ (Real.sin s : ℂ)
          | true, true => fun s ↦ (Real.cos s : ℂ) := by
        funext s
        have hdiv : (2 * s) / 2 = s := by ring
        cases x 0 <;> cases y 0 <;> simp only [rotY_apply, hdiv]
      rw [hfn]
      cases x 0 <;> cases y 0
      · exact hcos
      · exact hsin.neg
      · exact hsin
      · exact hcos
    exact hY.mul_const (Cslib.Quantum.pauliX (x 1) (y 1))
  have hne0 : Cslib.Quantum.pureState (applyUnitary (U 0) ψ₀.1) ≠
      Cslib.Quantum.pureState (applyUnitary V ψ₀.1) := by
    intro heq
    have h0 := hW_eq 0
    rw [heq, quantumW1Dist_eq_norm_sub, sub_self,
      (quantumW1Norm_eq_zero_iff Matrix.isHermitian_zero
        (Matrix.trace_zero (QubitIndex 2) ℂ)).mpr rfl, Real.sin_zero, abs_zero, add_zero] at h0
    norm_num at h0
  have hnot_W : ¬ DifferentiableAt ℝ
      (fun t ↦ quantumW1Dist (Cslib.Quantum.pureState (applyUnitary (U t) ψ₀.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ₀.1))) 0 := by
    intro hdiff
    have hsub : DifferentiableAt ℝ (fun t : ℝ ↦ |Real.sin t|) 0 := by
      have heq : (fun t : ℝ ↦ |Real.sin t|) = fun t ↦ (1 + |Real.sin t|) - 1 := by
        funext t; ring
      rw [heq]
      exact (hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (hW_eq t).symm)).sub
        (differentiableAt_const 1)
    exact not_differentiableAt_abs_sin_zero hsub
  have hnot_emp : ¬ DifferentiableAt ℝ (fun t ↦ empiricalQwcCostFull (U t) V {ψ₀}) 0 := by
    intro hdiff
    have hemp_eq : ∀ t, (1 + |Real.sin t|) ^ 2 = empiricalQwcCostFull (U t) V {ψ₀} := fun t ↦ by
      rw [empiricalQwcCostFull_eq]
      simp [hW_eq t]
    have hdiff_sq : DifferentiableAt ℝ (fun t : ℝ ↦ (1 + |Real.sin t|) ^ 2) 0 :=
      hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall hemp_eq)
    have hdiff_sin2 : DifferentiableAt ℝ (fun t : ℝ ↦ Real.sin t ^ 2) 0 := by
      have h := (Real.hasDerivAt_sin 0).mul (Real.hasDerivAt_sin 0)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ sq _)).differentiableAt
    have hdiff_lin : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * |Real.sin t|) 0 := by
      have heq : (fun t : ℝ ↦ 2 * |Real.sin t|) =
          fun t ↦ (1 + |Real.sin t|) ^ 2 - 1 - Real.sin t ^ 2 := by
        funext t
        have habs : |Real.sin t| ^ 2 = Real.sin t ^ 2 := sq_abs (Real.sin t)
        nlinarith
      rw [heq]
      exact (hdiff_sq.sub (differentiableAt_const 1)).sub hdiff_sin2
    have hdiff_abs : DifferentiableAt ℝ (fun t : ℝ ↦ |Real.sin t|) 0 := by
      have heq : (fun t : ℝ ↦ |Real.sin t|) = fun t ↦ (1 / 2 : ℝ) * (2 * |Real.sin t|) := by
        funext t; ring
      rw [heq]
      exact hdiff_lin.const_mul (1 / 2)
    exact not_differentiableAt_abs_sin_zero hdiff_abs
  exact ⟨U, U', V, ψ₀, hU_deriv, hne0, hW_eq, hnot_W, hnot_emp⟩

/-! ### Part 2: Explicit non-degenerate joint non-vacuity witness -/

private theorem frobenius_le_two_opNorm_sq_one_qubit (A : QubitMatrix 1) :
    open scoped Matrix.Norms.L2Operator in
    ∑ x : QubitIndex 1, ∑ y : QubitIndex 1, ‖A x y‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  let e0 : QubitSpace 1 := WithLp.toLp 2 fun x : QubitIndex 1 ↦ if x 0 = false then 1 else 0
  let e1 : QubitSpace 1 := WithLp.toLp 2 fun x : QubitIndex 1 ↦ if x 0 = true then 1 else 0
  have he0 : ‖e0‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg e0])
    rw [EuclideanSpace.norm_sq_eq]; change ∑ x : QubitIndex 1, ‖e0.ofLp x‖ ^ 2 = 1
    rw [sum_qubitIndex_one]; simp [e0]
  have he1 : ‖e1‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg e1])
    rw [EuclideanSpace.norm_sq_eq]; change ∑ x : QubitIndex 1, ‖e1.ofLp x‖ ^ 2 = 1
    rw [sum_qubitIndex_one]; simp [e1]
  have hcol0 : ∑ x : QubitIndex 1, ‖A x (fun _ ↦ false)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have h := Matrix.l2_opNorm_mulVec A e0
    rw [he0, mul_one] at h
    have hsq : ‖(WithLp.toLp 2 (A *ᵥ e0.ofLp) : QubitSpace 1)‖ ^ 2 ≤ ‖A‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_sq_eq] at hsq
    refine le_trans ?_ hsq
    refine le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
    congr 2
    change A x (fun _ ↦ false) = (A *ᵥ e0.ofLp) x
    rw [Matrix.mulVec, dotProduct, sum_qubitIndex_one]
    simp [e0]
  have hcol1 : ∑ x : QubitIndex 1, ‖A x (fun _ ↦ true)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have h := Matrix.l2_opNorm_mulVec A e1
    rw [he1, mul_one] at h
    have hsq : ‖(WithLp.toLp 2 (A *ᵥ e1.ofLp) : QubitSpace 1)‖ ^ 2 ≤ ‖A‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_sq_eq] at hsq
    refine le_trans ?_ hsq
    refine le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
    congr 2
    change A x (fun _ ↦ true) = (A *ᵥ e1.ofLp) x
    rw [Matrix.mulVec, dotProduct, sum_qubitIndex_one]
    simp [e1]
  rw [Finset.sum_comm, sum_qubitIndex_one]
  linarith

private noncomputable def witnessHW : QubitMatrix 1 := fun x y ↦
  if x 0 = false ∧ y 0 = false then -((1 / (2 * Real.sqrt 2) : ℝ) : ℂ)
  else ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ)

private theorem witnessHW_unique {Δ : QubitMatrix 1}
    (hΔ : ∀ x y : QubitIndex 1,
      Δ x y = if x 0 = false ∧ y 0 = false then -(1 / 2 : ℂ) else (1 / 2 : ℂ))
    {H : QubitMatrix 1}
    (hHk : IsKLocalObservable 1 H) (hHtr : H.trace = 0)
    (hHlip : quantumLipschitzNorm H ≤ 1)
    (hHval : (H * Δ).trace.re = 1 / Real.sqrt 2) :
    H = witnessHW := by
  open scoped Matrix.Norms.L2Operator in
  let c0 : ℝ := 1 / Real.sqrt 2
  have hc0_sq : c0 ^ 2 = 1 / 2 := by
    dsimp only [c0]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hHherm := isKLocalObservable_isHermitian hHk
  let c : ℝ := (H (fun _ ↦ false) (fun _ ↦ false)).re
  let a : ℝ := (H (fun _ ↦ false) (fun _ ↦ true)).re
  let b : ℝ := (H (fun _ ↦ false) (fun _ ↦ true)).im
  have h00_im : (H (fun _ ↦ false) (fun _ ↦ false)).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hHherm.eq (fun _ ↦ false)) (fun _ ↦ false))
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have h00 : H (fun _ ↦ false) (fun _ ↦ false) = (c : ℂ) :=
    Complex.ext rfl (by simpa using h00_im)
  have h11 : H (fun _ ↦ true) (fun _ ↦ true) = -(c : ℂ) := by
    rw [Matrix.trace, sum_qubitIndex_one, Matrix.diag_apply, Matrix.diag_apply, h00] at hHtr
    linear_combination hHtr
  have h01 : H (fun _ ↦ false) (fun _ ↦ true) = ⟨a, b⟩ := rfl
  have h10 : H (fun _ ↦ true) (fun _ ↦ false) = ⟨a, -b⟩ := by
    have h := congrFun (congrFun hHherm.eq (fun _ ↦ true)) (fun _ ↦ false)
    rw [Matrix.conjTranspose_apply, h01] at h
    exact h.symm
  have hrad : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1 / 4 := by
    have hlip0 : qubitLipschitz (0 : Fin 1) H ≤ 1 :=
      (qubitLipschitz_le_quantumLipschitzNorm 0 H).trans hHlip
    have hge : 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ≤ qubitLipschitz 0 H := by
      refine le_qubitLipschitz 0 H fun K hK ↦ ?_
      let u0 : {j : Fin 1 // j ≠ 0} → Bool := fun j ↦ False.elim (j.2 (Fin.eq_zero j.1))
      let d : ℂ := K u0 u0
      have hd_im : d.im = 0 := by
        have h := congrArg Complex.im (congrFun (congrFun hK.eq u0) u0)
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
        linarith
      have hten : ∀ x y : QubitIndex 1,
          tensorIdentityQubit 0 K x y = if x 0 = y 0 then d else 0 := fun x y ↦ by
        rw [tensorIdentityQubit_apply]
        by_cases hxy : x 0 = y 0
        · simp only [hxy, ↓reduceIte, one_mul, d]
          congr 1 <;> funext j <;> exact False.elim (j.2 (Fin.eq_zero j.1))
        · simp only [hxy, ↓reduceIte, zero_mul]
      have hfrob := frobenius_le_two_opNorm_sq_one_qubit (H - tensorIdentityQubit 0 K)
      rw [sum_qubitIndex_one] at hfrob
      simp only [sum_qubitIndex_one, Matrix.sub_apply, hten, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, sub_zero, h00, h11, h01, h10] at hfrob
      have hnorm_ab : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hnorm_amb : ‖(⟨a, -b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hnorm_cd1 : ‖(c : ℂ) - d‖ ^ 2 = (c - d.re) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hd_im]; ring
      have hnorm_cd2 : ‖-(c : ℂ) - d‖ ^ 2 = (-c - d.re) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hd_im]; ring
      rw [hnorm_ab, hnorm_amb, hnorm_cd1, hnorm_cd2] at hfrob
      have hsqrt : Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ≤ ‖H - tensorIdentityQubit 0 K‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg d.re])
      linarith
    have hsqrt_le : Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ≤ 1 / 2 := by linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hobj : a - c = c0 := by
    rw [Matrix.trace, sum_qubitIndex_one, Matrix.diag_apply, Matrix.diag_apply, Complex.add_re,
      Matrix.mul_apply, Matrix.mul_apply, sum_qubitIndex_one, sum_qubitIndex_one] at hHval
    simp only [hΔ, h00, h11, h01, h10, ↓reduceIte, Bool.true_eq_false, and_self, and_false,
      false_and] at hHval
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im] at hHval
    change _ = c0 at hHval
    linarith
  have hident : (a + c) ^ 2 + 2 * b ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2) - (a - c) ^ 2 := by ring
  have hle0 : (a + c) ^ 2 + 2 * b ^ 2 ≤ 0 := by
    rw [hident, hobj, hc0_sq]
    linarith
  have hac0 : a + c = 0 := by nlinarith [sq_nonneg (a + c), sq_nonneg b]
  have hb0 : b = 0 := by nlinarith [sq_nonneg (a + c), sq_nonneg b]
  have ha_eq : a = 1 / (2 * Real.sqrt 2) := by
    have : a = c0 / 2 := by linarith
    rw [this]; dsimp only [c0]; ring
  have hc_eq : c = -(1 / (2 * Real.sqrt 2)) := by
    have : c = -(c0 / 2) := by linarith
    rw [this]; dsimp only [c0]; ring
  ext x y
  have hxf := fun hx : x 0 = false ↦ (show x = fun _ ↦ false by funext i; fin_cases i; exact hx)
  have hxt := fun hx : x 0 = true ↦ (show x = fun _ ↦ true by funext i; fin_cases i; exact hx)
  have hyf := fun hy : y 0 = false ↦ (show y = fun _ ↦ false by funext i; fin_cases i; exact hy)
  have hyt := fun hy : y 0 = true ↦ (show y = fun _ ↦ true by funext i; fin_cases i; exact hy)
  cases hx : x 0 <;> cases hy : y 0
  · rw [hxf hx, hyf hy, h00, hc_eq]
    simp only [witnessHW, ↓reduceIte, and_self, Complex.ofReal_neg]
  · rw [hxf hx, hyt hy, h01]
    apply Complex.ext <;>
      simp only [witnessHW, ↓reduceIte, Bool.true_eq_false, and_false, Complex.ofReal_re,
        Complex.ofReal_im, ha_eq, hb0]
  · rw [hxt hx, hyf hy, h10]
    apply Complex.ext <;>
      simp only [witnessHW, ↓reduceIte, Bool.true_eq_false, false_and, Complex.ofReal_re,
        Complex.ofReal_im, ha_eq, hb0, neg_zero]
  · rw [hxt hx, hyt hy, h11, hc_eq]
    simp only [witnessHW, ↓reduceIte, Bool.true_eq_false, and_self, Complex.ofReal_neg, neg_neg]

/-- **Joint non-vacuity witness**: exhibits a smooth 1-qubit unitary family `U(t) = R_Y(2t + π/2)`,
target `V = I`, and probe state `|0⟩` jointly satisfying all hypotheses of Propositions 1–4 with
strictly positive `W₁(0) = 1 / √2 > 0`, strictly positive `qwcCost (U 0) V > 0`, a **unique**
traceless optimal observable `H_W = (1 / (2√2)) (X - Z)`, and nonzero analytical derivatives
`1 / √2` (Prop. 3) and `1` (Prop. 4). -/
theorem joint_nonvacuity_witness :
    ∃ (U : ℝ → Matrix.unitaryGroup (QubitIndex 1) ℂ)
      (U' : QubitMatrix 1)
      (V : Matrix.unitaryGroup (QubitIndex 1) ℂ)
      (ψ₀ : sphere (0 : QubitSpace 1) 1)
      (H_W : QubitMatrix 1),
      HasMatrixDerivAt (fun s ↦ (U s : QubitMatrix 1)) U' 0 ∧
      0 < kLocalW1Dist 1 (Cslib.Quantum.pureState (applyUnitary (U 0) ψ₀.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ₀.1)) ∧
      0 < qwcCost (U 0) V ∧
      IsKLocalObservable 1 H_W ∧
      H_W.trace = 0 ∧
      quantumLipschitzNorm H_W ≤ 1 ∧
      kLocalW1Dist 1 (Cslib.Quantum.pureState (applyUnitary (U 0) ψ₀.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ₀.1)) =
        (H_W * (Cslib.Quantum.pureState (applyUnitary (U 0) ψ₀.1) -
          Cslib.Quantum.pureState (applyUnitary V ψ₀.1))).trace.re ∧
      (∀ H : QubitMatrix 1,
        IsKLocalObservable 1 H → H.trace = 0 → quantumLipschitzNorm H ≤ 1 →
        (H * (Cslib.Quantum.pureState (applyUnitary (U 0) ψ₀.1) -
          Cslib.Quantum.pureState (applyUnitary V ψ₀.1))).trace.re =
        kLocalW1Dist 1 (Cslib.Quantum.pureState (applyUnitary (U 0) ψ₀.1))
          (Cslib.Quantum.pureState (applyUnitary V ψ₀.1)) → H = H_W) ∧
      HasDerivAt (fun s ↦ kLocalW1Dist 1 (Cslib.Quantum.pureState (applyUnitary (U s) ψ₀.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ₀.1))) (1 / Real.sqrt 2) 0 ∧
      HasDerivAt (fun s ↦ empiricalQwcCost 1 (U s) V {ψ₀}) 1 0 := by
  open scoped Matrix.Norms.L2Operator in
  let Umat : ℝ → QubitMatrix 1 := fun t x y ↦ rotY (2 * t + Real.pi / 2) (x 0) (y 0)
  have hU_mem : ∀ t, Umat t ∈ Matrix.unitaryGroup (QubitIndex 1) ℂ := fun t ↦ by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hY : (rotY (2 * t + Real.pi / 2))ᴴ * rotY (2 * t + Real.pi / 2) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp
        (Matrix.mem_specialUnitaryGroup_iff.mp (rotY_mem_specialUnitaryGroup _)).1
    ext x y
    rw [Matrix.mul_apply, sum_qubitIndex_one, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    dsimp only [Umat]
    have hxy := congrFun (congrFun hY (x 0)) (y 0)
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply] at hxy
    simp only [Matrix.conjTranspose_apply] at hxy
    have hite : (if x = y then (1 : ℂ) else 0) = if x 0 = y 0 then 1 else 0 := by
      by_cases h : x = y
      · subst h; simp
      · have h0 : x 0 ≠ y 0 := fun h0 ↦ h (by funext i; fin_cases i; exact h0)
        simp [h, h0]
    rw [hite, ← hxy]
    ring
  let U : ℝ → Matrix.unitaryGroup (QubitIndex 1) ℂ := fun t ↦ ⟨Umat t, hU_mem t⟩
  let V : Matrix.unitaryGroup (QubitIndex 1) ℂ := 1
  let v0 : QubitSpace 1 := WithLp.toLp 2 fun x : QubitIndex 1 ↦ if x 0 = false then 1 else 0
  have hv0 : ‖v0‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg v0])
    rw [EuclideanSpace.norm_sq_eq]; change ∑ x : QubitIndex 1, ‖v0.ofLp x‖ ^ 2 = 1
    rw [sum_qubitIndex_one]; simp [v0]
  let ψ₀ : sphere (0 : QubitSpace 1) 1 := ⟨v0, by simpa using hv0⟩
  let c0 : ℝ := 1 / Real.sqrt 2
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  have hc0_sq : c0 ^ 2 = 1 / 2 := by
    dsimp only [c0]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hcos_pi4 : Real.cos (Real.pi / 4) = c0 := by
    dsimp only [c0]
    rw [Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  have hsin_pi4 : Real.sin (Real.pi / 4) = c0 := by
    dsimp only [c0]
    rw [Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  let U' : QubitMatrix 1 := fun x y ↦
    match x 0, y 0 with
    | false, false => -(c0 : ℂ)
    | false, true => -(c0 : ℂ)
    | true, false => (c0 : ℂ)
    | true, true => -(c0 : ℂ)
  have hU_deriv : HasMatrixDerivAt (fun s ↦ (U s : QubitMatrix 1)) U' 0 := by
    rw [hasMatrixDerivAt_iff]
    intro x y
    have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos (s + Real.pi / 4) : ℂ)) (-(c0 : ℂ)) 0 := by
      have h := hasDerivAt_ofReal_cos 0 (Real.pi / 4)
      rw [zero_add, hsin_pi4] at h
      exact h
    have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin (s + Real.pi / 4) : ℂ)) (c0 : ℂ) 0 := by
      have h := hasDerivAt_ofReal_sin 0 (Real.pi / 4)
      rw [zero_add, hcos_pi4] at h
      exact h
    have hfn : (fun s : ℝ ↦ (U s : QubitMatrix 1) x y) =
        match x 0, y 0 with
        | false, false => fun s ↦ (Real.cos (s + Real.pi / 4) : ℂ)
        | false, true => fun s ↦ -(Real.sin (s + Real.pi / 4) : ℂ)
        | true, false => fun s ↦ (Real.sin (s + Real.pi / 4) : ℂ)
        | true, true => fun s ↦ (Real.cos (s + Real.pi / 4) : ℂ) := by
      funext s
      have hdiv : (2 * s + Real.pi / 2) / 2 = s + Real.pi / 4 := by ring
      cases hx : x 0 <;> cases hy : y 0 <;> simp only [U, Umat, rotY_apply, hx, hy, hdiv]
    rw [hfn]
    cases hx : x 0 <;> cases hy : y 0 <;> simp only [U', hx, hy]
    · exact hcos
    · exact hsin.neg
    · exact hsin
    · exact hcos
  have hUmat0 : ∀ x y : QubitIndex 1, Umat 0 x y =
      match x 0, y 0 with
      | false, false => (c0 : ℂ)
      | false, true => -(c0 : ℂ)
      | true, false => (c0 : ℂ)
      | true, true => (c0 : ℂ) := fun x y ↦ by
    dsimp only [Umat]
    have hdiv : (2 * (0 : ℝ) + Real.pi / 2) / 2 = Real.pi / 4 := by ring
    rw [rotY_apply, hdiv, hcos_pi4, hsin_pi4]
    cases x 0 <;> cases y 0 <;> rfl
  have hU0v : applyUnitary (U 0) ψ₀.1 =
      WithLp.toLp 2 (fun _ : QubitIndex 1 ↦ (c0 : ℂ)) := by
    ext x
    change (Umat 0 *ᵥ v0.ofLp) x = (c0 : ℂ)
    rw [Matrix.mulVec, dotProduct, sum_qubitIndex_one]
    simp only [v0, ↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, add_zero]
    exact (hUmat0 x (fun _ ↦ false)).trans (by cases x 0 <;> rfl)
  have hV0v : applyUnitary V ψ₀.1 = v0 := by
    ext x; change ((1 : QubitMatrix 1) *ᵥ v0.ofLp) x = v0.ofLp x; simp
  have hρ0_dm := Cslib.Quantum.isDensityMatrix_pureState
    (by rw [norm_applyUnitary]; exact hv0 : ‖applyUnitary (U 0) ψ₀.1‖ = 1)
  have hσ_dm := Cslib.Quantum.isDensityMatrix_pureState
    (by rw [norm_applyUnitary]; exact hv0 : ‖applyUnitary V ψ₀.1‖ = 1)
  have hdiff_entry : ∀ x y : QubitIndex 1,
      (Cslib.Quantum.pureState (applyUnitary (U 0) ψ₀.1) -
        Cslib.Quantum.pureState (applyUnitary V ψ₀.1)) x y =
      if x 0 = false ∧ y 0 = false then -(1 / 2 : ℂ) else (1 / 2 : ℂ) := by
    intro x y
    rw [hU0v, hV0v, Matrix.sub_apply, Cslib.Quantum.pureState_apply, Cslib.Quantum.pureState_apply]
    have hcc : (c0 : ℂ) * star (c0 : ℂ) = (1 / 2 : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, hc0_sq]
      push_cast; rfl
    cases hx : x 0 <;> cases hy : y 0 <;>
      simp only [v0, hx, hy, ↓reduceIte, Bool.true_eq_false, and_self, and_false, false_and,
        star_zero, mul_zero, sub_zero, star_one, mul_one, hcc]
    norm_num
  have hW0_eq : kLocalW1Dist 1 (Cslib.Quantum.pureState (applyUnitary (U 0) ψ₀.1))
      (Cslib.Quantum.pureState (applyUnitary V ψ₀.1)) = c0 := by
    rw [kLocalW1Dist_eq_quantumW1Dist_of_le le_rfl hρ0_dm hσ_dm,
      quantumW1Dist_one_qubit_pure (by rw [norm_applyUnitary]; exact hv0)
        (by rw [norm_applyUnitary]; exact hv0),
      pureFidelity_eq_norm_inner_sq, hU0v, hV0v]
    have hi : @inner ℂ _ _ (WithLp.toLp 2 fun _ : QubitIndex 1 ↦ (c0 : ℂ)) v0 = (c0 : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_qubitIndex_one]
      simp [v0]
    rw [hi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hc0_sq]
    have h1 : (1 : ℝ) - 1 / 2 = c0 ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hc0_pos.le]
  have hqwc_pos : 0 < qwcCost (U 0) V := by
    refine lt_of_le_of_ne (qwcCost_nonneg (U 0) V) (Ne.symm fun h0 ↦ ?_)
    obtain ⟨c, -, hUV⟩ := (qwcCost_eq_zero_iff (U 0) V).mp h0
    have h10 := congrFun (congrFun hUV (fun _ ↦ true)) (fun _ ↦ false)
    dsimp only [U, V] at h10
    simp only [OneMemClass.coe_one, Matrix.smul_apply, Matrix.one_apply, hUmat0, smul_eq_mul] at h10
    have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := by decide
    simp only [hne, ↓reduceIte, mul_zero] at h10
    have : c0 = 0 := Complex.ofReal_eq_zero.mp h10
    linarith
  have hHW_herm : witnessHW.IsHermitian := by
    ext x y
    rw [Matrix.conjTranspose_apply]
    cases hx : x 0 <;> cases hy : y 0 <;> simp [witnessHW, hx, hy]
  have hHW_k : IsKLocalObservable 1 witnessHW := isKLocalObservable_of_le le_rfl hHW_herm
  have hHW_tr : witnessHW.trace = 0 := by
    rw [Matrix.trace, sum_qubitIndex_one, Matrix.diag_apply, Matrix.diag_apply]
    simp [witnessHW]
  have hHW_lip : quantumLipschitzNorm witnessHW ≤ 1 := by
    rw [quantumLipschitzNorm_le_iff witnessHW zero_le_one]
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hle := qubitLipschitz_le (0 : Fin 1) witnessHW (K := 0) Matrix.isHermitian_zero
    have hten : tensorIdentityQubit (0 : Fin 1)
        (0 : Matrix ({j : Fin 1 // j ≠ 0} → Bool) _ ℂ) = 0 := by
      ext x y; simp [tensorIdentityQubit_apply]
    rw [hten, sub_zero] at hle
    have hop : ‖witnessHW‖ ≤ 1 / 2 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      change ‖witnessHW.toEuclideanLin v‖ ≤ 1 / 2 * ‖v‖
      have hsq : ‖witnessHW.toEuclideanLin v‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        change ∑ x : QubitIndex 1, ‖(witnessHW *ᵥ v.ofLp) x‖ ^ 2 ≤
          (1 / 2 : ℝ) ^ 2 * ∑ x : QubitIndex 1, ‖v.ofLp x‖ ^ 2
        rw [sum_qubitIndex_one, sum_qubitIndex_one]
        let v0c := v.ofLp (fun _ ↦ false)
        let v1c := v.ofLp (fun _ ↦ true)
        have h0v : (witnessHW *ᵥ v.ofLp) (fun _ ↦ false) =
            ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) * (v1c - v0c) := by
          rw [Matrix.mulVec, dotProduct, sum_qubitIndex_one]
          simp [witnessHW, v0c, v1c]; ring
        have h1v : (witnessHW *ᵥ v.ofLp) (fun _ ↦ true) =
            ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) * (v0c + v1c) := by
          rw [Matrix.mulVec, dotProduct, sum_qubitIndex_one]
          simp [witnessHW, v0c, v1c]; ring
        rw [h0v, h1v, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          mul_pow, mul_pow, ← mul_add]
        have hpar : ‖v1c - v0c‖ ^ 2 + ‖v0c + v1c‖ ^ 2 = 2 * (‖v0c‖ ^ 2 + ‖v1c‖ ^ 2) := by
          have h1 := parallelogram_law_with_norm (𝕜 := ℂ) v1c v0c
          rw [add_comm v1c v0c] at h1
          nlinarith
        rw [hpar]
        have hcoeff : (1 / (2 * Real.sqrt 2)) ^ 2 * 2 = (1 / 2 : ℝ) ^ 2 := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          ring
        nlinarith [sq_nonneg ‖v0c‖, sq_nonneg ‖v1c‖]
      nlinarith [norm_nonneg (witnessHW.toEuclideanLin v), norm_nonneg v]
    linarith
  have hHW_opt : kLocalW1Dist 1 (Cslib.Quantum.pureState (applyUnitary (U 0) ψ₀.1))
      (Cslib.Quantum.pureState (applyUnitary V ψ₀.1)) =
      (witnessHW * (Cslib.Quantum.pureState (applyUnitary (U 0) ψ₀.1) -
        Cslib.Quantum.pureState (applyUnitary V ψ₀.1))).trace.re := by
    rw [hW0_eq, Matrix.trace, sum_qubitIndex_one, Matrix.diag_apply, Matrix.diag_apply,
      Complex.add_re, Matrix.mul_apply, Matrix.mul_apply, sum_qubitIndex_one, sum_qubitIndex_one]
    simp only [hdiff_entry, witnessHW, ↓reduceIte, Bool.true_eq_false, and_self, and_false,
      false_and]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im]
    dsimp only [c0]
    ring
  have hHW_uniq : ∀ H : QubitMatrix 1,
      IsKLocalObservable 1 H → H.trace = 0 → quantumLipschitzNorm H ≤ 1 →
      (H * (Cslib.Quantum.pureState (applyUnitary (U 0) ψ₀.1) -
        Cslib.Quantum.pureState (applyUnitary V ψ₀.1))).trace.re =
      kLocalW1Dist 1 (Cslib.Quantum.pureState (applyUnitary (U 0) ψ₀.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ₀.1)) → H = witnessHW :=
    fun H hHk hHtr hHlip hHval ↦
      witnessHW_unique hdiff_entry hHk hHtr hHlip (by rw [hHval, hW0_eq])
  have hderiv_W := hasDerivAt_kLocalW1Dist_of_unique 1
    (fun s ↦ Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_applyUnitary]; exact hv0))
    hσ_dm (hU_deriv.pureState_applyUnitary ψ₀.1) hHW_k hHW_tr hHW_lip hHW_opt hHW_uniq
  have htrace_val :
      ((U' * Cslib.Quantum.pureState ψ₀.1 * (U 0 : QubitMatrix 1)ᴴ +
        (U 0 : QubitMatrix 1) * Cslib.Quantum.pureState ψ₀.1 * U'ᴴ) * witnessHW).trace.re = c0 := by
    let R : QubitMatrix 1 := fun x y ↦
      if x 0 = false ∧ y 0 = false then (-1 : ℂ) else
        if x 0 = true ∧ y 0 = true then 1 else 0
    have hρ' : U' * Cslib.Quantum.pureState ψ₀.1 * (U 0 : QubitMatrix 1)ᴴ +
        (U 0 : QubitMatrix 1) * Cslib.Quantum.pureState ψ₀.1 * U'ᴴ = R := by
      ext x y
      rw [Matrix.add_apply]
      simp only [Matrix.mul_apply, sum_qubitIndex_one, Matrix.conjTranspose_apply,
        Cslib.Quantum.pureState_apply, ψ₀, v0]
      have hcc : (c0 : ℂ) * (c0 : ℂ) = (1 / 2 : ℂ) := by
        rw [← sq, ← Complex.ofReal_pow, hc0_sq]; push_cast; rfl
      dsimp only [U, U', R]
      simp only [hUmat0]
      cases hx : x 0 <;> cases hy : y 0 <;>
        simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, and_self, and_false,
          false_and, star_zero, mul_zero, zero_mul, add_zero, star_one, mul_one,
          Complex.star_def, Complex.conj_ofReal, map_neg]
      · linear_combination -2 * hcc
      · ring
      · ring
      · linear_combination 2 * hcc
    rw [hρ', Matrix.trace, sum_qubitIndex_one, Matrix.diag_apply, Matrix.diag_apply,
      Complex.add_re, Matrix.mul_apply, Matrix.mul_apply, sum_qubitIndex_one, sum_qubitIndex_one]
    simp only [R, witnessHW, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, and_self,
      and_false, false_and, zero_mul, add_zero, zero_add]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    dsimp only [c0]
    ring
  rw [htrace_val] at hderiv_W
  have hderiv_emp := hasDerivAt_empiricalQwcCost 1 U V {ψ₀} 0 (fun _ ↦ c0)
    (fun ψ hψ ↦ by rw [Finset.mem_singleton.mp hψ]; exact hderiv_W)
  have hval_emp : (({ψ₀} : Finset (sphere (0 : QubitSpace 1) 1)).card : ℝ)⁻¹ *
      ∑ ψ ∈ ({ψ₀} : Finset (sphere (0 : QubitSpace 1) 1)),
        2 * kLocalW1Dist 1 (Cslib.Quantum.pureState (applyUnitary (U 0) ψ.1))
          (Cslib.Quantum.pureState (applyUnitary V ψ.1)) * c0 = 1 := by
    simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton, hW0_eq]
    nlinarith
  rw [hval_emp] at hderiv_emp
  exact ⟨U, U', V, ψ₀, witnessHW, hU_deriv, hW0_eq ▸ hc0_pos, hqwc_pos,
    hHW_k, hHW_tr, hHW_lip, hHW_opt, hHW_uniq, hderiv_W, hderiv_emp⟩

end Papers.arxiv_2409_05849
