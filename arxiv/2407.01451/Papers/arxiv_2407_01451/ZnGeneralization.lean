module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v3), https://arxiv.org/abs/2407.01451v3, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.ToricCode
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring

/-!
# Cost Functions and $\mathbb{Z}_N$ Quantum Double RBM Generalization

Formalization of Sections 7 and 8 (Equations (21)–(26), Figure 8) of Penghua Chen, Bowen Yan,
and Shawn X. Cui, *Representing arbitrary ground states of the toric code by a restricted
Boltzmann machine* (`arXiv:2407.01451v3`):
- Equations (21)–(22): `stabilizerCost`, `arbitraryGroundStateCost` and zero-cost theorems.
- Equations (23)–(25), Figure 8: `ZnConfig`, `znFaceFluxSum`, `znFaceProjector`,
  `znHiddenQuditSum`, `znRbmWave`, `znRbmState`, `znVertexGauge`, `znVertexOp`,
  `znBiasedRbmWave`, `znBiasedRbmState`, and closed-torus fluxon neutrality.
- Equation (26): `znRootOfUnity`, `znShiftMatrix`, `znClockMatrix`, `znEdgeXOp`, `znEdgeZOp`,
  `znVisibleCoupledRbmState`, `znDualHorizStringXOp`, `znPrimalHorizStringZOp`.
-/

namespace Papers.arxiv_2407_01451
open QuantumInformation
open scoped BigOperators
public section

section CostFunctions
variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
/-- Stabilizer consistency cost function over subset $\mathcal{S}$ (Equation (21)). -/
noncomputable def stabilizerCost (Ψ : SpinConfig Lx Ly → ℂ)
    (Sset : Finset (SpinConfig Lx Ly)) : ℝ :=
  ∑ S ∈ Sset, ((∑ v : Fin Lx × Fin Ly, ‖Ψ S - Ψ (vertexFlip v S)‖) +
    (∑ f : Fin Lx × Fin Ly, ‖Ψ S - (faceFlux f S : ℂ) * Ψ S‖))
lemma stabilizerCost_def (Ψ : SpinConfig Lx Ly → ℂ) (Sset : Finset (SpinConfig Lx Ly)) :
    stabilizerCost Ψ Sset = ∑ S ∈ Sset, ((∑ v : Fin Lx × Fin Ly, ‖Ψ S - Ψ (vertexFlip v S)‖) +
      (∑ f : Fin Lx × Fin Ly, ‖Ψ S - (faceFlux f S : ℂ) * Ψ S‖)) := by unfold stabilizerCost; rfl
/-- Total training cost for target ground state $\Phi_{\mathrm{target}}$ (Equation (22)). -/
noncomputable def arbitraryGroundStateCost (Ψ Φtarget : SpinConfig Lx Ly → ℂ)
    (Sset Sprime : Finset (SpinConfig Lx Ly)) (lam : ℝ) : ℝ :=
  stabilizerCost Ψ Sset + lam * ∑ S ∈ Sprime, ‖Ψ S - Φtarget S‖
lemma arbitraryGroundStateCost_def (Ψ Φtarget : SpinConfig Lx Ly → ℂ)
    (Sset Sprime : Finset (SpinConfig Lx Ly)) (lam : ℝ) : arbitraryGroundStateCost Ψ Φtarget
      Sset Sprime lam = stabilizerCost Ψ Sset + lam * ∑ S ∈ Sprime, ‖Ψ S - Φtarget S‖ := by
  unfold arbitraryGroundStateCost; rfl
/-- The stabilizer cost function is nonnegative. -/
theorem stabilizerCost_nonneg (Ψ : SpinConfig Lx Ly → ℂ) (Sset : Finset (SpinConfig Lx Ly)) :
    0 ≤ stabilizerCost Ψ Sset := Finset.sum_nonneg fun _ _ ↦ add_nonneg
  (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
/-- For $\lambda \ge 0$, `arbitraryGroundStateCost` is nonnegative. -/
theorem arbitraryGroundStateCost_nonneg (Ψ Φtarget : SpinConfig Lx Ly → ℂ)
    (Sset Sprime : Finset (SpinConfig Lx Ly)) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ arbitraryGroundStateCost Ψ Φtarget Sset Sprime lam := add_nonneg
  (stabilizerCost_nonneg Ψ Sset) (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
/-- Any exact toric code ground state has zero stabilizer cost on every subset. -/
theorem stabilizerCost_eq_zero_of_isToricGroundState {ψ : QubitSpace (numQubits Lx Ly)}
    (hψ : IsToricGroundState Lx Ly ψ) (Sset : Finset (SpinConfig Lx Ly)) :
    stabilizerCost (fun S ↦ ψ.ofLp S) Sset = 0 := by
  rcases (isToricGroundState_iff Lx Ly).mp hψ with ⟨hv, hf⟩; unfold stabilizerCost
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  rw [Finset.sum_eq_zero (fun v _ ↦ by
      have h := congr_arg (fun φ : QubitSpace (numQubits Lx Ly) ↦ φ.ofLp S) (hv v)
      simp only [vertexOp_apply] at h; simp [h]), Finset.sum_eq_zero (fun f _ ↦ by
      have h := congr_arg (fun φ : QubitSpace (numQubits Lx Ly) ↦ φ.ofLp S) (hf f)
      simp only [faceOp_apply, faceFluxC_def] at h; simp [h]), add_zero]
/-- A ground state matching $\Phi_{\mathrm{target}}$ on $\mathcal{S}'$ has zero training cost. -/
theorem arbitraryGroundStateCost_eq_zero {ψ : QubitSpace (numQubits Lx Ly)}
    (hψ : IsToricGroundState Lx Ly ψ) {Φtarget : SpinConfig Lx Ly → ℂ}
    (Sset Sprime : Finset (SpinConfig Lx Ly)) (lam : ℝ)
    (hmatch : ∀ S ∈ Sprime, ψ.ofLp S = Φtarget S) :
    arbitraryGroundStateCost (fun S ↦ ψ.ofLp S) Φtarget Sset Sprime lam = 0 := by
  unfold arbitraryGroundStateCost; rw [stabilizerCost_eq_zero_of_isToricGroundState hψ Sset,
    zero_add, Finset.sum_eq_zero fun S hS ↦ by simp [hmatch S hS], mul_zero]
end CostFunctions

section ZnQuantumDouble
/-- Classical $\mathbb{Z}_N$-valued qudit configuration $v : E \to \mathbb{Z}_N$. -/
abbrev ZnConfig (Lx Ly N : ℕ) : Type := Fin (numQubits Lx Ly) → ZMod N
/-- Counterclockwise $\mathbb{Z}_N$ face flux sum around $f$ (Figure 8, Equations (23)–(24)). -/
def znFaceFluxSum {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (f : Fin Lx × Fin Ly) (v : ZnConfig Lx Ly N) : ZMod N :=
  v (edgeEquiv Lx Ly (faceEdge2 f)) + v (edgeEquiv Lx Ly (faceEdge1 f)) -
    v (edgeEquiv Lx Ly (faceEdge4 f)) - v (edgeEquiv Lx Ly (faceEdge3 f))
lemma znFaceFluxSum_def {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (f : Fin Lx × Fin Ly)
    (v : ZnConfig Lx Ly N) : znFaceFluxSum f v = v (edgeEquiv Lx Ly (faceEdge2 f)) + v
      (edgeEquiv Lx Ly (faceEdge1 f)) - v (edgeEquiv Lx Ly (faceEdge4 f)) -
      v (edgeEquiv Lx Ly (faceEdge3 f)) := by unfold znFaceFluxSum; rfl
@[simp] lemma znFaceFluxSum_zero {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (f : Fin Lx × Fin Ly) :
    znFaceFluxSum f (0 : ZnConfig Lx Ly N) = 0 := by simp [znFaceFluxSum]
/-- Global torus flux neutrality (Section 8): $\sum_{f \in F} \Phi_f(v) = 0$. -/
theorem sum_znFaceFluxSum_eq_zero {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (v : ZnConfig Lx Ly N) : ∑ f : Fin Lx × Fin Ly, znFaceFluxSum f v = 0 := by
  rw [Fintype.sum_prod_type]; simp only [znFaceFluxSum, faceEdge1_def, faceEdge2_def, faceEdge3_def,
    faceEdge4_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [show (∑ x : Fin Lx, ∑ y : Fin Ly, v (edgeEquiv Lx Ly (vertEdge (x + 1) y))) =
      ∑ x : Fin Lx, ∑ y : Fin Ly, v (edgeEquiv Lx Ly (vertEdge x y)) by
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Fintype.sum_equiv (Equiv.addRight (1 : Fin Lx)) _ _
        fun _ ↦ rfl,
    show (∑ x : Fin Lx, ∑ y : Fin Ly, v (edgeEquiv Lx Ly (horizEdge x (y + 1)))) =
      ∑ x : Fin Lx, ∑ y : Fin Ly, v (edgeEquiv Lx Ly (horizEdge x y)) from Finset.sum_congr rfl
        fun x _ ↦ Fintype.sum_equiv (Equiv.addRight (1 : Fin Ly)) _ _ fun _ ↦ rfl]; ring
/-- Face projector $B_f$ onto `znFaceFluxSum f v = 0` (Figure 8, Equations (23)–(24)). -/
def znFaceProjector (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (f : Fin Lx × Fin Ly) :
    EuclideanSpace ℂ (ZnConfig Lx Ly N) →ₗ[ℂ] EuclideanSpace ℂ (ZnConfig Lx Ly N) where
  toFun ψ := WithLp.toLp 2 (fun v ↦ if znFaceFluxSum f v = 0 then ψ.ofLp v else 0)
  map_add' _ _ := by ext v; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext v; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
@[simp] lemma znFaceProjector_apply (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (f : Fin Lx × Fin Ly)
    (ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N)) (v : ZnConfig Lx Ly N) : (znFaceProjector Lx Ly N f
      ψ).ofLp v = if znFaceFluxSum f v = 0 then ψ.ofLp v else 0 := by unfold znFaceProjector; rfl
/-- Action of $B_f$ on $|v\rangle$ (Equation (24)). -/
theorem znFaceProjector_ket (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (f : Fin Lx × Fin Ly)
    (v : ZnConfig Lx Ly N) : znFaceProjector Lx Ly N f (EuclideanSpace.single v (1 : ℂ)) =
      if znFaceFluxSum f v = 0 then EuclideanSpace.single v 1 else 0 := by
  ext w; simp only [znFaceProjector_apply]
  by_cases hw : w = v <;> by_cases hv : znFaceFluxSum f v = 0 <;> simp [hw, hv]
/-- Every $\mathbb{Z}_N$ face projector is idempotent: $B_f^2 = B_f$. -/
theorem znFaceProjector_idem (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (f : Fin Lx × Fin Ly) :
    znFaceProjector Lx Ly N f ∘ₗ znFaceProjector Lx Ly N f = znFaceProjector Lx Ly N f := by
  ext ψ v; simp only [LinearMap.coe_comp, Function.comp_apply, znFaceProjector_apply]
  split_ifs <;> simp
/-- All $\mathbb{Z}_N$ face projectors mutually commute: $B_{f_1} B_{f_2} = B_{f_2} B_{f_1}$. -/
theorem znFaceProjector_comm (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (f₁ f₂ : Fin Lx × Fin Ly) :
    znFaceProjector Lx Ly N f₁ ∘ₗ znFaceProjector Lx Ly N f₂ =
      znFaceProjector Lx Ly N f₂ ∘ₗ znFaceProjector Lx Ly N f₁ := by
  ext ψ v; simp only [LinearMap.coe_comp, Function.comp_apply, znFaceProjector_apply]
  split_ifs <;> rfl

/-- Hidden $N$-dimensional qudit trace-out factor (Equation (25)). -/
noncomputable def znHiddenQuditSum (N : ℕ) (x : ZMod N) : ℂ :=
  ∑ u : Fin N, Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (x.val : ℂ) / N)
lemma znHiddenQuditSum_def (N : ℕ) (x : ZMod N) : znHiddenQuditSum N x = ∑ u : Fin N,
    Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (x.val : ℂ) / N) := by
  unfold znHiddenQuditSum; rfl
private lemma exp_phase_ne_one_of_ne_zero {N : ℕ} [NeZero N] {x : ZMod N} (hx : x ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / N) ≠ 1 := by
  intro hexp; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdiv : (x.val : ℂ) / N = k := mul_left_cancel₀ hpi <| by
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((x.val : ℂ) / N) =
      2 * Real.pi * Complex.I * (x.val : ℂ) / N by ring, hk]; ring
  have hint : (x.val : ℤ) = k * N := by exact_mod_cast (div_eq_iff hN).mp hdiv
  have h0 : (0 : ℤ) < x.val :=
    Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hx ((ZMod.val_eq_zero x).mp h))
  by_cases hk0 : k ≤ 0 <;> nlinarith [show (x.val : ℤ) < N from by exact_mod_cast ZMod.val_lt x,
    show (0 : ℤ) < N from by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)]
/-- Geometric series form of `znHiddenQuditSum` for $x \neq 0 \pmod N$ (Equation (25)). -/
theorem znHiddenQuditSum_eq_geom {N : ℕ} [NeZero N] {x : ZMod N} (hx : x ≠ 0) :
    znHiddenQuditSum N x = (1 - Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ))) /
      (1 - Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / N)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hgeom : znHiddenQuditSum N x = ∑ u ∈ Finset.range N,
      (Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / N)) ^ u := by
    unfold znHiddenQuditSum; rw [Fin.sum_univ_eq_sum_range
      (fun u : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (x.val : ℂ) / N))]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hgeom, geom_sum_eq (exp_phase_ne_one_of_ne_zero hx) N, ← Complex.exp_nat_mul,
    show (N : ℂ) * (2 * Real.pi * Complex.I * (x.val : ℂ) / N) =
      2 * Real.pi * Complex.I * (x.val : ℂ) by field_simp [hN], ← neg_div_neg_eq]; ring
/-- **Hidden $\mathbb{Z}_N$ Qudit Trace-Out Identity (Equation (25))**. -/
theorem znHiddenQuditSum_eq (N : ℕ) [NeZero N] (x : ZMod N) :
    znHiddenQuditSum N x = if x = 0 then (N : ℂ) else 0 := by
  split_ifs with hx
  · subst hx; simp [znHiddenQuditSum]
  · rw [znHiddenQuditSum_eq_geom hx, mul_comm (2 * Real.pi * Complex.I),
      show (x.val : ℂ) = ((x.val : ℕ) : ℂ) from rfl, Complex.exp_nat_mul,
      Complex.exp_two_pi_mul_I, one_pow, sub_self, zero_div]

/-- Face-only $\mathbb{Z}_N$ RBM wave function with isotropic weights $(0, 2\pi i / N)$. -/
noncomputable def znRbmWave (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (v : ZnConfig Lx Ly N) : ℂ :=
  ∏ f : Fin Lx × Fin Ly, znHiddenQuditSum N (znFaceFluxSum f v)
lemma znRbmWave_def (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (v : ZnConfig Lx Ly N) : znRbmWave Lx Ly
    N v = ∏ f : Fin Lx × Fin Ly, znHiddenQuditSum N (znFaceFluxSum f v) := by unfold znRbmWave; rfl
/-- Closed-form support characterization of `znRbmWave`. -/
theorem znRbmWave_eq_ite (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]
    (v : ZnConfig Lx Ly N) : znRbmWave Lx Ly N v =
      if ∀ f : Fin Lx × Fin Ly, znFaceFluxSum f v = 0 then (N : ℂ) ^ (Lx * Ly) else 0 := by
  unfold znRbmWave; split_ifs with hflux
  · simp [znHiddenQuditSum_eq, hflux]
  · push Not at hflux; rcases hflux with ⟨f₀, hf₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ f₀) (by simp [znHiddenQuditSum_eq, hf₀])
/-- Quantum state $|\Psi_{\mathbb{Z}_N}\rangle$ of the $\mathbb{Z}_N$ face-only RBM. -/
noncomputable def znRbmState (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] :
    EuclideanSpace ℂ (ZnConfig Lx Ly N) := WithLp.toLp 2 (znRbmWave Lx Ly N)
@[simp] lemma znRbmState_apply (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (v : ZnConfig Lx Ly N) :
    (znRbmState Lx Ly N).ofLp v = znRbmWave Lx Ly N v := by unfold znRbmState; rfl
private lemma znRbmState_zero_ne_zero (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N] :
    (znRbmState Lx Ly N).ofLp 0 ≠ 0 := by
  simp only [znRbmState_apply, znRbmWave_eq_ite, znFaceFluxSum_zero, forall_const, ↓reduceIte]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
/-- The $\mathbb{Z}_N$ RBM state is nonzero. -/
theorem znRbmState_ne_zero (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N] :
    znRbmState Lx Ly N ≠ 0 := fun h ↦ znRbmState_zero_ne_zero Lx Ly N (by rw [h]; rfl)
/-- Every face projector leaves `znRbmState` invariant. -/
theorem znFaceProjector_znRbmState (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]
    (f : Fin Lx × Fin Ly) :
    znFaceProjector Lx Ly N f (znRbmState Lx Ly N) = znRbmState Lx Ly N := by
  ext v; by_cases hf : znFaceFluxSum f v = 0
  · simp [znFaceProjector_apply, hf]
  · simp only [znFaceProjector_apply, znRbmState_apply, znRbmWave_eq_ite, hf, ↓reduceIte]
    symm; exact ite_eq_right_iff.mpr fun hall ↦ False.elim (hf (hall f))

/-- Vertex gauge $A_v^g$: adds $+g$ on incoming edges and $-g$ on outgoing edges. -/
def znVertexGauge {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (v : Fin Lx × Fin Ly) (g : ZMod N) (w : ZnConfig Lx Ly N) : ZnConfig Lx Ly N :=
  fun i ↦ let e := (edgeEquiv Lx Ly).symm i
    w i + (if e = vertexEdge2 v then g else 0) + (if e = vertexEdge3 v then g else 0) -
      (if e = vertexEdge1 v then g else 0) - (if e = vertexEdge4 v then g else 0)
lemma znVertexGauge_apply {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (v : Fin Lx × Fin Ly) (g : ZMod N)
    (w : ZnConfig Lx Ly N) (i : Fin (numQubits Lx Ly)) : znVertexGauge v g w i =
      let e := (edgeEquiv Lx Ly).symm i; w i + (if e = vertexEdge2 v then g else 0) +
        (if e = vertexEdge3 v then g else 0) - (if e = vertexEdge1 v then g else 0) -
        (if e = vertexEdge4 v then g else 0) := by unfold znVertexGauge; rfl
/-- Every $\mathbb{Z}_N$ vertex gauge transformation preserves every face flux sum. -/
theorem znFaceFluxSum_znVertexGauge {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (v f : Fin Lx × Fin Ly) (g : ZMod N) (w : ZnConfig Lx Ly N) :
    znFaceFluxSum f (znVertexGauge v g w) = znFaceFluxSum f w := by
  simp only [znFaceFluxSum, znVertexGauge, Equiv.symm_apply_apply, faceEdge1_def, faceEdge2_def,
    faceEdge3_def, faceEdge4_def, vertexEdge1_def, vertexEdge2_def, vertexEdge3_def,
    vertexEdge4_def, horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, eq_sub_iff_add_eq]; ring
/-- The $\mathbb{Z}_N$ RBM wave function is invariant under every vertex gauge transformation. -/
theorem znRbmWave_znVertexGauge (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (v : Fin Lx × Fin Ly) (g : ZMod N) (w : ZnConfig Lx Ly N) :
    znRbmWave Lx Ly N (znVertexGauge v g w) = znRbmWave Lx Ly N w := by
  unfold znRbmWave; exact Finset.prod_congr rfl fun f _ ↦ by rw [znFaceFluxSum_znVertexGauge]
/-- Linear vertex gauge operator $A_v^g$ on `EuclideanSpace ℂ (ZnConfig Lx Ly N)`. -/
def znVertexOp (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (v : Fin Lx × Fin Ly) (g : ZMod N) :
    EuclideanSpace ℂ (ZnConfig Lx Ly N) →ₗ[ℂ] EuclideanSpace ℂ (ZnConfig Lx Ly N) where
  toFun ψ := WithLp.toLp 2 (fun w ↦ ψ.ofLp (znVertexGauge v g w))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] lemma znVertexOp_apply (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (v : Fin Lx × Fin Ly)
    (g : ZMod N) (ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N)) (w : ZnConfig Lx Ly N) :
    (znVertexOp Lx Ly N v g ψ).ofLp w = ψ.ofLp (znVertexGauge v g w) := by unfold znVertexOp; rfl
/-- `znRbmState` is invariant under every vertex gauge operator $A_v^g$ (Section 8). -/
theorem znVertexOp_znRbmState (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (v : Fin Lx × Fin Ly)
    (g : ZMod N) : znVertexOp Lx Ly N v g (znRbmState Lx Ly N) = znRbmState Lx Ly N := by
  ext w; exact znRbmWave_znVertexGauge Lx Ly N v g w

/-- Biased $\mathbb{Z}_N$ RBM wave function with biases $b : F \to \mathbb{Z}_N$ (Eq. (25)). -/
noncomputable def znBiasedRbmWave (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (b : Fin Lx × Fin Ly → ZMod N) (v : ZnConfig Lx Ly N) : ℂ :=
  ∏ f : Fin Lx × Fin Ly, znHiddenQuditSum N (b f + znFaceFluxSum f v)
lemma znBiasedRbmWave_def (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (b : Fin Lx × Fin Ly → ZMod N)
    (v : ZnConfig Lx Ly N) : znBiasedRbmWave Lx Ly N b v = ∏ f : Fin Lx × Fin Ly,
      znHiddenQuditSum N (b f + znFaceFluxSum f v) := by unfold znBiasedRbmWave; rfl
/-- Closed-form support characterization of `znBiasedRbmWave`. -/
theorem znBiasedRbmWave_eq_ite (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]
    (b : Fin Lx × Fin Ly → ZMod N) (v : ZnConfig Lx Ly N) : znBiasedRbmWave Lx Ly N b v =
      if ∀ f : Fin Lx × Fin Ly, znFaceFluxSum f v = -b f then (N : ℂ) ^ (Lx * Ly) else 0 := by
  unfold znBiasedRbmWave; split_ifs with hflux
  · simp [znHiddenQuditSum_eq, hflux]
  · push Not at hflux; rcases hflux with ⟨f₀, hf₀⟩
    have hne : b f₀ + znFaceFluxSum f₀ v ≠ 0 := fun h ↦ hf₀ (eq_neg_of_add_eq_zero_right h)
    exact Finset.prod_eq_zero (Finset.mem_univ f₀) (by simp [znHiddenQuditSum_eq, hne])
/-- Quantum state $|\Psi_{\mathbb{Z}_N}(b)\rangle$ creating magnetic fluxons $-b$ (Section 8). -/
noncomputable def znBiasedRbmState (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (b : Fin Lx × Fin Ly → ZMod N) : EuclideanSpace ℂ (ZnConfig Lx Ly N) :=
  WithLp.toLp 2 (znBiasedRbmWave Lx Ly N b)
@[simp] lemma znBiasedRbmState_apply (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (b : Fin Lx × Fin Ly → ZMod N) (v : ZnConfig Lx Ly N) : (znBiasedRbmState Lx Ly N b).ofLp v =
      znBiasedRbmWave Lx Ly N b v := by unfold znBiasedRbmState; rfl
/-- Zero face bias recovers `znRbmState`. -/
theorem znBiasedRbmState_zero_eq (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] :
    znBiasedRbmState Lx Ly N 0 = znRbmState Lx Ly N := by ext v; simp [znBiasedRbmWave, znRbmWave]
/-- Any configuration in the support of `znBiasedRbmWave` has face flux $-b_f \pmod N$. -/
theorem znFaceFluxSum_eq_of_znBiasedRbmWave_ne_zero {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero N] {b : Fin Lx × Fin Ly → ZMod N} {v : ZnConfig Lx Ly N}
    (hv : znBiasedRbmWave Lx Ly N b v ≠ 0) : ∀ f : Fin Lx × Fin Ly, znFaceFluxSum f v = -b f := by
  by_contra h; exact hv ((znBiasedRbmWave_eq_ite Lx Ly N b v).trans
    (ite_eq_right_iff.mpr fun hall ↦ (h hall).elim))

private def znPrefixSum {n N : ℕ} (f : Fin n → ZMod N) (i : Fin n) : ZMod N :=
  ∑ j ∈ Finset.range i.val, if h : j < n then f ⟨j, h⟩ else 0
private lemma znPrefixSum_add_one {n N : ℕ} [NeZero n] (f : Fin n → ZMod N)
    (hsum : ∑ i : Fin n, f i = 0) (i : Fin n) : znPrefixSum f (i + 1) - znPrefixSum f i = f i := by
  unfold znPrefixSum; by_cases hi : i.val + 1 < n
  · rw [Fin.val_add, show (1 : Fin n).val = 1 by simp [Nat.mod_eq_of_lt (by omega : 1 < n)],
      Nat.mod_eq_of_lt hi, Finset.sum_range_succ]; simp [i.isLt]
  · have he : i.val + 1 = n := by have := i.isLt; omega
    have hv : (i + 1).val = 0 := by
      cases eq_or_ne n 1 with
      | inl h => subst h; simp [Fin.eq_zero i]
      | inr h => rw [Fin.val_add, show (1 : Fin n).val = 1 by
          simp [Nat.mod_eq_of_lt (by omega : 1 < n)], he, Nat.mod_self]
    have hfull : (∑ j ∈ Finset.range i.val, if h : j < n then f ⟨j, h⟩ else 0) + f i =
        ∑ j : Fin n, f j := by
      rw [show (∑ j : Fin n, f j) = ∑ j : Fin n, (if h : j.val < n then f ⟨j.val, h⟩ else 0)
        from Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt], Fin.sum_univ_eq_sum_range (fun j ↦
        if h : j < n then f ⟨j, h⟩ else 0), show Finset.range n = Finset.range (i.val + 1) by
        rw [he], Finset.sum_range_succ]; simp [i.isLt]
    rw [hv, Finset.range_zero, Finset.sum_empty]; linear_combination -(hfull.trans hsum)

/-- **Global Closed-Manifold Fluxon Constraint**: `znBiasedRbmState b ≠ 0 ↔ ∑ f, b f = 0`. -/
theorem znBiasedRbmState_ne_zero_iff (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]
    (b : Fin Lx × Fin Ly → ZMod N) : znBiasedRbmState Lx Ly N b ≠ 0 ↔
      (∑ f : Fin Lx × Fin Ly, b f) = 0 := by
  constructor
  · intro hne; by_contra hsum
    obtain ⟨v, hv⟩ : ∃ v, znBiasedRbmWave Lx Ly N b v ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (by ext v; simp [hall v])
    have hs := sum_znFaceFluxSum_eq_zero v
    simp_rw [znFaceFluxSum_eq_of_znBiasedRbmWave_ne_zero hv, Finset.sum_neg_distrib,
      neg_eq_zero] at hs; exact hsum hs
  · intro hsum; let colSum : Fin Lx → ZMod N := fun x ↦ ∑ y : Fin Ly, (-b (x, y))
    have hcol : ∑ x : Fin Lx, colSum x = 0 := by simp [colSum, ← Fintype.sum_prod_type', hsum]
    let v : ZnConfig Lx Ly N := fun i ↦ match (edgeEquiv Lx Ly).symm i with
      | Sum.inl (x, y) => znPrefixSum (fun y' ↦ b (x, y') + if y' = 0 then colSum x else 0) y
      | Sum.inr (x, y) => if y = 0 then znPrefixSum colSum x else 0
    have hflux : ∀ f : Fin Lx × Fin Ly, znFaceFluxSum f v = -b f := fun (x, y) ↦ by
      have hx := znPrefixSum_add_one colSum hcol x
      have hy := znPrefixSum_add_one (fun y' ↦ b (x, y') + if y' = 0 then colSum x else 0)
        (by simp [colSum, Finset.sum_add_distrib]) y
      simp only [znFaceFluxSum, faceEdge1_def, faceEdge2_def, faceEdge3_def, faceEdge4_def,
        horizEdge_def, vertEdge_def, v, Equiv.symm_apply_apply]
      by_cases hy0 : y = 0
      · subst hy0; simp only [↓reduceIte] at hy ⊢; linear_combination -hy + hx
      · simp only [hy0, ↓reduceIte, add_zero] at hy ⊢; linear_combination -hy
    intro hz; have hv0 := congr_arg (fun ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N) ↦ ψ.ofLp v) hz
    simp only [znBiasedRbmState_apply, znBiasedRbmWave_eq_ite, hflux, forall_const, ↓reduceIte,
      PiLp.zero_apply] at hv0; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N)) hv0
/-- Every vertex gauge operator $A_v^g$ leaves `znBiasedRbmState` invariant. -/
theorem znVertexOp_znBiasedRbmState (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (b : Fin Lx × Fin Ly → ZMod N) (v : Fin Lx × Fin Ly) (g : ZMod N) :
    znVertexOp Lx Ly N v g (znBiasedRbmState Lx Ly N b) = znBiasedRbmState Lx Ly N b := by
  ext w; simp only [znVertexOp_apply, znBiasedRbmState_apply, znBiasedRbmWave,
    znFaceFluxSum_znVertexGauge]
end ZnQuantumDouble

section GeneralizedClockShift
/-- Principal $N$-th root of unity $\omega = e^{2\pi i / N} \in \mathbb{C}$ (Section 8). -/
noncomputable def znRootOfUnity (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
lemma znRootOfUnity_def (N : ℕ) : znRootOfUnity N =
    Complex.exp (2 * Real.pi * Complex.I / N) := by unfold znRootOfUnity; rfl
/-- $\omega^N = 1$ for every $N \ge 1$. -/
theorem znRootOfUnity_pow_card (N : ℕ) [NeZero N] : (znRootOfUnity N) ^ N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N); unfold znRootOfUnity
  rw [← Complex.exp_nat_mul, show (N : ℂ) * (2 * Real.pi * Complex.I / N) =
    2 * Real.pi * Complex.I by field_simp [hN], Complex.exp_two_pi_mul_I]
/-- $\omega \neq 0$ for every $N \in \mathbb{N}$. -/
theorem znRootOfUnity_ne_zero (N : ℕ) : znRootOfUnity N ≠ 0 := Complex.exp_ne_zero _
/-- Generalized Pauli shift matrix $X \in M_N(\mathbb{C})$ (Equation (26)). -/
def znShiftMatrix (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℂ :=
  fun j k ↦ if k = j + 1 then 1 else 0
@[simp] lemma znShiftMatrix_apply (N : ℕ) [NeZero N] (j k : Fin N) :
    znShiftMatrix N j k = if k = j + 1 then 1 else 0 := by unfold znShiftMatrix; rfl
/-- Generalized Pauli clock matrix $Z \in M_N(\mathbb{C})$ (Equation (26)). -/
noncomputable def znClockMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun j k ↦ if j = k then (znRootOfUnity N) ^ (j : ℕ) else 0
@[simp] lemma znClockMatrix_apply (N : ℕ) (j k : Fin N) : znClockMatrix N j k = if j = k then
    (znRootOfUnity N) ^ (j : ℕ) else 0 := by unfold znClockMatrix; rfl
private lemma ofNat_fin_succ (N : ℕ) [NeZero N] (m : ℕ) :
    Fin.ofNat N (m + 1) = Fin.ofNat N m + 1 := by ext; simp [Fin.val_add, Nat.add_mod]
/-- Explicit entry formula for powers $X^m$. -/
theorem znShiftMatrix_pow (N : ℕ) [NeZero N] (m : ℕ) (j k : Fin N) :
    (znShiftMatrix N ^ m) j k = if k = j + Fin.ofNat N m then 1 else 0 := by
  induction m generalizing j k with
  | zero => simp [Matrix.one_apply, eq_comm]
  | succ m ih => rw [pow_succ, Matrix.mul_apply]; simp only [ih, znShiftMatrix_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ofNat_fin_succ, add_assoc]
/-- $X^N = I_N$ for the generalized shift operator $X$. -/
theorem znShiftMatrix_pow_card (N : ℕ) [NeZero N] : znShiftMatrix N ^ N = 1 := by
  ext j k; rw [znShiftMatrix_pow, show Fin.ofNat N N = 0 by ext; simp, add_zero, Matrix.one_apply]
  simp only [eq_comm]
/-- Explicit entry formula for powers $Z^m$. -/
theorem znClockMatrix_pow (N : ℕ) (m : ℕ) (j k : Fin N) :
    (znClockMatrix N ^ m) j k = if j = k then ((znRootOfUnity N) ^ (j : ℕ)) ^ m else 0 := by
  induction m generalizing j k with
  | zero => rw [pow_zero, Matrix.one_apply]; simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]; simp only [ih, znClockMatrix_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hjk : j = k <;> simp [hjk, pow_succ]
/-- $Z^N = I_N$ for the generalized clock operator $Z$. -/
theorem znClockMatrix_pow_card (N : ℕ) [NeZero N] : znClockMatrix N ^ N = 1 := by
  ext j k; rw [znClockMatrix_pow, ← pow_mul, mul_comm, pow_mul, znRootOfUnity_pow_card, one_pow,
    Matrix.one_apply]
private lemma znRootOfUnity_pow_mod (N : ℕ) [NeZero N] (a : ℕ) :
    (znRootOfUnity N) ^ (a % N) = (znRootOfUnity N) ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, znRootOfUnity_pow_card, one_pow, one_mul]
/-- Weyl clock-shift commutation relation $X Z = \omega \cdot Z X$ (Equation (26)). -/
theorem znShiftMatrix_mul_znClockMatrix (N : ℕ) [NeZero N] :
    znShiftMatrix N * znClockMatrix N = znRootOfUnity N • (znClockMatrix N * znShiftMatrix N) := by
  ext j k; have hiff : ∀ x : Fin N, (k = x + 1) ↔ (x = k - 1) :=
    fun x ↦ ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by rw [h, sub_add_cancel]⟩
  simp only [Matrix.mul_apply, Matrix.smul_apply, znShiftMatrix_apply, znClockMatrix_apply, hiff,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    smul_eq_mul]
  by_cases hjk : k = j + 1
  · subst hjk; simp only [add_sub_cancel_right, ↓reduceIte, mul_one]
    rw [show ((j + 1 : Fin N) : ℕ) = ((j : ℕ) + 1) % N by simp [Fin.val_add, Nat.add_mod],
      znRootOfUnity_pow_mod, pow_succ']
  · simp [show j ≠ k - 1 from fun h ↦ hjk (by rw [h, sub_add_cancel])]
/-- Weyl clock-shift commutation relation $Z X = \omega^{-1} \cdot X Z$. -/
theorem znClockMatrix_mul_znShiftMatrix (N : ℕ) [NeZero N] : znClockMatrix N * znShiftMatrix N =
    (znRootOfUnity N)⁻¹ • (znShiftMatrix N * znClockMatrix N) := by
  rw [znShiftMatrix_mul_znClockMatrix, smul_smul, inv_mul_cancel₀ (znRootOfUnity_ne_zero N),
    one_smul]

/-- Single-edge generalized shift action $v_e \mapsto v_e + 1 \pmod N$ (Section 8). -/
def znShiftEdge {Lx Ly N : ℕ} (e : TorusEdge Lx Ly) (v : ZnConfig Lx Ly N) : ZnConfig Lx Ly N :=
  Function.update v (edgeEquiv Lx Ly e) (v (edgeEquiv Lx Ly e) + 1)
private lemma znShiftEdge_apply {Lx Ly N : ℕ} (e : TorusEdge Lx Ly) (v : ZnConfig Lx Ly N)
    (e' : TorusEdge Lx Ly) : znShiftEdge e v (edgeEquiv Lx Ly e') =
      v (edgeEquiv Lx Ly e') + if e' = e then 1 else 0 := by
  by_cases h : e' = e <;> simp [znShiftEdge, Function.update_of_ne, h]
private lemma fin_add_nat_ne_self {n : ℕ} [NeZero n] (x : Fin n) {k : ℕ} (h1 : 1 ≤ k)
    (hlt : k < n) : x ≠ x + Fin.ofNat n k := fun h ↦ by
  have hv := congr_arg Fin.val (add_left_cancel (h.symm.trans (add_zero x).symm))
  simp [Nat.mod_eq_of_lt hlt] at hv; omega
/-- Applying $X_e$ on a horizontal edge creates $\pm 1 \pmod N$ fluxons on adjacent faces. -/
theorem znFaceFluxSum_znShiftEdge_horiz {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (hLy : 2 ≤ Ly) (x : Fin Lx) (y : Fin Ly) (v : ZnConfig Lx Ly N) :
    znFaceFluxSum (x, y) (znShiftEdge (horizEdge x y) v) = znFaceFluxSum (x, y) v + 1 ∧
      znFaceFluxSum (x, y - 1) (znShiftEdge (horizEdge x y) v) =
        znFaceFluxSum (x, y - 1) v - 1 := by
  have hy : y + 1 ≠ y := (fin_add_nat_ne_self y le_rfl hLy).symm.trans_eq (by simp)
  have hy' : y - 1 ≠ y := fun h ↦ hy (sub_eq_iff_eq_add.mp h).symm
  constructor <;> simp only [znFaceFluxSum, znShiftEdge_apply, faceEdge1_def, faceEdge2_def,
    faceEdge3_def, faceEdge4_def, horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inl.injEq,
    Prod.mk.injEq, true_and, sub_add_cancel, ↓reduceIte, hy, hy'] <;> ring

/-- Single-edge generalized Pauli shift operator $X_e$ (Section 8, Equation (26)). -/
def znEdgeXOp (Lx Ly N : ℕ) (e : TorusEdge Lx Ly) :
    EuclideanSpace ℂ (ZnConfig Lx Ly N) →ₗ[ℂ] EuclideanSpace ℂ (ZnConfig Lx Ly N) where
  toFun ψ := WithLp.toLp 2 (fun v ↦ ψ.ofLp (znShiftEdge e v))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] lemma znEdgeXOp_apply (Lx Ly N : ℕ) (e : TorusEdge Lx Ly)
    (ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N)) (v : ZnConfig Lx Ly N) :
    (znEdgeXOp Lx Ly N e ψ).ofLp v = ψ.ofLp (znShiftEdge e v) := by unfold znEdgeXOp; rfl
private lemma znShiftEdge_iterate {Lx Ly N : ℕ} (e : TorusEdge Lx Ly) (k : ℕ)
    (v : ZnConfig Lx Ly N) : (znShiftEdge e)^[k] v =
      Function.update v (edgeEquiv Lx Ly e) (v (edgeEquiv Lx Ly e) + (k : ZMod N)) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, znShiftEdge]; ext i; simp only [Function.update_apply]
    split_ifs with h <;> [subst h; rfl]; push_cast; ring
/-- Order-$N$ property of $X_e$: $X_e^N = I$. -/
theorem znEdgeXOp_pow_card (Lx Ly N : ℕ) (e : TorusEdge Lx Ly) : znEdgeXOp Lx Ly N e ^ N = 1 := by
  have hpow (k : ℕ) (ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N)) (v : ZnConfig Lx Ly N) :
      ((znEdgeXOp Lx Ly N e ^ k) ψ).ofLp v = ψ.ofLp ((znShiftEdge e)^[k] v) := by
    induction k generalizing v with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, znEdgeXOp_apply, ih,
        Function.iterate_succ_apply]
  ext ψ v; rw [hpow, znShiftEdge_iterate, ZMod.natCast_self, add_zero, Function.update_eq_self,
    one_apply_eq_self]
/-- Single-edge shift operators on arbitrary edges commute. -/
theorem znEdgeXOp_comm (Lx Ly N : ℕ) (e₁ e₂ : TorusEdge Lx Ly) :
    znEdgeXOp Lx Ly N e₁ ∘ₗ znEdgeXOp Lx Ly N e₂ =
      znEdgeXOp Lx Ly N e₂ ∘ₗ znEdgeXOp Lx Ly N e₁ := by
  by_cases he : e₁ = e₂
  · subst he; rfl
  · have hi := (edgeEquiv Lx Ly).injective.ne he
    ext ψ v; simp only [LinearMap.coe_comp, Function.comp_apply, znEdgeXOp_apply, znShiftEdge,
      Function.update_of_ne hi, Function.update_of_ne hi.symm]
    rw [Function.update_comm hi]
/-- Every single-edge shift $X_e$ commutes with every vertex gauge operator $A_v^g$. -/
theorem znEdgeXOp_comp_znVertexOp (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (e : TorusEdge Lx Ly) (v : Fin Lx × Fin Ly) (g : ZMod N) :
    znEdgeXOp Lx Ly N e ∘ₗ znVertexOp Lx Ly N v g =
      znVertexOp Lx Ly N v g ∘ₗ znEdgeXOp Lx Ly N e := by
  ext ψ w; simp only [LinearMap.coe_comp, Function.comp_apply, znEdgeXOp_apply, znVertexOp_apply]
  refine congrArg ψ.ofLp (funext fun i ↦ ?_); by_cases h : i = edgeEquiv Lx Ly e
  · subst h; simp only [znVertexGauge_apply, znShiftEdge, Function.update_self]; ring
  · simp only [znVertexGauge_apply, znShiftEdge, Function.update_of_ne h]

/-- Single-edge generalized Pauli clock operator $Z_e$ (Section 8, Equation (26)). -/
noncomputable def znEdgeZOp (Lx Ly N : ℕ) (e : TorusEdge Lx Ly) :
    EuclideanSpace ℂ (ZnConfig Lx Ly N) →ₗ[ℂ] EuclideanSpace ℂ (ZnConfig Lx Ly N) where
  toFun ψ := WithLp.toLp 2 (fun v ↦ (znRootOfUnity N) ^ (v (edgeEquiv Lx Ly e)).val * ψ.ofLp v)
  map_add' _ _ := by ext v; simp [mul_add]
  map_smul' _ _ := by ext v; simp [mul_left_comm]
@[simp] lemma znEdgeZOp_apply (Lx Ly N : ℕ) (e : TorusEdge Lx Ly)
    (ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N)) (v : ZnConfig Lx Ly N) :
    (znEdgeZOp Lx Ly N e ψ).ofLp v =
      (znRootOfUnity N) ^ (v (edgeEquiv Lx Ly e)).val * ψ.ofLp v := by unfold znEdgeZOp; rfl
/-- Order-$N$ property of $Z_e$: $Z_e^N = I$. -/
theorem znEdgeZOp_pow_card (Lx Ly N : ℕ) (e : TorusEdge Lx Ly) : znEdgeZOp Lx Ly N e ^ N = 1 := by
  have hpow (k : ℕ) (ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N)) (v : ZnConfig Lx Ly N) :
      ((znEdgeZOp Lx Ly N e ^ k) ψ).ofLp v =
        ((znRootOfUnity N) ^ (v (edgeEquiv Lx Ly e)).val) ^ k * ψ.ofLp v := by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, znEdgeZOp_apply, ih, pow_succ']; ring
  ext ψ v; rw [hpow, one_apply_eq_self]; by_cases hN : N = 0
  · subst hN; simp
  · have : NeZero N := ⟨hN⟩
    rw [← pow_mul, mul_comm _ N, pow_mul, znRootOfUnity_pow_card, one_pow, one_mul]
/-- Single-edge clock operators on arbitrary edges commute. -/
theorem znEdgeZOp_comm (Lx Ly N : ℕ) (e₁ e₂ : TorusEdge Lx Ly) :
    znEdgeZOp Lx Ly N e₁ ∘ₗ znEdgeZOp Lx Ly N e₂ =
      znEdgeZOp Lx Ly N e₂ ∘ₗ znEdgeZOp Lx Ly N e₁ := by
  ext ψ v; simp only [LinearMap.coe_comp, Function.comp_apply, znEdgeZOp_apply]; ring
/-- Every single-edge clock operator $Z_e$ commutes with every face projector $B_f$. -/
theorem znEdgeZOp_comp_znFaceProjector (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (e : TorusEdge Lx Ly) (f : Fin Lx × Fin Ly) :
    znEdgeZOp Lx Ly N e ∘ₗ znFaceProjector Lx Ly N f =
      znFaceProjector Lx Ly N f ∘ₗ znEdgeZOp Lx Ly N e := by
  ext ψ v; simp only [LinearMap.coe_comp, Function.comp_apply, znEdgeZOp_apply,
    znFaceProjector_apply]; split_ifs <;> simp
/-- Single-edge Weyl commutation $X_e Z_e = \omega \cdot Z_e X_e$ (Section 8, Equation (26)). -/
theorem znEdgeXOp_comp_znEdgeZOp (Lx Ly N : ℕ) [NeZero N] (e : TorusEdge Lx Ly) :
    znEdgeXOp Lx Ly N e ∘ₗ znEdgeZOp Lx Ly N e =
      znRootOfUnity N • (znEdgeZOp Lx Ly N e ∘ₗ znEdgeXOp Lx Ly N e) := by
  ext ψ v; simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    PiLp.smul_apply, smul_eq_mul, znEdgeXOp_apply, znEdgeZOp_apply, znShiftEdge,
    Function.update_self]
  have hval : (v (edgeEquiv Lx Ly e) + 1 : ZMod N).val =
      ((v (edgeEquiv Lx Ly e)).val + 1) % N := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (v (edgeEquiv Lx Ly e))]
    rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]
  rw [hval, znRootOfUnity_pow_mod, pow_succ']; ring

private lemma znRootOfUnity_pow_sub {N : ℕ} [NeZero N] (a b : ZMod N) :
    (znRootOfUnity N) ^ (a - b).val =
      ((znRootOfUnity N) ^ b.val)⁻¹ * (znRootOfUnity N) ^ a.val := by
  have hp : (znRootOfUnity N) ^ b.val ≠ 0 := pow_ne_zero _ (znRootOfUnity_ne_zero N)
  apply mul_left_cancel₀ hp; rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul, mul_comm,
    ← pow_add, ← znRootOfUnity_pow_mod, ← ZMod.val_add, sub_add_cancel]
private lemma znVertexGauge_horiz {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (x : Fin Lx) (y : Fin Ly)
    (u : Fin Lx × Fin Ly) (g : ZMod N) (w : ZnConfig Lx Ly N) :
    znVertexGauge u g w (edgeEquiv Lx Ly (horizEdge x y)) = w (edgeEquiv Lx Ly (horizEdge x y)) +
      (if u = (x + 1, y) then g else 0) - (if u = (x, y) then g else 0) := by
  simp only [znVertexGauge_apply, Equiv.symm_apply_apply, vertexEdge1_def, vertexEdge2_def,
    vertexEdge3_def, vertexEdge4_def, horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inl.injEq,
    Prod.mk.injEq, ↓reduceIte, add_zero, sub_zero,
    show (x = u.1 - 1 ∧ y = u.2) ↔ u = (x + 1, y) by rw [Prod.ext_iff, eq_sub_iff_add_eq]; tauto,
    show (x = u.1 ∧ y = u.2) ↔ u = (x, y) by rw [Prod.ext_iff]; tauto]
private lemma znVertexGauge_vert {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (x : Fin Lx) (y : Fin Ly)
    (u : Fin Lx × Fin Ly) (g : ZMod N) (w : ZnConfig Lx Ly N) :
    znVertexGauge u g w (edgeEquiv Lx Ly (vertEdge x y)) = w (edgeEquiv Lx Ly (vertEdge x y)) +
      (if u = (x, y + 1) then g else 0) - (if u = (x, y) then g else 0) := by
  simp only [znVertexGauge_apply, Equiv.symm_apply_apply, vertexEdge1_def, vertexEdge2_def,
    vertexEdge3_def, vertexEdge4_def, horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inr.injEq,
    Prod.mk.injEq, ↓reduceIte, add_zero, sub_zero,
    show (x = u.1 ∧ y = u.2 - 1) ↔ u = (x, y + 1) by rw [Prod.ext_iff, eq_sub_iff_add_eq]; tauto,
    show (x = u.1 ∧ y = u.2) ↔ u = (x, y) by rw [Prod.ext_iff]; tauto]
private lemma znVertexOp_comp_znEdgeZOp_of {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero N]
    (e : TorusEdge Lx Ly) (u₀ u₁ u : Fin Lx × Fin Ly) (hne : u₀ ≠ u₁) (g : ZMod N)
    (hg : ∀ w, znVertexGauge u g w (edgeEquiv Lx Ly e) = w (edgeEquiv Lx Ly e) +
      (if u = u₁ then g else 0) - (if u = u₀ then g else 0)) :
    znVertexOp Lx Ly N u g ∘ₗ znEdgeZOp Lx Ly N e = (if u = u₀ then ((znRootOfUnity N) ^ g.val)⁻¹
      else if u = u₁ then (znRootOfUnity N) ^ g.val else 1) •
        (znEdgeZOp Lx Ly N e ∘ₗ znVertexOp Lx Ly N u g) := by
  ext ψ w; simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    PiLp.smul_apply, smul_eq_mul, znVertexOp_apply, znEdgeZOp_apply, hg]
  by_cases h0 : u = u₀
  · subst h0; simp [hne, znRootOfUnity_pow_sub]; ring
  · by_cases h1 : u = u₁
    · subst h1; simp [hne.symm, ZMod.val_add, znRootOfUnity_pow_mod, pow_add]; ring
    · simp [h0, h1]
/-- Horizontal $Z_{(x, y)}$ on `znRbmState`: $A_u^g$-eigenvalues $\omega^{\mp g}$ ($L_x \ge 2$). -/
theorem znVertexOp_znEdgeZOp_horiz (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]
    (hLx : 2 ≤ Lx) (x : Fin Lx) (y : Fin Ly) (u : Fin Lx × Fin Ly) (g : ZMod N) :
    znVertexOp Lx Ly N u g (znEdgeZOp Lx Ly N (horizEdge x y) (znRbmState Lx Ly N)) =
      (if u = (x, y) then ((znRootOfUnity N) ^ g.val)⁻¹
       else if u = (x + 1, y) then (znRootOfUnity N) ^ g.val else 1) •
        znEdgeZOp Lx Ly N (horizEdge x y) (znRbmState Lx Ly N) := by
  simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    znVertexOp_znRbmState] using LinearMap.congr_fun (znVertexOp_comp_znEdgeZOp_of (horizEdge x y)
      (x, y) (x + 1, y) u (fun h ↦ fin_add_nat_ne_self x le_rfl hLx
        (by simpa using congr_arg Prod.fst h)) g (znVertexGauge_horiz x y u g)) (znRbmState Lx Ly N)
/-- Vertical $Z_{(x, y)}$ on `znRbmState` has $A_u^g$-eigenvalues $\omega^{\mp g}$ ($L_y \ge 2$). -/
theorem znVertexOp_znEdgeZOp_vert (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]
    (hLy : 2 ≤ Ly) (x : Fin Lx) (y : Fin Ly) (u : Fin Lx × Fin Ly) (g : ZMod N) :
    znVertexOp Lx Ly N u g (znEdgeZOp Lx Ly N (vertEdge x y) (znRbmState Lx Ly N)) =
      (if u = (x, y) then ((znRootOfUnity N) ^ g.val)⁻¹
       else if u = (x, y + 1) then (znRootOfUnity N) ^ g.val else 1) •
        znEdgeZOp Lx Ly N (vertEdge x y) (znRbmState Lx Ly N) := by
  simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    znVertexOp_znRbmState] using LinearMap.congr_fun (znVertexOp_comp_znEdgeZOp_of (vertEdge x y)
      (x, y) (x, y + 1) u (fun h ↦ fin_add_nat_ne_self y le_rfl hLy
        (by simpa using congr_arg Prod.snd h)) g (znVertexGauge_vert x y u g)) (znRbmState Lx Ly N)

/-- Biased $\mathbb{Z}_N$ RBM wave function with visible couplings $a : E \to \mathbb{C}$. -/
noncomputable def znVisibleCoupledRbmWave (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (b : Fin Lx × Fin Ly → ZMod N) (a : TorusEdge Lx Ly → ℂ) (v : ZnConfig Lx Ly N) : ℂ :=
  Complex.exp (∑ e : TorusEdge Lx Ly, a e * ((v (edgeEquiv Lx Ly e)).val : ℂ)) *
    znBiasedRbmWave Lx Ly N b v
lemma znVisibleCoupledRbmWave_def (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (b : Fin Lx × Fin Ly → ZMod N) (a : TorusEdge Lx Ly → ℂ) (v : ZnConfig Lx Ly N) :
    znVisibleCoupledRbmWave Lx Ly N b a v = Complex.exp (∑ e : TorusEdge Lx Ly,
      a e * ((v (edgeEquiv Lx Ly e)).val : ℂ)) * znBiasedRbmWave Lx Ly N b v := by
  unfold znVisibleCoupledRbmWave; rfl
/-- Quantum state $|\Psi_{\mathbb{Z}_N}(b, a)\rangle$ with visible couplings (Section 8). -/
noncomputable def znVisibleCoupledRbmState (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (b : Fin Lx × Fin Ly → ZMod N) (a : TorusEdge Lx Ly → ℂ) :
    EuclideanSpace ℂ (ZnConfig Lx Ly N) := WithLp.toLp 2 (znVisibleCoupledRbmWave Lx Ly N b a)
@[simp] lemma znVisibleCoupledRbmState_apply (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (b : Fin Lx × Fin Ly → ZMod N) (a : TorusEdge Lx Ly → ℂ) (v : ZnConfig Lx Ly N) :
    (znVisibleCoupledRbmState Lx Ly N b a).ofLp v = znVisibleCoupledRbmWave Lx Ly N b a v := by
  unfold znVisibleCoupledRbmState; rfl
/-- Visible coupling $a_e = 2\pi i / N$ implements $Z_e$ on `znRbmState` (Section 8). -/
theorem znVisibleCoupledRbmState_single_edge_eq_znEdgeZOp (Lx Ly N : ℕ)
    [NeZero Lx] [NeZero Ly] (e : TorusEdge Lx Ly) : znVisibleCoupledRbmState Lx Ly N 0
      (Function.update (0 : TorusEdge Lx Ly → ℂ) e (2 * Real.pi * Complex.I / N)) =
      znEdgeZOp Lx Ly N e (znRbmState Lx Ly N) := by
  ext v; simp only [znVisibleCoupledRbmState_apply, znVisibleCoupledRbmWave, znEdgeZOp_apply,
    znRbmState_apply, znBiasedRbmWave, Pi.zero_apply, zero_add, znRbmWave]; congr 1
  rw [Finset.sum_eq_single e (fun e' _ hne ↦ by simp [hne]) (fun h ↦ False.elim (h
    (Finset.mem_univ e))), Function.update_self, mul_comm, Complex.exp_nat_mul, znRootOfUnity_def]

/-- Horizontal dual-lattice string of `znEdgeXOp` along vertical edges `(x + k, y)` (Sec. 8). -/
def znDualHorizStringXOp (Lx Ly N : ℕ) [NeZero Lx] (x : Fin Lx) (y : Fin Ly) :
    ℕ → EuclideanSpace ℂ (ZnConfig Lx Ly N) →ₗ[ℂ] EuclideanSpace ℂ (ZnConfig Lx Ly N)
  | 0 => LinearMap.id
  | len + 1 => znEdgeXOp Lx Ly N (vertEdge (x + Fin.ofNat Lx len) y) ∘ₗ
      znDualHorizStringXOp Lx Ly N x y len
private def znShiftVertSeg {Lx Ly N : ℕ} [NeZero Lx]
    (x : Fin Lx) (y : Fin Ly) : ℕ → ZnConfig Lx Ly N → ZnConfig Lx Ly N
  | 0, v => v
  | len + 1, v => znShiftVertSeg x y len (znShiftEdge (vertEdge (x + Fin.ofNat Lx len) y) v)
private lemma znDualHorizStringXOp_apply {Lx Ly N : ℕ} [NeZero Lx] (x : Fin Lx)
    (y : Fin Ly) (len : ℕ) (ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N)) (v : ZnConfig Lx Ly N) :
    (znDualHorizStringXOp Lx Ly N x y len ψ).ofLp v = ψ.ofLp (znShiftVertSeg x y len v) := by
  induction len generalizing v with
  | zero => simp [znDualHorizStringXOp, znShiftVertSeg]
  | succ len ih => rw [znDualHorizStringXOp, LinearMap.comp_apply, znEdgeXOp_apply, ih]; rfl
private lemma znShiftEdge_vert_flux {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (u f : Fin Lx × Fin Ly) (y : Fin Ly) (w : ZnConfig Lx Ly N) :
    znFaceFluxSum f (znShiftEdge (vertEdge u.1 y) w) = znFaceFluxSum f w +
      (if f = (u.1 - 1, y) then 1 else 0) - (if f = (u.1, y) then 1 else 0) := by
  simp only [znFaceFluxSum, znShiftEdge_apply, faceEdge1_def, faceEdge2_def, faceEdge3_def,
    faceEdge4_def, horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
    ↓reduceIte, show (f.1 + 1 = u.1 ∧ f.2 = y) ↔ f = (u.1 - 1, y) by
      rw [Prod.ext_iff, eq_sub_iff_add_eq], show (f.1 = u.1 ∧ f.2 = y) ↔ f = (u.1, y) by
      rw [Prod.ext_iff]]; ring
private lemma znShiftVertSeg_flux {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) (len : ℕ) (f : Fin Lx × Fin Ly) (v : ZnConfig Lx Ly N) :
    znFaceFluxSum f (znShiftVertSeg x y len v) = znFaceFluxSum f v +
      (if f = (x - 1, y) then 1 else 0) -
      (if f = (x + Fin.ofNat Lx len - 1, y) then 1 else 0) := by
  induction len generalizing v with
  | zero => simp [znShiftVertSeg]
  | succ len ih =>
    rw [znShiftVertSeg, ih, znShiftEdge_vert_flux (u := (x + Fin.ofNat Lx len, y)) f y v,
      ofNat_fin_succ]; dsimp only; rw [← add_assoc, add_sub_cancel_right]; ring
/-- `znDualHorizStringXOp` on `znRbmState` yields a nonzero gauge-invariant state with opposite
magnetic fluxons $\mp 1 \pmod N$ only at the two endpoint faces ($1 \le \mathrm{len} < L_x$). -/
theorem znDualHorizStringXOp_fluxons (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]
    (x : Fin Lx) (y : Fin Ly) {len : ℕ} (h1 : 1 ≤ len) (hlt : len < Lx) :
    let ψ := znDualHorizStringXOp Lx Ly N x y len (znRbmState Lx Ly N)
    ψ ≠ 0 ∧ (∀ u g, znVertexOp Lx Ly N u g ψ = ψ) ∧
      (x - 1, y) ≠ (x + Fin.ofNat Lx (len - 1), y) ∧
      ∀ v : ZnConfig Lx Ly N, ψ.ofLp v ≠ 0 → znFaceFluxSum (x - 1, y) v = -1 ∧
        znFaceFluxSum (x + Fin.ofNat Lx (len - 1), y) v = 1 ∧ ∀ f : Fin Lx × Fin Ly,
          f ≠ (x - 1, y) → f ≠ (x + Fin.ofNat Lx (len - 1), y) → znFaceFluxSum f v = 0 := by
  have hsurj (k : ℕ) (w : ZnConfig Lx Ly N) : ∃ v, znShiftVertSeg x y k v = w := by
    induction k generalizing w with | zero => exact ⟨w, rfl⟩ | succ k ih =>
      obtain ⟨u, hu⟩ := ih w; let i := edgeEquiv Lx Ly (vertEdge (x + Fin.ofNat Lx k) y)
      exact ⟨Function.update u i (u i - 1), by simpa [znShiftVertSeg, znShiftEdge, i] using hu⟩
  have hne : znDualHorizStringXOp Lx Ly N x y len (znRbmState Lx Ly N) ≠ 0 := fun hz ↦ by
    obtain ⟨v0, hv0⟩ := hsurj len 0
    have h0 := congr_arg (fun φ : EuclideanSpace ℂ (ZnConfig Lx Ly N) ↦ φ.ofLp v0) hz
    rw [znDualHorizStringXOp_apply, hv0, PiLp.zero_apply] at h0
    exact znRbmState_zero_ne_zero Lx Ly N h0
  have hv_inv (k : ℕ) u g : znVertexOp Lx Ly N u g (znDualHorizStringXOp Lx Ly N x y k
      (znRbmState Lx Ly N)) = znDualHorizStringXOp Lx Ly N x y k (znRbmState Lx Ly N) := by
    induction k with
    | zero => exact znVertexOp_znRbmState Lx Ly N u g
    | succ k ih => rw [znDualHorizStringXOp, LinearMap.comp_apply, ← LinearMap.comp_apply
        (f := znVertexOp Lx Ly N u g), ← znEdgeXOp_comp_znVertexOp, LinearMap.comp_apply, ih]
  have hlen1 : Fin.ofNat Lx len - 1 = Fin.ofNat Lx (len - 1) := by
    cases len with | zero => omega | succ m => rw [ofNat_fin_succ, add_sub_cancel_right]; rfl
  have hdist : (x - 1, y) ≠ (x + Fin.ofNat Lx (len - 1), y) := fun h ↦
    fin_add_nat_ne_self x h1 hlt <| by
      have hx := congr_arg (· + 1) (congr_arg Prod.fst h)
      rwa [sub_add_cancel, add_assoc, ← hlen1, sub_add_cancel] at hx
  refine ⟨hne, hv_inv len, hdist, fun v hv ↦ ?_⟩
  rw [znDualHorizStringXOp_apply, znRbmState_apply, znRbmWave_eq_ite] at hv
  have hall : ∀ f, znFaceFluxSum f (znShiftVertSeg x y len v) = 0 := by
    by_contra hc; exact hv (ite_eq_right_iff.mpr fun h ↦ (hc h).elim)
  have hfx (f : Fin Lx × Fin Ly) := (znShiftVertSeg_flux x y len f v).symm.trans (hall f)
  rw [add_sub_assoc, hlen1] at hfx
  exact ⟨by have h := hfx (x - 1, y); simp only [↓reduceIte, hdist] at h; linear_combination h,
    by have h := hfx (x + Fin.ofNat Lx (len - 1), y)
       simp only [↓reduceIte, hdist.symm] at h; linear_combination h,
    fun f a b ↦ by have h := hfx f; simp only [a, b, ↓reduceIte] at h; linear_combination h⟩

/-- Horizontal primal string of `znEdgeZOp` along `(x + k, y)` for $0 \le k < \mathrm{len}$. -/
noncomputable def znPrimalHorizStringZOp (Lx Ly N : ℕ) [NeZero Lx]
    (x : Fin Lx) (y : Fin Ly) : ℕ →
    EuclideanSpace ℂ (ZnConfig Lx Ly N) →ₗ[ℂ] EuclideanSpace ℂ (ZnConfig Lx Ly N)
  | 0 => LinearMap.id
  | len + 1 => znEdgeZOp Lx Ly N (horizEdge (x + Fin.ofNat Lx len) y) ∘ₗ
      znPrimalHorizStringZOp Lx Ly N x y len
/-- Visible coupling $a_e = 2\pi i / N$ along the horizontal primal string of length `len`. -/
noncomputable def znPrimalHorizStringCoupling (Lx Ly N : ℕ) [NeZero Lx]
    (x : Fin Lx) (y : Fin Ly) (len : ℕ) : TorusEdge Lx Ly → ℂ :=
  fun e ↦ if ∃ k ∈ Finset.range len, e = horizEdge (x + Fin.ofNat Lx k) y then
    2 * Real.pi * Complex.I / N else 0
private lemma znPrimalHorizStringZOp_apply {Lx Ly N : ℕ} [NeZero Lx] (x : Fin Lx)
    (y : Fin Ly) (len : ℕ) (ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N)) (v : ZnConfig Lx Ly N) :
    (znPrimalHorizStringZOp Lx Ly N x y len ψ).ofLp v = (∏ k ∈ Finset.range len,
      (znRootOfUnity N) ^ (v (edgeEquiv Lx Ly (horizEdge (x + Fin.ofNat Lx k) y))).val) *
      ψ.ofLp v := by
  induction len with
  | zero => simp [znPrimalHorizStringZOp]
  | succ len ih => simp only [znPrimalHorizStringZOp, LinearMap.coe_comp, Function.comp_apply,
      znEdgeZOp_apply, ih, Finset.prod_range_succ]; ring
/-- Realizes a primal electric string on `znRbmState` via visible couplings ($l \le L_x$). -/
theorem znVisibleCoupledRbmState_primalHorizString (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) {len : ℕ} (hle : len ≤ Lx) :
    znVisibleCoupledRbmState Lx Ly N 0 (znPrimalHorizStringCoupling Lx Ly N x y len) =
      znPrimalHorizStringZOp Lx Ly N x y len (znRbmState Lx Ly N) := by
  ext v; rw [znVisibleCoupledRbmState_apply, znVisibleCoupledRbmWave, znPrimalHorizStringZOp_apply,
    show znBiasedRbmWave Lx Ly N 0 v = (znRbmState Lx Ly N).ofLp v by
      simp [znBiasedRbmWave, znRbmWave]]; congr 1
  have hinj : Set.InjOn (fun k : ℕ ↦ horizEdge (x + Fin.ofNat Lx k) y) (Finset.range len) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.coe_range, Set.mem_Iio, horizEdge_def, Sum.inl.injEq,
      Prod.mk.injEq] at hk₁ hk₂ heq
    simpa [Nat.mod_eq_of_lt (by omega : k₁ < Lx), Nat.mod_eq_of_lt (by omega : k₂ < Lx)] using
      congr_arg Fin.val (add_left_cancel heq.1)
  rw [← Finset.sum_subset (Finset.subset_univ
      ((Finset.range len).image fun k ↦ horizEdge (x + Fin.ofNat Lx k) y)) (fun e _ hmem ↦ by
      simp only [Finset.mem_image, not_exists, not_and] at hmem
      rw [znPrimalHorizStringCoupling, ite_eq_right_iff.mpr fun ⟨k, hk, he⟩ ↦
        False.elim (hmem k hk he.symm), zero_mul]), Finset.sum_image hinj, Complex.exp_sum]
  exact Finset.prod_congr rfl fun k hk ↦ by
    rw [znPrimalHorizStringCoupling, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨k, hk, rfl⟩),
      mul_comm, Complex.exp_nat_mul, znRootOfUnity_def]
/-- Every primal electric-charge string state is nonzero and invariant under every $B_f$. -/
theorem znPrimalHorizStringZOp_znRbmState_face_invariant (Lx Ly N : ℕ)
    [NeZero Lx] [NeZero Ly] [NeZero N] (x : Fin Lx) (y : Fin Ly) (len : ℕ) :
    let ψ := znPrimalHorizStringZOp Lx Ly N x y len (znRbmState Lx Ly N)
    ψ ≠ 0 ∧ ∀ f : Fin Lx × Fin Ly, znFaceProjector Lx Ly N f ψ = ψ := by
  refine ⟨fun hz ↦ znRbmState_zero_ne_zero Lx Ly N ?_, fun f ↦ ?_⟩
  · simpa [znPrimalHorizStringZOp_apply] using
      congr_arg (fun φ : EuclideanSpace ℂ (ZnConfig Lx Ly N) ↦ φ.ofLp 0) hz
  · induction len with
    | zero => exact znFaceProjector_znRbmState Lx Ly N f
    | succ k ih => rw [znPrimalHorizStringZOp, LinearMap.comp_apply,
        ← LinearMap.comp_apply (f := znFaceProjector Lx Ly N f),
        ← znEdgeZOp_comp_znFaceProjector, LinearMap.comp_apply, ih]
/-- **Electric Charge String Excitations (Section 8)**: eigenvalues $\omega^{\mp g}$ at endpoints
$(x, y)$ and $(x + \mathrm{len}, y)$, $+1$ elsewhere ($1 \le \mathrm{len} < L_x$). -/
theorem znVertexOp_znPrimalHorizStringZOp_znRbmState (Lx Ly N : ℕ)
    [NeZero Lx] [NeZero Ly] [NeZero N] (x : Fin Lx) (y : Fin Ly)
    {len : ℕ} (h1 : 1 ≤ len) (hlt : len < Lx) (g : ZMod N) :
    let ψ := znPrimalHorizStringZOp Lx Ly N x y len (znRbmState Lx Ly N)
    (x, y) ≠ (x + Fin.ofNat Lx len, y) ∧
      znVertexOp Lx Ly N (x, y) g ψ = ((znRootOfUnity N) ^ g.val)⁻¹ • ψ ∧
      znVertexOp Lx Ly N (x + Fin.ofNat Lx len, y) g ψ = ((znRootOfUnity N) ^ g.val) • ψ ∧
      ∀ u : Fin Lx × Fin Ly, u ≠ (x, y) → u ≠ (x + Fin.ofNat Lx len, y) →
        znVertexOp Lx Ly N u g ψ = ψ := by
  have hLx : 2 ≤ Lx := by omega
  have hne_end : (x, y) ≠ (x + Fin.ofNat Lx len, y) :=
    fun h ↦ fin_add_nat_ne_self x h1 hlt (congr_arg Prod.fst h)
  have hw : (znRootOfUnity N) ^ g.val ≠ 0 := pow_ne_zero _ (znRootOfUnity_ne_zero N)
  have hgen (k : ℕ) (u : Fin Lx × Fin Ly) :
      znVertexOp Lx Ly N u g (znPrimalHorizStringZOp Lx Ly N x y k (znRbmState Lx Ly N)) =
        ((if u = (x + Fin.ofNat Lx k, y) then (znRootOfUnity N) ^ g.val else 1) /
          (if u = (x, y) then (znRootOfUnity N) ^ g.val else 1)) •
          znPrimalHorizStringZOp Lx Ly N x y k (znRbmState Lx Ly N) := by
    induction k with
    | zero => simp only [znPrimalHorizStringZOp, LinearMap.id_apply, znVertexOp_znRbmState,
        show Fin.ofNat Lx 0 = 0 from rfl, add_zero]; split_ifs <;> simp [hw]
    | succ k ih =>
      let pk := x + Fin.ofNat Lx k
      have hne_k : (pk, y) ≠ (pk + 1, y) := fun h ↦
        fin_add_nat_ne_self pk le_rfl hLx (by simpa using congr_arg Prod.fst h)
      have hc := LinearMap.congr_fun (znVertexOp_comp_znEdgeZOp_of (horizEdge pk y) (pk, y)
        (pk + 1, y) u hne_k g (znVertexGauge_horiz pk y u g))
        (znPrimalHorizStringZOp Lx Ly N x y k (znRbmState Lx Ly N))
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply] at hc
      rw [znPrimalHorizStringZOp, LinearMap.comp_apply, hc, ih, map_smul, smul_smul]; congr 1
      rw [ofNat_fin_succ, ← add_assoc]
      change (if u = (pk, y) then _ else if u = (pk + 1, y) then _ else _) *
        ((if u = (pk, y) then _ else _) / _) = (if u = (pk + 1, y) then _ else _) / _
      by_cases ha : u = (pk, y)
      · subst ha; simp only [hne_k, ↓reduceIte]; field_simp [hw]
      · by_cases hb : u = (pk + 1, y)
        · subst hb; simp only [ha, ↓reduceIte]; ring
        · simp only [ha, hb, ↓reduceIte, one_mul]
  exact ⟨hne_end, by simpa only [hne_end, ↓reduceIte, one_div] using hgen len (x, y),
    by simpa only [hne_end.symm, ↓reduceIte, div_one] using hgen len (x + Fin.ofNat Lx len, y),
    fun u hu1 hu2 ↦ by simpa only [hu1, hu2, ↓reduceIte, div_one, one_smul] using hgen len u⟩
end GeneralizedClockShift
end
end Papers.arxiv_2407_01451
