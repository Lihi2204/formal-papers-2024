module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ola Shorinwa, Mac Schwager, "Distributed
   Quasi-Newton Method for Multi-Agent Optimization", arXiv:2402.06778,
   https://arxiv.org/abs/2402.06778. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06778.ConstrainedConvergence
public import Papers.arxiv_2402_06778.UnconstrainedConvergence

import Mathlib.Analysis.Matrix.PosDef

/-!
# Quasi-Newton Formula Bridges and Joint Non-Vacuity Witnesses

Establishes two validation pillars for `arXiv:2402.06778v2` (*Distributed Quasi-Newton Method
for Multi-Agent Optimization*, Ola Shorinwa & Mac Schwager) under standard Lean axioms:

1. **Quasi-Newton paper-formula & spectral-inheritance bridges**: exact matrix equality with the
   printed BFGS/DFP inverse-Hessian formulas (`eq:BFGS_update`, `eq:DFP_update`,
   `eq:dis_BFGS_update`, `eq:dis_DFP_update`), `EuclideanSpace` secant equations, BFGS–DFP inverse
   duality, spectral bounds `hasSpectralBounds_of_posDef` for any positive definite matrix, and
   hereditary spectral bounds under BFGS and DFP updates.
2. **Joint non-vacuity witnesses**: explicit realization of unconstrained DQN and constrained
   EC-DQN (arbitrary infeasible initialization with heterogeneous per-agent step sizes) on the
   non-complete connected `Fin 3` path graph `path3Graph` over `EuclideanSpace ℝ (Fin 2)` with
   heterogeneous quadratic objectives and non-trivial equality constraint `x₀ + x₁ = 2`.
## Source correspondence

* `sections/problem.tex` (`L44-98`, `arXiv:2402.06778v2`).
* `sections/distributed_algorithm.tex` (`L34-73`, `arXiv:2402.06778v2`).
* `sections/convergence_analysis.tex` (`L4-31, L58-65`, `arXiv:2402.06778v2`).
* `sections/distributed_constrained_optimization.tex` (`L81-154`, `arXiv:2402.06778v2`).
* `sections/appendices/appendix.tex` (`L104-164`, `arXiv:2402.06778v2`).

## Formalization notes

See `Papers/arxiv-2402.06778/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2402_06778

open Filter Topology
open scoped InnerProductSpace Matrix

public section

/-! ### 1. Quasi-Newton Paper-Formula Bridges and Hereditary Spectral Bounds -/

section QuasiNewtonBridges

/-- Exact equivalence between `Optimization.bfgsInvUpdate` and the printed paper formula
`eq:BFGS_update` / `eq:dis_BFGS_update`. -/
theorem bfgsInvUpdate_eq_paper_formula {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℝ) (s y : κ → ℝ) :
    Optimization.bfgsInvUpdate C s y =
      (1 - (y ⬝ᵥ s)⁻¹ • Matrix.vecMulVec s y) * C *
        (1 - (y ⬝ᵥ s)⁻¹ • Matrix.vecMulVec y s) +
        (y ⬝ᵥ s)⁻¹ • Matrix.vecMulVec s s := by
  rw [Optimization.bfgsInvUpdate_def]; simp only [one_div]

/-- Exact equivalence between `Optimization.dfpInvUpdate` and the printed paper formula
`eq:DFP_update` / `eq:dis_DFP_update` whenever `C` is symmetric. -/
theorem dfpInvUpdate_eq_paper_formula {κ : Type*} [Fintype κ]
    {C : Matrix κ κ ℝ} (hC : C.IsSymm) (s y : κ → ℝ) :
    Optimization.dfpInvUpdate C s y =
      C - (y ⬝ᵥ (C *ᵥ y))⁻¹ • (C * Matrix.vecMulVec y y * C) +
        (y ⬝ᵥ s)⁻¹ • Matrix.vecMulVec s s := by
  have hmid : C * Matrix.vecMulVec y y * C = Matrix.vecMulVec (C *ᵥ y) (C *ᵥ y) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
    calc ∑ k : κ, (∑ l : κ, C i l * (y l * y k)) * C k j
        = ∑ k : κ, (∑ l : κ, C i l * y l) * (y k * C k j) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (∑ l : κ, C i l * y l) * ∑ k : κ, y k * C k j := by rw [← Finset.mul_sum]
      _ = (∑ l : κ, C i l * y l) * ∑ k : κ, C j k * y k := by
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ by rw [hC.apply j k]; ring
  rw [Optimization.dfpInvUpdate_def, hmid, dotProduct_comm s y]; simp only [one_div]

/-- `EuclideanSpace` secant equation for `Optimization.bfgsInvUpdate`. -/
theorem toEuclideanLin_bfgsInvUpdate_secant {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℝ) {s y : EuclideanSpace ℝ κ} (hy : ⟪y, s⟫_ℝ ≠ 0) :
    (Optimization.bfgsInvUpdate C s.ofLp y.ofLp).toEuclideanLin y = s := by
  have hdot : y.ofLp ⬝ᵥ s.ofLp ≠ 0 := by
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hy
  exact WithLp.ofLp_injective 2 (Optimization.bfgsInvUpdate_mulVec C hdot)

/-- `EuclideanSpace` secant equation for `Optimization.dfpInvUpdate`. -/
theorem toEuclideanLin_dfpInvUpdate_secant {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Matrix κ κ ℝ} (hC : C.PosDef) {s y : EuclideanSpace ℝ κ} (hy0 : y ≠ 0)
    (hy : ⟪y, s⟫_ℝ ≠ 0) :
    (Optimization.dfpInvUpdate C s.ofLp y.ofLp).toEuclideanLin y = s := by
  have hy_lp : y.ofLp ≠ 0 := fun h ↦ hy0 (WithLp.ofLp_injective 2 h)
  have hCy : y.ofLp ⬝ᵥ (C *ᵥ y.ofLp) ≠ 0 := by
    simpa only [star_trivial] using (hC.dotProduct_mulVec_pos hy_lp).ne'
  have hdot : s.ofLp ⬝ᵥ y.ofLp ≠ 0 := by
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hy
  exact WithLp.ofLp_injective 2 (Optimization.dfpInvUpdate_mulVec hCy hdot)

/-- `EuclideanSpace` secant equation for `Optimization.bfgsUpdate`. -/
theorem toEuclideanLin_bfgsUpdate_secant {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.PosDef) {s y : EuclideanSpace ℝ κ} (hs0 : s ≠ 0)
    (hy : ⟪y, s⟫_ℝ ≠ 0) :
    (Optimization.bfgsUpdate B s.ofLp y.ofLp).toEuclideanLin s = y := by
  have hs_lp : s.ofLp ≠ 0 := fun h ↦ hs0 (WithLp.ofLp_injective 2 h)
  have hBs : s.ofLp ⬝ᵥ (B *ᵥ s.ofLp) ≠ 0 := by
    simpa only [star_trivial] using (hB.dotProduct_mulVec_pos hs_lp).ne'
  have hdot : y.ofLp ⬝ᵥ s.ofLp ≠ 0 := by
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hy
  exact WithLp.ofLp_injective 2 (Optimization.bfgsUpdate_mulVec hBs hdot)

/-- `EuclideanSpace` secant equation for `Optimization.dfpUpdate`. -/
theorem toEuclideanLin_dfpUpdate_secant {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) {s y : EuclideanSpace ℝ κ} (hy : ⟪y, s⟫_ℝ ≠ 0) :
    (Optimization.dfpUpdate B s.ofLp y.ofLp).toEuclideanLin s = y := by
  have hdot : s.ofLp ⬝ᵥ y.ofLp ≠ 0 := by
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hy
  exact WithLp.ofLp_injective 2 (Optimization.dfpUpdate_mulVec B hdot)

/-- Any symmetric positive definite matrix on a finite index type `κ` admits uniform spectral
bounds `HasSpectralBounds C μ γ` (`0 < μ ≤ γ`). -/
theorem hasSpectralBounds_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Matrix κ κ ℝ} (hC : C.PosDef) : ∃ μ γ : ℝ, HasSpectralBounds C μ γ := by
  by_cases hne : Nonempty κ
  · obtain ⟨i₀⟩ := hne
    let φ : EuclideanSpace ℝ κ → ℝ := fun u ↦ ⟪u, C.toEuclideanLin u⟫_ℝ
    have hcont : Continuous φ :=
      continuous_id.inner C.toEuclideanLin.toContinuousLinearMap.continuous
    let e0 : EuclideanSpace ℝ κ := WithLp.toLp 2 fun i ↦ if i = i₀ then 1 else 0
    have he0_sph : e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ κ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e0, Finset.sum_ite_eq']
      nlinarith [norm_nonneg e0]
    have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ κ) 1) :=
      isCompact_sphere _ _
    obtain ⟨uMin, huMin_mem, huMin⟩ := hcomp.exists_isMinOn ⟨e0, he0_sph⟩ hcont.continuousOn
    obtain ⟨uMax, _, huMax⟩ := hcomp.exists_isMaxOn ⟨e0, he0_sph⟩ hcont.continuousOn
    have hquad_pos : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ κ) 1, 0 < φ u := by
      intro u hu
      have hu0 : u ≠ 0 := fun h ↦ by
        rw [Metric.mem_sphere, dist_zero_right, h, norm_zero] at hu; norm_num at hu
      have hup : u.ofLp ≠ 0 := fun h ↦ hu0 (WithLp.ofLp_injective 2 h)
      have hpos := hC.dotProduct_mulVec_pos hup
      rw [star_trivial] at hpos
      change 0 < ⟪u, C.toEuclideanLin u⟫_ℝ
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      exact hpos
    refine ⟨φ uMin, φ uMax, ?_⟩
    rw [hasSpectralBounds_iff]
    refine ⟨hC.isHermitian.isSymm, hquad_pos uMin huMin_mem, huMax huMin_mem, fun u ↦ ?_⟩
    by_cases hu0 : u = 0
    · simp [hu0, φ]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let v : EuclideanSpace ℝ κ := ‖u‖⁻¹ • u
      have hv_mem : v ∈ Metric.sphere (0 : EuclideanSpace ℝ κ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hu_pos.ne']
      have hv_lo : φ uMin ≤ φ v := huMin hv_mem
      have hv_hi : φ v ≤ φ uMax := huMax hv_mem
      have hφ_scale : φ u = ‖u‖ ^ 2 * φ v := by
        have huv : u = ‖u‖ • v := by simp [v, smul_smul, mul_inv_cancel₀ hu_pos.ne']
        conv_lhs => rw [huv]
        simp only [φ, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
      change φ uMin * ‖u‖ ^ 2 ≤ φ u ∧ φ u ≤ φ uMax * ‖u‖ ^ 2
      rw [hφ_scale]
      exact ⟨(mul_le_mul_of_nonneg_right hv_lo (sq_nonneg ‖u‖)).trans_eq (mul_comm _ _),
        (mul_le_mul_of_nonneg_right hv_hi (sq_nonneg ‖u‖)).trans_eq' (mul_comm _ _)⟩
  · refine ⟨1, 1, ?_⟩
    rw [hasSpectralBounds_iff]
    refine ⟨hC.isHermitian.isSymm, zero_lt_one, le_rfl, fun u ↦ ?_⟩
    have hu : u = 0 := by ext i; exact (hne ⟨i⟩).elim
    simp [hu]

/-- Hereditary spectral bounds under `Optimization.bfgsInvUpdate` (`eq:BFGS_update`). -/
theorem exists_hasSpectralBounds_bfgsInvUpdate {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Matrix κ κ ℝ} {μ γ : ℝ} (hC : HasSpectralBounds C μ γ)
    {s y : EuclideanSpace ℝ κ} (hys : 0 < ⟪y, s⟫_ℝ) :
    ∃ μ' γ' : ℝ, HasSpectralBounds (Optimization.bfgsInvUpdate C s.ofLp y.ofLp) μ' γ' := by
  have hdot : 0 < y.ofLp ⬝ᵥ s.ofLp := by
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hys
  exact hasSpectralBounds_of_posDef (Optimization.posDef_bfgsInvUpdate hC.posDef hdot)

/-- Hereditary spectral bounds under `Optimization.dfpInvUpdate` (`eq:DFP_update`). -/
theorem exists_hasSpectralBounds_dfpInvUpdate {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Matrix κ κ ℝ} {μ γ : ℝ} (hC : HasSpectralBounds C μ γ)
    {s y : EuclideanSpace ℝ κ} (hy0 : y ≠ 0) (hsy : 0 < ⟪s, y⟫_ℝ) :
    ∃ μ' γ' : ℝ, HasSpectralBounds (Optimization.dfpInvUpdate C s.ofLp y.ofLp) μ' γ' := by
  have hy_lp : y.ofLp ≠ 0 := fun h ↦ hy0 (WithLp.ofLp_injective 2 h)
  have hdot : 0 < s.ofLp ⬝ᵥ y.ofLp := by
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hsy
  exact hasSpectralBounds_of_posDef (Optimization.posDef_dfpInvUpdate hC.posDef hy_lp hdot)

/-- Hereditary spectral bounds under `Optimization.bfgsUpdate`
(`sections/distributed_constrained_optimization.tex`). -/
theorem exists_hasSpectralBounds_bfgsUpdate {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} {μ γ : ℝ} (hB : HasSpectralBounds B μ γ)
    {s y : EuclideanSpace ℝ κ} (hs0 : s ≠ 0) (hys : 0 < ⟪y, s⟫_ℝ) :
    ∃ μ' γ' : ℝ, HasSpectralBounds (Optimization.bfgsUpdate B s.ofLp y.ofLp) μ' γ' := by
  have hs_lp : s.ofLp ≠ 0 := fun h ↦ hs0 (WithLp.ofLp_injective 2 h)
  have hdot : 0 < y.ofLp ⬝ᵥ s.ofLp := by
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hys
  exact hasSpectralBounds_of_posDef (Optimization.posDef_bfgsUpdate hB.posDef hs_lp hdot)

/-- Hereditary spectral bounds under `Optimization.dfpUpdate`
(`sections/distributed_constrained_optimization.tex`). -/
theorem exists_hasSpectralBounds_dfpUpdate {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} {μ γ : ℝ} (hB : HasSpectralBounds B μ γ)
    {s y : EuclideanSpace ℝ κ} (hsy : 0 < ⟪s, y⟫_ℝ) :
    ∃ μ' γ' : ℝ, HasSpectralBounds (Optimization.dfpUpdate B s.ofLp y.ofLp) μ' γ' := by
  have hdot : 0 < s.ofLp ⬝ᵥ y.ofLp := by
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hsy
  exact hasSpectralBounds_of_posDef (Optimization.posDef_dfpUpdate hB.posDef hdot)

/-- Inverse duality connecting EC-DQN primal Hessian updates (`B⁺`) and unconstrained DQN
inverse Hessian updates (`C⁺ = (B⁺)⁻¹`) for BFGS and DFP. -/
theorem bfgs_dfp_inv_duality_bridges {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} {μ γ : ℝ} (hB : HasSpectralBounds B μ γ)
    {s y : EuclideanSpace ℝ κ} (hs0 : s ≠ 0) (hy0 : y ≠ 0) (hys : 0 < ⟪y, s⟫_ℝ) :
    (Optimization.bfgsUpdate B s.ofLp y.ofLp)⁻¹ = Optimization.bfgsInvUpdate B⁻¹ s.ofLp y.ofLp ∧
      (Optimization.dfpUpdate B s.ofLp y.ofLp)⁻¹ = Optimization.dfpInvUpdate B⁻¹ s.ofLp y.ofLp := by
  have hs_lp : s.ofLp ≠ 0 := fun h ↦ hs0 (WithLp.ofLp_injective 2 h)
  have hy_lp : y.ofLp ≠ 0 := fun h ↦ hy0 (WithLp.ofLp_injective 2 h)
  have hdot1 : 0 < y.ofLp ⬝ᵥ s.ofLp := by
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hys
  have hdot2 : 0 < s.ofLp ⬝ᵥ y.ofLp := by rwa [dotProduct_comm]
  exact ⟨Optimization.inv_bfgsUpdate hB.posDef hs_lp hdot1,
    Optimization.inv_dfpUpdate hB.posDef hy_lp hdot2⟩

end QuasiNewtonBridges

/-! ### 2. Joint Non-Vacuity Witnesses on a Non-Complete Connected Graph -/

section JointNonVacuityWitnesses

/-- Connected non-complete 3-agent path graph `0 — 1 — 2` on `Fin 3`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by omega⟩

theorem path3Graph_connected : path3Graph.Connected := by
  refine ⟨fun i j ↦ ?_⟩
  have h01 : path3Graph.Adj 0 1 := Or.inl rfl
  have h12 : path3Graph.Adj 1 2 := Or.inl rfl
  fin_cases i <;> fin_cases j
  · exact ⟨.nil⟩
  · exact ⟨.cons h01 .nil⟩
  · exact ⟨.cons h01 (.cons h12 .nil)⟩
  · exact ⟨.cons h01.symm .nil⟩
  · exact ⟨.nil⟩
  · exact ⟨.cons h12 .nil⟩
  · exact ⟨.cons h12.symm (.cons h01.symm .nil)⟩
  · exact ⟨.cons h12.symm .nil⟩
  · exact ⟨.nil⟩

theorem path3Graph_not_complete : ¬ path3Graph.Adj 0 2 := by
  dsimp [path3Graph]; omega

private lemma quad_hasFDerivAt {κ : Type*} [Fintype κ] (c x : EuclideanSpace ℝ κ) :
    HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) (innerSL ℝ (x - c)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hid : (fun h : EuclideanSpace ℝ κ ↦
      (1 / 2 : ℝ) * ‖(x + h) - c‖ ^ 2 - (1 / 2 : ℝ) * ‖x - c‖ ^ 2 - (innerSL ℝ (x - c)) h) =
      fun h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    ext h
    have hsplit : x + h - c = (x - c) + h := by abel
    rw [hsplit, norm_add_sq_real, innerSL_apply_apply]
    ring
  rw [hid, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ κ) (by linarith : 0 < 2 * ε)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

private lemma quad_convexOn {κ : Type*} [Fintype κ] (c : EuclideanSpace ℝ κ) :
    ConvexOn ℝ Set.univ (fun y ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hid : ∀ u v : EuclideanSpace ℝ κ,
      a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := fun u v ↦ by
    have ha1 : a = 1 - b := by linarith
    subst ha1
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    ring
  have hsub : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc (a • x + b • y) - c = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, hsub]
  have hnn : 0 ≤ a * b * ‖(x - c) - (y - c)‖ ^ 2 := by positivity
  linarith only [hid (x - c) (y - c), hnn]

private lemma quad_strongConvexOn {κ : Type*} [Fintype κ] (c : EuclideanSpace ℝ κ) :
    StrongConvexOn Set.univ (1 : ℝ) (fun y ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun y : EuclideanSpace ℝ κ ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2 - 1 / 2 * ‖y‖ ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * ‖c‖ ^ 2 - ⟪y, c⟫_ℝ := by
    ext y
    have hsplit : y - c = y + (-c) := sub_eq_add_neg y c
    rw [hsplit, norm_add_sq_real, norm_neg, inner_neg_right]
    ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
  nlinarith

private lemma quad_tendsto_cobounded {κ : Type*} [Fintype κ] (c : EuclideanSpace ℝ κ) :
    Filter.Tendsto (fun y ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2)
      (Bornology.cobounded (EuclideanSpace ℝ κ)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [Filter.tendsto_atTop.mp (tendsto_norm_cobounded_atTop (E := EuclideanSpace ℝ κ))
    (Real.sqrt (max (2 * M) 0) + ‖c‖)] with x hx
  have hlow : Real.sqrt (max (2 * M) 0) ≤ ‖x - c‖ := by
    have htri := norm_le_norm_sub_add x c
    linarith
  have hsq : max (2 * M) 0 ≤ ‖x - c‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlow 2
    rwa [Real.sq_sqrt (le_max_right _ _)] at h1
  linarith [le_max_left (2 * M) 0]

theorem quad_isSmoothConvexCoercive {ι κ : Type*} [Fintype κ]
    (c : ι → EuclideanSpace ℝ κ) :
    IsSmoothConvexCoercive (fun i x ↦ (1 / 2 : ℝ) * ‖x - c i‖ ^ 2) (fun i x ↦ x - c i)
      (fun _ ↦ (1 : ℝ)) := by
  rw [isSmoothConvexCoercive_iff]
  intro i
  refine ⟨quad_convexOn (c i), quad_tendsto_cobounded (c i), zero_lt_one, ?_⟩
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, quad_hasFDerivAt (c i), fun x y ↦ ?_⟩
  rw [one_mul, show (x - c i) - (y - c i) = x - y by abel]

theorem hasSpectralBounds_one {κ : Type*} [Fintype κ] [DecidableEq κ] :
    HasSpectralBounds (1 : Matrix κ κ ℝ) 1 1 := by
  rw [hasSpectralBounds_iff]
  refine ⟨Matrix.isSymm_one, zero_lt_one, le_rfl, fun u ↦ ?_⟩
  have h1 : (1 : Matrix κ κ ℝ).toEuclideanLin u = u := WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
  rw [h1, real_inner_self_eq_norm_sq, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- Distinct 2D target centers for the three agents on `path3Graph`. -/
def path3Centers : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![2, 2]

private noncomputable def dqnWitnessSeq (W : Matrix (Fin 3) (Fin 3) ℝ)
    (g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x0 : AgentState (Fin 3) (Fin 2)) (α_const : ℝ) :
    ℕ → AgentState (Fin 3) (Fin 2) × AgentState (Fin 3) (Fin 2) ×
      AgentState (Fin 3) (Fin 2) × AgentState (Fin 3) (Fin 2)
  | 0 =>
    let v0 := jointGrad g x0
    let d0 := WithLp.toLp 2 fun i ↦ -v0 i
    let z0 := kronIdMap W d0
    (x0, v0, z0, d0)
  | k + 1 =>
    let prev := dqnWitnessSeq W g x0 α_const k
    let xk := prev.1; let vk := prev.2.1; let zk := prev.2.2.1
    let xnext := kronIdMap W (xk + scaleAgents (fun _ ↦ α_const) zk)
    let vnext := kronIdMap W (vk + jointGrad g xnext - jointGrad g xk)
    let dnext := WithLp.toLp 2 fun i ↦ -vnext i
    let znext := kronIdMap W dnext
    (xnext, vnext, znext, dnext)

/-- **Joint non-vacuity witness for unconstrained DQN** (`Lemma 1`, `Corollary 1`, `Theorem 1`,
`Theorem 2`): on the connected non-complete `Fin 3` graph `path3Graph` with Metropolis–Hastings
mixing weights `W = metropolisHastingsMatrix path3Graph 1`, heterogeneous 2D quadratic objectives,
non-zero initial agent disagreement, and `α_const = dqnStepBound / 2`, all standing hypotheses of
DQN hold simultaneously and the iterates converge to consensus and global optimality. -/
theorem dqn_nonvacuity_path3 :
    let W := metropolisHastingsMatrix path3Graph 1
    let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ (1 / 2 : ℝ) * ‖x - path3Centers i‖ ^ 2
    let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i x ↦ x - path3Centers i
    let α_const := dqnStepBound (mixingRate W) 1 1 1 1 3 / 2
    ∃ (x v z d : ℕ → AgentState (Fin 3) (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 2)),
      IsCompatibleMixing path3Graph W ∧
      IsConsensusMixing W ∧
      IsSmoothConvexCoercive f g (fun _ ↦ 1) ∧
      IsDQNSequence W g x v z d (fun _ _ ↦ 1) (fun _ _ ↦ α_const) ∧
      IsBoundedStepSchedule (fun (_ : ℕ) (_ : Fin 3) ↦ α_const) α_const 1 ∧
      IsMinOn (aggAvgObj f) Set.univ xStar ∧
      Tendsto (fun k ↦ ‖agentDisagreement (x k)‖) atTop (nhds 0) ∧
      Tendsto (fun k ↦ ‖agentMean (v k)‖) atTop (nhds 0) ∧
      Tendsto (fun k ↦ jointObj f (x k)) atTop (nhds (aggSumObj f xStar)) := by
  intro W f g α_const
  have hcomp : IsCompatibleMixing path3Graph W := isCompatibleMixing_metropolisHastings _ _
  have hWds : W ∈ doublyStochastic ℝ (Fin 3) :=
    mem_doublyStochastic_metropolisHastings _ zero_lt_one
  have hWlam : mixingRate W < 1 :=
    mixingRate_metropolisHastings_lt_one path3Graph path3Graph_connected zero_lt_one
  have hW : IsConsensusMixing W := (isConsensusMixing_iff W).mpr ⟨hWds, hWlam⟩
  have hf : IsSmoothConvexCoercive f g (fun _ ↦ 1) := quad_isSmoothConvexCoercive path3Centers
  have hsb_pos : 0 < dqnStepBound (mixingRate W) 1 1 1 1 (Fintype.card (Fin 3)) :=
    dqnStepBound_pos (mixingRate_nonneg W) hWlam zero_le_one zero_lt_one zero_le_one le_rfl
      (Fintype.card (Fin 3))
  have hα0 : 0 < α_const := half_pos hsb_pos
  have hα_lt : α_const < dqnStepBound (mixingRate W) 1 1 1 1 (Fintype.card (Fin 3)) :=
    half_lt_self hsb_pos
  have hα : IsBoundedStepSchedule (fun (_ : ℕ) (_ : Fin 3) ↦ α_const) α_const 1 :=
    isBoundedStepSchedule_const hα0
  have hC : ∀ (k : ℕ) (i : Fin 3), HasSpectralBounds (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 :=
    fun _ _ ↦ hasSpectralBounds_one
  let x0 : AgentState (Fin 3) (Fin 2) := WithLp.toLp 2 path3Centers
  let seq := dqnWitnessSeq W g x0 α_const
  let x : ℕ → AgentState (Fin 3) (Fin 2) := fun k ↦ (seq k).1
  let v : ℕ → AgentState (Fin 3) (Fin 2) := fun k ↦ (seq k).2.1
  let z : ℕ → AgentState (Fin 3) (Fin 2) := fun k ↦ (seq k).2.2.1
  let d : ℕ → AgentState (Fin 3) (Fin 2) := fun k ↦ (seq k).2.2.2
  have hdqn : IsDQNSequence W g x v z d (fun _ _ ↦ 1) (fun _ _ ↦ α_const) := by
    rw [isDQNSequence_iff]
    refine ⟨rfl, rfl, fun k i ↦ ?_, fun k ↦ rfl, fun k ↦ rfl, fun k ↦ rfl⟩
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin ((v k).ofLp i) = (v k).ofLp i :=
      WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
    rw [h1]
    cases k <;> rfl
  obtain ⟨xStar, _, hxStar⟩ :=
    exists_isMinOn_of_continuous_coercive ⟨0, Set.mem_univ _⟩ isClosed_univ
      (hasLipschitzGrad_aggAvgObj hf zero_le_one (fun _ ↦ le_rfl)).continuous
      (tendsto_aggAvgObj_cobounded hf)
  exact ⟨x, v, z, d, xStar, hcomp, hW, hf, hdqn, hα, hxStar,
    (tendsto_disagreement_zero hW hf (fun _ ↦ le_rfl) hdqn hC hα hα_lt).1,
    tendsto_mean_v_zero hW hf (fun _ ↦ le_rfl) hdqn hC hα hα_lt,
    (tendsto_jointObj_eq_sum_min hW hf (fun _ ↦ le_rfl) hdqn hC hα hα_lt hxStar).2⟩

private noncomputable def ecdqnWitnessSeq (W : Matrix (Fin 3) (Fin 3) ℝ)
    (A : Matrix (Fin 1) (Fin 2) ℝ)
    (b : EuclideanSpace ℝ (Fin 1))
    (g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x0 : AgentState (Fin 3) (Fin 2)) (α : ℕ → Fin 3 → ℝ) :
    ℕ → AgentState (Fin 3) (Fin 2) × AgentState (Fin 3) (Fin 2) ×
      AgentState (Fin 3) (Fin 2) × AgentState (Fin 3) (Fin 2) ×
      (Fin 3 → EuclideanSpace ℝ (Fin 1))
  | 0 => (x0, jointGrad g x0, 0, 0, fun _ ↦ 0)
  | k + 1 =>
    let prev := ecdqnWitnessSeq W A b g x0 α k
    let xk := prev.1; let vk := prev.2.1
    let sol := fun i ↦ kktSchurStep (1 : Matrix (Fin 2) (Fin 2) ℝ) A b (xk i) (vk i)
    let dxk : AgentState (Fin 3) (Fin 2) := WithLp.toLp 2 fun i ↦ (sol i).1
    let dk := kronIdMap W dxk
    let xnext := kronIdMap W (xk + scaleAgents (α k) dk)
    let vnext := kronIdMap W (vk + jointGrad g xnext - jointGrad g xk)
    (xnext, vnext, dxk, dk, fun i ↦ (sol i).2)

private lemma ecdqnWitness_isSeq (W : Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ)
    (hA : Function.Injective Aᵀ.mulVec) (b : EuclideanSpace ℝ (Fin 1))
    (g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x0 : AgentState (Fin 3) (Fin 2)) (α : ℕ → Fin 3 → ℝ) :
    let seq := ecdqnWitnessSeq W A b g x0 α
    let x : ℕ → AgentState (Fin 3) (Fin 2) := fun k ↦ (seq k).1
    let v : ℕ → AgentState (Fin 3) (Fin 2) := fun k ↦ (seq k).2.1
    let dx : ℕ → AgentState (Fin 3) (Fin 2) := fun k ↦
      WithLp.toLp 2 fun i ↦ (kktSchurStep 1 A b (x k i) (v k i)).1
    let d : ℕ → AgentState (Fin 3) (Fin 2) := fun k ↦ kronIdMap W (dx k)
    let β : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1) := fun k i ↦ match k with
      | 0 => 0
      | k + 1 => (kktSchurStep 1 A b (x k i) (v k i)).2
    IsECDQNSequence W A b g x v dx d β (fun _ _ ↦ 1) α := by
  intro seq x v dx d β
  rw [isECDQNSequence_iff]
  refine ⟨rfl, fun k i ↦ ?_, fun k ↦ rfl, fun k ↦ rfl, fun k ↦ rfl⟩
  change IsLocalKKTStep 1 A b (x k i) (v k i)
    (kktSchurStep 1 A b (x k i) (v k i)).1 (kktSchurStep 1 A b (x k i) (v k i)).2
  exact isLocalKKTStep_kktSchurStep hasSpectralBounds_one hA b (x k i) (v k i)

theorem rankOneRow_injective_transpose :
    Function.Injective (!![(1 : ℝ), 1]ᵀ).mulVec := by
  intro u v huv
  ext i
  fin_cases i
  simpa [Matrix.mulVec, dotProduct] using congrFun huv 0

/-- **Joint non-vacuity witness for constrained EC-DQN** (`Theorem 3`): on `path3Graph` with
Metropolis–Hastings weights `W`, heterogeneous 2D quadratic objectives `f i`, full row-rank
constraint `x₀ + x₁ = 2`, genuinely heterogeneous per-agent step sizes (`α_het 0 0 ≠ α_het 0 2`),
and infeasible initialization `x 0 = 0`, all standing hypotheses of `ecdqn_convergence` and
`ecdqn_convergence_of_unique_min` hold simultaneously and all agents converge to the unique KKT
solution. -/
theorem ecdqn_nonvacuity_path3 :
    let W := metropolisHastingsMatrix path3Graph 1
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ (1 / 2 : ℝ) * ‖x - path3Centers i‖ ^ 2
    let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i x ↦ x - path3Centers i
    let αmax := ecdqnStepBound (mixingRate W) 1 1 1 2 3 / 2
    let α_het : ℕ → Fin 3 → ℝ := fun _ i ↦ match i with
      | 0 => αmax / 2
      | 1 => 3 * αmax / 4
      | 2 => αmax
    IsConsensusMixing W ∧
    IsSmoothConvexCoercive f g (fun _ ↦ 1) ∧
    Function.Injective Aᵀ.mulVec ∧
    IsBoundedStepSchedule α_het αmax 2 ∧
    α_het 0 0 ≠ α_het 0 2 ∧
    ∃ (x v dx d : ℕ → AgentState (Fin 3) (Fin 2)) (β : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1))
        (xStar : EuclideanSpace ℝ (Fin 2)) (βStar : EuclideanSpace ℝ (Fin 1)),
      IsECDQNSequence W A b g x v dx d β (fun _ _ ↦ 1) α_het ∧
      A.toEuclideanLin (x 0 0) ≠ b ∧
      IsConstrainedKKT g A b xStar βStar ∧
      (∀ i, Tendsto (fun k ↦ x k i) atTop (nhds xStar)) ∧
      (∀ i, Tendsto (fun k ↦ β (k + 1) i) atTop (nhds ((3 : ℝ)⁻¹ • βStar))) ∧
      Tendsto (fun k ↦ jointObj f (x k)) atTop (nhds (aggSumObj f xStar)) := by
  intro W A b f g αmax α_het
  have hWds : W ∈ doublyStochastic ℝ (Fin 3) :=
    mem_doublyStochastic_metropolisHastings _ zero_lt_one
  have hWlam : mixingRate W < 1 :=
    mixingRate_metropolisHastings_lt_one path3Graph path3Graph_connected zero_lt_one
  have hW : IsConsensusMixing W := (isConsensusMixing_iff W).mpr ⟨hWds, hWlam⟩
  have hf : IsSmoothConvexCoercive f g (fun _ ↦ 1) := quad_isSmoothConvexCoercive path3Centers
  have hStrong : StrongConvexOn Set.univ 1 (aggAvgObj f) := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ aggAvgObj f x - 1 / 2 * ‖x‖ ^ 2) =
        fun x ↦ (3 : ℝ)⁻¹ * ∑ i : Fin 3, (f i x - 1 / 2 * ‖x‖ ^ 2) := by
      ext x
      rw [aggAvgObj_def]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [heq]
    have hsum_cvx : ConvexOn ℝ Set.univ (fun x ↦ ∑ i : Fin 3, (f i x - 1 / 2 * ‖x‖ ^ 2)) := by
      have hi : ∀ i : Fin 3, ConvexOn ℝ Set.univ (fun x ↦ f i x - 1 / 2 * ‖x‖ ^ 2) := fun i ↦
        (strongConvexOn_iff_convex.mp (quad_strongConvexOn (path3Centers i)))
      have hs : (fun x ↦ ∑ i : Fin 3, (f i x - 1 / 2 * ‖x‖ ^ 2)) =
          (fun x ↦ f 0 x - 1 / 2 * ‖x‖ ^ 2) +
            ((fun x ↦ f 1 x - 1 / 2 * ‖x‖ ^ 2) + (fun x ↦ f 2 x - 1 / 2 * ‖x‖ ^ 2)) := by
        ext x; simp only [Pi.add_apply, Fin.sum_univ_three]; ring
      rw [hs]; exact (hi 0).add ((hi 1).add (hi 2))
    exact hsum_cvx.smul (by norm_num)
  have hA : Function.Injective Aᵀ.mulVec := rankOneRow_injective_transpose
  have hB : ∀ (k : ℕ) (i : Fin 3), HasSpectralBounds (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 :=
    fun _ _ ↦ hasSpectralBounds_one
  have hsb_pos : 0 < ecdqnStepBound (mixingRate W) 1 1 1 2 (Fintype.card (Fin 3)) :=
    ecdqnStepBound_pos (mixingRate_nonneg W) hWlam zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by decide)
  have hαmax_pos : 0 < αmax := half_pos hsb_pos
  have hαmax_lt : αmax < ecdqnStepBound (mixingRate W) 1 1 1 2 (Fintype.card (Fin 3)) :=
    half_lt_self hsb_pos
  have hα_sched : IsBoundedStepSchedule α_het αmax 2 := by
    rw [isBoundedStepSchedule_iff]
    refine ⟨hαmax_pos, by norm_num, fun _ i ↦ ?_, fun _ ↦ ?_⟩
    · fin_cases i <;> constructor <;> dsimp only [α_het] <;> linarith only [hαmax_pos]
    · rw [meanStepSize_def, Fintype.card_fin, Fin.sum_univ_three]
      dsimp only [α_het]; linarith only [hαmax_pos]
  have hα_ne : α_het 0 0 ≠ α_het 0 2 := by
    dsimp only [α_het]; linarith only [hαmax_pos]
  have huniq : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      A.toEuclideanLin x₁ = b → IsMinOn (aggSumObj f) {y | A.toEuclideanLin y = b} x₁ →
      A.toEuclideanLin x₂ = b → IsMinOn (aggSumObj f) {y | A.toEuclideanLin y = b} x₂ →
      x₁ = x₂ := by
    obtain ⟨x₀, β₀, _, hu₀⟩ := existsUnique_constrainedMin_strongConvex hf zero_lt_one hStrong hA b
    have hfg := fun i ↦ ((isSmoothConvexCoercive_iff f g (fun _ ↦ 1)).mp hf i).2.2.2
    intro x₁ x₂ hf1 hm1 hf2 hm2
    obtain ⟨β₁, hk1, _⟩ := existsUnique_isConstrainedKKT_of_isMinOn hfg hA hf1 hm1
    obtain ⟨β₂, hk2, _⟩ := existsUnique_isConstrainedKKT_of_isMinOn hfg hA hf2 hm2
    exact (hu₀ x₁ β₁ hk1).1.trans (hu₀ x₂ β₂ hk2).1.symm
  let x0_inf : AgentState (Fin 3) (Fin 2) := 0
  have hInf0 : A.toEuclideanLin (x0_inf 0) ≠ b := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [x0_inf, A, b] at h0
  let x := fun k ↦ (ecdqnWitnessSeq W A b g x0_inf α_het k).1
  let v := fun k ↦ (ecdqnWitnessSeq W A b g x0_inf α_het k).2.1
  let dx : ℕ → AgentState (Fin 3) (Fin 2) := fun k ↦
    WithLp.toLp 2 fun i ↦ (kktSchurStep 1 A b (x k i) (v k i)).1
  let d : ℕ → AgentState (Fin 3) (Fin 2) := fun k ↦ kronIdMap W (dx k)
  let β : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1) := fun k i ↦ match k with
    | 0 => 0
    | k + 1 => (kktSchurStep 1 A b (x k i) (v k i)).2
  have hseq := ecdqnWitness_isSeq W A hA b g x0_inf α_het
  obtain ⟨xStar, βStar, hKKT, _, _, hx_tend, _, _, _, hβ_tend, hJoint_tend⟩ :=
    ecdqn_convergence_of_unique_min hW hf zero_lt_one (fun _ ↦ le_rfl) hA hseq hB
      hα_sched hαmax_lt huniq
  refine ⟨hW, hf, hA, hα_sched, hα_ne, x, v, dx, d, β, xStar, βStar, hseq, hInf0, hKKT,
    hx_tend, ?_, hJoint_tend⟩
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using hβ_tend

end JointNonVacuityWitnesses

end

end Papers.arxiv_2402_06778
