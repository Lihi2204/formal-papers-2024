module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Lorenzo Giambagli,
   Riccardo Muolo, Ginestra Bianconi, "Global Topological Dirac Synchronization",
   arXiv:2410.15338 (v1), https://arxiv.org/abs/2410.15338, DOI:
   https://doi.org/10.1088/2632-072X/add0fe. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_2410_15338.CubicalTorus
public import Papers.arxiv_2410_15338.DiracComplex
public import Papers.arxiv_2410_15338.GTDSDynamics
public import Papers.arxiv_2410_15338.GTDSLinearization
public import Papers.arxiv_2410_15338.StuartLandau
public import Papers.arxiv_2410_15338.TorusComplexes

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FinCases
import Papers.arxiv_2410_15338.BlockMatrixSpectrum
import Papers.arxiv_2410_15338.StuartLandauAsymptotics

/-!
# End-to-End GTDS Witnesses: Stodola vs. Routh–Hurwitz, Graphs, and Torus Complexes

This module formalizes concrete, non-degenerate witnesses and end-to-end applications of the
Global Topological Dirac Synchronization (GTDS) theory from
Carletti–Giambagli–Muolo–Bianconi, *Global Topological Dirac Synchronization*
(`arXiv:2410.15338v1`), under standard Lean axioms:

1. **Stodola vs. Routh–Hurwitz & discrete-spectrum MSF sufficiency** (`sec:ApC`, Sec. 7.2):
   - `isHurwitzStable_stodola_necessary`: every `4 × 4` Hurwitz-stable real matrix satisfies
     all four Stodola positivity conditions (`a₁, a₂, a₃, a₄ > 0`).
   - `stodola_necessary_not_sufficient_witness`: at the Figure 2 left parameters beyond
     `√192` (`b = 20`), all four Stodola inequalities hold while `slModeMatrix` fails
     Hurwitz stability and has a characteristic root with positive real part.
   - `discrete_spectrum_msf_sufficient`: singular-mode projection (`slModeVec`) combines
     `gtdsSingularPair_hodgeLaplacian`, `hasDerivAt_slModeVec_of_linearizedPolar`, and
     `Matrix.IsHurwitzStable` exponential decay even when `slModeMatrix` is unstable at
     other coupling values `b`.
2. **`K = 1` Eulerian graph witness and real nonlinear GTDS trajectory**:
   - `cycleFourGraph` (`0-1-2-3-0`) vs. `pathFourGraph` (`0-1-2-3`):
     `cycleFourGraph_exists_gtdsSignVec` vs. `pathFourGraph_not_exists_gtdsSignVec`.
   - Real `Fin 2 → ℝ` odd Stuart–Landau vector field (`slRealField`, `slRealField_odd`)
     yielding an explicit nonconstant periodic `IsGTDSTrajectory` on `cycleFourGraph`
     (`cycleFourGraph_sl_gtdsTrajectory_witness`).
3. **Figures 2, 6, 7, 8 and 3D cubical torus witnesses**:
   - `fig2_msf_intervals_witness`: exact MSF stability intervals in both panels of Figure 2.
   - `fig6_sltt_eight_witness`: `8 × 8` SLTT (`64` nodes, `128` edges, `64` squares),
     all nonzero eigenvalues of `L₀, L₁^{down}, L₁^{up}, L₂` lie in `(0, 8] ⊆ (0, 192)`.
   - `fig7_fig8_wtt_five_witness` & `fig8_caption_vs_plot_mode_witness`: `5 × 5` WTT
     (`25` nodes, `75` edges, `50` triangles), unweighted impossibility vs. `(4, 4, 1)` GTDS
     stability on `(0, 36] ⊆ (0, 192)`, plus proof that the Figure 8 caption parameter
     `μ₀.im = -1.5` makes mode `(1, 0)` unstable (`slB2Max < 5 < wttEig₀ 5 4 4 1 (1, 0)`).
   - `cubicalTorus_3d_gtds_witness`: `K = 3, L = 4` cubical `3`-torus all-degree GTDS
     kernel condition and explicit periodic nonlinear Stuart–Landau GTDS trajectory.

## Source correspondence

- `Global_Dirac_resubmission_final.tex` (`arXiv:2410.15338v1`):
  Sec. 7.1–7.3, Conclusions, and App. C.
-/

public section

noncomputable section

open Filter Matrix Polynomial
open scoped Topology

namespace Papers.arxiv_2410_15338

/-! ### 1. Appendix C Stodola vs. Routh–Hurwitz and Discrete-Spectrum Sufficiency -/

section StodolaAndDiscreteMSF

/-- Every `4 × 4` Hurwitz-stable real matrix satisfies the four Stodola positivity conditions
`-M.trace > 0`, `M.principalMinorSum 2 > 0`, `-M.principalMinorSum 3 > 0`, and `M.det > 0`. -/
theorem isHurwitzStable_stodola_necessary (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M.IsHurwitzStable) :
    0 < -M.trace ∧ 0 < M.principalMinorSum 2 ∧
      0 < -M.principalMinorSum 3 ∧ 0 < M.det := by
  rw [Matrix.isHurwitzStable_fin_four_iff_minimal] at hM
  rcases hM with ⟨htr, hm3, hdet, hH3⟩
  have htr_m3 : 0 < M.trace * M.principalMinorSum 3 := mul_pos_of_neg_of_neg htr hm3
  have hrhs : 0 < (M.trace * M.principalMinorSum 3) * M.principalMinorSum 2 := by
    have htr2_det : 0 < M.trace ^ 2 * M.det := mul_pos (sq_pos_of_neg htr) hdet
    have hm3_sq : 0 ≤ M.principalMinorSum 3 ^ 2 := sq_nonneg _
    linarith [show M.trace * M.principalMinorSum 2 * M.principalMinorSum 3 =
      (M.trace * M.principalMinorSum 3) * M.principalMinorSum 2 by ring]
  exact ⟨neg_pos.mpr htr, (mul_pos_iff_of_pos_left htr_m3).mp hrhs, neg_pos.mpr hm3, hdet⟩

private theorem slFig2Left_isHurwitzStable_iff {b : ℝ} :
    (slModeMatrix (⟨0.2, 0.3⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).im
      ⟨1, -0.5⟩ ⟨-0.5, -0.24⟩ b).IsHurwitzStable ↔ b ^ 2 ∈ Set.Ioo 0 192 := by
  have hσ : (0 : ℝ) < (⟨0.2, 0.3⟩ : ℂ).re := by norm_num
  have hβ : (⟨1, 1.1⟩ : ℂ).re ≠ 0 := by norm_num
  have hc1 : slC1 ⟨1, 1.1⟩ ⟨1, -0.5⟩ ⟨-0.5, -0.24⟩ < 0 := by rw [slC1_def]; norm_num
  have hmim : (0 : ℝ) < (⟨1, -0.5⟩ : ℂ).im * (⟨-0.5, -0.24⟩ : ℂ).im := by norm_num
  have him : ((⟨1, -0.5⟩ : ℂ) * ⟨-0.5, -0.24⟩).im ≠ 0 := by
    simp [Complex.mul_im]; norm_num
  have hmax : slB2Max (⟨0.2, 0.3⟩ : ℂ).re ⟨1, -0.5⟩ ⟨-0.5, -0.24⟩ = 192 := by
    rw [slB2Max_def]; simp [Complex.mul_im]; norm_num
  rw [isHurwitzStable_slModeMatrix_iff_of_slC1_neg hσ hβ hc1 hmim him, hmax]

/-- Witness showing Stodola's criterion is necessary but not sufficient for `4 × 4` Hurwitz
stability: at Figure 2 left parameters with `b = 20` (`b ^ 2 = 400 > 192`), all four
coefficients `a₁, a₂, a₃, a₄` are strictly positive, yet `slModeMatrix` is not Hurwitz-stable
and admits a characteristic root with strictly positive real part. -/
theorem stodola_necessary_not_sufficient_witness :
    let σ : ℂ := ⟨0.2, 0.3⟩
    let β : ℂ := ⟨1, 1.1⟩
    let μ₀ : ℂ := ⟨1, -0.5⟩
    let μ₁ : ℂ := ⟨-0.5, -0.24⟩
    let b : ℝ := 20
    0 < slA1 σ.re ∧
      0 < slA2 σ.re μ₀ μ₁ b ∧
      0 < slA3 σ.re β.re β.im μ₀ μ₁ b ∧
      0 < slA4 σ.re β.re β.im μ₀ μ₁ b ∧
      ¬ (slModeMatrix σ.re β.re β.im μ₀ μ₁ b).IsHurwitzStable ∧
      ∃ z : ℂ, aeval z (slModeMatrix σ.re β.re β.im μ₀ μ₁ b).charpoly = 0 ∧ 0 < z.re := by
  dsimp only
  have hσ : (0 : ℝ) < (⟨0.2, 0.3⟩ : ℂ).re := by norm_num
  have hβ : (⟨1, 1.1⟩ : ℂ).re ≠ 0 := by norm_num
  have ha1 : 0 < slA1 (⟨0.2, 0.3⟩ : ℂ).re := by rw [slA1_def]; norm_num
  have ha2 : 0 < slA2 (⟨0.2, 0.3⟩ : ℂ).re ⟨1, -0.5⟩ ⟨-0.5, -0.24⟩ 20 := by
    rw [slA2_def]; simp [Complex.mul_re]; norm_num
  have ha3 : 0 < slA3 (⟨0.2, 0.3⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).im
      ⟨1, -0.5⟩ ⟨-0.5, -0.24⟩ 20 := by
    rw [slA3_def]; simp [Complex.mul_re, Complex.mul_im]; norm_num
  have ha4 : 0 < slA4 (⟨0.2, 0.3⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).im
      ⟨1, -0.5⟩ ⟨-0.5, -0.24⟩ 20 := by
    rw [slA4_def, slC1_def]; simp [Complex.normSq_apply]; norm_num
  have hnot : ¬ (slModeMatrix (⟨0.2, 0.3⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).im
      ⟨1, -0.5⟩ ⟨-0.5, -0.24⟩ 20).IsHurwitzStable := by
    rw [slFig2Left_isHurwitzStable_iff, Set.mem_Ioo]; norm_num
  have hh3 : slH3 (⟨0.2, 0.3⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).im
      ⟨1, -0.5⟩ ⟨-0.5, -0.24⟩ 20 ≠ 0 := by
    rw [slH3_eq_sq_poly hβ, slH3Lin_def, slH3Quad_def]
    simp [Complex.normSq_apply, Complex.mul_im]; norm_num
  exact ⟨ha1, ha2, ha3, ha4, hnot,
    exists_re_pos_root_slModeMatrix_of_not_isHurwitzStable hσ hβ ha4.ne' hh3 hnot⟩

/-- `slModeMatrix`'s characteristic polynomial depends polynomially on `b ^ 2`, via
`slModeMatrix_eq_fromBlocks` and `exists_charpoly_blockPerturbMatrix_eq_map_eval_sq`. -/
theorem slModeMatrix_charpoly_eq_map_eval_sq (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    ∃ Q : Polynomial ℝ[X], ∀ b : ℝ,
      (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly = Q.map (evalRingHom (b ^ 2)) := by
  obtain ⟨Q, hQ⟩ := exists_charpoly_blockPerturbMatrix_eq_map_eval_sq
    (slLocalJacobian σ_re β_re β_im) (slCouplingBlock μ₀) (slCouplingBlock μ₁)
    (slLocalJacobian σ_re β_re β_im)
  refine ⟨Q, fun b ↦ ?_⟩
  rw [slModeMatrix_eq_fromBlocks, Matrix.charpoly_reindex]
  exact hQ b

/-- Transfer of Hurwitz stability of `slModeMatrix` across equal `b ^ 2` values. -/
theorem isHurwitzStable_slModeMatrix_of_sq_eq {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ} {b₁ b₂ : ℝ} (hsq : b₁ ^ 2 = b₂ ^ 2)
    (h : (slModeMatrix σ_re β_re β_im μ₀ μ₁ b₁).IsHurwitzStable) :
    (slModeMatrix σ_re β_re β_im μ₀ μ₁ b₂).IsHurwitzStable := by
  rwa [isHurwitzStable_slModeMatrix_iff_b2_interval hσ hβ, ← hsq,
    ← isHurwitzStable_slModeMatrix_iff_b2_interval hσ hβ]

/-- **Discrete-spectrum MSF sufficiency**: if a singular mode `(ψ₀, ψ₁)` with singular value `b`
yields a Hurwitz-stable `4 × 4` mode Jacobian `slModeMatrix σ.re β.re β.im μ₀ μ₁ b`, then
`(ψ₀, ψ₁)` is a Hodge Laplacian eigenvector pair for `b ^ 2` and the projected linearized polar
mode `(ρ̂, θ̂, η̂, φ̂) = slModeVec ψ₀ ψ₁ ρ θ η φ` satisfies the mode ODE, decays
exponentially, and tends to `0` at `atTop` (even if `slModeMatrix` is unstable at other
coupling parameters `b'`). -/
theorem discrete_spectrum_msf_sufficient {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    {σ β μ₀ μ₁ : ℂ} {B₁ : Matrix V₀ V₁ ℝ} {ψ₀ : V₀ → ℝ} {ψ₁ : V₁ → ℝ} {b : ℝ}
    (h₁ : B₁ *ᵥ ψ₁ = b • ψ₀) (h₀ : B₁ᵀ *ᵥ ψ₀ = b • ψ₁)
    (hstab : (slModeMatrix σ.re β.re β.im μ₀ μ₁ b).IsHurwitzStable)
    {ρ θ : ℝ → V₀ → ℝ} {η φ : ℝ → V₁ → ℝ}
    (hlin : IsDiracSLLinearizedPolar σ β μ₀ μ₁ B₁ ρ θ η φ) :
    hodgeLaplacian₀ B₁ *ᵥ ψ₀ = b ^ 2 • ψ₀ ∧
      hodgeLaplacian₁Down B₁ *ᵥ ψ₁ = b ^ 2 • ψ₁ ∧
      (∀ t, HasDerivAt (fun s ↦ slModeVec ψ₀ ψ₁ (ρ s) (θ s) (η s) (φ s))
        (slModeMatrix σ.re β.re β.im μ₀ μ₁ b *ᵥ
          slModeVec ψ₀ ψ₁ (ρ t) (θ t) (η t) (φ t)) t) ∧
      (∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
        ‖slModeVec ψ₀ ψ₁ (ρ t) (θ t) (η t) (φ t)‖ ≤
          K * Real.exp (-α * t) * ‖slModeVec ψ₀ ψ₁ (ρ 0) (θ 0) (η 0) (φ 0)‖) ∧
      Tendsto (fun t ↦ slModeVec ψ₀ ψ₁ (ρ t) (θ t) (η t) (φ t)) atTop (𝓝 0) := by
  obtain ⟨hL0, hL1⟩ := gtdsSingularPair_hodgeLaplacian h₁ h₀
  have hderiv : ∀ t, HasDerivAt (fun s ↦ slModeVec ψ₀ ψ₁ (ρ s) (θ s) (η s) (φ s))
      (slModeMatrix σ.re β.re β.im μ₀ μ₁ b *ᵥ
        slModeVec ψ₀ ψ₁ (ρ t) (θ t) (η t) (φ t)) t :=
    fun t ↦ hasDerivAt_slModeVec_of_linearizedPolar h₁ h₀ hlin t
  obtain ⟨K, α, hK, hα, hdecay⟩ := hstab.exists_exp_decay
  exact ⟨hL0, hL1, hderiv, ⟨K, α, hK, hα, fun t ht ↦ hdecay t ht _ hderiv⟩,
    hstab.tendsto_atTop_zero hderiv⟩

/-- Any nonzero singular pair `(ψ₀, ψ₁)` (`ψ₀ ≠ 0, b ≠ 0`) on a complex `B₁` whose nonzero
`L₀`-eigenvalues all stabilize `slModeMatrix` decays exponentially under linearized polar
dynamics, even when `slModeMatrix` is unstable at some off-spectrum `bBad`. -/
theorem discrete_spectrum_msf_sufficient_of_spectrum {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    {σ β μ₀ μ₁ : ℂ} (hσ : 0 < σ.re) (hβ : β.re ≠ 0) {B₁ : Matrix V₀ V₁ ℝ}
    (hspec : ∀ μ : ℝ, μ ≠ 0 → (∃ v : V₀ → ℝ, v ≠ 0 ∧ hodgeLaplacian₀ B₁ *ᵥ v = μ • v) →
      (slModeMatrix σ.re β.re β.im μ₀ μ₁ (Real.sqrt μ)).IsHurwitzStable)
    {ψ₀ : V₀ → ℝ} {ψ₁ : V₁ → ℝ} {b : ℝ}
    (hψ₀ : ψ₀ ≠ 0) (hb : b ≠ 0) (h₁ : B₁ *ᵥ ψ₁ = b • ψ₀) (h₀ : B₁ᵀ *ᵥ ψ₀ = b • ψ₁)
    {ρ θ : ℝ → V₀ → ℝ} {η φ : ℝ → V₁ → ℝ}
    (hlin : IsDiracSLLinearizedPolar σ β μ₀ μ₁ B₁ ρ θ η φ) :
    (∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      ‖slModeVec ψ₀ ψ₁ (ρ t) (θ t) (η t) (φ t)‖ ≤
        K * Real.exp (-α * t) * ‖slModeVec ψ₀ ψ₁ (ρ 0) (θ 0) (η 0) (φ 0)‖) ∧
      Tendsto (fun t ↦ slModeVec ψ₀ ψ₁ (ρ t) (θ t) (η t) (φ t)) atTop (𝓝 0) := by
  obtain ⟨hL0, _⟩ := gtdsSingularPair_hodgeLaplacian h₁ h₀
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hsqrt_stab := hspec (b ^ 2) hb2.ne' ⟨ψ₀, hψ₀, hL0⟩
  have hstab := isHurwitzStable_slModeMatrix_of_sq_eq hσ hβ (Real.sq_sqrt hb2.le) hsqrt_stab
  obtain ⟨_, _, _, hdec, htend⟩ := discrete_spectrum_msf_sufficient h₁ h₀ hstab hlin
  exact ⟨hdec, htend⟩

end StodolaAndDiscreteMSF

/-! ### 2. `K = 1` Eulerian Graph Witness and Real Nonlinear GTDS Trajectory -/

section CycleFourAndRealSL

/-- The `4`-cycle graph `0 - 1 - 2 - 3 - 0` on `Fin 4`. -/
def cycleFourGraph : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> revert h <;> decide⟩

/-- Definitional adjacency characterization for `cycleFourGraph`. -/
@[simp, grind =]
theorem cycleFourGraph_adj_iff (i j : Fin 4) :
    cycleFourGraph.Adj i j ↔ (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val := by
  rfl

/-- Decidable adjacency instance for `cycleFourGraph`. -/
instance instDecidableRelCycleFourGraphAdj : DecidableRel cycleFourGraph.Adj :=
  fun i j ↦ decidable_of_iff
    ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val) (cycleFourGraph_adj_iff i j).symm

/-- Every vertex of `cycleFourGraph` has degree `2`. -/
theorem cycleFourGraph_degree (v : Fin 4) : cycleFourGraph.degree v = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : ∀ (w : Fin 4) (s : Finset (Fin 4)),
      (∀ u, u ∈ s ↔ (w.val + 1) % 4 = u.val ∨ (u.val + 1) % 4 = w.val) →
      s.card = 2 → (cycleFourGraph.neighborFinset w).card = 2 := by
    intro w s hs hsc
    have heq : cycleFourGraph.neighborFinset w = s := by
      ext u; simp [SimpleGraph.mem_neighborFinset, cycleFourGraph_adj_iff, hs u]
    rw [heq, hsc]
  fin_cases v
  · exact hcard 0 {1, 3} (fun u ↦ by fin_cases u <;> decide) (by decide)
  · exact hcard 1 {0, 2} (fun u ↦ by fin_cases u <;> decide) (by decide)
  · exact hcard 2 {1, 3} (fun u ↦ by fin_cases u <;> decide) (by decide)
  · exact hcard 3 {0, 2} (fun u ↦ by fin_cases u <;> decide) (by decide)

/-- The `4`-vertex path graph `0 - 1 - 2 - 3` on `Fin 4`. -/
def pathFourGraph : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by omega⟩

/-- Definitional adjacency characterization for `pathFourGraph`. -/
@[simp, grind =]
theorem pathFourGraph_adj_iff (i j : Fin 4) :
    pathFourGraph.Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rfl

/-- Decidable adjacency instance for `pathFourGraph`. -/
instance instDecidableRelPathFourGraphAdj : DecidableRel pathFourGraph.Adj :=
  fun i j ↦ decidable_of_iff
    (i.val + 1 = j.val ∨ j.val + 1 = i.val) (pathFourGraph_adj_iff i j).symm

/-- Vertex `0` of `pathFourGraph` has degree `1`. -/
theorem pathFourGraph_degree_zero : pathFourGraph.degree 0 = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : pathFourGraph.neighborFinset 0 = {1} := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, pathFourGraph_adj_iff]
    fin_cases u <;> decide
  rw [hset, Finset.card_singleton]

/-- `cycleFourGraph` is Eulerian (`degree = 2` everywhere) and admits a GTDS sign spinor in the
kernel of `diracOp (simpleGraph1ComplexBoundary cycleFourGraph) 0`. -/
theorem cycleFourGraph_exists_gtdsSignVec :
    ∃ (u₀ : Fin 4 → ℝ) (u₁ : cycleFourGraph.edgeSet → ℝ) (u₂ : PEmpty → ℝ),
      IsGTDSSignVec u₀ u₁ u₂ ∧
        diracOp (simpleGraph1ComplexBoundary cycleFourGraph)
          (0 : Matrix cycleFourGraph.edgeSet PEmpty ℝ) *ᵥ spinorVec u₀ u₁ u₂ = 0 :=
  (simpleGraph1Complex_exists_gtdsSignVec_iff_even_degree cycleFourGraph).mpr
    fun v ↦ ⟨1, by rw [cycleFourGraph_degree v]⟩

/-- `pathFourGraph` has an odd-degree endpoint (`degree 0 = 1`) and admits no GTDS sign spinor. -/
theorem pathFourGraph_not_exists_gtdsSignVec :
    ¬ ∃ (u₀ : Fin 4 → ℝ) (u₁ : pathFourGraph.edgeSet → ℝ) (u₂ : PEmpty → ℝ),
      IsGTDSSignVec u₀ u₁ u₂ ∧
        diracOp (simpleGraph1ComplexBoundary pathFourGraph)
          (0 : Matrix pathFourGraph.edgeSet PEmpty ℝ) *ᵥ spinorVec u₀ u₁ u₂ = 0 := by
  rw [simpleGraph1Complex_exists_gtdsSignVec_iff_even_degree]
  intro heven
  have h1 : Even (1 : ℕ) := pathFourGraph_degree_zero ▸ heven 0
  exact (by decide : ¬ Even (1 : ℕ)) h1

/-- Canonical identification `(Fin 2 → ℝ) → ℂ` sending `x ↦ ⟨x 0, x 1⟩`. -/
def finTwoToComplex (x : Fin 2 → ℝ) : ℂ := ⟨x 0, x 1⟩

/-- Definitional equation for `finTwoToComplex`. -/
theorem finTwoToComplex_def : finTwoToComplex = fun x : Fin 2 → ℝ ↦ (⟨x 0, x 1⟩ : ℂ) := by rfl

/-- Real part of `finTwoToComplex x`. -/
@[simp, grind =]
theorem finTwoToComplex_re (x : Fin 2 → ℝ) : (finTwoToComplex x).re = x 0 := by rfl

/-- Imaginary part of `finTwoToComplex x`. -/
@[simp, grind =]
theorem finTwoToComplex_im (x : Fin 2 → ℝ) : (finTwoToComplex x).im = x 1 := by rfl

/-- Negation equivariance of `finTwoToComplex`. -/
@[simp]
theorem finTwoToComplex_neg (x : Fin 2 → ℝ) : finTwoToComplex (-x) = -finTwoToComplex x := by
  apply Complex.ext <;> simp

/-- Canonical identification `ℂ → (Fin 2 → ℝ)` sending `z ↦ ![z.re, z.im]`. -/
def complexToFinTwo (z : ℂ) : Fin 2 → ℝ := fun i ↦ match i with | 0 => z.re | 1 => z.im

/-- Definitional equation for `complexToFinTwo`. -/
theorem complexToFinTwo_def :
    complexToFinTwo = fun (z : ℂ) (i : Fin 2) ↦ match i with | 0 => z.re | 1 => z.im := by rfl

/-- Coordinate evaluation of `complexToFinTwo`. -/
@[simp, grind =]
theorem complexToFinTwo_apply (z : ℂ) (i : Fin 2) :
    complexToFinTwo z i = match i with | 0 => z.re | 1 => z.im := by rfl

/-- Negation equivariance of `complexToFinTwo`. -/
@[simp]
theorem complexToFinTwo_neg (z : ℂ) : complexToFinTwo (-z) = -complexToFinTwo z := by
  ext i; fin_cases i <;> simp

/-- Left inverse `finTwoToComplex (complexToFinTwo z) = z`. -/
@[simp]
theorem finTwoToComplex_complexToFinTwo (z : ℂ) : finTwoToComplex (complexToFinTwo z) = z := by
  apply Complex.ext <;> simp

/-- Right inverse `complexToFinTwo (finTwoToComplex x) = x`. -/
@[simp]
theorem complexToFinTwo_finTwoToComplex (x : Fin 2 → ℝ) :
    complexToFinTwo (finTwoToComplex x) = x := by
  ext i; fin_cases i <;> simp

/-- Real `Fin 2 → ℝ` Stuart–Landau vector field induced by `stuartLandauField`. -/
def slRealField (σ β : ℂ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  complexToFinTwo (stuartLandauField σ β (finTwoToComplex x))

/-- Definitional equation for `slRealField`. -/
theorem slRealField_def (σ β : ℂ) :
    slRealField σ β = fun x ↦ complexToFinTwo (stuartLandauField σ β (finTwoToComplex x)) := by
  rfl

/-- Evaluation of `slRealField`. -/
@[simp, grind =]
theorem slRealField_apply (σ β : ℂ) (x : Fin 2 → ℝ) :
    slRealField σ β x = complexToFinTwo (stuartLandauField σ β (finTwoToComplex x)) := by
  rfl

/-- The real Stuart–Landau vector field `slRealField σ β` is odd on `Fin 2 → ℝ`. -/
theorem slRealField_odd (σ β : ℂ) : Function.Odd (slRealField σ β) := fun x ↦ by
  rw [slRealField_apply, finTwoToComplex_neg, stuartLandauField_neg, complexToFinTwo_neg,
    ← slRealField_apply]

/-- Multiplication by a complex coupling `μ` corresponds under `complexToFinTwo` to
`-slCouplingBlock μ`. -/
theorem neg_slCouplingBlock_mulVec (μ z : ℂ) :
    (-slCouplingBlock μ) *ᵥ complexToFinTwo z = complexToFinTwo (μ * z) := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_im]

/-- Realified limit cycle trajectory `t ↦ complexToFinTwo (slLimitCycle σ β t)` solves the
autonomous ODE `s'(t) = slRealField σ β (s t)`. -/
theorem hasDerivAt_complexToFinTwo_slLimitCycle {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re)
    (t : ℝ) :
    HasDerivAt (fun τ ↦ complexToFinTwo (slLimitCycle σ β τ))
      (slRealField σ β (complexToFinTwo (slLimitCycle σ β t))) t := by
  have hz := hasDerivAt_slLimitCycle hσ hβ t
  rw [hasDerivAt_pi]; intro i
  rw [slRealField_apply, finTwoToComplex_complexToFinTwo]
  fin_cases i
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz

/-- Whenever `slFrequency σ β ≠ 0`, `slLimitCycle σ β` is periodic with period
`2 * Real.pi / slFrequency σ β`. -/
theorem slLimitCycle_periodic {σ β : ℂ} (hω : slFrequency σ β ≠ 0) :
    Function.Periodic (slLimitCycle σ β) (2 * Real.pi / slFrequency σ β) := by
  intro t
  rw [slLimitCycle_def, slLimitCycle_def]
  have harg : Complex.I * ((slFrequency σ β * (t + 2 * Real.pi / slFrequency σ β) : ℝ) : ℂ) =
      Complex.I * ((slFrequency σ β * t : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
    have hmul : slFrequency σ β * (t + 2 * Real.pi / slFrequency σ β) =
        slFrequency σ β * t + 2 * Real.pi := by
      field_simp [hω]
    rw [hmul]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem slLimitCycle_half_period {σ β : ℂ} (hω : slFrequency σ β ≠ 0) :
    slLimitCycle σ β ((2 * Real.pi / slFrequency σ β) / 2) = -(slAmplitude σ β : ℂ) := by
  have hmul : slFrequency σ β * ((2 * Real.pi / slFrequency σ β) / 2) = Real.pi := by
    rw [mul_div_assoc', mul_div_cancel₀ _ hω, mul_div_cancel_left₀ _ two_ne_zero]
  have harg : Complex.I *
      ((slFrequency σ β * ((2 * Real.pi / slFrequency σ β) / 2) : ℝ) : ℂ) =
      Real.pi * Complex.I := by
    rw [hmul, mul_comm]
  rw [slLimitCycle_def, harg, Complex.exp_pi_mul_I]; ring

/-- General periodic nonlinear Stuart–Landau GTDS trajectory on any `2`-complex satisfying
`B₁ * B₂ = 0` and `diracOp B₁ B₂ *ᵥ spinorVec u₀ u₁ u₂ = 0`. -/
theorem isGTDSTrajectory_slReal_periodic_of_diracOp_eq_zero
    {V₀ V₁ V₂ : Type*} [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re) (hω : slFrequency σ β ≠ 0)
    {u₀ : V₀ → ℝ} {u₁ : V₁ → ℝ} {u₂ : V₂ → ℝ} (hu : IsGTDSSignVec u₀ u₁ u₂)
    (hker : diracOp B₁ B₂ *ᵥ spinorVec u₀ u₁ u₂ = 0) :
    let X : ℝ → SpinorIdx V₀ V₁ V₂ × Fin 2 → ℝ :=
      fun t ↦ gtdsTensorVec (spinorVec u₀ u₁ u₂) (complexToFinTwo (slLimitCycle σ β t))
    IsGTDSTrajectory B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ (slRealField σ β) id X ∧
      Function.Periodic X (2 * Real.pi / slFrequency σ β) := by
  refine ⟨isGTDSTrajectory_tensorVec_of_diracOp_eq_zero hcomp γ₀₁ γ₁₁ γ₁₂ γ₂₂
    (slRealField_odd σ β) ((fun _ ↦ rfl) : Function.Odd (id : (Fin 2 → ℝ) → Fin 2 → ℝ))
    hu hker (hasDerivAt_complexToFinTwo_slLimitCycle hσ hβ), fun t ↦ ?_⟩
  dsimp only
  rw [slLimitCycle_periodic hω t]

/-- Concrete nonconstant periodic nonlinear Stuart–Landau GTDS trajectory on `cycleFourGraph` at
the Figure 2 left parameters (`σ = ⟨0.2, 0.3⟩`, `β = ⟨1, 1.1⟩`, `μ₀ = ⟨1, -0.5⟩`,
`μ₁ = ⟨-0.5, -0.24⟩`, period `T = 25 * π`). -/
theorem cycleFourGraph_sl_gtdsTrajectory_witness :
    let σ : ℂ := ⟨0.2, 0.3⟩
    let β : ℂ := ⟨1, 1.1⟩
    let γ₀₁ : Matrix (Fin 2) (Fin 2) ℝ := -slCouplingBlock ⟨1, -0.5⟩
    let γ₁₁ : Matrix (Fin 2) (Fin 2) ℝ := -slCouplingBlock ⟨-0.5, -0.24⟩
    ∃ (u₀ : Fin 4 → ℝ) (u₁ : cycleFourGraph.edgeSet → ℝ) (u₂ : PEmpty → ℝ)
      (X : ℝ → SpinorIdx (Fin 4) cycleFourGraph.edgeSet PEmpty × Fin 2 → ℝ)
      (T : ℝ),
      0 < T ∧
      Function.Periodic X T ∧
      X 0 ≠ X (T / 2) ∧
      IsGTDSSignVec u₀ u₁ u₂ ∧
      diracOp (simpleGraph1ComplexBoundary cycleFourGraph)
        (0 : Matrix cycleFourGraph.edgeSet PEmpty ℝ) *ᵥ spinorVec u₀ u₁ u₂ = 0 ∧
      IsGTDSTrajectory (simpleGraph1ComplexBoundary cycleFourGraph)
        (0 : Matrix cycleFourGraph.edgeSet PEmpty ℝ) γ₀₁ γ₁₁ 0 0 (slRealField σ β) id X ∧
      ∀ t, X t = gtdsTensorVec (spinorVec u₀ u₁ u₂)
        (complexToFinTwo (slLimitCycle σ β t)) := by
  dsimp only
  obtain ⟨u₀, u₁, u₂, hu, hker⟩ := cycleFourGraph_exists_gtdsSignVec
  let σ : ℂ := ⟨0.2, 0.3⟩
  let β : ℂ := ⟨1, 1.1⟩
  have hσ : 0 < σ.re := by norm_num [σ]
  have hβ : 0 < β.re := by norm_num [β]
  have hωpos : 0 < slFrequency σ β := by rw [slFrequency_def]; norm_num [σ, β]
  let T : ℝ := 2 * Real.pi / slFrequency σ β
  have hT : 0 < T := div_pos (mul_pos two_pos Real.pi_pos) hωpos
  let X : ℝ → SpinorIdx (Fin 4) cycleFourGraph.edgeSet PEmpty × Fin 2 → ℝ :=
    fun t ↦ gtdsTensorVec (spinorVec u₀ u₁ u₂) (complexToFinTwo (slLimitCycle σ β t))
  have htraj := isGTDSTrajectory_slReal_periodic_of_diracOp_eq_zero
    (Matrix.mul_zero (simpleGraph1ComplexBoundary cycleFourGraph))
    (-slCouplingBlock ⟨1, -0.5⟩) (-slCouplingBlock ⟨-0.5, -0.24⟩) 0 0
    hσ hβ hωpos.ne' hu hker
  have hne : X 0 ≠ X (T / 2) := by
    intro heq
    have hpt := congrFun heq (Sum.inl 0, 0)
    have h0 : slLimitCycle σ β 0 = (slAmplitude σ β : ℂ) := by rw [slLimitCycle_def]; simp
    have hhalf : slLimitCycle σ β (T / 2) = -(slAmplitude σ β : ℂ) :=
      slLimitCycle_half_period hωpos.ne'
    have hu0 : u₀ 0 = 1 := ((isGTDSSignVec_iff _ _ _).mp hu).1 0
    have hamp := slAmplitude_pos hσ hβ
    simp only [X, gtdsTensorVec_apply, spinorVec_inl, hu0, one_mul, complexToFinTwo_apply] at hpt
    rw [h0, hhalf, Complex.ofReal_re, Complex.neg_re, Complex.ofReal_re] at hpt
    linarith
  exact ⟨u₀, u₁, u₂, X, T, hT, htraj.2, hne, hu, hker, htraj.1, fun _ ↦ rfl⟩

end CycleFourAndRealSL

/-! ### 3. Figure 2, Figure 6 (SLTT `8 × 8`), Figure 7/8 (WTT `5 × 5`), and `3`-Torus Witnesses -/

section BenchmarkWitnesses

/-- **Figure 2 stability interval witness** at `σ = ⟨0.2, 0.3⟩, β = ⟨1, 1.1⟩`:
- Left panel (`μ₀ = ⟨1, -0.5⟩, μ₁ = ⟨-0.5, -0.24⟩`): `slC1 < 0`, `slB2Max = 192`, small-`b`
  asymptotic stability holds, `b = 2` and `b = 10` are Hurwitz-stable, and `b = 14` is unstable.
- Right panel (`μ₀ = ⟨1, -1.5⟩, μ₁ = ⟨-0.75, -1.0⟩`): `0 < slC1`, `slB2Min = 0.1924 / 5.078125`,
  `slB2Max = 15.36`, `b = 0.1` and `b = 4` are unstable, and `b = 2` and `b = 3` are stable. -/
theorem fig2_msf_intervals_witness :
    let σ : ℂ := ⟨0.2, 0.3⟩
    let β : ℂ := ⟨1, 1.1⟩
    let μ₀L : ℂ := ⟨1, -0.5⟩
    let μ₁L : ℂ := ⟨-0.5, -0.24⟩
    let μ₀R : ℂ := ⟨1, -1.5⟩
    let μ₁R : ℂ := ⟨-0.75, -1.0⟩
    (slC1 β μ₀L μ₁L < 0 ∧
      slB2Max σ.re μ₀L μ₁L = 192 ∧
      (∃ δ > 0, ∀ b : ℝ, 0 < |b| → |b| < δ →
        (slModeMatrix σ.re β.re β.im μ₀L μ₁L b).IsHurwitzStable) ∧
      (slModeMatrix σ.re β.re β.im μ₀L μ₁L 2).IsHurwitzStable ∧
      (slModeMatrix σ.re β.re β.im μ₀L μ₁L 10).IsHurwitzStable ∧
      ¬ (slModeMatrix σ.re β.re β.im μ₀L μ₁L 14).IsHurwitzStable) ∧
    (0 < slC1 β μ₀R μ₁R ∧
      slB2Min σ.re β.re β.im μ₀R μ₁R = 0.1924 / 5.078125 ∧
      slB2Max σ.re μ₀R μ₁R = 15.36 ∧
      ¬ (slModeMatrix σ.re β.re β.im μ₀R μ₁R 0.1).IsHurwitzStable ∧
      (slModeMatrix σ.re β.re β.im μ₀R μ₁R 2).IsHurwitzStable ∧
      (slModeMatrix σ.re β.re β.im μ₀R μ₁R 3).IsHurwitzStable ∧
      ¬ (slModeMatrix σ.re β.re β.im μ₀R μ₁R 4).IsHurwitzStable) := by
  dsimp only
  have hσ : (0 : ℝ) < (⟨0.2, 0.3⟩ : ℂ).re := by norm_num
  have hβ : (⟨1, 1.1⟩ : ℂ).re ≠ 0 := by norm_num
  have hc1L : slC1 ⟨1, 1.1⟩ ⟨1, -0.5⟩ ⟨-0.5, -0.24⟩ < 0 := by rw [slC1_def]; norm_num
  have hmimL : (0 : ℝ) < (⟨1, -0.5⟩ : ℂ).im * (⟨-0.5, -0.24⟩ : ℂ).im := by norm_num
  have hmaxL : slB2Max (⟨0.2, 0.3⟩ : ℂ).re ⟨1, -0.5⟩ ⟨-0.5, -0.24⟩ = 192 := by
    rw [slB2Max_def]; simp [Complex.mul_im]; norm_num
  have hc1R : 0 < slC1 ⟨1, 1.1⟩ ⟨1, -1.5⟩ ⟨-0.75, -1.0⟩ := by rw [slC1_def]; norm_num
  have hminR : slB2Min (⟨0.2, 0.3⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).im
      ⟨1, -1.5⟩ ⟨-0.75, -1.0⟩ = 0.1924 / 5.078125 := by
    rw [slB2Min_def, slC1_def]; simp [Complex.normSq_apply]; norm_num
  have hmaxR : slB2Max (⟨0.2, 0.3⟩ : ℂ).re ⟨1, -1.5⟩ ⟨-0.75, -1.0⟩ = 15.36 := by
    rw [slB2Max_def]; simp [Complex.mul_im]; norm_num
  refine ⟨⟨hc1L, hmaxL,
    slRoot_isHurwitzStable_of_slC1_neg_small_b hσ hβ hc1L hmimL, ?_, ?_, ?_⟩,
    ⟨hc1R, hminR, hmaxR, ?_, ?_, ?_, ?_⟩⟩
  · rw [slFig2Left_isHurwitzStable_iff, Set.mem_Ioo]; norm_num
  · rw [slFig2Left_isHurwitzStable_iff, Set.mem_Ioo]; norm_num
  · rw [slFig2Left_isHurwitzStable_iff, Set.mem_Ioo]; norm_num
  · rw [isHurwitzStable_slModeMatrix_iff_b2_interval hσ hβ, hminR, hmaxR]; norm_num
  · rw [isHurwitzStable_slModeMatrix_iff_b2_interval hσ hβ, hminR, hmaxR]
    simp [Complex.mul_re, Complex.mul_im]; norm_num
  · rw [isHurwitzStable_slModeMatrix_iff_b2_interval hσ hβ, hminR, hmaxR]
    simp [Complex.mul_re, Complex.mul_im]; norm_num
  · rw [isHurwitzStable_slModeMatrix_iff_b2_interval hσ hβ, hminR, hmaxR]
    simp [Complex.mul_im]; norm_num

private theorem slttEig_one_one_nonneg_le_eight (L : ℕ) (p : Fin L × Fin L) :
    0 ≤ slttEig₀ L 1 1 p ∧ slttEig₀ L 1 1 p ≤ 8 := by
  rw [slttEig₀_apply]
  have h1 := Real.sin_sq_le_one (Real.pi * (p.1 : ℝ) / (L : ℝ))
  have h2 := Real.sin_sq_le_one (Real.pi * (p.2 : ℝ) / (L : ℝ))
  exact ⟨by positivity, by linarith⟩

private theorem sltt_fig6_hurwitz_of_bound {μ : ℝ} (hpos : 0 < μ) (hlt : μ < 192) :
    (slModeMatrix (⟨0.2, 0.3⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).im
      ⟨1, -0.5⟩ ⟨-0.5, -0.24⟩ (Real.sqrt μ)).IsHurwitzStable := by
  rw [slFig2Left_isHurwitzStable_iff, Set.mem_Ioo, Real.sq_sqrt hpos.le]
  exact ⟨hpos, hlt⟩

/-- **Figure 6 witness (`8 × 8` unweighted SLTT)**: `64` nodes, `128` edges, `64` squares,
`slttB1 8 1 1 * slttB2 8 1 1 = 0`, `diracOp *ᵥ 1 = 0`, `8` is an eigenvalue, and every nonzero
eigenvalue `μ` of `L₀`, `L₁^{down}`, `L₁^{up}`, or `L₂` satisfies `0 < μ ≤ 8 < 192`, hence
renders `slModeMatrix ... (Real.sqrt μ)` Hurwitz-stable. -/
theorem fig6_sltt_eight_witness :
    let σ : ℂ := ⟨0.2, 0.3⟩
    let β : ℂ := ⟨1, 1.1⟩
    let μ₀ : ℂ := ⟨1, -0.5⟩
    let μ₁ : ℂ := ⟨-0.5, -0.24⟩
    Fintype.card (SLTTVertex 8) = 64 ∧
      Fintype.card (SLTTEdge 8) = 128 ∧
      Fintype.card (SLTTSquare 8) = 64 ∧
      slttB1 8 1 1 * slttB2 8 1 1 = 0 ∧
      diracOp (slttB1 8 1 1) (slttB2 8 1 1) *ᵥ
        spinorVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 ∧
      (∃ p : Fin 8 × Fin 8, slttEig₀ 8 1 1 p = 8) ∧
      ∀ μ : ℝ, μ ≠ 0 →
        ((∃ v : SLTTVertex 8 → ℝ, v ≠ 0 ∧ hodgeLaplacian₀ (slttB1 8 1 1) *ᵥ v = μ • v) ∨
          (∃ u : SLTTEdge 8 → ℝ, u ≠ 0 ∧ hodgeLaplacian₁Down (slttB1 8 1 1) *ᵥ u = μ • u) ∨
          (∃ u : SLTTEdge 8 → ℝ, u ≠ 0 ∧ hodgeLaplacian₁Up (slttB2 8 1 1) *ᵥ u = μ • u) ∨
          (∃ v : SLTTSquare 8 → ℝ, v ≠ 0 ∧ hodgeLaplacian₂ (slttB2 8 1 1) *ᵥ v = μ • v)) →
        0 < μ ∧ μ ≤ 8 ∧ (8 : ℝ) < 192 ∧
          (slModeMatrix σ.re β.re β.im μ₀ μ₁ (Real.sqrt μ)).IsHurwitzStable := by
  dsimp only
  have hcards : Fintype.card (SLTTVertex 8) = 64 ∧
      Fintype.card (SLTTEdge 8) = 128 ∧ Fintype.card (SLTTSquare 8) = 64 := by
    simp [ZMod.card]
  refine ⟨hcards.1, hcards.2.1, hcards.2.2, slttB1_mul_slttB2 8 zero_lt_one zero_lt_one,
    sltt_unweighted_diracOp_mulVec_one 8, ⟨(4, 4), ?_⟩, fun μ hμ hmem ↦ ?_⟩
  · rw [slttEig₀_apply]
    dsimp only
    have hpi : Real.pi * ((4 : Fin 8) : ℝ) / ((8 : ℕ) : ℝ) = Real.pi / 2 := by norm_num; ring
    rw [hpi, Real.sin_pi_div_two]; norm_num
  · have hbound : 0 ≤ μ ∧ μ ≤ 8 := by
      rcases hmem with h0 | h1d | h1u | h2
      · rw [sltt_eigenvalue_hodgeLaplacian₀_iff 8 zero_lt_one zero_lt_one] at h0
        obtain ⟨p, rfl⟩ := h0; exact slttEig_one_one_nonneg_le_eight 8 p
      · rw [sltt_eigenvalue_hodgeLaplacian₁Down_iff 8 zero_lt_one zero_lt_one hμ] at h1d
        obtain ⟨p, rfl⟩ := h1d; exact slttEig_one_one_nonneg_le_eight 8 p
      · rw [sltt_eigenvalue_hodgeLaplacian₁Up_iff 8 zero_lt_one zero_lt_one hμ] at h1u
        obtain ⟨p, rfl⟩ := h1u
        have hs : slttEig₂ 8 1 1 p = slttEig₀ 8 1 1 p := by simp [slttEig₂_apply]
        rw [hs]; exact slttEig_one_one_nonneg_le_eight 8 p
      · rw [sltt_eigenvalue_hodgeLaplacian₂_iff 8 zero_lt_one zero_lt_one] at h2
        obtain ⟨p, rfl⟩ := h2
        have hs : slttEig₂ 8 1 1 p = slttEig₀ 8 1 1 p := by simp [slttEig₂_apply]
        rw [hs]; exact slttEig_one_one_nonneg_le_eight 8 p
    have hpos : 0 < μ := lt_of_le_of_ne hbound.1 hμ.symm
    exact ⟨hpos, hbound.2, by norm_num, sltt_fig6_hurwitz_of_bound hpos (by linarith)⟩

private theorem wttEig₀_four_four_one_bounds (L : ℕ) (p : Fin L × Fin L) :
    0 ≤ wttEig₀ L 4 4 1 p ∧ wttEig₀ L 4 4 1 p ≤ 36 := by
  rw [wttEig₀_apply]
  have h1 := Real.sin_sq_le_one (torusWaveNumber L p.1 / 2)
  have h2 := Real.sin_sq_le_one (torusWaveNumber L p.2 / 2)
  have h3 := Real.sin_sq_le_one ((torusWaveNumber L p.1 + torusWaveNumber L p.2) / 2)
  exact ⟨by positivity, by linarith⟩

private theorem wttDispersionF_four_four_one_le (L : ℕ) (p : Fin L × Fin L) :
    0 ≤ wttDispersionF L 4 4 1 p ∧ wttDispersionF L 4 4 1 p ≤ 3 / 2 := by
  rw [wttDispersionF_eq_norm L (by norm_num) (by norm_num) (by norm_num) p,
    wttBlochCoupling_def, norm_neg]
  have hexp1 : ‖Complex.exp (Complex.I * (torusWaveNumber L p.1 : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hexp2 : ‖Complex.exp (-(Complex.I * (torusWaveNumber L p.2 : ℂ)))‖ = 1 := by
    rw [show -(Complex.I * (torusWaveNumber L p.2 : ℂ)) =
      ((-torusWaveNumber L p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have htri := norm_add_le
    (((1 / 4 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (torusWaveNumber L p.2 : ℂ))) +
      ((1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (torusWaveNumber L p.1 : ℂ)))
    ((1 / 1 : ℝ) : ℂ)
  have htri2 := norm_add_le
    (((1 / 4 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (torusWaveNumber L p.2 : ℂ))))
    (((1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (torusWaveNumber L p.1 : ℂ)))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp1, hexp2, mul_one] at htri htri2
  norm_num at htri htri2
  refine ⟨norm_nonneg _, ?_⟩
  norm_num
  exact le_trans htri (by linarith [htri2])

private theorem wttEig₂_four_four_one_bounds {L : ℕ} {p : Fin L × Fin L} {μ : ℝ}
    (h : μ = 1 / 4 + 1 / 4 + 1 / 1 + wttDispersionF L 4 4 1 p ∨
      μ = 1 / 4 + 1 / 4 + 1 / 1 - wttDispersionF L 4 4 1 p) :
    0 ≤ μ ∧ μ ≤ 3 := by
  obtain ⟨hf0, hf32⟩ := wttDispersionF_four_four_one_le L p
  rcases h with rfl | rfl <;> exact ⟨by linarith, by linarith⟩

/-- **Figures 7 & 8 witness (`5 × 5` WTT)**: `25` nodes, `75` edges, `50` triangles; unweighted
`(1, 1, 1)` admits no GTDS sign spinor; weighted `(4, 4, 1)` satisfies
`1 / √4 + 1 / √4 = 1 / √1`, `B₁ * B₂ = 0`, `diracOp *ᵥ 1 = 0`, and every nonzero eigenvalue `μ`
of `L₀`, `L₁^{down}`, `L₁^{up}`, or `L₂` satisfies `0 < μ ≤ 36 < 192` (`≤ 3` on `L₁^{up}, L₂`),
making every nonzero mode Hurwitz-stable under the plotted MSF parameters. -/
theorem fig7_fig8_wtt_five_witness :
    let σ : ℂ := ⟨0.2, 0.3⟩
    let β : ℂ := ⟨1, 1.1⟩
    let μ₀ : ℂ := ⟨1, -0.5⟩
    let μ₁ : ℂ := ⟨-0.5, -0.24⟩
    Fintype.card (WTTVertex 5) = 25 ∧
      Fintype.card (WTTEdge 5) = 75 ∧
      Fintype.card (WTTTriangle 5) = 50 ∧
      (¬ ∃ (u₀ : WTTVertex 5 → ℝ) (u₁ : WTTEdge 5 → ℝ) (u₂ : WTTTriangle 5 → ℝ),
        IsGTDSSignVec u₀ u₁ u₂ ∧
          diracOp (wttB1 5 1 1 1) (wttB2 5 1 1 1) *ᵥ spinorVec u₀ u₁ u₂ = 0) ∧
      (1 / Real.sqrt 4 + 1 / Real.sqrt 4 = 1 / Real.sqrt 1) ∧
      wttB1 5 4 4 1 * wttB2 5 4 4 1 = 0 ∧
      diracOp (wttB1 5 4 4 1) (wttB2 5 4 4 1) *ᵥ
        spinorVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 ∧
      (∀ μ : ℝ, μ ≠ 0 →
        ((∃ v : WTTVertex 5 → ℝ, v ≠ 0 ∧ hodgeLaplacian₀ (wttB1 5 4 4 1) *ᵥ v = μ • v) ∨
          (∃ u : WTTEdge 5 → ℝ, u ≠ 0 ∧ hodgeLaplacian₁Down (wttB1 5 4 4 1) *ᵥ u = μ • u) ∨
          (∃ u : WTTEdge 5 → ℝ, u ≠ 0 ∧ hodgeLaplacian₁Up (wttB2 5 4 4 1) *ᵥ u = μ • u) ∨
          (∃ v : WTTTriangle 5 → ℝ, v ≠ 0 ∧ hodgeLaplacian₂ (wttB2 5 4 4 1) *ᵥ v = μ • v)) →
        0 < μ ∧ μ ≤ 36 ∧ (36 : ℝ) < 192 ∧
          (slModeMatrix σ.re β.re β.im μ₀ μ₁ (Real.sqrt μ)).IsHurwitzStable) ∧
      (∀ μ : ℝ, μ ≠ 0 →
        ((∃ u : WTTEdge 5 → ℝ, u ≠ 0 ∧ hodgeLaplacian₁Up (wttB2 5 4 4 1) *ᵥ u = μ • u) ∨
          (∃ v : WTTTriangle 5 → ℝ, v ≠ 0 ∧ hodgeLaplacian₂ (wttB2 5 4 4 1) *ᵥ v = μ • v)) →
        0 < μ ∧ μ ≤ 3) := by
  dsimp only
  have hcards : Fintype.card (WTTVertex 5) = 25 ∧
      Fintype.card (WTTEdge 5) = 75 ∧ Fintype.card (WTTTriangle 5) = 50 := by
    simp [ZMod.card]
  have hunw : ¬ ∃ (u₀ : WTTVertex 5 → ℝ) (u₁ : WTTEdge 5 → ℝ) (u₂ : WTTTriangle 5 → ℝ),
      IsGTDSSignVec u₀ u₁ u₂ ∧
        diracOp (wttB1 5 1 1 1) (wttB2 5 1 1 1) *ᵥ spinorVec u₀ u₁ u₂ = 0 := by
    rintro ⟨u₀, u₁, u₂, hu, hker⟩
    obtain ⟨hu0, hu1, _⟩ := (isGTDSSignVec_iff _ _ _).mp hu
    have hu0_eq : u₀ = fun _ ↦ 1 := funext hu0
    rw [hu0_eq] at hker
    exact wtt_equal_weight_diracOp_mulVec_ne_zero 5 zero_lt_one hu1 u₂ hker
  have hwt : 1 / Real.sqrt 4 + 1 / Real.sqrt 4 = 1 / Real.sqrt 1 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one]; norm_num
  refine ⟨hcards.1, hcards.2.1, hcards.2.2, hunw, hwt,
    wttB1_mul_wttB2 5 (by norm_num) (by norm_num) (by norm_num),
    wtt_diracOp_mulVec_one_four_four_one 5, ?_, ?_⟩
  · intro μ hμ hmem
    have hbound : 0 ≤ μ ∧ μ ≤ 36 := by
      rcases hmem with h0 | h1d | h1u | h2
      · rw [wtt_eigenvalue_hodgeLaplacian₀_iff 5 (by norm_num) (by norm_num) (by norm_num)] at h0
        obtain ⟨p, rfl⟩ := h0; exact wttEig₀_four_four_one_bounds 5 p
      · rw [wtt_eigenvalue_hodgeLaplacian₁Down_iff 5
          (by norm_num) (by norm_num) (by norm_num) hμ] at h1d
        obtain ⟨p, rfl⟩ := h1d; exact wttEig₀_four_four_one_bounds 5 p
      · rw [wtt_eigenvalue_hodgeLaplacian₁Up_iff 5
          (by norm_num) (by norm_num) (by norm_num) hμ] at h1u
        obtain ⟨p, hp⟩ := h1u
        obtain ⟨hlo, hhi⟩ := wttEig₂_four_four_one_bounds hp
        exact ⟨hlo, by linarith⟩
      · rw [wtt_eigenvalue_hodgeLaplacian₂_iff 5 (by norm_num) (by norm_num) (by norm_num)] at h2
        obtain ⟨p, hp⟩ := h2
        obtain ⟨hlo, hhi⟩ := wttEig₂_four_four_one_bounds hp
        exact ⟨hlo, by linarith⟩
    have hpos : 0 < μ := lt_of_le_of_ne hbound.1 hμ.symm
    exact ⟨hpos, hbound.2, by norm_num, sltt_fig6_hurwitz_of_bound hpos (by linarith)⟩
  · intro μ hμ hmem
    have hbound : 0 ≤ μ ∧ μ ≤ 3 := by
      rcases hmem with h1u | h2
      · rw [wtt_eigenvalue_hodgeLaplacian₁Up_iff 5
          (by norm_num) (by norm_num) (by norm_num) hμ] at h1u
        obtain ⟨p, hp⟩ := h1u; exact wttEig₂_four_four_one_bounds hp
      · rw [wtt_eigenvalue_hodgeLaplacian₂_iff 5 (by norm_num) (by norm_num) (by norm_num)] at h2
        obtain ⟨p, hp⟩ := h2; exact wttEig₂_four_four_one_bounds hp
    exact ⟨lt_of_le_of_ne hbound.1 hμ.symm, hbound.2⟩

/-- **Figure 8 caption vs. plot discrepancy witness**: with the Figure 8 caption parameters
`μ₀ = ⟨1, -1.5⟩, μ₁ = ⟨-0.5, -0.24⟩`, one has `slB2Max 0.2 μ₀ μ₁ < 5 < wttEig₀ 5 4 4 1 (1, 0)`,
so the genuine `L₀`-eigenmode `(1, 0)` of `wttB1 5 4 4 1` is NOT Hurwitz-stable under the
caption parameters (whereas Figure 8's plot uses the `μ₀ = ⟨1, -0.5⟩` curve with
`slB2Max = 192`). -/
theorem fig8_caption_vs_plot_mode_witness :
    let σ : ℂ := ⟨0.2, 0.3⟩
    let β : ℂ := ⟨1, 1.1⟩
    let μ₀ : ℂ := ⟨1, -1.5⟩
    let μ₁ : ℂ := ⟨-0.5, -0.24⟩
    let μ_mode : ℝ := wttEig₀ 5 4 4 1 (1, 0)
    0 < slC1 β μ₀ μ₁ ∧
      slB2Max σ.re μ₀ μ₁ < 5 ∧
      5 < μ_mode ∧
      (∃ v : WTTVertex 5 → ℝ, v ≠ 0 ∧ hodgeLaplacian₀ (wttB1 5 4 4 1) *ᵥ v = μ_mode • v) ∧
      ¬ (slModeMatrix σ.re β.re β.im μ₀ μ₁ (Real.sqrt μ_mode)).IsHurwitzStable := by
  dsimp only
  have hσ : (0 : ℝ) < (⟨0.2, 0.3⟩ : ℂ).re := by norm_num
  have hβ : (⟨1, 1.1⟩ : ℂ).re ≠ 0 := by norm_num
  have hc1 : 0 < slC1 ⟨1, 1.1⟩ ⟨1, -1.5⟩ ⟨-0.5, -0.24⟩ := by rw [slC1_def]; norm_num
  have hmax : slB2Max (⟨0.2, 0.3⟩ : ℂ).re ⟨1, -1.5⟩ ⟨-0.5, -0.24⟩ < 5 := by
    rw [slB2Max_def]; simp [Complex.mul_im]; norm_num
  have hsin_lt : 1 / 2 < Real.sin (Real.pi / 5) := by
    rw [← Real.sin_pi_div_six]
    refine Real.strictMonoOn_sin ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith [Real.pi_pos]
  have hsin_sq : (1 / 4 : ℝ) < Real.sin (Real.pi / 5) ^ 2 := by nlinarith
  have hmode_gt : 5 < wttEig₀ 5 4 4 1 (1, 0) := by
    rw [wttEig₀_def, torusWaveNumber_div_two, torusWaveNumber_div_two, torusWaveNumber_zero,
      add_zero, torusWaveNumber_div_two]
    simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
      zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    rw [show (5 : ℕ) = (5 : ℝ) by norm_num]
    linarith
  have heig : ∃ v : WTTVertex 5 → ℝ, v ≠ 0 ∧
      hodgeLaplacian₀ (wttB1 5 4 4 1) *ᵥ v = wttEig₀ 5 4 4 1 (1, 0) • v :=
    (wtt_eigenvalue_hodgeLaplacian₀_iff 5
      (by norm_num) (by norm_num) (by norm_num) (wttEig₀ 5 4 4 1 (1, 0))).mpr ⟨(1, 0), rfl⟩
  have hnot : ¬ (slModeMatrix (⟨0.2, 0.3⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).re (⟨1, 1.1⟩ : ℂ).im
      ⟨1, -1.5⟩ ⟨-0.5, -0.24⟩ (Real.sqrt (wttEig₀ 5 4 4 1 (1, 0)))).IsHurwitzStable := by
    rw [isHurwitzStable_slModeMatrix_iff_b2_interval hσ hβ,
      Real.sq_sqrt (by linarith : 0 ≤ wttEig₀ 5 4 4 1 (1, 0))]
    rintro ⟨_, _, _, him0 | hbmax⟩
    · simp [Complex.mul_im] at him0; norm_num at him0
    · linarith
  exact ⟨hc1, hmax, hmode_gt, heig, hnot⟩

/-- **`3`-dimensional cubical torus (`K = 3, L = 4`) witness**: all-degree Dirac, boundary,
coboundary, and Hodge Laplacian annihilation (`cubicalTorus_all_deg_dirac_mulVec_one 3 4`) holds,
yielding for every degree `k : ℕ` a `25 * π`-periodic nonlinear Stuart–Landau GTDS trajectory on
`CubicalTorusCell 3 4 k`, nonconstant for every active degree `k ≤ 3`. -/
theorem cubicalTorus_3d_gtds_witness :
    let σ : ℂ := ⟨0.2, 0.3⟩
    let β : ℂ := ⟨1, 1.1⟩
    let γ₀₁ : Matrix (Fin 2) (Fin 2) ℝ := -slCouplingBlock ⟨1, -0.5⟩
    let γ₁₁ : Matrix (Fin 2) (Fin 2) ℝ := -slCouplingBlock ⟨-0.5, -0.24⟩
    let γ₁₂ : Matrix (Fin 2) (Fin 2) ℝ := -slCouplingBlock ⟨-0.5, -0.24⟩
    let γ₂₂ : Matrix (Fin 2) (Fin 2) ℝ := -slCouplingBlock ⟨1, -0.5⟩
    (∀ k : ℕ,
      (match k with
        | 0 => cubicalTorusBoundary 3 4 0 *ᵥ (fun _ ↦ (1 : ℝ))
        | m + 1 => (cubicalTorusBoundary 3 4 m)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) +
            cubicalTorusBoundary 3 4 (m + 1) *ᵥ (fun _ ↦ (1 : ℝ)) :
          CubicalTorusCell 3 4 k → ℝ) = 0) ∧
    (∀ k : ℕ, (cubicalTorusBoundary 3 4 k)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
      cubicalTorusBoundary 3 4 k *ᵥ (fun _ ↦ (1 : ℝ)) = 0) ∧
    (∀ k : ℕ, cubicalTorusLaplacian 3 4 k *ᵥ (fun _ ↦ (1 : ℝ)) = 0) ∧
    (∀ k : ℕ,
      let X : ℝ → SpinorIdx (CubicalTorusCell 3 4 k) (CubicalTorusCell 3 4 (k + 1))
          (CubicalTorusCell 3 4 (k + 2)) × Fin 2 → ℝ :=
        fun t ↦ gtdsTensorVec (spinorVec (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1))
          (complexToFinTwo (slLimitCycle σ β t))
      let T : ℝ := 2 * Real.pi / slFrequency σ β
      0 < T ∧ Function.Periodic X T ∧ (k ≤ 3 → X 0 ≠ X (T / 2)) ∧
        IsGTDSTrajectory (cubicalTorusBoundary 3 4 k) (cubicalTorusBoundary 3 4 (k + 1))
          γ₀₁ γ₁₁ γ₁₂ γ₂₂ (slRealField σ β) id X) := by
  dsimp only
  obtain ⟨hdir, hbd, hlap, h3⟩ := cubicalTorus_all_deg_dirac_mulVec_one 3 4
  refine ⟨hdir, hbd, hlap, fun k ↦ ?_⟩
  let σ : ℂ := ⟨0.2, 0.3⟩
  let β : ℂ := ⟨1, 1.1⟩
  have hσ : 0 < σ.re := by norm_num [σ]
  have hβ : 0 < β.re := by norm_num [β]
  have hωpos : 0 < slFrequency σ β := by rw [slFrequency_def]; norm_num [σ, β]
  let T : ℝ := 2 * Real.pi / slFrequency σ β
  have hT : 0 < T := div_pos (mul_pos two_pos Real.pi_pos) hωpos
  have hu : IsGTDSSignVec (fun _ : CubicalTorusCell 3 4 k ↦ (1 : ℝ))
      (fun _ : CubicalTorusCell 3 4 (k + 1) ↦ (1 : ℝ))
      (fun _ : CubicalTorusCell 3 4 (k + 2) ↦ (1 : ℝ)) :=
    (isGTDSSignVec_iff _ _ _).mpr ⟨fun _ ↦ rfl, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl⟩
  have htraj := isGTDSTrajectory_slReal_periodic_of_diracOp_eq_zero
    (cubicalTorusBoundary_mul_cubicalTorusBoundary 3 4 k)
    (-slCouplingBlock ⟨1, -0.5⟩) (-slCouplingBlock ⟨-0.5, -0.24⟩)
    (-slCouplingBlock ⟨-0.5, -0.24⟩) (-slCouplingBlock ⟨1, -0.5⟩)
    hσ hβ hωpos.ne' hu (h3 k).1
  refine ⟨hT, htraj.2, fun hk heq ↦ ?_, htraj.1⟩
  obtain ⟨c⟩ := nonempty_cubicalTorusCell (K := 3) (L := 4) hk
  have hpt := congrFun heq (Sum.inl c, 0)
  have h0 : slLimitCycle σ β 0 = (slAmplitude σ β : ℂ) := by rw [slLimitCycle_def]; simp
  have hhalf : slLimitCycle σ β (T / 2) = -(slAmplitude σ β : ℂ) :=
    slLimitCycle_half_period hωpos.ne'
  have hamp := slAmplitude_pos hσ hβ
  simp only [gtdsTensorVec_apply, spinorVec_inl, one_mul, complexToFinTwo_apply] at hpt
  rw [h0, hhalf, Complex.ofReal_re, Complex.neg_re, Complex.ofReal_re] at hpt
  linarith

end BenchmarkWitnesses

end Papers.arxiv_2410_15338
