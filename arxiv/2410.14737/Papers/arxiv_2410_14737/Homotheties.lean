module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Drory, "Pair Space in Classical
   Mechanics I. The Three-Body Problem", arXiv:2410.14737 (v1),
   https://arxiv.org/abs/2410.14737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14737.LagrangeSolutions
public import Papers.arxiv_2410_14737.Collinear
public import PaperLib.Dynamics.NBody.Homothetic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Homothetic Three-Body Motions and Classification

Formalization of Section 7 (L541-556) and remaining Appendix A display errata (L616, L644) of
Alon Drory's *Pair Space in Classical Mechanics I. The Three-Body Problem* (`arXiv:2410.14737v1`),
proved under standard Lean axioms:

- **Homothetic pair motion and repaired equation**: predicate `IsHomotheticPairMotion`, automatic
  non-vanishing and smoothness of the scale factor $\lambda$ on open intervals, the repaired
  homothetic pair equation `homothetic_pair_ode_repaired`, and cross-product vanishing
  `homothetic_cross3_phi_eq_zero`.
- **Pair angular momentum conservation and Euler/Lagrange classification**: individual
  conservation (and vanishing) of all three pair angular momenta along any homothetic solution on
  an open `OrdConnected` interval (`homothetic_pairAngMom_const`), the equilateral/collinear
  dichotomy `homothetic_euler_or_lagrange_dichotomy`, and exact determination of the collinear
  ratio $\alpha = \alpha(n, m)$ and 1D scale ODE (`homothetic_equilateral_ode`,
  `homothetic_collinear_ratio_and_ode`).
- **Explicit collapse and released-from-rest witnesses**: closed-form finite-time collapse
  $\lambda(t) = (1 - a t)^{2/(n+2)}$ for both equilateral Lagrange and collinear Euler triangles
  (`homothetic_equilateral_collapse`, `homothetic_collinear_collapse`), and local
  Picard–Lindelöf solutions released from rest with $\lambda(0) = 1$, $\dot{\lambda}(0) = 0$
  (`exists_homothetic_released_from_rest_equilateral`,
  `exists_homothetic_released_from_rest_collinear`).
- **Configuration-space and `Dynamics.homotheticMotion` bridges**: identification of
  `posFromPair` along homothetic curves with `Dynamics.homotheticMotion`
  (`posFromPair_homothetic_eq_homotheticMotion`, `posFromPair_threeBodyPairCoords_homothetic`),
  power-law central configuration bridge `collinear_isPowerLawCentralConfigWith`, and Newtonian
  ($n = 1$) `Dynamics.IsNewtonianSolutionOn` bridges via
  `Dynamics.isPowerLawCentralConfigWith_one_iff` and
  `Dynamics.isNewtonianSolutionOn_homotheticMotion`.

## Source correspondence

From `main.tex` (`arXiv:2410.14737v1`):
- Section 7 (L541-556): `IsHomotheticPairMotion`, `homothetic_pair_ode_repaired`,
  `homothetic_cross3_phi_eq_zero`, `homothetic_pairAngMom_const`,
  `homothetic_euler_or_lagrange_dichotomy`, `homothetic_equilateral_collapse`,
  `homothetic_collinear_collapse`, `exists_homothetic_released_from_rest_equilateral`,
  `exists_homothetic_released_from_rest_collinear`.

## Formalization notes

- Section 7 (L552) prints $(\ddot{\lambda}/\lambda)\mathbf{q}_{ij} + M\mathbf{q}_{ij} /
  q_{ij}^{n+1} - \mu_{ij}^{-1}\boldsymbol{\phi} = 0$, omitting the exponent factor $n$ and using
  denominator exponent $n + 1$ in place of $n + 2$ (`homothetic_pair_ode_repaired`). Refuted in
  `erratum_homothetic_eq_counterexample` (and `erratum_homothetic_eq_missing_n_counterexample`).
- Appendix A (L616 and L644) omits the factor $M^{-2}$ on the left-hand side of two intermediate
  display equations (and `j ≠ k` in L644), though the final kinetic energy identity (L650, Eq. 95)
  is exact (`erratum_appendixA_omitted_factor_counterexample`).
-/

public section

namespace Papers.arxiv_2410_14737

open Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Private algebraic and calculus helpers -/

private lemma threeBodyPhi_eq_zero_of_pairReducedMass_zero (n : ℝ) {m : Fin 3 → ℝ}
    {i j : Fin 3} (hμ : pairReducedMass m i j = 0) (q12 q23 q31 : Space3) :
    threeBodyPhi n m q12 q23 q31 = 0 := by
  rw [pairReducedMass_def, div_eq_zero_iff, mul_eq_zero] at hμ
  rw [threeBodyPhi_def]
  rcases hμ with (hi | hj) | hM
  · have hprod : m 0 * m 1 * m 2 = 0 := by
      fin_cases i <;> dsimp at hi <;> simp [hi]
    simp [hprod]
  · have hprod : m 0 * m 1 * m 2 = 0 := by
      fin_cases j <;> dsimp at hj <;> simp [hj]
    simp [hprod]
  · simp [hM]

private lemma cross3_pair_ode_eq_zero {μ : ℝ} {q φ : Space3} {c : ℝ}
    (heq : c • q - μ⁻¹ • φ = 0) (hμ0 : μ = 0 → φ = 0) :
    InnerProductGeometry.cross3 q φ = 0 := by
  by_cases hμ : μ = 0
  · rw [hμ0 hμ, InnerProductGeometry.cross3_zero_right]
  · have hcross := congrArg (InnerProductGeometry.cross3 q) heq
    rw [InnerProductGeometry.cross3_sub_right, InnerProductGeometry.cross3_smul_right,
      InnerProductGeometry.cross3_self, smul_zero, zero_sub,
      InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_zero_right, neg_eq_zero,
      smul_eq_zero] at hcross
    exact hcross.resolve_left (inv_ne_zero hμ)

private lemma rpow_add_one_of_pos {x : ℝ} (hx : 0 < x) (n : ℝ) :
    x ^ (n + 1) = x * x ^ n := by
  rw [show n + 1 = 1 + n by ring, Real.rpow_add hx, Real.rpow_one]

private lemma rpow_add_two_of_pos {x : ℝ} (hx : 0 < x) (n : ℝ) :
    x ^ (n + 2) = x * x ^ (n + 1) := by
  rw [show n + 2 = 1 + (n + 1) by ring, Real.rpow_add hx, Real.rpow_one]

private lemma twoBodyRHS_collinear_diff (n : ℝ) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {α : ℝ} (hα : 0 < α) {q12 : Space3} (hq12 : q12 ≠ 0) :
    let q23 := α • q12
    let q31 := -(1 + α) • q12
    let φ := threeBodyPhi n m q12 q23 q31
    let rhs1 := -(n * Dynamics.totalMass m / ‖q12‖ ^ (n + 2)) • q12 +
      (pairReducedMass m 0 1)⁻¹ • φ
    let rhs2 := -(n * Dynamics.totalMass m / ‖q23‖ ^ (n + 2)) • q23 +
      (pairReducedMass m 1 2)⁻¹ • φ
    rhs2 - α • rhs1 = (n * eulerFunc n m α / ‖q12‖ ^ (n + 2)) • q12 := by
  intro q23 q31 φ rhs1 rhs2
  have hM : Dynamics.totalMass m ≠ 0 := (Dynamics.totalMass_pos (by decide) hm).ne'
  have hm0 : m 0 ≠ 0 := (hm 0).ne'
  have hm1 : m 1 ≠ 0 := (hm 1).ne'
  have hm2 : m 2 ≠ 0 := (hm 2).ne'
  have htri : q12 + q23 + q31 = 0 := by dsimp [q23, q31]; module
  obtain ⟨_, hφ, _⟩ := threeBodyPhi_collinear n m hα (rfl : q23 = α • q12) htri
  have hq_pos : 0 < ‖q12‖ := norm_pos_iff.mpr hq12
  have hnorm : ‖q23‖ ^ (n + 2) = α ^ (n + 2) * ‖q12‖ ^ (n + 2) := by
    dsimp only [q23]
    rw [norm_smul, Real.norm_of_nonneg hα.le, Real.mul_rpow hα.le hq_pos.le]
  dsimp only [rhs1, rhs2, φ]
  rw [hφ, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  dsimp only [q23]
  rw [hnorm, smul_smul, ← add_smul, ← add_smul, ← sub_smul]
  congr 1
  rw [pairReducedMass_def, pairReducedMass_def, eulerFunc_def, rpow_add_two_of_pos hα n]
  have hq_pow : ‖q12‖ ^ (n + 2) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hαp : α ^ (n + 1) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  have h1αp : (1 + α) ^ (n + 1) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  field_simp [hM, hm0, hm1, hm2, hq_pow, hα_ne, hαp, h1αp]
  ring

private lemma homothetic_single_pair_ode {q : ℝ → Space3} {lam : ℝ → ℝ} {I : Set ℝ}
    (hIo : IsOpen I) (hq0_ne : q 0 ≠ 0) (hq_hom : ∀ s ∈ I, q s = lam s • q 0)
    (hq_diff : ∀ s ∈ I, DifferentiableAt ℝ q s) {t lam'' : ℝ} (ht : t ∈ I)
    (hlam_dd : HasDerivAt (deriv lam) lam'' t) (hlam_ne : lam t ≠ 0) {rhs : Space3}
    (hq_ode : HasDerivAt (deriv q) rhs t) :
    (lam'' / lam t) • q t - rhs = 0 := by
  let L : Space3 →L[ℝ] ℝ := (‖q 0‖ ^ 2)⁻¹ • innerSL ℝ (q 0)
  have hq0_sq : ‖q 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq0_ne)
  have hL_q0 : L (q 0) = 1 := by
    simp only [L, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      smul_eq_mul, inv_mul_cancel₀ hq0_sq]
  have hlam_diff : ∀ s ∈ I, DifferentiableAt ℝ lam s := by
    intro s hs
    have hev : lam =ᶠ[𝓝 s] fun u ↦ L (q u) := by
      filter_upwards [hIo.mem_nhds hs] with u hu
      rw [hq_hom u hu, map_smul, smul_eq_mul, hL_q0, mul_one]
    exact (L.differentiableAt.comp s (hq_diff s hs)).congr_of_eventuallyEq hev
  have hev_deriv : deriv q =ᶠ[𝓝 t] fun s ↦ deriv lam s • q 0 := by
    filter_upwards [hIo.mem_nhds ht] with s hs
    have hev_s : q =ᶠ[𝓝 s] fun u ↦ lam u • q 0 := by
      filter_upwards [hIo.mem_nhds hs] with u hu
      exact hq_hom u hu
    exact (((hlam_diff s hs).hasDerivAt.smul_const (q 0)).congr_of_eventuallyEq hev_s).deriv
  have hdd : HasDerivAt (deriv q) ((lam'' / lam t) • q t) t := by
    have hsm := (hlam_dd.smul_const (q 0)).congr_of_eventuallyEq hev_deriv
    convert hsm using 1
    rw [hq_hom t ht, smul_smul, div_mul_cancel₀ _ hlam_ne]
  rw [hq_ode.unique hdd, sub_self]

/-! ### Homothetic pair motion and repaired equations -/

/-- Homothetic pair-space motion: there exists a scalar scaling factor $\lambda$ such that
$0 \in I$ and $\mathbf{q}_{ij}(t) = \lambda(t)\mathbf{q}_{ij}(0)$ for all $t \in I$ and all three
cyclic pairs $(1, 2), (2, 3), (3, 1)$. -/
def IsHomotheticPairMotion (q12 q23 q31 : ℝ → Space3) (lam : ℝ → ℝ) (I : Set ℝ) : Prop :=
  0 ∈ I ∧ ∀ t ∈ I, q12 t = lam t • q12 0 ∧ q23 t = lam t • q23 0 ∧ q31 t = lam t • q31 0

lemma isHomotheticPairMotion_def (q12 q23 q31 : ℝ → Space3) (lam : ℝ → ℝ) (I : Set ℝ) :
    IsHomotheticPairMotion q12 q23 q31 lam I =
      (0 ∈ I ∧ ∀ t ∈ I, q12 t = lam t • q12 0 ∧ q23 t = lam t • q23 0 ∧ q31 t = lam t • q31 0) :=
  by rfl

@[simp, grind =]
lemma isHomotheticPairMotion_iff {q12 q23 q31 : ℝ → Space3} {lam : ℝ → ℝ} {I : Set ℝ} :
    IsHomotheticPairMotion q12 q23 q31 lam I ↔
      0 ∈ I ∧ ∀ t ∈ I, q12 t = lam t • q12 0 ∧ q23 t = lam t • q23 0 ∧ q31 t = lam t • q31 0 :=
  by rfl

/-- Along any homothetic motion with nonzero initial pair separation, $\lambda(0) = 1$. -/
lemma lam_zero_eq_one_of_homothetic {q12 q23 q31 : ℝ → Space3} {lam : ℝ → ℝ} {I : Set ℝ}
    (hmot : IsHomotheticPairMotion q12 q23 q31 lam I) (hq0 : q12 0 ≠ 0) :
    lam 0 = 1 := by
  rw [isHomotheticPairMotion_iff] at hmot
  have h0 := (hmot.2 0 hmot.1).1
  have hsub : (lam 0 - 1) • q12 0 = 0 := by
    rw [sub_smul, one_smul, ← h0, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hq0)

/-- Along any `IsThreeBodyPairSolution` satisfying `IsHomotheticPairMotion`, the scaling factor
$\lambda(t)$ is nonzero everywhere on $I$. -/
lemma lam_ne_zero_of_homothetic {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {lam : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hmot : IsHomotheticPairMotion q12 q23 q31 lam I) {t : ℝ} (ht : t ∈ I) :
    lam t ≠ 0 := by
  intro h0
  rw [isHomotheticPairMotion_iff] at hmot
  rw [isThreeBodyPairSolution_iff] at hsol
  have hqt : q12 t = lam t • q12 0 := (hmot.2 t ht).1
  rw [h0, zero_smul] at hqt
  exact (hsol t ht).1 hqt

/-- On an open set $I$, any scaling factor $\lambda$ of a homothetic `IsThreeBodyPairSolution`
is automatically twice differentiable at every $t \in I$. -/
theorem differentiableAt_lam_of_homothetic {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {lam : ℝ → ℝ} {I : Set ℝ} (hIo : IsOpen I)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hmot : IsHomotheticPairMotion q12 q23 q31 lam I) {t : ℝ} (ht : t ∈ I) :
    DifferentiableAt ℝ lam t ∧ ∃ lam'' : ℝ, HasDerivAt (deriv lam) lam'' t := by
  rw [isHomotheticPairMotion_iff] at hmot
  rw [isThreeBodyPairSolution_iff] at hsol
  have hq0 : q12 0 ≠ 0 := (hsol 0 hmot.1).1
  have hq0_sq : ‖q12 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq0)
  let L : Space3 →L[ℝ] ℝ := (‖q12 0‖ ^ 2)⁻¹ • innerSL ℝ (q12 0)
  have hL_q0 : L (q12 0) = 1 := by
    simp only [L, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      smul_eq_mul, inv_mul_cancel₀ hq0_sq]
  have hderiv_lam : ∀ s ∈ I, HasDerivAt lam (L (deriv q12 s)) s := by
    intro s hs
    have hev : lam =ᶠ[𝓝 s] fun u ↦ L (q12 u) := by
      filter_upwards [hIo.mem_nhds hs] with u hu
      rw [(hmot.2 u hu).1, map_smul, smul_eq_mul, hL_q0, mul_one]
    exact (L.hasFDerivAt.comp_hasDerivAt s (hsol s hs).2.2.2.2.1.hasDerivAt).congr_of_eventuallyEq
      hev
  have hev_dl : deriv lam =ᶠ[𝓝 t] fun s ↦ L (deriv q12 s) := by
    filter_upwards [hIo.mem_nhds ht] with s hs
    exact (hderiv_lam s hs).deriv
  have hdd := (L.hasFDerivAt.comp_hasDerivAt t
    (hsol t ht).2.2.2.2.2.2.2.1).congr_of_eventuallyEq hev_dl
  exact ⟨(hderiv_lam t ht).differentiableAt, _, hdd⟩

/-- **Repaired homothetic pair equations**: substituting $\mathbf{q}_{ij}(t) =
\lambda(t)\mathbf{q}_{ij}(0)$ into the three-body pair equations of motion on an open set $I$
yields $(\ddot{\lambda}/\lambda)\mathbf{q}_{ij} + n M \mathbf{q}_{ij}/\|\mathbf{q}_{ij}\|^{n+2} -
\mu_{ij}^{-1}\boldsymbol{\phi} = 0$ for each cyclic pair $(1, 2), (2, 3), (3, 1)$. -/
theorem homothetic_pair_ode_repaired {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {lam : ℝ → ℝ} {I : Set ℝ} (hIo : IsOpen I)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hmot : IsHomotheticPairMotion q12 q23 q31 lam I)
    {t lam'' : ℝ} (ht : t ∈ I) (hlam'' : HasDerivAt (deriv lam) lam'' t) :
    (lam'' / lam t) • q12 t + (n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t -
        (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 ∧
      (lam'' / lam t) • q23 t + (n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t -
        (pairReducedMass m 1 2)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 ∧
      (lam'' / lam t) • q31 t + (n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2)) • q31 t -
        (pairReducedMass m 2 0)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 := by
  have hlam_ne : lam t ≠ 0 := lam_ne_zero_of_homothetic hsol hmot ht
  rw [isHomotheticPairMotion_iff] at hmot
  rw [isThreeBodyPairSolution_iff] at hsol
  have h0 := hmot.1
  have hq12_0 := (hsol 0 h0).1
  have hq23_0 := (hsol 0 h0).2.1
  have hq31_0 := (hsol 0 h0).2.2.1
  obtain ⟨_, _, _, _, _, _, _, hode12, hode23, hode31⟩ := hsol t ht
  have h1 := homothetic_single_pair_ode hIo hq12_0 (fun s hs ↦ (hmot.2 s hs).1)
    (fun s hs ↦ (hsol s hs).2.2.2.2.1) ht hlam'' hlam_ne hode12
  have h2 := homothetic_single_pair_ode hIo hq23_0 (fun s hs ↦ (hmot.2 s hs).2.1)
    (fun s hs ↦ (hsol s hs).2.2.2.2.2.1) ht hlam'' hlam_ne hode23
  have h3 := homothetic_single_pair_ode hIo hq31_0 (fun s hs ↦ (hmot.2 s hs).2.2)
    (fun s hs ↦ (hsol s hs).2.2.2.2.2.2.1) ht hlam'' hlam_ne hode31
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1]; module
  · rw [← h2]; module
  · rw [← h3]; module

/-- Along any homothetic `IsThreeBodyPairSolution` on an open set $I$, the multiplier vector
$\boldsymbol{\phi}$ is collinear with every pair vector $\mathbf{q}_{ij}$. -/
theorem homothetic_cross3_phi_eq_zero {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {lam : ℝ → ℝ} {I : Set ℝ} (hIo : IsOpen I)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hmot : IsHomotheticPairMotion q12 q23 q31 lam I) {t : ℝ} (ht : t ∈ I) :
    InnerProductGeometry.cross3 (q12 t) (threeBodyPhi n m (q12 t) (q23 t) (q31 t)) = 0 ∧
      InnerProductGeometry.cross3 (q23 t) (threeBodyPhi n m (q12 t) (q23 t) (q31 t)) = 0 ∧
      InnerProductGeometry.cross3 (q31 t) (threeBodyPhi n m (q12 t) (q23 t) (q31 t)) = 0 := by
  obtain ⟨_, lam'', hlam''⟩ := differentiableAt_lam_of_homothetic hIo hsol hmot ht
  obtain ⟨he12, he23, he31⟩ := homothetic_pair_ode_repaired hIo hsol hmot ht hlam''
  rw [← add_smul] at he12 he23 he31
  have h0 : ∀ i j, pairReducedMass m i j = 0 →
      threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 :=
    fun _ _ h ↦ threeBodyPhi_eq_zero_of_pairReducedMass_zero n h _ _ _
  exact ⟨cross3_pair_ode_eq_zero he12 (h0 0 1), cross3_pair_ode_eq_zero he23 (h0 1 2),
    cross3_pair_ode_eq_zero he31 (h0 2 0)⟩

/-! ### Angular momentum conservation and classification of homothetic motions -/

/-- **Conservation of all pair angular momenta along homothetic motions**: along any
`IsHomotheticPairMotion` solving `IsThreeBodyPairSolution` on an open `OrdConnected` interval $I$,
all three pair angular momenta $\mathbf{L}_{12}, \mathbf{L}_{23}, \mathbf{L}_{31}$ are constant on
$I$. -/
theorem homothetic_pairAngMom_const {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {lam : ℝ → ℝ} {I : Set ℝ}
    (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hmot : IsHomotheticPairMotion q12 q23 q31 lam I) :
    (∃ L₁ : Space3, ∀ t ∈ I,
      pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) = L₁) ∧
    (∃ L₂ : Space3, ∀ t ∈ I,
      pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) = L₂) ∧
    (∃ L₃ : Space3, ∀ t ∈ I,
      pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = L₃) :=
  ⟨(pairAngMom_01_const_iff hIo hIc hsol).mpr fun _ ht ↦
      (homothetic_cross3_phi_eq_zero hIo hsol hmot ht).1,
   (pairAngMom_12_const_iff hIo hIc hsol).mpr fun _ ht ↦
      (homothetic_cross3_phi_eq_zero hIo hsol hmot ht).2.1,
   (pairAngMom_20_const_iff hIo hIc hsol).mpr fun _ ht ↦
      (homothetic_cross3_phi_eq_zero hIo hsol hmot ht).2.2⟩

/-- **Equilateral homothetic 1D ODE**: when an `IsHomotheticPairMotion` solving
`IsThreeBodyPairSolution` on open `I` is equilateral at $t = 0$ and $\lambda(t) > 0$,
$\boldsymbol{\phi}(t) = 0$ and $\ddot{\lambda}(t) = -n M / (\lambda(t)^{n+1}
\|\mathbf{q}_{12}(0)\|^{n+2})$. -/
theorem homothetic_equilateral_ode {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {lam : ℝ → ℝ} {I : Set ℝ} (hIo : IsOpen I)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hmot : IsHomotheticPairMotion q12 q23 q31 lam I)
    (heq0 : ‖q23 0‖ = ‖q12 0‖ ∧ ‖q31 0‖ = ‖q12 0‖)
    {t lam'' : ℝ} (ht : t ∈ I) (hlam_pos : 0 < lam t) (hlam'' : HasDerivAt (deriv lam) lam'' t) :
    threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 ∧
      lam'' = -(n * Dynamics.totalMass m / (lam t ^ (n + 1) * ‖q12 0‖ ^ (n + 2))) := by
  have heq_ode := (homothetic_pair_ode_repaired hIo hsol hmot ht hlam'').1
  rw [isHomotheticPairMotion_iff] at hmot
  obtain ⟨hq12_eq, hq23_eq, hq31_eq⟩ := hmot.2 t ht
  rw [isThreeBodyPairSolution_iff] at hsol
  obtain ⟨hq12_ne, _, _, htri, _⟩ := hsol t ht
  have hn12 : ‖q12 t‖ = lam t * ‖q12 0‖ := by
    rw [hq12_eq, norm_smul, Real.norm_of_nonneg hlam_pos.le]
  have hn23 : ‖q23 t‖ = ‖q31 t‖ := by
    rw [hq23_eq, hq31_eq, norm_smul, norm_smul, heq0.1, heq0.2]
  have hn31 : ‖q31 t‖ = ‖q12 t‖ := by
    rw [hq31_eq, hq12_eq, norm_smul, norm_smul, heq0.2]
  have hphi : threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 :=
    threeBodyPhi_eq_zero_of_equilateral n m hn23 hn31 htri
  rw [hphi, smul_zero, sub_zero, ← add_smul] at heq_ode
  have hsc : lam'' / lam t + n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2) = 0 :=
    (smul_eq_zero.mp heq_ode).resolve_right hq12_ne
  refine ⟨hphi, ?_⟩
  have hq0_pos : 0 < ‖q12 0‖ := norm_pos_iff.mpr (hsol 0 hmot.1).1
  rw [hn12, Real.mul_rpow hlam_pos.le hq0_pos.le, rpow_add_two_of_pos hlam_pos n] at hsc
  have hlam_ne : lam t ≠ 0 := hlam_pos.ne'
  have hmul := congrArg (lam t * ·) hsc
  rw [mul_add, mul_zero, mul_div_cancel₀ _ hlam_ne, mul_assoc (lam t),
    mul_comm (lam t) (lam t ^ (n + 1) * ‖q12 0‖ ^ (n + 2)), ← div_div _ _ (lam t),
    mul_div_cancel₀ _ hlam_ne] at hmul
  exact eq_neg_of_add_eq_zero_left hmul

/-- **Collinear homothetic ratio and 1D ODE**: if a homothetic `IsThreeBodyPairSolution` on open
$I$ with $n > 0$ and positive masses is collinear at $t = 0$ with sequential positive ratio
$\mathbf{q}_{23}(0) = \alpha \mathbf{q}_{12}(0)$ ($\alpha > 0$) and $\lambda(t) > 0$, then
$E(\alpha) = 0$ (so $\alpha = \alpha(n, m)$) and $\ddot{\lambda}(t) = -n \kappa /
(\lambda(t)^{n+1} \|\mathbf{q}_{12}(0)\|^{n+2})$. -/
theorem homothetic_collinear_ratio_and_ode {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {q12 q23 q31 : ℝ → Space3} {lam : ℝ → ℝ} {I : Set ℝ}
    (hIo : IsOpen I) (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hmot : IsHomotheticPairMotion q12 q23 q31 lam I)
    {α : ℝ} (hα : 0 < α) (hq23_0 : q23 0 = α • q12 0)
    {t lam'' : ℝ} (ht : t ∈ I) (hlam_pos : 0 < lam t) (hlam'' : HasDerivAt (deriv lam) lam'' t) :
    eulerFunc n m α = 0 ∧ α = eulerAlpha n m ∧
      lam'' = -(n * (Dynamics.totalMass m - m 2 *
        (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1))) /
        (lam t ^ (n + 1) * ‖q12 0‖ ^ (n + 2))) := by
  obtain ⟨he12, he23, _⟩ := homothetic_pair_ode_repaired hIo hsol hmot ht hlam''
  rw [isHomotheticPairMotion_iff] at hmot
  obtain ⟨hq12_eq, hq23_eq, _⟩ := hmot.2 t ht
  rw [isThreeBodyPairSolution_iff] at hsol
  obtain ⟨hq12_ne, _, _, htri, _⟩ := hsol t ht
  have hq23_t : q23 t = α • q12 t := by
    rw [hq23_eq, hq23_0, hq12_eq, smul_smul, smul_smul, mul_comm]
  have hq31_t : q31 t = -(1 + α) • q12 t :=
    (threeBodyPhi_collinear n m hα hq23_t htri).1
  have hsub1 : (lam'' / lam t) • q12 t =
      -(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t +
        (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t) := by
    rw [← sub_zero ((lam'' / lam t) • q12 t), ← he12]; module
  have hsub2 : (lam'' / lam t) • q23 t =
      -(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t +
        (pairReducedMass m 1 2)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t) := by
    rw [← sub_zero ((lam'' / lam t) • q23 t), ← he23]; module
  have hdiff_zero :
      (-(n * Dynamics.totalMass m / ‖α • q12 t‖ ^ (n + 2)) • (α • q12 t) +
          (pairReducedMass m 1 2)⁻¹ • threeBodyPhi n m (q12 t) (α • q12 t) (-(1 + α) • q12 t)) -
        α • (-(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t +
          (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m (q12 t) (α • q12 t) (-(1 + α) • q12 t)) =
      0 := by
    rw [← hq23_t, ← hq31_t, ← hsub2, ← hsub1, hq23_t, smul_smul, smul_smul, mul_comm, sub_self]
  rw [twoBodyRHS_collinear_diff n hm hα hq12_ne] at hdiff_zero
  have hq_pow : ‖q12 t‖ ^ (n + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hq12_ne) _).ne'
  have hE : eulerFunc n m α = 0 := by
    have hsc := (smul_eq_zero.mp hdiff_zero).resolve_right hq12_ne
    rw [div_eq_zero_iff, mul_eq_zero] at hsc
    exact (hsc.resolve_right hq_pow).resolve_left hn.ne'
  have hα_eq : α = eulerAlpha n m := eulerAlpha_unique hn hm hα hE
  have hM : Dynamics.totalMass m ≠ 0 := (Dynamics.totalMass_pos (by decide) hm).ne'
  have hm0 : m 0 ≠ 0 := (hm 0).ne'
  have hm1 : m 1 ≠ 0 := (hm 1).ne'
  obtain ⟨_, hφ_eq, _⟩ := threeBodyPhi_collinear n m hα hq23_t htri
  have hκ_eq :
      (n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t -
          (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t) =
        (n * (Dynamics.totalMass m - m 2 *
          (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1))) / ‖q12 t‖ ^ (n + 2)) • q12 t := by
    rw [hφ_eq, smul_smul, ← sub_smul]
    congr 1
    rw [pairReducedMass_def]
    field_simp [hM, hm0, hm1]
  have he12' :
      (lam'' / lam t) • q12 t +
        ((n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t -
          (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) = 0 := by
    rw [← he12]; module
  rw [hκ_eq, ← add_smul] at he12'
  have hsc : lam'' / lam t + n * (Dynamics.totalMass m - m 2 *
      (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1))) / ‖q12 t‖ ^ (n + 2) = 0 :=
    (smul_eq_zero.mp he12').resolve_right hq12_ne
  refine ⟨hE, hα_eq, ?_⟩
  have hq0_pos : 0 < ‖q12 0‖ := norm_pos_iff.mpr (hsol 0 hmot.1).1
  have hn12 : ‖q12 t‖ = lam t * ‖q12 0‖ := by
    rw [hq12_eq, norm_smul, Real.norm_of_nonneg hlam_pos.le]
  rw [hn12, Real.mul_rpow hlam_pos.le hq0_pos.le, rpow_add_two_of_pos hlam_pos n] at hsc
  have hlam_ne : lam t ≠ 0 := hlam_pos.ne'
  have hmul := congrArg (lam t * ·) hsc
  rw [mul_add, mul_zero, mul_div_cancel₀ _ hlam_ne, mul_assoc (lam t),
    mul_comm (lam t) (lam t ^ (n + 1) * ‖q12 0‖ ^ (n + 2)), ← div_div _ _ (lam t),
    mul_div_cancel₀ _ hlam_ne] at hmul
  exact eq_neg_of_add_eq_zero_left hmul

/-- **Classification of homothetic motions (Euler/Lagrange dichotomy)**: any homothetic
`IsThreeBodyPairSolution` with $n > 0$ and positive masses on an open set $I$ is either
equilateral (both at $t$ and at $t = 0$) or collinear (both at $t$ and at $t = 0$); in the
sequentially ordered collinear case $\mathbf{q}_{23}(0) = \alpha \mathbf{q}_{12}(0)$
($\alpha > 0$) with $\lambda(t) > 0$, necessarily $\alpha = \alpha(n, m)$ and $\lambda$ satisfies
the effective 1D Kepler ODE. -/
theorem homothetic_euler_or_lagrange_dichotomy {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {q12 q23 q31 : ℝ → Space3} {lam : ℝ → ℝ} {I : Set ℝ}
    (hIo : IsOpen I) (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hmot : IsHomotheticPairMotion q12 q23 q31 lam I) {t : ℝ} (ht : t ∈ I) :
    ((‖q12 t‖ = ‖q23 t‖ ∧ ‖q23 t‖ = ‖q31 t‖ ∧
        ‖q12 0‖ = ‖q23 0‖ ∧ ‖q23 0‖ = ‖q31 0‖) ∨
      (InnerProductGeometry.cross3 (q12 t) (q23 t) = 0 ∧
        InnerProductGeometry.cross3 (q12 0) (q23 0) = 0)) ∧
      (∀ {α : ℝ}, 0 < α → q23 0 = α • q12 0 → 0 < lam t → ∀ {lam'' : ℝ},
        HasDerivAt (deriv lam) lam'' t →
        eulerFunc n m α = 0 ∧ α = eulerAlpha n m ∧
          lam'' = -(n * (Dynamics.totalMass m - m 2 *
            (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1))) /
            (lam t ^ (n + 1) * ‖q12 0‖ ^ (n + 2)))) := by
  have hlam_ne : lam t ≠ 0 := lam_ne_zero_of_homothetic hsol hmot ht
  have hcross := homothetic_cross3_phi_eq_zero hIo hsol hmot ht
  have hsol' := isThreeBodyPairSolution_iff.mp hsol
  obtain ⟨hq12, hq23, hq31, htri, _⟩ := hsol' t ht
  have hdich := (cross3_threeBodyPhi_all_zero_iff hn hm hq12 hq23 hq31 htri).mp hcross
  have hmot' := (isHomotheticPairMotion_iff.mp hmot).2 t ht
  refine ⟨?_, fun hα hq23_0 hlam_pos _ hlam'' ↦
    homothetic_collinear_ratio_and_ode hn hm hIo hsol hmot hα hq23_0 ht hlam_pos hlam''⟩
  rcases hdich with ⟨h12, h23⟩ | hcol
  · have hnorm_pos : 0 < |lam t| := abs_pos.mpr hlam_ne
    have h12_0 : ‖q12 0‖ = ‖q23 0‖ := by
      rw [hmot'.1, hmot'.2.1, norm_smul, norm_smul, Real.norm_eq_abs] at h12
      exact mul_left_cancel₀ hnorm_pos.ne' h12
    have h23_0 : ‖q23 0‖ = ‖q31 0‖ := by
      rw [hmot'.2.1, hmot'.2.2, norm_smul, norm_smul, Real.norm_eq_abs] at h23
      exact mul_left_cancel₀ hnorm_pos.ne' h23
    exact Or.inl ⟨h12, h23, h12_0, h23_0⟩
  · have hcol0 : InnerProductGeometry.cross3 (q12 0) (q23 0) = 0 := by
      rw [hmot'.1, hmot'.2.1, InnerProductGeometry.cross3_smul_left,
        InnerProductGeometry.cross3_smul_right, smul_smul, smul_eq_zero] at hcol
      exact hcol.resolve_left (mul_ne_zero hlam_ne hlam_ne)
    exact Or.inr ⟨hcol, hcol0⟩

/-! ### Closed-form collapse and released-from-rest Picard–Lindelöf witnesses -/

private lemma hasDerivAt_deriv_collapseScale {n K : ℝ} (hn : 0 < n) (hK : 0 < K) :
    let a := Real.sqrt (K * (n + 2) ^ 2 / (2 * n))
    let lam : ℝ → ℝ := fun t ↦ (1 - a * t) ^ (2 / (n + 2))
    0 < a ∧ (0 : ℝ) ∈ Set.Iio (1 / a) ∧ lam 0 = 1 ∧
      Tendsto lam (𝓝[<] (1 / a)) (𝓝 0) ∧
      ∀ t ∈ Set.Iio (1 / a),
        0 < lam t ∧ DifferentiableAt ℝ lam t ∧
          HasDerivAt (deriv lam) (-K / lam t ^ (n + 1)) t := by
  intro a lam
  have hn2 : 0 < n + 2 := by linarith
  have hrad : 0 < K * (n + 2) ^ 2 / (2 * n) := by positivity
  have ha : 0 < a := Real.sqrt_pos.mpr hrad
  have ha_sq : a ^ 2 = K * (n + 2) ^ 2 / (2 * n) := Real.sq_sqrt hrad.le
  have h0_mem : (0 : ℝ) ∈ Set.Iio (1 / a) := one_div_pos.mpr ha
  have hlam0 : lam 0 = 1 := by simp [lam]
  have hlim : Tendsto lam (𝓝[<] (1 / a)) (𝓝 0) := by
    have hcont : ContinuousAt lam (1 / a) := by
      have h1 : ContinuousAt (fun t : ℝ ↦ 1 - a * t) (1 / a) :=
        continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
      have h2 : ContinuousAt (fun x : ℝ ↦ x ^ (2 / (n + 2))) (1 - a * (1 / a)) :=
        Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
      exact ContinuousAt.comp (g := fun x : ℝ ↦ x ^ (2 / (n + 2))) h2 h1
    have hval : lam (1 / a) = 0 := by
      dsimp only [lam]
      rw [mul_one_div_cancel ha.ne', sub_self, Real.zero_rpow (by positivity)]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hpos_base : ∀ t ∈ Set.Iio (1 / a), 0 < 1 - a * t := fun t ht ↦ by
    have hlt : a * t < a * (1 / a) := mul_lt_mul_of_pos_left ht ha
    rw [mul_one_div_cancel ha.ne'] at hlt
    linarith
  have hhd1 : ∀ t ∈ Set.Iio (1 / a),
      HasDerivAt lam ((-a * (2 / (n + 2))) * (1 - a * t) ^ (2 / (n + 2) - 1)) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - a * s) (-a) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul a)).congr_deriv (by ring)
    have hr := (Real.hasDerivAt_rpow_const (p := 2 / (n + 2)) (Or.inl (hpos_base t ht).ne')).comp
      t hlin
    exact hr.congr_deriv (by ring)
  refine ⟨ha, h0_mem, hlam0, hlim, fun t ht ↦ ?_⟩
  have h1t : 0 < 1 - a * t := hpos_base t ht
  have hpos_t : 0 < lam t := Real.rpow_pos_of_pos h1t _
  have hdiff_t : DifferentiableAt ℝ lam t := (hhd1 t ht).differentiableAt
  have hev : deriv lam =ᶠ[𝓝 t]
      fun s ↦ (-a * (2 / (n + 2))) * (1 - a * s) ^ (2 / (n + 2) - 1) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    exact (hhd1 s hs).deriv
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - a * s) (-a) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul a)).congr_deriv (by ring)
  have hhd2 := (((Real.hasDerivAt_rpow_const (p := 2 / (n + 2) - 1) (Or.inl h1t.ne')).comp t
    hlin).const_mul (-a * (2 / (n + 2)))).congr_of_eventuallyEq hev
  refine ⟨hpos_t, hdiff_t, hhd2.congr_deriv ?_⟩
  have hexp : 2 / (n + 2) - 1 - 1 = -(2 * (n + 1) / (n + 2)) := by
    field_simp [hn2.ne']
    ring
  have hrpow : (1 - a * t) ^ (-(2 * (n + 1) / (n + 2))) = (lam t ^ (n + 1))⁻¹ := by
    dsimp only [lam]
    rw [Real.rpow_neg h1t.le, ← Real.rpow_mul h1t.le]
    congr 2
    ring
  rw [hexp, hrpow, ← div_eq_mul_inv]
  have hcoef : (-a * (2 / (n + 2))) * ((2 / (n + 2) - 1) * (-a)) = -K := by
    calc (-a * (2 / (n + 2))) * ((2 / (n + 2) - 1) * (-a))
        = a ^ 2 * (2 / (n + 2) * (2 / (n + 2) - 1)) := by ring
      _ = (K * (n + 2) ^ 2 / (2 * n)) * (2 / (n + 2) * (2 / (n + 2) - 1)) := by rw [ha_sq]
      _ = -K := by
        field_simp [hn.ne', hn2.ne']
        ring
  calc (-a * (2 / (n + 2))) * ((2 / (n + 2) - 1) * (lam t ^ (n + 1))⁻¹ * (-a))
      = ((-a * (2 / (n + 2))) * ((2 / (n + 2) - 1) * (-a))) / lam t ^ (n + 1) := by ring
    _ = -K / lam t ^ (n + 1) := by rw [hcoef]

private lemma exists_scale_released_from_rest (n K : ℝ) :
    ∃ (δ : ℝ) (lam : ℝ → ℝ),
      0 < δ ∧ lam 0 = 1 ∧ deriv lam 0 = 0 ∧
      ∀ t ∈ Set.Ioo (-δ) δ,
        0 < lam t ∧ DifferentiableAt ℝ lam t ∧
          HasDerivAt (deriv lam) (-K / lam t ^ (n + 1)) t := by
  let z₀ : ℝ × ℝ := (1, 0)
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, -K * p.1 ^ (-(n + 1)))
  have hF_cd : ContDiffAt ℝ 1 F z₀ := by
    have hfst : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.1) z₀ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt
    have hsnd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.2) z₀ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt
    have hrpow : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.1 ^ (-(n + 1))) z₀ :=
      hfst.rpow_const_of_ne one_ne_zero
    exact hsnd.prodMk (contDiffAt_const.mul hrpow)
  obtain ⟨ε, hε, a, r, L, M, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hF_cd
  have hPL0 := hPL 0
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL0 (Metric.mem_closedBall_self hr.le)
  let β : ℝ → ℝ × ℝ :=
    (ODE.FunSpace.next hPL0 (Metric.mem_closedBall_self hr.le) α).compProj
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  have hβ0 : β 0 = z₀ := by
    dsimp only [β]
    rw [ODE.FunSpace.compProj_of_mem h0_icc, ODE.FunSpace.next_apply₀]
  have hβ_cont : Continuous β := ODE.FunSpace.continuous_compProj _
  have hβ_mem : ∀ t, β t ∈ Metric.closedBall z₀ a := fun t ↦
    ODE.FunSpace.compProj_mem_closedBall _ hPL0.mul_max_le
  have hβ_picard : ∀ t ∈ Set.Icc (0 - ε) (0 + ε), β t = ODE.picard (fun _ ↦ F) 0 z₀ β t := by
    intro t ht
    dsimp only [β]
    rw [ODE.FunSpace.compProj_of_mem ht, ODE.FunSpace.next_apply, hα]
  have hβ_deriv : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt β (F (β t)) t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 - ε) (0 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpic : HasDerivWithinAt (ODE.picard (fun _ ↦ F) 0 z₀ β) (F (β t))
        (Set.Icc (0 - ε) (0 + ε)) t :=
      ODE.hasDerivWithinAt_picard_Icc h0_icc hPL0.continuousOn_uncurry hβ_cont.continuousOn
        (fun s _ ↦ hβ_mem s) z₀ ht_icc
    have hwin : HasDerivWithinAt β (F (β t)) (Set.Icc (0 - ε) (0 + ε)) t :=
      hpic.congr (fun s hs ↦ hβ_picard s hs) (hβ_picard t ht_icc)
    exact hwin.hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  have hpos_nhds : {t : ℝ | 0 < (β t).1} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_Ioi.preimage (continuous_fst.comp hβ_cont)).mem_nhds (by simp [hβ0, z₀])
  obtain ⟨δ', hδ'_pos, hδ'_ball⟩ := Metric.mem_nhds_iff.mp hpos_nhds
  let δ : ℝ := min ε δ'
  have hδ : 0 < δ := lt_min hε hδ'_pos
  have hIoo_sub_ε : Set.Ioo (-δ) δ ⊆ Set.Ioo (-ε) ε := fun t ht ↦
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ε δ')) ht.1,
      lt_of_lt_of_le ht.2 (min_le_left ε δ')⟩
  have hpos_Ioo : ∀ t ∈ Set.Ioo (-δ) δ, 0 < (β t).1 := fun t ht ↦ by
    apply hδ'_ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right ε δ')) ht.1,
      lt_of_lt_of_le ht.2 (min_le_right ε δ')⟩
  let lam : ℝ → ℝ := fun t ↦ (β t).1
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hhd1 : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt lam (β t).2 t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hβ_deriv t (hIoo_sub_ε ht))
  have hhd2 : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt (fun s ↦ (β s).2) (F (β t)).2 t := fun t ht ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hβ_deriv t (hIoo_sub_ε ht))
  refine ⟨δ, lam, hδ, by simp [lam, hβ0, z₀], ?_, fun t ht ↦ ?_⟩
  · rw [(hhd1 0 h0_mem).deriv, hβ0]
  · have hpos_t : 0 < lam t := hpos_Ioo t ht
    have hev : deriv lam =ᶠ[𝓝 t] fun s ↦ (β s).2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hhd1 s hs).deriv
    refine ⟨hpos_t, (hhd1 t ht).differentiableAt,
      ((hhd2 t ht).congr_of_eventuallyEq hev).congr_deriv ?_⟩
    dsimp only [F, lam]
    rw [Real.rpow_neg hpos_t.le, div_eq_mul_inv]

private lemma homothetic_equilateral_of_scale_ode {n : ℝ} {m : Fin 3 → ℝ}
    {q12₀ q23₀ q31₀ : Space3} (hq12₀ : q12₀ ≠ 0) (htri₀ : q12₀ + q23₀ + q31₀ = 0)
    (h23₀ : ‖q23₀‖ = ‖q12₀‖) (h31₀ : ‖q31₀‖ = ‖q12₀‖) {lam : ℝ → ℝ} {I : Set ℝ}
    (hIo : IsOpen I) (h0 : (0 : ℝ) ∈ I) (hlam0 : lam 0 = 1)
    (hlam_pos : ∀ t ∈ I, 0 < lam t) (hlam_diff : ∀ t ∈ I, DifferentiableAt ℝ lam t)
    (hlam_ode : ∀ t ∈ I, HasDerivAt (deriv lam)
      (-(n * Dynamics.totalMass m / ‖q12₀‖ ^ (n + 2)) / lam t ^ (n + 1)) t) :
    let q12 : ℝ → Space3 := fun t ↦ lam t • q12₀
    let q23 : ℝ → Space3 := fun t ↦ lam t • q23₀
    let q31 : ℝ → Space3 := fun t ↦ lam t • q31₀
    IsHomotheticPairMotion q12 q23 q31 lam I ∧ IsThreeBodyPairSolution n m q12 q23 q31 I := by
  intro q12 q23 q31
  have hq0_pos : 0 < ‖q12₀‖ := norm_pos_iff.mpr hq12₀
  have hq23₀ : q23₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at h23₀; linarith
  have hq31₀ : q31₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at h31₀; linarith
  have homot : IsHomotheticPairMotion q12 q23 q31 lam I := by
    rw [isHomotheticPairMotion_iff]
    refine ⟨h0, fun t _ ↦ ?_⟩
    dsimp only [q12, q23, q31]
    rw [hlam0, one_smul, one_smul, one_smul]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨homot, ?_⟩
  rw [isThreeBodyPairSolution_iff]
  intro t ht
  have hlt := hlam_pos t ht
  have hq12_t : q12 t ≠ 0 := smul_ne_zero hlt.ne' hq12₀
  have hq23_t : q23 t ≠ 0 := smul_ne_zero hlt.ne' hq23₀
  have hq31_t : q31 t ≠ 0 := smul_ne_zero hlt.ne' hq31₀
  have htri_t : q12 t + q23 t + q31 t = 0 := by
    dsimp only [q12, q23, q31]
    rw [← smul_add, ← smul_add, htri₀, smul_zero]
  have hn23_t : ‖q23 t‖ = ‖q31 t‖ := by
    dsimp only [q23, q31]
    rw [norm_smul, norm_smul, h23₀, h31₀]
  have hn31_t : ‖q31 t‖ = ‖q12 t‖ := by
    dsimp only [q31, q12]
    rw [norm_smul, norm_smul, h31₀]
  have hphi : threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 :=
    threeBodyPhi_eq_zero_of_equilateral n m hn23_t hn31_t htri_t
  simp only [hphi, smul_zero, add_zero]
  have hode_single : ∀ v₀ : Space3, ‖v₀‖ = ‖q12₀‖ →
      DifferentiableAt ℝ (fun s ↦ lam s • v₀) t ∧
      HasDerivAt (deriv (fun s ↦ lam s • v₀))
        (-(n * Dynamics.totalMass m / ‖lam t • v₀‖ ^ (n + 2)) • (lam t • v₀)) t := by
    intro v₀ hv₀
    have hd : DifferentiableAt ℝ (fun s ↦ lam s • v₀) t :=
      (hlam_diff t ht).hasDerivAt.smul_const v₀ |>.differentiableAt
    have hev : deriv (fun s ↦ lam s • v₀) =ᶠ[𝓝 t] fun s ↦ deriv lam s • v₀ := by
      filter_upwards [hIo.mem_nhds ht] with s hs
      exact ((hlam_diff s hs).hasDerivAt.smul_const v₀).deriv
    have hdd := ((hlam_ode t ht).smul_const v₀).congr_of_eventuallyEq hev
    refine ⟨hd, hdd.congr_deriv ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hlt.le, hv₀, Real.mul_rpow hlt.le hq0_pos.le,
      rpow_add_two_of_pos hlt n, smul_smul]
    congr 1
    have hlam_ne : lam t ≠ 0 := hlt.ne'
    have hln1 : lam t ^ (n + 1) ≠ 0 := (Real.rpow_pos_of_pos hlt _).ne'
    have hq0n : ‖q12₀‖ ^ (n + 2) ≠ 0 := (Real.rpow_pos_of_pos hq0_pos _).ne'
    field_simp
  obtain ⟨hd12, hode12⟩ := hode_single q12₀ rfl
  obtain ⟨hd23, hode23⟩ := hode_single q23₀ h23₀
  obtain ⟨hd31, hode31⟩ := hode_single q31₀ h31₀
  exact ⟨hq12_t, hq23_t, hq31_t, htri_t, hd12, hd23, hd31, hode12, hode23, hode31⟩

private lemma homothetic_collinear_of_scale_ode {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {q₀ : Space3} (hq₀ : q₀ ≠ 0) {lam : ℝ → ℝ} {I : Set ℝ}
    (hIo : IsOpen I) (h0 : (0 : ℝ) ∈ I) (hlam0 : lam 0 = 1)
    (hlam_pos : ∀ t ∈ I, 0 < lam t) (hlam_diff : ∀ t ∈ I, DifferentiableAt ℝ lam t)
    (hlam_ode : ∀ t ∈ I,
      HasDerivAt (deriv lam) (-(n * (Dynamics.totalMass m - m 2 *
        (1 + 1 / eulerAlpha n m ^ (n + 1) - 1 / (1 + eulerAlpha n m) ^ (n + 1))) /
        ‖q₀‖ ^ (n + 2)) / lam t ^ (n + 1)) t) :
    let α := eulerAlpha n m
    let q12 : ℝ → Space3 := fun t ↦ lam t • q₀
    let q23 : ℝ → Space3 := fun t ↦ α • q12 t
    let q31 : ℝ → Space3 := fun t ↦ -(1 + α) • q12 t
    IsHomotheticPairMotion q12 q23 q31 lam I ∧ IsThreeBodyPairSolution n m q12 q23 q31 I := by
  intro α q12 q23 q31
  have hα : 0 < α := eulerAlpha_pos hn hm
  have hE : eulerFunc n m α = 0 := eulerFunc_eulerAlpha hn hm
  have hq0_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀
  have hhom : IsHomotheticPairMotion q12 q23 q31 lam I := by
    rw [isHomotheticPairMotion_iff]
    refine ⟨h0, fun t _ ↦ ?_⟩
    dsimp only [q12, q23, q31]
    rw [hlam0, one_smul]
    exact ⟨rfl, by rw [smul_smul, smul_smul, mul_comm], by rw [smul_smul, smul_smul, mul_comm]⟩
  refine ⟨hhom, threeBodyPairSolution_collinear_of_twoBody hm hα hE ?_ ?_ ?_⟩
  · intro t ht; exact smul_ne_zero (hlam_pos t ht).ne' hq₀
  · intro t ht; exact ((hlam_diff t ht).hasDerivAt.smul_const q₀).differentiableAt
  · intro t ht
    have hlt := hlam_pos t ht
    have hev : deriv q12 =ᶠ[𝓝 t] fun s ↦ deriv lam s • q₀ := by
      filter_upwards [hIo.mem_nhds ht] with s hs
      exact ((hlam_diff s hs).hasDerivAt.smul_const q₀).deriv
    have hdd := ((hlam_ode t ht).smul_const q₀).congr_of_eventuallyEq hev
    refine hdd.congr_deriv ?_
    dsimp only [q12, α]
    rw [norm_smul, Real.norm_of_nonneg hlt.le, Real.mul_rpow hlt.le hq0_pos.le,
      rpow_add_two_of_pos hlt n, smul_smul]
    congr 1
    have hlam_ne : lam t ≠ 0 := hlt.ne'
    have hln1 : lam t ^ (n + 1) ≠ 0 := (Real.rpow_pos_of_pos hlt _).ne'
    have hq0n : ‖q₀‖ ^ (n + 2) ≠ 0 := (Real.rpow_pos_of_pos hq0_pos _).ne'
    field_simp

/-- **Closed-form equilateral homothetic collapse**: for any $n > 0$, positive masses, and nonzero
equilateral triangle $(\mathbf{q}_{12}(0), \mathbf{q}_{23}(0), \mathbf{q}_{31}(0))$, the explicit
scale $\lambda(t) = (1 - a t)^{2/(n+2)}$ produces an equilateral homothetic
`IsThreeBodyPairSolution` on $(-\infty, 1/a)$ collapsing to $0$ as $t \to (1/a)^-$. -/
theorem homothetic_equilateral_collapse {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {q12₀ q23₀ q31₀ : Space3} (hq12₀ : q12₀ ≠ 0) (htri₀ : q12₀ + q23₀ + q31₀ = 0)
    (h23₀ : ‖q23₀‖ = ‖q12₀‖) (h31₀ : ‖q31₀‖ = ‖q12₀‖) :
    let K := n * Dynamics.totalMass m / ‖q12₀‖ ^ (n + 2)
    let a := Real.sqrt (K * (n + 2) ^ 2 / (2 * n))
    let lam : ℝ → ℝ := fun t ↦ (1 - a * t) ^ (2 / (n + 2))
    let q12 : ℝ → Space3 := fun t ↦ lam t • q12₀
    let q23 : ℝ → Space3 := fun t ↦ lam t • q23₀
    let q31 : ℝ → Space3 := fun t ↦ lam t • q31₀
    0 < a ∧ (0 : ℝ) ∈ Set.Iio (1 / a) ∧ lam 0 = 1 ∧
      Tendsto lam (𝓝[<] (1 / a)) (𝓝 0) ∧
      (∀ t ∈ Set.Iio (1 / a), 0 < lam t ∧ HasDerivAt (deriv lam) (-K / lam t ^ (n + 1)) t) ∧
      IsHomotheticPairMotion q12 q23 q31 lam (Set.Iio (1 / a)) ∧
      IsThreeBodyPairSolution n m q12 q23 q31 (Set.Iio (1 / a)) := by
  intro K a lam q12 q23 q31
  have hM : 0 < Dynamics.totalMass m := Dynamics.totalMass_pos (by decide) hm
  have hq0_pos : 0 < ‖q12₀‖ := norm_pos_iff.mpr hq12₀
  have hK : 0 < K := div_pos (mul_pos hn hM) (Real.rpow_pos_of_pos hq0_pos _)
  obtain ⟨ha, h0, hlam0, hlim, hprop⟩ := hasDerivAt_deriv_collapseScale hn hK
  obtain ⟨hhom, hsol⟩ := homothetic_equilateral_of_scale_ode hq12₀ htri₀ h23₀ h31₀ isOpen_Iio h0
    hlam0 (fun t ht ↦ (hprop t ht).1) (fun t ht ↦ (hprop t ht).2.1)
    (fun t ht ↦ (hprop t ht).2.2)
  exact ⟨ha, h0, hlam0, hlim, fun t ht ↦ ⟨(hprop t ht).1, (hprop t ht).2.2⟩, hhom, hsol⟩

/-- **Closed-form collinear homothetic collapse**: for any $n > 0$, positive masses, and nonzero
initial separation $\mathbf{q}_0 \ne 0$, the explicit scale $\lambda(t) = (1 - a t)^{2/(n+2)}$
with Euler ratio $\alpha = \alpha(n, m)$ produces a collinear homothetic `IsThreeBodyPairSolution`
on $(-\infty, 1/a)$ collapsing to $0$ as $t \to (1/a)^-$. -/
theorem homothetic_collinear_collapse {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {q₀ : Space3} (hq₀ : q₀ ≠ 0) :
    let α := eulerAlpha n m
    let κ := Dynamics.totalMass m - m 2 * (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1))
    let K := n * κ / ‖q₀‖ ^ (n + 2)
    let a := Real.sqrt (K * (n + 2) ^ 2 / (2 * n))
    let lam : ℝ → ℝ := fun t ↦ (1 - a * t) ^ (2 / (n + 2))
    let q12 : ℝ → Space3 := fun t ↦ lam t • q₀
    let q23 : ℝ → Space3 := fun t ↦ α • q12 t
    let q31 : ℝ → Space3 := fun t ↦ -(1 + α) • q12 t
    0 < a ∧ (0 : ℝ) ∈ Set.Iio (1 / a) ∧ lam 0 = 1 ∧
      Tendsto lam (𝓝[<] (1 / a)) (𝓝 0) ∧
      (∀ t ∈ Set.Iio (1 / a), 0 < lam t ∧ HasDerivAt (deriv lam) (-K / lam t ^ (n + 1)) t) ∧
      IsHomotheticPairMotion q12 q23 q31 lam (Set.Iio (1 / a)) ∧
      IsThreeBodyPairSolution n m q12 q23 q31 (Set.Iio (1 / a)) := by
  intro α κ K a lam q12 q23 q31
  have hκ : 0 < κ :=
    collinear_effective_kappa_pos hm (eulerAlpha_pos hn hm) (eulerFunc_eulerAlpha hn hm)
  have hq0_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀
  have hK : 0 < K := div_pos (mul_pos hn hκ) (Real.rpow_pos_of_pos hq0_pos _)
  obtain ⟨ha, h0, hlam0, hlim, hprop⟩ := hasDerivAt_deriv_collapseScale hn hK
  obtain ⟨hhom, hsol⟩ := homothetic_collinear_of_scale_ode hn hm hq₀ isOpen_Iio h0 hlam0
    (fun t ht ↦ (hprop t ht).1) (fun t ht ↦ (hprop t ht).2.1) (fun t ht ↦ (hprop t ht).2.2)
  exact ⟨ha, h0, hlam0, hlim, fun t ht ↦ ⟨(hprop t ht).1, (hprop t ht).2.2⟩, hhom, hsol⟩

/-- **Picard–Lindelöf existence of equilateral homothetic solutions released from rest**: for any
$n \in \mathbb{R}$, positive masses, and nonzero equilateral configuration, there exist
$\delta > 0$ and a scale $\lambda$ on $(-\delta, \delta)$ with $\lambda(0) = 1$,
$\dot{\lambda}(0) = 0$, and $\lambda(t) > 0$ generating an equilateral homothetic
`IsThreeBodyPairSolution`. -/
theorem exists_homothetic_released_from_rest_equilateral (n : ℝ) {m : Fin 3 → ℝ}
    {q12₀ q23₀ q31₀ : Space3} (hq12₀ : q12₀ ≠ 0) (htri₀ : q12₀ + q23₀ + q31₀ = 0)
    (h23₀ : ‖q23₀‖ = ‖q12₀‖) (h31₀ : ‖q31₀‖ = ‖q12₀‖) :
    ∃ (δ : ℝ) (lam : ℝ → ℝ),
      0 < δ ∧ lam 0 = 1 ∧ deriv lam 0 = 0 ∧ (∀ t ∈ Set.Ioo (-δ) δ, 0 < lam t) ∧
      IsHomotheticPairMotion (fun t ↦ lam t • q12₀) (fun t ↦ lam t • q23₀)
        (fun t ↦ lam t • q31₀) lam (Set.Ioo (-δ) δ) ∧
      IsThreeBodyPairSolution n m (fun t ↦ lam t • q12₀) (fun t ↦ lam t • q23₀)
        (fun t ↦ lam t • q31₀) (Set.Ioo (-δ) δ) := by
  let K := n * Dynamics.totalMass m / ‖q12₀‖ ^ (n + 2)
  obtain ⟨δ, lam, hδ, hlam0, hlam'0, hprop⟩ := exists_scale_released_from_rest n K
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  obtain ⟨hhom, hsol⟩ := homothetic_equilateral_of_scale_ode hq12₀ htri₀ h23₀ h31₀ isOpen_Ioo h0
    hlam0 (fun t ht ↦ (hprop t ht).1) (fun t ht ↦ (hprop t ht).2.1)
    (fun t ht ↦ (hprop t ht).2.2)
  exact ⟨δ, lam, hδ, hlam0, hlam'0, fun t ht ↦ (hprop t ht).1, hhom, hsol⟩

/-- **Picard–Lindelöf existence of collinear homothetic solutions released from rest**: for any
$n > 0$, positive masses, and $\mathbf{q}_0 \ne 0$, there exist $\delta > 0$ and a scale $\lambda$
on $(-\delta, \delta)$ with $\lambda(0) = 1$, $\dot{\lambda}(0) = 0$, and $\lambda(t) > 0$
generating a collinear homothetic `IsThreeBodyPairSolution` with ratio $\alpha(n, m)$. -/
theorem exists_homothetic_released_from_rest_collinear {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {q₀ : Space3} (hq₀ : q₀ ≠ 0) :
    ∃ (δ : ℝ) (lam : ℝ → ℝ),
      0 < δ ∧ lam 0 = 1 ∧ deriv lam 0 = 0 ∧ (∀ t ∈ Set.Ioo (-δ) δ, 0 < lam t) ∧
      IsHomotheticPairMotion (fun t ↦ lam t • q₀) (fun t ↦ eulerAlpha n m • (lam t • q₀))
        (fun t ↦ -(1 + eulerAlpha n m) • (lam t • q₀)) lam (Set.Ioo (-δ) δ) ∧
      IsThreeBodyPairSolution n m (fun t ↦ lam t • q₀)
        (fun t ↦ eulerAlpha n m • (lam t • q₀))
        (fun t ↦ -(1 + eulerAlpha n m) • (lam t • q₀)) (Set.Ioo (-δ) δ) := by
  let α := eulerAlpha n m
  let κ := Dynamics.totalMass m - m 2 * (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1))
  let K := n * κ / ‖q₀‖ ^ (n + 2)
  obtain ⟨δ, lam, hδ, hlam0, hlam'0, hprop⟩ := exists_scale_released_from_rest n K
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  obtain ⟨hhom, hsol⟩ := homothetic_collinear_of_scale_ode hn hm hq₀ isOpen_Ioo h0 hlam0
    (fun t ht ↦ (hprop t ht).1) (fun t ht ↦ (hprop t ht).2.1) (fun t ht ↦ (hprop t ht).2.2)
  exact ⟨δ, lam, hδ, hlam0, hlam'0, fun t ht ↦ (hprop t ht).1, hhom, hsol⟩

/-! ### Section 7 and Appendix A errata counterexamples -/

/-- **Erratum counterexample (homothetic pair equation)**: the printed equation in Section 7
omits the factor $n$ and prints denominator exponent $n + 1$ instead of $n + 2$. For $n = 1$,
equal unit masses, and equilateral triangle side $2$, our collapse witness gives a valid
homothetic `IsThreeBodyPairSolution` satisfying $\ddot{\lambda}(0) = -3/8$, for which the printed
expression evaluates to $(3/8)\mathbf{q}_{12}(0) \ne 0$. -/
theorem erratum_homothetic_eq_counterexample :
    ∃ (n : ℝ) (m : Fin 3 → ℝ) (q12 q23 q31 : ℝ → Space3) (lam : ℝ → ℝ) (I : Set ℝ)
      (t lam'' : ℝ),
      0 < n ∧ (∀ k, 0 < m k) ∧ IsOpen I ∧ t ∈ I ∧
      IsThreeBodyPairSolution n m q12 q23 q31 I ∧
      IsHomotheticPairMotion q12 q23 q31 lam I ∧
      HasDerivAt (deriv lam) lam'' t ∧ lam t ≠ 0 ∧
      (lam'' / lam t) • q12 t + (Dynamics.totalMass m / ‖q12 t‖ ^ (n + 1)) • q12 t -
        (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t) ≠ 0 := by
  let m : Fin 3 → ℝ := ![1, 1, 1]
  have hm : ∀ k : Fin 3, 0 < m k := fun k ↦ by fin_cases k <;> norm_num [m]
  let q12₀ : Space3 := (2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0
  let q23₀ : Space3 := rot120 q12₀
  let q31₀ : Space3 := rot120 q23₀
  have hq12₀_ne : q12₀ ≠ 0 :=
    smul_ne_zero (by norm_num) ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero 0)
  have hq12₀_z : q12₀.ofLp 2 = 0 := by
    simp [q12₀, EuclideanSpace.basisFun_apply]
  have htri₀ : q12₀ + q23₀ + q31₀ = 0 := rot120_xy_sum_eq_zero hq12₀_z
  have h23₀ : ‖q23₀‖ = ‖q12₀‖ := rot120_norm q12₀
  have h31₀ : ‖q31₀‖ = ‖q12₀‖ := (rot120_norm q23₀).trans h23₀
  have hnorm0 : ‖q12₀‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num),
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0, mul_one]
  obtain ⟨_, h0, hlam0, _, hprop, hhom, hsol⟩ :=
    homothetic_equilateral_collapse one_pos hm hq12₀_ne htri₀ h23₀ h31₀
  obtain ⟨hpos0, hdd0⟩ := hprop 0 h0
  dsimp only at hlam0 hdd0
  have hM : Dynamics.totalMass m = 3 := by
    rw [Dynamics.totalMass_def, Fin.sum_univ_three]; norm_num [m]
  have hphi0 : threeBodyPhi 1 m q12₀ q23₀ q31₀ = 0 :=
    threeBodyPhi_eq_zero_of_equilateral 1 m (h23₀.trans h31₀.symm) h31₀ htri₀
  refine ⟨1, m, _, _, _, _, _, 0, _, one_pos, hm, isOpen_Iio, h0, hsol, hhom, hdd0, hpos0.ne', ?_⟩
  dsimp only
  rw [hlam0]
  simp only [one_smul]
  rw [hphi0, smul_zero, sub_zero, hnorm0, hM, ← add_smul]
  exact smul_ne_zero (by norm_num) hq12₀_ne

/-- **Erratum counterexample (missing factor $n$)**: for $n = 2$ and unit equilateral triangle,
even if the denominator exponent is corrected to $n + 2$, omitting the numerator factor $n$ leaves
$(-3)\mathbf{q}_{12}(0) \ne 0$. -/
theorem erratum_homothetic_eq_missing_n_counterexample :
    ∃ (n : ℝ) (m : Fin 3 → ℝ) (q12 q23 q31 : ℝ → Space3) (lam : ℝ → ℝ) (I : Set ℝ)
      (t lam'' : ℝ),
      0 < n ∧ n ≠ 1 ∧ (∀ k, 0 < m k) ∧ IsOpen I ∧ t ∈ I ∧
      IsThreeBodyPairSolution n m q12 q23 q31 I ∧
      IsHomotheticPairMotion q12 q23 q31 lam I ∧
      HasDerivAt (deriv lam) lam'' t ∧ lam t ≠ 0 ∧
      (lam'' / lam t) • q12 t + (Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t -
        (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t) ≠ 0 := by
  let m : Fin 3 → ℝ := ![1, 1, 1]
  have hm : ∀ k : Fin 3, 0 < m k := fun k ↦ by fin_cases k <;> norm_num [m]
  let q12₀ : Space3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let q23₀ : Space3 := rot120 q12₀
  let q31₀ : Space3 := rot120 q23₀
  have hq12₀_ne : q12₀ ≠ 0 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero 0
  have hq12₀_z : q12₀.ofLp 2 = 0 := by simp [q12₀, EuclideanSpace.basisFun_apply]
  have htri₀ : q12₀ + q23₀ + q31₀ = 0 := rot120_xy_sum_eq_zero hq12₀_z
  have h23₀ : ‖q23₀‖ = ‖q12₀‖ := rot120_norm q12₀
  have h31₀ : ‖q31₀‖ = ‖q12₀‖ := (rot120_norm q23₀).trans h23₀
  have hnorm0 : ‖q12₀‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  obtain ⟨_, h0, hlam0, _, hprop, hhom, hsol⟩ :=
    homothetic_equilateral_collapse (by norm_num : (0 : ℝ) < 2) hm hq12₀_ne htri₀ h23₀ h31₀
  obtain ⟨hpos0, hdd0⟩ := hprop 0 h0
  dsimp only at hlam0 hdd0
  have hM : Dynamics.totalMass m = 3 := by
    rw [Dynamics.totalMass_def, Fin.sum_univ_three]; norm_num [m]
  have hphi0 : threeBodyPhi 2 m q12₀ q23₀ q31₀ = 0 :=
    threeBodyPhi_eq_zero_of_equilateral 2 m (h23₀.trans h31₀.symm) h31₀ htri₀
  refine ⟨2, m, _, _, _, _, _, 0, _, by norm_num, by norm_num, hm, isOpen_Iio, h0, hsol, hhom,
    hdd0, hpos0.ne', ?_⟩
  dsimp only
  rw [hlam0]
  simp only [one_smul]
  rw [hphi0, smul_zero, sub_zero, hnorm0, hM, ← add_smul]
  exact smul_ne_zero (by norm_num) hq12₀_ne

/-- **Erratum counterexample (Appendix A omitted factors)**: for $N = 2$ unit masses ($M = 2$),
the two intermediate display equations in Appendix A that omit the factor $M^{-2}$ on their
left-hand sides (and the restriction $j \ne k$ in the triple sum) fail while the final kinetic
energy formula remains exact. -/
theorem erratum_appendixA_omitted_factor_counterexample :
    let m : Fin 2 → ℝ := ![1, 1]
    let qdot : OrderedPair 2 → Space3 := fun _ ↦ EuclideanSpace.basisFun (Fin 3) ℝ 0
    Dynamics.totalMass m = 2 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, m i * m j ^ 2 * ‖pairVec qdot i j‖ ^ 2 ≠
        ∑ p : OrderedPair 2, (m p.1.1 * m p.1.2 ^ 2 / Dynamics.totalMass m ^ 2) * ‖qdot p‖ ^ 2 +
        ∑ p : OrderedPair 2, (m p.1.2 * m p.1.1 ^ 2 / Dynamics.totalMass m ^ 2) * ‖qdot p‖ ^ 2) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
          (m i * m j * m k) * ⟪pairVec qdot i j, pairVec qdot i k⟫_ℝ ≠
        -(∑ tr : OrderedTriplet 2,
            (m tr.1.1 * m tr.1.2.1 * m tr.1.2.2 / Dynamics.totalMass m ^ 2) *
              ‖pairVec qdot tr.1.1 tr.1.2.1 + pairVec qdot tr.1.2.1 tr.1.2.2 +
                pairVec qdot tr.1.2.2 tr.1.1‖ ^ 2) +
          ∑ p : OrderedPair 2,
            (m p.1.1 * m p.1.2 / Dynamics.totalMass m ^ 2) * ‖qdot p‖ ^ 2 *
              (Dynamics.totalMass m - m p.1.1 - m p.1.2)) := by
  intro m qdot
  have hM : Dynamics.totalMass m = 2 := by
    rw [Dynamics.totalMass_def, Fin.sum_univ_two]; norm_num [m]
  have he0 : ‖EuclideanSpace.basisFun (Fin 3) ℝ 0‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  have h01 : pairVec qdot 0 1 = EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
    rw [pairVec_of_lt _ (by decide : (0 : Fin 2) < 1)]
  have h10 : pairVec qdot 1 0 = -EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
    rw [pairVec_swap, h01]
  have hp01 : ∀ p : OrderedPair 2, p = ⟨(0, 1), by decide⟩ := by
    rintro ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  have htr_empty : IsEmpty (OrderedTriplet 2) := ⟨by
    rintro ⟨⟨i, j, k⟩, hij, hjk⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk⟩
  have hlhs1 : ∑ i : Fin 2, ∑ j : Fin 2, m i * m j ^ 2 * ‖pairVec qdot i j‖ ^ 2 = 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [pairVec_self, pairVec_self, h01, h10, norm_zero, norm_neg, he0]
    norm_num [m]
  have hrhs1 :
      ∑ p : OrderedPair 2, (m p.1.1 * m p.1.2 ^ 2 / Dynamics.totalMass m ^ 2) * ‖qdot p‖ ^ 2 +
        ∑ p : OrderedPair 2, (m p.1.2 * m p.1.1 ^ 2 / Dynamics.totalMass m ^ 2) * ‖qdot p‖ ^ 2 =
      1 / 2 := by
    have huniv : (Finset.univ : Finset (OrderedPair 2)) = {⟨(0, 1), by decide⟩} := by
      ext p; simp [hp01 p]
    rw [huniv, Finset.sum_singleton, Finset.sum_singleton, hM]
    dsimp only [qdot]
    rw [he0]
    norm_num [m]
  have hlhs2 : ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      (m i * m j * m k) * ⟪pairVec qdot i j, pairVec qdot i k⟫_ℝ = 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [pairVec_self, inner_zero_left, inner_zero_right, mul_zero, add_zero, zero_add,
      h01, h10, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, he0]
    norm_num [m]
  have hrhs2 :
      -(∑ tr : OrderedTriplet 2,
          (m tr.1.1 * m tr.1.2.1 * m tr.1.2.2 / Dynamics.totalMass m ^ 2) *
            ‖pairVec qdot tr.1.1 tr.1.2.1 + pairVec qdot tr.1.2.1 tr.1.2.2 +
              pairVec qdot tr.1.2.2 tr.1.1‖ ^ 2) +
        ∑ p : OrderedPair 2,
          (m p.1.1 * m p.1.2 / Dynamics.totalMass m ^ 2) * ‖qdot p‖ ^ 2 *
            (Dynamics.totalMass m - m p.1.1 - m p.1.2) = 0 := by
    have huniv : (Finset.univ : Finset (OrderedPair 2)) = {⟨(0, 1), by decide⟩} := by
      ext p; simp [hp01 p]
    rw [Fintype.sum_empty, neg_zero, zero_add, huniv, Finset.sum_singleton, hM]
    norm_num [m]
  exact ⟨hM, by rw [hlhs1, hrhs1]; norm_num, by rw [hlhs2, hrhs2]; norm_num⟩

/-! ### `Dynamics.homotheticMotion` and Newtonian ($n = 1$) bridges -/

/-- Reconstructing particle positions from scaled pair coordinates `(0, t ↦ lam t • q₀)` via
`posFromPair` equals `Dynamics.homotheticMotion`. -/
theorem posFromPair_homothetic_eq_homotheticMotion {N : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (m : Fin N → ℝ) (R₀ : E) (q₀ : OrderedPair N → E)
    (lam : ℝ → ℝ) (t : ℝ) :
    posFromPair m R₀ (lam t • q₀) = Dynamics.homotheticMotion R₀ (posFromPair m R₀ q₀) lam t := by
  ext i
  rw [posFromPair_apply, Dynamics.homotheticMotion_apply, posFromPair_apply, add_sub_cancel_left,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pairVec_smul, smul_smul, smul_smul, mul_comm]

/-- Specialization of `posFromPair_homothetic_eq_homotheticMotion` to cyclic three-body pair
coordinates with zero center of mass. -/
theorem posFromPair_threeBodyPairCoords_homothetic (m : Fin 3 → ℝ)
    (q12₀ q23₀ q31₀ : Space3) (lam : ℝ → ℝ) (t : ℝ) :
    posFromPair m 0 (threeBodyPairCoords (lam t • q12₀) (lam t • q23₀) (lam t • q31₀)) =
      Dynamics.homotheticMotion 0
        (posFromPair m 0 (threeBodyPairCoords q12₀ q23₀ q31₀)) lam t := by
  have hcoords : threeBodyPairCoords (lam t • q12₀) (lam t • q23₀) (lam t • q31₀) =
      lam t • threeBodyPairCoords q12₀ q23₀ q31₀ := by
    ext p
    rw [Pi.smul_apply, threeBodyPairCoords_apply, threeBodyPairCoords_apply]
    split_ifs <;> simp [smul_neg]
  rw [hcoords, posFromPair_homothetic_eq_homotheticMotion]

/-- **Collinear central-configuration bridge**: reconstructing particle positions from a
collinear Euler triple $(\mathbf{q}_0, \alpha \mathbf{q}_0, -(1 + \alpha)\mathbf{q}_0)$ with
$\alpha = \alpha(n, m)$ yields an $n$-power-law central configuration with zero barycenter and
multiplier $n \kappa / \|\mathbf{q}_0\|^{n+2}$. -/
theorem collinear_isPowerLawCentralConfigWith {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {q₀ : Space3} (hq₀ : q₀ ≠ 0) :
    let α := eulerAlpha n m
    let κ := Dynamics.totalMass m - m 2 * (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1))
    let r := posFromPair m 0 (threeBodyPairCoords q₀ (α • q₀) (-(1 + α) • q₀))
    Dynamics.barycenter m r = 0 ∧
      Dynamics.IsPowerLawCentralConfigWith n m r (n * κ / ‖q₀‖ ^ (n + 2)) := by
  intro α κ r
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  have hbary : Dynamics.barycenter m r = 0 := barycenter_posFromPair hM 0 _
  let K := n * κ / ‖q₀‖ ^ (n + 2)
  let a := Real.sqrt (K * (n + 2) ^ 2 / (2 * n))
  let lam : ℝ → ℝ := fun t ↦ (1 - a * t) ^ (2 / (n + 2))
  obtain ⟨_, h0, hlam0, _, hprop, hhom, hsol⟩ := homothetic_collinear_collapse hn hm hq₀
  change (0 : ℝ) ∈ Set.Iio (1 / a) at h0
  change lam 0 = 1 at hlam0
  change ∀ t ∈ Set.Iio (1 / a),
    0 < lam t ∧ HasDerivAt (deriv lam) (-K / lam t ^ (n + 1)) t at hprop
  change IsHomotheticPairMotion (fun t ↦ lam t • q₀) (fun t ↦ α • (lam t • q₀))
    (fun t ↦ -(1 + α) • (lam t • q₀)) lam (Set.Iio (1 / a)) at hhom
  change IsThreeBodyPairSolution n m (fun t ↦ lam t • q₀)
    (fun t ↦ α • (lam t • q₀)) (fun t ↦ -(1 + α) • (lam t • q₀)) (Set.Iio (1 / a)) at hsol
  obtain ⟨_, hdd0⟩ := hprop 0 h0
  have hbridge := powerLawGrad_of_threeBodyPairSolution hm isOpen_Iio hsol
    (fun _ _ ↦ differentiableAt_const (0 : Space3)) h0
    (by simpa using hasDerivAt_const (0 : ℝ) (0 : Space3))
  let rc : ℝ → Fin 3 → Space3 := fun s ↦ posFromPair m 0
    (threeBodyPairCoords (lam s • q₀) (α • (lam s • q₀)) (-(1 + α) • (lam s • q₀)))
  change Dynamics.IsCollisionFree (rc 0) ∧
    ∀ k, HasDerivAt (fun s ↦ deriv (fun u ↦ rc u k) s)
      (Dynamics.powerLawGrad n m (rc 0) k) 0 at hbridge
  have hrc_eq : ∀ s : ℝ, rc s = fun k ↦ lam s • r k := by
    intro s
    ext k
    have hsm1 : α • (lam s • q₀) = lam s • (α • q₀) := by
      rw [smul_smul, mul_comm, ← smul_smul]
    have hsm2 : -(1 + α) • (lam s • q₀) = lam s • (-(1 + α) • q₀) := by
      rw [smul_smul, mul_comm, ← smul_smul]
    dsimp only [rc]
    rw [hsm1, hsm2, posFromPair_threeBodyPairCoords_homothetic, Dynamics.homotheticMotion_apply,
      zero_add, sub_zero]
  have hrc0 : rc 0 = r := by
    funext k
    rw [congrFun (hrc_eq 0) k, hlam0, one_smul]
  refine ⟨hbary, Dynamics.isPowerLawCentralConfigWith_iff.mpr ⟨?_, fun k ↦ ?_⟩⟩
  · rw [← hrc0]
    exact hbridge.1
  · rw [hbary, sub_zero]
    have hlam_diff : ∀ s ∈ Set.Iio (1 / a), DifferentiableAt ℝ lam s := fun s hs ↦
      (differentiableAt_lam_of_homothetic isOpen_Iio hsol hhom hs).1
    have hev : (fun s ↦ deriv (fun u ↦ rc u k) s) =ᶠ[𝓝 0] fun s ↦ deriv lam s • r k := by
      filter_upwards [isOpen_Iio.mem_nhds h0] with s hs
      have hev_u : (fun u ↦ rc u k) =ᶠ[𝓝 s] fun u ↦ lam u • r k :=
        Filter.Eventually.of_forall fun u ↦ congrFun (hrc_eq u) k
      exact (((hlam_diff s hs).hasDerivAt.smul_const (r k)).congr_of_eventuallyEq hev_u).deriv
    have hdd_rc : HasDerivAt (fun s ↦ deriv (fun u ↦ rc u k) s)
        ((-K / lam 0 ^ (n + 1)) • r k) 0 :=
      (hdd0.smul_const (r k)).congr_of_eventuallyEq hev
    have hgrad := (hbridge.2 k).unique hdd_rc
    rw [hrc0] at hgrad
    rw [hgrad, hlam0, Real.one_rpow, div_one, neg_smul, neg_add_cancel]

/-- Along any homothetic `IsThreeBodyPairSolution` on an open set $I$, every pair angular
momentum vanishes identically. -/
theorem homothetic_pairAngMom_eq_zero {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {lam : ℝ → ℝ} {I : Set ℝ} (hIo : IsOpen I)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hmot : IsHomotheticPairMotion q12 q23 q31 lam I) {t : ℝ} (ht : t ∈ I) :
    pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) = 0 ∧
      pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) = 0 ∧
      pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = 0 := by
  have hlam_diff : ∀ s ∈ I, DifferentiableAt ℝ lam s := fun s hs ↦
    (differentiableAt_lam_of_homothetic hIo hsol hmot hs).1
  rw [isHomotheticPairMotion_iff] at hmot
  have hderiv_pair : ∀ (q : ℝ → Space3), (∀ s ∈ I, q s = lam s • q 0) →
      deriv q t = deriv lam t • q 0 := by
    intro q hq
    have hev : q =ᶠ[𝓝 t] fun s ↦ lam s • q 0 := by
      filter_upwards [hIo.mem_nhds ht] with s hs; exact hq s hs
    exact (((hlam_diff t ht).hasDerivAt.smul_const (q 0)).congr_of_eventuallyEq hev).deriv
  obtain ⟨hq12, hq23, hq31⟩ := hmot.2 t ht
  rw [pairAngMom_apply, pairAngMom_apply, pairAngMom_apply,
    hderiv_pair q12 (fun s hs ↦ (hmot.2 s hs).1), hq12,
    hderiv_pair q23 (fun s hs ↦ (hmot.2 s hs).2.1), hq23,
    hderiv_pair q31 (fun s hs ↦ (hmot.2 s hs).2.2), hq31]
  simp [InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right,
    InnerProductGeometry.cross3_self]

/-- **Newtonian ($n = 1$) bridge from `IsThreeBodyPairSolution` + `IsHomotheticPairMotion`**:
reconstructing particle positions via `posFromPair` along any $n = 1$ homothetic pair solution on
an open set $I$ yields `Dynamics.IsNewtonianSolutionOn` for `Dynamics.homotheticMotion`. -/
theorem isNewtonianSolutionOn_homotheticMotion_of_threeBodyPairSolution {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {q12 q23 q31 : ℝ → Space3} {lam : ℝ → ℝ} {I : Set ℝ}
    (hIo : IsOpen I) (hsol : IsThreeBodyPairSolution 1 m q12 q23 q31 I)
    (hmot : IsHomotheticPairMotion q12 q23 q31 lam I) :
    let r₀ := posFromPair m 0 (threeBodyPairCoords (q12 0) (q23 0) (q31 0))
    Dynamics.IsNewtonianSolutionOn m (Dynamics.homotheticMotion 0 r₀ lam) I ∧
      Dynamics.IsNewtonianSolutionOn m
        (Dynamics.homotheticMotion (Dynamics.barycenter m r₀) r₀ lam) I := by
  intro r₀
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  have hbary : Dynamics.barycenter m r₀ = 0 := barycenter_posFromPair hM 0 _
  let rc : ℝ → Fin 3 → Space3 := fun s ↦
    posFromPair m 0 (threeBodyPairCoords (q12 s) (q23 s) (q31 s))
  have hrc_eq : ∀ s ∈ I, rc s = Dynamics.homotheticMotion 0 r₀ lam s := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := (isHomotheticPairMotion_iff.mp hmot).2 s hs
    dsimp only [rc]
    rw [h1, h2, h3, posFromPair_threeBodyPairCoords_homothetic]
  have hnewt : Dynamics.IsNewtonianSolutionOn m (Dynamics.homotheticMotion 0 r₀ lam) I := by
    rw [Dynamics.isNewtonianSolutionOn_iff]
    intro t ht
    have hbridge := powerLawGrad_of_threeBodyPairSolution hm hIo hsol
      (fun _ _ ↦ differentiableAt_const (0 : Space3)) ht
      (by simpa using hasDerivAt_const t (0 : Space3))
    have hcf : Dynamics.IsCollisionFree (Dynamics.homotheticMotion 0 r₀ lam t) := by
      rw [← hrc_eq t ht]
      exact hbridge.1
    refine ⟨hcf, fun k ↦ ?_⟩
    have hev_k : (fun s ↦ Dynamics.homotheticMotion 0 r₀ lam s k) =ᶠ[𝓝 t]
        fun s ↦ rc s k := by
      filter_upwards [hIo.mem_nhds ht] with s hs
      exact congrFun (hrc_eq s hs).symm k
    have hev_dk : (fun s ↦ deriv (fun u ↦ Dynamics.homotheticMotion 0 r₀ lam u k) s) =ᶠ[𝓝 t]
        fun s ↦ deriv (fun u ↦ rc u k) s := by
      filter_upwards [hIo.mem_nhds ht] with s hs
      have hev_s : (fun u ↦ Dynamics.homotheticMotion 0 r₀ lam u k) =ᶠ[𝓝 s]
          fun u ↦ rc u k := by
        filter_upwards [hIo.mem_nhds hs] with u hu
        exact congrFun (hrc_eq u hu).symm k
      exact Filter.EventuallyEq.deriv_eq hev_s
    have hlam_diff := (differentiableAt_lam_of_homothetic hIo hsol hmot ht).1
    have hdiff_k : DifferentiableAt ℝ (fun s ↦ Dynamics.homotheticMotion 0 r₀ lam s k) t :=
      (Dynamics.hasDerivAt_homotheticMotion_apply hlam_diff k).differentiableAt
    have hode_k := (hbridge.2 k).congr_of_eventuallyEq hev_dk
    change HasDerivAt (fun s ↦ deriv (fun u ↦ Dynamics.homotheticMotion 0 r₀ lam u k) s)
      (Dynamics.powerLawGrad 1 m (rc t) k) t at hode_k
    rw [Dynamics.powerLawGrad_one, hrc_eq t ht] at hode_k
    exact ⟨hdiff_k, hode_k⟩
  refine ⟨hnewt, ?_⟩
  rw [hbary]
  exact hnewt

/-- **Newtonian ($n = 1$) equilateral bridge** via
`Dynamics.isNewtonianSolutionOn_homotheticMotion`: combining
`equilateral_isPowerLawCentralConfigWith` and `Dynamics.isPowerLawCentralConfigWith_one_iff`
lifts any positive Kepler-scale solution to a Newtonian $3$-body solution
`Dynamics.homotheticMotion`. -/
theorem equilateral_homothetic_isNewtonianSolutionOn {m : Fin 3 → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) {R : ℝ} (hR : 0 < R)
    {q12₀ q23₀ q31₀ : Space3} (htri : q12₀ + q23₀ + q31₀ = 0)
    (hn12 : ‖q12₀‖ = R) (hn23 : ‖q23₀‖ = R) (hn31 : ‖q31₀‖ = R)
    {lam : ℝ → ℝ} {I : Set ℝ} (hIo : IsOpen I) (hlam_pos : ∀ t ∈ I, 0 < lam t)
    (hlam_diff : ∀ t ∈ I, DifferentiableAt ℝ lam t)
    (hlam_ode : ∀ t ∈ I, HasDerivAt (deriv lam) (-(Dynamics.totalMass m / R ^ 3) / lam t ^ 2) t) :
    let r₀ := posFromPair m 0 (threeBodyPairCoords q12₀ q23₀ q31₀)
    Dynamics.IsNewtonianSolutionOn m
        (Dynamics.homotheticMotion (Dynamics.barycenter m r₀) r₀ lam) I ∧
      Dynamics.IsNewtonianSolutionOn m (Dynamics.homotheticMotion 0 r₀ lam) I := by
  intro r₀
  have hcc1 : Dynamics.IsPowerLawCentralConfigWith 1 m r₀
      (1 * Dynamics.totalMass m / R ^ (1 + 2 : ℝ)) :=
    equilateral_isPowerLawCentralConfigWith 1 hm hR htri hn12 hn23 hn31
  have hpow3 : R ^ (1 + 2 : ℝ) = R ^ 3 := by
    rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [one_mul, hpow3, Dynamics.isPowerLawCentralConfigWith_one_iff] at hcc1
  have hsol := Dynamics.isNewtonianSolutionOn_homotheticMotion hIo hlam_pos hlam_diff
    (fun t ht ↦ by simpa [neg_div] using hlam_ode t ht) hcc1
  have hbary : Dynamics.barycenter m r₀ = 0 := barycenter_posFromPair hm 0 _
  refine ⟨hsol, ?_⟩
  rwa [hbary] at hsol

/-- **Newtonian ($n = 1$) collinear bridge** via
`Dynamics.isNewtonianSolutionOn_homotheticMotion`: combining
`collinear_isPowerLawCentralConfigWith` and `Dynamics.isPowerLawCentralConfigWith_one_iff`
lifts any positive effective Kepler-scale solution to a Newtonian $3$-body solution
`Dynamics.homotheticMotion`. -/
theorem collinear_homothetic_isNewtonianSolutionOn {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {q₀ : Space3} (hq₀ : q₀ ≠ 0) {lam : ℝ → ℝ} {I : Set ℝ} (hIo : IsOpen I)
    (hlam_pos : ∀ t ∈ I, 0 < lam t) (hlam_diff : ∀ t ∈ I, DifferentiableAt ℝ lam t)
    (hlam_ode : ∀ t ∈ I,
      HasDerivAt (deriv lam)
        (-((Dynamics.totalMass m - m 2 *
          (1 + 1 / eulerAlpha 1 m ^ (1 + 1 : ℝ) - 1 / (1 + eulerAlpha 1 m) ^ (1 + 1 : ℝ))) /
          ‖q₀‖ ^ 3) / lam t ^ 2) t) :
    let α := eulerAlpha 1 m
    let r₀ := posFromPair m 0 (threeBodyPairCoords q₀ (α • q₀) (-(1 + α) • q₀))
    Dynamics.IsNewtonianSolutionOn m
        (Dynamics.homotheticMotion (Dynamics.barycenter m r₀) r₀ lam) I ∧
      Dynamics.IsNewtonianSolutionOn m (Dynamics.homotheticMotion 0 r₀ lam) I := by
  intro α r₀
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  obtain ⟨hbary, hcc1⟩ := collinear_isPowerLawCentralConfigWith one_pos hm hq₀
  have hpow3 : ‖q₀‖ ^ ((1 : ℝ) + 2) = ‖q₀‖ ^ 3 := by
    rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [one_mul, hpow3, Dynamics.isPowerLawCentralConfigWith_one_iff] at hcc1
  have hsol := Dynamics.isNewtonianSolutionOn_homotheticMotion hIo hlam_pos hlam_diff
    (fun t ht ↦ by simpa [neg_div] using hlam_ode t ht) hcc1
  refine ⟨hsol, ?_⟩
  rwa [hbary] at hsol

end Papers.arxiv_2410_14737

end
