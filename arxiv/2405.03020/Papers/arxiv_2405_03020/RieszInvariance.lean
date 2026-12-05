module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Vavitsas, Konstantinos Zarvalis,
   "Non‐cyclicity and polynomials in Dirichlet‐type spaces of the unit ball", arXiv:2405.03020v1,
   https://arxiv.org/abs/2405.03020v1, DOI: https://doi.org/10.1112/blms.13176. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.UnitBall.ComplexTangential
public import PaperLib.Analysis.SeveralComplexVariables.UnitBall.RieszCapacity
public import PaperLib.Geometry.RealAlgebraic.CellDecomposition

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Invariance of Positive Riesz $\alpha$-Capacity Under Complex-Tangential Nash Diffeomorphisms

This module formalizes Section 1.3 (Proposition 2) and Section 3.2 of
Dimitrios Vavitsas and Konstantinos Zarvalis, *"Non-cyclicity and polynomials in Dirichlet-type
spaces of the unit ball"* (`arXiv:2405.03020v1`).

Let $\mathbb{S}_n = \{z \in \mathbb{C}^n : \|z\|_2 = 1\}$ denote the unit sphere in
$\mathbb{C}^n \cong \mathbb{R}^{2n}$, equipped with the anisotropic (Korányi) pseudodistance
$d(\zeta, \eta) = |1 - \langle \zeta, \eta \rangle|^{1/2}$ and the Riesz $\alpha$-capacity
$\mathrm{cap}_\alpha(\cdot)$ for $\alpha \in (0, n]$. Given $m$-dimensional Nash submanifolds
$M, N \subseteq \mathbb{S}_n$ ($1 \le m \le n - 1$) parameterized by complex-tangential Nash
diffeomorphisms $\Phi : (-1, 1)^m \to M$ and $\Psi : (-1, 1)^m \to N$, every compact subset
$K \subseteq M$ pulls back to a compact subset of a closed subcube $[-\delta, \delta]^m$
($0 < \delta < 1$), on which complex-tangentiality and real-analyticity yield quadratic upper and
lower anisotropic bounds
$$c\,\|\theta - \theta'\|^2 \le |1 - \langle \Psi(\theta), \Psi(\theta') \rangle|, \qquad
|1 - \langle \Phi(\theta), \Phi(\theta') \rangle| \le C\,\|\theta - \theta'\|^2.$$
Pushing a finite-energy Borel probability measure forward along $\Psi \circ \Phi^{-1}$ preserves
finiteness of Riesz $\alpha$-energy, yielding
$\mathrm{cap}_\alpha(M) > 0 \iff \mathrm{cap}_\alpha(N) > 0$.

## Main declarations

- `Papers.arxiv_2405_03020.closedCube`: the closed subcube $[-\delta, \delta]^m$, with
  compactness, convexity, inclusion in `RealAlgebraic.openCube m` for $\delta < 1$, and compact
  exhaustion of `RealAlgebraic.openCube m`.
- `Papers.arxiv_2405_03020.exists_pos_anisotropic_lower_bound_on_closedCube`: quadratic lower
  bound $c\,\|\theta - \theta'\|^2 \le \|1 - \langle \Psi_c(\theta), \Psi_c(\theta') \rangle\|$ on
  `closedCube m δ` ($0 < \delta < 1$) for any Nash diffeomorphism $\Psi$ into $\mathbb{S}_n$.
- `Papers.arxiv_2405_03020.exists_pos_anisotropic_upper_bound_on_closedCube`: quadratic upper
  bound $\|1 - \langle \Phi_c(\theta), \Phi_c(\theta') \rangle\| \le C\,\|\theta - \theta'\|^2$ on
  `closedCube m δ` ($0 < \delta < 1$) for any real-analytic, complex-tangential map $\Phi_c$ into
  $\mathbb{S}_n$.
- `Papers.arxiv_2405_03020.rieszSphereCap_pos_of_complexTangential_nashDiffeo`: one-way
  positivity transfer of Riesz $\alpha$-capacity under complex-tangential Nash diffeomorphisms
  from `RealAlgebraic.openCube m`.
- `Papers.arxiv_2405_03020.proposition_riesz_invariance`: Proposition 2,
  establishing $0 < \mathrm{cap}_\alpha(M) \iff 0 < \mathrm{cap}_\alpha(N)$ for Nash submanifolds
  $M, N \subseteq \mathbb{S}_n$ admitting complex-tangential Nash parameterizations from
  $(-1, 1)^m$.
- `Papers.arxiv_2405_03020.stereographicRealCircleParam`,
  `Papers.arxiv_2405_03020.proposition_riesz_invariance_witness_fin_two`: concrete rational
  complex-tangential Nash witness on $\mathbb{S}_2$ ($n = 2, m = 1$).

## Source correspondence

Source paper (`arXiv:2405.03020v1`):
- Section 1.3: statement of Proposition 2.
- Section 3.1: anisotropic distance $d(\zeta, \eta)$, Riesz $\alpha$-kernel
  $K_\alpha$, energy $I_\alpha[\mu]$, and capacity $\mathrm{cap}_\alpha(E)$.
- Section 3.2: quadratic lower and upper anisotropic bounds on subcubes
  and proof of Proposition 2 via pushforward measures.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_03020

/-! ### 1. Closed Subcubes of `(-1, 1)^m` -/

section ClosedCube

/-- The closed hypercube $[-\delta, \delta]^m \subseteq \mathbb{R}^m$ (`Fin m → ℝ`). -/
@[expose] def closedCube (m : ℕ) (δ : ℝ) : Set (Fin m → ℝ) :=
  {θ | ∀ i, |θ i| ≤ δ}

/-- Definitional unfolding of `closedCube`. -/
theorem closedCube_def (m : ℕ) (δ : ℝ) :
    closedCube m δ = {θ | ∀ i, |θ i| ≤ δ} :=
  rfl

/-- Coordinatewise membership characterization for `closedCube`. -/
@[simp]
theorem mem_closedCube_iff {m : ℕ} {δ : ℝ} {θ : Fin m → ℝ} :
    θ ∈ closedCube m δ ↔ ∀ i, |θ i| ≤ δ :=
  Iff.rfl

/-- Product-interval representation `closedCube m δ = Set.pi univ (fun _ ↦ Icc (-δ) δ)`. -/
theorem closedCube_eq_pi (m : ℕ) (δ : ℝ) :
    closedCube m δ = Set.pi univ (fun _ : Fin m ↦ Icc (-δ) δ) := by
  ext θ
  simp only [closedCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Icc, abs_le]

/-- Every closed subcube `closedCube m δ` is compact. -/
theorem isCompact_closedCube (m : ℕ) (δ : ℝ) : IsCompact (closedCube m δ) := by
  rw [closedCube_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every closed subcube `closedCube m δ` is convex over `ℝ`. -/
theorem convex_closedCube (m : ℕ) (δ : ℝ) : Convex ℝ (closedCube m δ) := by
  rw [closedCube_eq_pi]
  exact convex_pi fun _ _ ↦ convex_Icc (-δ) δ

/-- The origin `0 : Fin m → ℝ` lies in `closedCube m δ` whenever `0 ≤ δ`. -/
theorem zero_mem_closedCube {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    (0 : Fin m → ℝ) ∈ closedCube m δ := by
  intro i
  simpa using hδ

/-- For `δ < 1`, `closedCube m δ` is contained in the open hypercube `RealAlgebraic.openCube m`. -/
theorem closedCube_subset_openCube {m : ℕ} {δ : ℝ} (hδ₁ : δ < 1) :
    closedCube m δ ⊆ RealAlgebraic.openCube m := by
  intro θ hθ
  rw [RealAlgebraic.mem_openCube_iff]
  intro i
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hθ i)
  exact ⟨by linarith, by linarith⟩

/-- Every compact subset `K ⊆ RealAlgebraic.openCube m` is contained in `closedCube m δ` for some
`δ ∈ (0, 1)`. -/
theorem exists_closedCube_of_isCompact_subset_openCube {m : ℕ} {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hK_sub : K ⊆ RealAlgebraic.openCube m) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, K ⊆ closedCube m δ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, empty_subset _⟩
  · obtain ⟨θ₀, hθ₀K, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    have hθ₀_lt : ‖θ₀‖ < 1 := by
      rw [pi_norm_lt_iff zero_lt_one]
      intro i
      obtain ⟨hlo, hhi⟩ := RealAlgebraic.mem_openCube_iff.mp (hK_sub hθ₀K) i
      rw [Real.norm_eq_abs, abs_lt]
      exact ⟨hlo, hhi⟩
    refine ⟨(‖θ₀‖ + 1) / 2, ⟨by linarith [norm_nonneg θ₀], by linarith⟩, ?_⟩
    intro θ hθK i
    have hi : |θ i| ≤ ‖θ‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm θ i
    have hθ_le : ‖θ‖ ≤ ‖θ₀‖ := hmax hθK
    linarith

end ClosedCube

/-! ### 2. Quadratic Anisotropic Distortion Bounds on Closed Subcubes -/

section AnisotropicBounds

/-- **Quadratic lower anisotropic bound on closed subcubes** (Section 3.2, Eq. `(4)`):
for `0 < δ < 1` and any Nash diffeomorphism `Ψ : (Fin m → ℝ) → Fin (2 * n) → ℝ` from
`RealAlgebraic.openCube m` onto `N_real` whose complex lift
`Ψ_c := (Complex.euclideanComplexToReal n).symm ∘ Ψ` maps `RealAlgebraic.openCube m` into the unit
sphere `Metric.sphere 0 1`, there exists `c > 0` such that
`c * ‖θ - θ'‖ ^ 2 ≤ ‖1 - inner ℂ (Ψ_c θ) (Ψ_c θ')‖` for all `θ, θ' ∈ closedCube m δ`. -/
theorem exists_pos_anisotropic_lower_bound_on_closedCube {m n : ℕ} {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {N_real : Set (Fin (2 * n) → ℝ)}
    {Ψ : (Fin m → ℝ) → Fin (2 * n) → ℝ}
    (hΨ : RealAlgebraic.IsNashDiffeomorphismOn m m Ψ (RealAlgebraic.openCube m) N_real)
    (hΨ_sphere : MapsTo ((Complex.euclideanComplexToReal n).symm ∘ Ψ)
      (RealAlgebraic.openCube m) (Metric.sphere 0 1)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ θ ∈ closedCube m δ, ∀ θ' ∈ closedCube m δ,
        c * ‖θ - θ'‖ ^ 2 ≤
          ‖(1 : ℂ) -
            inner ℂ (((Complex.euclideanComplexToReal n).symm ∘ Ψ) θ)
              (((Complex.euclideanComplexToReal n).symm ∘ Ψ) θ')‖ := by
  let e_ℂℝ := Complex.euclideanComplexToReal n
  let Ψ_c : (Fin m → ℝ) → EuclideanSpace ℂ (Fin n) := e_ℂℝ.symm ∘ Ψ
  have hsub_open : closedCube m δ ⊆ RealAlgebraic.openCube m := closedCube_subset_openCube hδ₁
  let K_img : Set (Fin (2 * n) → ℝ) := Ψ '' closedCube m δ
  have hK_img_comp : IsCompact K_img :=
    (isCompact_closedCube m δ).image_of_continuousOn
      (hΨ.nashOnSubmanifold.continuousOn.mono hsub_open)
  have hK_img_sub : K_img ⊆ N_real := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact hΨ.bijOn.mapsTo (hsub_open hθ)
  obtain ⟨g, hg, hleft, _⟩ := hΨ.symm
  have hg_loc : LocallyLipschitzOn K_img g := by
    intro y hy
    obtain ⟨U, hU_open, hyU, G, hGan, hgG⟩ :=
      hg.nashOnSubmanifold.analyticOnSubmanifold.exists_analyticAt_eqOn (hK_img_sub hy)
    obtain ⟨L_y, t, ht_nhds, hG_lip⟩ := hGan.contDiffAt.exists_lipschitzOnWith
    refine ⟨L_y, K_img ∩ (t ∩ U),
      inter_mem_nhdsWithin K_img (Filter.inter_mem ht_nhds (hU_open.mem_nhds hyU)), ?_⟩
    intro x₁ hx₁ x₂ hx₂
    have hx₁N : x₁ ∈ N_real ∩ U := ⟨hK_img_sub hx₁.1, hx₁.2.2⟩
    have hx₂N : x₂ ∈ N_real ∩ U := ⟨hK_img_sub hx₂.1, hx₂.2.2⟩
    rw [hgG hx₁N, hgG hx₂N]
    exact hG_lip hx₁.2.1 hx₂.2.1
  obtain ⟨L, hL_lip⟩ := hg_loc.exists_lipschitzOnWith_of_compact hK_img_comp
  have hθ_lip : ∀ θ ∈ closedCube m δ, ∀ θ' ∈ closedCube m δ,
      ‖θ - θ'‖ ≤ (L : ℝ) * ‖Ψ θ - Ψ θ'‖ := by
    intro θ hθ θ' hθ'
    have h1 : g (Ψ θ) = θ := hleft (hsub_open hθ)
    have h2 : g (Ψ θ') = θ' := hleft (hsub_open hθ')
    have hd := hL_lip.dist_le_mul (Ψ θ) (mem_image_of_mem Ψ hθ)
      (Ψ θ') (mem_image_of_mem Ψ hθ')
    rw [h1, h2, dist_eq_norm, dist_eq_norm] at hd
    exact hd
  let M_lin : ℝ := (L : ℝ) * ‖(e_ℂℝ : EuclideanSpace ℂ (Fin n) →L[ℝ] Fin (2 * n) → ℝ)‖ + 1
  have hM_lin_pos : 0 < M_lin := by
    dsimp [M_lin]
    positivity
  refine ⟨1 / (2 * M_lin ^ 2), by positivity, fun θ hθ θ' hθ' ↦ ?_⟩
  have hΨ_eq : Ψ θ - Ψ θ' = e_ℂℝ (Ψ_c θ - Ψ_c θ') := by
    simp [Ψ_c, e_ℂℝ, map_sub]
  have hΨ_norm : ‖Ψ θ - Ψ θ'‖ ≤
      ‖(e_ℂℝ : EuclideanSpace ℂ (Fin n) →L[ℝ] Fin (2 * n) → ℝ)‖ * ‖Ψ_c θ - Ψ_c θ'‖ := by
    rw [hΨ_eq]
    exact e_ℂℝ.toContinuousLinearMap.le_opNorm _
  have hθ_le : ‖θ - θ'‖ ≤ M_lin * ‖Ψ_c θ - Ψ_c θ'‖ := by
    calc
      ‖θ - θ'‖ ≤ (L : ℝ) * ‖Ψ θ - Ψ θ'‖ := hθ_lip θ hθ θ' hθ'
      _ ≤ (L : ℝ) * (‖(e_ℂℝ : EuclideanSpace ℂ (Fin n) →L[ℝ] Fin (2 * n) → ℝ)‖ *
            ‖Ψ_c θ - Ψ_c θ'‖) :=
          mul_le_mul_of_nonneg_left hΨ_norm L.coe_nonneg
      _ ≤ M_lin * ‖Ψ_c θ - Ψ_c θ'‖ := by
          have hL_le : (L : ℝ) * ‖(e_ℂℝ : EuclideanSpace ℂ (Fin n) →L[ℝ] Fin (2 * n) → ℝ)‖ ≤
              M_lin := by
            dsimp [M_lin]
            linarith
          have hmul_assoc :
              (L : ℝ) * (‖(e_ℂℝ : EuclideanSpace ℂ (Fin n) →L[ℝ] Fin (2 * n) → ℝ)‖ *
                ‖Ψ_c θ - Ψ_c θ'‖) =
              ((L : ℝ) * ‖(e_ℂℝ : EuclideanSpace ℂ (Fin n) →L[ℝ] Fin (2 * n) → ℝ)‖) *
                ‖Ψ_c θ - Ψ_c θ'‖ := by ring
          rw [hmul_assoc]
          exact mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)
  have hsq : ‖θ - θ'‖ ^ 2 ≤ M_lin ^ 2 * ‖Ψ_c θ - Ψ_c θ'‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hθ_le 2
  have hnorm1 : ‖Ψ_c θ‖ = 1 := by
    have hs := hΨ_sphere (hsub_open hθ)
    rw [Metric.mem_sphere, dist_zero_right] at hs
    exact hs
  have hnorm2 : ‖Ψ_c θ'‖ = 1 := by
    have hs := hΨ_sphere (hsub_open hθ')
    rw [Metric.mem_sphere, dist_zero_right] at hs
    exact hs
  have haniso : ‖Ψ_c θ - Ψ_c θ'‖ ^ 2 ≤ 2 * ‖(1 : ℂ) - inner ℂ (Ψ_c θ) (Ψ_c θ')‖ :=
    Complex.norm_sub_sq_le_two_mul_anisotropicDist_sq hnorm1 hnorm2
  have hM_sq_pos : 0 < 2 * M_lin ^ 2 := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hM_sq_pos]
  calc
    ‖θ - θ'‖ ^ 2 ≤ M_lin ^ 2 * ‖Ψ_c θ - Ψ_c θ'‖ ^ 2 := hsq
    _ ≤ M_lin ^ 2 * (2 * ‖(1 : ℂ) - inner ℂ (Ψ_c θ) (Ψ_c θ')‖) :=
        mul_le_mul_of_nonneg_left haniso (sq_nonneg M_lin)
    _ = ‖(1 : ℂ) - inner ℂ (Ψ_c θ) (Ψ_c θ')‖ * (2 * M_lin ^ 2) := by ring

/-- **Quadratic upper anisotropic bound on closed subcubes** (Section 3.2):
for `0 < δ < 1` and any real-analytic, complex-tangential map
`Φ_c : (Fin m → ℝ) → EuclideanSpace ℂ (Fin n)` mapping `RealAlgebraic.openCube m` into
`Metric.sphere 0 1`, there exists `C > 0` such that
`‖1 - inner ℂ (Φ_c θ) (Φ_c θ')‖ ≤ C * ‖θ - θ'‖ ^ 2` for all `θ, θ' ∈ closedCube m δ`. -/
theorem exists_pos_anisotropic_upper_bound_on_closedCube {m n : ℕ} {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {Φ_c : (Fin m → ℝ) → EuclideanSpace ℂ (Fin n)}
    (hΦ_an : AnalyticOnNhd ℝ Φ_c (RealAlgebraic.openCube m))
    (hΦ_sphere : MapsTo Φ_c (RealAlgebraic.openCube m) (Metric.sphere 0 1))
    (hΦ_ct : Complex.IsComplexTangentialOn Φ_c (RealAlgebraic.openCube m)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ θ ∈ closedCube m δ, ∀ θ' ∈ closedCube m δ,
        ‖(1 : ℂ) - inner ℂ (Φ_c θ) (Φ_c θ')‖ ≤ C * ‖θ - θ'‖ ^ 2 := by
  have hsub_open : closedCube m δ ⊆ RealAlgebraic.openCube m := closedCube_subset_openCube hδ₁
  have hΩ_open : IsOpen (RealAlgebraic.openCube m) := RealAlgebraic.isOpen_openCube m
  have hΦ_cd2 : ContDiffOn ℝ 2 Φ_c (RealAlgebraic.openCube m) :=
    hΦ_an.contDiffOn hΩ_open.uniqueDiffOn
  have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ Φ_c) (RealAlgebraic.openCube m) :=
    (hΦ_cd2.fderivWithin hΩ_open.uniqueDiffOn le_rfl).congr
      fun y hy ↦ (fderivWithin_of_isOpen hΩ_open hy).symm
  have hfd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ Φ_c)) (RealAlgebraic.openCube m) :=
    (hfd1.continuousOn_fderivWithin hΩ_open.uniqueDiffOn le_rfl).congr
      fun y hy ↦ (fderivWithin_of_isOpen hΩ_open hy).symm
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedCube m δ).exists_bound_of_continuousOn
      (continuous_norm.comp_continuousOn (hfd2_cont.mono hsub_open))
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hfd2_bound : ∀ y ∈ closedCube m δ, ‖fderiv ℝ (fderiv ℝ Φ_c) y‖ ≤ M := fun y hy ↦ by
    have hb := hM₀ y hy
    dsimp only [Function.comp_apply] at hb
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans (le_max_left _ _)
  refine ⟨M + 1, by linarith, fun θ hθ θ' hθ' ↦ ?_⟩
  let v : Fin m → ℝ := θ - θ'
  have hseg_cube : ∀ t ∈ Icc (0 : ℝ) 1, θ' + t • v ∈ closedCube m δ := fun t ht ↦ by
    have hpt : θ' + t • v = (1 - t) • θ' + t • θ := by
      dsimp [v]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hpt]
    exact convex_closedCube m δ hθ' hθ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hΦ_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ Φ_c (θ' + t • v) := fun t ht ↦
    (hΦ_an _ (hsub_open (hseg_cube t ht))).differentiableAt
  have hfd_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fderiv ℝ Φ_c) (θ' + t • v) :=
    fun t ht ↦
      (hfd1.differentiableOn one_ne_zero _ (hsub_open (hseg_cube t ht))).differentiableAt
        (hΩ_open.mem_nhds (hsub_open (hseg_cube t ht)))
  have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ θ' + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add θ'
  have hderiv1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Φ_c (θ' + s • v)) (fderiv ℝ Φ_c (θ' + t • v) v) t := fun t ht ↦
    (hΦ_diff t ht).hasFDerivAt.comp_hasDerivAt t (hline_deriv t)
  have hderiv2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ Φ_c (θ' + s • v) v)
        (fderiv ℝ (fderiv ℝ Φ_c) (θ' + t • v) v v) t := fun t ht ↦ by
    let ev := ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin n)) v
    exact (ev.hasFDerivAt.comp (θ' + t • v) (hfd_diff t ht).hasFDerivAt).comp_hasDerivAt
      t (hline_deriv t)
  have hfd2_seg_le : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ Φ_c) (θ' + t • v) v v‖ ≤ M * ‖v‖ ^ 2 := fun t ht ↦ by
    calc
      ‖fderiv ℝ (fderiv ℝ Φ_c) (θ' + t • v) v v‖
          ≤ ‖fderiv ℝ (fderiv ℝ Φ_c) (θ' + t • v) v‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ Φ_c) (θ' + t • v)‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (M * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hfd2_bound _ (hseg_cube t ht)) (norm_nonneg _))
          (norm_nonneg _)
      _ = M * ‖v‖ ^ 2 := by ring
  have hderiv1_diff : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ Φ_c (θ' + s • v) v - fderiv ℝ Φ_c θ' v‖ ≤ M * ‖v‖ ^ 2 := fun s hs ↦ by
    have hcont2 : ContinuousOn
        (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ Φ_c) (θ' + t • v) v v) (Icc 0 s) := by
      refine ContinuousOn.clm_apply ?_ continuousOn_const
      refine ContinuousOn.clm_apply ?_ continuousOn_const
      exact hfd2_cont.comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
        fun t ht ↦ hsub_open (hseg_cube t ⟨ht.1, ht.2.trans hs.2⟩)
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ Φ_c) (θ' + t • v) v v) volume 0 s :=
      hcont2.intervalIntegrable_of_Icc hs.1
    have hftc : ∫ t in (0 : ℝ)..s, fderiv ℝ (fderiv ℝ Φ_c) (θ' + t • v) v v =
        fderiv ℝ Φ_c (θ' + s • v) v - fderiv ℝ Φ_c θ' v := by
      simpa only [zero_smul, add_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hderiv2 t (by
            rw [uIcc_of_le hs.1] at ht
            exact ⟨ht.1, ht.2.trans hs.2⟩)) hint2
    rw [← hftc]
    have hbound_int : ‖∫ t in (0 : ℝ)..s, fderiv ℝ (fderiv ℝ Φ_c) (θ' + t • v) v v‖ ≤
        (M * ‖v‖ ^ 2) * |s - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le hs.1] at ht
      exact hfd2_seg_le t ⟨ht.1.le, ht.2.trans hs.2⟩
    have habs_s : |s - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg hs.1]
      exact hs.2
    calc
      ‖∫ t in (0 : ℝ)..s, fderiv ℝ (fderiv ℝ Φ_c) (θ' + t • v) v v‖
          ≤ (M * ‖v‖ ^ 2) * |s - 0| := hbound_int
      _ ≤ (M * ‖v‖ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left habs_s (mul_nonneg hM_nn (sq_nonneg _))
      _ = M * ‖v‖ ^ 2 := mul_one _
  let L₀ : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := innerSL ℂ (Φ_c θ')
  let g : ℝ → ℂ := fun s ↦ (1 : ℂ) - inner ℂ (Φ_c θ') (Φ_c (θ' + s • v))
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g (-inner ℂ (Φ_c θ') (fderiv ℝ Φ_c (θ' + s • v) v)) (Icc 0 1) s :=
    fun s hs ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ inner ℂ (Φ_c θ') (Φ_c (θ' + t • v)))
          (inner ℂ (Φ_c θ') (fderiv ℝ Φ_c (θ' + s • v) v)) s :=
        (L₀.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hderiv1 s hs)
      have h2 : HasDerivAt g (0 - inner ℂ (Φ_c θ') (fderiv ℝ Φ_c (θ' + s • v) v)) s :=
        (hasDerivAt_const s (1 : ℂ)).sub h1
      simpa only [zero_sub] using h2.hasDerivWithinAt
  have hθ'_norm : ‖Φ_c θ'‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hΦ_sphere (hsub_open hθ')
  have hct0 : inner ℂ (Φ_c θ') (fderiv ℝ Φ_c θ' v) = 0 :=
    hΦ_ct θ' (hsub_open hθ') v
  have hg_deriv_bound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖-inner ℂ (Φ_c θ') (fderiv ℝ Φ_c (θ' + s • v) v)‖ ≤ M * ‖v‖ ^ 2 := fun s hs ↦ by
    have hdiff_eq : inner ℂ (Φ_c θ') (fderiv ℝ Φ_c (θ' + s • v) v) =
        inner ℂ (Φ_c θ') (fderiv ℝ Φ_c (θ' + s • v) v - fderiv ℝ Φ_c θ' v) := by
      rw [inner_sub_right, hct0, sub_zero]
    rw [norm_neg, hdiff_eq]
    calc
      ‖inner ℂ (Φ_c θ') (fderiv ℝ Φ_c (θ' + s • v) v - fderiv ℝ Φ_c θ' v)‖
          ≤ ‖Φ_c θ'‖ * ‖fderiv ℝ Φ_c (θ' + s • v) v - fderiv ℝ Φ_c θ' v‖ :=
        norm_inner_le_norm _ _
      _ = ‖fderiv ℝ Φ_c (θ' + s • v) v - fderiv ℝ Φ_c θ' v‖ := by rw [hθ'_norm, one_mul]
      _ ≤ M * ‖v‖ ^ 2 := hderiv1_diff s hs
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hg_deriv_bound ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [zero_smul, add_zero, inner_self_eq_norm_sq_to_K, hθ'_norm]
    norm_num
  have hg1 : g 1 = (1 : ℂ) - inner ℂ (Φ_c θ') (Φ_c θ) := by
    dsimp [g, v]
    rw [one_smul, add_sub_cancel]
  rw [hg0, hg1, zero_sub, norm_neg, Real.norm_eq_abs, zero_sub, abs_neg,
    abs_of_pos zero_lt_one, mul_one] at hmvt
  have hconj : (1 : ℂ) - inner ℂ (Φ_c θ) (Φ_c θ') =
      starRingEnd ℂ ((1 : ℂ) - inner ℂ (Φ_c θ') (Φ_c θ)) := by
    simp [inner_conj_symm]
  rw [hconj, RCLike.norm_conj]
  have hv_sq_nn : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  calc
    ‖(1 : ℂ) - inner ℂ (Φ_c θ') (Φ_c θ)‖ ≤ M * ‖v‖ ^ 2 := hmvt
    _ ≤ (M + 1) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hv_sq_nn

end AnisotropicBounds

/-! ### 3. Invariance of Positive Riesz $\alpha$-Capacity (Proposition 2) -/

section RieszInvariance

/-- **One-way positivity transfer of Riesz $\alpha$-capacity under complex-tangential Nash
diffeomorphisms**: if `0 < α ≤ n` and `Φ, Ψ : (Fin m → ℝ) → Fin (2 * n) → ℝ` are Nash
diffeomorphisms from `RealAlgebraic.openCube m` onto `M_real` and `N_real` whose complex lifts map
`RealAlgebraic.openCube m` into `Metric.sphere 0 1` and are complex-tangential on
`RealAlgebraic.openCube m`, then
`0 < Complex.rieszSphereCap n α ((Complex.euclideanComplexToReal n).symm '' M_real)` implies
`0 < Complex.rieszSphereCap n α ((Complex.euclideanComplexToReal n).symm '' N_real)`. -/
theorem rieszSphereCap_pos_of_complexTangential_nashDiffeo {m n : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hαn : α ≤ (n : ℝ))
    {M_real N_real : Set (Fin (2 * n) → ℝ)}
    {Φ Ψ : (Fin m → ℝ) → Fin (2 * n) → ℝ}
    (hΦ : RealAlgebraic.IsNashDiffeomorphismOn m m Φ (RealAlgebraic.openCube m) M_real)
    (hΨ : RealAlgebraic.IsNashDiffeomorphismOn m m Ψ (RealAlgebraic.openCube m) N_real)
    (hΦ_sphere : MapsTo ((Complex.euclideanComplexToReal n).symm ∘ Φ)
      (RealAlgebraic.openCube m) (Metric.sphere 0 1))
    (hΨ_sphere : MapsTo ((Complex.euclideanComplexToReal n).symm ∘ Ψ)
      (RealAlgebraic.openCube m) (Metric.sphere 0 1))
    (hΦ_ct : Complex.IsComplexTangentialOn
      ((Complex.euclideanComplexToReal n).symm ∘ Φ) (RealAlgebraic.openCube m))
    (hcap : 0 < Complex.rieszSphereCap n α
      ((Complex.euclideanComplexToReal n).symm '' M_real)) :
    0 < Complex.rieszSphereCap n α
      ((Complex.euclideanComplexToReal n).symm '' N_real) := by
  let e_ℂℝ := Complex.euclideanComplexToReal n
  let Φ_c : (Fin m → ℝ) → EuclideanSpace ℂ (Fin n) := e_ℂℝ.symm ∘ Φ
  let Ψ_c : (Fin m → ℝ) → EuclideanSpace ℂ (Fin n) := e_ℂℝ.symm ∘ Ψ
  obtain ⟨K, hKM, hK_comp, μ, hμ_prob, hμK, hE⟩ := Complex.rieszSphereCap_pos_iff.mp hcap
  let K_real : Set (Fin (2 * n) → ℝ) := e_ℂℝ '' K
  have hK_real_comp : IsCompact K_real := hK_comp.image e_ℂℝ.continuous
  have hK_real_M : K_real ⊆ M_real := by
    rintro _ ⟨ζ, hζK, rfl⟩
    obtain ⟨y, hyM, hyζ⟩ := hKM hζK
    rw [← hyζ, ContinuousLinearEquiv.apply_symm_apply]
    exact hyM
  let K_M : Set M_real := Subtype.val ⁻¹' K_real
  have hK_M_comp : IsCompact K_M := by
    refine IsInducing.subtypeVal.isCompact_iff.mpr ?_
    simpa [K_M, Subtype.image_preimage_coe, inter_eq_right.mpr hK_real_M] using hK_real_comp
  let K_sub : Set (RealAlgebraic.openCube m) := hΦ.homeomorph ⁻¹' K_M
  have hK_sub_comp : IsCompact K_sub := hΦ.homeomorph.isCompact_preimage.mpr hK_M_comp
  let K_θ : Set (Fin m → ℝ) := Subtype.val '' K_sub
  have hK_θ_comp : IsCompact K_θ := hK_sub_comp.image continuous_subtype_val
  have hK_θ_open : K_θ ⊆ RealAlgebraic.openCube m := Subtype.coe_image_subset _ _
  have hΦ_K_θ : Φ '' K_θ = K_real := by
    ext y
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact hu
    · intro hy
      let ym : M_real := ⟨y, hK_real_M hy⟩
      let u : RealAlgebraic.openCube m := hΦ.homeomorph.symm ym
      have hu : u ∈ K_sub := by
        change (hΦ.homeomorph (hΦ.homeomorph.symm ym) : Fin (2 * n) → ℝ) ∈ K_real
        rw [Homeomorph.apply_symm_apply]
        exact hy
      refine ⟨u.1, mem_image_of_mem Subtype.val hu, ?_⟩
      exact hΦ.apply_homeomorph_symm ym
  obtain ⟨δ, ⟨hδ₀, hδ₁⟩, hK_θ_cube⟩ :=
    exists_closedCube_of_isCompact_subset_openCube hK_θ_comp hK_θ_open
  obtain ⟨C_upper, hC_upper_pos, hΦ_upper⟩ :=
    exists_pos_anisotropic_upper_bound_on_closedCube hδ₀ hδ₁
      (Complex.analyticOnNhd_comp_euclideanComplexToReal_symm_of_isNashDiffeomorphismOn
        hΦ (RealAlgebraic.isOpen_openCube m))
      hΦ_sphere hΦ_ct
  obtain ⟨c_lower, hc_lower_pos, hΨ_lower⟩ :=
    exists_pos_anisotropic_lower_bound_on_closedCube hδ₀ hδ₁ hΨ hΨ_sphere
  let c : ℝ := min 1 (c_lower / C_upper)
  have hc₀ : 0 < c := lt_min zero_lt_one (div_pos hc_lower_pos hC_upper_pos)
  have hc₁ : c ≤ 1 := min_le_left _ _
  obtain ⟨g, hg, hleft, _⟩ := hΦ.symm
  have hK_real_meas : MeasurableSet K_real := hK_real_comp.isClosed.measurableSet
  let emb : K_real → Fin (2 * n) → ℝ := Subtype.val
  have hemb : MeasurableEmbedding emb := MeasurableEmbedding.subtype_coe hK_real_meas
  have hg_K_maps : MapsTo (fun y : K_real ↦ g y.1) univ (RealAlgebraic.openCube m) := by
    rintro ⟨y, hy⟩ _
    dsimp only
    rw [← hΦ_K_θ] at hy
    obtain ⟨θ, hθK, rfl⟩ := hy
    rw [hleft (hK_θ_open hθK)]
    exact hK_θ_open hθK
  have hg_K_cont : Continuous (fun y : K_real ↦ g y.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hg.nashOnSubmanifold.continuousOn).comp
      (continuous_subtype_val.subtype_mk fun y ↦ hK_real_M y.2)
  have hΨ_c_cont : ContinuousOn Ψ_c (RealAlgebraic.openCube m) :=
    e_ℂℝ.symm.continuous.comp_continuousOn hΨ.nashOnSubmanifold.continuousOn
  let φ_sub : K_real → EuclideanSpace ℂ (Fin n) := fun y ↦ Ψ_c (g y.1)
  have hφ_sub_cont : Continuous φ_sub :=
    hΨ_c_cont.comp_continuous hg_K_cont fun y ↦ hg_K_maps (mem_univ y)
  let f_real : (Fin (2 * n) → ℝ) → EuclideanSpace ℂ (Fin n) :=
    Function.extend emb φ_sub (fun _ ↦ 0)
  have hf_real_meas : Measurable f_real :=
    hemb.measurable_extend hφ_sub_cont.measurable measurable_const
  let f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := f_real ∘ e_ℂℝ
  have hf_meas : Measurable f := hf_real_meas.comp e_ℂℝ.continuous.measurable
  have hf_eval_on_K : ∀ ζ ∈ K, f ζ = Ψ_c (g (e_ℂℝ ζ)) := fun ζ hζK ↦ by
    have hy : e_ℂℝ ζ ∈ K_real := mem_image_of_mem e_ℂℝ hζK
    dsimp only [f, f_real, Function.comp_apply]
    exact hemb.injective.extend_apply φ_sub _ (⟨e_ℂℝ ζ, hy⟩ : K_real)
  have hf_cont : ContinuousOn f K := by
    have hcont_rhs : ContinuousOn (fun ζ : EuclideanSpace ℂ (Fin n) ↦ Ψ_c (g (e_ℂℝ ζ))) K := by
      refine hΨ_c_cont.comp
        ((hg.nashOnSubmanifold.continuousOn.mono hK_real_M).comp
          e_ℂℝ.continuous.continuousOn (mapsTo_image e_ℂℝ K))
        fun ζ hζK ↦ hg_K_maps (mem_univ (⟨e_ℂℝ ζ, mem_image_of_mem e_ℂℝ hζK⟩ : K_real))
    exact hcont_rhs.congr hf_eval_on_K
  have hK_param : ∀ ζ ∈ K, ∃ θ ∈ K_θ, Φ_c θ = ζ ∧ f ζ = Ψ_c θ := fun ζ hζK ↦ by
    have hy : e_ℂℝ ζ ∈ K_real := mem_image_of_mem e_ℂℝ hζK
    rw [← hΦ_K_θ] at hy
    obtain ⟨θ, hθK, hΦθ⟩ := hy
    have hθ_open : θ ∈ RealAlgebraic.openCube m := hK_θ_open hθK
    have hΦ_cθ : Φ_c θ = ζ := by
      dsimp [Φ_c]
      rw [hΦθ, ContinuousLinearEquiv.symm_apply_apply]
    have hfζ : f ζ = Ψ_c θ := by
      rw [hf_eval_on_K ζ hζK, ← hΦθ, hleft hθ_open]
    exact ⟨θ, hθK, hΦ_cθ, hfζ⟩
  have hK_sphere : K ⊆ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    intro ζ hζK
    obtain ⟨θ, hθK, rfl, _⟩ := hK_param ζ hζK
    exact hΦ_sphere (hK_θ_open hθK)
  have hf_maps : MapsTo f K (e_ℂℝ.symm '' N_real) := by
    intro ζ hζK
    obtain ⟨θ, hθK, _, hfζ⟩ := hK_param ζ hζK
    rw [hfζ]
    exact mem_image_of_mem e_ℂℝ.symm (hΨ.bijOn.mapsTo (hK_θ_open hθK))
  have hdom : ∀ ζ ∈ K, ∀ η ∈ K,
      c * ‖(1 : ℂ) - inner ℂ ζ η‖ ≤ ‖(1 : ℂ) - inner ℂ (f ζ) (f η)‖ := by
    intro ζ hζK η hηK
    obtain ⟨θ, hθK, rfl, hfζ⟩ := hK_param ζ hζK
    obtain ⟨θ', hθ'K, rfl, hfη⟩ := hK_param η hηK
    rw [hfζ, hfη]
    have hup := hΦ_upper θ (hK_θ_cube hθK) θ' (hK_θ_cube hθ'K)
    have hlo := hΨ_lower θ (hK_θ_cube hθK) θ' (hK_θ_cube hθ'K)
    have hc_le : c ≤ c_lower / C_upper := min_le_right _ _
    calc
      c * ‖(1 : ℂ) - inner ℂ (Φ_c θ) (Φ_c θ')‖
          ≤ (c_lower / C_upper) * (C_upper * ‖θ - θ'‖ ^ 2) :=
        mul_le_mul hc_le hup (norm_nonneg _) (div_nonneg hc_lower_pos.le hC_upper_pos.le)
      _ = c_lower * ‖θ - θ'‖ ^ 2 := by
        field_simp
      _ ≤ ‖(1 : ℂ) - inner ℂ (Ψ_c θ) (Ψ_c θ')‖ := hlo
  exact (Complex.rieszSphereCap_pos_of_anisotropic_domination
    hα₀ hαn hc₀ hc₁ hK_comp hK_sphere hf_meas hf_cont hf_maps hμK hE hdom).2

/-- **Vavitsas–Zarvalis Proposition 2.**
Let $M, N \subseteq \mathbb{S}_n$ be $m$-dimensional Nash submanifolds ($1 \le m \le n - 1$)
parameterized by complex-tangential Nash diffeomorphisms $\Phi : (-1, 1)^m \to M$ and
$\Psi : (-1, 1)^m \to N$, and let $\alpha \in (0, n]$. Then $\mathrm{cap}_\alpha(M) > 0$ if and
only if $\mathrm{cap}_\alpha(N) > 0$. -/
theorem proposition_riesz_invariance {m n : ℕ} (_hm₁ : 1 ≤ m) (_hmn : m ≤ n - 1)
    {α : ℝ} (hα₀ : 0 < α) (hαn : α ≤ (n : ℝ))
    {M_real N_real : Set (Fin (2 * n) → ℝ)}
    (_hM_nash : RealAlgebraic.IsNashSubmanifold m M_real)
    (_hN_nash : RealAlgebraic.IsNashSubmanifold m N_real)
    {Φ Ψ : (Fin m → ℝ) → Fin (2 * n) → ℝ}
    (hΦ : RealAlgebraic.IsNashDiffeomorphismOn m m Φ (RealAlgebraic.openCube m) M_real)
    (hΨ : RealAlgebraic.IsNashDiffeomorphismOn m m Ψ (RealAlgebraic.openCube m) N_real)
    (hΦ_sphere : MapsTo ((Complex.euclideanComplexToReal n).symm ∘ Φ)
      (RealAlgebraic.openCube m) (Metric.sphere 0 1))
    (hΨ_sphere : MapsTo ((Complex.euclideanComplexToReal n).symm ∘ Ψ)
      (RealAlgebraic.openCube m) (Metric.sphere 0 1))
    (hΦ_ct : Complex.IsComplexTangentialOn
      ((Complex.euclideanComplexToReal n).symm ∘ Φ) (RealAlgebraic.openCube m))
    (hΨ_ct : Complex.IsComplexTangentialOn
      ((Complex.euclideanComplexToReal n).symm ∘ Ψ) (RealAlgebraic.openCube m)) :
    0 < Complex.rieszSphereCap n α
        ((Complex.euclideanComplexToReal n).symm '' M_real) ↔
      0 < Complex.rieszSphereCap n α
        ((Complex.euclideanComplexToReal n).symm '' N_real) :=
  ⟨rieszSphereCap_pos_of_complexTangential_nashDiffeo
      hα₀ hαn hΦ hΨ hΦ_sphere hΨ_sphere hΦ_ct,
    rieszSphereCap_pos_of_complexTangential_nashDiffeo
      hα₀ hαn hΨ hΦ hΨ_sphere hΦ_sphere hΨ_ct⟩

end RieszInvariance

/-! ### 4. Concrete Non-Vacuity Witness on $\mathbb{S}_2$ (`n = 2, m = 1`) -/

section NonVacuityWitness

/-- Rational stereographic parameterization `t ↦ ((1 - t^2)/(1 + t^2), 0, 2t/(1 + t^2), 0)` from
`Fin 1 → ℝ` into `Fin 4 → ℝ`, embedding `(-1, 1)` as a $1$-dimensional complex-tangential Nash
submanifold of the unit sphere $\mathbb{S}_2 \subset \mathbb{C}^2$. -/
noncomputable def stereographicRealCircleParam (θ : Fin 1 → ℝ) : Fin 4 → ℝ :=
  ![(1 - (θ 0) ^ 2) / (1 + (θ 0) ^ 2), 0, (2 * θ 0) / (1 + (θ 0) ^ 2), 0]

/-- Image of `RealAlgebraic.openCube 1` under `stereographicRealCircleParam` in `Fin 4 → ℝ`. -/
noncomputable def stereographicRealCircleSet : Set (Fin 4 → ℝ) :=
  stereographicRealCircleParam '' RealAlgebraic.openCube 1

private lemma hasDerivAt_stereographicRealCircleLift (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        !₂[(((1 - s ^ 2) / (1 + s ^ 2) : ℝ) : ℂ), (((2 * s) / (1 + s ^ 2) : ℝ) : ℂ)])
      !₂[((-4 * t / (1 + t ^ 2) ^ 2 : ℝ) : ℂ), ((2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2 : ℝ) : ℂ)]
      t := by
  have hden_ne : 1 + t ^ 2 ≠ 0 := by positivity
  have h1_real : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) / (1 + s ^ 2))
      (-4 * t / (1 + t ^ 2) ^ 2) t := by
    have hnum : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (0 - 2 * t ^ 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (0 + 2 * t ^ 1) t :=
      (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
    convert hnum.div hden hden_ne using 1
    field_simp
    ring
  have h2_real : HasDerivAt (fun s : ℝ ↦ (2 * s) / (1 + s ^ 2))
      (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2) t := by
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t :=
      (hasDerivAt_id t).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (0 + 2 * t ^ 1) t :=
      (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
    convert hnum.div hden hden_ne using 1
    field_simp
    ring
  have h1_c : HasDerivAt (fun s : ℝ ↦ (((1 - s ^ 2) / (1 + s ^ 2) : ℝ) : ℂ))
      ((-4 * t / (1 + t ^ 2) ^ 2 : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1_real
  have h2_c : HasDerivAt (fun s : ℝ ↦ (((2 * s) / (1 + s ^ 2) : ℝ) : ℂ))
      ((2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2 : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h2_real
  have hvec :
      (fun s : ℝ ↦
        !₂[(((1 - s ^ 2) / (1 + s ^ 2) : ℝ) : ℂ), (((2 * s) / (1 + s ^ 2) : ℝ) : ℂ)]) =
      fun s : ℝ ↦
        (((1 - s ^ 2) / (1 + s ^ 2) : ℝ) : ℂ) • (!₂[1, 0] : EuclideanSpace ℂ (Fin 2)) +
          (((2 * s) / (1 + s ^ 2) : ℝ) : ℂ) • (!₂[0, 1] : EuclideanSpace ℂ (Fin 2)) := by
    ext s j
    fin_cases j <;> simp
  have hderiv_vec :
      HasDerivAt
        (fun s : ℝ ↦
          (((1 - s ^ 2) / (1 + s ^ 2) : ℝ) : ℂ) • (!₂[1, 0] : EuclideanSpace ℂ (Fin 2)) +
            (((2 * s) / (1 + s ^ 2) : ℝ) : ℂ) • (!₂[0, 1] : EuclideanSpace ℂ (Fin 2)))
        (((-4 * t / (1 + t ^ 2) ^ 2 : ℝ) : ℂ) • (!₂[1, 0] : EuclideanSpace ℂ (Fin 2)) +
          ((2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2 : ℝ) : ℂ) • (!₂[0, 1] : EuclideanSpace ℂ (Fin 2)))
        t :=
    (h1_c.smul_const _).add (h2_c.smul_const _)
  rw [hvec]
  convert hderiv_vec using 1
  ext j
  fin_cases j <;> simp

/-- Verification of all hypotheses of `proposition_riesz_invariance` on the stereographic real
circle in $\mathbb{S}_2$ (`n = 2, m = 1`). -/
theorem stereographicRealCircle_nash_and_complexTangential :
    RealAlgebraic.IsNashSubmanifold 1 stereographicRealCircleSet ∧
    RealAlgebraic.IsNashDiffeomorphismOn 1 1
      stereographicRealCircleParam (RealAlgebraic.openCube 1) stereographicRealCircleSet ∧
    MapsTo ((Complex.euclideanComplexToReal 2).symm ∘ stereographicRealCircleParam)
      (RealAlgebraic.openCube 1) (Metric.sphere 0 1) ∧
    Complex.IsComplexTangentialOn
      ((Complex.euclideanComplexToReal 2).symm ∘ stereographicRealCircleParam)
      (RealAlgebraic.openCube 1) := by
  let U : Set (Fin 1 → ℝ) := RealAlgebraic.openCube 1
  have hU_open : IsOpen U := RealAlgebraic.isOpen_openCube 1
  have hU_ne : U.Nonempty := RealAlgebraic.openCube_nonempty 1
  have hφ_nash : TauCeti.NashOnSubmanifold 1 stereographicRealCircleParam U := by
    rw [hU_open.nashOnSubmanifold_iff]
    refine ⟨RealAlgebraic.isSemialgebraic_openCube 1, fun θ _ i ↦ ?_⟩
    fin_cases i
    · exact ((TauCeti.isNashAt_const 1).sub ((TauCeti.isNashAt_apply 0).pow 2)).div
        ((TauCeti.isNashAt_const 1).add ((TauCeti.isNashAt_apply 0).pow 2)) (by positivity)
    · exact TauCeti.isNashAt_const 0
    · exact ((TauCeti.isNashAt_const 2).mul (TauCeti.isNashAt_apply 0)).div
        ((TauCeti.isNashAt_const 1).add ((TauCeti.isNashAt_apply 0).pow 2)) (by positivity)
    · exact TauCeti.isNashAt_const 0
  let W : Set (Fin 4 → ℝ) := {y : Fin 4 → ℝ | 0 < y 0}
  have hW_open : IsOpen W := isOpen_lt continuous_const (continuous_apply 0)
  let g : (Fin 4 → ℝ) → Fin 1 → ℝ := fun y _ ↦ y 2 / (1 + y 0)
  have hg_an : TauCeti.AnalyticOnSubmanifold 4 g W := by
    rw [hW_open.analyticOnSubmanifold_iff]
    intro y hy
    refine AnalyticAt.pi fun _ ↦ ?_
    have hden_ne : 1 + y 0 ≠ 0 := by
      have hy0 : 0 < y 0 := hy
      linarith
    exact ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)).analyticAt y).div
      (analyticAt_const.add ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).analyticAt y))
      hden_ne
  have hφ_maps : MapsTo stereographicRealCircleParam U W := by
    intro θ hθ
    obtain ⟨hlo, hhi⟩ := RealAlgebraic.mem_openCube_iff.mp hθ 0
    have hsq : (θ 0) ^ 2 < 1 := by nlinarith
    change 0 < (1 - (θ 0) ^ 2) / (1 + (θ 0) ^ 2)
    exact div_pos (by linarith) (by positivity)
  have hleft : LeftInvOn g stereographicRealCircleParam U := by
    intro θ _
    ext i
    rw [Fin.fin_one_eq_zero i]
    dsimp [g, stereographicRealCircleParam]
    have hden_ne : 1 + (θ 0) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  obtain ⟨hM_nash, hM_diffeo⟩ :=
    RealAlgebraic.isNashSubmanifold_and_isNashDiffeomorphismOn_image_of_isOpen
      hU_open hU_ne hφ_nash hg_an hφ_maps hleft
  have hlift_eq : ((Complex.euclideanComplexToReal 2).symm ∘ stereographicRealCircleParam) =
      fun θ : Fin 1 → ℝ ↦
        !₂[(((1 - (θ 0) ^ 2) / (1 + (θ 0) ^ 2) : ℝ) : ℂ),
           (((2 * θ 0) / (1 + (θ 0) ^ 2) : ℝ) : ℂ)] := by
    ext θ : 1
    apply (Complex.euclideanComplexToReal 2).injective
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext i
    fin_cases i
    · change stereographicRealCircleParam θ 0 =
        Complex.euclideanComplexToReal 2
          !₂[(((1 - (θ 0) ^ 2) / (1 + (θ 0) ^ 2) : ℝ) : ℂ),
             (((2 * θ 0) / (1 + (θ 0) ^ 2) : ℝ) : ℂ)] ⟨2 * (0 : Fin 2).val, by omega⟩
      rw [Complex.euclideanComplexToReal_apply_two_mul]
      simp only [stereographicRealCircleParam, Matrix.cons_val_zero, Complex.ofReal_re]
    · change stereographicRealCircleParam θ 1 =
        Complex.euclideanComplexToReal 2
          !₂[(((1 - (θ 0) ^ 2) / (1 + (θ 0) ^ 2) : ℝ) : ℂ),
             (((2 * θ 0) / (1 + (θ 0) ^ 2) : ℝ) : ℂ)] ⟨2 * (0 : Fin 2).val + 1, by omega⟩
      rw [Complex.euclideanComplexToReal_apply_two_mul_add_one]
      simp only [stereographicRealCircleParam, Matrix.cons_val_one, Matrix.cons_val_zero,
        Complex.ofReal_im]
    · change stereographicRealCircleParam θ 2 =
        Complex.euclideanComplexToReal 2
          !₂[(((1 - (θ 0) ^ 2) / (1 + (θ 0) ^ 2) : ℝ) : ℂ),
             (((2 * θ 0) / (1 + (θ 0) ^ 2) : ℝ) : ℂ)] ⟨2 * (1 : Fin 2).val, by omega⟩
      rw [Complex.euclideanComplexToReal_apply_two_mul]
      dsimp [stereographicRealCircleParam]
    · change stereographicRealCircleParam θ 3 =
        Complex.euclideanComplexToReal 2
          !₂[(((1 - (θ 0) ^ 2) / (1 + (θ 0) ^ 2) : ℝ) : ℂ),
             (((2 * θ 0) / (1 + (θ 0) ^ 2) : ℝ) : ℂ)] ⟨2 * (1 : Fin 2).val + 1, by omega⟩
      rw [Complex.euclideanComplexToReal_apply_two_mul_add_one]
      dsimp [stereographicRealCircleParam]
  have hsphere : MapsTo ((Complex.euclideanComplexToReal 2).symm ∘ stereographicRealCircleParam)
      U (Metric.sphere 0 1) := by
    rw [hlift_eq]
    intro θ _
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have hden_ne : 1 + (θ 0) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hct : Complex.IsComplexTangentialOn
      ((Complex.euclideanComplexToReal 2).symm ∘ stereographicRealCircleParam) U := by
    rw [hlift_eq]
    intro θ _ h
    let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
    let w : EuclideanSpace ℂ (Fin 2) :=
      !₂[((-4 * θ 0 / (1 + (θ 0) ^ 2) ^ 2 : ℝ) : ℂ),
         ((2 * (1 - (θ 0) ^ 2) / (1 + (θ 0) ^ 2) ^ 2 : ℝ) : ℂ)]
    have hfderiv : HasFDerivAt
        (fun x : Fin 1 → ℝ ↦
          !₂[(((1 - (x 0) ^ 2) / (1 + (x 0) ^ 2) : ℝ) : ℂ),
             (((2 * x 0) / (1 + (x 0) ^ 2) : ℝ) : ℂ)])
        (proj0.smulRight w) θ := by
      have hlin : (ContinuousLinearMap.toSpanSingleton ℝ w).comp proj0 = proj0.smulRight w := by
        ext v
        simp [proj0]
      rw [← hlin]
      exact (hasDerivAt_stereographicRealCircleLift (θ 0)).hasFDerivAt.comp θ proj0.hasFDerivAt
    rw [hfderiv.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, inner_smul_right_eq_smul]
    have horth : inner ℂ
        !₂[(((1 - (θ 0) ^ 2) / (1 + (θ 0) ^ 2) : ℝ) : ℂ),
           (((2 * θ 0) / (1 + (θ 0) ^ 2) : ℝ) : ℂ)] w = 0 := by
      dsimp [w]
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, Complex.conj_ofReal,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_cast
      have hden_ne : 1 + (θ 0) ^ 2 ≠ 0 := by positivity
      field_simp
      simp only [Int.cast_negSucc]
      ring
    rw [horth, smul_zero]
  exact ⟨hM_nash, hM_diffeo, hsphere, hct⟩

/-- Stereographic rational parameterization of the swapped real circle arc
$\theta \mapsto (\frac{2\theta}{1+\theta^2}, \frac{1-\theta^2}{1+\theta^2}) \in \mathbb{S}_2$. -/
noncomputable def stereographicRealCircleSecondParam (θ : Fin 1 → ℝ) : Fin 4 → ℝ :=
  ![(2 * θ 0) / (1 + (θ 0) ^ 2), 0, (1 - (θ 0) ^ 2) / (1 + (θ 0) ^ 2), 0]

/-- Image of `RealAlgebraic.openCube 1` under `stereographicRealCircleSecondParam`. -/
noncomputable def stereographicRealCircleSecondSet : Set (Fin 4 → ℝ) :=
  stereographicRealCircleSecondParam '' RealAlgebraic.openCube 1

/-- `stereographicRealCircleSecondSet` is a $1$-dimensional Nash submanifold of $\mathbb{R}^4$
parameterized by a complex-tangential Nash diffeomorphism from `RealAlgebraic.openCube 1`. -/
theorem stereographicRealCircleSecond_nash_and_complexTangential :
    RealAlgebraic.IsNashSubmanifold 1 stereographicRealCircleSecondSet ∧
    RealAlgebraic.IsNashDiffeomorphismOn 1 1 stereographicRealCircleSecondParam
      (RealAlgebraic.openCube 1) stereographicRealCircleSecondSet ∧
    MapsTo ((Complex.euclideanComplexToReal 2).symm ∘ stereographicRealCircleSecondParam)
      (RealAlgebraic.openCube 1) (Metric.sphere 0 1) ∧
    Complex.IsComplexTangentialOn
      ((Complex.euclideanComplexToReal 2).symm ∘ stereographicRealCircleSecondParam)
      (RealAlgebraic.openCube 1) := by
  let U : Set (Fin 1 → ℝ) := RealAlgebraic.openCube 1
  have hU_open : IsOpen U := RealAlgebraic.isOpen_openCube 1
  have hU_ne : U.Nonempty := RealAlgebraic.openCube_nonempty 1
  have hφ_nash : TauCeti.NashOnSubmanifold 1 stereographicRealCircleSecondParam U := by
    rw [hU_open.nashOnSubmanifold_iff]
    refine ⟨RealAlgebraic.isSemialgebraic_openCube 1, fun θ _ i ↦ ?_⟩
    fin_cases i
    · exact ((TauCeti.isNashAt_const 2).mul (TauCeti.isNashAt_apply 0)).div
        ((TauCeti.isNashAt_const 1).add ((TauCeti.isNashAt_apply 0).pow 2)) (by positivity)
    · exact TauCeti.isNashAt_const 0
    · exact ((TauCeti.isNashAt_const 1).sub ((TauCeti.isNashAt_apply 0).pow 2)).div
        ((TauCeti.isNashAt_const 1).add ((TauCeti.isNashAt_apply 0).pow 2)) (by positivity)
    · exact TauCeti.isNashAt_const 0
  let W : Set (Fin 4 → ℝ) := {y : Fin 4 → ℝ | 0 < y 2}
  have hW_open : IsOpen W := isOpen_lt continuous_const (continuous_apply (2 : Fin 4))
  let g : (Fin 4 → ℝ) → Fin 1 → ℝ := fun y _ ↦ y 0 / (1 + y 2)
  have hg_an : TauCeti.AnalyticOnSubmanifold 4 g W := by
    rw [hW_open.analyticOnSubmanifold_iff]
    intro y hy
    refine AnalyticAt.pi fun _ ↦ ?_
    have hden_ne : 1 + y 2 ≠ 0 := by
      have hy2 : 0 < y 2 := hy
      linarith
    exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).analyticAt y).div
      (analyticAt_const.add ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)).analyticAt y))
      hden_ne
  have hφ_maps : MapsTo stereographicRealCircleSecondParam U W := by
    intro θ hθ
    obtain ⟨hlo, hhi⟩ := RealAlgebraic.mem_openCube_iff.mp hθ 0
    have hsq : (θ 0) ^ 2 < 1 := by nlinarith
    change 0 < (1 - (θ 0) ^ 2) / (1 + (θ 0) ^ 2)
    exact div_pos (by linarith) (by positivity)
  have hleft : LeftInvOn g stereographicRealCircleSecondParam U := by
    intro θ _
    ext i
    rw [Fin.fin_one_eq_zero i]
    dsimp [g, stereographicRealCircleSecondParam]
    have hden_ne : 1 + (θ 0) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  obtain ⟨hM_nash, hM_diffeo⟩ :=
    RealAlgebraic.isNashSubmanifold_and_isNashDiffeomorphismOn_image_of_isOpen
      hU_open hU_ne hφ_nash hg_an hφ_maps hleft
  let U_swap : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z ↦ !₂[z.ofLp 1, z.ofLp 0]
      invFun := fun z ↦ !₂[z.ofLp 1, z.ofLp 0]
      left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun z ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl
      norm_map' := fun z ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [add_comm] }
  have hlift2 : ((Complex.euclideanComplexToReal 2).symm ∘ stereographicRealCircleSecondParam) =
      U_swap ∘ ((Complex.euclideanComplexToReal 2).symm ∘ stereographicRealCircleParam) := by
    ext θ : 1
    apply (Complex.euclideanComplexToReal 2).injective
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext i
    fin_cases i
    · change stereographicRealCircleSecondParam θ 0 =
        Complex.euclideanComplexToReal 2 (U_swap ((Complex.euclideanComplexToReal 2).symm
          (stereographicRealCircleParam θ))) ⟨2 * (0 : Fin 2).val, by omega⟩
      rw [Complex.euclideanComplexToReal_apply_two_mul]
      simp [U_swap, stereographicRealCircleSecondParam, stereographicRealCircleParam,
        Complex.euclideanComplexToReal_symm_apply 2,
        TauCeti.complexPiEquivRealPi_symm_apply _ 1]
    · change stereographicRealCircleSecondParam θ 1 =
        Complex.euclideanComplexToReal 2 (U_swap ((Complex.euclideanComplexToReal 2).symm
          (stereographicRealCircleParam θ))) ⟨2 * (0 : Fin 2).val + 1, by omega⟩
      rw [Complex.euclideanComplexToReal_apply_two_mul_add_one]
      simp [U_swap, stereographicRealCircleSecondParam, stereographicRealCircleParam,
        Complex.euclideanComplexToReal_symm_apply 2,
        TauCeti.complexPiEquivRealPi_symm_apply _ 1]
    · change stereographicRealCircleSecondParam θ 2 =
        Complex.euclideanComplexToReal 2 (U_swap ((Complex.euclideanComplexToReal 2).symm
          (stereographicRealCircleParam θ))) ⟨2 * (1 : Fin 2).val, by omega⟩
      rw [Complex.euclideanComplexToReal_apply_two_mul]
      simp [U_swap, stereographicRealCircleSecondParam, stereographicRealCircleParam,
        Complex.euclideanComplexToReal_symm_apply 2,
        TauCeti.complexPiEquivRealPi_symm_apply _ 0]
    · change stereographicRealCircleSecondParam θ 3 =
        Complex.euclideanComplexToReal 2 (U_swap ((Complex.euclideanComplexToReal 2).symm
          (stereographicRealCircleParam θ))) ⟨2 * (1 : Fin 2).val + 1, by omega⟩
      rw [Complex.euclideanComplexToReal_apply_two_mul_add_one]
      simp [U_swap, stereographicRealCircleSecondParam, stereographicRealCircleParam,
        Complex.euclideanComplexToReal_symm_apply 2,
        TauCeti.complexPiEquivRealPi_symm_apply _ 0]
  obtain ⟨_, _, hsphere1, hct1⟩ := stereographicRealCircle_nash_and_complexTangential
  have hsphere2 :
      MapsTo ((Complex.euclideanComplexToReal 2).symm ∘ stereographicRealCircleSecondParam)
        (RealAlgebraic.openCube 1) (Metric.sphere 0 1) := by
    rw [hlift2]
    intro θ hθ
    simpa [U_swap.norm_map] using hsphere1 hθ
  have hct2 : Complex.IsComplexTangentialOn
      ((Complex.euclideanComplexToReal 2).symm ∘ stereographicRealCircleSecondParam)
      (RealAlgebraic.openCube 1) := by
    rw [hlift2]
    exact (Complex.isComplexTangentialOn_comp_linearIsometryEquiv
      U_swap _ (RealAlgebraic.openCube 1)).mpr hct1
  exact ⟨hM_nash, hM_diffeo, hsphere2, hct2⟩

/-- Non-vacuity witness on $\mathbb{S}_2$ (`n = 2, m = 1, α = 1`): instantiating
`proposition_riesz_invariance` between two distinct complex-tangential Nash submanifolds
`stereographicRealCircleSet` and `stereographicRealCircleSecondSet`. -/
theorem proposition_riesz_invariance_witness_fin_two :
    0 < Complex.rieszSphereCap 2 1
        ((Complex.euclideanComplexToReal 2).symm '' stereographicRealCircleSet) ↔
      0 < Complex.rieszSphereCap 2 1
        ((Complex.euclideanComplexToReal 2).symm '' stereographicRealCircleSecondSet) := by
  obtain ⟨hM1_nash, hM1_diffeo, hsphere1, hct1⟩ :=
    stereographicRealCircle_nash_and_complexTangential
  obtain ⟨hM2_nash, hM2_diffeo, hsphere2, hct2⟩ :=
    stereographicRealCircleSecond_nash_and_complexTangential
  exact proposition_riesz_invariance
    (m := 1) (n := 2) le_rfl (by norm_num) zero_lt_one (by norm_num)
    hM1_nash hM2_nash hM1_diffeo hM2_diffeo hsphere1 hsphere2 hct1 hct2

end NonVacuityWitness

end Papers.arxiv_2405_03020

end
