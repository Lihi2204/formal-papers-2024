module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko,
   "Stability of reverse isoperimetric inequalities in the plane: Area, Cheeger, and inradius",
   arXiv:2410.06096, https://arxiv.org/abs/2410.06096, DOI: https://doi.org/10.1112/blms.70292.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06096.Defs
public import Papers.arxiv_2410_06096.ExponentOptimality
public import Papers.arxiv_2410_06096.CheegerReduction
public import Papers.arxiv_2410_06096.TouchingPolygon
public import Papers.arxiv_2410_06096.PolygonPruning

import PaperLib.Geometry.Convex.InnerParallel.ReverseIsoperimetric
import PaperLib.Geometry.Convex.InnerParallel.ReverseInradius
import PaperLib.Geometry.Convex.InnerParallel.PlanarSteiner
import PaperLib.Geometry.Convex.InnerParallel.PlanarCheeger
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Main Stability Theorems and Source Recalls for Planar $\lambda$-Convex Bodies

Assembly of all main theorems and one-to-one source recalls for `arXiv:2410.06096`:
- Reverse isoperimetric inequality in $\mathbb{R}^2$ and $\mathbb{R}^3$ with lens rigidity.
- Planar inner-parallel perimeter monotonicity and concavity (`\label{Prop:Concave}`),
  Kawohl--Lachand-Robert Cheeger characterization (`\label{Thm:Cheeger}`), Hausdorff distance from
  pieces (`\label{Lem:HPieces}`), proximity of planar lenses (`\label{Lem:Proximity}`),
  curvilinear sector rotation proximity (Section 4.2 Claim), and the sharp $C = 0$ repair of the
  planar chord-arc Hausdorff excess (`\label{Lem:BZ}`).
- Full quantitative stability in the planar reverse inradius inequality (`\label{Thm:B}`),
  reverse isoperimetric inequality (`\label{Thm:A}` and its corollary), and reverse Cheeger
  inequality (`\label{Thm:C}`), together with a joint non-vacuity witness on the shrunk disk.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2410_06096

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ### 1. One-to-One Paper Statement Recalls -/

/-- **Reverse Isoperimetric Inequality and Lens Rigidity** ($n \in \{2, 3\}$):
$\mathcal{I}(K) \ge 1$ for every $\lambda$-convex body $K$, with equality iff $K$ is a
$\lambda$-convex lens. -/
theorem reverse_isoperimetric_inequality {n : ℕ} (hn : n = 2 ∨ n = 3) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsLambdaConvexBody lam K) :
    1 ≤ lensIsoperimetricQuotient lam K ∧
      (lensIsoperimetricQuotient lam K = 1 ↔ Convex.IsLambdaLens lam K) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨L, hL, hp⟩ := Convex.exists_isLambdaLens_same_perimeter hn2 hlam hK
  have hvolL := volume_real_pos_of_isLambdaConvexBody hL.isLambdaConvexBody
  obtain ⟨hle, hrig⟩ := Convex.euclidean_reverse_isoperimetric hn2 hlam hK hL hp.symm
  rw [lensIsoperimetricQuotient_eq_div_of_same_perimeter hn2 hlam hL hp.symm]
  exact ⟨(one_le_div hvolL).mpr hle, (div_eq_one_iff_eq hvolL.ne').trans hrig⟩

/-- **Planar Inner-Parallel Perimeter Monotonicity and Concavity** (`\label{Prop:Concave}`). -/
theorem innerParallel_frontier_antitone_and_concave {A : Set E₂}
    (hAc : IsCompact A) (hA : Convex ℝ A) (hAi : (interior A).Nonempty) :
    StrictAntiOn (fun t ↦ (μHE[1] (frontier (Convex.innerParallel t A))).toReal)
        (Set.Icc 0 (SpaceForm.inradius A)) ∧
      AntitoneOn (fun t ↦ (μHE[1] (frontier (Convex.innerParallel t A))).toReal)
        (Set.Icc 0 (SpaceForm.inradius A)) ∧
      ConcaveOn ℝ (Set.Icc 0 (SpaceForm.inradius A))
        (fun t ↦ (μHE[1] (frontier (Convex.innerParallel t A))).toReal) :=
  innerParallel_perimeter_strictAntiOn_and_concaveOn hAc hA hAi

/-- **Kawohl--Lachand-Robert Cheeger Formula** (`\label{Thm:Cheeger}`) for planar convex bodies. -/
theorem kawohl_lachand_robert_cheeger_formula {Ω : Set E₂}
    (hΩc : IsCompact Ω) (hΩ : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) :
    (∃! t : ℝ, 0 < t ∧ volume.real (Convex.innerParallel t Ω) = Real.pi * t ^ 2) ∧
      0 < Convex.planarCheegerRadius Ω ∧
      volume.real (Convex.innerParallel (Convex.planarCheegerRadius Ω) Ω) =
        Real.pi * Convex.planarCheegerRadius Ω ^ 2 ∧
      Convex.cheegerConstant Ω = 1 / Convex.planarCheegerRadius Ω :=
  kawohl_lachand_robert_characterization hΩc hΩ hΩi

/-- **Hausdorff Distance Decomposition into Pieces** (`\label{Lem:HPieces}`). -/
theorem hausdorffDist_decomposition_into_pieces {n N : ℕ}
    {Ω Ω' : Fin N → Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ} (hδ : 0 ≤ δ)
    (hΩ_ne : ∀ i, (Ω i).Nonempty) (hΩ'_ne : ∀ i, (Ω' i).Nonempty)
    (hΩ_bdd : ∀ i, Bornology.IsBounded (Ω i)) (hΩ'_bdd : ∀ i, Bornology.IsBounded (Ω' i))
    (hd : ∀ i, Metric.hausdorffDist (Ω i) (Ω' i) ≤ δ) :
    Metric.hausdorffDist (⋃ i, Ω i) (⋃ i, Ω' i) ≤ δ :=
  hausdorffDist_iUnion_fin_le hδ hΩ_ne hΩ'_ne hΩ_bdd hΩ'_bdd hd

/-- **Proximity of Planar Lenses** (`\label{Lem:Proximity}`). -/
theorem lemma_proximity_of_lenses :
    ∃ ε₀ > 0, ∃ T ≥ (1 : ℝ), ∀ ε ∈ Set.Ioc 0 ε₀, ∀ L L' : Set E₂,
      Convex.IsLambdaLens 1 L → Convex.IsLambdaLens 1 L' →
      1 ≤ SpaceForm.inradius L / SpaceForm.inradius L' →
      SpaceForm.inradius L / SpaceForm.inradius L' ≤ 1 + ε →
      1 ≤ (μHE[1] (frontier L)).toReal / (μHE[1] (frontier L')).toReal ∧
        (μHE[1] (frontier L)).toReal / (μHE[1] (frontier L')).toReal ≤ 1 + T * ε :=
  proximity_of_lenses

/-- **Curvilinear Sector Rotation Proximity** (Section 4.2 Claim). -/
theorem curvilinear_sector_claim {r ε' : ℝ}
    (hε' : ε' ∈ Set.Ioc 0 touchingEpsThreshold)
    (hr : r ∈ Set.Ioc 0 (1 - Real.sqrt ε')) (o : E₂) (K : Set E₂)
    (hK : IsTouchingOneConvexPolygon o r K)
    (hperim : (1 - ε') * (4 * Real.arccos (1 - r)) ≤ (μHE[1] (frontier K)).toReal) :
    ∃ (N : ℕ) (hN4 : 4 ≤ N) (s : ℕ) (_ : 2 ≤ s) (hs_hi : s + 1 < N)
      (ψ : Fin (N + 1) → ℝ) (e₀ : S₁),
      let L := Convex.euclideanLens 1 o e₀ r
      let Ω : Fin N → Set E₂ := fun i ↦ planarSector K o (ψ i.castSucc) (ψ i.succ)
      let Ωtilde : Fin 4 → Set E₂ := fun j ↦
        planarSector L o (ψ 0 + (j.1 : ℝ) * (Real.pi / 2))
          (ψ 0 + ((j.1 : ℝ) + 1) * (Real.pi / 2))
      Convex.IsLambdaLens 1 L ∧ SpaceForm.inradius L = r ∧ Metric.closedBall o r ⊆ L ∧
        Monotone ψ ∧ ψ (Fin.last N) = ψ 0 + 2 * Real.pi ∧ planarUnitVec (ψ 0) = e₀ ∧
        (⋃ i : Fin N, Ω i) = K ∧ (∀ i : Fin N, IsCompact (Ω i) ∧ Convex ℝ (Ω i)) ∧
        (⋃ j : Fin 4, Ωtilde j) = L ∧ (∀ j : Fin 4, IsCompact (Ωtilde j) ∧ Convex ℝ (Ωtilde j)) ∧
        Metric.hausdorffDist (Ωtilde 0 ∪ Ωtilde 1)
          (Ω ⟨0, by omega⟩ ∪ Ω ⟨1, by omega⟩) ≤ touchingHausdorffConst * Real.sqrt ε' ∧
        Metric.hausdorffDist (Ωtilde 2 ∪ Ωtilde 3)
          (Ω ⟨s, by omega⟩ ∪ Ω ⟨s + 1, hs_hi⟩) ≤ touchingHausdorffConst * Real.sqrt ε' ∧
        Metric.hausdorffDist K L ≤ touchingHausdorffConst * Real.sqrt ε' :=
  curvilinear_sector_rotation_claim hε' hr o K hK hperim

/-- **Repaired Planar Burago--Zalgaller Chord-Arc Hausdorff Excess ($C = 0$)**
(`\label{Lem:BZ}`). -/
theorem lemma_burago_zalgaller_planar_repaired {Ω D' : ConvexBody E₂} {x y ν : E₂}
    (hxy : x ≠ y) (hx : x ∈ frontier (Ω : Set E₂)) (hy : y ∈ frontier (Ω : Set E₂))
    (hν : ν ∈ S₁) (horth : ⟪y - x, ν⟫ = 0)
    (hDD' : (Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} ⊆ (D' : Set E₂))
    (hH : (D' : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
    (hchord : ∀ z ∈ (D' : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y) :
    let γ : Set E₂ := Convex.capArc x y ((Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
    let γ' : Set E₂ := Convex.capArc x y (D' : Set E₂)
    x ∈ γ ∧ y ∈ γ ∧ γ ⊆ frontier (Ω : Set E₂) ∧
      x ∈ γ' ∧ y ∈ γ' ∧ γ' ⊆ (interior (Ω : Set E₂))ᶜ ∧
      γ' ∪ _root_.segment ℝ x y = frontier (D' : Set E₂) ∧
      (μHE[1] γ).toReal ^ 2 + 4 * Metric.hausdorffDist γ' γ ^ 2 ≤ (μHE[1] γ').toReal ^ 2 ∧
      Metric.hausdorffDist γ' γ ≤
        (1 / 2 : ℝ) * Real.sqrt ((μHE[1] γ').toReal ^ 2 - (μHE[1] γ).toReal ^ 2) :=
  burago_zalgaller_planar_arc_excess hxy hx hy hν horth hDD' hH hchord

/-! ### 2. Full Stability in the Reverse Inradius Inequality (`\label{Thm:B}`) -/

private lemma le_inradius_of_closedBall_sub {K : Set E₂} (hKb : Bornology.IsBounded K)
    {x : E₂} {ρ : ℝ} (hρ : 0 ≤ ρ) (hsub : Metric.closedBall x ρ ⊆ K) :
    ρ ≤ SpaceForm.inradius K := by
  let e₀ : E₂ := EuclideanSpace.single 0 1
  have hb : BddAbove {s : ℝ | 0 ≤ s ∧ ∃ y : E₂, Metric.closedBall y s ⊆ K} := by
    refine ⟨Metric.diam K, fun s ⟨hs0, y, hy⟩ ↦ ?_⟩
    have hd : dist (y + s • e₀) y = s := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0,
        show ‖e₀‖ = 1 by simp [e₀], mul_one]
    exact hd ▸ Metric.dist_le_diam_of_mem hKb
      (hy (by rw [mem_closedBall, hd])) (hy (Metric.mem_closedBall_self hs0))
  rw [SpaceForm.inradius_def]; exact le_csSup hb ⟨hρ, x, hsub⟩

private lemma exists_inscribed_sphere_frontier_contact {K : Set E₂} (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) {o : E₂}
    (hball : Metric.closedBall o (SpaceForm.inradius K) ⊆ K) :
    ∃ p ∈ Metric.closedBall o (SpaceForm.inradius K) ∩ frontier K,
      p ∈ Metric.sphere o (SpaceForm.inradius K) := by
  set r := SpaceForm.inradius K
  have hr0 : 0 < r := Convex.inradius_pos_of_isCompact_convex_nonempty_interior hKc hKi
  have hne : (Metric.closedBall o r ∩ frontier K).Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
    have hsub_int : Metric.closedBall o r ⊆ interior K := fun x hx ↦
      Classical.byContradiction fun hnint ↦
        (by rw [← Set.mem_empty_iff_false x, ← hem]; exact ⟨hx, subset_closure (hball hx), hnint⟩)
    have hcomp_ne : ((interior K)ᶜ).Nonempty := by
      by_contra hcompl_emp; rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hcompl_emp
      obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : E₂)
      have hmem := hR (interior_subset (hcompl_emp.symm ▸
        Set.mem_univ ((max R 0 + 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))))
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (by positivity : (0 : ℝ) ≤ max R 0 + 1),
        show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp, mul_one] at hmem
      linarith [le_max_left R 0]
    obtain ⟨x₀, hx₀_ball, hx₀_min⟩ := (isCompact_closedBall o r).exists_isMinOn
      ⟨o, Metric.mem_closedBall_self hr0.le⟩
      (Metric.continuous_infDist_pt (interior K)ᶜ).continuousOn
    set d₀ := Metric.infDist x₀ (interior K)ᶜ
    have hd₀_pos : 0 < d₀ :=
      (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos hcomp_ne).mp
        (Set.notMem_compl_iff.mpr (hsub_int hx₀_ball))
    have hsub_big : Metric.closedBall o (r + d₀ / 2) ⊆ K := fun y hy ↦ by
      by_cases hyr : dist y o ≤ r
      · exact hball (mem_closedBall.mpr hyr)
      · push Not at hyr
        have hnorm_pos : 0 < ‖y - o‖ := hr0.trans (dist_eq_norm y o ▸ hyr)
        let x : E₂ := o + (r / ‖y - o‖) • (y - o)
        have hx_ball : x ∈ Metric.closedBall o r := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (div_nonneg hr0.le hnorm_pos.le), div_mul_cancel₀ r hnorm_pos.ne']
        have h1_nn : 0 ≤ 1 - r / ‖y - o‖ :=
          sub_nonneg.mpr ((div_le_one hnorm_pos).mpr (dist_eq_norm y o ▸ hyr).le)
        have hdist_yx : dist y x = dist y o - r := by
          rw [dist_eq_norm, show y - x = (1 - r / ‖y - o‖) • (y - o) by
            dsimp only [x]; rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_of_nonneg h1_nn,
            sub_mul, one_mul, div_mul_cancel₀ r hnorm_pos.ne', ← dist_eq_norm]
        have hy_ncompl : y ∉ (interior K)ᶜ := fun hyc ↦ by
          have h1 := Metric.infDist_le_dist_of_mem (x := x) hyc
          have h2 : d₀ ≤ Metric.infDist x (interior K)ᶜ := hx₀_min hx_ball
          linarith [mem_closedBall.mp hy, dist_comm x y, hdist_yx]
        exact interior_subset (Set.notMem_compl_iff.mp hy_ncompl)
    linarith [le_inradius_of_closedBall_sub hKc.isBounded (by positivity) hsub_big]
  obtain ⟨p, hp_ball, hp_fr⟩ := hne
  have hp_nball : p ∉ Metric.ball o r := fun hpb ↦
    hp_fr.2 (interior_mono hball (isOpen_ball.subset_interior_iff.mpr
      Metric.ball_subset_closedBall hpb))
  rw [mem_ball, not_lt] at hp_nball
  exact ⟨p, ⟨hp_ball, hp_fr⟩, mem_sphere.mpr (le_antisymm (mem_closedBall.mp hp_ball) hp_nball)⟩

private lemma mem_frontier_euclideanLens_one_contact {o p : E₂} {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hp_sph : p ∈ Metric.sphere o r) :
    let e₀ : S₁ := ⟨(1 / r) • (p - o), by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (one_div_nonneg.mpr hr0.le), ← dist_eq_norm,
        mem_sphere.mp hp_sph, one_div_mul_cancel hr0.ne']⟩
    p ∈ frontier (Convex.euclideanLens 1 o e₀ r) := by
  intro e₀
  have hballL : Metric.closedBall o r ⊆ Convex.euclideanLens 1 o e₀ r :=
    Convex.closedBall_subset_euclideanLens (by simpa using hr1) o e₀
  refine ⟨subset_closure (hballL (Metric.sphere_subset_closedBall hp_sph)), fun hp_int ↦ ?_⟩
  have hsub2 : Convex.euclideanLens 1 o e₀ r ⊆ Metric.closedBall (o - (1 - r) • (e₀ : E₂)) 1 :=
    fun x hx ↦ mem_closedBall.mpr (by rw [Convex.mem_euclideanLens, one_div_one] at hx; exact hx.2)
  have hp_int2 : p ∈ interior (Metric.closedBall (o - (1 - r) • (e₀ : E₂)) 1) :=
    interior_mono hsub2 hp_int
  rw [interior_closedBall _ one_ne_zero, mem_ball, dist_eq_norm] at hp_int2
  have hpo : p - o = r • (e₀ : E₂) := by
    dsimp only [e₀]; rw [smul_smul, mul_one_div_cancel hr0.ne', one_smul]
  have hdiff : p - (o - (1 - r) • (e₀ : E₂)) = (e₀ : E₂) := by
    calc p - (o - (1 - r) • (e₀ : E₂)) = (p - o) + (1 - r) • (e₀ : E₂) := by abel
      _ = r • (e₀ : E₂) + (1 - r) • (e₀ : E₂) := by rw [hpo]
      _ = (e₀ : E₂) := by rw [← add_smul, show r + (1 - r) = 1 by ring, one_smul]
  rw [hdiff, mem_sphere_zero_iff_norm.mp e₀.2] at hp_int2
  exact lt_irrefl 1 hp_int2

/-- **Quantitative Inradius Stability for Planar $1$-Convex Polygons**. -/
theorem unit_curvature_polygon_inradius_stability {ε : ℝ}
    (hε : ε ∈ Set.Ioc 0 (touchingEpsThreshold / 2))
    {K : Set E₂} (hK : Convex.IsLambdaPolytope 1 K)
    (hquot : lensInradiusQuotient 1 K ≤ 1 + ε) :
    ∃ L : Set E₂, Convex.IsLambdaLens 1 L ∧
      Metric.hausdorffDist K L ≤
        max 4 (Real.pi * Real.sqrt 2 + touchingHausdorffConst) * Real.sqrt ε := by
  have hK_body := hK.isLambdaConvexBody
  set r := SpaceForm.inradius K
  have hr0 : 0 < r := Convex.inradius_pos_of_isLambdaConvexBody (by decide) hK_body
  have hr1 : r ≤ 1 := by
    simpa using Convex.inradius_le_one_div_of_isLambdaConvexBody (by decide) zero_lt_one hK_body
  have hrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
  by_cases hge : 1 - Real.sqrt ε ≤ r
  · obtain ⟨_, o, _, hballK⟩ :=
      Convex.exists_inscribed_ball_euclidean (by decide) hK_body.1 hK_body.2.2.1
    obtain ⟨p, ⟨_, hpK⟩, hp_sph⟩ :=
      exists_inscribed_sphere_frontier_contact hK_body.1 hK_body.2.2.1 hballK
    let e₀ : S₁ := ⟨(1 / r) • (p - o), by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (one_div_nonneg.mpr hr0.le), ← dist_eq_norm,
        mem_sphere.mp hp_sph, one_div_mul_cancel hr0.ne']⟩
    let L : Set E₂ := Convex.euclideanLens 1 o e₀ r
    have hL : Convex.IsLambdaLens 1 L :=
      Convex.isLambdaLens_euclideanLens zero_lt_one hr0 (by simpa using hr1) o e₀
    have hd := hausdorffDist_le_four_sqrt_of_inradius_ge hK_body hL hge hballK
      (Convex.closedBall_subset_euclideanLens (by simpa using hr1) o e₀) hpK
      (mem_frontier_euclideanLens_one_contact hr0 hr1 hp_sph) hp_sph
    exact ⟨L, hL, hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrt_pos.le)⟩
  · push Not at hge
    obtain ⟨o, U, K_tilde, _, _, hU_ne, hKt_eq, hK_sub_Kt, hKt_poly, hinr_Kt, hball_Kt,
      _, _, _⟩ := exists_touching_pruned_polytope hK (by linarith)
    let L' : Set E₂ := Convex.euclideanLens 1 o ⟨EuclideanSpace.single 0 1, by simp⟩ r
    have hL' : Convex.IsLambdaLens 1 L' :=
      Convex.isLambdaLens_euclideanLens zero_lt_one hr0 (by simpa using hr1) o _
    have hinr_L' : SpaceForm.inradius L' = r :=
      Convex.inradius_euclideanLens (by decide) zero_lt_one hr0 (by simpa using hr1) o _
    have hperim_L' : (μHE[1] (frontier L')).toReal = 4 * Real.arccos (1 - r) := by
      simpa [hinr_L'] using Convex.frontier_planar_isLambdaLens_eq zero_lt_one hL'
    obtain ⟨h1_sub, hratio_le, _, _, _, hd_K_Kt⟩ :=
      pruned_polytope_perimeter_and_hausdorff_estimates hε.1.le hK_body
        hKt_poly.isLambdaConvexBody hL' hK_sub_Kt hinr_Kt hinr_L' hquot
    have harc_pos : 0 < 4 * Real.arccos (1 - r) :=
      hperim_L' ▸ Convex.frontier_pos_of_isLambdaConvexBody (by decide) hL'.isLambdaConvexBody
    rw [hperim_L'] at h1_sub hratio_le
    obtain ⟨e₀, hL, _, _, hd_Kt_L⟩ := touching_polygon_hausdorffDist_le
      ⟨hε.1, by linarith [hε.2, touchingEpsThreshold_mem_Ioo.1]⟩ ⟨hr0, hge.le⟩ o K_tilde
      (isTouchingOneConvexPolygon_iff.mpr ⟨hKt_poly, hinr_Kt, hball_Kt, U, hU_ne, hKt_eq⟩)
      ((le_div_iff₀ harc_pos).mp (h1_sub.trans hratio_le))
    have hfin : Metric.hausdorffEDist K K_tilde ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (hK_body.2.2.1.mono interior_subset)
        (hKt_poly.isLambdaConvexBody.2.2.1.mono interior_subset)
        hK_body.1.isBounded hKt_poly.isLambdaConvexBody.1.isBounded
    exact ⟨Convex.euclideanLens 1 o e₀ r, hL,
      ((Metric.hausdorffDist_triangle (t := K_tilde) hfin).trans
        (add_le_add hd_K_Kt hd_Kt_L)).trans (by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hrt_pos.le)⟩

private lemma inradius_sub_hausdorffDist_le {K P : Set E₂} (hKc : IsCompact K)
    (hK_conv : Convex ℝ K) (hKne : K.Nonempty) (hPc : IsCompact P)
    (hPi : (interior P).Nonempty) :
    SpaceForm.inradius P - Metric.hausdorffDist P K ≤ SpaceForm.inradius K := by
  set d := Metric.hausdorffDist P K
  have hd_nn : 0 ≤ d := Metric.hausdorffDist_nonneg
  have hrK_nn : 0 ≤ SpaceForm.inradius K := by
    obtain ⟨x₀, hx₀⟩ := hKne
    exact le_inradius_of_closedBall_sub hKc.isBounded le_rfl
      ((@Metric.closedBall_zero E₂ _ x₀).symm ▸ Set.singleton_subset_iff.mpr hx₀)
  by_cases hle : SpaceForm.inradius P ≤ d
  · linarith
  · push Not at hle
    set rP := SpaceForm.inradius P
    obtain ⟨_, z, _, hballP⟩ := Convex.exists_inscribed_ball_euclidean (by decide) hPc hPi
    have hsub_K : Metric.closedBall z (rP - d) ⊆ K := fun x hx ↦ by
      by_contra hxK
      obtain ⟨p, hpK, hp_min⟩ :=
        exists_norm_eq_iInf_of_complete_convex hKne hKc.isComplete hK_conv x
      have hxp_pos : 0 < ‖x - p‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦ hxK (hEq ▸ hpK))
      let w : E₂ := x + d • (‖x - p‖⁻¹ • (x - p))
      have hwP : w ∈ P := hballP (by
        rw [mem_closedBall] at hx ⊢
        have hwx : dist w x = d := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
            Real.norm_of_nonneg hd_nn, Real.norm_of_nonneg (inv_nonneg.mpr hxp_pos.le),
            inv_mul_cancel₀ hxp_pos.ne', mul_one]
        linarith [dist_triangle w x z])
      have hfin : Metric.hausdorffEDist P K ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (hPi.mono interior_subset) hKne hPc.isBounded hKc.isBounded
      obtain ⟨y, hyK, hwy_eq⟩ := hKc.exists_infDist_eq_dist hKne w
      have hwy_le : dist w y ≤ d :=
        hwy_eq.symm.trans_le (Metric.infDist_le_hausdorffDist_of_mem hwP hfin)
      have hinner_le : ⟪x - p, y - p⟫ ≤ 0 :=
        (norm_eq_iInf_iff_real_inner_le_zero hK_conv hpK).mp hp_min y hyK
      have hwp : w - p = ((‖x - p‖ + d) / ‖x - p‖) • (x - p) := by
        dsimp only [w]; rw [add_sub_right_comm, smul_smul, add_div, div_self hxp_pos.ne', add_smul,
          one_smul, div_eq_mul_inv]
      have hinner_wp : ⟪w - p, y - p⟫ ≤ 0 := by
        rw [hwp, real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hinner_le
      have hsq : ‖w - y‖ ^ 2 = ‖w - p‖ ^ 2 - 2 * ⟪w - p, y - p⟫ + ‖y - p‖ ^ 2 := by
        rw [show w - y = (w - p) - (y - p) by abel, norm_sub_sq_real]
      have hwp_norm : ‖w - p‖ = ‖x - p‖ + d := by
        rw [hwp, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hxp_pos.ne']
      have hwy_sq : ‖w - y‖ ^ 2 ≤ d ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (dist_eq_norm w y ▸ hwy_le) 2
      nlinarith [sq_nonneg ‖y - p‖, sq_pos_of_pos hxp_pos, mul_pos hxp_pos (hd_nn.trans_lt hle)]
    exact le_inradius_of_closedBall_sub hKc.isBounded (by linarith) hsub_K

/-- **Quantitative Inradius Stability for Planar $1$-Convex Bodies**. -/
theorem unit_curvature_body_inradius_stability {ε : ℝ}
    (hε : ε ∈ Set.Ioc 0 (touchingEpsThreshold / 4))
    {K : Set E₂} (hK : Convex.IsLambdaConvexBody 1 K)
    (hquot : lensInradiusQuotient 1 K ≤ 1 + ε) :
    ∃ L : Set E₂, Convex.IsLambdaLens 1 L ∧
      Metric.hausdorffDist K L ≤
        2 * max 4 (Real.pi * Real.sqrt 2 + touchingHausdorffConst) * Real.sqrt ε := by
  obtain ⟨P, _, hK_sub_P, hP_poly, hd_tendsto⟩ :=
    Convex.exists_antitone_isLambdaPolytope_tendsto_hausdorffDist (by decide) zero_lt_one hK
  have hKne : K.Nonempty := hK.2.2.1.mono interior_subset
  have hinr_upper : ∀ m, SpaceForm.inradius K ≤ SpaceForm.inradius (P m) := fun m ↦ by
    obtain ⟨_, o, _, hballK⟩ := Convex.exists_inscribed_ball_euclidean (by decide) hK.1 hK.2.2.1
    exact le_inradius_of_closedBall_sub (hP_poly m).isLambdaConvexBody.1.isBounded
      (Convex.inradius_pos_of_isLambdaConvexBody (by decide) hK).le (hballK.trans (hK_sub_P m))
  have hinr_tendsto : Filter.Tendsto (fun m ↦ SpaceForm.inradius (P m)) Filter.atTop
      (nhds (SpaceForm.inradius K)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := SpaceForm.inradius K)).add hd_tendsto)
      hinr_upper fun m ↦ by
        linarith [inradius_sub_hausdorffDist_le hK.1 hK.2.1 hKne
          (hP_poly m).isLambdaConvexBody.1 (hP_poly m).isLambdaConvexBody.2.2.1]
  set G_K := lensInradiusProfile 2 1 (μHE[1] (frontier K)).toReal
  set C₀ := max 4 (Real.pi * Real.sqrt 2 + touchingHausdorffConst)
  have h2_sub_pos : 0 < (2 - Real.sqrt 2) * C₀ * Real.sqrt ε := by
    have hsq2 : Real.sqrt 2 < 2 :=
      (Real.sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) < 4 by norm_num)).trans_eq
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
    exact mul_pos (mul_pos (sub_pos.mpr hsq2)
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _))) (Real.sqrt_pos.mpr hε.1)
  have hev1 := (lensInradiusQuotient_apply 1 K ▸ hinr_tendsto.div_const G_K).eventually
    (Iic_mem_nhds (by linarith [hε.1] : lensInradiusQuotient 1 K < 1 + 2 * ε))
  obtain ⟨m, hm1, hm2⟩ :=
    (hev1.and (hd_tendsto.eventually (Metric.ball_mem_nhds 0 h2_sub_pos))).exists
  have hPm_body := (hP_poly m).isLambdaConvexBody
  have hPK_mem := planar_frontier_mem_Ioc_of_isLambdaConvexBody zero_lt_one hK
  have hPm_mem := planar_frontier_mem_Ioc_of_isLambdaConvexBody zero_lt_one hPm_body
  have hperim_le : (μHE[1] (frontier K)).toReal ≤ (μHE[1] (frontier (P m))).toReal := by
    let BK : ConvexBody E₂ := ⟨K, hK.2.1, hK.1, hKne⟩
    let BP : ConvexBody E₂ := ⟨P m, hPm_body.2.1, hPm_body.1, hKne.mono (hK_sub_P m)⟩
    have hle := ConvexBody.planarCauchyPerimeter_mono (A := BK) (B := BP) (hK_sub_P m)
    rwa [BK.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hK.2.2.1,
      BP.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hPm_body.2.2.1] at hle
  have hG_le : G_K ≤ lensInradiusProfile 2 1 (μHE[1] (frontier (P m))).toReal :=
    (strictMonoOn_planar_lensInradiusProfile zero_lt_one).monotoneOn
      ⟨hPK_mem.1.le, hPK_mem.2⟩ ⟨hPm_mem.1.le, hPm_mem.2⟩ hperim_le
  have hquot_Pm : lensInradiusQuotient 1 (P m) ≤ 1 + 2 * ε := by
    rw [lensInradiusQuotient_apply]
    exact (div_le_div_of_nonneg_left
      (Convex.inradius_pos_of_isLambdaConvexBody (by decide) hPm_body).le
      (lensInradiusProfile_pos_of_isLambdaConvexBody (by decide) zero_lt_one hK) hG_le).trans hm1
  obtain ⟨L, hL, hd_Pm_L⟩ := unit_curvature_polygon_inradius_stability
    ⟨by linarith [hε.1], by linarith [hε.2]⟩ (hP_poly m) hquot_Pm
  have hd_K_Pm : Metric.hausdorffDist K (P m) ≤ (2 - Real.sqrt 2) * C₀ * Real.sqrt ε := by
    rw [Metric.hausdorffDist_comm]
    simp only [Real.dist_0_eq_abs, abs_of_nonneg Metric.hausdorffDist_nonneg] at hm2
    exact hm2.le
  have hfin : Metric.hausdorffEDist K (P m) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      hKne (hPm_body.2.2.1.mono interior_subset) hK.1.isBounded hPm_body.1.isBounded
  have htri := (Metric.hausdorffDist_triangle (t := P m) hfin).trans (add_le_add hd_K_Pm hd_Pm_L)
  dsimp only [C₀] at htri
  rw [Real.sqrt_mul (by norm_num) ε] at htri
  exact ⟨L, hL, htri.trans_eq (by ring)⟩

private lemma hausdorffDist_smul_pos_le {c : ℝ} (hc : 0 < c) {A B : Set E₂}
    (hAc : IsCompact A) (hAne : A.Nonempty) (hBc : IsCompact B) (hBne : B.Nonempty) :
    Metric.hausdorffDist (c • A) (c • B) ≤ c * Metric.hausdorffDist A B := by
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAc.isBounded hBc.isBounded
  have hfin_sym : Metric.hausdorffEDist B A ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hBne hAne hBc.isBounded hAc.isBounded
  refine Metric.hausdorffDist_le_of_mem_dist (mul_nonneg hc.le Metric.hausdorffDist_nonneg)
    (fun _ hx ↦ ?_) (fun _ hy ↦ ?_)
  · rcases Set.mem_smul_set.mp hx with ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hdist⟩ := hBc.exists_infDist_eq_dist hBne a
    refine ⟨c • b, Set.smul_mem_smul_set hb, ?_⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm, ← hdist]
    exact mul_le_mul_of_nonneg_left (Metric.infDist_le_hausdorffDist_of_mem ha hfin) hc.le
  · rcases Set.mem_smul_set.mp hy with ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hdist⟩ := hAc.exists_infDist_eq_dist hAne b
    refine ⟨c • a, Set.smul_mem_smul_set ha, ?_⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm, ← hdist,
      Metric.hausdorffDist_comm]
    exact mul_le_mul_of_nonneg_left (Metric.infDist_le_hausdorffDist_of_mem hb hfin_sym) hc.le

/-- **Theorem B (Stability in the Reverse Inradius Inequality in $\mathbb{R}^2$)**
(`\label{Thm:B}`). -/
theorem theorem_B_stability_reverse_inradius {lam : ℝ} (hlam : 0 < lam) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ ε ∈ Set.Ioc 0 ε₀,
      ∀ K : Set E₂,
        Convex.IsLambdaConvexBody lam K → lensInradiusQuotient lam K ≤ 1 + ε →
        ∃ L : Set E₂, Convex.IsLambdaLens lam L ∧
          Metric.hausdorffDist K L ≤ C * Real.sqrt ε := by
  let ε₀ := touchingEpsThreshold / 4
  let C₁ := 2 * max 4 (Real.pi * Real.sqrt 2 + touchingHausdorffConst)
  have hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    obtain ⟨h0, h1⟩ := touchingEpsThreshold_mem_Ioo
    exact ⟨by dsimp only [ε₀]; linarith, by dsimp only [ε₀]; linarith⟩
  refine ⟨ε₀, hε₀, max 1 (C₁ / lam), le_max_left _ _, fun ε hε K hK hquot ↦ ?_⟩
  let K₁ := lam • K
  have hK₁ : Convex.IsLambdaConvexBody 1 K₁ :=
    div_self hlam.ne' ▸ (Convex.isLambdaConvexBody_smul_pos hlam).mpr hK
  have hquot₁ : lensInradiusQuotient 1 K₁ ≤ 1 + ε := by
    simpa [K₁, div_self hlam.ne'] using
      (lensInradiusQuotient_smul_pos (by decide) hlam hlam hK).trans_le hquot
  obtain ⟨L₁, hL₁, hd₁⟩ := unit_curvature_body_inradius_stability hε hK₁ hquot₁
  let L := lam⁻¹ • L₁
  have hL : Convex.IsLambdaLens lam L := by
    have h1 := (Convex.isLambdaLens_smul_pos (inv_pos.mpr hlam)).mpr hL₁
    rwa [div_inv_eq_mul, one_mul] at h1
  have hd_scale := hausdorffDist_smul_pos_le (inv_pos.mpr hlam) hK₁.1
    (hK₁.2.2.1.mono interior_subset) hL₁.isLambdaConvexBody.1
    (hL₁.isLambdaConvexBody.2.2.1.mono interior_subset)
  rw [inv_smul_smul₀ hlam.ne' K] at hd_scale
  have hC₁_div : lam⁻¹ * (C₁ * Real.sqrt ε) ≤ max 1 (C₁ / lam) * Real.sqrt ε := by
    rw [inv_mul_eq_div, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg ε)
  exact ⟨L, hL, hd_scale.trans ((mul_le_mul_of_nonneg_left hd₁ (inv_nonneg.mpr hlam.le)).trans
    hC₁_div)⟩

/-! ### 3. Full Stability in the Reverse Isoperimetric Inequality (`\label{Thm:A}`) and Corollary -/

private lemma innerParallel_volume_at_lens_inradius_le_area_gap {lam : ℝ} (hlam : 0 < lam)
    {K L : Set E₂} (hK : Convex.IsLambdaConvexBody lam K) (hL : Convex.IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal) :
    volume.real (Convex.innerParallel (SpaceForm.inradius L) K) ≤
      volume.real K - volume.real L := by
  have hLb := hL.isLambdaConvexBody
  set rL := SpaceForm.inradius L
  have hrL_pos : 0 < rL := Convex.inradius_pos_of_isLambdaConvexBody (by decide) hLb
  have hr_le : rL ≤ SpaceForm.inradius K :=
    (Convex.euclidean_reverse_inradius (by decide) hlam hK hL hper).1
  have hvK0 := Convex.volume_real_innerParallel_eq_integral_frontier (by decide) hK.1 hK.2.1
    ⟨le_rfl, hrL_pos.le.trans hr_le⟩
  have hvKr := Convex.volume_real_innerParallel_eq_integral_frontier (by decide) hK.1 hK.2.1
    ⟨hrL_pos.le, hr_le⟩
  have hvL0 := Convex.volume_real_innerParallel_eq_integral_frontier (by decide) hLb.1 hLb.2.1
    ⟨le_rfl, hrL_pos.le⟩
  rw [show (2 : ℕ) - 1 = 1 by rfl] at hvK0 hvKr hvL0
  rw [Convex.innerParallel_zero] at hvK0 hvL0
  have hintK1 : IntervalIntegrable
      (fun s ↦ (μHE[1] (frontier (Convex.innerParallel s K))).toReal) volume 0 rL :=
    ((Convex.antitoneOn_frontier_innerParallel_planar hK.1 hK.2.1 hK.2.2.1).mono
      (by rw [Set.uIcc_of_le hrL_pos.le]; exact Set.Icc_subset_Icc le_rfl hr_le)).intervalIntegrable
  have hintK2 : IntervalIntegrable
      (fun s ↦ (μHE[1] (frontier (Convex.innerParallel s K))).toReal) volume rL
      (SpaceForm.inradius K) :=
    ((Convex.antitoneOn_frontier_innerParallel_planar hK.1 hK.2.1 hK.2.2.1).mono
      (by rw [Set.uIcc_of_le hr_le]; exact Set.Icc_subset_Icc hrL_pos.le le_rfl)).intervalIntegrable
  have hintL : IntervalIntegrable
      (fun s ↦ (μHE[1] (frontier (Convex.innerParallel s L))).toReal) volume 0 rL :=
    ((Convex.antitoneOn_frontier_innerParallel_planar hLb.1 hLb.2.1 hLb.2.2.1).mono
      (by rw [Set.uIcc_of_le hrL_pos.le])).intervalIntegrable
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hintK1 hintK2).symm
  have hcmp := intervalIntegral.integral_mono_on hrL_pos.le hintL hintK1 fun s hs ↦
    Convex.planar_lambda_innerParallel_frontier_le hlam hK hL hper hs
  linarith

/-- **Theorem A (Stability in the Reverse Isoperimetric Inequality in $\mathbb{R}^2$)**
(`\label{Thm:A}`). -/
theorem theorem_A_stability_reverse_isoperimetric {lam : ℝ} (hlam : 0 < lam) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ ε ∈ Set.Ioc 0 ε₀,
      ∀ K : Set E₂,
        Convex.IsLambdaConvexBody lam K → lensIsoperimetricQuotient lam K ≤ 1 + ε →
        ∃ L : Set E₂, Convex.IsLambdaLens lam L ∧
          Metric.hausdorffDist K L ≤ C * ε ^ ((1 : ℝ) / 4) := by
  obtain ⟨ε_B, hε_B, C_B, hC_B, hB⟩ := theorem_B_stability_reverse_inradius hlam
  let ε₀ := min (1 / 16 : ℝ) ((ε_B / 2) ^ 2)
  have hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (sq_pos_of_pos (half_pos hε_B.1)),
    (min_le_left _ _).trans_lt (by norm_num)⟩
  have hC_ge : 1 ≤ C_B * Real.sqrt 2 :=
    one_mul (1 : ℝ) ▸ mul_le_mul hC_B (Real.le_sqrt_of_sq_le (by norm_num)) zero_le_one
      (zero_le_one.trans hC_B)
  refine ⟨ε₀, hε₀, C_B * Real.sqrt 2, hC_ge, fun ε hε K hK hiso ↦ ?_⟩
  obtain ⟨L, hL, hp⟩ := Convex.exists_isLambdaLens_same_perimeter (by decide) hlam hK
  have hLb := hL.isLambdaConvexBody
  have hvolL_pos := volume_real_pos_of_isLambdaConvexBody hLb
  rw [lensIsoperimetricQuotient_eq_div_of_same_perimeter (by decide) hlam hL hp.symm,
    div_le_iff₀ hvolL_pos] at hiso
  have hgap : volume.real K - volume.real L ≤ ε * volume.real L := by linarith
  have hdef := (inradius_deficit_sq_mul_perimeter_le_volume_innerParallel hlam hK hL hp.symm).trans
    ((innerParallel_volume_at_lens_inradius_le_area_gap hlam hK hL hp.symm).trans hgap)
  have hr_ratio := inradius_ratio_le_one_add_two_sqrt
    (Convex.inradius_pos_of_isLambdaConvexBody (by decide) hLb)
    (Convex.euclidean_reverse_inradius (by decide) hlam hK hL hp.symm).1
    (Convex.frontier_pos_of_isLambdaConvexBody (by decide) hLb) hvolL_pos.le
    (planar_lens_area_perimeter_inradius_ratio_bounds hlam hL).2.le
    ⟨hε.1.le, hε.2.trans (min_le_left _ _)⟩ hdef
  rw [← lensInradiusQuotient_eq_div_of_same_perimeter (by decide) hlam hL hp.symm] at hr_ratio
  have hrt_le : Real.sqrt ε ≤ ε_B / 2 :=
    (Real.sqrt_le_sqrt (hε.2.trans (min_le_right _ _))).trans_eq
      (Real.sqrt_sq (half_pos hε_B.1).le)
  obtain ⟨L_stab, hL_stab, hd⟩ := hB (2 * Real.sqrt ε)
    ⟨mul_pos two_pos (Real.sqrt_pos.mpr hε.1), by linarith⟩ K hK hr_ratio
  have hrt_eq : Real.sqrt (2 * Real.sqrt ε) = Real.sqrt 2 * ε ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_mul zero_le_two]; simp_rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hε.1.le]; norm_num
  rw [hrt_eq] at hd
  exact ⟨L_stab, hL_stab, hd.trans_eq (by ring)⟩

/-- **Corollary of Theorem A**: Hausdorff distance bound in terms of
$(\mathcal{I}(K) - 1)^{1/4}$. -/
theorem corollary_reverse_isoperimetric_stability {lam : ℝ} (hlam : 0 < lam) :
    ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ K : Set E₂,
      Convex.IsLambdaConvexBody lam K → lensIsoperimetricQuotient lam K ≤ 1 + ε₀ →
      ∃ L : Set E₂, Convex.IsLambdaLens lam L ∧
        Metric.hausdorffDist K L ≤ C * (lensIsoperimetricQuotient lam K - 1) ^ ((1 : ℝ) / 4) := by
  obtain ⟨ε₀, hε₀, C, hC, hA⟩ := theorem_A_stability_reverse_isoperimetric hlam
  refine ⟨C, zero_lt_one.trans_le hC, ε₀, hε₀.1, fun K hK hiso ↦ ?_⟩
  obtain ⟨hge1, hrig⟩ := reverse_isoperimetric_inequality (Or.inl rfl) hlam hK
  rcases hge1.eq_or_lt with heq | hlt
  · exact ⟨K, hrig.mp heq.symm, by rw [← heq]; simp⟩
  · exact hA (lensIsoperimetricQuotient lam K - 1) ⟨sub_pos.mpr hlt, by linarith⟩ K hK
      (by linarith)

/-! ### 4. Full Reverse Cheeger Inequality and Stability (`\label{Thm:C}`) -/

/-- **Theorem C (Reverse Cheeger Inequality and Stability in $\mathbb{R}^2$)** (`\label{Thm:C}`). -/
theorem theorem_C_reverse_cheeger_and_stability {lam : ℝ} (hlam : 0 < lam) :
    (∀ K : Set E₂, Convex.IsLambdaConvexBody lam K →
      lensCheegerQuotient lam K ≤ 1 ∧ (lensCheegerQuotient lam K = 1 ↔ Convex.IsLambdaLens lam K)) ∧
    (∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ ε ∈ Set.Ioc 0 ε₀,
      ∀ K : Set E₂,
        Convex.IsLambdaConvexBody lam K → 1 - ε ≤ lensCheegerQuotient lam K →
        ∃ L : Set E₂, Convex.IsLambdaLens lam L ∧
          Metric.hausdorffDist K L ≤ C * ε ^ ((1 : ℝ) / 4)) := by
  refine ⟨fun K hK ↦ reverse_cheeger_inequality hlam hK, ?_⟩
  obtain ⟨ε_B, hε_B, C_B, hC_B, hB⟩ := theorem_B_stability_reverse_inradius hlam
  let ε₀ := min (1 / 16 : ℝ) ((ε_B / 6) ^ 2)
  have hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (sq_pos_of_pos (by linarith [hε_B.1])),
    (min_le_left _ _).trans_lt (by norm_num)⟩
  have hC_ge : 1 ≤ C_B * Real.sqrt 6 :=
    one_mul (1 : ℝ) ▸ mul_le_mul hC_B (Real.le_sqrt_of_sq_le (by norm_num)) zero_le_one
      (zero_le_one.trans hC_B)
  refine ⟨ε₀, hε₀, C_B * Real.sqrt 6, hC_ge, fun ε hε K hK hch ↦ ?_⟩
  have hinr_le :=
    cheeger_stability_reduces_to_inradius_lam hlam ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ hK hch
  have hrt_le : Real.sqrt ε ≤ ε_B / 6 :=
    (Real.sqrt_le_sqrt (hε.2.trans (min_le_right _ _))).trans_eq
      (Real.sqrt_sq (by linarith [hε_B.1]))
  obtain ⟨L, hL, hd⟩ := hB (6 * Real.sqrt ε)
    ⟨mul_pos (by norm_num) (Real.sqrt_pos.mpr hε.1), by linarith⟩ K hK hinr_le
  have hrt_eq : Real.sqrt (6 * Real.sqrt ε) = Real.sqrt 6 * ε ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_mul (by norm_num)]; simp_rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hε.1.le]; norm_num
  rw [hrt_eq] at hd
  exact ⟨L, hL, hd.trans_eq (by ring)⟩

/-! ### 5. Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness on the shrunk disk $K_0 = \overline{B}(0, 99 / 100)$. -/
theorem main_stability_theorems_witness :
    let K₀ : Set E₂ := diskExample (1 / 100)
    Convex.IsLambdaConvexBody 1 K₀ ∧ ¬ Convex.IsLambdaLens 1 K₀ ∧
      1 < lensIsoperimetricQuotient 1 K₀ ∧
      lensCheegerQuotient 1 K₀ < 1 ∧
      1 < lensInradiusQuotient 1 K₀ := by
  intro K₀
  obtain ⟨hK₀, hnot_lens, _, hch_lt, _⟩ := cheeger_stability_nonvacuity_witness
  obtain ⟨hiso_ge, hiso_rig⟩ := reverse_isoperimetric_inequality (Or.inl rfl) zero_lt_one hK₀
  obtain ⟨hinr_ge, hinr_rig⟩ := reverse_inradius_quotient_ge_one (by decide) zero_lt_one hK₀
  exact ⟨hK₀, hnot_lens,
    lt_of_le_of_ne hiso_ge fun heq ↦ hnot_lens (hiso_rig.mp heq.symm),
    hch_lt,
    lt_of_le_of_ne hinr_ge fun heq ↦ hnot_lens (hinr_rig.mp heq.symm)⟩

end Papers.arxiv_2410_06096
