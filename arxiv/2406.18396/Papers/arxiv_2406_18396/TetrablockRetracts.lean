module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Ghosh, Włodzimierz Zwonek,
   "Holomorphic retracts in the Lie ball and the tetrablock", arXiv:2406.18396 (v1),
   https://arxiv.org/abs/2406.18396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18396.TetrablockSlices

import PaperLib.Analysis.SeveralComplexVariables.CartanRigidity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Classification of Holomorphic Retracts in the Tetrablock $\mathbb{E}$

This module completes Section 4 (*"Retracts in the tetrablock"*) and Theorem 1.2 (the unlabelled
second main theorem on `main.tex:383–388`) of Gargi Ghosh and Włodzimierz Zwonek,
*"Holomorphic retracts in the Lie ball and the tetrablock"* (`arXiv:2406.18396v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_18396.tetrablock_retract_lift_of_disjoint_royalVariety`:
  any $k$-dimensional holomorphic retract $M \subseteq \mathbb{E}$ disjoint from the royal variety
  $\mathcal{R}$ lifts biholomorphically along $\Lambda$ to a $k$-dimensional holomorphic retract
  $N \subseteq R_{III}(2) \setminus \mathcal{J}(\Lambda)$.
* `Papers.arxiv_2406_18396.tetrablock_two_dim_retract_disjoint_royalVariety`:
  any two-dimensional holomorphic retract $M \subseteq \mathbb{E}$ omitting $\mathcal{R}$ is of the
  form $\Lambda(N)$ for a two-dimensional holomorphic retract
  $N \subseteq R_{III}(2) \setminus \mathcal{J}(\Lambda)$ and is biholomorphic to $\mathbb{D}^2$.
* `Papers.arxiv_2406_18396.eq_royalVariety_of_tangentSpaceAt_zero` and
  `Papers.arxiv_2406_18396.eq_tetrablockSymmetrizedSlice_of_tangentSpaceAt_zero`:
  exact uniqueness of $\mathcal{R}$ and $N_1 = \{(s/2, s/2, p) : (s, p) \in \mathbb{G}_2\}$ among
  two-dimensional holomorphic retracts of $\mathbb{E}$ through $0$ with tangent space
  $\mathbb{C}^2 \times \{0\}$ or $V_1$, respectively (`main.tex:831–835`).
* `Papers.arxiv_2406_18396.tetrablock_two_dim_retract_inter_royalVariety` and
  `Papers.arxiv_2406_18396.tetrablock_two_dim_retract_biholomorphic`:
  **Theorem 4.1 (`\label{theorem:2dimensional-retracts-tetrablock}`, `main.tex:672–676`)** — every
  two-dimensional holomorphic retract of $\mathbb{E}$ is biholomorphic to the bidisc $\mathbb{D}^2$
  or to the symmetrized bidisc $\mathbb{G}_2$.
* `Papers.arxiv_2406_18396.tetrablock_one_dim_retract_eq_geodesic` and
  `Papers.arxiv_2406_18396.tetrablock_retract_classification`:
  **Second Main Theorem (`main.tex:383–388`)** — full classification of all holomorphic retracts of
  $\mathbb{E}$ across dimensions $0, 1, 2, 3$.

## Source correspondence

* `main.tex`: Subsection 1.1 (`lines 383–390`), Subsection 4.2
  (`lines 672–683`), and Subsection 4.4 (`lines 822–841`).

## Formalization Notes

None in this module.
-/

public section

open Filter Function Metric Set Topology
open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2406_18396

/-! ### 1. Lifting Holomorphic Retracts Omitting the Royal Variety (`main.tex:675, 681–683`) -/

section LiftingOmittingRoyalVariety

private lemma fin3_eq_ret {x y : Fin 3 → ℂ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i; fin_cases i <;> assumption

/-- **Lifting $k$-dimensional holomorphic retracts of $\mathbb{E}$ omitting $\mathcal{R}$
(`main.tex:675, 681–683`)**: if $M \subseteq \mathbb{E}$ is a $k$-dimensional holomorphic retract
disjoint from `royalVariety`, then there exists a $k$-dimensional holomorphic retract
$N \subseteq R_{III}(2)$ disjoint from `criticalSet symmMatrixTwoBall tetrablockMap` such that
$\Lambda(N) = M$ and $\Lambda|_N : N \to M$ is biholomorphic. -/
theorem tetrablock_retract_lift_of_disjoint_royalVariety {k : ℕ} {M : Set (Fin 3 → ℂ)}
    (hM : IsHolomorphicRetract tetrablock M) (hM_sub : IsComplexSubmanifold k M)
    (hdisj : Disjoint M royalVariety) :
    ∃ (N : Set (Fin 3 → ℂ)) (i : (Fin 3 → ℂ) → (Fin 3 → ℂ)),
      IsHolomorphicRetract symmMatrixTwoBall N ∧
      IsComplexSubmanifold k N ∧
      Disjoint N (criticalSet symmMatrixTwoBall tetrablockMap) ∧
      tetrablockMap '' N = M ∧
      DifferentiableOn ℂ i tetrablock ∧
      i '' M = N ∧
      (∀ y ∈ M, tetrablockMap (i y) = y) ∧
      Complex.IsBiholomorphicOn tetrablockMap N M ∧
      Complex.IsBiholomorphicOn i M N := by
  have ⟨R, hR, hRM⟩ := hM
  have hM_sc : IsSimplyConnected M :=
    hM.isSimplyConnected_of_starConvex starConvex_tetrablock ⟨0, zero_mem_tetrablock⟩
  obtain ⟨w, hwM⟩ := hM_sub.1.nonempty
  have hw_tet : w ∈ tetrablock := (hRM ▸ hR.image_subset) hwM
  obtain ⟨z₀, hz₀_D, hπz₀⟩ : ∃ z₀ ∈ symmMatrixTwoBall, tetrablockMap z₀ = w := by
    rwa [tetrablock_def] at hw_tet
  have hdisj_crit : Disjoint M (criticalLocus symmMatrixTwoBall tetrablockMap) := by
    rwa [criticalLocus_tetrablockMap]
  obtain ⟨i, hi_diff, hi_maps, hi_w, hπ_i, hR_lift, hR_lift_im, hπ_im, hπ_bihol, hi_bihol⟩ :=
    exists_holomorphicRetraction_lift_of_mem_fiber isProperHolomorphicMultiplicity_tetrablockMap
      hR hRM hM_sc hdisj_crit hwM hz₀_D hπz₀
  let N : Set (Fin 3 → ℂ) := i '' M
  let R_N : (Fin 3 → ℂ) → (Fin 3 → ℂ) := i ∘ R ∘ tetrablockMap
  have hN_ret : IsHolomorphicRetract symmMatrixTwoBall N := ⟨R_N, hR_lift, hR_lift_im⟩
  have hN_disj : Disjoint N (criticalSet symmMatrixTwoBall tetrablockMap) := by
    rw [disjoint_left]
    rintro _ ⟨y, hyM, rfl⟩
    exact (hi_maps hyM).2
  obtain ⟨k', -, hN_sub'⟩ :=
    hN_ret.exists_isComplexSubmanifold isOpen_symmMatrixTwoBall isConnected_symmMatrixTwoBall
  have hz₀_N : z₀ ∈ N := ⟨w, hwM, hi_w⟩
  have hw_im : w ∈ R '' tetrablock := hRM.symm ▸ hwM
  have hz₀_im : z₀ ∈ R_N '' symmMatrixTwoBall := hR_lift_im.symm ▸ hz₀_N
  have hRw : R w = w := hR.image_eq_fixedPointsOn.2.2 hw_im
  let g : (Fin 3 → ℂ) → (Fin 3 → ℂ) := i ∘ R
  have hgw : g w = z₀ := by dsimp [g]; rw [hRw, hi_w]
  have hR_at : DifferentiableAt ℂ R w := hR.1.differentiableAt (isOpen_tetrablock.mem_nhds hw_tet)
  have hi_at : DifferentiableAt ℂ i (R w) := by
    rw [hRw]; exact hi_diff.differentiableAt (isOpen_tetrablock.mem_nhds hw_tet)
  have hg_at : DifferentiableAt ℂ g w := hi_at.comp w hR_at
  have hBA_ev : tetrablockMap ∘ g =ᶠ[𝓝 w] R :=
    Filter.eventually_of_mem (isOpen_tetrablock.mem_nhds hw_tet) fun y hy ↦
      hπ_i (R y) (hRM ▸ mem_image_of_mem R hy)
  have hBA_der : HasFDerivAt (tetrablockMap ∘ g)
      ((fderiv ℂ tetrablockMap z₀).comp (fderiv ℂ g w)) w := by
    have hπ_at : HasFDerivAt tetrablockMap (fderiv ℂ tetrablockMap z₀) (g w) := by
      rw [hgw]; exact differentiable_tetrablockMap.differentiableAt.hasFDerivAt
    exact hπ_at.comp w hg_at.hasFDerivAt
  have hBA : (fderiv ℂ tetrablockMap z₀).comp (fderiv ℂ g w) = fderiv ℂ R w :=
    hBA_der.unique (hR_at.hasFDerivAt.congr_of_eventuallyEq hBA_ev)
  have hAB_der : HasFDerivAt R_N ((fderiv ℂ g w).comp (fderiv ℂ tetrablockMap z₀)) z₀ := by
    change HasFDerivAt (g ∘ tetrablockMap) _ z₀
    have hg_at' : HasFDerivAt g (fderiv ℂ g w) (tetrablockMap z₀) := by
      rw [hπz₀]; exact hg_at.hasFDerivAt
    exact hg_at'.comp z₀ differentiable_tetrablockMap.differentiableAt.hasFDerivAt
  have hRN_at : DifferentiableAt ℂ R_N z₀ :=
    hR_lift.1.differentiableAt (isOpen_symmMatrixTwoBall.mem_nhds hz₀_D)
  have hAB : (fderiv ℂ g w).comp (fderiv ℂ tetrablockMap z₀) = fderiv ℂ R_N z₀ :=
    hAB_der.unique hRN_at.hasFDerivAt
  have htan_M : tangentSpaceAt M w = LinearMap.range (fderiv ℂ R w).toLinearMap := by
    rw [← hRM]; exact hR.tangentSpaceAt_eq_range_fderiv isOpen_tetrablock hw_im
  have htan_N : tangentSpaceAt N z₀ = LinearMap.range (fderiv ℂ R_N z₀).toLinearMap := by
    dsimp [N, R_N]; rw [← hR_lift_im]
    exact hR_lift.tangentSpaceAt_eq_range_fderiv isOpen_symmMatrixTwoBall hz₀_im
  have hidem_M := hR.fderiv_comp_self isOpen_tetrablock hw_im
  have hidem_N := hR_lift.fderiv_comp_self isOpen_symmMatrixTwoBall hz₀_im
  have hA_maps : ∀ v ∈ tangentSpaceAt M w, fderiv ℂ g w v ∈ tangentSpaceAt N z₀ := by
    intro v hv; rw [htan_M] at hv; rcases hv with ⟨u, rfl⟩
    rw [htan_N]; refine ⟨fderiv ℂ g w u, ?_⟩
    have h := DFunLike.congr_fun hBA u
    simp only [ContinuousLinearMap.comp_apply] at h
    have h2 := DFunLike.congr_fun hAB (fderiv ℂ g w u)
    simp only [ContinuousLinearMap.comp_apply, h] at h2
    exact h2.symm
  have hB_maps : ∀ u ∈ tangentSpaceAt N z₀, fderiv ℂ tetrablockMap z₀ u ∈ tangentSpaceAt M w := by
    intro u hu; rw [htan_N] at hu; rcases hu with ⟨x, rfl⟩
    rw [htan_M]; refine ⟨fderiv ℂ tetrablockMap z₀ x, ?_⟩
    have h := DFunLike.congr_fun hAB x
    simp only [ContinuousLinearMap.comp_apply] at h
    have h2 := DFunLike.congr_fun hBA (fderiv ℂ tetrablockMap z₀ x)
    simp only [ContinuousLinearMap.comp_apply, h] at h2
    exact h2.symm
  let e_tan : tangentSpaceAt M w ≃ₗ[ℂ] tangentSpaceAt N z₀ :=
    { toFun := fun v ↦ ⟨fderiv ℂ g w v.1, hA_maps v.1 v.2⟩
      invFun := fun u ↦ ⟨fderiv ℂ tetrablockMap z₀ u.1, hB_maps u.1 u.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun v ↦ Subtype.ext <| by
        have hv_rng : v.1 ∈ LinearMap.range (fderiv ℂ R w).toLinearMap := htan_M ▸ v.2
        rcases hv_rng with ⟨y, hy⟩
        calc fderiv ℂ tetrablockMap z₀ (fderiv ℂ g w v.1)
            = fderiv ℂ R w v.1 := DFunLike.congr_fun hBA v.1
          _ = v.1 := by rw [← hy]; exact DFunLike.congr_fun hidem_M y
      right_inv := fun u ↦ Subtype.ext <| by
        have hu_rng : u.1 ∈ LinearMap.range (fderiv ℂ R_N z₀).toLinearMap := htan_N ▸ u.2
        rcases hu_rng with ⟨x, hx⟩
        calc fderiv ℂ g w (fderiv ℂ tetrablockMap z₀ u.1)
            = fderiv ℂ R_N z₀ u.1 := DFunLike.congr_fun hAB u.1
          _ = u.1 := by rw [← hx]; exact DFunLike.congr_fun hidem_N x }
  have hk_eq : k' = k := by
    rw [← hN_sub'.finrank_tangentSpaceAt hz₀_N, ← hM_sub.finrank_tangentSpaceAt hwM]
    exact e_tan.symm.finrank_eq
  subst hk_eq
  exact ⟨N, i, hN_ret, hN_sub', hN_disj, hπ_im, hi_diff, rfl, hπ_i, hπ_bihol, hi_bihol⟩

/-- **Two-dimensional retracts of $\mathbb{E}$ omitting $\mathcal{R}$ (`main.tex:675, 681–683`)**:
every two-dimensional holomorphic retract $M \subseteq \mathbb{E}$ disjoint from `royalVariety`
equals $\Lambda(N)$ for a two-dimensional holomorphic retract
$N \subseteq R_{III}(2) \setminus \mathcal{J}(\Lambda)$, and $M$ is biholomorphic to the open unit
bidisc `ball (0 : Fin 2 → ℂ) 1`. -/
theorem tetrablock_two_dim_retract_disjoint_royalVariety {M : Set (Fin 3 → ℂ)}
    (hM : IsHolomorphicRetract tetrablock M) (hM_sub : IsComplexSubmanifold 2 M)
    (hdisj : Disjoint M royalVariety) :
    (∃ N : Set (Fin 3 → ℂ),
      IsHolomorphicRetract symmMatrixTwoBall N ∧
      IsComplexSubmanifold 2 N ∧
      Disjoint N (criticalSet symmMatrixTwoBall tetrablockMap) ∧
      tetrablockMap '' N = M ∧
      Complex.IsBiholomorphicOn tetrablockMap N M) ∧
    Complex.IsBiholomorphicEquiv M (ball (0 : Fin 2 → ℂ) 1) := by
  obtain ⟨N, i, hN_ret, hN_sub, hN_disj, hπ_im, -, -, -, hπ_bihol, hi_bihol⟩ :=
    tetrablock_retract_lift_of_disjoint_royalVariety hM hM_sub hdisj
  obtain ⟨-, hN_bidisc⟩ := symmMatrixTwoBall_two_dim_retract_biholomorphic_bidisc hN_ret hN_sub
  exact ⟨⟨N, hN_ret, hN_sub, hN_disj, hπ_im, hπ_bihol⟩,
    hi_bihol.isBiholomorphicEquiv.trans hN_bidisc⟩

end LiftingOmittingRoyalVariety

/-! ### 2. Exact Uniqueness of $\mathcal{R}$ and $N_1$ at the Origin (`main.tex:831–835`) -/

section UniquenessAtOrigin

private lemma hasFDerivAt_tetrablockLeftInv₁_zero (ω : ℂ) :
    HasFDerivAt (tetrablockLeftInv₁ ω)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0 -
        ω • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2) 0 := by
  let L : (Fin 3 → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0 -
      ω • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2
  rw [show tetrablockLeftInv₁ ω = fun x : Fin 3 → ℂ ↦ (x 0 - ω * x 2) * (1 - ω * x 1)⁻¹ by
    ext x; simp [tetrablockLeftInv₁_apply, div_eq_mul_inv]]
  have hn : HasFDerivAt (fun x : Fin 3 → ℂ ↦ x 0 - ω * x 2) L 0 := L.hasFDerivAt
  have hd : HasFDerivAt (fun x : Fin 3 → ℂ ↦ 1 - ω * x 1)
      (-(ω • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1)) 0 := by
    simpa using (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1).hasFDerivAt
      (x := (0 : Fin 3 → ℂ))).const_mul ω).const_sub 1
  have hd_inv := (hasFDerivAt_inv' (by simp : (1 - ω * (0 : Fin 3 → ℂ) 1) ≠ 0)).comp 0 hd
  exact (hn.fun_mul hd_inv).congr_fderiv (by ext v; simp [L])

private lemma hasFDerivAt_tetrablockLeftInv₂_zero (ω : ℂ) :
    HasFDerivAt (tetrablockLeftInv₂ ω)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1 -
        ω • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2) 0 := by
  have heq : tetrablockLeftInv₂ ω = tetrablockLeftInv₁ ω ∘ tetrablockSwapAut :=
    funext fun _ ↦ rfl
  rw [heq]
  have h1 : HasFDerivAt (tetrablockLeftInv₁ ω)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0 -
        ω • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2)
      (tetrablockSwapAut 0) := by
    rw [map_zero]; exact hasFDerivAt_tetrablockLeftInv₁_zero ω
  exact (h1.comp 0 tetrablockSwapAut.hasFDerivAt).congr_fderiv (by ext v; simp)

private lemma eqOn_comp_id_of_hasFDerivAt_one
    {F : (Fin 3 → ℂ) → ℂ} {L : (Fin 3 → ℂ) →L[ℂ] ℂ}
    {f : ℂ → Fin 3 → ℂ} {v : Fin 3 → ℂ}
    (hF_diff : DifferentiableOn ℂ F tetrablock)
    (hF_maps : MapsTo F tetrablock (ball (0 : ℂ) 1))
    (hF0 : F 0 = 0) (hF_der : HasFDerivAt F L 0)
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_maps : MapsTo f (ball (0 : ℂ) 1) tetrablock)
    (hf0 : f 0 = 0) (hf_der : HasDerivAt f v 0) (hLv : L v = 1) :
    EqOn (F ∘ f) id (ball (0 : ℂ) 1) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hconn : IsConnected (ball (0 : ℂ) 1) := ⟨⟨0, h0_mem⟩, (convex_ball 0 1).isPreconnected⟩
  have hcomp_der : HasDerivAt (F ∘ f) 1 0 := by
    have hF_der' : HasFDerivAt F L (f 0) := by rwa [hf0]
    exact (hF_der'.comp_hasDerivAt 0 hf_der).congr_deriv hLv
  have hcomp_fderiv : fderiv ℂ (F ∘ f) 0 = ContinuousLinearMap.id ℂ ℂ := by
    rw [hcomp_der.hasFDerivAt.fderiv]
    ext; simp
  exact Complex.cartan_uniqueness_of_finiteDimensional isBounded_ball hconn isOpen_ball h0_mem
    (hF_diff.comp hf_diff hf_maps) (hF_maps.comp hf_maps) (by simp [hf0, hF0]) hcomp_fderiv

/-- **Uniqueness of the Royal Variety $\mathcal{R}$ at $0$ (`main.tex:831`)**: every
two-dimensional holomorphic retract $M_0$ of `tetrablock` passing through $0$ with
$T_0 M_0 = \mathbb{C}^2 \times \{0\}$ (`tetrablockPlaneSubspace`) equals `royalVariety`. -/
theorem eq_royalVariety_of_tangentSpaceAt_zero {M₀ : Set (Fin 3 → ℂ)}
    (hM₀ : IsHolomorphicRetract tetrablock M₀) (hM₀_sub : IsComplexSubmanifold 2 M₀)
    (h0 : (0 : Fin 3 → ℂ) ∈ M₀) (htan : tangentSpaceAt M₀ 0 = tetrablockPlaneSubspace) :
    M₀ = royalVariety := by
  obtain ⟨R₀, hR₀, hM₀_eq⟩ := hM₀
  obtain ⟨hR_roy, hR_roy_im⟩ := isHolomorphicRetraction_royalVarietyRetraction
  obtain ⟨hleft, hright, -, -, -⟩ :=
    uniqueness_of_retracts_of_eq_tangentSpaceAt_of_isBounded isOpen_tetrablock
      isConnected_tetrablock isBounded_tetrablock hR₀ hM₀_eq hR_roy hR_roy_im
      hM₀_sub isComplexSubmanifold_royalVariety h0 zero_mem_royalVariety
      (htan.trans tangentSpaceAt_royalVariety_zero.symm)
  have hfix_roy : ∀ x ∈ royalVariety, R₀ x = x := by
    intro x hx
    obtain ⟨ha, hb, hx2⟩ := mem_royalVariety_iff.mp hx
    let a := x 0
    let b₀ := x 1
    have hx_eq : x = ![a, b₀, a * b₀] := fin3_eq_ret rfl rfl hx2
    let γ : ℂ → Fin 3 → ℂ := fun b ↦ ![a, b, a * b]
    have hγ_diff : Differentiable ℂ γ :=
      differentiable_pi.mpr fun i ↦ by
        fin_cases i
        · exact differentiable_const a
        · exact differentiable_id
        · exact (differentiable_const a).mul differentiable_id
    have hγ_roy : ∀ b ∈ ball (0 : ℂ) 1, γ b ∈ royalVariety := fun b hb_mem ↦
      mem_royalVariety_iff.mpr ⟨ha, mem_ball_zero_iff.mp hb_mem, rfl⟩
    let g : ℂ → ℂ := fun b ↦ a * b - (R₀ (γ b)) 2
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
      have hRγ : DifferentiableOn ℂ (R₀ ∘ γ) (ball (0 : ℂ) 1) :=
        hR₀.1.comp hγ_diff.differentiableOn
          (fun b hb_mem ↦ royalVariety_subset_tetrablock (hγ_roy b hb_mem))
      exact ((differentiable_const a).mul differentiable_id).differentiableOn.sub
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ)
          2).differentiable.comp_differentiableOn hRγ)
    have hg_bound : ∀ b ∈ ball (0 : ℂ) 1, ‖g b‖ ≤ 1 - ‖b‖ ^ 2 := fun b hb_mem ↦ by
      have hroy_eq : royalVarietyRetraction (R₀ (γ b)) = γ b := hleft (hγ_roy b hb_mem)
      have h0_eq : (R₀ (γ b)) 0 = a := congrFun hroy_eq 0
      have h1_eq : (R₀ (γ b)) 1 = b := congrFun hroy_eq 1
      have htet : R₀ (γ b) ∈ tetrablock :=
        hR₀.2.1 (royalVariety_subset_tetrablock (hγ_roy b hb_mem))
      have hineq := mem_tetrablock_iff_snd.mp htet
      rw [h0_eq, h1_eq] at hineq
      have hnn : 0 ≤ ‖a - conj b * (R₀ (γ b)) 2‖ := norm_nonneg _
      dsimp [g]
      linarith
    have hgb₀ : g b₀ = 0 := by
      by_contra hne
      have hg_pos : 0 < ‖g b₀‖ := norm_pos_iff.mpr hne
      let δ : ℝ := min ((1 - ‖b₀‖) / 2) (‖g b₀‖ / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_le1 : δ ≤ (1 - ‖b₀‖) / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ ‖g b₀‖ / 2 := min_le_right _ _
      let r : ℝ := 1 - δ
      have hb₀_lt_r : ‖b₀‖ < r := by dsimp [r]; linarith [norm_nonneg b₀]
      have hr_pos : 0 < r := (norm_nonneg b₀).trans_lt hb₀_lt_r
      have hr_lt_one : r < 1 := by dsimp [r]; linarith
      have hcl_sub : closure (ball (0 : ℂ) r) ⊆ ball (0 : ℂ) 1 := by
        rw [closure_ball (0 : ℂ) hr_pos.ne']
        exact closedBall_subset_ball hr_lt_one
      have hg_dc : DiffContOnCl ℂ g (ball (0 : ℂ) r) :=
        ⟨hg_diff.mono (ball_subset_ball hr_lt_one.le), hg_diff.continuousOn.mono hcl_sub⟩
      have hfront : ∀ z ∈ frontier (ball (0 : ℂ) r), ‖g z‖ ≤ 1 - r ^ 2 := fun z hz ↦ by
        rw [frontier_ball (0 : ℂ) hr_pos.ne', mem_sphere_zero_iff_norm] at hz
        have hz_mem : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz]; exact hr_lt_one
        simpa [hz] using hg_bound z hz_mem
      have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg_dc hfront
        (subset_closure (mem_ball_zero_iff.mpr hb₀_lt_r))
      have hsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      have hr_alg : 1 - r ^ 2 = 2 * δ - δ ^ 2 := by dsimp [r]; ring
      linarith
    have hroy_b₀ : royalVarietyRetraction (R₀ x) = x := hleft hx
    have h0_x : (R₀ x) 0 = a := congrFun hroy_b₀ 0
    have h1_x : (R₀ x) 1 = b₀ := congrFun hroy_b₀ 1
    have h2_x : (R₀ x) 2 = a * b₀ := by
      have h : a * b₀ = (R₀ (γ b₀)) 2 := sub_eq_zero.mp hgb₀
      dsimp [γ] at h
      rw [← hx_eq] at h
      exact h.symm
    exact fin3_eq_ret h0_x h1_x (h2_x.trans hx2.symm)
  refine Subset.antisymm (fun y hy ↦ ?_) (fun x hx ↦ ?_)
  · have hy_tet : y ∈ tetrablock := (hM₀_eq ▸ hR₀.image_subset) hy
    have hsy_roy : royalVarietyRetraction y ∈ royalVariety :=
      hR_roy_im ▸ mem_image_of_mem royalVarietyRetraction hy_tet
    have hy_eq : R₀ (royalVarietyRetraction y) = y := hright hy
    rw [hfix_roy _ hsy_roy] at hy_eq
    exact hy_eq ▸ hsy_roy
  · rw [← hM₀_eq]
    exact ⟨x, royalVariety_subset_tetrablock hx, hfix_roy x hx⟩

/-- **Uniqueness of the Symmetrized-Bidisc Slice $N_1$ at $0$ (`main.tex:834–835`)**: every
two-dimensional holomorphic retract $M_0$ of `tetrablock` passing through $0$ with
$T_0 M_0 = V_1$ (`tetrablockSlopeSubspace 1`) equals `tetrablockSymmetrizedSlice`. -/
theorem eq_tetrablockSymmetrizedSlice_of_tangentSpaceAt_zero {M₀ : Set (Fin 3 → ℂ)}
    (hM₀ : IsHolomorphicRetract tetrablock M₀) (hM₀_sub : IsComplexSubmanifold 2 M₀)
    (h0 : (0 : Fin 3 → ℂ) ∈ M₀) (htan : tangentSpaceAt M₀ 0 = tetrablockSlopeSubspace 1) :
    M₀ = tetrablockSymmetrizedSlice := by
  obtain ⟨R₀, hR₀, hM₀_eq⟩ := hM₀
  obtain ⟨hR_sym, hR_sym_im⟩ := isHolomorphicRetraction_symmetrizedSliceRetraction
  obtain ⟨hleft, hright, -, -, -⟩ :=
    uniqueness_of_retracts_of_eq_tangentSpaceAt_of_isBounded isOpen_tetrablock
      isConnected_tetrablock isBounded_tetrablock hR₀ hM₀_eq hR_sym hR_sym_im
      hM₀_sub isComplexSubmanifold_tetrablockSymmetrizedSlice h0
      zero_mem_tetrablockSymmetrizedSlice
      (htan.trans tangentSpaceAt_tetrablockSymmetrizedSlice_zero.symm)
  have h0_im : (0 : Fin 3 → ℂ) ∈ R₀ '' tetrablock := hM₀_eq.symm ▸ h0
  have hR₀_0 : R₀ 0 = 0 := hR₀.image_eq_fixedPointsOn.2.2 h0_im
  have hR₀_at0 : HasFDerivAt R₀ (fderiv ℂ R₀ 0) 0 :=
    (hR₀.1.differentiableAt (isOpen_tetrablock.mem_nhds zero_mem_tetrablock)).hasFDerivAt
  have hidem0 := hR₀.fderiv_comp_self isOpen_tetrablock h0_im
  have hrng0 : tangentSpaceAt M₀ 0 = LinearMap.range (fderiv ℂ R₀ 0).toLinearMap := by
    rw [← hM₀_eq]; exact hR₀.tangentSpaceAt_eq_range_fderiv isOpen_tetrablock h0_im
  have hfderiv_fix : ∀ v ∈ tetrablockSlopeSubspace 1, fderiv ℂ R₀ 0 v = v := fun v hv ↦ by
    rw [← htan, hrng0] at hv
    rcases hv with ⟨u, rfl⟩
    exact DFunLike.congr_fun hidem0 u
  obtain ⟨hg₁_disc, -, hg₁_0, hg₁_der⟩ :=
    awyBaseGeodesic_spec (β := 1) (r₁ := 1 / 2) (r₂ := 1 / 2) norm_one.le
      (by norm_num) (by norm_num) (by norm_num)
  have hg₁_at0 : HasDerivAt (awyBaseGeodesic 1 (1 / 2) (1 / 2))
      ![(1 / 2 : ℂ), (1 / 2 : ℂ), -(1 / 2 : ℂ)] 0 := by
    have hd := (hg₁_disc.1.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    rw [hg₁_der] at hd
    exact hd.congr_deriv (fin3_eq_ret (by norm_num) (by norm_num) (by norm_num))
  let ι : (Fin 2 → ℂ) → (Fin 3 → ℂ) := fun sp ↦ ![sp 0 / 2, sp 0 / 2, sp 1]
  let P : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun u ↦
    ![u 0 * (u 1 / (1 - u 1 / 2)), (u 0) ^ 2 * ((-(u 1 / 2) + (u 1) ^ 2) / (1 - u 1 / 2))]
  let G : (Fin 2 → ℂ) → (Fin 3 → ℂ) := ι ∘ P
  have hunit_eq : ∀ {a ζ : ℂ}, ‖a‖ = 1 → ζ ∈ ball (0 : ℂ) 1 →
      (R₀ (G ![a, ζ])) 0 = (R₀ (G ![a, ζ])) 1 := by
    intro a ζ ha hζ
    have ha_ne : a ≠ 0 := norm_pos_iff.mp (ha ▸ zero_lt_one)
    have hconj_norm : ‖conj a‖ = 1 := by simp [ha]
    have hconj_mul : conj a * a = 1 := by
      rw [Complex.conj_mul', ha]; norm_num
    let S := tetrablockScaleAut ha_ne ha_ne
    let g_a : ℂ → Fin 3 → ℂ := S ∘ awyBaseGeodesic 1 (1 / 2) (1 / 2)
    have hg_a_eq : ∀ ξ, g_a ξ = G ![a, ξ] := fun ξ ↦ by
      dsimp [g_a, S, G, ι, P]
      rw [awyBaseGeodesic_def]
      exact fin3_eq_ret (by simp; ring) (by simp; ring) (by simp; ring)
    have hg_a_diff : DifferentiableOn ℂ g_a (ball (0 : ℂ) 1) :=
      S.differentiable.differentiableOn.comp hg₁_disc.1 (mapsTo_univ _ _)
    have hg_a_maps : MapsTo g_a (ball (0 : ℂ) 1) tetrablock := fun ξ hξ ↦
      (tetrablockScaleAut_mem_tetrablock_iff ha ha).mpr (hg₁_disc.2 hξ)
    have hg_a_0 : g_a 0 = 0 := by dsimp [g_a]; rw [hg₁_0, map_zero]
    let v_a : Fin 3 → ℂ := ![a / 2, a / 2, -(a ^ 2) / 2]
    have hg_a_der : HasDerivAt g_a v_a 0 :=
      (S.hasFDerivAt.comp_hasDerivAt 0 hg₁_at0).congr_deriv
        (fin3_eq_ret (by simp [S, v_a]; ring) (by simp [S, v_a]; ring) (by simp [S, v_a]; ring))
    have hv_a_mem : v_a ∈ tetrablockSlopeSubspace 1 := by
      rw [mem_tetrablockSlopeSubspace_iff]; simp [v_a]
    let f_a : ℂ → Fin 3 → ℂ := R₀ ∘ g_a
    have hf_a_diff : DifferentiableOn ℂ f_a (ball (0 : ℂ) 1) := hR₀.1.comp hg_a_diff hg_a_maps
    have hf_a_maps : MapsTo f_a (ball (0 : ℂ) 1) tetrablock := hR₀.2.1.comp hg_a_maps
    have hf_a_0 : f_a 0 = 0 := by dsimp [f_a]; rw [hg_a_0, hR₀_0]
    have hf_a_der : HasDerivAt f_a v_a 0 := by
      have hR_at' : HasFDerivAt R₀ (fderiv ℂ R₀ 0) (g_a 0) := by rwa [hg_a_0]
      exact (hR_at'.comp_hasDerivAt 0 hg_a_der).congr_deriv (hfderiv_fix v_a hv_a_mem)
    let F₁ : (Fin 3 → ℂ) → ℂ := fun x ↦ conj a * tetrablockLeftInv₁ (conj a) x
    let F₂ : (Fin 3 → ℂ) → ℂ := fun x ↦ conj a * tetrablockLeftInv₂ (conj a) x
    have hF₁_diff : DifferentiableOn ℂ F₁ tetrablock :=
      ((differentiableOn_tetrablockLeftInv₁_ball hconj_norm.le).mono
        tetrablock_subset_ball).const_mul (conj a)
    have hF₂_diff : DifferentiableOn ℂ F₂ tetrablock :=
      ((differentiableOn_tetrablockLeftInv₂_ball hconj_norm.le).mono
        tetrablock_subset_ball).const_mul (conj a)
    have hF₁_maps : MapsTo F₁ tetrablock (ball (0 : ℂ) 1) := fun x hx ↦ by
      rw [mem_ball_zero_iff, norm_mul, hconj_norm, one_mul]
      exact (mem_tetrablock_iff_forall_unitCircle.mp hx).2 (conj a) hconj_norm
    have hF₂_maps : MapsTo F₂ tetrablock (ball (0 : ℂ) 1) := fun x hx ↦ by
      rw [mem_ball_zero_iff, norm_mul, hconj_norm, one_mul]
      exact (mem_tetrablock_iff_forall_closedUnitDisc_fst.mp hx).2 (conj a) hconj_norm.le
    have hF₁_der := (hasFDerivAt_tetrablockLeftInv₁_zero (conj a)).const_mul (conj a)
    have hF₂_der := (hasFDerivAt_tetrablockLeftInv₂_zero (conj a)).const_mul (conj a)
    have hL₁_v : ((conj a • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0 -
        conj a • ContinuousLinearMap.proj 2)) : (Fin 3 → ℂ) →L[ℂ] ℂ) v_a = 1 := by
      simp only [smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, v_a,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      linear_combination (2 + conj a * a) / 2 * hconj_mul
    have hL₂_v : ((conj a • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1 -
        conj a • ContinuousLinearMap.proj 2)) : (Fin 3 → ℂ) →L[ℂ] ℂ) v_a = 1 := by
      simp only [smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, v_a,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      linear_combination (2 + conj a * a) / 2 * hconj_mul
    have hid₁ := eqOn_comp_id_of_hasFDerivAt_one hF₁_diff hF₁_maps
      (by simp [F₁]) hF₁_der hf_a_diff hf_a_maps hf_a_0 hf_a_der hL₁_v hζ
    have hid₂ := eqOn_comp_id_of_hasFDerivAt_one hF₂_diff hF₂_maps
      (by simp [F₂]) hF₂_der hf_a_diff hf_a_maps hf_a_0 hf_a_der hL₂_v hζ
    obtain ⟨hf0_lt, hf1_lt, -⟩ := norm_lt_one_of_mem_tetrablock (hf_a_maps hζ)
    have hd₁_ne : 1 - conj a * f_a ζ 1 ≠ 0 := fun h0_d ↦ by
      have h1 : ‖conj a * f_a ζ 1‖ = 1 := by rw [← sub_eq_zero.mp h0_d, norm_one]
      rw [norm_mul, hconj_norm, one_mul] at h1; linarith
    have hd₂_ne : 1 - conj a * f_a ζ 0 ≠ 0 := fun h0_d ↦ by
      have h1 : ‖conj a * f_a ζ 0‖ = 1 := by rw [← sub_eq_zero.mp h0_d, norm_one]
      rw [norm_mul, hconj_norm, one_mul] at h1; linarith
    change conj a * ((f_a ζ 0 - conj a * f_a ζ 2) / (1 - conj a * f_a ζ 1)) = ζ at hid₁
    change conj a * ((f_a ζ 1 - conj a * f_a ζ 2) / (1 - conj a * f_a ζ 0)) = ζ at hid₂
    have heq₁ : f_a ζ 0 - conj a * f_a ζ 2 = a * ζ - ζ * f_a ζ 1 := by
      have hm := congrArg (a * ·) hid₁
      have hlhs : a * (conj a * ((f_a ζ 0 - conj a * f_a ζ 2) / (1 - conj a * f_a ζ 1))) =
          (f_a ζ 0 - conj a * f_a ζ 2) / (1 - conj a * f_a ζ 1) := by
        linear_combination ((f_a ζ 0 - conj a * f_a ζ 2) / (1 - conj a * f_a ζ 1)) * hconj_mul
      rw [hlhs, div_eq_iff hd₁_ne] at hm
      linear_combination hm - ζ * f_a ζ 1 * hconj_mul
    have heq₂ : f_a ζ 1 - conj a * f_a ζ 2 = a * ζ - ζ * f_a ζ 0 := by
      have hm := congrArg (a * ·) hid₂
      have hlhs : a * (conj a * ((f_a ζ 1 - conj a * f_a ζ 2) / (1 - conj a * f_a ζ 0))) =
          (f_a ζ 1 - conj a * f_a ζ 2) / (1 - conj a * f_a ζ 0) := by
        linear_combination ((f_a ζ 1 - conj a * f_a ζ 2) / (1 - conj a * f_a ζ 0)) * hconj_mul
      rw [hlhs, div_eq_iff hd₂_ne] at hm
      linear_combination hm - ζ * f_a ζ 0 * hconj_mul
    have hprod : (1 - ζ) * (f_a ζ 0 - f_a ζ 1) = 0 := by linear_combination heq₁ - heq₂
    have h1ζ_ne : 1 - ζ ≠ 0 := fun h0_z ↦ by
      have h1 : ‖ζ‖ = 1 := by rw [← sub_eq_zero.mp h0_z, norm_one]
      linarith [mem_ball_zero_iff.mp hζ]
    have hdiff_zero := (mul_eq_zero.mp hprod).resolve_left h1ζ_ne
    dsimp [f_a] at hdiff_zero
    rw [hg_a_eq ζ] at hdiff_zero
    exact sub_eq_zero.mp hdiff_zero
  let u₀ : Fin 2 → ℂ := ![(1 : ℂ), (1 / 2 : ℂ)]
  have hden_u : ∀ u ∈ ball u₀ 1, 1 - u 1 / 2 ≠ 0 := fun u hu h0_d ↦ by
    have hu1_eq : u 1 = 2 := by linear_combination -2 * h0_d
    have hlt : ‖u 1 - 1 / 2‖ < 1 :=
      (norm_le_pi_norm (u - u₀) 1).trans_lt (mem_ball_iff_norm.mp hu)
    rw [hu1_eq] at hlt; norm_num at hlt
  have hP_diff : DifferentiableOn ℂ P (ball u₀ 1) := fun u hu ↦ by
    have hd_ne : 1 - u 1 * (2 : ℂ)⁻¹ ≠ 0 := by simpa [div_eq_mul_inv] using hden_u u hu
    have hv_half : DifferentiableAt ℂ (fun v : Fin 2 → ℂ ↦ v 1 * (2 : ℂ)⁻¹) u :=
      (differentiableAt_apply 1 u).mul_const (2 : ℂ)⁻¹
    have hd_at : DifferentiableAt ℂ (fun v : Fin 2 → ℂ ↦ 1 - v 1 * (2 : ℂ)⁻¹) u :=
      (differentiableAt_const 1).sub hv_half
    have hd_inv : DifferentiableAt ℂ (fun v : Fin 2 → ℂ ↦ (1 - v 1 * (2 : ℂ)⁻¹)⁻¹) u :=
      (hasFDerivAt_inv' hd_ne).differentiableAt.comp u hd_at
    refine (differentiableAt_pi.mpr fun i ↦ ?_).differentiableWithinAt
    fin_cases i
    · dsimp [P]; simp_rw [div_eq_mul_inv]
      exact (differentiableAt_apply 0 u).mul ((differentiableAt_apply 1 u).mul hd_inv)
    · dsimp [P]; simp_rw [div_eq_mul_inv]
      exact ((differentiableAt_apply 0 u).pow 2).mul
        ((hv_half.neg.add ((differentiableAt_apply 1 u).pow 2)).mul hd_inv)
  have hι_diff : Differentiable ℂ ι :=
    differentiable_pi.mpr fun i ↦ by
      fin_cases i
      · dsimp [ι]; simp_rw [div_eq_mul_inv]; exact (differentiable_apply 0).mul_const (2 : ℂ)⁻¹
      · dsimp [ι]; simp_rw [div_eq_mul_inv]; exact (differentiable_apply 0).mul_const (2 : ℂ)⁻¹
      · exact differentiable_apply 1
  have hG_u₀_tet : G u₀ ∈ tetrablock := by
    have h12 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have heq : G u₀ = awyBaseGeodesic 1 (1 / 2) (1 / 2) (1 / 2) := by
      dsimp [G, ι, P, u₀]; rw [awyBaseGeodesic_def]
      exact fin3_eq_ret (by norm_num) (by norm_num) (by norm_num)
    rw [heq]; exact hg₁_disc.2 h12
  have hG_cont_u₀ : ContinuousAt G u₀ :=
    hι_diff.continuous.continuousAt.comp
      (hP_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hball_tet⟩ :=
    Metric.mem_nhds_iff.mp (hG_cont_u₀.preimage_mem_nhds (isOpen_tetrablock.mem_nhds hG_u₀_tet))
  let δ : ℝ := min δ₀ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hδ_le_tet : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  have hG_maps_δ : MapsTo G (ball u₀ δ) tetrablock :=
    fun u hu ↦ hball_tet (ball_subset_ball hδ_le_tet hu)
  have hP_an : AnalyticOnNhd ℂ P (ball u₀ 1) :=
    hP_diff.analyticOnNhd_of_finiteDimensional isOpen_ball
  have hvanish_δ : ∀ u ∈ ball u₀ δ, (R₀ (G u)) 0 - (R₀ (G u)) 1 = 0 := by
    intro u hu
    have hu_norm : ‖u - u₀‖ < δ := mem_ball_iff_norm.mp hu
    have hu0_mem : u 0 ∈ ball (1 : ℂ) δ :=
      mem_ball_iff_norm.mpr ((norm_le_pi_norm (u - u₀) 0).trans_lt hu_norm)
    have hu1_mem : u 1 ∈ ball (1 / 2 : ℂ) δ :=
      mem_ball_iff_norm.mpr ((norm_le_pi_norm (u - u₀) 1).trans_lt hu_norm)
    let ζ := u 1
    have hζ_unit : ζ ∈ ball (0 : ℂ) 1 := by
      have hlt : ‖ζ - 1 / 2‖ < 1 / 4 := (mem_ball_iff_norm.mp hu1_mem).trans_le hδ_le_q
      have hle := norm_sub_norm_le ζ (1 / 2 : ℂ)
      rw [mem_ball_zero_iff]; norm_num at hle; linarith
    have hpair_mem : ∀ a ∈ ball (1 : ℂ) δ, (![a, ζ] : Fin 2 → ℂ) ∈ ball u₀ δ := fun a ha ↦ by
      rw [mem_ball_iff_norm, pi_norm_lt_iff hδ_pos]
      intro i; fin_cases i
      · exact mem_ball_iff_norm.mp ha
      · exact mem_ball_iff_norm.mp hu1_mem
    let φ : ℂ → ℂ := fun a ↦ (R₀ (G ![a, ζ])) 0 - (R₀ (G ![a, ζ])) 1
    have hφ_diff : DifferentiableOn ℂ φ (ball (1 : ℂ) δ) := by
      have hins : Differentiable ℂ (fun a : ℂ ↦ (![a, ζ] : Fin 2 → ℂ)) :=
        differentiable_pi.mpr fun i ↦ by
          fin_cases i <;> [exact differentiable_id; exact differentiable_const ζ]
      have hG_slice : DifferentiableOn ℂ (fun a ↦ G ![a, ζ]) (ball (1 : ℂ) δ) :=
        hι_diff.differentiableOn.comp
          (hP_diff.comp hins.differentiableOn fun a ha ↦
            ball_subset_ball (hδ_le_q.trans (by norm_num)) (hpair_mem a ha))
          (mapsTo_univ _ _)
      have hRG : DifferentiableOn ℂ (fun a ↦ R₀ (G ![a, ζ])) (ball (1 : ℂ) δ) :=
        hR₀.1.comp hG_slice fun a ha ↦ hG_maps_δ (hpair_mem a ha)
      exact ((differentiable_apply 0).comp_differentiableOn hRG).sub
        ((differentiable_apply 1).comp_differentiableOn hRG)
    have hφ_an : AnalyticOnNhd ℂ φ (ball (1 : ℂ) δ) :=
      hφ_diff.analyticOnNhd_of_finiteDimensional isOpen_ball
    let θ : ℕ → ℝ := fun n ↦ Real.pi / 2 * (1 / ((n : ℝ) + 1))
    let a_seq : ℕ → ℂ := fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I)
    have ha_tendsto : Tendsto a_seq atTop (𝓝 (1 : ℂ)) := by
      have hcont : Continuous (fun t : ℝ ↦ Complex.exp (((Real.pi / 2 * t : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const)
      simpa [a_seq, θ, Function.comp_def] using
        (hcont.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ha_ne_one : ∀ n : ℕ, a_seq n ≠ 1 := fun n h1 ↦ by
      have him := congrArg Complex.im h1
      dsimp [a_seq] at him
      rw [Complex.exp_ofReal_mul_I_im] at him
      have h1_le : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1_le (by positivity)
      have hθ_pos : 0 < θ n :=
        mul_pos (div_pos Real.pi_pos zero_lt_two) (by positivity)
      have hθ_lt : θ n < Real.pi := by dsimp [θ]; nlinarith [Real.pi_pos]
      linarith [Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt]
    have ha_nhds : Tendsto a_seq atTop (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha_tendsto, Eventually.of_forall ha_ne_one⟩
    have hev_zero : ∀ᶠ n in atTop, φ (a_seq n) = 0 := by
      refine Eventually.of_forall fun n ↦ ?_
      have hnorm : ‖a_seq n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      exact sub_eq_zero.mpr (hunit_eq hnorm hζ_unit)
    have hfreq : ∃ᶠ a in 𝓝[≠] (1 : ℂ), φ a = 0 := ha_nhds.frequently hev_zero.frequently
    have hφ_zero := hφ_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (1 : ℂ) δ).isPreconnected (mem_ball_self hδ_pos) hfreq hu0_mem
    have hu_pair : (![u 0, ζ] : Fin 2 → ℂ) = u := by ext i; fin_cases i <;> rfl
    simpa [φ, hu_pair] using hφ_zero
  let q₀ : ℂ → ℂ := fun z ↦ z / (1 - z / 2)
  let q₁ : ℂ → ℂ := fun z ↦ (-(z / 2) + z ^ 2) / (1 - z / 2)
  have hq₀_at : DifferentiableAt ℂ q₀ (1 / 2) :=
    differentiableAt_id.fun_div
      ((differentiableAt_const 1).sub (differentiableAt_id.div_const (2 : ℂ))) (by norm_num)
  let c₀ : ℂ := deriv q₀ (1 / 2)
  have hq₁_der : HasDerivAt q₁ (2 / 3 : ℂ) (1 / 2) := by
    have hn : HasDerivAt (fun z : ℂ ↦ -(z / 2) + z ^ 2) (1 / 2 : ℂ) (1 / 2) :=
      (((hasDerivAt_id (1 / 2 : ℂ)).div_const (2 : ℂ)).neg.fun_add
        ((hasDerivAt_id (1 / 2 : ℂ)).pow 2)).congr_deriv (by norm_num)
    have hd : HasDerivAt (fun z : ℂ ↦ 1 - z / 2) (-1 / 2 : ℂ) (1 / 2) :=
      (((hasDerivAt_id (1 / 2 : ℂ)).div_const (2 : ℂ)).const_sub 1).congr_deriv (by norm_num)
    exact (hn.fun_div hd (by norm_num)).congr_deriv (by norm_num)
  let L_P : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v ↦ ![(2 / 3 : ℂ) * v 0 + c₀ * v 1, (2 / 3 : ℂ) * v 1]
        invFun := fun w ↦ ![(3 / 2 : ℂ) * w 0 - (9 / 4 : ℂ) * c₀ * w 1, (3 / 2 : ℂ) * w 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> [(simp; ring); (simp; ring)]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> [(simp; ring); (simp; ring)]
        left_inv := fun v ↦ by ext i; fin_cases i <;> [(simp; ring); (simp; ring)]
        right_inv := fun w ↦ by ext i; fin_cases i <;> [(simp; ring); (simp; ring)] }
  have hP_der : HasFDerivAt P (L_P : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) u₀ := by
    let π₀ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
    let π₁ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1
    have h0 : HasFDerivAt (fun u : Fin 2 → ℂ ↦ u 0 * q₀ (u 1))
        ((2 / 3 : ℂ) • π₀ + c₀ • π₁) u₀ := by
      have hq₀_f := hq₀_at.hasDerivAt.hasFDerivAt.comp u₀ π₁.hasFDerivAt
      refine (π₀.hasFDerivAt.fun_mul hq₀_f).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [π₀, π₁, u₀, c₀]; ring
    have h1 : HasFDerivAt (fun u : Fin 2 → ℂ ↦ (u 0) ^ 2 * q₁ (u 1)) ((2 / 3 : ℂ) • π₁) u₀ := by
      have hq₁_f := hq₁_der.hasFDerivAt.comp u₀ π₁.hasFDerivAt
      have hu0_sq : HasFDerivAt (fun u : Fin 2 → ℂ ↦ (u 0) ^ 2) ((2 : ℂ) • π₀) u₀ := by
        have hp := (π₀.hasFDerivAt (x := u₀)).fun_mul (π₀.hasFDerivAt (x := u₀))
        simpa [sq, π₀, u₀, two_smul] using hp
      refine (hu0_sq.fun_mul hq₁_f).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [π₀, π₁, u₀]; ring
    have hpi : HasFDerivAt (fun u i ↦ P u i)
        (ContinuousLinearMap.pi ![(2 / 3 : ℂ) • π₀ + c₀ • π₁, (2 / 3 : ℂ) • π₁]) u₀ := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · dsimp [P, q₀]; exact h0
      · dsimp [P, q₁]; exact h1
    exact hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      ext i; fin_cases i <;> simp [L_P, π₀, π₁])
  obtain ⟨Θ, hΘ_coe, hu₀_Θ, hΘ_sub, -, -⟩ :=
    (hP_an u₀ (mem_ball_self zero_lt_one)).exists_openPartialHomeomorph hP_der.fderiv
      (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
  have hP_u₀ : P u₀ = ![(2 / 3 : ℂ), 0] := by
    dsimp [P, u₀]; ext i; fin_cases i <;> norm_num
  have htarget_mem : ![(2 / 3 : ℂ), 0] ∈ Θ.target := by
    rw [← hP_u₀, ← hΘ_coe]; exact Θ.map_source hu₀_Θ
  let σ : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z ↦ ![z 0 + z 1, z 0 * z 1]
  have hσ_diff : Differentiable ℂ σ :=
    differentiable_pi.mpr fun i ↦ by
      fin_cases i
      · exact (differentiable_apply 0).add (differentiable_apply 1)
      · exact (differentiable_apply 0).mul (differentiable_apply 1)
  have hισ_maps : MapsTo (ι ∘ σ) (ball (0 : Fin 2 → ℂ) 1) tetrablock := fun z hz ↦ by
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h0_lt : ‖z 0‖ < 1 := (norm_le_pi_norm z 0).trans_lt hz_lt
    have h1_lt : ‖z 1‖ < 1 := (norm_le_pi_norm z 1).trans_lt hz_lt
    refine tetrablockSymmetrizedSlice_subset_tetrablock ⟨(z 0 + z 1, z 0 * z 1), ?_, rfl⟩
    exact ⟨(z 0, z 1), ⟨mem_ball_zero_iff.mpr h0_lt, mem_ball_zero_iff.mpr h1_lt⟩, rfl⟩
  let H : (Fin 2 → ℂ) → ℂ := fun z ↦ (R₀ ((ι ∘ σ) z)) 0 - (R₀ ((ι ∘ σ) z)) 1
  have hH_diff : DifferentiableOn ℂ H (ball (0 : Fin 2 → ℂ) 1) := by
    have hRισ : DifferentiableOn ℂ (R₀ ∘ ι ∘ σ) (ball (0 : Fin 2 → ℂ) 1) :=
      hR₀.1.comp (hι_diff.comp hσ_diff).differentiableOn hισ_maps
    exact ((differentiable_apply 0).comp_differentiableOn hRισ).sub
      ((differentiable_apply 1).comp_differentiableOn hRισ)
  have hH_an : AnalyticOnNhd ℂ H (ball (0 : Fin 2 → ℂ) 1) :=
    hH_diff.analyticOnNhd_of_finiteDimensional isOpen_ball
  let z_star : Fin 2 → ℂ := ![(2 / 3 : ℂ), 0]
  have hz_star_ball : z_star ∈ ball (0 : Fin 2 → ℂ) 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro i; fin_cases i <;> norm_num [z_star]
  have hσ_zstar : σ z_star = ![(2 / 3 : ℂ), 0] := by
    dsimp [σ, z_star]; ext i; fin_cases i <;> norm_num
  have hH_ev : H =ᶠ[𝓝 z_star] 0 := by
    filter_upwards [hσ_diff.continuous.continuousAt.preimage_mem_nhds
      (Θ.open_target.mem_nhds (hσ_zstar.symm ▸ htarget_mem))] with z hz
    have hmem_im : σ z ∈ Θ '' Θ.source := Θ.image_source_eq_target.symm ▸ hz
    rcases hmem_im with ⟨u, hu_src, hu_eq⟩
    rw [hΘ_coe] at hu_eq
    have hG_eq : (ι ∘ σ) z = G u := by dsimp [G]; rw [← hu_eq]
    change (R₀ ((ι ∘ σ) z)) 0 - (R₀ ((ι ∘ σ) z)) 1 = 0
    rw [hG_eq]
    exact hvanish_δ u (hΘ_sub hu_src)
  have hH_zero : EqOn H 0 (ball (0 : Fin 2 → ℂ) 1) :=
    hH_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : Fin 2 → ℂ) 1).isPreconnected hz_star_ball hH_ev
  have hfix_sym : ∀ x ∈ tetrablockSymmetrizedSlice, R₀ x = x := by
    intro x hx
    rcases hx with ⟨⟨s, p⟩, ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, hsp_eq⟩, rfl⟩
    rw [Complex.symmetrizationMap_apply] at hsp_eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsp_eq
    let z : Fin 2 → ℂ := ![z₁, z₂]
    have hz_ball : z ∈ ball (0 : Fin 2 → ℂ) 1 := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
      intro i; fin_cases i <;> [exact mem_ball_zero_iff.mp hz₁; exact mem_ball_zero_iff.mp hz₂]
    have hx_ισ : (![(z₁ + z₂) / 2, (z₁ + z₂) / 2, z₁ * z₂] : Fin 3 → ℂ) = (ι ∘ σ) z := rfl
    have h01_eq : (R₀ ((ι ∘ σ) z)) 0 = (R₀ ((ι ∘ σ) z)) 1 :=
      sub_eq_zero.mp (hH_zero hz_ball)
    have hsym_eq : symmetrizedSliceRetraction (R₀ ((ι ∘ σ) z)) = (ι ∘ σ) z :=
      hleft ⟨(z₁ + z₂, z₁ * z₂), ⟨(z₁, z₂), ⟨hz₁, hz₂⟩, rfl⟩, rfl⟩
    have havg : ((R₀ ((ι ∘ σ) z)) 0 + (R₀ ((ι ∘ σ) z)) 1) / 2 = (z₁ + z₂) / 2 :=
      congrFun hsym_eq 0
    have h2_eq : (R₀ ((ι ∘ σ) z)) 2 = z₁ * z₂ := congrFun hsym_eq 2
    have h0_eq : (R₀ ((ι ∘ σ) z)) 0 = (z₁ + z₂) / 2 := by linear_combination havg + h01_eq / 2
    have h1_eq : (R₀ ((ι ∘ σ) z)) 1 = (z₁ + z₂) / 2 := h01_eq.symm.trans h0_eq
    rw [hx_ισ]
    exact fin3_eq_ret h0_eq h1_eq h2_eq
  refine Subset.antisymm (fun y hy ↦ ?_) (fun x hx ↦ ?_)
  · have hy_tet : y ∈ tetrablock := (hM₀_eq ▸ hR₀.image_subset) hy
    have hsy : symmetrizedSliceRetraction y ∈ tetrablockSymmetrizedSlice :=
      hR_sym_im ▸ mem_image_of_mem symmetrizedSliceRetraction hy_tet
    have hy_eq : R₀ (symmetrizedSliceRetraction y) = y := hright hy
    rw [hfix_sym _ hsy] at hy_eq
    exact hy_eq ▸ hsy
  · rw [← hM₀_eq]
    exact ⟨x, tetrablockSymmetrizedSlice_subset_tetrablock hx, hfix_sym x hx⟩

end UniquenessAtOrigin

/-! ### 3. Theorem 4.1: Two-Dimensional Holomorphic Retracts of $\mathbb{E}$ (`main.tex:672–676`) -/

section TwoDimTetrablockRetracts

/-- **Two-dimensional retracts of $\mathbb{E}$ intersecting $\mathcal{R}$ (`main.tex:386, 675`)**:
every two-dimensional holomorphic retract $M \subseteq \mathbb{E}$ with $M \cap \mathcal{R} \ne
\emptyset$ is of the form $\Phi(\mathcal{R})$ or $\Phi(N_1)$ for a holomorphic automorphism $\Phi$
of `tetrablock`. -/
theorem tetrablock_two_dim_retract_inter_royalVariety {M : Set (Fin 3 → ℂ)}
    (hM : IsHolomorphicRetract tetrablock M) (hM_sub : IsComplexSubmanifold 2 M)
    (hinter : (M ∩ royalVariety).Nonempty) :
    ∃ Φ : (Fin 3 → ℂ) → (Fin 3 → ℂ),
      Complex.IsBiholomorphicOn Φ tetrablock tetrablock ∧
      ((Φ '' royalVariety = M ∧ Complex.IsBiholomorphicEquiv M (ball (0 : Fin 2 → ℂ) 1)) ∨
        (Φ '' tetrablockSymmetrizedSlice = M ∧
          Complex.IsBiholomorphicEquiv M Complex.symmetrizedBidisc)) := by
  obtain ⟨p, hpM, hpR⟩ := hinter
  obtain ⟨ha, hb, hp2⟩ := mem_royalVariety_iff.mp hpR
  let a := p 0
  let b := p 1
  have hp_eq : p = ![a, b, a * b] := fin3_eq_ret rfl rfl hp2
  let Φ₁ := tetrablockDiagAut a b
  have hΦ₁_bihol : Complex.IsBiholomorphicOn Φ₁ tetrablock tetrablock :=
    isBiholomorphicOn_tetrablockDiagAut ha hb
  let M₁ := Φ₁ '' M
  have hM₁_ret : IsHolomorphicRetract tetrablock M₁ := hM.image_of_isBiholomorphicOn hΦ₁_bihol
  have hM₁_sub : IsComplexSubmanifold 2 M₁ :=
    hM.isComplexSubmanifold_image_of_isBiholomorphicOn isOpen_tetrablock isOpen_tetrablock
      isConnected_tetrablock hΦ₁_bihol hM_sub
  have h0_M₁ : (0 : Fin 3 → ℂ) ∈ M₁ :=
    ⟨p, hpM, by dsimp [Φ₁]; rw [hp_eq, tetrablockDiagAut_royalPt]⟩
  have ⟨R₁, hR₁, hM₁_eq⟩ := hM₁_ret
  have h0_im₁ : (0 : Fin 3 → ℂ) ∈ R₁ '' tetrablock := hM₁_eq.symm ▸ h0_M₁
  obtain ⟨hlin_ret₁, hlin_im₁⟩ :=
    hR₁.isLinearRetractionOn_fderiv_kobayashiIndicatrix isOpen_tetrablock h0_im₁
  rw [hM₁_eq] at hlin_im₁
  have hdim_T₁ : Module.finrank ℂ (tangentSpaceAt M₁ 0) = 2 := hM₁_sub.finrank_tangentSpaceAt h0_M₁
  obtain ⟨L, hL_mem, hL_cases⟩ :=
    tetrablock_indicatrix_linearRetract_up_to_linearAut hdim_T₁ ⟨fderiv ℂ R₁ 0, hlin_ret₁, hlin_im₁⟩
  have hL_bihol : Complex.IsBiholomorphicOn L tetrablock tetrablock :=
    Complex.IsBiholomorphicOn.of_inv L.differentiable.differentiableOn
      L.symm.differentiable.differentiableOn
      (fun z hz ↦ (hL_mem z).mpr hz)
      (fun z hz ↦ by rw [← hL_mem (L.symm z), L.apply_symm_apply]; exact hz)
      (fun z _ ↦ L.symm_apply_apply z)
      (fun z _ ↦ L.apply_symm_apply z)
  let M₀ := L '' M₁
  have hM₀_ret : IsHolomorphicRetract tetrablock M₀ := hM₁_ret.image_of_isBiholomorphicOn hL_bihol
  have hM₀_sub : IsComplexSubmanifold 2 M₀ :=
    hM₁_ret.isComplexSubmanifold_image_of_isBiholomorphicOn isOpen_tetrablock isOpen_tetrablock
      isConnected_tetrablock hL_bihol hM₁_sub
  have h0_M₀ : (0 : Fin 3 → ℂ) ∈ M₀ := ⟨0, h0_M₁, map_zero L⟩
  let R₀ : (Fin 3 → ℂ) → (Fin 3 → ℂ) := L ∘ R₁ ∘ L.symm
  have hR₀_ret : IsHolomorphicRetraction tetrablock R₀ := by
    have hLsym_maps : MapsTo L.symm tetrablock tetrablock := fun z hz ↦ by
      rw [← hL_mem (L.symm z), L.apply_symm_apply]; exact hz
    refine ⟨L.differentiable.differentiableOn.comp
      (hR₁.1.comp L.symm.differentiable.differentiableOn hLsym_maps) (mapsTo_univ _ _),
      MapsTo.comp (fun z hz ↦ (hL_mem z).mpr hz) (hR₁.2.1.comp hLsym_maps), fun z hz ↦ ?_⟩
    dsimp [R₀]; rw [L.symm_apply_apply, hR₁.2.2 _ (hLsym_maps hz)]
  have hR₀_im : R₀ '' tetrablock = M₀ := by
    dsimp [R₀, M₀]; rw [image_comp, image_comp]
    have hsym_eq : L.symm '' tetrablock = tetrablock := Subset.antisymm
      (by rintro _ ⟨z, hz, rfl⟩; rw [← hL_mem, L.apply_symm_apply]; exact hz)
      (fun z hz ↦ ⟨L z, (hL_mem z).mpr hz, L.symm_apply_apply z⟩)
    rw [hsym_eq, hM₁_eq]
  have htan_M₀ : tangentSpaceAt M₀ 0 =
      Submodule.map L.toLinearEquiv.toLinearMap (tangentSpaceAt M₁ 0) := by
    have h0_im₀ : (0 : Fin 3 → ℂ) ∈ R₀ '' tetrablock := hR₀_im.symm ▸ h0_M₀
    have hr₀ := hR₀_ret.tangentSpaceAt_eq_range_fderiv isOpen_tetrablock h0_im₀
    have hr₁ := hR₁.tangentSpaceAt_eq_range_fderiv isOpen_tetrablock h0_im₁
    rw [hR₀_im] at hr₀; rw [hM₁_eq] at hr₁
    have hR₁_at : HasFDerivAt R₁ (fderiv ℂ R₁ 0) (L.symm 0) := by
      rw [map_zero]; exact (hR₁.1.differentiableAt (isOpen_tetrablock.mem_nhds
        zero_mem_tetrablock)).hasFDerivAt
    have hL_at : HasFDerivAt L (L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) (R₁ (L.symm 0)) :=
      L.hasFDerivAt
    have hder_R₀ : HasFDerivAt R₀
        ((L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)).comp
          ((fderiv ℂ R₁ 0).comp (L.symm : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)))) 0 :=
      hL_at.comp 0 (hR₁_at.comp 0 L.symm.hasFDerivAt)
    rw [hr₀, hr₁, hder_R₀.fderiv]
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩; exact ⟨fderiv ℂ R₁ 0 (L.symm x), ⟨L.symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨L y, ?_⟩
      change L (fderiv ℂ R₁ 0 (L.symm (L y))) = L (fderiv ℂ R₁ 0 y)
      rw [L.symm_apply_apply]
  let Φ : (Fin 3 → ℂ) → (Fin 3 → ℂ) := Φ₁ ∘ L.symm
  have hLsym_bihol : Complex.IsBiholomorphicOn L.symm tetrablock tetrablock :=
    Complex.IsBiholomorphicOn.of_inv L.symm.differentiable.differentiableOn
      L.differentiable.differentiableOn
      (fun z hz ↦ by rw [← hL_mem (L.symm z), L.apply_symm_apply]; exact hz)
      (fun z hz ↦ (hL_mem z).mpr hz)
      (fun z _ ↦ L.apply_symm_apply z)
      (fun z _ ↦ L.symm_apply_apply z)
  have hΦ_bihol : Complex.IsBiholomorphicOn Φ tetrablock tetrablock :=
    hΦ₁_bihol.comp hLsym_bihol
  have hΦ_M₀ : Φ '' M₀ = M := by
    dsimp [Φ, M₀, M₁]
    rw [image_comp, ← image_comp L.symm L, show (L.symm : _ → _) ∘ (L : _ → _) = id from
      funext L.symm_apply_apply, image_id]
    refine Subset.antisymm ?_ (fun x hx ↦ ⟨Φ₁ x, mem_image_of_mem Φ₁ hx, ?_⟩)
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      dsimp [Φ₁, a, b]
      rwa [tetrablockDiagAut_involutive ha hb (hM.subset hx)]
    · dsimp [Φ₁, a, b]
      exact tetrablockDiagAut_involutive ha hb (hM.subset hx)
  have hΦ_equiv : Complex.IsBiholomorphicEquiv M M₀ := by
    let Ψ : (Fin 3 → ℂ) → (Fin 3 → ℂ) := L ∘ Φ₁
    have hΨ_diff : DifferentiableOn ℂ Ψ M :=
      L.differentiable.differentiableOn.comp
        ((differentiableOn_tetrablockDiagAut ha hb).mono hM.subset) (mapsTo_univ _ _)
    have hΦ_diff : DifferentiableOn ℂ Φ M₀ :=
      (differentiableOn_tetrablockDiagAut ha hb).comp L.symm.differentiable.differentiableOn
        (fun z hz ↦ by
          have hz_tet : z ∈ tetrablock := hM₀_ret.subset hz
          rw [← hL_mem (L.symm z), L.apply_symm_apply]; exact hz_tet)
    exact (Complex.IsBiholomorphicOn.of_inv hΨ_diff hΦ_diff
      (fun x hx ↦ mem_image_of_mem L (mem_image_of_mem Φ₁ hx))
      (fun z hz ↦ hΦ_M₀ ▸ mem_image_of_mem Φ hz)
      (fun x hx ↦ by
        dsimp [Ψ, Φ, Φ₁, a, b]
        rw [L.symm_apply_apply, tetrablockDiagAut_involutive ha hb (hM.subset hx)])
      (fun z hz ↦ by
        have hLz : L.symm z ∈ tetrablock := by
          rw [← hL_mem (L.symm z), L.apply_symm_apply]; exact hM₀_ret.subset hz
        dsimp [Ψ, Φ, Φ₁, a, b]
        rw [tetrablockDiagAut_involutive ha hb hLz, L.apply_symm_apply])
      ).isBiholomorphicEquiv
  refine ⟨Φ, hΦ_bihol, ?_⟩
  rcases hL_cases with hplane | ⟨t, ht, hslope⟩
  · have hM₀_roy : M₀ = royalVariety :=
      eq_royalVariety_of_tangentSpaceAt_zero hM₀_ret hM₀_sub h0_M₀ (htan_M₀.trans hplane)
    exact Or.inl ⟨hM₀_roy ▸ hΦ_M₀,
      hΦ_equiv.trans (hM₀_roy ▸ isBiholomorphicEquiv_royalVariety_bidisc)⟩
  · rcases ht.2.lt_or_eq with ht_lt | rfl
    · exfalso
      exact not_exists_retract_tangentSpaceAt_tetrablockSlopeSubspace_lt_one ⟨ht.1, ht_lt⟩
        hM₀_ret h0_M₀ (htan_M₀.trans hslope)
    · have hM₀_sym : M₀ = tetrablockSymmetrizedSlice :=
        eq_tetrablockSymmetrizedSlice_of_tangentSpaceAt_zero hM₀_ret hM₀_sub h0_M₀
          (htan_M₀.trans hslope)
      exact Or.inr ⟨hM₀_sym ▸ hΦ_M₀,
        hΦ_equiv.trans (hM₀_sym ▸ isBiholomorphicEquiv_tetrablockSymmetrizedSlice)⟩

/-- **Theorem 4.1 (`\label{theorem:2dimensional-retracts-tetrablock}`, `main.tex:672–673`)**:
every two-dimensional holomorphic retract $M$ of the tetrablock $\mathbb{E}$ is biholomorphic to
the open unit bidisc `ball (0 : Fin 2 → ℂ) 1` or to the symmetrized bidisc
`Complex.symmetrizedBidisc`. -/
theorem tetrablock_two_dim_retract_biholomorphic {M : Set (Fin 3 → ℂ)}
    (hM : IsHolomorphicRetract tetrablock M) (hM_sub : IsComplexSubmanifold 2 M) :
    Complex.IsBiholomorphicEquiv M (ball (0 : Fin 2 → ℂ) 1) ∨
      Complex.IsBiholomorphicEquiv M Complex.symmetrizedBidisc := by
  by_cases hdisj : Disjoint M royalVariety
  · exact Or.inl (tetrablock_two_dim_retract_disjoint_royalVariety hM hM_sub hdisj).2
  · obtain ⟨Φ, -, hcases⟩ := tetrablock_two_dim_retract_inter_royalVariety hM hM_sub
      (not_disjoint_iff_nonempty_inter.mp hdisj)
    rcases hcases with ⟨-, hb⟩ | ⟨-, hs⟩
    · exact Or.inl hb
    · exact Or.inr hs

end TwoDimTetrablockRetracts

/-! ### 4. One-Dimensional Retracts and Second Main Theorem (`main.tex:383–388`) -/

section FullClassification

private lemma exists_unit_phase_mul (z : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · subst hz; exact ⟨1, norm_one, by simp⟩
  · have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    exact ⟨z / (‖z‖ : ℂ), by simp [div_self hp.ne'],
      div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hp.ne')⟩

private lemma eq_image_of_isComplexGeodesic_subset_one_dim {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D V : Set E} (hVD : V ⊆ D) (hV_dim : IsComplexSubmanifold 1 V)
    {f₀ : ℂ → E} (hf₀_geo : IsComplexGeodesic D f₀) (hf₀_im : f₀ '' ball (0 : ℂ) 1 ⊆ V) :
    f₀ '' ball (0 : ℂ) 1 = V := by
  have ⟨hf₀_disc, F₀, hF₀_inv⟩ := hf₀_geo
  obtain ⟨a, -, hF_norm⟩ := hF₀_inv.exists_automorphism_normalized
  let F := a ∘ F₀
  let S : Set E := f₀ '' ball (0 : ℂ) 1
  have hS_eq : S = {x ∈ V | f₀ (F x) = x} := Subset.antisymm
    (by rintro _ ⟨ζ, hζ, rfl⟩; exact ⟨hf₀_im (mem_image_of_mem f₀ hζ),
      by change f₀ ((F ∘ f₀) ζ) = f₀ ζ; rw [hF_norm.2.2 hζ]; rfl⟩)
    (fun x ⟨hxV, hfx⟩ ↦ ⟨F x, hF_norm.2.1 (hVD hxV), hfx⟩)
  have hS_closed : IsClosed (Subtype.val ⁻¹' S : Set V) := by
    rw [show (Subtype.val ⁻¹' S : Set V) = {x : V | f₀ (F x.1) = x.1} by ext x; simp [hS_eq]]
    have hF_cont : Continuous (fun x : V ↦ F x.1) :=
      hF_norm.1.continuousOn.comp_continuous continuous_subtype_val fun x ↦ hVD x.2
    exact isClosed_eq
      (hf₀_disc.1.continuousOn.comp_continuous hF_cont fun x ↦ hF_norm.2.1 (hVD x.2))
      continuous_subtype_val
  have hS_open : IsOpen (Subtype.val ⁻¹' S : Set V) := by
    obtain ⟨-, n, L, hSV⟩ := hV_dim
    rw [isOpen_iff_mem_nhds]; rintro ⟨x, hxV⟩ ⟨ζ₀, hζ₀, rfl⟩
    obtain ⟨e, hxe, he⟩ := hSV.exists_isAnalyticChart (L (f₀ ζ₀)) (mem_image_of_mem L hxV)
    let U_disc : Set ℂ := ball (0 : ℂ) 1 ∩ (L ∘ f₀) ⁻¹' e.source
    have hU_open : IsOpen U_disc :=
      (L.continuous.comp_continuousOn hf₀_disc.1.continuousOn).isOpen_inter_preimage
        isOpen_ball e.open_source
    let π₀ : (Fin n → ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (0 : Fin 1)).comp (TauCeti.firstCoords ℂ n 1)
    let g : ℂ → ℂ := fun ζ ↦ π₀ (e (L (f₀ ζ)))
    have hg_diff : DifferentiableOn ℂ g U_disc := fun ζ hζ ↦
      (π₀.differentiableAt.comp _ ((he.analyticOnNhd _ hζ.2).differentiableAt.comp _
        (L.differentiableAt.comp _
          (hf₀_disc.1.differentiableAt (isOpen_ball.mem_nhds hζ.1))))).differentiableWithinAt
    have hg_inj : InjOn g U_disc := fun ζ₁ hζ₁ ζ₂ hζ₂ hgeq ↦ by
      have hfc : TauCeti.firstCoords ℂ n 1 (e (L (f₀ ζ₁))) =
          TauCeti.firstCoords ℂ n 1 (e (L (f₀ ζ₂))) := by ext i; rw [Fin.eq_zero i]; exact hgeq
      have hLf : L (f₀ ζ₁) = L (f₀ ζ₂) := by
        rw [← he.symm_firstCoords_firstCoords_apply (show L (f₀ ζ₁) ∈ e.source from hζ₁.2)
            (mem_image_of_mem L (hf₀_im (mem_image_of_mem f₀ hζ₁.1))), hfc,
          he.symm_firstCoords_firstCoords_apply (show L (f₀ ζ₂) ∈ e.source from hζ₂.2)
            (mem_image_of_mem L (hf₀_im (mem_image_of_mem f₀ hζ₂.1)))]
      exact hf₀_geo.injOn hζ₁.1 hζ₂.1 (L.injective hLf)
    have hg_open : IsOpen (g '' U_disc) :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn hU_open hg_diff hg_inj
    let N_amb : Set E := L ⁻¹' (e.source ∩ e ⁻¹' (π₀ ⁻¹' (g '' U_disc)))
    have hN_open : IsOpen N_amb :=
      (e.isOpen_inter_preimage (hg_open.preimage π₀.continuous)).preimage L.continuous
    filter_upwards [(hN_open.preimage continuous_subtype_val).mem_nhds
      ⟨hxe, mem_image_of_mem g ⟨hζ₀, hxe⟩⟩] with y hy
    obtain ⟨ζ, hζ, hgζ⟩ := hy.2
    have hfc : TauCeti.firstCoords ℂ n 1 (e (L (f₀ ζ))) =
        TauCeti.firstCoords ℂ n 1 (e (L y.1)) := by ext i; rw [Fin.eq_zero i]; exact hgζ
    have hLy : L (f₀ ζ) = L y.1 := by
      rw [← he.symm_firstCoords_firstCoords_apply (show L (f₀ ζ) ∈ e.source from hζ.2)
          (mem_image_of_mem L (hf₀_im (mem_image_of_mem f₀ hζ.1))), hfc,
        he.symm_firstCoords_firstCoords_apply hy.1 (mem_image_of_mem L y.2)]
    exact ⟨ζ, hζ.1, L.injective hLy⟩
  have : PreconnectedSpace V := Subtype.preconnectedSpace hV_dim.1.isPreconnected
  have hS_univ : (Subtype.val ⁻¹' S : Set V) = univ :=
    (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨⟨f₀ 0, hf₀_im (mem_image_of_mem f₀ (mem_ball_self zero_lt_one))⟩,
        0, mem_ball_self zero_lt_one, rfl⟩)
  exact Subset.antisymm hf₀_im fun y hy ↦ show (⟨y, hy⟩ : V) ∈ _ from hS_univ ▸ mem_univ _

/-- Every one-dimensional holomorphic retract $M$ of `tetrablock` is the image of a complex
geodesic in `tetrablock` (`main.tex:387`). -/
theorem tetrablock_one_dim_retract_eq_geodesic {M : Set (Fin 3 → ℂ)}
    (hM : IsHolomorphicRetract tetrablock M) (hM_sub : IsComplexSubmanifold 1 M) :
    ∃ f : ℂ → Fin 3 → ℂ, IsComplexGeodesic tetrablock f ∧ f '' ball (0 : ℂ) 1 = M := by
  by_cases hdisj : Disjoint M royalVariety
  · obtain ⟨R, hR, hRM⟩ := hM
    obtain ⟨N, i, hN_ret, hN_sub, -, hπ_im, hi_diff, hi_im, hπ_i, -, -⟩ :=
      tetrablock_retract_lift_of_disjoint_royalVariety ⟨R, hR, hRM⟩ hM_sub hdisj
    obtain ⟨f₀, ⟨hf₀_disc, F₀, hF₀_inv⟩, hf₀_im⟩ :=
      hN_ret.exists_isComplexGeodesic_eq isLempertDomain_symmMatrixTwoBall hN_sub
    obtain ⟨a, -, ha_norm⟩ := hF₀_inv.exists_automorphism_normalized
    let f : ℂ → Fin 3 → ℂ := tetrablockMap ∘ f₀
    let F : (Fin 3 → ℂ) → ℂ := (a ∘ F₀) ∘ i ∘ R
    have hf_disc : Complex.IsHolomorphicDisc tetrablock f :=
      ⟨differentiable_tetrablockMap.differentiableOn.comp hf₀_disc.1 (mapsTo_univ _ _),
        fun ζ hζ ↦ by rw [tetrablock_def]; exact ⟨f₀ ζ, hf₀_disc.2 hζ, rfl⟩⟩
    have hiR_maps : MapsTo (i ∘ R) tetrablock symmMatrixTwoBall := fun x hx ↦
      hN_ret.subset (hi_im ▸ mem_image_of_mem i (hRM ▸ mem_image_of_mem R hx))
    have hF_norm : IsNormalizedLeftInverse tetrablock f F := by
      refine ⟨ha_norm.1.comp (hi_diff.comp hR.1 hR.2.1) hiR_maps,
        ha_norm.2.1.comp hiR_maps, fun ξ hξ ↦ ?_⟩
      have hfξ_M : f ξ ∈ M := by
        dsimp [f]; rw [← hπ_im]; exact mem_image_of_mem tetrablockMap
          (hf₀_im ▸ mem_image_of_mem f₀ hξ)
      have hRf : R (f ξ) = f ξ := hR.image_eq_fixedPointsOn.2.2 (hRM.symm ▸ hfξ_M)
      have hif : i (f ξ) = f₀ ξ := by
        have hN_mem : f₀ ξ ∈ i '' M := hi_im.symm ▸ (hf₀_im ▸ mem_image_of_mem f₀ hξ)
        rcases hN_mem with ⟨y, hyM, hy_eq'⟩
        have hy_eq : f ξ = y := by
          dsimp [f]; rw [← hy_eq']; exact hπ_i y hyM
        rw [hy_eq, hy_eq']
      change (a ∘ F₀) (i (R (f ξ))) = ξ
      rw [hRf, hif]
      exact ha_norm.2.2 hξ
    refine ⟨f, ⟨hf_disc, F, hF_norm.isLeftInverse⟩, ?_⟩
    dsimp [f]; rw [image_comp, hf₀_im, hπ_im]
  · obtain ⟨p, hpM, hpR⟩ := not_disjoint_iff_nonempty_inter.mp hdisj
    obtain ⟨ha, hb, hp2⟩ := mem_royalVariety_iff.mp hpR
    let a := p 0
    let b := p 1
    have hp_eq : p = ![a, b, a * b] := fin3_eq_ret rfl rfl hp2
    let Φ₁ := tetrablockDiagAut a b
    have hΦ₁_bihol := isBiholomorphicOn_tetrablockDiagAut ha hb
    let M₀ := Φ₁ '' M
    have hM₀_ret : IsHolomorphicRetract tetrablock M₀ := hM.image_of_isBiholomorphicOn hΦ₁_bihol
    have hM₀_sub : IsComplexSubmanifold 1 M₀ :=
      hM.isComplexSubmanifold_image_of_isBiholomorphicOn isOpen_tetrablock isOpen_tetrablock
        isConnected_tetrablock hΦ₁_bihol hM_sub
    have h0_M₀ : (0 : Fin 3 → ℂ) ∈ M₀ :=
      ⟨p, hpM, by dsimp [Φ₁]; rw [hp_eq, tetrablockDiagAut_royalPt]⟩
    have ⟨R₀, hR₀, hM₀_eq⟩ := hM₀_ret
    have h0_im₀ : (0 : Fin 3 → ℂ) ∈ R₀ '' tetrablock := hM₀_eq.symm ▸ h0_M₀
    have hR₀_0 : R₀ 0 = 0 := hR₀.image_eq_fixedPointsOn.2.2 h0_im₀
    have hdim_T₀ : Module.finrank ℂ (tangentSpaceAt M₀ 0) = 1 :=
      hM₀_sub.finrank_tangentSpaceAt h0_M₀
    obtain ⟨v₀, hv₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (by omega : 0 < Module.finrank ℂ (tangentSpaceAt M₀ 0))
    have hv₀_val_ne : (v₀ : Fin 3 → ℂ) ≠ 0 := fun h0 ↦ hv₀_ne (Subtype.ext h0)
    let m : ℝ := max (‖v₀.1 0‖ + ‖v₀.1 2‖) (‖v₀.1 1‖ + ‖v₀.1 2‖)
    have hm_pos : 0 < m := by
      by_contra hle; push Not at hle
      have h02 : ‖v₀.1 0‖ + ‖v₀.1 2‖ ≤ 0 := (le_max_left _ _).trans hle
      have h12 : ‖v₀.1 1‖ + ‖v₀.1 2‖ ≤ 0 := (le_max_right _ _).trans hle
      exact hv₀_val_ne (fin3_eq_ret (norm_le_zero_iff.mp (by linarith [norm_nonneg (v₀.1 2)]))
        (norm_le_zero_iff.mp (by linarith [norm_nonneg (v₀.1 2)]))
        (norm_le_zero_iff.mp (by linarith [norm_nonneg (v₀.1 0)])))
    let z₁ : Fin 3 → ℂ := ((m⁻¹ : ℝ) : ℂ) • v₀.1
    have hz₁_tan : z₁ ∈ tangentSpaceAt M₀ 0 := Submodule.smul_mem _ _ v₀.2
    have hz₁_norm : max (‖z₁ 0‖ + ‖z₁ 2‖) (‖z₁ 1‖ + ‖z₁ 2‖) = 1 := by
      simp only [z₁, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), ← mul_add,
        ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hm_pos.le)]
      exact inv_mul_cancel₀ hm_pos.ne'
    obtain ⟨g₀, -, hg₀_disc, -, -, hg₀_0, hg₀_der⟩ :=
      exists_isComplexGeodesic_tetrablock_zero_of_norm_eq_one hz₁_norm
    let g₁ : ℂ → Fin 3 → ℂ := R₀ ∘ g₀
    have hg₁_disc : Complex.IsHolomorphicDisc tetrablock g₁ :=
      ⟨hR₀.1.comp hg₀_disc.1 hg₀_disc.2, hR₀.2.1.comp hg₀_disc.2⟩
    have hg₁_im : g₁ '' ball (0 : ℂ) 1 ⊆ M₀ := by
      rintro _ ⟨ζ, hζ, rfl⟩; rw [← hM₀_eq]; exact mem_image_of_mem R₀ (hg₀_disc.2 hζ)
    have hg₁_0 : g₁ 0 = 0 := by dsimp [g₁]; rw [hg₀_0, hR₀_0]
    have hg₀_at0 : HasDerivAt g₀ z₁ 0 := by
      rw [← hg₀_der]
      exact (hg₀_disc.1.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hrng₀ : tangentSpaceAt M₀ 0 = LinearMap.range (fderiv ℂ R₀ 0).toLinearMap := by
      rw [← hM₀_eq]; exact hR₀.tangentSpaceAt_eq_range_fderiv isOpen_tetrablock h0_im₀
    have hidem₀ := hR₀.fderiv_comp_self isOpen_tetrablock h0_im₀
    have hz₁_fix : fderiv ℂ R₀ 0 z₁ = z₁ := by
      rcases hrng₀ ▸ hz₁_tan with ⟨u, hu⟩
      rw [← hu]
      exact DFunLike.congr_fun hidem₀ u
    have hg₁_der : HasDerivAt g₁ z₁ 0 := by
      have hR_at : HasFDerivAt R₀ (fderiv ℂ R₀ 0) (g₀ 0) := by
        rw [hg₀_0]
        exact (hR₀.1.differentiableAt (isOpen_tetrablock.mem_nhds zero_mem_tetrablock)).hasFDerivAt
      exact (hR_at.comp_hasDerivAt 0 hg₀_at0).congr_deriv hz₁_fix
    have hg₁_geo : IsComplexGeodesic tetrablock g₁ := by
      rcases le_total (‖z₁ 1‖ + ‖z₁ 2‖) (‖z₁ 0‖ + ‖z₁ 2‖) with hle | hle
      · have hsum : ‖z₁ 0‖ + ‖z₁ 2‖ = 1 := by rwa [max_eq_left hle] at hz₁_norm
        obtain ⟨u₀, hu₀, hu₀_eq⟩ := exists_unit_phase_mul (z₁ 0)
        obtain ⟨u₂, hu₂, hu₂_eq⟩ := exists_unit_phase_mul (z₁ 2)
        have hu₂_ne : u₂ ≠ 0 := norm_pos_iff.mp (hu₂ ▸ zero_lt_one)
        let ω : ℂ := -(u₀ / u₂)
        have hω : ‖ω‖ = 1 := by dsimp [ω]; rw [norm_neg, norm_div, hu₀, hu₂, div_one]
        let F₁ : (Fin 3 → ℂ) → ℂ := fun x ↦ conj u₀ * tetrablockLeftInv₁ ω x
        have hF₁_diff : DifferentiableOn ℂ F₁ tetrablock :=
          ((differentiableOn_tetrablockLeftInv₁_ball hω.le).mono
            tetrablock_subset_ball).const_mul (conj u₀)
        have hF₁_maps : MapsTo F₁ tetrablock (ball (0 : ℂ) 1) := fun x hx ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hu₀, one_mul]
          exact (mem_tetrablock_iff_forall_unitCircle.mp hx).2 ω hω
        have hF₁_der := (hasFDerivAt_tetrablockLeftInv₁_zero ω).const_mul (conj u₀)
        have halign : z₁ 0 - ω * z₁ 2 = u₀ := by
          conv_lhs => rw [← hu₀_eq, ← hu₂_eq]
          dsimp [ω]
          have hsum_c : ((‖z₁ 0‖ : ℂ) + (‖z₁ 2‖ : ℂ)) = 1 := by exact_mod_cast hsum
          field_simp [hu₂_ne]
          linear_combination u₀ * hsum_c
        have hLv : ((conj u₀ • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0 -
            ω • ContinuousLinearMap.proj 2)) : (Fin 3 → ℂ) →L[ℂ] ℂ) z₁ = 1 := by
          simp only [smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, halign]
          rw [Complex.conj_mul', hu₀]; norm_num
        have hid := eqOn_comp_id_of_hasFDerivAt_one hF₁_diff hF₁_maps
          (by simp [F₁]) hF₁_der hg₁_disc.1 hg₁_disc.2 hg₁_0 hg₁_der hLv
        exact ⟨hg₁_disc, F₁, (IsNormalizedLeftInverse.isLeftInverse ⟨hF₁_diff, hF₁_maps, hid⟩)⟩
      · have hsum : ‖z₁ 1‖ + ‖z₁ 2‖ = 1 := by rwa [max_eq_right hle] at hz₁_norm
        obtain ⟨u₁, hu₁, hu₁_eq⟩ := exists_unit_phase_mul (z₁ 1)
        obtain ⟨u₂, hu₂, hu₂_eq⟩ := exists_unit_phase_mul (z₁ 2)
        have hu₂_ne : u₂ ≠ 0 := norm_pos_iff.mp (hu₂ ▸ zero_lt_one)
        let ω : ℂ := -(u₁ / u₂)
        have hω : ‖ω‖ = 1 := by dsimp [ω]; rw [norm_neg, norm_div, hu₁, hu₂, div_one]
        let F₂ : (Fin 3 → ℂ) → ℂ := fun x ↦ conj u₁ * tetrablockLeftInv₂ ω x
        have hF₂_diff : DifferentiableOn ℂ F₂ tetrablock :=
          ((differentiableOn_tetrablockLeftInv₂_ball hω.le).mono
            tetrablock_subset_ball).const_mul (conj u₁)
        have hF₂_maps : MapsTo F₂ tetrablock (ball (0 : ℂ) 1) := fun x hx ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hu₁, one_mul]
          exact (mem_tetrablock_iff_forall_closedUnitDisc_fst.mp hx).2 ω hω.le
        have hF₂_der := (hasFDerivAt_tetrablockLeftInv₂_zero ω).const_mul (conj u₁)
        have halign : z₁ 1 - ω * z₁ 2 = u₁ := by
          conv_lhs => rw [← hu₁_eq, ← hu₂_eq]
          dsimp [ω]
          have hsum_c : ((‖z₁ 1‖ : ℂ) + (‖z₁ 2‖ : ℂ)) = 1 := by exact_mod_cast hsum
          field_simp [hu₂_ne]
          linear_combination u₁ * hsum_c
        have hLv : ((conj u₁ • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1 -
            ω • ContinuousLinearMap.proj 2)) : (Fin 3 → ℂ) →L[ℂ] ℂ) z₁ = 1 := by
          simp only [smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, halign]
          rw [Complex.conj_mul', hu₁]; norm_num
        have hid := eqOn_comp_id_of_hasFDerivAt_one hF₂_diff hF₂_maps
          (by simp [F₂]) hF₂_der hg₁_disc.1 hg₁_disc.2 hg₁_0 hg₁_der hLv
        exact ⟨hg₁_disc, F₂, (IsNormalizedLeftInverse.isLeftInverse ⟨hF₂_diff, hF₂_maps, hid⟩)⟩
    have hg₁_eq : g₁ '' ball (0 : ℂ) 1 = M₀ :=
      eq_image_of_isComplexGeodesic_subset_one_dim hM₀_ret.subset hM₀_sub hg₁_geo hg₁_im
    obtain ⟨_, F₁, hF₁_inv⟩ := hg₁_geo
    obtain ⟨a_aut, -, ha_norm⟩ := hF₁_inv.exists_automorphism_normalized
    let f : ℂ → Fin 3 → ℂ := Φ₁ ∘ g₁
    let F : (Fin 3 → ℂ) → ℂ := (a_aut ∘ F₁) ∘ Φ₁
    have hf_disc : Complex.IsHolomorphicDisc tetrablock f :=
      ⟨(differentiableOn_tetrablockDiagAut ha hb).comp hg₁_disc.1 hg₁_disc.2,
        (mapsTo_tetrablockDiagAut ha hb).comp hg₁_disc.2⟩
    have hF_norm : IsNormalizedLeftInverse tetrablock f F := by
      refine ⟨ha_norm.1.comp (differentiableOn_tetrablockDiagAut ha hb)
        (mapsTo_tetrablockDiagAut ha hb),
        ha_norm.2.1.comp (mapsTo_tetrablockDiagAut ha hb), fun ζ hζ ↦ ?_⟩
      dsimp [F, f, Φ₁, a, b]
      rw [tetrablockDiagAut_involutive ha hb (hg₁_disc.2 hζ)]
      exact ha_norm.2.2 hζ
    refine ⟨f, ⟨hf_disc, F, hF_norm.isLeftInverse⟩, ?_⟩
    dsimp [f, M₀] at hg₁_eq ⊢
    rw [image_comp, hg₁_eq]
    refine Subset.antisymm ?_ (fun x hx ↦ ⟨Φ₁ x, mem_image_of_mem Φ₁ hx, ?_⟩)
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      dsimp [Φ₁, a, b]
      rwa [tetrablockDiagAut_involutive ha hb (hM.subset hx)]
    · dsimp [Φ₁, a, b]
      exact tetrablockDiagAut_involutive ha hb (hM.subset hx)

/-- **Second Main Theorem (`main.tex:383–388`)**: let $M$ be a holomorphic retract of the
tetrablock $\mathbb{E}$.
* If $M$ has complex dimension two (`IsComplexSubmanifold 2 M`), then either:
  1. $M = \Lambda(N)$ for a two-dimensional holomorphic retract $N$ in $R_{III}(2)$ with
     $N \cap \mathcal{J}(\Lambda) = \emptyset$ (and $M$ is biholomorphic to $\mathbb{D}^2$), or
  2. $M = \Phi(N)$ for a holomorphic automorphism $\Phi$ of $\mathbb{E}$ where $N$ is either
     `royalVariety` ($\{(a, b, a b) : a, b \in \mathbb{D}\}$) or `tetrablockSymmetrizedSlice`
     ($\{(s/2, s/2, p) : (s, p) \in \mathbb{G}_2\}$).
* Otherwise, $M$ is either a point (`{w₀}` with $w_0 \in \mathbb{E}$), the image of a complex
  geodesic in $\mathbb{E}$, or $\mathbb{E}$ itself. -/
theorem tetrablock_retract_classification {M : Set (Fin 3 → ℂ)}
    (hM : IsHolomorphicRetract tetrablock M) :
    (IsComplexSubmanifold 2 M ∧
      ((∃ N : Set (Fin 3 → ℂ),
          IsHolomorphicRetract symmMatrixTwoBall N ∧
          IsComplexSubmanifold 2 N ∧
          Disjoint N (criticalSet symmMatrixTwoBall tetrablockMap) ∧
          tetrablockMap '' N = M) ∨
        (∃ Φ : (Fin 3 → ℂ) → (Fin 3 → ℂ),
          Complex.IsBiholomorphicOn Φ tetrablock tetrablock ∧
          (Φ '' royalVariety = M ∨ Φ '' tetrablockSymmetrizedSlice = M)))) ∨
    (¬ IsComplexSubmanifold 2 M ∧
      ((∃ w₀ ∈ tetrablock, M = {w₀}) ∨
        (∃ f : ℂ → Fin 3 → ℂ, IsComplexGeodesic tetrablock f ∧ f '' ball (0 : ℂ) 1 = M) ∨
        M = tetrablock)) := by
  obtain ⟨k, hk_le, hM_sub⟩ :=
    hM.exists_isComplexSubmanifold isOpen_tetrablock isConnected_tetrablock
  have hk_le3 : k ≤ 3 := by simpa [Module.finrank_fin_fun] using hk_le
  by_cases hk2 : k = 2
  · subst hk2
    refine Or.inl ⟨hM_sub, ?_⟩
    by_cases hdisj : Disjoint M royalVariety
    · obtain ⟨⟨N, hN_ret, hN_sub, hN_disj, hπ_im, -⟩, -⟩ :=
        tetrablock_two_dim_retract_disjoint_royalVariety hM hM_sub hdisj
      exact Or.inl ⟨N, hN_ret, hN_sub, hN_disj, hπ_im⟩
    · obtain ⟨Φ, hΦ, hcases⟩ :=
        tetrablock_two_dim_retract_inter_royalVariety hM hM_sub
          (not_disjoint_iff_nonempty_inter.mp hdisj)
      rcases hcases with ⟨hroy, -⟩ | ⟨hsym, -⟩
      · exact Or.inr ⟨Φ, hΦ, Or.inl hroy⟩
      · exact Or.inr ⟨Φ, hΦ, Or.inr hsym⟩
  · refine Or.inr ⟨fun h2 ↦ hk2 (hM_sub.dim_unique h2), ?_⟩
    have hcases : k = 0 ∨ k = 1 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · obtain ⟨w₀, rfl⟩ := hM_sub.eq_singleton_of_zero
      exact Or.inl ⟨w₀, hM.subset (mem_singleton w₀), rfl⟩
    · exact Or.inr (Or.inl (tetrablock_one_dim_retract_eq_geodesic hM hM_sub))
    · refine Or.inr (Or.inr (hM.eq_self_of_finrank_eq isConnected_tetrablock ?_))
      simpa [Module.finrank_fin_fun] using hM_sub

end FullClassification

end Papers.arxiv_2406_18396
