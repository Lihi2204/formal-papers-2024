module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Yehorchenko, "Eikonal 2.0: General
   Solutions for Modified Eikonal Equations", arXiv:2412.09636 (v1),
   https://arxiv.org/abs/2412.09636v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09636.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Spacetime Hessian Rank Bound, Affine Solutions, and Spatial Legendre Transform

Formalizes the spacetime Hessian rank bound for `u_a u_a = F(u_t)`, zero-rank affine solutions,
chain-rule contact consistency, the spatial Legendre transform and its linearization, and the
Section 2 sign counterexample (`main.tex`, §2, lines 117–160).

## Main declarations

- Rank bound: `sum_spaceDeriv_mul_spacetimeHessianMatrix_eq`,
  `spacetimeHessianMatrix_mulVec_zero_of_modifiedEikonal`, `spacetimeHessianRank_le_n`.
- Affine solutions: `affineSpacetimeFun`, `isModifiedEikonalSolOn_affineSpacetimeFun_iff`,
  `exists_affineSpacetimeFun_modifiedEikonalSol_iff`,
  `fderiv_eq_const_of_spacetimeHessianRank_zero`,
  `exists_eq_affineSpacetimeFun_of_spacetimeHessianRank_zero`.
- Contact & Legendre: `isContactConsistentOn_of_chainRule`,
  `exists_openPartialHomeomorph_legendreCoordMap`, `timeDeriv_legendreH_comp`,
  `spaceDeriv_legendreH_comp`, `isContactConsistentOn_legendreContactMap`,
  `legendre_transformed_eikonal_eq`, `exists_legendre_linearized_eq`,
  `legendre_unnegated_pde_counterexample`.

## Formalization Notes

In §2 (`main.tex` lines 145–150, `arXiv:2412.09636v1`), the Legendre PDE drops `-` from
`H_{y_0} = -u_t`, writing `y_a y_a = F(H_{y_0})` and `H = y_0 Φ(y_a y_a) - Ψ(y_d)`; we prove
`y_a y_a = F(-H_{y_0})`, `H = -y_0 Φ(y_a y_a) - Ψ(-y)`, and the counterexample above.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_09636

open Filter Function Manifold Matrix Set Topology
open ContinuousLinearMap (coe_fst' coe_snd')
open scoped ContDiff Matrix

section PrivateHelpers

private lemma spacetime_eq_sum_spacetimeBasis {n : ℕ} (v : Spacetime n) :
    v = ∑ μ : Fin (n + 1), spacetimeEquivPi n v μ • spacetimeBasis μ := by
  apply (spacetimeEquivPi n).injective; rw [map_sum]; ext ν; simp [map_smul, Pi.single_apply]

private lemma spaceCoord_eq_sum_spaceBasis {n : ℕ} (w : SpaceCoord n) :
    w = ∑ a : Fin n, w a • spaceBasis a := by ext b; simp [spaceBasis_apply]

private lemma hasFDerivAt_timeDeriv {n : ℕ} {Ω : Set (Spacetime n)} {u : Spacetime n → ℝ}
    {p : Spacetime n} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hp : p ∈ Ω) :
    HasFDerivAt (timeDeriv u) ((fderiv ℝ (fderiv ℝ u) p).flip (1, 0)) p :=
  ((hu.contDiffAt (hΩ.mem_nhds hp)).hasFDerivAt_fderiv_apply (by norm_num)
    (1, 0)).congr_of_eventuallyEq (eventually_of_mem (hΩ.mem_nhds hp) fun _ hq ↦
      timeDeriv_eq_fderiv ((hu.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num)))

private lemma hasFDerivAt_spaceDeriv {n : ℕ} {Ω : Set (Spacetime n)} {u : Spacetime n → ℝ}
    {p : Spacetime n} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hp : p ∈ Ω) (a : Fin n) :
    HasFDerivAt (spaceDeriv a u) ((fderiv ℝ (fderiv ℝ u) p).flip (0, spaceBasis a)) p :=
  ((hu.contDiffAt (hΩ.mem_nhds hp)).hasFDerivAt_fderiv_apply (by norm_num)
    (0, spaceBasis a)).congr_of_eventuallyEq (eventually_of_mem (hΩ.mem_nhds hp) fun _ hq ↦
      spaceDeriv_eq_fderiv ((hu.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num)) a)

private lemma contDiffOn_spaceGradVec {n : ℕ} {Ω : Set (Spacetime n)} {u : Spacetime n → ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) : ContDiffOn ℝ 1 (spaceGradVec u) Ω := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := fun p hp ↦
    ((hu.contDiffAt (hΩ.mem_nhds hp)).fderiv_right (by norm_num)).contDiffWithinAt
  refine ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun a ↦ hfd.clm_apply
      (contDiffOn_const (c := ((0 : ℝ), spaceBasis a))))).congr fun p hp ↦ ?_
  ext a
  simp [spaceDeriv_eq_fderiv ((hu.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)) a]

private lemma hasFDerivAt_spaceGradVec {n : ℕ} {Ω : Set (Spacetime n)} {u : Spacetime n → ℝ}
    {p : Spacetime n} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hp : p ∈ Ω) :
    HasFDerivAt (spaceGradVec u)
      (((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun a ↦ (fderiv ℝ (fderiv ℝ u) p).flip (0, spaceBasis a))) p :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p
    (hasFDerivAt_pi.mpr fun a ↦ hasFDerivAt_spaceDeriv hΩ hu hp a)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by ext a; simp)

private lemma eq_zero_of_matrix_rank_eq_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hr : A.rank = 0) : A = 0 := by
  ext i j
  have hmem : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
  have hrange : LinearMap.range A.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by simpa [Matrix.rank] using hr)
  rw [hrange, Submodule.mem_bot] at hmem
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using congr_fun hmem i

private lemma isInvertible_of_conj_matrix_rank_eq {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (Φ : E ≃L[ℝ] (Fin m → ℝ)) (L : E →L[ℝ] E) (A : Matrix (Fin m) (Fin m) ℝ)
    (hconj : ∀ v, Φ (L v) = A *ᵥ Φ v) : L.IsInvertible ↔ A.rank = m := by
  have hcard : A.rank = m ↔ A.rank = Fintype.card (Fin m) := by rw [Fintype.card_fin]
  rw [hcard, ← Matrix.mulVec_surjective_iff_rank_eq_card]
  refine ⟨fun ⟨e, he⟩ y ↦ ⟨Φ (e.symm (Φ.symm y)), by rw [← hconj, ← he]; simp⟩, fun hsurj ↦ ?_⟩
  have hLsurj : Function.Surjective L.toLinearMap := fun w ↦ by
    obtain ⟨z, hz⟩ := hsurj (Φ w); refine ⟨Φ.symm z, Φ.injective ?_⟩
    change Φ (L (Φ.symm z)) = Φ w; rw [hconj, ContinuousLinearEquiv.apply_symm_apply, hz]
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr hLsurj, hLsurj⟩
      ).toContinuousLinearEquivOfContinuous L.continuous, ContinuousLinearMap.ext fun _ ↦ rfl⟩

private lemma spatialPartial_comp_spacetimeEquivPi {n : ℕ} {f : Spacetime n → ℝ}
    {p : Spacetime n} (hf : DifferentiableAt ℝ f p) (μ : Fin (n + 1)) :
    spatialPartial μ (f ∘ (spacetimeEquivPi n).symm) (spacetimeEquivPi n p) =
      fderiv ℝ f p (spacetimeBasis μ) := by
  have hcomp : HasFDerivAt (f ∘ (spacetimeEquivPi n).symm)
      ((fderiv ℝ f ((spacetimeEquivPi n).symm (spacetimeEquivPi n p))).comp
        (spacetimeEquivPi n).symm.toContinuousLinearMap) (spacetimeEquivPi n p) :=
    (by simpa using hf : DifferentiableAt ℝ f _).hasFDerivAt.comp (spacetimeEquivPi n p)
      (spacetimeEquivPi n).symm.toContinuousLinearMap.hasFDerivAt
  rw [spatialPartial_of_hasFDerivAt μ hcomp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, ← spacetimeEquivPi_spacetimeBasis]

end PrivateHelpers

/-! ### 1. Differentiating the modified eikonal PDE and the spacetime Hessian rank bound -/

section RankBound

variable {n : ℕ}

/-- Differentiating `u_a u_a = F(u_t)` gives `2 ∑ a, u_{x_a} u_{x_μ x_a} = F'(u_t) u_{x_μ t}`. -/
theorem sum_spaceDeriv_mul_spacetimeHessianMatrix_eq {F : ℝ → ℝ} {Ω : Set (Spacetime n)}
    {u : Spacetime n → ℝ} {p : Spacetime n} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hsol : IsModifiedEikonalSolOn F Ω u) (hp : p ∈ Ω)
    (hF : DifferentiableAt ℝ F (timeDeriv u p)) (μ : Fin (n + 1)) :
    2 * (∑ a : Fin n, spaceDeriv a u p * spacetimeHessianMatrix u p μ a.succ) =
      deriv F (timeDeriv u p) * spacetimeHessianMatrix u p μ 0 := by
  have hlhs : HasFDerivAt (spaceGradNormSq u)
      (∑ a : Fin n, (2 * spaceDeriv a u p) • ((fderiv ℝ (fderiv ℝ u) p).flip (0, spaceBasis a)))
      p := (HasFDerivAt.fun_sum fun a _ ↦ by
        simpa [pow_one] using HasFDerivAt.pow (hasFDerivAt_spaceDeriv hΩ hu hp a) 2
          : HasFDerivAt (fun q ↦ ∑ a : Fin n, (spaceDeriv a u q) ^ 2) _ p).congr_of_eventuallyEq
    (eventually_of_mem (hΩ.mem_nhds hp) fun q _ ↦ spaceGradNormSq_def u q)
  have hrhs := (HasDerivAt.comp_hasFDerivAt p hF.hasDerivAt
    (hasFDerivAt_timeDeriv hΩ hu hp)).congr_of_eventuallyEq (eventually_of_mem (hΩ.mem_nhds hp)
      fun q hq ↦ ((isModifiedEikonalSolOn_iff F Ω u).mp hsol).2 q hq)
  have happ := congrArg (fun L : Spacetime n →L[ℝ] ℝ ↦ L (spacetimeBasis μ)) (hlhs.unique hrhs)
  simp only [sum_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul] at happ
  simp only [spacetimeHessianMatrix_apply, spacetimeBasis_zero, spacetimeBasis_succ, ← happ,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- `(-F'(u_t), 2 u_{x_1}, …, 2 u_{x_n})` lies in `ker (spacetimeHessianMatrix u p)`. -/
theorem spacetimeHessianMatrix_mulVec_zero_of_modifiedEikonal {F : ℝ → ℝ} {Ω : Set (Spacetime n)}
    {u : Spacetime n → ℝ} {p : Spacetime n} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hsol : IsModifiedEikonalSolOn F Ω u) (hp : p ∈ Ω)
    (hF : DifferentiableAt ℝ F (timeDeriv u p)) :
    (spacetimeHessianMatrix u p) *ᵥ
        Fin.cases (-deriv F (timeDeriv u p)) (fun a ↦ 2 * spaceDeriv a u p) = 0 := by
  ext μ; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cases_zero,
    Fin.cases_succ, Pi.zero_apply]
  rw [show (∑ a : Fin n, spacetimeHessianMatrix u p μ a.succ * (2 * spaceDeriv a u p)) =
      2 * (∑ a : Fin n, spaceDeriv a u p * spacetimeHessianMatrix u p μ a.succ) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring,
    sum_spaceDeriv_mul_spacetimeHessianMatrix_eq hΩ hu hsol hp hF μ]; ring

/-- If `F'(u_t) ≠ 0` or `∇_x u ≠ 0`, then `spacetimeHessianRank u p ≤ n`. -/
theorem spacetimeHessianRank_le_n_of_ne_zero {F : ℝ → ℝ} {Ω : Set (Spacetime n)}
    {u : Spacetime n → ℝ} {p : Spacetime n} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hsol : IsModifiedEikonalSolOn F Ω u) (hp : p ∈ Ω)
    (hF : DifferentiableAt ℝ F (timeDeriv u p))
    (hne : deriv F (timeDeriv u p) ≠ 0 ∨ ∃ a : Fin n, spaceDeriv a u p ≠ 0) :
    spacetimeHessianRank u p ≤ n := by
  let v : Fin (n + 1) → ℝ := Fin.cases (-deriv F (timeDeriv u p)) (fun a ↦ 2 * spaceDeriv a u p)
  have hvne : v ≠ 0 := fun h0 ↦ hne.elim (fun h ↦ absurd (congr_fun h0 0) (by simp [v, h]))
    fun ⟨a, ha⟩ ↦ absurd (congr_fun h0 a.succ) (by simp [v, ha])
  have hvker : v ∈ LinearMap.ker (spacetimeHessianMatrix u p).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact spacetimeHessianMatrix_mulVec_zero_of_modifiedEikonal hΩ hu hsol hp hF
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (spacetimeHessianMatrix u p).mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hvker⟩, by simpa using hvne⟩
  have hrk := (spacetimeHessianMatrix u p).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Matrix.rank,
    ← spacetimeHessianRank_def] at hrk; omega

/-- Unconditional bound `spacetimeHessianRank u p ≤ n` for `1 ≤ n` and `C^2` solutions. -/
theorem spacetimeHessianRank_le_n {F : ℝ → ℝ} {Ω : Set (Spacetime n)} {u : Spacetime n → ℝ}
    {p : Spacetime n} (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hsol : IsModifiedEikonalSolOn F Ω u) (hp : p ∈ Ω) : spacetimeHessianRank u p ≤ n := by
  by_contra hlt
  have hfull : (spacetimeHessianMatrix u p).rank = n + 1 := by
    have hle := Matrix.rank_le_width (spacetimeHessianMatrix u p)
    rw [spacetimeHessianRank_def] at hlt; omega
  let g : Spacetime n → Spacetime n := fun q ↦ (timeDeriv u q, spaceGradVec u q)
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := fun q hq ↦
    ((hu.contDiffAt (hΩ.mem_nhds hq)).fderiv_right (by norm_num)).contDiffWithinAt
  have hg1 : ContDiffOn ℝ 1 g Ω :=
    ((hfd.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : SpaceCoord n))))).prodMk
      (contDiffOn_spaceGradVec hΩ hu)).congr fun q hq ↦ Prod.ext (timeDeriv_eq_fderiv
        ((hu.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num))) rfl
  let L : Spacetime n →L[ℝ] Spacetime n := fderiv ℝ g p
  have hLconj : ∀ v,
      spacetimeEquivPi n (L v) = spacetimeHessianMatrix u p *ᵥ spacetimeEquivPi n v := by
    let L₀ : Spacetime n →L[ℝ] Spacetime n := ((fderiv ℝ (fderiv ℝ u) p).flip (1, 0)).prod
      (((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun a ↦ (fderiv ℝ (fderiv ℝ u) p).flip (0, spaceBasis a)))
    have hLeq : L = L₀ := ((hg1.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
      (by norm_num)).hasFDerivAt.unique ((hasFDerivAt_timeDeriv hΩ hu hp).prodMk
        (hasFDerivAt_spaceGradVec hΩ hu hp))
    have hsymm := isSymm_spacetimeHessianMatrix (hu.contDiffAt (hΩ.mem_nhds hp))
    intro v; ext μ
    rw [show L v = ∑ ν : Fin (n + 1), spacetimeEquivPi n v ν • L (spacetimeBasis ν) from by
      conv_lhs => rw [spacetime_eq_sum_spacetimeBasis v, map_sum]; simp only [map_smul],
      map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm (spacetimeEquivPi n v ν)]
    congr 1; rw [(congr_fun (congr_fun hsymm.eq μ) ν).symm]
    refine Fin.cases ?_ ?_ μ <;> simp [hLeq, L₀]
  obtain ⟨e, he⟩ := (isInvertible_of_conj_matrix_rank_eq (spacetimeEquivPi n) L
    (spacetimeHessianMatrix u p) hLconj).mpr hfull
  have hgAt := hg1.contDiffAt (hΩ.mem_nhds hp)
  have hd : HasFDerivAt g (e : Spacetime n →L[ℝ] Spacetime n) p :=
    he ▸ (hgAt.differentiableAt (by norm_num)).hasFDerivAt
  have himg : g '' Ω ∈ 𝓝 (g p) := by
    rw [← (hgAt.hasStrictFDerivAt hd (by norm_num)).map_nhds_eq_of_equiv]
    exact mem_map.mpr (mem_of_superset (hΩ.mem_nhds hp) (Set.subset_preimage_image g Ω))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp himg
  let a₀ : Fin n := ⟨0, hn⟩
  let c : ℝ := if 0 ≤ spaceDeriv a₀ u p then r / 2 else -(r / 2)
  have hdist : dist (timeDeriv u p, spaceGradVec u p + c • spaceBasis a₀) (g p) < r := by
    have hcnorm : ‖c • spaceBasis a₀‖ = r / 2 := by
      rw [norm_smul, spaceBasis_def, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      dsimp only [c]; split_ifs <;> simp [abs_of_pos (half_pos hr)]
    rw [dist_eq_norm, show (timeDeriv u p, spaceGradVec u p + c • spaceBasis a₀) - g p =
        (0, c • spaceBasis a₀) from by ext <;> simp [g],
      Prod.norm_mk, norm_zero, hcnorm, max_eq_right (half_pos hr).le]; linarith
  obtain ⟨q, hqΩ, hgq⟩ := hball hdist
  have hqt : timeDeriv u q = timeDeriv u p := congrArg Prod.fst hgq
  have hqx : spaceGradVec u q = spaceGradVec u p + c • spaceBasis a₀ := congrArg Prod.snd hgq
  have hsq : spaceGradNormSq u q = spaceGradNormSq u p := by
    rw [((isModifiedEikonalSolOn_iff F Ω u).mp hsol).2 q hqΩ,
      ((isModifiedEikonalSolOn_iff F Ω u).mp hsol).2 p hp, hqt]
  have hqa : ∀ a : Fin n, spaceDeriv a u q = spaceDeriv a u p + c * spaceBasis a₀ a := fun a ↦ by
    simpa [spaceGradVec_apply] using congrArg (fun v : SpaceCoord n ↦ v a) hqx
  have hdiff_sq : ∑ a : Fin n, ((spaceDeriv a u q) ^ 2 - (spaceDeriv a u p) ^ 2) = 0 := by
    simp only [Finset.sum_sub_distrib, ← spaceGradNormSq_def, hsq, sub_self]
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [hqa a, spaceBasis_apply, ha])
    (fun h ↦ absurd (Finset.mem_univ a₀) h), hqa a₀, spaceBasis_apply] at hdiff_sq
  simp only [↓reduceIte, mul_one] at hdiff_sq; dsimp only [c] at hdiff_sq
  split_ifs at hdiff_sq <;> nlinarith

end RankBound

/-! ### 2. Zero-rank affine general solutions -/

section AffineSolutions

variable {n : ℕ}

/-- Affine spacetime function `u(t, x) = c₀ t + ∑ a, cVec a * x_a + c`. -/
def affineSpacetimeFun (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ) (p : Spacetime n) : ℝ :=
  c₀ * p.1 + ∑ a : Fin n, cVec a * p.2 a + c

/-- Definitional unfolding of `affineSpacetimeFun`. -/
theorem affineSpacetimeFun_def (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ) (p : Spacetime n) :
    affineSpacetimeFun c₀ cVec c p = c₀ * p.1 + ∑ a : Fin n, cVec a * p.2 a + c := by rfl

/-- Evaluation of `affineSpacetimeFun c₀ cVec c` at `p`. -/
@[simp] theorem affineSpacetimeFun_apply (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ)
    (p : Spacetime n) :
    affineSpacetimeFun c₀ cVec c p = c₀ * p.1 + ∑ a : Fin n, cVec a * p.2 a + c := by rfl

private lemma hasFDerivAt_affineSpacetimeFun (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ)
    (p : Spacetime n) : HasFDerivAt (affineSpacetimeFun c₀ cVec c)
      (c₀ • ContinuousLinearMap.fst ℝ ℝ (SpaceCoord n) + ∑ a : Fin n, cVec a •
        ((EuclideanSpace.proj a).comp (ContinuousLinearMap.snd ℝ ℝ (SpaceCoord n)))) p :=
  ((((ContinuousLinearMap.fst ℝ ℝ (SpaceCoord n)).hasFDerivAt.const_mul c₀ (x := p)).fun_add
    (HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦ ((EuclideanSpace.proj a).comp
      (ContinuousLinearMap.snd ℝ ℝ (SpaceCoord n))).hasFDerivAt.const_mul (cVec a)
        (x := p))).fun_add (hasFDerivAt_const c p)).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ (affineSpacetimeFun_apply c₀ cVec c q).symm) |>.congr_fderiv
    (by simp)

/-- Smoothness (`C^∞`) of `affineSpacetimeFun c₀ cVec c`. -/
theorem contDiff_affineSpacetimeFun (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ) :
    ContDiff ℝ ∞ (affineSpacetimeFun c₀ cVec c) :=
  ((contDiff_const.mul contDiff_fst).add (ContDiff.sum fun a _ ↦ contDiff_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp contDiff_snd))).add contDiff_const

/-- Time partial derivative of `affineSpacetimeFun c₀ cVec c` is constantly `c₀`. -/
@[simp] theorem timeDeriv_affineSpacetimeFun (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ)
    (p : Spacetime n) : timeDeriv (affineSpacetimeFun c₀ cVec c) p = c₀ := by
  have h := hasFDerivAt_affineSpacetimeFun c₀ cVec c p
  rw [timeDeriv_eq_fderiv h.differentiableAt, h.fderiv]; simp

/-- Spatial partial derivative of `affineSpacetimeFun c₀ cVec c` along `a` is `cVec a`. -/
@[simp] theorem spaceDeriv_affineSpacetimeFun (a : Fin n) (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ)
    (p : Spacetime n) : spaceDeriv a (affineSpacetimeFun c₀ cVec c) p = cVec a := by
  have h := hasFDerivAt_affineSpacetimeFun c₀ cVec c p
  rw [spaceDeriv_eq_fderiv h.differentiableAt a, h.fderiv]; simp [spaceBasis_apply]

/-- Spatial gradient vector of `affineSpacetimeFun c₀ cVec c` is constantly `cVec`. -/
@[simp] theorem spaceGradVec_affineSpacetimeFun (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ)
    (p : Spacetime n) : spaceGradVec (affineSpacetimeFun c₀ cVec c) p = cVec := by ext a; simp

/-- Squared spatial gradient norm of `affineSpacetimeFun c₀ cVec c`. -/
@[simp] theorem spaceGradNormSq_affineSpacetimeFun (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ)
    (p : Spacetime n) :
    spaceGradNormSq (affineSpacetimeFun c₀ cVec c) p = ∑ a : Fin n, (cVec a) ^ 2 := by
  simp [spaceGradNormSq_def]

/-- Full spacetime Hessian matrix of `affineSpacetimeFun c₀ cVec c` is zero. -/
@[simp] theorem spacetimeHessianMatrix_affineSpacetimeFun (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ)
    (p : Spacetime n) : spacetimeHessianMatrix (affineSpacetimeFun c₀ cVec c) p = 0 := by
  have hc : HasFDerivAt (fderiv ℝ (affineSpacetimeFun c₀ cVec c))
      (0 : Spacetime n →L[ℝ] (Spacetime n →L[ℝ] ℝ)) p :=
    (hasFDerivAt_const (fderiv ℝ (affineSpacetimeFun c₀ cVec c) p) p).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ (hasFDerivAt_affineSpacetimeFun c₀ cVec c q).fderiv.trans
        (hasFDerivAt_affineSpacetimeFun c₀ cVec c p).fderiv.symm)
  ext μ ν; simp [hc.fderiv]

/-- Full spacetime Hessian rank of `affineSpacetimeFun c₀ cVec c` is zero. -/
theorem spacetimeHessianRank_affineSpacetimeFun (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ)
    (p : Spacetime n) : spacetimeHessianRank (affineSpacetimeFun c₀ cVec c) p = 0 := by
  simp [spacetimeHessianRank_def]

/-- Spatial Hessian rank of `affineSpacetimeFun c₀ cVec c` is zero. -/
theorem spatialHessianRank_affineSpacetimeFun (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ)
    (p : Spacetime n) : spatialHessianRank (affineSpacetimeFun c₀ cVec c) p = 0 := by
  have h := spatialHessianRank_le_spacetimeHessianRank (affineSpacetimeFun c₀ cVec c) p
  rw [spacetimeHessianRank_affineSpacetimeFun] at h; omega

/-- `affineSpacetimeFun c₀ cVec c` solves `u_a u_a = F(u_t)` iff `∑ a, (cVec a)^2 = F c₀`. -/
theorem isModifiedEikonalSolOn_affineSpacetimeFun_iff (F : ℝ → ℝ) (c₀ : ℝ) (cVec : SpaceCoord n)
    (c : ℝ) : IsModifiedEikonalSolOn F Set.univ (affineSpacetimeFun c₀ cVec c) ↔
      ∑ a : Fin n, (cVec a) ^ 2 = F c₀ := by
  rw [isModifiedEikonalSolOn_iff]; exact ⟨fun ⟨_, h⟩ ↦ by simpa using h 0 (mem_univ 0),
    fun heq ↦ ⟨((contDiff_affineSpacetimeFun c₀ cVec c).of_le (by norm_num)).contDiffOn,
      fun p _ ↦ by simp [heq]⟩⟩

/-- For `1 ≤ n`, a real affine solution with slope `c₀` exists if and only if `0 ≤ F c₀`. -/
theorem exists_affineSpacetimeFun_modifiedEikonalSol_iff {F : ℝ → ℝ} (hn : 1 ≤ n) (c₀ : ℝ) :
    (∃ (cVec : SpaceCoord n) (c : ℝ),
      IsModifiedEikonalSolOn F Set.univ (affineSpacetimeFun c₀ cVec c)) ↔ 0 ≤ F c₀ := by
  refine ⟨fun ⟨cVec, c, hsol⟩ ↦ (isModifiedEikonalSolOn_affineSpacetimeFun_iff F c₀ cVec c).mp
    hsol ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun hnn ↦ ?_⟩
  refine ⟨Real.sqrt (F c₀) • spaceBasis ⟨0, hn⟩, 0, ?_⟩
  rw [isModifiedEikonalSolOn_affineSpacetimeFun_iff, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)
    (fun a _ ha ↦ by simp [spaceBasis_apply, ha]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [spaceBasis_apply, Real.sq_sqrt hnn]

/-- On open connected `Ω`, `C^2` functions with zero spacetime Hessian have constant gradient. -/
theorem fderiv_eq_const_of_spacetimeHessianRank_zero {Ω : Set (Spacetime n)} {u : Spacetime n → ℝ}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hrank : ∀ p ∈ Ω, spacetimeHessianRank u p = 0) :
    ∃ (c₀ : ℝ) (cVec : SpaceCoord n), ∀ p ∈ Ω, timeDeriv u p = c₀ ∧ spaceGradVec u p = cVec := by
  have hfdiff : DifferentiableOn ℝ (fderiv ℝ u) Ω := fun p hp ↦ ((hu.contDiffAt
    (hΩ.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num) |>.differentiableWithinAt
  have hfzero : Ω.EqOn (fderiv ℝ (fderiv ℝ u)) 0 := fun p hp ↦ by
    have hmat0 := eq_zero_of_matrix_rank_eq_zero _
      (by simpa [spacetimeHessianRank_def] using hrank p hp)
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp only [Pi.zero_apply, zero_apply]
    conv_lhs => rw [spacetime_eq_sum_spacetimeBasis v, map_sum, sum_apply]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [map_smul, smul_apply, spacetime_eq_sum_spacetimeBasis w, map_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ν _ ↦ ?_)
    rw [map_smul, smul_eq_mul, (show fderiv ℝ (fderiv ℝ u) p (spacetimeBasis μ) (spacetimeBasis ν)
      = 0 from by simpa [spacetimeHessianMatrix_apply] using congr_fun (congr_fun hmat0 μ) ν),
      mul_zero]
  obtain ⟨L, hL⟩ := hΩ.exists_is_const_of_fderiv_eq_zero hconn.isPreconnected hfdiff hfzero
  refine ⟨L (1, 0), (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a ↦ L (0, spaceBasis a)), ?_⟩
  intro p hp; have hudiff := (hu.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)
  exact ⟨by rw [timeDeriv_eq_fderiv hudiff, hL p hp],
    by ext a; simp [spaceDeriv_eq_fderiv hudiff a, hL p hp]⟩

/-- Completeness of zero-rank affine solutions on open connected `Ω`: every `C^2` solution `u`
of `u_a u_a = F(u_t)` with zero spacetime Hessian equals `affineSpacetimeFun c₀ cVec c` on `Ω`. -/
theorem exists_eq_affineSpacetimeFun_of_spacetimeHessianRank_zero {F : ℝ → ℝ}
    {Ω : Set (Spacetime n)} {u : Spacetime n → ℝ} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hsol : IsModifiedEikonalSolOn F Ω u)
    (hrank : ∀ p ∈ Ω, spacetimeHessianRank u p = 0) :
    ∃ (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ),
      (∀ p ∈ Ω, u p = affineSpacetimeFun c₀ cVec c p) ∧
      ∑ a : Fin n, (cVec a) ^ 2 = F c₀ ∧ 0 ≤ F c₀ := by
  obtain ⟨c₀, cVec, hconst⟩ := fderiv_eq_const_of_spacetimeHessianRank_zero hΩ hconn hu hrank
  have hsp : ∀ q ∈ Ω, ∀ a : Fin n, spaceDeriv a u q = cVec a := fun q hq a ↦ by
    simpa [spaceGradVec_apply] using congrFun (congrArg (⇑) (hconst q hq).2) a
  have hdiff_sub : DifferentiableOn ℝ (fun p ↦ u p - affineSpacetimeFun c₀ cVec 0 p) Ω :=
    (hu.differentiableOn (by norm_num)).sub
      ((contDiff_affineSpacetimeFun c₀ cVec 0).differentiable (by simp)).differentiableOn
  have hfzero : Ω.EqOn (fderiv ℝ (fun p ↦ u p - affineSpacetimeFun c₀ cVec 0 p)) 0 :=
    fun p hp ↦ by
      have hudiff := (hu.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)
      have haffdiff := (hasFDerivAt_affineSpacetimeFun c₀ cVec 0 p).differentiableAt
      rw [fderiv_fun_sub hudiff haffdiff]; refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [fderiv_spacetime_apply hudiff, fderiv_spacetime_apply haffdiff,
        (hconst p hp).1, hsp p hp]
  obtain ⟨c, hc⟩ := hΩ.exists_is_const_of_fderiv_eq_zero hconn.isPreconnected hdiff_sub hfzero
  obtain ⟨p₀, hp₀⟩ := hconn.nonempty
  have hsol2 := ((isModifiedEikonalSolOn_iff F Ω u).mp hsol).2 p₀ hp₀
  have hdiff_c : ∀ p ∈ Ω, u p = affineSpacetimeFun c₀ cVec c p := fun p hp ↦ by
    linarith [hc p hp, affineSpacetimeFun_apply c₀ cVec 0 p,
      affineSpacetimeFun_apply c₀ cVec c p]
  exact ⟨c₀, cVec, c, hdiff_c,
    by simpa [spaceGradNormSq_def, (hconst p₀ hp₀).1, hsp p₀ hp₀] using hsol2,
    by rw [← (hconst p₀ hp₀).1, ← hsol2]; exact spaceGradNormSq_nonneg u p₀⟩

end AffineSolutions

/-! ### 3. General first-order contact transformation consistency -/

section ContactConsistency

/-- **General contact consistency criterion**: if `u' ∘ φ = C.newVal ∘ j¹u`
with `dφ_z` surjective and `dΦ = ∑ μ Φ_μ dφ_μ` on open `Ω`, `(C, u, u')` is contact-consistent. -/
theorem isContactConsistentOn_of_chainRule {m : ℕ} (C : FirstOrderContactMap m)
    {Ω : Set (Fin m → ℝ)} {u u' : (Fin m → ℝ) → ℝ} (hΩ : IsOpen Ω)
    (hφ : DifferentiableOn ℝ (fun z ↦ C.newCoord (jet1Ext u z)) Ω)
    (hsurj : ∀ z ∈ Ω, Function.Surjective (fderiv ℝ (fun w ↦ C.newCoord (jet1Ext u w)) z))
    (hu' : ∀ z ∈ Ω, DifferentiableAt ℝ u' (C.newCoord (jet1Ext u z)))
    (hval : ∀ z ∈ Ω, u' (C.newCoord (jet1Ext u z)) = C.newVal (jet1Ext u z))
    (hcontact : ∀ z ∈ Ω, ∀ ν : Fin m,
      spatialPartial ν (fun w ↦ C.newVal (jet1Ext u w)) z =
        ∑ μ : Fin m, C.newDeriv (jet1Ext u z) μ *
          spatialPartial ν (fun w ↦ C.newCoord (jet1Ext u w) μ) z) :
    IsContactConsistentOn C Ω u u' := by
  rw [isContactConsistentOn_iff]; refine ⟨hval, fun z hz μ₀ ↦ ?_⟩
  let φ : (Fin m → ℝ) → (Fin m → ℝ) := fun w ↦ C.newCoord (jet1Ext u w)
  have hφz : DifferentiableAt ℝ φ z := hφ.differentiableAt (hΩ.mem_nhds hz)
  have hval_diff : HasFDerivAt (fun w ↦ C.newVal (jet1Ext u w))
      ((fderiv ℝ u' (φ z)).comp (fderiv ℝ φ z)) z :=
    ((hu' z hz).hasFDerivAt.comp z hφz.hasFDerivAt).congr_of_eventuallyEq
      (eventually_of_mem (hΩ.mem_nhds hz) fun w hw ↦ (hval w hw).symm)
  obtain ⟨w, hw⟩ := hsurj z hz (Pi.single μ₀ 1); change (fderiv ℝ φ z) w = Pi.single μ₀ 1 at hw
  have hLw := congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L w) hval_diff.fderiv
  rw [ContinuousLinearMap.comp_apply, hw, ← spatialPartial_eq_fderiv μ₀ (hu' z hz),
    fderiv_eq_spatialPartial_sum hval_diff.differentiableAt] at hLw
  have hsum_w : ∀ μ : Fin m, ∑ ν : Fin m, w ν *
      spatialPartial ν (fun x ↦ C.newCoord (jet1Ext u x) μ) z = (fderiv ℝ φ z w) μ := fun μ ↦ by
    have hsp : ∀ ν : Fin m, spatialPartial ν (fun x ↦ C.newCoord (jet1Ext u x) μ) z =
        (fderiv ℝ φ z (Pi.single ν 1)) μ := fun ν ↦ spatialPartial_of_hasFDerivAt ν
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) μ).hasFDerivAt.comp z
        hφz.hasFDerivAt)
    simp_rw [hsp]; conv_rhs => rw [show w = ∑ ν : Fin m, w ν • (Pi.single ν (1 : ℝ) : Fin m → ℝ)
      from by ext k; simp [Pi.single_apply], map_sum]
    simp [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [← hLw]; simp only [mul_comm _ (w _), hcontact z hz, Finset.mul_sum]; rw [Finset.sum_comm]
  have hswap : ∀ μ : Fin m, (∑ ν : Fin m, w ν * (C.newDeriv (jet1Ext u z) μ *
      spatialPartial ν (fun x ↦ C.newCoord (jet1Ext u x) μ) z)) =
      C.newDeriv (jet1Ext u z) μ * (fderiv ℝ φ z w) μ := fun μ ↦ by
    rw [← hsum_w μ, Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
  simp_rw [hswap, hw]; simp [Pi.single_apply]

end ContactConsistency

/-! ### 4. Spatial Legendre transformation, transformed PDE, and linearization -/

section SpatialLegendre

variable {n : ℕ}

/-- For `C^2` `u` on open `Ω`, `legendreCoordMap u` is `C^1` on `Ω`. -/
theorem legendreCoordMap_contDiffOn {Ω : Set (Spacetime n)} {u : Spacetime n → ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) : ContDiffOn ℝ 1 (legendreCoordMap u) Ω :=
  (contDiffOn_fst.prodMk (contDiffOn_spaceGradVec hΩ hu)).congr fun p _ ↦
    Prod.ext (legendreCoordMap_fst u p) (legendreCoordMap_snd u p)

/-- `fderiv ℝ (legendreCoordMap u) p` is invertible iff `spatialHessianRank u p = n`. -/
theorem isInvertible_fderiv_legendreCoordMap_iff {Ω : Set (Spacetime n)} {u : Spacetime n → ℝ}
    {p : Spacetime n} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hp : p ∈ Ω) :
    (fderiv ℝ (legendreCoordMap u) p).IsInvertible ↔ spatialHessianRank u p = n := by
  let L₀ : Spacetime n →L[ℝ] Spacetime n := (ContinuousLinearMap.fst ℝ ℝ (SpaceCoord n)).prod
    (((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi fun a ↦ (fderiv ℝ (fderiv ℝ u) p).flip (0, spaceBasis a)))
  have hfd : HasFDerivAt (legendreCoordMap u) L₀ p :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_spaceGradVec hΩ hu hp)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦
        Prod.ext (legendreCoordMap_fst u q) (legendreCoordMap_snd u q))
  have hfst : ContinuousLinearMap.fst ℝ ℝ (SpaceCoord n) ∘L fderiv ℝ (legendreCoordMap u) p =
      ContinuousLinearMap.fst ℝ ℝ (SpaceCoord n) := by
    rw [hfd.fderiv]; exact ContinuousLinearMap.ext fun v ↦ by simp [L₀]
  rw [ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq hfst]
  let K : SpaceCoord n →L[ℝ] SpaceCoord n := ContinuousLinearMap.snd ℝ ℝ (SpaceCoord n) ∘L
    fderiv ℝ (legendreCoordMap u) p ∘L ContinuousLinearMap.inr ℝ ℝ (SpaceCoord n)
  have hsymm := isSymm_spatialHessianMatrix (hu.contDiffAt (hΩ.mem_nhds hp))
  have hKconj : ∀ w : SpaceCoord n, EuclideanSpace.equiv (Fin n) ℝ (K w) =
      spatialHessianMatrix u p *ᵥ EuclideanSpace.equiv (Fin n) ℝ w := fun w ↦ by
    ext a
    rw [show K w = ∑ b : Fin n, w b • K (spaceBasis b) from by
      conv_lhs => rw [spaceCoord_eq_sum_spaceBasis w, map_sum]; simp only [map_smul],
      map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm (w b)]
    congr 1; rw [(congr_fun (congr_fun hsymm.eq a) b).symm]; simp [K, hfd.fderiv, L₀]
  rw [spatialHessianRank_def]
  exact isInvertible_of_conj_matrix_rank_eq (EuclideanSpace.equiv (Fin n) ℝ) K
    (spatialHessianMatrix u p) hKconj

/-- If `u` is `C^2` on open `Ω` with `spatialHessianRank u p₀ = n`, `legendreCoordMap u` is a
local `C^1` `OpenPartialHomeomorph` around `p₀` inside `Ω`. -/
theorem exists_openPartialHomeomorph_legendreCoordMap {Ω : Set (Spacetime n)}
    {u : Spacetime n → ℝ} {p₀ : Spacetime n} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hp₀ : p₀ ∈ Ω) (hrank : spatialHessianRank u p₀ = n) :
    ∃ Θ : OpenPartialHomeomorph (Spacetime n) (Spacetime n),
      (Θ : Spacetime n → Spacetime n) = legendreCoordMap u ∧
      p₀ ∈ Θ.source ∧ Θ.source ⊆ Ω ∧ ContDiffOn ℝ 1 Θ.symm Θ.target := by
  obtain ⟨e, he⟩ := (isInvertible_fderiv_legendreCoordMap_iff hΩ hu hp₀).mpr hrank
  exact TauCeti.ContDiffOn.exists_openPartialHomeomorph
    (legendreCoordMap_contDiffOn hΩ hu) hΩ hp₀ le_rfl he

private lemma hasFDerivAt_legendreH_comp {Ω V : Set (Spacetime n)} {u : Spacetime n → ℝ}
    {invLeg : Spacetime n → Spacetime n} {q : Spacetime n} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hu : DifferentiableOn ℝ u Ω) (hinv : DifferentiableOn ℝ invLeg V)
    (hmap : ∀ r ∈ V, invLeg r ∈ Ω ∧ legendreCoordMap u (invLeg r) = r) (hq : q ∈ V) :
    HasFDerivAt (fun r ↦ legendreH u (invLeg r))
      ((-timeDeriv u (invLeg q)) • ContinuousLinearMap.fst ℝ ℝ (SpaceCoord n) +
        ∑ a : Fin n, (invLeg q).2 a • ((EuclideanSpace.proj a).comp
          (ContinuousLinearMap.snd ℝ ℝ (SpaceCoord n)))) q := by
  let fstC := ContinuousLinearMap.fst ℝ ℝ (SpaceCoord n)
  let sndC := ContinuousLinearMap.snd ℝ ℝ (SpaceCoord n)
  have hinv_diff := hinv.differentiableAt (hV.mem_nhds hq)
  have hu_diff := hu.differentiableAt (hΩ.mem_nhds (hmap q hq).1)
  have hsp : ∀ r ∈ V, ∀ a : Fin n, spaceDeriv a u (invLeg r) = r.2 a := fun r hr a ↦ by
    simpa [legendreCoordMap_snd, spaceGradVec_apply] using
      congrArg (fun p : Spacetime n ↦ p.2 a) (hmap r hr).2
  have heq : (fun r ↦ legendreH u (invLeg r)) =ᶠ[𝓝 q]
      (fun r ↦ (∑ a : Fin n, (invLeg r).2 a * r.2 a) - u (invLeg r)) :=
    eventually_of_mem (hV.mem_nhds hq) fun r hr ↦ by simp [legendreH_def, hsp r hr]
  have hf_inv_fst : fstC.comp (fderiv ℝ invLeg q) = fstC := by
    have h1 : HasFDerivAt (fun r ↦ (invLeg r).1) (fstC.comp (fderiv ℝ invLeg q)) q :=
      fstC.hasFDerivAt.comp q hinv_diff.hasFDerivAt
    have heqf : (fun r ↦ (invLeg r).1) =ᶠ[𝓝 q] Prod.fst := eventually_of_mem (hV.mem_nhds hq)
      fun r hr ↦ by simpa [legendreCoordMap_fst] using congrArg Prod.fst (hmap r hr).2
    rw [← h1.fderiv, heqf.fderiv_eq, hasFDerivAt_fst.fderiv]
  have hsum : HasFDerivAt (fun r ↦ ∑ a : Fin n, (invLeg r).2 a * r.2 a)
      (∑ a : Fin n, ((invLeg q).2 a • ((EuclideanSpace.proj a).comp sndC) +
        q.2 a • ((EuclideanSpace.proj a).comp (sndC.comp (fderiv ℝ invLeg q))))) q :=
    HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_mul
      (((EuclideanSpace.proj a).comp sndC).hasFDerivAt.comp q hinv_diff.hasFDerivAt)
      ((EuclideanSpace.proj a).comp sndC).hasFDerivAt
  refine (hsum.fun_sub (hu_diff.hasFDerivAt.comp q hinv_diff.hasFDerivAt)).congr_of_eventuallyEq
    heq |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv_fst : (fderiv ℝ invLeg q v).1 = v.1 := DFunLike.congr_fun hf_inv_fst v
  simp only [sndC, sub_apply, add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    coe_fst', coe_snd', PiLp.proj_apply, smul_eq_mul, fderiv_spacetime_apply hu_diff, hv_fst,
    hsp q hq, Finset.sum_add_distrib]; ring

/-- Time derivative `H_{y_0} = -u_t` of `H(q) = legendreH u (invLeg q)`. -/
theorem timeDeriv_legendreH_comp {Ω V : Set (Spacetime n)} {u : Spacetime n → ℝ}
    {invLeg : Spacetime n → Spacetime n} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hu : DifferentiableOn ℝ u Ω) (hinv : DifferentiableOn ℝ invLeg V)
    (hmap : ∀ r ∈ V, invLeg r ∈ Ω ∧ legendreCoordMap u (invLeg r) = r)
    {q : Spacetime n} (hq : q ∈ V) :
    timeDeriv (fun r ↦ legendreH u (invLeg r)) q = -timeDeriv u (invLeg q) := by
  have hfd := hasFDerivAt_legendreH_comp hΩ hV hu hinv hmap hq
  rw [timeDeriv_eq_fderiv hfd.differentiableAt, hfd.fderiv]; simp

/-- Spatial derivatives `H_{y_a} = x_a` of `H(q) = legendreH u (invLeg q)`. -/
theorem spaceDeriv_legendreH_comp {Ω V : Set (Spacetime n)} {u : Spacetime n → ℝ}
    {invLeg : Spacetime n → Spacetime n} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hu : DifferentiableOn ℝ u Ω) (hinv : DifferentiableOn ℝ invLeg V)
    (hmap : ∀ r ∈ V, invLeg r ∈ Ω ∧ legendreCoordMap u (invLeg r) = r)
    {q : Spacetime n} (hq : q ∈ V) (a : Fin n) :
    spaceDeriv a (fun r ↦ legendreH u (invLeg r)) q = (invLeg q).2 a := by
  have hfd := hasFDerivAt_legendreH_comp hΩ hV hu hinv hmap hq
  rw [spaceDeriv_eq_fderiv hfd.differentiableAt a, hfd.fderiv]; simp [spaceBasis_apply]

/-- `legendreContactMap n` is contact-consistent along `spacetimeEquivPi n '' Θ.source`. -/
theorem isContactConsistentOn_legendreContactMap {Ω : Set (Spacetime n)} {u : Spacetime n → ℝ}
    (hΩ : IsOpen Ω) (hu : DifferentiableOn ℝ u Ω)
    (Θ : OpenPartialHomeomorph (Spacetime n) (Spacetime n))
    (hΘ : (Θ : Spacetime n → Spacetime n) = legendreCoordMap u)
    (hΘs : Θ.source ⊆ Ω) (hinv : DifferentiableOn ℝ Θ.symm Θ.target) :
    let H : Spacetime n → ℝ := fun q ↦ legendreH u (Θ.symm q)
    IsContactConsistentOn (legendreContactMap n) (spacetimeEquivPi n '' Θ.source)
      (u ∘ (spacetimeEquivPi n).symm) (H ∘ (spacetimeEquivPi n).symm) := by
  intro H
  have hudiff : ∀ p ∈ Θ.source, DifferentiableAt ℝ u p := fun p hp ↦
    hu.differentiableAt (hΩ.mem_nhds (hΘs hp))
  have hsymm : ∀ p ∈ Θ.source, Θ.symm (legendreCoordMap u p) = p := fun p hp ↦ by
    simpa [hΘ] using Θ.left_inv hp
  have hmap : ∀ q ∈ Θ.target, Θ.symm q ∈ Ω ∧ legendreCoordMap u (Θ.symm q) = q := fun q hq ↦
    ⟨hΘs (Θ.map_target hq), hΘ ▸ Θ.right_inv hq⟩
  have hcoord_eq : ∀ p ∈ Θ.source, (legendreContactMap n).newCoord
      (jet1Ext (u ∘ (spacetimeEquivPi n).symm) (spacetimeEquivPi n p)) =
      spacetimeEquivPi n (legendreCoordMap u p) := fun p hp ↦ by
    ext μ; refine Fin.cases (by simp [jet1Ext_def]) (fun a ↦ ?_) μ
    simp [jet1Ext_def, spatialPartial_comp_spacetimeEquivPi (hudiff p hp) a.succ,
      spaceDeriv_eq_fderiv (hudiff p hp) a]
  rw [isContactConsistentOn_iff]; refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hcoord_eq p hp, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    simp [H, hsymm p hp, legendreH_def, jet1Ext_def,
      spatialPartial_comp_spacetimeEquivPi (hudiff p hp), spaceDeriv_eq_fderiv (hudiff p hp)]
  · rintro _ ⟨p, hp, rfl⟩ μ
    have hq : legendreCoordMap u p ∈ Θ.target := hΘ ▸ Θ.map_source hp
    have hHdiff := (hasFDerivAt_legendreH_comp hΩ Θ.open_target hu hinv hmap hq).differentiableAt
    rw [hcoord_eq p hp, spatialPartial_comp_spacetimeEquivPi hHdiff μ]
    refine Fin.cases (by
      rw [spacetimeBasis_zero, ← timeDeriv_eq_fderiv hHdiff,
        timeDeriv_legendreH_comp hΩ Θ.open_target hu hinv hmap hq, hsymm p hp]
      simp [jet1Ext_def, spatialPartial_comp_spacetimeEquivPi (hudiff p hp) 0,
        timeDeriv_eq_fderiv (hudiff p hp)]) (fun a ↦ by
      rw [spacetimeBasis_succ, ← spaceDeriv_eq_fderiv hHdiff a,
        spaceDeriv_legendreH_comp hΩ Θ.open_target hu hinv hmap hq a, hsymm p hp]
      simp [jet1Ext_def]) μ

/-- Repaired Legendre PDE `y_a y_a = F(-H_{y_0})` for `H(q) = legendreH u (invLeg q)`. -/
theorem legendre_transformed_eikonal_eq {F : ℝ → ℝ} {Ω V : Set (Spacetime n)}
    {u : Spacetime n → ℝ} {invLeg : Spacetime n → Spacetime n} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hsol : IsModifiedEikonalSolOn F Ω u) (hinv : DifferentiableOn ℝ invLeg V)
    (hmap : ∀ r ∈ V, invLeg r ∈ Ω ∧ legendreCoordMap u (invLeg r) = r)
    {q : Spacetime n} (hq : q ∈ V) :
    ∑ a : Fin n, (q.2 a) ^ 2 = F (-timeDeriv (fun r ↦ legendreH u (invLeg r)) q) := by
  obtain ⟨huc1, husol⟩ := (isModifiedEikonalSolOn_iff F Ω u).mp hsol
  rw [timeDeriv_legendreH_comp hΩ hV (huc1.differentiableOn (by norm_num)) hinv hmap hq, neg_neg,
    ← husol (invLeg q) (hmap q hq).1, spaceGradNormSq_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsnd := congrArg (fun p : Spacetime n ↦ p.2 a) (hmap q hq).2
  simpa [legendreCoordMap_snd, spaceGradVec_apply] using congrArg (· ^ 2) hsnd.symm

/-- Linearization: when `Φ (F (u_t)) = u_t`, `H_{y_0}(q) = -Φ(∑ a, (q.2 a)^2)`. -/
theorem legendre_linearized_timeDeriv_eq {F Φ : ℝ → ℝ} {Ω V : Set (Spacetime n)}
    {u : Spacetime n → ℝ} {invLeg : Spacetime n → Spacetime n} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hsol : IsModifiedEikonalSolOn F Ω u) (hinv : DifferentiableOn ℝ invLeg V)
    (hmap : ∀ r ∈ V, invLeg r ∈ Ω ∧ legendreCoordMap u (invLeg r) = r)
    (hΦ : ∀ p ∈ Ω, Φ (F (timeDeriv u p)) = timeDeriv u p) {q : Spacetime n} (hq : q ∈ V) :
    timeDeriv (fun r ↦ legendreH u (invLeg r)) q = -Φ (∑ a : Fin n, (q.2 a) ^ 2) := by
  have hu_diff := ((isModifiedEikonalSolOn_iff F Ω u).mp hsol).1.differentiableOn (by norm_num)
  rw [legendre_transformed_eikonal_eq hΩ hV hsol hinv hmap hq,
    timeDeriv_legendreH_comp hΩ hV hu_diff hinv hmap hq, neg_neg, hΦ (invLeg q) (hmap q hq).1]

/-- Integration on vertically convex open `V`: `H(y_0, y) = -y_0 Φ(∑ a, (y a)^2) - Ψ(-y)` and
`u(invLeg(t, -τ)) = -∑ a, (invLeg(t, -τ)).2 a * τ a + t Φ(∑ a, (τ a)^2) + Ψ τ`. -/
theorem exists_legendre_linearized_eq {F Φ : ℝ → ℝ} {Ω V : Set (Spacetime n)}
    {u : Spacetime n → ℝ} {invLeg : Spacetime n → Spacetime n} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hconv : ∀ y : SpaceCoord n, Convex ℝ {t : ℝ | (t, y) ∈ V})
    (hsol : IsModifiedEikonalSolOn F Ω u) (hinv : DifferentiableOn ℝ invLeg V)
    (hmap : ∀ r ∈ V, invLeg r ∈ Ω ∧ legendreCoordMap u (invLeg r) = r)
    (hΦ : ∀ p ∈ Ω, Φ (F (timeDeriv u p)) = timeDeriv u p) :
    ∃ Ψ : SpaceCoord n → ℝ,
      (∀ q ∈ V, legendreH u (invLeg q) = -q.1 * Φ (∑ a : Fin n, (q.2 a) ^ 2) - Ψ (-q.2)) ∧
      (∀ t : ℝ, ∀ τ : SpaceCoord n, (t, -τ) ∈ V →
        u (invLeg (t, -τ)) =
          -(∑ a : Fin n, (invLeg (t, -τ)).2 a * τ a) + t * Φ (∑ a : Fin n, (τ a) ^ 2) + Ψ τ) := by
  let H : Spacetime n → ℝ := fun q ↦ legendreH u (invLeg q)
  have hu_diff := ((isModifiedEikonalSolOn_iff F Ω u).mp hsol).1.differentiableOn (by norm_num)
  have hconst_y : ∀ y : SpaceCoord n, ∃ c_y : ℝ,
      ∀ t : ℝ, (t, y) ∈ V → H (t, y) = -t * Φ (∑ a : Fin n, (y a) ^ 2) - c_y := fun y ↦ by
    let g : ℝ → ℝ := fun t ↦ H (t, y) + t * Φ (∑ a : Fin n, (y a) ^ 2)
    have hgderiv : ∀ t ∈ {t : ℝ | (t, y) ∈ V}, HasDerivAt g 0 t := fun t ht ↦ by
      have hHd := (hasFDerivAt_legendreH_comp hΩ hV hu_diff hinv hmap ht).differentiableAt
      have hline : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : SpaceCoord n)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      have hHline : HasDerivAt (fun s : ℝ ↦ H (s, y)) (timeDeriv H (t, y)) t :=
        (timeDeriv_eq_fderiv hHd).symm ▸ (hHd.hasFDerivAt.comp_hasDerivAt t hline :
          HasDerivAt (H ∘ fun s : ℝ ↦ (s, y)) _ t)
      exact (by rw [one_mul, legendre_linearized_timeDeriv_eq hΩ hV hsol hinv hmap hΦ ht]; ring :
        timeDeriv H (t, y) + 1 * Φ (∑ a : Fin n, (y a) ^ 2) = 0) ▸
          hHline.add ((hasDerivAt_id t).mul_const (Φ (∑ a : Fin n, (y a) ^ 2)))
    obtain ⟨a, ha⟩ := (hV.preimage (continuous_id.prodMk continuous_const)
      ).exists_is_const_of_deriv_eq_zero (hconv y).isPreconnected
      (fun t ht ↦ (hgderiv t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ (hgderiv t ht).deriv
    exact ⟨-a, fun t ht ↦ by linarith [ha t ht]⟩
  choose c hc using hconst_y
  refine ⟨fun τ ↦ c (-τ), fun q hq ↦ by simpa using hc q.2 q.1 hq, fun t τ htτ ↦ ?_⟩
  have hH := hc (-τ) t htτ
  have hsp : ∀ a : Fin n, spaceDeriv a u (invLeg (t, -τ)) = -τ a := fun a ↦ by
    simpa [legendreCoordMap_snd, spaceGradVec_apply] using
      congrArg (fun p : Spacetime n ↦ p.2 a) (hmap (t, -τ) htτ).2
  simp only [H, legendreH_def, hsp, mul_neg, Finset.sum_neg_distrib, PiLp.neg_apply, neg_sq] at hH
  linarith

/-- Explicit counterexample showing the un-negated Legendre PDE `y_a y_a = F(H_{y_0})` fails for
a smooth full-spatial-rank solution (`F = id`, `n = 1`, `u(t, x) = -x^2 / (2(1 + 2t))`). -/
theorem legendre_unnegated_pde_counterexample :
    ∃ (F : ℝ → ℝ) (Ω V : Set (Spacetime 1)) (u : Spacetime 1 → ℝ)
      (invLeg : Spacetime 1 → Spacetime 1) (q₀ : Spacetime 1),
      IsOpen Ω ∧ IsOpen V ∧ ContDiffOn ℝ 2 u Ω ∧ IsModifiedEikonalSolOn F Ω u ∧
      (∀ p ∈ Ω, spatialHessianRank u p = 1) ∧ DifferentiableOn ℝ invLeg V ∧
      (∀ q ∈ V, invLeg q ∈ Ω ∧ legendreCoordMap u (invLeg q) = q) ∧ q₀ ∈ V ∧
      let H : Spacetime 1 → ℝ := fun q ↦ legendreH u (invLeg q)
      ∑ a : Fin 1, (q₀.2 a) ^ 2 = F (-timeDeriv H q₀) ∧
      ∑ a : Fin 1, (q₀.2 a) ^ 2 ≠ F (timeDeriv H q₀) := by
  let F : ℝ → ℝ := id
  let Ω : Set (Spacetime 1) := {p | 0 < 1 + 2 * p.1}
  let u : Spacetime 1 → ℝ := fun p ↦ -(p.2 0) ^ 2 / (2 * (1 + 2 * p.1))
  let invLeg : Spacetime 1 → Spacetime 1 := fun q ↦ (q.1, (-(1 + 2 * q.1)) • q.2)
  let q₀ : Spacetime 1 := (0, spaceBasis 0)
  let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hΩopen : IsOpen Ω :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_fst))
  have hden_ne : ∀ p ∈ Ω, 2 * (1 + 2 * p.1) ≠ 0 :=
    fun p hp ↦ by linarith [show 0 < 1 + 2 * p.1 from hp]
  have hu_cd : ContDiffOn ℝ 2 u Ω := (((π₀.contDiff.comp contDiff_snd).pow 2).neg.contDiffOn).div
    (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_fst))).contDiffOn hden_ne
  have htime : ∀ p ∈ Ω, timeDeriv u p = (p.2 0) ^ 2 / (1 + 2 * p.1) ^ 2 := fun p hp ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (1 + 2 * s)) 4 p.1 :=
      (((hasDerivAt_id p.1).const_mul 2).const_add 1).const_mul 2 |>.congr_deriv (by ring)
    rw [timeDeriv_def, ((hasDerivAt_const p.1 (-(p.2 0) ^ 2)).fun_div hlin (hden_ne p hp)).deriv]
    field_simp [(show 0 < 1 + 2 * p.1 from hp).ne']; ring
  have hslice_fd : ∀ t : ℝ, 1 + 2 * t ≠ 0 → ∀ y : SpaceCoord 1,
      HasFDerivAt (fun z : SpaceCoord 1 ↦ u (t, z)) ((-y 0 / (1 + 2 * t)) • π₀) y :=
    fun t ht y ↦ by
      refine (((HasFDerivAt.fun_mul (π₀.hasFDerivAt (x := y)) π₀.hasFDerivAt).const_mul
        (-1 / (2 * (1 + 2 * t)))).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
          simp only [u, sq, π₀, PiLp.proj_apply]; ring)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, add_apply, π₀, PiLp.proj_apply, smul_eq_mul]; field_simp [ht]; ring
  have hspace : ∀ p ∈ Ω, spaceDeriv (0 : Fin 1) u p = -p.2 0 / (1 + 2 * p.1) := fun p hp ↦ by
    rw [spaceDeriv_def, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      (hslice_fd p.1 (show 0 < 1 + 2 * p.1 from hp).ne' p.2).fderiv]; simp [π₀]
  have husol : IsModifiedEikonalSolOn F Ω u := (isModifiedEikonalSolOn_iff F Ω u).mpr
    ⟨hu_cd.of_le (by norm_num), fun p hp ↦ by
      rw [spaceGradNormSq_def, Fin.sum_univ_one, htime p hp, hspace p hp]; simp [F, div_pow]⟩
  have hurank : ∀ p ∈ Ω, spatialHessianRank u p = 1 := fun p hp ↦ by
    have hfd2 : HasFDerivAt (fderiv ℝ (fun z : SpaceCoord 1 ↦ u (p.1, z)))
        ((-1 / (1 + 2 * p.1)) • ContinuousLinearMap.smulRight π₀ π₀) p.2 := by
      rw [show fderiv ℝ (fun z : SpaceCoord 1 ↦ u (p.1, z)) = fun z ↦
          (-1 / (1 + 2 * p.1)) • (π₀ z • π₀) from funext fun z ↦
        ContinuousLinearMap.ext fun v ↦ by
          simp only [(hslice_fd p.1 (show 0 < 1 + 2 * p.1 from hp).ne' z).fderiv, smul_apply,
            π₀, PiLp.proj_apply, smul_eq_mul]; ring]
      exact (π₀.hasFDerivAt.smul_const π₀).const_smul (-1 / (1 + 2 * p.1))
    have h00 : spatialHessianMatrix u p 0 0 = -1 / (1 + 2 * p.1) := by
      rw [spatialHessianMatrix_apply, ← TauCeti.fderiv_fderiv_slice_right_apply
        (hu_cd.contDiffAt (hΩopen.mem_nhds hp)), hfd2.fderiv]; simp [π₀, spaceBasis_apply]
    exact Nat.le_antisymm (spatialHessianRank_le_n u p) (Nat.pos_of_ne_zero fun hzero ↦
      div_ne_zero (by norm_num) (show 0 < 1 + 2 * p.1 from hp).ne' <| h00 ▸ congr_fun (congr_fun
        (eq_zero_of_matrix_rank_eq_zero (spatialHessianMatrix u p)
          (by simpa [spatialHessianRank_def] using hzero)) 0) 0)
  have hinv_diff : DifferentiableOn ℝ invLeg Ω := (differentiable_fst.prodMk
    ((differentiable_const (1 : ℝ) |>.add (differentiable_fst.const_mul 2)).neg.smul
      differentiable_snd)).differentiableOn
  have hmap : ∀ q ∈ Ω, invLeg q ∈ Ω ∧ legendreCoordMap u (invLeg q) = q := fun q hq ↦ by
    refine ⟨hq, Prod.ext (legendreCoordMap_fst u (invLeg q)) ?_⟩
    rw [legendreCoordMap_snd]; ext a; fin_cases a; dsimp
    rw [spaceGradVec_apply, hspace (invLeg q) hq]
    simp only [invLeg, PiLp.smul_apply, smul_eq_mul]
    field_simp [(show 0 < 1 + 2 * q.1 from hq).ne']
  refine ⟨F, Ω, Ω, u, invLeg, q₀, hΩopen, hΩopen, hu_cd, husol, hurank, hinv_diff, hmap,
    by simp [Ω, q₀], ?_⟩
  have htq₀ : timeDeriv (fun r ↦ legendreH u (invLeg r)) q₀ = -1 := by
    rw [timeDeriv_legendreH_comp hΩopen hΩopen (hu_cd.differentiableOn (by norm_num)) hinv_diff
      hmap (by simp [Ω, q₀]), htime (invLeg q₀) (by simp [Ω, invLeg, q₀])]
    simp [invLeg, q₀, spaceBasis_apply]
  dsimp only; rw [show ∑ a : Fin 1, (q₀.2 a) ^ 2 = 1 by simp [q₀, spaceBasis_apply], htq₀]
  simp only [F, id_eq, neg_neg]; norm_num

end SpatialLegendre

end Papers.arxiv_2412_09636

end
