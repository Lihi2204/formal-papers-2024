module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Boolakee, Martin Geier, Laura De
   Lorenzis, "Lattice Boltzmann for linear elastodynamics: periodic problems and Dirichlet
   boundary conditions", arXiv:2408.01081, https://arxiv.org/abs/2408.01081, DOI:
   https://doi.org/10.1016/j.cma.2024.117469. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01081.VectorialLBM

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor

/-!
# Asymptotic Consistency Analysis and Second-Order Consistent Initialization

standard Lean axioms formalization of Section 4.1 (`\label{sec:analysis}`) and Section 4.2
(`\label{sec:ic}`) of Oliver Boolakee, Martin Geier, and Laura De Lorenzis, *Lattice Boltzmann for
linear elastodynamics: periodic problems and Dirichlet boundary conditions* (`arXiv:2408.01081`).

## Main declarations

- Convective derivatives (`Elastodynamics`): `convDeriv`, `convDeriv_def`, `convDeriv_apply`,
  `convDeriv_add`, `convDeriv_sub`, `convDeriv_const_smul`, `convDeriv_congr_nhds`,
  `convDeriv_proj`, `convDeriv_eq_fderiv`, `convDeriv2`, `convDeriv2_def`, `convDeriv2_apply`,
  `convDeriv2_eq_expanded`, `convDeriv_equilPop`, `convDeriv2_equilPop`, `sum_convDeriv`,
  `sum_convDeriv_equilPop`.
- Asymptotic expansion & truncation (`Elastodynamics`): `asympMacro0`, `asympMacro1`, `asympMacro2`,
  `asympExpand2`, `numState_asympExpand2`, `equilPop_asympExpand2`, `lbeStepResidual`,
  `lbeStepResidual_eq_zero_iff`, `order0Residual`, `order1Residual`, `order2Residual`,
  `lbeStepResidual_asympExpand2_eq`, `exists_norm_lbeStepResidual_asympExpand2_le`.
- Interior hierarchy (`Elastodynamics`): `order0Residual_eq_zero_iff`,
  `order1Residual_eq_zero_iff_two`, `order2Residual_eq_zero_iff_two`,
  `sum_equilPop_asympMacro1_sub`, `sum_equilPop_asympMacro2_sub`,
  `isFirstOrderSol_asympMacro0_of_order01`, `isFirstOrderSol_asympMacro1_of_order012`.
- Consistent initialization & witness (`Elastodynamics`): `asymp_ic1_eq`, `asymp_ic1_mod_eq`,
  `initPopOrder1`, `initPop_eq_equilPop_add_smul`, `sum_initPopOrder1`,
  `initPop_second_order_consistent_of_eq`, `initPop_second_order_consistent_of_order01`,
  `asympMacro_eq_of_forall_dt_eq_initPop`, `exists_nonzero_asymptotic_consistency_witness`.

## Source correspondence

- `main.tex`, `\label{sec:analysis}`:
  - Proposition `\label{prop:consistency_interior}`, `\label{eq:formal}`: `asympMacro0`,
    `asympMacro1`, `asympMacro2`, `asympExpand2`, `numState_asympExpand2`, `equilPop_asympExpand2`,
    `lbeStepResidual`, `lbeStepResidual_asympExpand2_eq`,
    `exists_norm_lbeStepResidual_asympExpand2_le`.
  - `\label{eq:order0}`–`\label{eq:eqpde2}`: `order0Residual`, `order1Residual`, `order2Residual`,
    `convDeriv2_eq_expanded`, `order0Residual_eq_zero_iff`, `order1Residual_eq_zero_iff_two`,
    `order2Residual_eq_zero_iff_two`, `sum_equilPop_asympMacro1_sub`,
    `isFirstOrderSol_asympMacro0_of_order01`, `isFirstOrderSol_asympMacro1_of_order012`.
- `main.tex`, `\label{sec:ic}` (`\label{eq:asymp_ic0}`–
  `\label{eq:asymp_ic1_mod}`): `asymp_ic1_eq`, `asymp_ic1_mod_eq`, `initPopOrder1`,
  `initPop_eq_equilPop_add_smul`, `initPop_second_order_consistent_of_eq`,
  `initPop_second_order_consistent_of_order01`, `asympMacro_eq_of_forall_dt_eq_initPop`.

## Formalization notes: None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2408_01081.Elastodynamics
open Filter Set
open scoped BigOperators InnerProductSpace Topology

/-! ### 1. Directional Convective Derivatives -/

section ConvectiveDerivatives
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable (c : ℝ) (d : VelDir) (h : EuclideanSpace ℝ (Fin 2) × ℝ → E)
  (p : EuclideanSpace ℝ (Fin 2) × ℝ)

/-- Directional convective derivative `∂_t h + (c i) • ∂_x h + (c j) • ∂_y h` at `p`. -/
def convDeriv : E :=
  partialT h p + (c * (d.ix : ℝ)) • partialX h p + (c * (d.jy : ℝ)) • partialY h p
theorem convDeriv_def : convDeriv c d h = fun p ↦
    partialT h p + (c * (d.ix : ℝ)) • partialX h p + (c * (d.jy : ℝ)) • partialY h p := rfl
@[simp, grind =] theorem convDeriv_apply : convDeriv c d h p =
    partialT h p + (c * (d.ix : ℝ)) • partialX h p + (c * (d.jy : ℝ)) • partialY h p := rfl

/-- Second-order directional convective derivative `(∂_t + c_{ij} · ∇)² h` at `p`. -/
def convDeriv2 : E := convDeriv c d (convDeriv c d h) p
theorem convDeriv2_def : convDeriv2 c d h = fun p ↦ convDeriv c d (convDeriv c d h) p := rfl
@[simp, grind =] theorem convDeriv2_apply :
    convDeriv2 c d h p = convDeriv c d (convDeriv c d h) p := rfl

end

private lemma partial_sum_velDir {f : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hf : ∀ d : VelDir, DifferentiableAt ℝ (fun q ↦ f q d) p) :
    partialT (fun q ↦ ∑ d : VelDir, f q d) p = ∑ d : VelDir, partialT (fun q ↦ f q d) p ∧
    partialX (fun q ↦ ∑ d : VelDir, f q d) p = ∑ d : VelDir, partialX (fun q ↦ f q d) p ∧
    partialY (fun q ↦ ∑ d : VelDir, f q d) p = ∑ d : VelDir, partialY (fun q ↦ f q d) p := by
  have hsum : HasFDerivAt (fun q ↦ ∑ d : VelDir, f q d)
      (∑ d : VelDir, fderiv ℝ (fun q ↦ f q d) p) p := by
    simpa only [Finset.sum_fn] using
      HasFDerivAt.fun_sum (u := Finset.univ) fun d _ ↦ (hf d).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [partialT_apply, partialX_apply, partialY_apply, hsum.fderiv, sum_apply]

section
variable (c : ℝ) (d : VelDir)

/-- Additivity of `convDeriv` for differentiable functions at `p`. -/
theorem convDeriv_add {f g : EuclideanSpace ℝ (Fin 2) × ℝ → E} {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    convDeriv c d (fun q ↦ f q + g q) p = convDeriv c d f p + convDeriv c d g p := by
  simp only [convDeriv_apply, partialT_apply, partialX_apply, partialY_apply,
    fderiv_fun_add hf hg, add_apply, smul_add]; abel

/-- Subtraction rule for `convDeriv` on differentiable functions at `p`. -/
theorem convDeriv_sub {f g : EuclideanSpace ℝ (Fin 2) × ℝ → E} {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    convDeriv c d (fun q ↦ f q - g q) p = convDeriv c d f p - convDeriv c d g p := by
  simp only [convDeriv_apply, partialT_apply, partialX_apply, partialY_apply,
    fderiv_fun_sub hf hg, sub_apply, smul_sub]; abel

/-- Scalar homogeneity of `convDeriv` for differentiable functions at `p`. -/
theorem convDeriv_const_smul (a : ℝ) {h : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hh : DifferentiableAt ℝ h p) :
    convDeriv c d (fun q ↦ a • h q) p = a • convDeriv c d h p := by
  simp only [convDeriv_apply, partialT_const_smul a hh, partialX_const_smul a hh,
    partialY_const_smul a hh, smul_add, smul_comm _ a]

/-- Locality of `convDeriv` under agreement on a neighborhood of `p`. -/
theorem convDeriv_congr_nhds {f g : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (h : f =ᶠ[𝓝 p] g) :
    convDeriv c d f p = convDeriv c d g p := by
  simp only [convDeriv_apply, partialT_congr_nhds h, partialX_congr_nhds h, partialY_congr_nhds h]

/-- Commutation of `convDeriv` with coordinate projection on `EuclideanSpace ℝ (Fin m)`. -/
theorem convDeriv_proj {m : ℕ} {u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (k : Fin m) (hu : DifferentiableAt ℝ u p) :
    convDeriv c d (fun q ↦ u q k) p = convDeriv c d u p k := by
  simp only [convDeriv_apply, partialT_proj k hu, partialX_proj k hu, partialY_proj k hu,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- `convDeriv c d h p` equals the directional Fréchet derivative along `(microVel c d, 1)`. -/
theorem convDeriv_eq_fderiv {h : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hh : DifferentiableAt ℝ h p) :
    convDeriv c d h p = fderiv ℝ h p (microVel c d, 1) := by
  have hv : (microVel c d, (1 : ℝ)) =
      dirT + (c * (d.ix : ℝ)) • dirX + (c * (d.jy : ℝ)) • dirY := by
    ext i
    · fin_cases i <;>
        simp [microVel_apply, dirT_fst, dirX_fst, dirY_fst, dirSpaceX_apply, dirSpaceY_apply]
    · simp [dirT_snd, dirX_snd, dirY_snd]
  rw [convDeriv_apply, partialT_apply, partialX_apply, partialY_apply, hh.hasFDerivAt.fderiv,
    hv, map_add, map_add, map_smul, map_smul]

/-- Regularity preservation for `convDeriv` under `ContDiffAt`. -/
theorem ContDiffAt.convDeriv {n m : WithTop ℕ∞} {h : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hh : ContDiffAt ℝ n h p) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (convDeriv c d h) p := by
  rw [convDeriv_def]
  exact ((ContDiffAt.partialT hh hm).add (contDiffAt_const.smul (ContDiffAt.partialX hh hm))).add
    (contDiffAt_const.smul (ContDiffAt.partialY hh hm))

/-- Regularity preservation for `convDeriv` on open sets under `ContDiffOn`. -/
theorem ContDiffOn.convDeriv {n m : WithTop ℕ∞} {h : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hh : ContDiffOn ℝ n h S) (hS : IsOpen S)
    (hm : m + 1 ≤ n) : ContDiffOn ℝ m (convDeriv c d h) S :=
  fun _ hp ↦ (ContDiffAt.convDeriv c d (hh.contDiffAt (hS.mem_nhds hp)) hm).contDiffWithinAt

end

/-- Expansion of `convDeriv2` for `C²` functions using Schwarz symmetries and `d.ix * d.jy = 0`. -/
theorem convDeriv2_eq_expanded (c : ℝ) (d : VelDir) {h : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hh : ContDiffAt ℝ 2 h p) :
    convDeriv2 c d h p = partialT (partialT h) p + (2 * c * (d.ix : ℝ)) • partialT (partialX h) p +
      (2 * c * (d.jy : ℝ)) • partialT (partialY h) p +
      (c ^ 2 * (d.ix : ℝ) ^ 2) • partialX (partialX h) p +
      (c ^ 2 * (d.jy : ℝ) ^ 2) • partialY (partialY h) p := by
  have ht := (ContDiffAt.partialT hh (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hx := (ContDiffAt.partialX hh (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hy := (ContDiffAt.partialY hh (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcross : (c * (d.ix : ℝ)) * (c * (d.jy : ℝ)) = 0 := by
    have hij : (d.ix : ℝ) * (d.jy : ℝ) = 0 := by exact_mod_cast VelDir.ix_mul_jy d
    rw [show (c * (d.ix : ℝ)) * (c * (d.jy : ℝ)) = c ^ 2 * ((d.ix : ℝ) * (d.jy : ℝ)) by ring,
      hij, mul_zero]
  have hx' : DifferentiableAt ℝ (fun q ↦ (c * (d.ix : ℝ)) • partialX h q) p := hx.const_smul _
  have hy' : DifferentiableAt ℝ (fun q ↦ (c * (d.jy : ℝ)) • partialY h q) p := hy.const_smul _
  rw [convDeriv2_apply]
  change convDeriv c d (fun q ↦ (partialT h q + (c * (d.ix : ℝ)) • partialX h q) +
    (c * (d.jy : ℝ)) • partialY h q) p = _
  rw [convDeriv_add c d (ht.fun_add hx') hy', convDeriv_add c d ht hx',
    convDeriv_const_smul c d _ hx, convDeriv_const_smul c d _ hy]
  simp only [convDeriv_apply, smul_add, smul_smul, partialX_partialT_eq hh,
    partialY_partialT_eq hh, partialX_partialY_eq hh]
  rw [mul_comm (c * (d.jy : ℝ)) (c * (d.ix : ℝ)), hcross, zero_smul, add_zero,
    show (c * (d.ix : ℝ)) * (c * (d.ix : ℝ)) = c ^ 2 * (d.ix : ℝ) ^ 2 by ring,
    show (c * (d.jy : ℝ)) * (c * (d.jy : ℝ)) = c ^ 2 * (d.jy : ℝ) ^ 2 by ring]
  calc _ = partialT (partialT h) p + ((c * (d.ix : ℝ)) • partialT (partialX h) p +
        (c * (d.ix : ℝ)) • partialT (partialX h) p) + ((c * (d.jy : ℝ)) • partialT (partialY h) p +
        (c * (d.jy : ℝ)) • partialT (partialY h) p) +
      (c ^ 2 * (d.ix : ℝ) ^ 2) • partialX (partialX h) p +
      (c ^ 2 * (d.jy : ℝ) ^ 2) • partialY (partialY h) p := by abel
    _ = _ := by simp only [← add_smul,
      show c * (d.ix : ℝ) + c * (d.ix : ℝ) = 2 * c * (d.ix : ℝ) by ring,
      show c * (d.jy : ℝ) + c * (d.jy : ℝ) = 2 * c * (d.jy : ℝ) by ring]

end ConvectiveDerivatives

section EquilConvective
private def fluxXCLM (cK cMu : ℝ) : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  ((fluxMatX cK cMu).toEuclideanLin).toContinuousLinearMap
private def fluxYCLM (cK cMu : ℝ) : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  ((fluxMatY cK cMu).toEuclideanLin).toContinuousLinearMap
private def equilPopCLM (cK cMu c : ℝ) (d : VelDir) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  (1 / 4 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (2 / c) • ((d.ix : ℝ) • fluxXCLM cK cMu + (d.jy : ℝ) • fluxYCLM cK cMu))
private lemma equilPop_eq_clm (cK cMu c : ℝ) (d : VelDir) (U : EuclideanSpace ℝ (Fin 5)) :
    equilPop cK cMu c U d = equilPopCLM cK cMu c d U := by
  rw [equilPop_def, fluxX_eq_toEuclideanLin, fluxY_eq_toEuclideanLin]; rfl
private lemma partial_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → E} {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hU : DifferentiableAt ℝ U p) (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    fderiv ℝ (fun q ↦ L (U q)) p v = L (fderiv ℝ U p v) := by
  change fderiv ℝ (L ∘ U) p v = L (fderiv ℝ U p v)
  rw [(L.hasFDerivAt.comp p hU.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

/-- Commutation of `convDeriv` with the linear equilibrium map `equilPop`. -/
theorem convDeriv_equilPop (cK cMu c : ℝ) (d d' : VelDir)
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hU : DifferentiableAt ℝ U p) :
    convDeriv c d (fun q ↦ equilPop cK cMu c (U q) d') p =
      equilPop cK cMu c (convDeriv c d U p) d' := by
  simp_rw [equilPop_eq_clm]
  rw [convDeriv_eq_fderiv c d (by
      change DifferentiableAt ℝ (equilPopCLM cK cMu c d' ∘ U) p
      exact (equilPopCLM cK cMu c d').differentiableAt.comp p hU),
    convDeriv_eq_fderiv c d hU, partial_comp_clm _ hU]

/-- Commutation of `convDeriv2` with `equilPop` for `C²` state fields. -/
theorem convDeriv2_equilPop (cK cMu c : ℝ) (d d' : VelDir)
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hU : ContDiffAt ℝ 2 U p) :
    convDeriv2 c d (fun q ↦ equilPop cK cMu c (U q) d') p =
      equilPop cK cMu c (convDeriv2 c d U p) d' := by
  obtain ⟨s, hs_nhds, hs_cd⟩ := hU.contDiffOn (m := 2) (by norm_num) (by simp)
  have hnhds : (fun q ↦ convDeriv c d (fun r ↦ equilPop cK cMu c (U r) d') q) =ᶠ[𝓝 p]
      fun q ↦ equilPop cK cMu c (convDeriv c d U q) d' := by
    obtain ⟨t, ht_sub, ht_open, hpt⟩ := mem_nhds_iff.mp hs_nhds
    filter_upwards [ht_open.mem_nhds hpt] with q hqt
    exact convDeriv_equilPop cK cMu c d d'
      (((hs_cd.mono ht_sub).contDiffAt (ht_open.mem_nhds hqt)).differentiableAt (by norm_num))
  rw [convDeriv2_apply, convDeriv_congr_nhds c d hnhds, convDeriv_equilPop cK cMu c d d'
    ((ContDiffAt.convDeriv c d hU (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    convDeriv2_apply]

/-- Divergence form for the sum of directional convective derivatives over `VelDir`. -/
theorem sum_convDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → E} {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hf : ∀ d : VelDir, DifferentiableAt ℝ (fun q ↦ f q d) p) :
    (∑ d : VelDir, convDeriv c d (fun q ↦ f q d) p) =
      partialT (fun q ↦ ∑ d : VelDir, f q d) p +
        partialX (fun q ↦ ∑ d : VelDir, (c * (d.ix : ℝ)) • f q d) p +
        partialY (fun q ↦ ∑ d : VelDir, (c * (d.jy : ℝ)) • f q d) p := by
  simp_rw [convDeriv_apply, Finset.sum_add_distrib]
  rw [(partial_sum_velDir hf).1,
    (partial_sum_velDir (f := fun q d ↦ (c * (d.ix : ℝ)) • f q d) fun d ↦ (hf d).const_smul _).2.1,
    (partial_sum_velDir (f := fun q d ↦ (c * (d.jy : ℝ)) • f q d) fun d ↦ (hf d).const_smul _).2.2]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun d _ ↦ (partialX_const_smul (c * (d.ix : ℝ)) (hf d)).symm
  · exact Finset.sum_congr rfl fun d _ ↦ (partialY_const_smul (c * (d.jy : ℝ)) (hf d)).symm

/-- Moment identity: summing `convDeriv c d (equilPop (U ·) d)` yields the hyperbolic PDE
operator `∂_t U + ∂_x Φ_x(U) + ∂_y Φ_y(U)` when `c ≠ 0`. -/
theorem sum_convDeriv_equilPop (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0)
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hU : DifferentiableAt ℝ U p) :
    (∑ d : VelDir, convDeriv c d (fun q ↦ equilPop cK cMu c (U q) d) p) =
      partialT U p + partialX (fun q ↦ fluxX cK cMu (U q)) p +
        partialY (fun q ↦ fluxY cK cMu (U q)) p := by
  have hf : ∀ d : VelDir, DifferentiableAt ℝ (fun q ↦ equilPop cK cMu c (U q) d) p := fun d ↦ by
    simp_rw [equilPop_eq_clm]; exact (equilPopCLM cK cMu c d).differentiableAt.comp p hU
  rw [sum_convDeriv c hf, show (fun q ↦ ∑ d : VelDir, equilPop cK cMu c (U q) d) = U from
      funext fun q ↦ sum_equilPop cK cMu c (U q),
    show (fun q ↦ ∑ d : VelDir, (c * (d.ix : ℝ)) • equilPop cK cMu c (U q) d) =
      fun q ↦ fluxX cK cMu (U q) from funext fun q ↦ (equilPop_moments cK cMu hc (U q)).2.1,
    show (fun q ↦ ∑ d : VelDir, (c * (d.jy : ℝ)) • equilPop cK cMu c (U q) d) =
      fun q ↦ fluxY cK cMu (U q) from funext fun q ↦ (equilPop_moments cK cMu hc (U q)).2.2.1]

end EquilConvective

/-! ### 2. Asymptotic Expansions and Discrete LBE Taylor Remainder -/

section AsymptoticExpansions
section
variable (cK cMu c ω : ℝ) (W : VelDir → ℝ)
  (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
  (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
  (p : EuclideanSpace ℝ (Fin 2) × ℝ) (d : VelDir)
/-- Leading-order (`Δt⁰`) macroscopic expansion coefficient `U^{(0)} = ∑_d f_d^{(0)}`. -/
def asympMacro0 : EuclideanSpace ℝ (Fin 5) := ∑ d : VelDir, f₀ p d
/-- First-order (`Δt¹`) macroscopic expansion coefficient `U^{(1)} = ∑_d f_d^{(1)} + (1/2) B`. -/
def asympMacro1 : EuclideanSpace ℝ (Fin 5) := (∑ d : VelDir, f₁ p d) + (1 / 2 : ℝ) • B p
/-- Second-order (`Δt²`) macroscopic expansion coefficient `U^{(2)} = ∑_d f_d^{(2)}`. -/
def asympMacro2 : EuclideanSpace ℝ (Fin 5) := ∑ d : VelDir, f₂ p d

theorem asympMacro0_def : asympMacro0 f₀ = fun p ↦ ∑ d : VelDir, f₀ p d := rfl
theorem asympMacro1_def : asympMacro1 B f₁ = fun p ↦ (∑ d : VelDir, f₁ p d) + (1 / 2 : ℝ) • B p :=
  rfl
theorem asympMacro2_def : asympMacro2 f₂ = fun p ↦ ∑ d : VelDir, f₂ p d := rfl
@[simp, grind =] theorem asympMacro0_apply : asympMacro0 f₀ p = ∑ d : VelDir, f₀ p d := rfl
@[simp, grind =] theorem asympMacro1_apply :
    asympMacro1 B f₁ p = (∑ d : VelDir, f₁ p d) + (1 / 2 : ℝ) • B p := rfl
@[simp, grind =] theorem asympMacro2_apply : asympMacro2 f₂ p = ∑ d : VelDir, f₂ p d := rfl

/-- Leading-order (`Δt⁰`) residual `ω • (f^{(0)eq} - f^{(0)})`. -/
def order0Residual : EuclideanSpace ℝ (Fin 5) :=
  ω • (equilPop cK cMu c (asympMacro0 f₀ p) d - f₀ p d)
/-- First-order (`Δt¹`) residual
`(∂_t + c_d · ∇) f^{(0)} - (ω • (f^{(1)eq} - f^{(1)}) + (2 - ω) W_d B)`. -/
def order1Residual : EuclideanSpace ℝ (Fin 5) := convDeriv c d (fun q ↦ f₀ q d) p -
  (ω • (equilPop cK cMu c (asympMacro1 B f₁ p) d - f₁ p d) + ((2 - ω) * W d) • B p)
/-- Second-order (`Δt²`) residual
`(∂_t + c_d · ∇) f^{(1)} + (1/2) (∂_t + c_d · ∇)² f^{(0)} - ω • (f^{(2)eq} - f^{(2)})`. -/
def order2Residual : EuclideanSpace ℝ (Fin 5) :=
  convDeriv c d (fun q ↦ f₁ q d) p + (1 / 2 : ℝ) • convDeriv2 c d (fun q ↦ f₀ q d) p -
    ω • (equilPop cK cMu c (asympMacro2 f₂ p) d - f₂ p d)

theorem order0Residual_def : order0Residual cK cMu c ω f₀ = fun p d ↦
    ω • (equilPop cK cMu c (asympMacro0 f₀ p) d - f₀ p d) := rfl
theorem order1Residual_def : order1Residual cK cMu c ω W B f₀ f₁ = fun p d ↦
    convDeriv c d (fun q ↦ f₀ q d) p -
      (ω • (equilPop cK cMu c (asympMacro1 B f₁ p) d - f₁ p d) + ((2 - ω) * W d) • B p) := rfl
theorem order2Residual_def : order2Residual cK cMu c ω f₀ f₁ f₂ = fun p d ↦
    convDeriv c d (fun q ↦ f₁ q d) p + (1 / 2 : ℝ) • convDeriv2 c d (fun q ↦ f₀ q d) p -
      ω • (equilPop cK cMu c (asympMacro2 f₂ p) d - f₂ p d) := rfl
@[simp, grind =] theorem order0Residual_apply : order0Residual cK cMu c ω f₀ p d =
    ω • (equilPop cK cMu c (asympMacro0 f₀ p) d - f₀ p d) := rfl
@[simp, grind =] theorem order1Residual_apply : order1Residual cK cMu c ω W B f₀ f₁ p d =
    convDeriv c d (fun q ↦ f₀ q d) p -
      (ω • (equilPop cK cMu c (asympMacro1 B f₁ p) d - f₁ p d) + ((2 - ω) * W d) • B p) := rfl
@[simp, grind =] theorem order2Residual_apply : order2Residual cK cMu c ω f₀ f₁ f₂ p d =
    convDeriv c d (fun q ↦ f₁ q d) p + (1 / 2 : ℝ) • convDeriv2 c d (fun q ↦ f₀ q d) p -
      ω • (equilPop cK cMu c (asympMacro2 f₂ p) d - f₂ p d) := rfl

end
section
variable (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5)) (dt : ℝ)
  (p : EuclideanSpace ℝ (Fin 2) × ℝ) (d : VelDir)
/-- Three-term truncated asymptotic ansatz `f^{(0)} + Δt f^{(1)} + Δt² f^{(2)}`. -/
def asympExpand2 : EuclideanSpace ℝ (Fin 5) := f₀ p d + dt • f₁ p d + (dt ^ 2) • f₂ p d
theorem asympExpand2_def :
    asympExpand2 f₀ f₁ f₂ dt = fun p d ↦ f₀ p d + dt • f₁ p d + (dt ^ 2) • f₂ p d := rfl
@[simp, grind =] theorem asympExpand2_apply :
    asympExpand2 f₀ f₁ f₂ dt p d = f₀ p d + dt • f₁ p d + (dt ^ 2) • f₂ p d := rfl
end

/-- Expansion of the discrete numerical state `numState` on `asympExpand2`. -/
theorem numState_asympExpand2 (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5)) (dt : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : numState dt (B p) (asympExpand2 f₀ f₁ f₂ dt p) =
      asympMacro0 f₀ p + dt • asympMacro1 B f₁ p + (dt ^ 2) • asympMacro2 f₂ p := by
  ext k; simp only [numState_def, asympExpand2_apply, asympMacro0_apply, asympMacro1_apply,
    asympMacro2_apply, Finset.sum_add_distrib, ← Finset.smul_sum, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]; ring

/-- Expansion of `equilPop` evaluated on `numState` of `asympExpand2`. -/
theorem equilPop_asympExpand2 (cK cMu c : ℝ)
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5)) (dt : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (d : VelDir) :
    equilPop cK cMu c (numState dt (B p) (asympExpand2 f₀ f₁ f₂ dt p)) d =
      equilPop cK cMu c (asympMacro0 f₀ p) d + dt • equilPop cK cMu c (asympMacro1 B f₁ p) d +
        (dt ^ 2) • equilPop cK cMu c (asympMacro2 f₂ p) d := by
  rw [numState_asympExpand2, equilPop_add, equilPop_add, equilPop_smul, equilPop_smul]

section
variable (cK cMu c ω dt : ℝ) (W : VelDir → ℝ)
  (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
  (f : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
  (p : EuclideanSpace ℝ (Fin 2) × ℝ) (d : VelDir)
/-- Single-step discrete LBE residual `f(x + Δt c_d, t + Δt) - Collision(f(x, t), B(x, t))`. -/
def lbeStepResidual : EuclideanSpace ℝ (Fin 5) :=
  f (p.1 + dt • microVel c d, p.2 + dt) d - elastoCollision cK cMu c ω dt W (f p) (B p) d
theorem lbeStepResidual_def : lbeStepResidual cK cMu c ω dt W B f = fun p d ↦
    f (p.1 + dt • microVel c d, p.2 + dt) d - elastoCollision cK cMu c ω dt W (f p) (B p) d := rfl
@[simp, grind =] theorem lbeStepResidual_apply : lbeStepResidual cK cMu c ω dt W B f p d =
    f (p.1 + dt • microVel c d, p.2 + dt) d - elastoCollision cK cMu c ω dt W (f p) (B p) d := rfl
/-- Vanishing of `lbeStepResidual` is equivalent to `IsLBEAtStep`. -/
theorem lbeStepResidual_eq_zero_iff :
    lbeStepResidual cK cMu c ω dt W B f p d = 0 ↔ IsLBEAtStep cK cMu c ω dt W B f p.1 p.2 d := by
  rw [lbeStepResidual_apply, sub_eq_zero, isLBEAtStep_iff]
end

/-- Exact Taylor-polynomial decomposition of `lbeStepResidual` on `asympExpand2`, identifying the
`Δt⁰`, `Δt¹`, and `Δt²` coefficients with `-order0Residual`, `order1Residual`, and
`order2Residual` plus the directional Taylor remainders of `f₀`, `f₁`, and `f₂`. -/
theorem lbeStepResidual_asympExpand2_eq (cK cMu c ω dt : ℝ) (W : VelDir → ℝ)
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (d : VelDir) :
    let q : EuclideanSpace ℝ (Fin 2) × ℝ := (p.1 + dt • microVel c d, p.2 + dt)
    lbeStepResidual cK cMu c ω dt W B (asympExpand2 f₀ f₁ f₂ dt) p d =
      (-order0Residual cK cMu c ω f₀ p d) + dt • order1Residual cK cMu c ω W B f₀ f₁ p d +
        (dt ^ 2) • order2Residual cK cMu c ω f₀ f₁ f₂ p d +
        ((f₀ q d - (f₀ p d + dt • convDeriv c d (fun r ↦ f₀ r d) p +
            (dt ^ 2 / 2) • convDeriv2 c d (fun r ↦ f₀ r d) p)) +
          dt • (f₁ q d - (f₁ p d + dt • convDeriv c d (fun r ↦ f₁ r d) p)) +
          (dt ^ 2) • (f₂ q d - f₂ p d)) := by
  dsimp only; ext k; simp only [lbeStepResidual_apply, asympExpand2_apply, elastoCollision_def,
    bgkCollision_apply, equilPop_asympExpand2, order0Residual_apply, order1Residual_apply,
    order2Residual_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul]; ring

private lemma ray_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (d : VelDir) {h : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hS : IsOpen S) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    {n : ℕ} (hh : ContDiffOn ℝ n h S) {s : ℝ} (hs : (p.1 + s • microVel c d, p.2 + s) ∈ S) :
    ContDiffAt ℝ n (fun r : ℝ ↦ h (p.1 + r • microVel c d, p.2 + r)) s :=
  (hh.contDiffAt (hS.mem_nhds hs)).comp s ((contDiff_const.add (contDiff_id.smul
    contDiff_const)).prodMk (contDiff_const.add contDiff_id)).contDiffAt

private lemma ray_deriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (d : VelDir) {h : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hS : IsOpen S) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hh : ContDiffOn ℝ 1 h S) {s : ℝ} (hs : (p.1 + s • microVel c d, p.2 + s) ∈ S) :
    deriv (fun r : ℝ ↦ h (p.1 + r • microVel c d, p.2 + r)) s =
      convDeriv c d h (p.1 + s • microVel c d, p.2 + s) := by
  have hγ : HasDerivAt (fun r : ℝ ↦ (p.1 + r • microVel c d, p.2 + r)) (microVel c d, 1) s := by
    simpa using (((hasDerivAt_id s).smul_const (microVel c d)).const_add p.1).prodMk
      ((hasDerivAt_id s).const_add p.2)
  have hd_h := (hh.contDiffAt (hS.mem_nhds hs)).differentiableAt one_ne_zero
  have hd : HasDerivAt (fun r : ℝ ↦ h (p.1 + r • microVel c d, p.2 + r))
      (fderiv ℝ h (p.1 + s • microVel c d, p.2 + s) (microVel c d, 1)) s :=
    hd_h.hasFDerivAt.comp_hasDerivAt s hγ
  rw [hd.deriv, ← convDeriv_eq_fderiv c d hd_h]

private lemma ray_taylor_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (d : VelDir) {h : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hS : IsOpen S) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    {dt₀ : ℝ} (hdt₀ : 0 < dt₀)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) dt₀, (p.1 + s • microVel c d, p.2 + s) ∈ S) :
    (ContDiffOn ℝ 1 h S → ∃ C ≥ 0, ∀ dt ∈ Set.Icc (0 : ℝ) dt₀,
      ‖h (p.1 + dt • microVel c d, p.2 + dt) - h p‖ ≤ C * dt) ∧
    (ContDiffOn ℝ 2 h S → ∃ C ≥ 0, ∀ dt ∈ Set.Icc (0 : ℝ) dt₀,
      ‖h (p.1 + dt • microVel c d, p.2 + dt) - (h p + dt • convDeriv c d h p)‖ ≤ C * dt ^ 2) ∧
    (ContDiffOn ℝ 3 h S → ∃ C ≥ 0, ∀ dt ∈ Set.Icc (0 : ℝ) dt₀,
      ‖h (p.1 + dt • microVel c d, p.2 + dt) - (h p + dt • convDeriv c d h p +
        (dt ^ 2 / 2) • convDeriv2 c d h p)‖ ≤ C * dt ^ 3) := by
  let g : ℝ → E := fun s ↦ h (p.1 + s • microVel c d, p.2 + s)
  have hp0 : (p.1 + (0 : ℝ) • microVel c d, p.2 + (0 : ℝ)) ∈ S := hseg 0 ⟨le_rfl, hdt₀.le⟩
  have h1d : ContDiffOn ℝ 2 h S → iteratedDerivWithin 1 g (Set.Icc 0 dt₀) 0 = convDeriv c d h p :=
    fun hh ↦ by rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hdt₀)
      ((ray_contDiffAt c d hS hh hp0).of_le (by norm_num)) ⟨le_rfl, hdt₀.le⟩,
      iteratedDeriv_one, ray_deriv_eq c d hS (hh.of_le (by norm_num)) hp0]; simp
  refine ⟨fun hh ↦ ?_, fun hh ↦ ?_, fun hh ↦ ?_⟩
  · obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 0)
      (fun s hs ↦ (ray_contDiffAt c d hS hh (hseg s hs)).contDiffWithinAt)
    exact ⟨max C 0, le_max_right C 0, fun dt hdt ↦ by
      have h1 := hC dt hdt; rw [taylor_within_zero_eval, sub_zero, zero_add, pow_one] at h1
      simp only [zero_smul, add_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hdt.1)⟩
  · obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 1)
      (fun s hs ↦ (ray_contDiffAt c d hS hh (hseg s hs)).contDiffWithinAt)
    exact ⟨max C 0, le_max_right C 0, fun dt hdt ↦ by
      have h1 := hC dt hdt; rw [taylorWithinEval_succ, taylor_within_zero_eval, h1d hh] at h1
      simp only [sub_zero, zero_smul, add_zero, Nat.factorial_zero, Nat.cast_zero, zero_add,
        Nat.cast_one, mul_one, inv_one, pow_one, one_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg dt))⟩
  · obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 2)
      (fun s hs ↦ (ray_contDiffAt c d hS hh (hseg s hs)).contDiffWithinAt)
    have hid2 : iteratedDerivWithin 2 g (Set.Icc 0 dt₀) 0 = convDeriv2 c d h p := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hdt₀)
        ((ray_contDiffAt c d hS hh hp0).of_le (by norm_num)) ⟨le_rfl, hdt₀.le⟩,
        iteratedDeriv_succ, iteratedDeriv_one]
      have hnhds : deriv g =ᶠ[𝓝 0] fun r ↦
          convDeriv c d h (p.1 + r • microVel c d, p.2 + r) := by
        filter_upwards [(hS.preimage ((continuous_const.add (continuous_id.smul
          continuous_const)).prodMk (continuous_const.add continuous_id))).mem_nhds hp0] with r hr
        exact ray_deriv_eq c d hS (hh.of_le (by norm_num)) hr
      rw [hnhds.deriv_eq,
        ray_deriv_eq c d hS (ContDiffOn.convDeriv c d hh hS (m := 1) (by norm_num)) hp0]
      simp [convDeriv2_apply]
    exact ⟨max C 0, le_max_right C 0, fun dt hdt ↦ by
      have h1 := hC dt hdt; rw [taylorWithinEval_succ, taylorWithinEval_succ,
        taylor_within_zero_eval, h1d (hh.of_le (by norm_num)), hid2] at h1
      simp only [sub_zero, zero_smul, add_zero, Nat.factorial_zero, Nat.factorial_succ,
        Nat.cast_zero, zero_add, Nat.cast_one, mul_one, inv_one, pow_one, one_mul] at h1
      rw [show (h (p.1, p.2) : E) = h p from rfl,
        show (((1 + 1 : ℝ)⁻¹ * dt ^ (1 + 1)) : ℝ) = dt ^ 2 / 2 by norm_num; ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hdt.1 3))⟩

/-- **Third-order truncation error bound**: if the leading three asymptotic equations
`order0Residual = 0`, `order1Residual = 0`, `order2Residual = 0` hold at `p`, and `f₀, f₁, f₂`
are `C³, C², C¹` on an open spacetime set `S` containing the streaming segment `[0, dt₀]` from `p`,
then the discrete LBE step residual on `asympExpand2 f₀ f₁ f₂ dt` is `O(Δt³)` on `[0, dt₀]`. -/
theorem exists_norm_lbeStepResidual_asympExpand2_le (cK cMu c ω dt₀ : ℝ) (W : VelDir → ℝ)
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
    {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hS : IsOpen S) (p : EuclideanSpace ℝ (Fin 2) × ℝ)
    (d : VelDir) (hdt₀ : 0 < dt₀)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) dt₀, (p.1 + s • microVel c d, p.2 + s) ∈ S)
    (hf₀ : ContDiffOn ℝ 3 f₀ S) (hf₁ : ContDiffOn ℝ 2 f₁ S) (hf₂ : ContDiffOn ℝ 1 f₂ S)
    (h0 : order0Residual cK cMu c ω f₀ p d = 0)
    (h1 : order1Residual cK cMu c ω W B f₀ f₁ p d = 0)
    (h2 : order2Residual cK cMu c ω f₀ f₁ f₂ p d = 0) :
    ∃ C ≥ 0, ∀ dt ∈ Set.Icc (0 : ℝ) dt₀,
      ‖lbeStepResidual cK cMu c ω dt W B (asympExpand2 f₀ f₁ f₂ dt) p d‖ ≤ C * dt ^ 3 := by
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : VelDir ↦ EuclideanSpace ℝ (Fin 5)) d
  obtain ⟨C₀, h0n, hC₀⟩ :=
    (ray_taylor_bounds c d hS hdt₀ hseg).2.2 (pr.contDiff.comp_contDiffOn hf₀)
  obtain ⟨C₁, h1n, hC₁⟩ :=
    (ray_taylor_bounds c d hS hdt₀ hseg).2.1 (pr.contDiff.comp_contDiffOn hf₁)
  obtain ⟨C₂, h2n, hC₂⟩ :=
    (ray_taylor_bounds c d hS hdt₀ hseg).1 (pr.contDiff.comp_contDiffOn hf₂)
  refine ⟨C₀ + C₁ + C₂, add_nonneg (add_nonneg h0n h1n) h2n, fun dt hdt ↦ ?_⟩
  rw [lbeStepResidual_asympExpand2_eq, h0, h1, h2]
  simp only [neg_zero, smul_zero, add_zero, zero_add]
  calc ‖_‖ ≤ ‖f₀ (p.1 + dt • microVel c d, p.2 + dt) d - (f₀ p d +
          dt • convDeriv c d (fun r ↦ f₀ r d) p +
          (dt ^ 2 / 2) • convDeriv2 c d (fun r ↦ f₀ r d) p)‖ +
        ‖dt • (f₁ (p.1 + dt • microVel c d, p.2 + dt) d -
          (f₁ p d + dt • convDeriv c d (fun r ↦ f₁ r d) p))‖ +
        ‖(dt ^ 2) • (f₂ (p.1 + dt • microVel c d, p.2 + dt) d - f₂ p d)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C₀ * dt ^ 3 + dt * (C₁ * dt ^ 2) + dt ^ 2 * (C₂ * dt) := add_le_add (add_le_add
        (hC₀ dt hdt) (by rw [norm_smul, Real.norm_of_nonneg hdt.1]; exact
          mul_le_mul_of_nonneg_left (hC₁ dt hdt) hdt.1))
        (by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg dt)]; exact
          mul_le_mul_of_nonneg_left (hC₂ dt hdt) (sq_nonneg dt))
    _ = (C₀ + C₁ + C₂) * dt ^ 3 := by ring

end AsymptoticExpansions

/-! ### 3. Interior Asymptotic Order Hierarchy (`\label{prop:consistency_interior}`) -/

section InteriorConsistency
/-- Zeroth-order equilibrium characterization (`ω ≠ 0`): `f₀ p d = equilPop (U₀ p) d`. -/
theorem order0Residual_eq_zero_iff (cK cMu c : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (f₀ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (d : VelDir) :
    order0Residual cK cMu c ω f₀ p d = 0 ↔ f₀ p d = equilPop cK cMu c (asympMacro0 f₀ p) d := by
  rw [order0Residual_apply, smul_eq_zero, or_iff_right hω, sub_eq_zero, eq_comm]

section
variable (cK cMu c : ℝ) (W : VelDir → ℝ)
  (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
  (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
/-- First-order solved equation at `ω = 2`: expresses `f₁` via `U₁` and
`(∂_t + c_d · ∇) f₀^{eq}`. -/
theorem order1Residual_eq_zero_iff_two {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hS : IsOpen S)
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p ∈ S) (d : VelDir)
    (h0 : ∀ q ∈ S, order0Residual cK cMu c 2 f₀ q d = 0) :
    order1Residual cK cMu c 2 W B f₀ f₁ p d = 0 ↔
      f₁ p d = equilPop cK cMu c (asympMacro1 B f₁ p) d -
        (1 / 2 : ℝ) • convDeriv c d (fun q ↦ equilPop cK cMu c (asympMacro0 f₀ q) d) p := by
  have hnhds : (fun q ↦ f₀ q d) =ᶠ[𝓝 p] fun q ↦ equilPop cK cMu c (asympMacro0 f₀ q) d := by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact (order0Residual_eq_zero_iff cK cMu c two_ne_zero f₀ q d).mp (h0 q hq)
  rw [order1Residual_apply, convDeriv_congr_nhds c d hnhds, sub_self, zero_mul, zero_smul, add_zero]
  constructor <;> intro h <;> ext k <;>
  · have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k) h
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hk ⊢; linarith

/-- Sum of `equilPop (asympMacro1 B f₁ p) d - f₁ p d` equals `(1/2) B p`. -/
theorem sum_equilPop_asympMacro1_sub (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (∑ d : VelDir, (equilPop cK cMu c (asympMacro1 B f₁ p) d - f₁ p d)) = (1 / 2 : ℝ) • B p := by
  rw [Finset.sum_sub_distrib, sum_equilPop, asympMacro1_apply]; abel

/-- Sum of `equilPop (asympMacro2 f₂ p) d - f₂ p d` vanishes identically. -/
theorem sum_equilPop_asympMacro2_sub (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (∑ d : VelDir, (equilPop cK cMu c (asympMacro2 f₂ p) d - f₂ p d)) = 0 := by
  rw [Finset.sum_sub_distrib, sum_equilPop, asympMacro2_apply, sub_self]

private lemma differentiableAt_asympMacro1_of_order1
    {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hS : IsOpen S) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p ∈ S) (hf₀ : ContDiffOn ℝ 2 f₀ S) (hf₁ : DifferentiableAt ℝ f₁ p)
    (h1 : ∀ q ∈ S, ∀ d' : VelDir, order1Residual cK cMu c 2 W B f₀ f₁ q d' = 0) :
    DifferentiableAt ℝ (asympMacro1 B f₁) p := by
  have hB_eq : B =ᶠ[𝓝 p] fun q ↦ ∑ d' : VelDir, convDeriv c d' (fun r ↦ f₀ r d') q := by
    filter_upwards [hS.mem_nhds hp] with q hq
    rw [show ∑ d' : VelDir, convDeriv c d' (fun r ↦ f₀ r d') q =
        ∑ d' : VelDir, (2 : ℝ) • (equilPop cK cMu c (asympMacro1 B f₁ q) d' - f₁ q d') from
      Finset.sum_congr rfl fun d' _ ↦ by
        have hres := h1 q hq d'
        rwa [order1Residual_apply, sub_self, zero_mul, zero_smul, add_zero, sub_eq_zero] at hres,
      ← Finset.smul_sum, sum_equilPop_asympMacro1_sub]; ext k; simp
  have hB_diff := (DifferentiableAt.fun_sum fun d' _ ↦ by
    let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : VelDir ↦ EuclideanSpace ℝ (Fin 5)) d'
    exact (ContDiffAt.convDeriv c d' ((pr.contDiff.comp_contDiffOn hf₀).contDiffAt
      (hS.mem_nhds hp)) (m := 1) (by norm_num)).differentiableAt one_ne_zero).congr_of_eventuallyEq
      hB_eq
  rw [asympMacro1_def]
  exact (DifferentiableAt.fun_sum fun d' _ ↦ (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : VelDir ↦ EuclideanSpace ℝ (Fin 5)) d').differentiableAt.comp p hf₁).add
    (hB_diff.const_smul (1 / 2 : ℝ))

/-- Second-order solved equation at `ω = 2`: expresses `(∂_t + c_d · ∇) f^{(1)eq}` via
`2 (f^{(2)eq} - f^{(2)})`. -/
theorem order2Residual_eq_zero_iff_two {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hS : IsOpen S)
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p ∈ S) (d : VelDir) (hf₀ : ContDiffOn ℝ 2 f₀ S)
    (hf₁ : DifferentiableAt ℝ f₁ p)
    (h1 : ∀ q ∈ S, ∀ d' : VelDir, order1Residual cK cMu c 2 W B f₀ f₁ q d' = 0) :
    order2Residual cK cMu c 2 f₀ f₁ f₂ p d = 0 ↔
      convDeriv c d (fun q ↦ equilPop cK cMu c (asympMacro1 B f₁ q) d) p =
        (2 : ℝ) • (equilPop cK cMu c (asympMacro2 f₂ p) d - f₂ p d) := by
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : VelDir ↦ EuclideanSpace ℝ (Fin 5)) d
  have heq1 : DifferentiableAt ℝ (fun q ↦ equilPop cK cMu c (asympMacro1 B f₁ q) d) p := by
    simp_rw [equilPop_eq_clm]; exact (equilPopCLM cK cMu c d).differentiableAt.comp p
      (differentiableAt_asympMacro1_of_order1 cK cMu c W B f₀ f₁ hS hp hf₀ hf₁ h1)
  have hcd : DifferentiableAt ℝ (convDeriv c d (fun q ↦ f₀ q d)) p :=
    (ContDiffAt.convDeriv c d ((pr.contDiff.comp_contDiffOn hf₀).contDiffAt (hS.mem_nhds hp))
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hf₁_nhds : (fun q ↦ f₁ q d) =ᶠ[𝓝 p] fun q ↦ equilPop cK cMu c (asympMacro1 B f₁ q) d -
      (1 / 2 : ℝ) • convDeriv c d (fun r ↦ f₀ r d) q := by
    filter_upwards [hS.mem_nhds hp] with q hq
    have hres := h1 q hq d
    rw [order1Residual_apply, sub_self, zero_mul, zero_smul, add_zero] at hres
    ext k; have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k) hres
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hk ⊢; linarith
  rw [order2Residual_apply, show convDeriv c d (fun q ↦ f₁ q d) p =
      convDeriv c d (fun q ↦ equilPop cK cMu c (asympMacro1 B f₁ q) d) p -
        (1 / 2 : ℝ) • convDeriv2 c d (fun q ↦ f₀ q d) p by
      rw [convDeriv_congr_nhds c d hf₁_nhds, convDeriv_sub c d heq1 (by
          change DifferentiableAt ℝ ((1 / 2 : ℝ) • convDeriv c d (fun r ↦ f₀ r d)) p
          exact hcd.const_smul (1 / 2 : ℝ)),
        convDeriv_const_smul c d (1 / 2 : ℝ) hcd, convDeriv2_apply], sub_add_cancel, sub_eq_zero]

end

/-- Leading-order consistency: if `ω = 2` and `order0Residual = order1Residual = 0` on
`Ω × (0, t_f)`, then `U^{(0)} = asympMacro0 f₀` solves the forced first-order hyperbolic system
`IsFirstOrderSol cK cMu Ω tf B (asympMacro0 f₀)`. -/
theorem isFirstOrderSol_asympMacro0_of_order01 (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0)
    (W : VelDir → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {tf : ℝ}
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (f₀ f₁ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
    (hf₀ : ContDiffOn ℝ 1 f₀ (Ω ×ˢ Set.Ioo (0 : ℝ) tf))
    (h0 : ∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf, ∀ d : VelDir, order0Residual cK cMu c 2 f₀ p d = 0)
    (h1 : ∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf, ∀ d : VelDir,
      order1Residual cK cMu c 2 W B f₀ f₁ p d = 0) :
    IsFirstOrderSol cK cMu Ω tf B (asympMacro0 f₀) := by
  intro p hp
  have hopen := hΩ.prod (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) tf))
  have hU₀ : DifferentiableAt ℝ (asympMacro0 f₀) p := DifferentiableAt.fun_sum fun d _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : VelDir ↦ EuclideanSpace ℝ (Fin 5))
      d).differentiableAt.comp p ((hf₀.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero)
  rw [← sum_convDeriv_equilPop cK cMu hc hU₀,
    show (∑ d : VelDir, convDeriv c d (fun q ↦ equilPop cK cMu c (asympMacro0 f₀ q) d) p) =
        ∑ d : VelDir, convDeriv c d (fun q ↦ f₀ q d) p from
      Finset.sum_congr rfl fun d _ ↦ convDeriv_congr_nhds c d <| by
        filter_upwards [hopen.mem_nhds hp] with q hq
        exact ((order0Residual_eq_zero_iff cK cMu c two_ne_zero f₀ q d).mp (h0 q hq d)).symm,
    show ∑ d : VelDir, convDeriv c d (fun q ↦ f₀ q d) p =
        ∑ d : VelDir, (2 : ℝ) • (equilPop cK cMu c (asympMacro1 B f₁ p) d - f₁ p d) from
      Finset.sum_congr rfl fun d _ ↦ by
        have hres := h1 p hp d
        rwa [order1Residual_apply, sub_self, zero_mul, zero_smul, add_zero, sub_eq_zero] at hres,
    ← Finset.smul_sum, sum_equilPop_asympMacro1_sub]
  ext k; simp

/-- First-order error PDE: if `ω = 2`, `f₀` is `C²`, `f₁` is `C¹`, and `order1Residual =
order2Residual = 0` on `Ω × (0, t_f)`, then `U^{(1)} = asympMacro1 B f₁` solves the homogeneous
first-order hyperbolic system `IsFirstOrderSol cK cMu Ω tf 0 (asympMacro1 B f₁)`. -/
theorem isFirstOrderSol_asympMacro1_of_order012 (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0)
    (W : VelDir → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {tf : ℝ}
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
    (hf₀ : ContDiffOn ℝ 2 f₀ (Ω ×ˢ Set.Ioo (0 : ℝ) tf))
    (hf₁ : ContDiffOn ℝ 1 f₁ (Ω ×ˢ Set.Ioo (0 : ℝ) tf))
    (h1 : ∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf, ∀ d : VelDir,
      order1Residual cK cMu c 2 W B f₀ f₁ p d = 0)
    (h2 : ∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf, ∀ d : VelDir,
      order2Residual cK cMu c 2 f₀ f₁ f₂ p d = 0) :
    IsFirstOrderSol cK cMu Ω tf 0 (asympMacro1 B f₁) := by
  intro p hp
  have hopen := hΩ.prod (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) tf))
  have hf₁_d := (hf₁.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
  rw [← sum_convDeriv_equilPop cK cMu hc
    (differentiableAt_asympMacro1_of_order1 cK cMu c W B f₀ f₁ hopen hp hf₀ hf₁_d h1),
    show ∑ d : VelDir, convDeriv c d (fun q ↦ equilPop cK cMu c (asympMacro1 B f₁ q) d) p =
        ∑ d : VelDir, (2 : ℝ) • (equilPop cK cMu c (asympMacro2 f₂ p) d - f₂ p d) from
      Finset.sum_congr rfl fun d _ ↦ (order2Residual_eq_zero_iff_two cK cMu c W B f₀ f₁ f₂
        hopen hp d hf₀ hf₁_d h1).mp (h2 p hp d),
    ← Finset.smul_sum, sum_equilPop_asympMacro2_sub, smul_zero]; rfl

end InteriorConsistency

/-! ### 4. Second-Order Consistent Initialization (`\label{sec:ic}`) -/

section ConsistentInitialization

/-- Explicit first-order asymptotic coefficient `f₁` expressed in terms of `U^{(0)}`, `U^{(1)}`,
and spacetime derivatives of `U^{(0)}`. -/
theorem asymp_ic1_eq (cK cMu c : ℝ) (W : VelDir → ℝ)
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (f₀ f₁ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
    {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hS : IsOpen S) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p ∈ S) (d : VelDir) (hU₀ : DifferentiableAt ℝ (asympMacro0 f₀) p)
    (h0 : ∀ q ∈ S, order0Residual cK cMu c 2 f₀ q d = 0)
    (h1 : order1Residual cK cMu c 2 W B f₀ f₁ p d = 0) :
    let U₀ := asympMacro0 f₀; let U₁ := asympMacro1 B f₁
    f₁ p d = equilPop cK cMu c (U₁ p) d - (1 / 8 : ℝ) • (partialT U₀ p + (2 / c) •
        ((d.ix : ℝ) • fluxX cK cMu (partialT U₀ p) + (d.jy : ℝ) • fluxY cK cMu (partialT U₀ p))) -
      (c / 8 : ℝ) • ((d.ix : ℝ) • partialX U₀ p +
        ((2 / c) * (d.ix : ℝ) ^ 2) • fluxX cK cMu (partialX U₀ p) +
        (d.jy : ℝ) • partialY U₀ p +
        ((2 / c) * (d.jy : ℝ) ^ 2) • fluxY cK cMu (partialY U₀ p)) := by
  rw [(order1Residual_eq_zero_iff_two cK cMu c W B f₀ f₁ hS hp d h0).mp h1,
    convDeriv_equilPop cK cMu c d d hU₀, convDeriv_apply]
  ext k; cases d <;> fin_cases k <;> simp [equilPop_apply] <;> ring

/-- Modified first-order asymptotic coefficient `f₁` with `∂_t U^{(0)}` eliminated via the
first-order hyperbolic PDE `∂_t U^{(0)} + ∂_x Φ_x(U^{(0)}) + ∂_y Φ_y(U^{(0)}) = B`. -/
theorem asymp_ic1_mod_eq (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0) (W : VelDir → ℝ)
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (f₀ f₁ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
    {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hS : IsOpen S) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p ∈ S) (d : VelDir) (hU₀ : DifferentiableAt ℝ (asympMacro0 f₀) p)
    (h0 : ∀ q ∈ S, order0Residual cK cMu c 2 f₀ q d = 0)
    (h1 : order1Residual cK cMu c 2 W B f₀ f₁ p d = 0)
    (hpde : partialT (asympMacro0 f₀) p + partialX (fun q ↦ fluxX cK cMu (asympMacro0 f₀ q)) p +
      partialY (fun q ↦ fluxY cK cMu (asympMacro0 f₀ q)) p = B p) :
    let U₀ := asympMacro0 f₀; let U₁ := asympMacro1 B f₁
    let dUx := partialX U₀ p; let dUy := partialY U₀ p
    f₁ p d = equilPop cK cMu c (U₁ p) d - (1 / 8 : ℝ) • (B p + (2 / c) •
        ((d.ix : ℝ) • fluxX cK cMu (B p) + (d.jy : ℝ) • fluxY cK cMu (B p))) -
      (c / 8 : ℝ) • ((d.ix : ℝ) • dUx + ((2 * (d.ix : ℝ) ^ 2 - 1) / c) • fluxX cK cMu dUx -
        (2 / c ^ 2) • ((d.ix : ℝ) • fluxX cK cMu (fluxX cK cMu dUx) +
          (d.jy : ℝ) • fluxY cK cMu (fluxX cK cMu dUx))) -
      (c / 8 : ℝ) • ((d.jy : ℝ) • dUy + ((2 * (d.jy : ℝ) ^ 2 - 1) / c) • fluxY cK cMu dUy -
        (2 / c ^ 2) • ((d.ix : ℝ) • fluxX cK cMu (fluxY cK cMu dUy) +
          (d.jy : ℝ) • fluxY cK cMu (fluxY cK cMu dUy))) := by
  have hic := asymp_ic1_eq cK cMu c W B f₀ f₁ hS hp d hU₀ h0 h1; dsimp only at hic ⊢
  rw [hic, show partialT (asympMacro0 f₀) p = B p - fluxX cK cMu (partialX (asympMacro0 f₀) p) -
        fluxY cK cMu (partialY (asympMacro0 f₀) p) by
      rw [show partialX (fun q ↦ fluxX cK cMu (asympMacro0 f₀ q)) p =
          fluxX cK cMu (partialX (asympMacro0 f₀) p) by
            simp_rw [fluxX_eq_toEuclideanLin]; exact partial_comp_clm (fluxXCLM cK cMu) hU₀ dirX,
        show partialY (fun q ↦ fluxY cK cMu (asympMacro0 f₀ q)) p =
          fluxY cK cMu (partialY (asympMacro0 f₀) p) by
            simp_rw [fluxY_eq_toEuclideanLin]; exact partial_comp_clm (fluxYCLM cK cMu) hU₀ dirY]
        at hpde
      rw [← hpde]; abel]
  ext k; fin_cases k <;>
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      fluxX_apply, fluxY_apply]; field_simp; ring

section
variable (cK cMu c : ℝ) (dUx dUy B₀ : EuclideanSpace ℝ (Fin 5)) (d : VelDir)

/-- First-order (`Δt¹`) coefficient of the second-order initialization `initPop`. -/
def initPopOrder1 : EuclideanSpace ℝ (Fin 5) :=
  -(1 / 8 : ℝ) • ((B₀ + (2 / c) • ((d.ix : ℝ) • fluxX cK cMu B₀ + (d.jy : ℝ) • fluxY cK cMu B₀)) +
    c • ((d.ix : ℝ) • dUx + ((2 * (d.ix : ℝ) ^ 2 - 1) / c) • fluxX cK cMu dUx -
      (2 / c ^ 2) • ((d.ix : ℝ) • fluxX cK cMu (fluxX cK cMu dUx) +
        (d.jy : ℝ) • fluxY cK cMu (fluxX cK cMu dUx))) +
    c • ((d.jy : ℝ) • dUy + ((2 * (d.jy : ℝ) ^ 2 - 1) / c) • fluxY cK cMu dUy -
      (2 / c ^ 2) • ((d.ix : ℝ) • fluxX cK cMu (fluxY cK cMu dUy) +
        (d.jy : ℝ) • fluxY cK cMu (fluxY cK cMu dUy))))
theorem initPopOrder1_def : initPopOrder1 cK cMu c dUx dUy B₀ d = -(1 / 8 : ℝ) •
    ((B₀ + (2 / c) • ((d.ix : ℝ) • fluxX cK cMu B₀ + (d.jy : ℝ) • fluxY cK cMu B₀)) +
      c • ((d.ix : ℝ) • dUx + ((2 * (d.ix : ℝ) ^ 2 - 1) / c) • fluxX cK cMu dUx -
        (2 / c ^ 2) • ((d.ix : ℝ) • fluxX cK cMu (fluxX cK cMu dUx) +
          (d.jy : ℝ) • fluxY cK cMu (fluxX cK cMu dUx))) +
      c • ((d.jy : ℝ) • dUy + ((2 * (d.jy : ℝ) ^ 2 - 1) / c) • fluxY cK cMu dUy -
        (2 / c ^ 2) • ((d.ix : ℝ) • fluxX cK cMu (fluxY cK cMu dUy) +
          (d.jy : ℝ) • fluxY cK cMu (fluxY cK cMu dUy)))) := rfl
@[simp, grind =] theorem initPopOrder1_apply (k : Fin 5) :
    initPopOrder1 cK cMu c dUx dUy B₀ d k = -(1 / 8 : ℝ) *
      ((B₀ k + (2 / c) * ((d.ix : ℝ) * fluxX cK cMu B₀ k + (d.jy : ℝ) * fluxY cK cMu B₀ k)) +
        c * ((d.ix : ℝ) * dUx k + ((2 * (d.ix : ℝ) ^ 2 - 1) / c) * fluxX cK cMu dUx k -
          (2 / c ^ 2) * ((d.ix : ℝ) * fluxX cK cMu (fluxX cK cMu dUx) k +
            (d.jy : ℝ) * fluxY cK cMu (fluxX cK cMu dUx) k)) +
        c * ((d.jy : ℝ) * dUy k + ((2 * (d.jy : ℝ) ^ 2 - 1) / c) * fluxY cK cMu dUy k -
          (2 / c ^ 2) * ((d.ix : ℝ) * fluxX cK cMu (fluxY cK cMu dUy) k +
            (d.jy : ℝ) * fluxY cK cMu (fluxY cK cMu dUy) k))) := rfl

/-- Zeroth-order moment of `initPopOrder1` equals `-(1 / 2) • B₀`. -/
theorem sum_initPopOrder1 :
    (∑ d : VelDir, initPopOrder1 cK cMu c dUx dUy B₀ d) = -(1 / 2 : ℝ) • B₀ := by
  have h2 : ∑ d : VelDir, initPop cK cMu c 1 0 dUx dUy B₀ d =
      ∑ d : VelDir, initPopOrder1 cK cMu c dUx dUy B₀ d := Finset.sum_congr rfl fun d _ ↦ by
    ext k; fin_cases k <;> simp [initPop_apply, initPopOrder1_apply, equilPop_apply]
  rw [← h2, sum_initPop]; ext k; simp

end

/-- Decomposition of `initPop` into leading equilibrium and `Δt`-scaled first-order term. -/
theorem initPop_eq_equilPop_add_smul (cK cMu c dt : ℝ) (U₀ dUx dUy B₀ : EuclideanSpace ℝ (Fin 5))
    (d : VelDir) : initPop cK cMu c dt U₀ dUx dUy B₀ d =
      equilPop cK cMu c U₀ d + dt • initPopOrder1 cK cMu c dUx dUy B₀ d := by
  ext k; simp only [initPop_apply, initPopOrder1_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]; ring

section
variable (cK cMu c : ℝ) (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
  (f₀ f₁ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
  (U₀_init : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 5))
  (x : EuclideanSpace ℝ (Fin 2))

/-- Second-order consistency of `initPop` from the modified initial asymptotic relations:
if `f₀` is at equilibrium, `f₁` satisfies the modified asymptotic formula at `(x, 0)`,
`asympMacro0 f₀ (·, 0)` agrees with `U₀_init` on a spatial neighborhood of `x`, and
`asympMacro1 B f₁ (x, 0) = 0`, then `f₀ (x, 0) + Δt f₁ (x, 0) = initPop` for all `Δt` and `d`. -/
theorem initPop_second_order_consistent_of_eq
    (hf₀_diff : DifferentiableAt ℝ (asympMacro0 f₀) (x, 0))
    (h0 : ∀ d : VelDir, order0Residual cK cMu c 2 f₀ (x, 0) d = 0)
    (hic1_mod : ∀ d : VelDir, f₁ (x, 0) d = equilPop cK cMu c (asympMacro1 B f₁ (x, 0)) d +
      initPopOrder1 cK cMu c (partialX (asympMacro0 f₀) (x, 0))
        (partialY (asympMacro0 f₀) (x, 0)) (B (x, 0)) d)
    (hU₀_nhds : (fun y ↦ asympMacro0 f₀ (y, 0)) =ᶠ[𝓝 x] U₀_init)
    (hU₁_zero : asympMacro1 B f₁ (x, 0) = 0) :
    ∀ dt : ℝ, ∀ d : VelDir, f₀ (x, 0) d + dt • f₁ (x, 0) d = initPop cK cMu c dt (U₀_init x)
      (spatialX U₀_init x) (spatialY U₀_init x) (B (x, 0)) d := by
  intro dt d
  have hx : partialX (asympMacro0 f₀) (x, 0) = spatialX U₀_init x := by
    rw [partialX_eq_spatialX hf₀_diff, spatialX_apply, spatialX_apply, hU₀_nhds.fderiv_eq]
  have hy : partialY (asympMacro0 f₀) (x, 0) = spatialY U₀_init x := by
    rw [partialY_eq_spatialY hf₀_diff, spatialY_apply, spatialY_apply, hU₀_nhds.fderiv_eq]
  rw [show f₀ (x, 0) d = equilPop cK cMu c (U₀_init x) d from (by
      rw [← hU₀_nhds.eq_of_nhds]
      exact (order0Residual_eq_zero_iff cK cMu c two_ne_zero f₀ (x, 0) d).mp (h0 d)),
    show f₁ (x, 0) d = initPopOrder1 cK cMu c (spatialX U₀_init x) (spatialY U₀_init x)
        (B (x, 0)) d from (by
      rw [hic1_mod d, hU₁_zero, hx, hy]; ext k; fin_cases k <;> simp [equilPop_apply]),
    initPop_eq_equilPop_add_smul]

/-- Converse initialization characterization: if `f₀ (x, 0) d + Δt f₁ (x, 0) d = initPop` holds
for arbitrary `Δt > 0` and all `d : VelDir`, then `U^{(0)} (x, 0) = U₀_init x` and
`U^{(1)} (x, 0) = 0`. -/
theorem asympMacro_eq_of_forall_dt_eq_initPop
    (h : ∀ dt : ℝ, 0 < dt → ∀ d : VelDir, f₀ (x, 0) d + dt • f₁ (x, 0) d =
      initPop cK cMu c dt (U₀_init x) (spatialX U₀_init x) (spatialY U₀_init x) (B (x, 0)) d) :
    asympMacro0 f₀ (x, 0) = U₀_init x ∧ asympMacro1 B f₁ (x, 0) = 0 := by
  have hsum : ∀ dt : ℝ, 0 < dt → asympMacro0 f₀ (x, 0) +
      dt • (asympMacro1 B f₁ (x, 0) - (1 / 2 : ℝ) • B (x, 0)) =
      U₀_init x - (dt / 2) • B (x, 0) := fun dt hdt ↦ by
    have hs := congrArg (∑ d : VelDir, · d) (funext (h dt hdt))
    dsimp only at hs; rw [Finset.sum_add_distrib, ← Finset.smul_sum, sum_initPop] at hs
    simpa only [asympMacro0_apply, asympMacro1_apply, add_sub_cancel_right] using hs
  have hU₁ : asympMacro1 B f₁ (x, 0) = 0 := by
    ext k; have hk1 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k) (hsum 1 one_pos)
    have hk2 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k) (hsum 2 two_pos)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at hk1 hk2 ⊢; linarith
  refine ⟨?_, hU₁⟩; ext k
  have hk1 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k) (hsum 1 one_pos)
  have hkU₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k) hU₁
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply] at hk1 hkU₁ ⊢; linarith

end
/-- Direct second-order consistency of `initPop` from `order0Residual = 0`, `order1Residual = 0`,
and the first-order hyperbolic PDE at `(x, 0)`. -/
theorem initPop_second_order_consistent_of_order01 (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0)
    (W : VelDir → ℝ) (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (f₀ f₁ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
    (U₀_init : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 5))
    {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hS : IsOpen S) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : (x, (0 : ℝ)) ∈ S) (hf₀_diff : DifferentiableAt ℝ (asympMacro0 f₀) (x, 0))
    (h0 : ∀ q ∈ S, ∀ d : VelDir, order0Residual cK cMu c 2 f₀ q d = 0)
    (h1 : ∀ d : VelDir, order1Residual cK cMu c 2 W B f₀ f₁ (x, 0) d = 0)
    (hpde : partialT (asympMacro0 f₀) (x, 0) +
      partialX (fun q ↦ fluxX cK cMu (asympMacro0 f₀ q)) (x, 0) +
      partialY (fun q ↦ fluxY cK cMu (asympMacro0 f₀ q)) (x, 0) = B (x, 0))
    (hU₀_nhds : (fun y ↦ asympMacro0 f₀ (y, 0)) =ᶠ[𝓝 x] U₀_init)
    (hU₁_zero : asympMacro1 B f₁ (x, 0) = 0) :
    ∀ dt : ℝ, ∀ d : VelDir, f₀ (x, 0) d + dt • f₁ (x, 0) d = initPop cK cMu c dt (U₀_init x)
      (spatialX U₀_init x) (spatialY U₀_init x) (B (x, 0)) d := by
  refine initPop_second_order_consistent_of_eq cK cMu c B f₀ f₁ U₀_init x hf₀_diff
    (fun d ↦ h0 (x, 0) hx d) (fun d ↦ ?_) hU₀_nhds hU₁_zero
  have hmod := asymp_ic1_mod_eq cK cMu hc W B f₀ f₁ hS hx d hf₀_diff
    (fun q hq ↦ h0 q hq d) (h1 d) hpde
  dsimp only at hmod; rw [hmod, initPopOrder1_def]; ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
end ConsistentInitialization

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness -/

section ConsistencyWitness
/-- Non-vacuity witness: explicit smooth non-zero polynomial state `U(x, t) = t e₀ + x₀ e₂`
satisfying `order0Residual = 0`, `order1Residual = 0`, `order2Residual = 0`, `IsFirstOrderSol` at
leading and first order, second-order consistent initialization at `t = 0`, and the `O(Δt³)` LBE
step truncation bound. -/
theorem exists_nonzero_asymptotic_consistency_witness :
    ∃ (cK cMu c : ℝ) (W : VelDir → ℝ) (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
      (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5)),
      c ≠ 0 ∧ ContDiff ℝ 3 f₀ ∧ ContDiff ℝ 2 f₁ ∧ ContDiff ℝ 1 f₂ ∧
      (∀ p d, order0Residual cK cMu c 2 f₀ p d = 0) ∧
      (∀ p d, order1Residual cK cMu c 2 W B f₀ f₁ p d = 0) ∧
      (∀ p d, order2Residual cK cMu c 2 f₀ f₁ f₂ p d = 0) ∧
      IsFirstOrderSol cK cMu Set.univ 1 B (asympMacro0 f₀) ∧
      IsFirstOrderSol cK cMu Set.univ 1 0 (asympMacro1 B f₁) ∧
      asympMacro0 f₀ (dirSpaceX, (1 / 2 : ℝ)) ≠ 0 ∧
      (∀ x dt d, f₀ (x, 0) d + dt • f₁ (x, 0) d = initPop cK cMu c dt (asympMacro0 f₀ (x, 0))
        (spatialX (fun y ↦ asympMacro0 f₀ (y, 0)) x)
        (spatialY (fun y ↦ asympMacro0 f₀ (y, 0)) x) (B (x, 0)) d) ∧
      (∀ p d, ∃ C ≥ 0, ∀ dt ∈ Set.Icc (0 : ℝ) 1,
        ‖lbeStepResidual cK cMu c 2 dt W B (asympExpand2 f₀ f₁ f₂ dt) p d‖ ≤ C * dt ^ 3) := by
  let U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5) := fun p ↦
    p.2 • EuclideanSpace.single 0 (1 : ℝ) + (p.1 0) • EuclideanSpace.single 2 (1 : ℝ)
  let B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5) := fun p ↦
    partialT U p + partialX (fun q ↦ fluxX 1 1 (U q)) p + partialY (fun q ↦ fluxY 1 1 (U q)) p
  let f₀ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5) :=
    fun p d ↦ equilPop 1 1 4 (U p) d
  let f₁ : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5) :=
    fun p d ↦ -(1 / 2 : ℝ) • convDeriv 4 d (fun q ↦ f₀ q d) p
  have hU_cd : ContDiff ℝ 3 U := (contDiff_snd.smul contDiff_const).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst).smul contDiff_const)
  have hf₀_cd : ContDiff ℝ 3 f₀ := contDiff_pi.mpr fun d ↦ by
    have hc : ContDiff ℝ 3 (fun p ↦ equilPopCLM 1 1 4 d (U p)) :=
      (equilPopCLM 1 1 4 d).contDiff.comp hU_cd
    simpa [f₀, equilPop_eq_clm] using hc
  have hf₁_cd : ContDiff ℝ 2 f₁ := contDiff_pi.mpr fun d ↦
    (contDiff_const (c := -(1 / 2 : ℝ))).smul (contDiff_iff_contDiffAt.mpr fun p ↦
      ContDiffAt.convDeriv 4 d (contDiff_pi.mp hf₀_cd d).contDiffAt (m := 2) (by norm_num))
  have hmacro0 : asympMacro0 f₀ = U := funext fun p ↦ sum_equilPop 1 1 4 (U p)
  have h0 : ∀ p d, order0Residual 1 1 4 2 f₀ p d = 0 := fun p d ↦ by
    rw [order0Residual_apply, hmacro0]; simp [f₀]
  have hmacro1 : asympMacro1 B f₁ = 0 := by
    funext p; rw [asympMacro1_apply, show ∑ d : VelDir, f₁ p d = -(1 / 2 : ℝ) • B p by
      simp only [f₁, ← Finset.smul_sum]
      change -(1 / 2 : ℝ) • ∑ d : VelDir, convDeriv 4 d (fun q ↦ equilPop 1 1 4 (U q) d) p = _
      rw [sum_convDeriv_equilPop 1 1 (by norm_num : (4 : ℝ) ≠ 0)
        (hU_cd.differentiable (by norm_num) p)]]; ext k; simp
  have h1 : ∀ p d, order1Residual 1 1 4 2 (fun _ ↦ 0) B f₀ f₁ p d = 0 := fun p d ↦ by
    rw [order1Residual_apply, hmacro1, Pi.zero_apply, sub_self, zero_mul, zero_smul, add_zero,
      equilPop_eq_clm, map_zero, zero_sub, smul_neg]; ext k; simp [f₁]; ring
  have h2 : ∀ p d, order2Residual 1 1 4 2 f₀ f₁ 0 p d = 0 := fun p d ↦ by
    rw [order2Residual_eq_zero_iff_two 1 1 4 (fun _ ↦ 0) B f₀ f₁ 0 isOpen_univ (Set.mem_univ p) d
      (hf₀_cd.of_le (by norm_num)).contDiffOn ((hf₁_cd.differentiable (by norm_num)) p)
      (fun q _ d' ↦ h1 q d'), hmacro1]
    simp [asympMacro2_apply, equilPop_eq_clm, convDeriv_apply, partialT_apply,
      partialX_apply, partialY_apply]
  refine ⟨1, 1, 4, (fun _ ↦ 0), B, f₀, f₁, 0, by norm_num, hf₀_cd, hf₁_cd, contDiff_const, h0,
    h1, h2, isFirstOrderSol_asympMacro0_of_order01 1 1 (by norm_num) (fun _ ↦ 0) isOpen_univ B f₀ f₁
      (hf₀_cd.of_le (by norm_num)).contDiffOn (fun p _ d ↦ h0 p d) (fun p _ d ↦ h1 p d),
    isFirstOrderSol_asympMacro1_of_order012 1 1 (by norm_num) (fun _ ↦ 0) isOpen_univ B f₀ f₁ 0
      (hf₀_cd.of_le (by norm_num)).contDiffOn (hf₁_cd.of_le (by norm_num)).contDiffOn
      (fun p _ d ↦ h1 p d) (fun p _ d ↦ h2 p d),
    fun hc ↦ by
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) hc
      rw [hmacro0] at hk; simp [U] at hk,
    fun x dt d ↦ initPop_second_order_consistent_of_order01 1 1 (by norm_num) (fun _ ↦ 0) B f₀ f₁
      (fun y ↦ asympMacro0 f₀ (y, 0)) isOpen_univ (Set.mem_univ (x, 0))
      (hmacro0 ▸ hU_cd.differentiable (by norm_num) (x, 0)) (fun q _ d' ↦ h0 q d')
      (fun d' ↦ h1 (x, 0) d') (by rw [hmacro0]) EventuallyEq.rfl (by rw [hmacro1]; rfl) dt d,
    fun p d ↦ exists_norm_lbeStepResidual_asympExpand2_le 1 1 4 2 1 (fun _ ↦ 0) B f₀ f₁ 0
      isOpen_univ p d one_pos (fun _ _ ↦ Set.mem_univ _) hf₀_cd.contDiffOn hf₁_cd.contDiffOn
      contDiff_const.contDiffOn (h0 p d) (h1 p d) (h2 p d)⟩
end ConsistencyWitness
end Papers.arxiv_2408_01081.Elastodynamics
end
