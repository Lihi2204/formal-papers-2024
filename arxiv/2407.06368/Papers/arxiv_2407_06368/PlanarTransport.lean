/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Perletti, Ian A. B. Strachan, "Regular
   F -manifolds with eventual identities", arXiv:2407.06368v1, https://arxiv.org/abs/2407.06368,
   DOI: https://doi.org/10.1088/1751-8121/ad8793. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06368.CoordCalculus

import Mathlib.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Analysis.ODE.Frobenius

/-!
# Smooth Planar Linear Transport PDEs via Characteristic Straightening

Local smooth solvability of scalar first-order linear transport partial differential equations
`E₁ ∂₀ g + E₂ ∂₁ g - c g = rhs` on open domains in `EuclideanSpace ℝ (Fin 2)` around any point
where `E₁ ≠ 0`, together with local existence of a nowhere-vanishing smooth solution `a₂` to the
homogeneous commuting lead equation `E₁ ∂₀ a₂ + E₂ ∂₁ a₂ - a₂ ∂₁ E₂ = 0`.

## Main declarations

* `Papers.arxiv_2407_06368.exists_planarTransport_solution`: local smooth solution `g` with
  prescribed initial value `g(p) = g₀` to the planar linear transport PDE
  `E₁ ∂₀ g + E₂ ∂₁ g - c g = rhs` around a point `p` with `E₁(p) ≠ 0`.
* `Papers.arxiv_2407_06368.exists_planarCommutingLead`: local nowhere-vanishing smooth solution
  `a₂` with `a₂(p) = 1` to `E₁ ∂₀ a₂ + E₂ ∂₁ a₂ - a₂ ∂₁ E₂ = 0` around a point `p` with `E₁(p) ≠ 0`.

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`), Section 2.3 (lines 631–645 and
  864–875), equation `\label{Q}` (eq. (2.18)): planar characteristic PDE for the leading
  coefficient `a₂` and inhomogeneous planar transport steps in the construction of a commuting
  weak-eventual identity on a single Jordan block.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Manifold Set TauCeti TopologicalSpace
open PaperLib.Manifold PaperLib.Manifold.FManifold
open scoped ContDiff Topology

namespace Papers.arxiv_2407_06368

section PlanarTransport

local notation "Eucl2" => EuclideanSpace ℝ (Fin 2)
local notation "IEucl2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

private def planarTransportToProdCLM : Eucl2 →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

private def planarTransportOfProdCLM : ℝ × ℝ →L[ℝ] Eucl2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private def planarTransportProdEquiv : Eucl2 ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.equivOfInverse planarTransportToProdCLM planarTransportOfProdCLM
    (fun x ↦ by
      ext i
      fin_cases i
      · simp [planarTransportToProdCLM, planarTransportOfProdCLM, EuclideanSpace.basisFun_apply]
      · simp [planarTransportToProdCLM, planarTransportOfProdCLM, EuclideanSpace.basisFun_apply])
    (fun q ↦ by
      rcases q with ⟨a, b⟩
      ext <;>
        simp [planarTransportToProdCLM, planarTransportOfProdCLM, EuclideanSpace.basisFun_apply])

private theorem planarTransportProdEquiv_apply (x : Eucl2) :
    planarTransportProdEquiv x = (x 0, x 1) :=
  rfl

private theorem planarTransportProdEquiv_basisFun_zero :
    planarTransportProdEquiv (EuclideanSpace.basisFun (Fin 2) ℝ 0) = (1, 0) := by
  ext <;> simp [planarTransportProdEquiv_apply, EuclideanSpace.basisFun_apply]

private theorem planarTransportProdEquiv_basisFun_one :
    planarTransportProdEquiv (EuclideanSpace.basisFun (Fin 2) ℝ 1) = (0, 1) := by
  ext <;> simp [planarTransportProdEquiv_apply, EuclideanSpace.basisFun_apply]

private def planarTransportExtEucl {U : Opens Eucl2} (f : C^∞⟮IEucl2, U; ℝ⟯) : Eucl2 → ℝ :=
  fun z ↦ by classical exact if hz : z ∈ U then f ⟨z, hz⟩ else 0

private theorem planarTransport_extEucl_of_mem {U : Opens Eucl2} (f : C^∞⟮IEucl2, U; ℝ⟯)
    {z : Eucl2} (hz : z ∈ U) :
    planarTransportExtEucl f z = f ⟨z, hz⟩ := by
  dsimp [planarTransportExtEucl]
  exact dite_eq_left hz

private theorem planarTransport_extEucl_comp_val {U : Opens Eucl2} (f : C^∞⟮IEucl2, U; ℝ⟯) :
    planarTransportExtEucl f ∘ (Subtype.val : U → Eucl2) = f := by
  funext x
  exact planarTransport_extEucl_of_mem f x.2

private theorem planarTransport_contDiffOn_extEucl {U : Opens Eucl2} (f : C^∞⟮IEucl2, U; ℝ⟯) :
    ContDiffOn ℝ ∞ (planarTransportExtEucl f) (U : Set Eucl2) := by
  intro z hz
  let x : U := ⟨z, hz⟩
  have hAt : ContDiffAt ℝ ∞ (planarTransportExtEucl f) (x : Eucl2) :=
    contMDiffAt_iff_contDiffAt.1 <| contMDiffAt_subtype_iff.1 <| by
      change ContMDiffAt IEucl2 𝓘(ℝ) ∞ (planarTransportExtEucl f ∘ Subtype.val) x
      rw [planarTransport_extEucl_comp_val]
      exact f.contMDiff.contMDiffAt
  exact hAt.contDiffWithinAt

private theorem planarTransport_isFrobeniusIntegrableAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × F → ℝ →L[ℝ] F) (q : ℝ × F) :
    IsFrobeniusIntegrableAt f q := by
  rw [isFrobeniusIntegrableAt_iff]
  intro v w
  let B := fderiv ℝ f q
  let u₀ : ℝ × F := (1, f q 1)
  have hvec (t : ℝ) : (t, f q t) = t • u₀ := by
    refine Prod.ext (by simp [u₀]) ?_
    simpa [u₀] using (f q).map_smul t (1 : ℝ)
  change B (v, f q v) w = B (w, f q w) v
  rw [hvec v, hvec w]
  conv_lhs => rw [show w = w • (1 : ℝ) by simp]
  conv_rhs => rw [show v = v • (1 : ℝ) by simp]
  simp only [map_smul, smul_apply, smul_smul, mul_comm v w]

private theorem exists_planarTransport_ode_slice {E_src : Set (ℝ × ℝ)} (hE_open : IsOpen E_src)
    {x₀ y₀ : ℝ} (hxy : (x₀, y₀) ∈ E_src) {α β : ℝ × ℝ → ℝ}
    (hα : ContDiffOn ℝ ∞ α E_src) (hβ : ContDiffOn ℝ ∞ β E_src) (g₀ : ℝ) :
    ∃ (B : Set (ℝ × ℝ)) (ĝ : ℝ × ℝ → ℝ),
      IsOpen B ∧ B ⊆ E_src ∧ (x₀, y₀) ∈ B ∧ ContDiffOn ℝ ∞ ĝ B ∧ ĝ (x₀, y₀) = g₀ ∧
        ∀ q ∈ B, HasDerivAt (fun x ↦ ĝ (x, q.2)) (α q * ĝ q + β q) q.1 := by
  let π₁₂ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ (p.1, p.2.1)
  let Ω : Set (ℝ × (ℝ × ℝ)) := π₁₂ ⁻¹' E_src
  have hΩ_open : IsOpen Ω := hE_open.preimage (by dsimp [π₁₂]; fun_prop)
  have hbase_Ω : (x₀, (y₀, g₀)) ∈ Ω := hxy
  let F_ode : ℝ × (ℝ × ℝ) → ℝ →L[ℝ] ℝ × ℝ := fun p ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight (0, α (π₁₂ p) * p.2.2 + β (π₁₂ p))
  have hπ_cd : ContDiffOn ℝ ∞ π₁₂ Ω := (by dsimp [π₁₂]; fun_prop : ContDiff ℝ ∞ π₁₂).contDiffOn
  have hF_cd : ContDiffOn ℝ (((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) F_ode Ω := by
    have htop : (((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) = ∞ := by simp
    rw [htop]
    have hz_cd : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) Ω :=
      (contDiff_snd.comp contDiff_snd).contDiffOn
    have hrhs : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ α (π₁₂ p) * p.2.2 + β (π₁₂ p)) Ω :=
      ((hα.comp hπ_cd fun _ hp ↦ hp).mul hz_cd).add (hβ.comp hπ_cd fun _ hp ↦ hp)
    exact contDiffOn_const.smulRight (contDiffOn_const.prodMk hrhs)
  obtain ⟨sol, U_sol, hU_sol, hbase_sol, hsol_cd, hsol₀, hsol_init, hsol_deriv⟩ :=
    exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt (n := (⊤ : ℕ∞)) hF_cd
      (hΩ_open.mem_nhds hbase_Ω)
      (Eventually.of_forall (planarTransport_isFrobeniusIntegrableAt F_ode))
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.mem_nhds_iff.1 (hU_sol.mem_nhds hbase_sol)
  have hmem_U {x y : ℝ} (hx : x ∈ Metric.ball x₀ δ) (hy : y ∈ Metric.ball y₀ δ) :
      (x, (y, g₀)) ∈ U_sol := by
    apply hball_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hx, ?_⟩
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hy, hδ⟩
  have hsol_fst {x y : ℝ} (hx : x ∈ Metric.ball x₀ δ) (hy : y ∈ Metric.ball y₀ δ) :
      (sol (x, (y, g₀))).1 = y := by
    have hd (t : ℝ) (ht : t ∈ Metric.ball x₀ δ) :
        HasDerivAt (fun s ↦ (sol (s, (y, g₀))).1) 0 t := by
      have hfd := (hsol_deriv (t, (y, g₀)) (hmem_U ht hy)).fst.hasDerivAt
      simpa [F_ode] using hfd
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball x₀ δ).isPreconnected
      (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hd t ht).deriv) hx (Metric.mem_ball_self hδ)
    rw [hconst, hsol_init (y, g₀) (hmem_U (Metric.mem_ball_self hδ) hy)]
  let B : Set (ℝ × ℝ) := (Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ) ∩ E_src
  let ĝ : ℝ × ℝ → ℝ := fun q ↦ (sol (q.1, (q.2, g₀))).2
  have hB_open : IsOpen B := (Metric.isOpen_ball.prod Metric.isOpen_ball).inter hE_open
  have hxy_B : (x₀, y₀) ∈ B :=
    ⟨⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩, hxy⟩
  have hĝ_cd : ContDiffOn ℝ ∞ ĝ B := by
    have hsol_cd' : ContDiffOn ℝ ∞ sol U_sol := by simpa using hsol_cd
    have hemb : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (q.1, (q.2, g₀))) := by fun_prop
    exact contDiff_snd.comp_contDiffOn
      (hsol_cd'.comp hemb.contDiffOn fun q hq ↦ hmem_U hq.1.1 hq.1.2)
  refine ⟨B, ĝ, hB_open, Set.inter_subset_right, hxy_B, hĝ_cd,
    by simp [ĝ, hsol₀], fun q hq ↦ ?_⟩
  have hfd := (hsol_deriv (q.1, (q.2, g₀)) (hmem_U hq.1.1 hq.1.2)).snd.hasDerivAt
  have hfst_eq : (sol (q.1, (q.2, g₀))).1 = q.2 := hsol_fst hq.1.1 hq.1.2
  simpa [ĝ, F_ode, π₁₂, hfst_eq] using hfd

private theorem exists_planarTransport_prod {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ S) {E₁' E₂' c' rhs' : ℝ × ℝ → ℝ}
    (hE₁_cd : ContDiffOn ℝ ∞ E₁' S) (hE₂_cd : ContDiffOn ℝ ∞ E₂' S)
    (hc_cd : ContDiffOn ℝ ∞ c' S) (hrhs_cd : ContDiffOn ℝ ∞ rhs' S)
    (hE₁_ne : E₁' q₀ ≠ 0) (g₀ : ℝ) :
    ∃ (W_prod : Set (ℝ × ℝ)) (g' : ℝ × ℝ → ℝ),
      IsOpen W_prod ∧ W_prod ⊆ S ∧ q₀ ∈ W_prod ∧ ContDiffOn ℝ ∞ g' W_prod ∧ g' q₀ = g₀ ∧
        ∀ q ∈ W_prod,
          E₁' q * fderiv ℝ g' q (1, 0) + E₂' q * fderiv ℝ g' q (0, 1) - c' q * g' q = rhs' q := by
  let S₀ : Set (ℝ × ℝ) := S ∩ E₁' ⁻¹' ({0} : Set ℝ)ᶜ
  have hS₀ : IsOpen S₀ := hE₁_cd.continuousOn.isOpen_inter_preimage hS isOpen_compl_singleton
  have hq₀' : (q₀.1, q₀.2) ∈ S₀ := ⟨hq₀, hE₁_ne⟩
  let f_char : ℝ × ℝ → ℝ →L[ℝ] ℝ := fun q ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight (E₂' q / E₁' q)
  have hf_char : ContDiffOn ℝ (((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) f_char S₀ := by
    have htop : (((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) = ∞ := by simp
    rw [htop]
    exact contDiffOn_const.smulRight
      ((hE₂_cd.mono Set.inter_subset_left).div (hE₁_cd.mono Set.inter_subset_left)
        fun _ hq ↦ hq.2)
  obtain ⟨u, e, hu₀, -, hefun, hesrc, heOn, hesymmOn, hesol⟩ :=
    exists_frobenius_flat_coordinate (n := (⊤ : ℕ∞)) hf_char (hS₀.mem_nhds hq₀')
      (Eventually.of_forall (planarTransport_isFrobeniusIntegrableAt f_char))
  have heOn' : ContDiffOn ℝ ∞ e e.source := by simpa using heOn
  have hesymmOn' : ContDiffOn ℝ ∞ e.symm e.target := by simpa using hesymmOn
  have he_q₀ : e q₀ = q₀ := by
    rcases q₀ with ⟨x₀, y₀⟩
    rw [hefun]
    simp [hu₀]
  let E_src : Set (ℝ × ℝ) := e.source ∩ e ⁻¹' S₀
  have hE_src_open : IsOpen E_src := e.isOpen_inter_preimage hS₀
  have hq₀_E_src : (q₀.1, q₀.2) ∈ E_src := ⟨hesrc, by simpa [he_q₀] using hq₀'⟩
  have he_E_src : ContDiffOn ℝ ∞ e E_src := heOn'.mono Set.inter_subset_left
  have hα_cd : ContDiffOn ℝ ∞ (fun q ↦ c' (e q) / E₁' (e q)) E_src :=
    ((hc_cd.mono Set.inter_subset_left).comp he_E_src fun _ hq ↦ hq.2).div
      ((hE₁_cd.mono Set.inter_subset_left).comp he_E_src fun _ hq ↦ hq.2)
      fun _ hq ↦ hq.2.2
  have hβ_cd : ContDiffOn ℝ ∞ (fun q ↦ rhs' (e q) / E₁' (e q)) E_src :=
    ((hrhs_cd.mono Set.inter_subset_left).comp he_E_src fun _ hq ↦ hq.2).div
      ((hE₁_cd.mono Set.inter_subset_left).comp he_E_src fun _ hq ↦ hq.2)
      fun _ hq ↦ hq.2.2
  obtain ⟨B, ĝ, hB_open, hB_sub, hq₀_B, hĝ_cd, hĝ₀, hĝ_deriv⟩ :=
    exists_planarTransport_ode_slice hE_src_open hq₀_E_src hα_cd hβ_cd g₀
  let W_prod : Set (ℝ × ℝ) := e.target ∩ e.symm ⁻¹' B
  let g' : ℝ × ℝ → ℝ := fun q ↦ ĝ (e.symm q)
  have hW_open : IsOpen W_prod := e.isOpen_inter_preimage_symm hB_open
  have hW_sub_S₀ : W_prod ⊆ S₀ := by
    intro q hq
    have hmem : e.symm q ∈ E_src := hB_sub hq.2
    have heq : e (e.symm q) = q := e.right_inv hq.1
    simpa [heq] using hmem.2
  have hq₀_t : q₀ ∈ e.target := he_q₀ ▸ e.map_source hesrc
  have hsymm_q₀ : e.symm q₀ = q₀ := by
    conv_lhs => rw [← he_q₀]
    exact e.left_inv hesrc
  have hq₀_W : q₀ ∈ W_prod := ⟨hq₀_t, by simpa [hsymm_q₀] using hq₀_B⟩
  have hg'_cd : ContDiffOn ℝ ∞ g' W_prod :=
    hĝ_cd.comp (hesymmOn'.mono Set.inter_subset_left) fun _ hq ↦ hq.2
  refine ⟨W_prod, g', hW_open, hW_sub_S₀.trans Set.inter_subset_left, hq₀_W, hg'_cd,
    by simp [g', hsymm_q₀, hĝ₀], fun q hq ↦ ?_⟩
  let p₁ : ℝ × ℝ := e.symm q
  have hp₁_B : p₁ ∈ B := hq.2
  have hp₁_src : p₁ ∈ e.source := (hB_sub hp₁_B).1
  have hep₁ : e p₁ = q := e.right_inv hq.1
  have hγ : HasDerivAt (fun x ↦ e (x, p₁.2)) (1, E₂' q / E₁' q) p₁.1 := by
    have hfd := (hesol p₁ hp₁_src).hasDerivAt
    simpa [f_char, hep₁] using hfd
  have hg'_diff : DifferentiableAt ℝ g' q :=
    (hg'_cd.contDiffAt (hW_open.mem_nhds hq)).differentiableAt (by simp)
  have hchain : HasDerivAt (fun x ↦ g' (e (x, p₁.2)))
      (fderiv ℝ g' q (1, E₂' q / E₁' q)) p₁.1 := by
    have hpt : HasFDerivAt g' (fderiv ℝ g' q) (e (p₁.1, p₁.2)) := by
      simpa [hep₁] using hg'_diff.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := fun x ↦ e (x, p₁.2)) p₁.1 hpt hγ
  have hev : (fun x ↦ g' (e (x, p₁.2))) =ᶠ[𝓝 p₁.1] (fun x ↦ ĝ (x, p₁.2)) := by
    have hnear : ∀ᶠ x in 𝓝 p₁.1, (x, p₁.2) ∈ B :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hB_open.mem_nhds hp₁_B)
    filter_upwards [hnear] with x hx
    dsimp [g']
    rw [e.left_inv (hB_sub hx).1]
  have hode := hĝ_deriv p₁ hp₁_B
  have hderiv_eq : fderiv ℝ g' q (1, E₂' q / E₁' q) =
      c' q / E₁' q * g' q + rhs' q / E₁' q := by
    have hunique := (hchain.congr_of_eventuallyEq hev.symm).unique hode
    simpa [g', p₁, hep₁] using hunique
  have hdecomp : ((1 : ℝ), E₂' q / E₁' q) =
      ((1 : ℝ), (0 : ℝ)) + (E₂' q / E₁' q) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul, smul_eq_mul] at hderiv_eq
  have hne : E₁' q ≠ 0 := (hW_sub_S₀ hq).2
  have hmul : E₁' q * (fderiv ℝ g' q (1, 0) + E₂' q / E₁' q * fderiv ℝ g' q (0, 1)) =
      E₁' q * (c' q / E₁' q * g' q + rhs' q / E₁' q) :=
    congrArg (E₁' q * ·) hderiv_eq
  have hcancel_c : E₁' q * (c' q / E₁' q * g' q) = c' q * g' q := by
    field_simp [hne]
  have hcancel_rhs : E₁' q * (rhs' q / E₁' q) = rhs' q := mul_div_cancel₀ _ hne
  have hcancel_E₂ : E₁' q * (E₂' q / E₁' q * fderiv ℝ g' q (0, 1)) =
      E₂' q * fderiv ℝ g' q (0, 1) := by
    field_simp [hne]
  rw [mul_add, mul_add, hcancel_E₂, hcancel_c, hcancel_rhs] at hmul
  linarith

/-- Local smooth existence with prescribed initial value `g(p) = g₀` for the scalar planar linear
transport PDE `E₁ ∂₀ g + E₂ ∂₁ g - c g = rhs` on an open neighborhood `W₁₂ ≤ V₁₂` of any point
`p : V₁₂` at which `E₁(p) ≠ 0`. -/
theorem exists_planarTransport_solution {V₁₂ : Opens (EuclideanSpace ℝ (Fin 2))} (p : V₁₂)
    (E₁ E₂ c rhs : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), V₁₂; ℝ⟯) (hE₁ : E₁ p ≠ 0) (g₀ : ℝ) :
    ∃ (W₁₂ : Opens (EuclideanSpace ℝ (Fin 2))) (hW : W₁₂ ≤ V₁₂)
      (hp : (p : EuclideanSpace ℝ (Fin 2)) ∈ W₁₂)
      (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), W₁₂; ℝ⟯),
      g ⟨(p : EuclideanSpace ℝ (Fin 2)), hp⟩ = g₀ ∧
        restrictSmoothFun hW E₁ * coordDeriv 0 g +
          restrictSmoothFun hW E₂ * coordDeriv 1 g -
          restrictSmoothFun hW c * g = restrictSmoothFun hW rhs := by
  let S : Set (ℝ × ℝ) := planarTransportProdEquiv.symm ⁻¹' (V₁₂ : Set Eucl2)
  have hS : IsOpen S := V₁₂.isOpen.preimage planarTransportProdEquiv.symm.continuous
  let q₀ : ℝ × ℝ := planarTransportProdEquiv (p : Eucl2)
  have hq₀ : q₀ ∈ S := by
    simp [S, q₀]
  let pull (f : C^∞⟮IEucl2, V₁₂; ℝ⟯) : ℝ × ℝ → ℝ :=
    fun q ↦ planarTransportExtEucl f (planarTransportProdEquiv.symm q)
  have hpull_cd (f : C^∞⟮IEucl2, V₁₂; ℝ⟯) : ContDiffOn ℝ ∞ (pull f) S :=
    (planarTransport_contDiffOn_extEucl f).comp
      planarTransportProdEquiv.symm.contDiff.contDiffOn fun _ hq ↦ hq
  have hpull_eval (f : C^∞⟮IEucl2, V₁₂; ℝ⟯) (x : V₁₂) :
      pull f (planarTransportProdEquiv (x : Eucl2)) = f x := by
    simp [pull, planarTransport_extEucl_of_mem f x.2]
  have hE₁_q₀ : pull E₁ q₀ ≠ 0 := by
    simpa [q₀, hpull_eval E₁ p] using hE₁
  obtain ⟨W_prod, g', hW_open, hW_sub, hq₀_W, hg'_cd, hg'₀, hg'_pde⟩ :=
    exists_planarTransport_prod hS hq₀ (hpull_cd E₁) (hpull_cd E₂) (hpull_cd c) (hpull_cd rhs)
      hE₁_q₀ g₀
  let W₁₂ : Opens Eucl2 :=
    ⟨planarTransportProdEquiv ⁻¹' W_prod, hW_open.preimage planarTransportProdEquiv.continuous⟩
  have hW : W₁₂ ≤ V₁₂ := by
    intro z hz
    have hmem : planarTransportProdEquiv z ∈ S := hW_sub hz
    simpa [S] using hmem
  have hp : (p : Eucl2) ∈ W₁₂ := hq₀_W
  let G : Eucl2 → ℝ := fun z ↦ g' (planarTransportProdEquiv z)
  have hG_cd : ContDiffOn ℝ ∞ G (W₁₂ : Set Eucl2) :=
    hg'_cd.comp planarTransportProdEquiv.contDiff.contDiffOn fun _ hz ↦ hz
  have hG_cmd : ContMDiff IEucl2 𝓘(ℝ) ∞ (fun x : W₁₂ ↦ G (x : Eucl2)) := fun x ↦
    contMDiffAt_subtype_iff.2 <| contMDiffAt_iff_contDiffAt.2 <|
      hG_cd.contDiffAt (W₁₂.isOpen.mem_nhds x.2)
  let g : C^∞⟮IEucl2, W₁₂; ℝ⟯ := ⟨fun x ↦ G (x : Eucl2), hG_cmd⟩
  refine ⟨W₁₂, hW, hp, g, hg'₀, ?_⟩
  ext x
  have hG_eq : (G ∘ (Subtype.val : W₁₂ → Eucl2)) = g := rfl
  let q : ℝ × ℝ := planarTransportProdEquiv (x : Eucl2)
  have hq_W : q ∈ W_prod := x.2
  have hg'_diff : DifferentiableAt ℝ g' q :=
    (hg'_cd.contDiffAt (hW_open.mem_nhds hq_W)).differentiableAt (by simp)
  have hG_fderiv : fderiv ℝ G (x : Eucl2) =
      (fderiv ℝ g' q).comp (planarTransportProdEquiv : Eucl2 →L[ℝ] ℝ × ℝ) :=
    (hg'_diff.hasFDerivAt.comp (x : Eucl2) planarTransportProdEquiv.hasFDerivAt).fderiv
  have hd0 : coordDeriv 0 g x = fderiv ℝ g' q (1, 0) := by
    rw [coordDeriv_apply_of_eventuallyEq 0 g (EventuallyEq.of_eq hG_eq), hG_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      planarTransportProdEquiv_basisFun_zero]
  have hd1 : coordDeriv 1 g x = fderiv ℝ g' q (0, 1) := by
    rw [coordDeriv_apply_of_eventuallyEq 1 g (EventuallyEq.of_eq hG_eq), hG_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      planarTransportProdEquiv_basisFun_one]
  let xV : V₁₂ := Opens.inclusion hW x
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    Pi.sub_apply, Pi.add_apply, Pi.mul_apply, restrictSmoothFun_apply, hd0, hd1]
  have h1 : E₁ xV = pull E₁ q := (hpull_eval E₁ xV).symm
  have h2 : E₂ xV = pull E₂ q := (hpull_eval E₂ xV).symm
  have h3 : c xV = pull c q := (hpull_eval c xV).symm
  have h4 : rhs xV = pull rhs q := (hpull_eval rhs xV).symm
  have hg_val : g x = g' q := rfl
  rw [h1, h2, h3, h4, hg_val]
  exact hg'_pde q hq_W

/-- Local existence of a nowhere-vanishing smooth solution `a₂` with `a₂(p) = 1` to the planar
homogeneous commuting lead PDE `E₁ ∂₀ a₂ + E₂ ∂₁ a₂ - a₂ ∂₁ E₂ = 0` on an open neighborhood
`W₁₂ ≤ V₁₂` of any point `p : V₁₂` at which `E₁(p) ≠ 0`. -/
theorem exists_planarCommutingLead {V₁₂ : Opens (EuclideanSpace ℝ (Fin 2))} (p : V₁₂)
    (E₁ E₂ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), V₁₂; ℝ⟯) (hE₁ : E₁ p ≠ 0) :
    ∃ (W₁₂ : Opens (EuclideanSpace ℝ (Fin 2))) (hW : W₁₂ ≤ V₁₂)
      (hp : (p : EuclideanSpace ℝ (Fin 2)) ∈ W₁₂)
      (a₂ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), W₁₂; ℝ⟯),
      a₂ ⟨(p : EuclideanSpace ℝ (Fin 2)), hp⟩ = 1 ∧
        (∀ q : W₁₂, a₂ q ≠ 0) ∧
        restrictSmoothFun hW E₁ * coordDeriv 0 a₂ +
          restrictSmoothFun hW E₂ * coordDeriv 1 a₂ -
          a₂ * coordDeriv 1 (restrictSmoothFun hW E₂) = 0 := by
  obtain ⟨W₀, hW₀, hp₀, g, hg_init, hg_pde⟩ :=
    exists_planarTransport_solution p E₁ E₂ (coordDeriv 1 E₂) 0 hE₁ 1
  let W₁₂ : Opens Eucl2 :=
    ⟨(W₀ : Set Eucl2) ∩ planarTransportExtEucl g ⁻¹' ({0} : Set ℝ)ᶜ,
      (planarTransport_contDiffOn_extEucl g).continuousOn.isOpen_inter_preimage
        W₀.isOpen isOpen_compl_singleton⟩
  have hW₁₂_W₀ : W₁₂ ≤ W₀ := fun _ hz ↦ hz.1
  have hW : W₁₂ ≤ V₁₂ := hW₁₂_W₀.trans hW₀
  have hp : (p : Eucl2) ∈ W₁₂ := by
    refine ⟨hp₀, ?_⟩
    change planarTransportExtEucl g (p : Eucl2) ≠ 0
    rw [planarTransport_extEucl_of_mem g hp₀, hg_init]
    exact one_ne_zero
  let a₂ : C^∞⟮IEucl2, W₁₂; ℝ⟯ := restrictSmoothFun hW₁₂_W₀ g
  have hrest_comp (f : C^∞⟮IEucl2, V₁₂; ℝ⟯) :
      restrictSmoothFun hW₁₂_W₀ (restrictSmoothFun hW₀ f) = restrictSmoothFun hW f := by
    ext x
    simp only [restrictSmoothFun_apply]
  refine ⟨W₁₂, hW, hp, a₂, ?_, ?_, ?_⟩
  · rw [restrictSmoothFun_apply]
    exact hg_init
  · intro q
    rw [restrictSmoothFun_apply]
    have hq_ne : planarTransportExtEucl g (q : Eucl2) ≠ 0 := q.2.2
    rwa [planarTransport_extEucl_of_mem g q.2.1] at hq_ne
  · have hpde := congrArg (restrictSmoothFun hW₁₂_W₀) hg_pde
    simp only [map_sub, map_add, map_mul, map_zero, hrest_comp,
      restrictSmoothFun_coordDeriv] at hpde
    change restrictSmoothFun hW E₁ * coordDeriv 0 a₂ +
        restrictSmoothFun hW E₂ * coordDeriv 1 a₂ -
        coordDeriv 1 (restrictSmoothFun hW E₂) * a₂ = 0 at hpde
    rw [mul_comm (coordDeriv 1 (restrictSmoothFun hW E₂)) a₂] at hpde
    exact hpde

end PlanarTransport

end Papers.arxiv_2407_06368
