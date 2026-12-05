module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Guy Caputo, Adel Hamdi, "Tracking
   disturbances in transmission networks", arXiv:2411.05462 (v1),
   https://arxiv.org/abs/2411.05462, DOI: https://doi.org/10.1088/1361-6420/ade4f8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2411_05462.HealthyState
public import Papers.arxiv_2411_05462.Model
public import Papers.arxiv_2411_05462.Strategic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Inversion Using Dominantly Absorbent Observation Sets

This module formalizes the Section 3.2 residual linear system and Section 4 of Jean-Guy Caputo
and Adel Hamdi, *"Tracking disturbances in transmission networks"* (`arXiv:2411.05462v1`), in
Lean under standard Lean axioms:

1. **Residual linear system**: `subLaplacian` (`Δ(S; ℰ)`), `residualObsRhs` (`d^R_n(t)`),
   `residual_linear_system_iff`, `residual_linear_system_eq`, automatic `C²` regularity on `S`
   under `(C2)` (`obs_contDiffOn_two_and_subLaplacian_eq`), and homogeneous-observation
   Carathéodory uniqueness (`residual_linear_system_caratheodory`).
2. **Dominantly absorbent sets**: `IsDominantlyAbsorbent`, rank and nullspace characterizations,
   superset monotonicity (`IsDominantlyAbsorbent.mono`), vertex-count dominance
   (`N_S ≥ N_E ↔ N_S ≥ N/2`), and absorbency (`isAbsorbent_of_isDominantlyAbsorbent`).
3. **Joint vertices and obstruction**: `isCutVertex_iff_card_connectedComponent_lt` and both the
   literal (`S ⊆ B₁`) and joint-included (`S ⊆ insert k B₁`, `|B₂| ≥ 2`) forms of the joint
   obstruction theorem (`not_isDominantlyAbsorbent_of_subset_component`,
   `not_isDominantlyAbsorbent_of_subset_insert_cutVertex`).
4. **Detection, identifiability, and Algorithm 2**: `detection_iff_of_isDominantlyAbsorbent`,
   `identifiability_of_isDominantlyAbsorbent`,
   `identifiability_of_isDominantlyAbsorbent_of_memLp`,
   `nonObs_residual_existsUnique_of_isDominantlyAbsorbent`, and
   `algorithm2_reconstruction_unique`.

## Source correspondence and errata

* `ch.tex`: Section 3.2, Section 4.1, Section 4.2 (`\label{Th_Identifiability}`, Algorithm 2).
* In Theorem `\ref{jointtheorem}` (`ch.tex`, line 622), `$k \ge N/2$` is a typographical slip for
  `$N_{\mathcal{S}} \ge N/2$` (`k = 3` is the joint vertex in the `N = 6` Figure 1 example), and
  the illustrative set `S = {1, 2, 3, 4}` (`ch.tex`, line 653) includes the joint vertex `k = 3`
  with `{5, 6}` of size `2`; both literal and joint-included statements are proved below.
* Proposition 4.2 (`\label{Link_DA_A}`, `ch.tex`, lines 587–598) uses domination of
  non-observation vertices (`IsAbsorbent` / `G.IsDominatingSet`, Eq. `(4.1)`), rather than the
  stronger total-domination wording of Definition 2.3 (`IsTotalAbsorbent` /
  `G.IsTotalDominatingSet`, which fails on Figure 1 with `S = {1, 2, 5}`).
-/

public section
noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff InnerProductSpace Matrix Topology

namespace Papers.arxiv_2411_05462

open Matrix SimpleGraph

/-! ### 1. Sub-Laplacian Matrix and Residual Linear System -/

section ResidualLinearSystem

variable {V : Type*}

/-- The `N_S × N_E` submatrix `Δ(S; ℰ)` of `laplacianMatrix G` from `S` to `nonObsFinset S`. -/
def subLaplacian (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) : Matrix {n // n ∈ S} {m // m ∈ nonObsFinset S} ℝ :=
  Matrix.of fun n m ↦ laplacianMatrix G n.1 m.1

theorem subLaplacian_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) :
    subLaplacian G S = Matrix.of fun n m ↦ laplacianMatrix G n.1 m.1 := by
  unfold subLaplacian; rfl

@[simp, grind =]
theorem subLaplacian_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (n : {n // n ∈ S}) (m : {m // m ∈ nonObsFinset S}) :
    subLaplacian G S n m = laplacianMatrix G n.1 m.1 := by
  unfold subLaplacian; rfl

/-- Because `S` and `nonObsFinset S` are disjoint, `subLaplacian G S n m` is `1` on edges and `0`
otherwise. -/
theorem subLaplacian_apply_eq_ite (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (n : {n // n ∈ S}) (m : {m // m ∈ nonObsFinset S}) :
    subLaplacian G S n m = if G.Adj n.1 m.1 then 1 else 0 := by
  rw [subLaplacian_apply,
    laplacianMatrix_apply_ne G fun h : n.1 = m.1 ↦ (mem_nonObsFinset_iff S m.1).mp m.2 (h ▸ n.2)]

theorem subLaplacian_mulVec_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (x : {m // m ∈ nonObsFinset S} → ℝ) (n : {n // n ∈ S}) :
    (subLaplacian G S *ᵥ x) n =
      ∑ m : {m // m ∈ nonObsFinset S}, laplacianMatrix G n.1 m.1 * x m := by
  simp [Matrix.mulVec, dotProduct]

private lemma subLaplacian_mulVec_single_one (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (m₀ : {m // m ∈ nonObsFinset S}) (n : {n // n ∈ S}) :
    (subLaplacian G S *ᵥ Pi.single m₀ (1 : ℝ)) n = laplacianMatrix G n.1 m₀.1 := by
  rw [subLaplacian_mulVec_apply, Finset.sum_eq_single m₀]
  · simp
  · intro m _ hm; simp [Pi.single_eq_of_ne hm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Decomposition of `(laplacianToCLM G x) n.1` (`n ∈ S`) across `S` and `nonObsFinset S`. -/
theorem laplacianToCLM_apply_eq_add_subLaplacian (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (x : EuclideanSpace ℝ V) (n : {n // n ∈ S}) :
    laplacianToCLM G x n.1 =
      (∑ m : {m // m ∈ S}, laplacianMatrix G n.1 m.1 * x m.1) +
        (subLaplacian G S *ᵥ fun m ↦ x m.1) n := by
  rw [laplacianToCLM_apply, subLaplacian_mulVec_apply]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_coe_sort S (fun m ↦ laplacianMatrix G n.1 m * x m),
    Finset.sum_coe_sort (nonObsFinset S) (fun m ↦ laplacianMatrix G n.1 m * x m),
    nonObsFinset_def, add_comm]
  exact (Finset.sum_sdiff (Finset.subset_univ S)).symm

/-- Observed right-hand side `d^R_n(t) = x''_n(t) + η x'_n(t) - ∑_{m ∈ S} Δ_{nm} x_m(t)`. -/
def residualObsRhs (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (η : ℝ) (X Vdot Vddot : ℝ → EuclideanSpace ℝ V) (t : ℝ)
    (n : {n // n ∈ S}) : ℝ :=
  Vddot t n.1 + η * Vdot t n.1 - ∑ m : {m // m ∈ S}, laplacianMatrix G n.1 m.1 * X t m.1

theorem residualObsRhs_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (η : ℝ) (X Vdot Vddot : ℝ → EuclideanSpace ℝ V) (t : ℝ) :
    residualObsRhs G S η X Vdot Vddot t = fun n ↦
      Vddot t n.1 + η * Vdot t n.1 - ∑ m : {m // m ∈ S}, laplacianMatrix G n.1 m.1 * X t m.1 := by
  unfold residualObsRhs; rfl

@[simp, grind =]
theorem residualObsRhs_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (η : ℝ) (X Vdot Vddot : ℝ → EuclideanSpace ℝ V) (t : ℝ) (n : {n // n ∈ S}) :
    residualObsRhs G S η X Vdot Vddot t n =
      Vddot t n.1 + η * Vdot t n.1 - ∑ m : {m // m ∈ S}, laplacianMatrix G n.1 m.1 * X t m.1 := by
  unfold residualObsRhs; rfl

/-- Equivalence between the homogeneous relation on `S` and `Δ(S; ℰ) X^R_ℰ(t) = d^R(t)`. -/
theorem residual_linear_system_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (η : ℝ) (X Vdot Vddot : ℝ → EuclideanSpace ℝ V) (t : ℝ) :
    (∀ n ∈ S, Vddot t n + η * Vdot t n - laplacianToCLM G (X t) n = 0) ↔
      subLaplacian G S *ᵥ (fun m ↦ X t m.1) = residualObsRhs G S η X Vdot Vddot t := by
  refine ⟨fun h ↦ funext fun n ↦ ?_, fun h n hn ↦ ?_⟩
  · have hn := h n.1 n.2
    rw [laplacianToCLM_apply_eq_add_subLaplacian G S (X t) n] at hn
    rw [residualObsRhs_apply]; linarith
  · have hn' := congrFun h ⟨n, hn⟩
    rw [residualObsRhs_apply] at hn'
    rw [laplacianToCLM_apply_eq_add_subLaplacian G S (X t) ⟨n, hn⟩]; linarith

/-- Classical pointwise `C²` form of `Δ(S; ℰ) X^R_ℰ(t) = d^R(t)` when `Fdis t` vanishes on `S`. -/
theorem residual_linear_system_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (η : ℝ) {XR Fdis : ℝ → EuclideanSpace ℝ V} {t : ℝ}
    (hode : iteratedDeriv 2 XR t + η • deriv XR t - laplacianToCLM G (XR t) = Fdis t)
    (hFdis : ∀ n ∈ S, Fdis t n = 0) :
    subLaplacian G S *ᵥ (fun m ↦ XR t m.1) =
      residualObsRhs G S η XR (deriv XR) (iteratedDeriv 2 XR) t := by
  rw [← residual_linear_system_iff]; intro n hn
  simpa [hFdis n hn] using congrFun (congrArg WithLp.ofLp hode) n

private lemma continuousOn_eq_zero_of_Ioo {E : Type*} [TopologicalSpace E] [T2Space E] [Zero E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ t ∈ Ioo a b, f t = 0) {t : ℝ} (ht : t ∈ Icc a b) : f t = 0 := by
  have hne : (𝓝[Ioo a b] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ ht)
  exact tendsto_nhds_unique ((hf t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (h0 s hs).symm))

private lemma eq_zero_on_Icc_of_intervalIntegral_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b) {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) (hint : ∀ t ∈ Icc a b, ∫ s in a..t, g s = 0)
    {t : ℝ} (ht : t ∈ Icc a b) : g t = 0 := by
  have hI : IntervalIntegrable g volume a t :=
    (hg.mono (uIcc_subset_Icc ⟨le_rfl, hab.le⟩ ht)).intervalIntegrable
  have hfact : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hd₁ : HasDerivWithinAt (fun s ↦ ∫ u in a..s, g u) (g t) (Icc a b) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hI
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)
  have hd₂ : HasDerivWithinAt (fun s ↦ ∫ u in a..s, g u) 0 (Icc a b) t :=
    (hasDerivWithinAt_const t (Icc a b) (0 : E)).congr (fun s hs ↦ hint s hs) (hint t ht)
  exact (hd₁.derivWithin (uniqueDiffOn_Icc hab t ht)).symm.trans
    (hd₂.derivWithin (uniqueDiffOn_Icc hab t ht))

private lemma obs_velocity_integral_eq {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η a b : ℝ} {Fdis XR VR : ℝ → EuclideanSpace ℝ V}
    (hFdis : IntegrableOn Fdis (Ioo a b)) (hsol : IsNetworkSolOn G η Fdis a b XR VR)
    {n : V} (hC2n : ∀ᵐ t ∂volume.restrict (Ioo a b), Fdis t n = 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    VR t n = VR a n + ∫ s in a..t, (laplacianToCLM G (XR s) n - η * VR s n) := by
  have hab : a ≤ b := ht.1.trans ht.2
  rcases (isNetworkSolOn_def G η Fdis a b XR VR).mp hsol with ⟨hX, hV, _, hIv⟩
  let proj : EuclideanSpace ℝ V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : V ↦ ℝ) n
  have hcont : ContinuousOn (fun s ↦ laplacianToCLM G (XR s) - η • VR s) (Icc a b) :=
    ((laplacianToCLM G).continuous.comp_continuousOn hX).sub (ContinuousOn.const_smul hV η)
  have hi1 := (hcont.mono (uIcc_subset_Icc ⟨le_rfl, hab⟩ ht)).intervalIntegrable (μ := volume)
  have hi2 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hFdis).mono_set
    (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
  have hv := congrArg proj (hIv t ht)
  rw [map_add, ← proj.intervalIntegral_comp_comm (hi1.add hi2)] at hv
  change VR t n = VR a n +
    ∫ s in a..t, (laplacianToCLM G (XR s) n - η * VR s n + Fdis s n) at hv
  rw [hv]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hIoc : ∀ᵐ s ∂volume.restrict (Ioc a b), Fdis s n = 0 :=
    (Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b))).symm ▸ hC2n
  rw [ae_restrict_iff' measurableSet_Ioc] at hIoc
  filter_upwards [hIoc] with s hs hst
  rw [uIoc_of_le ht.1] at hst
  simp [hs ⟨hst.1, hst.2.trans ht.2⟩]

/-- Under condition `(C2)` on `(a, b)`, every Carathéodory solution `(XR, VR)` is automatically
`C²` on `(a, b)` at every observation vertex `n ∈ S` and satisfies `Δ(S; ℰ) X^R_ℰ(t) = d^R(t)`
pointwise on `(a, b)` without extra smoothness assumptions on `Fdis`. -/
theorem obs_contDiffOn_two_and_subLaplacian_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (η : ℝ) {a b : ℝ}
    {Fdis XR VR : ℝ → EuclideanSpace ℝ V} (hFdis : IntegrableOn Fdis (Ioo a b))
    (hsol : IsNetworkSolOn G η Fdis a b XR VR)
    (hC2 : ∀ n ∈ S, ∀ᵐ t ∂volume.restrict (Ioo a b), Fdis t n = 0) :
    (∀ n ∈ S, ContDiffOn ℝ 2 (fun s ↦ XR s n) (Ioo a b)) ∧
    (∀ t ∈ Ioo a b, ∀ n ∈ S, deriv (fun s ↦ XR s n) t = VR t n) ∧
    (∀ t ∈ Ioo a b,
      subLaplacian G S *ᵥ (fun m ↦ XR t m.1) =
        fun n ↦ iteratedDeriv 2 (fun s ↦ XR s n.1) t + η * deriv (fun s ↦ XR s n.1) t -
          ∑ m : {m // m ∈ S}, laplacianMatrix G n.1 m.1 * XR t m.1) := by
  rcases (isNetworkSolOn_def G η Fdis a b XR VR).mp hsol with ⟨hXcont, hVcont, _, _⟩
  have hg_cont : ∀ n : V,
      ContinuousOn (fun s ↦ laplacianToCLM G (XR s) n - η * VR s n) (Icc a b) := fun n ↦ by
    let proj : EuclideanSpace ℝ V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : V ↦ ℝ) n
    exact (proj.continuous.comp_continuousOn
      ((laplacianToCLM G).continuous.comp_continuousOn hXcont)).sub
      (continuousOn_const.mul (proj.continuous.comp_continuousOn hVcont))
  have hdx : ∀ t ∈ Ioo a b, ∀ n : V, HasDerivAt (fun s ↦ XR s n) (VR t n) t := fun t ht n ↦
    (PiLp.proj 2 (fun _ : V ↦ ℝ) n).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_of_isNetworkSolOn hsol ht)
  have hdv : ∀ n ∈ S, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ VR s n) (laplacianToCLM G (XR t) n - η * VR t n) t := by
    intro n hn t ht
    have hab : a < b := ht.1.trans ht.2
    have hsub : uIcc a t ⊆ Icc a b := uIcc_subset_Icc ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self ht)
    have hI := ((hg_cont n).mono hsub).intervalIntegrable (μ := volume)
    have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hmeas : StronglyMeasurableAtFilter
        (fun s ↦ laplacianToCLM G (XR s) n - η * VR s n) (𝓝 t) volume :=
      ((hg_cont n).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hd_int := (intervalIntegral.integral_hasDerivAt_right hI hmeas
      ((hg_cont n).continuousAt hnhds)).const_add (VR a n)
    refine hd_int.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with s hs
    exact obs_velocity_integral_eq hFdis hsol (hC2 n hn) hs
  refine ⟨fun n hn ↦ ?_, fun t ht n _ ↦ (hdx t ht n).deriv, fun t ht ↦ funext fun n ↦ ?_⟩
  · have hv_c1 : ContDiffOn ℝ 1 (fun s ↦ VR s n) (Ioo a b) := by
      rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun t ht ↦ (hdv n hn t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiffOn_zero]
      exact ((hg_cont n).mono Ioo_subset_Icc_self).congr fun t ht ↦ (hdv n hn t ht).deriv
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun t ht ↦ (hdx t ht n).differentiableAt.differentiableWithinAt, by simp,
      hv_c1.congr fun t ht ↦ (hdx t ht n).deriv⟩
  · have hderiv_eq : deriv (fun s ↦ XR s n.1) =ᶠ[𝓝 t] (fun s ↦ VR s n.1) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact (hdx s hs n.1).deriv
    have hiter : iteratedDeriv 2 (fun s ↦ XR s n.1) t =
        laplacianToCLM G (XR t) n.1 - η * VR t n.1 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv.eq_of_nhds,
        (hdv n.1 n.2 t ht).deriv]
    rw [hiter, (hdx t ht n.1).deriv, laplacianToCLM_apply_eq_add_subLaplacian G S (XR t) n]; ring

/-- **Homogeneous-observation Carathéodory residual system**: if `(X, Vdot)` solves the
Carathéodory equation on `[a, b]` (`a < b`) with forcing vanishing a.e. on `S` and `X = 0` on
`S × (a, b)`, then `X` and `Vdot` vanish on `S × [a, b]` and `subLaplacian G S *ᵥ X_ℰ(t) = 0`
on `[a, b]`. -/
theorem residual_linear_system_caratheodory (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (η : ℝ) {a b : ℝ} (hab : a < b)
    {Fdis X Vdot : ℝ → EuclideanSpace ℝ V} (hFdis : IntegrableOn Fdis (Ioo a b))
    (hsol : IsNetworkSolOn G η Fdis a b X Vdot)
    (hC2 : ∀ n ∈ S, ∀ᵐ t ∂volume.restrict (Ioo a b), Fdis t n = 0)
    (hobs : ∀ t ∈ Ioo a b, ∀ n ∈ S, X t n = 0) :
    (∀ t ∈ Icc a b, ∀ n ∈ S, X t n = 0) ∧
    (∀ t ∈ Icc a b, ∀ n ∈ S, Vdot t n = 0) ∧
    (∀ t ∈ Icc a b, subLaplacian G S *ᵥ (fun m ↦ X t m.1) = 0) := by
  rcases (isNetworkSolOn_def G η Fdis a b X Vdot).mp hsol with ⟨hX, hV, _, _⟩
  obtain ⟨_, hderiv, hsys⟩ := obs_contDiffOn_two_and_subLaplacian_eq G S η hFdis hsol hC2
  have hev : ∀ t ∈ Ioo a b, ∀ n ∈ S, (fun s ↦ X s n) =ᶠ[𝓝 t] (0 : ℝ → ℝ) := fun t ht n hn ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hobs s hs n hn
  have hV_Ioo : ∀ t ∈ Ioo a b, ∀ n ∈ S, Vdot t n = 0 := fun t ht n hn ↦ by
    rw [← hderiv t ht n hn]; simpa using (hev t ht n hn).deriv.eq_of_nhds
  have hsys_Ioo : ∀ t ∈ Ioo a b, ∀ n : {n // n ∈ S},
      (subLaplacian G S *ᵥ fun m ↦ X t m.1) n = 0 := fun t ht n ↦ by
    rw [congrFun (hsys t ht) n]
    have hd1 : deriv (fun s ↦ X s n.1) t = 0 := by
      simpa using (hev t ht n.1 n.2).deriv.eq_of_nhds
    have hd2 : iteratedDeriv 2 (fun s ↦ X s n.1) t = 0 := by
      simpa using (hev t ht n.1 n.2).iteratedDeriv_eq 2
    simp [hd1, hd2, fun m : {m // m ∈ S} ↦ hobs t ht m.1 m.2]
  have hX_Icc : ∀ t ∈ Icc a b, ∀ n ∈ S, X t n = 0 := fun t ht n hn ↦
    continuousOn_eq_zero_of_Ioo hab
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : V ↦ ℝ) n).continuous.comp_continuousOn hX)
      (fun s hs ↦ hobs s hs n hn) ht
  refine ⟨hX_Icc,
    fun t ht n hn ↦ continuousOn_eq_zero_of_Ioo hab
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : V ↦ ℝ) n).continuous.comp_continuousOn hV)
      (fun s hs ↦ hV_Ioo s hs n hn) ht,
    fun t ht ↦ funext fun n ↦ ?_⟩
  have heq : ∀ s ∈ Icc a b,
      (subLaplacian G S *ᵥ fun m ↦ X s m.1) n = laplacianToCLM G (X s) n.1 := fun s hs ↦ by
    have h := laplacianToCLM_apply_eq_add_subLaplacian G S (X s) n
    simp [fun m : {m // m ∈ S} ↦ hX_Icc s hs m.1 m.2] at h
    exact h.symm
  rw [heq t ht]
  exact continuousOn_eq_zero_of_Ioo hab
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : V ↦ ℝ) n.1).continuous.comp_continuousOn
      ((laplacianToCLM G).continuous.comp_continuousOn hX))
    (fun s hs ↦ (heq s (Ioo_subset_Icc_self hs)).symm.trans (hsys_Ioo s hs n)) ht

end ResidualLinearSystem

/-! ### 2. Dominantly Absorbent Observation Sets -/

section DominantlyAbsorbent

variable {V : Type*}

/-- `S` is **dominantly absorbent** if `subLaplacian G S` (`Δ(S; ℰ)`) has full column rank. -/
def IsDominantlyAbsorbent (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) : Prop :=
  Function.Injective (subLaplacian G S).mulVec

theorem isDominantlyAbsorbent_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) :
    IsDominantlyAbsorbent G S ↔ Function.Injective (subLaplacian G S).mulVec := Iff.rfl

/-- Nullspace characterization of dominantly absorbent observation sets. -/
theorem isDominantlyAbsorbent_iff_forall_mulVec_eq_zero (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    IsDominantlyAbsorbent G S ↔
      ∀ x : {m // m ∈ nonObsFinset S} → ℝ, subLaplacian G S *ᵥ x = 0 → x = 0 := by
  rw [isDominantlyAbsorbent_def]
  change Function.Injective (subLaplacian G S).mulVecLin ↔ _
  rw [injective_iff_map_eq_zero]; rfl

/-- Rank characterization: `IsDominantlyAbsorbent G S ↔ rank Δ(S; ℰ) = N_E`. -/
theorem isDominantlyAbsorbent_iff_rank_eq_card (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) :
    IsDominantlyAbsorbent G S ↔ (subLaplacian G S).rank = (nonObsFinset S).card := by
  rw [isDominantlyAbsorbent_def, ← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_coe]

/-- Negated rank characterization: `¬ IsDominantlyAbsorbent G S ↔ rank Δ(S; ℰ) < N_E`. -/
theorem not_isDominantlyAbsorbent_iff_rank_lt_card (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) :
    ¬ IsDominantlyAbsorbent G S ↔ (subLaplacian G S).rank < (nonObsFinset S).card := by
  rw [isDominantlyAbsorbent_iff_rank_eq_card]
  have hle := Matrix.rank_le_card_width (subLaplacian G S)
  rw [Fintype.card_coe] at hle; omega

@[simp]
theorem isDominantlyAbsorbent_univ (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : IsDominantlyAbsorbent G Finset.univ := by
  rw [isDominantlyAbsorbent_iff_forall_mulVec_eq_zero]
  intro x _; ext ⟨m, hm⟩; simp at hm

/-- Every superset of a dominantly absorbent observation set is dominantly absorbent. -/
theorem IsDominantlyAbsorbent.mono {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {S T : Finset V} (hST : S ⊆ T) (hS : IsDominantlyAbsorbent G S) :
    IsDominantlyAbsorbent G T := by
  rw [isDominantlyAbsorbent_iff_forall_mulVec_eq_zero] at hS ⊢
  intro v hv
  let u : V → ℝ := fun x ↦ if hx : x ∈ nonObsFinset T then v ⟨x, hx⟩ else 0
  have hu_eq : ∀ m' : {m' // m' ∈ nonObsFinset T}, u m'.1 = v m' := fun m' ↦
    dite_eq_left_of_eq_true (eq_true m'.2)
  have hsub : nonObsFinset T ⊆ nonObsFinset S := fun x hx ↦
    (mem_nonObsFinset_iff S x).mpr fun hxS ↦ (mem_nonObsFinset_iff T x).mp hx (hST hxS)
  have hw : subLaplacian G S *ᵥ (fun m ↦ u m.1) = 0 := by
    ext n
    rw [subLaplacian_mulVec_apply, Pi.zero_apply,
      Finset.sum_coe_sort (nonObsFinset S) (fun x ↦ laplacianMatrix G n.1 x * u x),
      ← Finset.sum_subset hsub (fun x _ hxT ↦ by
        rw [show u x = 0 from dite_eq_right_of_eq_false (eq_false hxT), mul_zero]),
      ← Finset.sum_coe_sort (nonObsFinset T) (fun x ↦ laplacianMatrix G n.1 x * u x),
      Finset.sum_congr rfl fun m' _ ↦ by rw [hu_eq m'],
      ← subLaplacian_mulVec_apply G T v ⟨n.1, hST n.2⟩, hv, Pi.zero_apply]
  ext m'; exact (hu_eq m').symm.trans (congrFun (hS _ hw) ⟨m'.1, hsub m'.2⟩)

/-- Equivalence of the vertex-dominance inequalities `N_E ≤ N_S ↔ N ≤ 2 N_S`. -/
theorem card_nonObsFinset_le_card_iff_card_le_two_mul_card [Fintype V] [DecidableEq V]
    (S : Finset V) : (nonObsFinset S).card ≤ S.card ↔ Fintype.card V ≤ 2 * S.card := by
  have hsum := card_add_card_nonObsFinset S; omega

/-- Real-valued equivalence `N_S ≥ N_E ↔ N_S ≥ N / 2`. -/
theorem card_nonObsFinset_le_card_iff_div_two_le [Fintype V] [DecidableEq V] (S : Finset V) :
    ((nonObsFinset S).card : ℝ) ≤ (S.card : ℝ) ↔ (Fintype.card V : ℝ) / 2 ≤ (S.card : ℝ) := by
  have hsum : (S.card : ℝ) + ((nonObsFinset S).card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast card_add_card_nonObsFinset S
  constructor <;> intro h <;> linarith

/-- Any dominantly absorbent observation set satisfies `N_E ≤ N_S`. -/
theorem card_nonObsFinset_le_card_of_isDominantlyAbsorbent {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {S : Finset V} (hS : IsDominantlyAbsorbent G S) :
    (nonObsFinset S).card ≤ S.card := by
  rw [← (isDominantlyAbsorbent_iff_rank_eq_card G S).mp hS]
  simpa [Fintype.card_coe] using Matrix.rank_le_card_height (subLaplacian G S)

/-- Any dominantly absorbent observation set contains at least half of all vertices. -/
theorem card_le_two_mul_card_of_isDominantlyAbsorbent {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {S : Finset V} (hS : IsDominantlyAbsorbent G S) :
    Fintype.card V ≤ 2 * S.card :=
  (card_nonObsFinset_le_card_iff_card_le_two_mul_card S).mp
    (card_nonObsFinset_le_card_of_isDominantlyAbsorbent hS)

/-- Real-valued form `N / 2 ≤ N_S` for any dominantly absorbent observation set. -/
theorem div_two_card_le_card_of_isDominantlyAbsorbent {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {S : Finset V} (hS : IsDominantlyAbsorbent G S) :
    (Fintype.card V : ℝ) / 2 ≤ (S.card : ℝ) :=
  (card_nonObsFinset_le_card_iff_div_two_le S).mp
    (Nat.cast_le.mpr (card_nonObsFinset_le_card_of_isDominantlyAbsorbent hS))

/-- Every dominantly absorbent observation set is absorbent. -/
theorem isAbsorbent_of_isDominantlyAbsorbent {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {S : Finset V} (hS : IsDominantlyAbsorbent G S) :
    IsAbsorbent G (S : Set V) := by
  by_contra hnot
  rw [isAbsorbent_iff_necessary_observ] at hnot; push Not at hnot
  obtain ⟨m₀, hm₀S, hcol⟩ := hnot
  let m' : {m // m ∈ nonObsFinset S} := ⟨m₀, (mem_nonObsFinset_iff S m₀).mpr hm₀S⟩
  have hv0 := (isDominantlyAbsorbent_iff_forall_mulVec_eq_zero G S).mp hS (Pi.single m' 1)
    (funext fun n ↦ (subLaplacian_mulVec_single_one G S m' n).trans (hcol n.1 n.2))
  have h1 : (1 : ℝ) = 0 := by simpa using congrFun hv0 m'
  norm_num at h1

end DominantlyAbsorbent

/-! ### 3. Joint Vertices and Topological Obstruction -/

section JointVertex

variable {V : Type*}

private def deleteVertexHom (G : SimpleGraph V) (k : V) : G.induce ({k}ᶜ : Set V) →g G :=
  ⟨Subtype.val, fun h ↦ h⟩

private lemma reachable_induce_compl_singleton_iff (G : SimpleGraph V) (k : V)
    (u w : ({k}ᶜ : Set V)) :
    (G.induce ({k}ᶜ : Set V)).Reachable u w ↔ ∃ p : G.Walk u.1 w.1, k ∉ p.support := by
  refine ⟨?_, fun ⟨p, hp⟩ ↦
    ⟨p.induce ({k}ᶜ : Set V) fun x hx hxk ↦ hp ((Set.mem_singleton_iff.mp hxk) ▸ hx)⟩⟩
  rintro ⟨q⟩; refine ⟨q.map (deleteVertexHom G k), ?_⟩
  induction q with
  | @nil a => exact fun hk ↦ a.2 (List.mem_singleton.mp hk).symm
  | @cons a _ _ _ _ ih => exact fun hk ↦ (List.mem_cons.mp hk).elim (fun h ↦ a.2 h.symm) ih

private lemma isCutVertex_iff_not_injective_component_map (G : SimpleGraph V) (k : V) :
    G.IsCutVertex k ↔ ¬ Function.Injective (ConnectedComponent.map (deleteVertexHom G k)) := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨fun ⟨u, w, huk, hwk, hreach, hall⟩ hinj ↦ ?_, fun hnot ↦ ?_⟩
  · have hmap_eq :
        ConnectedComponent.map (deleteVertexHom G k)
          ((G.induce ({k}ᶜ : Set V)).connectedComponentMk ⟨u, huk⟩) =
        ConnectedComponent.map (deleteVertexHom G k)
          ((G.induce ({k}ᶜ : Set V)).connectedComponentMk ⟨w, hwk⟩) := by
      rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk]
      exact ConnectedComponent.eq.mpr hreach
    obtain ⟨p, hp⟩ := (reachable_induce_compl_singleton_iff G k ⟨u, huk⟩ ⟨w, hwk⟩).mp
      (ConnectedComponent.eq.mp (hinj hmap_eq))
    exact hp (hall p)
  · rw [Function.Injective] at hnot; push Not at hnot
    obtain ⟨c₁, c₂, hmap_eq, hne⟩ := hnot
    induction c₁ using ConnectedComponent.ind with | h u' =>
    induction c₂ using ConnectedComponent.ind with | h w' =>
    rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk, ConnectedComponent.eq] at hmap_eq
    rw [ne_eq, ConnectedComponent.eq] at hne
    exact ⟨u'.1, w'.1, u'.2, w'.2, hmap_eq, fun p ↦ by_contra fun hkp ↦
      hne ((reachable_induce_compl_singleton_iff G k u' w').mpr ⟨p, hkp⟩)⟩

/-- A vertex `k` is a cut vertex ("joint") iff deleting `k` strictly increases component count. -/
theorem isCutVertex_iff_card_connectedComponent_lt (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : V) :
    G.IsCutVertex k ↔
      Fintype.card G.ConnectedComponent <
        Fintype.card (G.induce ({k}ᶜ : Set V)).ConnectedComponent := by
  let f := ConnectedComponent.map (deleteVertexHom G k)
  rw [isCutVertex_iff_not_injective_component_map]
  by_cases hadj : ∃ u : V, G.Adj k u
  · obtain ⟨u₀, hu₀⟩ := hadj
    have hu₀k : u₀ ≠ k := (G.ne_of_adj hu₀).symm
    have hsurj : Function.Surjective f := fun c ↦ by
      induction c using ConnectedComponent.ind with | h x =>
      by_cases hxk : x = k
      · refine ⟨(G.induce ({k}ᶜ : Set V)).connectedComponentMk ⟨u₀, hu₀k⟩, ?_⟩
        rw [show f _ = _ from ConnectedComponent.map_mk _ _, hxk]
        exact ConnectedComponent.eq.mpr hu₀.symm.reachable
      · exact ⟨(G.induce ({k}ᶜ : Set V)).connectedComponentMk ⟨x, hxk⟩,
          ConnectedComponent.map_mk _ _⟩
    have hle := Fintype.card_le_of_surjective f hsurj
    refine ⟨fun hni ↦ lt_of_le_of_ne hle fun hc ↦
      hni (((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hc.symm⟩).1),
      fun _ hinj ↦ ?_⟩
    have hcard := ((Fintype.bijective_iff_surjective_and_card f).mp ⟨hinj, hsurj⟩).2; omega
  · push Not at hadj
    have hwalk : ∀ {a b : V} (p : G.Walk a b), a ≠ k → k ∉ p.support := by
      intro a b p; induction p with
      | nil => exact fun hak hk ↦ hak (List.mem_singleton.mp hk).symm
      | @cons a v b hab' _ ih =>
        exact fun hak hk ↦ (List.mem_cons.mp hk).elim (fun h ↦ hak h.symm)
          (ih fun hvk ↦ hadj a (hvk ▸ hab'.symm))
    have hinj : Function.Injective f := by
      by_contra hni
      obtain ⟨u, _, huk, _, ⟨p⟩, hall⟩ :=
        SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp
          ((isCutVertex_iff_not_injective_component_map G k).mpr hni)
      exact hwalk p huk (hall p)
    have hle := Fintype.card_le_of_injective f hinj
    exact ⟨fun hni ↦ absurd hinj hni, fun _ ↦ by omega⟩

/-- Removing a cut vertex ("joint") strictly increases the number of connected components. -/
theorem card_connectedComponent_lt_of_isCutVertex {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : V} (hk : G.IsCutVertex k) :
    Fintype.card G.ConnectedComponent <
      Fintype.card (G.induce ({k}ᶜ : Set V)).ConnectedComponent :=
  (isCutVertex_iff_card_connectedComponent_lt G k).mp hk

/-- **Joint obstruction (component-subset form)**: if `c₁ ≠ c₂` are distinct components of `G`
without `k` and `S` lies inside `c₁`, then `S` is not dominantly absorbent. -/
theorem not_isDominantlyAbsorbent_of_subset_component {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : V}
    {c₁ c₂ : (G.induce ({k}ᶜ : Set V)).ConnectedComponent} (hc : c₁ ≠ c₂) {S : Finset V}
    (hS : (S : Set V) ⊆
      {v : V | ∃ h : v ≠ k, (G.induce ({k}ᶜ : Set V)).connectedComponentMk ⟨v, h⟩ = c₁}) :
    ¬ IsDominantlyAbsorbent G S := by
  intro hdom
  induction c₂ using ConnectedComponent.ind with | h m₀ =>
  have hm₀S : m₀.1 ∉ (S : Set V) := fun hmS ↦ by
    obtain ⟨h, hc₁⟩ := hS hmS
    rw [show (⟨m₀.1, h⟩ : ({k}ᶜ : Set V)) = m₀ from Subtype.ext rfl] at hc₁
    exact hc hc₁.symm
  obtain ⟨n, hnS, hadj⟩ :=
    (isAbsorbent_iff G (S : Set V)).mp (isAbsorbent_of_isDominantlyAbsorbent hdom) m₀.1 hm₀S
  obtain ⟨hnk, hnc₁⟩ := hS hnS
  have hadj' : (G.induce ({k}ᶜ : Set V)).Adj m₀ ⟨n, hnk⟩ := hadj
  exact hc (hnc₁.symm.trans (ConnectedComponent.eq.mpr hadj'.symm.reachable))

/-- **Joint obstruction (joint-included form)**: if `c₁ ≠ c₂` are distinct components of `G`
without `k`, `|c₂| ≥ 2`, and `S ⊆ insert k c₁`, then `S` is not dominantly absorbent. -/
theorem not_isDominantlyAbsorbent_of_subset_insert_cutVertex {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : V}
    {c₁ c₂ : (G.induce ({k}ᶜ : Set V)).ConnectedComponent} (hc : c₁ ≠ c₂)
    (hc₂_card : 2 ≤ Nat.card
      {v : {w : V // w ≠ k} // (G.induce ({k}ᶜ : Set V)).connectedComponentMk v = c₂})
    {S : Finset V}
    (hS : (S : Set V) ⊆ insert k
      {v : V | ∃ h : v ≠ k, (G.induce ({k}ᶜ : Set V)).connectedComponentMk ⟨v, h⟩ = c₁}) :
    ¬ IsDominantlyAbsorbent G S := by
  classical
  rw [Nat.card_eq_fintype_card] at hc₂_card
  obtain ⟨u₁, u₂, hu_ne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card
    {v : {w : V // w ≠ k} // (G.induce ({k}ᶜ : Set V)).connectedComponentMk v = c₂})
  have hnot_S : ∀ u : {v : {w : V // w ≠ k} //
      (G.induce ({k}ᶜ : Set V)).connectedComponentMk v = c₂}, u.1.1 ∈ nonObsFinset S := fun u ↦ by
    rw [mem_nonObsFinset_iff]; intro huS
    rcases hS (Finset.mem_coe.mpr huS) with hku | ⟨huk, huc₁⟩
    · exact u.1.2 hku
    · rw [show (⟨u.1.1, huk⟩ : ({k}ᶜ : Set V)) = u.1 from Subtype.ext rfl, u.2] at huc₁
      exact hc huc₁.symm
  let m₁ : {m // m ∈ nonObsFinset S} := ⟨u₁.1.1, hnot_S u₁⟩
  let m₂ : {m // m ∈ nonObsFinset S} := ⟨u₂.1.1, hnot_S u₂⟩
  have hm_ne : m₁ ≠ m₂ := fun h ↦ hu_ne (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
  have hzero_c₁ : ∀ (n : V) (hnk : n ≠ k),
      (G.induce ({k}ᶜ : Set V)).connectedComponentMk ⟨n, hnk⟩ = c₁ →
      ∀ u : {v : {w : V // w ≠ k} // (G.induce ({k}ᶜ : Set V)).connectedComponentMk v = c₂},
      laplacianMatrix G n u.1.1 = 0 := fun n hnk hnc₁ u ↦ by
    have hne : n ≠ u.1.1 := fun h ↦ by
      rw [show (⟨n, hnk⟩ : ({k}ᶜ : Set V)) = u.1 from Subtype.ext h, u.2] at hnc₁
      exact hc hnc₁.symm
    rw [laplacianMatrix_apply_ne G hne, ite_eq_right_iff]; intro hadj
    have hadj' : (G.induce ({k}ᶜ : Set V)).Adj ⟨n, hnk⟩ u.1 := hadj
    exact absurd ((hnc₁.symm.trans (ConnectedComponent.eq.mpr hadj'.reachable)).trans u.2) hc
  let a₁ : ℝ := laplacianMatrix G k m₁.1
  let a₂ : ℝ := laplacianMatrix G k m₂.1
  intro hdom
  by_cases ha₁ : a₁ = 0
  · have hx0 := (isDominantlyAbsorbent_iff_forall_mulVec_eq_zero G S).mp hdom (Pi.single m₁ 1)
      (funext fun n ↦ by
        rw [subLaplacian_mulVec_single_one, Pi.zero_apply]
        exact (hS n.2).elim (fun h ↦ h ▸ ha₁) fun ⟨hnk, hnc₁⟩ ↦ hzero_c₁ n.1 hnk hnc₁ u₁)
    have h1 : (1 : ℝ) = 0 := by simpa using congrFun hx0 m₁
    norm_num at h1
  · let x : {m // m ∈ nonObsFinset S} → ℝ := a₂ • Pi.single m₁ 1 - a₁ • Pi.single m₂ 1
    have hx_mul : subLaplacian G S *ᵥ x = 0 := funext fun n ↦ by
      dsimp only [x]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, Pi.zero_apply, subLaplacian_mulVec_single_one,
        subLaplacian_mulVec_single_one, smul_eq_mul, smul_eq_mul]
      rcases hS n.2 with hnk | ⟨hnk, hnc₁⟩
      · rw [hnk]; change a₂ * a₁ - a₁ * a₂ = 0; ring
      · rw [hzero_c₁ n.1 hnk hnc₁ u₁, hzero_c₁ n.1 hnk hnc₁ u₂]; ring
    have hx0 := (isDominantlyAbsorbent_iff_forall_mulVec_eq_zero G S).mp hdom x hx_mul
    have hm₂_val : x m₂ = -a₁ := by simp [x, Pi.single_eq_of_ne hm_ne.symm]
    rw [hx0, Pi.zero_apply] at hm₂_val; exact ha₁ (by linarith)

end JointVertex

/-! ### 4. Detection Effectiveness, Identifiability, and Algorithm 2 -/

section IdentifiabilityAndAlgorithm2

variable {V : Type*}

private lemma ae_eq_zero_of_forall_intervalIntegral_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} {g : ℝ → E} (hg : IntegrableOn g (Ioo a b))
    (hint : ∀ t ∈ Ioo a b, ∫ s in a..t, g s = 0) : g =ᵐ[volume.restrict (Ioo a b)] 0 := by
  have hae : (fun t ↦ ∫ s in a..t, g s) =ᵐ[volume.restrict (Ioo a b)] (0 : ℝ → E) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hint)
  exact ((TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg).congr_ae hae).ae_eq
    TauCeti.hasWeakLineDerivOn_zero

private lemma eq_zero_and_ae_eq_zero_of_state_eq_zero {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {η a b : ℝ} (hab : a < b)
    {F X Vdot : ℝ → EuclideanSpace ℝ V} (hF : IntegrableOn F (Ioo a b))
    (hsol : IsNetworkSolOn G η F a b X Vdot) (hX_zero : EqOn X 0 (Icc a b)) :
    EqOn Vdot 0 (Icc a b) ∧ F =ᵐ[volume.restrict (Ioo a b)] 0 := by
  rcases (isNetworkSolOn_def G η F a b X Vdot).mp hsol with ⟨_, hV, hIx, hIv⟩
  have hV_zero : EqOn Vdot 0 (Icc a b) := fun t ht ↦
    eq_zero_on_Icc_of_intervalIntegral_eq_zero hab hV (fun τ hτ ↦ by
      have hxτ := hIx τ hτ
      rw [hX_zero hτ, hX_zero ⟨le_rfl, hab.le⟩] at hxτ
      simp only [Pi.zero_apply, zero_add] at hxτ; exact hxτ.symm) ht
  refine ⟨hV_zero, ae_eq_zero_of_forall_intervalIntegral_eq_zero hF fun t ht ↦ ?_⟩
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hvt := hIv t ht'
  rw [hV_zero ht', hV_zero ⟨le_rfl, hab.le⟩] at hvt
  simp only [Pi.zero_apply, zero_add] at hvt
  have hcongr : ∫ s in a..t, (laplacianToCLM G (X s) - η • Vdot s + F s) = ∫ s in a..t, F s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs' : s ∈ Icc a b := uIcc_subset_Icc ⟨le_rfl, hab.le⟩ ht' hs
      rw [hX_zero hs', hV_zero hs']; simp
  rw [hcongr] at hvt; exact hvt.symm

/-- **Homogeneous-observation uniqueness**: if `S` is dominantly absorbent and `(X, Vdot)` solves
the Carathéodory system on `[a, b]` (`a < b`) with `Fdis = 0` a.e. on `S` and `X = 0` on
`S × (a, b)`, then `X = Vdot = 0` on `[a, b]` and `Fdis = 0` a.e. on `(a, b)`. -/
theorem residual_eq_zero_of_isDominantlyAbsorbent {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {S : Finset V} {η a b : ℝ} (hab : a < b)
    (hS : IsDominantlyAbsorbent G S) {Fdis X Vdot : ℝ → EuclideanSpace ℝ V}
    (hFdis : IntegrableOn Fdis (Ioo a b)) (hsol : IsNetworkSolOn G η Fdis a b X Vdot)
    (hC2 : ∀ n ∈ S, ∀ᵐ t ∂volume.restrict (Ioo a b), Fdis t n = 0)
    (hobs : ∀ t ∈ Ioo a b, ∀ n ∈ S, X t n = 0) :
    EqOn X 0 (Icc a b) ∧ EqOn Vdot 0 (Icc a b) ∧ Fdis =ᵐ[volume.restrict (Ioo a b)] 0 := by
  obtain ⟨hX_S, _, hmul⟩ := residual_linear_system_caratheodory G S η hab hFdis hsol hC2 hobs
  have hX_zero : EqOn X 0 (Icc a b) := fun t ht ↦ PiLp.ext fun v ↦ by
    by_cases hvS : v ∈ S
    · exact hX_S t ht v hvS
    · exact congrFun ((isDominantlyAbsorbent_iff_forall_mulVec_eq_zero G S).mp hS
        (fun m ↦ X t m.1) (hmul t ht)) ⟨v, (mem_nonObsFinset_iff S v).mpr hvS⟩
  exact ⟨hX_zero, eq_zero_and_ae_eq_zero_of_state_eq_zero hab hFdis hsol hX_zero⟩

/-- **Effectiveness of disturbance detection**: under `(C1)` and `(C2)`, for strategic and
dominantly absorbent `S`, `Fdis = 0` a.e. on `(T0, Tbar)` iff `X` agrees with `XH` on
`S × (T0, Tbar)`. -/
theorem detection_iff_of_isDominantlyAbsorbent (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {S : Finset V} {η T0 T Tbar : ℝ} (hT0 : 0 < T0) (hT0T : T0 ≤ T)
    (hTbar : Tbar ∈ Icc T0 T) (hS_strat : IsStrategic G (S : Set V))
    (hS_dom : IsDominantlyAbsorbent G S) {Fsour Fdis : ℝ → EuclideanSpace ℝ V}
    (hFsour : IntegrableOn Fsour (Ioo 0 T)) (hFdis : IntegrableOn Fdis (Ioo 0 T))
    {XH VH X Vdot : ℝ → EuclideanSpace ℝ V} (hH : IsNetworkSolOn G η Fsour 0 T XH VH)
    (hsol : IsNetworkSolOn G η (Fsour + Fdis) 0 T X Vdot)
    (hC1 : SatisfiesC1 T0 Fdis) (hC2 : SatisfiesC2 (S : Set V) T Fdis)
    (hobs0 : ∀ t ∈ Ioo 0 T0, ∀ n ∈ S, X t n = XH t n) :
    Fdis =ᵐ[volume.restrict (Ioo T0 Tbar)] 0 ↔ ∀ t ∈ Ioo T0 Tbar, ∀ n ∈ S, X t n = XH t n := by
  refine ⟨fun hF0 t ht n hn ↦ (residual_eq_zero_on_obs_of_isStrategic G hT0 hT0T hTbar hS_strat
      hFsour hFdis hH hsol hC1 (fun s hs m hm ↦ hobs0 s hs m (Finset.mem_coe.mp hm)) hF0).2
      t ht n (Finset.mem_coe.mpr hn), fun hobs_bar ↦ ?_⟩
  rcases eq_or_lt_of_le hTbar.1 with rfl | hlt
  · simp [Filter.EventuallyEq]
  · have hIoo : Ioo T0 Tbar ⊆ Ioo 0 T := fun s hs ↦ ⟨hT0.trans hs.1, hs.2.trans_le hTbar.2⟩
    have hres := (residual_isNetworkSolOn_Icc_T0_T G hT0.le hFsour hFdis hH hsol).mono
      (Icc_subset_Icc le_rfl hTbar.2) (hFdis.mono_set (Ioo_subset_Ioo_left hT0.le))
    have hC2_bar : ∀ n ∈ S, ∀ᵐ t ∂volume.restrict (Ioo T0 Tbar), Fdis t n = 0 := fun n hn ↦
      ae_restrict_of_ae_restrict_of_subset hIoo
        ((satisfiesC2_def (S : Set V) T Fdis).mp hC2 n (Finset.mem_coe.mpr hn))
    exact (residual_eq_zero_of_isDominantlyAbsorbent hlt hS_dom (hFdis.mono_set hIoo) hres
      hC2_bar (fun t ht n hn ↦ sub_eq_zero.mpr (hobs_bar t ht n hn))).2.2

/-- **Disturbance identifiability**: under `(C1)` and `(C2)`, observations on a strategic and
dominantly absorbent set `S` over `(0, T)` uniquely determine the initial state, the trajectory
on `[0, T]`, and `Fdis` a.e. on `(T0, T)`. -/
theorem identifiability_of_isDominantlyAbsorbent (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {S : Finset V} {η T0 T : ℝ} (hT0 : 0 < T0) (hT0T : T0 ≤ T)
    (hS_strat : IsStrategic G (S : Set V)) (hS_dom : IsDominantlyAbsorbent G S)
    {Fsour Fdis₁ Fdis₂ : ℝ → EuclideanSpace ℝ V} (hFsour : IntegrableOn Fsour (Ioo 0 T))
    (hFdis₁ : IntegrableOn Fdis₁ (Ioo 0 T)) (hFdis₂ : IntegrableOn Fdis₂ (Ioo 0 T))
    (hC1₁ : SatisfiesC1 T0 Fdis₁) (hC1₂ : SatisfiesC1 T0 Fdis₂)
    (hC2₁ : SatisfiesC2 (S : Set V) T Fdis₁) (hC2₂ : SatisfiesC2 (S : Set V) T Fdis₂)
    {X₁ V₁ X₂ V₂ : ℝ → EuclideanSpace ℝ V}
    (hsol₁ : IsNetworkSolOn G η (Fsour + Fdis₁) 0 T X₁ V₁)
    (hsol₂ : IsNetworkSolOn G η (Fsour + Fdis₂) 0 T X₂ V₂)
    (hobs : ∀ t ∈ Ioo 0 T, ∀ n ∈ S, X₂ t n = X₁ t n) :
    X₂ 0 = X₁ 0 ∧ V₂ 0 = V₁ 0 ∧ EqOn X₂ X₁ (Icc 0 T) ∧ EqOn V₂ V₁ (Icc 0 T) ∧
      Fdis₂ =ᵐ[volume.restrict (Ioo T0 T)] Fdis₁ := by
  have hsub0 : Icc 0 T0 ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT0T
  have hae₁ : Fsour + Fdis₁ =ᵐ[volume.restrict (Ioo 0 T0)] Fsour := by
    rw [satisfiesC1_def] at hC1₁; filter_upwards [hC1₁] with t ht; simp [ht]
  have hae₂ : Fsour + Fdis₂ =ᵐ[volume.restrict (Ioo 0 T0)] Fsour := by
    rw [satisfiesC1_def] at hC1₂; filter_upwards [hC1₂] with t ht; simp [ht]
  obtain ⟨hX0, hV0, hX_0T0, hV_0T0⟩ := healthy_state_unique_of_isStrategic G hT0 hS_strat
    (hFsour.mono_set (Ioo_subset_Ioo_right hT0T))
    ((hsol₁.mono hsub0 (hFsour.add hFdis₁)).congr_ae_forcing hae₁)
    ((hsol₂.mono hsub0 (hFsour.add hFdis₂)).congr_ae_forcing hae₂)
    (fun t ht n hn ↦ hobs t (Ioo_subset_Ioo_right hT0T ht) n (Finset.mem_coe.mp hn))
  rcases eq_or_lt_of_le hT0T with rfl | hT0lt
  · exact ⟨hX0, hV0, hX_0T0, hV_0T0, by simp [Filter.EventuallyEq]⟩
  · have hsubT : Icc T0 T ⊆ Icc 0 T := Icc_subset_Icc hT0.le le_rfl
    have hIooT : Ioo T0 T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hT0.le
    have hdiff_sol : IsNetworkSolOn G η (Fdis₂ - Fdis₁) T0 T (X₂ - X₁) (V₂ - V₁) := by
      simpa only [add_sub_add_left_eq_sub] using
        (hsol₂.mono hsubT (hFsour.add hFdis₂)).sub
          ((hFsour.add hFdis₂).mono_set hIooT) ((hFsour.add hFdis₁).mono_set hIooT)
          (hsol₁.mono hsubT (hFsour.add hFdis₁))
    have hC2_diff : ∀ n ∈ S, ∀ᵐ t ∂volume.restrict (Ioo T0 T), (Fdis₂ - Fdis₁) t n = 0 :=
      fun n hn ↦ ae_restrict_of_ae_restrict_of_subset hIooT
        ((satisfiesC2_def (S : Set V) T (Fdis₂ - Fdis₁)).mp
          (hC2₂.sub hC2₁) n (Finset.mem_coe.mpr hn))
    obtain ⟨hX_T, hV_T, hF_T⟩ := residual_eq_zero_of_isDominantlyAbsorbent hT0lt hS_dom
      ((hFdis₂.sub hFdis₁).mono_set hIooT) hdiff_sol hC2_diff
      (fun t ht n hn ↦ sub_eq_zero.mpr (hobs t (hIooT ht) n hn))
    refine ⟨hX0, hV0,
      fun t ht ↦ (le_total t T0).elim (fun h ↦ hX_0T0 ⟨ht.1, h⟩)
        (fun h ↦ sub_eq_zero.mp (hX_T ⟨h, ht.2⟩)),
      fun t ht ↦ (le_total t T0).elim (fun h ↦ hV_0T0 ⟨ht.1, h⟩)
        (fun h ↦ sub_eq_zero.mp (hV_T ⟨h, ht.2⟩)), ?_⟩
    filter_upwards [hF_T] with t ht; exact sub_eq_zero.mp ht

private lemma integrableOn_Ioo_zero_T_of_satisfiesC1_and_memLp [Fintype V] {T0 T : ℝ}
    (h0T0 : 0 ≤ T0) (hT0T : T0 ≤ T) {Fdis : ℝ → EuclideanSpace ℝ V} (hC1 : SatisfiesC1 T0 Fdis)
    (hLp : ∀ n : V, MemLp (fun t ↦ Fdis t n) 2 (volume.restrict (Ioo T0 T))) :
    IntegrableOn Fdis (Ioo 0 T) := by
  have hae0 : (0 : ℝ → EuclideanSpace ℝ V) =ᵐ[volume.restrict (Ioo 0 T0)] Fdis := by
    filter_upwards [(satisfiesC1_def T0 Fdis).mp hC1] with t ht; exact ht.symm
  have hunion : IntegrableOn Fdis (Ioo 0 T0 ∪ Ioo T0 T) :=
    (integrableOn_zero.congr_fun_ae hae0).union (integrableOn_of_forall_memLp hLp)
  have hae_set : (Ioo 0 T0 ∪ Ioo T0 T : Set ℝ) =ᵐ[volume] Ioo 0 T := by
    have hsub : Ioo 0 T0 ∪ Ioo T0 T ⊆ Ioo 0 T :=
      union_subset (Ioo_subset_Ioo_right hT0T) (Ioo_subset_Ioo_left h0T0)
    have hdiff : Ioo 0 T \ (Ioo 0 T0 ∪ Ioo T0 T) ⊆ ({T0} : Set ℝ) := by
      intro x ⟨⟨hx0, hxT⟩, hnot⟩
      simp only [mem_union, mem_Ioo, not_or, not_and] at hnot
      exact mem_singleton_iff.mpr (le_antisymm
        (by by_contra hlt; exact hnot.2 (not_le.mp hlt) hxT) (not_lt.mp (hnot.1 hx0)))
    exact ae_eq_set.mpr ⟨by simp [sdiff_eq_empty.mpr hsub],
      measure_mono_null hdiff (measure_singleton T0)⟩
  rwa [IntegrableOn, ← Measure.restrict_congr_set hae_set]

/-- **`L²(T0, T)` disturbance identifiability**: when `F_n^{dis} ∈ L²(T0, T)` satisfies `(C1)`
and `(C2)`, observations on strategic and dominantly absorbent `S` uniquely determine `F_n^{dis}`
in `L²(T0, T)` for all `n ∈ V`. -/
theorem identifiability_of_isDominantlyAbsorbent_of_memLp (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {S : Finset V} {η T0 T : ℝ} (hT0 : 0 < T0)
    (hT0T : T0 ≤ T) (hS_strat : IsStrategic G (S : Set V)) (hS_dom : IsDominantlyAbsorbent G S)
    {Fsour Fdis₁ Fdis₂ : ℝ → EuclideanSpace ℝ V} (hFsour : IntegrableOn Fsour (Ioo 0 T))
    (hFdis₁ : ∀ n : V, MemLp (fun t ↦ Fdis₁ t n) 2 (volume.restrict (Ioo T0 T)))
    (hFdis₂ : ∀ n : V, MemLp (fun t ↦ Fdis₂ t n) 2 (volume.restrict (Ioo T0 T)))
    (hC1₁ : SatisfiesC1 T0 Fdis₁) (hC1₂ : SatisfiesC1 T0 Fdis₂)
    (hC2₁ : SatisfiesC2 (S : Set V) T Fdis₁) (hC2₂ : SatisfiesC2 (S : Set V) T Fdis₂)
    {X₁ V₁ X₂ V₂ : ℝ → EuclideanSpace ℝ V}
    (hsol₁ : IsNetworkSolOn G η (Fsour + Fdis₁) 0 T X₁ V₁)
    (hsol₂ : IsNetworkSolOn G η (Fsour + Fdis₂) 0 T X₂ V₂)
    (hobs : ∀ t ∈ Ioo 0 T, ∀ n ∈ S, X₂ t n = X₁ t n) :
    X₂ 0 = X₁ 0 ∧ V₂ 0 = V₁ 0 ∧ EqOn X₂ X₁ (Icc 0 T) ∧ EqOn V₂ V₁ (Icc 0 T) ∧
      Fdis₂ =ᵐ[volume.restrict (Ioo T0 T)] Fdis₁ ∧
      ∀ n : V, (fun t ↦ Fdis₂ t n) =ᵐ[volume.restrict (Ioo T0 T)] (fun t ↦ Fdis₁ t n) := by
  obtain ⟨hX0, hV0, hXeq, hVeq, hFeq⟩ := identifiability_of_isDominantlyAbsorbent G hT0 hT0T
    hS_strat hS_dom hFsour
    (integrableOn_Ioo_zero_T_of_satisfiesC1_and_memLp hT0.le hT0T hC1₁ hFdis₁)
    (integrableOn_Ioo_zero_T_of_satisfiesC1_and_memLp hT0.le hT0T hC1₂ hFdis₂)
    hC1₁ hC1₂ hC2₁ hC2₂ hsol₁ hsol₂ hobs
  refine ⟨hX0, hV0, hXeq, hVeq, hFeq, fun n ↦ ?_⟩
  filter_upwards [hFeq] with t ht; exact congrFun (congrArg WithLp.ofLp ht) n

/-- **Unique algebraic solve on `(Tbar, T)`**: under `(C2)` and a dominantly absorbent `S`, the
non-observation residual `fun m ↦ XR t m.1` uniquely solves `Δ(S; ℰ) x_ℰ = d^R(t)` at every
`t ∈ (Tbar, T)`. -/
theorem nonObs_residual_existsUnique_of_isDominantlyAbsorbent (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {S : Finset V} {η Tbar T : ℝ}
    (hS_dom : IsDominantlyAbsorbent G S) {Fdis XR VR : ℝ → EuclideanSpace ℝ V}
    (hFdis : IntegrableOn Fdis (Ioo Tbar T))
    (hC2 : ∀ n ∈ S, ∀ᵐ t ∂volume.restrict (Ioo Tbar T), Fdis t n = 0)
    (hres : IsNetworkSolOn G η Fdis Tbar T XR VR) :
    ∀ t ∈ Ioo Tbar T,
      subLaplacian G S *ᵥ (fun m ↦ XR t m.1) =
        (fun n ↦ iteratedDeriv 2 (fun s ↦ XR s n.1) t + η * deriv (fun s ↦ XR s n.1) t -
          ∑ m : {m // m ∈ S}, laplacianMatrix G n.1 m.1 * XR t m.1) ∧
      ∀ xE : {m // m ∈ nonObsFinset S} → ℝ,
        subLaplacian G S *ᵥ xE =
          (fun n ↦ iteratedDeriv 2 (fun s ↦ XR s n.1) t + η * deriv (fun s ↦ XR s n.1) t -
            ∑ m : {m // m ∈ S}, laplacianMatrix G n.1 m.1 * XR t m.1) →
        xE = fun m ↦ XR t m.1 := by
  have hsys := (obs_contDiffOn_two_and_subLaplacian_eq G S η hFdis hres hC2).2.2
  exact fun t ht ↦ ⟨hsys t ht, fun _ hxE ↦ hS_dom (hxE.trans (hsys t ht).symm)⟩

/-- **Algorithm 2 reconstruction uniqueness**: for strategic and dominantly absorbent `S` under
`(C1)` and `(C2)` with detection instant `Tbar ∈ [T0, T)`, `(X - XH, Vdot - VH)` vanishes on
`[0, T0]`, `fun m ↦ (X t - XH t) m.1` is the unique algebraic solution of `Δ(S; ℰ) x_ℰ = d^R(t)`
on `(Tbar, T)`, and `X - XH` uniquely determines `Vdot - VH` on `[Tbar, T]` and `Fdis` a.e. on
`(Tbar, T)`. -/
theorem algorithm2_reconstruction_unique (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {S : Finset V} {η T0 Tbar T : ℝ} (hT0 : 0 < T0) (hT0bar : T0 ≤ Tbar)
    (hTbarT : Tbar < T) (hS_strat : IsStrategic G (S : Set V))
    (hS_dom : IsDominantlyAbsorbent G S) {Fsour Fdis : ℝ → EuclideanSpace ℝ V}
    (hFsour : IntegrableOn Fsour (Ioo 0 T)) (hFdis : IntegrableOn Fdis (Ioo 0 T))
    {XH VH X Vdot : ℝ → EuclideanSpace ℝ V} (hH : IsNetworkSolOn G η Fsour 0 T XH VH)
    (hsol : IsNetworkSolOn G η (Fsour + Fdis) 0 T X Vdot)
    (hC1 : SatisfiesC1 T0 Fdis) (hC2 : SatisfiesC2 (S : Set V) T Fdis)
    (hobs0 : ∀ t ∈ Ioo 0 T0, ∀ n ∈ S, X t n = XH t n) :
    (EqOn X XH (Icc 0 T0) ∧ EqOn Vdot VH (Icc 0 T0) ∧
      (X - XH) T0 = 0 ∧ (Vdot - VH) T0 = 0) ∧
    (∀ t ∈ Ioo Tbar T,
      ∃! xE : {m // m ∈ nonObsFinset S} → ℝ,
        subLaplacian G S *ᵥ xE =
          fun n ↦ iteratedDeriv 2 (fun s ↦ (X s - XH s) n.1) t +
            η * deriv (fun s ↦ (X s - XH s) n.1) t -
            ∑ m : {m // m ∈ S}, laplacianMatrix G n.1 m.1 * (X t - XH t) m.1) ∧
    (∀ Fdis' VR' : ℝ → EuclideanSpace ℝ V,
      IntegrableOn Fdis' (Ioo Tbar T) → IsNetworkSolOn G η Fdis' Tbar T (X - XH) VR' →
      EqOn VR' (Vdot - VH) (Icc Tbar T) ∧ Fdis' =ᵐ[volume.restrict (Ioo Tbar T)] Fdis) := by
  have hT0T : T0 ≤ T := hT0bar.trans hTbarT.le
  have hsub0 : Icc 0 T0 ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT0T
  have hae : Fsour + Fdis =ᵐ[volume.restrict (Ioo 0 T0)] Fsour := by
    rw [satisfiesC1_def] at hC1; filter_upwards [hC1] with t ht; simp [ht]
  obtain ⟨hX0, hV0, hX_0T0, hV_0T0⟩ := healthy_state_unique_of_isStrategic G hT0 hS_strat
    (hFsour.mono_set (Ioo_subset_Ioo_right hT0T)) (hH.mono hsub0 hFsour)
    ((hsol.mono hsub0 (hFsour.add hFdis)).congr_ae_forcing hae)
    (fun t ht n hn ↦ hobs0 t ht n (Finset.mem_coe.mp hn))
  obtain ⟨hXT0, hVT0⟩ :=
    residual_at_T0_eq_zero G hT0.le hT0T hFsour hFdis hH hsol hX0 hV0 hC1
  have hIoo_bar : Ioo Tbar T ⊆ Ioo 0 T := Ioo_subset_Ioo_left (hT0.le.trans hT0bar)
  have hres_bar : IsNetworkSolOn G η Fdis Tbar T (X - XH) (Vdot - VH) :=
    (residual_isNetworkSolOn_Icc_T0_T G hT0.le hFsour hFdis hH hsol).mono
      (Icc_subset_Icc hT0bar le_rfl) (hFdis.mono_set (Ioo_subset_Ioo_left hT0.le))
  have hC2_bar : ∀ n ∈ S, ∀ᵐ t ∂volume.restrict (Ioo Tbar T), Fdis t n = 0 := fun n hn ↦
    ae_restrict_of_ae_restrict_of_subset hIoo_bar
      ((satisfiesC2_def (S : Set V) T Fdis).mp hC2 n (Finset.mem_coe.mpr hn))
  have hstep2 := nonObs_residual_existsUnique_of_isDominantlyAbsorbent G hS_dom
    (hFdis.mono_set hIoo_bar) hC2_bar hres_bar
  refine ⟨⟨hX_0T0, hV_0T0, hXT0, hVT0⟩,
    fun t ht ↦ ⟨fun m ↦ (X t - XH t) m.1, (hstep2 t ht).1, (hstep2 t ht).2⟩,
    fun Fdis' VR' hFdis' hres' ↦ ?_⟩
  have hdiff := hres'.sub hFdis' (hFdis.mono_set hIoo_bar) hres_bar
  rw [sub_self] at hdiff
  obtain ⟨hV_zero, hF_zero⟩ := eq_zero_and_ae_eq_zero_of_state_eq_zero hTbarT
    (hFdis'.sub (hFdis.mono_set hIoo_bar)) hdiff (fun _ _ ↦ rfl)
  refine ⟨fun t ht ↦ sub_eq_zero.mp (hV_zero ht), ?_⟩
  filter_upwards [hF_zero] with t ht; exact sub_eq_zero.mp ht

end IdentifiabilityAndAlgorithm2

end Papers.arxiv_2411_05462

end
