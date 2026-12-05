module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Wenlong Yang, "Asymptotic
   symmetry of solutions for reaction-diffusion equations via elliptic geometry",
   arXiv:2409.05366 (v1), https://arxiv.org/abs/2409.05366. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05366.EllipticGeometry
public import Papers.arxiv_2409_05366.CaloricSmoothing
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.PDE.Parabolic.Holder.DuhamelPotential.Basic
import TauCeti.Analysis.PDE.Parabolic.Holder.Two
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Parabolic Hölder compactness, `ω`-limit set properties, and interior `C^{2+α}` bounds

This module formalizes the parabolic Hölder estimate on space-time cylinders,
orbit relative compactness and sequential compactness of the `ω`-limit set, automatic uniform
boundedness of the reaction-diffusion right-hand
side under `(F1)` and `(F2)`, and interior inhomogeneous heat `C^{2+α, 1+α/2}` estimates of Liu
and Yang (`arXiv:2409.05366v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2409_05366.parabolic_holder_of_bounded_derivs`: parabolic `(α, α/2)`-Hölder
  bound on `closedBall 0 1 ×ˢ Icc t₁ t₂`.
* `Papers.arxiv_2409_05366.exists_subseq_orbit_tendstoUniformlyOn`,
  `Papers.arxiv_2409_05366.nonempty_omegaLimitSet`,
  `Papers.arxiv_2409_05366.isSeqCompact_omegaLimitSet`, and
  `Papers.arxiv_2409_05366.pos_on_ball_of_mem_omegaLimitSet`: relative compactness of forward
  orbits and structural properties of `omegaLimitSet u`.
* `Papers.arxiv_2409_05366.exists_ReactionDiffusion_rhs_bound`: automatic uniform boundedness of
  `∂_t u - Δ u` and `f` from `(F1)`, `(F2)`, and the PDE.
* `Papers.arxiv_2409_05366.inhomogeneous_heat_interior_c2alpha_bounds`: interior
  `C^{2+α, 1+α/2}` bounds and equicontinuity via the Duhamel heat potential and caloric smoothing.

## Source correspondence

* `parabolic_holder_of_bounded_derivs`: `\label{up-uq}` in `arXiv:2409.05366v1`.
* `exists_subseq_orbit_tendstoUniformlyOn`, `nonempty_omegaLimitSet`,
  `isSeqCompact_omegaLimitSet`: lines 115 and 761 in `arXiv:2409.05366v1`.
* `exists_ReactionDiffusion_rhs_bound`: automatic uniform boundedness of the PDE right-hand side
  used for `\label{D2uk_equicontinuous}` and `\label{Convergence_of_sequences}` in
  `arXiv:2409.05366v1`.
* `inhomogeneous_heat_interior_c2alpha_bounds`: `\label{D2uk_equicontinuous}` in
  `arXiv:2409.05366v1`.

## Formalization Notes

* Lemma 5.3 (`\label{Convergence_of_sequences}`, `arXiv:2409.05366v1`): `(F2)` constrains only
  `u > 0` and uniform interior `C^{2+α, 1+α/2}` Schauder bounds hold on compact interior cylinders
  `closedBall 0 R × [1 - ε₁, 1 + ε₁]` (`0 < R < 1`); see `README.md#formalization-notes` (Section 1
  Item 1 and Section
  2 for the uniform right-hand side boundedness formalization note).
-/

public section
noncomputable section
namespace Papers.arxiv_2409_05366

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Gradient NNReal RealInnerProductSpace

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Parabolic Hölder estimate and orbit relative compactness -/

private lemma le_rpow_sub_mul_rpow {d D γ : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) : d ≤ D ^ (1 - γ) * d ^ γ := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp [Real.zero_rpow hγ.1.ne']
  · calc d = d ^ (1 - γ) * d ^ γ := by
          rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
      _ ≤ D ^ (1 - γ) * d ^ γ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hd hdD (sub_nonneg.2 hγ.2.le)) (Real.rpow_nonneg hd γ)

private lemma tendsto_inv_nat_add_two : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
    dsimp; push_cast; ring

private lemma radialScale_mem_ball_and_tendsto {N : ℕ} {x : Euc N} (hx : x ∈ closedBall 0 1) :
    (∀ m : ℕ, (1 - 1 / ((m : ℝ) + 2)) • x ∈ ball (0 : Euc N) 1) ∧
      Tendsto (fun m : ℕ ↦ (1 - 1 / ((m : ℝ) + 2)) • x) atTop (𝓝[closedBall 0 1] x) := by
  have hc_pos (m : ℕ) : 0 < 1 - 1 / ((m : ℝ) + 2) := sub_pos.2
    ((div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  have hmem (m : ℕ) : (1 - 1 / ((m : ℝ) + 2)) • x ∈ ball (0 : Euc N) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hc_pos m).le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) (hc_pos m).le).trans_lt
      (by linarith [sub_lt_self (1 : ℝ) (by positivity : 0 < 1 / ((m : ℝ) + 2))])
  have htend : Tendsto (fun m : ℕ ↦ (1 - 1 / ((m : ℝ) + 2)) • x) atTop (𝓝 x) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_nat_add_two).smul_const x
  exact ⟨hmem, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
    (Eventually.of_forall fun m ↦ ball_subset_closedBall (hmem m))⟩

private lemma abs_sub_le_of_norm_grad_le_closedBall {N : ℕ} {B_x : ℝ} (_hBx : 0 ≤ B_x)
    {v : Euc N → ℝ} (hv_cont : ContinuousOn v (closedBall 0 1))
    (hv_diff : ∀ x ∈ ball (0 : Euc N) 1, DifferentiableAt ℝ v x)
    (hgrad : ∀ x ∈ ball (0 : Euc N) 1, ‖∇ v x‖ ≤ B_x)
    {x₁ x₂ : Euc N} (hx₁ : x₁ ∈ closedBall 0 1) (hx₂ : x₂ ∈ closedBall 0 1) :
    |v x₁ - v x₂| ≤ B_x * ‖x₁ - x₂‖ := by
  have hball (y₁) (hy₁ : y₁ ∈ ball 0 1) (y₂) (hy₂ : y₂ ∈ ball 0 1) :
      |v y₁ - v y₂| ≤ B_x * ‖y₁ - y₂‖ := by
    rw [← Real.norm_eq_abs]
    refine (convex_ball (0 : Euc N) 1).norm_image_sub_le_of_norm_fderiv_le hv_diff
      (fun z hz ↦ ?_) hy₂ hy₁
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]; exact hgrad z hz
  obtain ⟨hm₁, ht₁⟩ := radialScale_mem_ball_and_tendsto hx₁
  obtain ⟨hm₂, ht₂⟩ := radialScale_mem_ball_and_tendsto hx₂
  exact le_of_tendsto_of_tendsto
    ((((hv_cont x₁ hx₁).tendsto.comp ht₁).sub ((hv_cont x₂ hx₂).tendsto.comp ht₂)).abs)
    ((((ht₁.mono_right nhdsWithin_le_nhds).sub
      (ht₂.mono_right nhdsWithin_le_nhds)).norm).const_mul B_x)
    (Eventually.of_forall fun m ↦ hball _ (hm₁ m) _ (hm₂ m))

private lemma abs_sub_le_of_bounded_derivs_closedBall {N : ℕ} {t₁ t₂ B_x B_t : ℝ}
    (_ht : t₁ ≤ t₂) (hBx : 0 ≤ B_x) (_hBt : 0 ≤ B_t) {u : Euc N → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (closedBall (0 : Euc N) 1 ×ˢ Icc t₁ t₂))
    (hu_reg : IsParabolicC21On (ball 0 1) (Icc t₁ t₂) u)
    (hgrad : ∀ x ∈ ball (0 : Euc N) 1, ∀ t ∈ Icc t₁ t₂, ‖∇ (fun y ↦ u y t) x‖ ≤ B_x)
    (hut : ∀ x ∈ ball (0 : Euc N) 1, ∀ t ∈ Icc t₁ t₂, |deriv (u x) t| ≤ B_t)
    {x₁ x₂ : Euc N} (hx₁ : x₁ ∈ closedBall 0 1) (hx₂ : x₂ ∈ closedBall 0 1)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc t₁ t₂) (hs₂ : s₂ ∈ Icc t₁ t₂) :
    |u x₁ s₁ - u x₂ s₂| ≤ B_x * ‖x₁ - x₂‖ + B_t * |s₁ - s₂| := by
  have hspace (y₁) (hy₁ : y₁ ∈ closedBall 0 1) (y₂) (hy₂ : y₂ ∈ closedBall 0 1) :
      |u y₁ s₁ - u y₂ s₁| ≤ B_x * ‖y₁ - y₂‖ :=
    abs_sub_le_of_norm_grad_le_closedBall hBx
      (hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, hs₁⟩)
      (fun y hy ↦ (hu_reg.contDiffAt hy hs₁).differentiableAt (by norm_num))
      (fun y hy ↦ hgrad y hy s₁ hs₁) hy₁ hy₂
  have htime (y) (hy : y ∈ ball 0 1) : |u y s₁ - u y s₂| ≤ B_t * |s₁ - s₂| := by
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs (s₁ - s₂)]
    exact (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ hu_reg.differentiableAt_time hy ht)
      (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hut y hy t ht) hs₂ hs₁
  obtain ⟨hm₂, ht₂_tend⟩ := radialScale_mem_ball_and_tendsto hx₂
  have ht₂_nhds := ht₂_tend.mono_right nhdsWithin_le_nhds
  have h_u₂ : Tendsto (fun m : ℕ ↦ u ((1 - 1 / ((m : ℝ) + 2)) • x₂) s₂) atTop (𝓝 (u x₂ s₂)) :=
    (hu_cont (x₂, s₂) ⟨hx₂, hs₂⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (ht₂_nhds.prodMk_nhds tendsto_const_nhds)
        (Eventually.of_forall fun m ↦ ⟨ball_subset_closedBall (hm₂ m), hs₂⟩))
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub h_u₂).abs)
    ((((tendsto_const_nhds.sub ht₂_nhds).norm).const_mul B_x).add tendsto_const_nhds)
    (Eventually.of_forall fun m ↦ (abs_sub_le _ (u ((1 - 1 / ((m : ℝ) + 2)) • x₂) s₁) _).trans
      (add_le_add (hspace x₁ hx₁ _ (ball_subset_closedBall (hm₂ m))) (htime _ (hm₂ m))))

/-- **Parabolic `(α, α/2)`-Hölder estimate** (`\label{up-uq}`, `main.tex` lines 753–760). -/
theorem parabolic_holder_of_bounded_derivs {N : ℕ} {α t₁ t₂ B_x B_t : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ht : t₁ ≤ t₂) (hBx : 0 ≤ B_x) (hBt : 0 ≤ B_t)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 ×ˢ Set.Icc t₁ t₂))
    (hu_reg : IsParabolicC21On (Metric.ball 0 1) (Set.Icc t₁ t₂) u)
    (hgrad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ∈ Set.Icc t₁ t₂,
      ‖∇ (fun y ↦ u y t) x‖ ≤ B_x)
    (hut : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ∈ Set.Icc t₁ t₂,
      |deriv (u x) t| ≤ B_t)
    {x₁ x₂ : EuclideanSpace ℝ (Fin N)} (hx₁ : x₁ ∈ Metric.closedBall 0 1)
    (hx₂ : x₂ ∈ Metric.closedBall 0 1) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Icc t₁ t₂)
    (hs₂ : s₂ ∈ Set.Icc t₁ t₂) :
    |u x₁ s₁ - u x₂ s₂| ≤
      B_x * 2 ^ (1 - α) * ‖x₁ - x₂‖ ^ α +
        B_t * (max 1 (t₂ - t₁)) ^ (1 - α / 2) * |s₁ - s₂| ^ (α / 2) := by
  have hlip := abs_sub_le_of_bounded_derivs_closedBall ht hBx hBt hu_cont hu_reg hgrad hut
    hx₁ hx₂ hs₁ hs₂
  have hx_le : ‖x₁ - x₂‖ ≤ 2 := by
    have h1 := mem_closedBall_zero_iff.1 hx₁; have h2 := mem_closedBall_zero_iff.1 hx₂
    linarith [norm_sub_le x₁ x₂]
  have hs_le : |s₁ - s₂| ≤ max 1 (t₂ - t₁) :=
    (abs_le.2 ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩).trans (le_max_right _ _)
  have hx_r := (mul_le_mul_of_nonneg_left (le_rpow_sub_mul_rpow (norm_nonneg _) hx_le hα)
    hBx).trans_eq (mul_assoc _ _ _).symm
  have hs_r := (mul_le_mul_of_nonneg_left (le_rpow_sub_mul_rpow (γ := α / 2) (abs_nonneg _) hs_le
    ⟨by linarith [hα.1], by linarith [hα.2]⟩) hBt).trans_eq (mul_assoc _ _ _).symm
  linarith

private lemma exists_subseq_tendstoUniformlyOn_of_modulus {α : Type*} [PseudoMetricSpace α]
    {K : Set α} (hK : IsCompact K) {F : ℕ → α → ℝ}
    (hF_cont : ∀ k, ContinuousOn (F k) K) {B : ℝ} (_hB : 0 ≤ B)
    (hF_bdd : ∀ k, ∀ p ∈ K, |F k p| ≤ B) {ρ : ℝ → ℝ} (hρ : Tendsto ρ (𝓝 0) (𝓝 0))
    (hmod : ∀ k, ∀ p ∈ K, ∀ q ∈ K, |F k p - F k q| ≤ ρ (dist p q)) :
    ∃ g : α → ℝ, ContinuousOn g K ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (fun j ↦ F (σ j)) g atTop K := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let G : ℕ → C(K, ℝ) := fun k ↦ ⟨K.domRestrict (F k), (hF_cont k).domRestrict⟩
  have hGeq : Equicontinuous fun k ↦ ⇑(G k) :=
    Metric.equicontinuous_of_continuity_modulus ρ hρ _ fun p q k ↦ by
      simpa [G, Real.dist_eq, Subtype.dist_eq, abs_sub_comm] using hmod k p p.2 q q.2
  obtain ⟨g₀, -, σ, hσ, hlim⟩ := (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hGeq
    fun p ↦ ⟨Icc (-B) B, isCompact_Icc, fun k ↦ abs_le.1 (hF_bdd k p p.2)⟩).tendsto_subseq
    (fun k ↦ subset_closure (mem_range_self k))
  have hunif := ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim
  classical
  let g : α → ℝ := fun p ↦ if hp : p ∈ K then g₀ ⟨p, hp⟩ else 0
  have hg_eq (p : K) : g p.1 = g₀ p := by simp [g, p.2]
  refine ⟨g, continuousOn_iff_continuous_domRestrict.2
    (g₀.continuous.congr fun p ↦ (hg_eq p).symm), σ, hσ,
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  filter_upwards [(Metric.tendstoUniformly_iff.1 hunif) ε hε] with j hj p hp
  simpa [G, hg_eq ⟨p, hp⟩] using hj ⟨p, hp⟩

/-- **Relative compactness of forward orbits** (`main.tex` lines 115 and 761). -/
theorem exists_subseq_orbit_tendstoUniformlyOn {N : ℕ} {f : ℝ → ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    {M B_x : ℝ} (hM : 0 ≤ M) (hBx : 0 ≤ B_x)
    (hu_bdd : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hgrad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      ‖∇ (fun y ↦ u y t) x‖ ≤ B_x)
    (t_seq : ℕ → ℝ) (ht_seq : Filter.Tendsto t_seq Filter.atTop Filter.atTop) :
    ∃ φ ∈ omegaLimitSet u, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (fun j x ↦ u x (t_seq (σ j))) φ Filter.atTop (Metric.closedBall 0 1) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (ht_seq.eventually (Ici_mem_atTop (1 : ℝ)))
  let s_seq (k : ℕ) := t_seq (k + k₀)
  have hs_pos (k : ℕ) : 0 < s_seq k := zero_lt_one.trans_le (hk₀ (k + k₀) (Nat.le_add_left _ _))
  have hcont_k (k : ℕ) : ContinuousOn (fun x ↦ u x (s_seq k)) (closedBall 0 1) :=
    hu_sol.continuousOn_closedBall.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, (hs_pos k).le⟩
  obtain ⟨φ, hφ_cont, ψ, hψ, hunif⟩ := exists_subseq_tendstoUniformlyOn_of_modulus
    (isCompact_closedBall (0 : Euc N) 1) hcont_k hM
    (fun k x hx ↦ hu_bdd x hx (s_seq k) (hs_pos k).le)
    (by simpa using (continuous_id.const_mul B_x).tendsto 0)
    (fun k x₁ hx₁ x₂ hx₂ ↦ dist_eq_norm x₁ x₂ ▸ abs_sub_le_of_norm_grad_le_closedBall hBx
      (hcont_k k) (fun x hx ↦ (hu_sol.parabolicC21On.contDiffAt hx (hs_pos k)).differentiableAt
        (by norm_num)) (fun x hx ↦ hgrad x hx (s_seq k) (hs_pos k)) hx₁ hx₂)
  let σ (j : ℕ) := ψ j + k₀
  have hσ : StrictMono σ := fun a b hab ↦ Nat.add_lt_add_right (hψ hab) k₀
  have hφ_sph (x : Euc N) (hx : x ∈ sphere 0 1) : φ x = 0 := tendsto_nhds_unique
    (hunif.tendsto_at (sphere_subset_closedBall hx))
    (tendsto_const_nhds.congr fun j ↦ (hu_sol.zero_on_sphere hx (hs_pos (ψ j))).symm)
  exact ⟨φ, ⟨hφ_cont, hφ_sph, fun j ↦ t_seq (σ j), ht_seq.comp hσ.tendsto_atTop, hunif⟩,
    σ, hσ, hunif⟩

/-- **Nonemptiness of `omegaLimitSet u`** (`main.tex` line 115). -/
theorem nonempty_omegaLimitSet {N : ℕ} {f : ℝ → ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    {M B_x : ℝ} (hM : 0 ≤ M) (hBx : 0 ≤ B_x)
    (hu_bdd : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hgrad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      ‖∇ (fun y ↦ u y t) x‖ ≤ B_x) :
    (omegaLimitSet u).Nonempty := by
  obtain ⟨φ, hφ, -⟩ := exists_subseq_orbit_tendstoUniformlyOn hu_sol hM hBx hu_bdd hgrad
    (fun k : ℕ ↦ (k : ℝ)) tendsto_natCast_atTop_atTop
  exact ⟨φ, hφ⟩

/-- **Sequential compactness of `omegaLimitSet u`** (`main.tex` line 115). -/
theorem isSeqCompact_omegaLimitSet {N : ℕ} {f : ℝ → ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    {M B_x : ℝ} (hM : 0 ≤ M) (hBx : 0 ≤ B_x)
    (hu_bdd : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hgrad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      ‖∇ (fun y ↦ u y t) x‖ ≤ B_x)
    (φ_seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (hφ_mem : ∀ k, φ_seq k ∈ omegaLimitSet u) :
    ∃ φ ∈ omegaLimitSet u, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (fun j ↦ φ_seq (σ j)) φ Filter.atTop (Metric.closedBall 0 1) := by
  have hpick (k : ℕ) : ∃ t : ℝ, (k : ℝ) ≤ t ∧
      ∀ x ∈ closedBall (0 : Euc N) 1, dist (u x t) (φ_seq k x) < 1 / ((k : ℝ) + 1) := by
    rcases hφ_mem k with ⟨_, _, s, hs_top, hs_unif⟩
    obtain ⟨m, hm1, hm2⟩ := ((hs_top.eventually (Ici_mem_atTop (k : ℝ))).and
      ((Metric.tendstoUniformlyOn_iff.1 hs_unif) (1 / ((k : ℝ) + 1)) (by positivity))).exists
    exact ⟨s m, hm1, fun x hx ↦ by rw [dist_comm]; exact hm2 x hx⟩
  choose t_seq ht_ge ht_dist using hpick
  obtain ⟨φ, hφ, σ, hσ, hunif⟩ := exists_subseq_orbit_tendstoUniformlyOn hu_sol hM hBx hu_bdd hgrad
    t_seq (tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop)
  refine ⟨φ, hφ, σ, hσ, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hunif) (ε / 2) (half_pos hε),
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop).eventually
      (Iio_mem_nhds (half_pos hε))] with j hj1 hj2 x hx
  change (1 : ℝ) / ((σ j : ℝ) + 1) < ε / 2 at hj2
  linarith [dist_triangle (φ x) (u x (t_seq (σ j))) (φ_seq (σ j) x), hj1 x hx, ht_dist (σ j) x hx]

/-- Every `φ ∈ omegaLimitSet u` is strictly positive on `ball 0 1` when `u > 0` and `∂_t u ≥ 0`. -/
theorem pos_on_ball_of_mem_omegaLimitSet {N : ℕ} {f : ℝ → ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hut_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      0 ≤ deriv (u x) t)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : φ ∈ omegaLimitSet u) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, 0 < φ x := fun x hx ↦ by
  have hmono : MonotoneOn (u x) (Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun t ht ↦ (hu_sol.parabolicC21On.differentiableAt_time hx ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hu_sol.parabolicC21On.differentiableAt_time hx
      (interior_subset ht)).differentiableWithinAt)
    (fun t ht ↦ hut_nonneg x hx t (interior_subset ht))
  rcases hφ with ⟨_, _, t_seq, ht_top, ht_unif⟩
  exact (hu_pos x hx 1 zero_lt_one).trans_le (ge_of_tendsto
    (ht_unif.tendsto_at (ball_subset_closedBall hx))
    ((ht_top.eventually (Ici_mem_atTop (1 : ℝ))).mono fun k hk ↦
      hmono zero_lt_one (zero_lt_one.trans_le hk) hk))

/-! ### Section 2: Automatic uniform boundedness of `∂_t u - Δ u` and `f` -/

private lemma eventuallyEq_laplacian {N : ℕ} {v₁ v₂ : Euc N → ℝ} {x : Euc N}
    (h : v₁ =ᶠ[𝓝 x] v₂) : Δ v₁ x = Δ v₂ x := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, Filter.EventuallyEq.fderiv_eq
    (h.eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.fderiv_eq hy)]

private lemma nonzero_approx_in_ball {N : ℕ} (hN : 1 ≤ N) {x : Euc N} (hx : x ∈ ball 0 1) :
    ∃ z : ℕ → Euc N, (∀ m, z m ∈ ball (0 : Euc N) 1 ∧ z m ≠ 0) ∧
      Tendsto z atTop (𝓝[ball 0 1] x) := by
  have hpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  by_cases hx0 : x = 0
  · subst hx0
    let z (m : ℕ) : Euc N := (1 / ((m : ℝ) + 2)) • firstBasis N
    have hz (m : ℕ) : z m ∈ ball (0 : Euc N) 1 ∧ z m ≠ 0 := by
      have hc_pos : 0 < 1 / ((m : ℝ) + 2) := by positivity
      refine ⟨?_, smul_ne_zero hc_pos.ne' (firstBasis_ne_zero hpos)⟩
      rw [mem_ball_zero_iff, norm_smul, norm_firstBasis hpos, mul_one,
        Real.norm_of_nonneg hc_pos.le]
      exact (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have htend : Tendsto z atTop (𝓝 0) := by
      simpa [z] using tendsto_inv_nat_add_two.smul_const (firstBasis N)
    exact ⟨z, hz, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Eventually.of_forall fun m ↦ (hz m).1)⟩
  · exact ⟨fun _ ↦ x, fun _ ↦ ⟨hx, hx0⟩, tendsto_const_nhdsWithin hx⟩

/-- **Automatic uniform boundedness of `∂_t u - Δ u` and `f`** from `(F1)`, `(F2)`, and the PDE. -/
theorem exists_ReactionDiffusion_rhs_bound {N : ℕ} (hN : 1 ≤ N) {α ε₀ H : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hf1 : SatisfiesF1 f) (hf2 : SatisfiesF2With α ε₀ H f)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    {M B_t : ℝ} (hM : 0 < M)
    (hu_bdd : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hBt : 0 ≤ B_t)
    (hut_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, |deriv (u x) t| ≤ B_t) :
    (∃ B_g ≥ 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      |deriv (u x) t - Δ (fun y ↦ u y t) x| ≤ B_g) ∧
    (∀ M' > 0, ∃ B_f ≥ 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Icc (-M') M', ∀ t > 0,
      |f r s t| ≤ B_f) := by
  rcases hf2 with ⟨hα0, _hα1, hε₀, hH, hf2_ineq⟩
  obtain ⟨L_M, hL_M, hLip_M⟩ := hf1 M hM
  let g (x : Euc N) (t : ℝ) : ℝ := deriv (u x) t - Δ (fun y ↦ u y t) x
  have hg_cont (t : ℝ) (ht : t > 0) : ContinuousOn (fun y ↦ g y t) (ball 0 1) :=
    (hu_sol.parabolicC21On.continuousOn_deriv_time.sub
      hu_sol.parabolicC21On.continuousOn_laplacian).comp
      (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht⟩
  let C_osc : ℝ := H * 2 ^ α + 2 * L_M * M
  have hg_osc (t : ℝ) (ht : t > 0) (x) (hx : x ∈ ball 0 1) (y) (hy : y ∈ ball 0 1) :
      |g x t - g y t| ≤ C_osc := by
    have h_nz (x') (hx' : x' ∈ ball 0 1) (hx0 : x' ≠ 0) (y') (hy' : y' ∈ ball 0 1) (hy0 : y' ≠ 0) :
        |g x' t - g y' t| ≤ C_osc := by
      have hrx : ‖x'‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hx0, mem_ball_zero_iff.1 hx'⟩
      have hry : ‖y'‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hy0, mem_ball_zero_iff.1 hy'⟩
      have ht_mem : t ∈ Icc (max 0 (t - ε₀)) (t + ε₀) := ⟨max_le ht.le (by linarith), by linarith⟩
      have hux : u x' t ∈ Icc (-M) M := abs_le.1 (hu_bdd x' (ball_subset_closedBall hx') t ht.le)
      have huy : u y' t ∈ Icc (-M) M := abs_le.1 (hu_bdd y' (ball_subset_closedBall hy') t ht.le)
      have h_f2 := hf2_ineq t ht (u x' t) (hu_pos x' hx' t ht) ‖x'‖ hrx ‖y'‖ hry t ht_mem t ht_mem
      rw [sub_self, abs_zero, Real.zero_rpow (by positivity), add_zero] at h_f2
      have hr_le : |‖x'‖ - ‖y'‖| ^ α ≤ 2 ^ α := Real.rpow_le_rpow (abs_nonneg _)
        ((abs_norm_sub_norm_le x' y').trans ((norm_sub_le x' y').trans
          (by linarith [hrx.2, hry.2]))) hα0.le
      have hu_le : |u x' t - u y' t| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [abs_le.2 hux, abs_le.2 huy])
      dsimp only [g]; rw [hu_sol.pde_eq hx' ht, hu_sol.pde_eq hy' ht]
      linarith [abs_sub_le (f ‖x'‖ (u x' t) t) (f ‖y'‖ (u x' t) t) (f ‖y'‖ (u y' t) t),
        hLip_M ‖y'‖ hry (u x' t) hux (u y' t) huy t ht.le,
        mul_le_mul_of_nonneg_left hr_le hH, mul_le_mul_of_nonneg_left hu_le hL_M]
    obtain ⟨zx, hzx, hzx_t⟩ := nonzero_approx_in_ball hN hx
    obtain ⟨zy, hzy, hzy_t⟩ := nonzero_approx_in_ball hN hy
    exact le_of_tendsto ((((hg_cont t ht x hx).tendsto.comp hzx_t).sub
      ((hg_cont t ht y hy).tendsto.comp hzy_t)).abs)
      (Eventually.of_forall fun m ↦ h_nz _ (hzx m).1 (hzx m).2 _ (hzy m).1 (hzy m).2)
  let η_b : ContDiffBump (0 : Euc N) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ζ_b : ContDiffBump (0 : Euc N) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  have hη_int : Integrable (⇑η_b : Euc N → ℝ) volume :=
    (η_b.contDiff (n := 2)).continuous.integrable_of_hasCompactSupport η_b.hasCompactSupport
  have hη_pos : 0 < ∫ y : Euc N, η_b y := by
    have hm : 0 < volume (ball (0 : Euc N) (1 / 4)) := measure_ball_pos volume 0 (by norm_num)
    have hfin : volume (ball (0 : Euc N) (1 / 4)) < ⊤ := measure_ball_lt_top
    calc (0 : ℝ) < volume.real (ball (0 : Euc N) (1 / 4)) := ENNReal.toReal_pos hm.ne' hfin.ne
      _ = ∫ _y in ball (0 : Euc N) (1 / 4), (1 : ℝ) := by simp [Measure.real]
      _ ≤ ∫ y in ball (0 : Euc N) (1 / 4), η_b y := setIntegral_mono_on
          (integrableOn_const hfin.ne) hη_int.integrableOn measurableSet_ball
          fun y hy ↦ (η_b.one_of_mem_closedBall (ball_subset_closedBall hy)).ge
      _ ≤ ∫ y : Euc N, η_b y := setIntegral_le_integral hη_int (ae_of_all _ η_b.nonneg')
  let η : Euc N → ℝ := fun y ↦ (∫ z : Euc N, η_b z)⁻¹ * η_b y
  have hη_cd : ContDiff ℝ 2 η := contDiff_const.mul (η_b.contDiff (n := 2))
  have hη_cs : HasCompactSupport η := η_b.hasCompactSupport.mul_left
  have hη_nn (y) : 0 ≤ η y := mul_nonneg (inv_nonneg.2 hη_pos.le) (η_b.nonneg' y)
  have hη_supp (y) (hy : y ∉ closedBall (0 : Euc N) (1 / 2)) : η y = 0 := by
    dsimp only [η]
    rw [η_b.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_ge (by simpa [η_b] using hy)),
      mul_zero]
  have hη_one : ∫ y in closedBall (0 : Euc N) (1 / 2), η y = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hη_supp]
    dsimp [η]; rw [integral_const_mul, inv_mul_cancel₀ hη_pos.ne']
  have hΔη_int : Integrable (fun y ↦ |Δ η y|) volume :=
    (hη_cd.continuous_laplacian.abs).integrable_of_hasCompactSupport hη_cs.laplacian.abs
  let B_g : ℝ := B_t + M * (∫ y, |Δ η y|) + C_osc
  have hBg_nn : 0 ≤ B_g := by
    have : 0 ≤ ∫ y, |Δ η y| := integral_nonneg fun _ ↦ abs_nonneg _
    have : 0 ≤ C_osc := by dsimp [C_osc]; positivity
    dsimp [B_g]; positivity
  have hBg_bound (x) (hx : x ∈ ball 0 1) (t) (ht : t > 0) : |g x t| ≤ B_g := by
    let u_t (y : Euc N) : ℝ := ζ_b y * u y t
    have hζ_zero (y) (hy : y ∉ closedBall (0 : Euc N) (7 / 8)) : ζ_b y = 0 :=
      ζ_b.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_ge (by simpa [ζ_b] using hy))
    have hut_cd : ContDiff ℝ 2 u_t := by
      rw [contDiff_iff_contDiffAt]; intro y; by_cases hy : y ∈ ball (0 : Euc N) 1
      · exact (ζ_b.contDiff (n := 2)).contDiffAt.mul (hu_sol.parabolicC21On.contDiffAt hy ht)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem
          (isClosed_closedBall.isOpen_compl.mem_nhds fun hcb ↦
            hy (closedBall_subset_ball (by norm_num : (7 / 8 : ℝ) < 1) hcb))
          fun z hz ↦ by simp [u_t, hζ_zero z hz])
    have hut_cs : HasCompactSupport u_t := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (7 / 8)) fun y hy ↦ by
        by_contra hnc; exact hy (by simp [u_t, hζ_zero y hnc])
    have hut_le (y) : |u_t y| ≤ M := by
      by_cases hy : y ∈ closedBall (0 : Euc N) 1
      · rw [abs_mul, abs_of_nonneg (ζ_b.nonneg' y)]
        exact (mul_le_of_le_one_left (abs_nonneg _) ζ_b.le_one).trans (hu_bdd y hy t ht.le)
      · simp [u_t, hζ_zero y fun h ↦ hy (closedBall_subset_closedBall (by norm_num) h), hM.le]
    have h_ibp : ∫ y, η y * Δ u_t y = ∫ y, u_t y * Δ η y := by
      have hg1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
        hut_cd (hη_cd.of_le (by norm_num)) hη_cs
      have hg2 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
        hη_cd (hut_cd.of_le (by norm_num)) hut_cs
      linarith [integral_congr_ae (ae_of_all volume fun y ↦ real_inner_comm (∇ η y) (∇ u_t y))]
    let K_h := closedBall (0 : Euc N) (1 / 2)
    have hK_sub : K_h ⊆ ball (0 : Euc N) 1 := closedBall_subset_ball (by norm_num)
    have hi_η : IntegrableOn η K_h volume :=
      (hη_cd.continuous.integrable_of_hasCompactSupport hη_cs).integrableOn
    have hi_dt : IntegrableOn (fun y ↦ η y * deriv (u y) t) K_h volume :=
      (hη_cd.continuous.continuousOn.mul (hu_sol.parabolicC21On.continuousOn_deriv_time.comp
        (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hK_sub hy, ht⟩)
        |>.integrableOn_compact (isCompact_closedBall 0 (1 / 2)))
    have hi_Δ : IntegrableOn (fun y ↦ η y * Δ (fun z ↦ u z t) y) K_h volume :=
      (hη_cd.continuous.continuousOn.mul (hu_sol.parabolicC21On.continuousOn_laplacian.comp
        (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hK_sub hy, ht⟩)
        |>.integrableOn_compact (isCompact_closedBall 0 (1 / 2)))
    have hi_g : IntegrableOn (fun y ↦ η y * g y t) K_h volume := by
      simpa only [g, mul_sub, Pi.sub_def] using hi_dt.sub hi_Δ
    have hi_diff : IntegrableOn (fun y ↦ η y * (g x t - g y t)) K_h volume := by
      change Integrable (fun y ↦ η y * (g x t - g y t)) (volume.restrict K_h)
      simpa only [mul_sub, Pi.sub_def] using (hi_η.mul_const (g x t)).sub hi_g
    have h_int_Δ : ∫ y in K_h, η y * Δ (fun z ↦ u z t) y = ∫ y, u_t y * Δ η y := by
      have hcongr : ∫ y in K_h, η y * Δ (fun z ↦ u z t) y = ∫ y in K_h, η y * Δ u_t y :=
        setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ congrArg (η y * ·)
          (eventuallyEq_laplacian (Filter.eventually_of_mem (isOpen_ball.mem_nhds
            (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 3 / 4) hy)) fun z hz ↦ by
              dsimp only [u_t]
              rw [ζ_b.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]))
      rw [hcongr, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        simp [hη_supp y hy], h_ibp]
    have h1 : |∫ y in K_h, η y * deriv (u y) t| ≤ B_t := by
      rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
      have hle := setIntegral_mono_on hi_dt.norm (hi_η.mul_const B_t) measurableSet_closedBall
        fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_nn y)]
          exact mul_le_mul_of_nonneg_left (hut_bdd y (hK_sub hy) t ht) (hη_nn y)
      dsimp [K_h] at hle ⊢; rwa [integral_mul_const, hη_one, one_mul] at hle
    have h2 : |∫ y, u_t y * Δ η y| ≤ M * ∫ y, |Δ η y| := by
      have hi_uΔ : Integrable (fun y ↦ u_t y * Δ η y) volume :=
        (hut_cd.continuous.mul hη_cd.continuous_laplacian).integrable_of_hasCompactSupport
          hut_cs.mul_right
      rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
      simpa [integral_const_mul] using integral_mono hi_uΔ.norm (hΔη_int.const_mul M) fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hut_le y) (abs_nonneg _)
    have h3 : |∫ y in K_h, η y * (g x t - g y t)| ≤ C_osc := by
      rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
      have hle := setIntegral_mono_on hi_diff.norm (hi_η.mul_const C_osc) measurableSet_closedBall
        fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_nn y)]
          exact mul_le_mul_of_nonneg_left (hg_osc t ht x hx y (hK_sub hy)) (hη_nn y)
      dsimp [K_h] at hle ⊢; rwa [integral_mul_const, hη_one, one_mul] at hle
    have h_avg : ∫ y in K_h, η y * g y t =
        (∫ y in K_h, η y * deriv (u y) t) - ∫ y, u_t y * Δ η y := by
      rw [show (fun y ↦ η y * g y t) = fun y ↦ η y * deriv (u y) t - η y * Δ (fun z ↦ u z t) y
        from funext fun _ ↦ by dsimp [g]; ring, integral_sub hi_dt hi_Δ, h_int_Δ]
    have h_dec : g x t = (∫ y in K_h, η y * g y t) + ∫ y in K_h, η y * (g x t - g y t) := by
      rw [← integral_add hi_g hi_diff,
        show (fun y ↦ η y * g y t + η y * (g x t - g y t)) = fun y ↦ η y * g x t from
          funext fun _ ↦ by ring, integral_mul_const, hη_one, one_mul]
    rw [h_dec, h_avg]
    linarith [abs_add_le ((∫ y in K_h, η y * deriv (u y) t) - ∫ y, u_t y * Δ η y)
      (∫ y in K_h, η y * (g x t - g y t)),
      abs_sub (∫ y in K_h, η y * deriv (u y) t) (∫ y, u_t y * Δ η y)]
  refine ⟨⟨B_g, hBg_nn, hBg_bound⟩, fun M' _hM' ↦ ?_⟩
  let M_max := max M M'
  obtain ⟨L_max, hL_max, hLip_max⟩ := hf1 M_max (lt_max_of_lt_left hM)
  refine ⟨B_g + 2 * L_max * M_max, by positivity, fun r hr s hs t ht ↦ ?_⟩
  have hpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  let x : Euc N := r • firstBasis N
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, norm_firstBasis hpos, mul_one, Real.norm_of_nonneg hr.1.le]
  have hx_ball : x ∈ ball (0 : Euc N) 1 := by rw [mem_ball_zero_iff, hx_norm]; exact hr.2
  have hu_max : u x t ∈ Icc (-M_max) M_max := by
    have := abs_le.1 (hu_bdd x (ball_subset_closedBall hx_ball) t ht.le)
    exact ⟨by linarith [le_max_left M M'], by linarith [le_max_left M M']⟩
  have hs_max : s ∈ Icc (-M_max) M_max :=
    ⟨by linarith [hs.1, le_max_right M M'], by linarith [hs.2, le_max_right M M']⟩
  have hfg : f r (u x t) t = g x t := by dsimp [g]; rw [hu_sol.pde_eq hx_ball ht, hx_norm]
  have htri : |f r s t| ≤ |f r (u x t) t| + |f r s t - f r (u x t) t| := by
    simpa [add_comm] using (abs_add_le (f r (u x t) t) (f r s t - f r (u x t) t)).trans_eq'
      (congrArg abs (by ring))
  have hsu : |s - u x t| ≤ 2 * M_max :=
    (abs_sub s (u x t)).trans (by linarith [abs_le.2 hs_max, abs_le.2 hu_max])
  have hdiff_le : L_max * |s - u x t| ≤ 2 * L_max * M_max :=
    (mul_le_mul_of_nonneg_left hsu hL_max).trans_eq (by ring)
  linarith [htri, hfg ▸ hBg_bound x hx_ball t ht, hLip_max r hr s hs_max (u x t) hu_max t ht.le]

/-! ### Section 3: Interior inhomogeneous heat `C^{2+α, 1+α/2}` estimate -/

section InhomogeneousHeat

open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace

private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderWith C r f := fun x y ↦ by
  calc edist (f x) (f y)
      = ENNReal.ofReal (dist (f x) (f y)) := edist_dist _ _
    _ ≤ ENNReal.ofReal ((C : ℝ) * dist x y ^ (r : ℝ)) := ENNReal.ofReal_le_ofReal (h x y)
    _ = (C : ℝ≥0∞) * edist x y ^ (r : ℝ) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, edist_dist,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg]

private lemma add_sqrt_rpow_le {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) :
    (a + √b) ^ α ≤ 2 ^ α * (a ^ α + b ^ (α / 2)) := by
  have hsb : (√b) ^ α = b ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hb]; congr 1; ring
  have hmax : (max a (√b)) ^ α ≤ a ^ α + b ^ (α / 2) := by
    rcases le_total a (√b) with h | h
    · rw [max_eq_right h, hsb]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha α)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  calc (a + √b) ^ α
      ≤ (2 * max a (√b)) ^ α := Real.rpow_le_rpow (by positivity)
          (by linarith [le_max_left a (√b), le_max_right a (√b)]) hα
    _ = 2 ^ α * (max a (√b)) ^ α := Real.mul_rpow zero_le_two (ha.trans (le_max_left _ _))
    _ ≤ 2 ^ α * (a ^ α + b ^ (α / 2)) := mul_le_mul_of_nonneg_left hmax (by positivity)

private lemma rpow_half_add_le {d D γ : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) (hγ : 0 < γ) :
    d ^ ((1 + γ) / 2) ≤ D ^ ((1 : ℝ) / 2) * d ^ (γ / 2) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp [Real.zero_rpow (by positivity : (1 + γ) / 2 ≠ 0),
      Real.zero_rpow (by positivity : γ / 2 ≠ 0)]
  · rw [show d ^ ((1 + γ) / 2) = d ^ ((1 : ℝ) / 2) * d ^ (γ / 2) from by
      rw [← Real.rpow_add hd_pos]; congr 1; ring]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd hdD (by positivity))
      (Real.rpow_nonneg hd _)

private lemma c2Holder_slice_props {N : ℕ} {α_nn T_nn : ℝ≥0} (hT : (0 : ℝ) < T_nn)
    (W : TauCeti.ParabolicC2HolderSpace α_nn (Euc N) ℝ hT) :
    let w := timeExtension hT.le (valueL W)
    IsParabolicC21On univ (Ioo 0 (T_nn : ℝ)) w ∧ (∀ x s, |w x s| ≤ ‖W‖) ∧
      (∀ (x : Euc N) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T_nn),
        fderiv ℝ (fun y ↦ w y s) x = spatialFDerivL W (slabMk x ⟨s, hs.1.le, hs.2.le⟩) ∧
        fderiv ℝ (fderiv ℝ (fun y ↦ w y s)) x =
          spatialSecondFDerivL W (slabMk x ⟨s, hs.1.le, hs.2.le⟩) ∧
        deriv (w x) s = timeDerivL W (slabMk x ⟨s, hs.1.le, hs.2.le⟩)) := by
  let w := timeExtension hT.le (valueL W)
  let p_of (p : Euc N × ℝ) := slabMk (a := (0 : ℝ)) (b := (T_nn : ℝ)) p.1
    (projIcc (0 : ℝ) (T_nn : ℝ) hT.le p.2)
  have hp_cont : Continuous p_of := continuous_slabMk.comp
    (continuous_fst.prodMk ((continuous_projIcc (h := hT.le)).comp continuous_snd))
  have hw_val (y s) : w y s = W (slabMk y (projIcc (0 : ℝ) (T_nn : ℝ) hT.le s)) := by
    simpa only [w, valueL_apply] using congrFun (timeExtension_def hT.le (valueL W) y) s
  have hw_uncurry : Function.uncurry w = fun p ↦ valueL W (p_of p) :=
    funext fun ⟨y, s⟩ ↦ congrFun (timeExtension_def hT.le (valueL W) y) s
  have hf1_eq (x s) : fderiv ℝ (fun y ↦ w y s) x =
      spatialFDerivL W (slabMk x (projIcc (0 : ℝ) (T_nn : ℝ) hT.le s)) := by
    rw [funext fun y ↦ hw_val y s]
    exact TauCeti.ParabolicC2HolderSpace.fderiv_eq W (projIcc (0 : ℝ) (T_nn : ℝ) hT.le s) x
  have hf2_eq (x s) : fderiv ℝ (fderiv ℝ (fun y ↦ w y s)) x =
      spatialSecondFDerivL W (slabMk x (projIcc (0 : ℝ) (T_nn : ℝ) hT.le s)) := by
    rw [funext fun y ↦ hw_val y s]
    exact TauCeti.ParabolicC2HolderSpace.fderiv_fderiv_eq W (projIcc (0 : ℝ) (T_nn : ℝ) hT.le s) x
  have hcd2 (s) : ContDiff ℝ 2 (fun y ↦ w y s) := by
    let t_s := projIcc (0 : ℝ) (T_nn : ℝ) hT.le s
    have hd1 : Differentiable ℝ (fun y ↦ w y s) := fun y ↦ by
      rw [funext fun z ↦ hw_val z s]; exact (hasSpatialFDerivAt W t_s y).differentiableAt
    have hd2 : Differentiable ℝ (fderiv ℝ (fun y ↦ w y s)) := fun y ↦ by
      rw [funext fun z ↦ hf1_eq z s]; exact (hasSpatialSecondFDerivAt W t_s y).differentiableAt
    have hc2 : Continuous (fderiv ℝ (fderiv ℝ (fun y ↦ w y s))) := by
      rw [funext fun z ↦ hf2_eq z s]
      exact (spatialSecondFDerivL W).continuous.comp
        (continuous_slabMk.comp (continuous_id.prodMk continuous_const))
    have hcd1 : ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (fderiv ℝ (fun y ↦ w y s)) :=
      contDiff_succ_iff_fderiv.2 ⟨hd2, fun h ↦ by simp at h, contDiff_zero.2 hc2⟩
    exact contDiff_succ_iff_fderiv.2 ⟨hd1, fun h ↦ by simp at h, hcd1⟩
  have hdt_eq (x s) (hs : s ∈ Ioo (0 : ℝ) T_nn) :
      deriv (w x) s = timeDerivL W (slabMk x ⟨s, hs.1.le, hs.2.le⟩) :=
    TauCeti.ParabolicC2HolderSpace.deriv_eq W x ⟨s, hs.1.le, hs.2.le⟩ hs
  refine ⟨⟨hw_uncurry ▸ ((valueL W).continuous.comp hp_cont).continuousOn,
    fun _ _ s _ ↦ (hcd2 s).contDiffAt,
    fun x _ s hs ↦ ((hasTimeDerivWithinAt W x ⟨s, hs.1.le, hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).differentiableAt,
    ((spatialFDerivL W).continuous.comp hp_cont).continuousOn.congr fun p _ ↦ hf1_eq p.1 p.2,
    ((spatialSecondFDerivL W).continuous.comp hp_cont).continuousOn.congr fun p _ ↦ hf2_eq p.1 p.2,
    ((timeDerivL W).continuous.comp hp_cont).continuousOn.congr fun p hp ↦ by
      rw [hdt_eq p.1 p.2 hp.2]; dsimp [p_of]; rw [projIcc_of_mem hT.le ⟨hp.2.1.le, hp.2.2.le⟩]⟩,
    fun x s ↦ Real.norm_eq_abs (w x s) ▸
      (norm_timeExtension_le hT.le (valueL W) s x).trans (norm_valueL_le W),
    fun x s hs ↦ ?_⟩
  have hproj := projIcc_of_mem hT.le ⟨hs.1.le, hs.2.le⟩
  exact ⟨by rw [hf1_eq, hproj], by rw [hf2_eq, hproj], hdt_eq x s hs⟩

private lemma c2Holder_lip_of_norm_le {N : ℕ} {α_nn T_nn : ℝ≥0} (hα₀ : 0 < α_nn)
    (hα₁ : α_nn < 1) (hT : (0 : ℝ) < T_nn) {M_W : ℝ} (hMW_nn : 0 ≤ M_W)
    (W : TauCeti.ParabolicC2HolderSpace α_nn (Euc N) ℝ hT) (hW_norm : ‖W‖ ≤ M_W)
    {x₁ x₂ : Euc N} (hx₁ : x₁ ∈ ball (0 : Euc N) 1) (hx₂ : x₂ ∈ ball (0 : Euc N) 1)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo (0 : ℝ) (T_nn : ℝ)) (hs₂ : s₂ ∈ Ioo (0 : ℝ) (T_nn : ℝ)) :
    let α : ℝ := α_nn
    let w := timeExtension hT.le (valueL W)
    let K_W_h := M_W * (2 ^ α + 2 ^ (1 - α) + (T_nn : ℝ) ^ ((1 : ℝ) / 2))
    (∀ x, ∀ s ∈ Ioo (0 : ℝ) (T_nn : ℝ),
      ‖fderiv ℝ (fun y ↦ w y s) x‖ ≤ M_W ∧
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ w y s)) x‖ ≤ M_W ∧
      |deriv (w x) s| ≤ M_W) ∧
    (‖fderiv ℝ (fun y ↦ w y s₁) x₁ - fderiv ℝ (fun y ↦ w y s₂) x₂‖ ≤
        K_W_h * (‖x₁ - x₂‖ ^ α + |s₁ - s₂| ^ (α / 2)) ∧
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ w y s₁)) x₁ -
          fderiv ℝ (fderiv ℝ (fun y ↦ w y s₂)) x₂‖ ≤
        K_W_h * (‖x₁ - x₂‖ ^ α + |s₁ - s₂| ^ (α / 2)) ∧
      |deriv (w x₁) s₁ - deriv (w x₂) s₂| ≤
        K_W_h * (‖x₁ - x₂‖ ^ α + |s₁ - s₂| ^ (α / 2))) := by
  let α : ℝ := α_nn
  let w := timeExtension hT.le (valueL W)
  let K_W_h : ℝ := M_W * (2 ^ α + 2 ^ (1 - α) + (T_nn : ℝ) ^ ((1 : ℝ) / 2))
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨hα₀, hα₁⟩
  obtain ⟨_hw_reg, _hw_bdd, hw_derivs⟩ := c2Holder_slice_props hT W
  let Slab := slab (E := Euc N) 0 T_nn
  have hsf_le : ‖spatialFDerivL W‖ ≤ ‖W‖ := by
    have hne := norm_eq W
    linarith [norm_nonneg (valueL W), norm_nonneg (spatialSecondFDerivL W),
      norm_nonneg (timeDerivL W)]
  have hW_f1_norm (p : Slab) : ‖spatialFDerivL W p‖ ≤ M_W :=
    ((spatialFDerivL W).norm_coe_le_norm p).trans (hsf_le.trans hW_norm)
  have hW_f2_norm (p : Slab) : ‖spatialSecondFDerivL W p‖ ≤ M_W := by
    rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
    exact ((spatialSecondFDerivL W).toBoundedContinuousFunction.norm_coe_le_norm p).trans
      ((TauCeti.norm_le_holderNorm _).trans ((norm_spatialSecondFDerivL_le W).trans hW_norm))
  have hW_dt_norm (p : Slab) : |timeDerivL W p| ≤ M_W := by
    rw [← Real.norm_eq_abs, ← TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
    exact ((timeDerivL W).toBoundedContinuousFunction.norm_coe_le_norm p).trans
      ((TauCeti.norm_le_holderNorm _).trans ((norm_timeDerivL_le W).trans hW_norm))
  refine ⟨fun x s hs ↦ ?_, ?_⟩
  · obtain ⟨hw1, hw2, hwt⟩ := hw_derivs x s hs
    exact ⟨hw1 ▸ hW_f1_norm _, hw2 ▸ hW_f2_norm _, hwt ▸ hW_dt_norm _⟩
  · obtain ⟨hw1_1, hw2_1, hwt_1⟩ := hw_derivs x₁ s₁ hs₁
    obtain ⟨hw1_2, hw2_2, hwt_2⟩ := hw_derivs x₂ s₂ hs₂
    let sub₁ : Icc (0 : ℝ) T_nn := ⟨s₁, hs₁.1.le, hs₁.2.le⟩
    let sub₂ : Icc (0 : ℝ) T_nn := ⟨s₂, hs₂.1.le, hs₂.2.le⟩
    let p₁ : Slab := slabMk x₁ sub₁; let p₂ : Slab := slabMk x₂ sub₂
    set Δ_par := ‖x₁ - x₂‖ ^ α + |s₁ - s₂| ^ (α / 2)
    have hΔ_nn : 0 ≤ Δ_par := by positivity
    have hx_le2 : ‖x₁ - x₂‖ ≤ 2 := by
      have h1 := mem_ball_zero_iff.1 hx₁; have h2 := mem_ball_zero_iff.1 hx₂
      linarith [norm_sub_le x₁ x₂]
    have hp_dist : dist p₁ p₂ ^ α ≤ 2 ^ α * Δ_par := by
      have hd : dist p₁ p₂ = ‖x₁ - x₂‖ + √|s₁ - s₂| := by
        rw [Subtype.dist_eq, TauCeti.ParabolicSpaceTime.dist_eq, dist_eq_norm]
        dsimp only [p₁, p₂, sub₁, sub₂]; rw [space_slabMk, space_slabMk, time_slabMk, time_slabMk]
      rw [hd]; exact add_sqrt_rpow_le (norm_nonneg _) (abs_nonneg _) hα.1.le
    have hK_extra : 0 ≤ 2 ^ (1 - α) + (T_nn : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    have h2_le_K : M_W * 2 ^ α ≤ K_W_h := by
      dsimp only [K_W_h]
      exact mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ 2 ^ (1 - α) by positivity,
        show (0 : ℝ) ≤ (T_nn : ℝ) ^ ((1 : ℝ) / 2) by positivity]) hMW_nn
    have hW_f2_lip : ‖spatialSecondFDerivL W p₁ - spatialSecondFDerivL W p₂‖ ≤ K_W_h * Δ_par := by
      have hh := (spatialSecondFDerivL W).memHolder.holderWith.dist_le p₁ p₂
      rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
        TauCeti.HolderSpace.toBoundedContinuousFunction_apply, dist_eq_norm] at hh
      have hnn : (nnHolderNorm α_nn
          ((spatialSecondFDerivL W).toBoundedContinuousFunction : Slab → _) : ℝ) ≤ M_W :=
        (TauCeti.nnHolderNorm_le_holderNorm _).trans
          ((norm_spatialSecondFDerivL_le W).trans hW_norm)
      calc ‖spatialSecondFDerivL W p₁ - spatialSecondFDerivL W p₂‖
          ≤ (nnHolderNorm α_nn
              ((spatialSecondFDerivL W).toBoundedContinuousFunction : Slab → _) : ℝ) *
              dist p₁ p₂ ^ α := hh
        _ ≤ M_W * (2 ^ α * Δ_par) := mul_le_mul hnn hp_dist (by positivity) hMW_nn
        _ = (M_W * 2 ^ α) * Δ_par := by ring
        _ ≤ K_W_h * Δ_par := mul_le_mul_of_nonneg_right h2_le_K hΔ_nn
    have hW_dt_lip : |timeDerivL W p₁ - timeDerivL W p₂| ≤ K_W_h * Δ_par := by
      have hh := (timeDerivL W).memHolder.holderWith.dist_le p₁ p₂
      rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
        TauCeti.HolderSpace.toBoundedContinuousFunction_apply, Real.dist_eq] at hh
      have hnn : (nnHolderNorm α_nn
          ((timeDerivL W).toBoundedContinuousFunction : Slab → ℝ) : ℝ) ≤ M_W :=
        (TauCeti.nnHolderNorm_le_holderNorm _).trans ((norm_timeDerivL_le W).trans hW_norm)
      calc |timeDerivL W p₁ - timeDerivL W p₂|
          ≤ (nnHolderNorm α_nn
              ((timeDerivL W).toBoundedContinuousFunction : Slab → ℝ) : ℝ) *
              dist p₁ p₂ ^ α := hh
        _ ≤ M_W * (2 ^ α * Δ_par) := mul_le_mul hnn hp_dist (by positivity) hMW_nn
        _ = (M_W * 2 ^ α) * Δ_par := by ring
        _ ≤ K_W_h * Δ_par := mul_le_mul_of_nonneg_right h2_le_K hΔ_nn
    have hW_f1_lip : ‖spatialFDerivL W p₁ - spatialFDerivL W p₂‖ ≤ K_W_h * Δ_par := by
      let p_mid : Slab := slabMk x₂ sub₁
      have h_sp : ‖spatialFDerivL W p₁ - spatialFDerivL W p_mid‖ ≤
          M_W * 2 ^ (1 - α) * ‖x₁ - x₂‖ ^ α :=
        (convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun y _ ↦ (hasSpatialSecondFDerivAt W sub₁ y).differentiableAt)
          (fun y _ ↦ by rw [fderiv_spatialFDeriv_eq W sub₁ y]; exact hW_f2_norm _)
          (mem_univ x₂) (mem_univ x₁)).trans ((mul_le_mul_of_nonneg_left
            (le_rpow_sub_mul_rpow (norm_nonneg _) hx_le2 hα) hMW_nn).trans_eq (by ring))
      have h_tm : ‖spatialFDerivL W p_mid - spatialFDerivL W p₂‖ ≤
          M_W * (T_nn : ℝ) ^ ((1 : ℝ) / 2) * |s₁ - s₂| ^ (α / 2) := by
        have hed_le : timeEHolderNorm ((1 + α_nn) / 2) (spatialFDerivL W : Slab → _) ≤
            ENNReal.ofReal M_W :=
          ENNReal.ofReal_toReal (timeEHolderNorm_spatialFDeriv_lt_top W).ne ▸
            ENNReal.ofReal_le_ofReal ((toReal_timeEHolderNorm_spatialFDeriv_le W).trans
              ((norm_spatialSecondFDerivL_add_norm_timeDerivL_le W).trans hW_norm))
        have hpt_ed := (timeEHolderNorm_le_iff.1 hed_le) x₂ sub₁ sub₂
        have hexp : (((1 + α_nn) / 2 : ℝ≥0) : ℝ) = (1 + α) / 2 := by
          dsimp only [α]; push_cast; ring
        have hdist_sub : dist sub₁ sub₂ = |s₁ - s₂| := Real.dist_eq s₁ s₂
        rw [edist_dist, dist_eq_norm, edist_dist, hdist_sub, hexp,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (s₁ - s₂)) (by dsimp only [α]; positivity),
          ← ENNReal.ofReal_mul hMW_nn] at hpt_ed
        have hreal := (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg hMW_nn (Real.rpow_nonneg (abs_nonneg _) _))).1 hpt_ed
        have hs_leT : |s₁ - s₂| ≤ (T_nn : ℝ) := abs_le.2
          ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
        exact hreal.trans ((mul_le_mul_of_nonneg_left
          (rpow_half_add_le (abs_nonneg _) hs_leT hα.1) hMW_nn).trans_eq (by ring))
      have h1_le : M_W * 2 ^ (1 - α) * ‖x₁ - x₂‖ ^ α ≤
          M_W * (2 ^ (1 - α) + (T_nn : ℝ) ^ ((1 : ℝ) / 2)) * ‖x₁ - x₂‖ ^ α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by positivity)) hMW_nn) (by positivity)
      have h2_le : M_W * (T_nn : ℝ) ^ ((1 : ℝ) / 2) * |s₁ - s₂| ^ (α / 2) ≤
          M_W * (2 ^ (1 - α) + (T_nn : ℝ) ^ ((1 : ℝ) / 2)) * |s₁ - s₂| ^ (α / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (by positivity)) hMW_nn) (by positivity)
      have h3_le : M_W * (2 ^ (1 - α) + (T_nn : ℝ) ^ ((1 : ℝ) / 2)) ≤ K_W_h := by
        dsimp only [K_W_h]
        exact mul_le_mul_of_nonneg_left
          (by linarith [show (0 : ℝ) ≤ 2 ^ α by positivity]) hMW_nn
      calc ‖spatialFDerivL W p₁ - spatialFDerivL W p₂‖
          ≤ ‖spatialFDerivL W p₁ - spatialFDerivL W p_mid‖ +
              ‖spatialFDerivL W p_mid - spatialFDerivL W p₂‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ (spatialFDerivL W p_mid) _
        _ ≤ M_W * 2 ^ (1 - α) * ‖x₁ - x₂‖ ^ α +
              M_W * (T_nn : ℝ) ^ ((1 : ℝ) / 2) * |s₁ - s₂| ^ (α / 2) := add_le_add h_sp h_tm
        _ ≤ M_W * (2 ^ (1 - α) + (T_nn : ℝ) ^ ((1 : ℝ) / 2)) * Δ_par := by
              have hsum := add_le_add h1_le h2_le
              dsimp only [Δ_par]; linarith
        _ ≤ K_W_h * Δ_par := mul_le_mul_of_nonneg_right h3_le hΔ_nn
    exact ⟨hw1_1 ▸ hw1_2 ▸ hW_f1_lip, hw2_1 ▸ hw2_2 ▸ hW_f2_lip, hwt_1 ▸ hwt_2 ▸ hW_dt_lip⟩

private lemma exists_slab_duhamel_solution {N : ℕ} {α R₂ ε₂ B_g C_H : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hR₂ : R₂ ∈ Ioo (0 : ℝ) 1) (hε₂ : 0 < ε₂)
    (hBg : 0 ≤ B_g) (hCH : 0 ≤ C_H) :
    ∃ M_W ≥ 0, ∀ {g : Euc N → ℝ → ℝ},
      (∀ x ∈ ball (0 : Euc N) 1, ∀ t ∈ Icc (1 - ε₂) (1 + ε₂), |g x t| ≤ B_g) →
      (∀ x₁ ∈ ball (0 : Euc N) 1, ∀ x₂ ∈ ball (0 : Euc N) 1,
        ∀ t₁ ∈ Icc (1 - ε₂) (1 + ε₂), ∀ t₂ ∈ Icc (1 - ε₂) (1 + ε₂),
          |g x₁ t₁ - g x₂ t₂| ≤ C_H * (‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2))) →
      ∃ w : Euc N → ℝ → ℝ,
        let K_W_h := M_W * (2 ^ α + 2 ^ (1 - α) + (2 * ε₂) ^ ((1 : ℝ) / 2))
        IsParabolicC21On univ (Ioo 0 (2 * ε₂)) w ∧
        (∀ x s, |w x s| ≤ M_W) ∧
        (∀ x ∈ ball (0 : Euc N) R₂, ∀ s ∈ Ioo (0 : ℝ) (2 * ε₂),
          deriv (w x) s - Δ (fun y ↦ w y s) x = g x (s + (1 - ε₂))) ∧
        (∀ x, ∀ s ∈ Ioo (0 : ℝ) (2 * ε₂),
          ‖fderiv ℝ (fun y ↦ w y s) x‖ ≤ M_W ∧
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ w y s)) x‖ ≤ M_W ∧
          |deriv (w x) s| ≤ M_W) ∧
        (∀ x₁ ∈ ball (0 : Euc N) 1, ∀ x₂ ∈ ball (0 : Euc N) 1,
          ∀ s₁ ∈ Ioo (0 : ℝ) (2 * ε₂), ∀ s₂ ∈ Ioo (0 : ℝ) (2 * ε₂),
            ‖fderiv ℝ (fun y ↦ w y s₁) x₁ - fderiv ℝ (fun y ↦ w y s₂) x₂‖ ≤
              K_W_h * (‖x₁ - x₂‖ ^ α + |s₁ - s₂| ^ (α / 2)) ∧
            ‖fderiv ℝ (fderiv ℝ (fun y ↦ w y s₁)) x₁ -
                fderiv ℝ (fderiv ℝ (fun y ↦ w y s₂)) x₂‖ ≤
              K_W_h * (‖x₁ - x₂‖ ^ α + |s₁ - s₂| ^ (α / 2)) ∧
            |deriv (w x₁) s₁ - deriv (w x₂) s₂| ≤
              K_W_h * (‖x₁ - x₂‖ ^ α + |s₁ - s₂| ^ (α / 2))) := by
  let α_nn : ℝ≥0 := ⟨α, hα.1.le⟩; have hα₀ : 0 < α_nn := hα.1; have hα₁ : α_nn < 1 := hα.2
  let T_nn : ℝ≥0 := ⟨2 * ε₂, by positivity⟩
  have hT : (0 : ℝ) < T_nn := by change 0 < 2 * ε₂; linarith
  let L_duh := TauCeti.heatDuhamelPotentialL (E := Euc N) (F := ℝ) (T := T_nn) hα₀ hα₁ hT
  let M_W : ℝ := ‖L_duh‖ * (B_g + 4 * C_H)
  have hMW_nn : 0 ≤ M_W := mul_nonneg (norm_nonneg _) (by positivity)
  refine ⟨M_W, hMW_nn, fun {g} hg_bdd hg_hol ↦ ?_⟩
  let Slab := slab (E := Euc N) 0 T_nn
  let G_fun (p : Slab) : ℝ := g (TauCeti.radialRetraction R₂
      (p : TauCeti.ParabolicSpaceTime (Euc N)).space)
    ((p : TauCeti.ParabolicSpaceTime (Euc N)).time + (1 - ε₂))
  have hG_dom (p : Slab) :
      TauCeti.radialRetraction R₂ (p : TauCeti.ParabolicSpaceTime (Euc N)).space ∈ ball 0 1 ∧
        (p : TauCeti.ParabolicSpaceTime (Euc N)).time + (1 - ε₂) ∈ Icc (1 - ε₂) (1 + ε₂) := by
    have hp := mem_slab.1 p.2; have hT_eq : (T_nn : ℝ) = 2 * ε₂ := rfl
    exact ⟨closedBall_subset_ball hR₂.2 (TauCeti.radialRetraction_mem_closedBall hR₂.1.le _),
      by linarith [hp.1], by linarith [hp.2, hT_eq]⟩
  have hG_hol : HolderWith ⟨4 * C_H, by positivity⟩ α_nn G_fun :=
    holderWith_of_dist_le fun p q ↦ by
      let dx := ‖(p : TauCeti.ParabolicSpaceTime (Euc N)).space -
        (q : TauCeti.ParabolicSpaceTime (Euc N)).space‖
      let dt := |(p : TauCeti.ParabolicSpaceTime (Euc N)).time -
        (q : TauCeti.ParabolicSpaceTime (Euc N)).time|
      have hd_eq : dist p q = dx + √dt := by
        rw [Subtype.dist_eq, TauCeti.ParabolicSpaceTime.dist_eq, dist_eq_norm]
      have h1 := hg_hol _ (hG_dom p).1 _ (hG_dom q).1 _ (hG_dom p).2 _ (hG_dom q).2
      have hrad : ‖TauCeti.radialRetraction R₂ (p : TauCeti.ParabolicSpaceTime (Euc N)).space -
          TauCeti.radialRetraction R₂ (q : TauCeti.ParabolicSpaceTime (Euc N)).space‖ ≤
          2 * dx := by
        simpa [dx, dist_eq_norm, NNReal.coe_ofNat] using
          (TauCeti.lipschitzWith_radialRetraction (E := Euc N) hR₂.1.le).dist_le_mul
            (p : TauCeti.ParabolicSpaceTime (Euc N)).space
            (q : TauCeti.ParabolicSpaceTime (Euc N)).space
      have hts : |((p : TauCeti.ParabolicSpaceTime (Euc N)).time + (1 - ε₂)) -
          ((q : TauCeti.ParabolicSpaceTime (Euc N)).time + (1 - ε₂))| = dt := by dsimp [dt]; ring_nf
      have hle1 : dx ^ α ≤ dist p q ^ α :=
        Real.rpow_le_rpow (norm_nonneg _) (by rw [hd_eq]; linarith [Real.sqrt_nonneg dt]) hα.1.le
      have hle2 : dt ^ (α / 2) ≤ dist p q ^ α := by
        have hsq : (√dt) ^ α = dt ^ (α / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
        rw [← hsq]; exact Real.rpow_le_rpow (Real.sqrt_nonneg _)
          (by rw [hd_eq]; linarith [norm_nonneg ((p : TauCeti.ParabolicSpaceTime (Euc N)).space -
            (q : TauCeti.ParabolicSpaceTime (Euc N)).space)]) hα.1.le
      rw [Real.dist_eq]; change |G_fun p - G_fun q| ≤ (4 * C_H) * dist p q ^ α
      have hb0 : |G_fun p - G_fun q| ≤ C_H * (‖TauCeti.radialRetraction R₂
            (p : TauCeti.ParabolicSpaceTime (Euc N)).space - TauCeti.radialRetraction R₂
            (q : TauCeti.ParabolicSpaceTime (Euc N)).space‖ ^ α + dt ^ (α / 2)) := by
        simpa only [G_fun, hts] using h1
      have hrad_r : ‖TauCeti.radialRetraction R₂ (p : TauCeti.ParabolicSpaceTime (Euc N)).space -
          TauCeti.radialRetraction R₂ (q : TauCeti.ParabolicSpaceTime (Euc N)).space‖ ^ α ≤
          2 * dx ^ α := by
        have h2a : (2 : ℝ) ^ α ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα.2.le
        calc ‖TauCeti.radialRetraction R₂ (p : TauCeti.ParabolicSpaceTime (Euc N)).space -
              TauCeti.radialRetraction R₂ (q : TauCeti.ParabolicSpaceTime (Euc N)).space‖ ^ α
            ≤ (2 * dx) ^ α := Real.rpow_le_rpow (norm_nonneg _) hrad hα.1.le
          _ = (2 : ℝ) ^ α * dx ^ α := Real.mul_rpow (by norm_num) (norm_nonneg _)
          _ ≤ 2 * dx ^ α := mul_le_mul_of_nonneg_right h2a (by positivity)
      have hb1 : |G_fun p - G_fun q| ≤ 2 * C_H * (dx ^ α + dt ^ (α / 2)) :=
        hb0.trans ((mul_le_mul_of_nonneg_left (add_le_add hrad_r
          (le_mul_of_one_le_left (by positivity : 0 ≤ dt ^ (α / 2)) (by norm_num : (1 : ℝ) ≤ 2)))
          hCH).trans_eq (by ring))
      exact hb1.trans ((mul_le_mul_of_nonneg_left
        (show dx ^ α + dt ^ (α / 2) ≤ 2 * dist p q ^ α by linarith [hle1, hle2])
        (by positivity : 0 ≤ 2 * C_H)).trans_eq (by ring))
  let G_bcf : Slab →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup G_fun
    (hG_hol.continuous hα₀) B_g fun p ↦
      Real.norm_eq_abs _ ▸ hg_bdd _ (hG_dom p).1 _ (hG_dom p).2
  let G_H : TauCeti.HolderSpace α_nn Slab ℝ := TauCeti.HolderSpace.ofBoundedContinuousFunction G_bcf
    (by rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]; exact hG_hol.memHolder)
  have hGH_norm : ‖G_H‖ ≤ B_g + 4 * C_H := by
    rw [TauCeti.HolderSpace.norm_def]; dsimp only [G_H]
    rw [TauCeti.HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    have hB := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hG_hol.continuous hα₀) hBg
      fun p ↦ Real.norm_eq_abs _ ▸ hg_bdd _ (hG_dom p).1 _ (hG_dom p).2
    have hH : (nnHolderNorm α_nn (G_bcf : Slab → ℝ) : ℝ) ≤ 4 * C_H := by
      dsimp only [G_bcf]; rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      exact_mod_cast hG_hol.nnholderNorm_le
    linarith
  let W : TauCeti.ParabolicC2HolderSpace α_nn (Euc N) ℝ hT := L_duh G_H
  have hW_norm : ‖W‖ ≤ M_W := by
    convert (ContinuousLinearMap.le_opNorm L_duh G_H).trans
      (mul_le_mul_of_nonneg_left hGH_norm (norm_nonneg L_duh))
  obtain ⟨hw_reg_univ, hw_bdd_all, hw_derivs⟩ := c2Holder_slice_props hT W
  let w := timeExtension hT.le (valueL W)
  refine ⟨w, hw_reg_univ, fun x s ↦ (hw_bdd_all x s).trans hW_norm,
    fun x hx s hs ↦ ?_, fun x s hs ↦ ?_, fun x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  · let s_sub : Icc (0 : ℝ) T_nn := ⟨s, hs.1.le, hs.2.le⟩
    let p := slabMk x s_sub
    rw [(hw_derivs x s hs).2.2, show (fun y ↦ w y s) = fun y ↦ W (slabMk y s_sub) from
      funext fun y ↦ by
        simpa only [w, s_sub, valueL_apply] using timeExtension_of_mem hT.le (valueL W) y s_sub]
    dsimp only [W, L_duh]
    rw [TauCeti.timeDerivL_heatDuhamelPotentialL_eq_laplacian_add G_H p]
    have hsp : (p : TauCeti.ParabolicSpaceTime (Euc N)).space = x := space_slabMk x s_sub
    have htm : slabTime p = s_sub := slabTime_slabMk x s_sub
    have hG_p : G_H p = g x (s + (1 - ε₂)) := by
      dsimp only [G_H]; rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]
      have hcoe := congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup G_fun
        (hG_hol.continuous hα₀) B_g fun q ↦
          Real.norm_eq_abs _ ▸ hg_bdd _ (hG_dom q).1 _ (hG_dom q).2) p
      dsimp only [G_bcf] at *; rw [hcoe]; dsimp only [G_fun, p, s_sub]
      rw [space_slabMk, time_slabMk,
        TauCeti.radialRetraction_of_norm_le (mem_ball_zero_iff.1 hx).le]
    rw [htm, hsp, hG_p, add_sub_cancel_left]
  · exact (c2Holder_lip_of_norm_le hα₀ hα₁ hT hMW_nn W hW_norm
      (Metric.mem_ball_self zero_lt_one) (Metric.mem_ball_self zero_lt_one) hs hs).1 x s hs
  · exact (c2Holder_lip_of_norm_le hα₀ hα₁ hT hMW_nn W hW_norm hx₁ hx₂ hs₁ hs₂).2

/-- **Interior inhomogeneous heat `C^{2+α, 1+α/2}` estimate**. -/
theorem inhomogeneous_heat_interior_c2alpha_bounds {N : ℕ} {α R ε₁ ε₂ M B_g C_H : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂)
    (hM : 0 ≤ M) (hBg : 0 ≤ B_g) (hCH : 0 ≤ C_H) :
    ∃ C_int ≥ 0, ∀ {u g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
      IsParabolicC21On (Metric.ball 0 1) (Set.Icc (1 - ε₂) (1 + ε₂)) u →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∀ t ∈ Set.Icc (1 - ε₂) (1 + ε₂),
          deriv (u x) t - Δ (fun y ↦ u y t) x = g x t) →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∀ t ∈ Set.Icc (1 - ε₂) (1 + ε₂), |u x t| ≤ M) →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∀ t ∈ Set.Icc (1 - ε₂) (1 + ε₂), |g x t| ≤ B_g) →
      (∀ x₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∀ x₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∀ t₁ ∈ Set.Icc (1 - ε₂) (1 + ε₂), ∀ t₂ ∈ Set.Icc (1 - ε₂) (1 + ε₂),
          |g x₁ t₁ - g x₂ t₂| ≤ C_H * (‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2))) →
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
          ‖fderiv ℝ (fun y ↦ u y t) x‖ ≤ C_int ∧
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x‖ ≤ C_int ∧
          |deriv (u x) t| ≤ C_int) ∧
      (∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        ∀ t₁ ∈ Set.Icc (1 - ε₁) (1 + ε₁), ∀ t₂ ∈ Set.Icc (1 - ε₁) (1 + ε₁),
          ‖fderiv ℝ (fun y ↦ u y t₁) x₁ - fderiv ℝ (fun y ↦ u y t₂) x₂‖ ≤
            C_int * (‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2)) ∧
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y t₁)) x₁ -
              fderiv ℝ (fderiv ℝ (fun y ↦ u y t₂)) x₂‖ ≤
            C_int * (‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2)) ∧
          |deriv (u x₁) t₁ - deriv (u x₂) t₂| ≤
            C_int * (‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2))) := by
  have hε₂_pos : 0 < ε₂ := hε₁.trans hε₁₂
  let R₂ : ℝ := (1 + R) / 2
  have hRR₂ : R < R₂ := by dsimp [R₂]; linarith [hR.2]
  have hR₂_lt1 : R₂ < 1 := by dsimp [R₂]; linarith [hR.2]
  have hR₂_mem : R₂ ∈ Ioo (0 : ℝ) 1 := ⟨hR.1.trans hRR₂, hR₂_lt1⟩
  obtain ⟨C_cal, hC_cal_pos, h_cal⟩ := caloric_interior_c21_lipschitz_bounds (N := N)
    hR.1 hRR₂ (sub_pos.2 hε₁₂) (by linarith : ε₂ - ε₁ ≤ ε₂ + ε₁) (by linarith : ε₂ + ε₁ < 2 * ε₂)
  obtain ⟨M_W, hMW_nn, h_duh⟩ := exists_slab_duhamel_solution (N := N) hα hR₂_mem hε₂_pos hBg hCH
  let M_h : ℝ := M + M_W; have hMh_nn : 0 ≤ M_h := add_nonneg hM hMW_nn
  let D_t : ℝ := max 1 (2 * ε₁)
  let K_cal_h : ℝ := C_cal * M_h * max (2 ^ (1 - α)) (D_t ^ (1 - α / 2))
  let K_W_h : ℝ := M_W * (2 ^ α + 2 ^ (1 - α) + (2 * ε₂) ^ ((1 : ℝ) / 2))
  let C_int : ℝ := (C_cal * M_h + M_W) + (K_cal_h + K_W_h)
  refine ⟨C_int, by dsimp [C_int, K_cal_h, K_W_h]; positivity,
    fun {u g} hu_reg hpde hu_bdd hg_bdd hg_hol ↦ ?_⟩
  obtain ⟨w, hw_reg_univ, hw_bdd, hw_pde, hw_pt, hw_hol⟩ := h_duh hg_bdd hg_hol
  let h (x : Euc N) (s : ℝ) : ℝ := u x (s + (1 - ε₂)) - w x s
  have hu_sh : IsParabolicC21On (ball 0 R₂) (Ioo 0 (2 * ε₂)) (fun x s ↦ u x (s + (1 - ε₂))) :=
    (hu_reg.mono (ball_subset_ball hR₂_lt1.le) Subset.rfl).timeShift fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hh_reg : IsParabolicC21On (ball 0 R₂) (Ioo 0 (2 * ε₂)) h :=
    hu_sh.sub (hw_reg_univ.mono (subset_univ _) Subset.rfl)
  have hh_bdd (x) (hx : x ∈ ball 0 R₂) (s) (hs : s ∈ Ioo (0 : ℝ) (2 * ε₂)) : |h x s| ≤ M_h :=
    (abs_sub _ _).trans (add_le_add (hu_bdd x (ball_subset_ball hR₂_lt1.le hx) _
      ⟨by linarith [hs.1], by linarith [hs.2]⟩) (hw_bdd x s))
  have hh_pde (x) (hx : x ∈ ball 0 R₂) (s) (hs : s ∈ Ioo (0 : ℝ) (2 * ε₂)) :
      deriv (h x) s - Δ (fun y ↦ h y s) x = 0 := by
    have hs_Icc : s + (1 - ε₂) ∈ Icc (1 - ε₂) (1 + ε₂) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hx1 : x ∈ ball (0 : Euc N) 1 := ball_subset_ball hR₂_lt1.le hx
    have hdt : deriv (h x) s = deriv (u x) (s + (1 - ε₂)) - deriv (w x) s := by
      dsimp only [h]; rw [deriv_fun_sub (hu_sh.differentiableAt_time hx hs)
        (hw_reg_univ.differentiableAt_time (mem_univ x) hs), deriv_comp_add_const (u x) (1 - ε₂) s]
    have hΔ : Δ (fun y ↦ h y s) x = Δ (fun y ↦ u y (s + (1 - ε₂))) x - Δ (fun y ↦ w y s) x := by
      change Δ ((fun y ↦ u y (s + (1 - ε₂))) - fun y ↦ w y s) x = _
      exact (hu_reg.contDiffAt hx1 hs_Icc).laplacian_sub (hw_reg_univ.contDiffAt (mem_univ x) hs)
    rw [hdt, hΔ, sub_sub_sub_comm, hpde x hx1 _ hs_Icc, hw_pde x hx s hs, sub_self]
  obtain ⟨hh_pt, hh_lip⟩ := h_cal hMh_nn hh_reg hh_bdd hh_pde
  have h_dec (x) (hx : x ∈ closedBall (0 : Euc N) R) (t) (ht : t ∈ Icc (1 - ε₁) (1 + ε₁)) :
      let s := t - (1 - ε₂)
      s ∈ Icc (ε₂ - ε₁) (ε₂ + ε₁) ∧ s ∈ Ioo (0 : ℝ) (2 * ε₂) ∧
      fderiv ℝ (fun y ↦ u y t) x = fderiv ℝ (fun y ↦ h y s) x + fderiv ℝ (fun y ↦ w y s) x ∧
      fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x =
        fderiv ℝ (fderiv ℝ (fun y ↦ h y s)) x + fderiv ℝ (fderiv ℝ (fun y ↦ w y s)) x ∧
      deriv (u x) t = deriv (h x) s + deriv (w x) s := by
    let s := t - (1 - ε₂)
    have hs_Icc : s ∈ Icc (ε₂ - ε₁) (ε₂ + ε₁) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hs_Ioo : s ∈ Ioo (0 : ℝ) (2 * ε₂) := ⟨by linarith [hs_Icc.1], by linarith [hs_Icc.2]⟩
    have hx_R₂ : x ∈ ball (0 : Euc N) R₂ := closedBall_subset_ball hRR₂ hx
    have hts : s + (1 - ε₂) = t := sub_add_cancel t (1 - ε₂)
    have hu_eq (y) : u y t = h y s + w y s := by dsimp [h]; rw [hts, sub_add_cancel]
    have hf1_s (y) (hy : y ∈ ball 0 R₂) :
        fderiv ℝ (fun z ↦ u z t) y = fderiv ℝ (fun z ↦ h z s) y + fderiv ℝ (fun z ↦ w z s) y := by
      rw [funext hu_eq]; exact fderiv_fun_add
        ((hh_reg.contDiffAt hy hs_Ioo).differentiableAt (by norm_num))
        ((hw_reg_univ.contDiffAt (mem_univ y) hs_Ioo).differentiableAt (by norm_num))
    have hf1_ev : (fun y ↦ fderiv ℝ (fun z ↦ u z t) y) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (fun z ↦ h z s) y + fderiv ℝ (fun z ↦ w z s) y :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx_R₂) hf1_s
    have hf2_s : fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x =
        fderiv ℝ (fderiv ℝ (fun z ↦ h z s)) x + fderiv ℝ (fderiv ℝ (fun z ↦ w z s)) x := by
      rw [hf1_ev.fderiv_eq]
      exact fderiv_fun_add (((hh_reg.contDiffAt hx_R₂ hs_Ioo).fderiv_right
        (m := 1) (by norm_num)).differentiableAt (by norm_num))
        (((hw_reg_univ.contDiffAt (mem_univ x) hs_Ioo).fderiv_right
          (m := 1) (by norm_num)).differentiableAt (by norm_num))
    have hdt_s : deriv (u x) t = deriv (h x) s + deriv (w x) s := by
      have h_add := deriv_fun_add (hh_reg.differentiableAt_time hx_R₂ hs_Ioo)
        (hw_reg_univ.differentiableAt_time (mem_univ x) hs_Ioo)
      have hhw : (fun r ↦ h x r + w x r) = fun r ↦ u x (r + (1 - ε₂)) :=
        funext fun r ↦ by dsimp [h]; ring
      rw [hhw, deriv_comp_add_const (u x) (1 - ε₂) s, hts] at h_add
      exact h_add
    exact ⟨hs_Icc, hs_Ioo, hf1_s x hx_R₂, hf2_s, hdt_s⟩
  refine ⟨fun x hx t ht ↦ ?_, fun x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · obtain ⟨hs_Icc, hs_Ioo, hf1_u, hf2_u, hdt_u⟩ := h_dec x hx t ht
    obtain ⟨hb_h1, hb_h2, hb_ht⟩ := hh_pt x hx _ hs_Icc
    obtain ⟨hb_w1, hb_w2, hb_wt⟩ := hw_pt x _ hs_Ioo
    have hle_C : C_cal * M_h + M_W ≤ C_int := by
      dsimp [C_int]; linarith [show 0 ≤ K_cal_h + K_W_h by dsimp [K_cal_h, K_W_h]; positivity]
    rw [hf1_u, hf2_u, hdt_u]
    exact ⟨((norm_add_le _ _).trans (add_le_add hb_h1 hb_w1)).trans hle_C,
      ((norm_add_le (fderiv ℝ (fderiv ℝ fun y ↦ h y _) x) _).trans
        (add_le_add hb_h2 hb_w2)).trans hle_C,
      ((abs_add_le _ _).trans (add_le_add hb_ht hb_wt)).trans hle_C⟩
  · obtain ⟨hs₁_Icc, hs₁_Ioo, hf1_1, hf2_1, hdt_1⟩ := h_dec x₁ hx₁ t₁ ht₁
    obtain ⟨hs₂_Icc, hs₂_Ioo, hf1_2, hf2_2, hdt_2⟩ := h_dec x₂ hx₂ t₂ ht₂
    obtain ⟨hl_h1, hl_h2, hl_ht⟩ := hh_lip x₁ hx₁ x₂ hx₂ _ hs₁_Icc _ hs₂_Icc
    obtain ⟨hl_w1, hl_w2, hl_wt⟩ := hw_hol x₁ (closedBall_subset_ball hR.2 hx₁)
      x₂ (closedBall_subset_ball hR.2 hx₂) _ hs₁_Ioo _ hs₂_Ioo
    let s₁ := t₁ - (1 - ε₂); let s₂ := t₂ - (1 - ε₂)
    have hs_diff : s₁ - s₂ = t₁ - t₂ := by dsimp [s₁, s₂]; ring
    set Δ_par := ‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2)
    have hΔ_nn : 0 ≤ Δ_par := by positivity
    have hx_le2 : ‖x₁ - x₂‖ ≤ 2 := by
      have h1 := (mem_closedBall_zero_iff.1 hx₁).trans hR.2.le
      have h2 := (mem_closedBall_zero_iff.1 hx₂).trans hR.2.le
      linarith [norm_sub_le x₁ x₂]
    have ht_leD : |t₁ - t₂| ≤ D_t :=
      (abs_le.2 ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩).trans (le_max_right _ _)
    have hcal_mult : C_cal * M_h * (‖x₁ - x₂‖ + |s₁ - s₂|) ≤ K_cal_h * Δ_par := by
      have h_lin : ‖x₁ - x₂‖ + |s₁ - s₂| ≤ max (2 ^ (1 - α)) (D_t ^ (1 - α / 2)) * Δ_par := by
        rw [hs_diff]
        have hx_r := le_rpow_sub_mul_rpow (norm_nonneg _) hx_le2 hα
        have ht_r := le_rpow_sub_mul_rpow (γ := α / 2) (abs_nonneg _) ht_leD
          ⟨by linarith [hα.1], by linarith [hα.2]⟩
        have h1_le : ‖x₁ - x₂‖ ≤ max (2 ^ (1 - α)) (D_t ^ (1 - α / 2)) * ‖x₁ - x₂‖ ^ α :=
          hx_r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have h2_le : |t₁ - t₂| ≤ max (2 ^ (1 - α)) (D_t ^ (1 - α / 2)) * |t₁ - t₂| ^ (α / 2) :=
          ht_r.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        dsimp only [Δ_par]; linarith
      dsimp only [K_cal_h]; rw [mul_assoc (C_cal * M_h)]
      exact mul_le_mul_of_nonneg_left h_lin (by positivity)
    have hs_eq_w : ‖x₁ - x₂‖ ^ α + |s₁ - s₂| ^ (α / 2) = Δ_par := by
      dsimp only [Δ_par]; rw [hs_diff]
    rw [hs_eq_w] at hl_w1 hl_w2 hl_wt
    have h_sum_C : (K_cal_h + K_W_h) * Δ_par ≤ C_int * Δ_par := mul_le_mul_of_nonneg_right
      (by dsimp [C_int]; linarith [show 0 ≤ C_cal * M_h + M_W by positivity]) hΔ_nn
    refine ⟨?_, ?_, ?_⟩
    · rw [hf1_1, hf1_2, add_sub_add_comm]
      exact ((norm_add_le _ _).trans (add_le_add (hl_h1.trans hcal_mult) hl_w1)).trans
        ((add_mul K_cal_h K_W_h Δ_par).symm ▸ h_sum_C)
    · rw [hf2_1, hf2_2, add_sub_add_comm]
      exact ((norm_add_le (fderiv ℝ (fderiv ℝ fun y ↦ h y s₁) x₁ -
          fderiv ℝ (fderiv ℝ fun y ↦ h y s₂) x₂) _).trans
        (add_le_add (hl_h2.trans hcal_mult) hl_w2)).trans
        ((add_mul K_cal_h K_W_h Δ_par).symm ▸ h_sum_C)
    · rw [hdt_1, hdt_2, add_sub_add_comm]
      exact ((abs_add_le _ _).trans (add_le_add (hl_ht.trans hcal_mult) hl_wt)).trans
        ((add_mul K_cal_h K_W_h Δ_par).symm ▸ h_sum_C)

end InhomogeneousHeat

end Papers.arxiv_2409_05366
end
