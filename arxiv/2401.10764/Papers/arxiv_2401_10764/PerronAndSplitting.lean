module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing, Hyers--Ulam stability and hyperbolicity for nonautonomous linear delay
   differential equations", arXiv:2401.10764, https://arxiv.org/abs/2401.10764, DOI:
   https://doi.org/10.1142/s0219199724500123. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10764.Defs
public import PaperLib.Analysis.Fredholm.CovariantSequence
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Perron Property and Phase-Space Splitting (`arXiv:2401.10764`, Section 3)

This module formalizes Claims `LEM1` through `splitting` in Section 3 of Backes, Dragičević, and
Pituk (`arXiv:2401.10764`), establishing the time-dependent topological direct-sum splitting
$C([-r, 0], E) = \mathcal{S}(t) \oplus \mathcal{U}(t)$ and the bounded splitting projection
`dichotomyProj` together with its invariance and kernel-invertibility properties.

All proofs rely strictly on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open BoundedContinuousFunction Filter MeasureTheory Set Topology

namespace Papers.arxiv_2401_10764

section BoundedExtension

variable {E : Type*} [NormedAddCommGroup E]

/-- Continuous extension of a bounded continuous function on $[a, \infty)$ to $\mathbb{R}$,
constant on $(-\infty, a]$. -/
def extendIci (a : ℝ) (f : Set.Ici a →ᵇ E) (t : ℝ) : E :=
  f ⟨max a t, le_max_left a t⟩

lemma extendIci_def (a : ℝ) (f : Set.Ici a →ᵇ E) (t : ℝ) :
    extendIci a f t = f ⟨max a t, le_max_left a t⟩ := by
  unfold extendIci
  rfl

@[simp]
lemma extendIci_apply (a : ℝ) (f : Set.Ici a →ᵇ E) (t : ℝ) :
    extendIci a f t = f ⟨max a t, le_max_left a t⟩ := by
  rw [extendIci_def]

lemma extendIci_apply_of_le (a : ℝ) (f : Set.Ici a →ᵇ E) {t : ℝ} (ht : a ≤ t) :
    extendIci a f t = f ⟨t, ht⟩ := by
  simp [max_eq_right ht]

lemma continuous_extendIci (a : ℝ) (f : Set.Ici a →ᵇ E) : Continuous (extendIci a f) := by
  have hfun : extendIci a f = fun t : ℝ ↦ f ⟨max a t, le_max_left a t⟩ := by
    ext t; exact extendIci_def a f t
  rw [hfun]
  exact f.continuous.comp
    (Continuous.subtype_mk (continuous_const.max continuous_id) fun t ↦ le_max_left a t)

lemma norm_extendIci_le (a : ℝ) (f : Set.Ici a →ᵇ E) (t : ℝ) :
    ‖extendIci a f t‖ ≤ ‖f‖ := by
  rw [extendIci_def]
  exact f.norm_coe_le_norm ⟨max a t, le_max_left a t⟩

lemma historySlice_extendIci {r a t : ℝ} (hat : a ≤ t - r) (f : Set.Ici a →ᵇ E)
    [NormedSpace ℝ E] :
    ODE.historySlice r (extendIci a f) t = ODE.historySliceBCF r a t hat f := by
  ext θ
  rw [ODE.historySlice_apply (continuous_extendIci a f).continuousOn, ODE.historySliceBCF_apply]
  exact extendIci_apply_of_le a f (le_trans hat (by linarith [θ.2.1]))

private lemma extendIci_zero (a : ℝ) : extendIci a (0 : Set.Ici a →ᵇ E) = 0 := by ext t; simp
private lemma extendIci_add (a : ℝ) (f g : Set.Ici a →ᵇ E) :
    extendIci a (f + g) = extendIci a f + extendIci a g := by ext t; simp
private lemma extendIci_sub (a : ℝ) (f g : Set.Ici a →ᵇ E) :
    extendIci a (f - g) = extendIci a f - extendIci a g := by ext t; simp
private lemma extendIci_smul [NormedSpace ℝ E] (a : ℝ) (c : ℝ) (f : Set.Ici a →ᵇ E) :
    extendIci a (c • f) = c • extendIci a f := by ext t; simp

private lemma norm_eval_le_sup_historySlice {r s t : ℝ} (hr : 0 ≤ r) {x : ℝ → E}
    (hx : ContinuousOn x (Set.Ici (s - r))) (ht : s - r ≤ t) :
    ‖x t‖ ≤ ‖ODE.historySlice r x (max s t)‖ := by
  let u : ℝ := max s t
  have hmem : t ∈ Set.Icc (u - r) u := by
    refine ⟨?_, le_max_right s t⟩
    rcases le_total t s with hts | hst
    · dsimp [u]; rw [max_eq_left hts]; exact ht
    · dsimp [u]; rw [max_eq_right hst]; linarith
  have hcont : ContinuousOn x (Set.Icc (u - r) u) :=
    hx.mono (Set.Icc_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by linarith [le_max_left s t])))
  exact ODE.norm_mem_Icc_le_norm_historySlice hcont hmem

end BoundedExtension

section HalfLineAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma bdd_normboundL_Icc {r s b : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici s)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Set.Icc s b, ‖L τ‖ ≤ M := by
  have hcomp : IsCompact ((fun τ ↦ ‖L τ‖) '' Set.Icc s b) :=
    isCompact_Icc.image_of_continuousOn (hL.mono Set.Icc_subset_Ici_self).norm
  obtain ⟨M₀, hM₀⟩ := hcomp.bddAbove
  exact ⟨max M₀ 0, le_max_right _ _, fun τ hτ ↦ (hM₀ ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)⟩

private lemma historySlice_eq_delayEvolOp_of_eq_zero_on [CompleteSpace E] {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici 0)) {z x : ℝ → E} (hz_cont : ContinuousOn z (Set.Ici 0))
    (hx : ODE.IsNonhomDelaySolOn r L z 0 x) (hz_zero : ∀ τ ∈ Set.Icc 0 t, z τ = 0) :
    ODE.historySlice r x t = ODE.delayEvolOp r L t 0 (ODE.historySlice r x 0) := by
  let φ := ODE.historySlice r x 0
  let w := ODE.homDelaySol r L 0 φ
  obtain ⟨hw_sol, hw_init⟩ := ODE.homDelaySol_spec hr hL φ
  obtain ⟨M, hM0, hLM⟩ := bdd_normboundL_Icc (b := t) hL
  have hbound := ODE.norm_sub_historySlice_le_of_isNonhomDelaySolOn hr ht hL hz_cont
    continuous_zero.continuousOn hx hw_sol hM0 hLM t ⟨ht, le_rfl⟩
  have hint_zero : ∫ τ in (0 : ℝ)..t, ‖z τ - (0 : ℝ → E) τ‖ = 0 := by
    have hcongr : EqOn (fun τ ↦ ‖z τ - (0 : ℝ → E) τ‖) (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 t) := by
      intro τ hτ; rw [Set.uIcc_of_le ht] at hτ; simp [hz_zero τ hτ]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [hw_init, sub_self, norm_zero, hint_zero, add_zero, zero_mul] at hbound
  have heq : ODE.historySlice r x t = ODE.historySlice r w t :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _)))
  rw [heq, ODE.delayEvolOp_apply hr ht hL φ]

private lemma isNonhomDelaySolOn_tendsto_of_bcf [CompleteSpace E] {r s a : ℝ} (hr : 0 ≤ r)
    (ha : a ≤ s - r) {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici s)) {z_seq : ℕ → Set.Ici s →ᵇ E} {z : Set.Ici s →ᵇ E}
    {x_seq : ℕ → Set.Ici a →ᵇ E} {x : Set.Ici a →ᵇ E}
    (hz_lim : Tendsto z_seq atTop (𝓝 z)) (hx_lim : Tendsto x_seq atTop (𝓝 x))
    (hsol : ∀ n, ODE.IsNonhomDelaySolOn r L (extendIci s (z_seq n)) s (extendIci a (x_seq n))) :
    ODE.IsNonhomDelaySolOn r L (extendIci s z) s (extendIci a x) := by
  let Φ₀ : (Set.Ici a →ᵇ E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E) := ODE.historySliceBCF r a s ha
  let w := ODE.nonhomDelaySol r L (extendIci s z) s (Φ₀ x)
  have hz_cont : ContinuousOn (extendIci s z) (Set.Ici s) :=
    (continuous_extendIci s z).continuousOn
  obtain ⟨hw_sol, hw_init⟩ := ODE.nonhomDelaySol_spec hr hL hz_cont (Φ₀ x)
  have hΦ_lim : Tendsto (fun n ↦ Φ₀ (x_seq n)) atTop (𝓝 (Φ₀ x)) :=
    (Φ₀.continuous.tendsto x).comp hx_lim
  have heqOn : EqOn (extendIci a x) w (Set.Ici (s - r)) := by
    intro t ht
    have hat : a ≤ t := ha.trans ht
    let b : ℝ := max s t
    have hsb : s ≤ b := le_max_left s t
    obtain ⟨M, hM0, hLM⟩ := bdd_normboundL_Icc (b := b) hL
    have heval_x : Tendsto (fun n ↦ extendIci a (x_seq n) t) atTop (𝓝 (extendIci a x t)) := by
      simp only [extendIci_apply_of_le a _ hat]
      exact ((BoundedContinuousFunction.evalCLM ℝ ⟨t, hat⟩).continuous.tendsto x).comp hx_lim
    have heval_w : Tendsto (fun n ↦ extendIci a (x_seq n) t) atTop (𝓝 (w t)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let C_exp := (1 + (b - s)) * Real.exp (M * (b - s))
      have hC_pos : 0 < C_exp := by positivity
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hΦ_lim (ε / C_exp) (div_pos hε hC_pos)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hz_lim (ε / C_exp) (div_pos hε hC_pos)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hzn_cont : ContinuousOn (extendIci s (z_seq n)) (Set.Ici s) :=
        (continuous_extendIci s (z_seq n)).continuousOn
      have hgron := ODE.norm_sub_historySlice_le_of_isNonhomDelaySolOn hr hsb hL hzn_cont
        hz_cont (hsol n) hw_sol hM0 hLM b ⟨hsb, le_rfl⟩
      have hint_z : ∫ τ in s..b, ‖extendIci s (z_seq n) τ - extendIci s z τ‖ ≤
          (b - s) * ‖z_seq n - z‖ := by
        have hint_fun : IntervalIntegrable
            (fun τ ↦ ‖extendIci s (z_seq n) τ - extendIci s z τ‖) volume s b :=
          (Set.uIcc_of_le hsb ▸ (hzn_cont.sub hz_cont).norm.mono
            Set.Icc_subset_Ici_self).intervalIntegrable
        simpa only [intervalIntegral.integral_const, smul_eq_mul] using
          intervalIntegral.integral_mono_on hsb hint_fun intervalIntegrable_const fun τ hτ ↦ by
            rw [extendIci_apply_of_le s (z_seq n) hτ.1, extendIci_apply_of_le s z hτ.1]
            exact (z_seq n - z).norm_coe_le_norm ⟨τ, hτ.1⟩
      have hΦ_dist : ‖ODE.historySlice r (extendIci a (x_seq n)) s -
          ODE.historySlice r w s‖ < ε / C_exp := by
        rw [historySlice_extendIci ha (x_seq n), hw_init, ← dist_eq_norm]
        exact hN₁ n (le_trans (le_max_left _ _) hn)
      have hz_dist : ‖z_seq n - z‖ < ε / C_exp := by
        rw [← dist_eq_norm]; exact hN₂ n (le_trans (le_max_right _ _) hn)
      have hpt := norm_eval_le_sup_historySlice hr
        ((continuous_extendIci a (x_seq n)).continuousOn.sub hw_sol.1) ht
      rw [ODE.historySlice_sub (continuous_extendIci a (x_seq n)).continuousOn
        (hw_sol.1.mono (Set.Icc_subset_Ici_self.trans
          (Set.Ici_subset_Ici.mpr (by linarith [hsb]))))] at hpt
      rw [dist_eq_norm]
      calc ‖extendIci a (x_seq n) t - w t‖
          ≤ ‖ODE.historySlice r (extendIci a (x_seq n)) b - ODE.historySlice r w b‖ := hpt
        _ ≤ (‖ODE.historySlice r (extendIci a (x_seq n)) s - ODE.historySlice r w s‖ +
              ∫ τ in s..b, ‖extendIci s (z_seq n) τ - extendIci s z τ‖) *
              Real.exp (M * (b - s)) := hgron
        _ ≤ (‖ODE.historySlice r (extendIci a (x_seq n)) s - ODE.historySlice r w s‖ +
              (b - s) * ‖z_seq n - z‖) * Real.exp (M * (b - s)) := by gcongr
        _ < (ε / C_exp + (b - s) * (ε / C_exp)) * Real.exp (M * (b - s)) :=
            mul_lt_mul_of_pos_right (add_lt_add_of_lt_of_le hΦ_dist
              (mul_le_mul_of_nonneg_left hz_dist.le (sub_nonneg.mpr hsb))) (Real.exp_pos _)
        _ = ε := by
            dsimp [C_exp]
            have hexp_ne : Real.exp (M * (b - s)) ≠ 0 := (Real.exp_pos _).ne'
            have hbs_ne : 1 + (b - s) ≠ 0 := by linarith
            field_simp [hexp_ne, hbs_ne]
    exact tendsto_nhds_unique heval_x heval_w
  exact hw_sol.congr_eqOn hr heqOn.symm (eqOn_refl _ _)

end HalfLineAux

section PerronAndSubcomplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Perron type property** (`Claim \ref{LEM1}`): if $x'(t) = L(t) x_t$ is shadowable on
$[0, \infty)$, then for every continuous uniformly bounded forcing $z : [0, \infty) \to E$ there
exists a solution $x$ of $x'(t) = L(t) x_t + z(t)$ on $[0, \infty)$ that is uniformly bounded on
$[-r, \infty)$. -/
theorem perronProperty_of_isShadowable {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {z : ℝ → E} (hz_cont : ContinuousOn z (Set.Ici 0))
    (hz_bdd : ∃ M : ℝ, ∀ t ≥ 0, ‖z t‖ ≤ M) :
    ∃ x : ℝ → E, ODE.IsNonhomDelaySolOn r L z 0 x ∧ ∃ K : ℝ, ∀ t ≥ -r, ‖x t‖ ≤ K := by
  rcases hz_bdd with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ, hδ, hshadow⟩ := isShadowable_iff.mp hshad 1 zero_lt_one
  let z₁ : ℝ → E := (δ / M) • z
  have hz₁_cont : ContinuousOn z₁ (Set.Ici 0) := hz_cont.const_smul (δ / M)
  let y : ℝ → E := ODE.nonhomDelaySol r L z₁ 0 0
  obtain ⟨hy_sol, _⟩ := ODE.nonhomDelaySol_spec hr hL hz₁_cont 0
  have hy_cont : ContinuousOn y (Set.Ici (-r)) := by simpa only [zero_sub] using hy_sol.1
  have hy_c1 : ContDiffOn ℝ 1 y (Set.Ici 0) :=
    isNonhomDelaySolOn_contDiffOn_one hr hL hz₁_cont hy_sol
  have hy_diff : ∀ t ≥ 0, ‖derivWithin y (Set.Ici 0) t - L t (ODE.historySlice r y t)‖ ≤ δ := by
    intro t ht
    rw [(ODE.isNonhomDelaySolOn_iff_differentiableOn.mp hy_sol).2.2 t ht, add_sub_cancel_left]
    change ‖(δ / M) • z t‖ ≤ δ
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hM_pos.le)]
    calc (δ / M) * ‖z t‖
        ≤ (δ / M) * M := mul_le_mul_of_nonneg_left ((hM₀ t ht).trans (le_max_left _ _))
          (div_nonneg hδ.le hM_pos.le)
      _ = δ := div_mul_cancel₀ δ hM_pos.ne'
  obtain ⟨xtilde, hxtilde_sol, hxtilde_bdd⟩ := hshadow y hy_cont hy_c1 hy_diff
  let x : ℝ → E := (M / δ) • (y - xtilde)
  have hz_eq : EqOn ((M / δ) • (z₁ - (0 : ℝ → E))) z (Set.Ici 0) := fun t _ ↦ by
    change (M / δ) • ((δ / M) • z t - 0) = z t
    rw [sub_zero, smul_smul, div_mul_div_cancel₀ hδ.ne', div_self hM_pos.ne', one_smul]
  refine ⟨x, ((hy_sol.sub hxtilde_sol).smul (M / δ)).congr_eqOn hr (eqOn_refl _ _) hz_eq,
    M / δ, fun t ht ↦ ?_⟩
  have hxtilde_cont : ContinuousOn xtilde (Set.Ici (-r)) := by
    simpa only [zero_sub] using hxtilde_sol.1
  have hdiff_cont : ContinuousOn (xtilde - y) (Set.Ici (0 - r)) := by
    simpa only [zero_sub] using hxtilde_cont.sub hy_cont
  have hslice_le := norm_eval_le_sup_historySlice hr hdiff_cont (by linarith : 0 - r ≤ t)
  have hyc : ContinuousOn y (Set.Icc (max 0 t - r) (max 0 t)) :=
    hy_cont.mono (Set.Icc_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by linarith [le_max_left 0 t])))
  have hxc : ContinuousOn xtilde (Set.Icc (max 0 t - r) (max 0 t)) :=
    hxtilde_cont.mono (Set.Icc_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by linarith [le_max_left 0 t])))
  rw [ODE.historySlice_sub hxc hyc] at hslice_le
  have hnorm_sub : ‖y t - xtilde t‖ ≤ 1 := by
    rw [← norm_neg, neg_sub]
    exact hslice_le.trans (hxtilde_bdd (max 0 t) (le_max_left 0 t))
  change ‖(M / δ) • (y t - xtilde t)‖ ≤ M / δ
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM_pos.le hδ.le)]
  exact mul_le_of_le_one_right (div_nonneg hM_pos.le hδ.le) hnorm_sub

/-- Forward invariance of the stable subspaces (`\eqref{eq: invariance S U}`):
$T(t, s)\mathcal{S}(s) \subseteq \mathcal{S}(t)$ for $0 \le s \le t$. -/
theorem delayEvolOp_mem_stableSubspace {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hst : s ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    {φ : C(Set.Icc (-r) (0 : ℝ), E)} (hφ : φ ∈ stableSubspace r L s) :
    ODE.delayEvolOp r L t s φ ∈ stableSubspace r L t := by
  obtain ⟨M, hM⟩ := mem_stableSubspace_iff.mp hφ
  refine mem_stableSubspace_iff.mpr ⟨M, fun τ hτ ↦ ?_⟩
  have happ := DFunLike.congr_fun (ODE.delayEvolOp_comp hr hst hτ (hL.mono
    (Set.Ici_subset_Ici.mpr hs))) φ
  rw [ContinuousLinearMap.comp_apply] at happ
  rw [happ]; exact hM τ (le_trans hst hτ)

/-- Covariance of the stable subspaces (`Claim \ref{INV}`):
$[T(t, s)]^{-1}(\mathcal{S}(t)) = \mathcal{S}(s)$ for $0 \le s \le t$. -/
theorem comap_delayEvolOp_stableSubspace {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hst : s ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0)) :
    (stableSubspace r L t).comap
        (ODE.delayEvolOp r L t s :
          C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E)) =
      stableSubspace r L s := by
  ext φ
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ delayEvolOp_mem_stableSubspace hr hs hst hL hφ⟩
  obtain ⟨M₁, hM₁⟩ := mem_stableSubspace_iff.mp ((Submodule.mem_comap).mp hφ)
  have hLs : ContinuousOn L (Set.Ici s) := hL.mono (Set.Ici_subset_Ici.mpr hs)
  have hcont : ContinuousOn (fun τ ↦ ‖ODE.delayEvolOp r L τ s φ‖) (Set.Icc s t) :=
    ((ODE.delayEvolOp_continuousOn hr hLs φ).mono Set.Icc_subset_Ici_self).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  refine mem_stableSubspace_iff.mpr ⟨max M₀ M₁, fun τ hτ ↦ ?_⟩
  rcases le_total τ t with hτt | htτ
  · exact (hM₀ ⟨τ, ⟨hτ, hτt⟩, rfl⟩).trans (le_max_left _ _)
  · have happ := DFunLike.congr_fun (ODE.delayEvolOp_comp hr hst htτ hLs) φ
    rw [ContinuousLinearMap.comp_apply] at happ
    rw [← happ]; exact (hM₁ τ htτ).trans (le_max_right _ _)

section HermiteCutoff

private noncomputable def hermiteCutoff (t τ : ℝ) : ℝ :=
  if τ ≤ t then 1
  else if τ ≤ t + 1 then 1 - (3 * (τ - t) ^ 2 - 2 * (τ - t) ^ 3)
  else 0

private noncomputable def hermiteCutoffNegDeriv (t τ : ℝ) : ℝ :=
  if t ≤ τ ∧ τ ≤ t + 1 then 6 * (τ - t) * (t + 1 - τ) else 0

private lemma hermiteCutoff_of_le (t : ℝ) {τ : ℝ} (hτ : τ ≤ t) : hermiteCutoff t τ = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hτ h

private lemma hermiteCutoff_of_ge (t : ℝ) {τ : ℝ} (hτ : t + 1 ≤ τ) : hermiteCutoff t τ = 0 := by
  rw [hermiteCutoff, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
  split_ifs with h1
  · obtain rfl := le_antisymm h1 hτ; norm_num
  · rfl

private lemma hermiteCutoff_eq_poly (t : ℝ) {τ : ℝ} (ht : t ≤ τ) (h1 : τ ≤ t + 1) :
    hermiteCutoff t τ = 1 - (3 * (τ - t) ^ 2 - 2 * (τ - t) ^ 3) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [hermiteCutoff_of_le _ le_rfl]; norm_num
  · simp [hermiteCutoff, not_le.mpr hlt, h1]

private lemma hermiteCutoffNegDeriv_of_le (t : ℝ) {τ : ℝ} (hτ : τ ≤ t) :
    hermiteCutoffNegDeriv t τ = 0 := by
  rw [hermiteCutoffNegDeriv]; split_ifs with h
  · obtain rfl := le_antisymm hτ h.1; norm_num
  · rfl

private lemma hermiteCutoffNegDeriv_of_ge (t : ℝ) {τ : ℝ} (hτ : t + 1 ≤ τ) :
    hermiteCutoffNegDeriv t τ = 0 := by
  rw [hermiteCutoffNegDeriv]; split_ifs with h
  · obtain rfl := le_antisymm h.2 hτ; norm_num
  · rfl

private lemma continuous_hermiteCutoffNegDeriv (t : ℝ) :
    Continuous (hermiteCutoffNegDeriv t) := by
  have h1 : ContinuousOn (hermiteCutoffNegDeriv t) (Set.Iic t) :=
    continuous_zero.continuousOn.congr fun τ hτ ↦ hermiteCutoffNegDeriv_of_le t hτ
  have h2 : ContinuousOn (hermiteCutoffNegDeriv t) (Set.Icc t (t + 1)) :=
    (by fun_prop : Continuous (fun τ ↦ 6 * (τ - t) * (t + 1 - τ))).continuousOn.congr
      fun τ hτ ↦ by simp [hermiteCutoffNegDeriv, hτ.1, hτ.2]
  have h3 : ContinuousOn (hermiteCutoffNegDeriv t) (Set.Ici (t + 1)) :=
    continuous_zero.continuousOn.congr fun τ hτ ↦ hermiteCutoffNegDeriv_of_ge t hτ
  have huniv : (Set.Iic t ∪ Set.Icc t (t + 1)) ∪ Set.Ici (t + 1) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun τ ↦ by
      rcases le_total τ t with h | h
      · exact Or.inl (Or.inl h)
      · rcases le_total τ (t + 1) with h1 | h1
        · exact Or.inl (Or.inr ⟨h, h1⟩)
        · exact Or.inr h1
  exact continuousOn_univ.mp (huniv ▸
    ((h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3
      (isClosed_Iic.union isClosed_Icc) isClosed_Ici))

private lemma hasDerivAt_hermitePoly (t u : ℝ) :
    HasDerivAt (fun ξ ↦ 1 - (3 * (ξ - t) ^ 2 - 2 * (ξ - t) ^ 3))
      (-(6 * (u - t) * (t + 1 - u))) u := by
  have hd1 : HasDerivAt (fun ξ ↦ ξ - t) 1 u := (hasDerivAt_id u).sub_const t
  have hd2 := ((hd1.pow 2).const_mul 3).sub ((hd1.pow 3).const_mul 2)
  convert hd2.const_sub (1 : ℝ) using 1
  norm_num; ring

private lemma hasDerivAt_hermiteCutoff (t τ : ℝ) :
    HasDerivAt (hermiteCutoff t) (-hermiteCutoffNegDeriv t τ) τ := by
  let q : ℝ → ℝ := fun ξ ↦ 1 - (3 * (ξ - t) ^ 2 - 2 * (ξ - t) ^ 3)
  let dq : ℝ → ℝ := fun ξ ↦ -(6 * (ξ - t) * (t + 1 - ξ))
  have hq : ∀ u, HasDerivAt q (dq u) u := hasDerivAt_hermitePoly t
  rcases lt_trichotomy τ t with hlt | hteq | hgt
  · rw [hermiteCutoffNegDeriv_of_le t hlt.le, neg_zero]
    exact (hasDerivAt_const τ (1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hlt) fun ξ hξ ↦ hermiteCutoff_of_le t hξ.le)
  · rw [hteq]
    have hleft : HasDerivWithinAt (hermiteCutoff t) 0 (Set.Iic t) t :=
      (hasDerivWithinAt_const t (Set.Iic t) (1 : ℝ)).congr
        (fun ξ hξ ↦ hermiteCutoff_of_le t hξ) (hermiteCutoff_of_le t le_rfl)
    have hright : HasDerivWithinAt (hermiteCutoff t) 0 (Set.Ici t) t := by
      have hmem : Set.Icc t (t + 1) ∈ 𝓝[Set.Ici t] t := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Set.Iio (t + 1), Iio_mem_nhds (by linarith), fun ξ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
      have hq0 : HasDerivWithinAt q 0 (Set.Ici t) t := by simpa [dq] using (hq t).hasDerivWithinAt
      exact hq0.congr_of_eventuallyEq
        (eventually_of_mem hmem fun ξ hξ ↦ hermiteCutoff_eq_poly t hξ.1 hξ.2)
        (hermiteCutoff_eq_poly t le_rfl (by linarith))
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa [hermiteCutoffNegDeriv_of_le t le_rfl] using hunion
  · rcases lt_trichotomy τ (t + 1) with hlt1 | hteq1 | hgt1
    · have hdq : dq τ = -hermiteCutoffNegDeriv t τ := by
        simp [dq, hermiteCutoffNegDeriv, hgt.le, hlt1.le]
      rw [← hdq]
      exact (hq τ).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hgt hlt1)
        fun ξ hξ ↦ hermiteCutoff_eq_poly t hξ.1.le hξ.2.le)
    · rw [hteq1]
      have hleft : HasDerivWithinAt (hermiteCutoff t) 0 (Set.Iic (t + 1)) (t + 1) := by
        have hmem : Set.Icc t (t + 1) ∈ 𝓝[Set.Iic (t + 1)] (t + 1) := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Set.Ioi t, Ioi_mem_nhds (by linarith), fun ξ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
        have hq0 : HasDerivWithinAt q 0 (Set.Iic (t + 1)) (t + 1) := by
          simpa [dq] using (hq (t + 1)).hasDerivWithinAt
        exact hq0.congr_of_eventuallyEq
          (eventually_of_mem hmem fun ξ hξ ↦ hermiteCutoff_eq_poly t hξ.1 hξ.2)
          (hermiteCutoff_eq_poly t (by linarith) le_rfl)
      have hright : HasDerivWithinAt (hermiteCutoff t) 0 (Set.Ici (t + 1)) (t + 1) :=
        (hasDerivWithinAt_const (t + 1) (Set.Ici (t + 1)) (0 : ℝ)).congr
          (fun ξ hξ ↦ hermiteCutoff_of_ge t hξ) (hermiteCutoff_of_ge t le_rfl)
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa [hermiteCutoffNegDeriv_of_ge t le_rfl] using hunion
    · rw [hermiteCutoffNegDeriv_of_ge t hgt1.le, neg_zero]
      exact (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hgt1) fun ξ hξ ↦ hermiteCutoff_of_ge t hξ.le)

private lemma continuous_hermiteCutoff (t : ℝ) : Continuous (hermiteCutoff t) :=
  continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_hermiteCutoff t τ).continuousAt

private lemma exists_cutoff_nonhomSol_for_splitting {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) :
    ∃ v z : ℝ → E, ContinuousOn z (Set.Ici 0) ∧ (∃ M_z : ℝ, ∀ τ ≥ 0, ‖z τ‖ ≤ M_z) ∧
      (∀ τ ≤ t, z τ = 0) ∧ ODE.IsNonhomDelaySolOn r L z t v ∧ ODE.historySlice r v t = φ ∧
      (∃ K_v : ℝ, ∀ τ ≥ t - r, ‖v τ‖ ≤ K_v) := by
  let u : ℝ → E := ODE.homDelaySol r L t φ
  have hLt : ContinuousOn L (Set.Ici t) := hL.mono (Set.Ici_subset_Ici.mpr ht.le)
  obtain ⟨hu_sol, hu_init⟩ := ODE.homDelaySol_spec hr hLt φ
  let v : ℝ → E := fun τ ↦ hermiteCutoff t τ • u τ
  let z : ℝ → E := fun τ ↦ if t ≤ τ then
    (-hermiteCutoffNegDeriv t τ) • u τ +
      hermiteCutoff t τ • L τ (ODE.historySlice r u τ) - L τ (ODE.historySlice r v τ) else 0
  have hv_cont : ContinuousOn v (Set.Ici (t - r)) :=
    (continuous_hermiteCutoff t).continuousOn.smul hu_sol.1
  have hv_slice_t : ODE.historySlice r v t = φ := by
    rw [← hu_init]; refine ODE.historySlice_congr fun τ hτ ↦ ?_
    change hermiteCutoff t τ • u τ = u τ; rw [hermiteCutoff_of_le t hτ.2, one_smul]
  have hz_at_t : z t = 0 := by
    simp only [z, le_rfl, ite_true, hermiteCutoffNegDeriv_of_le t le_rfl, neg_zero, zero_smul,
      zero_add, hermiteCutoff_of_le t le_rfl, one_smul]
    rw [hu_init, hv_slice_t, sub_self]
  have hz_le_t : ∀ τ ≤ t, z τ = 0 := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ with rfl | hlt
    · exact hz_at_t
    · simp [z, not_le.mpr hlt]
  have hz_cont_all : Continuous z := by
    have hz_Iic : ContinuousOn z (Set.Iic t) :=
      continuous_zero.continuousOn.congr fun τ hτ ↦ hz_le_t τ hτ
    have hz_Ici : ContinuousOn z (Set.Ici t) := by
      have hg1 := ((continuous_hermiteCutoffNegDeriv t).neg.continuousOn).smul
        (hu_sol.1.mono (Set.Ici_subset_Ici.mpr (by linarith)))
      have hg2 := (continuous_hermiteCutoff t).continuousOn.smul
        (hLt.clm_apply (ODE.historySlice_continuousOn hu_sol.1 le_rfl))
      have hg3 := hLt.clm_apply (ODE.historySlice_continuousOn hv_cont le_rfl)
      exact ((hg1.add hg2).sub hg3).congr fun τ hτ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hτ h
    have hunion := hz_Iic.union_of_isClosed hz_Ici isClosed_Iic isClosed_Ici
    rw [Set.Iic_union_Ici] at hunion; exact continuousOn_univ.mp hunion
  have hv_zero_large : ∀ τ ≥ t + 1, v τ = 0 := fun τ hτ ↦ by
    change hermiteCutoff t τ • u τ = 0; rw [hermiteCutoff_of_ge t hτ, zero_smul]
  have hz_zero_large : ∀ τ ≥ t + 1 + r, z τ = 0 := fun τ hτ ↦ by
    have hv_slice_zero : ODE.historySlice r v τ = 0 := by
      rw [← ODE.historySlice_zero r τ]
      exact ODE.historySlice_congr fun ξ hξ ↦ hv_zero_large ξ (by linarith [hξ.1])
    simp only [z, (by linarith : t ≤ τ), ite_true,
      hermiteCutoffNegDeriv_of_ge t (by linarith : t + 1 ≤ τ),
      hermiteCutoff_of_ge t (by linarith : t + 1 ≤ τ),
      hv_slice_zero, map_zero, sub_zero, neg_zero, zero_smul, add_zero]
  have hz_bdd : ∃ M_z : ℝ, ∀ τ ≥ 0, ‖z τ‖ ≤ M_z := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn
      hz_cont_all.continuousOn.norm : IsCompact (_ '' Set.Icc 0 (t + 1 + r))).bddAbove
    refine ⟨max M₀ 0, fun τ hτ ↦ ?_⟩
    rcases le_total τ (t + 1 + r) with hle | hge
    · exact (hM₀ ⟨τ, ⟨hτ, hle⟩, rfl⟩).trans (le_max_left _ _)
    · rw [hz_zero_large τ hge, norm_zero]; exact le_max_right _ _
  have hv_bdd : ∃ K_v : ℝ, ∀ τ ≥ t - r, ‖v τ‖ ≤ K_v := by
    obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.image_of_continuousOn
      (hv_cont.mono Set.Icc_subset_Ici_self).norm :
        IsCompact (_ '' Set.Icc (t - r) (t + 1 + r))).bddAbove
    refine ⟨max K₀ 0, fun τ hτ ↦ ?_⟩
    rcases le_total τ (t + 1 + r) with hle | hge
    · exact (hK₀ ⟨τ, ⟨hτ, hle⟩, rfl⟩).trans (le_max_left _ _)
    · rw [hv_zero_large τ (by linarith), norm_zero]; exact le_max_right _ _
  have hv_sol : ODE.IsNonhomDelaySolOn r L z t v := by
    refine ⟨hv_cont, fun τ hτ ↦ ?_⟩
    have hd_v := HasDerivWithinAt.smul (hasDerivAt_hermiteCutoff t τ).hasDerivWithinAt
      (hu_sol.hasDerivWithinAt hτ)
    have heq : hermiteCutoff t τ • L τ (ODE.historySlice r u τ) +
        (-hermiteCutoffNegDeriv t τ) • u τ = L τ (ODE.historySlice r v τ) + z τ := by
      simp only [z, hτ, ite_true]; abel
    rwa [heq] at hd_v
  exact ⟨v, z, hz_cont_all.continuousOn, hz_bdd, hz_le_t, hv_sol, hv_slice_t, hv_bdd⟩

private lemma cutoff_decomp_stable_of_nonhom {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    {φ : C(Set.Icc (-r) (0 : ℝ), E)} {v z x : ℝ → E}
    (hz_cont : ContinuousOn z (Set.Ici 0)) (hz_le : ∀ τ ≤ u, z τ = 0)
    (hv_sol : ODE.IsNonhomDelaySolOn r L z u v) (hv_slice : ODE.historySlice r v u = φ)
    {K_v K_x : ℝ} (hKv : ∀ τ ≥ u - r, ‖v τ‖ ≤ K_v) (hKx : ∀ τ ≥ -r, ‖x τ‖ ≤ K_x)
    (hx_sol : ODE.IsNonhomDelaySolOn r L z 0 x) :
    ODE.historySlice r x u = ODE.delayEvolOp r L u 0 (ODE.historySlice r x 0) ∧
      φ - ODE.historySlice r x u ∈ stableSubspace r L u := by
  have hx_evol := historySlice_eq_delayEvolOp_of_eq_zero_on hr hu hL hz_cont hx_sol
    fun τ hτ ↦ hz_le τ hτ.2
  have hdiff_sol : ODE.IsHomDelaySolOn r L u (x - v) :=
    ODE.isHomDelaySolOn_iff.mpr (by simpa using (hx_sol.mono hu).sub hv_sol)
  have hdiff_slice : ODE.historySlice r (x - v) u = ODE.historySlice r x u - φ := by
    rw [ODE.historySlice_sub
      (hx_sol.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith))))
      (hv_sol.1.mono Set.Icc_subset_Ici_self), hv_slice]
  have hdiff_stable : ODE.historySlice r x u - φ ∈ stableSubspace r L u := by
    refine mem_stableSubspace_iff.mpr ⟨max K_x 0 + max K_v 0, fun τ hτ ↦ ?_⟩
    rw [← hdiff_slice,
      ODE.delayEvolOp_apply_of_isHomDelaySolOn hr hτ (hL.mono (Set.Ici_subset_Ici.mpr hu))
        hdiff_sol]
    refine ODE.norm_historySlice_le (add_nonneg (le_max_right _ _) (le_max_right _ _))
      (hdiff_sol.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith))))
      fun ξ hξ ↦ (norm_sub_le (x ξ) (v ξ)).trans (add_le_add
        ((hKx ξ (by linarith [hξ.1])).trans (le_max_left _ _))
        ((hKv ξ (by linarith [hξ.1])).trans (le_max_left _ _)))
  exact ⟨hx_evol, by simpa only [neg_sub] using (stableSubspace r L u).neg_mem hdiff_stable⟩

end HermiteCutoff

/-- **Algebraic regularity** (`Claim \ref{ee}`, `\eqref{SPL}`): for $0 \le s \le t$,
$C([-r, 0], E) = \mathrm{ran}\, T(t, s) + \mathcal{S}(t)$. -/
theorem sup_range_delayEvolOp_stableSubspace {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hst : s ≤ t) {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici 0)) (hshad : IsShadowable r L) :
    LinearMap.range
        (ODE.delayEvolOp r L t s :
          C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E)) ⊔
      stableSubspace r L t = ⊤ := by
  have hs0 : ∀ u : ℝ, 0 ≤ u →
      LinearMap.range (ODE.delayEvolOp r L u 0 :
        C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E)) ⊔
      stableSubspace r L u = ⊤ := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [ODE.delayEvolOp_self hr hL, ContinuousLinearMap.coe_id]; simp [LinearMap.range_id]
    · rw [eq_top_iff]; intro φ _
      obtain ⟨v, z, hz_cont, hz_bdd, hz_le, hv_sol, hv_slice, K_v, hKv⟩ :=
        exists_cutoff_nonhomSol_for_splitting hr hu_pos hL φ
      obtain ⟨x, hx_sol, K_x, hKx⟩ := perronProperty_of_isShadowable hr hL hshad hz_cont hz_bdd
      obtain ⟨hx_evol, hsub_stable⟩ := cutoff_decomp_stable_of_nonhom hr hu hL hz_cont hz_le
        hv_sol hv_slice hKv hKx hx_sol
      rw [← show ODE.delayEvolOp r L u 0 (ODE.historySlice r x 0) +
          (φ - ODE.historySlice r x u) = φ by rw [← hx_evol]; abel]
      exact Submodule.add_mem_sup
        (⟨ODE.historySlice r x 0, rfl⟩ : ODE.delayEvolOp r L u 0 (ODE.historySlice r x 0) ∈
          LinearMap.range (ODE.delayEvolOp r L u 0 :
            C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E))) hsub_stable
  have hle : LinearMap.range (ODE.delayEvolOp r L t 0 :
        C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E)) ≤
      LinearMap.range (ODE.delayEvolOp r L t s :
        C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E)) := by
    rw [← ODE.delayEvolOp_comp hr hs hst hL, ContinuousLinearMap.toLinearMap_comp]
    exact LinearMap.range_comp_le_range _ _
  exact eq_top_iff.mpr ((hs0 t (le_trans hs hst)) ▸ sup_le_sup_right hle (stableSubspace r L t))

/-- **Subcompleteness of stable subspaces** (`Claim \ref{subcomplete}`): for every $s \ge 0$,
$\mathcal{S}(s)$ is the image of a Banach space under a bounded linear operator. -/
theorem isSubcomplete_stableSubspace {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0)) :
    (stableSubspace r L s).IsSubcomplete ℝ := by
  let B := Set.Ici (s - r) →ᵇ E
  let B' : Submodule ℝ B :=
    { carrier := {x : B | ODE.IsHomDelaySolOn r L s (extendIci (s - r) x)}
      zero_mem' := by
        change ODE.IsHomDelaySolOn r L s (extendIci (s - r) (0 : B))
        rw [extendIci_zero]; exact ODE.isHomDelaySolOn_zero r L s
      add_mem' := fun {x y} hx hy ↦ by
        change ODE.IsHomDelaySolOn r L s (extendIci (s - r) (x + y))
        rw [extendIci_add]; exact hx.add hy
      smul_mem' := fun c {x} hx ↦ by
        change ODE.IsHomDelaySolOn r L s (extendIci (s - r) (c • x))
        rw [extendIci_smul]; exact hx.smul c }
  let Φ₀ : B →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E) := ODE.historySliceBCF r (s - r) s le_rfl
  have hLs : ContinuousOn L (Set.Ici s) := hL.mono (Set.Ici_subset_Ici.mpr hs)
  have hB'_closed : IsClosed (B' : Set B) := IsSeqClosed.isClosed fun {u y} hu hlim ↦ by
    have hsol' : ∀ n, ODE.IsNonhomDelaySolOn r L (extendIci s (0 : Set.Ici s →ᵇ E)) s
        (extendIci (s - r) (u n)) := fun n ↦ by rw [extendIci_zero]; exact hu n
    have hlim' := isNonhomDelaySolOn_tendsto_of_bcf hr le_rfl hLs tendsto_const_nhds hlim hsol'
    rwa [extendIci_zero] at hlim'
  have : CompleteSpace B' := hB'_closed.completeSpace_coe
  refine ⟨B', inferInstance, inferInstance, inferInstance, Φ₀.comp B'.subtypeL, ?_⟩
  ext φ; constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    refine mem_stableSubspace_iff.mpr ⟨‖x‖, fun t ht ↦ ?_⟩
    change ‖ODE.delayEvolOp r L t s (Φ₀ x)‖ ≤ ‖x‖
    rw [← historySlice_extendIci le_rfl x, ODE.delayEvolOp_apply_of_isHomDelaySolOn hr ht hLs hx]
    refine ODE.norm_historySlice_le (norm_nonneg x)
      (continuous_extendIci (s - r) x).continuousOn fun τ hτ ↦ ?_
    rw [extendIci_apply_of_le (s - r) x (by linarith [hτ.1])]
    exact x.norm_coe_le_norm _
  · intro hφ
    obtain ⟨M, hM⟩ := mem_stableSubspace_iff.mp hφ
    obtain ⟨hw_sol, hw_init⟩ := ODE.homDelaySol_spec hr hLs φ
    have hw_bdd : ∀ τ : Set.Ici (s - r), ‖ODE.homDelaySol r L s φ τ.1‖ ≤ M := fun τ ↦ by
      have hslice_le := norm_eval_le_sup_historySlice hr hw_sol.1 τ.2
      rw [← ODE.delayEvolOp_apply hr (le_max_left s τ.1) hLs φ] at hslice_le
      exact hslice_le.trans (hM (max s τ.1) (le_max_left s τ.1))
    let x : B := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun τ : Set.Ici (s - r) ↦ ODE.homDelaySol r L s φ τ.1)
      (continuousOn_iff_continuous_domRestrict.mp hw_sol.1) M hw_bdd
    have hx_eq : EqOn (ODE.homDelaySol r L s φ) (extendIci (s - r) x) (Set.Ici (s - r)) :=
      fun τ hτ ↦ (extendIci_apply_of_le (s - r) x hτ).symm
    refine ⟨⟨x, hw_sol.congr_eqOn hr hx_eq (eqOn_refl _ _)⟩, ?_⟩
    change Φ₀ x = φ
    rw [← historySlice_extendIci le_rfl x,
      ODE.historySlice_congr fun τ hτ ↦ (hx_eq (Set.mem_Ici.mpr hτ.1)).symm, hw_init]

end PerronAndSubcomplete

section CovarianceAndSplitZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma discreteEvol_delayEvolOp {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0)) (n : ℕ) :
    Dynamics.discreteEvol
        (fun k : ℕ ↦ ODE.delayEvolOp r L ((k + 1 : ℕ) * r) ((k : ℕ) * r)) n 0 =
      ODE.delayEvolOp r L ((n : ℕ) * r) 0 := by
  induction n with
  | zero => simp [Dynamics.discreteEvol_self, ODE.delayEvolOp_self hr hL]
  | succ k ih =>
    rw [Dynamics.discreteEvol_succ_left _ (Nat.zero_le k), ih]
    exact ODE.delayEvolOp_comp hr (mul_nonneg (Nat.cast_nonneg k) hr)
      (by push_cast; nlinarith) hL

private lemma stableSubspace_zero_closed_and_cofg {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) :
    IsClosed ((stableSubspace r L 0 : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)) :
        Set C(Set.Icc (-r) (0 : ℝ), E)) ∧
      FiniteDimensional ℝ (C(Set.Icc (-r) (0 : ℝ), E) ⧸ stableSubspace r L 0) := by
  let A : ℕ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E) :=
    fun n ↦ ODE.delayEvolOp r L ((n + 1 : ℕ) * r) ((n : ℕ) * r)
  let Y : ℕ → Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E) := fun n ↦ stableSubspace r L ((n : ℕ) * r)
  have hcov : ContinuousLinearMap.IsCovariantSequence A Y := fun n ↦
    comap_delayEvolOp_stableSubspace hr (mul_nonneg (Nat.cast_nonneg n) hr)
      (by push_cast; nlinarith) hL
  have hreg : ∀ n : ℕ, LinearMap.range (Dynamics.discreteEvol A n 0 :
      C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E)) ⊔ Y n = ⊤ := fun n ↦ by
    rw [discreteEvol_delayEvolOp hr hL n]
    exact sup_range_delayEvolOp_stableSubspace hr le_rfl (mul_nonneg (Nat.cast_nonneg n) hr) hL
      hshad
  have hsub : ContinuousLinearMap.IsSubcompleteSequence Y := fun n ↦
    isSubcomplete_stableSubspace hr (mul_nonneg (Nat.cast_nonneg n) hr) hL
  have hK : IsCompactOperator (Dynamics.discreteEvol A 1 0) := by
    rw [Dynamics.discreteEvol_succ_self]
    simpa [A] using
      ODE.isCompactOperator_delayEvolOp (E := E) hr (s := 0) (t := r) (by linarith) hL
  have hcl := Dynamics.isClosed_of_covariant_discreteEvol hcov hreg hsub (Nat.zero_le 1) hK 0
  have := Dynamics.finiteDimensional_quotient_of_covariant_discreteEvol hcov hreg hsub
    (Nat.zero_le 1) hK 0
  have hY0 : Y 0 = stableSubspace r L 0 := by simp [Y]
  exact ⟨hY0 ▸ hcl, ((Y 0).quotEquivOfEq (stableSubspace r L 0) hY0).finiteDimensional⟩

/-- **Closedness of $\mathcal{S}(0)$** (`Claim \ref{covariance}`): when $E$ is finite-dimensional
and Eq.~\eqref{LDE} is shadowable, $\mathcal{S}(0)$ is closed in $C([-r, 0], E)$. -/
theorem isClosed_stableSubspace_zero {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) :
    IsClosed ((stableSubspace r L 0 : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)) :
      Set C(Set.Icc (-r) (0 : ℝ), E)) :=
  (stableSubspace_zero_closed_and_cofg hr hL hshad).1

/-- **Finite codimension of $\mathcal{S}(0)$** (`Claim \ref{covariance}`): when $E$ is
finite-dimensional and Eq.~\eqref{LDE} is shadowable, $C([-r, 0], E) / \mathcal{S}(0)$ is
finite-dimensional. -/
theorem finiteDimensional_quotient_stableSubspace_zero {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) :
    FiniteDimensional ℝ (C(Set.Icc (-r) (0 : ℝ), E) ⧸ stableSubspace r L 0) :=
  (stableSubspace_zero_closed_and_cofg hr hL hshad).2

/-- **Finite-dimensional complement at $t = 0$** (`\eqref{SPLIT}`): there exists a
finite-dimensional (hence closed) subspace $\mathcal{U}_0 \subset C([-r, 0], E)$ complementing
$\mathcal{S}(0)$. -/
theorem exists_unstableSubspace_compl_zero {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) :
    ∃ U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E), FiniteDimensional ℝ U₀ ∧
      IsClosed (U₀ : Set C(Set.Icc (-r) (0 : ℝ), E)) ∧ IsCompl (stableSubspace r L 0) U₀ := by
  have hclosed := isClosed_stableSubspace_zero hr hL hshad
  have := finiteDimensional_quotient_stableSubspace_zero hr hL hshad
  obtain ⟨U₀, hU₀_closed, hcompl⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional_quotient hclosed).exists_isClosed_isCompl
  exact ⟨U₀, ((stableSubspace r L 0).quotientEquivOfIsCompl U₀ hcompl).finiteDimensional,
    hU₀_closed, hcompl⟩

end CovarianceAndSplitZero

section PerronUniqueAndSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Uniqueness helper for bounded homogeneous solutions with initial slice in a submodule
disjoint from $\mathcal{S}(0)$. -/
theorem eqOn_zero_of_isHomDelaySolOn_bounded_mem_compl {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)} (hdisj : Disjoint (stableSubspace r L 0) U₀)
    {x : ℝ → E} (hx_sol : ODE.IsHomDelaySolOn r L 0 x)
    (hx_init : ODE.historySlice r x 0 ∈ U₀) (hx_bdd : ∃ K : ℝ, ∀ t ≥ -r, ‖x t‖ ≤ K) :
    EqOn x 0 (Set.Ici (-r)) := by
  rcases hx_bdd with ⟨K, hK⟩
  have hx_stable : ODE.historySlice r x 0 ∈ stableSubspace r L 0 := by
    refine mem_stableSubspace_iff.mpr ⟨max K 0, fun t ht ↦ ?_⟩
    rw [ODE.delayEvolOp_apply_of_isHomDelaySolOn hr ht hL hx_sol]
    refine ODE.norm_historySlice_le (le_max_right K 0)
      (hx_sol.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith))))
      fun τ hτ ↦ (hK τ (by linarith [hτ.1])).trans (le_max_left K 0)
  have hinit0 : ODE.historySlice r x 0 = 0 :=
    (Submodule.disjoint_def.mp hdisj) _ hx_stable hx_init
  simpa only [zero_sub] using ODE.eqOn_of_isNonhomDelaySolOn hr hL hx_sol
    (ODE.isHomDelaySolOn_zero r L 0) (hinit0.trans (ODE.historySlice_zero r 0).symm)

private lemma exists_bounded_nonhomDelaySol_mem_compl {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) {z : ℝ → E}
    (hz_cont : ContinuousOn z (Set.Ici 0)) (hz_bdd : ∃ M : ℝ, ∀ t ≥ 0, ‖z t‖ ≤ M) :
    ∃ x : ℝ → E, ODE.IsNonhomDelaySolOn r L z 0 x ∧ ODE.historySlice r x 0 ∈ U₀ ∧
      ∃ K : ℝ, ∀ t ≥ -r, ‖x t‖ ≤ K := by
  obtain ⟨xtilde, hxtilde_sol, K_x, hKx⟩ :=
    perronProperty_of_isShadowable hr hL hshad hz_cont hz_bdd
  obtain ⟨φ₁, hφ₁, φ₂, hφ₂, hsum⟩ := Submodule.mem_sup.mp
    (hcompl.sup_eq_top ▸ Submodule.mem_top :
      ODE.historySlice r xtilde 0 ∈ stableSubspace r L 0 ⊔ U₀)
  let y : ℝ → E := ODE.homDelaySol r L 0 φ₁
  obtain ⟨hy_sol, hy_init⟩ := ODE.homDelaySol_spec hr hL φ₁
  obtain ⟨M_y, hMy⟩ := mem_stableSubspace_iff.mp hφ₁
  have hy_bdd : ∀ t ≥ -r, ‖y t‖ ≤ M_y := fun t ht ↦ by
    have hslice_le := norm_eval_le_sup_historySlice hr (by simpa only [zero_sub] using hy_sol.1)
      (by linarith : 0 - r ≤ t)
    rw [← ODE.delayEvolOp_apply hr (le_max_left 0 t) hL φ₁] at hslice_le
    exact hslice_le.trans (hMy (max 0 t) (le_max_left 0 t))
  refine ⟨xtilde - y, by simpa using hxtilde_sol.sub hy_sol, ?_,
    max K_x 0 + max M_y 0, fun t ht ↦ ?_⟩
  · rw [ODE.historySlice_sub (hxtilde_sol.1.mono Set.Icc_subset_Ici_self)
      (hy_sol.1.mono Set.Icc_subset_Ici_self), hy_init, ← hsum, add_sub_cancel_left]
    exact hφ₂
  · exact (norm_sub_le _ _).trans
      (add_le_add ((hKx t ht).trans (le_max_left _ _)) ((hy_bdd t ht).trans (le_max_left _ _)))

/-- **Unique bounded nonhomogeneous solution and closed-graph operator bound**
(`Claim \ref{LEM2}`, `\eqref{cgt}`), bundled on bounded continuous function spaces. -/
theorem perron_unique_bounded_sol_and_bound {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀)
    (hU₀ : IsClosed (U₀ : Set C(Set.Icc (-r) (0 : ℝ), E))) :
    ∃ A : ℝ, 0 < A ∧
      (∀ z : Set.Ici (0 : ℝ) →ᵇ E, ∃! x : Set.Ici (-r : ℝ) →ᵇ E,
        ODE.IsNonhomDelaySolOn r L (extendIci 0 z) 0 (extendIci (-r) x) ∧
        ODE.historySlice r (extendIci (-r) x) 0 ∈ U₀) ∧
      (∀ (z : Set.Ici (0 : ℝ) →ᵇ E) (x : Set.Ici (-r : ℝ) →ᵇ E),
        ODE.IsNonhomDelaySolOn r L (extendIci 0 z) 0 (extendIci (-r) x) →
        ODE.historySlice r (extendIci (-r) x) 0 ∈ U₀ →
        ∀ t (ht : -r ≤ t), ‖x ⟨t, ht⟩‖ ≤ A * ‖z‖) := by
  have hex_uniq : ∀ z : Set.Ici (0 : ℝ) →ᵇ E, ∃! x : Set.Ici (-r : ℝ) →ᵇ E,
      ODE.IsNonhomDelaySolOn r L (extendIci 0 z) 0 (extendIci (-r) x) ∧
      ODE.historySlice r (extendIci (-r) x) 0 ∈ U₀ := by
    intro z
    obtain ⟨xFun, hxFun_sol, hxFun_init, K, hK⟩ := exists_bounded_nonhomDelaySol_mem_compl hr hL
      hshad hcompl (continuous_extendIci 0 z).continuousOn
      ⟨‖z‖, fun t _ ↦ norm_extendIci_le 0 z t⟩
    let x : Set.Ici (-r : ℝ) →ᵇ E :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Set.Ici (-r : ℝ) ↦ xFun t.1)
        (continuousOn_iff_continuous_domRestrict.mp (by simpa only [zero_sub] using hxFun_sol.1))
        K fun t ↦ hK t.1 t.2
    have heq_x : EqOn xFun (extendIci (-r) x) (Set.Ici (0 - r)) := fun t ht ↦
      (extendIci_apply_of_le (-r) x (by linarith [Set.mem_Ici.mp ht])).symm
    have hx_sol := hxFun_sol.congr_eqOn hr heq_x (eqOn_refl _ _)
    have hx_init : ODE.historySlice r (extendIci (-r) x) 0 ∈ U₀ := by
      have hslice_eq : ODE.historySlice r (extendIci (-r) x) 0 = ODE.historySlice r xFun 0 :=
        ODE.historySlice_congr fun τ hτ ↦ (heq_x (Set.mem_Ici.mpr (by linarith [hτ.1]))).symm
      rwa [hslice_eq]
    refine ⟨x, ⟨hx_sol, hx_init⟩, ?_⟩
    rintro x' ⟨hx'_sol, hx'_init⟩
    have hdiff_sol : ODE.IsHomDelaySolOn r L 0 (extendIci (-r) (x' - x)) :=
      ODE.isHomDelaySolOn_iff.mpr (by rw [extendIci_sub]; simpa using hx'_sol.sub hx_sol)
    have hdiff_init : ODE.historySlice r (extendIci (-r) (x' - x)) 0 ∈ U₀ := by
      rw [extendIci_sub, ODE.historySlice_sub (continuous_extendIci (-r) x').continuousOn
        (continuous_extendIci (-r) x).continuousOn]
      exact U₀.sub_mem hx'_init hx_init
    have hdiff_zero := eqOn_zero_of_isHomDelaySolOn_bounded_mem_compl hr hL hcompl.disjoint
      hdiff_sol hdiff_init ⟨‖x' - x‖, fun t _ ↦ norm_extendIci_le (-r) (x' - x) t⟩
    ext ⟨t, ht⟩
    have h0 := hdiff_zero ht
    rw [Pi.zero_apply, extendIci_apply_of_le (-r) (x' - x) ht] at h0
    exact sub_eq_zero.mp h0
  have hex_uniq' := hex_uniq
  choose xFun hxFun_spec hxFun_uniq using hex_uniq'
  let F₀ : (Set.Ici (0 : ℝ) →ᵇ E) →ₗ[ℝ] (Set.Ici (-r : ℝ) →ᵇ E) :=
    { toFun := xFun
      map_add' := fun z₁ z₂ ↦ (hxFun_uniq (z₁ + z₂) (xFun z₁ + xFun z₂) ⟨by
        rw [extendIci_add, extendIci_add]; exact (hxFun_spec z₁).1.add (hxFun_spec z₂).1, by
        rw [extendIci_add, ODE.historySlice_add (continuous_extendIci (-r) (xFun z₁)).continuousOn
          (continuous_extendIci (-r) (xFun z₂)).continuousOn]
        exact U₀.add_mem (hxFun_spec z₁).2 (hxFun_spec z₂).2⟩).symm
      map_smul' := fun c z ↦ (hxFun_uniq (c • z) (c • xFun z) ⟨by
        rw [extendIci_smul, extendIci_smul]; exact (hxFun_spec z).1.smul c, by
        rw [extendIci_smul,
          ODE.historySlice_smul c (continuous_extendIci (-r) (xFun z)).continuousOn]
        exact U₀.smul_mem c (hxFun_spec z).2⟩).symm }
  let Φ₀ : (Set.Ici (-r : ℝ) →ᵇ E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E) :=
    ODE.historySliceBCF r (-r) 0 (by linarith)
  have hclosed_graph : ∀ (u : ℕ → Set.Ici (0 : ℝ) →ᵇ E) (z : Set.Ici (0 : ℝ) →ᵇ E)
      (x : Set.Ici (-r : ℝ) →ᵇ E),
      Tendsto u atTop (𝓝 z) → Tendsto (F₀ ∘ u) atTop (𝓝 x) → x = F₀ z := by
    intro u z x hu_lim hx_lim
    refine hxFun_uniq z x ⟨isNonhomDelaySolOn_tendsto_of_bcf hr (by linarith) hL hu_lim hx_lim
      fun n ↦ (hxFun_spec (u n)).1, ?_⟩
    have hΦ_lim : Tendsto (fun n ↦ Φ₀ (F₀ (u n))) atTop (𝓝 (Φ₀ x)) :=
      (Φ₀.continuous.tendsto x).comp hx_lim
    have hmem : ∀ n, Φ₀ (F₀ (u n)) ∈ (U₀ : Set C(Set.Icc (-r) (0 : ℝ), E)) := fun n ↦ by
      rw [← historySlice_extendIci (by linarith : (-r) ≤ 0 - r) (F₀ (u n))]
      exact (hxFun_spec (u n)).2
    rw [historySlice_extendIci (by linarith) x]
    exact hU₀.mem_of_tendsto hΦ_lim (Eventually.of_forall hmem)
  let F : (Set.Ici (0 : ℝ) →ᵇ E) →L[ℝ] (Set.Ici (-r : ℝ) →ᵇ E) :=
    ContinuousLinearMap.ofSeqClosedGraph hclosed_graph
  refine ⟨max ‖F‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hex_uniq,
    fun z x hx_sol hx_init t ht ↦ ?_⟩
  have hx_eq : x = F z := hxFun_uniq z x ⟨hx_sol, hx_init⟩
  calc ‖x ⟨t, ht⟩‖
      ≤ ‖x‖ := x.norm_coe_le_norm ⟨t, ht⟩
    _ = ‖F z‖ := by rw [hx_eq]
    _ ≤ ‖F‖ * ‖z‖ := F.le_opNorm z
    _ ≤ max ‖F‖ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)

/-- Function-level Perron existence, uniqueness, and linear bound (`Claim \ref{LEM2}`,
`\eqref{cgt}`) for continuous forcings $z : \mathbb{R} \to E$ bounded on $[0, \infty)$. -/
theorem perron_unique_bounded_sol_and_bound_on {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀)
    (hU₀ : IsClosed (U₀ : Set C(Set.Icc (-r) (0 : ℝ), E))) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (z : ℝ → E) (M_z : ℝ), ContinuousOn z (Set.Ici 0) → (∀ t ≥ 0, ‖z t‖ ≤ M_z) →
        (∃ x : ℝ → E, ODE.IsNonhomDelaySolOn r L z 0 x ∧ ODE.historySlice r x 0 ∈ U₀ ∧
          ∀ t ≥ -r, ‖x t‖ ≤ A * M_z) ∧
        (∀ x₁ x₂ : ℝ → E,
          ODE.IsNonhomDelaySolOn r L z 0 x₁ → ODE.historySlice r x₁ 0 ∈ U₀ →
          (∃ K₁ : ℝ, ∀ t ≥ -r, ‖x₁ t‖ ≤ K₁) →
          ODE.IsNonhomDelaySolOn r L z 0 x₂ → ODE.historySlice r x₂ 0 ∈ U₀ →
          (∃ K₂ : ℝ, ∀ t ≥ -r, ‖x₂ t‖ ≤ K₂) → EqOn x₁ x₂ (Set.Ici (-r))) := by
  obtain ⟨A, hA_pos, hex, hbound⟩ :=
    perron_unique_bounded_sol_and_bound hr hL hshad hcompl hU₀
  refine ⟨A, hA_pos, fun z M_z hz_cont hz_bdd ↦ ⟨?_, ?_⟩⟩
  · have hM_nonneg : 0 ≤ M_z := le_trans (norm_nonneg (z 0)) (hz_bdd 0 le_rfl)
    let zbcf : Set.Ici (0 : ℝ) →ᵇ E :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Set.Ici (0 : ℝ) ↦ z t.1)
        (continuousOn_iff_continuous_domRestrict.mp hz_cont) M_z fun t ↦ hz_bdd t.1 t.2
    have hzbcf_norm : ‖zbcf‖ ≤ M_z :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM_nonneg
        fun (t : Set.Ici (0 : ℝ)) ↦ hz_bdd t.1 t.2
    obtain ⟨xbcf, ⟨hxbcf_sol, hxbcf_init⟩, _⟩ := hex zbcf
    refine ⟨extendIci (-r) xbcf, hxbcf_sol.congr_eqOn hr (eqOn_refl _ _)
      (fun t ht ↦ extendIci_apply_of_le 0 zbcf ht), hxbcf_init, fun t ht ↦ ?_⟩
    rw [extendIci_apply_of_le (-r) xbcf ht]
    exact (hbound zbcf xbcf hxbcf_sol hxbcf_init t ht).trans
      (mul_le_mul_of_nonneg_left hzbcf_norm hA_pos.le)
  · intro x₁ x₂ h1_sol h1_init ⟨K₁, hK₁⟩ h2_sol h2_init ⟨K₂, hK₂⟩
    have hdiff_sol : ODE.IsHomDelaySolOn r L 0 (x₁ - x₂) :=
      ODE.isHomDelaySolOn_iff.mpr (by simpa using h1_sol.sub h2_sol)
    have hdiff_init : ODE.historySlice r (x₁ - x₂) 0 ∈ U₀ := by
      rw [ODE.historySlice_sub (h1_sol.1.mono Set.Icc_subset_Ici_self)
        (h2_sol.1.mono Set.Icc_subset_Ici_self)]
      exact U₀.sub_mem h1_init h2_init
    have hzero := eqOn_zero_of_isHomDelaySolOn_bounded_mem_compl hr hL hcompl.disjoint
      hdiff_sol hdiff_init
      ⟨K₁ + K₂, fun t ht ↦ (norm_sub_le (x₁ t) (x₂ t)).trans (add_le_add (hK₁ t ht) (hK₂ t ht))⟩
    intro t ht; exact sub_eq_zero.mp (hzero ht)

/-- The **unstable subspace** $\mathcal{U}(s) := T(s, 0) \mathcal{U}_0$ at time $s \ge 0$. -/
noncomputable def unstableSubspace (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E)
    (U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)) (s : ℝ) :
    Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E) :=
  U₀.map (ODE.delayEvolOp r L s 0 : C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E))

lemma unstableSubspace_def (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E)
    (U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)) (s : ℝ) :
    unstableSubspace r L U₀ s = U₀.map (ODE.delayEvolOp r L s 0 :
      C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E)) := by
  unfold unstableSubspace; rfl

@[simp]
lemma mem_unstableSubspace_iff {r s : ℝ} {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)} {φ : C(Set.Icc (-r) (0 : ℝ), E)} :
    φ ∈ unstableSubspace r L U₀ s ↔ ∃ ψ ∈ U₀, ODE.delayEvolOp r L s 0 ψ = φ := by
  rw [unstableSubspace_def]; rfl

@[simp]
lemma unstableSubspace_zero {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)) :
    unstableSubspace r L U₀ 0 = U₀ := by
  simp [unstableSubspace_def, ODE.delayEvolOp_self hr hL]

/-- Forward invariance of the unstable subspaces (`\eqref{eq: invariance S U}`):
$T(t, s) \mathcal{U}(s) = \mathcal{U}(t)$ for $0 \le s \le t$. -/
theorem map_delayEvolOp_unstableSubspace {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hst : s ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)) :
    (unstableSubspace r L U₀ s).map
        (ODE.delayEvolOp r L t s :
          C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E)) =
      unstableSubspace r L U₀ t := by
  rw [unstableSubspace_def, unstableSubspace_def, ← Submodule.map_comp,
    ← ContinuousLinearMap.toLinearMap_comp, ODE.delayEvolOp_comp hr hs hst hL]

/-- Injectivity of $T(t, s)$ restricted to $\mathcal{U}(s)$ (`Claim \ref{lem: invertibility}`). -/
theorem delayEvolOp_injOn_unstableSubspace {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hst : s ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)} (hdisj : Disjoint (stableSubspace r L 0) U₀) :
    Set.InjOn (ODE.delayEvolOp r L t s) (unstableSubspace r L U₀ s) := by
  intro φ₁ hφ₁ φ₂ hφ₂ heq
  have hsub_zero : ODE.delayEvolOp r L t s (φ₁ - φ₂) = 0 := by rw [map_sub, heq, sub_self]
  obtain ⟨φbar, hφbar_mem, hφbar_eq⟩ :=
    mem_unstableSubspace_iff.mp ((unstableSubspace r L U₀ s).sub_mem hφ₁ hφ₂)
  let x : ℝ → E := ODE.homDelaySol r L 0 φbar
  obtain ⟨hx_sol, hx_init⟩ := ODE.homDelaySol_spec hr hL φbar
  have hxt_zero : ∀ τ ≥ t, ODE.historySlice r x τ = 0 := fun τ hτ ↦ by
    have hT := ODE.delayEvolOp_apply hr (le_trans hs (le_trans hst hτ)) hL φbar
    have happ : ODE.delayEvolOp r L τ 0 φbar =
        ODE.delayEvolOp r L τ t (ODE.delayEvolOp r L t s (ODE.delayEvolOp r L s 0 φbar)) := by
      rw [← ODE.delayEvolOp_comp hr (le_trans hs hst) hτ hL, ContinuousLinearMap.comp_apply,
        ← ODE.delayEvolOp_comp hr hs hst hL, ContinuousLinearMap.comp_apply]
    rw [← hT, happ, hφbar_eq, hsub_zero, map_zero]
  have hx_bdd : ∃ K : ℝ, ∀ τ ≥ -r, ‖x τ‖ ≤ K := by
    obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.image_of_continuousOn
      (hx_sol.1.mono (by simpa only [zero_sub] using Set.Icc_subset_Ici_self)).norm :
        IsCompact (_ '' Set.Icc (-r) t)).bddAbove
    refine ⟨max K₀ 0, fun τ hτ ↦ ?_⟩
    rcases le_total τ t with hτt | htτ
    · exact (hK₀ ⟨τ, ⟨hτ, hτt⟩, rfl⟩).trans (le_max_left _ _)
    · have heval := ODE.norm_eval_le_norm_historySlice hr
        (hx_sol.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith))))
      rw [hxt_zero τ htτ, norm_zero] at heval; exact heval.trans (le_max_right _ _)
  have hzero := eqOn_zero_of_isHomDelaySolOn_bounded_mem_compl hr hL hdisj hx_sol
    (by rwa [hx_init]) hx_bdd
  have hslice0 : ODE.historySlice r x 0 = ODE.historySlice r (0 : ℝ → E) 0 :=
    ODE.historySlice_congr fun τ hτ ↦ hzero (Set.mem_Ici.mpr (by linarith [hτ.1]))
  rw [hx_init, ODE.historySlice_zero] at hslice0
  exact sub_eq_zero.mp (by rw [← hφbar_eq, hslice0, map_zero])

/-- Bijectivity of $T(t, s)$ from $\mathcal{U}(s)$ onto $\mathcal{U}(t)$
(`Claim \ref{lem: invertibility}`). -/
theorem delayEvolOp_bijOn_unstableSubspace {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hst : s ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)} (hdisj : Disjoint (stableSubspace r L 0) U₀) :
    Set.BijOn (ODE.delayEvolOp r L t s)
      (unstableSubspace r L U₀ s) (unstableSubspace r L U₀ t) := by
  have hmap := map_delayEvolOp_unstableSubspace hr hs hst hL U₀
  refine ⟨?_, delayEvolOp_injOn_unstableSubspace hr hs hst hL hdisj, ?_⟩
  · intro φ hφ; rw [← hmap]; exact ⟨φ, hφ, rfl⟩
  · intro ψ hψ; rw [← hmap] at hψ; rcases hψ with ⟨φ, hφ, rfl⟩; exact ⟨φ, hφ, rfl⟩

/-- Continuous linear equivalence $T(t, s)|_{\mathcal{U}(s)} : \mathcal{U}(s) \simeq_L
\mathcal{U}(t)$ (`Claim \ref{lem: invertibility}`). -/
noncomputable def delayEvolOp_restrictsToEquiv_unstableSubspace {r s t : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hst : s ≤ t) {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici 0)) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hdisj : Disjoint (stableSubspace r L 0) U₀) (hU₀ : FiniteDimensional ℝ U₀) :
    unstableSubspace r L U₀ s ≃L[ℝ] unstableSubspace r L U₀ t := by
  have hbij := delayEvolOp_bijOn_unstableSubspace hr hs hst hL hdisj
  let f : unstableSubspace r L U₀ s →ₗ[ℝ] unstableSubspace r L U₀ t :=
    (ODE.delayEvolOp r L t s : _).restrict fun φ hφ ↦ hbij.mapsTo hφ
  have hf_bij : Function.Bijective f :=
    ⟨fun φ₁ φ₂ h ↦ Subtype.ext (hbij.injOn φ₁.2 φ₂.2 (congrArg Subtype.val h)), fun ψ ↦
      let ⟨φ, hφ, hφψ⟩ := hbij.surjOn ψ.2; ⟨⟨φ, hφ⟩, Subtype.ext hφψ⟩⟩
  have : FiniteDimensional ℝ (unstableSubspace r L U₀ s) := by
    rw [unstableSubspace_def]; exact Module.Finite.map U₀ _
  exact (LinearEquiv.ofBijective f hf_bij).toContinuousLinearEquiv

/-- **Algebraic direct-sum splitting** (`Claim \ref{splitting}`, `\eqref{SPLIT2}`): for every
$t \ge 0$, $C([-r, 0], E) = \mathcal{S}(t) \oplus \mathcal{U}(t)$. -/
theorem isCompl_stableSubspace_unstableSubspace {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) :
    IsCompl (stableSubspace r L t) (unstableSubspace r L U₀ t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa only [unstableSubspace_zero hr hL U₀] using hcompl
  rw [isCompl_iff]; constructor
  · rw [Submodule.disjoint_def]; intro φ hφ_S hφ_U
    obtain ⟨φbar, hφbar_U, hφbar_eq⟩ := mem_unstableSubspace_iff.mp hφ_U
    have hφbar_S : φbar ∈ stableSubspace r L 0 := by
      rw [← comap_delayEvolOp_stableSubspace hr le_rfl ht hL, Submodule.mem_comap]
      change ODE.delayEvolOp r L t 0 φbar ∈ stableSubspace r L t; rwa [hφbar_eq]
    rw [← hφbar_eq, (Submodule.disjoint_def.mp hcompl.disjoint) _ hφbar_S hφbar_U, map_zero]
  · rw [codisjoint_iff, eq_top_iff]; intro φ _
    obtain ⟨v, z, hz_cont, hz_bdd, hz_le, hv_sol, hv_slice, K_v, hKv⟩ :=
      exists_cutoff_nonhomSol_for_splitting hr ht_pos hL φ
    obtain ⟨x, hx_sol, hx_init, K_x, hKx⟩ :=
      exists_bounded_nonhomDelaySol_mem_compl hr hL hshad hcompl hz_cont hz_bdd
    obtain ⟨hx_evol, hsub_stable⟩ := cutoff_decomp_stable_of_nonhom hr ht hL hz_cont hz_le
      hv_sol hv_slice hKv hKx hx_sol
    rw [← sub_add_cancel φ (ODE.historySlice r x t)]
    exact Submodule.add_mem_sup hsub_stable
      (mem_unstableSubspace_iff.mpr ⟨ODE.historySlice r x 0, hx_init, hx_evol.symm⟩)

/-- Finite dimensionality of $\mathcal{U}(t)$ when $\mathcal{U}_0$ is finite-dimensional. -/
theorem finiteDimensional_unstableSubspace {r t : ℝ} (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E)
    {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)} (hU₀ : FiniteDimensional ℝ U₀) :
    FiniteDimensional ℝ (unstableSubspace r L U₀ t) := by
  rw [unstableSubspace_def]; exact Module.Finite.map U₀ _

/-- Closedness of $\mathcal{U}(t)$ when $\mathcal{U}_0$ is finite-dimensional. -/
theorem isClosed_unstableSubspace {r t : ℝ} (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E)
    {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)} (hU₀ : FiniteDimensional ℝ U₀) :
    IsClosed ((unstableSubspace r L U₀ t : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)) :
      Set C(Set.Icc (-r) (0 : ℝ), E)) := by
  have := finiteDimensional_unstableSubspace L (t := t) hU₀
  exact (unstableSubspace r L U₀ t).isClosed_of_finiteDimensional

/-- Closedness of $\mathcal{S}(t)$ for all $t \ge 0$ given any finite-dimensional algebraic
complement $\mathcal{U}_0$ to $\mathcal{S}(0)$. -/
theorem isClosed_stableSubspace_of_compl {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) (hU₀ : FiniteDimensional ℝ U₀) :
    IsClosed ((stableSubspace r L t : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)) :
      Set C(Set.Icc (-r) (0 : ℝ), E)) := by
  have := finiteDimensional_unstableSubspace L (t := t) hU₀
  have := ((stableSubspace r L t).quotientEquivOfIsCompl (unstableSubspace r L U₀ t)
    (isCompl_stableSubspace_unstableSubspace hr ht hL hshad hcompl)).symm.finiteDimensional
  exact (isSubcomplete_stableSubspace hr ht hL).isClosed_of_finiteDimensional_quotient

/-- **Closedness of $\mathcal{S}(t)$ for all $t \ge 0$** when $E$ is finite-dimensional. -/
theorem isClosed_stableSubspace [FiniteDimensional ℝ E] {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) :
    IsClosed ((stableSubspace r L t : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)) :
      Set C(Set.Icc (-r) (0 : ℝ), E)) := by
  obtain ⟨U₀, hU₀, _, hcompl⟩ := exists_unstableSubspace_compl_zero hr hL hshad
  exact isClosed_stableSubspace_of_compl hr ht hL hshad hcompl hU₀

/-- **Topological direct-sum splitting** (`Claim \ref{splitting}`, `\eqref{SPLIT2}`):
$\mathcal{S}(t)$ and $\mathcal{U}(t)$ are topological complements in $C([-r, 0], E)$ for all
$t \ge 0$. -/
theorem isTopCompl_stableSubspace_unstableSubspace {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) (hU₀ : FiniteDimensional ℝ U₀) :
    Submodule.IsTopCompl (stableSubspace r L t) (unstableSubspace r L U₀ t) := by
  have := finiteDimensional_unstableSubspace L (t := t) hU₀
  exact Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional
    (isCompl_stableSubspace_unstableSubspace hr ht hL hshad hcompl)
    (isClosed_stableSubspace_of_compl hr ht hL hshad hcompl hU₀)

/-- The bounded **splitting projection** $P(t) : C([-r, 0], E) \to_L C([-r, 0], E)$ onto
$\mathcal{S}(t)$ along $\mathcal{U}(t)$ for $t \ge 0$ (and $0$ outside the validity domain). -/
noncomputable def dichotomyProj (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E)
    (U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)) (t : ℝ) :
    C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E) := by
  classical
  exact if h : 0 ≤ r ∧ ContinuousOn L (Set.Ici 0) ∧ IsShadowable r L ∧
      IsCompl (stableSubspace r L 0) U₀ ∧ FiniteDimensional ℝ U₀ ∧ 0 ≤ t then
    (stableSubspace r L t).projectionL (unstableSubspace r L U₀ t)
      (isTopCompl_stableSubspace_unstableSubspace h.1 h.2.2.2.2.2 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2.1)
  else 0

lemma dichotomyProj_def (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E)
    (U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)) (t : ℝ) :
    dichotomyProj r L U₀ t = by
      classical
      exact if h : 0 ≤ r ∧ ContinuousOn L (Set.Ici 0) ∧ IsShadowable r L ∧
          IsCompl (stableSubspace r L 0) U₀ ∧ FiniteDimensional ℝ U₀ ∧ 0 ≤ t then
        (stableSubspace r L t).projectionL (unstableSubspace r L U₀ t)
          (isTopCompl_stableSubspace_unstableSubspace h.1 h.2.2.2.2.2 h.2.1 h.2.2.1 h.2.2.2.1
            h.2.2.2.2.1)
      else 0 := by
  unfold dichotomyProj; rfl

lemma dichotomyProj_eq_projectionL {r t : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) (hU₀ : FiniteDimensional ℝ U₀) (ht : 0 ≤ t) :
    dichotomyProj r L U₀ t =
      (stableSubspace r L t).projectionL (unstableSubspace r L U₀ t)
        (isTopCompl_stableSubspace_unstableSubspace hr ht hL hshad hcompl hU₀) := by
  classical
  exact (dichotomyProj_def r L U₀ t).trans
    (dite_eq_left ⟨hr, hL, hshad, hcompl, hU₀, ht⟩)

@[simp]
theorem isIdempotentElem_dichotomyProj (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E)
    (U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)) (t : ℝ) :
    IsIdempotentElem (dichotomyProj r L U₀ t) := by
  classical
  rw [dichotomyProj_def]; split
  · exact Submodule.isIdempotentElem_projectionL _
  · exact IsIdempotentElem.zero

theorem range_dichotomyProj {r t : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) (hU₀ : FiniteDimensional ℝ U₀) (ht : 0 ≤ t) :
    LinearMap.range
        (dichotomyProj r L U₀ t : C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E)) =
      stableSubspace r L t := by
  rw [dichotomyProj_eq_projectionL hr hL hshad hcompl hU₀ ht]; exact Submodule.range_projectionL _

theorem ker_dichotomyProj {r t : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) (hU₀ : FiniteDimensional ℝ U₀) (ht : 0 ≤ t) :
    LinearMap.ker
        (dichotomyProj r L U₀ t : C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E)) =
      unstableSubspace r L U₀ t := by
  rw [dichotomyProj_eq_projectionL hr hL hshad hcompl hU₀ ht]; exact Submodule.ker_projectionL _

lemma dichotomyProj_apply_mem_stableSubspace {r t : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) (hU₀ : FiniteDimensional ℝ U₀) (ht : 0 ≤ t)
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) :
    dichotomyProj r L U₀ t φ ∈ stableSubspace r L t := by
  rw [← range_dichotomyProj hr hL hshad hcompl hU₀ ht]; exact LinearMap.mem_range_self _ φ

lemma dichotomyProj_apply_eq_self_of_mem {r t : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) (hU₀ : FiniteDimensional ℝ U₀) (ht : 0 ≤ t)
    {φ : C(Set.Icc (-r) (0 : ℝ), E)} (hφ : φ ∈ stableSubspace r L t) :
    dichotomyProj r L U₀ t φ = φ := by
  rw [dichotomyProj_eq_projectionL hr hL hshad hcompl hU₀ ht]
  exact (Submodule.projectionL_eq_self_iff _ φ).mpr hφ

lemma dichotomyProj_apply_eq_zero_of_mem {r t : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) (hU₀ : FiniteDimensional ℝ U₀) (ht : 0 ≤ t)
    {φ : C(Set.Icc (-r) (0 : ℝ), E)} (hφ : φ ∈ unstableSubspace r L U₀ t) :
    dichotomyProj r L U₀ t φ = 0 := by
  rw [dichotomyProj_eq_projectionL hr hL hshad hcompl hU₀ ht]
  exact (Submodule.projectionL_apply_eq_zero_iff _).mpr hφ

lemma sub_dichotomyProj_apply_mem_unstableSubspace {r t : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) (hU₀ : FiniteDimensional ℝ U₀) (ht : 0 ≤ t)
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) :
    (ContinuousLinearMap.id ℝ C(Set.Icc (-r) (0 : ℝ), E) - dichotomyProj r L U₀ t) φ ∈
      unstableSubspace r L U₀ t := by
  rw [← ker_dichotomyProj hr hL hshad hcompl hU₀ ht, LinearMap.mem_ker]
  change dichotomyProj r L U₀ t (φ - dichotomyProj r L U₀ t φ) = 0
  have hidem := DFunLike.congr_fun (isIdempotentElem_dichotomyProj r L U₀ t).eq φ
  rw [mul_apply_eq_comp] at hidem
  rw [map_sub, hidem, sub_self]

/-- **Projection invariance** (`\eqref{pro}`): $P(t) T(t, s) = T(t, s) P(s)$ for $0 \le s \le t$.
-/
theorem dichotomyProj_comp_delayEvolOp {r s t : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) (hU₀ : FiniteDimensional ℝ U₀)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (dichotomyProj r L U₀ t).comp (ODE.delayEvolOp r L t s) =
      (ODE.delayEvolOp r L t s).comp (dichotomyProj r L U₀ s) := by
  have ht : 0 ≤ t := le_trans hs hst
  ext1 φ; simp only [ContinuousLinearMap.comp_apply]
  have hS := delayEvolOp_mem_stableSubspace hr hs hst hL
    (dichotomyProj_apply_mem_stableSubspace hr hL hshad hcompl hU₀ hs φ)
  have hU_t : ODE.delayEvolOp r L t s (φ - dichotomyProj r L U₀ s φ) ∈
      unstableSubspace r L U₀ t := by
    rw [← map_delayEvolOp_unstableSubspace hr hs hst hL U₀]
    refine ⟨φ - dichotomyProj r L U₀ s φ, ?_, rfl⟩
    simpa using sub_dichotomyProj_apply_mem_unstableSubspace hr hL hshad hcompl hU₀ hs φ
  calc dichotomyProj r L U₀ t (ODE.delayEvolOp r L t s φ)
      = dichotomyProj r L U₀ t (ODE.delayEvolOp r L t s
          (dichotomyProj r L U₀ s φ + (φ - dichotomyProj r L U₀ s φ))) := by simp
    _ = dichotomyProj r L U₀ t (ODE.delayEvolOp r L t s (dichotomyProj r L U₀ s φ)) +
          dichotomyProj r L U₀ t (ODE.delayEvolOp r L t s (φ - dichotomyProj r L U₀ s φ)) := by
        rw [map_add, map_add]
    _ = ODE.delayEvolOp r L t s (dichotomyProj r L U₀ s φ) := by
        rw [dichotomyProj_apply_eq_self_of_mem hr hL hshad hcompl hU₀ ht hS,
          dichotomyProj_apply_eq_zero_of_mem hr hL hshad hcompl hU₀ ht hU_t, add_zero]

/-- **Kernel invertibility** (`Claim \ref{lem: invertibility}` in `RestrictsToKerEquiv` form):
for $0 \le s \le t$, $T(t, s)$ restricts to a continuous linear equivalence
$\ker P(s) \simeq_L \ker P(t)$. -/
theorem restrictsToKerEquiv_delayEvolOp_dichotomyProj {r s t : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hshad : IsShadowable r L) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) (hU₀ : FiniteDimensional ℝ U₀)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    Dynamics.RestrictsToKerEquiv (ODE.delayEvolOp r L t s)
      (dichotomyProj r L U₀ s) (dichotomyProj r L U₀ t) := by
  have ht : 0 ≤ t := le_trans hs hst
  have hks := ker_dichotomyProj hr hL hshad hcompl hU₀ hs
  have hkt := ker_dichotomyProj hr hL hshad hcompl hU₀ ht
  have hbij := delayEvolOp_bijOn_unstableSubspace hr hs hst hL hcompl.disjoint
  refine restrictsToKerEquiv_of_bijective ?_ ?_ ?_
  · intro v; rw [hkt]; exact hbij.mapsTo (hks ▸ v.2)
  · intro v hv; ext1
    exact hbij.injOn (hks ▸ v.2) (unstableSubspace r L U₀ s).zero_mem (by simpa using hv)
  · intro w
    have hw : (w : C(Set.Icc (-r) (0 : ℝ), E)) ∈ unstableSubspace r L U₀ t := by
      rw [← hkt]; exact w.2
    obtain ⟨v, hv, hvw⟩ := hbij.surjOn hw; exact ⟨⟨v, hks ▸ hv⟩, hvw⟩

end PerronUniqueAndSplitting

end Papers.arxiv_2401_10764

end
