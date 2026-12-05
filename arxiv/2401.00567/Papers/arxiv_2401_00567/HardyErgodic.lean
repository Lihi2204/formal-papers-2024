module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.HardyCircleAux
public import Papers.arxiv_2401_00567.LrSato

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Ergodic Theorems in Hardy Spaces $H^r(\mathbb{T})$, $0 < r < 1$ (`arXiv:2401.00567`, Section 3)

Formalizes the sound Section 3 results of el Houcein el Abdalaoui and Michael Lin:
- `one_notMem_inHardycoboundaryClosure`, `sub_eval_zero_inHardycoboundaryClosure`,
  `hardy_coboundary_direct_sum`: direct-sum decomposition
  $H^r(\mathbb{T}) = \mathbb{C} \oplus \overline{(I - T_\alpha)H^r(\mathbb{T})}$
  (`Theorem \ref{Key}`).
- `hardy_inner_circle_tendstoUniformly`, `hardy_inner_circle_mean_ergodic`: inner-circle uniform
  and $L^r(\mathbb{T})$ mean ergodic theorem (`Theorem \ref{Hp}`).
- `inHardycoboundaryClosure_of_tendstoLr_cesaroAvg_zero_hardy`: reverse partial mean ergodic
  criterion (`Corollary \ref{MET}` ($\Leftarrow$)).
- `mem_hardyCoboundarySet_of_bddAbove_doubleBirkhoffSum`,
  `mem_hardyCoboundarySet_of_bddAbove_doubleBirkhoffSum'`: reverse Hardy coboundary
  characterization (`Theorem \ref{sato2}` ($\Leftarrow$)).
- `remark_cob_birkhoff_of_mem_hardyCoboundarySet`, `remark_cob_properties`,
  `remark_cob_properties_periodic`: uniformly bounded Birkhoff $L^r$-moments for Hardy coboundaries
  and their consequences (`Remark \eqref{Cob}`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology Papers.arxiv_2401_00567

namespace Papers.arxiv_2401_00567

section Section3Helpers

private lemma one_sub_pow_ne_zero_of_irrational {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hk : 1 ≤ k) :
    1 - Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) ^ k ≠ 0 := by
  intro h0
  have h1 : Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) ^ k = 1 :=
    (sub_eq_zero.mp h0).symm
  rw [← Complex.exp_nat_mul, show (k : ℂ) * (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) =
      ((k : ℝ) * (2 * Real.pi * α) : ℝ) * Complex.I by push_cast; ring,
    Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sub_zero, Complex.intCast_im,
    Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hka : (k : ℝ) * α = (m : ℝ) := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  exact hα ⟨(m : ℚ) / (k : ℚ), by push_cast; rw [div_eq_iff hk_ne]; linarith⟩

private lemma tendsto_finset_sum_nhds {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → α → M} {x : Filter α} {b : ι → M}
    (h : ∀ i ∈ s, Tendsto (f i) x (nhds (b i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) x (nhds (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma periodic_finset_sum {E : Type*} [AddCommMonoid E] (s : Finset ℕ)
    {g : ℕ → ℝ → E} (hg : ∀ k ∈ s, Function.Periodic (g k) (2 * Real.pi)) :
    Function.Periodic (fun t ↦ ∑ k ∈ s, g k t) (2 * Real.pi) := fun t ↦
  Finset.sum_congr rfl fun k hk ↦ hg k hk t

private lemma memCircleHardy_finset_sum {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (s : Finset ℕ) {g : ℕ → ℝ → ℂ} (hg : ∀ k ∈ s, MemCircleHardy r (g k)) :
    MemCircleHardy r (fun t ↦ ∑ k ∈ s, g k t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memCircleHardy_const hr0 0
  | @insert a s ha ih =>
      rw [show (fun t ↦ ∑ k ∈ insert a s, g k t) = (g a) + fun t ↦ ∑ k ∈ s, g k t from
        funext fun t ↦ Finset.sum_insert ha]
      exact memCircleHardy_add hr1 (hg a (Finset.mem_insert_self a s))
        (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

private lemma memLr_circleMeasure_of_continuous {r : ℝ} (hr0 : 0 < r) {g : ℝ → ℂ}
    (hg : Continuous g) : MemLr circleMeasure r g := by
  refine ⟨hg.aestronglyMeasurable, ?_⟩
  rw [circleMeasure_def]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    ((hg.norm.rpow_const fun _ ↦ Or.inr hr0.le).intervalIntegrable _ _)).smul_measure
    ENNReal.ofReal_ne_top

private lemma memLr_of_mem_hardyCoboundarySet {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {α : ℝ} {h : ℝ → ℂ} (hh : h ∈ hardyCoboundarySet (circleRot α) r) :
    MemLr circleMeasure r h := by
  obtain ⟨g, hg_m, hg_per, hg_ae⟩ := mem_hardyCoboundarySet_iff.mp hh
  have hg_lr := hardy_radial_memLr hr0 hg_m.choose_spec.1 hg_m.choose_spec.2.1 hg_m.choose_spec.2.2
  have hTg_m := memCircleHardy_koopman hg_m hg_per α
  have hTg_lr :=
    hardy_radial_memLr hr0 hTg_m.choose_spec.1 hTg_m.choose_spec.2.1 hTg_m.choose_spec.2.2
  have hsub := hg_lr.sub hr0 hr1 hTg_lr
  have h_eq : g - koopman (circleRot α) g =ᵐ[circleMeasure] h := by
    filter_upwards [hg_ae] with t ht; exact ht.symm
  exact ⟨hsub.1.congr h_eq, hsub.2.congr (by filter_upwards [hg_ae] with t ht; simp [ht])⟩

private lemma hardy_rotate_pow {r : ℝ} (hr0 : 0 < r) (α : ℝ) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFH : Complex.InHardySpace r F)
    {f : ℝ → ℂ}
    (hf_rad : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)))
    (hf_per : Function.Periodic f (2 * Real.pi)) (k : ℕ) :
    let ω : ℂ := Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)
    DifferentiableOn ℂ (fun z ↦ F (ω ^ k * z)) (Metric.ball 0 1) ∧
    Complex.InHardySpace r (fun z ↦ F (ω ^ k * z)) ∧
    ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ F (ω ^ k * ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))))
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((koopman (circleRot α))^[k] f t)) := by
  let ω : ℂ := Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hωk_pow : ∀ z : ℂ,
      Complex.exp (((k : ℝ) * (2 * Real.pi * α) : ℝ) * Complex.I) * z = ω ^ k * z := fun z ↦ by
    congr 1; simp only [ω, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hmap : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω ^ k * z ∈ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hdiff := hF.comp ((differentiableOn_const _).mul differentiableOn_id) hmap
  have hH : Complex.InHardySpace r (fun z ↦ F (ω ^ k * z)) := by
    simpa only [hωk_pow] using inHardySpace_rotate hr0 hF hFH ((k : ℝ) * (2 * Real.pi * α))
  have hper_p : ∀ t : ℝ,
      Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f (t + 2 * Real.pi))) ↔
      Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)) := fun t ↦ by
    simp_rw [exp_circle_periodic, hf_per t]
  refine ⟨hdiff, hH, ?_⟩
  filter_upwards [ae_circleMeasure_add_const_of_periodic hper_p hf_rad
    ((k : ℝ) * (2 * Real.pi * α))] with t ht
  have hcongr : (fun R : ℝ ↦ F (ω ^ k * ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))) =
      fun R : ℝ ↦ F ((R : ℂ) * Complex.exp
        (((t + (k : ℝ) * (2 * Real.pi * α) : ℝ) : ℂ) * Complex.I)) := by
    ext R; congr 1; rw [← hωk_pow, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hcongr, periodic_koopman_circleRot_iterate_eval hf_per α k t]; exact ht

private lemma holomorphic_ball_taylor_uniform {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∃ c : ℕ → ℂ, c 0 = F 0 ∧
      ∀ ε > 0, ∃ K : ℕ, 1 ≤ K ∧ ∀ w ∈ Metric.closedBall (0 : ℂ) R,
        ‖F w - ∑ k ∈ Finset.range K, c k * w ^ k‖ < ε := by
  let ρ₁ : ℝ := (R + 1) / 2
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hρ₁1 : ρ₁ < 1 := by dsimp [ρ₁]; linarith
  have hR_le : R ≤ ρ₁ := by dsimp [ρ₁]; linarith
  obtain ⟨c, hc_sum, hc_abs⟩ := holomorphic_ball_cauchy_coeffs hF hρ₁0 hρ₁1
  have hc0 : c 0 = F 0 := by
    have h0 : HasSum (fun n : ℕ ↦ if n = 0 then c 0 else 0) (F 0) :=
      (hc_sum 0 (mem_closedBall_self hρ₁0.le)).congr_fun fun n ↦ by cases n <;> simp
    exact (hasSum_ite_eq 0 (c 0)).unique h0
  refine ⟨c, hc0, fun ε hε ↦ ?_⟩
  have htail : Tendsto (fun K : ℕ ↦
      (∑' n : ℕ, ‖c n‖ * ρ₁ ^ n) - ∑ n ∈ Finset.range K, ‖c n‖ * ρ₁ ^ n) atTop (nhds 0) := by
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' n : ℕ, ‖c n‖ * ρ₁ ^ n)).sub hc_abs.hasSum.tendsto_sum_nat
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (htail.comp (tendsto_add_atTop_nat 1)) ε hε
  refine ⟨K + 1, Nat.le_add_left 1 K, fun w hw ↦ ?_⟩
  have hw1 : w ∈ Metric.closedBall (0 : ℂ) ρ₁ :=
    mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans hR_le)
  have hrem_eq : F w - ∑ k ∈ Finset.range (K + 1), c k * w ^ k =
      ∑' n : ℕ, c (n + (K + 1)) * w ^ (n + (K + 1)) := by
    rw [← (hc_sum w hw1).tsum_eq, ← (hc_sum w hw1).summable.sum_add_tsum_nat_add (K + 1)]; ring
  have hshift : Summable (fun n : ℕ ↦ ‖c (n + (K + 1))‖ * ρ₁ ^ (n + (K + 1))) :=
    (summable_nat_add_iff (K + 1)).mpr hc_abs
  have hterm_le : ∀ n : ℕ, ‖c (n + (K + 1)) * w ^ (n + (K + 1))‖ ≤
      ‖c (n + (K + 1))‖ * ρ₁ ^ (n + (K + 1)) := fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hw1) _) (norm_nonneg _)
  have hnorm_le : ‖F w - ∑ k ∈ Finset.range (K + 1), c k * w ^ k‖ ≤
      (∑' n : ℕ, ‖c n‖ * ρ₁ ^ n) - ∑ n ∈ Finset.range (K + 1), ‖c n‖ * ρ₁ ^ n := by
    rw [hrem_eq]
    calc ‖∑' n : ℕ, c (n + (K + 1)) * w ^ (n + (K + 1))‖
        ≤ ∑' n : ℕ, ‖c (n + (K + 1)) * w ^ (n + (K + 1))‖ :=
          norm_tsum_le_tsum_norm (hshift.of_norm_bounded fun n ↦ by simpa using hterm_le n)
      _ ≤ ∑' n : ℕ, ‖c (n + (K + 1))‖ * ρ₁ ^ (n + (K + 1)) :=
          (hshift.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le).tsum_mono hshift hterm_le
      _ = (∑' n : ℕ, ‖c n‖ * ρ₁ ^ n) - ∑ n ∈ Finset.range (K + 1), ‖c n‖ * ρ₁ ^ n := by
          rw [← hc_abs.sum_add_tsum_nat_add (K + 1)]; ring
  have hK0 := hK K le_rfl
  rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr
    (hc_abs.sum_le_tsum (Finset.range (K + 1)) fun _ _ ↦ by positivity))] at hK0
  exact hnorm_le.trans_lt hK0

private lemma hardyCoboundarySet_sub {r : ℝ} (hr1 : r ≤ 1) (α : ℝ)
    {h₁ h₂ : ℝ → ℂ} (hh₁ : h₁ ∈ hardyCoboundarySet (circleRot α) r)
    (hh₂ : h₂ ∈ hardyCoboundarySet (circleRot α) r) :
    h₁ - h₂ ∈ hardyCoboundarySet (circleRot α) r := by
  obtain ⟨g₁, hg₁_m, hg₁_p, hg₁_ae⟩ := mem_hardyCoboundarySet_iff.mp hh₁
  obtain ⟨g₂, hg₂_m, hg₂_p, hg₂_ae⟩ := mem_hardyCoboundarySet_iff.mp hh₂
  refine ⟨g₁ - g₂, memCircleHardy_sub hr1 hg₁_m hg₂_m, hg₁_p.sub hg₂_p, ?_⟩
  filter_upwards [hg₁_ae, hg₂_ae] with t ht₁ ht₂
  simp only [Pi.sub_apply, koopman_apply, ht₁, ht₂]; ring

private lemma hardyCoboundarySet_smul {r : ℝ} (α : ℝ) (c : ℂ) {h : ℝ → ℂ}
    (hh : h ∈ hardyCoboundarySet (circleRot α) r) :
    (fun t ↦ c * h t) ∈ hardyCoboundarySet (circleRot α) r := by
  obtain ⟨g, hg_m, hg_p, hg_ae⟩ := mem_hardyCoboundarySet_iff.mp hh
  refine ⟨fun t ↦ c * g t, memCircleHardy_smul c hg_m, fun t ↦ by dsimp only; rw [hg_p t], ?_⟩
  filter_upwards [hg_ae] with t ht; simp only [koopman_apply, ht]; ring

private lemma birkhoffSum_circleRot_eq_rotU_toU {α : ℝ} (n : ℕ) {f : ℝ → ℂ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (t : ℝ) :
    ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t =
      ∑ k ∈ Finset.range n, (koopman (rotU α))^[k] (f ∘ fromU) (toU t) :=
  Finset.sum_congr rfl fun k _ ↦ by
    simp only [koopman_iterate_apply, Function.comp_apply]
    rw [← toU_circleRot_iterate, periodic_comp_fromU_toU hf_per]

private lemma memLr_comp_fromU {r : ℝ} {f : ℝ → ℂ} (hf : MemLr circleMeasure r f) :
    MemLr volume r (f ∘ fromU) := by
  refine ⟨hf.1.comp_measurePreserving measurePreserving_fromU, ?_⟩
  have h : (fun s ↦ ‖(f ∘ fromU) s‖ ^ r) = (fun t ↦ ‖f t‖ ^ r) ∘ fromU := rfl
  rw [h]; exact measurePreserving_fromU.integrable_comp_of_integrable hf.2

private lemma memLr_comp_toU {r : ℝ} {g : UnitAddCircle → ℂ} (hg : MemLr volume r g) :
    MemLr circleMeasure r (g ∘ toU) := by
  refine ⟨hg.1.comp_measurePreserving measurePreserving_toU, ?_⟩
  have h : (fun t ↦ ‖(g ∘ toU) t‖ ^ r) = (fun s ↦ ‖g s‖ ^ r) ∘ toU := rfl
  rw [h]; exact measurePreserving_toU.integrable_comp_of_integrable hg.2

end Section3Helpers

section HardyDirectSumAndMET

/-- The constant function $1$ does not belong to the $L^r(\mathbb{T})$-metric closure
$\overline{(I - T_\alpha)H^r(\mathbb{T})}$ for $0 < r < 1$ and any circle rotation
$\theta(t) = t + 2\pi\alpha$. -/
theorem one_notMem_inHardycoboundaryClosure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (α : ℝ) :
    ¬ InHardycoboundaryClosure (circleRot α) r 1 := by
  intro hclos
  obtain ⟨h, hh, _, hdist_lt⟩ := (inHardycoboundaryClosure_iff.mp hclos).2 1 zero_lt_one
  obtain ⟨g, ⟨G, hG_diff, hGH, hG_rad⟩, hg_per, hg_ae⟩ := mem_hardyCoboundarySet_iff.mp hh
  let ω : ℂ := Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)
  have hrot := hardy_rotate_pow hr0 α hG_diff hGH hG_rad hg_per 1
  simp only [pow_one, Function.iterate_one] at hrot
  let K : ℂ → ℂ := fun z ↦ 1 - (G z - G (ω * z))
  have hK_diff : DifferentiableOn ℂ K (Metric.ball 0 1) :=
    (differentiableOn_const (1 : ℂ)).sub (hG_diff.sub hrot.1)
  have hKH : Complex.InHardySpace r K :=
    (Complex.inHardySpace_const hr0 1).sub
      (hGH.sub hrot.2.1 hG_diff.continuousOn) continuousOn_const
  have hK_rad : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ K ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 - h) t)) := by
    filter_upwards [hG_rad, hrot.2.2, hg_ae] with t htG htGw hth
    simp only [K, Pi.sub_apply, Pi.one_apply, hth]
    exact tendsto_const_nhds.sub (htG.sub htGw)
  have hM_nn : 0 ≤ lrDist circleMeasure r (1 - h) 0 := lrDist_nonneg _ _ _ _
  set M : ℝ := (lrDist circleMeasure r (1 - h) 0) ^ (1 / r)
  have hM_disk : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      ‖K ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r ≤ M ^ r := fun ρ hρ ↦ by
    have hle := hardy_disk_mean_le_boundary hr0 hr1 hK_diff hKH hK_rad hρ.1 hρ.2
    rwa [show M ^ r = lrDist circleMeasure r (1 - h) 0 by
      rw [← Real.rpow_mul hM_nn, one_div_mul_cancel hr0.ne', Real.rpow_one]]
  have hpt0 := hardy_pointwise_bound hr0 hr1 hK_diff (Real.rpow_nonneg hM_nn _) hM_disk
    (z := 0) (R := 0) (by simp) zero_lt_one
  have hK0 : K 0 = 1 := by simp [K]
  rw [hK0, norm_one, sub_zero, Real.one_rpow, div_one] at hpt0
  have hpow := Real.rpow_le_rpow zero_le_one hpt0 hr0.le
  rw [Real.one_rpow, ← Real.rpow_mul hM_nn, one_div_mul_cancel hr0.ne', Real.rpow_one,
    lrDist_sub_zero] at hpow
  linarith

/-- If $F \in H^r(\mathbb{D})$ ($0 < r < 1$) has radial boundary limit $f$, and $\alpha$ is
irrational, then $f - F(0) \in \overline{(I - T_\alpha)H^r(\mathbb{T})}$. -/
theorem sub_eval_zero_inHardycoboundaryClosure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα : Irrational α) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFH : Complex.InHardySpace r F)
    {f : ℝ → ℂ}
    (hf_rad : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f t))) :
    InHardycoboundaryClosure (circleRot α) r (f - fun _ ↦ F 0) := by
  have hf_mem := hardy_radial_memLr hr0 hF hFH hf_rad
  have hF0_mem := memLr_const circleMeasure r (F 0)
  rw [inHardycoboundaryClosure_iff]
  refine ⟨hf_mem.sub hr0 hr1.le hF0_mem, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hardy_radial_tendstoLr hr0 hr1 hF hFH hf_rad) (ε / 2) (half_pos hε)
  set R : ℝ := max (1 / 2) (1 - δ / 2)
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR1 : R < 1 := max_lt (by norm_num) (sub_lt_self _ (half_pos hδ0))
  have hrad_R : lrDist circleMeasure r
      (fun t ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) f < ε / 2 := by
    have h1 := hδ hR1 (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hR1)]
      linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)])
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (lrDist_nonneg _ _ _ _)] at h1
  obtain ⟨c, hc0, happrox⟩ := holomorphic_ball_taylor_uniform hF hR0.le hR1
  obtain ⟨K, _, hK_bound⟩ := happrox ((ε / 3) ^ (1 / r)) (Real.rpow_pos_of_pos (by positivity) _)
  let ω : ℂ := Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)
  let g_K : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.Ico 1 K,
    (c k * (R : ℂ) ^ k / (1 - ω ^ k)) * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)
  let P_K : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.Ico 1 K,
    (c k * (R : ℂ) ^ k) * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)
  have hgK_mem : MemCircleHardy r g_K :=
    memCircleHardy_finset_sum hr0 hr1.le _ fun k _ ↦
      memCircleHardy_smul _ (memCircleHardy_exp_nat hr0 k)
  have hgK_per : Function.Periodic g_K (2 * Real.pi) :=
    periodic_finset_sum _ fun k _ t ↦ by
      congr 1; rw [show (k : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (k : ℕ) * (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) by ring,
        Complex.exp_nat_mul, exp_circle_periodic, ← Complex.exp_nat_mul]; congr 1; ring
  have hPK_eq : ∀ t : ℝ, P_K t = g_K t - koopman (circleRot α) g_K t := fun t ↦ by
    rw [koopman_apply, periodic_comp_circleRot hgK_per α t]
    simp only [P_K, g_K, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hexp : Complex.exp ((k : ℂ) * ((t + 2 * Real.pi * α : ℝ) : ℂ) * Complex.I) =
        ω ^ k * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) := by
      rw [show (k : ℂ) * ((t + 2 * Real.pi * α : ℝ) : ℂ) * Complex.I =
          (k : ℕ) * (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) +
            (k : ℂ) * (t : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_nat_mul]
    have hne0 : 1 - ω ^ k ≠ 0 := one_sub_pow_ne_zero_of_irrational hα (Finset.mem_Ico.mp hk).1
    rw [hexp]; field_simp [hne0]
  let fR : ℝ → ℂ := fun t ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - F 0
  have hFR_PK_dist : lrDist circleMeasure r fR P_K < ε / 2 := by
    have hpt : ∀ t : ℝ, ‖fR t - P_K t‖ ^ r < ε / 3 := fun t ↦ by
      set w : ℂ := (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
      have hw_mem : w ∈ Metric.closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hsplit : F 0 + P_K t = ∑ k ∈ Finset.range K, c k * w ^ k := by
        have hIco : Finset.range K = insert 0 (Finset.Ico 1 K) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hIco, Finset.sum_insert (by simp), pow_zero, mul_one, hc0]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [w]; rw [mul_pow, ← Complex.exp_nat_mul]; ring_nf
      rw [show fR t - P_K t = F w - ∑ k ∈ Finset.range K, c k * w ^ k by
        dsimp only [fR]; rw [← hsplit]; ring]
      have hrp := Real.rpow_lt_rpow (norm_nonneg _) (hK_bound w hw_mem) hr0
      rwa [← Real.rpow_mul (by positivity : 0 ≤ ε / 3), one_div_mul_cancel hr0.ne',
        Real.rpow_one] at hrp
    rw [lrDist_apply]
    have hle := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (integrable_const (ε / 3) : Integrable _ circleMeasure) (ae_of_all _ fun t ↦ (hpt t).le)
    have hconst : ∫ _ : ℝ, (ε / 3) ∂circleMeasure = ε / 3 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have hFR_cont : Continuous fun t : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
    hF.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hR1
  have hFR_mem := memLr_circleMeasure_of_continuous hr0 hFR_cont
  have hPK_mem := memLr_circleMeasure_of_continuous hr0 (g := P_K) (by fun_prop)
  have htri := lrDist_triangle hr0 hr1.le
    ((hf_mem.sub hr0 hr1.le hF0_mem).sub hr0 hr1.le (hFR_mem.sub hr0 hr1.le hF0_mem)).2
    ((hFR_mem.sub hr0 hr1.le hF0_mem).sub hr0 hr1.le hPK_mem).2
  rw [lrDist_sub_right, lrDist_comm (f := f)] at htri
  change lrDist circleMeasure r (f - fun _ ↦ F 0) P_K ≤
    lrDist circleMeasure r (fun t ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) f +
      lrDist circleMeasure r fR P_K at htri
  exact ⟨P_K, ⟨g_K, hgK_mem, hgK_per, ae_of_all _ hPK_eq⟩,
    ((hf_mem.sub hr0 hr1.le hF0_mem).sub hr0 hr1.le hPK_mem).2, by linarith⟩

/-- **Direct-Sum Decomposition of $H^r(\mathbb{T})$**: for $0 < r < 1$, irrational $\alpha$,
and $f \in H^r(\mathbb{T})$, there is a unique constant $c \in \mathbb{C}$ such that
$f - c \in \overline{(I - T_\alpha)H^r(\mathbb{T})}$. -/
theorem hardy_coboundary_direct_sum {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα : Irrational α) {f : ℝ → ℂ} (hf : MemCircleHardy r f) :
    ∃! c : ℂ, InHardycoboundaryClosure (circleRot α) r (f - fun _ ↦ c) := by
  obtain ⟨F, hF_diff, hFH, hf_rad⟩ := hf
  refine ⟨F 0, sub_eval_zero_inHardycoboundaryClosure hr0 hr1 hα hF_diff hFH hf_rad, ?_⟩
  intro c hc; by_contra hc_ne
  have hclos_diff : InHardycoboundaryClosure (circleRot α) r (fun _ ↦ F 0 - c) := by
    rw [inHardycoboundaryClosure_iff]
    refine ⟨memLr_const circleMeasure r (F 0 - c), fun ε hε ↦ ?_⟩
    obtain ⟨h₁, hh₁, hint1, hd₁⟩ := (inHardycoboundaryClosure_iff.mp
      (sub_eval_zero_inHardycoboundaryClosure hr0 hr1 hα hF_diff hFH hf_rad)).2
      (ε / 2) (half_pos hε)
    obtain ⟨h₂, hh₂, hint2, hd₂⟩ := (inHardycoboundaryClosure_iff.mp hc).2 (ε / 2) (half_pos hε)
    have hh_sub := hardyCoboundarySet_sub hr1.le α hh₂ hh₁
    have hint_sub := ((memLr_const circleMeasure r (F 0 - c)).sub hr0 hr1.le
      (memLr_of_mem_hardyCoboundarySet hr0 hr1.le hh_sub)).2
    refine ⟨h₂ - h₁, hh_sub, hint_sub, ?_⟩
    rw [lrDist_apply]
    have hpt : ∀ t : ℝ, ‖(F 0 - c) - (h₂ - h₁) t‖ ^ r ≤
        ‖(f t - c) - h₂ t‖ ^ r + ‖(f t - F 0) - h₁ t‖ ^ r := fun t ↦ by
      rw [show (F 0 - c) - (h₂ - h₁) t = ((f t - c) - h₂ t) - ((f t - F 0) - h₁ t) by
        simp only [Pi.sub_apply]; ring]
      simpa only [sub_zero, zero_sub, norm_neg] using
        norm_sub_rpow_le (u := (f t - c) - h₂ t) (v := (0 : ℂ)) (w := (f t - F 0) - h₁ t)
          hr0 hr1.le
    have hle := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (hint2.add hint1) (ae_of_all _ hpt)
    dsimp only [Pi.add_apply] at hle; rw [integral_add hint2 hint1] at hle
    simp only [lrDist_apply, Pi.sub_apply] at hd₁ hd₂ hle ⊢; linarith
  have hne0 : F 0 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc_ne)
  have hclos_one : InHardycoboundaryClosure (circleRot α) r 1 := by
    rw [inHardycoboundaryClosure_iff]
    refine ⟨memLr_const circleMeasure r (1 : ℂ), fun ε hε ↦ ?_⟩
    have hpos : 0 < ‖F 0 - c‖ := norm_pos_iff.mpr hne0
    obtain ⟨h, hh, _, hd⟩ := (inHardycoboundaryClosure_iff.mp hclos_diff).2
      (ε * ‖F 0 - c‖ ^ r) (mul_pos hε (Real.rpow_pos_of_pos hpos r))
    have hh_smul := hardyCoboundarySet_smul α (F 0 - c)⁻¹ hh
    have hint_one := ((memLr_const circleMeasure r (1 : ℂ)).sub hr0 hr1.le
      (memLr_of_mem_hardyCoboundarySet hr0 hr1.le hh_smul)).2
    refine ⟨fun t ↦ (F 0 - c)⁻¹ * h t, hh_smul, hint_one, ?_⟩
    have hid : ∀ t : ℝ, ‖(1 : ℝ → ℂ) t - (F 0 - c)⁻¹ * h t‖ ^ r =
        (‖F 0 - c‖⁻¹) ^ r * ‖(F 0 - c) - h t‖ ^ r := fun t ↦ by
      rw [Pi.one_apply, show (1 : ℂ) - (F 0 - c)⁻¹ * h t = (F 0 - c)⁻¹ * ((F 0 - c) - h t) by
        field_simp [hne0], norm_mul, norm_inv,
        Real.mul_rpow (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)]
    simp_rw [lrDist_apply, hid, integral_const_mul]
    rw [lrDist_apply] at hd
    have hmul := mul_lt_mul_of_pos_left hd (Real.rpow_pos_of_pos (inv_pos.mpr hpos) r)
    rw [Real.inv_rpow (norm_nonneg _), mul_comm ε, ← mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos r).ne', one_mul] at hmul
    rwa [Real.inv_rpow (norm_nonneg _)]
  exact one_notMem_inHardycoboundaryClosure hr0 hr1 α hclos_one

/-- On any inner circle $|z| = R < 1$, the Cesàro averages of $F(R e^{it})$ under an irrational
rotation converge uniformly on $\mathbb{R}$ to $F(0)$. -/
theorem hardy_inner_circle_tendstoUniformly {α : ℝ} (hα : Irrational α) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    TendstoUniformly (fun (N : ℕ) (t : ℝ) ↦
      cesaroAvg (circleRot α) N (fun s ↦ F ((R : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) t)
      (fun _ ↦ F 0) atTop := by
  obtain ⟨c, hc0, happrox⟩ := holomorphic_ball_taylor_uniform hF hR0 hR1
  let ω : ℂ := Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨K, _, hK_bound⟩ := happrox (ε / 2) (half_pos hε)
  let B : ℝ := ∑ k ∈ Finset.Ico 1 K, (2 * ‖c k‖ / ‖1 - ω ^ k‖)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const B)
    (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨max N₀ 1, fun N hN t ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let P : ℝ → ℂ := fun s ↦
    ∑ k ∈ Finset.range K, c k * ((R : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) ^ k
  have hdiff1 : ‖cesaroAvg (circleRot α) N
      (fun s ↦ F ((R : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) t -
      cesaroAvg (circleRot α) N P t‖ < ε / 2 := by
    simp only [cesaroAvg_apply, Complex.real_smul, ← mul_sub, ← Finset.sum_sub_distrib,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have hsum_lt : ‖∑ n ∈ Finset.range N,
        ((koopman (circleRot α))^[n] (fun s ↦ F ((R : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) t -
        (koopman (circleRot α))^[n] P t)‖ < (N : ℝ) * (ε / 2) := by
      calc ‖∑ n ∈ Finset.range N, _‖
          ≤ ∑ n ∈ Finset.range N, ‖(koopman (circleRot α))^[n]
              (fun s ↦ F ((R : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) t -
              (koopman (circleRot α))^[n] P t‖ := norm_sum_le _ _
        _ < ∑ _n ∈ Finset.range N, (ε / 2) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN1⟩ fun n _ ↦ by
            simp only [koopman_iterate_apply, P]
            exact hK_bound _ (by
              rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hR0, Complex.norm_exp_ofReal_mul_I, mul_one])
        _ = (N : ℝ) * (ε / 2) := by simp
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, _‖
        < (N : ℝ)⁻¹ * ((N : ℝ) * (ε / 2)) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hN_pos)
      _ = ε / 2 := by field_simp [hN_pos.ne']
  have hP_avg : cesaroAvg (circleRot α) N P t = F 0 +
      ∑ k ∈ Finset.Ico 1 K, c k * (R : ℂ) ^ k * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) *
        (((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.range N, (ω ^ k) ^ n) := by
    have hIco : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hexp_n : ∀ k n : ℕ, ((R : ℂ) * Complex.exp
        ((((circleRot α)^[n] t : ℝ) : ℂ) * Complex.I)) ^ k =
        (R : ℂ) ^ k * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) * (ω ^ k) ^ n := fun k n ↦ by
      rw [exp_circleRot_iterate, mul_pow, ← Complex.exp_nat_mul]
      have harg : (k : ℂ) * (((t + (n : ℝ) * (2 * Real.pi * α) : ℝ) : ℂ) * Complex.I) =
          (k : ℂ) * (t : ℂ) * Complex.I +
            (k * n : ℕ) * (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul, ← pow_mul, mul_comm k n, pow_mul]; ring
    have h0_mem : (0 : ℕ) ∉ Finset.Ico 1 K := by simp
    simp only [cesaroAvg_apply, koopman_iterate_apply, P, hIco, Finset.sum_insert h0_mem,
      Complex.real_smul, pow_zero, mul_one, hc0, Finset.sum_add_distrib, mul_add]
    congr 1
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
      push_cast; rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (N : ℂ) ≠ 0), one_mul]
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [hexp_n k, ← mul_assoc, ← Finset.mul_sum]
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]; ring
  have hdiff2 : ‖cesaroAvg (circleRot α) N P t - F 0‖ < ε / 2 := by
    rw [hP_avg, add_sub_cancel_left]
    have hterm_le : ∀ k ∈ Finset.Ico 1 K,
        ‖c k * (R : ℂ) ^ k * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) *
          (((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.range N, (ω ^ k) ^ n)‖ ≤
          (N : ℝ)⁻¹ * (2 * ‖c k‖ / ‖1 - ω ^ k‖) := fun k hk ↦ by
      have hne0 : ‖1 - ω ^ k‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (one_sub_pow_ne_zero_of_irrational hα (Finset.mem_Ico.mp hk).1)
      have hgeom_bd : ‖∑ n ∈ Finset.range N, (ω ^ k) ^ n‖ ≤ 2 / ‖1 - ω ^ k‖ := by
        have hmul := congrArg norm (geom_sum_mul (ω ^ k) N)
        rw [norm_mul, norm_sub_rev (ω ^ k) 1] at hmul
        have hnum : ‖(ω ^ k) ^ N - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by
          rw [norm_pow, norm_pow, hω_norm, one_pow, one_pow, norm_one]; norm_num)
        rw [le_div_iff₀ (lt_of_le_of_ne (norm_nonneg _) hne0.symm)]
        exact hmul.symm ▸ hnum
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0, norm_inv,
        Real.norm_of_nonneg hN_pos.le]
      rw [show (k : ℂ) * (t : ℂ) * Complex.I = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖c k‖ * R ^ k * ((N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, (ω ^ k) ^ n‖)
          ≤ ‖c k‖ * 1 * ((N : ℝ)⁻¹ * (2 / ‖1 - ω ^ k‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hR0 hR1.le) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hgeom_bd (inv_nonneg.mpr hN_pos.le))
              (by positivity) (by positivity)
        _ = (N : ℝ)⁻¹ * (2 * ‖c k‖ / ‖1 - ω ^ k‖) := by ring
    have hsum_le : ‖∑ k ∈ Finset.Ico 1 K, _‖ ≤ (N : ℝ)⁻¹ * B :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum _ _ _).symm)
    have hN_lt := hN₀ N ((le_max_left _ _).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hN_pos.le) hB0)] at hN_lt
    exact hsum_le.trans_lt hN_lt
  rw [dist_comm, dist_eq_norm]
  calc ‖cesaroAvg (circleRot α) N (fun s ↦ F ((R : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) t - F 0‖
      ≤ ‖cesaroAvg (circleRot α) N (fun s ↦ F ((R : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) t -
          cesaroAvg (circleRot α) N P t‖ + ‖cesaroAvg (circleRot α) N P t - F 0‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff1 hdiff2
    _ = ε := add_halves ε

/-- **Inner-Circle Mean Ergodic Theorem**: for $0 < r < 1$, irrational $\alpha$,
$F \in H^r(\mathbb{D})$, and $0 \le R < 1$, the Cesàro averages of $F(R e^{it})$ converge in
$L^r(\mathbb{T})$ to $F(0)$. -/
theorem hardy_inner_circle_mean_ergodic {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1)
    {α : ℝ} (hα : Irrational α) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (_hFH : Complex.InHardySpace r F) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    TendstoLr circleMeasure r
      (fun N ↦ cesaroAvg (circleRot α) N
        (fun t ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))))
      (fun _ ↦ F 0) := by
  have hunif := hardy_inner_circle_tendstoUniformly hα hF hR0 hR1
  have hFR_cont : Continuous fun t : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
    hF.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hR1
  have hFR_per : Function.Periodic
      (fun t : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) (2 * Real.pi) := fun t ↦ by
    dsimp only; rw [exp_circle_periodic]
  have havg_cont : ∀ N : ℕ, Continuous (cesaroAvg (circleRot α) N
      (fun t ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))) := fun N ↦ by
    have heq : cesaroAvg (circleRot α) N
        (fun t ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) = fun t ↦ ((N : ℝ)⁻¹) •
        ∑ k ∈ Finset.range N, F ((R : ℂ) * Complex.exp
          (((t + (k : ℝ) * (2 * Real.pi * α) : ℝ) : ℂ) * Complex.I)) := by
      ext t; simp only [cesaroAvg_apply]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦
        periodic_koopman_circleRot_iterate_eval hFR_per α k t
    rw [heq]
    have hsum_cont : ∀ M : ℕ, Continuous fun t : ℝ ↦ ∑ k ∈ Finset.range M,
        F ((R : ℂ) * Complex.exp (((t + (k : ℝ) * (2 * Real.pi * α) : ℝ) : ℂ) * Complex.I)) := by
      intro M; induction M with
      | zero => simp [continuous_const]
      | succ k ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (hFR_cont.comp (continuous_id.add continuous_const))
    exact (hsum_cont N).const_smul ((N : ℝ)⁻¹)
  rw [tendstoLr_iff]
  refine ⟨memLr_const circleMeasure r (F 0),
    Eventually.of_forall fun N ↦ memLr_circleMeasure_of_continuous hr0 (havg_cont N),
    Eventually.of_forall fun N ↦
      (memLr_circleMeasure_of_continuous hr0 ((havg_cont N).sub continuous_const)).2, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif
    ((ε / 2) ^ (1 / r)) (Real.rpow_pos_of_pos (half_pos hε) (1 / r)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lrDist_nonneg _ _ _ _), lrDist_apply]
  have hpt : ∀ t : ℝ, ‖cesaroAvg (circleRot α) N
      (fun s ↦ F ((R : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) t - F 0‖ ^ r ≤ ε / 2 := fun t ↦ by
    have h1 := (hN₀ N hN t).le
    rw [dist_comm, dist_eq_norm] at h1
    have hp := Real.rpow_le_rpow (norm_nonneg _) h1 hr0.le
    rwa [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hr0.ne', Real.rpow_one] at hp
  have hle := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (integrable_const (ε / 2) : Integrable _ circleMeasure) (ae_of_all _ hpt)
  have hconst : ∫ _ : ℝ, (ε / 2) ∂circleMeasure = ε / 2 := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

/-- If $f \in H^r(\mathbb{T})$ ($0 < r < 1$) is $2\pi$-periodic and $M_n(T_\alpha)f \to 0$ in
$L^r(\mathbb{T})$, then $f \in \overline{(I - T_\alpha)H^r(\mathbb{T})}$. -/
theorem inHardycoboundaryClosure_of_tendstoLr_cesaroAvg_zero_hardy
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (α : ℝ) {f : ℝ → ℂ}
    (hf : MemCircleHardy r f) (hf_per : Function.Periodic f (2 * Real.pi))
    (htend : TendstoLr circleMeasure r (cesaroAvg (circleRot α) · f) 0) :
    InHardycoboundaryClosure (circleRot α) r f := by
  have hf_lr := hardy_radial_memLr hr0 hf.choose_spec.1 hf.choose_spec.2.1 hf.choose_spec.2.2
  rw [inHardycoboundaryClosure_iff]
  refine ⟨hf_lr, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend.tendsto_lrDist ε hε
  set n : ℕ := max N 1
  have hnr : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hiter_hardy : ∀ j : ℕ, MemCircleHardy r ((koopman (circleRot α))^[j] f) := fun j ↦ by
    induction j with
    | zero => exact hf
    | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact memCircleHardy_koopman ih (periodic_koopman_circleRot_iterate hf_per α j) α
  let h : ℝ → ℂ := fun t ↦ (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k ∈ Finset.range n,
    ∑ j ∈ Finset.range k, (koopman (circleRot α))^[j] f t
  have hh_mem : MemCircleHardy r h :=
    memCircleHardy_smul _ (memCircleHardy_finset_sum hr0 hr1.le _ fun k _ ↦
      memCircleHardy_finset_sum hr0 hr1.le _ fun j _ ↦ hiter_hardy j)
  have hh_per : Function.Periodic h (2 * Real.pi) := fun t ↦ by
    dsimp only [h]; congr 1
    exact periodic_finset_sum _ (fun k _ ↦
      periodic_finset_sum _ fun j _ ↦ periodic_koopman_circleRot_iterate hf_per α j) t
  have hcob_eq : ∀ t : ℝ, (f - cesaroAvg (circleRot α) n f) t = h t - koopman (circleRot α) h t :=
    fun t ↦ by
      simp only [Pi.sub_apply, cesaroAvg_apply, koopman_apply, h, Complex.real_smul,
        ← mul_sub, ← Finset.sum_sub_distrib]
      have hleft : f t = (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ _k ∈ Finset.range n, f t := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        push_cast; rw [inv_mul_cancel₀ hnr, one_mul]
      conv_lhs => rw [hleft, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hstep : ∀ j, (koopman (circleRot α))^[j] f t -
          (koopman (circleRot α))^[j] f (circleRot α t) =
          (koopman (circleRot α))^[j] f t - (koopman (circleRot α))^[j + 1] f t := fun j ↦ by
        rw [koopman_iterate_apply, koopman_iterate_apply, koopman_iterate_apply,
          Function.iterate_succ_apply]
      simp_rw [hstep]
      rw [Finset.sum_range_sub' (fun j ↦ (koopman (circleRot α))^[j] f t) k,
        Function.iterate_zero_apply]
  have hd := hN n (le_max_left N 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lrDist_nonneg _ _ _ _)] at hd
  exact ⟨f - cesaroAvg (circleRot α) n f, ⟨h, hh_mem, hh_per, ae_of_all _ hcob_eq⟩,
    by simpa only [Pi.sub_apply, sub_sub_cancel] using
      (memLr_cesaroAvg_circleHardy hr0 hr1.le α hf hf_per n).2,
    by simpa [lrDist_apply] using hd⟩

end HardyDirectSumAndMET

section HardySatoAndCoboundaryRemark

/-- If $0 < r < 1$, $\alpha$ is irrational, $f \in H^r(\mathbb{T})$ is $2\pi$-periodic, and
the double Birkhoff averages $\frac{1}{N} \sum_{n=1}^N \sum_{k=0}^{n-1} T_\alpha^k f$ are
uniformly bounded in $L^r(\mathbb{T})$, then $f \in (I - T_\alpha)H^r(\mathbb{T})$. -/
theorem mem_hardyCoboundarySet_of_bddAbove_doubleBirkhoffSum {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {α : ℝ} (hα : Irrational α) {f : ℝ → ℂ} (hf : MemCircleHardy r f)
    (hf_per : Function.Periodic f (2 * Real.pi)) {C : ℝ} (hbdd : ∀ N : ℕ, 1 ≤ N →
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range n,
          (koopman (circleRot α))^[k] f t‖ ^ r ≤ C) :
    f ∈ hardyCoboundarySet (circleRot α) r := by
  obtain ⟨F, hF_diff, hFH, hf_rad⟩ := hf
  let ω : ℂ := Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hrot := hardy_rotate_pow hr0 α hF_diff hFH hf_rad hf_per
  let g : ℕ → ℂ → ℂ := fun N z ↦
    ((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range n, F (ω ^ k * z)
  let g_bd : ℕ → ℝ → ℂ := fun N t ↦
    ((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t
  have hg_diff : ∀ N : ℕ, DifferentiableOn ℂ (g N) (Metric.ball 0 1) := fun N ↦
    (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun _ _ ↦
      DifferentiableOn.fun_sum fun k _ ↦ (hrot k).1)
  have hsum_H : ∀ (s : Finset ℕ) (φ : ℕ → ℂ → ℂ),
      (∀ k ∈ s, DifferentiableOn ℂ (φ k) (Metric.ball 0 1) ∧ Complex.InHardySpace r (φ k)) →
      DifferentiableOn ℂ (fun z ↦ ∑ k ∈ s, φ k z) (Metric.ball 0 1) ∧
      Complex.InHardySpace r (fun z ↦ ∑ k ∈ s, φ k z) := by
    classical
    intro s φ hφ
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]
               exact ⟨differentiableOn_const 0, Complex.inHardySpace_const hr0 0⟩
    | @insert a s ha ih =>
        have ha1 := hφ a (Finset.mem_insert_self a s)
        have hs1 := ih fun k hk ↦ hφ k (Finset.mem_insert_of_mem hk)
        rw [show (fun z ↦ ∑ k ∈ insert a s, φ k z) = fun z ↦ φ a z + ∑ k ∈ s, φ k z from
          funext fun z ↦ Finset.sum_insert ha]
        exact ⟨ha1.1.add hs1.1, ha1.2.add hs1.2 ha1.1.continuousOn⟩
  have hg_H : ∀ N : ℕ, Complex.InHardySpace r (g N) := fun N ↦ by
    have h1 := hsum_H (Finset.Icc 1 N) (fun n z ↦ ∑ k ∈ Finset.range n, F (ω ^ k * z))
      fun n _ ↦ hsum_H (Finset.range n) (fun k z ↦ F (ω ^ k * z)) fun k _ ↦
        ⟨(hrot k).1, (hrot k).2.1⟩
    simpa [g] using h1.2.const_mul ((N : ℝ)⁻¹ : ℂ)
  have hg_rad : ∀ N : ℕ, ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ g N ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (g_bd N t)) := fun N ↦ by
    have hall : ∀ᵐ (t : ℝ) ∂circleMeasure, ∀ n ∈ Finset.Icc 1 N, ∀ k ∈ Finset.range n,
        Tendsto (fun R : ℝ ↦ F (ω ^ k * ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))))
          (nhdsWithin 1 (Set.Iio 1)) (nhds ((koopman (circleRot α))^[k] f t)) :=
      (eventually_all_finset (Finset.Icc 1 N)).mpr fun n _ ↦
        (eventually_all_finset (Finset.range n)).mpr fun k _ ↦ (hrot k).2.2
    filter_upwards [hall] with t ht
    exact tendsto_const_nhds.mul (tendsto_finset_sum_nhds _ fun n hn ↦
      tendsto_finset_sum_nhds _ fun k hk ↦ ht n hn k hk)
  have hC0 : 0 ≤ C := (intervalIntegral.integral_nonneg Real.two_pi_pos.le
    fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans (hbdd 1 le_rfl)
  set M : ℝ := ((2 * Real.pi)⁻¹ * C) ^ (1 / r)
  have hM0 : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hMr : M ^ r = (2 * Real.pi)⁻¹ * C := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hg_disk : ∀ (N : ℕ), 1 ≤ N → ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, (2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖g N ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r ≤ M ^ r := fun N hN1 ρ hρ ↦ by
    have hle := hardy_disk_mean_le_boundary hr0 hr1 (hg_diff N) (hg_H N) (hg_rad N) hρ.1 hρ.2
    rw [lrDist_apply, integral_circleMeasure_real_eq] at hle
    simp only [Pi.zero_apply, sub_zero] at hle
    exact hle.trans (hMr.symm ▸ mul_le_mul_of_nonneg_left (hbdd N hN1) (by positivity))
  have hF0_zero : F 0 = 0 := by
    have hsum_nat : ∀ m : ℕ, 2 * ∑ n ∈ Finset.Icc 1 m, n = m * (m + 1) := by
      intro m; induction m with | zero => simp | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring
    have hbound_N : ∀ N : ℕ, 1 ≤ N → ((N + 1 : ℝ) / 2) * ‖F 0‖ ≤ M := fun N hN1 ↦ by
      have hpt := hardy_pointwise_bound hr0 hr1 (hg_diff N) hM0 (hg_disk N hN1) (z := 0) (R := 0)
        (by simp) zero_lt_one
      have hg0 : g N 0 = (((N + 1 : ℝ) / 2 : ℝ) : ℂ) * F 0 := by
        have hsum_real : ∑ n ∈ Finset.Icc 1 N, (n : ℂ) = ((N : ℂ) * ((N : ℂ) + 1)) / 2 := by
          have hc : (2 : ℂ) * ∑ n ∈ Finset.Icc 1 N, (n : ℂ) = (N : ℂ) * ((N : ℂ) + 1) := by
            simpa using congrArg (Nat.cast : ℕ → ℂ) (hsum_nat N)
          linear_combination hc / 2
        simp only [g, mul_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_mul, hsum_real]
        have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hN_ne]
      rwa [hg0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), sub_zero,
        Real.one_rpow, div_one] at hpt
    by_contra hF0_ne
    have hpos : 0 < ‖F 0‖ := norm_pos_iff.mpr hF0_ne
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / ‖F 0‖)
    have h1 := hbound_N (max N 1) (le_max_right _ _)
    have h2 : (2 * M / ‖F 0‖) < ((max N 1 : ℕ) : ℝ) + 1 := by
      have : (N : ℝ) ≤ (max N 1 : ℕ) := by exact_mod_cast le_max_left N 1
      linarith
    linarith [(div_lt_iff₀ hpos).mp h2]
  let G_seq : ℕ → ℂ → ℂ := fun N z ↦ g (N + 1) z
  have hloc_bdd : TauCeti.IsLocallyBoundedOn G_seq (Metric.ball 0 1) := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hK_sub hK_comp
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · exact ⟨0, fun _ _ hz ↦ False.elim hz⟩
    · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
      exact ⟨M / (1 - ‖z₀‖) ^ (1 / r), fun n z hz ↦ hardy_pointwise_bound hr0 hr1 (hg_diff (n + 1))
        hM0 (hg_disk (n + 1) (Nat.succ_pos n)) (hz₀_max hz) (mem_ball_zero_iff.mp (hK_sub hz₀_mem))⟩
  obtain ⟨φ, G, hφ_mono, hG_diff, hG_unif⟩ :=
    TauCeti.montel isOpen_ball (fun n ↦ hg_diff (n + 1)) hloc_bdd
  have hGH : Complex.InHardySpace r G := by
    refine (Complex.inHardySpace_iff_exists_bound hr0).mpr ⟨C, hC0, fun ρ hρ ↦ ?_⟩
    have hunif_ρ : TendstoUniformlyOn (fun j ↦ G_seq (φ j)) G atTop (Metric.sphere (0 : ℂ) ρ) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hG_unif (Metric.sphere 0 ρ)
        (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hρ.2))
        (isCompact_sphere 0 ρ)
    have hsph : ∀ t : ℝ, circleMap 0 ρ t ∈ Metric.sphere (0 : ℂ) ρ := fun t ↦ by
      rw [circleMap_zero, mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hball : ∀ t : ℝ, circleMap 0 ρ t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦
      (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hρ.2)) (hsph t)
    have hlim_int : Tendsto (fun j : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖G_seq (φ j) (circleMap 0 ρ t)‖ ^ r) atTop
        (nhds (∫ t in (0 : ℝ)..(2 * Real.pi), ‖G (circleMap 0 ρ t)‖ ^ r)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (M / (1 - ρ) ^ (1 / r)) ^ r)
        (Eventually.of_forall fun j ↦ ((((hg_diff (φ j + 1)).continuousOn.comp_continuous
          (by fun_prop) hball).norm).rpow_const fun _ ↦ Or.inr hr0.le).aestronglyMeasurable)
        (Eventually.of_forall fun j ↦ Eventually.of_forall fun t _ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hardy_pointwise_bound hr0 hr1 (hg_diff (φ j + 1))
            hM0 (hg_disk (φ j + 1) (Nat.succ_pos _))
            (mem_sphere_zero_iff_norm.mp (hsph t)).le hρ.2) hr0.le)
        intervalIntegrable_const (Eventually.of_forall fun t _ ↦
          (hunif_ρ.tendsto_at (hsph t)).norm.rpow_const (Or.inr hr0.le))
    have hbound_int : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖G (circleMap 0 ρ t)‖ ^ r ≤ C := by
      refine le_of_tendsto hlim_int (Eventually.of_forall fun j ↦ ?_)
      have h1 := mul_le_mul_of_nonneg_left
        (hg_disk (φ j + 1) (Nat.succ_pos _) ρ hρ) Real.two_pi_pos.le
      rw [hMr, mul_inv_cancel_left₀ Real.two_pi_pos.ne',
        mul_inv_cancel_left₀ Real.two_pi_pos.ne'] at h1
      simpa [circleMap_zero, G_seq] using h1
    have hcont_G : Continuous fun t : ℝ ↦ ‖G (circleMap 0 ρ t)‖ ^ r :=
      ((hG_diff.continuousOn.comp_continuous (by fun_prop) hball).norm).rpow_const
        fun _ ↦ Or.inr hr0.le
    rw [← ENNReal.ofReal_le_ofReal_iff hC0, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal hcont_G.integrableOn_Ioc
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hbound_int
    refine (lintegral_mono fun t ↦ ?_).trans hbound_int
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm]
  have hcob_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z - G (ω * z) = F z := by
    intro z hz
    have hwz : ω * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, hω_norm, one_mul]; exact mem_ball_zero_iff.mp hz
    have hlim_lhs : Tendsto (fun j ↦ G_seq (φ j) z - G_seq (φ j) (ω * z)) atTop
        (nhds (G z - G (ω * z))) :=
      (((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hG_unif {z}
        (singleton_subset_iff.mpr hz) isCompact_singleton).tendsto_at (mem_singleton z)).sub
        (((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hG_unif {ω * z}
        (singleton_subset_iff.mpr hwz) isCompact_singleton).tendsto_at (mem_singleton (ω * z)))
    have hid_N : ∀ N : ℕ, 1 ≤ N →
        g N z - g N (ω * z) = F z - cesaroAvg (circleRot α) N
          (fun t ↦ F ((‖ω * z‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) (ω * z).arg := by
      intro N hN1
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have htel : ∀ n ∈ Finset.Icc 1 N,
          ∑ k ∈ Finset.range n, F (ω ^ k * z) - ∑ k ∈ Finset.range n, F (ω ^ k * (ω * z)) =
            F z - F (ω ^ n * z) := fun n _ ↦ by
        rw [← Finset.sum_sub_distrib]
        simp_rw [fun k : ℕ ↦ show F (ω ^ k * z) - F (ω ^ k * (ω * z)) =
          F (ω ^ k * z) - F (ω ^ (k + 1) * z) by congr 2; rw [pow_succ]; ring]
        rw [Finset.sum_range_sub' (fun k ↦ F (ω ^ k * z)) n, pow_zero, one_mul]
      have hshift_sum : ∑ n ∈ Finset.Icc 1 N, F (ω ^ n * z) =
          ∑ k ∈ Finset.range N, F (ω ^ k * (ω * z)) :=
        Finset.sum_bij (fun n _ ↦ n - 1)
          (fun n hn ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
          (fun n₁ hn₁ n₂ hn₂ _ ↦ by simp only [Finset.mem_Icc] at hn₁ hn₂; omega)
          (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by
            simp only [Finset.mem_range] at hk; omega⟩, by omega⟩)
          (fun n hn ↦ by
            congr 1; conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1, pow_succ']
            ring)
      have hces_eq : cesaroAvg (circleRot α) N
          (fun t ↦ F ((‖ω * z‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) (ω * z).arg =
          ((N : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range N, F (ω ^ k * (ω * z)) := by
        simp only [cesaroAvg_apply, Complex.real_smul, koopman_iterate_apply, Complex.ofReal_inv,
          Complex.ofReal_natCast]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
        rw [exp_circleRot_iterate, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc,
          Complex.norm_mul_exp_arg_mul_I, show Complex.exp (↑((k : ℝ) * (2 * Real.pi * α)) *
            Complex.I) = ω ^ k by simp only [ω, ← Complex.exp_nat_mul]; congr 1; push_cast; ring,
          mul_comm]
      calc g N z - g N (ω * z)
          = ((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N, (∑ k ∈ Finset.range n, F (ω ^ k * z) -
              ∑ k ∈ Finset.range n, F (ω ^ k * (ω * z))) := by
            simp only [g, ← mul_sub, ← Finset.sum_sub_distrib]
        _ = ((N : ℝ)⁻¹ : ℂ) * ((N : ℂ) * F z - ∑ k ∈ Finset.range N, F (ω ^ k * (ω * z))) := by
            rw [Finset.sum_congr rfl htel, Finset.sum_sub_distrib, Finset.sum_const,
              Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hshift_sum]
        _ = F z - cesaroAvg (circleRot α) N
              (fun t ↦ F ((‖ω * z‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) (ω * z).arg := by
            rw [hces_eq, mul_sub, ← mul_assoc, Complex.ofReal_natCast,
              inv_mul_cancel₀ hN_ne, one_mul]
    have havg_lim := ((hardy_inner_circle_tendstoUniformly hα hF_diff (norm_nonneg (ω * z))
      (mem_ball_zero_iff.mp hwz)).tendsto_at (ω * z).arg).comp
      ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
    rw [hF0_zero] at havg_lim
    have hlim_rhs : Tendsto (fun j ↦ G_seq (φ j) z - G_seq (φ j) (ω * z)) atTop (nhds (F z)) := by
      have hsub := tendsto_const_nhds (x := F z) |>.sub havg_lim
      rw [sub_zero] at hsub
      exact hsub.congr fun j ↦ (hid_N (φ j + 1) (Nat.succ_pos _)).symm
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  obtain ⟨g_bd_lim, hg_per, hg_rad_lim⟩ := hardy_ae_radial_limit_of hr0 hr1 hG_diff hGH
  have hg_rot := hardy_rotate_pow hr0 α hG_diff hGH hg_rad_lim hg_per 1
  simp only [pow_one, Function.iterate_one] at hg_rot
  refine ⟨g_bd_lim, ⟨G, hG_diff, hGH, hg_rad_lim⟩, hg_per, ?_⟩
  filter_upwards [hf_rad, hg_rad_lim, hg_rot.2.2] with t htF htG htGw
  have hcongr_F : Tendsto (fun R : ℝ ↦ G ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) -
      G (ω * ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)) := by
    refine htF.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
    refine (hcob_ball ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ?_).symm
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.1.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hR.2
  exact tendsto_nhds_unique hcongr_F (htG.sub htGw)

/-- `Theorem \ref{sato2}` ($\Leftarrow$) with `Finset.range (N + 1)` indexing:
uniformly $L^r$-bounded double Birkhoff averages imply $f \in (I - T_\alpha)H^r(\mathbb{T})$. -/
theorem mem_hardyCoboundarySet_of_bddAbove_doubleBirkhoffSum' {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {α : ℝ} (hα : Irrational α) {f : ℝ → ℂ} (hf : MemCircleHardy r f)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hbdd : BddAbove (Set.range fun N : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi),
      ‖((N + 1 : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range n,
        (koopman (circleRot α))^[k] f t‖ ^ r)) :
    f ∈ hardyCoboundarySet (circleRot α) r := by
  obtain ⟨C, hC⟩ := hbdd
  refine mem_hardyCoboundarySet_of_bddAbove_doubleBirkhoffSum hr0 hr1 hα hf hf_per
    (C := 2 ^ r * C) fun N hN1 ↦ ?_
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hIco : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hid : ∀ t : ℝ, ‖((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range n,
        (koopman (circleRot α))^[k] f t‖ ^ r = (((N : ℝ) + 1) / N) ^ r *
      ‖((N + 1 : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range n,
        (koopman (circleRot α))^[k] f t‖ ^ r := fun t ↦ by
    have hst : ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t := by
      rw [hIco, Finset.sum_insert (by simp)]; simp
    rw [← hst, show ((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range n,
        (koopman (circleRot α))^[k] f t = ((((N : ℝ) + 1) / N : ℝ) : ℂ) * (((N + 1 : ℝ)⁻¹ : ℂ) *
          ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t) by
      push_cast; field_simp [hN_pos.ne', (by linarith : (N : ℝ) + 1 ≠ 0)],
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _)]
  simp_rw [hid, intervalIntegral.integral_const_mul]
  have hratio : (((N : ℝ) + 1) / N) ^ r ≤ 2 ^ r := Real.rpow_le_rpow (by positivity)
    (by rw [div_le_iff₀ hN_pos]; have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1; linarith) hr0.le
  exact mul_le_mul hratio (hC ⟨N, rfl⟩) (intervalIntegral.integral_nonneg Real.two_pi_pos.le
    fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)

/-- If $f \in (I - T_\alpha)H^r(\mathbb{T})$ ($0 < r < 1$) is $2\pi$-periodic, then its
Birkhoff sums have uniformly bounded $L^r(\mathbb{T})$ moments. -/
theorem remark_cob_birkhoff_of_mem_hardyCoboundarySet {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (α : ℝ) {f : ℝ → ℂ} (hf_per : Function.Periodic f (2 * Real.pi))
    (hf : f ∈ hardyCoboundarySet (circleRot α) r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r ≤ C := by
  obtain ⟨g, hg_m, hg_per, hg_ae⟩ := mem_hardyCoboundarySet_iff.mp hf
  have hg_lr := hardy_radial_memLr hr0 hg_m.choose_spec.1 hg_m.choose_spec.2.1 hg_m.choose_spec.2.2
  have hTg_per := hg_per.sub (periodic_koopman_circleRot hg_per α)
  have hg_int_nn : 0 ≤ ∫ t, ‖g t‖ ^ r ∂circleMeasure :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (norm_nonneg (g t)) r
  refine ⟨2 * (2 * Real.pi * ∫ t, ‖g t‖ ^ r ∂circleMeasure), by positivity, fun n _ ↦ ?_⟩
  have hall : ∀ᵐ t ∂circleMeasure, ∀ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t =
      (koopman (circleRot α))^[k] g t - (koopman (circleRot α))^[k + 1] g t :=
    (eventually_all_finset (Finset.range n)).mpr fun k _ ↦ by
      filter_upwards [ae_koopman_circleRot_congr (α := α) hf_per hTg_per hg_ae k] with t ht
      rw [ht, koopman_iterate_apply, Pi.sub_apply, koopman_apply, koopman_iterate_apply,
        koopman_iterate_apply, ← Function.iterate_succ_apply' (circleRot α) k t,
        Function.iterate_succ_apply]
  have hsum_ae : (fun t ↦ ‖∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r)
      =ᵐ[circleMeasure] fun t ↦ ‖g t - (koopman (circleRot α))^[n] g t‖ ^ r := by
    filter_upwards [hall] with t ht
    congr 2; rw [Finset.sum_congr rfl ht,
      Finset.sum_range_sub' (fun k ↦ (koopman (circleRot α))^[k] g t) n,
      Function.iterate_zero_apply]
  have hTn_m : ∀ m : ℕ, MemCircleHardy r ((koopman (circleRot α))^[m] g) := fun m ↦ by
    induction m with
    | zero => exact hg_m
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact memCircleHardy_koopman ih (periodic_koopman_circleRot_iterate hg_per α m) α
  have hTn_lr := hardy_radial_memLr hr0 (hTn_m n).choose_spec.1 (hTn_m n).choose_spec.2.1
    (hTn_m n).choose_spec.2.2
  have hTn_int : ∫ t, ‖(koopman (circleRot α))^[n] g t‖ ^ r ∂circleMeasure =
      ∫ t, ‖g t‖ ^ r ∂circleMeasure :=
    integral_norm_koopman_iterate_rpow (measurePreserving_circleRot α) hr0.le hg_lr n
  have hle_cm : ∫ t, ‖∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r ∂circleMeasure ≤
      2 * ∫ t, ‖g t‖ ^ r ∂circleMeasure := by
    rw [integral_congr_ae hsum_ae]
    calc ∫ t, ‖g t - (koopman (circleRot α))^[n] g t‖ ^ r ∂circleMeasure
        ≤ ∫ t, (‖g t‖ ^ r + ‖(koopman (circleRot α))^[n] g t‖ ^ r) ∂circleMeasure :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (hg_lr.2.add hTn_lr.2) (ae_of_all _ fun t ↦ by
              simpa only [sub_zero, zero_sub, norm_neg] using norm_sub_rpow_le (u := g t)
                (v := (0 : ℂ)) (w := (koopman (circleRot α))^[n] g t) hr0 hr1.le)
      _ = 2 * ∫ t, ‖g t‖ ^ r ∂circleMeasure := by
          rw [integral_add hg_lr.2 hTn_lr.2, hTn_int, two_mul]
  rw [integral_circleMeasure_real_eq, inv_mul_le_iff₀ Real.two_pi_pos] at hle_cm; linarith

private lemma remark_cob_properties_aux {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα : Irrational α) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hFH : Complex.InHardySpace r F) {f : ℝ → ℂ}
    (hf_rad : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)))
    (hf_per : Function.Periodic f (2 * Real.pi)) (hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r ≤ C) :
    (∃ g : ℝ → ℂ, MemLr circleMeasure r g ∧ Function.Periodic g (2 * Real.pi) ∧
      ∀ᵐ t ∂circleMeasure, f t = g t - koopman (circleRot α) g t) ∧
    TendstoLr circleMeasure r (cesaroAvg (circleRot α) · f) 0 ∧ F 0 = 0 := by
  obtain ⟨C, hC⟩ := hbdd
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨by rw [← measurePreserving_toU.map_eq, Measure.map_apply measurable_toU MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hf_lr := hardy_radial_memLr hr0 hF hFH hf_rad
  have hfU_lr := memLr_comp_fromU hf_lr
  have hbdd_U : BddAbove (Set.range fun n : ℕ ↦ ∫ s : UnitAddCircle,
      ‖∑ k ∈ Finset.range (n + 1), (koopman (rotU α))^[k] (f ∘ fromU) s‖ ^ r) := by
    refine ⟨(2 * Real.pi)⁻¹ * C, ?_⟩
    rintro _ ⟨n, rfl⟩; dsimp only
    have hmeas : AEStronglyMeasurable (fun s : UnitAddCircle ↦
        ‖∑ k ∈ Finset.range (n + 1), (koopman (rotU α))^[k] (f ∘ fromU) s‖ ^ r)
        (Measure.map toU circleMeasure) := measurePreserving_toU.map_eq.symm ▸
      (birkhoffSum_memLr (measurePreserving_rotU α) hr0 hr1.le hfU_lr n).2.aestronglyMeasurable
    rw [← measurePreserving_toU.map_eq, integral_map measurePreserving_toU.aemeasurable hmeas]
    have hcongr : ∫ t : ℝ,
        ‖∑ k ∈ Finset.range (n + 1), (koopman (rotU α))^[k] (f ∘ fromU) (toU t)‖ ^ r
        ∂circleMeasure =
        ∫ t : ℝ, ‖∑ k ∈ Finset.range (n + 1), (koopman (circleRot α))^[k] f t‖ ^ r
        ∂circleMeasure := integral_congr_ae (ae_of_all _ fun t ↦ by
      dsimp only; rw [birkhoffSum_circleRot_eq_rotU_toU (n + 1) hf_per t])
    rw [hcongr, integral_circleMeasure_real_eq]
    exact mul_le_mul_of_nonneg_left (hC (n + 1) (Nat.succ_pos n)) (by positivity)
  have hfU_cob := (mem_coboundarySet_iff_bddAbove_birkhoffSum (ergodic_rotU_of_irrational hα)
    hr0 hr1 hfU_lr).mpr hbdd_U
  have hf_cob_per : ∃ g : ℝ → ℂ, MemLr circleMeasure r g ∧ Function.Periodic g (2 * Real.pi) ∧
      ∀ᵐ t ∂circleMeasure, f t = g t - koopman (circleRot α) g t := by
    obtain ⟨gU, hgU_lr, hgU_ae⟩ := hfU_cob
    refine ⟨gU ∘ toU, memLr_comp_toU hgU_lr, fun t ↦ congrArg gU (toU_periodic t), ?_⟩
    filter_upwards [ae_pullback_toU hgU_ae] with t ht
    simpa only [Function.comp_apply, koopman_apply, toU_circleRot,
      periodic_comp_fromU_toU hf_per t] using ht
  have hf_cob : f ∈ coboundarySet (circleRot α) circleMeasure r := by
    obtain ⟨g, hg_lr, _, hg_ae⟩ := hf_cob_per
    exact ⟨g, hg_lr, hg_ae⟩
  have htend : TendstoLr circleMeasure r (cesaroAvg (circleRot α) · f) 0 :=
    tendstoLr_cesaroAvg_zero_of_mem_coboundary (measurePreserving_circleRot α) hr0 hr1 hf_cob
  exact ⟨hf_cob_per, htend,
    (hardy_eval_zero_invariant_of_tendstoLr hr0 hr1 hF hFH hf_rad hf_per htend).symm⟩

/-- If $0 < r < 1$, $\alpha$ is irrational, $f \in H^r(\mathbb{T})$ (represented by
$F \in H^r(\mathbb{D})$) is $2\pi$-periodic, and its Birkhoff sums have uniformly bounded
$L^r(\mathbb{T})$ moments, then $f \in (I - T_\alpha)L^r(\mathbb{T})$,
$M_n(T_\alpha)f \to 0$ in $L^r(\mathbb{T})$, and $F(0) = 0$. -/
theorem remark_cob_properties {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα : Irrational α) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hFH : Complex.InHardySpace r F) {f : ℝ → ℂ}
    (hf_rad : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)))
    (hf_per : Function.Periodic f (2 * Real.pi)) (hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r ≤ C) :
    f ∈ coboundarySet (circleRot α) circleMeasure r ∧
    TendstoLr circleMeasure r (cesaroAvg (circleRot α) · f) 0 ∧ F 0 = 0 := by
  obtain ⟨⟨g, hg_lr, _, hg_ae⟩, htend, hF0⟩ :=
    remark_cob_properties_aux hr0 hr1 hα hF hFH hf_rad hf_per hbdd
  exact ⟨⟨g, hg_lr, hg_ae⟩, htend, hF0⟩

/-- Companion to `remark_cob_properties`: the $L^r(\mathbb{T})$ coboundary witness $g$ in
`Remark \eqref{Cob}` can additionally be chosen $2\pi$-periodic. -/
theorem remark_cob_properties_periodic {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα : Irrational α) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hFH : Complex.InHardySpace r F) {f : ℝ → ℂ}
    (hf_rad : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)))
    (hf_per : Function.Periodic f (2 * Real.pi)) (hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r ≤ C) :
    (∃ g : ℝ → ℂ, MemLr circleMeasure r g ∧ Function.Periodic g (2 * Real.pi) ∧
      ∀ᵐ t ∂circleMeasure, f t = g t - koopman (circleRot α) g t) ∧
    TendstoLr circleMeasure r (cesaroAvg (circleRot α) · f) 0 ∧ F 0 = 0 :=
  remark_cob_properties_aux hr0 hr1 hα hF hFH hf_rad hf_per hbdd

end HardySatoAndCoboundaryRemark

end Papers.arxiv_2401_00567
