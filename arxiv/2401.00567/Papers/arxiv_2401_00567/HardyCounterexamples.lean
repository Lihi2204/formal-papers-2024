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

public import Papers.arxiv_2401_00567.HardyCobounded

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 3 Counterexamples and Boundary Refutations (`arXiv:2401.00567`, Section 3)

Formalizes the Section 3 boundary refutations (`Theorem \ref{Hp}`, `Corollary \ref{MET}` forward,
`Remark 1`, `Remark 4`, and Taylor partial sums) of el Houcein el Abdalaoui and Michael Lin under
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), together with the
non-vacuity witness `exists_irrational_and_r_in_Ioo`:
- `taylor_partial_sums_not_tendstoLr_one_sub_exp_inv`: refutes the Section 3 prose claim that
  Taylor partial sums converge in $L^r(\mathbb{T})$ for every $f \in H^r(\mathbb{D})$ ($0 < r < 1$).
- `refute_hardy_boundary_mean_ergodic_and_remark4`: refutes boundary `Theorem \ref{Hp}` and
  `Remark 4` for $g(t) = (1 - e^{it})^{-1}$ across all $0 < r < 1$ and irrational $\alpha$.
- `refute_hardy_met_forward_and_remark1`: refutes the forward implication of `Corollary \ref{MET}`
  and `Remark 1` for $f(t) = (1 - e^{it})^{-1} - 1$.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology Papers.arxiv_2401_00567

namespace Papers.arxiv_2401_00567

section RefutationsItemsOneToThree

/-- Refutation of the Section 3 prose claim (`main.tex` L670–672) that Taylor partial sums of
$f \in H^r(\mathbb{D})$ ($0 < r < 1$) converge in $L^r(\mathbb{T})$: for $g(z) = (1 - z)^{-1}$,
the boundary function $g_b(t) = (1 - e^{it})^{-1}$ lies in $H^r(\mathbb{T})$ while every Taylor
partial sum $\sum_{k=0}^n e^{ikt}$ stays at $L^r$-distance $\ge 2^{-r}$ from $g_b$. -/
theorem taylor_partial_sums_not_tendstoLr_one_sub_exp_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let g : ℝ → ℂ := fun t ↦ (1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹
    let P : ℕ → ℝ → ℂ := fun n t ↦
      ∑ k ∈ Finset.range (n + 1), Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)
    MemCircleHardy r g ∧ Function.Periodic g (2 * Real.pi) ∧
      (∀ n : ℕ, (2 : ℝ)⁻¹ ^ r ≤ lrDist circleMeasure r (P n) g) ∧
      ¬ TendstoLr circleMeasure r P g := by
  intro g P
  have hg_mem : MemCircleHardy r g := one_sub_exp_inv_memCircleHardy hr0 hr1
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by dsimp [g]; rw [exp_circle_periodic]
  have hdist_ge : ∀ n : ℕ, (2 : ℝ)⁻¹ ^ r ≤ lrDist circleMeasure r (P n) g := by
    intro n
    have hae : ∀ᵐ t : ℝ ∂circleMeasure, (2 : ℝ)⁻¹ ^ r ≤ ‖P n t - g t‖ ^ r := by
      filter_upwards [ae_exp_circle_ne_one] with t ht
      set z : ℂ := Complex.exp ((t : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr ht.symm
      have hP_eq : P n t = (1 - z ^ (n + 1)) / (1 - z) := by
        have hsum : P n t = ∑ k ∈ Finset.range (n + 1), z ^ k :=
          Finset.sum_congr rfl fun k _ ↦ by simp only [z, ← Complex.exp_nat_mul]; congr 1; ring
        rw [hsum, geom_sum_eq ht, show z ^ (n + 1) - 1 = -(1 - z ^ (n + 1)) by ring,
          show z - 1 = -(1 - z) by ring, neg_div_neg_eq]
      have hdiff : P n t - g t = -(z ^ (n + 1)) / (1 - z) := by
        dsimp [g]; rw [hP_eq, inv_eq_one_div]; ring
      have hlow : (2 : ℝ)⁻¹ ≤ ‖P n t - g t‖ := by
        rw [hdiff, norm_div, norm_neg, norm_pow, hz_norm, one_pow, one_div]
        exact inv_anti₀ (norm_pos_iff.mpr h1z)
          ((norm_sub_le 1 z).trans (by rw [norm_one, hz_norm]; norm_num))
      exact Real.rpow_le_rpow (by positivity) hlow hr0.le
    calc (2 : ℝ)⁻¹ ^ r = ∫ _ : ℝ, ((2 : ℝ)⁻¹ ^ r) ∂circleMeasure := by simp
      _ ≤ lrDist circleMeasure r (P n) g := by
          rw [lrDist_apply]
          have hP_cont : Continuous (P n) := by fun_prop
          have hP_mem : MemLr circleMeasure r (P n) := ⟨hP_cont.aestronglyMeasurable, by
            rw [circleMeasure_def]
            exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
              ((hP_cont.norm.rpow_const fun _ ↦ Or.inr hr0.le).intervalIntegrable _
                _)).smul_measure ENNReal.ofReal_ne_top⟩
          have hg_memLr : MemLr circleMeasure r g :=
            hardy_radial_memLr hr0 hg_mem.choose_spec.1 hg_mem.choose_spec.2.1
              hg_mem.choose_spec.2.2
          exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
            (hP_mem.sub hr0 hr1.le hg_memLr).2 hae
  refine ⟨hg_mem, hg_per, hdist_ge, fun htend ↦ ?_⟩
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r := Real.rpow_pos_of_pos (by norm_num) r
  have hle : (2 : ℝ)⁻¹ ^ r ≤ 0 :=
    ge_of_tendsto htend.tendsto_lrDist (Eventually.of_forall hdist_ge)
  linarith

/-- Non-vacuity witness for the standing assumptions $0 < r < 1$ and irrational $\alpha$. -/
theorem exists_irrational_and_r_in_Ioo :
    ∃ (α r : ℝ), Irrational α ∧ r ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sqrt 2, 1 / 2, irrational_sqrt_two, by norm_num⟩

private lemma one_sub_exp_inv_not_tendstoLr_const {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα : Irrational α)
    (hdist_ge : ∀ N : ℕ, 1 ≤ N →
      (2 : ℝ)⁻¹ ^ r ≤
        lrDist circleMeasure r
          (cesaroAvg (circleRot α) N (fun t ↦ (1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹)) 1) :
    let g : ℝ → ℂ := fun t ↦ (1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹
    ¬ ∃ a : ℂ, TendstoLr circleMeasure r (fun n ↦ cesaroAvg (circleRot α) n g) (fun _ ↦ a) := by
  intro g ⟨a, ha⟩
  let h : ℝ → ℂ := fun _ ↦ a
  have hh_mem : MemLr circleMeasure r h := memLr_const circleMeasure r a
  have hg_mem : MemCircleHardy r g := one_sub_exp_inv_memCircleHardy hr0 hr1
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by dsimp [g]; rw [exp_circle_periodic]
  have hcesaro_memLr := memLr_cesaroAvg_circleHardy hr0 hr1.le α hg_mem hg_per
  let gU : UnitAddCircle → ℂ := g ∘ fromU
  let hU : UnitAddCircle → ℂ := h ∘ fromU
  have hg_memLr : MemLr circleMeasure r g :=
    hardy_radial_memLr hr0 hg_mem.choose_spec.1 hg_mem.choose_spec.2.1 hg_mem.choose_spec.2.2
  have hgU_mem : MemLr volume r gU :=
    ⟨hg_memLr.1.comp_measurePreserving measurePreserving_fromU,
      by simpa [gU, Function.comp_def] using
        measurePreserving_fromU.integrable_comp_of_integrable hg_memLr.2⟩
  have hhU_mem : MemLr volume r hU := memLr_const volume r a
  have hces_eq : ∀ n s, cesaroAvg (rotU α) n gU s =
      cesaroAvg (circleRot α) n g (fromU s) := by
    intro n s; simp only [cesaroAvg_apply, koopman_iterate_apply, gU]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [g]; rw [toCircle_fromU, ← toCircle_toU, toU_circleRot_iterate, toU_fromU]
  have hcesU_mem : ∀ n, MemLr volume r (cesaroAvg (rotU α) n gU) := fun n ↦
    ⟨((hcesaro_memLr n).1.comp_measurePreserving measurePreserving_fromU).congr
      (ae_of_all _ fun s ↦ (hces_eq n s).symm),
      (measurePreserving_fromU.integrable_comp_of_integrable (hcesaro_memLr n).2).congr
        (ae_of_all _ fun s ↦ by dsimp only [Function.comp_def]; rw [hces_eq n s])⟩
  have htendU : TendstoLr volume r (fun n ↦ cesaroAvg (rotU α) n gU) hU := by
    refine tendstoLr_iff.mpr ⟨hhU_mem, Eventually.of_forall hcesU_mem,
      Eventually.of_forall fun n ↦ ((hcesU_mem n).sub hr0 hr1.le hhU_mem).2,
      ha.tendsto_lrDist.congr fun n ↦ ?_⟩
    simp only [lrDist_apply, hces_eq]
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ ‖cesaroAvg (circleRot α) n g t - h t‖ ^ r)
        circleMeasure :=
      (Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable
        ((hcesaro_memLr n).1.sub hh_mem.1).norm
    rw [← measurePreserving_fromU.map_eq,
      integral_map measurePreserving_fromU.aemeasurable
        (measurePreserving_fromU.map_eq.symm ▸ hm)]
    rfl
  obtain ⟨b, hb_U⟩ := tendstoLr_cesaroAvg_ae_const_of_ergodic (ergodic_rotU_of_irrational hα)
    hr0 hr1 hgU_mem hhU_mem htendU
  have hb_eq : h =ᵐ[circleMeasure] fun _ ↦ b := by
    filter_upwards [ae_pullback_toU hb_U, ae_fromU_toU] with t htu hft
    simpa [hU, hft] using htu
  have hb_mem : MemLr circleMeasure r (fun _ ↦ b) := memLr_const circleMeasure r b
  have htend_b : TendstoLr circleMeasure r (fun n ↦ cesaroAvg (circleRot α) n g)
      (fun _ ↦ b) :=
    tendstoLr_iff.mpr ⟨hb_mem, Eventually.of_forall hcesaro_memLr,
      Eventually.of_forall fun n ↦ ((hcesaro_memLr n).sub hr0 hr1.le hb_mem).2,
      ha.tendsto_lrDist.congr fun n ↦ lrDist_congr_ae EventuallyEq.rfl hb_eq⟩
  have hb1 : b = (1 - (0 : ℂ))⁻¹ :=
    hardy_eval_zero_invariant_of_tendstoLr hr0 hr1 one_sub_inv_diff
      (one_sub_inv_inHardySpace hr0 hr1) one_sub_inv_radial_lim hg_per htend_b
  rw [sub_zero, inv_one] at hb1; subst hb1
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r := Real.rpow_pos_of_pos (by norm_num) r
  have hle : (2 : ℝ)⁻¹ ^ r ≤ 0 :=
    ge_of_tendsto htend_b.tendsto_lrDist (eventually_ge_atTop 1 |>.mono fun N hN ↦ hdist_ge N hN)
  linarith

private lemma remark4_bad_prod_null : (volume.prod volume)
    (⋃ (k : ℕ) (m : ℤ), {p : ℝ × ℝ | (k : ℝ) * p.1 + p.2 = (m : ℝ)}) = 0 := by
  refine measure_iUnion_null fun k ↦ measure_iUnion_null fun m ↦ ?_
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | (k : ℝ) * p.1 + p.2 = (m : ℝ)}
  have hS_meas : MeasurableSet S :=
    measurableSet_eq_fun ((measurable_const.mul measurable_fst).add measurable_snd) measurable_const
  rw [Measure.prod_apply hS_meas]
  have hslice_zero : ∀ β : ℝ, volume (Prod.mk β ⁻¹' S) = 0 := fun β ↦ by
    have hslice : Prod.mk β ⁻¹' S = {(m : ℝ) - (k : ℝ) * β} := by
      ext x; simp only [mem_preimage, S, Set.mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hslice, measure_singleton]
  simp_rw [hslice_zero, lintegral_zero]

private lemma remark4_avg_lower (n : ℕ) (β x : ℝ) (hn1 : 1 ≤ n)
    (hgood : ∀ k : ℕ, ∀ m : ℤ, (k : ℝ) * β + x ≠ (m : ℝ)) :
    (1 / 2 : ℝ) ≤ ‖((n : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range n,
      (1 - Complex.exp (2 * Real.pi * ((k : ℝ) * β + x) * Complex.I))⁻¹ - 1‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hre_k : ∀ k : ℕ,
      ((1 - Complex.exp (2 * Real.pi * ((k : ℝ) * β + x) * Complex.I))⁻¹).re = 1 / 2 := fun k ↦ by
    have hne : Complex.exp (((2 * Real.pi * ((k : ℝ) * β + x) : ℝ) : ℂ) * Complex.I) ≠ 1 := by
      intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨m, hm⟩ := h1
      have him := congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sub_zero, Complex.intCast_im,
        Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
      exact hgood k m (mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith))
    simpa [Complex.ofReal_mul, Complex.ofReal_add, mul_assoc] using re_one_sub_exp_inv_eq_half hne
  have hre_avg : (((n : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range n,
      (1 - Complex.exp (2 * Real.pi * ((k : ℝ) * β + x) * Complex.I))⁻¹).re = 1 / 2 := by
    rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, ← Complex.reCLM_apply, map_sum]
    simp only [Complex.reCLM_apply]
    have hs : ∑ k ∈ Finset.range n,
        ((1 - Complex.exp (2 * Real.pi * ((k : ℝ) * β + x) * Complex.I))⁻¹).re =
        ∑ _k ∈ Finset.range n, (1 / 2 : ℝ) := Finset.sum_congr rfl fun k _ ↦ hre_k k
    rw [hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne']
  have h1 : (1 / 2 : ℝ) = |(((n : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range n,
      (1 - Complex.exp (2 * Real.pi * ((k : ℝ) * β + x) * Complex.I))⁻¹ - 1).re| := by
    rw [Complex.sub_re, Complex.one_re, hre_avg]; norm_num
  rw [h1]; exact Complex.abs_re_le_norm _

/-- Formal refutation of boundary `Theorem \ref{Hp}` and `Remark 4` (`main.tex` L691–695,
L1046–1068): for every $0 < r < 1$ and irrational $\alpha$, $g(t) = (1 - e^{it})^{-1}$ lies in
$H^r(\mathbb{T})$ and is $2\pi$-periodic, yet every Cesàro average $M_N(T_\alpha)g$ ($N \ge 1$)
stays at $L^r$-distance $\ge 2^{-r}$ from $1$, $(M_n(T_\alpha)g)$ fails to converge in
$L^r(\mathbb{T})$ to any constant, and the Remark 4 sets $E_{n,\alpha} \subseteq [0,1)$ and
$E_n \subseteq [0,1)^2$ have full Lebesgue measure $1$ and fail to converge to $1$ a.e. along
every strictly increasing subsequence. -/
theorem refute_hardy_boundary_mean_ergodic_and_remark4 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα : Irrational α) :
    let g : ℝ → ℂ := fun t ↦ (1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹
    MemCircleHardy r g ∧ Function.Periodic g (2 * Real.pi) ∧
      (∀ N : ℕ, 1 ≤ N →
        (2 : ℝ)⁻¹ ^ r ≤ lrDist circleMeasure r (cesaroAvg (circleRot α) N g) 1) ∧
      (¬ ∃ a : ℂ, TendstoLr circleMeasure r (fun n ↦ cesaroAvg (circleRot α) n g) (fun _ ↦ a)) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ n : ℕ, 1 ≤ n →
        let avg : ℕ → ℝ → ℝ → ℂ := fun m β x ↦
          ((m : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range m,
            (1 - Complex.exp (2 * Real.pi * ((k : ℝ) * β + x) * Complex.I))⁻¹
        let E_na : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | ε < ‖avg n α x - 1‖}
        let E_n : Set (ℝ × ℝ) :=
          {p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 | ε < ‖avg n p.1 p.2 - 1‖}
        volume E_na = 1 ∧ (volume.prod volume) E_n = 1) ∧
      (∀ n_sub : ℕ → ℕ, StrictMono n_sub →
        let avg : ℕ → ℝ → ℝ → ℂ := fun m β x ↦
          ((m : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range m,
            (1 - Complex.exp (2 * Real.pi * ((k : ℝ) * β + x) * Complex.I))⁻¹
        ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume).restrict
            (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1),
          ¬ Tendsto (fun j ↦ avg (n_sub j) p.1 p.2) atTop (nhds 1)) := by
  intro g
  have hg_mem : MemCircleHardy r g := one_sub_exp_inv_memCircleHardy hr0 hr1
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by dsimp [g]; rw [exp_circle_periodic]
  have hcesaro_memLr := memLr_cesaroAvg_circleHardy hr0 hr1.le α hg_mem hg_per
  have hdist_ge : ∀ N : ℕ, 1 ≤ N →
      (2 : ℝ)⁻¹ ^ r ≤ lrDist circleMeasure r (cesaroAvg (circleRot α) N g) 1 := by
    intro N hN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hae : ∀ᵐ t : ℝ ∂circleMeasure,
        (2 : ℝ)⁻¹ ^ r ≤ ‖cesaroAvg (circleRot α) N g t - 1‖ ^ r := by
      filter_upwards [ae_exp_circle_shift_ne_one α N] with t ht
      have hre : (cesaroAvg (circleRot α) N g t).re = 1 / 2 := by
        rw [cesaroAvg_apply, ← Complex.reCLM_apply, map_smul, map_sum, smul_eq_mul]
        have hs : ∑ k ∈ Finset.range N, Complex.reCLM ((koopman (circleRot α))^[k] g t) =
            ∑ _k ∈ Finset.range N, (1 / 2 : ℝ) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [Complex.reCLM_apply, koopman_iterate_apply]
            exact re_one_sub_exp_inv_eq_half (ht k hk)
        rw [hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hN_pos.ne']
      have hlow : (2 : ℝ)⁻¹ ≤ ‖cesaroAvg (circleRot α) N g t - 1‖ := by
        have h1 : (2 : ℝ)⁻¹ = |(cesaroAvg (circleRot α) N g t - (1 : ℂ)).re| := by
          rw [Complex.sub_re, Complex.one_re, hre]; norm_num
        rw [h1]; exact Complex.abs_re_le_norm _
      exact Real.rpow_le_rpow (by positivity) hlow hr0.le
    calc (2 : ℝ)⁻¹ ^ r = ∫ _ : ℝ, ((2 : ℝ)⁻¹ ^ r) ∂circleMeasure := by simp
      _ ≤ lrDist circleMeasure r (cesaroAvg (circleRot α) N g) 1 := by
          rw [lrDist_apply]
          exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
            ((hcesaro_memLr N).sub hr0 hr1.le (memLr_const circleMeasure r 1)).2 hae
  have hnot_tend := one_sub_exp_inv_not_tendstoLr_const hr0 hr1 hα hdist_ge
  have hremark4_vol : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ n : ℕ, 1 ≤ n →
      let avg : ℕ → ℝ → ℝ → ℂ := fun m β x ↦
        ((m : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range m,
          (1 - Complex.exp (2 * Real.pi * ((k : ℝ) * β + x) * Complex.I))⁻¹
      let E_na : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | ε < ‖avg n α x - 1‖}
      let E_n : Set (ℝ × ℝ) :=
        {p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 | ε < ‖avg n p.1 p.2 - 1‖}
      volume E_na = 1 ∧ (volume.prod volume) E_n = 1 := by
    intro ε hε n hn1 avg E_na E_n
    have havg_meas_x : Measurable (fun x : ℝ ↦ avg n α x) :=
      measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        (measurable_const.sub (Complex.continuous_exp.measurable.comp (by fun_prop))).inv)
    have hEna_meas : MeasurableSet E_na :=
      measurableSet_Ico.inter (measurableSet_lt measurable_const (havg_meas_x.sub_const 1).norm)
    have hdiff_null : volume (Set.Ico (0 : ℝ) 1 \ E_na) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_)
        (measure_iUnion_null fun (k : ℕ) ↦ measure_iUnion_null fun (m : ℤ) ↦
          measure_singleton ((m : ℝ) - (k : ℝ) * α))
      by_contra hgood; simp only [mem_iUnion, mem_singleton_iff, not_exists] at hgood
      exact hx.2 ⟨hx.1, hε.2.trans_le
        (remark4_avg_lower n α x hn1 fun k m hkm ↦ hgood k m (by linarith))⟩
    have hvol_na : volume E_na = 1 := by
      have h1 := measure_inter_add_sdiff (μ := volume) (Set.Ico (0 : ℝ) 1) hEna_meas
      rw [inter_comm, inter_eq_left.mpr (show E_na ⊆ Set.Ico 0 1 from fun _ hx ↦ hx.1),
        hdiff_null, add_zero] at h1
      simpa using h1
    have havg_meas_p : Measurable (fun p : ℝ × ℝ ↦ avg n p.1 p.2) :=
      measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        (measurable_const.sub (Complex.continuous_exp.measurable.comp (by fun_prop))).inv)
    have hEn_meas : MeasurableSet E_n :=
      (measurableSet_Ico.prod measurableSet_Ico).inter
        (measurableSet_lt measurable_const (havg_meas_p.sub_const 1).norm)
    have hdiff_p_null : (volume.prod volume)
        ((Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) \ E_n) = 0 := by
      refine measure_mono_null (fun p hp ↦ ?_) remark4_bad_prod_null
      by_contra hgood; simp only [mem_iUnion, Set.mem_ofPred_eq, not_exists] at hgood
      exact hp.2 ⟨hp.1, hε.2.trans_le (remark4_avg_lower n p.1 p.2 hn1 hgood)⟩
    have hvol_n : (volume.prod volume) E_n = 1 := by
      have h1 := measure_inter_add_sdiff (μ := volume.prod volume)
        (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) hEn_meas
      rw [inter_comm, inter_eq_left.mpr
          (show E_n ⊆ Set.Ico 0 1 ×ˢ Set.Ico 0 1 from fun _ hx ↦ hx.1),
        hdiff_p_null, add_zero, Measure.prod_prod] at h1
      simpa using h1
    exact ⟨hvol_na, hvol_n⟩
  have hremark4_div : ∀ n_sub : ℕ → ℕ, StrictMono n_sub →
      let avg : ℕ → ℝ → ℝ → ℂ := fun m β x ↦
        ((m : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range m,
          (1 - Complex.exp (2 * Real.pi * ((k : ℝ) * β + x) * Complex.I))⁻¹
      ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1),
        ¬ Tendsto (fun j ↦ avg (n_sub j) p.1 p.2) atTop (nhds 1) := by
    intro n_sub hmono avg
    have hae_bad : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
        p ∉ ⋃ (k : ℕ) (m : ℤ), {p : ℝ × ℝ | (k : ℝ) * p.1 + p.2 = (m : ℝ)} := by
      rw [ae_iff]; convert remark4_bad_prod_null using 2; ext p; simp
    filter_upwards [ae_restrict_of_ae hae_bad] with p hp htend
    simp only [mem_iUnion, Set.mem_ofPred_eq, not_exists] at hp
    have hnorm : Tendsto (fun j ↦ ‖avg (n_sub j) p.1 p.2 - 1‖) atTop (nhds 0) := by
      simpa using (htend.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
    have h1 : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto hnorm (eventually_ge_atTop 1 |>.mono fun j hj ↦
      remark4_avg_lower (n_sub j) p.1 p.2 (hj.trans (hmono.id_le j)) hp)
    norm_num at h1
  exact ⟨hg_mem, hg_per, hdist_ge, hnot_tend, hremark4_vol, hremark4_div⟩

private lemma one_sub_exp_inv_sub_one_inHardycoboundaryClosure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα : Irrational α) :
    InHardycoboundaryClosure (circleRot α) r
      (fun t ↦ (1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹ - 1) := by
  let f : ℝ → ℂ := fun t ↦ (1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹ - 1
  have hf_mem : MemCircleHardy r f :=
    memCircleHardy_sub hr1.le (one_sub_exp_inv_memCircleHardy hr0 hr1) (memCircleHardy_const hr0 1)
  have hf_memLr : MemLr circleMeasure r f :=
    hardy_radial_memLr hr0 hf_mem.choose_spec.1 hf_mem.choose_spec.2.1 hf_mem.choose_spec.2.2
  refine ⟨hf_memLr, fun ε hε ↦ ?_⟩
  have hF_diff := one_sub_inv_diff.sub (differentiableOn_const 1)
  have hF_H : Complex.InHardySpace r (fun z : ℂ ↦ (1 - z)⁻¹ - 1) :=
    (one_sub_inv_inHardySpace hr0 hr1).sub_const 1
  have hF_rad : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ (1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹ - 1)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)) := by
    filter_upwards [one_sub_inv_radial_lim] with t ht
    simpa [f] using ht.sub tendsto_const_nhds
  have hrad := hardy_radial_tendstoLr hr0 hr1 hF_diff hF_H hF_rad
  obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hrad (ε / 2) (half_pos hε)
  set R : ℝ := max (1 / 2) (1 - δ / 2)
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR1 : R < 1 := max_lt (by norm_num) (sub_lt_self _ (half_pos hδ0))
  have hdist_R : dist R 1 < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hR1)]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  have hrad_R : lrDist circleMeasure r
      (fun t ↦ (1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹ - 1) f < ε / 2 := by
    have h1 := hδ hR1 hdist_R
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (lrDist_nonneg _ _ _ _)] at h1
  have htail_lim : Tendsto (fun K : ℕ ↦ (R ^ (K + 1) / (1 - R)) ^ r) atTop (nhds 0) := by
    have hpow : Tendsto (fun K : ℕ ↦ R ^ (K + 1) / (1 - R)) atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hR0.le hR1).comp
        (tendsto_add_atTop_nat 1)).div_const (1 - R)
    simpa [Real.zero_rpow hr0.ne'] using hpow.rpow_const (Or.inr hr0.le)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
  have hK_bound : (R ^ (K + 1) / (1 - R)) ^ r < ε / 2 := by
    have h1 := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg
      (div_nonneg (pow_nonneg hR0.le _) (sub_nonneg.mpr hR1.le)) r)] at h1
  let ω : ℂ := Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)
  have hωk_ne : ∀ k : ℕ, 1 ≤ k → 1 - ω ^ k ≠ 0 := fun k hk h0 ↦ by
    have h1 : ω ^ k = 1 := (sub_eq_zero.mp h0).symm
    rw [show ω ^ k = Complex.exp (((k : ℝ) * (2 * Real.pi * α) : ℝ) * Complex.I) from by
      simp only [ω, ← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1; have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sub_zero, Complex.intCast_im,
      Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine hα ⟨(m : ℚ) / (k : ℚ), ?_⟩
    push_cast; rw [div_eq_iff hk_ne]
    apply mul_left_cancel₀ Real.two_pi_pos.ne'
    linarith
  let coeff : ℕ → ℂ := fun k ↦ (R : ℂ) ^ (k + 1) / (1 - ω ^ (k + 1))
  let g_K : ℝ → ℂ := fun t ↦
    ∑ k ∈ Finset.range K, coeff k * Complex.exp (((k + 1 : ℕ) : ℂ) * (t : ℂ) * Complex.I)
  let P_K : ℝ → ℂ := fun t ↦
    ∑ k ∈ Finset.range K,
      (R : ℂ) ^ (k + 1) * Complex.exp (((k + 1 : ℕ) : ℂ) * (t : ℂ) * Complex.I)
  have hgK_mem : MemCircleHardy r g_K := by
    have hind : ∀ M : ℕ, MemCircleHardy r (fun t ↦ ∑ k ∈ Finset.range M,
        coeff k * Complex.exp (((k + 1 : ℕ) : ℂ) * (t : ℂ) * Complex.I)) := by
      intro M; induction M with
      | zero => simpa using memCircleHardy_const hr0 0
      | succ M ih =>
          have heq : (fun t : ℝ ↦ ∑ k ∈ Finset.range (M + 1),
              coeff k * Complex.exp (((k + 1 : ℕ) : ℂ) * (t : ℂ) * Complex.I)) =
              (fun t : ℝ ↦ ∑ k ∈ Finset.range M,
                coeff k * Complex.exp (((k + 1 : ℕ) : ℂ) * (t : ℂ) * Complex.I)) +
              fun t : ℝ ↦ coeff M * Complex.exp (((M + 1 : ℕ) : ℂ) * (t : ℂ) * Complex.I) := by
            ext t; exact Finset.sum_range_succ _ M
          rw [heq]; exact memCircleHardy_add hr1.le ih
            (memCircleHardy_smul (coeff M) (memCircleHardy_exp_nat hr0 (M + 1)))
    exact hind K
  have hgK_per : Function.Periodic g_K (2 * Real.pi) := fun t ↦ by
    refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    rw [show ((k + 1 : ℕ) : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (k + 1 : ℕ) * (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) by ring,
      Complex.exp_nat_mul, exp_circle_periodic, ← Complex.exp_nat_mul]
    congr 1; ring
  have hPK_eq : ∀ t : ℝ, P_K t = g_K t - koopman (circleRot α) g_K t := fun t ↦ by
    rw [koopman_apply, periodic_comp_circleRot hgK_per α t]
    simp only [P_K, g_K, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp :
        Complex.exp (((k + 1 : ℕ) : ℂ) * ((t + 2 * Real.pi * α : ℝ) : ℂ) * Complex.I) =
          ω ^ (k + 1) * Complex.exp (((k + 1 : ℕ) : ℂ) * (t : ℂ) * Complex.I) := by
      rw [show ((k + 1 : ℕ) : ℂ) * ((t + 2 * Real.pi * α : ℝ) : ℂ) * Complex.I =
        (k + 1 : ℕ) * (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) +
          ((k + 1 : ℕ) : ℂ) * (t : ℂ) * Complex.I by push_cast; ring, Complex.exp_add,
        Complex.exp_nat_mul]
    rw [hexp]; have hne0 := hωk_ne (k + 1) (Nat.succ_pos k)
    dsimp [coeff]; field_simp [hne0]
  have hPK_mem : P_K ∈ hardyCoboundarySet (circleRot α) r :=
    ⟨g_K, hgK_mem, hgK_per, ae_of_all _ hPK_eq⟩
  have hR_PK_dist : lrDist circleMeasure r
      (fun t ↦ (1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹ - 1) P_K < ε / 2 := by
    have hpt : ∀ t : ℝ,
        ‖((1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹ - 1) - P_K t‖ ^ r ≤
          (R ^ (K + 1) / (1 - R)) ^ r := fun t ↦ by
      set z : ℂ := (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1z : 1 - z ≠ 0 := fun h0 ↦ by
        have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
        linarith [show ‖z‖ < 1 from hz_norm ▸ hR1, show ‖z‖ = 1 by rw [hz1, norm_one]]
      have hPK_z : P_K t = ∑ k ∈ Finset.range K, z ^ (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ by
          simp only [z, mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
      have hgeom : 1 + P_K t = (1 - z ^ (K + 1)) / (1 - z) := by
        rw [hPK_z,
          show 1 + ∑ k ∈ Finset.range K, z ^ (k + 1) =
            ∑ k ∈ Finset.range (K + 1), z ^ k by
            rw [Finset.sum_range_succ', add_comm]; simp [pow_zero],
          geom_sum_eq (fun h1 ↦ h1z (by rw [h1, sub_self])),
          show z ^ (K + 1) - 1 = -(1 - z ^ (K + 1)) by ring,
          show z - 1 = -(1 - z) by ring, neg_div_neg_eq]
      have hdiff : ((1 - z)⁻¹ - 1) - P_K t = z ^ (K + 1) / (1 - z) := by
        rw [sub_sub, hgeom, inv_eq_one_div]; ring
      have hnorm_le : ‖((1 - z)⁻¹ - 1) - P_K t‖ ≤ R ^ (K + 1) / (1 - R) := by
        rw [hdiff, norm_div, norm_pow, hz_norm]
        exact div_le_div_of_nonneg_left (pow_nonneg hR0.le _) (sub_pos.mpr hR1)
          (by have := norm_sub_norm_le (1 : ℂ) z; rwa [norm_one, hz_norm] at this)
      exact Real.rpow_le_rpow (norm_nonneg _) hnorm_le hr0.le
    calc lrDist circleMeasure r
          (fun t ↦ (1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹ - 1) P_K
        ≤ ∫ _ : ℝ, (R ^ (K + 1) / (1 - R)) ^ r ∂circleMeasure := by
          rw [lrDist_apply]
          exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (integrable_const _) (ae_of_all _ hpt)
      _ = (R ^ (K + 1) / (1 - R)) ^ r := by simp
      _ < ε / 2 := hK_bound
  have hFR_mem : MemLr circleMeasure r
      (fun t ↦ (1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹ - 1) := by
    have hne : ∀ t : ℝ, 1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := fun t h0 ↦ by
      have h1 : (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm h1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at hn; linarith
    have hcont : Continuous fun t : ℝ ↦
        (1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹ - 1 := by fun_prop
    refine ⟨hcont.aestronglyMeasurable, ?_⟩; rw [circleMeasure_def]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      ((hcont.norm.rpow_const fun _ ↦ Or.inr hr0.le).intervalIntegrable _ _)).smul_measure
      ENNReal.ofReal_ne_top
  have hPK_memLr : MemLr circleMeasure r P_K := by
    have hcont : Continuous P_K := by fun_prop
    refine ⟨hcont.aestronglyMeasurable, ?_⟩; rw [circleMeasure_def]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      ((hcont.norm.rpow_const fun _ ↦ Or.inr hr0.le).intervalIntegrable _ _)).smul_measure
      ENNReal.ofReal_ne_top
  have htri := lrDist_triangle hr0 hr1.le (hf_memLr.sub hr0 hr1.le hFR_mem).2
    (hFR_mem.sub hr0 hr1.le hPK_memLr).2
  rw [lrDist_comm] at hrad_R
  exact ⟨P_K, hPK_mem, (hf_memLr.sub hr0 hr1.le hPK_memLr).2, lt_of_le_of_lt htri (by linarith)⟩

/-- Formal refutation of `Corollary \ref{MET}` ($\Rightarrow$) and `Remark 1` (`main.tex`
L801–807, L1016–1017): for every $0 < r < 1$ and irrational $\alpha$, $f(t) = (1 - e^{it})^{-1} - 1$
lies in $H^r(\mathbb{T})$, is $2\pi$-periodic, and belongs to
$\overline{(I - T_\alpha)H^r(\mathbb{T})}$, yet $(M_N(T_\alpha)f)$ stays at $L^r$-distance
$\ge 2^{-r}$ from $0$ for all $N \ge 1$, fails to converge to $0$ in $L^r(\mathbb{T})$, and
satisfies $\liminf_{n\to\infty} |M_n(T_\alpha)f| \ge 1/2$ a.e. on $\mathbb{T}$. -/
theorem refute_hardy_met_forward_and_remark1 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα : Irrational α) :
    let f : ℝ → ℂ := fun t ↦ (1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹ - 1
    MemCircleHardy r f ∧ Function.Periodic f (2 * Real.pi) ∧
      InHardycoboundaryClosure (circleRot α) r f ∧
      (∀ N : ℕ, 1 ≤ N → (2 : ℝ)⁻¹ ^ r ≤ lrDist circleMeasure r (cesaroAvg (circleRot α) N f) 0) ∧
      (¬ TendstoLr circleMeasure r (fun n ↦ cesaroAvg (circleRot α) n f) 0) ∧
      (∀ᵐ t : ℝ ∂circleMeasure,
        (1 / 2 : ℝ) ≤ Filter.liminf (fun n ↦ ‖cesaroAvg (circleRot α) n f t‖) atTop) := by
  intro f
  have hg_mem : MemCircleHardy r (fun t ↦ (1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹) :=
    one_sub_exp_inv_memCircleHardy hr0 hr1
  have hf_mem : MemCircleHardy r f := memCircleHardy_sub hr1.le hg_mem (memCircleHardy_const hr0 1)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun t ↦ by dsimp [f]; rw [exp_circle_periodic]
  have hf_clos : InHardycoboundaryClosure (circleRot α) r f :=
    one_sub_exp_inv_sub_one_inHardycoboundaryClosure hr0 hr1 hα
  have hcesaro_memLr := memLr_cesaroAvg_circleHardy hr0 hr1.le α hf_mem hf_per
  have hae_lower : ∀ n : ℕ, 1 ≤ n →
      ∀ᵐ t : ℝ ∂circleMeasure, (1 / 2 : ℝ) ≤ ‖cesaroAvg (circleRot α) n f t‖ := by
    intro n hn1; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    filter_upwards [ae_exp_circle_shift_ne_one α n] with t ht
    have hre : (cesaroAvg (circleRot α) n f t).re = -(1 / 2) := by
      rw [cesaroAvg_apply, ← Complex.reCLM_apply, map_smul, map_sum, smul_eq_mul]
      have hs : ∑ k ∈ Finset.range n, Complex.reCLM ((koopman (circleRot α))^[k] f t) =
          ∑ _k ∈ Finset.range n, (-(1 / 2 : ℝ)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Complex.reCLM_apply, koopman_iterate_apply]
          dsimp [f]; rw [re_one_sub_exp_inv_eq_half (ht k hk)]
          norm_num
      rw [hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne']
    have h1 : (1 / 2 : ℝ) = |(cesaroAvg (circleRot α) n f t).re| := by rw [hre]; norm_num
    rw [h1]; exact Complex.abs_re_le_norm _
  have hdist_ge : ∀ N : ℕ, 1 ≤ N →
      (2 : ℝ)⁻¹ ^ r ≤ lrDist circleMeasure r (cesaroAvg (circleRot α) N f) 0 := by
    intro N hN1
    have hae : ∀ᵐ t : ℝ ∂circleMeasure,
        (2 : ℝ)⁻¹ ^ r ≤ ‖cesaroAvg (circleRot α) N f t - 0‖ ^ r := by
      filter_upwards [hae_lower N hN1] with t ht
      rw [sub_zero]; exact Real.rpow_le_rpow (by positivity) (by linarith) hr0.le
    calc (2 : ℝ)⁻¹ ^ r = ∫ _ : ℝ, ((2 : ℝ)⁻¹ ^ r) ∂circleMeasure := by simp
      _ ≤ lrDist circleMeasure r (cesaroAvg (circleRot α) N f) 0 := by
          rw [lrDist_apply]
          exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
            (by simpa using (hcesaro_memLr N).2) hae
  have hnot_tend : ¬ TendstoLr circleMeasure r (fun n ↦ cesaroAvg (circleRot α) n f) 0 := by
    intro htend
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r := Real.rpow_pos_of_pos (by norm_num) r
    have hle : (2 : ℝ)⁻¹ ^ r ≤ 0 :=
      ge_of_tendsto htend.tendsto_lrDist (eventually_ge_atTop 1 |>.mono fun N hN ↦ hdist_ge N hN)
    linarith
  have hliminf : ∀ᵐ t : ℝ ∂circleMeasure,
      (1 / 2 : ℝ) ≤ Filter.liminf (fun n ↦ ‖cesaroAvg (circleRot α) n f t‖) atTop := by
    have hall : ∀ᵐ t : ℝ ∂circleMeasure,
        ∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) ≤ ‖cesaroAvg (circleRot α) n f t‖ := by
      rw [ae_all_iff]; intro n; by_cases hn1 : 1 ≤ n
      · filter_upwards [hae_lower n hn1] with t ht _; exact ht
      · exact ae_of_all _ fun _ h ↦ absurd h hn1
    filter_upwards [hall, cobounded_cesaroAvg_ae hα] with t ht hc
    exact Filter.le_liminf_of_le hc (eventually_ge_atTop 1 |>.mono fun n hn ↦ ht n hn)
  exact ⟨hf_mem, hf_per, hf_clos, hdist_ge, hnot_tend, hliminf⟩

end RefutationsItemsOneToThree

end Papers.arxiv_2401_00567
