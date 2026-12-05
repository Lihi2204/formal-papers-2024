module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_18614.KernelMeasures

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Kinetic Lévy Processes and Characteristic Function Formula

Kinetic phase-space trajectory functionals and Lemma 2.1
for Haojie Hou and Xicheng Zhang, *"Heat kernel estimates for nonlocal kinetic operators"*
(`arXiv:2410.18614`), proved in Lean with standard Lean axioms. The canonical càdlàg compound
Poisson process appears in `CompoundPoissonKinetic.lean` and the small-jump Lévy–Itô splitting
appears in `LevyItoSplitting.lean`.

## Main declarations

* **Kinetic trajectory functional**: `kineticPath`, `kineticPathFrom`, `phasePos_kineticPath`,
  `phaseVel_kineticPath`, `kineticPathFrom_zero_left`, `kineticPath_add`, `kineticPath_sub`,
  `kineticPath_smul`, `kineticPath_rescaled`.
* **Characteristic function of kinetic Lévy trajectories (Lemma 2.1)**:
  `ae_eq_zero_at_zero_of_hasCharExponent`, `integral_exp_sub_of_hasCharExponent`,
  `intervalIntegrable_of_isCadlag`, `charFun_kineticPath_of_hasCharExponent`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.1 & Section 1.3: kinetic trajectories `(1.10)`–`(1.11)` and
    scaling `(MC1)` / `(Scaling)`.
  * Section 2: Lemma 2.1.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

/-! ### Kinetic trajectory functional (`\label{DQ2}`, equations (1.10)–(1.11)) -/

section KineticPath

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- Kinetic phase-space trajectory $Z_t = (\int_0^t L_s\,ds, L_t)$ starting at the origin. -/
@[expose] def kineticPath (L : ℝ → Ed) (t : ℝ) : PhaseSpace d :=
  phaseVec (∫ s in (0 : ℝ)..t, L s) (L t)

/-- Kinetic phase-space trajectory $Z_t(z_0) = \theta_t(z_0) + Z_t$ starting from
$z_0 = (x_0, v_0) \in \mathbb{R}^{2d}$. -/
@[expose] def kineticPathFrom (z₀ : PhaseSpace d) (L : ℝ → Ed) (t : ℝ) : PhaseSpace d :=
  galileanShift t z₀ + kineticPath L t

theorem kineticPath_def (L : ℝ → Ed) (t : ℝ) :
    kineticPath L t = phaseVec (∫ s in (0 : ℝ)..t, L s) (L t) := rfl

theorem kineticPathFrom_def (z₀ : PhaseSpace d) (L : ℝ → Ed) (t : ℝ) :
    kineticPathFrom z₀ L t = galileanShift t z₀ + kineticPath L t := rfl

@[simp, grind =] theorem phasePos_kineticPath (L : ℝ → Ed) (t : ℝ) :
    phasePos (kineticPath L t) = ∫ s in (0 : ℝ)..t, L s := rfl

@[simp, grind =] theorem phaseVel_kineticPath (L : ℝ → Ed) (t : ℝ) :
    phaseVel (kineticPath L t) = L t := rfl

@[simp, grind =] theorem phasePos_kineticPathFrom (z₀ : PhaseSpace d) (L : ℝ → Ed) (t : ℝ) :
    phasePos (kineticPathFrom z₀ L t) = phasePos z₀ + t • phaseVel z₀ + ∫ s in (0 : ℝ)..t, L s :=
  rfl

@[simp, grind =] theorem phaseVel_kineticPathFrom (z₀ : PhaseSpace d) (L : ℝ → Ed) (t : ℝ) :
    phaseVel (kineticPathFrom z₀ L t) = phaseVel z₀ + L t := rfl

@[simp, grind =] theorem kineticPathFrom_zero_left (L : ℝ → Ed) (t : ℝ) :
    kineticPathFrom 0 L t = kineticPath L t := by
  ext <;> simp

@[simp, grind =] theorem kineticPath_zero_time (L : ℝ → Ed) :
    kineticPath L 0 = phaseVec 0 (L 0) := by
  ext <;> simp

@[simp, grind =] theorem kineticPathFrom_zero_time (z₀ : PhaseSpace d) (L : ℝ → Ed) :
    kineticPathFrom z₀ L 0 = phaseVec (phasePos z₀) (phaseVel z₀ + L 0) := by
  ext <;> simp

/-- Additivity of `kineticPath` for interval-integrable velocity paths. -/
theorem kineticPath_add {L₁ L₂ : ℝ → Ed} {t : ℝ}
    (h₁ : IntervalIntegrable L₁ volume 0 t) (h₂ : IntervalIntegrable L₂ volume 0 t) :
    kineticPath (fun s ↦ L₁ s + L₂ s) t = kineticPath L₁ t + kineticPath L₂ t := by
  ext
  · simp [intervalIntegral.integral_add h₁ h₂]
  · simp

/-- Subtractivity of `kineticPath` for interval-integrable velocity paths. -/
theorem kineticPath_sub {L₁ L₂ : ℝ → Ed} {t : ℝ}
    (h₁ : IntervalIntegrable L₁ volume 0 t) (h₂ : IntervalIntegrable L₂ volume 0 t) :
    kineticPath (fun s ↦ L₁ s - L₂ s) t = kineticPath L₁ t - kineticPath L₂ t := by
  ext
  · simp [intervalIntegral.integral_sub h₁ h₂]
  · simp

/-- Scalar homogeneity of `kineticPath`. -/
theorem kineticPath_smul (c : ℝ) (L : ℝ → Ed) (t : ℝ) :
    kineticPath (fun s ↦ c • L s) t = c • kineticPath L t := by
  ext
  · simp [intervalIntegral.integral_smul]
  · simp

/-- Anisotropic kinetic rescaling identity
$\mathbb{T}_\lambda^\alpha Z_{\lambda t}(L) = Z_t(\lambda^{-1/\alpha} L_{\lambda \cdot})$
for $\lambda > 0$. -/
theorem kineticPath_rescaled (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (L : ℝ → Ed) (t : ℝ) :
    kineticScale α lam (kineticPath L (lam * t)) =
      kineticPath (fun s ↦ lam ^ (-(1 / α)) • L (lam * s)) t := by
  apply phaseSpace_ext
  · simp only [phasePos_kineticScale, phasePos_kineticPath, intervalIntegral.integral_smul]
    have hsub : ∫ u in (0 : ℝ)..(lam * t), L u = lam • ∫ s in (0 : ℝ)..t, L (lam * s) := by
      rw [intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := t) (f := L) hlam.ne',
        mul_zero, smul_inv_smul₀ hlam.ne']
    have hcoef : lam ^ (-(1 / α) - 1) * lam = lam ^ (-(1 / α)) := by
      calc lam ^ (-(1 / α) - 1) * lam
          = lam ^ (-(1 / α) - 1) * lam ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = lam ^ (-(1 / α) - 1 + 1) := by rw [Real.rpow_add hlam]
        _ = lam ^ (-(1 / α)) := by ring_nf
    rw [hsub, ← smul_assoc, smul_eq_mul, hcoef]
  · simp

end KineticPath

/-! ### Characteristic function of kinetic Lévy trajectories (Lemma 2.1) -/

section Lemma21

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- Any process `L` satisfying `HasCharExponent P L ψ` vanishes $P$-a.e. at time $t = 0$. -/
theorem ae_eq_zero_at_zero_of_hasCharExponent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → Ed} {ψ : Ed → ℂ} (hL_char : HasCharExponent P L ψ)
    (hL0_meas : Measurable (L 0)) :
    L 0 =ᵐ[P] 0 := by
  have : IsProbabilityMeasure P := hL_char.1
  have hcos_one : ∀ u : Ed, ∀ᵐ ω ∂P, Real.cos ⟪u, L 0 ω⟫ = 1 := by
    intro u
    have hchar := hL_char.2 le_rfl u
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero] at hchar
    have hmeas_u : Measurable (fun ω ↦ ⟪u, L 0 ω⟫) :=
      (continuous_const.inner continuous_id).measurable.comp hL0_meas
    have hint_cos : Integrable (fun ω ↦ Real.cos ⟪u, L 0 ω⟫) P :=
      Integrable.of_bound (Real.continuous_cos.measurable.comp hmeas_u).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    have hint_diff : Integrable (fun ω ↦ 1 - Real.cos ⟪u, L 0 ω⟫) P :=
      (integrable_const (1 : ℝ)).sub hint_cos
    have hint_exp : Integrable (fun ω ↦ Complex.exp (Complex.I * (⟪u, L 0 ω⟫ : ℂ))) P := by
      refine Integrable.of_bound
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)))).measurable.comp hL0_meas).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ ?_)
      change ‖Complex.exp (Complex.I * (⟪u, L 0 ω⟫ : ℂ))‖ ≤ 1
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hre : ∫ ω, Real.cos ⟪u, L 0 ω⟫ ∂P = 1 := by
      have hre_comm : (∫ ω, Complex.exp (Complex.I * (⟪u, L 0 ω⟫ : ℂ)) ∂P).re =
          ∫ ω, (Complex.exp (Complex.I * (⟪u, L 0 ω⟫ : ℂ))).re ∂P := by
        simpa using (Complex.reCLM.integral_comp_comm hint_exp).symm
      have h1 := congrArg Complex.re hchar
      rw [hre_comm, Complex.one_re] at h1
      simpa [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] using h1
    have hdiff_zero : ∫ ω, (1 - Real.cos ⟪u, L 0 ω⟫) ∂P = 0 := by
      rw [integral_sub (integrable_const (1 : ℝ)) hint_cos, integral_const, probReal_univ,
        one_smul, hre, sub_self]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun ω ↦ sub_nonneg.2 (Real.cos_le_one _)) hint_diff).1 hdiff_zero
    filter_upwards [hae0] with ω hω
    change 1 - Real.cos ⟪u, L 0 ω⟫ = 0 at hω
    linarith
  have hcoord : ∀ i : Fin d, ∀ᵐ ω ∂P, L 0 ω i = 0 := by
    intro i
    let eᵢ : Ed := EuclideanSpace.single i 1
    filter_upwards [hcos_one eᵢ, hcos_one (Real.sqrt 2 • eᵢ)] with ω h1 h2
    have hinner1 : ⟪eᵢ, L 0 ω⟫ = L 0 ω i := by simp [eᵢ, EuclideanSpace.inner_single_left]
    have hinner2 : ⟪Real.sqrt 2 • eᵢ, L 0 ω⟫ = Real.sqrt 2 * L 0 ω i := by
      rw [real_inner_smul_left, hinner1]
    rw [hinner1, Real.cos_eq_one_iff] at h1
    rw [hinner2, Real.cos_eq_one_iff] at h2
    obtain ⟨k, hk⟩ := h1
    obtain ⟨m, hm⟩ := h2
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hrel : Real.sqrt 2 * (k : ℝ) = (m : ℝ) := by
      apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hpi_ne)
      calc Real.sqrt 2 * (k : ℝ) * (2 * Real.pi)
          = Real.sqrt 2 * ((k : ℝ) * (2 * Real.pi)) := by ring
        _ = Real.sqrt 2 * L 0 ω i := by rw [hk]
        _ = (m : ℝ) * (2 * Real.pi) := hm.symm
    have hsq : (2 : ℝ) * (k : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
      calc (2 : ℝ) * (k : ℝ) ^ 2 = (Real.sqrt 2 * (k : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
        _ = (m : ℝ) ^ 2 := by rw [hrel]
    have hsq_int : (2 : ℤ) * k ^ 2 = m ^ 2 := by exact_mod_cast hsq
    have hk0 : k = 0 := by
      have hdesc : ∀ N : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs ≤ N → 2 * a ^ 2 = b ^ 2 → a = 0 := by
        intro N
        induction N with
        | zero =>
            intro a b hN _
            exact Int.natAbs_eq_zero.1 (by omega)
        | succ N ih =>
            intro a b hN heq
            have hb_even : Even b := (Int.even_pow.1 ⟨a ^ 2, by rw [← heq]; ring⟩).1
            obtain ⟨c, rfl⟩ := hb_even
            have ha_sq : 2 * c ^ 2 = a ^ 2 := by linarith
            by_cases hc0 : c = 0
            · subst hc0; nlinarith
            · exact absurd (ih c a (by omega) ha_sq) hc0
      exact hdesc (k.natAbs + m.natAbs) k m le_rfl hsq_int
    simpa [hk0] using hk.symm
  exact (ae_all_iff.2 hcoord).mono fun ω hω ↦ by ext i; exact hω i

/-- Stationary increment characteristic function under `HasCharExponent` and independent
increments. -/
theorem integral_exp_sub_of_hasCharExponent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → Ed} {ψ : Ed → ℂ} (hL_char : HasCharExponent P L ψ)
    (hL_indep : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), Monotone t → 0 ≤ t 0 →
      ProbabilityTheory.iIndepFun
        (fun k : Fin n ↦ fun ω ↦ L (t k.succ) ω - L (t k.castSucc) ω) P)
    (hL_meas : ∀ s, Measurable (L s))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : Ed) :
    ∫ ω, Complex.exp (Complex.I * (⟪u, L b ω - L a ω⟫ : ℂ)) ∂P =
      Complex.exp (-((b - a : ℝ) : ℂ) * ψ u) := by
  have : IsProbabilityMeasure P := hL_char.1
  let grid : Fin 3 → ℝ := ![0, a, b]
  have hmono : Monotone grid := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [grid, ha.trans hab]
  have hind := hL_indep 2 grid hmono (by simp [grid])
  have hind01 : IndepFun (fun ω ↦ L a ω - L 0 ω) (fun ω ↦ L b ω - L a ω) P := by
    simpa [grid] using hind.indepFun (show (0 : Fin 2) ≠ (1 : Fin 2) by decide)
  have hL0 := ae_eq_zero_at_zero_of_hasCharExponent hL_char (hL_meas 0)
  have hLa_congr : (fun ω ↦ L a ω - L 0 ω) =ᵐ[P] L a := by
    filter_upwards [hL0] with ω hω
    simp [hω]
  have hind_ab : IndepFun (L a) (fun ω ↦ L b ω - L a ω) P :=
    hind01.congr hLa_congr EventuallyEq.rfl
  let φ : Ed → ℂ := fun x ↦ Complex.exp (Complex.I * (⟪u, x⟫ : ℂ))
  have hφ_meas : Measurable φ :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).measurable
  have hind_φ : IndepFun (φ ∘ L a) (φ ∘ fun ω ↦ L b ω - L a ω) P :=
    hind_ab.comp hφ_meas hφ_meas
  have hint_a : Integrable (φ ∘ L a) P :=
    Integrable.of_bound (hφ_meas.comp (hL_meas a)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by dsimp [φ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hint_ba : Integrable (φ ∘ fun ω ↦ L b ω - L a ω) P :=
    Integrable.of_bound (hφ_meas.comp ((hL_meas b).sub (hL_meas a))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by dsimp [φ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hprod := hind_φ.integral_mul_eq_mul_integral hint_a.aestronglyMeasurable
    hint_ba.aestronglyMeasurable
  have hmul_eq : (φ ∘ L a) * (φ ∘ fun ω ↦ L b ω - L a ω) = fun ω ↦ φ (L b ω) := by
    ext ω
    dsimp [φ]
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← inner_add_right,
      add_sub_cancel]
  rw [hmul_eq] at hprod
  have hb := hL_char.2 (ha.trans hab) u
  have ha_char := hL_char.2 ha u
  have hprod' : Complex.exp (-(b : ℂ) * ψ u) =
      Complex.exp (-(a : ℂ) * ψ u) * ∫ ω, φ (L b ω - L a ω) ∂P := by
    calc Complex.exp (-(b : ℂ) * ψ u)
        = ∫ ω, φ (L b ω) ∂P := hb.symm
      _ = (∫ ω, (φ ∘ L a) ω ∂P) * ∫ ω, (φ ∘ fun ω ↦ L b ω - L a ω) ω ∂P := hprod
      _ = Complex.exp (-(a : ℂ) * ψ u) * ∫ ω, φ (L b ω - L a ω) ∂P := by
            simp only [Function.comp_apply]
            rw [ha_char]
  apply mul_left_cancel₀ (Complex.exp_ne_zero _)
  rw [← hprod', ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma pairwiseDisjoint_Ioc_grid (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Finset.range N : Set ℕ).PairwiseDisjoint
      fun j ↦ Ioc ((j : ℝ) * t / (N : ℝ)) (((j + 1 : ℕ) : ℝ) * t / (N : ℝ)) := by
  intro i _ j _ hij
  refine disjoint_left.2 fun u hui huj ↦ ?_
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : ((i + 1 : ℕ) : ℝ) * t / (N : ℝ) ≤ (j : ℝ) * t / (N : ℝ) := by
      gcongr; exact Nat.cast_le.2 (Nat.succ_le_of_lt hlt)
    linarith [hui.2, huj.1]
  · have hle : ((j + 1 : ℕ) : ℝ) * t / (N : ℝ) ≤ (i : ℝ) * t / (N : ℝ) := by
      gcongr; exact Nat.cast_le.2 (Nat.succ_le_of_lt hgt)
    linarith [huj.2, hui.1]

private lemma isCadlag_bdd_on_Icc {x : ℝ≥0 → Ed} (hx : IsCadlag x) (T : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ≥0) T, ‖x s‖ ≤ M := by
  have hcov : ∀ s : ℝ≥0, ∃ U ∈ 𝓝 s, ∃ M_s : ℝ, ∀ u ∈ U, ‖x u‖ ≤ M_s := by
    intro s
    have hrc : ContinuousWithinAt x (Ici s) s := (continuousWithinAt_Ioi_iff_Ici).1 (hx.1 s)
    obtain ⟨U₁, hU₁n, hU₁⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hrc (Metric.ball_mem_nhds (x s) zero_lt_one))
    obtain ⟨l, hl⟩ := hx.2 s
    obtain ⟨U₂, hU₂n, hU₂⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hl (Metric.ball_mem_nhds l zero_lt_one))
    refine ⟨(U₁ ∪ Iio s) ∩ (U₂ ∪ Ici s), Filter.inter_mem
      (Filter.mem_of_superset hU₁n fun _ ↦ Or.inl)
      (Filter.mem_of_superset hU₂n fun _ ↦ Or.inl), max (‖x s‖ + 1) (‖l‖ + 1), ?_⟩
    intro u ⟨hu₁, hu₂⟩
    rcases le_or_gt s u with hsu | hus
    · have hdist : dist (x u) (x s) < 1 :=
        hU₁ ⟨hu₁.resolve_right (not_lt.2 hsu), hsu⟩
      rw [dist_eq_norm] at hdist
      have htri := norm_add_le (x u - x s) (x s)
      simp only [sub_add_cancel] at htri
      linarith [le_max_left (‖x s‖ + 1) (‖l‖ + 1)]
    · have hdist : dist (x u) l < 1 :=
        hU₂ ⟨hu₂.resolve_right (not_le.2 hus), hus⟩
      rw [dist_eq_norm] at hdist
      have htri := norm_add_le (x u - l) l
      simp only [sub_add_cancel] at htri
      linarith [le_max_right (‖x s‖ + 1) (‖l‖ + 1)]
  choose U hUn M hM using hcov
  obtain ⟨t_fin, _, ht_sub⟩ := isCompact_Icc.elim_nhds_subcover U (fun s _ ↦ hUn s)
  have hne : t_fin.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := ht_sub (left_mem_Icc.2 (bot_le : (0 : ℝ≥0) ≤ T))
    simp [hemp] at h0
  refine ⟨max 0 (t_fin.sup' hne M), le_max_left _ _, fun u hu ↦ ?_⟩
  obtain ⟨s, hs_mem, hu_in⟩ := mem_iUnion₂.1 (ht_sub hu)
  exact (hM s u hu_in).trans ((Finset.le_sup' M hs_mem).trans (le_max_right _ _))

/-- Every càdlàg function `x : ℝ≥0 → Ed` yields a strongly measurable real-indexed function
`s ↦ x (Real.toNNReal s)`. -/
theorem stronglyMeasurable_of_isCadlag {x : ℝ≥0 → Ed} (hx : IsCadlag x) :
    StronglyMeasurable (fun s : ℝ ↦ x (Real.toNNReal s)) := by
  let approx : ℕ → ℝ → Ed := fun k s ↦
    if s < 0 then x 0
    else x (Real.toNNReal (((⌊(2 : ℝ) ^ k * s⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k))
  have hmeas_approx : ∀ k : ℕ, StronglyMeasurable (approx k) := fun k ↦
    StronglyMeasurable.ite (isOpen_lt continuous_id continuous_const).measurableSet
      stronglyMeasurable_const
      ((measurable_from_top (f := fun n : ℕ ↦
        x (Real.toNNReal (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)))).comp
        ((measurable_const_mul ((2 : ℝ) ^ k)).nat_floor)).stronglyMeasurable
  refine stronglyMeasurable_of_tendsto atTop hmeas_approx (tendsto_pi_nhds.2 fun s ↦ ?_)
  by_cases hs : s < 0
  · exact tendsto_const_nhds.congr fun k ↦ by
      simp [approx, hs, Real.toNNReal_of_nonpos hs.le]
  · push Not at hs
    have hrc : ContinuousWithinAt x (Ici (Real.toNNReal s)) (Real.toNNReal s) :=
      (continuousWithinAt_Ioi_iff_Ici).1 (hx.1 (Real.toNNReal s))
    let q : ℕ → ℝ≥0 := fun k ↦
      Real.toNNReal (((⌊(2 : ℝ) ^ k * s⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)
    have hq_ge : ∀ k : ℕ, Real.toNNReal s ≤ q k := fun k ↦ Real.toNNReal_le_toNNReal (by
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [le_div_iff₀ h2k, mul_comm, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one ((2 : ℝ) ^ k * s)).le)
    have hreal : Tendsto (fun k : ℕ ↦ ((⌊(2 : ℝ) ^ k * s⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)
        atTop (𝓝 s) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlo : s < ((⌊(2 : ℝ) ^ k * s⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
        rw [lt_div_iff₀ h2k, mul_comm, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      have hhi : ((⌊(2 : ℝ) ^ k * s⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ s + (1 / 2 : ℝ) ^ k := by
        rw [div_le_iff₀ h2k, add_mul, one_div, inv_pow, inv_mul_cancel₀ h2k.ne', Nat.cast_add,
          Nat.cast_one]
        linarith [Nat.floor_le (show 0 ≤ (2 : ℝ) ^ k * s by positivity),
          show s * (2 : ℝ) ^ k = (2 : ℝ) ^ k * s by ring]
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hlo)]
      linarith
    have hlim := hrc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within q
      ((continuous_real_toNNReal.continuousAt.tendsto.comp hreal).congr (fun _ ↦ rfl))
      (Eventually.of_forall hq_ge))
    exact hlim.congr' (Eventually.of_forall fun k ↦ by simp [approx, not_lt.2 hs, q])

/-- Every càdlàg function `x : ℝ≥0 → Ed` is interval-integrable on `[0, t]` for `0 ≤ t`. -/
theorem intervalIntegrable_of_isCadlag {x : ℝ≥0 → Ed} (hx : IsCadlag x) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ ↦ x (Real.toNNReal s)) volume 0 t := by
  obtain ⟨M, _, hM⟩ := isCadlag_bdd_on_Icc hx (Real.toNNReal t)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine (integrableOn_const measure_Ioc_lt_top.ne (C := M)).mono'
    (stronglyMeasurable_of_isCadlag hx).aestronglyMeasurable.restrict ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun s hs ↦ hM (Real.toNNReal s) ⟨bot_le, Real.toNNReal_le_toNNReal hs.2⟩

private lemma tendsto_riemannSum_of_isCadlag {x : ℝ≥0 → Ed} (hx : IsCadlag x)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦
      (t / ((n + 1 : ℕ) : ℝ)) • ∑ j ∈ Finset.range (n + 1),
        x (Real.toNNReal (((j + 1 : ℕ) : ℝ) * t / ((n + 1 : ℕ) : ℝ))))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, x (Real.toNNReal s))) := by
  obtain ⟨M, _, hM⟩ := isCadlag_bdd_on_Icc hx (Real.toNNReal t)
  let grid : ℕ → ℕ → ℝ := fun N j ↦ (j : ℝ) * t / (N : ℝ)
  let step : ℕ → ℝ → Ed := fun n s ↦ ∑ j ∈ Finset.range (n + 1),
    (Ioc (grid (n + 1) j) (grid (n + 1) (j + 1))).indicator
      (fun _ ↦ x (Real.toNNReal (grid (n + 1) (j + 1)))) s
  have hstep_int : ∀ n : ℕ, ∫ s in Ioc (0 : ℝ) t, step n s =
      (t / ((n + 1 : ℕ) : ℝ)) • ∑ j ∈ Finset.range (n + 1),
        x (Real.toNNReal (((j + 1 : ℕ) : ℝ) * t / ((n + 1 : ℕ) : ℝ))) := by
    intro n
    let N := n + 1
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.succ_pos n)
    rw [show (∫ s in Ioc (0 : ℝ) t, step n s) = ∫ s in Ioc (0 : ℝ) t, ∑ j ∈ Finset.range N,
      (Ioc (grid N j) (grid N (j + 1))).indicator
        (fun _ ↦ x (Real.toNNReal (grid N (j + 1)))) s from rfl,
      integral_finsetSum _ (fun _ _ ↦ (integrableOn_const measure_Ioc_lt_top.ne).indicator
        measurableSet_Ioc), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hsub : Ioc (grid N j) (grid N (j + 1)) ⊆ Ioc (0 : ℝ) t := fun s hs ↦
      ⟨lt_of_le_of_lt (by positivity) hs.1, hs.2.trans (by
        dsimp [grid]; rw [div_le_iff₀ hN]
        nlinarith [show ((j + 1 : ℕ) : ℝ) ≤ N from Nat.cast_le.2 (Finset.mem_range.1 hj)])⟩
    have hlen : grid N (j + 1) - grid N j = t / (N : ℝ) := by dsimp [grid]; push_cast; ring
    have hle : grid N j ≤ grid N (j + 1) := by linarith [div_pos ht hN]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 hsub, setIntegral_const,
      measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hle), hlen]
  rw [intervalIntegral.integral_of_le ht.le]
  refine (tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ (Finset.measurable_sum (Finset.range (n + 1)) fun j _ ↦
      measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable.restrict)
    (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_).congr hstep_int
  · intro n
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun s _ ↦ ?_
    let N := n + 1
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.succ_pos n)
    have hdisj := pairwiseDisjoint_Ioc_grid N ht.le
    calc ‖step n s‖
        ≤ ∑ j ∈ Finset.range N, ‖(Ioc (grid N j) (grid N (j + 1))).indicator
            (fun _ ↦ x (Real.toNNReal (grid N (j + 1)))) s‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range N, (if s ∈ Ioc (grid N j) (grid N (j + 1)) then M else 0) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          by_cases hmem : s ∈ Ioc (grid N j) (grid N (j + 1))
          · rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
            have hle_t : grid N (j + 1) ≤ t := by
              dsimp [grid]; rw [div_le_iff₀ hN]
              nlinarith [show ((j + 1 : ℕ) : ℝ) ≤ N from Nat.cast_le.2 (Finset.mem_range.1 hj)]
            exact hM _ ⟨bot_le, Real.toNNReal_le_toNNReal hle_t⟩
          · simp [hmem]
      _ ≤ M := by
          by_cases hex : ∃ j ∈ Finset.range N, s ∈ Ioc (grid N j) (grid N (j + 1))
          · obtain ⟨j₀, hj₀, hmem₀⟩ := hex
            rw [Finset.sum_eq_single j₀
              (fun j hj hne ↦ ite_eq_right_iff.mpr fun h ↦
                absurd h (disjoint_left.1 (hdisj hj₀ hj hne.symm) hmem₀))
              (fun hnot ↦ absurd hj₀ hnot),
              ite_eq_left_iff.mpr fun h ↦ absurd hmem₀ h]
          · push Not at hex
            rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hex j hj)]
            exact (norm_nonneg (x 0)).trans (hM 0 ⟨le_rfl, bot_le⟩)
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun s hs ↦ ?_
    have hrc : ContinuousWithinAt x (Ici (Real.toNNReal s)) (Real.toNNReal s) :=
      (continuousWithinAt_Ioi_iff_Ici).1 (hx.1 (Real.toNNReal s))
    let pick : ℕ → ℕ := fun n ↦ ⌈s * ((n + 1 : ℕ) : ℝ) / t⌉₊ - 1
    have hpick_pos : ∀ n : ℕ, 1 ≤ ⌈s * ((n + 1 : ℕ) : ℝ) / t⌉₊ := fun n ↦
      Nat.one_le_ceil_iff.2 (div_pos (mul_pos hs.1 (Nat.cast_pos.2 (Nat.succ_pos n))) ht)
    have hpick_lt : ∀ n : ℕ, pick n < n + 1 := fun n ↦ by
      have hceil : ⌈s * ((n + 1 : ℕ) : ℝ) / t⌉₊ ≤ n + 1 := by
        rw [Nat.ceil_le, div_le_iff₀ ht]; nlinarith [hs.2]
      have hpos := hpick_pos n
      dsimp [pick]; omega
    have hpick_mem : ∀ n : ℕ, s ∈ Ioc (grid (n + 1) (pick n)) (grid (n + 1) (pick n + 1)) := by
      intro n
      have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
      have hpos := hpick_pos n
      have hsucc : pick n + 1 = ⌈s * ((n + 1 : ℕ) : ℝ) / t⌉₊ := by dsimp [pick]; omega
      refine ⟨?_, ?_⟩
      · dsimp [grid]; rw [div_lt_iff₀ hN, mul_comm _ t, ← lt_div_iff₀' ht]
        have hlt := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hs.1.le hN.le) ht.le)
        have hcast : ((pick n : ℕ) : ℝ) = ((⌈s * ((n + 1 : ℕ) : ℝ) / t⌉₊ : ℕ) : ℝ) - 1 := by
          rw [← hsucc, Nat.cast_add, Nat.cast_one]; ring
        rw [hcast]; linarith
      · dsimp [grid]; rw [le_div_iff₀ hN, hsucc, ← div_le_iff₀ ht]; exact Nat.le_ceil _
    have hstep_eq : ∀ n : ℕ, step n s = x (Real.toNNReal (grid (n + 1) (pick n + 1))) := by
      intro n
      have hdisj := pairwiseDisjoint_Ioc_grid (n + 1) ht.le
      dsimp [step]
      rw [Finset.sum_eq_single (pick n)
        (fun j hj hne ↦ Set.indicator_of_notMem
          (disjoint_left.1 (hdisj (Finset.mem_range.2 (hpick_lt n)) hj hne.symm)
            (hpick_mem n)) _)
        (fun hnot ↦ absurd (Finset.mem_range.2 (hpick_lt n)) hnot),
        Set.indicator_of_mem (hpick_mem n)]
    let q : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (grid (n + 1) (pick n + 1))
    have hreal : Tendsto (fun n : ℕ ↦ grid (n + 1) (pick n + 1)) atTop (𝓝 s) := by
      have hinv : Tendsto (fun n : ℕ ↦ t * ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
        have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop
        have hmul := (tendsto_const_nhds (x := t)).mul hnat
        rwa [mul_zero] at hmul
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        hinv)
      have hlo : s ≤ grid (n + 1) (pick n + 1) := (hpick_mem n).2
      have hhi : grid (n + 1) (pick n + 1) ≤ s + t / ((n + 1 : ℕ) : ℝ) := by
        have hstep_len : grid (n + 1) (pick n + 1) =
            grid (n + 1) (pick n) + t / ((n + 1 : ℕ) : ℝ) := by dsimp [grid]; push_cast; ring
        linarith [(hpick_mem n).1]
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hlo)]
      rw [div_eq_mul_inv] at hhi
      linarith
    exact (hrc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within q
      ((continuous_real_toNNReal.continuousAt.tendsto.comp hreal).congr (fun _ ↦ rfl))
      (Eventually.of_forall fun n ↦ Real.toNNReal_le_toNNReal (hpick_mem n).2))).congr
      (fun n ↦ (hstep_eq n).symm)

private lemma tendsto_riemannSum_continuous {f : ℝ → ℂ} (hf : Continuous f)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦
      ((t / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range (n + 1),
        f ((((n + 1 - j : ℕ) : ℝ) * t / ((n + 1 : ℕ) : ℝ))))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  have hrev : ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, f (t - s) := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) f t).symm
  rw [hrev, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn)
    (ε / (2 * t)) (div_pos hε (mul_pos two_pos ht))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / δ)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  let N := n + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.succ_pos n)
  have hstep_lt : t / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos, mul_comm, ← div_lt_iff₀ hδ_pos]
    exact hN₀.trans (Nat.cast_lt.2 (Nat.lt_succ_of_le hn))
  let grid : ℕ → ℝ := fun j ↦ (j : ℝ) * t / (N : ℝ)
  have hsplit : ∫ s in (0 : ℝ)..t, f (t - s) =
      ∑ j ∈ Finset.range N, ∫ s in (grid j)..(grid (j + 1)), f (t - s) := by
    have h0 : grid 0 = 0 := by simp [grid]
    have hN_eq : grid N = t := mul_div_cancel_left₀ t hN_pos.ne'
    rw [← h0, ← hN_eq]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ ↦ (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)).symm
  have hsum_int : ((t / (N : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range N, f (grid (N - j)) =
      ∑ j ∈ Finset.range N, ∫ s in (grid j)..(grid (j + 1)), f (grid (N - j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlen : grid (j + 1) - grid j = t / (N : ℝ) := by dsimp [grid]; push_cast; ring
    rw [intervalIntegral.integral_const, hlen, Complex.real_smul]
  rw [hsplit, hsum_int, dist_eq_norm, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range N,
      ‖(∫ s in (grid j)..(grid (j + 1)), f (grid (N - j))) -
        ∫ s in (grid j)..(grid (j + 1)), f (t - s)‖ ≤ (t / (N : ℝ)) * (ε / (2 * t)) := by
    intro j hj
    have hj_lt : j < N := Finset.mem_range.1 hj
    have hlen : grid (j + 1) - grid j = t / (N : ℝ) := by dsimp [grid]; push_cast; ring
    have hle_grid : grid j ≤ grid (j + 1) := by linarith [div_pos ht hN_pos]
    have hint2 : IntervalIntegrable (fun s ↦ f (t - s)) volume (grid j) (grid (j + 1)) :=
      (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hint2]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * t))
      fun s hs ↦ ?_).trans (by rw [abs_of_nonneg (sub_nonneg.2 hle_grid), hlen, mul_comm])
    rw [uIoc_of_le hle_grid] at hs
    have hs0 : 0 ≤ grid j := by dsimp [grid]; positivity
    have hsN : grid (j + 1) ≤ t := by
      dsimp [grid]; rw [div_le_iff₀ hN_pos]
      nlinarith [show ((j + 1 : ℕ) : ℝ) ≤ N from Nat.cast_le.2 (Nat.succ_le_of_lt hj_lt)]
    have hgr_eq : grid (N - j) = t - grid j := by
      dsimp [grid]
      rw [Nat.cast_sub hj_lt.le, sub_mul, sub_div, mul_div_cancel_left₀ t hN_pos.ne']
    have hdist_lt : dist (t - s) (grid (N - j)) < δ := by
      rw [hgr_eq, Real.dist_eq, show (t - s) - (t - grid j) = -(s - grid j) by ring,
        abs_neg, abs_of_pos (sub_pos.2 hs.1)]
      linarith [hs.2]
    have hgr_mem : grid (N - j) ∈ Icc (0 : ℝ) t :=
      ⟨by dsimp [grid]; positivity, by rw [hgr_eq]; linarith⟩
    rw [← dist_eq_norm]
    exact (hδ (grid (N - j)) hgr_mem (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (by rwa [dist_comm])).le
  calc ‖∑ j ∈ Finset.range N, ((∫ s in (grid j)..(grid (j + 1)), f (grid (N - j))) -
          ∫ s in (grid j)..(grid (j + 1)), f (t - s))‖
      ≤ ∑ j ∈ Finset.range N, ‖(∫ s in (grid j)..(grid (j + 1)), f (grid (N - j))) -
          ∫ s in (grid j)..(grid (j + 1)), f (t - s)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range N, (t / (N : ℝ)) * (ε / (2 * t)) := Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_pos.ne', ht.ne']
    _ < ε := half_lt_self hε

private lemma sum_range_sum_range_succ {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), f j =
      ∑ j ∈ Finset.range N, (N - j) • f j := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, one_nsmul]
      rw [← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Nat.succ_sub (Finset.mem_range.1 hj).le, succ_nsmul', add_comm]

/-- **Lemma 2.1**: for any càdlàg Lévy process
$L = (L_t)_{t \ge 0}$ with continuous characteristic exponent $\psi$, the kinetic phase-space
trajectory $Z_t = (\int_0^t L_s\,ds, L_t)$ has characteristic function
$\mathbb{E}[e^{i\langle (\xi,\eta), Z_t \rangle}] = \exp(-\int_0^t \psi(s\xi + \eta)\,ds)$. -/
theorem charFun_kineticPath_of_hasCharExponent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → Ed} {ψ : Ed → ℂ} (hL_char : HasCharExponent P L ψ)
    (hL_cont : Continuous ψ)
    (hL_indep : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), Monotone t → 0 ≤ t 0 →
      ProbabilityTheory.iIndepFun
        (fun k : Fin n ↦ fun ω ↦ L (t k.succ) ω - L (t k.castSucc) ω) P)
    (hL_cadlag : ∀ᵐ ω ∂P, IsCadlag (fun s : ℝ≥0 ↦ L s ω))
    (hL_meas : ∀ s, Measurable (L s))
    (ξ η : Ed) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Complex.exp (Complex.I * (⟪phaseVec ξ η, kineticPath (fun s ↦ L s ω) t⟫ : ℂ)) ∂P =
      Complex.exp (-∫ s in (0 : ℝ)..t, ψ (s • ξ + η)) := by
  have : IsProbabilityMeasure P := hL_char.1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [kineticPath_zero_time, inner_phaseVec, inner_zero_right, zero_add,
      intervalIntegral.integral_same, neg_zero, Complex.exp_zero]
    simpa only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero] using hL_char.2 le_rfl η
  · let approxZ : ℕ → Ω → PhaseSpace d := fun n ω ↦
      let N := n + 1
      phaseVec ((t / (N : ℝ)) • ∑ k ∈ Finset.range N, L (((k + 1 : ℕ) : ℝ) * t / (N : ℝ)) ω)
        (L t ω)
    have hL0 := ae_eq_zero_at_zero_of_hasCharExponent hL_char (hL_meas 0)
    have happrox_eval : ∀ n : ℕ,
        ∫ ω, Complex.exp (Complex.I * (⟪phaseVec ξ η, approxZ n ω⟫ : ℂ)) ∂P =
          Complex.exp (-((t / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (n + 1),
              ψ ((((n + 1 - j : ℕ) : ℝ) * t / ((n + 1 : ℕ) : ℝ)) • ξ + η)) := by
      intro n
      let N := n + 1
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.succ_pos n)
      let grid : ℕ → ℝ := fun k ↦ (k : ℝ) * t / (N : ℝ)
      let tGrid : Fin (N + 1) → ℝ := fun k ↦ grid k.1
      have hmono : Monotone tGrid := fun i j hij ↦ by
        dsimp [tGrid, grid]; gcongr; exact Nat.cast_le.2 hij
      have ht0 : 0 ≤ tGrid 0 := by simp [tGrid, grid]
      let Δ : Fin N → Ω → Ed := fun k ω ↦ L (tGrid k.succ) ω - L (tGrid k.castSucc) ω
      let u : Fin N → Ed := fun j ↦ (((N - j.1 : ℕ) : ℝ) * (t / (N : ℝ))) • ξ + η
      let g : Fin N → Ω → ℂ := fun j ω ↦ Complex.exp (Complex.I * (⟪u j, Δ j ω⟫ : ℂ))
      have hφ_meas : ∀ j : Fin N,
          Measurable (fun x : Ed ↦ Complex.exp (Complex.I * (⟪u j, x⟫ : ℂ))) := fun _ ↦
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).measurable
      have hint_g : ∀ j : Fin N, Integrable (g j) P := fun j ↦
        Integrable.of_bound
          ((hφ_meas j).comp ((hL_meas _).sub (hL_meas _))).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by dsimp [g]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
      have hae_prod : (fun ω ↦ Complex.exp (Complex.I * (⟪phaseVec ξ η, approxZ n ω⟫ : ℂ))) =ᵐ[P]
          fun ω ↦ ∏ j : Fin N, g j ω := by
        filter_upwards [hL0] with ω hω0
        have htele : ∀ m : ℕ, L (grid m) ω =
            ∑ j ∈ Finset.range m, (L (grid (j + 1)) ω - L (grid j) ω) := fun m ↦ by
          induction m with
          | zero => simp [grid, hω0]
          | succ m ihm => rw [Finset.sum_range_succ, ← ihm]; abel
        have hvel_sum : L t ω = ∑ j ∈ Finset.range N, (L (grid (j + 1)) ω - L (grid j) ω) := by
          rw [← mul_div_cancel_left₀ t hN_pos.ne']; exact htele N
        have hpos_sum : ∑ k ∈ Finset.range N, L (grid (k + 1)) ω =
            ∑ j ∈ Finset.range N, (N - j) • (L (grid (j + 1)) ω - L (grid j) ω) :=
          (Finset.sum_congr rfl fun k _ ↦ htele (k + 1)).trans
            (sum_range_sum_range_succ N fun j ↦ L (grid (j + 1)) ω - L (grid j) ω)
        have hinner_eq : ⟪phaseVec ξ η, approxZ n ω⟫ = ∑ j : Fin N, ⟪u j, Δ j ω⟫ := by
          change ⟪ξ, (t / (N : ℝ)) • ∑ k ∈ Finset.range N, L (grid (k + 1)) ω⟫ + ⟪η, L t ω⟫ = _
          rw [hpos_sum, hvel_sum, real_inner_smul_right, inner_sum, inner_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj_term : t / (N : ℝ) * ⟪ξ, (N - j.1) • (L (grid (j.1 + 1)) ω - L (grid j.1) ω)⟫ =
              ⟪(((N - j.1 : ℕ) : ℝ) * (t / (N : ℝ))) • ξ,
                L (grid (j.1 + 1)) ω - L (grid j.1) ω⟫ := by
            rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right, real_inner_smul_left]; ring
          rw [hj_term, ← inner_add_left]
          rfl
        rw [hinner_eq, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      have hprod := ((hL_indep N tGrid hmono ht0).comp _ hφ_meas).integral_prod_eq_prod_integral
        fun j ↦ (hint_g j).aestronglyMeasurable
      have hprod' : ∫ ω, (∏ j : Fin N, g j ω) ∂P = ∏ j : Fin N, ∫ ω, g j ω ∂P := by
        simpa [Finset.prod_apply] using hprod
      rw [integral_congr_ae hae_prod, hprod']
      have hfactor : ∀ j : Fin N,
          ∫ ω, g j ω ∂P = Complex.exp (-((t / (N : ℝ) : ℝ) : ℂ) * ψ (u j)) := fun j ↦ by
        have hdiff_j : tGrid j.succ - tGrid j.castSucc = t / (N : ℝ) := by
          dsimp [tGrid, grid]; push_cast; ring
        have hst := integral_exp_sub_of_hasCharExponent hL_char hL_indep hL_meas
          (ht0.trans (hmono (Fin.zero_le _))) (hmono (Fin.castSucc_le_succ j)) (u j)
        rwa [hdiff_j] at hst
      simp_rw [hfactor, ← Complex.exp_sum]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (f := fun j ↦ -((t / (N : ℝ) : ℝ) : ℂ) *
          ψ ((((N - j : ℕ) : ℝ) * (t / (N : ℝ))) • ξ + η)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [N]; ring_nf
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        Complex.exp (-((t / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (n + 1),
            ψ ((((n + 1 - j : ℕ) : ℝ) * t / ((n + 1 : ℕ) : ℝ)) • ξ + η)))
        atTop (𝓝 (Complex.exp (-∫ s in (0 : ℝ)..t, ψ (s • ξ + η)))) := by
      have hriem := tendsto_riemannSum_continuous (f := fun s : ℝ ↦ ψ (s • ξ + η))
        (hL_cont.comp ((continuous_id.smul continuous_const).add continuous_const)) ht_pos
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        (hriem.neg.congr fun n ↦ by simp only [neg_mul])
    have hlim_lhs : Tendsto (fun n : ℕ ↦
        ∫ ω, Complex.exp (Complex.I * (⟪phaseVec ξ η, approxZ n ω⟫ : ℂ)) ∂P)
        atTop (𝓝 (∫ ω, Complex.exp
          (Complex.I * (⟪phaseVec ξ η, kineticPath (fun s ↦ L s ω) t⟫ : ℂ)) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ ?_)
        (integrable_const (1 : ℝ))
        (fun _ ↦ ae_of_all _ fun ω ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]) ?_
      · have hmeas_Z : Measurable (approxZ n) := Measurable.phaseVec
          ((Finset.measurable_fun_sum _ fun k _ ↦
            hL_meas (((k + 1 : ℕ) : ℝ) * t / ((n + 1 : ℕ) : ℝ))).const_smul
            (t / ((n + 1 : ℕ) : ℝ))) (hL_meas t)
        exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).measurable.comp hmeas_Z).aestronglyMeasurable
      · filter_upwards [hL_cadlag] with ω hω
        have hreal_eq : ∀ s : ℝ, 0 ≤ s → L (Real.toNNReal s : ℝ) ω = L s ω := fun s hs ↦ by
          simp [Real.coe_toNNReal s hs]
        have hint_eq : ∫ s in (0 : ℝ)..t, L (Real.toNNReal s : ℝ) ω = ∫ s in (0 : ℝ)..t, L s ω := by
          rw [intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hreal_eq s hs.1.le
        have hpos_lim' : Tendsto (fun n : ℕ ↦
            (t / ((n + 1 : ℕ) : ℝ)) • ∑ k ∈ Finset.range (n + 1),
              L (((k + 1 : ℕ) : ℝ) * t / ((n + 1 : ℕ) : ℝ)) ω)
            atTop (𝓝 (∫ s in (0 : ℝ)..t, L s ω)) := by
          rw [← hint_eq]
          refine (tendsto_riemannSum_of_isCadlag hω ht_pos).congr fun n ↦
            congrArg ((t / ((n + 1 : ℕ) : ℝ)) • ·)
              (Finset.sum_congr rfl fun k _ ↦ hreal_eq _ (by positivity))
        have hZ_lim : Tendsto (fun n : ℕ ↦ approxZ n ω) atTop
            (𝓝 (kineticPath (fun s ↦ L s ω) t)) :=
          (Continuous.phaseVec continuous_id
            (continuous_const (y := L t ω))).continuousAt.tendsto.comp hpos_lim'
        exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).continuousAt.tendsto.comp hZ_lim
    exact tendsto_nhds_unique (hlim_lhs.congr happrox_eval) hlim_rhs

end Lemma21

end Papers.arxiv_2410_18614
