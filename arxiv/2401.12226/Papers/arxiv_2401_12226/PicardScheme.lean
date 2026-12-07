module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarissa Astuto, "High order multiscale
   methods for advection-diffusion equation in highly oscillatory regimes: application to
   surfactant diffusion and generalization to arbitrary domains", arXiv:2401.12226 (v2),
   https://arxiv.org/abs/2401.12226. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Recursive Oscillatory Picard Time-Integration Schemes

Banach-space time-discretization theory for non-autonomous highly oscillatory linear evolution
equations `c'(t) = (L + Q(u(t / ε))) c(t)` under standard Lean axioms, establishing `ε`-uniform
propagator bounds, exact backward Duhamel operator identities up to third order in general
non-commuting and scalar-modulated forms, and uniform `O(Δt)`, `O(Δt²)`, and `O(Δt³)` accuracy.

## Main declarations

* `Papers.arxiv_2401_12226.oscillatoryGen`, `Papers.arxiv_2401_12226.oscillatorySol`:
  bounded linear generator `L + Q(u(t / ε))` and exact left Dyson trajectory.
* `Papers.arxiv_2401_12226.picardInt1`, `Papers.arxiv_2401_12226.schemeM2`,
  `Papers.arxiv_2401_12226.schemeM3`, `Papers.arxiv_2401_12226.schemeOp1`,
  `Papers.arxiv_2401_12226.schemeOp2`, `Papers.arxiv_2401_12226.schemeOp3`,
  `Papers.arxiv_2401_12226.schemeIter1`, `Papers.arxiv_2401_12226.schemeIter2`,
  `Papers.arxiv_2401_12226.schemeIter3`: Picard operator integrals, step operators, and
  recursive numerical sequences (plus `*Scalar` counterparts).
* `Papers.arxiv_2401_12226.picard_first_order_uniform`,
  `Papers.arxiv_2401_12226.picard_second_order_uniform`,
  `Papers.arxiv_2401_12226.picard_third_order_uniform`: uniform invertibility and convergence.

## Source correspondence

* Section 2.3 (`\label{section_time_discr}`, `arXiv:2401.12226v2`): integral forms
  `\label{eq_integral_form_3rd}`; error recurrences `\label{eq_en_4th_order}`; Propositions 1–3.

## Formalization Notes

* For spatially varying velocity `u`, `Q(u(s / ε))` and `Q(u(σ / ε))` need not commute; `schemeM2`
  and `schemeM3` retain ordered operator products and specialize to `schemeM2Scalar` and
  `schemeM3Scalar` when `u(τ) = ψ(τ) • w`.
-/

namespace Papers.arxiv_2401_12226

public section

section OscillatorySolution
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The time-dependent bounded linear generator `L + Q(u(t / ε))` of the semi-discrete
oscillatory advection-diffusion system. -/
noncomputable def oscillatoryGen (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε t : ℝ) : E →L[ℝ] E := L + Q (u (t / ε))

theorem oscillatoryGen_def (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E) (u : ℝ → U) (ε t : ℝ) :
    oscillatoryGen L Q u ε t = L + Q (u (t / ε)) := by rfl

@[simp] theorem oscillatoryGen_apply (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε t : ℝ) (x : E) :
    oscillatoryGen L Q u ε t x = L x + Q (u (t / ε)) x := by rfl

/-- The exact classical trajectory solving `c'(t) = (L + Q(u(t / ε))) c(t)` with `c(0) = c₀`,
constructed via the left Dyson series propagator. -/
noncomputable def oscillatorySol (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε : ℝ) (c₀ : E) (t : ℝ) : E :=
  TauCeti.dysonSeriesLeft (oscillatoryGen L Q u ε) t c₀

theorem oscillatorySol_def (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε : ℝ) (c₀ : E) (t : ℝ) :
    oscillatorySol L Q u ε c₀ t = TauCeti.dysonSeriesLeft (oscillatoryGen L Q u ε) t c₀ := by rfl

@[simp] theorem oscillatorySol_zero (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε : ℝ) (c₀ : E) : oscillatorySol L Q u ε c₀ 0 = c₀ := by simp [oscillatorySol]

/-- Continuity of the rescaled oscillatory generator `t ↦ L + Q(u(t / ε))` for continuous `u`. -/
theorem continuous_oscillatoryGen (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε : ℝ) : Continuous (oscillatoryGen L Q u ε) :=
  continuous_const.add (Q.continuous.comp (hu.comp (continuous_id.div_const ε)))

/-- Every continuous `1`-periodic function into a seminormed group is globally bounded in norm. -/
theorem exists_bound_of_continuous_periodic {V : Type*} [SeminormedAddCommGroup V]
    {u : ℝ → V} (hu : Continuous u) (hper : Function.Periodic u 1) :
    ∃ M_u ≥ 0, ∀ t : ℝ, ‖u t‖ ≤ M_u := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn (s := Set.Icc (0 : ℝ) 1))
  refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
  have hfract : u t = u (Int.fract t) := by
    conv_lhs => rw [← Int.fract_add_floor t, ← mul_one (⌊t⌋ : ℝ)]
    exact hper.int_mul ⌊t⌋ (Int.fract t)
  rw [hfract]
  exact (hC (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans (le_max_left _ _)

/-- Uniform operator-norm bound `‖L + Q(u(t / ε))‖ ≤ ‖L‖ + ‖Q‖ M_u`, independent of `ε` and `t`. -/
theorem norm_oscillatoryGen_le (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} {M_u : ℝ} (hu_bdd : ∀ t, ‖u t‖ ≤ M_u) (ε t : ℝ) :
    ‖oscillatoryGen L Q u ε t‖ ≤ ‖L‖ + ‖Q‖ * M_u := by
  calc ‖L + Q (u (t / ε))‖ ≤ ‖L‖ + ‖Q (u (t / ε))‖ := norm_add_le _ _
    _ ≤ ‖L‖ + ‖Q‖ * ‖u (t / ε)‖ := by gcongr; exact Q.le_opNorm _
    _ ≤ ‖L‖ + ‖Q‖ * M_u := by gcongr; exact hu_bdd _

private lemma norm_gen_integral_le (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} {M_u : ℝ} (B : ℝ) {Δt : ℝ} (hu_bdd : ∀ t, ‖u t‖ ≤ M_u) (ε : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ Δt) (hB0 : 0 ≤ B)
    {R : ℝ → E} (hR : ∀ s ∈ Set.Ioc a b, ‖R s‖ ≤ B) :
    ‖∫ s in a..b, oscillatoryGen L Q u ε s (R s)‖ ≤ (‖L‖ + ‖Q‖ * M_u) * B * Δt := by
  have hM_u : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_bdd 0)
  set K₂ := ‖L‖ + ‖Q‖ * M_u
  have hb_int : ∀ s ∈ Set.uIoc a b, ‖oscillatoryGen L Q u ε s (R s)‖ ≤ K₂ * B := fun s hs ↦ by
    rw [Set.uIoc_of_le hab] at hs
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (norm_oscillatoryGen_le L Q hu_bdd ε s) (hR s hs) (norm_nonneg _) (by positivity))
  calc ‖∫ s in a..b, oscillatoryGen L Q u ε s (R s)‖
      ≤ (K₂ * B) * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hb_int
    _ ≤ (K₂ * B) * Δt := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; gcongr

section CompleteE

variable [CompleteSpace E]

/-- Continuity of the exact oscillatory solution trajectory `t ↦ oscillatorySol L Q u ε c₀ t`. -/
theorem continuous_oscillatorySol (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε : ℝ) (c₀ : E) :
    Continuous (oscillatorySol L Q u ε c₀) :=
  (TauCeti.continuous_dysonSeriesLeft (continuous_oscillatoryGen L Q hu ε)).clm_apply
    continuous_const

/-- The exact Dyson trajectory differentiates to `(L + Q(u(t / ε))) c(t)` at every time `t`. -/
theorem hasDerivAt_oscillatorySol (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε : ℝ) (c₀ : E) (t : ℝ) :
    HasDerivAt (oscillatorySol L Q u ε c₀)
      (oscillatoryGen L Q u ε t (oscillatorySol L Q u ε c₀ t)) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft_apply (continuous_oscillatoryGen L Q hu ε) c₀ t

/-- Uniqueness of classical solutions to `w'(t) = (L + Q(u(t / ε))) w(t)` with `w(0) = c₀`. -/
theorem eq_oscillatorySol_of_hasDerivAt (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε : ℝ) (c₀ : E) {w : ℝ → E}
    (hw₀ : w 0 = c₀) (hw : ∀ t, HasDerivAt w (oscillatoryGen L Q u ε t (w t)) t) (t : ℝ) :
    w t = oscillatorySol L Q u ε c₀ t := by
  rw [TauCeti.eq_dysonSeriesLeft_apply (continuous_oscillatoryGen L Q hu ε) hw t, hw₀]; rfl

/-- Exact fundamental-theorem-of-calculus integral identity on `[a, b]` for `oscillatorySol`. -/
theorem oscillatorySol_sub_eq_integral (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε : ℝ) (c₀ : E) (a b : ℝ) :
    oscillatorySol L Q u ε c₀ b - oscillatorySol L Q u ε c₀ a =
      ∫ s in a..b, oscillatoryGen L Q u ε s (oscillatorySol L Q u ε c₀ s) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_oscillatorySol L Q hu ε c₀ s)
    (((continuous_oscillatoryGen L Q hu ε).clm_apply
      (continuous_oscillatorySol L Q hu ε c₀)).intervalIntegrable a b)).symm

/-- Backward integral representation `c(s) = c(b) - ∫_s^b G(σ) c(σ) dσ`. -/
theorem oscillatorySol_eq_sub_integral (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε : ℝ) (c₀ : E) (s b : ℝ) :
    oscillatorySol L Q u ε c₀ s = oscillatorySol L Q u ε c₀ b -
      ∫ σ in s..b, oscillatoryGen L Q u ε σ (oscillatorySol L Q u ε c₀ σ) := by
  rw [← oscillatorySol_sub_eq_integral L Q hu ε c₀ s b, sub_sub_cancel]

/-- Grönwall `ε`-uniform state norm bound on `[0, t_fin]`. -/
theorem norm_oscillatorySol_le (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} {M_u C₀ t_fin : ℝ} (hu : Continuous u) (hu_bdd : ∀ t, ‖u t‖ ≤ M_u)
    {c₀ : E} (hc₀ : ‖c₀‖ ≤ C₀) (ε : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 t_fin) :
    ‖oscillatorySol L Q u ε c₀ t‖ ≤ C₀ * Real.exp ((‖L‖ + ‖Q‖ * M_u) * t_fin) := by
  have hM_u : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_bdd 0)
  have hC₀ : 0 ≤ C₀ := (norm_nonneg c₀).trans hc₀
  set K₂ := ‖L‖ + ‖Q‖ * M_u
  have hK₂ : 0 ≤ K₂ := by positivity
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := oscillatorySol L Q u ε c₀)
    (f' := fun x ↦ oscillatoryGen L Q u ε x (oscillatorySol L Q u ε c₀ x))
    (δ := C₀) (K := K₂) (ε := 0) (a := 0) (b := t_fin)
    (continuous_oscillatorySol L Q hu ε c₀).continuousOn
    (fun x _ ↦ (hasDerivAt_oscillatorySol L Q hu ε c₀ x).hasDerivWithinAt)
    (by simpa using hc₀)
    (fun x _ ↦ by
      simpa using (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_oscillatoryGen_le L Q hu_bdd ε x) (norm_nonneg _)))
    t ht
  rw [sub_zero, gronwallBound_ε0] at hgron
  exact hgron.trans (by gcongr; exact ht.2)

/-- `ε`-uniform time-derivative bound `‖c'(t)‖ ≤ K₂ * C₀ * exp(K₂ * t_fin)` on `[0, t_fin]`. -/
theorem norm_oscillatoryGen_oscillatorySol_le (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} {M_u C₀ t_fin : ℝ} (hu : Continuous u) (hu_bdd : ∀ t, ‖u t‖ ≤ M_u)
    {c₀ : E} (hc₀ : ‖c₀‖ ≤ C₀) (ε : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 t_fin) :
    ‖oscillatoryGen L Q u ε t (oscillatorySol L Q u ε c₀ t)‖ ≤
      (‖L‖ + ‖Q‖ * M_u) * C₀ * Real.exp ((‖L‖ + ‖Q‖ * M_u) * t_fin) := by
  have hM_u : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_bdd 0)
  calc ‖oscillatoryGen L Q u ε t (oscillatorySol L Q u ε c₀ t)‖
      ≤ ‖oscillatoryGen L Q u ε t‖ * ‖oscillatorySol L Q u ε c₀ t‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖L‖ + ‖Q‖ * M_u) * (C₀ * Real.exp ((‖L‖ + ‖Q‖ * M_u) * t_fin)) :=
        mul_le_mul (norm_oscillatoryGen_le L Q hu_bdd ε t)
          (norm_oscillatorySol_le L Q hu hu_bdd hc₀ ε ht) (norm_nonneg _) (by positivity)
    _ = (‖L‖ + ‖Q‖ * M_u) * C₀ * Real.exp ((‖L‖ + ‖Q‖ * M_u) * t_fin) := (mul_assoc _ _ _).symm

/-- `ε`-uniform Lipschitz increment bound `‖c(s) - c(t')‖ ≤ K₁ |s - t'|` on `[0, t_fin]`. -/
theorem norm_oscillatorySol_sub_le (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} {M_u C₀ t_fin : ℝ} (hu : Continuous u) (hu_bdd : ∀ t, ‖u t‖ ≤ M_u)
    {c₀ : E} (hc₀ : ‖c₀‖ ≤ C₀) (ε : ℝ)
    {s t' : ℝ} (hs : s ∈ Set.Icc 0 t_fin) (ht' : t' ∈ Set.Icc 0 t_fin) :
    ‖oscillatorySol L Q u ε c₀ s - oscillatorySol L Q u ε c₀ t'‖ ≤
      ((‖L‖ + ‖Q‖ * M_u) * C₀ * Real.exp ((‖L‖ + ‖Q‖ * M_u) * t_fin)) * |s - t'| := by
  rw [oscillatorySol_sub_eq_integral L Q hu ε c₀ t' s]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
  have hτ' := Set.uIoc_subset_uIcc hτ
  exact norm_oscillatoryGen_oscillatorySol_le L Q hu hu_bdd hc₀ ε
    ⟨(le_min ht'.1 hs.1).trans hτ'.1, hτ'.2.trans (max_le ht'.2 hs.2)⟩

private lemma norm_rem1_le (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} {M_u C₀ t_fin Δt : ℝ} (hu : Continuous u) (hu_bdd : ∀ t, ‖u t‖ ≤ M_u)
    {c₀ : E} (hc₀ : ‖c₀‖ ≤ C₀) (ε : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t_fin) (hba : b - a ≤ Δt) :
    let K₂ := ‖L‖ + ‖Q‖ * M_u
    let K₁ := K₂ * C₀ * Real.exp (K₂ * t_fin)
    ‖∫ s in a..b, oscillatoryGen L Q u ε s
        (oscillatorySol L Q u ε c₀ s - oscillatorySol L Q u ε c₀ b)‖ ≤ K₁ * K₂ * Δt ^ 2 := by
  intro K₂ K₁
  have hM_u : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_bdd 0)
  have hC₀ : 0 ≤ C₀ := (norm_nonneg c₀).trans hc₀
  have hΔt : 0 ≤ Δt := (sub_nonneg.mpr hab).trans hba
  have hK₁ : 0 ≤ K₁ := by positivity
  refine (norm_gen_integral_le L Q (K₁ * Δt) hu_bdd ε hab hba (by positivity)
    fun s hs ↦ ?_).trans_eq (by dsimp only [K₂]; ring)
  exact (norm_oscillatorySol_sub_le L Q hu hu_bdd hc₀ ε ⟨ha.trans hs.1.le, hs.2.trans hb⟩
    ⟨ha.trans hab, hb⟩).trans (by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) hK₁)

private lemma norm_rem2_le (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} {M_u C₀ t_fin Δt : ℝ} (hu : Continuous u) (hu_bdd : ∀ t, ‖u t‖ ≤ M_u)
    {c₀ : E} (hc₀ : ‖c₀‖ ≤ C₀) (ε : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t_fin) (hba : b - a ≤ Δt) :
    let K₂ := ‖L‖ + ‖Q‖ * M_u
    let K₁ := K₂ * C₀ * Real.exp (K₂ * t_fin)
    ‖∫ s in a..b, oscillatoryGen L Q u ε s (∫ σ in s..b, oscillatoryGen L Q u ε σ
        (oscillatorySol L Q u ε c₀ σ - oscillatorySol L Q u ε c₀ b))‖ ≤
      K₂ * (K₁ * K₂) * Δt ^ 3 := by
  intro K₂ K₁
  have hB := (norm_nonneg _).trans (norm_rem1_le L Q hu hu_bdd hc₀ ε ha hab hb hba)
  exact (norm_gen_integral_le L Q (K₁ * K₂ * Δt ^ 2) hu_bdd ε hab hba hB fun s hs ↦
    norm_rem1_le L Q hu hu_bdd hc₀ ε (ha.trans hs.1.le) hs.2 hb (by linarith [hs.1])).trans_eq
    (by dsimp only [K₂]; ring)

private lemma norm_rem3_le (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} {M_u C₀ t_fin Δt : ℝ} (hu : Continuous u) (hu_bdd : ∀ t, ‖u t‖ ≤ M_u)
    {c₀ : E} (hc₀ : ‖c₀‖ ≤ C₀) (ε : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t_fin) (hba : b - a ≤ Δt) :
    let K₂ := ‖L‖ + ‖Q‖ * M_u
    let K₁ := K₂ * C₀ * Real.exp (K₂ * t_fin)
    ‖∫ s in a..b, oscillatoryGen L Q u ε s (∫ σ in s..b, oscillatoryGen L Q u ε σ
        (∫ ρ in σ..b, oscillatoryGen L Q u ε ρ
          (oscillatorySol L Q u ε c₀ ρ - oscillatorySol L Q u ε c₀ b)))‖ ≤
      K₂ ^ 2 * (K₁ * K₂) * Δt ^ 4 := by
  intro K₂ K₁
  have hB := (norm_nonneg _).trans (norm_rem2_le L Q hu hu_bdd hc₀ ε ha hab hb hba)
  exact (norm_gen_integral_le L Q (K₂ * (K₁ * K₂) * Δt ^ 3) hu_bdd ε hab hba hB fun s hs ↦
    norm_rem2_le L Q hu hu_bdd hc₀ ε (ha.trans hs.1.le) hs.2 hb (by linarith [hs.1])).trans_eq
    (by dsimp only [K₂]; ring)

end CompleteE

end OscillatorySolution

section PicardOperators

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- First-order Picard operator integral `(b - a) • L + Q(∫_a^b u(s / ε) ds)` on `[a, b]`. -/
noncomputable def picardInt1 (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε a b : ℝ) : E →L[ℝ] E := (b - a) • L + Q (∫ s in a..b, u (s / ε))

theorem picardInt1_def (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E) (u : ℝ → U) (ε a b : ℝ) :
    picardInt1 L Q u ε a b = (b - a) • L + Q (∫ s in a..b, u (s / ε)) := by rfl

@[simp] theorem picardInt1_apply (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε a b : ℝ) (x : E) :
    picardInt1 L Q u ε a b x = (b - a) • L x + Q (∫ s in a..b, u (s / ε)) x := by rfl

/-- Second-order backward Picard correction operator `𝕄₂` on `[a, b]`, preserving non-commuting
operator products for spatially varying velocity fields. -/
noncomputable def schemeM2 (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε a b : ℝ) : E →L[ℝ] E :=
  -((1 / 2 : ℝ) * (b - a) ^ 2) • (L * L) - L * Q (∫ s in a..b, ∫ σ in s..b, u (σ / ε))
    - Q (∫ s in a..b, (b - s) • u (s / ε)) * L
    - ∫ s in a..b, Q (u (s / ε)) * Q (∫ σ in s..b, u (σ / ε))

theorem schemeM2_def (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E) (u : ℝ → U) (ε a b : ℝ) :
    schemeM2 L Q u ε a b =
      -((1 / 2 : ℝ) * (b - a) ^ 2) • (L * L) - L * Q (∫ s in a..b, ∫ σ in s..b, u (σ / ε)) -
        Q (∫ s in a..b, (b - s) • u (s / ε)) * L -
        ∫ s in a..b, Q (u (s / ε)) * Q (∫ σ in s..b, u (σ / ε)) := by rfl

/-- Third-order backward Picard correction operator `𝕄₃` on `[a, b]` with all eight ordered
operator-integral terms. -/
noncomputable def schemeM3 (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε a b : ℝ) : E →L[ℝ] E :=
  ((1 / 2 : ℝ) * ∫ s in a..b, (b - s) ^ 2) • (L * L * L) +
    (L * L) * Q (∫ s in a..b, ∫ σ in s..b, ∫ ρ in σ..b, u (ρ / ε)) +
    L * Q (∫ s in a..b, ∫ σ in s..b, (b - σ) • u (σ / ε)) * L +
    L * (∫ s in a..b, ∫ σ in s..b, Q (u (σ / ε)) * Q (∫ ρ in σ..b, u (ρ / ε))) +
    Q ((1 / 2 : ℝ) • ∫ s in a..b, (b - s) ^ 2 • u (s / ε)) * (L * L) +
    (∫ s in a..b, Q (u (s / ε)) * L * Q (∫ σ in s..b, ∫ ρ in σ..b, u (ρ / ε))) +
    (∫ s in a..b, Q (u (s / ε)) * Q (∫ σ in s..b, (b - σ) • u (σ / ε))) * L +
    (∫ s in a..b, Q (u (s / ε)) * (∫ σ in s..b, Q (u (σ / ε)) * Q (∫ ρ in σ..b, u (ρ / ε))))

theorem schemeM3_def (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E) (u : ℝ → U) (ε a b : ℝ) :
    schemeM3 L Q u ε a b =
      ((1 / 2 : ℝ) * ∫ s in a..b, (b - s) ^ 2) • (L * L * L) +
        (L * L) * Q (∫ s in a..b, ∫ σ in s..b, ∫ ρ in σ..b, u (ρ / ε)) +
        L * Q (∫ s in a..b, ∫ σ in s..b, (b - σ) • u (σ / ε)) * L +
        L * (∫ s in a..b, ∫ σ in s..b, Q (u (σ / ε)) * Q (∫ ρ in σ..b, u (ρ / ε))) +
        Q ((1 / 2 : ℝ) • ∫ s in a..b, (b - s) ^ 2 • u (s / ε)) * (L * L) +
        (∫ s in a..b, Q (u (s / ε)) * L * Q (∫ σ in s..b, ∫ ρ in σ..b, u (ρ / ε))) +
        (∫ s in a..b, Q (u (s / ε)) * Q (∫ σ in s..b, (b - σ) • u (σ / ε))) * L +
        (∫ s in a..b,
          Q (u (s / ε)) * (∫ σ in s..b, Q (u (σ / ε)) * Q (∫ ρ in σ..b, u (ρ / ε)))) := by rfl

/-- First-order step operator `𝒜¹_{Δt,n} = I - picardInt1` on `[n Δt, (n + 1) Δt]`. -/
noncomputable def schemeOp1 (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (n : ℕ) : E →L[ℝ] E :=
  1 - picardInt1 L Q u ε (n * Δt) ((n + 1) * Δt)
theorem schemeOp1_def (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E) (u : ℝ → U) (ε Δt : ℝ) (n : ℕ) :
    schemeOp1 L Q u ε Δt n = 1 - picardInt1 L Q u ε (n * Δt) ((n + 1) * Δt) := by rfl
@[simp] theorem schemeOp1_apply (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (n : ℕ) (x : E) :
    schemeOp1 L Q u ε Δt n x = x - picardInt1 L Q u ε (n * Δt) ((n + 1) * Δt) x := by rfl

/-- Second-order step operator `𝒜²_{Δt,n} = 𝒜¹_{Δt,n} - 𝕄₂` on `[n Δt, (n + 1) Δt]`. -/
noncomputable def schemeOp2 (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (n : ℕ) : E →L[ℝ] E :=
  schemeOp1 L Q u ε Δt n - schemeM2 L Q u ε (n * Δt) ((n + 1) * Δt)
theorem schemeOp2_def (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E) (u : ℝ → U) (ε Δt : ℝ) (n : ℕ) :
    schemeOp2 L Q u ε Δt n =
      schemeOp1 L Q u ε Δt n - schemeM2 L Q u ε (n * Δt) ((n + 1) * Δt) := by rfl
@[simp] theorem schemeOp2_apply (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (n : ℕ) (x : E) :
    schemeOp2 L Q u ε Δt n x =
      schemeOp1 L Q u ε Δt n x - schemeM2 L Q u ε (n * Δt) ((n + 1) * Δt) x := by rfl

/-- Third-order step operator `𝒜³_{Δt,n} = 𝒜²_{Δt,n} - 𝕄₃` on `[n Δt, (n + 1) Δt]`. -/
noncomputable def schemeOp3 (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (n : ℕ) : E →L[ℝ] E :=
  schemeOp2 L Q u ε Δt n - schemeM3 L Q u ε (n * Δt) ((n + 1) * Δt)
theorem schemeOp3_def (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E) (u : ℝ → U) (ε Δt : ℝ) (n : ℕ) :
    schemeOp3 L Q u ε Δt n =
      schemeOp2 L Q u ε Δt n - schemeM3 L Q u ε (n * Δt) ((n + 1) * Δt) := by rfl
@[simp] theorem schemeOp3_apply (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (n : ℕ) (x : E) :
    schemeOp3 L Q u ε Δt n x =
      schemeOp2 L Q u ε Δt n x - schemeM3 L Q u ε (n * Δt) ((n + 1) * Δt) x := by rfl

/-- Recursive numerical state sequence for the first-order oscillatory Picard scheme. -/
noncomputable def schemeIter1 (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (c₀ : E) : ℕ → E
  | 0 => c₀
  | n + 1 => Ring.inverse (schemeOp1 L Q u ε Δt n) (schemeIter1 L Q u ε Δt c₀ n)
@[simp] theorem schemeIter1_zero (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (c₀ : E) : schemeIter1 L Q u ε Δt c₀ 0 = c₀ := by rfl
@[simp] theorem schemeIter1_succ (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (c₀ : E) (n : ℕ) :
    schemeIter1 L Q u ε Δt c₀ (n + 1) =
      Ring.inverse (schemeOp1 L Q u ε Δt n) (schemeIter1 L Q u ε Δt c₀ n) := by rfl

/-- Recursive numerical state sequence for the second-order oscillatory Picard scheme. -/
noncomputable def schemeIter2 (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (c₀ : E) : ℕ → E
  | 0 => c₀
  | n + 1 => Ring.inverse (schemeOp2 L Q u ε Δt n) (schemeIter2 L Q u ε Δt c₀ n)
@[simp] theorem schemeIter2_zero (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (c₀ : E) : schemeIter2 L Q u ε Δt c₀ 0 = c₀ := by rfl
@[simp] theorem schemeIter2_succ (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (c₀ : E) (n : ℕ) :
    schemeIter2 L Q u ε Δt c₀ (n + 1) =
      Ring.inverse (schemeOp2 L Q u ε Δt n) (schemeIter2 L Q u ε Δt c₀ n) := by rfl

/-- Recursive numerical state sequence for the third-order oscillatory Picard scheme. -/
noncomputable def schemeIter3 (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (c₀ : E) : ℕ → E
  | 0 => c₀
  | n + 1 => Ring.inverse (schemeOp3 L Q u ε Δt n) (schemeIter3 L Q u ε Δt c₀ n)
@[simp] theorem schemeIter3_zero (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (c₀ : E) : schemeIter3 L Q u ε Δt c₀ 0 = c₀ := by rfl
@[simp] theorem schemeIter3_succ (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (u : ℝ → U) (ε Δt : ℝ) (c₀ : E) (n : ℕ) :
    schemeIter3 L Q u ε Δt c₀ (n + 1) =
      Ring.inverse (schemeOp3 L Q u ε Δt n) (schemeIter3 L Q u ε Δt c₀ n) := by rfl

/-- Scalar-modulated first-order step operator `I - (b - a) L - (∫_a^b ψ(s / ε) ds) Q_op`. -/
noncomputable def schemeOp1Scalar (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε a b : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (b - a) • L - (∫ s in a..b, ψ (s / ε)) • Q_op
theorem schemeOp1Scalar_def (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε a b : ℝ) :
    schemeOp1Scalar L Q_op ψ ε a b =
      ContinuousLinearMap.id ℝ E - (b - a) • L - (∫ s in a..b, ψ (s / ε)) • Q_op := by rfl
@[simp] theorem schemeOp1Scalar_apply (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε a b : ℝ) (x : E) :
    schemeOp1Scalar L Q_op ψ ε a b x =
      x - (b - a) • L x - (∫ s in a..b, ψ (s / ε)) • Q_op x := by rfl

/-- Scalar-modulated second-order operator `𝕄₂` with scalar oscillatory integrals factored. -/
noncomputable def schemeM2Scalar (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε a b : ℝ) : E →L[ℝ] E :=
  -((1 / 2 : ℝ) * (b - a) ^ 2) • L ^ 2 - (∫ s in a..b, ∫ σ in s..b, ψ (σ / ε)) • (L * Q_op)
    - (∫ s in a..b, (b - s) * ψ (s / ε)) • (Q_op * L)
    - (∫ s in a..b, ψ (s / ε) * ∫ σ in s..b, ψ (σ / ε)) • Q_op ^ 2
theorem schemeM2Scalar_def (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε a b : ℝ) :
    schemeM2Scalar L Q_op ψ ε a b =
      -((1 / 2 : ℝ) * (b - a) ^ 2) • L ^ 2 -
        (∫ s in a..b, ∫ σ in s..b, ψ (σ / ε)) • (L * Q_op) -
        (∫ s in a..b, (b - s) * ψ (s / ε)) • (Q_op * L) -
        (∫ s in a..b, ψ (s / ε) * ∫ σ in s..b, ψ (σ / ε)) • Q_op ^ 2 := by rfl

/-- Scalar-modulated third-order operator `𝕄₃` with all eight scalar oscillatory integrals. -/
noncomputable def schemeM3Scalar (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε a b : ℝ) : E →L[ℝ] E :=
  ((1 / 2 : ℝ) * ∫ s in a..b, (b - s) ^ 2) • L ^ 3
    + (∫ s in a..b, ∫ σ in s..b, ∫ ρ in σ..b, ψ (ρ / ε)) • (L ^ 2 * Q_op)
    + (∫ s in a..b, ∫ σ in s..b, (b - σ) * ψ (σ / ε)) • (L * Q_op * L)
    + (∫ s in a..b, ∫ σ in s..b, ψ (σ / ε) * ∫ ρ in σ..b, ψ (ρ / ε)) • (L * Q_op ^ 2)
    + ((1 / 2 : ℝ) * ∫ s in a..b, (b - s) ^ 2 * ψ (s / ε)) • (Q_op * L ^ 2)
    + (∫ s in a..b, ψ (s / ε) * ∫ σ in s..b, ∫ ρ in σ..b, ψ (ρ / ε)) • (Q_op * L * Q_op)
    + (∫ s in a..b, ψ (s / ε) * ∫ σ in s..b, (b - σ) * ψ (σ / ε)) • (Q_op ^ 2 * L)
    + (∫ s in a..b, ψ (s / ε) * ∫ σ in s..b, ψ (σ / ε) * ∫ ρ in σ..b, ψ (ρ / ε)) • Q_op ^ 3
theorem schemeM3Scalar_def (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε a b : ℝ) :
    schemeM3Scalar L Q_op ψ ε a b =
      ((1 / 2 : ℝ) * ∫ s in a..b, (b - s) ^ 2) • L ^ 3 +
        (∫ s in a..b, ∫ σ in s..b, ∫ ρ in σ..b, ψ (ρ / ε)) • (L ^ 2 * Q_op) +
        (∫ s in a..b, ∫ σ in s..b, (b - σ) * ψ (σ / ε)) • (L * Q_op * L) +
        (∫ s in a..b, ∫ σ in s..b, ψ (σ / ε) * ∫ ρ in σ..b, ψ (ρ / ε)) • (L * Q_op ^ 2) +
        ((1 / 2 : ℝ) * ∫ s in a..b, (b - s) ^ 2 * ψ (s / ε)) • (Q_op * L ^ 2) +
        (∫ s in a..b, ψ (s / ε) * ∫ σ in s..b, ∫ ρ in σ..b, ψ (ρ / ε)) • (Q_op * L * Q_op) +
        (∫ s in a..b, ψ (s / ε) * ∫ σ in s..b, (b - σ) * ψ (σ / ε)) • (Q_op ^ 2 * L) +
        (∫ s in a..b, ψ (s / ε) * ∫ σ in s..b, ψ (σ / ε) * ∫ ρ in σ..b, ψ (ρ / ε)) • Q_op ^ 3 := by
  rfl

/-- Scalar-modulated second-order step operator on `[n Δt, (n + 1) Δt]`. -/
noncomputable def schemeOp2ScalarStep (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ)
    (ε Δt : ℝ) (n : ℕ) : E →L[ℝ] E :=
  schemeOp1Scalar L Q_op ψ ε (n * Δt) ((n + 1) * Δt) -
    schemeM2Scalar L Q_op ψ ε (n * Δt) ((n + 1) * Δt)
theorem schemeOp2ScalarStep_def (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε Δt : ℝ) (n : ℕ) :
    schemeOp2ScalarStep L Q_op ψ ε Δt n =
      schemeOp1Scalar L Q_op ψ ε (n * Δt) ((n + 1) * Δt) -
        schemeM2Scalar L Q_op ψ ε (n * Δt) ((n + 1) * Δt) := by rfl

/-- Scalar-modulated third-order step operator on `[n Δt, (n + 1) Δt]`. -/
noncomputable def schemeOp3ScalarStep (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ)
    (ε Δt : ℝ) (n : ℕ) : E →L[ℝ] E :=
  schemeOp2ScalarStep L Q_op ψ ε Δt n - schemeM3Scalar L Q_op ψ ε (n * Δt) ((n + 1) * Δt)
theorem schemeOp3ScalarStep_def (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε Δt : ℝ) (n : ℕ) :
    schemeOp3ScalarStep L Q_op ψ ε Δt n =
      schemeOp2ScalarStep L Q_op ψ ε Δt n -
        schemeM3Scalar L Q_op ψ ε (n * Δt) ((n + 1) * Δt) := by rfl

/-- Recursive numerical state sequence for the scalar-modulated first-order Picard scheme. -/
noncomputable def schemeIter1Scalar (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ)
    (ε Δt : ℝ) (c₀ : E) : ℕ → E
  | 0 => c₀
  | n + 1 => Ring.inverse (schemeOp1Scalar L Q_op ψ ε (n * Δt) ((n + 1) * Δt))
      (schemeIter1Scalar L Q_op ψ ε Δt c₀ n)
@[simp] theorem schemeIter1Scalar_zero (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε Δt : ℝ) (c₀ : E) :
    schemeIter1Scalar L Q_op ψ ε Δt c₀ 0 = c₀ := by rfl
@[simp] theorem schemeIter1Scalar_succ (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ)
    (ε Δt : ℝ) (c₀ : E) (n : ℕ) :
    schemeIter1Scalar L Q_op ψ ε Δt c₀ (n + 1) =
      Ring.inverse (schemeOp1Scalar L Q_op ψ ε (n * Δt) ((n + 1) * Δt))
        (schemeIter1Scalar L Q_op ψ ε Δt c₀ n) := by rfl

/-- Recursive numerical state sequence for the scalar-modulated second-order Picard scheme. -/
noncomputable def schemeIter2Scalar (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ)
    (ε Δt : ℝ) (c₀ : E) : ℕ → E
  | 0 => c₀
  | n + 1 =>
      Ring.inverse (schemeOp2ScalarStep L Q_op ψ ε Δt n) (schemeIter2Scalar L Q_op ψ ε Δt c₀ n)
@[simp] theorem schemeIter2Scalar_zero (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε Δt : ℝ) (c₀ : E) :
    schemeIter2Scalar L Q_op ψ ε Δt c₀ 0 = c₀ := by rfl
@[simp] theorem schemeIter2Scalar_succ (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ)
    (ε Δt : ℝ) (c₀ : E) (n : ℕ) :
    schemeIter2Scalar L Q_op ψ ε Δt c₀ (n + 1) =
      Ring.inverse (schemeOp2ScalarStep L Q_op ψ ε Δt n)
        (schemeIter2Scalar L Q_op ψ ε Δt c₀ n) := by rfl

/-- Recursive numerical state sequence for the scalar-modulated third-order Picard scheme. -/
noncomputable def schemeIter3Scalar (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ)
    (ε Δt : ℝ) (c₀ : E) : ℕ → E
  | 0 => c₀
  | n + 1 =>
      Ring.inverse (schemeOp3ScalarStep L Q_op ψ ε Δt n) (schemeIter3Scalar L Q_op ψ ε Δt c₀ n)
@[simp] theorem schemeIter3Scalar_zero (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε Δt : ℝ) (c₀ : E) :
    schemeIter3Scalar L Q_op ψ ε Δt c₀ 0 = c₀ := by rfl
@[simp] theorem schemeIter3Scalar_succ (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ)
    (ε Δt : ℝ) (c₀ : E) (n : ℕ) :
    schemeIter3Scalar L Q_op ψ ε Δt c₀ (n + 1) =
      Ring.inverse (schemeOp3ScalarStep L Q_op ψ ε Δt n)
        (schemeIter3Scalar L Q_op ψ ε Δt c₀ n) := by rfl

private lemma cont_add {X V : Type*} [TopologicalSpace X] [Add V] [TopologicalSpace V]
    [ContinuousAdd V] {f g : X → V} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ f x + g x := hf.add hg

private lemma cont_sub {X V : Type*} [TopologicalSpace X] [Sub V] [TopologicalSpace V]
    [ContinuousSub V] {f g : X → V} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ f x - g x := hf.sub hg

private lemma cont_mul {X A : Type*} [TopologicalSpace X] [Mul A] [TopologicalSpace A]
    [ContinuousMul A] {f g : X → A} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ f x * g x := hf.mul hg

private lemma cont_smul {X R V : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [TopologicalSpace V] [SMul R V] [ContinuousSMul R V] {f : X → R} {g : X → V}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ f x • g x := hf.smul hg

private lemma clm_comp_cont {X V W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) {f : X → V} (hf : Continuous f) :
    Continuous fun x ↦ T (f x) := T.continuous.comp hf

private lemma integral_add_cont {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → V} (a b : ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ s in a..b, f s + g s) = (∫ s in a..b, f s) + ∫ s in a..b, g s :=
  intervalIntegral.integral_add (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)

private lemma integral_clm_apply {A : ℝ → E →L[ℝ] E} (a b : ℝ) (x : E) (hA : Continuous A) :
    (∫ s in a..b, A s x) = (∫ s in a..b, A s) x :=
  (ContinuousLinearMap.intervalIntegral_apply (hA.intervalIntegrable a b) x).symm

/-- For `U = ℝ` with `Q = id.smulRight Q_op`, `schemeOp1` equals `schemeOp1Scalar`. -/
theorem schemeOp1_real_eq_scalar (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε Δt : ℝ) (n : ℕ) :
    schemeOp1 L ((ContinuousLinearMap.id ℝ ℝ).smulRight Q_op) ψ ε Δt n =
      schemeOp1Scalar L Q_op ψ ε (n * Δt) ((n + 1) * Δt) := by
  rw [schemeOp1_def, picardInt1_def, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, schemeOp1Scalar_def, ContinuousLinearMap.one_def,
    sub_add_eq_sub_sub]

section CompleteUOnly

variable [CompleteSpace U]

/-- For separable velocity `u(τ) = ψ(τ) • w`, `schemeOp1` equals `schemeOp1Scalar`. -/
theorem schemeOp1_smul_eq_scalar (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (w : U) (ψ : ℝ → ℝ) (ε Δt : ℝ) (n : ℕ) :
    schemeOp1 L Q (fun τ ↦ ψ τ • w) ε Δt n =
      schemeOp1Scalar L (Q w) ψ ε (n * Δt) ((n + 1) * Δt) := by
  rw [schemeOp1_def, picardInt1_def, intervalIntegral.integral_smul_const, Q.map_smul,
    schemeOp1Scalar_def, ContinuousLinearMap.one_def, sub_add_eq_sub_sub]

/-- For separable velocity `u(τ) = ψ(τ) • w`, `schemeIter1` equals `schemeIter1Scalar`. -/
theorem schemeIter1_smul_eq_scalar (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (w : U) (ψ : ℝ → ℝ) (ε Δt : ℝ) (c₀ : E) (n : ℕ) :
    schemeIter1 L Q (fun τ ↦ ψ τ • w) ε Δt c₀ n = schemeIter1Scalar L (Q w) ψ ε Δt c₀ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, schemeOp1_smul_eq_scalar]

end CompleteUOnly

section OperatorIdentities

variable [CompleteSpace E] [CompleteSpace U]

private lemma continuous_integral_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {f : ℝ → V} (hf : Continuous f) (b : ℝ) :
    Continuous fun s ↦ ∫ σ in s..b, f σ := by
  have h : Continuous fun s ↦ ∫ σ in b..s, f σ :=
    continuous_iff_continuousAt.2 fun s ↦
      (hf.integral_hasStrictDerivAt b s).hasDerivAt.continuousAt
  have hneg : Continuous fun s ↦ -∫ σ in b..s, f σ := continuous_neg.comp h
  simpa only [intervalIntegral.integral_symm b] using hneg

private lemma clm_intervalIntegral_comm {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (T : V →L[ℝ] W) {f : ℝ → V} (a b : ℝ) (hf : Continuous f) :
    (∫ s in a..b, T (f s)) = T (∫ s in a..b, f s) :=
  T.intervalIntegral_comp_comm (hf.intervalIntegrable a b)

private lemma integral_const_mul_clm (C : E →L[ℝ] E) {A : ℝ → E →L[ℝ] E} (a b : ℝ)
    (hA : Continuous A) : (∫ s in a..b, C * A s) = C * ∫ s in a..b, A s :=
  clm_intervalIntegral_comm (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) C) a b hA

private lemma integral_mul_const_clm (C : E →L[ℝ] E) {A : ℝ → E →L[ℝ] E} (a b : ℝ)
    (hA : Continuous A) : (∫ s in a..b, A s * C) = (∫ s in a..b, A s) * C :=
  clm_intervalIntegral_comm ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip C) a b hA

private lemma integral_sub_linear (a b : ℝ) :
    (∫ s in a..b, (b - s)) = (1 / 2 : ℝ) * (b - a) ^ 2 := by
  have hd : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun x ↦ -(1 / 2 : ℝ) * (b - x) ^ 2) (b - s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x ↦ b - x) (0 - 1 : ℝ) s :=
      (hasDerivAt_const s b).sub (hasDerivAt_id' s)
    exact ((h1.pow 2).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub continuous_id).intervalIntegrable a b)]
  ring

/-- `picardInt1` equals the Bochner interval integral of `oscillatoryGen` on `[a, b]`. -/
theorem picardInt1_eq_integral (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε a b : ℝ) :
    picardInt1 L Q u ε a b = ∫ s in a..b, oscillatoryGen L Q u ε s := by
  have huε : Continuous fun s ↦ u (s / ε) := hu.comp (continuous_id.div_const ε)
  symm
  calc (∫ s in a..b, oscillatoryGen L Q u ε s)
      = (∫ _ in a..b, L) + ∫ s in a..b, Q (u (s / ε)) :=
        integral_add_cont a b continuous_const (clm_comp_cont Q huε)
    _ = (b - a) • L + Q (∫ s in a..b, u (s / ε)) := by
        rw [intervalIntegral.integral_const, clm_intervalIntegral_comm Q a b huε]

/-- `-schemeM2` equals the ordered double integral of `oscillatoryGen` over `a ≤ s ≤ σ ≤ b`. -/
theorem neg_schemeM2_eq_double_integral (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε a b : ℝ) :
    -schemeM2 L Q u ε a b =
      ∫ s in a..b, oscillatoryGen L Q u ε s * ∫ σ in s..b, oscillatoryGen L Q u ε σ := by
  have huε : Continuous fun s ↦ u (s / ε) := hu.comp (continuous_id.div_const ε)
  have hIu : Continuous fun s ↦ ∫ σ in s..b, u (σ / ε) := continuous_integral_right huε b
  have hlin : Continuous fun s ↦ (b - s) • u (s / ε) :=
    cont_smul (continuous_const.sub continuous_id) huε
  have hc1 : Continuous fun s ↦ (b - s) • (L * L) :=
    cont_smul (continuous_const.sub continuous_id) continuous_const
  have hc2 := cont_mul (continuous_const (y := L)) (clm_comp_cont Q hIu)
  have hc3 := cont_mul (clm_comp_cont Q hlin) (continuous_const (y := L))
  have hc4 := cont_mul (clm_comp_cont Q huε) (clm_comp_cont Q hIu)
  have hexpand : ∀ s, oscillatoryGen L Q u ε s * (∫ σ in s..b, oscillatoryGen L Q u ε σ) =
      ((b - s) • (L * L) + L * Q (∫ σ in s..b, u (σ / ε))) +
        (Q ((b - s) • u (s / ε)) * L + Q (u (s / ε)) * Q (∫ σ in s..b, u (σ / ε))) := fun s ↦ by
    rw [← picardInt1_eq_integral L Q hu ε s b, oscillatoryGen_def, picardInt1_def,
      add_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm, Q.map_smul, smul_mul_assoc]
  simp_rw [hexpand]
  rw [integral_add_cont a b (cont_add hc1 hc2) (cont_add hc3 hc4),
    integral_add_cont a b hc1 hc2, integral_add_cont a b hc3 hc4,
    intervalIntegral.integral_smul_const, integral_sub_linear,
    integral_const_mul_clm L a b (clm_comp_cont Q hIu), clm_intervalIntegral_comm Q a b hIu,
    integral_mul_const_clm L a b (clm_comp_cont Q hlin), clm_intervalIntegral_comm Q a b hlin,
    schemeM2_def, neg_smul]
  abel

/-- `schemeM2` is the negation of the ordered double integral of `oscillatoryGen`. -/
theorem schemeM2_eq_neg_double_integral (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε a b : ℝ) :
    schemeM2 L Q u ε a b =
      -∫ s in a..b, oscillatoryGen L Q u ε s * ∫ σ in s..b, oscillatoryGen L Q u ε σ := by
  rw [← neg_schemeM2_eq_double_integral L Q hu ε a b, neg_neg]

/-- `schemeM3` equals the ordered triple integral of `oscillatoryGen` over `a ≤ s ≤ σ ≤ ρ ≤ b`. -/
theorem schemeM3_eq_triple_integral (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε a b : ℝ) :
    schemeM3 L Q u ε a b =
      ∫ s in a..b, oscillatoryGen L Q u ε s *
        ∫ σ in s..b, oscillatoryGen L Q u ε σ * ∫ ρ in σ..b, oscillatoryGen L Q u ε ρ := by
  have huε : Continuous fun s ↦ u (s / ε) := hu.comp (continuous_id.div_const ε)
  have hIu := continuous_integral_right huε b
  have hIIu := continuous_integral_right hIu b
  have hIlin : Continuous fun s ↦ ∫ σ in s..b, (b - σ) • u (σ / ε) :=
    continuous_integral_right (cont_smul (continuous_const.sub continuous_id) huε) b
  have hIQQ := continuous_integral_right (cont_mul (clm_comp_cont Q huε) (clm_comp_cont Q hIu)) b
  have hq2 : Continuous fun s ↦ (1 / 2 : ℝ) • ((b - s) ^ 2 • u (s / ε)) :=
    cont_smul continuous_const (cont_smul ((continuous_const.sub continuous_id).pow 2) huε)
  have hc1 : Continuous fun s ↦ ((1 / 2 : ℝ) * (b - s) ^ 2) • (L * L * L) :=
    cont_smul (cont_mul continuous_const ((continuous_const.sub continuous_id).pow 2))
      continuous_const
  have hc2 := cont_mul (continuous_const (y := L * L)) (clm_comp_cont Q hIIu)
  have hc3 := cont_mul (cont_mul (continuous_const (y := L)) (clm_comp_cont Q hIlin))
    (continuous_const (y := L))
  have hc4 := cont_mul (continuous_const (y := L)) hIQQ
  have hc5 := cont_mul (clm_comp_cont Q hq2) (continuous_const (y := L * L))
  have hc6 := cont_mul (cont_mul (clm_comp_cont Q huε) (continuous_const (y := L)))
    (clm_comp_cont Q hIIu)
  have hc7 := cont_mul (cont_mul (clm_comp_cont Q huε) (clm_comp_cont Q hIlin))
    (continuous_const (y := L))
  have hc8 := cont_mul (clm_comp_cont Q huε) hIQQ
  have hexpand : ∀ s,
      oscillatoryGen L Q u ε s *
          (∫ σ in s..b, oscillatoryGen L Q u ε σ * ∫ ρ in σ..b, oscillatoryGen L Q u ε ρ) =
        ((((1 / 2 : ℝ) * (b - s) ^ 2) • (L * L * L) +
            (L * L) * Q (∫ σ in s..b, ∫ ρ in σ..b, u (ρ / ε))) +
          (L * Q (∫ σ in s..b, (b - σ) • u (σ / ε)) * L +
            L * (∫ σ in s..b, Q (u (σ / ε)) * Q (∫ ρ in σ..b, u (ρ / ε))))) +
        ((Q ((1 / 2 : ℝ) • ((b - s) ^ 2 • u (s / ε))) * (L * L) +
            Q (u (s / ε)) * L * Q (∫ σ in s..b, ∫ ρ in σ..b, u (ρ / ε))) +
          ((Q (u (s / ε)) * Q (∫ σ in s..b, (b - σ) • u (σ / ε))) * L +
            Q (u (s / ε)) * (∫ σ in s..b, Q (u (σ / ε)) * Q (∫ ρ in σ..b, u (ρ / ε))))) := by
    intro s
    rw [← neg_schemeM2_eq_double_integral L Q hu ε s b, schemeM2_def]
    have hneg :
        -(-((1 / 2 : ℝ) * (b - s) ^ 2) • (L * L) - L * Q (∫ σ in s..b, ∫ ρ in σ..b, u (ρ / ε)) -
            Q (∫ σ in s..b, (b - σ) • u (σ / ε)) * L -
            ∫ σ in s..b, Q (u (σ / ε)) * Q (∫ ρ in σ..b, u (ρ / ε))) =
          (((1 / 2 : ℝ) * (b - s) ^ 2) • (L * L) + L * Q (∫ σ in s..b, ∫ ρ in σ..b, u (ρ / ε))) +
          (Q (∫ σ in s..b, (b - σ) • u (σ / ε)) * L +
            ∫ σ in s..b, Q (u (σ / ε)) * Q (∫ ρ in σ..b, u (ρ / ε))) := by rw [neg_smul]; abel
    rw [hneg, oscillatoryGen_def, add_mul]
    simp only [mul_add, mul_smul_comm, smul_mul_assoc, Q.map_smul, mul_assoc, smul_smul]
  symm
  simp_rw [hexpand]
  rw [integral_add_cont a b (cont_add (cont_add hc1 hc2) (cont_add hc3 hc4))
      (cont_add (cont_add hc5 hc6) (cont_add hc7 hc8)),
    integral_add_cont a b (cont_add hc1 hc2) (cont_add hc3 hc4),
    integral_add_cont a b hc1 hc2, integral_add_cont a b hc3 hc4,
    integral_add_cont a b (cont_add hc5 hc6) (cont_add hc7 hc8),
    integral_add_cont a b hc5 hc6, integral_add_cont a b hc7 hc8,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
    integral_const_mul_clm (L * L) a b (clm_comp_cont Q hIIu),
    clm_intervalIntegral_comm Q a b hIIu,
    integral_mul_const_clm L a b (cont_mul continuous_const (clm_comp_cont Q hIlin)),
    integral_const_mul_clm L a b (clm_comp_cont Q hIlin), clm_intervalIntegral_comm Q a b hIlin,
    integral_const_mul_clm L a b hIQQ,
    integral_mul_const_clm (L * L) a b (clm_comp_cont Q hq2), clm_intervalIntegral_comm Q a b hq2,
    intervalIntegral.integral_smul (1 / 2 : ℝ),
    integral_mul_const_clm L a b (cont_mul (clm_comp_cont Q huε) (clm_comp_cont Q hIlin)),
    schemeM3_def]
  abel

/-- Operator-norm bound on `picardInt1` over `[a, b]` (`a ≤ b`). -/
theorem norm_picardInt1_le (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} {M_u : ℝ} (hu : Continuous u) (hu_bdd : ∀ t, ‖u t‖ ≤ M_u)
    (ε : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ‖picardInt1 L Q u ε a b‖ ≤ (‖L‖ + ‖Q‖ * M_u) * (b - a) := by
  rw [picardInt1_eq_integral L Q hu ε a b, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
    norm_oscillatoryGen_le L Q hu_bdd ε s

omit [CompleteSpace E] [CompleteSpace U] in
private lemma norm_gen_mul_integral_le (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} {M_u : ℝ} (C : ℝ) (hu_bdd : ∀ t, ‖u t‖ ≤ M_u) (ε : ℝ) {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → E →L[ℝ] E} (hF : ∀ s ∈ Set.Ioc a b, ‖F s‖ ≤ C) :
    ‖∫ s in a..b, oscillatoryGen L Q u ε s * F s‖ ≤ (‖L‖ + ‖Q‖ * M_u) * C * (b - a) := by
  have hM_u : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_bdd 0)
  rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
  rw [Set.uIoc_of_le hab] at hs
  exact (norm_mul_le _ _).trans
    (mul_le_mul (norm_oscillatoryGen_le L Q hu_bdd ε s) (hF s hs) (norm_nonneg _) (by positivity))

/-- Operator-norm bound on `schemeM2` over `[a, b]` (`a ≤ b`). -/
theorem norm_schemeM2_le (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} {M_u : ℝ} (hu : Continuous u) (hu_bdd : ∀ t, ‖u t‖ ≤ M_u)
    (ε : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ‖schemeM2 L Q u ε a b‖ ≤ (‖L‖ + ‖Q‖ * M_u) ^ 2 * (b - a) ^ 2 := by
  have hM_u : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_bdd 0)
  rw [schemeM2_eq_neg_double_integral L Q hu ε a b, norm_neg]
  refine (norm_gen_mul_integral_le L Q ((‖L‖ + ‖Q‖ * M_u) * (b - a)) hu_bdd ε hab
    fun s hs ↦ ?_).trans_eq (by ring)
  rw [← picardInt1_eq_integral L Q hu ε s b]
  exact (norm_picardInt1_le L Q hu hu_bdd ε hs.2).trans (by gcongr; exact hs.1.le)

/-- Operator-norm bound on `schemeM3` over `[a, b]` (`a ≤ b`). -/
theorem norm_schemeM3_le (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} {M_u : ℝ} (hu : Continuous u) (hu_bdd : ∀ t, ‖u t‖ ≤ M_u)
    (ε : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ‖schemeM3 L Q u ε a b‖ ≤ (‖L‖ + ‖Q‖ * M_u) ^ 3 * (b - a) ^ 3 := by
  have hM_u : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_bdd 0)
  rw [schemeM3_eq_triple_integral L Q hu ε a b]
  refine (norm_gen_mul_integral_le L Q ((‖L‖ + ‖Q‖ * M_u) ^ 2 * (b - a) ^ 2) hu_bdd ε hab
    fun s hs ↦ ?_).trans_eq (by ring)
  have hbs : 0 ≤ b - s := sub_nonneg.mpr hs.2
  rw [← neg_schemeM2_eq_double_integral L Q hu ε s b, norm_neg]
  exact (norm_schemeM2_le L Q hu hu_bdd ε hs.2).trans (by gcongr; exact hs.1.le)

/-- For separable velocity `u(τ) = ψ(τ) • w`, `schemeM2` reduces identically to `schemeM2Scalar`. -/
theorem schemeM2_smul_eq_scalar (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (w : U) (ψ : ℝ → ℝ) (ε a b : ℝ) :
    schemeM2 L Q (fun τ ↦ ψ τ • w) ε a b = schemeM2Scalar L (Q w) ψ ε a b := by
  simp only [schemeM2_def, schemeM2Scalar_def, smul_smul, intervalIntegral.integral_smul_const,
    map_smul, smul_mul_assoc, sq]
  simp only [mul_smul_comm, smul_smul, intervalIntegral.integral_smul_const]

/-- For separable velocity `u(τ) = ψ(τ) • w`, `schemeM3` reduces identically to `schemeM3Scalar`. -/
theorem schemeM3_smul_eq_scalar (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (w : U) (ψ : ℝ → ℝ) (ε a b : ℝ) :
    schemeM3 L Q (fun τ ↦ ψ τ • w) ε a b = schemeM3Scalar L (Q w) ψ ε a b := by
  simp only [schemeM3_def, schemeM3Scalar_def, smul_smul, intervalIntegral.integral_smul_const,
    map_smul, smul_mul_assoc, pow_succ, pow_zero, one_mul, mul_assoc]
  simp only [mul_smul_comm, smul_smul, intervalIntegral.integral_smul_const, smul_mul_assoc,
    mul_assoc]

/-- For separable velocity `u(τ) = ψ(τ) • w`, `schemeOp2` equals `schemeOp2ScalarStep`. -/
theorem schemeOp2_smul_eq_scalar (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (w : U) (ψ : ℝ → ℝ) (ε Δt : ℝ) (n : ℕ) :
    schemeOp2 L Q (fun τ ↦ ψ τ • w) ε Δt n = schemeOp2ScalarStep L (Q w) ψ ε Δt n := by
  rw [schemeOp2_def, schemeOp2ScalarStep_def, schemeOp1_smul_eq_scalar, schemeM2_smul_eq_scalar]

/-- For separable velocity `u(τ) = ψ(τ) • w`, `schemeOp3` equals `schemeOp3ScalarStep`. -/
theorem schemeOp3_smul_eq_scalar (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (w : U) (ψ : ℝ → ℝ) (ε Δt : ℝ) (n : ℕ) :
    schemeOp3 L Q (fun τ ↦ ψ τ • w) ε Δt n = schemeOp3ScalarStep L (Q w) ψ ε Δt n := by
  rw [schemeOp3_def, schemeOp3ScalarStep_def, schemeOp2_smul_eq_scalar, schemeM3_smul_eq_scalar]

/-- For separable velocity `u(τ) = ψ(τ) • w`, `schemeIter2` equals `schemeIter2Scalar`. -/
theorem schemeIter2_smul_eq_scalar (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (w : U) (ψ : ℝ → ℝ) (ε Δt : ℝ) (c₀ : E) (n : ℕ) :
    schemeIter2 L Q (fun τ ↦ ψ τ • w) ε Δt c₀ n = schemeIter2Scalar L (Q w) ψ ε Δt c₀ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, schemeOp2_smul_eq_scalar]

/-- For separable velocity `u(τ) = ψ(τ) • w`, `schemeIter3` equals `schemeIter3Scalar`. -/
theorem schemeIter3_smul_eq_scalar (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (w : U) (ψ : ℝ → ℝ) (ε Δt : ℝ) (c₀ : E) (n : ℕ) :
    schemeIter3 L Q (fun τ ↦ ψ τ • w) ε Δt c₀ n = schemeIter3Scalar L (Q w) ψ ε Δt c₀ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, schemeOp3_smul_eq_scalar]

end OperatorIdentities

section CompleteEOnly

variable [CompleteSpace E]

/-- For `U = ℝ` with `Q = id.smulRight Q_op`, `schemeM2` equals `schemeM2Scalar`. -/
theorem schemeM2_real_eq_scalar (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε a b : ℝ) :
    schemeM2 L ((ContinuousLinearMap.id ℝ ℝ).smulRight Q_op) ψ ε a b =
      schemeM2Scalar L Q_op ψ ε a b := by
  simpa using schemeM2_smul_eq_scalar L ((ContinuousLinearMap.id ℝ ℝ).smulRight Q_op)
    (1 : ℝ) ψ ε a b

/-- For `U = ℝ` with `Q = id.smulRight Q_op`, `schemeM3` equals `schemeM3Scalar`. -/
theorem schemeM3_real_eq_scalar (L Q_op : E →L[ℝ] E) (ψ : ℝ → ℝ) (ε a b : ℝ) :
    schemeM3 L ((ContinuousLinearMap.id ℝ ℝ).smulRight Q_op) ψ ε a b =
      schemeM3Scalar L Q_op ψ ε a b := by
  simpa using schemeM3_smul_eq_scalar L ((ContinuousLinearMap.id ℝ ℝ).smulRight Q_op)
    (1 : ℝ) ψ ε a b

end CompleteEOnly

end PicardOperators

section ConvergenceAnalysis

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

private lemma clm_add_apply (A B : E →L[ℝ] E) (x : E) : (A + B) x = A x + B x := by rfl
private lemma clm_sub_apply (A B : E →L[ℝ] E) (x : E) : (A - B) x = A x - B x := by rfl
private lemma clm_neg_apply (A : E →L[ℝ] E) (x : E) : (-A) x = -A x := by rfl
private lemma clm_mul_apply (A B : E →L[ℝ] E) (x : E) : (A * B) x = A (B x) := by rfl

private lemma clm_apply_ringInverse_of_isUnit {A : E →L[ℝ] E} (hA : IsUnit A) (y : E) :
    A (Ring.inverse A y) = y := by
  obtain ⟨u, rfl⟩ := hA
  change ((u : E →L[ℝ] E) * Ring.inverse (u : E →L[ℝ] E)) y = y
  rw [Ring.inverse_unit, Units.mul_inv]; rfl

private lemma error_step_of_duhamel {A P : E →L[ℝ] E} {x0 x1 y0 y1 R : E}
    (hAP : A = 1 - P) (hUnit : IsUnit A) (hy : y1 = Ring.inverse A y0)
    (hx : x1 - x0 = P x1 + R) :
    (x1 - y1) - (x0 - y0) = P (x1 - y1) + R := by
  have hnum : A y1 = y0 := by rw [hy]; exact clm_apply_ringInverse_of_isUnit hUnit y0
  have hy_step : y1 - y0 = P y1 := by
    rw [hAP, clm_sub_apply, one_apply_eq_self] at hnum
    rw [← hnum]; abel
  calc (x1 - y1) - (x0 - y0) = (x1 - x0) - (y1 - y0) := by abel
    _ = (P x1 + R) - P y1 := by rw [hx, hy_step]
    _ = P (x1 - y1) + R := by rw [map_sub]; abel

private lemma le_inv_mul_of_mul_le {d x y : ℝ} (hd : 0 < d) (h : d * x ≤ y) :
    x ≤ d⁻¹ * y := by
  calc x = d⁻¹ * (d * x) := by rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
    _ ≤ d⁻¹ * y := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)

/-- First-order shifted recurrence step `E_next + Δt ≤ (1 - K₃ Δt)⁻¹ (E_n + Δt)`. -/
theorem shifted_recurrence_first_order {E_n E_next K₃ Δt : ℝ}
    (hden : 0 < 1 - K₃ * Δt) (hrec : (1 - K₃ * Δt) * E_next - K₃ * Δt ^ 2 ≤ E_n) :
    E_next + Δt ≤ (1 - K₃ * Δt)⁻¹ * (E_n + Δt) :=
  le_inv_mul_of_mul_le hden (by linarith)

/-- Second-order shifted recurrence step with shift `K₃ Δt² / (1 + K₃ Δt)`. -/
theorem shifted_recurrence_second_order {E_n E_next K₃ Δt : ℝ}
    (hK₃ : 0 ≤ K₃) (hΔt : 0 ≤ Δt) (hden : 0 < 1 - K₃ * Δt - K₃ ^ 2 * Δt ^ 2)
    (hrec : (1 - K₃ * Δt - K₃ ^ 2 * Δt ^ 2) * E_next - K₃ ^ 2 * Δt ^ 3 ≤ E_n) :
    let α := K₃ * Δt ^ 2 / (1 + K₃ * Δt)
    E_next + α ≤ (1 - K₃ * Δt - K₃ ^ 2 * Δt ^ 2)⁻¹ * (E_n + α) := by
  intro α
  have hS : 0 < 1 + K₃ * Δt := by positivity
  have hid : (1 - K₃ * Δt - K₃ ^ 2 * Δt ^ 2) * α + K₃ ^ 2 * Δt ^ 3 = α := by
    dsimp only [α]; field_simp [hS.ne']; ring
  exact le_inv_mul_of_mul_le hden (by linarith)

/-- Third-order shifted recurrence step with shift `K₃² Δt³ / (1 + K₃ Δt + K₃² Δt²)`. -/
theorem shifted_recurrence_third_order {E_n E_next K₃ Δt : ℝ}
    (hK₃ : 0 ≤ K₃) (hΔt : 0 ≤ Δt)
    (hden : 0 < 1 - K₃ * Δt - K₃ ^ 2 * Δt ^ 2 - K₃ ^ 3 * Δt ^ 3)
    (hrec :
      (1 - K₃ * Δt - K₃ ^ 2 * Δt ^ 2 - K₃ ^ 3 * Δt ^ 3) * E_next - K₃ ^ 3 * Δt ^ 4 ≤ E_n) :
    let α := K₃ ^ 2 * Δt ^ 3 / (1 + K₃ * Δt + K₃ ^ 2 * Δt ^ 2)
    E_next + α ≤ (1 - K₃ * Δt - K₃ ^ 2 * Δt ^ 2 - K₃ ^ 3 * Δt ^ 3)⁻¹ * (E_n + α) := by
  intro α
  have hS : 0 < 1 + K₃ * Δt + K₃ ^ 2 * Δt ^ 2 := by positivity
  have hid : (1 - K₃ * Δt - K₃ ^ 2 * Δt ^ 2 - K₃ ^ 3 * Δt ^ 3) * α + K₃ ^ 3 * Δt ^ 4 = α := by
    dsimp only [α]; field_simp [hS.ne']; ring
  exact le_inv_mul_of_mul_le hden (by linarith)

private lemma step_poly_small {K₃ Δt : ℝ} (hK₃ : 0 ≤ K₃) (hΔt_pos : 0 < Δt)
    (hΔt_lt : Δt < 1 / (4 * (K₃ + 1))) :
    K₃ * Δt + K₃ ^ 2 * Δt ^ 2 + K₃ ^ 3 * Δt ^ 3 < 1 / 2 ∧
      K₃ * Δt + K₃ ^ 2 * Δt ^ 2 + K₃ ^ 3 * Δt ^ 3 ≤ 2 * K₃ * Δt := by
  have hpos : 0 < 4 * (K₃ + 1) := by positivity
  have h4 : 4 * (K₃ + 1) * Δt < 1 := by
    calc 4 * (K₃ + 1) * Δt < 4 * (K₃ + 1) * (1 / (4 * (K₃ + 1))) := by gcongr
      _ = 1 := mul_one_div_cancel hpos.ne'
  set r := K₃ * Δt
  have hr0 : 0 ≤ r := mul_nonneg hK₃ hΔt_pos.le
  have hr1 : r < 1 / 4 := by dsimp only [r]; nlinarith
  have hr2 : K₃ ^ 2 * Δt ^ 2 ≤ (1 / 4) * r := by
    have hsq : K₃ ^ 2 * Δt ^ 2 = r * r := by dsimp only [r]; ring
    nlinarith
  have hr3 : K₃ ^ 3 * Δt ^ 3 ≤ (1 / 16) * r := by
    have hcu : K₃ ^ 3 * Δt ^ 3 = (K₃ ^ 2 * Δt ^ 2) * r := by dsimp only [r]; ring
    nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma inv_one_sub_pow_le_exp {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    ((1 - q)⁻¹) ^ n ≤ Real.exp (2 * q * n) := by
  have h1q : 0 < 1 - q := by linarith
  have hstep : (1 - q)⁻¹ ≤ 2 * q + 1 := by
    calc (1 - q)⁻¹ = (1 - q)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (1 - q)⁻¹ * ((1 - q) * (2 * q + 1)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr h1q.le)
      _ = 2 * q + 1 := by rw [← mul_assoc, inv_mul_cancel₀ h1q.ne', one_mul]
  calc ((1 - q)⁻¹) ^ n
      ≤ (Real.exp (2 * q)) ^ n := pow_le_pow_left₀ (by positivity)
        (hstep.trans (Real.add_one_le_exp (2 * q))) n
    _ = Real.exp (n * (2 * q)) := (Real.exp_nat_mul (2 * q) n).symm
    _ = Real.exp (2 * q * n) := by ring_nf

private lemma iterate_shifted_bound {err : ℕ → ℝ} {q α : ℝ} {M : ℕ}
    (herr0 : err 0 = 0) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (hα : 0 ≤ α)
    (hstep : ∀ m < M, err (m + 1) + α ≤ (1 - q)⁻¹ * (err m + α)) {n : ℕ} (hn : n ≤ M) :
    err n ≤ Real.exp (2 * q * M) * α := by
  have h1q : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
  have hind : ∀ m ≤ M, err m + α ≤ ((1 - q)⁻¹) ^ m * α := fun m hm ↦ by
    induction m with
    | zero => simp [herr0]
    | succ m ih =>
      calc err (m + 1) + α ≤ (1 - q)⁻¹ * (err m + α) := hstep m (Nat.lt_of_succ_le hm)
        _ ≤ (1 - q)⁻¹ * (((1 - q)⁻¹) ^ m * α) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) h1q
        _ = ((1 - q)⁻¹) ^ (m + 1) * α := by rw [← mul_assoc, ← pow_succ']
  have hnm : (n : ℝ) ≤ M := Nat.cast_le.mpr hn
  calc err n ≤ err n + α := le_add_of_nonneg_right hα
    _ ≤ ((1 - q)⁻¹) ^ n * α := hind n hn
    _ ≤ Real.exp (2 * q * n) * α :=
        mul_le_mul_of_nonneg_right (inv_one_sub_pow_le_exp hq0 hq n) hα
    _ ≤ Real.exp (2 * q * M) * α := by gcongr

private lemma continuous_periodic_smul (w : U) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_per : Function.Periodic ψ 1) :
    Continuous (fun τ ↦ ψ τ • w) ∧ Function.Periodic (fun τ ↦ ψ τ • w) 1 :=
  ⟨hψ_cont.smul continuous_const, fun τ ↦ by simp [hψ_per τ]⟩

section AbstractScheme

variable [CompleteSpace E]

private lemma picard_abstract_scheme_uniform
    (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu_cont : Continuous u) (hu_per : Function.Periodic u 1)
    {c₀ : ℝ → E} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) (k : ℕ)
    (op : ℝ → ℝ → ℕ → E →L[ℝ] E) (P : ℝ → ℝ → ℝ → E →L[ℝ] E)
    (iter : ℝ → ℝ → E → ℕ → E) (q_fn α_fn : ℝ → ℝ → ℝ)
    (hop : ∀ ε Δt n, op ε Δt n = 1 - P ε (n * Δt) ((n + 1) * Δt))
    (hiter0 : ∀ ε Δt x, iter ε Δt x 0 = x)
    (hiters : ∀ ε Δt x n, iter ε Δt x (n + 1) = Ring.inverse (op ε Δt n) (iter ε Δt x n))
    (hP_norm : ∀ (M_u : ℝ), (∀ t, ‖u t‖ ≤ M_u) → ∀ (K₃ : ℝ), ‖L‖ + ‖Q‖ * M_u ≤ K₃ →
      ∀ (ε a b : ℝ), a ≤ b → ‖P ε a b‖ ≤ q_fn K₃ (b - a))
    (hq_bounds : ∀ (K₃ Δt : ℝ), 0 ≤ K₃ → 0 < Δt → Δt < 1 / (4 * (K₃ + 1)) →
      0 ≤ q_fn K₃ Δt ∧ q_fn K₃ Δt < 1 / 2 ∧ q_fn K₃ Δt ≤ 2 * K₃ * Δt)
    (hα_bounds : ∀ (K₃ Δt : ℝ), 0 ≤ K₃ → 0 < Δt →
      0 ≤ α_fn K₃ Δt ∧ α_fn K₃ Δt ≤ K₃ ^ (k - 1) * Δt ^ k)
    (hshift : ∀ (E_n E_next K₃ Δt : ℝ), 0 ≤ K₃ → 0 ≤ Δt → 0 < 1 - q_fn K₃ Δt →
      (1 - q_fn K₃ Δt) * E_next - K₃ ^ k * Δt ^ (k + 1) ≤ E_n →
      E_next + α_fn K₃ Δt ≤ (1 - q_fn K₃ Δt)⁻¹ * (E_n + α_fn K₃ Δt))
    (hduh_rem : ∀ (M_u C₀ : ℝ), (∀ t, ‖u t‖ ≤ M_u) → ∀ (x : E), ‖x‖ ≤ C₀ →
      ∀ (K₃ : ℝ), max (((‖L‖ + ‖Q‖ * M_u) * C₀ *
        Real.exp ((‖L‖ + ‖Q‖ * M_u) * t_fin)) * (‖L‖ + ‖Q‖ * M_u))
          (‖L‖ + ‖Q‖ * M_u) ≤ K₃ →
      ∀ (ε a b Δt : ℝ), 0 ≤ a → a ≤ b → b ≤ t_fin → b - a = Δt →
      ∃ R : E, oscillatorySol L Q u ε x b - oscillatorySol L Q u ε x a =
          P ε a b (oscillatorySol L Q u ε x b) + R ∧ ‖R‖ ≤ K₃ ^ k * Δt ^ (k + 1)) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ → IsUnit (op ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L Q u ε (c₀ ε) (n * Δt) - iter ε Δt (c₀ ε) n‖ ≤ K * Δt ^ k) := by
  obtain ⟨M_u, hM_u, hu_bdd⟩ := exists_bound_of_continuous_periodic hu_cont hu_per
  obtain ⟨C₀_raw, hC₀_raw⟩ := hc₀
  set C₀ := max C₀_raw 0
  have hC₀ : ∀ ε > 0, ‖c₀ ε‖ ≤ C₀ := fun ε hε ↦ (hC₀_raw ε hε).trans (le_max_left _ _)
  set K₂ := ‖L‖ + ‖Q‖ * M_u
  have hK₂ : 0 ≤ K₂ := by positivity
  set K₃ := max ((K₂ * C₀ * Real.exp (K₂ * t_fin)) * K₂) K₂
  have hK₂_le : K₂ ≤ K₃ := le_max_right _ _
  have hK₃ : 0 ≤ K₃ := hK₂.trans hK₂_le
  set Δt₀ := 1 / (4 * (K₃ + 1))
  have hisUnit : ∀ ε : ℝ, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ → IsUnit (op ε Δt n) := by
    intro ε n Δt hΔt_pos hΔt_lt
    rw [hop]
    have hP := hP_norm M_u hu_bdd K₃ hK₂_le ε (n * Δt) ((n + 1) * Δt) (by linarith)
    rw [show ((n : ℝ) + 1) * Δt - n * Δt = Δt by ring] at hP
    exact isUnit_one_sub_of_norm_lt_one
      (hP.trans_lt (by linarith [(hq_bounds K₃ Δt hK₃ hΔt_pos hΔt_lt).2.1]))
  refine ⟨Δt₀, by positivity, Real.exp (4 * K₃ * t_fin) * K₃ ^ (k - 1), by positivity,
    fun ε _ n Δt h1 h2 ↦ hisUnit ε n Δt h1 h2, ?_⟩
  intro ε hε M hM hΔt_lt n hn Δt
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hΔt_pos : 0 < Δt := div_pos ht_fin hM_pos
  have hMΔt : (M : ℝ) * Δt = t_fin := mul_div_cancel₀ t_fin hM_pos.ne'
  obtain ⟨hq0, hq_lt, hq_le⟩ := hq_bounds K₃ Δt hK₃ hΔt_pos hΔt_lt
  obtain ⟨hα0, hα_le⟩ := hα_bounds K₃ Δt hK₃ hΔt_pos
  set err : ℕ → ℝ := fun m ↦ ‖oscillatorySol L Q u ε (c₀ ε) (m * Δt) - iter ε Δt (c₀ ε) m‖
  have hstep : ∀ m < M,
      err (m + 1) + α_fn K₃ Δt ≤ (1 - q_fn K₃ Δt)⁻¹ * (err m + α_fn K₃ Δt) := by
    intro m hm
    have hab : (m : ℝ) * Δt ≤ (m + 1) * Δt := by linarith
    have hsub : ((m : ℝ) + 1) * Δt - m * Δt = Δt := by ring
    have hm1 : ((m : ℝ) + 1) * Δt ≤ t_fin := by
      have hm_le : (m + 1 : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt hm
      nlinarith
    obtain ⟨R, hduh, hR_norm⟩ := hduh_rem M_u C₀ hu_bdd (c₀ ε) (hC₀ ε hε) K₃ le_rfl
      ε (m * Δt) ((m + 1) * Δt) Δt (by positivity) hab hm1 hsub
    set e_next := oscillatorySol L Q u ε (c₀ ε) ((m + 1 : ℕ) * Δt) - iter ε Δt (c₀ ε) (m + 1)
    have herr_eq : e_next - (oscillatorySol L Q u ε (c₀ ε) (m * Δt) - iter ε Δt (c₀ ε) m) =
        P ε (m * Δt) ((m + 1) * Δt) e_next + R := by
      dsimp only [e_next]; rw [Nat.cast_add_one]
      exact error_step_of_duhamel (hop ε Δt m) (hisUnit ε m Δt hΔt_pos hΔt_lt)
        (hiters ε Δt (c₀ ε) m) hduh
    have hPe : ‖P ε (m * Δt) ((m + 1) * Δt) e_next‖ ≤ q_fn K₃ Δt * err (m + 1) := by
      have hp := hP_norm M_u hu_bdd K₃ hK₂_le ε (m * Δt) ((m + 1) * Δt) hab
      rw [hsub] at hp
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    have hdiff : err (m + 1) - err m ≤ q_fn K₃ Δt * err (m + 1) + K₃ ^ k * Δt ^ (k + 1) :=
      (norm_sub_norm_le _ _).trans
        (herr_eq ▸ (norm_add_le _ _).trans (add_le_add hPe hR_norm))
    exact hshift (err m) (err (m + 1)) K₃ Δt hK₃ hΔt_pos.le (by linarith) (by linarith)
  have hbound := iterate_shifted_bound (by simp [err, hiter0]) hq0 hq_lt.le hα0 hstep hn
  have h2qM : 2 * q_fn K₃ Δt * M ≤ 4 * K₃ * t_fin := by
    calc 2 * q_fn K₃ Δt * M ≤ 2 * (2 * K₃ * Δt) * M := by gcongr
      _ = 4 * K₃ * ((M : ℝ) * Δt) := by ring
      _ = 4 * K₃ * t_fin := by rw [hMΔt]
  calc err n ≤ Real.exp (2 * q_fn K₃ Δt * M) * α_fn K₃ Δt := hbound
    _ ≤ Real.exp (4 * K₃ * t_fin) * (K₃ ^ (k - 1) * Δt ^ k) :=
        mul_le_mul (Real.exp_le_exp.mpr h2qM) hα_le hα0 (Real.exp_pos _).le
    _ = (Real.exp (4 * K₃ * t_fin) * K₃ ^ (k - 1)) * Δt ^ k := by ring

end AbstractScheme

section DuhamelAndConvergence
variable [CompleteSpace E] [CompleteSpace U]

omit [CompleteSpace E] in
private lemma integral_clm_sol_split {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {c : ℝ → E} (hc : Continuous c) (a b : ℝ) :
    (∫ s in a..b, A s (c s)) =
      (∫ s in a..b, A s) (c b) + ∫ s in a..b, A s (c s - c b) := by
  have hsplit : ∀ s, A s (c s) = A s (c b) + A s (c s - c b) := fun s ↦ by
    rw [← map_add, add_sub_cancel]
  simp_rw [hsplit]
  rw [integral_add_cont a b (hA.clm_apply continuous_const)
    (hA.clm_apply (cont_sub hc continuous_const)), integral_clm_apply a b (c b) hA]

/-- First-order backward Duhamel expansion on `[a, b]`. -/
theorem oscillatorySol_duhamel_first (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε : ℝ) (c₀ : E) (a b : ℝ) :
    oscillatorySol L Q u ε c₀ b - oscillatorySol L Q u ε c₀ a =
      picardInt1 L Q u ε a b (oscillatorySol L Q u ε c₀ b) +
        ∫ s in a..b, oscillatoryGen L Q u ε s
          (oscillatorySol L Q u ε c₀ s - oscillatorySol L Q u ε c₀ b) := by
  rw [oscillatorySol_sub_eq_integral L Q hu ε c₀ a b,
    integral_clm_sol_split (continuous_oscillatoryGen L Q hu ε)
      (continuous_oscillatorySol L Q hu ε c₀) a b,
    ← picardInt1_eq_integral L Q hu ε a b]

/-- Second-order backward Duhamel integral identity on `[a, b]`. -/
theorem oscillatorySol_duhamel_second (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε : ℝ) (c₀ : E) (a b : ℝ) :
    oscillatorySol L Q u ε c₀ b - oscillatorySol L Q u ε c₀ a =
      picardInt1 L Q u ε a b (oscillatorySol L Q u ε c₀ b) -
        ∫ s in a..b, oscillatoryGen L Q u ε s
          (∫ σ in s..b, oscillatoryGen L Q u ε σ (oscillatorySol L Q u ε c₀ σ)) := by
  rw [oscillatorySol_duhamel_first L Q hu ε c₀ a b]
  have hsub : ∀ s,
      oscillatoryGen L Q u ε s (oscillatorySol L Q u ε c₀ s - oscillatorySol L Q u ε c₀ b) =
        -oscillatoryGen L Q u ε s
          (∫ σ in s..b, oscillatoryGen L Q u ε σ (oscillatorySol L Q u ε c₀ σ)) := fun s ↦ by
    rw [← neg_sub (oscillatorySol L Q u ε c₀ b), map_neg,
      oscillatorySol_sub_eq_integral L Q hu ε c₀ s b]
  simp_rw [hsub, intervalIntegral.integral_neg, sub_eq_add_neg]

/-- Second-order backward Duhamel expansion isolating `schemeM2` and the double-integral
remainder on `[a, b]`. -/
theorem oscillatorySol_duhamel_second_rem (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε : ℝ) (c₀ : E) (a b : ℝ) :
    oscillatorySol L Q u ε c₀ b - oscillatorySol L Q u ε c₀ a =
      picardInt1 L Q u ε a b (oscillatorySol L Q u ε c₀ b) +
        schemeM2 L Q u ε a b (oscillatorySol L Q u ε c₀ b) -
        ∫ s in a..b, oscillatoryGen L Q u ε s (∫ σ in s..b, oscillatoryGen L Q u ε σ
          (oscillatorySol L Q u ε c₀ σ - oscillatorySol L Q u ε c₀ b)) := by
  have hG := continuous_oscillatoryGen L Q hu ε
  have hc := continuous_oscillatorySol L Q hu ε c₀
  have hG_prod := cont_mul hG (continuous_integral_right hG b)
  rw [oscillatorySol_duhamel_second L Q hu ε c₀ a b]
  have hinner : ∀ s,
      oscillatoryGen L Q u ε s
          (∫ σ in s..b, oscillatoryGen L Q u ε σ (oscillatorySol L Q u ε c₀ σ)) =
        (oscillatoryGen L Q u ε s * ∫ σ in s..b, oscillatoryGen L Q u ε σ)
            (oscillatorySol L Q u ε c₀ b) +
          oscillatoryGen L Q u ε s (∫ σ in s..b, oscillatoryGen L Q u ε σ
            (oscillatorySol L Q u ε c₀ σ - oscillatorySol L Q u ε c₀ b)) := fun s ↦ by
    rw [integral_clm_sol_split hG hc s b, map_add, clm_mul_apply]
  simp_rw [hinner]
  rw [integral_add_cont a b (hG_prod.clm_apply continuous_const)
      (hG.clm_apply (continuous_integral_right (hG.clm_apply (cont_sub hc continuous_const)) b)),
    integral_clm_apply a b _ hG_prod, ← neg_schemeM2_eq_double_integral L Q hu ε a b,
    clm_neg_apply]
  abel

/-- Third-order backward Duhamel integral identity on `[a, b]`. -/
theorem oscillatorySol_duhamel_third (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε : ℝ) (c₀ : E) (a b : ℝ) :
    oscillatorySol L Q u ε c₀ b - oscillatorySol L Q u ε c₀ a =
      picardInt1 L Q u ε a b (oscillatorySol L Q u ε c₀ b) +
        schemeM2 L Q u ε a b (oscillatorySol L Q u ε c₀ b) +
        ∫ s in a..b, oscillatoryGen L Q u ε s (∫ σ in s..b, oscillatoryGen L Q u ε σ
          (∫ ρ in σ..b, oscillatoryGen L Q u ε ρ (oscillatorySol L Q u ε c₀ ρ))) := by
  rw [oscillatorySol_duhamel_second_rem L Q hu ε c₀ a b]
  have hsub : ∀ s,
      oscillatoryGen L Q u ε s (∫ σ in s..b, oscillatoryGen L Q u ε σ
          (oscillatorySol L Q u ε c₀ σ - oscillatorySol L Q u ε c₀ b)) =
        -oscillatoryGen L Q u ε s (∫ σ in s..b, oscillatoryGen L Q u ε σ
          (∫ ρ in σ..b, oscillatoryGen L Q u ε ρ (oscillatorySol L Q u ε c₀ ρ))) := fun s ↦ by
    have hσ : ∀ σ,
        oscillatoryGen L Q u ε σ (oscillatorySol L Q u ε c₀ σ - oscillatorySol L Q u ε c₀ b) =
          -oscillatoryGen L Q u ε σ
            (∫ ρ in σ..b, oscillatoryGen L Q u ε ρ (oscillatorySol L Q u ε c₀ ρ)) := fun σ ↦ by
      rw [← neg_sub (oscillatorySol L Q u ε c₀ b), map_neg,
        oscillatorySol_sub_eq_integral L Q hu ε c₀ σ b]
    simp_rw [hσ, intervalIntegral.integral_neg, map_neg]
  simp_rw [hsub, intervalIntegral.integral_neg, sub_neg_eq_add]

/-- Third-order backward Duhamel expansion isolating `schemeM3` and the triple-integral
remainder on `[a, b]`. -/
theorem oscillatorySol_duhamel_third_rem (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε : ℝ) (c₀ : E) (a b : ℝ) :
    oscillatorySol L Q u ε c₀ b - oscillatorySol L Q u ε c₀ a =
      picardInt1 L Q u ε a b (oscillatorySol L Q u ε c₀ b) +
        schemeM2 L Q u ε a b (oscillatorySol L Q u ε c₀ b) +
        schemeM3 L Q u ε a b (oscillatorySol L Q u ε c₀ b) +
        ∫ s in a..b, oscillatoryGen L Q u ε s (∫ σ in s..b, oscillatoryGen L Q u ε σ
          (∫ ρ in σ..b, oscillatoryGen L Q u ε ρ
            (oscillatorySol L Q u ε c₀ ρ - oscillatorySol L Q u ε c₀ b))) := by
  have hG := continuous_oscillatoryGen L Q hu ε
  have hc := continuous_oscillatorySol L Q hu ε c₀
  have hc_sub := cont_sub hc (continuous_const (y := oscillatorySol L Q u ε c₀ b))
  have hG_IG := cont_mul hG (continuous_integral_right hG b)
  have hG_IIG := cont_mul hG (continuous_integral_right hG_IG b)
  rw [oscillatorySol_duhamel_third L Q hu ε c₀ a b]
  have hinner : ∀ s,
      oscillatoryGen L Q u ε s (∫ σ in s..b, oscillatoryGen L Q u ε σ
          (∫ ρ in σ..b, oscillatoryGen L Q u ε ρ (oscillatorySol L Q u ε c₀ ρ))) =
        (oscillatoryGen L Q u ε s *
            ∫ σ in s..b, oscillatoryGen L Q u ε σ * ∫ ρ in σ..b, oscillatoryGen L Q u ε ρ)
          (oscillatorySol L Q u ε c₀ b) +
        oscillatoryGen L Q u ε s (∫ σ in s..b, oscillatoryGen L Q u ε σ
          (∫ ρ in σ..b, oscillatoryGen L Q u ε ρ
            (oscillatorySol L Q u ε c₀ ρ - oscillatorySol L Q u ε c₀ b))) := fun s ↦ by
    have hinner2 : ∀ σ,
        oscillatoryGen L Q u ε σ
            (∫ ρ in σ..b, oscillatoryGen L Q u ε ρ (oscillatorySol L Q u ε c₀ ρ)) =
          (oscillatoryGen L Q u ε σ * ∫ ρ in σ..b, oscillatoryGen L Q u ε ρ)
              (oscillatorySol L Q u ε c₀ b) +
            oscillatoryGen L Q u ε σ (∫ ρ in σ..b, oscillatoryGen L Q u ε ρ
              (oscillatorySol L Q u ε c₀ ρ - oscillatorySol L Q u ε c₀ b)) := fun σ ↦ by
      rw [integral_clm_sol_split hG hc σ b, map_add, clm_mul_apply]
    simp_rw [hinner2]
    rw [integral_add_cont s b (hG_IG.clm_apply continuous_const)
        (hG.clm_apply (continuous_integral_right (hG.clm_apply hc_sub) b)),
      map_add, integral_clm_apply s b _ hG_IG, clm_mul_apply]
  simp_rw [hinner]
  rw [integral_add_cont a b (hG_IIG.clm_apply continuous_const)
      (hG.clm_apply (continuous_integral_right
        (hG.clm_apply (continuous_integral_right (hG.clm_apply hc_sub) b)) b)),
    integral_clm_apply a b _ hG_IIG, ← schemeM3_eq_triple_integral L Q hu ε a b]
  abel

/-- Exact step error identity for the first-order oscillatory Picard scheme. -/
theorem schemeIter1_error_step (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε Δt : ℝ) (c₀ : E) (n : ℕ)
    (hUnit : IsUnit (schemeOp1 L Q u ε Δt n)) :
    let e := fun k : ℕ ↦ oscillatorySol L Q u ε c₀ (k * Δt) - schemeIter1 L Q u ε Δt c₀ k
    e (n + 1) - e n =
      picardInt1 L Q u ε (n * Δt) ((n + 1) * Δt) (e (n + 1)) +
        ∫ s in (n * Δt)..((n + 1) * Δt), oscillatoryGen L Q u ε s
          (oscillatorySol L Q u ε c₀ s - oscillatorySol L Q u ε c₀ ((n + 1) * Δt)) := by
  intro e; dsimp only [e]; rw [Nat.cast_add_one]
  exact error_step_of_duhamel (schemeOp1_def L Q u ε Δt n) hUnit
    (schemeIter1_succ L Q u ε Δt c₀ n)
    (oscillatorySol_duhamel_first L Q hu ε c₀ (n * Δt) ((n + 1) * Δt))

/-- Exact step error identity for the second-order oscillatory Picard scheme. -/
theorem schemeIter2_error_step (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε Δt : ℝ) (c₀ : E) (n : ℕ)
    (hUnit : IsUnit (schemeOp2 L Q u ε Δt n)) :
    let e := fun k : ℕ ↦ oscillatorySol L Q u ε c₀ (k * Δt) - schemeIter2 L Q u ε Δt c₀ k
    e (n + 1) - e n =
      picardInt1 L Q u ε (n * Δt) ((n + 1) * Δt) (e (n + 1)) +
        schemeM2 L Q u ε (n * Δt) ((n + 1) * Δt) (e (n + 1)) -
        ∫ s in (n * Δt)..((n + 1) * Δt), oscillatoryGen L Q u ε s
          (∫ σ in s..((n + 1) * Δt), oscillatoryGen L Q u ε σ
            (oscillatorySol L Q u ε c₀ σ - oscillatorySol L Q u ε c₀ ((n + 1) * Δt))) := by
  intro e; dsimp only [e]; rw [Nat.cast_add_one]
  have h := error_step_of_duhamel
    (P := picardInt1 L Q u ε (n * Δt) ((n + 1) * Δt) + schemeM2 L Q u ε (n * Δt) ((n + 1) * Δt))
    (by rw [schemeOp2_def, schemeOp1_def]; abel) hUnit (schemeIter2_succ L Q u ε Δt c₀ n)
    (by rw [clm_add_apply, ← sub_eq_add_neg]
        exact oscillatorySol_duhamel_second_rem L Q hu ε c₀ (n * Δt) ((n + 1) * Δt))
  rw [clm_add_apply, ← sub_eq_add_neg] at h
  exact h

/-- Exact step error identity for the third-order oscillatory Picard scheme. -/
theorem schemeIter3_error_step (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu : Continuous u) (ε Δt : ℝ) (c₀ : E) (n : ℕ)
    (hUnit : IsUnit (schemeOp3 L Q u ε Δt n)) :
    let e := fun k : ℕ ↦ oscillatorySol L Q u ε c₀ (k * Δt) - schemeIter3 L Q u ε Δt c₀ k
    e (n + 1) - e n =
      picardInt1 L Q u ε (n * Δt) ((n + 1) * Δt) (e (n + 1)) +
        schemeM2 L Q u ε (n * Δt) ((n + 1) * Δt) (e (n + 1)) +
        schemeM3 L Q u ε (n * Δt) ((n + 1) * Δt) (e (n + 1)) +
        ∫ s in (n * Δt)..((n + 1) * Δt), oscillatoryGen L Q u ε s
          (∫ σ in s..((n + 1) * Δt), oscillatoryGen L Q u ε σ
            (∫ ρ in σ..((n + 1) * Δt), oscillatoryGen L Q u ε ρ
              (oscillatorySol L Q u ε c₀ ρ - oscillatorySol L Q u ε c₀ ((n + 1) * Δt)))) := by
  intro e; dsimp only [e]
  rw [Nat.cast_add_one, ← clm_add_apply, ← clm_add_apply]
  refine error_step_of_duhamel ?_ hUnit (schemeIter3_succ L Q u ε Δt c₀ n) ?_
  · rw [schemeOp3_def, schemeOp2_def, schemeOp1_def]; abel
  · rw [clm_add_apply, clm_add_apply]
    exact oscillatorySol_duhamel_third_rem L Q hu ε c₀ (n * Δt) ((n + 1) * Δt)

/-- Uniform invertibility and global `O(Δt)` convergence of the first-order oscillatory Picard
scheme across all `ε > 0`. -/
theorem picard_first_order_uniform (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu_cont : Continuous u) (hu_per : Function.Periodic u 1)
    {c₀ : ℝ → E} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ → IsUnit (schemeOp1 L Q u ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L Q u ε (c₀ ε) (n * Δt) -
            schemeIter1 L Q u ε Δt (c₀ ε) n‖ ≤ K * Δt) := by
  obtain ⟨Δt₀, hΔt₀, K, hK, h1, h2⟩ := picard_abstract_scheme_uniform L Q hu_cont hu_per hc₀
    ht_fin 1 (schemeOp1 L Q u) (picardInt1 L Q u) (schemeIter1 L Q u)
    (fun K₃ Δt ↦ K₃ * Δt) (fun _ Δt ↦ Δt)
    (fun ε Δt n ↦ schemeOp1_def L Q u ε Δt n) (fun ε Δt x ↦ schemeIter1_zero L Q u ε Δt x)
    (fun ε Δt x n ↦ schemeIter1_succ L Q u ε Δt x n)
    (fun _ hu_bdd _ hK₃ ε _ _ hab ↦ (norm_picardInt1_le L Q hu_cont hu_bdd ε hab).trans
      (mul_le_mul_of_nonneg_right hK₃ (sub_nonneg.mpr hab)))
    (fun K₃ Δt hK₃ hpos hlt ↦ by
      obtain ⟨h_lt, _⟩ := step_poly_small hK₃ hpos hlt
      have hnonneg : 0 ≤ K₃ ^ 2 * Δt ^ 2 + K₃ ^ 3 * Δt ^ 3 := by positivity
      exact ⟨mul_nonneg hK₃ hpos.le, by linarith, by linarith [mul_nonneg hK₃ hpos.le]⟩)
    (fun _ _ _ hpos ↦ ⟨hpos.le, by simp⟩)
    (fun _ _ _ _ _ _ hden hrec ↦
      shifted_recurrence_first_order hden (by simpa only [pow_one] using hrec))
    (fun _ _ hu_bdd x hx K₃ hK₃ ε a b Δt ha hab hb hba ↦
      ⟨_, oscillatorySol_duhamel_first L Q hu_cont ε x a b,
        (norm_rem1_le L Q hu_cont hu_bdd hx ε ha hab hb hba.le).trans (by
          simpa only [pow_one] using
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hK₃) (sq_nonneg Δt))⟩)
  exact ⟨Δt₀, hΔt₀, K, hK, h1, fun ε hε M hM hlt n hn ↦ by
    simpa only [pow_one] using h2 ε hε M hM hlt n hn⟩

/-- Uniform invertibility and global `O(Δt²)` convergence of the second-order oscillatory
Picard scheme across all `ε > 0`. -/
theorem picard_second_order_uniform (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu_cont : Continuous u) (hu_per : Function.Periodic u 1)
    {c₀ : ℝ → E} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ → IsUnit (schemeOp2 L Q u ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L Q u ε (c₀ ε) (n * Δt) -
            schemeIter2 L Q u ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 2) := by
  refine picard_abstract_scheme_uniform L Q hu_cont hu_per hc₀
    ht_fin 2 (schemeOp2 L Q u) (fun ε a b ↦ picardInt1 L Q u ε a b + schemeM2 L Q u ε a b)
    (schemeIter2 L Q u) (fun K₃ Δt ↦ K₃ * Δt + K₃ ^ 2 * Δt ^ 2)
    (fun K₃ Δt ↦ K₃ * Δt ^ 2 / (1 + K₃ * Δt))
    (fun ε Δt n ↦ by rw [schemeOp2_def, schemeOp1_def]; abel)
    (fun ε Δt x ↦ schemeIter2_zero L Q u ε Δt x) (fun ε Δt x n ↦ schemeIter2_succ L Q u ε Δt x n)
    (fun M_u hu_bdd K₃ hK₃ ε a b hab ↦ by
      have hM_u : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_bdd 0)
      have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_picardInt1_le L Q hu_cont hu_bdd ε hab).trans (by gcongr))
        ((norm_schemeM2_le L Q hu_cont hu_bdd ε hab).trans (by gcongr))))
    (fun K₃ Δt hK₃ hpos hlt ↦ by
      obtain ⟨h_lt, h_le⟩ := step_poly_small hK₃ hpos hlt
      have h3 : 0 ≤ K₃ ^ 3 * Δt ^ 3 := by positivity
      exact ⟨by positivity, by linarith, by linarith⟩)
    (fun K₃ Δt hK₃ hpos ↦ ⟨by positivity, by
      change K₃ * Δt ^ 2 / (1 + K₃ * Δt) ≤ K₃ ^ 1 * Δt ^ 2
      rw [pow_one]
      exact div_le_self (by positivity) (by linarith [mul_nonneg hK₃ hpos.le])⟩)
    (fun _ _ K₃ Δt hK₃ hΔt hden hrec ↦ by
      rw [← sub_sub] at hden hrec ⊢; exact shifted_recurrence_second_order hK₃ hΔt hden hrec)
    (fun M_u C₀ hu_bdd x hx K₃ hK₃ ε a b Δt ha hab hb hba ↦ ⟨_, by
        rw [clm_add_apply, ← sub_eq_add_neg]
        exact oscillatorySol_duhamel_second_rem L Q hu_cont ε x a b,
      by
        rw [norm_neg]
        have hM_u : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_bdd 0)
        have hC₀ : 0 ≤ C₀ := (norm_nonneg x).trans hx
        have hΔt : 0 ≤ Δt := hba ▸ sub_nonneg.mpr hab
        have hK₂_le : ‖L‖ + ‖Q‖ * M_u ≤ K₃ := (le_max_right _ _).trans hK₃
        have hK₁₂_le := (le_max_left _ _).trans hK₃
        have hK₃0 : 0 ≤ K₃ := (by positivity : 0 ≤ ‖L‖ + ‖Q‖ * M_u).trans hK₂_le
        refine (norm_rem2_le L Q hu_cont hu_bdd hx ε ha hab hb hba.le).trans ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hK₂_le hK₁₂_le (by positivity) hK₃0) (by positivity)⟩)

/-- Uniform invertibility and global `O(Δt³)` convergence of the third-order oscillatory
Picard scheme across all `ε > 0`. -/
theorem picard_third_order_uniform (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    {u : ℝ → U} (hu_cont : Continuous u) (hu_per : Function.Periodic u 1)
    {c₀ : ℝ → E} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ → IsUnit (schemeOp3 L Q u ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L Q u ε (c₀ ε) (n * Δt) -
            schemeIter3 L Q u ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 3) := by
  refine picard_abstract_scheme_uniform L Q hu_cont hu_per hc₀
    ht_fin 3 (schemeOp3 L Q u)
    (fun ε a b ↦ picardInt1 L Q u ε a b + schemeM2 L Q u ε a b + schemeM3 L Q u ε a b)
    (schemeIter3 L Q u) (fun K₃ Δt ↦ K₃ * Δt + K₃ ^ 2 * Δt ^ 2 + K₃ ^ 3 * Δt ^ 3)
    (fun K₃ Δt ↦ K₃ ^ 2 * Δt ^ 3 / (1 + K₃ * Δt + K₃ ^ 2 * Δt ^ 2))
    (fun ε Δt n ↦ by rw [schemeOp3_def, schemeOp2_def, schemeOp1_def]; abel)
    (fun ε Δt x ↦ schemeIter3_zero L Q u ε Δt x) (fun ε Δt x n ↦ schemeIter3_succ L Q u ε Δt x n)
    (fun M_u hu_bdd K₃ hK₃ ε a b hab ↦ by
      have hM_u : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_bdd 0)
      have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_picardInt1_le L Q hu_cont hu_bdd ε hab).trans (by gcongr))
        ((norm_schemeM2_le L Q hu_cont hu_bdd ε hab).trans (by gcongr))))
        ((norm_schemeM3_le L Q hu_cont hu_bdd ε hab).trans (by gcongr))))
    (fun K₃ Δt hK₃ hpos hlt ↦ by
      obtain ⟨h_lt, h_le⟩ := step_poly_small hK₃ hpos hlt
      exact ⟨by positivity, h_lt, h_le⟩)
    (fun K₃ Δt hK₃ hpos ↦ ⟨by positivity,
      div_le_self (by positivity)
        (by linarith [show 0 ≤ K₃ * Δt + K₃ ^ 2 * Δt ^ 2 by positivity])⟩)
    (fun _ _ K₃ Δt hK₃ hΔt hden hrec ↦ by
      rw [← sub_sub, ← sub_sub] at hden hrec ⊢
      exact shifted_recurrence_third_order hK₃ hΔt hden hrec)
    (fun M_u C₀ hu_bdd x hx K₃ hK₃ ε a b Δt ha hab hb hba ↦ ⟨_, by
        rw [clm_add_apply, clm_add_apply]
        exact oscillatorySol_duhamel_third_rem L Q hu_cont ε x a b,
      by
        have hM_u : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_bdd 0)
        have hC₀ : 0 ≤ C₀ := (norm_nonneg x).trans hx
        have hK₂0 : 0 ≤ ‖L‖ + ‖Q‖ * M_u := by positivity
        have hK₂_le : ‖L‖ + ‖Q‖ * M_u ≤ K₃ := (le_max_right _ _).trans hK₃
        have hK₁₂_le := (le_max_left _ _).trans hK₃
        have hK₃0 : 0 ≤ K₃ := hK₂0.trans hK₂_le
        refine (norm_rem3_le L Q hu_cont hu_bdd hx ε ha hab hb hba.le).trans ?_
        rw [pow_succ K₃ 2]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ hK₂0 hK₂_le 2) hK₁₂_le (by positivity)
            (pow_nonneg hK₃0 2)) (by positivity)⟩)

/-- Separable-velocity corollary for the first-order oscillatory Picard scheme (`u = ψ • w`). -/
theorem picard_first_order_uniform_smul (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (w : U) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_per : Function.Periodic ψ 1)
    {c₀ : ℝ → E} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp1Scalar L (Q w) ψ ε (n * Δt) ((n + 1) * Δt))) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M, let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L Q (fun τ ↦ ψ τ • w) ε (c₀ ε) (n * Δt) -
            schemeIter1Scalar L (Q w) ψ ε Δt (c₀ ε) n‖ ≤ K * Δt) := by
  obtain ⟨hu_cont, hu_per⟩ := continuous_periodic_smul w hψ_cont hψ_per
  obtain ⟨Δt₀, hΔt₀, K, hK, h1, h2⟩ := picard_first_order_uniform L Q hu_cont hu_per hc₀ ht_fin
  exact ⟨Δt₀, hΔt₀, K, hK, fun ε hε n Δt hpos hlt ↦
    schemeOp1_smul_eq_scalar L Q w ψ ε Δt n ▸ h1 ε hε n Δt hpos hlt,
    fun ε hε M hM hlt n hn ↦ by simpa only [schemeIter1_smul_eq_scalar] using h2 ε hε M hM hlt n hn⟩

/-- Separable-velocity corollary for the second-order oscillatory Picard scheme (`u = ψ • w`). -/
theorem picard_second_order_uniform_smul (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (w : U) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_per : Function.Periodic ψ 1)
    {c₀ : ℝ → E} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp2ScalarStep L (Q w) ψ ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M, let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L Q (fun τ ↦ ψ τ • w) ε (c₀ ε) (n * Δt) -
            schemeIter2Scalar L (Q w) ψ ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 2) := by
  obtain ⟨hu_cont, hu_per⟩ := continuous_periodic_smul w hψ_cont hψ_per
  obtain ⟨Δt₀, hΔt₀, K, hK, h1, h2⟩ := picard_second_order_uniform L Q hu_cont hu_per hc₀ ht_fin
  exact ⟨Δt₀, hΔt₀, K, hK, fun ε hε n Δt hpos hlt ↦
    schemeOp2_smul_eq_scalar L Q w ψ ε Δt n ▸ h1 ε hε n Δt hpos hlt,
    fun ε hε M hM hlt n hn ↦ by simpa only [schemeIter2_smul_eq_scalar] using h2 ε hε M hM hlt n hn⟩

/-- Separable-velocity corollary for the third-order oscillatory Picard scheme (`u = ψ • w`). -/
theorem picard_third_order_uniform_smul (L : E →L[ℝ] E) (Q : U →L[ℝ] E →L[ℝ] E)
    (w : U) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_per : Function.Periodic ψ 1)
    {c₀ : ℝ → E} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp3ScalarStep L (Q w) ψ ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M, let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L Q (fun τ ↦ ψ τ • w) ε (c₀ ε) (n * Δt) -
            schemeIter3Scalar L (Q w) ψ ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 3) := by
  obtain ⟨hu_cont, hu_per⟩ := continuous_periodic_smul w hψ_cont hψ_per
  obtain ⟨Δt₀, hΔt₀, K, hK, h1, h2⟩ := picard_third_order_uniform L Q hu_cont hu_per hc₀ ht_fin
  exact ⟨Δt₀, hΔt₀, K, hK, fun ε hε n Δt hpos hlt ↦
    schemeOp3_smul_eq_scalar L Q w ψ ε Δt n ▸ h1 ε hε n Δt hpos hlt,
    fun ε hε M hM hlt n hn ↦ by simpa only [schemeIter3_smul_eq_scalar] using h2 ε hε M hM hlt n hn⟩

end DuhamelAndConvergence

section ScalarCorollaries

variable [CompleteSpace E]

/-- Scalar-modulated first-order uniform convergence for `c'(t) = (L + ψ(t / ε) • Q_op) c(t)`. -/
theorem picard_first_order_uniform_scalar (L Q_op : E →L[ℝ] E)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_per : Function.Periodic ψ 1)
    {c₀ : ℝ → E} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp1Scalar L Q_op ψ ε (n * Δt) ((n + 1) * Δt))) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M, let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L ((ContinuousLinearMap.id ℝ ℝ).smulRight Q_op) ψ ε (c₀ ε) (n * Δt) -
            schemeIter1Scalar L Q_op ψ ε Δt (c₀ ε) n‖ ≤ K * Δt) := by
  simpa using picard_first_order_uniform_smul L
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Q_op) (1 : ℝ) hψ_cont hψ_per hc₀ ht_fin

/-- Scalar-modulated second-order uniform convergence for `c'(t) = (L + ψ(t / ε) • Q_op) c(t)`. -/
theorem picard_second_order_uniform_scalar (L Q_op : E →L[ℝ] E)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_per : Function.Periodic ψ 1)
    {c₀ : ℝ → E} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp2ScalarStep L Q_op ψ ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M, let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L ((ContinuousLinearMap.id ℝ ℝ).smulRight Q_op) ψ ε (c₀ ε) (n * Δt) -
            schemeIter2Scalar L Q_op ψ ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 2) := by
  simpa using picard_second_order_uniform_smul L
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Q_op) (1 : ℝ) hψ_cont hψ_per hc₀ ht_fin

/-- Scalar-modulated third-order uniform convergence for `c'(t) = (L + ψ(t / ε) • Q_op) c(t)`. -/
theorem picard_third_order_uniform_scalar (L Q_op : E →L[ℝ] E)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_per : Function.Periodic ψ 1)
    {c₀ : ℝ → E} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp3ScalarStep L Q_op ψ ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M, let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L ((ContinuousLinearMap.id ℝ ℝ).smulRight Q_op) ψ ε (c₀ ε) (n * Δt) -
            schemeIter3Scalar L Q_op ψ ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 3) := by
  simpa using picard_third_order_uniform_smul L
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Q_op) (1 : ℝ) hψ_cont hψ_per hc₀ ht_fin

end ScalarCorollaries

end ConvergenceAnalysis

end

end Papers.arxiv_2401_12226
