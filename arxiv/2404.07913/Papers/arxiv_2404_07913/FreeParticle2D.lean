module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Agrachev, Bettina Kazandjian,
   "Optimal Control for Linear Systems with L1-norm cost", arXiv:2404.07913,
   https://arxiv.org/abs/2404.07913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07913.FiniteHorizon
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Two-Dimensional $L^1$-Optimal Control Examples

Formalization of Section 4.1 (`\subsection{Classical examples}`, lines 467–655) together with
the free-particle non-uniqueness remark (Section 2, lines 107–119) and Appendix A (lines 942–995)
of Andrei Agrachev and Bettina Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm
Cost*, `arXiv:2404.07913`.

## Main declarations

- `Papers.«arxiv-2404.07913».freeParticleA`, `Papers.«arxiv-2404.07913».freeParticleB`:
  the two-dimensional free particle $\dot{x}^1 = x^2$, $\dot{x}^2 = u$, $|u| \le 1$.
- `Papers.«arxiv-2404.07913».freeParticle_optCostFinite_ge`,
  `Papers.«arxiv-2404.07913».freeParticle_costFinite_eq_abs_iff`,
  `Papers.«arxiv-2404.07913».freeParticle_isOptimalFinite_of_nonChangingSign`:
  lower bound $\mu_T(x_0) \ge |x_0^2|$, equality characterization $J(u) = |x_0^2|$ iff $u$ does
  not change sign, and optimality of every non-sign-changing control for its moment-formula
  initial state (`L1.tex:112–117`).
- `Papers.«arxiv-2404.07913».freeParticle_nonunique_optimalControl`:
  any interior nonnegative optimal control on $[0, T]$ admits infinitely many optimal perturbations
  $u + s v$ with zero average and zero first moment (`L1.tex:119`).
- `Papers.«arxiv-2404.07913».freeParticle_optCostInf_eq`,
  `Papers.«arxiv-2404.07913».freeParticle_finite_attaining_iff`:
  Theorem 5 (`L1.tex:491-494`): $\mu_\infty(x_0) = \inf_{T > 0} \mu_T(x_0) = |x_0^2|$, together
  with the exact characterization of initial states attaining $|x_0^2|$ in finite time.

## Source correspondence

Formalizes lines 107–119 and 471–553 of `L1.tex` (Section 2
free-particle remark and Section 4.1.1 / Theorem 5).

## Formalization notes

1. In Theorem 5 part 2 (`L1.tex:493`), the union of parabolic regions includes the two half-rays
   $\{(x^1, 0) : x^1 \ne 0\}$, whereas for $x_0 = (x_0^1, 0)$ with $x_0^1 \ne 0$ and any $T > 0$,
   steering to the origin requires $\int_0^T t u(t)\,dt = x_0^1 \ne 0$ and hence
   $\mu_T(x_0) \ge |x_0^1|/T > 0 = |x_0^2|$. The exact finite-time attainment locus excludes
   $(x_0^1, 0)$ for $x_0^1 \ne 0$ (consistent with `L1.tex:553`).
-/

public section

open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise Topology

namespace Papers.arxiv_2404_07913

/-! ### Helper Lemmas for Scalar Controls and 2D Euclidean Vectors -/

section Helpers

private lemma norm_euclid1 (w : EuclideanSpace ℝ (Fin 1)) : ‖w‖ = |w.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private def euclid1 (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ s)

@[simp]
private lemma euclid1_apply (s : ℝ) : (euclid1 s).ofLp 0 = s := rfl

@[simp]
private lemma norm_euclid1_val (s : ℝ) : ‖euclid1 s‖ = |s| := by simp [norm_euclid1]

private def euclid2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

@[simp]
private lemma euclid2_apply0 (a b : ℝ) : (euclid2 a b).ofLp 0 = a := rfl

@[simp]
private lemma euclid2_apply1 (a b : ℝ) : (euclid2 a b).ofLp 1 = b := rfl

private lemma euclid2_eq_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    x = y ↔ x.ofLp 0 = y.ofLp 0 ∧ x.ofLp 1 = y.ofLp 1 := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i; fin_cases i <;> assumption

private lemma euclid2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two]

private lemma aestronglyMeasurable_euclid1_of_real {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun t ↦ euclid1 (f t)) μ :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ continuous_id)).comp_aestronglyMeasurable hf

private lemma intervalIntegral_euclid2_apply0 {f : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ τ in a..b, f τ).ofLp 0 = ∫ τ in a..b, (f τ).ofLp 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous }
  exact (L.intervalIntegral_comp_comm hf).symm

private lemma intervalIntegral_euclid2_apply1 {f : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ τ in a..b, f τ).ofLp 1 = ∫ τ in a..b, (f τ).ofLp 1 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous }
  exact (L.intervalIntegral_comp_comm hf).symm

private lemma intervalIntegrable_coord0 {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} (hu : IsAdmissibleControl T u) :
    IntervalIntegrable (fun τ ↦ (u τ).ofLp 0) volume 0 T := by
  have hL : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine (IntegrableOn.of_bound measure_Icc_lt_top (hL.comp_aestronglyMeasurable hu.1) 1
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)).mono_set Ioc_subset_Icc_self
  simpa [norm_euclid1] using hu.2 t ht

private lemma intervalIntegrable_continuous_mul_coord0 (T a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) {g : ℝ → ℝ} (hg : Continuous g) {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsAdmissibleControl T u) :
    IntervalIntegrable (fun τ ↦ g τ * (u τ).ofLp 0) volume a b := by
  have hL : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
  have haes : AEStronglyMeasurable (fun τ ↦ g τ * (u τ).ofLp 0) (volume.restrict (Icc a b)) :=
    hg.aestronglyMeasurable.mul ((hL.comp_aestronglyMeasurable hu.1).mono_measure
      (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := a) (b := b)).image (continuous_norm.comp hg)).bddAbove
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (IntegrableOn.of_bound measure_Icc_lt_top haes (max C 0)
    (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ ?_)).mono_set Ioc_subset_Icc_self
  calc ‖g τ * (u τ).ofLp 0‖ = |g τ| * |(u τ).ofLp 0| := by simp [Real.norm_eq_abs]
    _ ≤ max C 0 * 1 := by
        gcongr
        · exact (hC ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
        · simpa [norm_euclid1] using hu.2 τ (Icc_subset_Icc ha hb hτ)
    _ = max C 0 := mul_one _

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ τ ∈ Ioo a b, f τ = g τ) :
    (∫ τ in a..b, f τ) = ∫ τ in a..b, g τ := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ τ ∂volume, τ ≠ b := ae_iff.mpr (by simp)
  filter_upwards [hne] with τ hτb hτI
  rw [Set.uIoc_of_le hab] at hτI
  exact hfg τ ⟨hτI.1, lt_of_le_of_ne hτI.2 hτb⟩

private lemma intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hfg : ∀ τ ∈ Ioo a b, f τ = g τ) :
    IntervalIntegrable f volume a b := by
  refine hg.congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hne : ∀ᵐ τ ∂volume, τ ≠ b := ae_iff.mpr (by simp)
  filter_upwards [hne] with τ hτb hτI
  rw [Set.uIoc_of_le hab] at hτI
  exact (hfg τ ⟨hτI.1, lt_of_le_of_ne hτI.2 hτb⟩).symm

private lemma intervalIntegral_split2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a c) (hab : a ≤ b) (hbc : b ≤ c) :
    (∫ τ in a..c, f τ) = (∫ τ in a..b, f τ) + ∫ τ in b..c, f τ := by
  have hac : a ≤ c := le_trans hab hbc
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le hac]; exact Icc_subset_Icc_right hbc))
    (hf.mono_set
      (by rw [Set.uIcc_of_le hbc, Set.uIcc_of_le hac]; exact Icc_subset_Icc_left hab))).symm

private lemma intervalIntegral_split3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume a d) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (∫ τ in a..d, f τ) =
      (∫ τ in a..b, f τ) + (∫ τ in b..c, f τ) + ∫ τ in c..d, f τ := by
  have hbd : b ≤ d := le_trans hbc hcd
  have had : a ≤ d := le_trans hab hbd
  rw [intervalIntegral_split2 hf hab hbd,
    intervalIntegral_split2
      (hf.mono_set (by rw [Set.uIcc_of_le hbd, Set.uIcc_of_le had]; exact Icc_subset_Icc_left hab))
      hbc hcd,
    add_assoc]

private lemma isAdmissibleControl_extend_zero_inf {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsAdmissibleControl T u) (hx : stateTrajectory A B x₀ u T = 0) :
    IsAdmissibleControlInf (extendControlByZero T u) ∧
      Tendsto (stateTrajectory A B x₀ (extendControlByZero T u)) atTop (𝓝 0) ∧
      costInf (extendControlByZero T u) = costFinite T u := by
  have hmeas_Ici : AEStronglyMeasurable (extendControlByZero T u) (volume.restrict (Ici 0)) := by
    have heq : extendControlByZero T u = (Iic T).indicator u := by
      ext t i; by_cases ht : t ≤ T <;> simp [extendControlByZero, ht]
    rw [heq, aestronglyMeasurable_indicator_iff measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ici]
    exact hu.1
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖extendControlByZero T u t‖ ≤ 1 := by
    intro t ht; by_cases htT : t ≤ T
    · rw [extendControlByZero_of_le htT]; exact hu.2 t ⟨ht, htT⟩
    · rw [extendControlByZero_of_gt (not_le.mp htT)]; simp
  have hint_Ici : IntegrableOn (extendControlByZero T u) (Ici 0) := by
    rw [← Icc_union_Ioi_eq_Ici hT]
    refine IntegrableOn.union ?_ ?_
    · exact IntegrableOn.of_bound measure_Icc_lt_top
        (hmeas_Ici.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)) 1
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hbound t ht.1)
    · exact (integrableOn_zero (μ := volume) (s := Ioi T)).congr_fun
        (fun t ht ↦ (extendControlByZero_of_gt ht u).symm) measurableSet_Ioi
  have hx_zero : ∀ t ≥ T, stateTrajectory A B x₀ (extendControlByZero T u) t = 0 := by
    intro t ht
    have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) (le_trans hT ht)
      (hu.extendControlByZero (T' := t))
    rw [stateTrajectory_eq_zero_iff] at hx ⊢
    rw [intervalIntegral_split2 hint hT ht]
    have hleft :
        (∫ τ in (0 : ℝ)..T, (matCLM (exp ((-τ) • A) * B)) (extendControlByZero T u τ)) =
        ∫ τ in (0 : ℝ)..T, (matCLM (exp ((-τ) • A) * B)) (u τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hT] at hτ; rw [extendControlByZero_of_le hτ.2]
    have hright :
        (∫ τ in T..t, (matCLM (exp ((-τ) • A) * B)) (extendControlByZero T u τ)) = 0 := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
        rw [extendControlByZero_of_gt hτ.1, map_zero]
    rw [hleft, hright, add_zero, hx]
  have hcost : costInf (extendControlByZero T u) = costFinite T u := by
    have hset : Ici (0 : ℝ) = Icc 0 T ∪ Ioi T := (Icc_union_Ioi_eq_Ici hT).symm
    have hnorm1 : IntegrableOn (fun t ↦ ‖extendControlByZero T u t‖) (Icc 0 T) :=
      IntegrableOn.mono_set (by exact hint_Ici.norm) Icc_subset_Ici_self
    have hnorm2 : IntegrableOn (fun t ↦ ‖extendControlByZero T u t‖) (Ioi T) :=
      IntegrableOn.mono_set (by exact hint_Ici.norm) (Ioi_subset_Ici hT)
    have hdisj : Disjoint (Icc (0 : ℝ) T) (Ioi T) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    rw [costInf_def, hset, setIntegral_union hdisj measurableSet_Ioi hnorm1 hnorm2]
    have h1 : (∫ t in Icc 0 T, ‖extendControlByZero T u t‖) = costFinite T u := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, costFinite_def,
        intervalIntegral.integral_of_le hT]
      exact setIntegral_congr_fun measurableSet_Ioc
        fun t ht ↦ by rw [extendControlByZero_of_le ht.2]
    have h2 : (∫ t in Ioi T, ‖extendControlByZero T u t‖) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero
        fun t ht ↦ by rw [extendControlByZero_of_gt ht, norm_zero]
    rw [h1, h2, add_zero]
  exact ⟨⟨hint_Ici, hbound⟩, tendsto_atTop_of_eventually_const (i₀ := T) hx_zero, hcost⟩

end Helpers

/-! ### Section 4.1.1: Free Particle (`L1.tex:107-119, 471-553`) -/

section FreeParticle

/-- State matrix $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ of the 2D free particle. -/
def freeParticleA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Input matrix $B = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$ of the 2D free particle. -/
def freeParticleB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

private lemma freeParticleA_sq : freeParticleA ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, freeParticleA, Matrix.mul_apply]

private lemma exp_smul_freeParticleA (t : ℝ) :
    exp (t • freeParticleA) =
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then t else 0 := by
  have hexp : exp (t • freeParticleA) = 1 + t • freeParticleA := by
    have hpow : ∀ n : ℕ, 2 ≤ n → (t • freeParticleA) ^ n = 0 := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add, smul_pow, freeParticleA_sq, smul_zero, zero_mul]
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, freeParticleA]
    · intro n hn
      have h2 : 2 ≤ n := by simp at hn; omega
      simp [hpow n h2]
  rw [hexp]; ext i j; fin_cases i <;> fin_cases j <;> simp [freeParticleA]

private lemma freeParticle_exp_mul_B (τ : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    matCLM (exp ((-τ) • freeParticleA) * freeParticleB) w =
      euclid2 (-τ * w.ofLp 0) (w.ofLp 0) := by
  ext i; rw [matCLM_apply, exp_smul_freeParticleA]
  fin_cases i <;> simp [freeParticleB, Matrix.mulVec, dotProduct, Matrix.mul_apply]

private lemma freeParticle_stateTrajectory_coord {T : ℝ} (_hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsAdmissibleControl T u) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (stateTrajectory freeParticleA freeParticleB x₀ u t).ofLp 0 =
        x₀.ofLp 0 + t * x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, (t - τ) * (u τ).ofLp 0 ∧
      (stateTrajectory freeParticleA freeParticleB x₀ u t).ofLp 1 =
        x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, (u τ).ofLp 0 := by
  have hut : IsAdmissibleControl t u := hu.mono_horizon htT
  have hint := intervalIntegrable_exp_mul_control (A := freeParticleA) (B := freeParticleB) ht0 hut
  have hi0 := intervalIntegral_euclid2_apply0 hint
  have hi1 := intervalIntegral_euclid2_apply1 hint
  simp only [freeParticle_exp_mul_B, euclid2_apply0, euclid2_apply1] at hi0 hi1
  have hmat : ∀ y : EuclideanSpace ℝ (Fin 2),
      (matCLM (exp (t • freeParticleA)) y).ofLp 0 = y.ofLp 0 + t * y.ofLp 1 ∧
      (matCLM (exp (t • freeParticleA)) y).ofLp 1 = y.ofLp 1 := by
    intro y; rw [matCLM_apply, exp_smul_freeParticleA]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 : (stateTrajectory freeParticleA freeParticleB x₀ u t).ofLp 0 =
      (x₀.ofLp 0 + ∫ τ in (0 : ℝ)..t, -τ * (u τ).ofLp 0) +
        t * (x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, (u τ).ofLp 0) := by
    rw [stateTrajectory_def, (hmat _).1]
    simp only [WithLp.ofLp_add, Pi.add_apply, freeParticle_exp_mul_B, hi0, hi1]
  have h1 : (stateTrajectory freeParticleA freeParticleB x₀ u t).ofLp 1 =
      x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, (u τ).ofLp 0 := by
    rw [stateTrajectory_def, (hmat _).2]
    simp only [WithLp.ofLp_add, Pi.add_apply, freeParticle_exp_mul_B, hi1]
  refine ⟨?_, h1⟩
  have hcu := intervalIntegrable_coord0 ht0 hut
  have htu := intervalIntegrable_continuous_mul_coord0 T 0 t le_rfl ht0 htT continuous_neg hu
  have hsmul : t * (∫ τ in (0 : ℝ)..t, (u τ).ofLp 0) =
      ∫ τ in (0 : ℝ)..t, t * (u τ).ofLp 0 := (intervalIntegral.integral_const_mul t _).symm
  calc (stateTrajectory freeParticleA freeParticleB x₀ u t).ofLp 0
      = (x₀.ofLp 0 + ∫ τ in (0 : ℝ)..t, -τ * (u τ).ofLp 0) +
          t * (x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, (u τ).ofLp 0) := h0
    _ = x₀.ofLp 0 + t * x₀.ofLp 1 +
          ((∫ τ in (0 : ℝ)..t, -τ * (u τ).ofLp 0) + ∫ τ in (0 : ℝ)..t, t * (u τ).ofLp 0) := by
        rw [mul_add, hsmul]; ring
    _ = x₀.ofLp 0 + t * x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, (t - τ) * (u τ).ofLp 0 := by
        rw [← intervalIntegral.integral_add htu (hcu.const_mul t)]
        congr 1; exact intervalIntegral.integral_congr fun τ _ ↦ by ring

private lemma freeParticle_stateTrajectory_eq_zero_iff {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsAdmissibleControl T u) :
    stateTrajectory freeParticleA freeParticleB x₀ u T = 0 ↔
      ∫ τ in (0 : ℝ)..T, (u τ).ofLp 0 = -x₀.ofLp 1 ∧
        ∫ τ in (0 : ℝ)..T, τ * (u τ).ofLp 0 = x₀.ofLp 0 := by
  rw [euclid2_eq_iff]
  have hc := freeParticle_stateTrajectory_coord (t := T) hT x₀ hu hT le_rfl
  simp only [WithLp.ofLp_zero, Pi.zero_apply]
  rw [hc.1, hc.2]
  have hcu := intervalIntegrable_coord0 hT hu
  have htu := intervalIntegrable_continuous_mul_coord0 T 0 T le_rfl hT le_rfl
    (g := fun τ ↦ τ) continuous_id hu
  have hsub : (∫ τ in (0 : ℝ)..T, (T - τ) * (u τ).ofLp 0) =
      T * (∫ τ in (0 : ℝ)..T, (u τ).ofLp 0) - ∫ τ in (0 : ℝ)..T, τ * (u τ).ofLp 0 := by
    have heq : (fun τ ↦ (T - τ) * (u τ).ofLp 0) = fun τ ↦ T * (u τ).ofLp 0 - τ * (u τ).ofLp 0 := by
      ext τ; ring
    rw [heq, intervalIntegral.integral_sub (hcu.const_mul T) htu,
      intervalIntegral.integral_const_mul]
  rw [hsub]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨hu1, hu0⟩ ↦ ?_⟩
  · have hu1 : ∫ τ in (0 : ℝ)..T, (u τ).ofLp 0 = -x₀.ofLp 1 := by linarith
    rw [hu1] at h0; exact ⟨hu1, by linarith⟩
  · rw [hu1, hu0]; exact ⟨by ring, by ring⟩

/-- **Lower bound on finite-horizon cost for the free particle** (`L1.tex:115, 504`):
every steering control on `[0, T]` (`0 < T`) has $L^1$ cost at least $|x_0^2|$. -/
theorem freeParticle_optCostFinite_ge {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ attainableSet freeParticleA freeParticleB T) :
    |x₀.ofLp 1| ≤ optCostFinite freeParticleA freeParticleB T x₀ := by
  refine le_csInf (hx₀.elim fun u ⟨hu, hx⟩ ↦ ⟨costFinite T u, u, ⟨hu, hx⟩, rfl⟩) ?_
  rintro _ ⟨u, ⟨hu, hx⟩, rfl⟩
  have hcoord := (freeParticle_stateTrajectory_eq_zero_iff hT.le x₀ hu).mp hx
  calc |x₀.ofLp 1| = |-x₀.ofLp 1| := (abs_neg _).symm
    _ = |∫ τ in (0 : ℝ)..T, (u τ).ofLp 0| := by rw [hcoord.1]
    _ ≤ ∫ τ in (0 : ℝ)..T, |(u τ).ofLp 0| := intervalIntegral.abs_integral_le_integral_abs hT.le
    _ = costFinite T u := by simp [costFinite_def, norm_euclid1]

/-- **Free-particle cost equality characterization (`L1.tex:117`)**: an admissible control `u`
steering `x₀` to `0` at time `T > 0` attains `costFinite T u = |x₀²|` if and only if `u` does
not change sign a.e. on `[0, T]`. -/
theorem freeParticle_costFinite_eq_abs_iff {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsAdmissibleControl T u)
    (hx : stateTrajectory freeParticleA freeParticleB x₀ u T = 0) :
    costFinite T u = |x₀.ofLp 1| ↔
      (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ (u t).ofLp 0) ∨
        (∀ᵐ t ∂volume.restrict (Icc 0 T), (u t).ofLp 0 ≤ 0) := by
  have hcoord := (freeParticle_stateTrajectory_eq_zero_iff hT.le x₀ hu).mp hx
  have hcu := intervalIntegrable_coord0 hT.le hu
  have hcu_abs : IntervalIntegrable (fun τ ↦ |(u τ).ofLp 0|) volume 0 T := hcu.abs
  have hIoc_eq : volume.restrict (Ioc 0 T) = volume.restrict (Icc 0 T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have habs_x : |x₀.ofLp 1| = |∫ τ in (0 : ℝ)..T, (u τ).ofLp 0| := by
    rw [← abs_neg, ← hcoord.1]
  have hcost_eq : costFinite T u = ∫ τ in (0 : ℝ)..T, |(u τ).ofLp 0| := by
    simp [costFinite_def, norm_euclid1]
  rw [habs_x, hcost_eq]
  constructor
  · intro heq
    rcases le_or_gt (0 : ℝ) (∫ τ in (0 : ℝ)..T, (u τ).ofLp 0) with hpos | hneg
    · left
      rw [abs_of_nonneg hpos] at heq
      have hdiff_zero : (∫ τ in Ioc 0 T, (|(u τ).ofLp 0| - (u τ).ofLp 0)) = 0 := by
        rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_sub hcu_abs hcu,
          heq, sub_self]
      have hnonneg : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), 0 ≤ |(u τ).ofLp 0| - (u τ).ofLp 0 :=
        Eventually.of_forall fun τ ↦ sub_nonneg.mpr (le_abs_self _)
      have hint_on : IntegrableOn (fun τ ↦ |(u τ).ofLp 0| - (u τ).ofLp 0) (Ioc 0 T) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hcu_abs.sub hcu)
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_on).mp hdiff_zero
      rw [hIoc_eq] at hae
      exact hae.mono fun t ht ↦ abs_eq_self.mp (sub_eq_zero.mp ht)
    · right
      rw [abs_of_neg hneg] at heq
      have hsum_zero : (∫ τ in Ioc 0 T, (|(u τ).ofLp 0| + (u τ).ofLp 0)) = 0 := by
        rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_add hcu_abs hcu,
          heq, neg_add_cancel]
      have hnonneg : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), 0 ≤ |(u τ).ofLp 0| + (u τ).ofLp 0 :=
        Eventually.of_forall fun τ ↦ by linarith [neg_le_abs ((u τ).ofLp 0)]
      have hint_on : IntegrableOn (fun τ ↦ |(u τ).ofLp 0| + (u τ).ofLp 0) (Ioc 0 T) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hcu_abs.add hcu)
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_on).mp hsum_zero
      rw [hIoc_eq] at hae
      exact hae.mono fun t ht ↦ abs_eq_neg_self.mp (eq_neg_of_add_eq_zero_left ht)
  · rintro (hnonneg | hnonpos)
    · have hae_ioc : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), 0 ≤ (u τ).ofLp 0 := hIoc_eq ▸ hnonneg
      have hint_pos : 0 ≤ ∫ τ in (0 : ℝ)..T, (u τ).ofLp 0 := by
        rw [intervalIntegral.integral_of_le hT.le]
        exact MeasureTheory.integral_nonneg_of_ae hae_ioc
      have heq_int : (∫ τ in (0 : ℝ)..T, |(u τ).ofLp 0|) = ∫ τ in (0 : ℝ)..T, (u τ).ofLp 0 := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
        exact MeasureTheory.integral_congr_ae (hae_ioc.mono fun τ hτ ↦ abs_of_nonneg hτ)
      rw [heq_int, abs_of_nonneg hint_pos]
    · have hae_ioc : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), (u τ).ofLp 0 ≤ 0 := hIoc_eq ▸ hnonpos
      have hint_nonpos : (∫ τ in (0 : ℝ)..T, (u τ).ofLp 0) ≤ 0 := by
        rw [intervalIntegral.integral_of_le hT.le]
        have hint0 : IntegrableOn (fun τ ↦ (u τ).ofLp 0) (Ioc 0 T) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hcu
        simpa using MeasureTheory.integral_mono_ae hint0 (integrableOn_zero) hae_ioc
      have heq_int : (∫ τ in (0 : ℝ)..T, |(u τ).ofLp 0|) = -∫ τ in (0 : ℝ)..T, (u τ).ofLp 0 := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← integral_neg]
        exact MeasureTheory.integral_congr_ae (hae_ioc.mono fun τ hτ ↦ abs_of_nonpos hτ)
      rw [heq_int, abs_of_nonpos hint_nonpos]

/-- **Optimality of every non-sign-changing admissible control (`L1.tex:117`)**: any admissible
control `u ∈ 𝒰_T` that does not change sign a.e. on `[0, T]` is optimal (`IsOptimalFinite`) for
its induced initial condition `(∫₀ᵀ t u(t) dt, -∫₀ᵀ u(t) dt)` with optimal cost `|x₀²|`. -/
theorem freeParticle_isOptimalFinite_of_nonChangingSign {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} (hu : IsAdmissibleControl T u)
    (hsign : (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ (u t).ofLp 0) ∨
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (u t).ofLp 0 ≤ 0)) :
    let x₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![∫ τ in (0 : ℝ)..T, τ * (u τ).ofLp 0, -∫ τ in (0 : ℝ)..T, (u τ).ofLp 0]
    IsOptimalFinite freeParticleA freeParticleB T x₀ u ∧ costFinite T u = |x₀.ofLp 1| := by
  intro x₀
  have hx0 : x₀.ofLp 0 = ∫ τ in (0 : ℝ)..T, τ * (u τ).ofLp 0 := rfl
  have hx1 : x₀.ofLp 1 = -∫ τ in (0 : ℝ)..T, (u τ).ofLp 0 := rfl
  have hsteer : stateTrajectory freeParticleA freeParticleB x₀ u T = 0 :=
    (freeParticle_stateTrajectory_eq_zero_iff hT.le x₀ hu).mpr
      ⟨by rw [hx1, neg_neg], by rw [hx0]⟩
  have hcost : costFinite T u = |x₀.ofLp 1| :=
    (freeParticle_costFinite_eq_abs_iff hT hu hsteer).mpr hsign
  have hopt_ge := freeParticle_optCostFinite_ge hT ⟨u, hu, hsteer⟩
  have hopt_le := optCostFinite_le_costFinite hT.le hu hsteer
  exact ⟨⟨hu, hsteer, le_antisymm (hcost ▸ hopt_ge) hopt_le⟩, hcost⟩

/-- **Non-uniqueness of optimal controls for the free particle** (`L1.tex:119`):
if `ε ≤ u(t) ≤ 1 - ε` on `[0, T]` (`ε > 0`), `|v(t)| ≤ M` (`M > 0`), and `v` has zero average and
zero first moment on `[0, T]`, then `u + s • v` has the same terminal state and the same $L^1$
cost as `u` whenever `|s| ≤ ε / M`. -/
theorem freeParticle_nonunique_optimalControl
    {T ε M s : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {u v : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hT : 0 < T) (hε : 0 < ε) (hM : 0 < M)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bounds : ∀ t ∈ Icc 0 T, ε ≤ (u t).ofLp 0 ∧ (u t).ofLp 0 ≤ 1 - ε)
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Icc 0 T)))
    (hv_bound : ∀ t ∈ Icc 0 T, |(v t).ofLp 0| ≤ M)
    (hv_avg : ∫ t in (0 : ℝ)..T, (v t).ofLp 0 = 0)
    (hv_mom : ∫ t in (0 : ℝ)..T, t * (v t).ofLp 0 = 0)
    (hs : |s| ≤ ε / M) :
    IsAdmissibleControl T (u + s • v) ∧
      stateTrajectory freeParticleA freeParticleB x₀ (u + s • v) T =
        stateTrajectory freeParticleA freeParticleB x₀ u T ∧
      costFinite T (u + s • v) = costFinite T u ∧
      (stateTrajectory freeParticleA freeParticleB x₀ u T = 0 →
        costFinite T (u + s • v) = |x₀.ofLp 1| ∧
          optCostFinite freeParticleA freeParticleB T x₀ = |x₀.ofLp 1|) := by
  have hu_adm : IsAdmissibleControl T u := ⟨hu_meas, fun t ht ↦ by
    obtain ⟨h1, h2⟩ := hu_bounds t ht; rw [norm_euclid1, abs_le]; exact ⟨by linarith, by linarith⟩⟩
  have hv_adm_scaled : ∀ t ∈ Icc 0 T,
      0 ≤ ((u + s • v) t).ofLp 0 ∧ ((u + s • v) t).ofLp 0 ≤ 1 := by
    intro t ht; obtain ⟨h1, h2⟩ := hu_bounds t ht
    have hsv : |s * (v t).ofLp 0| ≤ ε := by
      rw [abs_mul]; calc |s| * |(v t).ofLp 0| ≤ (ε / M) * M := by gcongr; exact hv_bound t ht
        _ = ε := div_mul_cancel₀ ε hM.ne'
    have hsv' := abs_le.mp hsv
    simp only [Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
    exact ⟨by linarith, by linarith⟩
  have huv_adm : IsAdmissibleControl T (u + s • v) :=
    ⟨hu_meas.add (hv_meas.const_smul s), fun t ht ↦ by
      rw [norm_euclid1, abs_of_nonneg (hv_adm_scaled t ht).1]; exact (hv_adm_scaled t ht).2⟩
  have hv_scaled_adm : IsAdmissibleControl T ((M⁻¹) • v) :=
    ⟨hv_meas.const_smul M⁻¹, fun t ht ↦ by
      rw [norm_euclid1]; simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hM)]
      calc M⁻¹ * |(v t).ofLp 0| ≤ M⁻¹ * M := by gcongr; exact hv_bound t ht
        _ = 1 := inv_mul_cancel₀ hM.ne'⟩
  have hcv : IntervalIntegrable (fun τ ↦ (v τ).ofLp 0) volume 0 T :=
    ((intervalIntegrable_coord0 hT.le hv_scaled_adm).const_mul M).congr_ae
      (ae_of_all _ fun τ ↦ by
        simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]
        exact mul_inv_cancel_left₀ hM.ne' _)
  have htv : IntervalIntegrable (fun τ ↦ τ * (v τ).ofLp 0) volume 0 T :=
    ((intervalIntegrable_continuous_mul_coord0 T 0 T le_rfl hT.le le_rfl continuous_id
      hv_scaled_adm).const_mul M).congr_ae
      (ae_of_all _ fun τ ↦ by
        simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]
        calc M * (τ * (M⁻¹ * (v τ).ofLp 0)) = τ * (M * (M⁻¹ * (v τ).ofLp 0)) := by ring
          _ = τ * (v τ).ofLp 0 := by rw [mul_inv_cancel_left₀ hM.ne'])
  have hcu := intervalIntegrable_coord0 hT.le hu_adm
  have hsum_v : (∫ τ in (0 : ℝ)..T, ((u + s • v) τ).ofLp 0) = ∫ τ in (0 : ℝ)..T, (u τ).ofLp 0 := by
    have heq : (fun τ ↦ ((u + s • v) τ).ofLp 0) = fun τ ↦ (u τ).ofLp 0 + s * (v τ).ofLp 0 := by
      ext τ; simp [smul_eq_mul]
    rw [heq, intervalIntegral.integral_add hcu (hcv.const_mul s),
      intervalIntegral.integral_const_mul, hv_avg, mul_zero, add_zero]
  have htraj : stateTrajectory freeParticleA freeParticleB x₀ (u + s • v) T =
      stateTrajectory freeParticleA freeParticleB x₀ u T := by
    rw [euclid2_eq_iff]
    have hc1 := freeParticle_stateTrajectory_coord (t := T) hT.le x₀ huv_adm hT.le le_rfl
    have hc2 := freeParticle_stateTrajectory_coord (t := T) hT.le x₀ hu_adm hT.le le_rfl
    rw [hc1.1, hc1.2, hc2.1, hc2.2, hsum_v]
    have hsub1 := intervalIntegrable_continuous_mul_coord0 T 0 T le_rfl hT.le le_rfl
      (g := fun τ ↦ T - τ) (continuous_const.sub continuous_id) hu_adm
    have heq : (fun τ ↦ (T - τ) * ((u + s • v) τ).ofLp 0) =
        fun τ ↦ (T - τ) * (u τ).ofLp 0 + (T * s) * (v τ).ofLp 0 - s * (τ * (v τ).ofLp 0) := by
      ext τ; simp only [Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        smul_eq_mul]; ring
    rw [heq, intervalIntegral.integral_sub (hsub1.add (hcv.const_mul (T * s))) (htv.const_mul s),
      intervalIntegral.integral_add hsub1 (hcv.const_mul (T * s)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hv_avg, hv_mom, mul_zero, mul_zero, add_zero, sub_zero]
    exact ⟨rfl, rfl⟩
  have hc_u : costFinite T u = ∫ t in (0 : ℝ)..T, (u t).ofLp 0 := by
    rw [costFinite_def]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    rw [norm_euclid1, abs_of_nonneg (by linarith [(hu_bounds t ht).1])]
  have hcost : costFinite T (u + s • v) = costFinite T u := by
    have hc_uv : costFinite T (u + s • v) = ∫ t in (0 : ℝ)..T, ((u + s • v) t).ofLp 0 := by
      rw [costFinite_def]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht; rw [norm_euclid1, abs_of_nonneg (hv_adm_scaled t ht).1]
    rw [hc_uv, hc_u, hsum_v]
  refine ⟨huv_adm, htraj, hcost, fun hx0 ↦ ?_⟩
  have hcoord := (freeParticle_stateTrajectory_eq_zero_iff hT.le x₀ hu_adm).mp hx0
  have hnonneg : 0 ≤ -x₀.ofLp 1 := by
    rw [← hcoord.1]
    exact intervalIntegral.integral_nonneg hT.le fun t ht ↦ by linarith [(hu_bounds t ht).1]
  have hval : costFinite T u = |x₀.ofLp 1| := by
    rw [hc_u, hcoord.1, ← abs_neg, abs_of_nonneg hnonneg]
  refine ⟨hcost.trans hval, le_antisymm ?_ (freeParticle_optCostFinite_ge hT ⟨u, hu_adm, hx0⟩)⟩
  rw [← hval]; exact optCostFinite_le_costFinite hT.le hu_adm hx0

private noncomputable def freeParticleStep (t₁ t₂ c₁ c₂ c₃ t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  let _ := Classical.propDecidable
  euclid1 (if t ≤ t₁ then c₁ else if t ≤ t₂ then c₂ else c₃)

private lemma freeParticleStep_admissible {t₁ t₂ T c₁ c₂ c₃ : ℝ}
    (_ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (_ht₂ : t₂ ≤ T)
    (hc₁ : |c₁| ≤ 1) (hc₂ : |c₂| ≤ 1) (hc₃ : |c₃| ≤ 1) :
    IsAdmissibleControl T (freeParticleStep t₁ t₂ c₁ c₂ c₃) := by
  classical
  refine ⟨?_, fun t _ ↦ by
    dsimp [freeParticleStep]; simp only [norm_euclid1_val]; split_ifs <;> assumption⟩
  have heq : freeParticleStep t₁ t₂ c₁ c₂ c₃ =
      (Iic t₁).indicator (fun _ ↦ euclid1 c₁) +
        ((Ioc t₁ t₂).indicator (fun _ ↦ euclid1 c₂) + (Ioi t₂).indicator (fun _ ↦ euclid1 c₃)) := by
    ext t i; by_cases h1 : t ≤ t₁
    · simp [freeParticleStep, h1, le_trans h1 ht₁₂]
    · by_cases h2 : t ≤ t₂
      · simp [freeParticleStep, h1, h2, lt_of_not_ge h1]
      · simp [freeParticleStep, h1, h2, lt_of_not_ge h2]
  rw [heq]
  exact (aestronglyMeasurable_const.indicator measurableSet_Iic).add
    ((aestronglyMeasurable_const.indicator measurableSet_Ioc).add
      (aestronglyMeasurable_const.indicator measurableSet_Ioi))

private lemma freeParticleStep_integrals {t₁ t₂ T c₁ c₂ c₃ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    (∫ τ in (0 : ℝ)..T, (freeParticleStep t₁ t₂ c₁ c₂ c₃ τ).ofLp 0) =
        c₁ * t₁ + c₂ * (t₂ - t₁) + c₃ * (T - t₂) ∧
      (∫ τ in (0 : ℝ)..T, τ * (freeParticleStep t₁ t₂ c₁ c₂ c₃ τ).ofLp 0) =
        c₁ * (t₁ ^ 2 / 2) + c₂ * ((t₂ ^ 2 - t₁ ^ 2) / 2) + c₃ * ((T ^ 2 - t₂ ^ 2) / 2) ∧
      costFinite T (freeParticleStep t₁ t₂ c₁ c₂ c₃) =
        |c₁| * t₁ + |c₂| * (t₂ - t₁) + |c₃| * (T - t₂) := by
  classical
  have hev1 : ∀ τ ∈ Ioo (0 : ℝ) t₁, (freeParticleStep t₁ t₂ c₁ c₂ c₃ τ).ofLp 0 = c₁ := fun τ hτ ↦ by
    dsimp [freeParticleStep, euclid1]; split_ifs <;> linarith [hτ.1, hτ.2]
  have hev2 : ∀ τ ∈ Ioo t₁ t₂, (freeParticleStep t₁ t₂ c₁ c₂ c₃ τ).ofLp 0 = c₂ := fun τ hτ ↦ by
    dsimp [freeParticleStep, euclid1]; split_ifs <;> linarith [hτ.1, hτ.2]
  have hev3 : ∀ τ ∈ Ioo t₂ T, (freeParticleStep t₁ t₂ c₁ c₂ c₃ τ).ofLp 0 = c₃ := fun τ hτ ↦ by
    dsimp [freeParticleStep, euclid1]; split_ifs <;> linarith [hτ.1, hτ.2]
  have hu_int : IntervalIntegrable (fun τ ↦ (freeParticleStep t₁ t₂ c₁ c₂ c₃ τ).ofLp 0)
      volume 0 T :=
    ((intervalIntegrable_congr_Ioo ht₁ intervalIntegrable_const hev1).trans
      (intervalIntegrable_congr_Ioo ht₁₂ intervalIntegrable_const hev2)).trans
      (intervalIntegrable_congr_Ioo ht₂ intervalIntegrable_const hev3)
  have htu_int : IntervalIntegrable (fun τ ↦ τ * (freeParticleStep t₁ t₂ c₁ c₂ c₃ τ).ofLp 0)
      volume 0 T :=
    ((intervalIntegrable_congr_Ioo ht₁
        ((continuous_id.mul (continuous_const (y := c₁))).intervalIntegrable 0 t₁)
        (fun τ hτ ↦ by simp [hev1 τ hτ])).trans
      (intervalIntegrable_congr_Ioo ht₁₂
        ((continuous_id.mul (continuous_const (y := c₂))).intervalIntegrable t₁ t₂)
        (fun τ hτ ↦ by simp [hev2 τ hτ]))).trans
      (intervalIntegrable_congr_Ioo ht₂
        ((continuous_id.mul (continuous_const (y := c₃))).intervalIntegrable t₂ T)
        (fun τ hτ ↦ by simp [hev3 τ hτ]))
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral_split3 hu_int ht₁ ht₁₂ ht₂,
      intervalIntegral_congr_Ioo ht₁ hev1, intervalIntegral_congr_Ioo ht₁₂ hev2,
      intervalIntegral_congr_Ioo ht₂ hev3]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  · rw [intervalIntegral_split3 htu_int ht₁ ht₁₂ ht₂,
      intervalIntegral_congr_Ioo ht₁ (fun τ hτ ↦ by rw [hev1 τ hτ, mul_comm]),
      intervalIntegral_congr_Ioo ht₁₂ (fun τ hτ ↦ by rw [hev2 τ hτ, mul_comm]),
      intervalIntegral_congr_Ioo ht₂ (fun τ hτ ↦ by rw [hev3 τ hτ, mul_comm]),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_id, integral_id]
    ring
  · rw [costFinite_def,
      intervalIntegral.integral_congr (g := fun τ ↦ |(freeParticleStep t₁ t₂ c₁ c₂ c₃ τ).ofLp 0|)
        (fun τ _ ↦ norm_euclid1 _),
      intervalIntegral_split3 hu_int.abs ht₁ ht₁₂ ht₂,
      intervalIntegral_congr_Ioo ht₁ (fun τ hτ ↦ by rw [hev1 τ hτ]),
      intervalIntegral_congr_Ioo ht₁₂ (fun τ hτ ↦ by rw [hev2 τ hτ]),
      intervalIntegral_congr_Ioo ht₂ (fun τ hτ ↦ by rw [hev3 τ hτ])]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

private lemma freeParticle_exists_attaining_right {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx1 : x₀.ofLp 1 < 0) (hx0 : (x₀.ofLp 1) ^ 2 / 2 ≤ x₀.ofLp 0) :
    ∃ T > 0, x₀ ∈ attainableSet freeParticleA freeParticleB T ∧
      optCostFinite freeParticleA freeParticleB T x₀ = |x₀.ofLp 1| := by
  let v₀ : ℝ := -x₀.ofLp 1
  have hv₀ : 0 < v₀ := neg_pos.mpr hx1
  let t₁ : ℝ := (x₀.ofLp 0 - v₀ ^ 2 / 2) / v₀
  have ht₁ : 0 ≤ t₁ := div_nonneg
    (by dsimp [v₀]; linarith [show (-x₀.ofLp 1) ^ 2 = (x₀.ofLp 1) ^ 2 by ring]) hv₀.le
  let T : ℝ := t₁ + v₀
  have hT : 0 < T := by linarith
  let u := freeParticleStep t₁ t₁ 0 0 1
  have hu_adm : IsAdmissibleControl T u :=
    freeParticleStep_admissible ht₁ le_rfl (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hint := freeParticleStep_integrals (t₁ := t₁) (t₂ := t₁) (T := T)
    (c₁ := 0) (c₂ := 0) (c₃ := 1) ht₁ le_rfl (by linarith)
  have hxT : stateTrajectory freeParticleA freeParticleB x₀ u T = 0 := by
    rw [freeParticle_stateTrajectory_eq_zero_iff hT.le x₀ hu_adm]
    have hvt : t₁ * v₀ = x₀.ofLp 0 - v₀ ^ 2 / 2 := div_mul_cancel₀ _ hv₀.ne'
    refine ⟨by rw [hint.1]; dsimp [T, v₀]; ring, ?_⟩
    rw [hint.2.1]
    have hcalc : (0 : ℝ) * (t₁ ^ 2 / 2) + 0 * ((t₁ ^ 2 - t₁ ^ 2) / 2) +
        1 * ((T ^ 2 - t₁ ^ 2) / 2) = t₁ * v₀ + v₀ ^ 2 / 2 := by dsimp [T]; ring
    rw [hcalc, hvt]; ring
  have hcost : costFinite T u = |x₀.ofLp 1| := by
    rw [hint.2.2]
    simp only [abs_zero, zero_mul, sub_self, mul_zero, add_zero, zero_add, abs_one, one_mul, T,
      add_sub_cancel_left]
    exact (abs_of_neg hx1).symm
  refine ⟨T, hT, ⟨u, hu_adm, hxT⟩,
    le_antisymm ?_ (freeParticle_optCostFinite_ge hT ⟨u, hu_adm, hxT⟩)⟩
  rw [← hcost]; exact optCostFinite_le_costFinite hT.le hu_adm hxT

private lemma freeParticle_exists_asymptotic_nonneg {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx1 : 0 ≤ x₀.ofLp 1) (hpos : 0 < x₀.ofLp 0 + (x₀.ofLp 1) ^ 2 / 2) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ T > 0, x₀ ∈ attainableSet freeParticleA freeParticleB T ∧
        optCostFinite freeParticleA freeParticleB T x₀ ≤ |x₀.ofLp 1| + 2 / (k : ℝ) := by
  let a : ℝ := x₀.ofLp 0 + (x₀.ofLp 1) ^ 2 / 2
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / Real.sqrt a)
  refine ⟨max K₀ 1, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_right _ _) hk)
  have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
  have hk_gt : 1 / Real.sqrt a < (k : ℝ) :=
    lt_of_lt_of_le hK₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hk))
  have hka : 1 ≤ (k : ℝ) ^ 2 * a := by
    have h1 : 1 < (k : ℝ) * Real.sqrt a := (div_lt_iff₀ (Real.sqrt_pos.mpr hpos)).mp hk_gt
    have h2 : 1 ^ 2 ≤ ((k : ℝ) * Real.sqrt a) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt hpos.le] at h2; dsimp [a] at h2 ⊢; linarith
  let t₁ : ℝ := x₀.ofLp 1 + 1 / (k : ℝ)
  let t₂ : ℝ := (k : ℝ) * a + x₀.ofLp 1
  let T : ℝ := t₂ + 1 / (k : ℝ)
  have ht₁ : 0 ≤ t₁ := by dsimp [t₁]; positivity
  have ht₁₂ : t₁ ≤ t₂ := by
    have hmul : 1 / (k : ℝ) ≤ (k : ℝ) * a := by
      rw [div_le_iff₀ hkpos]; linarith [show (k : ℝ) * a * (k : ℝ) = (k : ℝ) ^ 2 * a by ring]
    dsimp [t₁, t₂]; linarith
  have ht₂ : t₂ ≤ T := by dsimp [T]; linarith [show (0 : ℝ) < 1 / (k : ℝ) by positivity]
  have hT : 0 < T := lt_of_lt_of_le (by dsimp [t₁]; positivity) (le_trans ht₁₂ ht₂)
  let u := freeParticleStep t₁ t₂ (-1) 0 1
  have hu_adm : IsAdmissibleControl T u :=
    freeParticleStep_admissible ht₁ ht₁₂ ht₂ (by norm_num) (by norm_num) (by norm_num)
  have hint := freeParticleStep_integrals (t₁ := t₁) (t₂ := t₂) (T := T)
    (c₁ := -1) (c₂ := 0) (c₃ := 1) ht₁ ht₁₂ ht₂
  have hxT : stateTrajectory freeParticleA freeParticleB x₀ u T = 0 := by
    rw [freeParticle_stateTrajectory_eq_zero_iff hT.le x₀ hu_adm]
    refine ⟨by rw [hint.1]; dsimp [T, t₁]; ring, ?_⟩
    rw [hint.2.1]
    have hcalc : (-1 : ℝ) * (t₁ ^ 2 / 2) + 0 * ((t₂ ^ 2 - t₁ ^ 2) / 2) +
        1 * ((T ^ 2 - t₂ ^ 2) / 2) =
        (t₂ - x₀.ofLp 1) * (1 / (k : ℝ)) - (x₀.ofLp 1) ^ 2 / 2 := by dsimp [T, t₁]; ring
    have hmul : (t₂ - x₀.ofLp 1) * (1 / (k : ℝ)) = a := by
      dsimp [t₂]; rw [add_sub_cancel_right, one_div]; field_simp [hkpos.ne']
    rw [hcalc, hmul]; dsimp [a]; ring
  have hcost : costFinite T u = |x₀.ofLp 1| + 2 / (k : ℝ) := by
    rw [hint.2.2, abs_of_nonneg hx1]
    simp only [abs_neg, abs_one, one_mul, abs_zero, zero_mul, add_zero, T, t₁]; ring
  refine ⟨T, hT, ⟨u, hu_adm, hxT⟩, ?_⟩
  rw [← hcost]; exact optCostFinite_le_costFinite hT.le hu_adm hxT

private lemma freeParticle_optCostFinite_neg (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    optCostFinite freeParticleA freeParticleB T (-x₀) =
      optCostFinite freeParticleA freeParticleB T x₀ := by
  simp only [optCostFinite_def]; congr 1; ext c; simp only [mem_ofPred_eq]
  refine ⟨?_, ?_⟩ <;>
  · rintro ⟨u, ⟨hu, hx⟩, rfl⟩
    refine ⟨fun t ↦ -u t, ⟨hu.neg, ?_⟩, costFinite_neg T u⟩
    rw [stateTrajectory_eq_zero_iff] at hx ⊢
    simp only [map_neg, intervalIntegral.integral_neg] at hx ⊢
    rw [neg_neg]
    first | exact neg_inj.mp hx | exact by rw [hx, neg_neg]

private lemma freeParticle_attaining_right_only_if {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx1 : x₀.ofLp 1 < 0)
    (hx₀ : x₀ ∈ attainableSet freeParticleA freeParticleB T)
    (hopt : optCostFinite freeParticleA freeParticleB T x₀ = |x₀.ofLp 1|) :
    (x₀.ofLp 1) ^ 2 / 2 ≤ x₀.ofLp 0 := by
  let τ₀ : ℝ := -x₀.ofLp 1
  have hτ₀ : 0 < τ₀ := neg_pos.mpr hx1
  obtain ⟨u₀, hu₀, hxu₀⟩ := hx₀
  have hτ₀_le_T : τ₀ ≤ T := by
    have hcoord := (freeParticle_stateTrajectory_eq_zero_iff hT.le x₀ hu₀).mp hxu₀
    calc τ₀ = ∫ τ in (0 : ℝ)..T, (u₀ τ).ofLp 0 := hcoord.1.symm
      _ ≤ ∫ _ in (0 : ℝ)..T, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hT.le (intervalIntegrable_coord0 hT.le hu₀)
            intervalIntegrable_const fun τ hτ ↦ by
              linarith [(abs_le.mp (by simpa [norm_euclid1] using hu₀.2 τ hτ)).2]
      _ = T := by simp
  have hnonempty : {costFinite T u | (u : ℝ → EuclideanSpace ℝ (Fin 1))
      (_ : IsAdmissibleControl T u ∧
        stateTrajectory freeParticleA freeParticleB x₀ u T = 0)}.Nonempty :=
    ⟨costFinite T u₀, u₀, ⟨hu₀, hxu₀⟩, rfl⟩
  have hgap : (τ₀ ^ 2 / 2 - x₀.ofLp 0) / T ≤ 0 := by
    have hle_inf : (τ₀ ^ 2 / 2 - x₀.ofLp 0) / T ≤
        optCostFinite freeParticleA freeParticleB T x₀ - |x₀.ofLp 1| := by
      rw [optCostFinite_def, le_sub_iff_add_le]
      refine le_csInf hnonempty ?_
      rintro _ ⟨v, ⟨hv, hxv⟩, rfl⟩
      have hcoord := (freeParticle_stateTrajectory_eq_zero_iff hT.le x₀ hv).mp hxv
      have hcv := intervalIntegrable_coord0 hT.le hv
      have htv := intervalIntegrable_continuous_mul_coord0 T 0 T le_rfl hT.le le_rfl
        (g := fun τ ↦ τ) continuous_id hv
      have hnv : IntervalIntegrable (fun τ ↦ |(v τ).ofLp 0|) volume 0 T := hcv.abs
      have hsub_int := intervalIntegrable_continuous_mul_coord0 T 0 T le_rfl hT.le le_rfl
        (g := fun τ ↦ τ - τ₀) (continuous_id.sub continuous_const) hv
      have hdiff : x₀.ofLp 0 - τ₀ ^ 2 = ∫ τ in (0 : ℝ)..T, (τ - τ₀) * (v τ).ofLp 0 := by
        have heq : (fun τ ↦ (τ - τ₀) * (v τ).ofLp 0) =
            fun τ ↦ τ * (v τ).ofLp 0 - τ₀ * (v τ).ofLp 0 := by ext τ; ring
        rw [heq, intervalIntegral.integral_sub htv (hcv.const_mul τ₀),
          intervalIntegral.integral_const_mul, hcoord.1, hcoord.2]
        dsimp [τ₀]; ring
      have hleft : -τ₀ ^ 2 / 2 - T * ∫ τ in (0 : ℝ)..τ₀, (|(v τ).ofLp 0| - (v τ).ofLp 0) ≤
          ∫ τ in (0 : ℝ)..τ₀, (τ - τ₀) * (v τ).ofLp 0 := by
        have h1 : (∫ τ in (0 : ℝ)..τ₀, (τ - τ₀)) ≤ ∫ τ in (0 : ℝ)..τ₀, (τ - τ₀) * (v τ).ofLp 0 := by
          refine intervalIntegral.integral_mono_on hτ₀.le
            ((continuous_id.sub continuous_const).intervalIntegrable 0 τ₀)
            (hsub_int.mono_set (by
              rw [Set.uIcc_of_le hτ₀.le, Set.uIcc_of_le hT.le]
              exact Icc_subset_Icc_right hτ₀_le_T))
            fun τ hτ ↦ ?_
          have hv1 : (v τ).ofLp 0 ≤ 1 :=
            (abs_le.mp (by simpa [norm_euclid1] using hv.2 τ ⟨hτ.1, le_trans hτ.2 hτ₀_le_T⟩)).2
          nlinarith [hτ.2]
        have h2 : (∫ τ in (0 : ℝ)..τ₀, (τ - τ₀)) = -τ₀ ^ 2 / 2 := by
          rw [intervalIntegral.integral_sub (f := fun τ ↦ τ)
            (continuous_id.intervalIntegrable 0 τ₀) intervalIntegrable_const,
            integral_id, intervalIntegral.integral_const, smul_eq_mul]
          ring
        have h3 : 0 ≤ T * ∫ τ in (0 : ℝ)..τ₀, (|(v τ).ofLp 0| - (v τ).ofLp 0) :=
          mul_nonneg hT.le (intervalIntegral.integral_nonneg hτ₀.le fun τ _ ↦
            sub_nonneg.mpr (le_abs_self _))
        linarith
      have hright : -T * ∫ τ in τ₀..T, (|(v τ).ofLp 0| - (v τ).ofLp 0) ≤
          ∫ τ in τ₀..T, (τ - τ₀) * (v τ).ofLp 0 := by
        have hnv_sub := (hnv.sub hcv).mono_set
          (by rw [Set.uIcc_of_le hτ₀_le_T, Set.uIcc_of_le hT.le]; exact Icc_subset_Icc_left hτ₀.le)
        have h1 : (∫ τ in τ₀..T, (-T) * (|(v τ).ofLp 0| - (v τ).ofLp 0)) ≤
            ∫ τ in τ₀..T, (τ - τ₀) * (v τ).ofLp 0 := by
          refine intervalIntegral.integral_mono_on hτ₀_le_T (hnv_sub.const_mul (-T))
            (hsub_int.mono_set (by
              rw [Set.uIcc_of_le hτ₀_le_T, Set.uIcc_of_le hT.le]; exact Icc_subset_Icc_left hτ₀.le))
            fun τ hτ ↦ ?_
          have hneg : -(|(v τ).ofLp 0| - (v τ).ofLp 0) ≤ (v τ).ofLp 0 := by
            linarith [abs_nonneg ((v τ).ofLp 0)]
          have hτT : τ - τ₀ ≤ T := by linarith [hτ.2]
          have hnonneg : 0 ≤ |(v τ).ofLp 0| - (v τ).ofLp 0 := sub_nonneg.mpr (le_abs_self _)
          calc (-T) * (|(v τ).ofLp 0| - (v τ).ofLp 0)
              = -(T * (|(v τ).ofLp 0| - (v τ).ofLp 0)) := by ring
            _ ≤ -((τ - τ₀) * (|(v τ).ofLp 0| - (v τ).ofLp 0)) := by gcongr
            _ = (τ - τ₀) * (-(|(v τ).ofLp 0| - (v τ).ofLp 0)) := by ring
            _ ≤ (τ - τ₀) * (v τ).ofLp 0 := by gcongr; exact sub_nonneg.mpr hτ.1
        rw [intervalIntegral.integral_const_mul] at h1; linarith
      have hcost_gap : (∫ τ in (0 : ℝ)..T, (|(v τ).ofLp 0| - (v τ).ofLp 0)) =
          costFinite T v - |x₀.ofLp 1| := by
        rw [intervalIntegral.integral_sub hnv hcv, hcoord.1, costFinite_def, abs_of_neg hx1]
        simp only [norm_euclid1]
      rw [intervalIntegral_split2 hsub_int hτ₀.le hτ₀_le_T] at hdiff
      rw [intervalIntegral_split2 (hnv.sub hcv) hτ₀.le hτ₀_le_T] at hcost_gap
      have hTgap : T * (∫ τ in (0 : ℝ)..τ₀, (|(v τ).ofLp 0| - (v τ).ofLp 0)) +
          T * (∫ τ in τ₀..T, (|(v τ).ofLp 0| - (v τ).ofLp 0)) =
          (costFinite T v - |x₀.ofLp 1|) * T := by
        calc T * (∫ τ in (0 : ℝ)..τ₀, (|(v τ).ofLp 0| - (v τ).ofLp 0)) +
            T * (∫ τ in τ₀..T, (|(v τ).ofLp 0| - (v τ).ofLp 0))
            = T * ((∫ τ in (0 : ℝ)..τ₀, (|(v τ).ofLp 0| - (v τ).ofLp 0)) +
                ∫ τ in τ₀..T, (|(v τ).ofLp 0| - (v τ).ofLp 0)) := by ring
          _ = T * (costFinite T v - |x₀.ofLp 1|) := by rw [hcost_gap]
          _ = (costFinite T v - |x₀.ofLp 1|) * T := by ring
      rw [← le_sub_iff_add_le, div_le_iff₀ hT]; linarith
    rw [hopt, sub_self] at hle_inf; exact hle_inf
  have hmul_le : τ₀ ^ 2 / 2 - x₀.ofLp 0 ≤ 0 :=
    ((div_nonpos_iff.mp hgap).resolve_left (fun h ↦ by linarith [h.2])).1
  dsimp [τ₀] at hmul_le
  linarith [show (-x₀.ofLp 1) ^ 2 = (x₀.ofLp 1) ^ 2 by ring]

/-- **Theorem 5 part 2 (finite-time attainment characterization for the free particle)**
(`L1.tex:493`): $\mu_T(x_0) = |x_0^2|$ is attained for some $0 < T < \infty$ if and only if
$x_0 = 0$, or $x_0^2 > 0$ and $x_0^1 \le -\frac{1}{2}(x_0^2)^2$, or $x_0^2 < 0$ and
$x_0^1 \ge \frac{1}{2}(x_0^2)^2$. -/
theorem freeParticle_finite_attaining_iff (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∃ T > 0, x₀ ∈ attainableSet freeParticleA freeParticleB T ∧
      optCostFinite freeParticleA freeParticleB T x₀ = |x₀.ofLp 1|) ↔
      x₀ = 0 ∨
        (x₀.ofLp 0 ≤ -(x₀.ofLp 1) ^ 2 / 2 ∧ 0 < x₀.ofLp 1) ∨
        ((x₀.ofLp 1) ^ 2 / 2 ≤ x₀.ofLp 0 ∧ x₀.ofLp 1 < 0) := by
  constructor
  · rintro ⟨T, hT, hx₀, hopt⟩
    rcases lt_trichotomy (x₀.ofLp 1) 0 with hx1 | hx1 | hx1
    · exact Or.inr (Or.inr ⟨freeParticle_attaining_right_only_if hT hx1 hx₀ hopt, hx1⟩)
    · left
      obtain ⟨u₀, hu₀, hxu₀⟩ := hx₀
      have h0_eq : (0 : ℝ) = |x₀.ofLp 1| := by rw [hx1, abs_zero]
      have h0_le : |x₀.ofLp 0| / T ≤ 0 := by
        rw [h0_eq, ← hopt, optCostFinite_def]
        refine le_csInf ⟨costFinite T u₀, u₀, ⟨hu₀, hxu₀⟩, rfl⟩ ?_
        rintro _ ⟨v, ⟨hv, hxv⟩, rfl⟩
        have hcoord := (freeParticle_stateTrajectory_eq_zero_iff hT.le x₀ hv).mp hxv
        have hbound : |x₀.ofLp 0| ≤ T * costFinite T v := by
          calc |x₀.ofLp 0| = |∫ τ in (0 : ℝ)..T, τ * (v τ).ofLp 0| := by rw [hcoord.2]
            _ ≤ ∫ τ in (0 : ℝ)..T, |τ * (v τ).ofLp 0| :=
                intervalIntegral.abs_integral_le_integral_abs hT.le
            _ ≤ ∫ τ in (0 : ℝ)..T, T * |(v τ).ofLp 0| :=
                intervalIntegral.integral_mono_on hT.le
                  (intervalIntegrable_continuous_mul_coord0 T 0 T le_rfl hT.le le_rfl
                    continuous_id hv).abs
                  ((intervalIntegrable_coord0 hT.le hv).abs.const_mul T) fun τ hτ ↦ by
                    rw [abs_mul, abs_of_nonneg hτ.1]; gcongr; exact hτ.2
            _ = T * costFinite T v := by
                rw [intervalIntegral.integral_const_mul, costFinite_def]; simp [norm_euclid1]
        exact (div_le_iff₀ hT).mpr (by linarith)
      have hx0 : x₀.ofLp 0 = 0 :=
        abs_nonpos_iff.mp ((div_nonpos_iff.mp h0_le).resolve_left (fun h ↦ by linarith [h.2])).1
      exact (euclid2_eq_iff x₀ 0).mpr ⟨hx0, hx1⟩
    · right; left
      have hneg1 : (-x₀).ofLp 1 < 0 := by simp; linarith
      have hopt_neg : optCostFinite freeParticleA freeParticleB T (-x₀) = |(-x₀).ofLp 1| := by
        rw [freeParticle_optCostFinite_neg, hopt]; simp
      have hres := freeParticle_attaining_right_only_if hT hneg1
        (neg_mem_attainableSet hx₀) hopt_neg
      simp only [PiLp.neg_apply, neg_sq] at hres
      exact ⟨by linarith, hx1⟩
  · rintro (rfl | ⟨h0, h1⟩ | ⟨h0, h1⟩)
    · have hzero1 : |((0 : EuclideanSpace ℝ (Fin 2)).ofLp 1)| = 0 := by simp
      refine ⟨1, zero_lt_one, zero_mem_attainableSet _ _ 1,
        le_antisymm ?_ (by rw [hzero1]; exact optCostFinite_nonneg _ _ zero_le_one 0)⟩
      calc optCostFinite freeParticleA freeParticleB 1 0
          ≤ costFinite 1 (0 : ℝ → EuclideanSpace ℝ (Fin 1)) :=
            optCostFinite_le_costFinite zero_le_one (isAdmissibleControl_zero 1)
              (by rw [stateTrajectory_def]; simp)
        _ = |((0 : EuclideanSpace ℝ (Fin 2)).ofLp 1)| := by simp [costFinite_def]
    · obtain ⟨T, hT, hatt, hopt⟩ := freeParticle_exists_attaining_right
        (by simp; linarith : (-x₀).ofLp 1 < 0)
        (by simp; linarith : ((-x₀).ofLp 1) ^ 2 / 2 ≤ (-x₀).ofLp 0)
      refine ⟨T, hT, by simpa using neg_mem_attainableSet hatt, ?_⟩
      rw [← freeParticle_optCostFinite_neg, hopt]; simp
    · exact freeParticle_exists_attaining_right h1 h0

/-- **Strict suboptimality outside the finite-time attainment region** (`L1.tex:493`):
if $x_0$ does not lie in the finite-time attainment locus, then $\mu_T(x_0) > |x_0^2|$ for all
$T > 0$ with $x_0 \in \mathcal{A}_T$. -/
theorem freeParticle_optCostFinite_gt_of_not_attaining
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hnot : ¬ (x₀ = 0 ∨
      (x₀.ofLp 0 ≤ -(x₀.ofLp 1) ^ 2 / 2 ∧ 0 < x₀.ofLp 1) ∨
      ((x₀.ofLp 1) ^ 2 / 2 ≤ x₀.ofLp 0 ∧ x₀.ofLp 1 < 0)))
    {T : ℝ} (hT : 0 < T) (hx₀ : x₀ ∈ attainableSet freeParticleA freeParticleB T) :
    |x₀.ofLp 1| < optCostFinite freeParticleA freeParticleB T x₀ :=
  lt_of_le_of_ne (freeParticle_optCostFinite_ge hT hx₀) fun heq ↦
    hnot ((freeParticle_finite_attaining_iff x₀).mp ⟨T, hT, hx₀, heq.symm⟩)

private lemma freeParticle_exists_seq_upper_bound (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ T > 0, x₀ ∈ attainableSet freeParticleA freeParticleB T ∧
        optCostFinite freeParticleA freeParticleB T x₀ ≤ |x₀.ofLp 1| + 2 / (k : ℝ) := by
  by_cases h1 : 0 ≤ x₀.ofLp 1
  · by_cases ha : 0 < x₀.ofLp 0 + (x₀.ofLp 1) ^ 2 / 2
    · exact freeParticle_exists_asymptotic_nonneg h1 ha
    · have ha' : x₀.ofLp 0 + (x₀.ofLp 1) ^ 2 / 2 ≤ 0 := le_of_not_gt ha
      have hle : x₀.ofLp 0 ≤ -(x₀.ofLp 1) ^ 2 / 2 := by linarith
      rcases eq_or_lt_of_le h1 with h0 | hpos
      · have hx0_le : x₀.ofLp 0 ≤ 0 := by
          have : (x₀.ofLp 1) ^ 2 = 0 := by rw [← h0]; norm_num
          linarith
        rcases eq_or_lt_of_le hx0_le with hx0_eq | hx0_neg
        · have hx_zero : x₀ = 0 := (euclid2_eq_iff x₀ 0).mpr ⟨hx0_eq, h0.symm⟩
          obtain ⟨T, hT, hatt, hopt⟩ := (freeParticle_finite_attaining_iff x₀).mpr (Or.inl hx_zero)
          refine ⟨1, fun k hk ↦ ⟨T, hT, hatt, ?_⟩⟩
          have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
          linarith [show (0 : ℝ) ≤ 2 / (k : ℝ) by positivity]
        · have hneg1 : 0 ≤ (-x₀).ofLp 1 := by simp; linarith
          have ha_neg : 0 < (-x₀).ofLp 0 + ((-x₀).ofLp 1) ^ 2 / 2 := by
            simp only [PiLp.neg_apply, neg_sq]; rw [← h0]; linarith
          obtain ⟨K, hK⟩ := freeParticle_exists_asymptotic_nonneg hneg1 ha_neg
          refine ⟨K, fun k hk ↦ ?_⟩
          obtain ⟨T, hT, hatt, hopt⟩ := hK k hk
          refine ⟨T, hT, by simpa using neg_mem_attainableSet hatt, ?_⟩
          rw [← freeParticle_optCostFinite_neg]; simpa using hopt
      · obtain ⟨T, hT, hatt, hopt⟩ :=
          (freeParticle_finite_attaining_iff x₀).mpr (Or.inr (Or.inl ⟨hle, hpos⟩))
        refine ⟨1, fun k hk ↦ ⟨T, hT, hatt, ?_⟩⟩
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
        linarith [show (0 : ℝ) ≤ 2 / (k : ℝ) by positivity]
  · have hneg1 : 0 ≤ (-x₀).ofLp 1 := by simp; linarith
    by_cases ha : 0 < (-x₀).ofLp 0 + ((-x₀).ofLp 1) ^ 2 / 2
    · obtain ⟨K, hK⟩ := freeParticle_exists_asymptotic_nonneg hneg1 ha
      refine ⟨K, fun k hk ↦ ?_⟩
      obtain ⟨T, hT, hatt, hopt⟩ := hK k hk
      refine ⟨T, hT, by simpa using neg_mem_attainableSet hatt, ?_⟩
      rw [← freeParticle_optCostFinite_neg]; simpa using hopt
    · obtain ⟨T, hT, hatt, hopt⟩ := freeParticle_exists_attaining_right
        (lt_of_not_ge h1) (by simp at ha; linarith)
      refine ⟨1, fun k hk ↦ ⟨T, hT, hatt, ?_⟩⟩
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
      linarith [show (0 : ℝ) ≤ 2 / (k : ℝ) by positivity]

/-- **Theorem 5 part 1 (infinite-horizon optimal cost for the free particle)** (`L1.tex:492`):
for every $x_0 \in \mathbb{R}^2$, $\mu_\infty(x_0) = \inf_{T > 0} \mu_T(x_0) = |x_0^2|$. -/
theorem freeParticle_optCostInf_eq (x₀ : EuclideanSpace ℝ (Fin 2)) :
    optCostInf freeParticleA freeParticleB x₀ = |x₀.ofLp 1| ∧
      sInf {optCostFinite freeParticleA freeParticleB T x₀ |
        (T : ℝ) (_ : 0 < T ∧ x₀ ∈ attainableSet freeParticleA freeParticleB T)} =
        |x₀.ofLp 1| := by
  obtain ⟨K, hK⟩ := freeParticle_exists_seq_upper_bound x₀
  obtain ⟨T₀, hT₀, ⟨u₀, hu₀, hxu₀⟩, _⟩ := hK K le_rfl
  obtain ⟨hu₀_inf, hxu₀_inf, _⟩ := isAdmissibleControl_extend_zero_inf hT₀.le
    freeParticleA freeParticleB x₀ hu₀ hxu₀
  have hnonempty_inf : {costInf u | (u : ℝ → EuclideanSpace ℝ (Fin 1))
      (_ : IsAdmissibleControlInf u ∧
        Tendsto (stateTrajectory freeParticleA freeParticleB x₀ u) atTop (𝓝 0))}.Nonempty :=
    ⟨costInf (extendControlByZero T₀ u₀), extendControlByZero T₀ u₀, ⟨hu₀_inf, hxu₀_inf⟩, rfl⟩
  have hnonempty_fin : {optCostFinite freeParticleA freeParticleB T x₀ |
      (T : ℝ) (_ : 0 < T ∧ x₀ ∈ attainableSet freeParticleA freeParticleB T)}.Nonempty :=
    ⟨optCostFinite freeParticleA freeParticleB T₀ x₀, T₀, ⟨hT₀, ⟨u₀, hu₀, hxu₀⟩⟩, rfl⟩
  have hinf_ge : |x₀.ofLp 1| ≤ optCostInf freeParticleA freeParticleB x₀ := by
    refine le_csInf hnonempty_inf ?_
    rintro _ ⟨u, ⟨hu, hxu⟩, rfl⟩
    have htend1 : Tendsto (fun t : ℝ ↦ (stateTrajectory freeParticleA freeParticleB x₀ u t).ofLp 1)
        atTop (𝓝 0) :=
      ((continuous_apply 1).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).continuous).continuousAt.tendsto.comp hxu
    have hle_ev : ∀ᶠ t : ℝ in atTop,
        |(stateTrajectory freeParticleA freeParticleB x₀ u t).ofLp 1 - x₀.ofLp 1| ≤ costInf u := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hut : IsAdmissibleControl t u :=
        ⟨(hu.1.mono_set Icc_subset_Ici_self).aestronglyMeasurable, fun s hs ↦ hu.2 s hs.1⟩
      have hc := freeParticle_stateTrajectory_coord (t := t) ht x₀ hut ht le_rfl
      rw [show (stateTrajectory freeParticleA freeParticleB x₀ u t).ofLp 1 - x₀.ofLp 1 =
        ∫ τ in (0 : ℝ)..t, (u τ).ofLp 0 by linarith [hc.2]]
      calc |∫ τ in (0 : ℝ)..t, (u τ).ofLp 0|
          ≤ ∫ τ in (0 : ℝ)..t, |(u τ).ofLp 0| := intervalIntegral.abs_integral_le_integral_abs ht
        _ = ∫ τ in Ioc 0 t, ‖u τ‖ := by
            rw [intervalIntegral.integral_of_le ht]; simp [norm_euclid1]
        _ ≤ ∫ τ in Ici 0, ‖u τ‖ :=
            setIntegral_mono_set hu.1.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ h ↦ h.1.le)
        _ = costInf u := rfl
    have hlim := le_of_tendsto
      ((continuous_abs.tendsto _).comp (htend1.sub tendsto_const_nhds)) hle_ev
    simp only [zero_sub, abs_neg] at hlim; exact hlim
  have hfin_ge : |x₀.ofLp 1| ≤
      sInf {optCostFinite freeParticleA freeParticleB T x₀ |
        (T : ℝ) (_ : 0 < T ∧ x₀ ∈ attainableSet freeParticleA freeParticleB T)} := by
    refine le_csInf hnonempty_fin ?_
    rintro _ ⟨T, ⟨hT, hatt⟩, rfl⟩
    exact freeParticle_optCostFinite_ge hT hatt
  have hfin_le :
      sInf {optCostFinite freeParticleA freeParticleB T x₀ |
        (T : ℝ) (_ : 0 < T ∧ x₀ ∈ attainableSet freeParticleA freeParticleB T)} ≤
        |x₀.ofLp 1| := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 / ε)
    let k := max (max K K₁) 1
    have hkpos : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have h2k : 2 / (k : ℝ) ≤ ε := by
      rw [div_le_iff₀ hkpos]
      have hk1 : (K₁ : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_max_right K K₁) (le_max_left (max K K₁) 1))
      have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hK₁ hk1)
      linarith
    obtain ⟨T, hT, hatt, hopt⟩ := hK k (le_trans (le_max_left _ _) (le_max_left _ _))
    have hbdd : BddBelow {optCostFinite freeParticleA freeParticleB T x₀ |
        (T : ℝ) (_ : 0 < T ∧ x₀ ∈ attainableSet freeParticleA freeParticleB T)} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨T', ⟨hT', _⟩, rfl⟩
      exact optCostFinite_nonneg _ _ hT'.le x₀
    have hcs := csInf_le hbdd ⟨T, ⟨hT, hatt⟩, rfl⟩
    linarith
  have hinf_le : optCostInf freeParticleA freeParticleB x₀ ≤
      sInf {optCostFinite freeParticleA freeParticleB T x₀ |
        (T : ℝ) (_ : 0 < T ∧ x₀ ∈ attainableSet freeParticleA freeParticleB T)} := by
    refine le_csInf hnonempty_fin ?_
    rintro _ ⟨T, ⟨hT, u, hu, hxu⟩, rfl⟩
    refine le_csInf ⟨costFinite T u, u, ⟨hu, hxu⟩, rfl⟩ ?_
    rintro _ ⟨v, ⟨hv, hxv⟩, rfl⟩
    obtain ⟨hv_inf, hxv_inf, hcost_inf⟩ :=
      isAdmissibleControl_extend_zero_inf hT.le freeParticleA freeParticleB x₀ hv hxv
    rw [← hcost_inf]; exact optCostInf_le_costInf hv_inf hxv_inf
  exact ⟨le_antisymm (hinf_le.trans hfin_le) hinf_ge, le_antisymm hfin_le hfin_ge⟩

end FreeParticle


end Papers.arxiv_2404_07913
