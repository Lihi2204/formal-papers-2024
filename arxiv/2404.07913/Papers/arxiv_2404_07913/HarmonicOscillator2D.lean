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
public import Papers.arxiv_2404_07913.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Controlled Harmonic Oscillator: Periodic Structure and Circular Arcs

Formalization of Section 4.1.2 (`\subsubsection{Harmonic Oscillator}`, lines 555–641) of
Andrei Agrachev and Bettina Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm
Cost*, `arXiv:2404.07913`.

## Main declarations

- `Papers.«arxiv-2404.07913».oscillatorA`, `Papers.«arxiv-2404.07913».oscillatorB`:
  the controlled harmonic oscillator $\dot{x}^1 = x^2$, $\dot{x}^2 = -x^1 + u$, $|u| \le 1$.
- `Papers.«arxiv-2404.07913».oscillator_optCostFinite_ge_norm`:
  lower bound $\mu_T(x_0) \ge \|x_0\|$ for all $T > 0$ and $x_0 \in \mathcal{A}_T$.
- `Papers.«arxiv-2404.07913».oscillator_normalExtremal_periodic_structure`:
  periodic bang-off-bang structure of normal extremals with $\alpha_0, \delta \in [0, \pi)$.
- `Papers.«arxiv-2404.07913».oscillator_optimalControl_periodic_structure`:
  Proposition 5 (`L1.tex:574-602`): uniqueness and periodic bang-off-bang structure of finite-
  horizon optimal controls (`IsOptimalFinite`), with $\alpha_0 \in [0, \pi)$ and
  $\delta \in [0, \pi]$ ($\delta < \pi$ on $\mathrm{int}\,\mathcal{A}_T$).
- `Papers.«arxiv-2404.07913».oscillator_arc_circle`:
  Proposition 6 (`L1.tex:604-608`): constancy of $(x^1 - c)^2 + (x^2)^2$ and clockwise circular
  rotation around $(c, 0)$ along constant-control arcs $u \equiv c$.

## Source correspondence

Formalizes lines 555–641 of `L1.tex` (Propositions 5 and 6).

## Formalization notes

See `README.md#formalization-notes` for Proposition 5 (`L1.tex:575` $\delta = \pi$ at abnormal
boundary controls and `L1.tex:590` $k = 0$ index range).
-/

public section

open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise Topology

namespace Papers.arxiv_2404_07913

/-! ### Private 2D Euclidean and Interval Integral Helpers -/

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

private lemma intervalIntegral_split2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a c) (hab : a ≤ b) (hbc : b ≤ c) :
    (∫ τ in a..c, f τ) = (∫ τ in a..b, f τ) + ∫ τ in b..c, f τ := by
  have hac : a ≤ c := le_trans hab hbc
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le hac]; exact Icc_subset_Icc_right hbc))
    (hf.mono_set
      (by rw [Set.uIcc_of_le hbc, Set.uIcc_of_le hac]; exact Icc_subset_Icc_left hab))).symm

end Helpers

/-! ### Section 4.1.2: Harmonic Oscillator (`L1.tex:555-641`) -/

section HarmonicOscillator

/-- State matrix $A = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ of the 2D harmonic
oscillator. -/
def oscillatorA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Definitional unfolding of `oscillatorA`. -/
theorem oscillatorA_def :
    oscillatorA =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  rfl

/-- Entrywise evaluation of `oscillatorA`. -/
@[simp]
theorem oscillatorA_apply (i j : Fin 2) :
    oscillatorA i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  rfl

/-- Input matrix $B = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$ of the 2D harmonic oscillator. -/
def oscillatorB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Definitional unfolding of `oscillatorB`. -/
theorem oscillatorB_def :
    oscillatorB = Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0 := by
  rfl

/-- Entrywise evaluation of `oscillatorB`. -/
@[simp]
theorem oscillatorB_apply (i : Fin 2) (j : Fin 1) :
    oscillatorB i j = if i = 1 then 1 else 0 := by
  rfl

private noncomputable def oscillatorRotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else Real.sin θ)
    else (if j = 0 then -Real.sin θ else Real.cos θ)

private lemma oscillatorRotMat_zero : oscillatorRotMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [oscillatorRotMat]

private lemma exp_smul_oscillatorA (t : ℝ) :
    exp (t • oscillatorA) = oscillatorRotMat t := by
  let entryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  have hexp_entry : ∀ (i j : Fin 2) (u : ℝ),
      HasDerivAt (fun r : ℝ ↦ exp (r • oscillatorA) i j)
        ((exp (u • oscillatorA) * oscillatorA) i j) u := fun i j u ↦
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const oscillatorA u)
  have hrot_entry : ∀ (i j : Fin 2) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ oscillatorRotMat r i j)
        ((oscillatorA * oscillatorRotMat s) i j) s := by
    intro i j s
    fin_cases i <;> fin_cases j
    · simpa [oscillatorRotMat, oscillatorA, Matrix.mul_apply] using (Real.hasDerivAt_cos s)
    · simpa [oscillatorRotMat, oscillatorA, Matrix.mul_apply] using (Real.hasDerivAt_sin s)
    · simpa [oscillatorRotMat, oscillatorA, Matrix.mul_apply, Pi.neg_def] using
        (Real.hasDerivAt_sin s).neg
    · simpa [oscillatorRotMat, oscillatorA, Matrix.mul_apply] using (Real.hasDerivAt_cos s)
  ext i j
  let g : ℝ → ℝ := fun s ↦
    exp ((t - s) • oscillatorA) i 0 * oscillatorRotMat s 0 j +
      exp ((t - s) • oscillatorA) i 1 * oscillatorRotMat s 1 j
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have he0 := HasDerivAt.scomp s (hexp_entry i 0 (t - s)) ((hasDerivAt_id' s).const_sub t)
    have he1 := HasDerivAt.scomp s (hexp_entry i 1 (t - s)) ((hasDerivAt_id' s).const_sub t)
    have hsum := (he0.mul (hrot_entry 0 j s)).add (he1.mul (hrot_entry 1 j s))
    dsimp only [Function.comp_def] at hsum
    have hzero :
        (-1 : ℝ) • (exp ((t - s) • oscillatorA) * oscillatorA) i 0 * oscillatorRotMat s 0 j +
          exp ((t - s) • oscillatorA) i 0 * (oscillatorA * oscillatorRotMat s) 0 j +
        ((-1 : ℝ) • (exp ((t - s) • oscillatorA) * oscillatorA) i 1 * oscillatorRotMat s 1 j +
          exp ((t - s) • oscillatorA) i 1 * (oscillatorA * oscillatorRotMat s) 1 j) = 0 := by
      fin_cases i <;> fin_cases j <;> simp [oscillatorA, Matrix.mul_apply]
    rwa [hzero] at hsum
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hg_deriv s).differentiableAt) (fun s ↦ (hg_deriv s).deriv) t 0
  have hgt : g t = oscillatorRotMat t i j := by
    fin_cases i <;> fin_cases j <;> simp [g]
  have hg0 : g 0 = exp (t • oscillatorA) i j := by
    fin_cases i <;> fin_cases j <;> simp [g, oscillatorRotMat_zero]
  linarith [hconst]

private lemma oscillator_exp_mul_B (τ : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    matCLM (exp ((-τ) • oscillatorA) * oscillatorB) w =
      euclid2 (-Real.sin τ * w.ofLp 0) (Real.cos τ * w.ofLp 0) := by
  ext i; rw [matCLM_apply, exp_smul_oscillatorA]
  fin_cases i <;> simp [oscillatorRotMat, oscillatorB, Matrix.mulVec, dotProduct, Matrix.mul_apply]

private lemma oscillatorA_transpose : oscillatorAᵀ = -oscillatorA := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [oscillatorA]

private lemma oscillator_adjointTrajectory_coord1 (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (adjointTrajectory oscillatorA p₀ t).ofLp 1 =
      -Real.sin t * p₀.ofLp 0 + Real.cos t * p₀.ofLp 1 := by
  rw [adjointTrajectory_def, oscillatorA_transpose, smul_neg, neg_smul, neg_neg,
    exp_smul_oscillatorA, matCLM_apply]
  simp [oscillatorRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma oscillator_stateTrajectory_coord {T : ℝ} (_hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsAdmissibleControl T u) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (stateTrajectory oscillatorA oscillatorB x₀ u t).ofLp 0 =
        Real.cos t * (x₀.ofLp 0 - ∫ τ in (0 : ℝ)..t, Real.sin τ * (u τ).ofLp 0) +
          Real.sin t * (x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, Real.cos τ * (u τ).ofLp 0) ∧
      (stateTrajectory oscillatorA oscillatorB x₀ u t).ofLp 1 =
        -Real.sin t * (x₀.ofLp 0 - ∫ τ in (0 : ℝ)..t, Real.sin τ * (u τ).ofLp 0) +
          Real.cos t * (x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, Real.cos τ * (u τ).ofLp 0) := by
  have hut : IsAdmissibleControl t u := hu.mono_horizon htT
  have hint := intervalIntegrable_exp_mul_control (A := oscillatorA) (B := oscillatorB) ht0 hut
  have hi0 := intervalIntegral_euclid2_apply0 hint
  have hi1 := intervalIntegral_euclid2_apply1 hint
  simp only [oscillator_exp_mul_B, euclid2_apply0, euclid2_apply1] at hi0 hi1
  have hsin_int : (∫ τ in (0 : ℝ)..t, -Real.sin τ * (u τ).ofLp 0) =
      -∫ τ in (0 : ℝ)..t, Real.sin τ * (u τ).ofLp 0 := by
    have heq : (fun τ ↦ -Real.sin τ * (u τ).ofLp 0) = fun τ ↦ -(Real.sin τ * (u τ).ofLp 0) := by
      ext τ; ring
    rw [heq, intervalIntegral.integral_neg]
  have hmat : ∀ y : EuclideanSpace ℝ (Fin 2),
      (matCLM (exp (t • oscillatorA)) y).ofLp 0 =
        Real.cos t * y.ofLp 0 + Real.sin t * y.ofLp 1 ∧
      (matCLM (exp (t • oscillatorA)) y).ofLp 1 =
        -Real.sin t * y.ofLp 0 + Real.cos t * y.ofLp 1 := by
    intro y; rw [matCLM_apply, exp_smul_oscillatorA]
    simp [oscillatorRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [stateTrajectory_def, (hmat _).1, (hmat _).2]
  simp only [WithLp.ofLp_add, Pi.add_apply, oscillator_exp_mul_B, hi0, hi1, hsin_int]
  exact ⟨by ring, by ring⟩

private lemma oscillator_stateTrajectory_eq_zero_iff {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsAdmissibleControl T u) :
    stateTrajectory oscillatorA oscillatorB x₀ u T = 0 ↔
      ∫ τ in (0 : ℝ)..T, Real.sin τ * (u τ).ofLp 0 = x₀.ofLp 0 ∧
        ∫ τ in (0 : ℝ)..T, Real.cos τ * (u τ).ofLp 0 = -x₀.ofLp 1 := by
  rw [euclid2_eq_iff]
  have hc := oscillator_stateTrajectory_coord (t := T) hT x₀ hu hT le_rfl
  simp only [WithLp.ofLp_zero, Pi.zero_apply]
  rw [hc.1, hc.2]
  set A₀ := x₀.ofLp 0 - ∫ τ in (0 : ℝ)..T, Real.sin τ * (u τ).ofLp 0
  set B₀ := x₀.ofLp 1 + ∫ τ in (0 : ℝ)..T, Real.cos τ * (u τ).ofLp 0
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have hid := Real.sin_sq_add_cos_sq T
    have hA : A₀ = 0 := by linear_combination Real.cos T * h0 - Real.sin T * h1 - A₀ * hid
    have hB : B₀ = 0 := by linear_combination Real.sin T * h0 + Real.cos T * h1 - B₀ * hid
    exact ⟨by linarith, by linarith⟩
  · have hA : A₀ = 0 := by dsimp [A₀]; linarith
    have hB : B₀ = 0 := by dsimp [B₀]; linarith
    rw [hA, hB]; exact ⟨by ring, by ring⟩

/-- **Lower bound on finite-horizon cost for the harmonic oscillator** (`L1.tex:643`):
for every $T > 0$ and every $x_0 \in \mathcal{A}_T$, $\|x_0\| \le \mu_T(x_0)$. -/
theorem oscillator_optCostFinite_ge_norm {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ attainableSet oscillatorA oscillatorB T) :
    ‖x₀‖ ≤ optCostFinite oscillatorA oscillatorB T x₀ := by
  refine le_csInf (hx₀.elim fun u ⟨hu, hx⟩ ↦ ⟨costFinite T u, u, ⟨hu, hx⟩, rfl⟩) ?_
  rintro _ ⟨u, ⟨hu, hx⟩, rfl⟩
  by_cases hx0 : x₀ = 0
  · subst hx0; simpa using costFinite_nonneg hT.le u
  · have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0
    have hcoord := (oscillator_stateTrajectory_eq_zero_iff hT.le x₀ hu).mp hx
    let a : ℝ := x₀.ofLp 0 / ‖x₀‖
    let b : ℝ := x₀.ofLp 1 / ‖x₀‖
    have hab : a ^ 2 + b ^ 2 = 1 := by
      dsimp [a, b]
      rw [div_pow, div_pow, ← add_div, ← euclid2_norm_sq, div_self (pow_ne_zero 2 hnorm_pos.ne')]
    have hint_sin := intervalIntegrable_continuous_mul_coord0 T 0 T le_rfl hT.le le_rfl
      Real.continuous_sin hu
    have hint_cos := intervalIntegrable_continuous_mul_coord0 T 0 T le_rfl hT.le le_rfl
      Real.continuous_cos hu
    have hlin : a * x₀.ofLp 0 + b * x₀.ofLp 1 =
        ∫ τ in (0 : ℝ)..T, (a * Real.sin τ - b * Real.cos τ) * (u τ).ofLp 0 := by
      have heq : (fun τ ↦ (a * Real.sin τ - b * Real.cos τ) * (u τ).ofLp 0) =
          fun τ ↦ a * (Real.sin τ * (u τ).ofLp 0) - b * (Real.cos τ * (u τ).ofLp 0) := by
        ext τ; ring
      rw [heq, intervalIntegral.integral_sub (hint_sin.const_mul a) (hint_cos.const_mul b),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hcoord.1, hcoord.2]
      ring
    have hnorm_eq : ‖x₀‖ = a * x₀.ofLp 0 + b * x₀.ofLp 1 := by
      dsimp [a, b]
      calc ‖x₀‖ = ‖x₀‖ ^ 2 / ‖x₀‖ := by field_simp [hnorm_pos.ne']
        _ = ((x₀.ofLp 0) ^ 2 + (x₀.ofLp 1) ^ 2) / ‖x₀‖ := by rw [euclid2_norm_sq]
        _ = x₀.ofLp 0 / ‖x₀‖ * x₀.ofLp 0 + x₀.ofLp 1 / ‖x₀‖ * x₀.ofLp 1 := by ring
    have hint_comb := intervalIntegrable_continuous_mul_coord0 T 0 T le_rfl hT.le le_rfl
      (g := fun τ ↦ a * Real.sin τ - b * Real.cos τ)
      ((continuous_const.mul Real.continuous_sin).sub
        (continuous_const.mul Real.continuous_cos)) hu
    calc ‖x₀‖ = |a * x₀.ofLp 0 + b * x₀.ofLp 1| := by
          rw [← hnorm_eq, abs_of_nonneg (norm_nonneg _)]
      _ = |∫ τ in (0 : ℝ)..T, (a * Real.sin τ - b * Real.cos τ) * (u τ).ofLp 0| := by rw [hlin]
      _ ≤ ∫ τ in (0 : ℝ)..T, |(a * Real.sin τ - b * Real.cos τ) * (u τ).ofLp 0| :=
          intervalIntegral.abs_integral_le_integral_abs hT.le
      _ ≤ ∫ τ in (0 : ℝ)..T, |(u τ).ofLp 0| := by
          refine intervalIntegral.integral_mono_on hT.le hint_comb.abs
            (intervalIntegrable_coord0 hT.le hu).abs fun τ _ ↦ ?_
          rw [abs_mul]
          have hcs : |a * Real.sin τ - b * Real.cos τ| ≤ 1 := by
            rw [abs_le_one_iff_mul_self_le_one]
            have hsq : (a * Real.sin τ - b * Real.cos τ) ^ 2 ≤
                (a ^ 2 + b ^ 2) * (Real.sin τ ^ 2 + Real.cos τ ^ 2) := by
              nlinarith [sq_nonneg (a * Real.cos τ + b * Real.sin τ)]
            rw [hab, Real.sin_sq_add_cos_sq, mul_one] at hsq
            linarith [sq (a * Real.sin τ - b * Real.cos τ)]
          calc |a * Real.sin τ - b * Real.cos τ| * |(u τ).ofLp 0|
              ≤ 1 * |(u τ).ofLp 0| := by gcongr
            _ = |(u τ).ofLp 0| := one_mul _
      _ = costFinite T u := by simp [costFinite_def, norm_euclid1]

private lemma oscillator_ham_max_char {p x : EuclideanSpace ℝ (Fin 2)}
    {w : EuclideanSpace ℝ (Fin 1)} (hw : ‖w‖ ≤ 1)
    (hmax : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ≤ 1 →
      normalHamiltonian oscillatorA oscillatorB p x v ≤
        normalHamiltonian oscillatorA oscillatorB p x w) :
    (1 < p.ofLp 1 → w.ofLp 0 = 1) ∧
      (p.ofLp 1 < -1 → w.ofLp 0 = -1) ∧
      (|p.ofLp 1| < 1 → w.ofLp 0 = 0) ∧
      (|p.ofLp 1| ≤ 1 → w.ofLp 0 ≠ 0 → |p.ofLp 1| = 1) := by
  have hlin : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ≤ 1 →
      p.ofLp 1 * v.ofLp 0 - |v.ofLp 0| ≤ p.ofLp 1 * w.ofLp 0 - |w.ofLp 0| := by
    intro v hv
    have h := hmax v hv
    simp only [normalHamiltonian_def, inner_add_right, matCLM_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, oscillatorA, oscillatorB, Matrix.mulVec, Matrix.of_apply, zero_ne_one,
      one_ne_zero, and_false, and_true, ↓reduceIte, zero_mul, one_mul, norm_euclid1] at h
    linarith
  have hw_bounds := abs_le.mp (by simpa [norm_euclid1] using hw)
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun habs ↦ ?_, fun hle hne ↦ ?_⟩
  · have h1 := hlin (euclid1 1) (by simp)
    simp only [euclid1_apply, mul_one, abs_one] at h1
    by_contra hne1
    nlinarith [lt_of_le_of_ne hw_bounds.2 hne1, le_abs_self (w.ofLp 0)]
  · have h1 := hlin (euclid1 (-1)) (by simp)
    simp only [euclid1_apply, mul_neg, mul_one, abs_neg, abs_one] at h1
    by_contra hne1
    nlinarith [lt_of_le_of_ne hw_bounds.1 (Ne.symm hne1), neg_le_abs (w.ofLp 0)]
  · have h0 := hlin (euclid1 0) (by simp)
    simp only [euclid1_apply, mul_zero, abs_zero, sub_self] at h0
    by_contra hne0
    have habs_mul : p.ofLp 1 * w.ofLp 0 ≤ |p.ofLp 1| * |w.ofLp 0| := by
      rw [← abs_mul]; exact le_abs_self _
    nlinarith [abs_pos.mpr hne0]
  · have h0 := hlin (euclid1 0) (by simp)
    simp only [euclid1_apply, mul_zero, abs_zero, sub_self] at h0
    have habs_mul : p.ofLp 1 * w.ofLp 0 ≤ |p.ofLp 1| * |w.ofLp 0| := by
      rw [← abs_mul]; exact le_abs_self _
    by_contra hne1
    nlinarith [abs_pos.mpr hne, lt_of_le_of_ne hle hne1]

private lemma not_mem_periodic_Ico {α₀ δ t : ℝ} (hδ : δ ≤ Real.pi) {m n : ℕ} (hmn : m ≠ n)
    (hn1 : α₀ + (n : ℝ) * Real.pi ≤ t) (hn2 : t < α₀ + ((n : ℝ) + 1) * Real.pi) :
    t ∉ Ico (α₀ + (m : ℝ) * Real.pi) (α₀ + (m : ℝ) * Real.pi + δ) := by
  rintro ⟨hm1, hm2⟩
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    have := mul_le_mul_of_nonneg_right hle Real.pi_pos.le; linarith
  · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    have := mul_le_mul_of_nonneg_right hle Real.pi_pos.le; linarith

private lemma not_mem_periodic_Ico_sub {α₀ δ t : ℝ} (hδ : δ ≤ Real.pi) {m n : ℕ} (hmn : m ≠ n)
    (hn1 : α₀ + ((n : ℝ) - 1) * Real.pi ≤ t) (hn2 : t < α₀ + (n : ℝ) * Real.pi) :
    t ∉ Ico (α₀ + (m : ℝ) * Real.pi - δ) (α₀ + (m : ℝ) * Real.pi) := by
  rintro ⟨hm1, hm2⟩
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    have := mul_le_mul_of_nonneg_right hle Real.pi_pos.le; linarith
  · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    have := mul_le_mul_of_nonneg_right hle Real.pi_pos.le; linarith

private lemma abs_cos_lt_cos_of_mem_Ioo {a s : ℝ} (ha0 : 0 ≤ a)
    (hs1 : a < s) (hs2 : s < Real.pi - a) : |Real.cos s| < Real.cos a := by
  rcases le_or_gt s (Real.pi / 2) with hle | hgt
  · rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ha0 (by linarith) hs1
  · have hneg : Real.cos s < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
    rw [abs_of_neg hneg, ← Real.cos_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ha0 (by linarith) (by linarith)

private lemma exists_periodic_floor {α₀ t : ℝ} (ht : α₀ ≤ t) :
    ∃ k : ℕ, α₀ + (k : ℝ) * Real.pi ≤ t ∧ t < α₀ + ((k : ℝ) + 1) * Real.pi := by
  refine ⟨⌊(t - α₀) / Real.pi⌋.toNat, ?_⟩
  have hk_nonneg : 0 ≤ ⌊(t - α₀) / Real.pi⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr ht) Real.pi_pos.le)
  have hk_cast : ((⌊(t - α₀) / Real.pi⌋.toNat : ℕ) : ℝ) = (⌊(t - α₀) / Real.pi⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk_nonneg
  rw [hk_cast]
  refine ⟨?_, ?_⟩
  · have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((t - α₀) / Real.pi)); linarith
  · have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((t - α₀) / Real.pi)); linarith

private lemma oscillator_periodic_case_off_first
    {T R δ φ' : ℝ} {x₀ p₀ : EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hR : 0 < R) (hδ_pos : 0 < δ) (hδ_lt : δ < Real.pi)
    (hcos_δ : Real.cos (δ / 2) = 1 / R)
    (hφ'_lo : δ / 2 ≤ φ') (hφ'_mid : φ' ≤ Real.pi - δ / 2)
    (m₀ : ℤ)
    (hf_shift : ∀ t : ℝ,
      (adjointTrajectory oscillatorA p₀ t).ofLp 1 = (-1 : ℝ) ^ m₀ * (R * Real.cos (t - φ')))
    (hu_adm : IsAdmissibleControl T u)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ≤ 1 →
        normalHamiltonian oscillatorA oscillatorB
          (adjointTrajectory oscillatorA p₀ t)
          (stateTrajectory oscillatorA oscillatorB x₀ u t) v ≤
        normalHamiltonian oscillatorA oscillatorB
          (adjointTrajectory oscillatorA p₀ t)
          (stateTrajectory oscillatorA oscillatorB x₀ u t) (u t))
    (hae_crit : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      t ∉ ({t : ℝ | ∃ m : ℤ, t = φ' + (m : ℝ) * Real.pi - δ / 2 ∨
        t = φ' + (m : ℝ) * Real.pi + δ / 2} : Set ℝ)) :
    let α₀ := φ' - δ / 2
    let ε := (-1 : ℝ) ^ m₀
    0 ≤ α₀ ∧ α₀ ≤ Real.pi - δ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (u t).ofLp 0 =
          let _ := Classical.propDecidable
          if t < α₀ then 0
          else if ∃ k : ℕ, t ∈ Ico (α₀ + 2 * (k : ℝ) * Real.pi)
            (α₀ + 2 * (k : ℝ) * Real.pi + δ) then ε
          else if ∃ k : ℕ, t ∈ Ico (α₀ + (2 * (k : ℝ) + 1) * Real.pi)
            (α₀ + (2 * (k : ℝ) + 1) * Real.pi + δ) then -ε
          else 0 := by
  classical
  intro α₀ ε
  have hε_mem : ε = -1 ∨ ε = 1 := by
    rcases Int.even_or_odd m₀ with ⟨r, hm⟩ | ⟨r, hm⟩
    · right; dsimp [ε]; exact Even.neg_one_zpow ⟨r, hm⟩
    · left; dsimp [ε]; exact Odd.neg_one_zpow ⟨r, hm⟩
  have hcos_gt : ∀ s : ℝ, -δ / 2 < s → s < δ / 2 → 1 < R * Real.cos s := by
    intro s hs1 hs2
    have hlt : Real.cos (δ / 2) < Real.cos |s| :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg s) (by linarith)
        (abs_lt.mpr ⟨by linarith, hs2⟩)
    rw [Real.cos_abs, hcos_δ] at hlt; exact (div_lt_iff₀' hR).mp hlt
  have hcos_abs : ∀ s : ℝ, δ / 2 < s → s < Real.pi - δ / 2 → |R * Real.cos s| < 1 := by
    intro s hs1 hs2
    rw [abs_mul, abs_of_pos hR]
    have hlt := abs_cos_lt_cos_of_mem_Ioo (by linarith) hs1 hs2
    rw [hcos_δ] at hlt; exact (lt_div_iff₀' hR).mp hlt
  refine ⟨by dsimp [α₀]; linarith, by dsimp [α₀]; linarith, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hmax, hae_crit] with t ht ht_max ht_nc
  have hchar := oscillator_ham_max_char (hu_adm.2 t ht) ht_max
  rw [hf_shift] at hchar
  by_cases ht_lt : t < α₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_lt h]
    have hne_pi : φ' - t ≠ Real.pi - δ / 2 := fun h ↦
      ht_nc ⟨-1, Or.inr (by push_cast; linarith)⟩
    have habs : |R * Real.cos (t - φ')| < 1 := by
      rw [← Real.cos_neg, neg_sub]
      exact hcos_abs (φ' - t) (by dsimp [α₀] at ht_lt; linarith)
        (lt_of_le_of_ne (by linarith [ht.1]) hne_pi)
    have habs_f : |(-1 : ℝ) ^ m₀ * (R * Real.cos (t - φ'))| < 1 := by
      rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]; exact habs
    exact hchar.2.2.1 habs_f
  · push Not at ht_lt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht_lt)]
    obtain ⟨k, hk_lo, hk_hi⟩ := exists_periodic_floor ht_lt
    have h_ne1 : t ≠ α₀ + (k : ℝ) * Real.pi := fun h ↦
      ht_nc ⟨(k : ℤ), Or.inl (by dsimp [α₀] at h; push_cast; linarith)⟩
    have h_ne2 : t ≠ α₀ + (k : ℝ) * Real.pi + δ := fun h ↦
      ht_nc ⟨(k : ℤ), Or.inr (by dsimp [α₀] at h; push_cast; linarith)⟩
    have hcos_shift : Real.cos (t - φ') = (-1 : ℝ) ^ k * Real.cos (t - φ' - (k : ℝ) * Real.pi) := by
      have heq : t - φ' = (t - φ' - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi := by ring
      exact (congrArg Real.cos heq).trans (Real.cos_add_nat_mul_pi _ _)
    by_cases ht_in : t < α₀ + (k : ℝ) * Real.pi + δ
    · have hs1 : -δ / 2 < t - φ' - (k : ℝ) * Real.pi := by
        have := lt_of_le_of_ne hk_lo h_ne1.symm; dsimp [α₀] at this; linarith
      have hgt := hcos_gt (t - φ' - (k : ℝ) * Real.pi) hs1 (by dsimp [α₀] at ht_in; linarith)
      have hcos_k : R * Real.cos (t - φ') =
          (-1 : ℝ) ^ k * (R * Real.cos (t - φ' - (k : ℝ) * Real.pi)) := by
        rw [hcos_shift]; ring
      obtain ⟨j, hk_eq⟩ | ⟨j, hk_eq⟩ := Nat.even_or_odd k
      · have hex : ∃ j' : ℕ, t ∈ Ico (α₀ + 2 * (j' : ℝ) * Real.pi)
            (α₀ + 2 * (j' : ℝ) * Real.pi + δ) :=
          ⟨j, ⟨by rw [hk_eq] at hk_lo; push_cast at hk_lo; linarith,
            by rw [hk_eq] at ht_in; push_cast at ht_in; linarith⟩⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hex h]
        have hpow : (-1 : ℝ) ^ k = 1 := by rw [hk_eq, ← two_mul, pow_mul]; norm_num
        rw [hcos_k, hpow, one_mul, show (-1 : ℝ) ^ m₀ = ε from rfl] at hchar
        rcases hε_mem with hε | hε
        · rw [hε]; exact hchar.2.1 (by rw [hε]; linarith)
        · rw [hε]; exact hchar.1 (by rw [hε]; linarith)
      · have hnot_even : ¬ ∃ j' : ℕ, t ∈ Ico (α₀ + 2 * (j' : ℝ) * Real.pi)
            (α₀ + 2 * (j' : ℝ) * Real.pi + δ) := by
          rintro ⟨j', hj'⟩
          have h := not_mem_periodic_Ico hδ_lt.le (m := 2 * j') (n := k) (by omega) hk_lo hk_hi
          push_cast at h; exact h hj'
        have hex_odd : ∃ j' : ℕ, t ∈ Ico (α₀ + (2 * (j' : ℝ) + 1) * Real.pi)
            (α₀ + (2 * (j' : ℝ) + 1) * Real.pi + δ) :=
          ⟨j, ⟨by rw [hk_eq] at hk_lo; push_cast at hk_lo; linarith,
            by rw [hk_eq] at ht_in; push_cast at ht_in; linarith⟩⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_even,
          ite_eq_left_iff.mpr fun h ↦ absurd hex_odd h]
        have hpow : (-1 : ℝ) ^ k = -1 := by rw [hk_eq, pow_add, pow_mul]; norm_num
        rw [hcos_k, hpow, show (-1 : ℝ) ^ m₀ = ε from rfl] at hchar
        rcases hε_mem with hε | hε
        · rw [hε, neg_neg]; exact hchar.1 (by rw [hε]; linarith)
        · rw [hε]; exact hchar.2.1 (by rw [hε]; linarith)
    · push Not at ht_in
      have ht_gt : α₀ + (k : ℝ) * Real.pi + δ < t := lt_of_le_of_ne ht_in h_ne2.symm
      have habs := hcos_abs (t - φ' - (k : ℝ) * Real.pi)
        (by dsimp [α₀] at ht_gt; linarith) (by dsimp [α₀] at hk_hi; linarith)
      have hnot_even : ¬ ∃ j' : ℕ, t ∈ Ico (α₀ + 2 * (j' : ℝ) * Real.pi)
          (α₀ + 2 * (j' : ℝ) * Real.pi + δ) := by
        rintro ⟨j', hj'⟩
        by_cases hj_eq : 2 * j' = k
        · have hj_cast : 2 * (j' : ℝ) = (k : ℝ) := by exact_mod_cast hj_eq
          rw [hj_cast] at hj'; linarith [hj'.2, ht_in]
        · have h := not_mem_periodic_Ico hδ_lt.le (m := 2 * j') (n := k) hj_eq hk_lo hk_hi
          push_cast at h; exact h hj'
      have hnot_odd : ¬ ∃ j' : ℕ, t ∈ Ico (α₀ + (2 * (j' : ℝ) + 1) * Real.pi)
          (α₀ + (2 * (j' : ℝ) + 1) * Real.pi + δ) := by
        rintro ⟨j', hj'⟩
        by_cases hj_eq : 2 * j' + 1 = k
        · have hj_cast : 2 * (j' : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hj_eq
          rw [hj_cast] at hj'; linarith [hj'.2, ht_in]
        · have h := not_mem_periodic_Ico hδ_lt.le (m := 2 * j' + 1) (n := k) hj_eq hk_lo hk_hi
          push_cast at h; exact h hj'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_even,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_odd]
      have hcos_k : |(-1 : ℝ) ^ m₀ * (R * Real.cos (t - φ'))| =
          |R * Real.cos (t - φ' - (k : ℝ) * Real.pi)| := by
        rw [hcos_shift]
        simp only [abs_mul, abs_zpow, abs_pow, abs_neg, abs_one, one_zpow, one_pow, one_mul]
      rw [hcos_k] at hchar; exact hchar.2.2.1 habs

private lemma oscillator_periodic_case_on_first
    {T R δ φ' : ℝ} {x₀ p₀ : EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hR : 0 < R) (hδ_pos : 0 < δ) (hδ_lt : δ < Real.pi)
    (hcos_δ : Real.cos (δ / 2) = 1 / R)
    (hφ'_mid : Real.pi - δ / 2 < φ') (hφ'_hi : φ' < Real.pi + δ / 2)
    (m₀ : ℤ)
    (hf_shift : ∀ t : ℝ,
      (adjointTrajectory oscillatorA p₀ t).ofLp 1 = (-1 : ℝ) ^ m₀ * (R * Real.cos (t - φ')))
    (hu_adm : IsAdmissibleControl T u)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ≤ 1 →
        normalHamiltonian oscillatorA oscillatorB
          (adjointTrajectory oscillatorA p₀ t)
          (stateTrajectory oscillatorA oscillatorB x₀ u t) v ≤
        normalHamiltonian oscillatorA oscillatorB
          (adjointTrajectory oscillatorA p₀ t)
          (stateTrajectory oscillatorA oscillatorB x₀ u t) (u t))
    (hae_crit : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      t ∉ ({t : ℝ | ∃ m : ℤ, t = φ' + (m : ℝ) * Real.pi - δ / 2 ∨
        t = φ' + (m : ℝ) * Real.pi + δ / 2} : Set ℝ)) :
    let α₀ := φ' + δ / 2 - Real.pi
    let ε := (-1 : ℝ) ^ (m₀ + 1)
    0 ≤ α₀ ∧ α₀ ≤ δ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (u t).ofLp 0 =
          let _ := Classical.propDecidable
          if t < α₀ then ε
          else if ∃ k : ℕ, t ∈ Ico (α₀ + 2 * ((k : ℝ) + 1) * Real.pi - δ)
            (α₀ + 2 * ((k : ℝ) + 1) * Real.pi) then ε
          else if ∃ k : ℕ, t ∈ Ico (α₀ + (2 * (k : ℝ) + 1) * Real.pi - δ)
            (α₀ + (2 * (k : ℝ) + 1) * Real.pi) then -ε
          else 0 := by
  classical
  intro α₀ ε
  have hε_mem : ε = -1 ∨ ε = 1 := by
    rcases Int.even_or_odd (m₀ + 1) with ⟨r, hm⟩ | ⟨r, hm⟩
    · right; dsimp [ε]; exact Even.neg_one_zpow ⟨r, hm⟩
    · left; dsimp [ε]; exact Odd.neg_one_zpow ⟨r, hm⟩
  have hcos_gt : ∀ s : ℝ, -δ / 2 < s → s < δ / 2 → 1 < R * Real.cos s := by
    intro s hs1 hs2
    have hlt : Real.cos (δ / 2) < Real.cos |s| :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg s) (by linarith)
        (abs_lt.mpr ⟨by linarith, hs2⟩)
    rw [Real.cos_abs, hcos_δ] at hlt; exact (div_lt_iff₀' hR).mp hlt
  have hcos_abs : ∀ s : ℝ, δ / 2 < s → s < Real.pi - δ / 2 → |R * Real.cos s| < 1 := by
    intro s hs1 hs2
    rw [abs_mul, abs_of_pos hR]
    have hlt := abs_cos_lt_cos_of_mem_Ioo (by linarith) hs1 hs2
    rw [hcos_δ] at hlt; exact (lt_div_iff₀' hR).mp hlt
  refine ⟨by dsimp [α₀]; linarith, by dsimp [α₀]; linarith, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hmax, hae_crit] with t ht ht_max ht_nc
  have hchar := oscillator_ham_max_char (hu_adm.2 t ht) ht_max
  rw [hf_shift] at hchar
  by_cases ht_lt : t < α₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_lt h]
    have hgt := hcos_gt (t - φ' + Real.pi) (by linarith [ht.1]) (by dsimp [α₀] at ht_lt; linarith)
    have hcos_sub : Real.cos (t - φ') = -Real.cos (t - φ' + Real.pi) := by
      have heq : t - φ' = (t - φ' + Real.pi) - Real.pi := by ring
      exact (congrArg Real.cos heq).trans (Real.cos_sub_pi _)
    have hcos_pi : (-1 : ℝ) ^ m₀ * (R * Real.cos (t - φ')) =
        ε * (R * Real.cos (t - φ' + Real.pi)) := by
      rw [hcos_sub]; dsimp [ε]; rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      simp only [mul_neg, neg_mul, mul_one]
    rw [hcos_pi] at hchar
    rcases hε_mem with hε | hε
    · rw [hε]; exact hchar.2.1 (by rw [hε]; linarith)
    · rw [hε]; exact hchar.1 (by rw [hε]; linarith)
  · push Not at ht_lt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht_lt)]
    obtain ⟨k, hk_lo, hk_hi⟩ := exists_periodic_floor ht_lt
    have hk1_lo : α₀ + (((k + 1 : ℕ) : ℝ) - 1) * Real.pi ≤ t := by push_cast; linarith
    have hk1_hi : t < α₀ + ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; linarith
    have h_ne1 : t ≠ α₀ + (k : ℝ) * Real.pi := by
      intro h; refine ht_nc ⟨(k : ℤ) - 1, Or.inr ?_⟩
      dsimp [α₀] at h; rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]; linarith
    have h_ne2 : t ≠ α₀ + ((k : ℝ) + 1) * Real.pi - δ := by
      intro h; refine ht_nc ⟨(k : ℤ), Or.inl ?_⟩
      dsimp [α₀] at h; rw [Int.cast_natCast]; linarith
    by_cases ht_off : t < α₀ + ((k : ℝ) + 1) * Real.pi - δ
    · have hs1 : δ / 2 < t - φ' - ((k : ℝ) - 1) * Real.pi := by
        have := lt_of_le_of_ne hk_lo h_ne1.symm; dsimp [α₀] at this; linarith
      have habs := hcos_abs (t - φ' - ((k : ℝ) - 1) * Real.pi) hs1
        (by dsimp [α₀] at ht_off; linarith)
      have hnot_even : ¬ ∃ j' : ℕ, t ∈ Ico (α₀ + 2 * ((j' : ℝ) + 1) * Real.pi - δ)
          (α₀ + 2 * ((j' : ℝ) + 1) * Real.pi) := by
        rintro ⟨j', hj'⟩
        by_cases hj_eq : 2 * (j' + 1) = k + 1
        · have hj_cast : 2 * ((j' : ℝ) + 1) = (k : ℝ) + 1 := by exact_mod_cast hj_eq
          rw [hj_cast] at hj'; linarith [hj'.1, ht_off]
        · have h := not_mem_periodic_Ico_sub hδ_lt.le (m := 2 * (j' + 1)) (n := k + 1)
            hj_eq hk1_lo hk1_hi
          push_cast at h; exact h hj'
      have hnot_odd : ¬ ∃ j' : ℕ, t ∈ Ico (α₀ + (2 * (j' : ℝ) + 1) * Real.pi - δ)
          (α₀ + (2 * (j' : ℝ) + 1) * Real.pi) := by
        rintro ⟨j', hj'⟩
        by_cases hj_eq : 2 * j' + 1 = k + 1
        · have hj_cast : 2 * (j' : ℝ) + 1 = (k : ℝ) + 1 := by exact_mod_cast hj_eq
          rw [hj_cast] at hj'; linarith [hj'.1, ht_off]
        · have h := not_mem_periodic_Ico_sub hδ_lt.le (m := 2 * j' + 1) (n := k + 1)
            hj_eq hk1_lo hk1_hi
          push_cast at h; exact h hj'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_even,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_odd]
      have hcos_shift1 : Real.cos (t - φ') =
          (-1 : ℝ) ^ ((k : ℤ) - 1) * Real.cos (t - φ' - ((k : ℝ) - 1) * Real.pi) := by
        have heq : t - φ' = (t - φ' - ((k : ℝ) - 1) * Real.pi) + ((k : ℤ) - 1 : ℤ) * Real.pi := by
          push_cast; ring
        exact (congrArg Real.cos heq).trans (Real.cos_add_int_mul_pi _ _)
      have hcos_k : |(-1 : ℝ) ^ m₀ * (R * Real.cos (t - φ'))| =
          |R * Real.cos (t - φ' - ((k : ℝ) - 1) * Real.pi)| := by
        rw [hcos_shift1]
        simp only [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rw [hcos_k] at hchar; exact hchar.2.2.1 habs
    · push Not at ht_off
      have ht_gt : α₀ + ((k : ℝ) + 1) * Real.pi - δ < t := lt_of_le_of_ne ht_off h_ne2.symm
      have hgt := hcos_gt (t - φ' - (k : ℝ) * Real.pi)
        (by dsimp [α₀] at ht_gt; linarith) (by dsimp [α₀] at hk_hi; linarith)
      have hcos_shift : Real.cos (t - φ') =
          (-1 : ℝ) ^ k * Real.cos (t - φ' - (k : ℝ) * Real.pi) := by
        have heq : t - φ' = (t - φ' - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi := by ring
        exact (congrArg Real.cos heq).trans (Real.cos_add_nat_mul_pi _ _)
      have hcos_k : (-1 : ℝ) ^ m₀ * (R * Real.cos (t - φ')) =
          (-1 : ℝ) ^ (k + 1) * ε * (R * Real.cos (t - φ' - (k : ℝ) * Real.pi)) := by
        rw [hcos_shift]; dsimp [ε]
        rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), pow_add, pow_one]
        simp only [mul_neg, neg_mul, mul_one]; ring
      obtain ⟨j, hk_eq⟩ | ⟨j, hk_eq⟩ := Nat.even_or_odd k
      · have hnot_even : ¬ ∃ j' : ℕ, t ∈ Ico (α₀ + 2 * ((j' : ℝ) + 1) * Real.pi - δ)
            (α₀ + 2 * ((j' : ℝ) + 1) * Real.pi) := by
          rintro ⟨j', hj'⟩
          have h := not_mem_periodic_Ico_sub hδ_lt.le (m := 2 * (j' + 1)) (n := k + 1)
            (by omega) hk1_lo hk1_hi
          push_cast at h; exact h hj'
        have hex_odd : ∃ j' : ℕ, t ∈ Ico (α₀ + (2 * (j' : ℝ) + 1) * Real.pi - δ)
            (α₀ + (2 * (j' : ℝ) + 1) * Real.pi) :=
          ⟨j, ⟨by rw [hk_eq] at ht_off; push_cast at ht_off; linarith,
            by rw [hk_eq] at hk_hi; push_cast at hk_hi; linarith⟩⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_even,
          ite_eq_left_iff.mpr fun h ↦ absurd hex_odd h]
        have hpow : (-1 : ℝ) ^ (k + 1) = -1 := by
          rw [hk_eq, pow_add, ← two_mul, pow_mul]; norm_num
        rw [hcos_k, hpow] at hchar
        rcases hε_mem with hε | hε
        · rw [hε, neg_neg]; exact hchar.1 (by rw [hε]; linarith)
        · rw [hε]; exact hchar.2.1 (by rw [hε]; linarith)
      · have hex_even : ∃ j' : ℕ, t ∈ Ico (α₀ + 2 * ((j' : ℝ) + 1) * Real.pi - δ)
            (α₀ + 2 * ((j' : ℝ) + 1) * Real.pi) :=
          ⟨j, ⟨by rw [hk_eq] at ht_off; push_cast at ht_off; linarith,
            by rw [hk_eq] at hk_hi; push_cast at hk_hi; linarith⟩⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hex_even h]
        have hpow : (-1 : ℝ) ^ (k + 1) = 1 := by
          have : k + 1 = 2 * (j + 1) := by omega
          rw [this, pow_mul]; norm_num
        rw [hcos_k, hpow, one_mul] at hchar
        rcases hε_mem with hε | hε
        · rw [hε]; exact hchar.2.1 (by rw [hε]; linarith)
        · rw [hε]; exact hchar.1 (by rw [hε]; linarith)

private theorem oscillator_isControllable : Matrix.IsControllable oscillatorA oscillatorB := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro x _
  have hx : x = (oscillatorA ^ 0 * oscillatorB) *ᵥ (fun _ : Fin 1 ↦ x 1) +
      (oscillatorA ^ 1 * oscillatorB) *ᵥ (fun _ : Fin 1 ↦ x 0) := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hx]
  exact Submodule.add_mem _
    (Matrix.pow_mul_mulVec_mem_reachableSubmodule oscillatorA oscillatorB 0 _)
    (Matrix.pow_mul_mulVec_mem_reachableSubmodule oscillatorA oscillatorB 1 _)

private theorem oscillator_hasNonUnitAdjoint : HasNonUnitAdjoint oscillatorA oscillatorB := by
  rw [hasNonUnitAdjoint_iff_det_ne_zero_fin_one oscillator_isControllable, Matrix.det_fin_two]
  simp

private theorem oscillator_not_isAbnormalExtremal_of_mem_interior
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hx₀ : x₀ ∈ interior (attainableSet oscillatorA oscillatorB T)) :
    ¬ IsAbnormalExtremal oscillatorA oscillatorB T x₀ u := by
  rintro ⟨hu_adm, hxu, p₀, hp₀, hmax⟩
  have hle_att : ∀ y ∈ attainableSet oscillatorA oscillatorB T,
      inner ℝ p₀ x₀ ≤ inner ℝ p₀ y := by
    intro y ⟨v, hv_adm, hyv⟩
    have hae : (fun t ↦ inner ℝ (matCLM oscillatorBᵀ (adjointTrajectory oscillatorA p₀ t))
        (v t)) ≤ᵐ[volume.restrict (Icc 0 T)]
        fun t ↦ inner ℝ (matCLM oscillatorBᵀ (adjointTrajectory oscillatorA p₀ t)) (u t) := by
      filter_upwards [hmax, ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hv_adm.2 t ht]
        with t ht_max hvt
      have h1 := ht_max (v t) hvt
      rw [abnormalHamiltonian_def, abnormalHamiltonian_def,
        inner_add_right, inner_add_right] at h1
      have hid (w : EuclideanSpace ℝ (Fin 1)) :
          inner ℝ (adjointTrajectory oscillatorA p₀ t) (matCLM oscillatorB w) =
            inner ℝ (matCLM oscillatorBᵀ (adjointTrajectory oscillatorA p₀ t)) w := by
        simp [matCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec]
      rw [hid, hid] at h1
      linarith
    have hint := intervalIntegral.integral_mono_ae_restrict hT.le
      (intervalIntegrable_inner_adjoint_mul_control oscillatorA oscillatorB p₀ hT.le hv_adm)
      (intervalIntegrable_inner_adjoint_mul_control oscillatorA oscillatorB p₀ hT.le hu_adm) hae
    rw [integral_inner_adjoint_mul_control oscillatorA oscillatorB p₀ hT.le hv_adm,
      integral_inner_adjoint_mul_control oscillatorA oscillatorB p₀ hT.le hu_adm,
      ← neg_neg (∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • oscillatorA) * oscillatorB) (v t)),
      ← neg_neg (∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • oscillatorA) * oscillatorB) (u t)),
      ← (stateTrajectory_eq_zero_iff oscillatorA oscillatorB y v T).mp hyv,
      ← (stateTrajectory_eq_zero_iff oscillatorA oscillatorB x₀ u T).mp hxu,
      inner_neg_right, inner_neg_right] at hint
    linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hp₀_pos : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀
  let y : EuclideanSpace ℝ (Fin 2) := x₀ - (r / (2 * ‖p₀‖)) • p₀
  have hy_ball : y ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, show y - x₀ = -((r / (2 * ‖p₀‖)) • p₀) by simp [y],
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
      show r / (2 * ‖p₀‖) * ‖p₀‖ = r / 2 by field_simp [hp₀_pos.ne']]
    linarith
  have hy_le := hle_att y (interior_subset (hr_sub hy_ball))
  have hinner_y : inner ℝ p₀ y = inner ℝ p₀ x₀ - (r / (2 * ‖p₀‖)) * ‖p₀‖ ^ 2 := by
    simp only [y, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hdrop : 0 < (r / (2 * ‖p₀‖)) * ‖p₀‖ ^ 2 := by positivity
  linarith

private lemma oscillator_abn_max_char {p x : EuclideanSpace ℝ (Fin 2)}
    {w : EuclideanSpace ℝ (Fin 1)} (hw : ‖w‖ ≤ 1)
    (hmax : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ≤ 1 →
      abnormalHamiltonian oscillatorA oscillatorB p x v ≤
        abnormalHamiltonian oscillatorA oscillatorB p x w) :
    (0 < p.ofLp 1 → w.ofLp 0 = 1) ∧
      (p.ofLp 1 < 0 → w.ofLp 0 = -1) := by
  have hlin : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ≤ 1 →
      p.ofLp 1 * v.ofLp 0 ≤ p.ofLp 1 * w.ofLp 0 := by
    intro v hv
    have h := hmax v hv
    simp only [abnormalHamiltonian_def, inner_add_right, matCLM_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, oscillatorA, oscillatorB, Matrix.mulVec, Matrix.of_apply, zero_ne_one,
      one_ne_zero, and_false, and_true, ↓reduceIte, zero_mul, one_mul] at h
    linarith
  have hw_bounds := abs_le.mp (by simpa [norm_euclid1] using hw)
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · have h1 := hlin (euclid1 1) (by simp)
    simp only [euclid1_apply, mul_one] at h1
    by_contra hne
    nlinarith [lt_of_le_of_ne hw_bounds.2 hne]
  · have h1 := hlin (euclid1 (-1)) (by simp)
    simp only [euclid1_apply, mul_neg, mul_one] at h1
    by_contra hne
    nlinarith [lt_of_le_of_ne hw_bounds.1 (Ne.symm hne)]

private theorem oscillator_periodic_abnormal
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (habn : IsAbnormalExtremal oscillatorA oscillatorB T x₀ u) :
    ∃ (ε α₀ δ : ℝ),
      ε ∈ ({-1, 1} : Set ℝ) ∧
      0 ≤ α₀ ∧ α₀ < Real.pi ∧
      0 ≤ δ ∧ δ ≤ Real.pi ∧
      (α₀ ≤ δ ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          (u t).ofLp 0 =
            let _ := Classical.propDecidable
            if t < α₀ then ε
            else if ∃ k : ℕ, t ∈ Ico (α₀ + 2 * ((k : ℝ) + 1) * Real.pi - δ)
              (α₀ + 2 * ((k : ℝ) + 1) * Real.pi) then ε
            else if ∃ k : ℕ, t ∈ Ico (α₀ + (2 * (k : ℝ) + 1) * Real.pi - δ)
              (α₀ + (2 * (k : ℝ) + 1) * Real.pi) then -ε
            else 0) := by
  classical
  obtain ⟨hu_adm, _, p₀, hp₀, hmax⟩ := habn
  let R : ℝ := ‖p₀‖
  have hR : 0 < R := norm_pos_iff.mpr hp₀
  let z : ℂ := ⟨p₀.ofLp 1, -p₀.ofLp 0⟩
  have hz_norm : ‖z‖ = R := by
    have hsq : ‖z‖ ^ 2 = R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, euclid2_norm_sq]; dsimp [z]; ring
    nlinarith [norm_nonneg z]
  have hz : z ≠ 0 := norm_pos_iff.mp (hz_norm.symm ▸ hR)
  let φ : ℝ := z.arg
  have hcos_φ : Real.cos φ = p₀.ofLp 1 / R := by rw [← hz_norm]; exact Complex.cos_arg hz
  have hsin_φ : Real.sin φ = -p₀.ofLp 0 / R := by rw [← hz_norm]; exact Complex.sin_arg z
  have hf_eq : ∀ t : ℝ, (adjointTrajectory oscillatorA p₀ t).ofLp 1 = R * Real.cos (t - φ) := by
    intro t; rw [oscillator_adjointTrajectory_coord1, Real.cos_sub, hcos_φ, hsin_φ]
    field_simp [hR.ne']; ring
  let m₀ : ℤ := -⌊(φ - Real.pi / 2) / Real.pi⌋
  let φ' : ℝ := φ + (m₀ : ℝ) * Real.pi
  have hφ'_lo : Real.pi / 2 ≤ φ' := by
    have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((φ - Real.pi / 2) / Real.pi))
    dsimp [φ', m₀]; push_cast; linarith
  have hφ'_hi : φ' < 3 * Real.pi / 2 := by
    have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((φ - Real.pi / 2) / Real.pi))
    dsimp [φ', m₀]; push_cast; linarith
  have hf_shift : ∀ t : ℝ,
      (adjointTrajectory oscillatorA p₀ t).ofLp 1 = (-1 : ℝ) ^ m₀ * (R * Real.cos (t - φ')) := by
    intro t; rw [hf_eq, show t - φ = (t - φ') + (m₀ : ℝ) * Real.pi by dsimp [φ']; ring,
      Real.cos_add_int_mul_pi]; ring
  let α₀ : ℝ := φ' - Real.pi / 2
  let ε : ℝ := (-1 : ℝ) ^ (m₀ + 1)
  have hε_mem : ε = -1 ∨ ε = 1 := by
    rcases Int.even_or_odd (m₀ + 1) with ⟨r, hm⟩ | ⟨r, hm⟩
    · right; dsimp [ε]; exact Even.neg_one_zpow ⟨r, hm⟩
    · left; dsimp [ε]; exact Odd.neg_one_zpow ⟨r, hm⟩
  have hε_set : ε ∈ ({-1, 1} : Set ℝ) := by rcases hε_mem with h | h <;> simp [h]
  let crit : Set ℝ := {t : ℝ | ∃ m : ℤ, t = α₀ + (m : ℝ) * Real.pi}
  have hcrit_count : crit.Countable := by
    have : crit = range fun m : ℤ ↦ α₀ + (m : ℝ) * Real.pi := by ext t; simp [crit, eq_comm]
    rw [this]; exact countable_range _
  have hae_crit : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∉ crit := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hcrit_count.measure_zero volume))
      bot_le
  refine ⟨ε, α₀, Real.pi, hε_set, by dsimp [α₀]; linarith, by dsimp [α₀]; linarith,
    Real.pi_pos.le, le_rfl, by dsimp [α₀]; linarith, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hmax, hae_crit] with t ht ht_max ht_nc
  have hchar := oscillator_abn_max_char (hu_adm.2 t ht) ht_max
  rw [hf_shift] at hchar
  by_cases ht_lt : t < α₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_lt h]
    have hcos_pos : 0 < Real.cos (t - φ' + Real.pi) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by dsimp [α₀] at *; linarith [ht.1], by dsimp [α₀] at *; linarith⟩
    have hcos_sub : Real.cos (t - φ') = -Real.cos (t - φ' + Real.pi) := by
      have heq : t - φ' = (t - φ' + Real.pi) - Real.pi := by ring
      exact (congrArg Real.cos heq).trans (Real.cos_sub_pi _)
    have hcos_pi : (-1 : ℝ) ^ m₀ * (R * Real.cos (t - φ')) =
        ε * (R * Real.cos (t - φ' + Real.pi)) := by
      rw [hcos_sub]; dsimp [ε]; rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      simp only [mul_neg, neg_mul, mul_one]
    rw [hcos_pi] at hchar
    have hpos_val : 0 < R * Real.cos (t - φ' + Real.pi) := mul_pos hR hcos_pos
    rcases hε_mem with hε | hε
    · rw [hε]; exact hchar.2 (by rw [hε]; linarith)
    · rw [hε]; exact hchar.1 (by rw [hε]; linarith)
  · push Not at ht_lt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht_lt)]
    obtain ⟨k, hk_lo, hk_hi⟩ := exists_periodic_floor ht_lt
    have hk1_lo : α₀ + (((k + 1 : ℕ) : ℝ) - 1) * Real.pi ≤ t := by push_cast; linarith
    have hk1_hi : t < α₀ + ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; linarith
    have h_ne1 : t ≠ α₀ + (k : ℝ) * Real.pi := fun h ↦ ht_nc ⟨(k : ℤ), by push_cast; exact h⟩
    have ht_gt : α₀ + (k : ℝ) * Real.pi < t := lt_of_le_of_ne hk_lo h_ne1.symm
    have hcos_pos : 0 < Real.cos (t - φ' - (k : ℝ) * Real.pi) :=
      Real.cos_pos_of_mem_Ioo ⟨by dsimp [α₀] at ht_gt; linarith,
        by dsimp [α₀] at hk_hi; linarith⟩
    have hcos_shift : Real.cos (t - φ') =
        (-1 : ℝ) ^ k * Real.cos (t - φ' - (k : ℝ) * Real.pi) := by
      have heq : t - φ' = (t - φ' - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi := by ring
      exact (congrArg Real.cos heq).trans (Real.cos_add_nat_mul_pi _ _)
    have hcos_k : (-1 : ℝ) ^ m₀ * (R * Real.cos (t - φ')) =
        (-1 : ℝ) ^ (k + 1) * ε * (R * Real.cos (t - φ' - (k : ℝ) * Real.pi)) := by
      rw [hcos_shift]; dsimp [ε]
      rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), pow_add, pow_one]
      simp only [mul_neg, neg_mul, mul_one]; ring
    have hpos_val : 0 < R * Real.cos (t - φ' - (k : ℝ) * Real.pi) := mul_pos hR hcos_pos
    obtain ⟨j, hk_eq⟩ | ⟨j, hk_eq⟩ := Nat.even_or_odd k
    · have hnot_even : ¬ ∃ j' : ℕ, t ∈ Ico (α₀ + 2 * ((j' : ℝ) + 1) * Real.pi - Real.pi)
          (α₀ + 2 * ((j' : ℝ) + 1) * Real.pi) := by
        rintro ⟨j', hj'⟩
        have h := not_mem_periodic_Ico_sub le_rfl (m := 2 * (j' + 1)) (n := k + 1)
          (by omega) hk1_lo hk1_hi
        push_cast at h; exact h hj'
      have hex_odd : ∃ j' : ℕ, t ∈ Ico (α₀ + (2 * (j' : ℝ) + 1) * Real.pi - Real.pi)
          (α₀ + (2 * (j' : ℝ) + 1) * Real.pi) :=
        ⟨j, ⟨by rw [hk_eq] at hk_lo; push_cast at hk_lo; linarith,
          by rw [hk_eq] at hk_hi; push_cast at hk_hi; linarith⟩⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_even,
        ite_eq_left_iff.mpr fun h ↦ absurd hex_odd h]
      have hpow : (-1 : ℝ) ^ (k + 1) = -1 := by
        rw [hk_eq, pow_add, ← two_mul, pow_mul]; norm_num
      rw [hcos_k, hpow] at hchar
      rcases hε_mem with hε | hε
      · rw [hε, neg_neg]; exact hchar.1 (by rw [hε]; linarith)
      · rw [hε]; exact hchar.2 (by rw [hε]; linarith)
    · have hex_even : ∃ j' : ℕ, t ∈ Ico (α₀ + 2 * ((j' : ℝ) + 1) * Real.pi - Real.pi)
          (α₀ + 2 * ((j' : ℝ) + 1) * Real.pi) :=
        ⟨j, ⟨by rw [hk_eq] at hk_lo; push_cast at hk_lo; linarith,
          by rw [hk_eq] at hk_hi; push_cast at hk_hi; linarith⟩⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hex_even h]
      have hpow : (-1 : ℝ) ^ (k + 1) = 1 := by
        have : k + 1 = 2 * (j + 1) := by omega
        rw [this, pow_mul]; norm_num
      rw [hcos_k, hpow, one_mul] at hchar
      rcases hε_mem with hε | hε
      · rw [hε]; exact hchar.2 (by rw [hε]; linarith)
      · rw [hε]; exact hchar.1 (by rw [hε]; linarith)

/-- **Periodic bang-off-bang structure of normal extremals for the harmonic oscillator**
(`L1.tex:574-602`): any normal extremal control on `[0, T]` takes one of the two periodic
templates with first switching time $\alpha_0 \in [0, \pi)$ and active pulse duration
$\delta \in [0, \pi)$. -/
theorem oscillator_normalExtremal_periodic_structure
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hnorm : IsNormalExtremal oscillatorA oscillatorB T x₀ u) :
    ∃ (ε α₀ δ : ℝ),
      ε ∈ ({-1, 1} : Set ℝ) ∧
      0 ≤ α₀ ∧ α₀ < Real.pi ∧
      0 ≤ δ ∧ δ < Real.pi ∧
      ((α₀ ≤ Real.pi - δ ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          (u t).ofLp 0 =
            let _ := Classical.propDecidable
            if t < α₀ then 0
            else if ∃ k : ℕ, t ∈ Ico (α₀ + 2 * (k : ℝ) * Real.pi)
              (α₀ + 2 * (k : ℝ) * Real.pi + δ) then ε
            else if ∃ k : ℕ, t ∈ Ico (α₀ + (2 * (k : ℝ) + 1) * Real.pi)
              (α₀ + (2 * (k : ℝ) + 1) * Real.pi + δ) then -ε
            else 0) ∨
       (α₀ ≤ δ ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          (u t).ofLp 0 =
            let _ := Classical.propDecidable
            if t < α₀ then ε
            else if ∃ k : ℕ, t ∈ Ico (α₀ + 2 * ((k : ℝ) + 1) * Real.pi - δ)
              (α₀ + 2 * ((k : ℝ) + 1) * Real.pi) then ε
            else if ∃ k : ℕ, t ∈ Ico (α₀ + (2 * (k : ℝ) + 1) * Real.pi - δ)
              (α₀ + (2 * (k : ℝ) + 1) * Real.pi) then -ε
            else 0)) := by
  classical
  obtain ⟨hu_adm, _, p₀, hmax⟩ := hnorm
  by_cases hp₀ : p₀ = 0
  · refine ⟨1, 0, 0, by simp, le_rfl, Real.pi_pos, le_rfl, Real.pi_pos,
      Or.inl ⟨by linarith [Real.pi_pos], ?_⟩⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hmax] with t ht ht_max
    have h_if : (if t < 0 then (0 : ℝ)
        else if ∃ k : ℕ, t ∈ Ico (0 + 2 * (k : ℝ) * Real.pi)
          (0 + 2 * (k : ℝ) * Real.pi + 0) then 1
        else if ∃ k : ℕ, t ∈ Ico (0 + (2 * (k : ℝ) + 1) * Real.pi)
          (0 + (2 * (k : ℝ) + 1) * Real.pi + 0) then -1
        else 0) = 0 := by
      simp [not_lt.mpr ht.1, add_zero, mem_empty_iff_false]
    rw [h_if]
    have hchar := oscillator_ham_max_char (hu_adm.2 t ht) ht_max
    have hp0_val : (adjointTrajectory oscillatorA p₀ t).ofLp 1 = 0 := by
      simp [hp₀, adjointTrajectory_def]
    rw [hp0_val, abs_zero] at hchar
    exact hchar.2.2.1 zero_lt_one
  let R : ℝ := ‖p₀‖
  have hR : 0 < R := norm_pos_iff.mpr hp₀
  let z : ℂ := ⟨p₀.ofLp 1, -p₀.ofLp 0⟩
  have hz_norm : ‖z‖ = R := by
    have hsq : ‖z‖ ^ 2 = R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, euclid2_norm_sq]; dsimp [z]; ring
    nlinarith [norm_nonneg z]
  have hz : z ≠ 0 := norm_pos_iff.mp (hz_norm.symm ▸ hR)
  let φ : ℝ := z.arg
  have hcos_φ : Real.cos φ = p₀.ofLp 1 / R := by rw [← hz_norm]; exact Complex.cos_arg hz
  have hsin_φ : Real.sin φ = -p₀.ofLp 0 / R := by rw [← hz_norm]; exact Complex.sin_arg z
  have hf_eq : ∀ t : ℝ, (adjointTrajectory oscillatorA p₀ t).ofLp 1 = R * Real.cos (t - φ) := by
    intro t; rw [oscillator_adjointTrajectory_coord1, Real.cos_sub, hcos_φ, hsin_φ]
    field_simp [hR.ne']; ring
  by_cases hR1 : R ≤ 1
  · refine ⟨1, 0, 0, by simp, le_rfl, Real.pi_pos, le_rfl, Real.pi_pos,
      Or.inl ⟨by linarith [Real.pi_pos], ?_⟩⟩
    have hcount : ({t : ℝ | ∃ m : ℤ, t = φ + (m : ℝ) * Real.pi} : Set ℝ).Countable := by
      have : {t : ℝ | ∃ m : ℤ, t = φ + (m : ℝ) * Real.pi} =
          range fun m : ℤ ↦ φ + (m : ℝ) * Real.pi := by ext t; simp [eq_comm]
      rw [this]; exact countable_range _
    have hae_not : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        t ∉ ({t : ℝ | ∃ m : ℤ, t = φ + (m : ℝ) * Real.pi} : Set ℝ) := by
      rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hcount.measure_zero volume))
        bot_le
    filter_upwards [ae_restrict_mem measurableSet_Icc, hmax, hae_not] with t ht ht_max ht_not
    have h_if : (if t < 0 then (0 : ℝ)
        else if ∃ k : ℕ, t ∈ Ico (0 + 2 * (k : ℝ) * Real.pi)
          (0 + 2 * (k : ℝ) * Real.pi + 0) then 1
        else if ∃ k : ℕ, t ∈ Ico (0 + (2 * (k : ℝ) + 1) * Real.pi)
          (0 + (2 * (k : ℝ) + 1) * Real.pi + 0) then -1
        else 0) = 0 := by
      simp [not_lt.mpr ht.1, add_zero, mem_empty_iff_false]
    rw [h_if]
    have hchar := oscillator_ham_max_char (hu_adm.2 t ht) ht_max
    rw [hf_eq] at hchar
    have habs_le : |R * Real.cos (t - φ)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hR]
      nlinarith [abs_nonneg (Real.cos (t - φ)), Real.abs_cos_le_one (t - φ)]
    by_contra hne0
    have habs_eq := hchar.2.2.2 habs_le hne0
    rw [abs_mul, abs_of_pos hR] at habs_eq
    have hcos_one : |Real.cos (t - φ)| = 1 := by nlinarith [Real.abs_cos_le_one (t - φ)]
    have hsin_zero : Real.sin (t - φ) = 0 := by
      have hsq : Real.cos (t - φ) ^ 2 = 1 := by
        have := sq_abs (Real.cos (t - φ)); rw [hcos_one, one_pow] at this; exact this.symm
      nlinarith [Real.sin_sq_add_cos_sq (t - φ)]
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_zero
    exact ht_not ⟨m, by linarith⟩
  · push Not at hR1
    let θ : ℝ := Real.arccos (1 / R)
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr ((div_lt_one hR).mpr hR1)
    have hθ_lt : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (div_pos zero_lt_one hR)
    let δ : ℝ := 2 * θ
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_lt : δ < Real.pi := by dsimp [δ]; linarith
    have hcos_δ : Real.cos (δ / 2) = 1 / R := by
      rw [show δ / 2 = θ by dsimp [δ]; ring,
        Real.cos_arccos (by linarith [div_nonneg zero_le_one hR.le])
          ((div_le_one hR).mpr hR1.le)]
    let m₀ : ℤ := -⌊(φ - δ / 2) / Real.pi⌋
    let φ' : ℝ := φ + (m₀ : ℝ) * Real.pi
    have hφ'_lo : δ / 2 ≤ φ' := by
      have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((φ - δ / 2) / Real.pi))
      dsimp [φ', m₀]; push_cast; linarith
    have hφ'_hi : φ' < Real.pi + δ / 2 := by
      have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((φ - δ / 2) / Real.pi))
      dsimp [φ', m₀]; push_cast; linarith
    have hf_shift : ∀ t : ℝ,
        (adjointTrajectory oscillatorA p₀ t).ofLp 1 =
          (-1 : ℝ) ^ m₀ * (R * Real.cos (t - φ')) := by
      intro t; rw [hf_eq, show t - φ = (t - φ') + (m₀ : ℝ) * Real.pi by dsimp [φ']; ring,
        Real.cos_add_int_mul_pi]; ring
    let crit : Set ℝ :=
      {t : ℝ | ∃ m : ℤ, t = φ' + (m : ℝ) * Real.pi - δ / 2 ∨
        t = φ' + (m : ℝ) * Real.pi + δ / 2}
    have hcrit_count : crit.Countable := by
      have : crit = (range fun m : ℤ ↦ φ' + (m : ℝ) * Real.pi - δ / 2) ∪
          (range fun m : ℤ ↦ φ' + (m : ℝ) * Real.pi + δ / 2) := by
        ext t; simp only [crit, mem_ofPred_eq, mem_union, mem_range]
        exact ⟨fun ⟨m, hm⟩ ↦ hm.imp (fun h ↦ ⟨m, h.symm⟩) (fun h ↦ ⟨m, h.symm⟩),
          fun h ↦ h.elim (fun ⟨m, hm⟩ ↦ ⟨m, Or.inl hm.symm⟩) (fun ⟨m, hm⟩ ↦ ⟨m, Or.inr hm.symm⟩)⟩
      rw [this]; exact (countable_range _).union (countable_range _)
    have hae_crit : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∉ crit := by
      rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hcrit_count.measure_zero volume))
        bot_le
    have hzpow_mem : ∀ m : ℤ, (-1 : ℝ) ^ m ∈ ({-1, 1} : Set ℝ) := fun m ↦ by
      rcases Int.even_or_odd m with ⟨r, hm⟩ | ⟨r, hm⟩
      · right; exact Even.neg_one_zpow ⟨r, hm⟩
      · left; exact Odd.neg_one_zpow ⟨r, hm⟩
    by_cases hφ'_mid : φ' ≤ Real.pi - δ / 2
    · obtain ⟨hα0, hα_le, hae⟩ := oscillator_periodic_case_off_first hR hδ_pos hδ_lt hcos_δ
        hφ'_lo hφ'_mid m₀ hf_shift hu_adm hmax hae_crit
      exact ⟨(-1 : ℝ) ^ m₀, φ' - δ / 2, δ, hzpow_mem m₀, hα0, by linarith, hδ_pos.le, hδ_lt,
        Or.inl ⟨hα_le, hae⟩⟩
    · push Not at hφ'_mid
      obtain ⟨hα0, hα_le, hae⟩ := oscillator_periodic_case_on_first hR hδ_pos hδ_lt hcos_δ
        hφ'_mid hφ'_hi m₀ hf_shift hu_adm hmax hae_crit
      exact ⟨(-1 : ℝ) ^ (m₀ + 1), φ' + δ / 2 - Real.pi, δ, hzpow_mem (m₀ + 1), hα0, by linarith,
        hδ_pos.le, hδ_lt, Or.inr ⟨hα_le, hae⟩⟩

/-- **Proposition 5 (uniqueness and periodic bang-off-bang structure of optimal controls for the
harmonic oscillator)** (`L1.tex:574-602`): for any $T > 0$ and any optimal control $u$ for
`(T, x₀)`, $u$ is unique a.e. on `[0, T]`, and there exist $\varepsilon \in \{-1, 1\}$, a first
switching time $\alpha_0 \in [0, \pi)$, and an active pulse duration $\delta \in [0, \pi]$ (with
$\delta < \pi$ whenever $x_0 \in \mathrm{int}\,\mathcal{A}_T$, while $\delta = \pi$ can occur
for abnormal boundary controls) such that $u$ coincides a.e. on `[0, T]` with one of the two
periodic templates (shifted by $2(k+1)\pi$ in the second form so all intervals stay within
$[0, \infty)$). -/
theorem oscillator_optimalControl_periodic_structure
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsOptimalFinite oscillatorA oscillatorB T x₀ u) :
    (∀ v : ℝ → EuclideanSpace ℝ (Fin 1),
      IsOptimalFinite oscillatorA oscillatorB T x₀ v →
        v =ᵐ[volume.restrict (Icc 0 T)] u) ∧
    ∃ (ε α₀ δ : ℝ),
      ε ∈ ({-1, 1} : Set ℝ) ∧
      0 ≤ α₀ ∧ α₀ < Real.pi ∧
      0 ≤ δ ∧ δ ≤ Real.pi ∧
      (x₀ ∈ interior (attainableSet oscillatorA oscillatorB T) → δ < Real.pi) ∧
      ((α₀ ≤ Real.pi - δ ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          (u t).ofLp 0 =
            let _ := Classical.propDecidable
            if t < α₀ then 0
            else if ∃ k : ℕ, t ∈ Ico (α₀ + 2 * (k : ℝ) * Real.pi)
              (α₀ + 2 * (k : ℝ) * Real.pi + δ) then ε
            else if ∃ k : ℕ, t ∈ Ico (α₀ + (2 * (k : ℝ) + 1) * Real.pi)
              (α₀ + (2 * (k : ℝ) + 1) * Real.pi + δ) then -ε
            else 0) ∨
       (α₀ ≤ δ ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          (u t).ofLp 0 =
            let _ := Classical.propDecidable
            if t < α₀ then ε
            else if ∃ k : ℕ, t ∈ Ico (α₀ + 2 * ((k : ℝ) + 1) * Real.pi - δ)
              (α₀ + 2 * ((k : ℝ) + 1) * Real.pi) then ε
            else if ∃ k : ℕ, t ∈ Ico (α₀ + (2 * (k : ℝ) + 1) * Real.pi - δ)
              (α₀ + (2 * (k : ℝ) + 1) * Real.pi) then -ε
            else 0)) := by
  have hu_min : ∀ w : ℝ → EuclideanSpace ℝ (Fin 1),
      IsAdmissibleControl T w → stateTrajectory oscillatorA oscillatorB x₀ w T = 0 →
      costFinite T u ≤ costFinite T w := fun w hw hxw ↦
    hu.costFinite_eq.trans_le (optCostFinite_le_costFinite hT.le hw hxw)
  have huniq : ∀ v : ℝ → EuclideanSpace ℝ (Fin 1),
      IsOptimalFinite oscillatorA oscillatorB T x₀ v →
        v =ᵐ[volume.restrict (Icc 0 T)] u := by
    intro v hv
    have hv_min : ∀ w : ℝ → EuclideanSpace ℝ (Fin 1),
        IsAdmissibleControl T w → stateTrajectory oscillatorA oscillatorB x₀ w T = 0 →
        costFinite T v ≤ costFinite T w := fun w hw hxw ↦
      hv.costFinite_eq.trans_le (optCostFinite_le_costFinite hT.le hw hxw)
    exact (ae_eq_of_isOptimalFinite_of_hasNonUnitAdjoint oscillator_isControllable
      oscillator_hasNonUnitAdjoint hT hu.isAdmissibleControl hu.stateTrajectory_eq_zero
      hv.isAdmissibleControl hv.stateTrajectory_eq_zero hu_min hv_min).symm
  refine ⟨huniq, ?_⟩
  rcases (optimalFinite_iff_normal_or_abnormal oscillator_isControllable hT).mp
      ⟨hu.isAdmissibleControl, hu.stateTrajectory_eq_zero, hu_min⟩ with hnorm | habn
  · obtain ⟨ε, α₀, δ, hε, hα0, hαπ, hδ0, hδπ, htmpl⟩ :=
      oscillator_normalExtremal_periodic_structure hnorm
    exact ⟨ε, α₀, δ, hε, hα0, hαπ, hδ0, hδπ.le, fun _ ↦ hδπ, htmpl⟩
  · obtain ⟨ε, α₀, δ, hε, hα0, hαπ, hδ0, hδπ, htmpl⟩ := oscillator_periodic_abnormal habn
    exact ⟨ε, α₀, δ, hε, hα0, hαπ, hδ0, hδπ,
      fun hx_int ↦ absurd habn (oscillator_not_isAbnormalExtremal_of_mem_interior hT hx_int),
      Or.inr htmpl⟩

/-- **Proposition 6 (circular arcs for constant controls in the harmonic oscillator)**
(`L1.tex:604-608`): on any subinterval `[a, b] ⊆ [0, T]` where $(u(t))^1 = c$, the trajectory
$(x^1(t), x^2(t))$ travels clockwise along a circle centered at $(c, 0)$ (so $(x^1(t) - c)^2 +
(x^2(t))^2$ is constant and advancing from $t_1$ to $t_2$ rotates clockwise by angle $t_2 - t_1$
about $(c, 0)$, giving circles at $(0, 0)$ for $u = 0$ and $(\pm 1, 0)$ for $u = \pm 1$). -/
theorem oscillator_arc_circle
    {T a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 2))
    {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu_adm : IsAdmissibleControl T u)
    (hu_const : ∀ t ∈ Icc a b, (u t).ofLp 0 = c)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    let x := stateTrajectory oscillatorA oscillatorB x₀ u
    ((x t₁).ofLp 0 - c) ^ 2 + ((x t₁).ofLp 1) ^ 2 =
        ((x t₂).ofLp 0 - c) ^ 2 + ((x t₂).ofLp 1) ^ 2 ∧
      (x t₂).ofLp 0 - c =
        Real.cos (t₂ - t₁) * ((x t₁).ofLp 0 - c) + Real.sin (t₂ - t₁) * (x t₁).ofLp 1 ∧
      (x t₂).ofLp 1 =
        -Real.sin (t₂ - t₁) * ((x t₁).ofLp 0 - c) + Real.cos (t₂ - t₁) * (x t₁).ofLp 1 := by
  intro x
  let w₀ : ℝ := x₀.ofLp 0 - (∫ τ in (0 : ℝ)..a, Real.sin τ * (u τ).ofLp 0) - c * Real.cos a
  let w₁ : ℝ := x₀.ofLp 1 + (∫ τ in (0 : ℝ)..a, Real.cos τ * (u τ).ofLp 0) - c * Real.sin a
  have hcoord : ∀ t ∈ Icc a b,
      (x t).ofLp 0 - c = Real.cos t * w₀ + Real.sin t * w₁ ∧
        (x t).ofLp 1 = -Real.sin t * w₀ + Real.cos t * w₁ := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans ha ht.1
    have htT : t ≤ T := le_trans ht.2 hb
    have hc := oscillator_stateTrajectory_coord (le_trans ha (le_trans hab hb)) x₀ hu_adm ht0 htT
    have hsin_all := intervalIntegrable_continuous_mul_coord0 T 0 t le_rfl ht0 htT
      Real.continuous_sin hu_adm
    have hcos_all := intervalIntegrable_continuous_mul_coord0 T 0 t le_rfl ht0 htT
      Real.continuous_cos hu_adm
    have hsin_arc : (∫ τ in a..t, Real.sin τ * (u τ).ofLp 0) = c * (Real.cos a - Real.cos t) := by
      have : (∫ τ in a..t, Real.sin τ * (u τ).ofLp 0) = ∫ τ in a..t, c * Real.sin τ := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hτ
        rw [hu_const τ ⟨hτ.1, le_trans hτ.2 ht.2⟩, mul_comm]
      rw [this, intervalIntegral.integral_const_mul, integral_sin]
    have hcos_arc : (∫ τ in a..t, Real.cos τ * (u τ).ofLp 0) = c * (Real.sin t - Real.sin a) := by
      have : (∫ τ in a..t, Real.cos τ * (u τ).ofLp 0) = ∫ τ in a..t, c * Real.cos τ := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hτ
        rw [hu_const τ ⟨hτ.1, le_trans hτ.2 ht.2⟩, mul_comm]
      rw [this, intervalIntegral.integral_const_mul, integral_cos]
    refine ⟨?_, ?_⟩
    · dsimp only [x]
      rw [hc.1, intervalIntegral_split2 hsin_all ha ht.1,
        intervalIntegral_split2 hcos_all ha ht.1, hsin_arc, hcos_arc]
      have hid := Real.sin_sq_add_cos_sq t; dsimp [w₀, w₁]; linear_combination c * hid
    · dsimp only [x]
      rw [hc.2, intervalIntegral_split2 hsin_all ha ht.1,
        intervalIntegral_split2 hcos_all ha ht.1, hsin_arc, hcos_arc]
      dsimp [w₀, w₁]; ring
  have hpoint : ∀ t ∈ Icc a b,
      ((x t).ofLp 0 - c) ^ 2 + ((x t).ofLp 1) ^ 2 = w₀ ^ 2 + w₁ ^ 2 := by
    intro t ht
    obtain ⟨hx0_eq, hx1_eq⟩ := hcoord t ht
    rw [hx0_eq, hx1_eq]
    have hid := Real.sin_sq_add_cos_sq t; linear_combination (w₀ ^ 2 + w₁ ^ 2) * hid
  obtain ⟨hx₁0, hx₁1⟩ := hcoord t₁ ht₁
  obtain ⟨hx₂0, hx₂1⟩ := hcoord t₂ ht₂
  have hid₁ := Real.sin_sq_add_cos_sq t₁
  refine ⟨(hpoint t₁ ht₁).trans (hpoint t₂ ht₂).symm, ?_, ?_⟩
  · rw [hx₂0, hx₁0, hx₁1, Real.cos_sub, Real.sin_sub]
    linear_combination -(Real.cos t₂ * w₀ + Real.sin t₂ * w₁) * hid₁
  · rw [hx₂1, hx₁0, hx₁1, Real.cos_sub, Real.sin_sub]
    linear_combination -(-Real.sin t₂ * w₀ + Real.cos t₂ * w₁) * hid₁

end HarmonicOscillator

end Papers.arxiv_2404_07913
