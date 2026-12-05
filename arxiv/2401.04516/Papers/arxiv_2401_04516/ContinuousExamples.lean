module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević,
   "Hyers-Ulam stability for finite-dimensional nonautonomous dynamics",
   arXiv:2401.04516 (v1), https://arxiv.org/abs/2401.04516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/
public import Papers.arxiv_2401_04516.ContinuousTheorems
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Continuous-Time Examples, Counterexamples, and Non-Vacuity Witnesses
Concrete continuous-time linear systems $x' = A(t)x$ illustrating the sharp boundaries and
non-vacuity of the continuous-time Hyers–Ulam stability theory:

1. **Direct-sum counterexample (`tanhNegGen`)**: $A(t) = -\tanh(t)\, \mathrm{Id}$ on
   `EuclideanSpace ℝ (Fin 1)` is Hyers–Ulam stable (`L = 1`) and admits an exponential (hence
   summable) trichotomy, yet $\mathcal{S} = \mathcal{U} = \top$, refuting direct-sum
   complementarity $E = \mathcal{S} \oplus \mathcal{U}$ in Lemma 7 (Equation (28)) without
   uniqueness.
2. **Coppel's non-exponential summable dichotomy family (`coppelGen`)**:
   $A_\phi(t) = (\phi'(t)/\phi(t) - 1)\, \mathrm{Id}$ on $[0, \infty)$ admits a summable dichotomy
   with constant $K = 2$ while admitting no exponential dichotomy on $[0, \infty)$ (Remark 4,
   Equation (24)).
3. **Backward-bound proof-step counterexample (`negIdGen`)**: $A(t) = -\mathrm{Id}$ on
   `EuclideanSpace ℝ (Fin 1)` with $P^+(t) = P^-(t) = \mathrm{Id}$ admits a summable trichotomy,
   yet $\|T(t, 0) P^-(0)\| = e^{-t}$ is unbounded for $t \le 0$, demonstrating the discrepancy
   in the proof of Theorem 3 (`(b) => (a)`) at `main.tex:562` (where the uniformly bounded operator
   for $t \le 0$ is $T(t, 0)(\mathrm{Id} - P^-(0))$).
4. **Intended-domain 2D non-vacuity witness (`saddleGen`)**: the constant hyperbolic saddle
   $\mathrm{diag}(-1, 1)$ on `EuclideanSpace ℝ (Fin 2)` admits a nontrivial global exponential and
   summable dichotomy on $\mathbb{R}$ with rank-1 projection `saddleProj`, jointly inhabiting
   `IsContHyersUlamStableUnique`, `IsContHyersUlamStable`, `AdmitsSummableDichotomyOn Set.univ`,
   and `AdmitsSummableTrichotomy`.

## Main declarations

- **Counterexample for Lemma 7 / Equation (28)**: `tanhNegGen`, `linearODEEvol_tanhNegGen`,
  `hasContExpTrichotomy_tanhNegGen`, `isContHyersUlamStableWith_tanhNegGen`,
  `not_isCompl_contStableSubspace_contUnstableSubspace_tanhNegGen`.
- **Coppel's non-exponential summable dichotomy (Equation (24))**: `coppelGen`,
  `linearODEEvol_coppelGen_of_nonneg`, `hasSummableDichotomyOn_coppelGen`,
  `not_admitsContExpDichotomyOn_coppelGen`.
- **Proof-step counterexample (Theorem 3, `(b) => (a)`, `main.tex:562`)**: `negIdGen`,
  `linearODEEvol_negIdGen`, `hasSummableTrichotomy_negIdGen`,
  `not_bdd_linearODEEvol_comp_proj_neg_negIdGen`, `negIdGen_trichotomy_unbounded_proj_neg`.
- **2D hyperbolic saddle non-vacuity witness**: `saddleProj`, `saddleGen`,
  `linearODEEvol_saddleGen`, `hasContExpDichotomyOnWith_saddleGen`, `saddleGen_nonvacuity`.

## Source correspondence

Section 3 (Remark 4 / Equation (24), Lemma 7 / Equation (28), proof of Theorem 3 (`(b) => (a)`) at
`main.tex:562`, Theorem 3, and Theorem 4) of Davor Dragičević, "Hyers-Ulam stability for
finite-dimensional nonautonomous dynamics", arXiv:2401.04516v1. See `README.md` (`## Formalization
Notes`) for detailed mathematical notes on the two source discrepancies.
-/

@[expose] public section
namespace Papers.arxiv_2401_04516
open Dynamics Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Counterexample to direct-sum splitting without uniqueness -/

section ErratumCounterexample

/-- Concrete 1-dimensional generator $A(t) = -\tanh(t)\, \mathrm{Id}$ on
`EuclideanSpace ℝ (Fin 1)` whose stable and unstable subspaces both equal the whole space while
remaining Hyers–Ulam stable. -/
noncomputable def tanhNegGen (t : ℝ) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (-Real.tanh t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
lemma tanhNegGen_def (t : ℝ) : tanhNegGen t =
    (-Real.tanh t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := rfl
@[simp, grind =] lemma tanhNegGen_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    tanhNegGen t v = (-Real.tanh t) • v := rfl

/-- Continuity of `tanhNegGen`. -/
theorem continuous_tanhNegGen : Continuous tanhNegGen :=
  Real.continuous_tanh.neg.smul continuous_const

/-- Explicit evolution family $T(t, s) = (\cosh s / \cosh t)\, \mathrm{Id}$ of `tanhNegGen`. -/
theorem linearODEEvol_tanhNegGen (t s : ℝ) :
    linearODEEvol tanhNegGen t s =
      (Real.cosh s / Real.cosh t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  have h_evol : IsLinearODEEvol tanhNegGen (fun τ σ ↦ (Real.cosh σ / Real.cosh τ) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) :=
    ⟨fun τ ↦ by simp [(Real.cosh_pos τ).ne'], fun τ σ ↦ by
      simp_rw [div_eq_mul_inv]
      refine (((Real.hasDerivAt_inv_cosh τ).const_mul (Real.cosh σ)).smul_const
        (ContinuousLinearMap.id ℝ _)).congr_deriv ?_
      ext v i; simp [tanhNegGen_def]; ring⟩
  exact congrFun (congrFun (h_evol.eq_linearODEEvol continuous_tanhNegGen).symm t) s

private lemma cosh_div_cosh_le_exp_of_nonneg {a b : ℝ} (ha : 0 ≤ a) :
    Real.cosh a / Real.cosh b ≤ 2 * Real.exp (-(b - a)) := by
  rw [div_le_iff₀ (Real.cosh_pos b), Real.cosh_eq a, Real.cosh_eq b]
  have h1 : Real.exp (-(b - a)) * Real.exp b = Real.exp a := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_le_exp.mpr (by linarith : -a ≤ a),
    mul_pos (Real.exp_pos (-(b - a))) (Real.exp_pos (-b))]

/-- `tanhNegGen` admits an exponential trichotomy (hence also a summable trichotomy) with
$P^+(t) = \mathrm{Id}$ on $[0, \infty)$ and $P^-(t) = 0$ on $(-\infty, 0]$. -/
theorem hasContExpTrichotomy_tanhNegGen :
    HasContExpTrichotomy tanhNegGen
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (fun _ ↦ 0) := by
  refine ⟨⟨2, 1, by norm_num, zero_lt_one, fun _ _ ↦ ContinuousLinearMap.id_comp _,
      fun _ _ _ _ ↦ by rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp],
      fun t _ s hs _ ↦ ?_, fun _ _ _ _ _ ↦ by
        rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]; positivity⟩,
    ⟨2, 1, by norm_num, zero_lt_one, fun _ _ ↦ .zero, fun _ _ _ _ ↦ by simp,
      fun _ _ _ _ _ ↦ by rw [ContinuousLinearMap.comp_zero, norm_zero]; positivity,
      fun t _ s hs _ ↦ ?_⟩, by simp, by simp⟩
  · rw [ContinuousLinearMap.comp_id, linearODEEvol_tanhNegGen, norm_smul,
      Real.norm_of_nonneg (by positivity), neg_one_mul]
    exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans
      (cosh_div_cosh_le_exp_of_nonneg hs)
  · rw [sub_zero, ContinuousLinearMap.comp_id, linearODEEvol_tanhNegGen, norm_smul,
      Real.norm_of_nonneg (by positivity), neg_one_mul, ← Real.cosh_neg s, ← Real.cosh_neg t,
      show -(s - t) = -(-t - -s) by ring]
    exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans
      (cosh_div_cosh_le_exp_of_nonneg (neg_nonneg.mpr hs))

/-- `tanhNegGen` is Hyers–Ulam stable on $\mathbb{R}$ with optimal constant $L = 1$. -/
theorem isContHyersUlamStableWith_tanhNegGen : IsContHyersUlamStableWith tanhNegGen 1 := by
  refine ⟨zero_lt_one, fun δ hδ y hy hres ↦ ?_⟩
  let r : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ deriv y t - tanhNegGen t (y t)
  have hr_cont : Continuous r :=
    (contDiff_one_iff_deriv.mp hy).2.sub (continuous_tanhNegGen.clm_apply hy.continuous)
  let u : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ (Real.cosh t)⁻¹ • ∫ s in (0 : ℝ)..t, Real.cosh s • r s
  have hu_d : ∀ t : ℝ, HasDerivAt u (tanhNegGen t (u t) + r t) t := fun t ↦ by
    have hint_d : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, Real.cosh s • r s)
        (Real.cosh t • r t) t :=
      ((Real.continuous_cosh.smul hr_cont).integral_hasStrictDerivAt 0 t).hasDerivAt
    refine ((Real.hasDerivAt_inv_cosh t).smul hint_d).congr_deriv ?_
    dsimp only [u]; rw [tanhNegGen_apply, smul_smul, smul_smul,
      inv_mul_cancel₀ (Real.cosh_pos t).ne', one_smul, add_comm]
  have hu_bd : ∀ t : ℝ, ‖u t‖ ≤ δ := fun t ↦ by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos t).le)]
    have hpt : ∀ s : ℝ, ‖Real.cosh s • r s‖ ≤ Real.cosh s * δ := fun s ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.cosh_pos s).le]
      exact mul_le_mul_of_nonneg_left (hres s) (Real.cosh_pos s).le
    have hint_le : ∀ a b : ℝ, a ≤ b →
        ‖∫ s in a..b, Real.cosh s • r s‖ ≤ (Real.sinh b - Real.sinh a) * δ := fun a b hab ↦
      (intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall fun s _ ↦ hpt s)
        ((Real.continuous_cosh.mul continuous_const).intervalIntegrable a b)).trans_eq <| by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := Real.sinh) (fun s _ ↦ Real.hasDerivAt_sinh s)
          (Real.continuous_cosh.intervalIntegrable a b)]
    have hsinh_le : |Real.sinh t| ≤ Real.cosh t := by
      rw [abs_le, Real.sinh_eq, Real.cosh_eq]
      exact ⟨by linarith [Real.exp_pos t], by linarith [Real.exp_pos (-t)]⟩
    have hint_norm : ‖∫ s in (0 : ℝ)..t, Real.cosh s • r s‖ ≤ Real.cosh t * δ := by
      rcases le_total 0 t with ht | ht
      · refine (hint_le 0 t ht).trans ?_; rw [Real.sinh_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hsinh_le) hδ.le
      · rw [intervalIntegral.integral_symm t 0, norm_neg]; refine (hint_le t 0 ht).trans ?_
        rw [Real.sinh_zero, zero_sub]
        exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hsinh_le) hδ.le
    exact (mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr (Real.cosh_pos t).le)).trans_eq
      (inv_mul_cancel_left₀ (Real.cosh_pos t).ne' δ)
  refine ⟨y - u, (isLinearODESol_iff_hasDerivAt continuous_tanhNegGen).mpr fun t ↦ ?_, fun t ↦ ?_⟩
  · refine (((hy.differentiable one_ne_zero t).hasDerivAt).sub (hu_d t)).congr_deriv ?_
    dsimp only [r, Pi.sub_apply]; rw [map_sub]; abel
  · simp only [Pi.sub_apply, sub_sub_cancel_left, norm_neg, one_mul]; exact hu_bd t

/-- Both $\mathcal{S}$ and $\mathcal{U}$ equal the full space $\mathbb{R}^1$ for `tanhNegGen`. -/
theorem contStableSubspace_tanhNegGen_eq_top_and_contUnstableSubspace_eq_top :
    contStableSubspace tanhNegGen = ⊤ ∧ contUnstableSubspace tanhNegGen = ⊤ := by
  have hbd : ∀ (v : EuclideanSpace ℝ (Fin 1)) (t : ℝ), ‖linearODEEvol tanhNegGen t 0 v‖ ≤ ‖v‖ :=
    fun v t ↦ by
      rw [linearODEEvol_tanhNegGen, smul_apply, ContinuousLinearMap.id_apply, Real.cosh_zero,
        norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg v)
        (div_le_one_of_le₀ (Real.one_le_cosh t) (Real.cosh_pos t).le)
  exact ⟨eq_top_iff.mpr fun v _ ↦ ⟨‖v‖, fun t _ ↦ hbd v t⟩,
    eq_top_iff.mpr fun v _ ↦ ⟨‖v‖, fun t _ ↦ hbd v t⟩⟩

/-- On `EuclideanSpace ℝ (Fin 1)`, `tanhNegGen` is continuous, Hyers–Ulam stable, and admits a
summable trichotomy, yet $\mathcal{S}$ and $\mathcal{U}$ are not complementary. -/
theorem not_isCompl_contStableSubspace_contUnstableSubspace_tanhNegGen :
    Continuous tanhNegGen ∧ IsContHyersUlamStable tanhNegGen ∧
      AdmitsSummableTrichotomy tanhNegGen ∧
      ¬ IsCompl (contStableSubspace tanhNegGen) (contUnstableSubspace tanhNegGen) := by
  obtain ⟨hS, hU⟩ := contStableSubspace_tanhNegGen_eq_top_and_contUnstableSubspace_eq_top
  refine ⟨continuous_tanhNegGen, ⟨1, isContHyersUlamStableWith_tanhNegGen⟩,
    ⟨_, _, hasContExpTrichotomy_tanhNegGen.hasSummableTrichotomy continuous_tanhNegGen⟩,
    fun hc ↦ ?_⟩
  have hd := hc.disjoint; rw [hS, hU, disjoint_self] at hd; exact top_ne_bot hd
end ErratumCounterexample

/-! ### 2. Coppel's non-exponential summable dichotomy family -/

section CoppelExample

/-- Scalar generator $A_\phi(t) = (\phi'(\max(t, 0)) / \phi(\max(t, 0)) - 1)\, \mathrm{Id}$ on
$\mathbb{R}$ extending Coppel's equation $x' = (\phi'(t)/\phi(t) - 1) x$ from $[0, \infty)$. -/
noncomputable def coppelGen (φ : ℝ → ℝ) (t : ℝ) : ℝ →L[ℝ] ℝ :=
  (derivWithin φ (Ici 0) (max t 0) / φ (max t 0) - 1) • ContinuousLinearMap.id ℝ ℝ
lemma coppelGen_def (φ : ℝ → ℝ) (t : ℝ) : coppelGen φ t =
    (derivWithin φ (Ici 0) (max t 0) / φ (max t 0) - 1) • ContinuousLinearMap.id ℝ ℝ := rfl
@[simp, grind =] lemma coppelGen_apply_of_nonneg {φ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    coppelGen φ t v = (derivWithin φ (Ici 0) t / φ t - 1) * v := by
  simp [coppelGen_def, max_eq_left ht]

/-- Continuity of `coppelGen φ` when $\phi$ is $C^1$ and strictly positive on $[0, \infty)$. -/
theorem continuous_coppelGen {φ : ℝ → ℝ} (hφ_c1 : ContDiffOn ℝ 1 φ (Ici 0))
    (hφ_pos : ∀ t ≥ (0 : ℝ), 0 < φ t) : Continuous (coppelGen φ) := by
  obtain ⟨_, hd_cont⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hφ_c1
  have hmax : Continuous fun t : ℝ ↦ max t 0 := continuous_id.max continuous_const
  exact (((hd_cont.comp_continuous hmax fun t ↦ le_max_right t 0).div
    (hφ_c1.continuousOn.comp_continuous hmax fun t ↦ le_max_right t 0)
    fun t ↦ (hφ_pos _ (le_max_right t 0)).ne').sub continuous_const).smul continuous_const

/-- Explicit propagator $T(t, s) = (\phi(t)/\phi(s)) e^{-(t - s)} \mathrm{Id}$ of `coppelGen φ`
for $s, t \ge 0$. -/
theorem linearODEEvol_coppelGen_of_nonneg {φ : ℝ → ℝ} (hφ_c1 : ContDiffOn ℝ 1 φ (Ici 0))
    (hφ_pos : ∀ t ≥ (0 : ℝ), 0 < φ t) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    linearODEEvol (coppelGen φ) t s =
      ((φ t / φ s) * Real.exp (-(t - s))) • ContinuousLinearMap.id ℝ ℝ := by
  have hA := continuous_coppelGen hφ_c1 hφ_pos
  obtain ⟨hφ_diff, hd_cont⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hφ_c1
  ext1; rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  set u : ℝ → ℝ := fun r ↦ linearODEEvol (coppelGen φ) r s 1
  set w : ℝ → ℝ := fun r ↦ (φ r / φ s) * Real.exp (-(r - s))
  have hu_sol := (isLinearODESol_iff_hasDerivAt hA).mp (isLinearODESol_linearODEEvol_apply hA s 1)
  have hu_within : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt u
      ((derivWithin φ (Ici 0) r / φ r - 1) • u r) (Ici 0) r := fun r hr ↦ by
    simpa [u, coppelGen_apply_of_nonneg hr, smul_eq_mul] using (hu_sol r).hasDerivWithinAt
  have hw_within : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt w
      ((derivWithin φ (Ici 0) r / φ r - 1) • w r) (Ici 0) r := fun r hr ↦ by
    have hd_lin : HasDerivAt (fun q : ℝ ↦ -(q - s)) (-1) r :=
      ((hasDerivAt_id r).sub_const s).fun_neg
    have hd_exp : HasDerivWithinAt (fun q : ℝ ↦ Real.exp (-(q - s))) (-Real.exp (-(r - s)))
        (Ici 0) r := (hd_lin.exp.congr_deriv (by ring)).hasDerivWithinAt
    refine (((hφ_diff r hr).hasDerivWithinAt.div_const (φ s)).mul hd_exp).congr_deriv ?_
    dsimp only [w]; rw [smul_eq_mul]; have hne := (hφ_pos r hr).ne'; field_simp; ring
  have hg_cont : ContinuousOn (fun r ↦ derivWithin φ (Ici 0) r / φ r - 1) (Ici 0) :=
    (hd_cont.div hφ_c1.continuousOn fun r hr ↦ (hφ_pos r hr).ne').sub continuousOn_const
  have hu_eq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg_cont
    hu_within hs ht
  have hw_eq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg_cont
    hw_within hs ht
  rw [show u s = 1 from DFunLike.congr_fun ((isLinearODEEvol_linearODEEvol hA).diag s) 1] at hu_eq
  rw [show w s = 1 by dsimp only [w]; simp [(hφ_pos s hs).ne']] at hw_eq
  exact hu_eq.trans hw_eq.symm

/-- Under Coppel's hypotheses on $\phi$, `coppelGen φ` admits a summable dichotomy on
$[0, \infty)$ with $P(t) = \mathrm{Id}$ and constant $K = 2$. -/
theorem hasSummableDichotomyOn_coppelGen {φ : ℝ → ℝ} (hφ_c1 : ContDiffOn ℝ 1 φ (Ici 0))
    (hφ_pos : ∀ t ≥ (0 : ℝ), 0 < φ t) (hφ_le : ∀ t ≥ (0 : ℝ), φ t ≤ 1)
    (hint : IntegrableOn (fun t ↦ 1 / φ t - 1) (Ici 0))
    (hval : ∫ t in Ici (0 : ℝ), (1 / φ t - 1) = 1) :
    HasSummableDichotomyOnWith (Ici 0) (coppelGen φ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 2 := by
  have hA := continuous_coppelGen hφ_c1 hφ_pos
  have hcomm : ∀ t ∈ Ici (0 : ℝ), ∀ s ∈ Ici (0 : ℝ),
      (linearODEEvol (coppelGen φ) t s).comp (ContinuousLinearMap.id ℝ ℝ) =
        (ContinuousLinearMap.id ℝ ℝ).comp (linearODEEvol (coppelGen φ) t s) :=
    fun _ _ _ _ ↦ by rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  refine ⟨zero_lt_two, fun _ _ ↦ ContinuousLinearMap.id_comp _, hcomm, fun t ht ↦ ?_⟩
  obtain ⟨hm1, _⟩ :=
    aeStronglyMeasurable_norm_evol_proj_of_intertwining measurableSet_Ici hA hcomm t
  obtain ⟨hexp_iic, hexp_val⟩ := integral_exp_sub_Iic (D := 1) (lam := 1) (t := t) zero_lt_one
  have hdom_int := (hint.mono_set (inter_subset_left (t := Iic t))).add
    (hexp_iic.mono_set inter_subset_right)
  obtain ⟨hi1, hint1⟩ := integrableOn_and_le_of_dom (measurableSet_Ici.inter measurableSet_Iic)
    hm1 hdom_int ((ae_restrict_mem (measurableSet_Ici.inter measurableSet_Iic)).mono
      fun s ⟨hs, _⟩ ↦ add_nonneg (sub_nonneg.mpr ((one_le_div (hφ_pos s hs)).mpr (hφ_le s hs)))
        (by positivity)) Subset.rfl fun s ⟨hs, hst⟩ ↦ ⟨norm_nonneg _, by
      have hpos_s : 0 < φ s := hφ_pos s hs; have hpos_t : 0 < φ t := hφ_pos t ht
      have hst_le : s ≤ t := hst
      have h1_ge : 0 ≤ 1 / φ s - 1 := sub_nonneg.mpr ((one_le_div hpos_s).mpr (hφ_le s hs))
      have hexp_le1 : Real.exp (-(t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [ContinuousLinearMap.comp_id, linearODEEvol_coppelGen_of_nonneg hφ_c1 hφ_pos ht hs,
        norm_smul, Real.norm_of_nonneg (by positivity), ContinuousLinearMap.norm_id, mul_one,
        Pi.add_apply, neg_one_mul, one_mul, show (φ t / φ s) * Real.exp (-(t - s)) =
          φ t * (1 / φ s - 1) * Real.exp (-(t - s)) + φ t * Real.exp (-(t - s)) by
            field_simp [hpos_s.ne']; ring]
      linarith [(mul_le_of_le_one_right (mul_nonneg hpos_t.le h1_ge) hexp_le1).trans
        (mul_le_of_le_one_left h1_ge (hφ_le t ht)),
        mul_le_of_le_one_left (Real.exp_nonneg (-(t - s))) (hφ_le t ht)]⟩
  have h1_nn : 0 ≤ᵐ[volume.restrict (Ici 0)] fun s ↦ 1 / φ s - 1 :=
    (ae_restrict_iff' measurableSet_Ici).mpr <| Eventually.of_forall fun s hs ↦
      sub_nonneg.mpr ((one_le_div (hφ_pos s hs)).mpr (hφ_le s hs))
  have hsub_l : Ici (0 : ℝ) ∩ Iic t ≤ᵐ[volume] Ici 0 := Eventually.of_forall fun _ h ↦ h.1
  have hsub_r : Ici (0 : ℝ) ∩ Iic t ≤ᵐ[volume] Iic t := Eventually.of_forall fun _ h ↦ h.2
  have hint_le : ∫ s in Ici (0 : ℝ) ∩ Iic t,
      ‖(linearODEEvol (coppelGen φ) t s).comp (ContinuousLinearMap.id ℝ ℝ)‖ ≤ 2 :=
    hint1.trans <| (integral_add (hint.mono_set inter_subset_left)
      (hexp_iic.mono_set inter_subset_right)).le.trans <|
      (add_le_add (setIntegral_mono_set hint h1_nn hsub_l)
        (setIntegral_mono_set hexp_iic (Eventually.of_forall fun _ ↦ by positivity)
          hsub_r)).trans_eq (by rw [hval, hexp_val]; norm_num)
  exact ⟨hi1, by simp, by simpa only [sub_self, ContinuousLinearMap.comp_zero, norm_zero,
    integral_zero, add_zero] using hint_le⟩

/-- Under Coppel's hypotheses on $\phi$ with diverging spike ratios
$\phi(n) / \phi(n - 2^{-n}) \to \infty$, `coppelGen φ` does not admit an exponential dichotomy
on $[0, \infty)$. -/
theorem not_admitsContExpDichotomyOn_coppelGen {φ : ℝ → ℝ} (hφ_c1 : ContDiffOn ℝ 1 φ (Ici 0))
    (hφ_pos : ∀ t ≥ (0 : ℝ), 0 < φ t) (hφ_le : ∀ t ≥ (0 : ℝ), φ t ≤ 1)
    (htend : Tendsto (fun n : ℕ ↦ φ n / φ ((n : ℝ) - (2 : ℝ) ^ (-(n : ℤ)))) atTop atTop) :
    ¬ AdmitsContExpDichotomyOn (Ici 0) (coppelGen φ) := by
  rintro ⟨P, D, lam, hD, hlam, hidem, hcomm, hfwd, hbwd⟩
  have hA := continuous_coppelGen hφ_c1 hφ_pos
  have hP0_cases : P 0 = 0 ∨ P 0 = ContinuousLinearMap.id ℝ ℝ := by
    set c : ℝ := P 0 1
    have h := DFunLike.congr_fun (comp_self_of_idem (hidem 0 le_rfl)) 1
    have hlin : P 0 (P 0 1) = c * c := by
      conv_lhs => rw [show P 0 1 = c • (1 : ℝ) by simp [c], map_smul, smul_eq_mul]
    rcases mul_eq_zero.mp
        (show c * (c - 1) = 0 by linear_combination hlin.symm.trans h) with h0 | h1
    · left; ext1; simp [c, h0]
    · right; ext1; simp [c, sub_eq_zero.mp h1]
  rcases hP0_cases with hP0 | hP0
  · have hPs0 : ∀ s ≥ (0 : ℝ), P s = 0 := fun s hs ↦ by
      rw [proj_eq_conj_of_intertwining hA hcomm (le_rfl : (0 : ℝ) ∈ Ici 0) hs, hP0,
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    have hφ0_pos : 0 < φ 0 := hφ_pos 0 le_rfl
    have hbd : ∀ s ≥ (0 : ℝ), φ 0 * Real.exp s ≤ D := fun s hs ↦ by
      have hb := hbwd 0 le_rfl s hs hs; have hφs_pos : 0 < φ s := hφ_pos s hs
      rw [hPs0 s hs, sub_zero, ContinuousLinearMap.comp_id,
        linearODEEvol_coppelGen_of_nonneg hφ_c1 hφ_pos le_rfl hs, norm_smul,
        Real.norm_of_nonneg (by positivity), ContinuousLinearMap.norm_id, mul_one,
        zero_sub, neg_neg, sub_zero] at hb
      exact (mul_le_mul_of_nonneg_right (le_div_self hφ0_pos.le hφs_pos (hφ_le s hs))
        (Real.exp_nonneg s)).trans (hb.trans
          (mul_le_of_le_one_right hD.le (Real.exp_le_one_iff.mpr (by nlinarith))))
    obtain ⟨s, hs0, hsD⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      ((Real.tendsto_exp_atTop.const_mul_atTop hφ0_pos).eventually
        (eventually_gt_atTop D))).exists
    linarith [hbd s hs0]
  · have hPs1 : ∀ s ≥ (0 : ℝ), P s = ContinuousLinearMap.id ℝ ℝ := fun s hs ↦ by
      rw [proj_eq_conj_of_intertwining hA hcomm (le_rfl : (0 : ℝ) ∈ Ici 0) hs, hP0,
        ContinuousLinearMap.id_comp, (isLinearODEEvol_linearODEEvol hA).comp_symm hA s 0]
    obtain ⟨n, hn1, hn_gt⟩ := ((eventually_ge_atTop 1).and
      (htend.eventually (eventually_gt_atTop (D * Real.exp 1)))).exists
    set sn : ℝ := (n : ℝ) - (2 : ℝ) ^ (-(n : ℤ))
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    have hpow_le1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg n))
    have hsn_nn : 0 ≤ sn := by
      have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1; dsimp only [sn]; linarith
    have hsn_le : sn ≤ n := by dsimp only [sn]; linarith
    have hφn_pos : 0 < φ n := hφ_pos n (Nat.cast_nonneg n)
    have hφsn_pos : 0 < φ sn := hφ_pos sn hsn_nn
    have hf := hfwd n (Nat.cast_nonneg n) sn hsn_nn hsn_le
    rw [hPs1 sn hsn_nn, ContinuousLinearMap.comp_id,
      linearODEEvol_coppelGen_of_nonneg hφ_c1 hφ_pos (Nat.cast_nonneg n) hsn_nn, norm_smul,
      Real.norm_of_nonneg (by positivity), ContinuousLinearMap.norm_id, mul_one] at hf
    have hle : (φ n / φ sn) * Real.exp (-1) ≤ D :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [sn]; linarith))
        (div_nonneg hφn_pos.le hφsn_pos.le)).trans <|
        hf.trans (mul_le_of_le_one_right hD.le (Real.exp_le_one_iff.mpr (by nlinarith)))
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg 1)
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    linarith
end CoppelExample

/-! ### 3. Counterexample to backward uniform boundedness of $T(t, 0) P^-(0)$ -/

section BackwardBoundErratumCounterexample

/-- Constant 1-dimensional generator $A(t) = -\mathrm{Id}$ on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def negIdGen (_ : ℝ) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
lemma negIdGen_def (t : ℝ) :
    negIdGen t = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := rfl
@[simp, grind =] lemma negIdGen_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    negIdGen t v = -v := rfl

/-- Continuity of `negIdGen`. -/
theorem continuous_negIdGen : Continuous negIdGen := continuous_const

/-- Explicit evolution family $T(t, s) = e^{-(t - s)}\, \mathrm{Id}$ of `negIdGen`. -/
theorem linearODEEvol_negIdGen (t s : ℝ) :
    linearODEEvol negIdGen t s =
      Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  have h_evol : IsLinearODEEvol negIdGen (fun τ σ ↦ Real.exp (-(τ - σ)) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) :=
    ⟨fun τ ↦ by simp, fun τ σ ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-(r - σ))) (-Real.exp (-(τ - σ))) τ :=
        (((hasDerivAt_id τ).sub_const σ).fun_neg.exp).congr_deriv (by dsimp; ring)
      refine (hd.smul_const (ContinuousLinearMap.id ℝ _)).congr_deriv ?_
      ext v i; simp [negIdGen_def]⟩
  exact congrFun (congrFun (h_evol.eq_linearODEEvol continuous_negIdGen).symm t) s

/-- `negIdGen` admits a summable trichotomy with $P^+(t) = P^-(t) = \mathrm{Id}$. -/
theorem hasSummableTrichotomy_negIdGen :
    HasSummableTrichotomy negIdGen
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
  have hexp_on : ∀ J : Set ℝ, HasContExpDichotomyOnWith J negIdGen
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 1 1 := fun J ↦
    ⟨zero_lt_one, zero_lt_one, fun _ _ ↦ ContinuousLinearMap.id_comp _,
      fun _ _ _ _ ↦ by rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp],
      fun t _ s _ _ ↦ by
        rw [ContinuousLinearMap.comp_id, linearODEEvol_negIdGen, norm_smul,
          Real.norm_of_nonneg (Real.exp_nonneg _), neg_one_mul, one_mul]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le,
      fun _ _ _ _ _ ↦ by
        rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]; positivity⟩
  exact HasContExpTrichotomy.hasSummableTrichotomy continuous_negIdGen
    ⟨⟨1, 1, hexp_on (Ici 0)⟩, ⟨1, 1, hexp_on (Iic 0)⟩, by simp, by simp⟩

/-- For `negIdGen` with $P^-(0) = \mathrm{Id}$, the operator $T(t, 0) P^-(0) = e^{-t}\mathrm{Id}$
is unbounded on $(-\infty, 0]$. -/
theorem not_bdd_linearODEEvol_comp_proj_neg_negIdGen :
    ¬ ∃ N : ℝ, ∀ t ≤ (0 : ℝ),
      ‖(linearODEEvol negIdGen t 0).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))‖ ≤ N := by
  rintro ⟨N, hN⟩
  have h1 : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ = 1 :=
    ContinuousLinearMap.norm_id
  set t : ℝ := -(max N 0 + 1)
  have ht : t ≤ 0 := by linarith [le_max_right N 0]
  have hbd := hN t ht
  rw [ContinuousLinearMap.comp_id, linearODEEvol_negIdGen, norm_smul, h1, mul_one,
    Real.norm_of_nonneg (Real.exp_nonneg _), sub_zero] at hbd
  have hexp : max N 0 + 2 ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    dsimp only [t] at this ⊢; linarith
  linarith [le_max_left N 0]

/-- Bundled counterexample showing that a continuous system admitting a summable trichotomy with
$P^+ = P^- = \mathrm{Id}$ need not have $T(t, 0) P^-(0)$ uniformly bounded on $(-\infty, 0]$. -/
theorem negIdGen_trichotomy_unbounded_proj_neg :
    Continuous negIdGen ∧
      HasSummableTrichotomy negIdGen
        (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
        (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ∧
      ¬ ∃ N : ℝ, ∀ t ≤ (0 : ℝ),
        ‖(linearODEEvol negIdGen t 0).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))‖ ≤ N :=
  ⟨continuous_negIdGen, hasSummableTrichotomy_negIdGen,
    not_bdd_linearODEEvol_comp_proj_neg_negIdGen⟩
end BackwardBoundErratumCounterexample

/-! ### 4. Intended-domain 2D hyperbolic saddle non-vacuity witness -/

section NonVacuityWitness

/-- Orthogonal projection onto the first coordinate of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def saddleProj : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
lemma saddleProj_def : saddleProj =
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := rfl
@[simp, grind =] lemma saddleProj_apply (v : EuclideanSpace ℝ (Fin 2)) :
    saddleProj v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

/-- Orthogonal projection onto the second coordinate of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def saddleProjComp :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
lemma saddleProjComp_def : saddleProjComp =
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := rfl
@[simp, grind =] lemma saddleProjComp_apply (v : EuclideanSpace ℝ (Fin 2)) :
    saddleProjComp v = v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

/-- Constant 2-dimensional hyperbolic saddle generator $\mathrm{diag}(-1, 1)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def saddleGen (_ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  saddleProjComp - saddleProj
lemma saddleGen_def (t : ℝ) : saddleGen t = saddleProjComp - saddleProj := rfl

/-- Continuity of `saddleGen`. -/
theorem continuous_saddleGen : Continuous saddleGen := continuous_const

private lemma saddleProj_add_comp :
    saddleProj + saddleProjComp = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v i; fin_cases i <;>
    simp [saddleProj, saddleProjComp, EuclideanSpace.single]

private lemma id_sub_saddleProj :
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - saddleProj = saddleProjComp :=
  sub_eq_of_eq_add' saddleProj_add_comp.symm

private lemma saddleProj_comp_self : saddleProj.comp saddleProj = saddleProj := by
  ext v i; fin_cases i <;> simp [saddleProj, EuclideanSpace.single]

private lemma saddleProjComp_comp_self :
    saddleProjComp.comp saddleProjComp = saddleProjComp := by
  ext v i; fin_cases i <;> simp [saddleProjComp, EuclideanSpace.single]

private lemma saddleProj_comp_saddleProjComp : saddleProj.comp saddleProjComp = 0 := by
  ext v i; fin_cases i <;> simp [saddleProj, saddleProjComp, EuclideanSpace.single]

private lemma saddleProjComp_comp_saddleProj : saddleProjComp.comp saddleProj = 0 := by
  ext v i; fin_cases i <;> simp [saddleProj, saddleProjComp, EuclideanSpace.single]

private lemma norm_saddleProj_le : ‖saddleProj‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, saddleProj_apply, norm_smul, Real.norm_eq_abs,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0, mul_one]
    exact (Real.norm_eq_abs (v 0)).symm.trans_le (PiLp.norm_apply_le v 0)

private lemma norm_saddleProjComp_le : ‖saddleProjComp‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]
    change ‖v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ≤ ‖v‖
    rw [norm_smul, Real.norm_eq_abs,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1, mul_one]
    exact (Real.norm_eq_abs (v 1)).symm.trans_le (PiLp.norm_apply_le v 1)

/-- Explicit evolution family $T(t, s) = e^{-(t - s)} P_0 + e^{t - s} (\mathrm{Id} - P_0)$ of
`saddleGen`. -/
theorem linearODEEvol_saddleGen (t s : ℝ) :
    linearODEEvol saddleGen t s =
      Real.exp (-(t - s)) • saddleProj + Real.exp (t - s) • saddleProjComp := by
  have h_evol : IsLinearODEEvol saddleGen
      (fun τ σ ↦ Real.exp (-(τ - σ)) • saddleProj + Real.exp (τ - σ) • saddleProjComp) :=
    ⟨fun τ ↦ by simp [saddleProj_add_comp], fun τ σ ↦ by
      have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(r - σ))) (-Real.exp (-(τ - σ))) τ :=
        (((hasDerivAt_id τ).sub_const σ).fun_neg.exp).congr_deriv (by dsimp; ring)
      have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (r - σ)) (Real.exp (τ - σ)) τ :=
        (((hasDerivAt_id τ).sub_const σ).exp).congr_deriv (by dsimp; ring)
      refine ((hd1.smul_const saddleProj).add (hd2.smul_const saddleProjComp)).congr_deriv ?_
      rw [saddleGen_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, saddleProj_comp_self,
        saddleProjComp_comp_self, saddleProj_comp_saddleProjComp, saddleProjComp_comp_saddleProj]
      simp only [smul_zero, zero_add, add_zero, neg_smul]
      abel⟩
  exact congrFun (congrFun (h_evol.eq_linearODEEvol continuous_saddleGen).symm t) s

/-- `saddleGen` admits a global exponential dichotomy on $\mathbb{R}$ with constants $D = 1$,
$\lambda = 1$ and nontrivial rank-1 projection `saddleProj`. -/
theorem hasContExpDichotomyOnWith_saddleGen :
    HasContExpDichotomyOnWith Set.univ saddleGen (fun _ ↦ saddleProj) 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, fun _ _ ↦ by
      change saddleProj.comp saddleProj = saddleProj; exact saddleProj_comp_self,
    fun t _ s _ ↦ by
      rw [linearODEEvol_saddleGen, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul,
        saddleProj_comp_self, saddleProj_comp_saddleProjComp, saddleProjComp_comp_saddleProj,
        smul_zero, add_zero],
    fun t _ s _ _ ↦ by
      rw [linearODEEvol_saddleGen, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.smul_comp, saddleProj_comp_self, saddleProjComp_comp_saddleProj,
        smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
        neg_one_mul, one_mul]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) norm_saddleProj_le,
    fun t _ s _ _ ↦ by
      rw [id_sub_saddleProj, linearODEEvol_saddleGen, ContinuousLinearMap.add_comp,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp,
        saddleProj_comp_saddleProjComp, saddleProjComp_comp_self, smul_zero, zero_add,
        norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), neg_one_mul, one_mul,
        show t - s = -(s - t) by ring]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) norm_saddleProjComp_le⟩

/-- Intended-domain 2-dimensional non-vacuity witness: the hyperbolic saddle `saddleGen` on
`EuclideanSpace ℝ (Fin 2)` has a nontrivial projection (`saddleProj ≠ 0`, `saddleProj ≠ id`) and
simultaneously satisfies `AdmitsSummableDichotomyOn Set.univ`, `IsContHyersUlamStableUnique`,
`IsContHyersUlamStable`, and `AdmitsSummableTrichotomy`. -/
theorem saddleGen_nonvacuity :
    Continuous saddleGen ∧
      saddleProj ≠ 0 ∧
      saddleProj ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      AdmitsSummableDichotomyOn Set.univ saddleGen ∧
      IsContHyersUlamStableUnique saddleGen ∧
      IsContHyersUlamStable saddleGen ∧
      AdmitsSummableTrichotomy saddleGen := by
  have hdich : AdmitsSummableDichotomyOn Set.univ saddleGen :=
    ⟨fun _ ↦ saddleProj, _,
      hasContExpDichotomyOnWith_saddleGen.hasSummableDichotomyOnWith MeasurableSet.univ
        continuous_saddleGen⟩
  have hU : IsContHyersUlamStableUnique saddleGen :=
    (isContHyersUlamStableUnique_iff_admitsSummableDichotomyOn_univ continuous_saddleGen).mpr hdich
  have hHU : IsContHyersUlamStable saddleGen := hU.isContHyersUlamStable
  have htrich : AdmitsSummableTrichotomy saddleGen :=
    (isContHyersUlamStable_iff_admitsSummableTrichotomy continuous_saddleGen).mp hHU
  have hne0 : saddleProj ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      T (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) h0
    simp [saddleProj, EuclideanSpace.single] at h
  have hne1 : saddleProj ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun h1 ↦ by
    have h := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      T (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) h1
    simp [saddleProj, EuclideanSpace.single] at h
  exact ⟨continuous_saddleGen, hne0, hne1, hdich, hU, hHU, htrich⟩
end NonVacuityWitness

end Papers.arxiv_2401_04516
