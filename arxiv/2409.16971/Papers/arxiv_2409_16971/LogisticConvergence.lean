module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Zimeng Wang, Xiaoming Yuan,
   Hangrui Yue, "A Single-Loop Stochastic Proximal Quasi-Newton Method for Large-Scale Nonsmooth
   Convex Optimization", arXiv:2409.16971, https://arxiv.org/abs/2409.16971 (Journal of Machine
   Learning Research, 2026). Original paper copyright (c) 2026 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2409_16971.Convergence
public import Papers.arxiv_2409_16971.FastSSN
public import Papers.arxiv_2409_16971.SAGA

import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Data.EReal.Operations

/-!
# Subproblem Bridge and End-to-End `ℓ₁`-Regularized Logistic Regression Verification

Bridges the proximal quasi-Newton subproblem Eq. (3.1) / Eq. (5.1) of
Sections 2–4 to the simplified subproblem Eq. (5.2) and Algorithm 3 of Section 5,
establishes Assumption 4.1 for general `ℓ₂`-regularized logistic regression
datasets, and constructs a concrete `d = 2, n = 2` `ℓ₁`-regularized logistic regression problem on
a genuine infinite product probability space (`Measure.infinitePi`) that jointly instantiates
Algorithms 1–3, Proximal SAGA, and the fast compact L-BFGS Woodbury SSN solver in Song–Wang–Yuan–Yue
(`arXiv:2409.16971v3`, bundled source `arxiv.tex`), under standard Lean axioms.

## Main declarations

* **Subproblem bridge (Eq. (3.1) ↔ Eq. (5.1) ↔ Eq. (5.2))**:
  `Papers.«arxiv-2409.16971».isProper_mul_const`,
  `Papers.«arxiv-2409.16971».convex_epigraph_mul_const`,
  `Papers.«arxiv-2409.16971».lowerSemicontinuous_mul_const`,
  `Papers.«arxiv-2409.16971».isMinOn_subproblemObj_iff_eq_scaledProx`,
  `Papers.«arxiv-2409.16971».isMinOn_subproblemObj_iff_isMinOn_proxQuasiNewtonModel`,
  `Papers.«arxiv-2409.16971».ssnPrimal_eq_scaledProx_of_ssnGrad_eq_zero`.
* **Section 6 reformulation (Eq. (6.2) = Eq. (6.3)) & Assumption 4.1**:
  `Papers.«arxiv-2409.16971».compositeObj_logistic_elasticNet_eq`,
  `Papers.«arxiv-2409.16971».hasBoundedSubsampleHessian_logisticLoss`.
* **Concrete `d = 2, n = 2` `ℓ₁`-regularized logistic regression & `Measure.infinitePi` witness**:
  `Papers.«arxiv-2409.16971».logisticDemoFeat`, `Papers.«arxiv-2409.16971».logisticDemoLabel`,
  `Papers.«arxiv-2409.16971».logisticDemoComp`, `Papers.«arxiv-2409.16971».logisticDemoReg`,
  `Papers.«arxiv-2409.16971».hasBoundedSubsampleHessian_logisticDemo`,
  `Papers.«arxiv-2409.16971».existsUnique_min_logisticDemo_ne_zero`,
  `Papers.«arxiv-2409.16971».demoMeasure`, `Papers.«arxiv-2409.16971».demoFiltration`,
  `Papers.«arxiv-2409.16971».exists_logistic_l1_end_to_end_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Finset InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace
  unitInterval

namespace Papers.arxiv_2409_16971

/-! ### 1. Equivalence of Eq. (3.1), Eq. (5.1), and Eq. (5.2) -/

section ScalingPreservation

variable {ι : Type*}

/-- Positive real scaling preserves `TauCeti.IsProper`. -/
theorem isProper_mul_const {h : EuclideanSpace ℝ ι → EReal} (hh : TauCeti.IsProper h)
    {η : ℝ} (hη : 0 < η) : TauCeti.IsProper (fun z ↦ (η : EReal) * h z) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · intro hbot
    rcases eq_or_ne (h z) ⊥ with hz | hz
    · exact hh.ne_bot z hz
    · rcases eq_or_ne (h z) ⊤ with hzt | hzt
      · rw [hzt, EReal.coe_mul_top_of_pos hη] at hbot; exact top_ne_bot hbot
      · have hcoe : h z = ((h z).toReal : EReal) := (EReal.coe_toReal hzt hz).symm
        rw [hcoe, ← EReal.coe_mul] at hbot
        exact EReal.coe_ne_bot _ hbot
  · rcases hh.exists_ne_top with ⟨z₀, hz₀⟩
    refine ⟨z₀, ?_⟩
    have hcoe : h z₀ = ((h z₀).toReal : EReal) := (EReal.coe_toReal hz₀ (hh.ne_bot z₀)).symm
    rw [hcoe, ← EReal.coe_mul]
    exact EReal.coe_ne_top _

/-- Positive real scaling preserves convexity of the real epigraph. -/
theorem convex_epigraph_mul_const {h : EuclideanSpace ℝ ι → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2}) {η : ℝ} (hη : 0 < η) :
    Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | (η : EReal) * h p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  have hinv_pos : 0 < η⁻¹ := inv_pos.mpr hη
  have hdiv : ∀ (x : EuclideanSpace ℝ ι) (r : ℝ),
      (η : EReal) * h x ≤ (r : EReal) ↔ h x ≤ ((η⁻¹ * r : ℝ) : EReal) := by
    intro x r
    rcases eq_or_ne (h x) ⊥ with hbot | hbot
    · simp [hbot, EReal.coe_mul_bot_of_pos hη]
    · rcases eq_or_ne (h x) ⊤ with htop | htop
      · rw [htop, EReal.coe_mul_top_of_pos hη, top_le_iff, top_le_iff]
        exact ⟨fun h ↦ absurd h (EReal.coe_ne_top _), fun h ↦ absurd h (EReal.coe_ne_top _)⟩
      · have hcoe : h x = ((h x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
        rw [hcoe, ← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
        constructor
        · intro hle
          have := mul_le_mul_of_nonneg_left hle hinv_pos.le
          rwa [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at this
        · intro hle
          have := mul_le_mul_of_nonneg_left hle hη.le
          rwa [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at this
  have hmem := hconv (x := (p.1, η⁻¹ * p.2)) ((hdiv p.1 p.2).1 hp)
    (y := (q.1, η⁻¹ * q.2)) ((hdiv q.1 q.2).1 hq) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hmem
  rw [hdiv]
  convert hmem using 2
  ring

/-- Positive real scaling preserves lower semicontinuity of an `EReal`-valued function. -/
theorem lowerSemicontinuous_mul_const {h : EuclideanSpace ℝ ι → EReal}
    (hlsc : LowerSemicontinuous h) {η : ℝ} (hη : 0 < η) :
    LowerSemicontinuous (fun z ↦ (η : EReal) * h z) := by
  intro x y hy
  dsimp only at hy
  rcases eq_or_ne y ⊥ with rfl | hyb
  · have hx_ne_bot : ⊥ < h x := by
      rw [bot_lt_iff_ne_bot]
      intro hbot
      rw [hbot, EReal.coe_mul_bot_of_pos hη] at hy
      exact lt_irrefl _ hy
    filter_upwards [hlsc x ⊥ hx_ne_bot] with z hz
    have hz_ne_bot : h z ≠ ⊥ := bot_lt_iff_ne_bot.1 hz
    rw [gt_iff_lt, bot_lt_iff_ne_bot]
    intro hEq
    rcases eq_or_ne (h z) ⊤ with htop | htop
    · rw [htop, EReal.coe_mul_top_of_pos hη] at hEq; exact top_ne_bot hEq
    · rw [← EReal.coe_toReal htop hz_ne_bot, ← EReal.coe_mul] at hEq
      exact EReal.coe_ne_bot _ hEq
  · rcases eq_or_ne y ⊤ with rfl | hyt
    · exact absurd hy not_top_lt
    · have hycoe : y = (y.toReal : EReal) := (EReal.coe_toReal hyt hyb).symm
      rw [hycoe] at hy ⊢
      have hdiv_lt : ((η⁻¹ * y.toReal : ℝ) : EReal) < h x := by
        rcases eq_or_ne (h x) ⊥ with hbot | hbot
        · rw [hbot, EReal.coe_mul_bot_of_pos hη] at hy; exact absurd hy not_lt_bot
        · rcases eq_or_ne (h x) ⊤ with htop | htop
          · rw [htop]; exact EReal.coe_lt_top _
          · rw [gt_iff_lt, ← EReal.coe_toReal htop hbot, ← EReal.coe_mul,
              EReal.coe_lt_coe_iff] at hy
            rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]
            have := mul_lt_mul_of_pos_left hy (inv_pos.2 hη)
            rwa [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at this
      filter_upwards [hlsc x ((η⁻¹ * y.toReal : ℝ) : EReal) hdiv_lt] with z hz
      rcases eq_or_ne (h z) ⊥ with hbot | hbot
      · rw [hbot] at hz; exact absurd hz not_lt_bot
      · rcases eq_or_ne (h z) ⊤ with htop | htop
        · rw [htop, EReal.coe_mul_top_of_pos hη]; exact EReal.coe_lt_top _
        · rw [gt_iff_lt, ← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hz
          rw [gt_iff_lt, ← EReal.coe_toReal htop hbot, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
          have := mul_lt_mul_of_pos_left hz hη
          rwa [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at this

end ScalingPreservation

section SubproblemBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma subproblemObj_eq_mul_variableMetricProxObj {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {η : ℝ} (hη : 0 < η) (h : EuclideanSpace ℝ ι → EReal) (x_k v_k z : EuclideanSpace ℝ ι) :
    let u : EuclideanSpace ℝ ι := x_k - η • B⁻¹.toEuclideanLin v_k
    let c : ℝ := (1 / 2 : ℝ) * ⟪x_k, B.toEuclideanLin x_k⟫_ℝ - η * ⟪v_k, x_k⟫_ℝ +
      (η ^ 2 / 2) * ⟪v_k, B⁻¹.toEuclideanLin v_k⟫_ℝ
    (η : EReal) * TauCeti.variableMetricProxObj (η⁻¹ • B) h u z =
      subproblemObj B (η • v_k - B.toEuclideanLin x_k) (fun w ↦ (η : EReal) * h w) z +
        (c : EReal) := by
  intro u c
  have hsymm : B.IsSymm := hB.isHermitian.isSymm
  have hBBinv : B.toEuclideanLin (B⁻¹.toEuclideanLin v_k) = v_k := by
    let _ : Invertible B := hB.isUnit.invertible
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hcomm : ∀ a b : EuclideanSpace ℝ ι,
      ⟪a, B.toEuclideanLin b⟫_ℝ = ⟪b, B.toEuclideanLin a⟫_ℝ := fun a b ↦ by
    have hdot : ∀ p q : EuclideanSpace ℝ ι,
        ⟪p, B.toEuclideanLin q⟫_ℝ = p.ofLp ⬝ᵥ (B *ᵥ q.ofLp) := fun p q ↦ by
      simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hdot, hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, dotProduct_comm]
  have hquad : η * ((1 / 2 : ℝ) * Matrix.weightedNorm (η⁻¹ • B) (z - u) ^ 2) =
      (⟪η • v_k - B.toEuclideanLin x_k, z⟫_ℝ + (1 / 2 : ℝ) * ⟪z, B.toEuclideanLin z⟫_ℝ) + c := by
    have hpd : (η⁻¹ • B).PosSemidef := hB.posSemidef.smul (inv_nonneg.mpr hη.le)
    rw [Matrix.weightedNorm_sq_of_posSemidef hpd, map_smul, LinearMap.smul_apply,
      real_inner_smul_right]
    have hmul : η * ((1 / 2 : ℝ) * (η⁻¹ * ⟪z - u, B.toEuclideanLin (z - u)⟫_ℝ)) =
        (1 / 2 : ℝ) * ⟪z - u, B.toEuclideanLin (z - u)⟫_ℝ := by
      field_simp [hη.ne']
    rw [hmul]
    have hzu : z - u = (z - x_k) + η • B⁻¹.toEuclideanLin v_k := by dsimp only [u]; abel
    rw [hzu, map_add, map_smul, hBBinv, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      hcomm (B⁻¹.toEuclideanLin v_k) (z - x_k), hBBinv, map_sub, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_sub_left, inner_sub_left, real_inner_smul_left,
      hcomm x_k z, real_inner_comm v_k (B⁻¹.toEuclideanLin v_k),
      real_inner_comm (B.toEuclideanLin x_k) z, real_inner_comm v_k z, real_inner_comm v_k x_k]
    dsimp only [c]; ring
  rw [TauCeti.variableMetricProxObj_def, subproblemObj_def]
  rcases eq_or_ne (h z) ⊥ with hbot | hbot
  · simp [hbot, EReal.coe_mul_bot_of_pos hη]
  · rcases eq_or_ne (h z) ⊤ with htop | htop
    · rw [htop, EReal.top_add_coe, EReal.coe_mul_top_of_pos hη, EReal.coe_add_top,
        EReal.top_add_coe]
    · have hcoe : h z = ((h z).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
      rw [hcoe, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
        ← EReal.coe_add, mul_add, hquad]
      congr 1; ring

/-- Exact equivalence between the simplified proximal quasi-Newton subproblem and the
variable-metric proximal operator: for `B.PosDef`, `0 < η`, and proper convex l.s.c. `h`, `z`
minimizes `subproblemObj B (η • v_k - B x_k) (η • h)` globally iff
`z = scaledProx B η h (x_k - η B⁻¹ v_k)`. -/
theorem isMinOn_subproblemObj_iff_eq_scaledProx {B : Matrix ι ι ℝ} (hB : B.PosDef) {η : ℝ}
    (hη : 0 < η) {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (x_k v_k z : EuclideanSpace ℝ ι) :
    IsMinOn (subproblemObj B (η • v_k - B.toEuclideanLin x_k) (fun w ↦ (η : EReal) * h w))
        Set.univ z ↔
      z = scaledProx B η h (x_k - η • B⁻¹.toEuclideanLin v_k) := by
  set u := x_k - η • B⁻¹.toEuclideanLin v_k
  set c : ℝ := (1 / 2 : ℝ) * ⟪x_k, B.toEuclideanLin x_k⟫_ℝ - η * ⟪v_k, x_k⟫_ℝ +
    (η ^ 2 / 2) * ⟪v_k, B⁻¹.toEuclideanLin v_k⟫_ℝ
  have hM : (η⁻¹ • B).PosDef := hB.smul (inv_pos.2 hη)
  have hmem_iff : z = scaledProx B η h u ↔
      z ∈ TauCeti.variableMetricProxSet (η⁻¹ • B) h u := by
    rw [scaledProx_def]
    constructor
    · rintro rfl
      exact TauCeti.variableMetricProx_mem_variableMetricProxSet hM hh_prop hh_conv hh_lsc u
    · intro hz
      exact TauCeti.eq_variableMetricProx_of_mem_variableMetricProxSet hM hh_prop hh_conv hh_lsc hz
  rw [hmem_iff, TauCeti.mem_variableMetricProxSet_iff, isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  have hmul_iff : ∀ a b : EReal, a ≤ b ↔ (η : EReal) * a ≤ (η : EReal) * b := by
    intro a b
    constructor
    · intro hab
      exact mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.2 hη.le)
    · intro hab
      have hinv := mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.2 (inv_pos.2 hη).le)
      have hcancel : ∀ t : EReal, ((η⁻¹ : ℝ) : EReal) * ((η : EReal) * t) = t := fun t ↦ by
        rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hη.ne', EReal.coe_one, one_mul]
      rwa [hcancel a, hcancel b] at hinv
  have hadd_iff : ∀ a b : EReal, a ≤ b ↔ a + (c : EReal) ≤ b + (c : EReal) := fun a b ↦ by
    constructor
    · intro hab; exact add_le_add_left hab _
    · intro hab
      have hsub := add_le_add_left hab ((-c : ℝ) : EReal)
      have hcancel : ∀ t : EReal, t + (c : EReal) + ((-c : ℝ) : EReal) = t := fun t ↦ by
        rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
      rwa [hcancel a, hcancel b] at hsub
  rw [hadd_iff (subproblemObj B (η • v_k - B.toEuclideanLin x_k) (fun w ↦ (η : EReal) * h w) z),
    ← subproblemObj_eq_mul_variableMetricProxObj hB hη h x_k v_k z,
    ← subproblemObj_eq_mul_variableMetricProxObj hB hη h x_k v_k w, ← hmul_iff]

/-- Direct equivalence between the simplified subproblem Eq. (5.2) and the original
proximal quasi-Newton subproblem Eq. (3.1) / Eq. (5.1) (`arxiv.tex:829-840`). -/
theorem isMinOn_subproblemObj_iff_isMinOn_proxQuasiNewtonModel {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {η : ℝ} (hη : 0 < η) {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (x_k v_k z : EuclideanSpace ℝ ι) :
    IsMinOn (subproblemObj B (η • v_k - B.toEuclideanLin x_k) (fun w ↦ (η : EReal) * h w))
        Set.univ z ↔
      IsMinOn (proxQuasiNewtonModel B η v_k x_k h) Set.univ z := by
  rw [isMinOn_subproblemObj_iff_eq_scaledProx hB hη hh_prop hh_conv hh_lsc x_k v_k z,
    isMinOn_proxQuasiNewtonModel_iff_eq_scaledProx hB hη hh_prop hh_conv hh_lsc v_k x_k z]

/-- End-to-end dual SSN primal recovery bridge: at any dual stationary point
`ssnGrad B α (η • v_k - B x_k) (η • h) lam = 0`, the dual semismooth Newton primal iterate
`ssnPrimal B α (η • v_k - B x_k) lam` equals the exact proximal quasi-Newton update
`scaledProx B η h (x_k - η • B⁻¹ v_k)`. -/
theorem ssnPrimal_eq_scaledProx_of_ssnGrad_eq_zero {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {α η : ℝ} (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (hη : 0 < η)
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (x_k v_k lam : EuclideanSpace ℝ ι) :
    ssnGrad B α (η • v_k - B.toEuclideanLin x_k) (fun w ↦ (η : EReal) * h w) lam = 0 ↔
      ssnPrimal B α (η • v_k - B.toEuclideanLin x_k) lam =
        scaledProx B η h (x_k - η • B⁻¹.toEuclideanLin v_k) := by
  have hθ_prop := isProper_mul_const hh_prop hη
  have hθ_conv := convex_epigraph_mul_const hh_conv hη
  have hθ_lsc := lowerSemicontinuous_mul_const hh_lsc hη
  rw [← isMinOn_subproblemObj_iff_eq_scaledProx hB hη hh_prop hh_conv hh_lsc x_k v_k]
  exact ssnGrad_eq_zero_iff_isMinOn_subproblemObj hBα hα _ hθ_prop hθ_conv hθ_lsc lam

end SubproblemBridge

/-! ### 2. Assumption 4.1 (`HasBoundedSubsampleHessian`) for Logistic Regression -/

section LogisticBoundedHessian

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Exact algebraic equivalence between the elastic-net regularized logistic regression formulation
Eq. (6.2) (moving `(μ / 2) ‖x‖²` into the nonsmooth regularizer alongside `λ ‖x‖₁`)
and the strongly convex smooth + `ℓ₁` splitting Eq. (6.3) (`arxiv.tex:1175-1196`). -/
theorem compositeObj_logistic_elasticNet_eq [NeZero n] (a : Fin n → EuclideanSpace ℝ ι)
    (b : Fin n → ℝ) (μ lam : ℝ) (x : EuclideanSpace ℝ ι) :
    compositeObj (avgObj (fun i ↦ logisticLoss (a i) (b i) 0))
        (fun z ↦ (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) + l1Regularizer lam z) x =
      compositeObj (avgObj (fun i ↦ logisticLoss (a i) (b i) μ)) (l1Regularizer lam) x := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have havg : avgObj (fun i ↦ logisticLoss (a i) (b i) 0) x + (μ / 2) * ‖x‖ ^ 2 =
      avgObj (fun i ↦ logisticLoss (a i) (b i) μ) x := by
    simp only [avgObj_def, logisticLoss_def, zero_div, zero_mul, add_zero, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    field_simp [hn]
  rw [compositeObj_def, compositeObj_def, ← add_assoc, ← EReal.coe_add, havg]

/-- Uniform subsampled Hessian bounds for `ℓ₂`-regularized logistic regression: for any dataset
`(a : Fin n → EuclideanSpace ℝ ι, b : Fin n → ℝ)`, `0 < μ`, and `0 ≤ M` with
`∀ i, ‖a i‖ ^ 2 ≤ M`, the component losses `logisticLoss (a i) (b i) μ` satisfy
`HasBoundedSubsampleHessian` with lower bound `μ` and sharp upper bound `(1 / 4) * M + μ`. -/
theorem hasBoundedSubsampleHessian_logisticLoss (a : Fin n → EuclideanSpace ℝ ι)
    (b : Fin n → ℝ) {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M) (ha : ∀ i : Fin n, ‖a i‖ ^ 2 ≤ M) :
    HasBoundedSubsampleHessian (fun i ↦ logisticLoss (a i) (b i) μ) μ ((1 / 4 : ℝ) * M + μ) := by
  have hC2 : ∀ i : Fin n, ContDiff ℝ 2 (logisticLoss (a i) (b i) μ) :=
    fun i ↦ contDiff_logisticLoss (a i) (b i) μ
  refine ⟨hμ, by positivity, hC2, fun S hS x ↦ ?_⟩
  rw [hessianMatrix_subsampleObj hC2 S x]
  have hcard : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.2 hS.card_pos
  have hinv_nn : 0 ≤ (#S : ℝ)⁻¹ := inv_nonneg.2 hcard.le
  constructor
  · have hsum_ge : (#S : ℝ) • (μ • (1 : Matrix ι ι ℝ)) ≤
        ∑ i ∈ S, Optimization.hessianMatrix (logisticLoss (a i) (b i) μ) x := by
      have hconst : (#S : ℝ) • (μ • (1 : Matrix ι ι ℝ)) = ∑ _i ∈ S, μ • (1 : Matrix ι ι ℝ) := by
        rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
      rw [hconst]
      exact Finset.sum_le_sum fun i _ ↦ loewner_le_hessianMatrix_logisticLoss (a i) (b i) μ x
    have hsm : (#S : ℝ)⁻¹ • ((#S : ℝ) • (μ • (1 : Matrix ι ι ℝ))) ≤
        (#S : ℝ)⁻¹ • ∑ i ∈ S, Optimization.hessianMatrix (logisticLoss (a i) (b i) μ) x := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.1 hsum_ge).smul hinv_nn
    rwa [smul_smul, inv_mul_cancel₀ hcard.ne', one_smul] at hsm
  · have hsum_le : ∑ i ∈ S, Optimization.hessianMatrix (logisticLoss (a i) (b i) μ) x ≤
        (#S : ℝ) • (((1 / 4 : ℝ) * M + μ) • (1 : Matrix ι ι ℝ)) := by
      have hconst : (#S : ℝ) • (((1 / 4 : ℝ) * M + μ) • (1 : Matrix ι ι ℝ)) =
          ∑ _i ∈ S, ((1 / 4 : ℝ) * M + μ) • (1 : Matrix ι ι ℝ) := by
        rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
      rw [hconst]
      refine Finset.sum_le_sum fun i _ ↦
        (hessianMatrix_logisticLoss_le_loewner (a i) (b i) μ x).trans ?_
      rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (by linarith [ha i])
    have hsm : (#S : ℝ)⁻¹ • ∑ i ∈ S, Optimization.hessianMatrix (logisticLoss (a i) (b i) μ) x ≤
        (#S : ℝ)⁻¹ • ((#S : ℝ) • (((1 / 4 : ℝ) * M + μ) • (1 : Matrix ι ι ℝ))) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.1 hsum_le).smul hinv_nn
    rwa [smul_smul, inv_mul_cancel₀ hcard.ne', one_smul] at hsm

end LogisticBoundedHessian

/-! ### 3. Concrete `d = 2, n = 2` `ℓ₁`-Regularized Logistic Regression & `Measure.infinitePi` -/

section ConcreteEndToEnd

/-- Two orthogonal unit feature vectors `a₀ = (1, 0)`, `a₁ = (0, 1)` in `ℝ²`. -/
@[expose]
def logisticDemoFeat : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Binary labels `b₀ = 1`, `b₁ = 0`. -/
@[expose]
def logisticDemoLabel : Fin 2 → ℝ := ![1, 0]

/-- Component losses `f_i(x) = logisticLoss (a_i) (b_i) 1 x` for `i : Fin 2`. -/
@[expose]
def logisticDemoComp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun i ↦ logisticLoss (logisticDemoFeat i) (logisticDemoLabel i) 1

/-- Nonsmooth `ℓ₁` regularizer `(1 / 8) * ‖x‖₁` on `ℝ²`. -/
@[expose]
def logisticDemoReg : EuclideanSpace ℝ (Fin 2) → EReal :=
  l1Regularizer (1 / 8)

/-- `logisticDemoComp` satisfies `HasBoundedSubsampleHessian` with `μ = 1` and `L = 5 / 4`. -/
theorem hasBoundedSubsampleHessian_logisticDemo :
    HasBoundedSubsampleHessian logisticDemoComp 1 (5 / 4) := by
  have hnorm : ∀ i : Fin 2, ‖logisticDemoFeat i‖ ^ 2 ≤ (1 : ℝ) := fun i ↦ by
    fin_cases i <;>
      simp [logisticDemoFeat, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h := hasBoundedSubsampleHessian_logisticLoss logisticDemoFeat logisticDemoLabel
    zero_lt_one zero_le_one hnorm
  have h54 : (1 / 4 : ℝ) * 1 + 1 = 5 / 4 := by norm_num
  rw [h54] at h
  exact h

/-- The `d = 2, n = 2` `ℓ₁`-regularized logistic regression objective admits a unique global
minimizer `xStar`, and `xStar ≠ 0`. -/
theorem existsUnique_min_logisticDemo_ne_zero :
    ∃! xStar : EuclideanSpace ℝ (Fin 2),
      IsMinOn (compositeObj (avgObj logisticDemoComp) logisticDemoReg) Set.univ xStar ∧
      xStar ≠ 0 := by
  have hh_prop := isProper_l1Regularizer (ι := Fin 2) (1 / 8)
  have hh_conv := convex_epigraph_l1Regularizer (ι := Fin 2) (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hh_lsc := lowerSemicontinuous_l1Regularizer (ι := Fin 2) (1 / 8)
  obtain ⟨xStar, hmin, huniq⟩ :=
    hasBoundedSubsampleHessian_logisticDemo.existsUnique_isMinOn_avg hh_prop hh_conv hh_lsc
  have hne : xStar ≠ 0 := by
    intro h0
    rw [h0] at hmin
    have hsub := neg_avgGrad_mem_subdifferential_of_isMinOn
      (g_comp := fun i ↦ gradient (logisticDemoComp i))
      (fun i ↦ (hasBoundedSubsampleHessian_logisticDemo.strongConvexOn_comp i).convexOn
        (fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)))
      (fun i ↦ hasBoundedSubsampleHessian_logisticDemo.hasLipschitzGrad_comp i)
      hh_prop hh_conv hmin
    have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin 2))) hsub (x' := WithLp.toLp 2 ![1, 0]) (EReal.coe_ne_top _)
    have hgrad0 : gradient (logisticDemoComp 0) 0 = (-1 / 2 : ℝ) • WithLp.toLp 2 ![1, 0] := by
      dsimp only [logisticDemoComp]
      rw [(hasGradientAt_logisticLoss _ _ _ _).gradient]
      ext j
      fin_cases j <;> simp [logisticDemoFeat, logisticDemoLabel, sigmoid_def]
      norm_num
    have hgrad1 : gradient (logisticDemoComp 1) 0 = (1 / 2 : ℝ) • WithLp.toLp 2 ![0, 1] := by
      dsimp only [logisticDemoComp]
      rw [(hasGradientAt_logisticLoss _ _ _ _).gradient]
      ext j
      fin_cases j <;> simp [logisticDemoFeat, logisticDemoLabel, sigmoid_def]
      norm_num
    rw [innerₗ_apply_apply, sub_zero, inner_neg_right, avgGrad_def, Fin.sum_univ_two,
      hgrad0, hgrad1] at hineq
    simp only [l1Regularizer_def, EReal.toReal_coe, Fin.sum_univ_two, PiLp.zero_apply, abs_zero,
      add_zero, mul_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, abs_one,
      PiLp.inner_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial, Nat.cast_ofNat] at hineq
    norm_num at hineq
  exact ⟨xStar, ⟨hmin, hne⟩, fun y hy ↦ huniq y hy.1⟩

/-- Product sample space `ℕ → Fin 2 × Bool` carrying i.i.d. `(idx_k, refresh_k)` draws. -/
abbrev DemoSpace := ℕ → Fin 2 × Bool

/-- Uniform probability measure on `Fin 2` via `bernoulliMeasure 0 1 (1 / 2)`. -/
@[expose]
def demoIdxMeasure : Measure (Fin 2) :=
  bernoulliMeasure (0 : Fin 2) 1 ⟨1 / 2, by norm_num, by norm_num⟩

/-- Single-step product distribution on `Fin 2 × Bool` (uniform `Fin 2` and `Bernoulli(p)`). -/
@[expose]
def demoStepMeasure (p : I) : Measure (Fin 2 × Bool) :=
  demoIdxMeasure.prod (bernoulliMeasure true false p)

/-- Infinite i.i.d. product probability measure on `DemoSpace = ℕ → Fin 2 × Bool`. -/
@[expose]
def demoMeasure (p : I) : Measure DemoSpace :=
  Measure.infinitePi fun _ : ℕ ↦ demoStepMeasure p

/-- Natural filtration `ℱ_k = σ(ω_0, …, ω_{k-1})` on `DemoSpace`. -/
@[expose]
def demoFiltration : Filtration ℕ (inferInstance : MeasurableSpace DemoSpace) where
  seq k := ⨆ (j : ℕ) (_ : j < k), MeasurableSpace.comap (fun ω : DemoSpace ↦ ω j) inferInstance
  mono' _ _ hmn := iSup₂_mono' fun j hj ↦ ⟨j, lt_of_lt_of_le hj hmn, le_rfl⟩
  le' _ := iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le

/-- Step-`k` uniform index draw on `DemoSpace`. -/
@[expose]
def demoIdx (k : ℕ) (ω : DemoSpace) : Fin 2 := (ω k).1

/-- Step-`k` Bernoulli refresh coin flip on `DemoSpace`. -/
@[expose]
def demoRefresh (k : ℕ) (ω : DemoSpace) : Bool := (ω k).2

private lemma isProbabilityMeasure_demoIdxMeasure : IsProbabilityMeasure demoIdxMeasure := by
  dsimp only [demoIdxMeasure]; infer_instance

private lemma isProbabilityMeasure_demoStepMeasure (p : I) :
    IsProbabilityMeasure (demoStepMeasure p) := by
  have := isProbabilityMeasure_demoIdxMeasure
  dsimp only [demoStepMeasure]; infer_instance

private lemma isProbabilityMeasure_demoMeasure (p : I) :
    IsProbabilityMeasure (demoMeasure p) := by
  have := isProbabilityMeasure_demoStepMeasure p
  dsimp only [demoMeasure]; infer_instance

private lemma demoMeasure_idx_eq (p : I) (k : ℕ) (j : Fin 2) :
    demoMeasure p (demoIdx k ⁻¹' {j}) = ((2 : ℕ) : ENNReal)⁻¹ := by
  have := isProbabilityMeasure_demoIdxMeasure
  have := isProbabilityMeasure_demoStepMeasure p
  have hpre : demoIdx k ⁻¹' {j} = (fun ω : DemoSpace ↦ ω k) ⁻¹' ({j} ×ˢ Set.univ) := by
    ext ω; simp [demoIdx]
  rw [hpre, ← Measure.map_apply (measurable_pi_apply k) (.prod (measurableSet_singleton j) .univ),
    demoMeasure, Measure.infinitePi_map_eval, demoStepMeasure, Measure.prod_prod, measure_univ,
    mul_one]
  have h2inv : ((2 : ℕ) : ENNReal)⁻¹ = ((2⁻¹ : ℝ≥0) : ENNReal) := by
    rw [ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]; norm_num
  fin_cases j
  · change demoIdxMeasure {0} = ((2 : ℕ) : ENNReal)⁻¹
    rw [demoIdxMeasure,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (Set.mem_singleton 0)
        (by decide), h2inv]
    congr 1
    apply NNReal.eq
    change (1 / 2 : ℝ) = (2 : ℝ)⁻¹
    norm_num
  · change demoIdxMeasure {1} = ((2 : ℕ) : ENNReal)⁻¹
    rw [demoIdxMeasure,
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by decide)
        (Set.mem_singleton 1), h2inv]
    congr 1
    apply NNReal.eq
    change (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹
    norm_num

private lemma demoMeasure_refresh_eq (p : I) (k : ℕ) :
    demoMeasure p (demoRefresh k ⁻¹' {true}) = ENNReal.ofReal (p : ℝ) := by
  have := isProbabilityMeasure_demoIdxMeasure
  have := isProbabilityMeasure_demoStepMeasure p
  have hpre : demoRefresh k ⁻¹' {true} = (fun ω : DemoSpace ↦ ω k) ⁻¹' (Set.univ ×ˢ {true}) := by
    ext ω; simp [demoRefresh]
  rw [hpre, ← Measure.map_apply (measurable_pi_apply k) (.prod .univ (measurableSet_singleton _)),
    demoMeasure, Measure.infinitePi_map_eval, demoStepMeasure, Measure.prod_prod, measure_univ,
    one_mul, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp),
    ENNReal.ofReal_eq_coe_nnreal p.2.1]
  congr 1

private lemma demo_indep_eval (p : I) (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : DemoSpace ↦ ω k) inferInstance)
      (demoFiltration k) (demoMeasure p) := by
  have := isProbabilityMeasure_demoStepMeasure p
  have := isProbabilityMeasure_demoMeasure p
  have hiIndep : iIndepFun (fun j (ω : DemoSpace) ↦ ω j) (demoMeasure p) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun j ↦ measurable_pi_apply j)]
    have hmap : (demoMeasure p).map (fun (ω : DemoSpace) (j : ℕ) ↦ ω j) = demoMeasure p :=
      Measure.map_id
    rw [hmap]
    dsimp only [demoMeasure]
    congr 1
    funext j
    exact (Measure.infinitePi_map_eval (fun _ : ℕ ↦ demoStepMeasure p) j).symm
  have hind := indep_iSup_of_disjoint (μ := demoMeasure p)
    (m := fun j ↦ MeasurableSpace.comap (fun ω : DemoSpace ↦ ω j) inferInstance)
    (fun j ↦ (measurable_pi_apply j).comap_le) hiIndep
    (S := {k}) (T := {j : ℕ | j < k}) (Set.disjoint_singleton_left.2 (lt_irrefl k))
  simpa only [iSup_singleton, demoFiltration, Set.mem_ofPred_eq] using hind

private lemma demo_prefix_measurable (k : ℕ) :
    Measurable[demoFiltration k] (fun (ω : DemoSpace) (j : Fin k) ↦ ω j.1) := by
  rw [@measurable_pi_iff DemoSpace (Fin k) (fun _ ↦ Fin 2 × Bool) (demoFiltration k) _ _]
  intro j s hs
  exact le_iSup₂ (f := fun (i : ℕ) (_ : i < k) ↦
    MeasurableSpace.comap (fun ω : DemoSpace ↦ ω i) inferInstance) j.1 j.2 _ ⟨s, hs, rfl⟩

private lemma stronglyMeasurable_of_prefix {E : Type*} [TopologicalSpace E] {k : ℕ}
    {f : DemoSpace → E}
    (hf : ∃ g : (Fin k → Fin 2 × Bool) → E, ∀ ω, f ω = g (fun j : Fin k ↦ ω j.1)) :
    StronglyMeasurable[demoFiltration k] f := by
  classical
  obtain ⟨g, hg⟩ := hf
  refine ⟨fun _ ↦ @SimpleFunc.mk DemoSpace (demoFiltration k) E f
      (fun y ↦ by
        have hpre : f ⁻¹' {y} =
            (fun (ω : DemoSpace) (j : Fin k) ↦ ω j.1) ⁻¹' (g ⁻¹' {y}) := by
          ext ω; simp [hg ω]
        rw [hpre]
        exact demo_prefix_measurable k .of_discrete)
      ((Set.finite_range g).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨_, (hg ω).symm⟩)),
    fun _ ↦ tendsto_const_nhds⟩

private lemma spbfgsIter_factors {η : ℝ} {r l : ℕ} {x₀ : EuclideanSpace ℝ (Fin 2)} :
    ∀ k : ℕ, ∃ g : (Fin k → Fin 2 × Bool) → SpbfgsState (Fin 2),
      ∀ ω : DemoSpace,
        spbfgsIter logisticDemoComp (fun i ↦ gradient (logisticDemoComp i)) logisticDemoReg
          η r l x₀ demoIdx demoRefresh (fun _ _ ↦ Finset.univ) k ω =
          g (fun j : Fin k ↦ ω j.1)
  | 0 => ⟨fun _ ↦ { x := x₀, w := x₀, B := 1, xBarPrev := 0, blockSum := 0, pairs := [] },
      fun _ ↦ rfl⟩
  | k + 1 => by
      obtain ⟨g, hg⟩ := spbfgsIter_factors (η := η) (r := r) (l := l) (x₀ := x₀) k
      refine ⟨fun c ↦ spbfgsStep logisticDemoComp (fun i ↦ gradient (logisticDemoComp i))
          logisticDemoReg η r l k (c (Fin.last k)).1 (c (Fin.last k)).2 Finset.univ
          (g fun j : Fin k ↦ c j.castSucc), fun ω ↦ ?_⟩
      rw [spbfgsIter_succ, hg ω]; rfl

private lemma plsvrgIter_factors {η : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} :
    ∀ k : ℕ, ∃ g : (Fin k → Fin 2 × Bool) →
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ∀ ω : DemoSpace,
        plsvrgIter (fun i ↦ gradient (logisticDemoComp i)) logisticDemoReg
          η x₀ demoIdx demoRefresh k ω = g (fun j : Fin k ↦ ω j.1)
  | 0 => ⟨fun _ ↦ (x₀, x₀), fun _ ↦ rfl⟩
  | k + 1 => by
      obtain ⟨g, hg⟩ := plsvrgIter_factors (η := η) (x₀ := x₀) k
      refine ⟨fun c ↦ plsvrgStep (fun i ↦ gradient (logisticDemoComp i)) logisticDemoReg η
          (c (Fin.last k)).1 (c (Fin.last k)).2 (g fun j : Fin k ↦ c j.castSucc), fun ω ↦ ?_⟩
      rw [plsvrgIter_succ, hg ω]; rfl

private lemma sagaIter_factors {η : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} :
    ∀ k : ℕ, ∃ g : (Fin k → Fin 2 × Bool) →
        EuclideanSpace ℝ (Fin 2) × (Fin 2 → EuclideanSpace ℝ (Fin 2)),
      ∀ ω : DemoSpace,
        sagaIter (fun i ↦ gradient (logisticDemoComp i)) logisticDemoReg
          (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) η demoIdx (fun _ ↦ x₀) k ω =
          g (fun j : Fin k ↦ ω j.1)
  | 0 => ⟨fun _ ↦ (x₀, fun _ ↦ x₀), fun _ ↦ rfl⟩
  | k + 1 => by
      obtain ⟨g, hg⟩ := sagaIter_factors (η := η) (x₀ := x₀) k
      refine ⟨fun c ↦
        let prev := g fun j : Fin k ↦ c j.castSucc
        (scaledProx (1 : Matrix (Fin 2) (Fin 2) ℝ) η logisticDemoReg
            (prev.1 - η • (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin
              (sagaGrad (fun i ↦ gradient (logisticDemoComp i))
                (c (Fin.last k)).1 prev.1 prev.2)),
          sagaRefUpdate (c (Fin.last k)).1 prev.1 prev.2), fun ω ↦ ?_⟩
      rw [sagaIter_succ, hg ω]; rfl

/-- End-to-end intended-domain verification on `d = 2, n = 2` `ℓ₁`-regularized logistic
regression: jointly instantiates on `DemoSpace = ℕ → Fin 2 × Bool` with `demoMeasure`:
1. unique nonzero minimizer `xStar ≠ 0` of `compositeObj (avgObj logisticDemoComp) logisticDemoReg`;
2. stochastic proximal L-BFGS (`spbfgsIter` with L-BFGS memory `l = 1` and compact L-BFGS updates)
   satisfying `spbfgs_linear_convergence` with strict contraction `(m₂ / m₁)^(1/r) * ρ < 1`;
3. proximal L-SVRG (`plsvrgIter`) satisfying `plsvrg_linear_convergence` and
   `plsvrg_iteration_complexity`;
4. proximal SAGA (`sagaIter`) satisfying `saga_linear_convergence_identity` with `ρ < 1`;
5. dual semismooth Newton, repaired shift threshold `repairedAlphaBar`, fast Woodbury primal and
   direction formulas, and exact `ℓ₁` diagonal `{0, 1}` generalized Jacobian. -/
theorem exists_logistic_l1_end_to_end_witness :
    let pI : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let μP : Measure DemoSpace := demoMeasure pI
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    ∃ (xStar : EuclideanSpace ℝ (Fin 2)),
      IsMinOn (compositeObj (avgObj logisticDemoComp) logisticDemoReg) Set.univ xStar ∧
      xStar ≠ 0 ∧
      -- (1) Algorithm 1 (spbfgsIter, L-BFGS memory l = 1) linear convergence:
      (∃ (m₁ m₂ A η : ℝ) (r : ℕ), 0 < m₁ ∧ m₁ ≤ 1 ∧ 1 ≤ m₂ ∧ 0 < η ∧ 0 < r ∧
        let ρ := max (1 - η * 1 / m₂)
          (8 * (5 / 4) * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - 1 / 2)
        let st := spbfgsIter logisticDemoComp (fun i ↦ gradient (logisticDemoComp i))
          logisticDemoReg η r 1 x₀ demoIdx demoRefresh (fun _ _ ↦ Finset.univ)
        0 < ρ ∧ ρ < 1 ∧ (m₂ / m₁) ^ (1 / (r : ℝ)) * ρ < 1 ∧
        ∀ k : ℕ,
          ∫ ω, spbfgsLyapunov logisticDemoComp logisticDemoReg xStar A η
              (st k ω).B (st k ω).x (st k ω).w ∂μP ≤
            ((m₂ / m₁) * ρ ^ r) ^ (k / r) *
              ∫ ω, spbfgsLyapunov logisticDemoComp logisticDemoReg xStar A η
                (st 0 ω).B (st 0 ω).x (st 0 ω).w ∂μP) ∧
      -- (2) Algorithm 2 (plsvrgIter) linear convergence and ε-iteration complexity:
      (let η₂ : ℝ := (10 * (5 / 4 : ℝ))⁻¹
        let xw := plsvrgIter (fun i ↦ gradient (logisticDemoComp i)) logisticDemoReg
          η₂ x₀ demoIdx demoRefresh
        (∀ k : ℕ,
          ∫ ω, spbfgsLyapunov logisticDemoComp logisticDemoReg xStar (10 * (5 / 4) / (1 / 2))
              η₂ 1 (xw k ω).1 (xw k ω).2 ∂μP ≤
            (max (1 - η₂ * 1) (1 - (1 / 2 : ℝ) / 5)) ^ k *
              ∫ ω, spbfgsLyapunov logisticDemoComp logisticDemoReg xStar (10 * (5 / 4) / (1 / 2))
                η₂ 1 (xw 0 ω).1 (xw 0 ω).2 ∂μP) ∧
        (∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ),
          10 * (1 / (1 / 2 : ℝ) + (5 / 4) / 1) * Real.log (1 / ε) ≤ (k : ℝ) →
          ∫ ω, spbfgsLyapunov logisticDemoComp logisticDemoReg xStar (10 * (5 / 4) / (1 / 2))
              η₂ 1 (xw k ω).1 (xw k ω).2 ∂μP ≤
            ε * ∫ ω, spbfgsLyapunov logisticDemoComp logisticDemoReg xStar
              (10 * (5 / 4) / (1 / 2)) η₂ 1 (xw 0 ω).1 (xw 0 ω).2 ∂μP)) ∧
      -- (3) Proximal SAGA (sagaIter) linear convergence with identity metric:
      (∃ (A_s η_s ρ_s : ℝ), 0 < A_s ∧ 0 < η_s ∧ 0 ≤ ρ_s ∧ ρ_s < 1 ∧
        let sw := sagaIter (fun i ↦ gradient (logisticDemoComp i)) logisticDemoReg
          (fun _ _ ↦ 1) η_s demoIdx (fun _ ↦ x₀)
        ∀ k : ℕ,
          ∫ ω, vrLyapunov (avgObj logisticDemoComp) logisticDemoReg xStar A_s η_s 1
              (sw k ω).1 (sagaXi (fun i ↦ gradient (logisticDemoComp i)) xStar (sw k ω).2) ∂μP ≤
            ρ_s ^ k * ∫ ω, vrLyapunov (avgObj logisticDemoComp) logisticDemoReg xStar A_s η_s 1
              (sw 0 ω).1 (sagaXi (fun i ↦ gradient (logisticDemoComp i)) xStar (sw 0 ω).2) ∂μP) ∧
      -- (4) Dual SSN + Woodbury + ℓ₁ diagonal Jacobian on a logistic L-BFGS matrix:
      (let s : Fin 1 → (Fin 2 → ℝ) := ![x₀.ofLp]
        let y : Fin 1 → (Fin 2 → ℝ) :=
          ![Optimization.hessianMatrix (avgObj logisticDemoComp) x₀ *ᵥ x₀.ofLp]
        let σ₀ : ℝ := Optimization.lbfgsInitScale (s 0) (y 0)
        let B : Matrix (Fin 2) (Fin 2) ℝ := Optimization.lbfgsCompact σ₀ s y
        let α : ℝ := repairedAlphaBar σ₀ s y / 2
        let η_s : ℝ := 1 / 10
        let v₀ : EuclideanSpace ℝ (Fin 2) := gradient (avgObj logisticDemoComp) x₀
        let g : EuclideanSpace ℝ (Fin 2) := η_s • v₀ - B.toEuclideanLin x₀
        let θ : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ (η_s : EReal) * logisticDemoReg z
        let U := Optimization.lbfgsCompactU σ₀ s y
        let J := Optimization.lbfgsShiftedJ σ₀ α s y
        let D := softThresholdGenJacobian (ι := Fin 2) (α⁻¹ * (η_s * (1 / 8)))
        0 < α ∧ (B - α • 1).PosDef ∧ IsUnit (Uᵀ * U - J) ∧
        (∀ lam : EuclideanSpace ℝ (Fin 2),
          ssnGrad B α g θ lam = 0 ↔
            ssnPrimal B α g lam = scaledProx B η_s logisticDemoReg
              (x₀ - η_s • B⁻¹.toEuclideanLin v₀)) ∧
        (∀ lam : EuclideanSpace ℝ (Fin 2),
          ssnPrimal B α g lam =
            (σ₀ - α)⁻¹ • ((lam - g) - (U * (Uᵀ * U - J)⁻¹ * Uᵀ).toEuclideanLin (lam - g))) ∧
        HasDiagZeroOneGenJacobian D ∧
        (∀ lam : EuclideanSpace ℝ (Fin 2),
          let C := ssnDiagMatrix σ₀ α D (-(α⁻¹ • lam))
          let v := ssnGrad B α g θ lam
          IsUnit (Uᵀ * C * U - (σ₀ - α) • (Uᵀ * U - J)) ∧
            ssnDirection B α g θ D lam =
              -(C.toEuclideanLin v -
                (C * U * (Uᵀ * C * U - (σ₀ - α) • (Uᵀ * U - J))⁻¹ * Uᵀ * C).toEuclideanLin v))) :=
  by
  intro pI μP x₀
  have : IsProbabilityMeasure μP := isProbabilityMeasure_demoMeasure pI
  have hH := hasBoundedSubsampleHessian_logisticDemo
  have hh_prop := isProper_l1Regularizer (ι := Fin 2) (1 / 8)
  have hh_conv := convex_epigraph_l1Regularizer (ι := Fin 2) (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hh_lsc := lowerSemicontinuous_l1Regularizer (ι := Fin 2) (1 / 8)
  obtain ⟨xStar, ⟨hmin, hxStar_ne⟩, _⟩ := existsUnique_min_logisticDemo_ne_zero
  have hidx_meas : ∀ k, Measurable (demoIdx k) :=
    fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have href_meas : ∀ k, Measurable (demoRefresh k) :=
    fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have hidx_ind : ∀ k, Indep (MeasurableSpace.comap (demoIdx k) inferInstance)
      (demoFiltration k) μP := fun k ↦
    indep_of_indep_of_le_left (demo_indep_eval pI k)
      (by
        change MeasurableSpace.comap (Prod.fst ∘ fun ω : DemoSpace ↦ ω k) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_fst.comap_le)
  have href_ind : ∀ k, Indep (MeasurableSpace.comap (demoRefresh k) inferInstance)
      (demoFiltration k) μP := fun k ↦
    indep_of_indep_of_le_left (demo_indep_eval pI k)
      (by
        change MeasurableSpace.comap (Prod.snd ∘ fun ω : DemoSpace ↦ ω k) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_snd.comap_le)
  have hidx_unif : ∀ k (j : Fin 2), μP (demoIdx k ⁻¹' {j}) = ((2 : ℕ) : ENNReal)⁻¹ :=
    fun k j ↦ demoMeasure_idx_eq pI k j
  have href_prob : ∀ k, μP (demoRefresh k ⁻¹' {true}) = ENNReal.ofReal (1 / 2 : ℝ) :=
    fun k ↦ demoMeasure_refresh_eq pI k
  refine ⟨xStar, hmin, hxStar_ne, ?_, ?_, ?_, ?_⟩
  · -- Part (1): Algorithm 1 (spbfgsIter with L-BFGS memory l = 1)
    obtain ⟨m₁, m₂, hm₁, hm₁1, h1m₂, hBbd⟩ := spbfgsIter_B_loewner_bounds (Ω := DemoSpace) hH 1
    have hm₁₂ : m₁ ≤ m₂ := hm₁1.trans h1m₂
    have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
    let A : ℝ := 8 * (5 / 4) * Real.sqrt m₂ / ((1 / 2) * m₁ * Real.sqrt m₁) + 1
    have hA : 8 * (5 / 4) * Real.sqrt m₂ / ((1 / 2) * m₁ * Real.sqrt m₁) < A := by
      dsimp only [A]; linarith
    let η : ℝ := min (m₁ / (5 / 4))
      (2 * m₁ * m₂ * Real.sqrt m₁ /
        (8 * (5 / 4) * m₂ * Real.sqrt m₂ + 2 * 1 * m₁ * Real.sqrt m₁ +
          A * (1 / 2) * m₁ * m₂ * Real.sqrt m₁))
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    set ρ : ℝ := max (1 - η * 1 / m₂)
      (8 * (5 / 4) * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - 1 / 2)
    obtain ⟨hρ_pos, hρ_lt⟩ := spbfgs_rho_mem_Ioo (μ := 1) (L := 5 / 4) (m₁ := m₁) (m₂ := m₂)
      (A := A) (η := η) (p := 1 / 2) zero_lt_one (by norm_num) hm₁ hm₁₂ (by norm_num) (by norm_num)
      hA hη_pos
    have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt
    obtain ⟨r₀, hr₀⟩ := exists_nat_gt (Real.log (m₂ / m₁) / (-Real.log ρ))
    let r : ℕ := r₀ + 1
    have hr_pos : 0 < r := Nat.succ_pos r₀
    have hr_cast : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr_pos
    have hcontr : (m₂ / m₁) ^ (1 / (r : ℝ)) * ρ < 1 := by
      have hpos : 0 < (m₂ / m₁) ^ (1 / (r : ℝ)) * ρ :=
        mul_pos (Real.rpow_pos_of_pos (div_pos hm₂ hm₁) _) hρ_pos
      rw [← Real.log_lt_log_iff hpos zero_lt_one, Real.log_one,
        Real.log_mul (Real.rpow_pos_of_pos (div_pos hm₂ hm₁) _).ne' hρ_pos.ne',
        Real.log_rpow (div_pos hm₂ hm₁)]
      have hr_gt : Real.log (m₂ / m₁) / (-Real.log ρ) < (r : ℝ) :=
        hr₀.trans (by exact_mod_cast Nat.lt_succ_self r₀)
      have hmul : Real.log (m₂ / m₁) < (r : ℝ) * (-Real.log ρ) :=
        (div_lt_iff₀ (neg_pos.2 hlogρ_neg)).1 hr_gt
      have hdiv : Real.log (m₂ / m₁) / (r : ℝ) < -Real.log ρ :=
        (div_lt_iff₀ hr_cast).2 (by linarith)
      rw [one_div, inv_mul_eq_div]; dsimp only [ρ] at hdiv; linarith
    refine ⟨m₁, m₂, A, η, r, hm₁, hm₁1, h1m₂, hη_pos, hr_pos, ?_⟩
    dsimp only
    let st := spbfgsIter logisticDemoComp (fun i ↦ gradient (logisticDemoComp i))
      logisticDemoReg η r 1 x₀ demoIdx demoRefresh (fun _ _ ↦ Finset.univ)
    have hsp := spbfgs_linear_convergence (ℱ := demoFiltration) (μP := μP)
      (B := fun k ω ↦ (st k ω).B) (x := fun k ω ↦ (st k ω).x) (w := fun k ω ↦ (st k ω).w)
      (idx := demoIdx) (refresh := demoRefresh)
      hr_pos hH hh_prop hh_conv hh_lsc hmin (by norm_num) (by norm_num) hm₁ hm₁₂ hA hη_pos le_rfl
      hcontr
      (fun k ↦ stronglyMeasurable_of_prefix <| by
        obtain ⟨g, hg⟩ := spbfgsIter_factors (η := η) (r := r) (l := 1) (x₀ := x₀) k
        exact ⟨fun c ↦ (g c).B, fun ω ↦ by dsimp only [st]; rw [hg ω]⟩)
      (hBbd (fun i ↦ gradient (logisticDemoComp i)) logisticDemoReg η r x₀ demoIdx demoRefresh
        (fun _ _ ↦ Finset.univ_nonempty))
      (fun k ω hnd ↦ spbfgsIter_B_const_of_not_dvd logisticDemoComp
        (fun i ↦ gradient (logisticDemoComp i)) logisticDemoReg η r 1 x₀ demoIdx demoRefresh
        (fun _ _ ↦ Finset.univ) hnd ω)
      (fun k ↦ stronglyMeasurable_of_prefix <| by
        obtain ⟨g, hg⟩ := spbfgsIter_factors (η := η) (r := r) (l := 1) (x₀ := x₀) k
        exact ⟨fun c ↦ (g c).x, fun ω ↦ by dsimp only [st]; rw [hg ω]⟩)
      (fun k ↦ stronglyMeasurable_of_prefix <| by
        obtain ⟨g, hg⟩ := spbfgsIter_factors (η := η) (r := r) (l := 1) (x₀ := x₀) k
        exact ⟨fun c ↦ (g c).w, fun ω ↦ by dsimp only [st]; rw [hg ω]⟩)
      (fun _ ↦ EReal.coe_ne_top _) (fun _ ↦ EReal.coe_ne_top _)
      (by
        simpa only [st, spbfgsIter_zero] using
          integrable_const (μ := μP)
            (compositeObj (avgObj logisticDemoComp) (l1Regularizer (1 / 8)) x₀).toReal)
      (by
        simpa only [st, spbfgsIter_zero] using
          integrable_const (μ := μP)
            (compositeObj (avgObj logisticDemoComp) (l1Regularizer (1 / 8)) x₀).toReal)
      hidx_meas hidx_ind hidx_unif href_meas href_ind href_prob
      (fun k ω ↦ spbfgsIter_x_succ logisticDemoComp (fun i ↦ gradient (logisticDemoComp i))
        logisticDemoReg η r 1 x₀ demoIdx demoRefresh (fun _ _ ↦ Finset.univ) k ω)
      (fun k ω ↦ spbfgsIter_w_succ logisticDemoComp (fun i ↦ gradient (logisticDemoComp i))
        logisticDemoReg η r 1 x₀ demoIdx demoRefresh (fun _ _ ↦ Finset.univ) k ω)
    exact ⟨hsp.1, hsp.2.1, hcontr, fun k ↦ (hsp.2.2 k).1⟩
  · -- Part (2): Algorithm 2 (plsvrgIter) linear convergence and complexity
    dsimp only
    let η₂ : ℝ := (10 * (5 / 4 : ℝ))⁻¹
    let xw := plsvrgIter (fun i ↦ gradient (logisticDemoComp i)) logisticDemoReg
      η₂ x₀ demoIdx demoRefresh
    have hx_meas : ∀ k, StronglyMeasurable[demoFiltration k] (fun ω ↦ (xw k ω).1) := fun k ↦
      stronglyMeasurable_of_prefix <| by
        obtain ⟨g, hg⟩ := plsvrgIter_factors (η := η₂) (x₀ := x₀) k
        exact ⟨fun c ↦ (g c).1, fun ω ↦ by dsimp only [xw]; rw [hg ω]⟩
    have hw_meas : ∀ k, StronglyMeasurable[demoFiltration k] (fun ω ↦ (xw k ω).2) := fun k ↦
      stronglyMeasurable_of_prefix <| by
        obtain ⟨g, hg⟩ := plsvrgIter_factors (η := η₂) (x₀ := x₀) k
        exact ⟨fun c ↦ (g c).2, fun ω ↦ by dsimp only [xw]; rw [hg ω]⟩
    have hx₀_int : Integrable (fun ω ↦
        (compositeObj (avgObj logisticDemoComp) logisticDemoReg (xw 0 ω).1).toReal) μP := by
      simpa only [xw, plsvrgIter_zero] using
        integrable_const (μ := μP)
          (compositeObj (avgObj logisticDemoComp) logisticDemoReg x₀).toReal
    have hw₀_int : Integrable (fun ω ↦
        (compositeObj (avgObj logisticDemoComp) logisticDemoReg (xw 0 ω).2).toReal) μP := by
      simpa only [xw, plsvrgIter_zero] using
        integrable_const (μ := μP)
          (compositeObj (avgObj logisticDemoComp) logisticDemoReg x₀).toReal
    refine ⟨?_, ?_⟩
    · exact plsvrg_linear_convergence (ℱ := demoFiltration) (μP := μP) hH hh_prop hh_conv hh_lsc
        hmin (by norm_num) (by norm_num) (by norm_num [η₂]) (by norm_num [η₂])
        hx_meas hw_meas (fun _ ↦ EReal.coe_ne_top _) (fun _ ↦ EReal.coe_ne_top _) hx₀_int
        hw₀_int hidx_meas hidx_ind hidx_unif href_meas href_ind href_prob
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · intro ε hε k hk
      exact plsvrg_iteration_complexity (ℱ := demoFiltration) (μP := μP) hH hh_prop hh_conv hh_lsc
        hmin (by norm_num) (by norm_num) hε hx_meas hw_meas (fun _ ↦ EReal.coe_ne_top _)
        (fun _ ↦ EReal.coe_ne_top _) hx₀_int hw₀_int hidx_meas hidx_ind hidx_unif
        href_meas href_ind href_prob (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hk
  · -- Part (3): Proximal SAGA (sagaIter) linear convergence with identity metric
    refine ⟨16, 1 / 40, 39 / 40, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    dsimp only
    let sw := sagaIter (fun i ↦ gradient (logisticDemoComp i)) logisticDemoReg
      (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 / 40) demoIdx (fun _ ↦ x₀)
    exact saga_linear_convergence_identity (ℱ := demoFiltration) (μP := μP)
      (x := fun k ω ↦ (sw k ω).1) (w := fun k ω ↦ (sw k ω).2) (i := demoIdx)
      hH hh_prop hh_conv hh_lsc hmin (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hidx_meas hidx_ind hidx_unif
      (fun k ↦ stronglyMeasurable_of_prefix <| by
        obtain ⟨g, hg⟩ := sagaIter_factors (η := 1 / 40) (x₀ := x₀) k
        exact ⟨fun c ↦ (g c).1, fun ω ↦ by dsimp only [sw]; rw [hg ω]⟩)
      (fun k j ↦ stronglyMeasurable_of_prefix <| by
        obtain ⟨g, hg⟩ := sagaIter_factors (η := 1 / 40) (x₀ := x₀) k
        exact ⟨fun c ↦ (g c).2 j, fun ω ↦ by dsimp only [sw]; rw [hg ω]⟩)
      (fun k ω ↦ by
        simp only [sw, sagaIter_succ, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one,
          LinearMap.id_apply])
      (fun _ _ ↦ rfl) (fun _ ↦ EReal.coe_ne_top _)
      (by simpa only [sw, sagaIter_zero] using integrable_const (μ := μP) (‖x₀ - xStar‖ ^ 2))
      (fun _ ↦ by
        simpa only [sw, sagaIter_zero] using integrable_const (μ := μP) (‖x₀ - xStar‖ ^ 2))
      (by
        simpa only [sw, sagaIter_zero] using
          integrable_const (μ := μP)
            (compositeObj (avgObj logisticDemoComp) logisticDemoReg x₀).toReal)
  · -- Part (4): Dual SSN + Woodbury + ℓ₁ Jacobian on a logistic L-BFGS matrix
    dsimp only
    let s : Fin 1 → (Fin 2 → ℝ) := ![x₀.ofLp]
    let y : Fin 1 → (Fin 2 → ℝ) :=
      ![Optimization.hessianMatrix (avgObj logisticDemoComp) x₀ *ᵥ x₀.ofLp]
    let σ₀ : ℝ := Optimization.lbfgsInitScale (s 0) (y 0)
    let B : Matrix (Fin 2) (Fin 2) ℝ := Optimization.lbfgsCompact σ₀ s y
    let α : ℝ := repairedAlphaBar σ₀ s y / 2
    have hs₀_ne : x₀.ofLp ≠ 0 := fun h ↦ by
      have h0 := congr_fun h 0; simp [x₀] at h0
    have havg_eq : avgObj logisticDemoComp = subsampleObj logisticDemoComp Finset.univ :=
      funext fun z ↦ (subsampleObj_univ logisticDemoComp z).symm
    have hys : ∀ j : Fin 1, 0 < y j ⬝ᵥ s j := fun j ↦ by
      fin_cases j
      simpa only [y, s, havg_eq, Fin.zero_eta, Matrix.cons_val_zero] using
        hH.dotProduct_mulVec_pos Finset.univ_nonempty x₀ hs₀_ne
    have hσ₀ : 0 < σ₀ := by
      have hpd := Matrix.posDef_of_smul_one_le hH.mu_pos
        (havg_eq ▸ hH.hessian_lower Finset.univ_nonempty x₀)
      have hcb := Optimization.curvature_bounds_of_loewner hH.mu_pos hpd.isHermitian.isSymm
        (havg_eq ▸ hH.hessian_lower Finset.univ_nonempty x₀)
        (havg_eq ▸ hH.hessian_upper Finset.univ_nonempty x₀) hs₀_ne
      exact hH.mu_pos.trans_le hcb.2.2.1
    have hαbar_pos : 0 < repairedAlphaBar σ₀ s y := repairedAlphaBar_pos hσ₀ s y hys
    have hα_pos : 0 < α := half_pos hαbar_pos
    have hα_lt : α < repairedAlphaBar σ₀ s y := half_lt_self hαbar_pos
    have hBα : (B - α • 1).PosDef :=
      (posDef_lbfgsCompact_sub_smul_one_of_lt_repairedAlphaBar hσ₀ s y hys hα_lt).2
    have hB : B.PosDef := by
      have hs : ∀ j : Fin 1, s j ≠ 0 := fun j ↦ by fin_cases j; exact hs₀_ne
      rw [show B = Optimization.lbfgsPrimal σ₀ s y from
        Optimization.lbfgsCompact_eq_lbfgsPrimal hσ₀ hs hys]
      exact Optimization.posDef_lbfgsPrimal hσ₀ hs hys
    have hfast := fun lam ↦ ssnFastPrimal_eq hσ₀ s y hys hα_lt
      ((1 / 10 : ℝ) • gradient (avgObj logisticDemoComp) x₀ - B.toEuclideanLin x₀) lam
    have hD := hasDiagZeroOneGenJacobian_softThreshold (ι := Fin 2)
      (α⁻¹ * ((1 / 10 : ℝ) * (1 / 8)))
    exact ⟨hα_pos, hBα, (hfast 0).1,
      fun lam ↦ ssnPrimal_eq_scaledProx_of_ssnGrad_eq_zero hB hBα hα_pos (by norm_num)
        hh_prop hh_conv hh_lsc x₀ (gradient (avgObj logisticDemoComp) x₀) lam,
      fun lam ↦ (hfast lam).2, hD,
      fun lam ↦ ssnFastDirection_eq hσ₀ hα_pos s y hys hα_lt
        ((1 / 10 : ℝ) • gradient (avgObj logisticDemoComp) x₀ - B.toEuclideanLin x₀)
        (fun z ↦ ((1 / 10 : ℝ) : EReal) * logisticDemoReg z) hD lam⟩

end ConcreteEndToEnd

end Papers.arxiv_2409_16971

end
