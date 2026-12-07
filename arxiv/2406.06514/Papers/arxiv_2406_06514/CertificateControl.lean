module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimia Kazemian, Yahya Sattar, Sarah Dean,
   "Random Features Approximation for Control-Affine Systems", arXiv:2406.06514 (v2),
   https://arxiv.org/abs/2406.06514v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2406_06514.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Certificate Function Control Optimization and Closed-Loop Stability

Formalization of Section 4, Appendix D,
and Appendices E.3–E.4 of
`arXiv:2406.06514v2` (*Random Features Approximation for Control-Affine Systems*,
Kazemian–Sattar–Dean, L4DC 2024) under standard Lean axioms:

1. **Exact, certainty-equivalent, and slack-relaxed CCF-QP strong convexity, closed convexity,
   and uniqueness**:
   `ccfQpObjective_strongConvexOn`, `ccfQpObjective_strictConvexOn`,
   `ccfQpFeasible_convex`, `ccfQpFeasible_isClosed`, `existsUnique_isMinOn_ccfQpObjective`,
   `ceCcfQpFeasible_convex`, `ceCcfQpFeasible_isClosed`, `existsUnique_isMinOn_ceCcfQpObjective`,
   `residualCeCcfQpFeasible_convex`, `residualCeCcfQpFeasible_isClosed`,
   `existsUnique_isMinOn_residualCeCcfQpObjective`,
   `slackCcfQpObjective`, `slackCcfQpFeasible`, `slackCcfQpFeasible_nonempty`,
   `slackCcfQpFeasible_convex`, `slackCcfQpFeasible_isClosed`,
   `existsUnique_isMinOn_slackCcfQpObjective`.
2. **Robust BLR-CCF-SOCP and RF-CCF-SOCP closed convexity, uniqueness, soundness, and canonical
   conic/QP bridges**:
   `blrCcfSocpFeasible_convex`, `blrCcfSocpFeasible_isClosed`,
   `existsUnique_minNorm_blrCcfSocp`, `rfCcfSocpFeasible_convex`, `rfCcfSocpFeasible_isClosed`,
   `existsUnique_minNorm_rfCcfSocp`, `mem_ccfQpFeasible_of_mem_blrCcfSocpFeasible`,
   `mem_ccfQpFeasible_of_mem_rfCcfSocpFeasible`, `mem_blrCcfSocpFeasible_iff_mem_secondOrderCone`,
   `ccfQpObjective_eq_qpObj_add`, `mem_ccfQpFeasible_iff_isQPFeasible`,
   `isMinOn_ccfQpObjective_iff_isQPPrimalOpt`, `existsUnique_isQPPrimalOpt_ccfQp`.
3. **Continuous-time closed-loop exponential stability and forward invariance**:
   `clf_exp_decay_of_closedLoop`, `cbf_safety_of_closedLoop`.

## Main declarations

* `Papers.arxiv_2406_06514.ccfQpObjective_strongConvexOn`,
  `Papers.arxiv_2406_06514.ccfQpObjective_strictConvexOn`,
  `Papers.arxiv_2406_06514.ccfQpFeasible_convex`,
  `Papers.arxiv_2406_06514.ccfQpFeasible_isClosed`,
  `Papers.arxiv_2406_06514.existsUnique_isMinOn_ccfQpObjective`,
  `Papers.arxiv_2406_06514.ceCcfQpFeasible_convex`,
  `Papers.arxiv_2406_06514.ceCcfQpFeasible_isClosed`,
  `Papers.arxiv_2406_06514.existsUnique_isMinOn_ceCcfQpObjective`,
  `Papers.arxiv_2406_06514.residualCeCcfQpFeasible_convex`,
  `Papers.arxiv_2406_06514.residualCeCcfQpFeasible_isClosed`,
  `Papers.arxiv_2406_06514.existsUnique_isMinOn_residualCeCcfQpObjective`,
  `Papers.arxiv_2406_06514.slackCcfQpObjective`,
  `Papers.arxiv_2406_06514.slackCcfQpFeasible`,
  `Papers.arxiv_2406_06514.slackCcfQpFeasible_nonempty`,
  `Papers.arxiv_2406_06514.slackCcfQpFeasible_convex`,
  `Papers.arxiv_2406_06514.slackCcfQpFeasible_isClosed`,
  `Papers.arxiv_2406_06514.existsUnique_isMinOn_slackCcfQpObjective`.
* `Papers.arxiv_2406_06514.blrCcfSocpFeasible_convex`,
  `Papers.arxiv_2406_06514.blrCcfSocpFeasible_isClosed`,
  `Papers.arxiv_2406_06514.existsUnique_minNorm_blrCcfSocp`,
  `Papers.arxiv_2406_06514.rfCcfSocpFeasible_convex`,
  `Papers.arxiv_2406_06514.rfCcfSocpFeasible_isClosed`,
  `Papers.arxiv_2406_06514.existsUnique_minNorm_rfCcfSocp`,
  `Papers.arxiv_2406_06514.mem_ccfQpFeasible_of_mem_blrCcfSocpFeasible`,
  `Papers.arxiv_2406_06514.mem_ccfQpFeasible_of_mem_rfCcfSocpFeasible`,
  `Papers.arxiv_2406_06514.mem_blrCcfSocpFeasible_iff_mem_secondOrderCone`,
  `Papers.arxiv_2406_06514.ccfQpObjective_eq_qpObj_add`,
  `Papers.arxiv_2406_06514.mem_ccfQpFeasible_iff_isQPFeasible`,
  `Papers.arxiv_2406_06514.isMinOn_ccfQpObjective_iff_isQPPrimalOpt`,
  `Papers.arxiv_2406_06514.existsUnique_isQPPrimalOpt_ccfQp`.
* `Papers.arxiv_2406_06514.clf_exp_decay_of_closedLoop`,
  `Papers.arxiv_2406_06514.cbf_safety_of_closedLoop`.

## Source correspondence

* `root.tex` (`arXiv:2406.06514v2`), Section 4 (`eq:CCF-QP`),
  Appendix D (`BLR-CCF-SOCP`, `RF-CCF-SOCP`), and Appendices E.3–E.4.

## Formalization notes

See `Papers/arxiv_2406_06514/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2406_06514

open Finset InnerProductSpace Matrix Real Set
open scoped BigOperators InnerProductSpace Matrix Topology

/-! ### 1. Exact and Certainty-Equivalent CCF-QP Convexity and Unique Minimizers -/

private lemma norm_sq_affineCombo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, norm_sub_sq_real]
  obtain rfl := eq_sub_of_add_eq hab
  ring

private lemma strongConvexOn_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    StrongConvexOn Set.univ (2 : ℝ) (fun u : E ↦ ‖u‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [norm_sq_affineCombo x y ha hb hab, smul_eq_mul, smul_eq_mul]
  ring_nf
  rfl

private lemma eq_of_isMinOn_of_strictConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {f : E → ℝ} (hconv : Convex ℝ K) (hf : StrictConvexOn ℝ Set.univ f)
    {u v : E} (hu : u ∈ K) (hv : v ∈ K) (hmin_u : IsMinOn f K u) (hmin_v : IsMinOn f K v) :
    u = v := by
  by_contra huv
  have hmid_mem : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ∈ K :=
    hconv hu hv (by norm_num) (by norm_num) (by norm_num)
  have hlt := @hf.2 u (Set.mem_univ u) v (Set.mem_univ v) huv
    (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  have hle1 : f u ≤ f ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := hmin_u hmid_mem
  have hle2 : f v ≤ f ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := hmin_v hmid_mem
  simp only [smul_eq_mul] at hlt
  linarith

private lemma ccfQpObjective_eq_norm_sq_add {m : ℕ} {c₁ : ℝ} (_hc₁ : 0 ≤ c₁)
    (u_d u : EuclideanSpace ℝ (Fin m)) :
    ccfQpObjective c₁ u_d u =
      (1 + c₁) * ‖u - (c₁ / (1 + c₁)) • u_d‖ ^ 2 + (c₁ / (1 + c₁)) * ‖u_d‖ ^ 2 := by
  have hpos : 1 + c₁ ≠ 0 := by linarith
  rw [ccfQpObjective_def, norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow]
  field_simp
  ring

/-- The certainty-equivalent CCF-QP objective `‖u‖ ^ 2 + c₁ * ‖u - u_d‖ ^ 2` satisfies the
quadratic-modulus inequality for `StrongConvexOn Set.univ (2 * (1 + c₁))` for every `c₁ : ℝ`. -/
theorem ccfQpObjective_strongConvexOn {m : ℕ} {c₁ : ℝ}
    (u_d : EuclideanSpace ℝ (Fin m)) :
    StrongConvexOn Set.univ (2 * (1 + c₁)) (ccfQpObjective c₁ u_d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : (a • x + b • y) - u_d = a • (x - u_d) + b • (y - u_d) := by
    obtain rfl := eq_sub_of_add_eq hab
    module
  have h1 := norm_sq_affineCombo x y ha hb hab
  have h2 : ‖(a • x + b • y) - u_d‖ ^ 2 =
      a * ‖x - u_d‖ ^ 2 + b * ‖y - u_d‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [hcomb, norm_sq_affineCombo (x - u_d) (y - u_d) ha hb hab]
    have hdiff : (x - u_d) - (y - u_d) = x - y := by abel
    rw [hdiff]
  simp only [ccfQpObjective_def, smul_eq_mul, h1, h2]
  exact le_of_eq (by ring)

/-- The certainty-equivalent CCF-QP objective `‖u‖ ^ 2 + c₁ * ‖u - u_d‖ ^ 2` is strictly convex
on `Set.univ` whenever `0 ≤ c₁`. -/
theorem ccfQpObjective_strictConvexOn {m : ℕ} {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (u_d : EuclideanSpace ℝ (Fin m)) :
    StrictConvexOn ℝ Set.univ (ccfQpObjective c₁ u_d) :=
  (ccfQpObjective_strongConvexOn u_d).strictConvexOn (by linarith)

private lemma existsUnique_isMinOn_ccfQpObjective_of_closed_convex {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hclosed : IsClosed K) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (u_d : EuclideanSpace ℝ (Fin m)) :
    ∃! uStar, uStar ∈ K ∧ IsMinOn (ccfQpObjective c₁ u_d) K uStar := by
  let w : EuclideanSpace ℝ (Fin m) := (c₁ / (1 + c₁)) • u_d
  obtain ⟨uStar, huStar_mem, huStar_proj⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv w
  have hbdd : BddBelow (Set.range fun z : K ↦ ‖w - (z : EuclideanSpace ℝ (Fin m))‖) :=
    ⟨0, fun _ ⟨_, hz⟩ ↦ hz ▸ norm_nonneg _⟩
  have hmin : IsMinOn (ccfQpObjective c₁ u_d) K uStar := by
    intro v hv
    change ccfQpObjective c₁ u_d uStar ≤ ccfQpObjective c₁ u_d v
    rw [ccfQpObjective_eq_norm_sq_add hc₁ u_d uStar, ccfQpObjective_eq_norm_sq_add hc₁ u_d v]
    have hnorm : ‖uStar - w‖ ≤ ‖v - w‖ := by
      rw [norm_sub_rev uStar w, norm_sub_rev v w]
      exact huStar_proj.le.trans (ciInf_le hbdd ⟨v, hv⟩)
    have hsq : ‖uStar - w‖ ^ 2 ≤ ‖v - w‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (uStar - w), norm_nonneg (v - w)]) hnorm
    have h1c : 0 ≤ 1 + c₁ := by linarith
    change (1 + c₁) * ‖uStar - w‖ ^ 2 + (c₁ / (1 + c₁)) * ‖u_d‖ ^ 2 ≤
      (1 + c₁) * ‖v - w‖ ^ 2 + (c₁ / (1 + c₁)) * ‖u_d‖ ^ 2
    gcongr
  refine ⟨uStar, ⟨huStar_mem, hmin⟩, fun v ⟨hv_mem, hv_min⟩ ↦ ?_⟩
  exact eq_of_isMinOn_of_strictConvexOn hconv (ccfQpObjective_strictConvexOn hc₁ u_d)
    hv_mem huStar_mem hv_min hmin

private lemma existsUnique_isMinOn_norm_sq {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    (hne : K.Nonempty) (hconv : Convex ℝ K) (hclosed : IsClosed K) :
    ∃! uStar, uStar ∈ K ∧ IsMinOn (fun u ↦ ‖u‖ ^ 2) K uStar := by
  obtain ⟨uStar, huStar_mem, huStar_proj⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv 0
  have hbdd : BddBelow (Set.range fun z : K ↦ ‖(0 : EuclideanSpace ℝ (Fin m)) - z‖) :=
    ⟨0, fun _ ⟨_, hz⟩ ↦ hz ▸ norm_nonneg _⟩
  have hmin : IsMinOn (fun u ↦ ‖u‖ ^ 2) K uStar := by
    intro v hv
    change ‖uStar‖ ^ 2 ≤ ‖v‖ ^ 2
    have hle : ‖uStar‖ ≤ ‖v‖ := by
      simpa only [zero_sub, norm_neg] using huStar_proj.le.trans (ciInf_le hbdd ⟨v, hv⟩)
    exact sq_le_sq' (by linarith [norm_nonneg uStar, norm_nonneg v]) hle
  refine ⟨uStar, ⟨huStar_mem, hmin⟩, fun v ⟨hv_mem, hv_min⟩ ↦ ?_⟩
  exact eq_of_isMinOn_of_strictConvexOn hconv
    (strongConvexOn_norm_sq.strictConvexOn (by norm_num)) hv_mem huStar_mem hv_min hmin

/-- The certainty-equivalent CCF-QP feasible set is convex for every certificate function,
comparison function, control-affine dynamics, and state. -/
theorem ccfQpFeasible_convex {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (dyn : ControlAffineDynamics n m) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (ccfQpFeasible C α dyn x) := by
  intro u hu v hv a b ha hb hab
  rw [mem_ccfQpFeasible_iff] at hu hv ⊢
  rw [lieDeriv_eq_inner_add, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hlie_u := lieDeriv_eq_inner_add C dyn x u
  have hlie_v := lieDeriv_eq_inner_add C dyn x v
  have h1 : a * ⟪WithLp.toLp 2 ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp), u⟫_ℝ +
      a * ⟪gradient C x, dyn.drift x⟫_ℝ + a * α (C x) ≤ 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos ha hu
    rw [hlie_u] at this
    linarith
  have h2 : b * ⟪WithLp.toLp 2 ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp), v⟫_ℝ +
      b * ⟪gradient C x, dyn.drift x⟫_ℝ + b * α (C x) ≤ 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos hb hv
    rw [hlie_v] at this
    linarith
  have h3 : a * α (C x) + b * α (C x) = α (C x) := by
    rw [← add_mul, hab, one_mul]
  have h4 : a * ⟪gradient C x, dyn.drift x⟫_ℝ + b * ⟪gradient C x, dyn.drift x⟫_ℝ =
      ⟪gradient C x, dyn.drift x⟫_ℝ := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- The certainty-equivalent CCF-QP feasible set is closed for every certificate function,
comparison function, control-affine dynamics, and state. -/
theorem ccfQpFeasible_isClosed {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (dyn : ControlAffineDynamics n m) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (ccfQpFeasible C α dyn x) := by
  let a : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp)
  let b : ℝ := ⟪gradient C x, dyn.drift x⟫_ℝ + α (C x)
  have hset : ccfQpFeasible C α dyn x = (fun u ↦ ⟪a, u⟫_ℝ + b) ⁻¹' Set.Iic 0 := by
    ext u
    simp only [mem_ccfQpFeasible_iff, Set.mem_preimage, Set.mem_Iic, lieDeriv_eq_inner_add, a, b]
    ring_nf
  rw [hset]
  exact isClosed_Iic.preimage (by fun_prop)

/-- Whenever `0 ≤ c₁` and the exact CCF-QP feasible set is nonempty, there exists a unique feasible
control minimizing `ccfQpObjective c₁ u_d`. -/
theorem existsUnique_isMinOn_ccfQpObjective {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (u_d : EuclideanSpace ℝ (Fin m))
    (hne : (ccfQpFeasible C α dyn x).Nonempty) :
    ∃! uStar, uStar ∈ ccfQpFeasible C α dyn x ∧
      IsMinOn (ccfQpObjective c₁ u_d) (ccfQpFeasible C α dyn x) uStar :=
  existsUnique_isMinOn_ccfQpObjective_of_closed_convex hne
    (ccfQpFeasible_convex C α dyn x) (ccfQpFeasible_isClosed C α dyn x) hc₁ u_d

/-- The certainty-equivalent data-driven CCF-QP feasible set `ceCcfQpFeasible hHat αCx` is convex
whenever `hHat u = ⟪a, u⟫_ℝ + b` is affine in `u`. -/
theorem ceCcfQpFeasible_convex {m : ℕ} (hHat : EuclideanSpace ℝ (Fin m) → ℝ)
    {a_u : EuclideanSpace ℝ (Fin m)} {b_u : ℝ} (hh : ∀ u, hHat u = ⟪a_u, u⟫_ℝ + b_u)
    (αCx : ℝ) :
    Convex ℝ (ceCcfQpFeasible hHat αCx) := by
  intro u hu v hv a b ha hb hab
  rw [mem_ceCcfQpFeasible_iff, hh] at hu hv ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 : a * (⟪a_u, u⟫_ℝ + b_u + αCx) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hu
  have h2 : b * (⟪a_u, v⟫_ℝ + b_u + αCx) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hv
  have h3 : (a + b) * (b_u + αCx) = b_u + αCx := by rw [hab, one_mul]
  linarith

/-- The certainty-equivalent data-driven CCF-QP feasible set `ceCcfQpFeasible hHat αCx` is closed
whenever `hHat u = ⟪a, u⟫_ℝ + b` is affine in `u`. -/
theorem ceCcfQpFeasible_isClosed {m : ℕ} (hHat : EuclideanSpace ℝ (Fin m) → ℝ)
    {a_u : EuclideanSpace ℝ (Fin m)} {b_u : ℝ} (hh : ∀ u, hHat u = ⟪a_u, u⟫_ℝ + b_u)
    (αCx : ℝ) :
    IsClosed (ceCcfQpFeasible hHat αCx) := by
  have hset : ceCcfQpFeasible hHat αCx = (fun u ↦ ⟪a_u, u⟫_ℝ + (b_u + αCx)) ⁻¹' Set.Iic 0 := by
    ext u
    simp only [mem_ceCcfQpFeasible_iff, hh, Set.mem_preimage, Set.mem_Iic]
    ring_nf
  rw [hset]
  exact isClosed_Iic.preimage (by fun_prop)

/-- Whenever `0 ≤ c₁`, `hHat` is affine in control, and `ceCcfQpFeasible hHat αCx` is nonempty,
there exists a unique certainty-equivalent CCF-QP optimal controller. -/
theorem existsUnique_isMinOn_ceCcfQpObjective {m : ℕ}
    (hHat : EuclideanSpace ℝ (Fin m) → ℝ)
    {a_u : EuclideanSpace ℝ (Fin m)} {b_u : ℝ} (hh : ∀ u, hHat u = ⟪a_u, u⟫_ℝ + b_u)
    (αCx : ℝ) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (u_d : EuclideanSpace ℝ (Fin m))
    (hne : (ceCcfQpFeasible hHat αCx).Nonempty) :
    ∃! uStar, uStar ∈ ceCcfQpFeasible hHat αCx ∧
      IsMinOn (ccfQpObjective c₁ u_d) (ceCcfQpFeasible hHat αCx) uStar :=
  existsUnique_isMinOn_ccfQpObjective_of_closed_convex hne
    (ceCcfQpFeasible_convex hHat hh αCx) (ceCcfQpFeasible_isClosed hHat hh αCx) hc₁ u_d

/-- The residual certainty-equivalent CCF-QP feasible set
`residualCeCcfQpFeasible C α nomDyn hHat x` is convex whenever `IsAffineInControl hHat`. -/
theorem residualCeCcfQpFeasible_convex {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : ℝ → ℝ) (nomDyn : ControlAffineDynamics n m)
    (hHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : IsAffineInControl hHat) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (residualCeCcfQpFeasible C α nomDyn hHat x) := by
  obtain ⟨a_h, b_h, hab⟩ := hh x
  have htot : ∀ u, lieDeriv C nomDyn x u + hHat x u =
      ⟪WithLp.toLp 2 ((nomDyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp) + a_h, u⟫_ℝ +
        (⟪gradient C x, nomDyn.drift x⟫_ℝ + b_h) := fun u ↦ by
    rw [lieDeriv_eq_inner_add, hab u, inner_add_left]
    ring
  have hset : residualCeCcfQpFeasible C α nomDyn hHat x =
      ceCcfQpFeasible (fun u ↦ lieDeriv C nomDyn x u + hHat x u) (α (C x)) :=
    rfl
  rw [hset]
  exact ceCcfQpFeasible_convex _ htot (α (C x))

/-- The residual certainty-equivalent CCF-QP feasible set
`residualCeCcfQpFeasible C α nomDyn hHat x` is closed whenever `IsAffineInControl hHat`. -/
theorem residualCeCcfQpFeasible_isClosed {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : ℝ → ℝ) (nomDyn : ControlAffineDynamics n m)
    (hHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : IsAffineInControl hHat) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (residualCeCcfQpFeasible C α nomDyn hHat x) := by
  obtain ⟨a_h, b_h, hab⟩ := hh x
  have htot : ∀ u, lieDeriv C nomDyn x u + hHat x u =
      ⟪WithLp.toLp 2 ((nomDyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp) + a_h, u⟫_ℝ +
        (⟪gradient C x, nomDyn.drift x⟫_ℝ + b_h) := fun u ↦ by
    rw [lieDeriv_eq_inner_add, hab u, inner_add_left]
    ring
  have hset : residualCeCcfQpFeasible C α nomDyn hHat x =
      ceCcfQpFeasible (fun u ↦ lieDeriv C nomDyn x u + hHat x u) (α (C x)) :=
    rfl
  rw [hset]
  exact ceCcfQpFeasible_isClosed _ htot (α (C x))

/-- Whenever `0 ≤ c₁`, `IsAffineInControl hHat`, and `residualCeCcfQpFeasible C α nomDyn hHat x` is
nonempty, there exists a unique residual certainty-equivalent CCF-QP optimal controller. -/
theorem existsUnique_isMinOn_residualCeCcfQpObjective {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (nomDyn : ControlAffineDynamics n m)
    (hHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : IsAffineInControl hHat) (x : EuclideanSpace ℝ (Fin n))
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (u_d : EuclideanSpace ℝ (Fin m))
    (hne : (residualCeCcfQpFeasible C α nomDyn hHat x).Nonempty) :
    ∃! uStar, uStar ∈ residualCeCcfQpFeasible C α nomDyn hHat x ∧
      IsMinOn (ccfQpObjective c₁ u_d) (residualCeCcfQpFeasible C α nomDyn hHat x) uStar :=
  existsUnique_isMinOn_ccfQpObjective_of_closed_convex hne
    (residualCeCcfQpFeasible_convex C α nomDyn hHat hh x)
    (residualCeCcfQpFeasible_isClosed C α nomDyn hHat hh x) hc₁ u_d

/-- Objective function `‖u‖ ^ 2 + c₁ * ‖u - u_d‖ ^ 2 + p * d ^ 2` of the slack-relaxed CCF-QP
with slack penalty `p`. -/
@[expose] noncomputable def slackCcfQpObjective {m : ℕ} (c₁ p : ℝ)
    (u_d : EuclideanSpace ℝ (Fin m)) (ud : EuclideanSpace ℝ (Fin m) × ℝ) : ℝ :=
  ‖ud.1‖ ^ 2 + c₁ * ‖ud.1 - u_d‖ ^ 2 + p * ud.2 ^ 2

/-- Unfolding equation for `slackCcfQpObjective`. -/
lemma slackCcfQpObjective_def {m : ℕ} (c₁ p : ℝ) (u_d : EuclideanSpace ℝ (Fin m))
    (ud : EuclideanSpace ℝ (Fin m) × ℝ) :
    slackCcfQpObjective c₁ p u_d ud = ‖ud.1‖ ^ 2 + c₁ * ‖ud.1 - u_d‖ ^ 2 + p * ud.2 ^ 2 :=
  rfl

/-- Feasible control-and-slack set `{ud | hHat ud.1 + αCx ≤ ud.2}` of the slack-relaxed CCF-QP. -/
@[expose] def slackCcfQpFeasible {m : ℕ} (hHat : EuclideanSpace ℝ (Fin m) → ℝ) (αCx : ℝ) :
    Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
  {ud | hHat ud.1 + αCx ≤ ud.2}

/-- Membership characterization for `slackCcfQpFeasible`. -/
@[simp, grind =]
lemma mem_slackCcfQpFeasible_iff {m : ℕ} (hHat : EuclideanSpace ℝ (Fin m) → ℝ) (αCx : ℝ)
    (ud : EuclideanSpace ℝ (Fin m) × ℝ) :
    ud ∈ slackCcfQpFeasible hHat αCx ↔ hHat ud.1 + αCx ≤ ud.2 :=
  Iff.rfl

/-- The slack-relaxed CCF-QP feasible set `slackCcfQpFeasible hHat αCx` is unconditionally
nonempty. -/
theorem slackCcfQpFeasible_nonempty {m : ℕ} (hHat : EuclideanSpace ℝ (Fin m) → ℝ) (αCx : ℝ) :
    (slackCcfQpFeasible hHat αCx).Nonempty :=
  ⟨(0, hHat 0 + αCx), (mem_slackCcfQpFeasible_iff hHat αCx (0, hHat 0 + αCx)).mpr le_rfl⟩

/-- The slack-relaxed CCF-QP feasible set `slackCcfQpFeasible hHat αCx` is convex whenever
`hHat u = ⟪a_u, u⟫_ℝ + b_u` is affine in `u`. -/
theorem slackCcfQpFeasible_convex {m : ℕ} (hHat : EuclideanSpace ℝ (Fin m) → ℝ)
    {a_u : EuclideanSpace ℝ (Fin m)} {b_u : ℝ} (hh : ∀ u, hHat u = ⟪a_u, u⟫_ℝ + b_u)
    (αCx : ℝ) :
    Convex ℝ (slackCcfQpFeasible hHat αCx) := by
  intro ud₁ hu₁ ud₂ hu₂ a b ha hb hab
  rw [mem_slackCcfQpFeasible_iff] at hu₁ hu₂ ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [hh] at hu₁ hu₂ ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 : a * (⟪a_u, ud₁.1⟫_ℝ + b_u + αCx) ≤ a * ud₁.2 := mul_le_mul_of_nonneg_left hu₁ ha
  have h2 : b * (⟪a_u, ud₂.1⟫_ℝ + b_u + αCx) ≤ b * ud₂.2 := mul_le_mul_of_nonneg_left hu₂ hb
  have h3 : (a + b) * (b_u + αCx) = b_u + αCx := by rw [hab, one_mul]
  linarith

/-- The slack-relaxed CCF-QP feasible set `slackCcfQpFeasible hHat αCx` is closed whenever
`hHat u = ⟪a_u, u⟫_ℝ + b_u` is affine in `u`. -/
theorem slackCcfQpFeasible_isClosed {m : ℕ} (hHat : EuclideanSpace ℝ (Fin m) → ℝ)
    {a_u : EuclideanSpace ℝ (Fin m)} {b_u : ℝ} (hh : ∀ u, hHat u = ⟪a_u, u⟫_ℝ + b_u)
    (αCx : ℝ) :
    IsClosed (slackCcfQpFeasible hHat αCx) := by
  have hset : slackCcfQpFeasible hHat αCx =
      (fun ud : EuclideanSpace ℝ (Fin m) × ℝ ↦ ⟪a_u, ud.1⟫_ℝ + (b_u + αCx) - ud.2) ⁻¹'
        Set.Iic 0 := by
    ext ud
    simp only [mem_slackCcfQpFeasible_iff, hh, Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact isClosed_Iic.preimage (by fun_prop)

/-- Whenever `0 ≤ c₁`, `0 < p`, and `hHat` is affine in control, there exists a unique
control-and-slack pair `(uStar, dStar) ∈ slackCcfQpFeasible hHat αCx` minimizing
`slackCcfQpObjective c₁ p u_d`. -/
theorem existsUnique_isMinOn_slackCcfQpObjective {m : ℕ}
    (hHat : EuclideanSpace ℝ (Fin m) → ℝ)
    {a_u : EuclideanSpace ℝ (Fin m)} {b_u : ℝ} (hh : ∀ u, hHat u = ⟪a_u, u⟫_ℝ + b_u)
    (αCx : ℝ) {c₁ p : ℝ} (hc₁ : 0 ≤ c₁) (hp : 0 < p)
    (u_d : EuclideanSpace ℝ (Fin m)) :
    ∃! udStar, udStar ∈ slackCcfQpFeasible hHat αCx ∧
      IsMinOn (slackCcfQpObjective c₁ p u_d) (slackCcfQpFeasible hHat αCx) udStar := by
  let w : EuclideanSpace ℝ (Fin m) := (c₁ / (1 + c₁)) • u_d
  let r₁ : ℝ := √(1 + c₁)
  let r₂ : ℝ := √p
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (by linarith)
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr hp
  have hr₁_sq : r₁ ^ 2 = 1 + c₁ := Real.sq_sqrt (by linarith)
  have hr₂_sq : r₂ ^ 2 = p := Real.sq_sqrt hp.le
  let e : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun ud ↦
    WithLp.toLp 2 (@Fin.snoc _ (fun _ ↦ ℝ) (r₁ • (ud.1 - w)).ofLp (r₂ * ud.2))
  let eInv : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m) × ℝ := fun z ↦
    (w + r₁⁻¹ • WithLp.toLp 2 (fun i : Fin m ↦ z.ofLp (Fin.castSucc i)),
      r₂⁻¹ * z.ofLp (Fin.last m))
  have he_leftInv : ∀ ud, eInv (e ud) = ud := fun ud ↦ by
    refine Prod.ext ?_ ?_
    · ext i
      simp only [eInv, e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        @Fin.snoc_castSucc _ (fun _ ↦ ℝ), PiLp.sub_apply]
      field_simp [hr₁_pos.ne']
      ring
    · simp only [eInv, e, @Fin.snoc_last _ (fun _ ↦ ℝ)]
      field_simp [hr₂_pos.ne']
  have he_rightInv : ∀ z, e (eInv z) = z := fun z ↦ by
    ext i
    induction i using Fin.lastCases with
    | last =>
      simp only [e, eInv, @Fin.snoc_last _ (fun _ ↦ ℝ)]
      field_simp [hr₂_pos.ne']
    | cast j =>
      simp only [e, eInv, @Fin.snoc_castSucc _ (fun _ ↦ ℝ), PiLp.smul_apply, PiLp.sub_apply,
        PiLp.add_apply, smul_eq_mul]
      field_simp [hr₁_pos.ne']
      ring
  have heInv_cont : Continuous eInv := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_const.add (Continuous.const_smul ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ)
          (Fin.castSucc i))) r₁⁻¹)
    · exact continuous_const.mul
        (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m))
  have he_affine : ∀ ud₁ ud₂ {a b : ℝ}, a + b = 1 →
      e (a • ud₁ + b • ud₂) = a • e ud₁ + b • e ud₂ := by
    intro ud₁ ud₂ a b hab
    ext i
    induction i using Fin.lastCases with
    | last =>
      simp only [e, Prod.smul_snd, Prod.snd_add, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
        @Fin.snoc_last _ (fun _ ↦ ℝ)]
      ring
    | cast j =>
      simp only [e, Prod.smul_fst, Prod.fst_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.sub_apply, @Fin.snoc_castSucc _ (fun _ ↦ ℝ)]
      calc
        r₁ * (a * ud₁.1.ofLp j + b * ud₂.1.ofLp j - w.ofLp j)
          = r₁ * (a * ud₁.1.ofLp j + b * ud₂.1.ofLp j - (a + b) * w.ofLp j) := by
            rw [hab, one_mul]
        _ = a * (r₁ * (ud₁.1.ofLp j - w.ofLp j)) +
              b * (r₁ * (ud₂.1.ofLp j - w.ofLp j)) := by
            ring
  have he_norm_sq : ∀ ud,
      slackCcfQpObjective c₁ p u_d ud = ‖e ud‖ ^ 2 + (c₁ / (1 + c₁)) * ‖u_d‖ ^ 2 := fun ud ↦ by
    have hnorm_e : ‖e ud‖ ^ 2 = (1 + c₁) * ‖ud.1 - w‖ ^ 2 + p * ud.2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
      have hsub : ∑ i : Fin m, ‖(e ud).ofLp (Fin.castSucc i)‖ ^ 2 =
          (1 + c₁) * ‖ud.1 - w‖ ^ 2 := by
        simp only [e, @Fin.snoc_castSucc _ (fun _ ↦ ℝ), PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow, hr₁_sq, ← Finset.mul_sum]
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs, sq_abs]
      have hlast : ‖(e ud).ofLp (Fin.last m)‖ ^ 2 = p * ud.2 ^ 2 := by
        simp only [e, @Fin.snoc_last _ (fun _ ↦ ℝ), Real.norm_eq_abs, sq_abs, mul_pow, hr₂_sq]
      rw [hsub, hlast]
    have hccf := ccfQpObjective_eq_norm_sq_add hc₁ u_d ud.1
    rw [ccfQpObjective_def] at hccf
    rw [slackCcfQpObjective_def, hnorm_e]
    change ‖ud.1‖ ^ 2 + c₁ * ‖ud.1 - u_d‖ ^ 2 + p * ud.2 ^ 2 =
      (1 + c₁) * ‖ud.1 - w‖ ^ 2 + p * ud.2 ^ 2 + (c₁ / (1 + c₁)) * ‖u_d‖ ^ 2
    linarith [hccf]
  let K : Set (EuclideanSpace ℝ (Fin m) × ℝ) := slackCcfQpFeasible hHat αCx
  let K' : Set (EuclideanSpace ℝ (Fin (m + 1))) := e '' K
  have hK'_ne : K'.Nonempty := (slackCcfQpFeasible_nonempty hHat αCx).image e
  have hK'_conv : Convex ℝ K' := by
    rintro z₁ ⟨ud₁, hud₁, rfl⟩ z₂ ⟨ud₂, hud₂, rfl⟩ a b ha hb hab
    refine ⟨a • ud₁ + b • ud₂, ?_, he_affine ud₁ ud₂ hab⟩
    exact slackCcfQpFeasible_convex hHat hh αCx hud₁ hud₂ ha hb hab
  have hK'_eq : K' = eInv ⁻¹' K := by
    ext z
    constructor
    · rintro ⟨ud, hud, rfl⟩
      simpa only [Set.mem_preimage, he_leftInv] using hud
    · intro hz
      exact ⟨eInv z, hz, he_rightInv z⟩
  have hK'_closed : IsClosed K' := by
    rw [hK'_eq]
    exact (slackCcfQpFeasible_isClosed hHat hh αCx).preimage heInv_cont
  obtain ⟨zStar, ⟨hzStar_mem, hzStar_min⟩, hzStar_uniq⟩ :=
    existsUnique_isMinOn_norm_sq hK'_ne hK'_conv hK'_closed
  let udStar := eInv zStar
  have hudStar_eq : e udStar = zStar := he_rightInv zStar
  have hudStar_mem : udStar ∈ K := by
    rwa [hK'_eq] at hzStar_mem
  have hudStar_min : IsMinOn (slackCcfQpObjective c₁ p u_d) K udStar := by
    intro ud hud
    change slackCcfQpObjective c₁ p u_d udStar ≤ slackCcfQpObjective c₁ p u_d ud
    rw [he_norm_sq udStar, he_norm_sq ud, hudStar_eq]
    have hz_le : ‖zStar‖ ^ 2 ≤ ‖e ud‖ ^ 2 := hzStar_min ⟨ud, hud, rfl⟩
    linarith
  refine ⟨udStar, ⟨hudStar_mem, hudStar_min⟩, fun ud ⟨hud_mem, hud_min⟩ ↦ ?_⟩
  have hz_min : IsMinOn (fun z ↦ ‖z‖ ^ 2) K' (e ud) := by
    rintro z ⟨ud', hud', rfl⟩
    have hle : slackCcfQpObjective c₁ p u_d ud ≤ slackCcfQpObjective c₁ p u_d ud' := hud_min hud'
    rw [he_norm_sq ud, he_norm_sq ud'] at hle
    change ‖e ud‖ ^ 2 ≤ ‖e ud'‖ ^ 2
    linarith
  have he_eq : e ud = zStar := hzStar_uniq (e ud) ⟨⟨ud, hud_mem, rfl⟩, hz_min⟩
  calc
    ud = eInv (e ud) := (he_leftInv ud).symm
    _ = udStar := congr_arg eInv he_eq

/-! ### 2. Robust BLR-CCF-SOCP and RF-CCF-SOCP Convexity and Soundness -/

private lemma augControl_affineCombo {m : ℕ} (u v : EuclideanSpace ℝ (Fin m))
    {a b : ℝ} (hab : a + b = 1) :
    augControl (a • u + b • v) = a • augControl u + b • augControl v := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [hab]
  | cast j => simp

private lemma augMulVec_affineCombo {m p : ℕ} (Ω : Matrix (Fin p) (Fin (m + 1)) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) {a b : ℝ} (hab : a + b = 1) :
    (WithLp.toLp 2 (Ω *ᵥ (augControl (a • u + b • v)).ofLp) : EuclideanSpace ℝ (Fin p)) =
      a • WithLp.toLp 2 (Ω *ᵥ (augControl u).ofLp) +
        b • WithLp.toLp 2 (Ω *ᵥ (augControl v).ofLp) := by
  rw [augControl_affineCombo u v hab]
  ext i
  simp [Matrix.mulVec_add, Matrix.mulVec_smul]

private lemma norm_augMulVec_convex {m p : ℕ} (Ω : Matrix (Fin p) (Fin (m + 1)) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖(WithLp.toLp 2 (Ω *ᵥ (augControl (a • u + b • v)).ofLp) : EuclideanSpace ℝ (Fin p))‖ ≤
      a * ‖(WithLp.toLp 2 (Ω *ᵥ (augControl u).ofLp) : EuclideanSpace ℝ (Fin p))‖ +
        b * ‖(WithLp.toLp 2 (Ω *ᵥ (augControl v).ofLp) : EuclideanSpace ℝ (Fin p))‖ := by
  rw [augMulVec_affineCombo Ω u v hab]
  calc
    ‖a • (WithLp.toLp 2 (Ω *ᵥ (augControl u).ofLp) : EuclideanSpace ℝ (Fin p)) +
        b • (WithLp.toLp 2 (Ω *ᵥ (augControl v).ofLp) : EuclideanSpace ℝ (Fin p))‖
      ≤ ‖a • (WithLp.toLp 2 (Ω *ᵥ (augControl u).ofLp) : EuclideanSpace ℝ (Fin p))‖ +
          ‖b • (WithLp.toLp 2 (Ω *ᵥ (augControl v).ofLp) : EuclideanSpace ℝ (Fin p))‖ :=
        norm_add_le _ _
    _ = a * ‖(WithLp.toLp 2 (Ω *ᵥ (augControl u).ofLp) : EuclideanSpace ℝ (Fin p))‖ +
          b * ‖(WithLp.toLp 2 (Ω *ᵥ (augControl v).ofLp) : EuclideanSpace ℝ (Fin p))‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

@[fun_prop]
private lemma continuous_augControl {m : ℕ} : Continuous (@augControl m) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  induction i using Fin.lastCases with
  | last =>
    simpa [Fin.snoc_last] using continuous_const
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j

@[fun_prop]
private lemma continuous_augMulVec {m p : ℕ} (Ω : Matrix (Fin p) (Fin (m + 1)) ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦
      (WithLp.toLp 2 (Ω *ᵥ (augControl u).ofLp) : EuclideanSpace ℝ (Fin p))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- The robust BLR-CCF-SOCP feasible set is convex when `μ` is affine in `[uᵀ, 1]ᵀ`, `σ` is the
Euclidean norm of `Ω [uᵀ, 1]ᵀ`, and `0 ≤ β`. -/
theorem blrCcfSocpFeasible_convex {m p : ℕ}
    (μ σ : EuclideanSpace ℝ (Fin m) → ℝ)
    {Ξ : EuclideanSpace ℝ (Fin (m + 1))} {Ω : Matrix (Fin p) (Fin (m + 1)) ℝ}
    (β αCx : ℝ)
    (hμ : ∀ u, μ u = ⟪Ξ, augControl u⟫_ℝ)
    (hσ : ∀ u, σ u = ‖WithLp.toLp 2 (Ω *ᵥ (augControl u).ofLp)‖)
    (hβ : 0 ≤ β) :
    Convex ℝ (blrCcfSocpFeasible μ σ β αCx) := by
  intro u hu v hv a b ha hb hab
  rw [mem_blrCcfSocpFeasible_iff] at hu hv ⊢
  have hμ_eq : μ (a • u + b • v) = a * μ u + b * μ v := by
    rw [hμ, hμ, hμ, augControl_affineCombo u v hab, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
  have hσ_le : σ (a • u + b • v) ≤ a * σ u + b * σ v := by
    rw [hσ, hσ, hσ]
    exact norm_augMulVec_convex Ω u v ha hb hab
  have hβ_le : β * σ (a • u + b • v) ≤ a * (β * σ u) + b * (β * σ v) := by
    calc
      β * σ (a • u + b • v) ≤ β * (a * σ u + b * σ v) := mul_le_mul_of_nonneg_left hσ_le hβ
      _ = a * (β * σ u) + b * (β * σ v) := by ring
  have h1 : a * (μ u + β * σ u + αCx) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hu
  have h2 : b * (μ v + β * σ v + αCx) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hv
  have h3 : (a + b) * αCx = αCx := by rw [hab, one_mul]
  linarith

/-- The robust BLR-CCF-SOCP feasible set is closed when `μ` is affine in `[uᵀ, 1]ᵀ` and `σ` is
the Euclidean norm of `Ω [uᵀ, 1]ᵀ`. -/
theorem blrCcfSocpFeasible_isClosed {m p : ℕ}
    (μ σ : EuclideanSpace ℝ (Fin m) → ℝ)
    {Ξ : EuclideanSpace ℝ (Fin (m + 1))} {Ω : Matrix (Fin p) (Fin (m + 1)) ℝ}
    (β αCx : ℝ)
    (hμ : ∀ u, μ u = ⟪Ξ, augControl u⟫_ℝ)
    (hσ : ∀ u, σ u = ‖WithLp.toLp 2 (Ω *ᵥ (augControl u).ofLp)‖) :
    IsClosed (blrCcfSocpFeasible μ σ β αCx) := by
  have hμ_cont : Continuous μ := by
    simpa only [funext hμ] using Continuous.inner continuous_const continuous_augControl
  have hσ_cont : Continuous σ := by
    simpa only [funext hσ] using (continuous_augMulVec Ω).norm
  have hf_cont : Continuous (fun u ↦ μ u + β * σ u + αCx) := by fun_prop
  have hset : blrCcfSocpFeasible μ σ β αCx = (fun u ↦ μ u + β * σ u + αCx) ⁻¹' Set.Iic 0 :=
    rfl
  rw [hset]
  exact isClosed_Iic.preimage hf_cont

/-- Whenever the robust BLR-CCF-SOCP feasible set is nonempty and `0 ≤ β`, there exists a unique
feasible control minimizing `‖u‖ ^ 2`. -/
theorem existsUnique_minNorm_blrCcfSocp {m p : ℕ}
    (μ σ : EuclideanSpace ℝ (Fin m) → ℝ)
    {Ξ : EuclideanSpace ℝ (Fin (m + 1))} {Ω : Matrix (Fin p) (Fin (m + 1)) ℝ}
    (β αCx : ℝ)
    (hμ : ∀ u, μ u = ⟪Ξ, augControl u⟫_ℝ)
    (hσ : ∀ u, σ u = ‖WithLp.toLp 2 (Ω *ᵥ (augControl u).ofLp)‖)
    (hβ : 0 ≤ β)
    (hne : (blrCcfSocpFeasible μ σ β αCx).Nonempty) :
    ∃! uStar, uStar ∈ blrCcfSocpFeasible μ σ β αCx ∧
      IsMinOn (fun u ↦ ‖u‖ ^ 2) (blrCcfSocpFeasible μ σ β αCx) uStar :=
  existsUnique_isMinOn_norm_sq hne
    (blrCcfSocpFeasible_convex μ σ β αCx hμ hσ hβ)
    (blrCcfSocpFeasible_isClosed μ σ β αCx hμ hσ)

/-- The robust RF-CCF-SOCP feasible set is convex when `μHat` is affine in `[uᵀ, 1]ᵀ`, `σHat` is
the Euclidean norm of `ΩHat [uᵀ, 1]ᵀ`, and `0 ≤ β`, `0 ≤ ε`, `0 ≤ ν`, `0 ≤ ι`. -/
theorem rfCcfSocpFeasible_convex {m p : ℕ}
    (μHat σHat : EuclideanSpace ℝ (Fin m) → ℝ)
    {ΞHat : EuclideanSpace ℝ (Fin (m + 1))} {ΩHat : Matrix (Fin p) (Fin (m + 1)) ℝ}
    (β ε ν ι Δ αCx : ℝ)
    (hμ : ∀ u, μHat u = ⟪ΞHat, augControl u⟫_ℝ)
    (hσ : ∀ u, σHat u = ‖WithLp.toLp 2 (ΩHat *ᵥ (augControl u).ofLp)‖)
    (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hι : 0 ≤ ι) :
    Convex ℝ (rfCcfSocpFeasible μHat σHat β ε ν ι Δ αCx) := by
  intro u hu v hv a b ha hb hab
  rw [mem_rfCcfSocpFeasible_iff] at hu hv ⊢
  have hμ_eq : μHat (a • u + b • v) = a * μHat u + b * μHat v := by
    rw [hμ, hμ, hμ, augControl_affineCombo u v hab, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
  have hσ_le : σHat (a • u + b • v) ≤ a * σHat u + b * σHat v := by
    rw [hσ, hσ, hσ]
    exact norm_augMulVec_convex ΩHat u v ha hb hab
  have hβ_le : β * σHat (a • u + b • v) ≤ a * (β * σHat u) + b * (β * σHat v) := by
    calc
      β * σHat (a • u + b • v) ≤ β * (a * σHat u + b * σHat v) :=
        mul_le_mul_of_nonneg_left hσ_le hβ
      _ = a * (β * σHat u) + b * (β * σHat v) := by ring
  have hnorm_le : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
    convexOn_univ_norm.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  have hsq_le : ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
    have hs := (strongConvexOn_norm_sq.convexOn (fun _ ↦ by positivity)).2
      (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    simpa only [smul_eq_mul] using hs
  calc
    μHat (a • u + b • v) + β * σHat (a • u + b • v) +
        ε * (ν * ‖a • u + b • v‖ + ι * ‖a • u + b • v‖ ^ 2 + Δ) + αCx
      ≤ (a * μHat u + b * μHat v) + (a * (β * σHat u) + b * (β * σHat v)) +
          (a * (ε * (ν * ‖u‖ + ι * ‖u‖ ^ 2 + Δ)) +
            b * (ε * (ν * ‖v‖ + ι * ‖v‖ ^ 2 + Δ))) + (a + b) * αCx := by
        rw [hμ_eq, hab, one_mul]
        gcongr
        calc
          ε * (ν * ‖a • u + b • v‖ + ι * ‖a • u + b • v‖ ^ 2 + Δ)
            ≤ ε * (ν * (a * ‖u‖ + b * ‖v‖) + ι * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) +
                (a + b) * Δ) := by
              rw [hab, one_mul]
              gcongr
          _ = a * (ε * (ν * ‖u‖ + ι * ‖u‖ ^ 2 + Δ)) +
                b * (ε * (ν * ‖v‖ + ι * ‖v‖ ^ 2 + Δ)) := by
              ring
    _ = a * (μHat u + β * σHat u + ε * (ν * ‖u‖ + ι * ‖u‖ ^ 2 + Δ) + αCx) +
          b * (μHat v + β * σHat v + ε * (ν * ‖v‖ + ι * ‖v‖ ^ 2 + Δ) + αCx) := by
        ring
    _ ≤ a * 0 + b * 0 := by gcongr
    _ = 0 := by ring

/-- The robust RF-CCF-SOCP feasible set is closed when `μHat` is affine in `[uᵀ, 1]ᵀ` and `σHat`
is the Euclidean norm of `ΩHat [uᵀ, 1]ᵀ`. -/
theorem rfCcfSocpFeasible_isClosed {m p : ℕ}
    (μHat σHat : EuclideanSpace ℝ (Fin m) → ℝ)
    {ΞHat : EuclideanSpace ℝ (Fin (m + 1))} {ΩHat : Matrix (Fin p) (Fin (m + 1)) ℝ}
    (β ε ν ι Δ αCx : ℝ)
    (hμ : ∀ u, μHat u = ⟪ΞHat, augControl u⟫_ℝ)
    (hσ : ∀ u, σHat u = ‖WithLp.toLp 2 (ΩHat *ᵥ (augControl u).ofLp)‖) :
    IsClosed (rfCcfSocpFeasible μHat σHat β ε ν ι Δ αCx) := by
  have hμ_cont : Continuous μHat := by
    simpa only [funext hμ] using Continuous.inner continuous_const continuous_augControl
  have hσ_cont : Continuous σHat := by
    simpa only [funext hσ] using (continuous_augMulVec ΩHat).norm
  have hf_cont : Continuous (fun u ↦
      μHat u + β * σHat u + ε * (ν * ‖u‖ + ι * ‖u‖ ^ 2 + Δ) + αCx) := by fun_prop
  have hset : rfCcfSocpFeasible μHat σHat β ε ν ι Δ αCx =
      (fun u ↦ μHat u + β * σHat u + ε * (ν * ‖u‖ + ι * ‖u‖ ^ 2 + Δ) + αCx) ⁻¹' Set.Iic 0 :=
    rfl
  rw [hset]
  exact isClosed_Iic.preimage hf_cont

/-- Whenever the robust RF-CCF-SOCP feasible set is nonempty and `0 ≤ β`, `0 ≤ ε`, `0 ≤ ν`,
`0 ≤ ι`, there exists a unique feasible control minimizing `‖u‖ ^ 2`. -/
theorem existsUnique_minNorm_rfCcfSocp {m p : ℕ}
    (μHat σHat : EuclideanSpace ℝ (Fin m) → ℝ)
    {ΞHat : EuclideanSpace ℝ (Fin (m + 1))} {ΩHat : Matrix (Fin p) (Fin (m + 1)) ℝ}
    (β ε ν ι Δ αCx : ℝ)
    (hμ : ∀ u, μHat u = ⟪ΞHat, augControl u⟫_ℝ)
    (hσ : ∀ u, σHat u = ‖WithLp.toLp 2 (ΩHat *ᵥ (augControl u).ofLp)‖)
    (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hι : 0 ≤ ι)
    (hne : (rfCcfSocpFeasible μHat σHat β ε ν ι Δ αCx).Nonempty) :
    ∃! uStar, uStar ∈ rfCcfSocpFeasible μHat σHat β ε ν ι Δ αCx ∧
      IsMinOn (fun u ↦ ‖u‖ ^ 2) (rfCcfSocpFeasible μHat σHat β ε ν ι Δ αCx) uStar :=
  existsUnique_isMinOn_norm_sq hne
    (rfCcfSocpFeasible_convex μHat σHat β ε ν ι Δ αCx hμ hσ hβ hε hν hι)
    (rfCcfSocpFeasible_isClosed μHat σHat β ε ν ι Δ αCx hμ hσ)

/-- Robust BLR-CCF-SOCP feasibility implies true CCF-QP feasibility under the pointwise Gaussian
process confidence bound `|lieDeriv C dyn x u - μ u| ≤ β * σ u`. -/
theorem mem_ccfQpFeasible_of_mem_blrCcfSocpFeasible {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) (μ σ : EuclideanSpace ℝ (Fin m) → ℝ) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin m))
    (hbound : |lieDeriv C dyn x u - μ u| ≤ β * σ u)
    (hu : u ∈ blrCcfSocpFeasible μ σ β (α (C x))) :
    u ∈ ccfQpFeasible C α dyn x := by
  rw [mem_ccfQpFeasible_iff]
  rw [mem_blrCcfSocpFeasible_iff] at hu
  linarith [(abs_sub_le_iff.mp hbound).1]

/-- Robust RF-CCF-SOCP feasibility implies true CCF-QP feasibility under the pointwise random
feature confidence bound. -/
theorem mem_ccfQpFeasible_of_mem_rfCcfSocpFeasible {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) (μHat σHat : EuclideanSpace ℝ (Fin m) → ℝ)
    (β ε ν ι Δ : ℝ) (u : EuclideanSpace ℝ (Fin m))
    (hbound : |lieDeriv C dyn x u - μHat u| ≤
      β * σHat u + ε * (ν * ‖u‖ + ι * ‖u‖ ^ 2 + Δ))
    (hu : u ∈ rfCcfSocpFeasible μHat σHat β ε ν ι Δ (α (C x))) :
    u ∈ ccfQpFeasible C α dyn x := by
  rw [mem_ccfQpFeasible_iff]
  rw [mem_rfCcfSocpFeasible_iff] at hu
  linarith [(abs_sub_le_iff.mp hbound).1]

/-! ### 2a. Canonical Second-Order Cone and Quadratic Program Bridges -/

/-- Exact bridge between `blrCcfSocpFeasible` and Lorentz cone membership in
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p))` when `μ` is affine in `[uᵀ, 1]ᵀ`,
`σ u = ‖Ω [uᵀ, 1]ᵀ‖₂`, and `0 ≤ β`. -/
theorem mem_blrCcfSocpFeasible_iff_mem_secondOrderCone {m p : ℕ}
    (μ σ : EuclideanSpace ℝ (Fin m) → ℝ)
    {Ξ : EuclideanSpace ℝ (Fin (m + 1))} {Ω : Matrix (Fin p) (Fin (m + 1)) ℝ}
    (β αCx : ℝ)
    (hμ : ∀ u, μ u = ⟪Ξ, augControl u⟫_ℝ)
    (hσ : ∀ u, σ u = ‖WithLp.toLp 2 (Ω *ᵥ (augControl u).ofLp)‖)
    (hβ : 0 ≤ β) (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ blrCcfSocpFeasible μ σ β αCx ↔
      WithLp.toLp 2 (-(⟪Ξ, augControl u⟫_ℝ + αCx),
          β • (WithLp.toLp 2 (Ω *ᵥ (augControl u).ofLp))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p)) := by
  rw [mem_blrCcfSocpFeasible_iff, ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst,
    WithLp.toLp_snd, norm_smul, Real.norm_of_nonneg hβ, hμ u, hσ u]
  constructor <;> intro h <;> linarith

/-- Algebraic equivalence between `ccfQpObjective c₁ u_d u` and `Optimization.qpObj` with
Hessian `(2 * (1 + c₁)) • 1` and linear term `(-2 * c₁) • u_d.ofLp`, up to `c₁ * ‖u_d‖ ^ 2`. -/
theorem ccfQpObjective_eq_qpObj_add {m : ℕ} (c₁ : ℝ) (u_d u : EuclideanSpace ℝ (Fin m)) :
    ccfQpObjective c₁ u_d u =
      Optimization.qpObj ((2 * (1 + c₁)) • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((-2 * c₁) • u_d.ofLp) u.ofLp + c₁ * ‖u_d‖ ^ 2 := by
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin m), ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := fun x y ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hnorm_sq : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
    rw [← real_inner_self_eq_norm_sq, hinner u u]
  rw [ccfQpObjective_def, norm_sub_sq_real, hinner u u_d, dotProduct_comm u.ofLp u_d.ofLp, hnorm_sq,
    Optimization.qpObj_def, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Exact bridge between `ccfQpFeasible` and `Optimization.IsQPFeasible` (`A u ≤ b`) with
single-row actuation gradient matrix
`A = Matrix.replicateRow (Fin 1) ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp)` and scalar bound
`b _ = -(⟪gradient C x, dyn.drift x⟫_ℝ + α (C x))`. -/
theorem mem_ccfQpFeasible_iff_isQPFeasible {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ ccfQpFeasible C α dyn x ↔
      Optimization.IsQPFeasible
        (Matrix.replicateRow (Fin 1) ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp))
        (fun _ : Fin 1 ↦ -(⟪gradient C x, dyn.drift x⟫_ℝ + α (C x))) u.ofLp := by
  have hinner : ⟪WithLp.toLp 2 ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp), u⟫_ℝ =
      ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp) ⬝ᵥ u.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [mem_ccfQpFeasible_iff, lieDeriv_eq_inner_add, hinner, Optimization.isQPFeasible_iff,
    Matrix.replicateRow_mulVec_eq_const]
  exact ⟨fun h _ ↦ by dsimp only [Function.const_apply]; linarith,
    fun h ↦ by have h0 := h 0; dsimp only [Function.const_apply] at h0; linarith⟩

/-- Exact equivalence between `ccfQpObjective` minimization on `ccfQpFeasible` and canonical
quadratic program primal optimality `Optimization.IsQPPrimalOpt`. -/
theorem isMinOn_ccfQpObjective_iff_isQPPrimalOpt {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) (c₁ : ℝ) (u_d uStar : EuclideanSpace ℝ (Fin m)) :
    uStar ∈ ccfQpFeasible C α dyn x ∧
        IsMinOn (ccfQpObjective c₁ u_d) (ccfQpFeasible C α dyn x) uStar ↔
      Optimization.IsQPPrimalOpt
        ((2 * (1 + c₁)) • (1 : Matrix (Fin m) (Fin m) ℝ)) ((-2 * c₁) • u_d.ofLp)
        (Matrix.replicateRow (Fin 1) ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp))
        (fun _ : Fin 1 ↦ -(⟪gradient C x, dyn.drift x⟫_ℝ + α (C x))) uStar.ofLp := by
  rw [Optimization.isQPPrimalOpt_iff, ← mem_ccfQpFeasible_iff_isQPFeasible C α dyn x uStar]
  refine and_congr_right fun _ ↦ ⟨fun hmin q hq ↦ ?_, fun hopt v hv ↦ ?_⟩
  · have hv_mem : WithLp.toLp 2 q ∈ ccfQpFeasible C α dyn x :=
      (mem_ccfQpFeasible_iff_isQPFeasible C α dyn x (WithLp.toLp 2 q)).mpr hq
    have hle : ccfQpObjective c₁ u_d uStar ≤ ccfQpObjective c₁ u_d (WithLp.toLp 2 q) :=
      hmin hv_mem
    rw [ccfQpObjective_eq_qpObj_add c₁ u_d uStar,
      ccfQpObjective_eq_qpObj_add c₁ u_d (WithLp.toLp 2 q)] at hle
    exact (add_le_add_iff_right _).mp hle
  · have hv_feas : Optimization.IsQPFeasible
        (Matrix.replicateRow (Fin 1) ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp))
        (fun _ : Fin 1 ↦ -(⟪gradient C x, dyn.drift x⟫_ℝ + α (C x))) v.ofLp :=
      (mem_ccfQpFeasible_iff_isQPFeasible C α dyn x v).mp hv
    have hle := hopt v.ofLp hv_feas
    change ccfQpObjective c₁ u_d uStar ≤ ccfQpObjective c₁ u_d v
    rw [ccfQpObjective_eq_qpObj_add c₁ u_d uStar, ccfQpObjective_eq_qpObj_add c₁ u_d v]
    linarith

/-- Whenever `0 ≤ c₁` and `ccfQpFeasible C α dyn x` is nonempty, the canonical
`Optimization.IsQPPrimalOpt` formulation of `CCF-QP` admits a unique optimal primal vector,
via `Optimization.existsUnique_isQPPrimalOpt_of_posDef`. -/
theorem existsUnique_isQPPrimalOpt_ccfQp {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (u_d : EuclideanSpace ℝ (Fin m)) (hne : (ccfQpFeasible C α dyn x).Nonempty) :
    ∃! pStar : Fin m → ℝ,
      Optimization.IsQPPrimalOpt
        ((2 * (1 + c₁)) • (1 : Matrix (Fin m) (Fin m) ℝ)) ((-2 * c₁) • u_d.ofLp)
        (Matrix.replicateRow (Fin 1) ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp))
        (fun _ : Fin 1 ↦ -(⟪gradient C x, dyn.drift x⟫_ℝ + α (C x))) pStar := by
  have hH : ((2 * (1 + c₁)) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (show 0 < 2 * (1 + c₁) by linarith)
  obtain ⟨u₀, hu₀⟩ := hne
  exact Optimization.existsUnique_isQPPrimalOpt_of_posDef hH ((-2 * c₁) • u_d.ofLp)
    (Matrix.replicateRow (Fin 1) ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp))
    (fun _ : Fin 1 ↦ -(⟪gradient C x, dyn.drift x⟫_ℝ + α (C x)))
    ⟨u₀.ofLp, (mem_ccfQpFeasible_iff_isQPFeasible C α dyn x u₀).mp hu₀⟩

/-! ### 3. Continuous-Time Certificate Function Safety and Exponential Stability -/

/-- Any closed-loop trajectory satisfying the linear comparison inequality
`lieDeriv C dyn (γ t) (u t) + c_α * C (γ t) ≤ 0` on `[0, T]` satisfies the exponential decay
bound `C (γ t) ≤ Real.exp (-c_α * t) * C (γ 0)` for all `t ∈ [0, T]`. -/
theorem clf_exp_decay_of_closedLoop {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (c_α : ℝ) (dyn : ControlAffineDynamics n m)
    (T : ℝ) (hT : 0 ≤ T)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (hγ : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (dyn.rhs (γ t) (u t)) t)
    (hC : ∀ t ∈ Set.Icc 0 T, HasGradientAt C (gradient C (γ t)) (γ t))
    (hu : ∀ t ∈ Set.Icc 0 T, u t ∈ ccfQpFeasible C (fun r ↦ c_α * r) dyn (γ t)) :
    ∀ t ∈ Set.Icc 0 T, C (γ t) ≤ Real.exp (-c_α * t) * C (γ 0) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · intro t ht
    simp only [Set.Icc_self, Set.mem_singleton_iff] at ht
    subst ht
    simp
  let g : ℝ → ℝ := fun t ↦ Real.exp (c_α * t) * C (γ t)
  let g' : ℝ → ℝ := fun t ↦
    Real.exp (c_α * t) * (lieDeriv C dyn (γ t) (u t) + c_α * C (γ t))
  have hg_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt g (g' t) t := by
    intro t ht
    have hCγ : HasDerivAt (fun s ↦ C (γ s)) (lieDeriv C dyn (γ t) (u t)) t := by
      simpa only [Function.comp_def, lieDeriv_def, toDual_apply_apply] using
        (hC t ht).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    have hexp : HasDerivAt (fun s ↦ Real.exp (c_α * s)) (Real.exp (c_α * t) * c_α) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul c_α).exp
    convert hexp.mul hCγ using 1
    simp only [g']
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_right : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt g (g' t) (Set.Ici t) t :=
    fun t ht ↦ (hg_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hg_bound : ∀ t ∈ Set.Ico 0 T, g' t ≤ 0 := by
    intro t ht
    have ht_icc := Set.Ico_subset_Icc_self ht
    have hfeas := (mem_ccfQpFeasible_iff C (fun r ↦ c_α * r) dyn (γ t) (u t)).mp (hu t ht_icc)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hfeas
  have hg_le : ∀ ⦃t⦄, t ∈ Set.Icc 0 T → g t ≤ C (γ 0) :=
    image_le_of_deriv_right_le_deriv_boundary hg_cont hg_right
      (by simp [g]) continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const _ _ _) hg_bound
  intro t ht
  have hgt := hg_le ht
  calc
    C (γ t) = Real.exp (-c_α * t) * g t := by
      simp only [g, ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-c_α * t) * C (γ 0) :=
      mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le

/-- Any closed-loop trajectory satisfying `C (γ 0) ≤ 0` and the linear CBF inequality
`lieDeriv C dyn (γ t) (u t) + c_α * C (γ t) ≤ 0` on `[0, T]` remains in `{x | C x ≤ 0}`
throughout `[0, T]`. -/
theorem cbf_safety_of_closedLoop {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (c_α : ℝ) (dyn : ControlAffineDynamics n m)
    (T : ℝ) (hT : 0 ≤ T)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (hγ : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (dyn.rhs (γ t) (u t)) t)
    (hC : ∀ t ∈ Set.Icc 0 T, HasGradientAt C (gradient C (γ t)) (γ t))
    (hu : ∀ t ∈ Set.Icc 0 T, u t ∈ ccfQpFeasible C (fun r ↦ c_α * r) dyn (γ t))
    (h0 : C (γ 0) ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, C (γ t) ≤ 0 := by
  intro t ht
  exact (clf_exp_decay_of_closedLoop C c_α dyn T hT γ u hγ hC hu t ht).trans
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h0)

end Papers.arxiv_2406_06514
