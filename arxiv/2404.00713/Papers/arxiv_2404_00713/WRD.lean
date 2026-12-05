module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqing Jia, Ashley Prater-Bennette, Lixin
   Shen, "Computing Proximity Operators of Scale and Signed Permutation Invariant Functions",
   arXiv:2404.00713v1, https://arxiv.org/abs/2404.00713. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_00713/README.md.
-/

public import Papers.arxiv_2404_00713.Geometry

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Proximity Operator Equivariance and the WRD Reduction

This module formalizes the proximity operator equivariance, orthant/monotone-cone preservation,
and the three-step WRD ($\vw$-step, $r$-step, $d$-step) reduction from Section 2 of
*Computing Proximity Operators of Scale and Signed Permutation Invariant Functions*
(`arXiv:2404.00713v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00713.proxOp_signedPermInvariant`,
  `Papers.arxiv_2404_00713.proxOp_scaleInvariant`:
  equivariance of `proxOp` under signed permutations and positive scaling.
- `Papers.arxiv_2404_00713.nonneg_apply_of_mem_proxOp`,
  `Papers.arxiv_2404_00713.proxOp_subset_nonnegOrthant_of_pos`,
  `Papers.arxiv_2404_00713.absVec_mem_proxOp`,
  `Papers.arxiv_2404_00713.exists_mem_proxOp_monotoneCone`:
  positive-coordinate preservation, repaired orthant inclusion, absolute-value stability, and
  monotone-cone selection.
- `Papers.arxiv_2404_00713.wrdF`, `Papers.arxiv_2404_00713.wrdG`,
  `Papers.arxiv_2404_00713.wrdF_smul_eq_wrdG`,
  `Papers.arxiv_2404_00713.exists_isMinOn_wrdG`,
  `Papers.arxiv_2404_00713.inner_pos_of_isMinOn_wrdG`,
  `Papers.arxiv_2404_00713.wrd_mem_proxOp_of_isMinOn`,
  `Papers.arxiv_2404_00713.mem_proxOp_inter_nonneg_iff_wrd`,
  `Papers.arxiv_2404_00713.mem_proxOp_iff_wrd_of_pos`:
  the WRD ($\vw$-step, $r$-step, $d$-step) characterization of `proxOp f (1 / ρ) x`.

## Source correspondence

Corresponds to `\label{lem:properties}`, and
`\eqref{def:F}`–`\eqref{def:G}` in Section 2 of `MP_Main.tex`.

## Formalization Notes

- In `\label{lemma:prox}`, the claim $\mathrm{prox}_{\lambda f}(\vx) \subseteq \mathbb{R}^n_+$ for
  $\vx \in \mathbb{R}^n_\downarrow$ fails when $\vx$ has zero coordinates (flipping a sign on a
  zero coordinate preserves both $f(\vu)$ and $\|\vu - \vx\|_2$); similarly, `\label{thm:main}`
  characterizes $\mathrm{prox}_{\frac{1}{\rho} f}(\vx) \cap \mathbb{R}^n_+$ (and equals the full
  $\mathrm{prox}_{\frac{1}{\rho} f}(\vx)$ when all entries of $\vx$ are strictly positive).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2404_00713

/-! ### 3. Equivariance and monotonicity properties (`lem:properties`, `lemma:prox`) -/

section ProxProperties

variable {n : ℕ}

/-- Signed permutation equivariance of `proxOp`. -/
theorem proxOp_signedPermInvariant {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsSignedPermInvariant f) (p : SignedPerm n) {lam : ℝ} (hlam : 0 < lam)
    {u x : EuclideanSpace ℝ (Fin n)} :
    u ∈ proxOp f lam x ↔ signedPermAct p u ∈ proxOp f lam (signedPermAct p x) := by
  rw [mem_proxOp_iff hlam, mem_proxOp_iff hlam, isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hu v
    have hnorm1 : ‖signedPermAct p u - signedPermAct p x‖ = ‖u - x‖ := by
      rw [← signedPermAct_sub, norm_signedPermAct]
    have hnorm2 : ‖signedPermAct p⁻¹ v - x‖ = ‖v - signedPermAct p x‖ := by
      calc ‖signedPermAct p⁻¹ v - x‖
          = ‖signedPermAct p (signedPermAct p⁻¹ v - x)‖ := (norm_signedPermAct p _).symm
        _ = ‖v - signedPermAct p x‖ := by rw [signedPermAct_sub, signedPermAct_cancel_inv]
    simpa [hnorm1, hnorm2, hf p u, hf p⁻¹ v] using hu (signedPermAct p⁻¹ v)
  · intro hu v
    have hnorm1 : ‖signedPermAct p u - signedPermAct p x‖ = ‖u - x‖ := by
      rw [← signedPermAct_sub, norm_signedPermAct]
    have hnorm2 : ‖signedPermAct p v - signedPermAct p x‖ = ‖v - x‖ := by
      rw [← signedPermAct_sub, norm_signedPermAct]
    simpa [hnorm1, hnorm2, hf p u, hf p v] using hu (signedPermAct p v)

theorem proxOp_eq_preimage_signedPermAct {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsSignedPermInvariant f) (p : SignedPerm n) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxOp f lam x = signedPermAct p ⁻¹' proxOp f lam (signedPermAct p x) := by
  ext u; exact proxOp_signedPermInvariant hf p hlam

theorem proxOp_eq_image_signedPermAct {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsSignedPermInvariant f) (p : SignedPerm n) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxOp f lam x = signedPermAct p⁻¹ '' proxOp f lam (signedPermAct p x) := by
  ext u
  rw [proxOp_signedPermInvariant hf p hlam]
  exact ⟨fun hu ↦ ⟨signedPermAct p u, hu, signedPermAct_inv_cancel p u⟩,
    by rintro ⟨v, hv, rfl⟩; simpa using hv⟩

/-- Scale equivariance of `proxOp`. -/
theorem proxOp_scaleInvariant {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsScaleInvariant f)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {u x : EuclideanSpace ℝ (Fin n)} :
    u ∈ proxOp f lam (α • x) ↔ ∃ v ∈ proxOp f (lam / α ^ 2) x, u = α • v := by
  have hlam' : 0 < lam / α ^ 2 := div_pos hlam (sq_pos_of_pos hα)
  have hquad : ∀ w : EuclideanSpace ℝ (Fin n),
      1 / (2 * lam) * ‖α • w - α • x‖ ^ 2 = 1 / (2 * (lam / α ^ 2)) * ‖w - x‖ ^ 2 := fun w ↦ by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
    field_simp [hα.ne', hlam.ne']
  constructor
  · intro hu
    refine ⟨α⁻¹ • u, ?_, by rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]⟩
    rw [mem_proxOp_iff hlam', isMinOn_univ_iff]
    rw [mem_proxOp_iff hlam, isMinOn_univ_iff] at hu
    intro w
    have h := hu (α • w)
    have hαu : α • (α⁻¹ • u) = u := by rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
    calc ((1 / (2 * (lam / α ^ 2)) * ‖α⁻¹ • u - x‖ ^ 2 : ℝ) : EReal) + f (α⁻¹ • u)
        = ((1 / (2 * lam) * ‖u - α • x‖ ^ 2 : ℝ) : EReal) + f u := by
          rw [← hquad (α⁻¹ • u), hαu, ← hf α hα (α⁻¹ • u), hαu]
      _ ≤ ((1 / (2 * lam) * ‖α • w - α • x‖ ^ 2 : ℝ) : EReal) + f (α • w) := h
      _ = ((1 / (2 * (lam / α ^ 2)) * ‖w - x‖ ^ 2 : ℝ) : EReal) + f w := by
          rw [hquad w, hf α hα w]
  · rintro ⟨v, hv, rfl⟩
    rw [mem_proxOp_iff hlam, isMinOn_univ_iff]
    rw [mem_proxOp_iff hlam', isMinOn_univ_iff] at hv
    intro w
    have h := hv (α⁻¹ • w)
    have hαw : α • (α⁻¹ • w) = w := by rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
    rw [hquad v, hf α hα v]
    calc ((1 / (2 * (lam / α ^ 2)) * ‖v - x‖ ^ 2 : ℝ) : EReal) + f v
        ≤ ((1 / (2 * (lam / α ^ 2)) * ‖α⁻¹ • w - x‖ ^ 2 : ℝ) : EReal) + f (α⁻¹ • w) := h
      _ = ((1 / (2 * lam) * ‖w - α • x‖ ^ 2 : ℝ) : EReal) + f w := by
          rw [← hquad (α⁻¹ • w), hαw, ← hf α hα (α⁻¹ • w), hαw]

private noncomputable def absVec (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ |u i|

private lemma exists_signedPerm_absVec {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_perm : IsSignedPermInvariant f) (u : EuclideanSpace ℝ (Fin n)) :
    f (absVec u) = f u := by
  classical
  let p : SignedPerm n := ⟨1, fun i ↦ decide (u i < 0)⟩
  have hp : signedPermAct p u = absVec u := by
    ext i
    simp only [signedPermAct_apply, p, inv_one, Equiv.Perm.one_apply, decide_eq_true_eq,
      absVec, PiLp.toLp_apply]
    split_ifs with hneg
    · rw [abs_of_neg hneg]; ring
    · rw [abs_of_nonneg (not_lt.mp hneg), one_mul]
  rw [← hp, hf_perm p u]

/-- Positive-coordinate preservation for `proxOp`. -/
theorem nonneg_apply_of_mem_proxOp {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_perm : IsSignedPermInvariant f) (hf_lsc : IsProperLsc f) {lam : ℝ} (hlam : 0 < lam)
    {x u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ proxOp f lam x)
    {i : Fin n} (hxi : 0 < x i) : 0 ≤ u i := by
  classical
  let p : SignedPerm n := ⟨1, fun j ↦ decide (j = i)⟩
  let u' : EuclideanSpace ℝ (Fin n) := signedPermAct p u
  have hmin := (mem_proxOp_iff hlam).mp hu (Set.mem_univ u')
  simp only [Set.mem_ofPred_eq] at hmin
  have hfu_bot : f u ≠ ⊥ := hf_lsc.1 u
  have hfu_top : f u ≠ ⊤ := apply_ne_top_of_mem_proxOp hf_lsc hlam hu
  rw [hf_perm p u, ← EReal.coe_toReal hfu_top hfu_bot, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hmin
  have hnorm_le : ‖u - x‖ ^ 2 ≤ ‖u' - x‖ ^ 2 := by
    have hc : 0 < 1 / (2 * lam) := by positivity
    nlinarith
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hnorm_le
  change ∑ j : Fin n, (u j - x j) ^ 2 ≤ ∑ j : Fin n, (u' j - x j) ^ 2 at hnorm_le
  have hdiff : ∑ j : Fin n, (u' j - x j) ^ 2 - ∑ j : Fin n, (u j - x j) ^ 2 = 4 * u i * x i := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i]
    · have hui : u' i = -u i := by simp [u', p]; rfl
      rw [hui]; ring
    · intro j hj
      have huj : u' j = u j := by simp [u', p, hj]; rfl
      rw [huj, sub_self]
  nlinarith

/-- Repaired orthant inclusion for strictly positive `x`. -/
theorem proxOp_subset_nonnegOrthant_of_pos {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_perm : IsSignedPermInvariant f) (hf_lsc : IsProperLsc f) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i : Fin n, 0 < x i) :
    proxOp f lam x ⊆ nonnegOrthant n :=
  fun _ hu i ↦ nonneg_apply_of_mem_proxOp hf_perm hf_lsc hlam hu (hx i)

/-- Coordinatewise absolute value preserves membership in `proxOp f lam x`. -/
theorem absVec_mem_proxOp {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_perm : IsSignedPermInvariant f) {lam : ℝ} (hlam : 0 < lam)
    {x u : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) (hu : u ∈ proxOp f lam x) :
    (WithLp.toLp 2 fun i : Fin n ↦ |u i|) ∈ proxOp f lam x := by
  have hf_eq : f (absVec u) = f u := exists_signedPerm_absVec hf_perm u
  have hnorm_le : ‖absVec u - x‖ ^ 2 ≤ ‖u - x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change (|u i| - x i) ^ 2 ≤ (u i - x i) ^ 2
    nlinarith [le_abs_self (u i), sq_abs (u i), hx i]
  rw [mem_proxOp_iff hlam, isMinOn_univ_iff] at hu ⊢
  intro v
  have hle : ((1 / (2 * lam) * ‖absVec u - x‖ ^ 2 : ℝ) : EReal) + f (absVec u) ≤
      ((1 / (2 * lam) * ‖u - x‖ ^ 2 : ℝ) : EReal) + f u := by
    rw [hf_eq]
    exact add_le_add (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hnorm_le (by positivity)))
      le_rfl
  exact hle.trans (hu v)

/-- Monotone-cone selection from `proxOp f lam x`. -/
theorem exists_mem_proxOp_monotoneCone {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_perm : IsSignedPermInvariant f) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hne : (proxOp f lam x).Nonempty) :
    ∃ u ∈ proxOp f lam x, u ∈ monotoneCone n := by
  obtain ⟨u₀, hu₀⟩ := hne
  let uAbs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ |u₀ i|
  have huAbs : uAbs ∈ proxOp f lam x :=
    absVec_mem_proxOp hf_perm hlam (monotoneCone_subset_nonnegOrthant n hx) hu₀
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc (WithLp.ofLp uAbs)
  let uSort : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ uAbs (σ i)
  have huSort_mono : uSort ∈ monotoneCone n :=
    ⟨fun i ↦ abs_nonneg (u₀ (σ i)), fun _ _ hij ↦ Tuple.antitone_sortDesc (WithLp.ofLp uAbs) hij⟩
  let p : SignedPerm n := ⟨σ⁻¹, fun _ ↦ false⟩
  have hp_eq : signedPermAct p uAbs = uSort := by
    ext i; simp only [signedPermAct_apply, p, Bool.false_eq_true, ↓reduceIte, one_mul, uSort]; rfl
  have hf_eq : f uSort = f uAbs := by rw [← hp_eq, hf_perm p uAbs]
  have hmono_var : Monovary (WithLp.ofLp x) (WithLp.ofLp uSort) := fun i j hij ↦
    hx.2 j i (le_of_lt (lt_of_not_ge fun hle ↦ not_le_of_gt hij (huSort_mono.2 i j hle)))
  have hrearr : ∑ i : Fin n, x i * uAbs i ≤ ∑ i : Fin n, x i * uAbs (σ i) := by
    have h := hmono_var.sum_mul_comp_perm_le_sum_mul (σ := σ⁻¹)
    simpa [uSort, Function.comp_apply] using h
  have hnorm_sq : ‖uSort - x‖ ^ 2 ≤ ‖uAbs - x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change ∑ i : Fin n, (uSort i - x i) ^ 2 ≤ ∑ i : Fin n, (uAbs i - x i) ^ 2
    have h1 : ∑ i : Fin n, (uSort i - x i) ^ 2 =
        (∑ i : Fin n, uAbs (σ i) ^ 2) - 2 * (∑ i : Fin n, x i * uAbs (σ i)) +
          ∑ i : Fin n, x i ^ 2 := by
      simp only [uSort, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) rfl
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have h2 : ∑ i : Fin n, (uAbs i - x i) ^ 2 =
        (∑ i : Fin n, uAbs i ^ 2) - 2 * (∑ i : Fin n, x i * uAbs i) +
          ∑ i : Fin n, x i ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) rfl
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hsum_eq : ∑ i : Fin n, uAbs (σ i) ^ 2 = ∑ i : Fin n, uAbs i ^ 2 :=
      Equiv.sum_comp σ (fun i ↦ uAbs i ^ 2)
    linarith
  refine ⟨uSort, ?_, huSort_mono⟩
  rw [mem_proxOp_iff hlam, isMinOn_univ_iff] at huAbs ⊢
  intro v
  have hle : ((1 / (2 * lam) * ‖uSort - x‖ ^ 2 : ℝ) : EReal) + f uSort ≤
      ((1 / (2 * lam) * ‖uAbs - x‖ ^ 2 : ℝ) : EReal) + f uAbs := by
    rw [hf_eq]
    exact add_le_add (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hnorm_sq (by positivity)))
      le_rfl
  exact hle.trans (huAbs v)

end ProxProperties

/-! ### 4. The WRD procedure (`thm:main`) -/

section WRDProcedure

variable {n : ℕ}

/-- Objective function $F(u) = \frac{\rho}{2}\|u - x\|_2^2 + f(u)$. -/
noncomputable def wrdF (f : EuclideanSpace ℝ (Fin n) → EReal) (ρ : ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((ρ / 2 * ‖u - x‖ ^ 2 : ℝ) : EReal) + f u

lemma wrdF_def (f : EuclideanSpace ℝ (Fin n) → EReal) (ρ : ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) :
    wrdF f ρ x u = ((ρ / 2 * ‖u - x‖ ^ 2 : ℝ) : EReal) + f u := rfl

/-- Sphere-step objective function $G(w) = -\frac{\rho}{2}\langle x, w\rangle^2 + f(w)$. -/
noncomputable def wrdG (f : EuclideanSpace ℝ (Fin n) → EReal) (ρ : ℝ)
    (x w : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((-(ρ / 2) * ⟪x, w⟫_ℝ ^ 2 : ℝ) : EReal) + f w

lemma wrdG_def (f : EuclideanSpace ℝ (Fin n) → EReal) (ρ : ℝ)
    (x w : EuclideanSpace ℝ (Fin n)) :
    wrdG f ρ x w = ((-(ρ / 2) * ⟪x, w⟫_ℝ ^ 2 : ℝ) : EReal) + f w := rfl

theorem wrdF_smul_eq_wrdG {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_scale : IsScaleInvariant f) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ unitSphere n) {r : ℝ} (hr : 0 < r) :
    wrdF f ρ x (r • w) =
      ((ρ / 2 * (r - ⟪x, w⟫_ℝ) ^ 2 + ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) + wrdG f ρ x w := by
  have hnorm_sq : ‖r • w - x‖ ^ 2 = r ^ 2 - 2 * r * ⟪x, w⟫_ℝ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr.le, mem_unitSphere_iff.mp hw, mul_one,
      real_inner_smul_left, real_inner_comm w x]
    ring
  rw [wrdF_def, wrdG_def, hnorm_sq, hf_scale r hr w, ← add_assoc, ← EReal.coe_add]
  congr 2; ring

private lemma lowerSemicontinuous_coe_add_lsc {X : Type*} [TopologicalSpace X]
    {q : X → ℝ} {f : X → EReal} (hq : Continuous q) (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun z ↦ (q z : EReal) + f z) := by
  intro z y hy
  dsimp only at hy
  induction y with
  | bot =>
    have hfz : (⊥ : EReal) < f z := bot_lt_iff_ne_bot.2 fun hb ↦ by
      rw [hb, EReal.add_bot] at hy; exact not_lt_bot hy
    filter_upwards [hf z ⊥ hfz] with w hfw
    exact bot_lt_iff_ne_bot.2
      (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, bot_lt_iff_ne_bot.1 hfw⟩)
  | top => exact False.elim (not_top_lt hy)
  | coe r =>
    have hfz : ((r - q z : ℝ) : EReal) < f z := by
      rcases eq_or_ne (f z) ⊥ with hb | hb
      · rw [hb, EReal.add_bot] at hy; exact False.elim (not_lt_bot hy)
      · rcases eq_or_ne (f z) ⊤ with ht | ht
        · rw [ht]; exact EReal.coe_lt_top _
        · rw [← EReal.coe_toReal ht hb, ← EReal.coe_add] at hy
          have hy' : r < q z + (f z).toReal := EReal.coe_lt_coe_iff.1 hy
          rw [← EReal.coe_toReal ht hb, EReal.coe_lt_coe_iff]
          linarith
    obtain ⟨t, ht1, ht2⟩ := exists_between hfz
    have ht_real : ∃ s : ℝ, t = (s : EReal) := by
      induction t with
      | bot => exact False.elim (not_lt_bot ht1)
      | top => exact False.elim (not_top_lt ht2)
      | coe s => exact ⟨s, rfl⟩
    rcases ht_real with ⟨s, rfl⟩
    have hrs : r - q z < s := EReal.coe_lt_coe_iff.1 ht1
    have hq_ev : ∀ᶠ w in nhds z, r - s < q w :=
      (hq.continuousAt (x := z)).eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hf z (s : EReal) ht2, hq_ev] with w hfw hqw
    calc (r : EReal) = (((r - s) + s : ℝ) : EReal) := by congr 1; ring
      _ = ((r - s : ℝ) : EReal) + (s : EReal) := EReal.coe_add _ _
      _ ≤ (q w : EReal) + (s : EReal) := add_le_add (EReal.coe_le_coe_iff.2 hqw.le) le_rfl
      _ < (q w : EReal) + f w := EReal.add_lt_add_left_coe hfw (q w)

theorem lowerSemicontinuous_wrdG {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : LowerSemicontinuous f) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    LowerSemicontinuous (wrdG f ρ x) := by
  refine lowerSemicontinuous_coe_add_lsc ?_ hf
  have hinner : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪x, w⟫_ℝ) :=
    continuous_const.inner continuous_id
  fun_prop

theorem exists_isMinOn_wrdG [NeZero n] {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : LowerSemicontinuous f) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ wStar ∈ unitSpherePlus n, IsMinOn (wrdG f ρ x) (unitSpherePlus n) wStar := by
  let Φ := wrdG f ρ x
  have hΦ : LowerSemicontinuous Φ := lowerSemicontinuous_wrdG hf ρ x
  have hK : IsCompact (unitSpherePlus n) := isCompact_unitSpherePlus n
  have hKne : (unitSpherePlus n).Nonempty := unitSpherePlus_nonempty
  let S : unitSpherePlus n → Set (EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ unitSpherePlus n ∩ {w | Φ w ≤ Φ z.1}
  have hS_closed : ∀ z, IsClosed (S z) := fun z ↦
    hK.isClosed.inter (hΦ.isClosed_preimage (Φ z.1))
  have hS_comp : ∀ z, IsCompact (S z) := fun z ↦
    hK.inter_right (hΦ.isClosed_preimage (Φ z.1))
  have hS_ne : ∀ z, (S z).Nonempty := fun z ↦ ⟨z.1, z.2, show Φ z.1 ≤ Φ z.1 from le_rfl⟩
  have hS_dir : Directed (· ⊇ ·) S := fun z₁ z₂ ↦ by
    rcases le_total (Φ z₁.1) (Φ z₂.1) with hle | hle
    · exact ⟨z₁, fun _ hw ↦ hw, fun _ hw ↦ ⟨hw.1, hw.2.trans hle⟩⟩
    · exact ⟨z₂, fun _ hw ↦ ⟨hw.1, hw.2.trans hle⟩, fun _ hw ↦ hw⟩
  have : Nonempty (unitSpherePlus n) := hKne.to_subtype
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hS_dir hS_ne hS_comp hS_closed
  obtain ⟨z₀, hz₀⟩ := hKne
  exact ⟨y, (Set.mem_iInter.1 hy ⟨z₀, hz₀⟩).1, fun z hz ↦ (Set.mem_iInter.1 hy ⟨z, hz⟩).2⟩

lemma inner_nonneg_of_mem_orthant {x w : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hw : w ∈ nonnegOrthant n) : 0 ≤ ⟪x, w⟫_ℝ := by
  rw [PiLp.inner_apply]
  change 0 ≤ ∑ i : Fin n, w i * x i
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hx i)

theorem inner_pos_of_isMinOn_wrdG {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_perm : IsSignedPermInvariant f) (hbot : ∀ z, f z ≠ ⊥)
    {ρ : ℝ} (hρ : 0 < ρ) {x wStar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hx0 : x ≠ 0) (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG f ρ x) (unitSpherePlus n) wStar) (htop : f wStar ≠ ⊤) :
    0 < ⟪x, wStar⟫_ℝ := by
  have hw_ne0 : wStar ≠ 0 := fun h0 ↦ by
    have h1 := hwStar.1; rw [mem_unitSphere_iff, h0, norm_zero] at h1; norm_num at h1
  obtain ⟨j, hj⟩ : ∃ j : Fin n, 0 < wStar j := by
    by_contra hno; push Not at hno
    exact hw_ne0 (by ext i; exact le_antisymm (hno i) (hwStar.2 i))
  have : NeZero n := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
  refine lt_of_le_of_ne (inner_nonneg_of_mem_orthant hx.1 hwStar.2) ?_
  intro hzero
  have hzero' : ⟪x, wStar⟫_ℝ = 0 := hzero.symm
  have hx0_pos : 0 < x 0 := head_pos_of_mem_monotoneCone hx hx0
  let p : SignedPerm n := ⟨Equiv.swap 0 j, fun _ ↦ false⟩
  let w' : EuclideanSpace ℝ (Fin n) := signedPermAct p wStar
  have hw'_mem : w' ∈ unitSpherePlus n :=
    ⟨by rw [mem_unitSphere_iff, norm_signedPermAct]; exact hwStar.1,
     fun i ↦ by
       simp only [w', signedPermAct_apply, p, Bool.false_eq_true, ↓reduceIte, one_mul]
       exact hwStar.2 _⟩
  have hinner_w' : 0 < ⟪x, w'⟫_ℝ := by
    rw [PiLp.inner_apply]
    change 0 < ∑ i : Fin n, w' i * x i
    have hw'0 : w' 0 = wStar j := by simp [w', p]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw'_mem.2 i) (hx.1 i))
      ⟨0, Finset.mem_univ 0, by rw [hw'0]; exact mul_pos hj hx0_pos⟩
  have hle := hmin hw'_mem
  have hfw' : f w' = f wStar := hf_perm p wStar
  simp only [Set.mem_ofPred_eq, wrdG_def, hfw', hzero'] at hle
  rw [← EReal.coe_toReal htop (hbot wStar), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  nlinarith [sq_pos_of_pos hinner_w']

private lemma wrdF_ge_wrdG_min {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_scale : IsScaleInvariant f) (hf_perm : IsSignedPermInvariant f)
    {ρ : ℝ} (hρ : 0 < ρ) {x wStar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hmin : IsMinOn (wrdG f ρ x) (unitSpherePlus n) wStar)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) + wrdG f ρ x wStar ≤ wrdF f ρ x v := by
  let vAbs := absVec v
  have hf_eq : f vAbs = f v := exists_signedPerm_absVec hf_perm v
  have hvAbs_ne : vAbs ≠ 0 := fun h0 ↦ hv (by
    ext i
    simpa [vAbs, absVec] using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h0)
  have hnorm_le : ‖vAbs - x‖ ^ 2 ≤ ‖v - x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change (|v i| - x i) ^ 2 ≤ (v i - x i) ^ 2
    nlinarith [le_abs_self (v i), sq_abs (v i), hx.1 i]
  have hvAbs_le : wrdF f ρ x vAbs ≤ wrdF f ρ x v := by
    rw [wrdF_def, wrdF_def, hf_eq]
    exact add_le_add (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hnorm_le (by positivity)))
      le_rfl
  let r : ℝ := ‖vAbs‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hvAbs_ne
  let w : EuclideanSpace ℝ (Fin n) := r⁻¹ • vAbs
  have hw_mem : w ∈ unitSpherePlus n :=
    ⟨(by rw [mem_unitSphere_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
         exact inv_mul_cancel₀ hr_pos.ne'),
     fun i ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (abs_nonneg _)⟩
  have hvAbs_eq : r • w = vAbs := by rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  rw [← hvAbs_eq, wrdF_smul_eq_wrdG hf_scale ρ x hw_mem.1 hr_pos] at hvAbs_le
  have hquad_le : ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≤
      ((ρ / 2 * (r - ⟪x, w⟫_ℝ) ^ 2 + ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_left (mul_nonneg (by positivity) (sq_nonneg _)))
  exact (add_le_add hquad_le (hmin hw_mem)).trans hvAbs_le

private lemma zero_mem_proxOp_of_inner_eq_zero {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_scale : IsScaleInvariant f) (hf_perm : IsSignedPermInvariant f) (hf_lsc : IsProperLsc f)
    {ρ : ℝ} (hρ : 0 < ρ) {x wStar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG f ρ x) (unitSpherePlus n) wStar) (hinner : ⟪x, wStar⟫_ℝ = 0) :
    0 ∈ proxOp f (1 / ρ) x := by
  rw [mem_proxOp_inv_iff hρ, isMinOn_univ_iff]
  intro v
  change wrdF f ρ x 0 ≤ wrdF f ρ x v
  rcases eq_or_ne v 0 with rfl | hv
  · exact le_rfl
  · rcases eq_or_ne x 0 with rfl | hx0
    · rw [wrdF_def, wrdF_def, sub_zero, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
        EReal.coe_zero, zero_add]
      exact (apply_zero_le_of_isScaleInvariant hf_scale hf_lsc.2.2 v).trans
        (le_add_of_nonneg_left (EReal.coe_nonneg.mpr (mul_nonneg (by positivity) (sq_nonneg _))))
    · have htop : f wStar = ⊤ := by
        by_contra hnt
        exact (inner_pos_of_isMinOn_wrdG hf_perm hf_lsc.1 hρ hx hx0 hwStar hmin hnt).ne' hinner
      have hge := wrdF_ge_wrdG_min hf_scale hf_perm hρ hx hmin hv
      rw [wrdG_def, htop, EReal.coe_add_top, EReal.coe_add_top, top_le_iff] at hge
      rw [hge]; exact le_top

private lemma wrdF_target_dichotomy {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_scale : IsScaleInvariant f) (hf_perm : IsSignedPermInvariant f) (hf_lsc : IsProperLsc f)
    {ρ : ℝ} (hρ : 0 < ρ) {x wStar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG f ρ x) (unitSpherePlus n) wStar) :
    (⟪x, wStar⟫_ℝ = 0 ∧ 0 ∈ proxOp f (1 / ρ) x) ∨
      (0 < ⟪x, wStar⟫_ℝ ∧
        wrdF f ρ x (⟪x, wStar⟫_ℝ • wStar) =
          ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) + wrdG f ρ x wStar) := by
  rcases eq_or_lt_of_le (inner_nonneg_of_mem_orthant hx.1 hwStar.2) with h0 | hpos
  · left; exact ⟨h0.symm, zero_mem_proxOp_of_inner_eq_zero hf_scale hf_perm hf_lsc hρ hx hwStar hmin
      h0.symm⟩
  · right; refine ⟨hpos, ?_⟩
    rw [wrdF_smul_eq_wrdG hf_scale ρ x hwStar.1 hpos, sub_self, zero_pow two_ne_zero, mul_zero,
      zero_add]

/-- WRD ($d$-step) sufficiency. -/
theorem wrd_mem_proxOp_of_isMinOn {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_scale : IsScaleInvariant f) (hf_perm : IsSignedPermInvariant f) (hf_lsc : IsProperLsc f)
    {ρ : ℝ} (hρ : 0 < ρ) {x wStar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG f ρ x) (unitSpherePlus n) wStar) :
    (wrdF f ρ x 0 < wrdF f ρ x (⟪x, wStar⟫_ℝ • wStar) → 0 ∈ proxOp f (1 / ρ) x) ∧
    (wrdF f ρ x 0 = wrdF f ρ x (⟪x, wStar⟫_ℝ • wStar) →
      0 ∈ proxOp f (1 / ρ) x ∧ (⟪x, wStar⟫_ℝ • wStar) ∈ proxOp f (1 / ρ) x) ∧
    (wrdF f ρ x (⟪x, wStar⟫_ℝ • wStar) < wrdF f ρ x 0 →
      (⟪x, wStar⟫_ℝ • wStar) ∈ proxOp f (1 / ρ) x) := by
  have hzero_le : wrdF f ρ x 0 ≤ wrdF f ρ x (⟪x, wStar⟫_ℝ • wStar) →
      0 ∈ proxOp f (1 / ρ) x := by
    intro hle
    rcases wrdF_target_dichotomy hf_scale hf_perm hf_lsc hρ hx hwStar hmin with
      ⟨_, h0⟩ | ⟨_, heq⟩
    · exact h0
    · rw [mem_proxOp_inv_iff hρ, isMinOn_univ_iff]; intro v
      change wrdF f ρ x 0 ≤ wrdF f ρ x v
      rcases eq_or_ne v 0 with rfl | hv
      · exact le_rfl
      · exact hle.trans (heq.symm ▸ wrdF_ge_wrdG_min hf_scale hf_perm hρ hx hmin hv)
  have htarget_le : wrdF f ρ x (⟪x, wStar⟫_ℝ • wStar) ≤ wrdF f ρ x 0 →
      (⟪x, wStar⟫_ℝ • wStar) ∈ proxOp f (1 / ρ) x := by
    intro hle
    rcases wrdF_target_dichotomy hf_scale hf_perm hf_lsc hρ hx hwStar hmin with
      ⟨h0, hmem⟩ | ⟨_, heq⟩
    · rwa [h0, zero_smul]
    · rw [mem_proxOp_inv_iff hρ, isMinOn_univ_iff]; intro v
      change wrdF f ρ x (⟪x, wStar⟫_ℝ • wStar) ≤ wrdF f ρ x v
      rcases eq_or_ne v 0 with rfl | hv
      · exact hle
      · exact heq.symm ▸ wrdF_ge_wrdG_min hf_scale hf_perm hρ hx hmin hv
  exact ⟨fun hlt ↦ hzero_le hlt.le, fun heq ↦ ⟨hzero_le heq.le, htarget_le heq.symm.le⟩,
    fun hlt ↦ htarget_le hlt.le⟩

/-- Full WRD characterization of `proxOp f (1 / ρ) x ∩ nonnegOrthant n` for `x ∈ monotoneCone n`.
-/
theorem mem_proxOp_inter_nonneg_iff_wrd {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_scale : IsScaleInvariant f) (hf_perm : IsSignedPermInvariant f) (hf_lsc : IsProperLsc f)
    {ρ : ℝ} (hρ : 0 < ρ) {x wStar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG f ρ x) (unitSpherePlus n) wStar)
    (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ proxOp f (1 / ρ) x ∩ nonnegOrthant n ↔
      (u = 0 ∧ wrdF f ρ x 0 ≤ wrdF f ρ x (⟪x, wStar⟫_ℝ • wStar)) ∨
      (∃ w' ∈ unitSpherePlus n, IsMinOn (wrdG f ρ x) (unitSpherePlus n) w' ∧
        wrdF f ρ x (⟪x, w'⟫_ℝ • w') ≤ wrdF f ρ x 0 ∧ u = ⟪x, w'⟫_ℝ • w') := by
  constructor
  · rintro ⟨hu_prox, hu_nn⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · exact Or.inl ⟨rfl, (mem_proxOp_inv_iff hρ).mp hu_prox (Set.mem_univ _)⟩
    · right
      have hx0 : x ≠ 0 := by
        rintro rfl
        have hmin_u := (mem_proxOp_inv_iff hρ).mp hu_prox (Set.mem_univ 0)
        change wrdF f ρ 0 u ≤ wrdF f ρ 0 0 at hmin_u
        have hf0_le : f 0 ≤ f u := apply_zero_le_of_isScaleInvariant hf_scale hf_lsc.2.2 u
        have hf_ne_top : f u ≠ ⊤ := apply_ne_top_of_mem_proxOp hf_lsc (one_div_pos.mpr hρ) hu_prox
        have hpos_quad : (0 : ℝ) < ρ / 2 * ‖u‖ ^ 2 :=
          mul_pos (half_pos hρ) (sq_pos_of_pos (norm_pos_iff.mpr hu0))
        rw [wrdF_def, wrdF_def, sub_zero, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
          EReal.coe_zero, zero_add] at hmin_u
        have hf0_fin : f 0 ≠ ⊤ := fun ht ↦ hf_ne_top (top_le_iff.mp (ht ▸ hf0_le))
        rw [← EReal.coe_toReal hf_ne_top (hf_lsc.1 u),
          ← EReal.coe_toReal hf0_fin (hf_lsc.1 0), ← EReal.coe_add, EReal.coe_le_coe_iff]
          at hmin_u
        have hle_r : (f 0).toReal ≤ (f u).toReal := by
          rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hf0_fin (hf_lsc.1 0),
            EReal.coe_toReal hf_ne_top (hf_lsc.1 u)]
          exact hf0_le
        linarith
      let r : ℝ := ‖u‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hu0
      let w' : EuclideanSpace ℝ (Fin n) := r⁻¹ • u
      have hw'_mem : w' ∈ unitSpherePlus n :=
        ⟨(by rw [mem_unitSphere_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
             exact inv_mul_cancel₀ hr_pos.ne'),
         fun i ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (hu_nn i)⟩
      have hu_eq : r • w' = u := by rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      have hfu_top : f u ≠ ⊤ := apply_ne_top_of_mem_proxOp hf_lsc (one_div_pos.mpr hρ) hu_prox
      have hfw'_top : f w' ≠ ⊤ := by rwa [← hu_eq, hf_scale r hr_pos w'] at hfu_top
      have hle_star : wrdF f ρ x u ≤ wrdF f ρ x (⟪x, wStar⟫_ℝ • wStar) :=
        (mem_proxOp_inv_iff hρ).mp hu_prox (Set.mem_univ (⟪x, wStar⟫_ℝ • wStar))
      have hinner_star_pos : 0 < ⟪x, wStar⟫_ℝ := by
        have hfwStar_top : f wStar ≠ ⊤ := by
          have h := hmin hw'_mem
          simp only [Set.mem_ofPred_eq, wrdG_def] at h
          intro ht
          rw [ht, EReal.coe_add_top, top_le_iff] at h
          exact EReal.add_ne_top (EReal.coe_ne_top _) hfw'_top h
        exact inner_pos_of_isMinOn_wrdG hf_perm hf_lsc.1 hρ hx hx0 hwStar hmin hfwStar_top
      have hstar_eq : wrdF f ρ x (⟪x, wStar⟫_ℝ • wStar) =
          ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) + wrdG f ρ x wStar := by
        rw [wrdF_smul_eq_wrdG hf_scale ρ x hwStar.1 hinner_star_pos, sub_self,
          zero_pow two_ne_zero, mul_zero, zero_add]
      rw [← hu_eq, wrdF_smul_eq_wrdG hf_scale ρ x hw'_mem.1 hr_pos, hstar_eq] at hle_star
      have hG_w'_bot : wrdG f ρ x w' ≠ ⊥ := by
        rw [wrdG_def]; exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hf_lsc.1 w'⟩
      have hG_w'_top : wrdG f ρ x w' ≠ ⊤ := by
        rw [wrdG_def]; exact EReal.add_ne_top (EReal.coe_ne_top _) hfw'_top
      have hG_star_bot : wrdG f ρ x wStar ≠ ⊥ := by
        rw [wrdG_def]; exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hf_lsc.1 wStar⟩
      have hG_star_top : wrdG f ρ x wStar ≠ ⊤ := by
        have h := hmin hw'_mem
        simp only [Set.mem_ofPred_eq] at h
        intro ht; rw [ht, top_le_iff] at h; exact hG_w'_top h
      rw [← EReal.coe_toReal hG_w'_top hG_w'_bot, ← EReal.coe_toReal hG_star_top hG_star_bot,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_star
      have hG_star_le : (wrdG f ρ x wStar).toReal ≤ (wrdG f ρ x w').toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hG_star_top hG_star_bot,
          EReal.coe_toReal hG_w'_top hG_w'_bot]
        exact hmin hw'_mem
      have hquad_le : ρ / 2 * (r - ⟪x, w'⟫_ℝ) ^ 2 ≤ 0 := by linarith
      have hr_eq : r = ⟪x, w'⟫_ℝ := sub_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (nonpos_of_mul_nonpos_right hquad_le (half_pos hρ)) (sq_nonneg _)))
      have hG_eq : wrdG f ρ x w' = wrdG f ρ x wStar := by
        have htoReal : (wrdG f ρ x w').toReal = (wrdG f ρ x wStar).toReal := by
          have hsq0 : ρ / 2 * (r - ⟪x, w'⟫_ℝ) ^ 2 = 0 := by rw [hr_eq, sub_self]; ring
          linarith
        rw [← EReal.coe_toReal hG_w'_top hG_w'_bot, ← EReal.coe_toReal hG_star_top hG_star_bot,
          htoReal]
      have hw'_min : IsMinOn (wrdG f ρ x) (unitSpherePlus n) w' := fun z hz ↦ by
        rw [hG_eq]; exact hmin hz
      have hle0 : wrdF f ρ x (⟪x, w'⟫_ℝ • w') ≤ wrdF f ρ x 0 := by
        rw [← hr_eq, hu_eq]; exact (mem_proxOp_inv_iff hρ).mp hu_prox (Set.mem_univ 0)
      exact ⟨w', hw'_mem, hw'_min, hle0, by rw [← hr_eq, hu_eq]⟩
  · rintro (⟨rfl, hle⟩ | ⟨w', hw', hw'_min, hle, rfl⟩)
    · refine ⟨?_, zero_mem_nonnegOrthant n⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (wrd_mem_proxOp_of_isMinOn hf_scale hf_perm hf_lsc hρ hx hwStar hmin).1 hlt
      · exact ((wrd_mem_proxOp_of_isMinOn hf_scale hf_perm hf_lsc hρ hx hwStar hmin).2.1 heq).1
    · refine ⟨?_, smul_mem_nonnegOrthant (inner_nonneg_of_mem_orthant hx.1 hw'.2) hw'.2⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (wrd_mem_proxOp_of_isMinOn hf_scale hf_perm hf_lsc hρ hx hw' hw'_min).2.2 hlt
      · exact ((wrd_mem_proxOp_of_isMinOn hf_scale hf_perm hf_lsc hρ hx hw' hw'_min).2.1
          heq.symm).2

theorem mem_proxOp_inter_nonneg_eq_singleton_zero_of_lt
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_scale : IsScaleInvariant f) (hf_perm : IsSignedPermInvariant f) (hf_lsc : IsProperLsc f)
    {ρ : ℝ} (hρ : 0 < ρ) {x wStar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG f ρ x) (unitSpherePlus n) wStar)
    (hlt : wrdF f ρ x 0 < wrdF f ρ x (⟪x, wStar⟫_ℝ • wStar))
    (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ proxOp f (1 / ρ) x ∩ nonnegOrthant n ↔ u = 0 := by
  rw [mem_proxOp_inter_nonneg_iff_wrd hf_scale hf_perm hf_lsc hρ hx hwStar hmin]
  refine ⟨?_, fun hu ↦ Or.inl ⟨hu, hlt.le⟩⟩
  rintro (⟨rfl, _⟩ | ⟨w', hw', hw'_min, hle, rfl⟩)
  · rfl
  · by_cases hinner0 : ⟪x, w'⟫_ℝ = 0
    · rw [hinner0, zero_smul]
    · have hinner_pos : 0 < ⟪x, w'⟫_ℝ :=
        lt_of_le_of_ne (inner_nonneg_of_mem_orthant hx.1 hw'.2) (Ne.symm hinner0)
      have hG_eq : wrdG f ρ x w' = wrdG f ρ x wStar :=
        le_antisymm (hw'_min hwStar) (hmin hw')
      have hstar_eq : wrdF f ρ x (⟪x, wStar⟫_ℝ • wStar) =
          ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) + wrdG f ρ x wStar := by
        rcases wrdF_target_dichotomy hf_scale hf_perm hf_lsc hρ hx hwStar hmin with
          ⟨h0, _⟩ | ⟨_, heq⟩
        · exfalso; rw [h0, zero_smul] at hlt; exact lt_irrefl _ hlt
        · exact heq
      have hw'_eq : wrdF f ρ x (⟪x, w'⟫_ℝ • w') =
          ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) + wrdG f ρ x w' := by
        rw [wrdF_smul_eq_wrdG hf_scale ρ x hw'.1 hinner_pos, sub_self, zero_pow two_ne_zero,
          mul_zero, zero_add]
      rw [hw'_eq, hG_eq, ← hstar_eq] at hle
      exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)

theorem mem_proxOp_iff_wrd_of_pos {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_scale : IsScaleInvariant f) (hf_perm : IsSignedPermInvariant f) (hf_lsc : IsProperLsc f)
    {ρ : ℝ} (hρ : 0 < ρ) {x wStar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hx_pos : ∀ i : Fin n, 0 < x i) (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG f ρ x) (unitSpherePlus n) wStar)
    (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ proxOp f (1 / ρ) x ↔
      (u = 0 ∧ wrdF f ρ x 0 ≤ wrdF f ρ x (⟪x, wStar⟫_ℝ • wStar)) ∨
      (∃ w' ∈ unitSpherePlus n, IsMinOn (wrdG f ρ x) (unitSpherePlus n) w' ∧
        wrdF f ρ x (⟪x, w'⟫_ℝ • w') ≤ wrdF f ρ x 0 ∧ u = ⟪x, w'⟫_ℝ • w') := by
  have hsub := proxOp_subset_nonnegOrthant_of_pos hf_perm hf_lsc (one_div_pos.mpr hρ) hx_pos
  rw [show (u ∈ proxOp f (1 / ρ) x) ↔ (u ∈ proxOp f (1 / ρ) x ∩ nonnegOrthant n) from
    ⟨fun hu ↦ ⟨hu, hsub hu⟩, fun hu ↦ hu.1⟩]
  exact mem_proxOp_inter_nonneg_iff_wrd hf_scale hf_perm hf_lsc hρ hx hwStar hmin u

end WRDProcedure

end Papers.arxiv_2404_00713
