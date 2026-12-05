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

public import Papers.arxiv_2404_00713.L0Example

import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Sparsity Ratio $h_p$ and Section 2 Exports

This module formalizes the sparsity ratio $h_p(x) = (\|x\|_1 / \|x\|_2)^p$ (Equation (6))
from Section 2 of *Computing Proximity Operators of Scale and Signed Permutation Invariant
Functions* (`arXiv:2404.00713v1`) under standard Lean axioms, and re-exports earlier Section 2
modules (`Geometry`, `WRD`, `L0Example`).

## Main declarations

- `Papers.arxiv_2404_00713.hpFun`, `Papers.arxiv_2404_00713.h1Fun`,
  `Papers.arxiv_2404_00713.h2Fun`, `Papers.arxiv_2404_00713.hpEReal`:
  the sparsity ratio $h_p(x) = (\|x\|_1 / \|x\|_2)^p$ (with $h_p(0) = 0$) and its `EReal` lift.
- `Papers.arxiv_2404_00713.isScaleInvariant_hpEReal`,
  `Papers.arxiv_2404_00713.isSignedPermInvariant_hpEReal`,
  `Papers.arxiv_2404_00713.one_le_hpFun_of_ne_zero`,
  `Papers.arxiv_2404_00713.hpFun_le_sqrt_pow`,
  `Papers.arxiv_2404_00713.lowerSemicontinuous_hpEReal_update_zero`,
  `Papers.arxiv_2404_00713.lowerSemicontinuous_hpEReal`,
  `Papers.arxiv_2404_00713.isProperLsc_hpEReal`,
  `Papers.arxiv_2404_00713.nonempty_proxOp_hpEReal`,
  `Papers.arxiv_2404_00713.hpFun_fin_one_eq_l0Norm`:
  scale and signed permutation invariance, bounds $[1, n^{p/2}]$ on $\mathbb{R}^n \setminus \{0\}$,
  lower semicontinuity (including zero-value updates $c \le 1$), $\Gamma(\mathbb{R}^n)$
  membership, proximal nonemptiness, and coincidence with `l0Norm` on `Fin 1`.

## Source correspondence

Corresponds to Section 2 (Equation (6)) of `MP_Main.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2404_00713

section SparsityRatio

variable {n : ℕ}

/-- The sparsity ratio $h_p(x) = (\|x\|_1 / \|x\|_2)^p$ for $x \ne 0$ and $0$ at $x = 0$. -/
noncomputable def hpFun (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0 else (EuclideanSpace.l1Norm x / ‖x‖) ^ p

lemma hpFun_def (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hpFun p x = if x = 0 then 0 else (EuclideanSpace.l1Norm x / ‖x‖) ^ p := rfl

/-- The sparsity ratio $h_1(x) = \|x\|_1 / \|x\|_2$ (with $h_1(0) = 0$). -/
noncomputable abbrev h1Fun {n : ℕ} : EuclideanSpace ℝ (Fin n) → ℝ := hpFun 1

/-- The squared sparsity ratio $h_2(x) = (\|x\|_1 / \|x\|_2)^2$ (with $h_2(0) = 0$). -/
noncomputable abbrev h2Fun {n : ℕ} : EuclideanSpace ℝ (Fin n) → ℝ := hpFun 2

/-- Extended-real valued $h_p$. -/
noncomputable def hpEReal (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (hpFun p x : EReal)

lemma hpEReal_def (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hpEReal p x = (hpFun p x : EReal) := rfl

@[simp, grind =] lemma hpFun_zero (p : ℕ) : hpFun p (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [hpFun_def, ite_eq_left rfl]

lemma hpFun_ne_zero (p : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    hpFun p x = (EuclideanSpace.l1Norm x / ‖x‖) ^ p := by
  rw [hpFun_def, ite_eq_right hx]

lemma hpFun_nonneg (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ hpFun p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [hpFun_ne_zero p hx]
    exact pow_nonneg (div_nonneg (EuclideanSpace.l1Norm_nonneg x) (norm_nonneg x)) p

theorem hpFun_smul {α : ℝ} (hα : 0 < α) (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hpFun p (α • x) = hpFun p x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hαx : α • x ≠ 0 := smul_ne_zero hα.ne' hx
    rw [hpFun_ne_zero p hαx, hpFun_ne_zero p hx, EuclideanSpace.l1Norm_smul, norm_smul,
      Real.norm_of_nonneg hα.le, abs_of_pos hα]
    congr 1; exact mul_div_mul_left _ _ hα.ne'

theorem isScaleInvariant_hpEReal (p : ℕ) (n : ℕ) :
    IsScaleInvariant (hpEReal (n := n) p) := fun α hα x ↦ by
  simp [hpEReal_def, hpFun_smul hα p x]

theorem hpFun_signedPermAct (p : ℕ) (q : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)) :
    hpFun p (signedPermAct q x) = hpFun p x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hqx : signedPermAct q x ≠ 0 := fun h0 ↦
      hx (signedPermAct_injective q (h0.trans (signedPermAct_zero q).symm))
    rw [hpFun_ne_zero p hqx, hpFun_ne_zero p hx, l1Norm_signedPermAct, norm_signedPermAct]

theorem isSignedPermInvariant_hpEReal (p : ℕ) (n : ℕ) :
    IsSignedPermInvariant (hpEReal (n := n) p) := fun q x ↦ by
  simp [hpEReal_def, hpFun_signedPermAct p q x]

theorem one_le_hpFun_of_ne_zero (p : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    1 ≤ hpFun p x := by
  rw [hpFun_ne_zero p hx]
  have h1 : 1 ≤ EuclideanSpace.l1Norm x / ‖x‖ :=
    (one_le_div (norm_pos_iff.mpr hx)).mpr (EuclideanSpace.norm_le_l1Norm x)
  exact one_le_pow₀ h1

theorem hpFun_le_sqrt_pow (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hpFun p x ≤ (Real.sqrt n) ^ p := by
  by_cases hx : x = 0
  · rw [hx, hpFun_zero]; exact pow_nonneg (Real.sqrt_nonneg n) p
  · rw [hpFun_ne_zero p hx]
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hcs : EuclideanSpace.l1Norm x / ‖x‖ ≤ Real.sqrt n := by
      rw [div_le_iff₀ hnorm_pos]
      simpa using EuclideanSpace.l1Norm_le_sqrt_card_mul_norm x
    exact pow_le_pow_left₀ (div_nonneg (EuclideanSpace.l1Norm_nonneg x) hnorm_pos.le) hcs p

theorem lowerSemicontinuous_hpEReal_update_zero (p : ℕ) (c : ℝ) (hc : c ≤ 1) :
    LowerSemicontinuous
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ((if x = 0 then c else hpFun p x : ℝ) : EReal)) := by
  intro x y hy
  dsimp only at hy
  induction y with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)
  | top => exact False.elim (not_top_lt hy)
  | coe r =>
    have hry : r < if x = 0 then c else hpFun p x := EReal.coe_lt_coe_iff.mp hy
    by_cases hx0 : x = 0
    · rw [ite_eq_left hx0] at hry
      refine Filter.Eventually.of_forall fun z ↦ ?_
      change (r : EReal) < ((if z = 0 then c else hpFun p z : ℝ) : EReal)
      rw [EReal.coe_lt_coe_iff]
      by_cases hz0 : z = 0
      · rwa [ite_eq_left hz0]
      · rw [ite_eq_right hz0]; exact hry.trans_le (hc.trans (one_le_hpFun_of_ne_zero p hz0))
    · rw [ite_eq_right hx0] at hry
      let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (EuclideanSpace.l1Norm z / ‖z‖) ^ p
      have hg_cont : ContinuousAt g x := by
        have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        have hl1 : Continuous (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) :=
          EuclideanSpace.continuous_l1Norm
        fun_prop (disch := exact hnorm)
      have hev_ne : ∀ᶠ z in nhds x, z ≠ 0 := isOpen_ne.mem_nhds hx0
      have hev_lt : ∀ᶠ z in nhds x, r < g z :=
        hg_cont.eventually (Ioi_mem_nhds (by simpa [g, hpFun_ne_zero p hx0] using hry))
      filter_upwards [hev_ne, hev_lt] with z hz0 hgz
      change (r : EReal) < ((if z = 0 then c else hpFun p z : ℝ) : EReal)
      rw [EReal.coe_lt_coe_iff, ite_eq_right hz0, hpFun_ne_zero p hz0]
      exact hgz

theorem lowerSemicontinuous_hpEReal (p : ℕ) (n : ℕ) :
    LowerSemicontinuous (hpEReal (n := n) p) := by
  have h := lowerSemicontinuous_hpEReal_update_zero (n := n) p 0 zero_le_one
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((if x = 0 then (0 : ℝ) else hpFun p x : ℝ) : EReal)) = hpEReal p := by
    ext x; by_cases hx : x = 0 <;> simp [hpEReal_def, hpFun_def, hx]
  rwa [← heq]

theorem isProperLsc_hpEReal (p : ℕ) (n : ℕ) : IsProperLsc (hpEReal (n := n) p) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩, lowerSemicontinuous_hpEReal p n⟩

theorem nonempty_proxOp_hpEReal (p : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin n)) :
    (proxOp (hpEReal (n := n) p) lam x).Nonempty :=
  PaperLib.Optimization.nonempty_moreauYosidaResolvent_of_bddBelow (Real.toNNReal_pos.mpr hlam)
    (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩ (lowerSemicontinuous_hpEReal p n)
    ⟨0, fun (z : EuclideanSpace ℝ (Fin n)) ↦ by
      change ((0 : ℝ) : EReal) ≤ hpEReal p z; rw [hpEReal_def]
      exact_mod_cast hpFun_nonneg p z⟩ x

theorem hpFun_fin_one_eq_l0Norm (p : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    hpFun p x = (EuclideanSpace.l0Norm x : ℝ) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [hpFun_ne_zero p hx]
    have hnorm : ‖x‖ = |x 0| := by
      have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [sq_abs]
      nlinarith [norm_nonneg x, abs_nonneg (x 0)]
    have hl1 : EuclideanSpace.l1Norm x = |x 0| := by rw [EuclideanSpace.l1Norm_def]; simp
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hl0 : EuclideanSpace.l0Norm x = 1 := by
      classical
      rw [EuclideanSpace.l0Norm_def]
      have hfilt : Finset.univ.filter (fun i : Fin 1 ↦ x i ≠ 0) = {0} := by
        ext i; fin_cases i; simp [hx0]
      rw [hfilt, Finset.card_singleton]
    rw [hl1, hnorm, div_self (abs_pos.mpr hx0).ne', one_pow, hl0, Nat.cast_one]

end SparsityRatio

end Papers.arxiv_2404_00713
