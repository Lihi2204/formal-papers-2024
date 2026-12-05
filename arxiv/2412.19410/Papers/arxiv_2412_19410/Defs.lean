module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, Julio D. Rossi, "Game
   theoretical asymptotic mean value properties for non-homogeneous p-Laplace problems",
   arXiv:2412.19410, https://arxiv.org/abs/2412.19410, DOI:
   https://doi.org/10.1007/s00526-025-03181-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.ViscositySolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-! # Core Definitions, Appendix A & B, and Averaging Operators (`arXiv:2412.19410v1`)
Constants, signed power, Appendix A, truncation pairs `(M-m)` & `(H_T)`, `normalizedPLaplacian`,
averaging operators (`exists_eps_wellDefined_avgOp`), `(A_Ω)`, and Appendix B viscosity APIs. -/
public section
noncomputable section
namespace Papers.arxiv_2412_19410
open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
  Viscosity
open scoped ContDiff Gradient InnerProductSpace Pointwise Topology
local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)
local notation "bvol(" x ", " r ")" => volume.restrict (ball x r)
local notation "AvgFam " d:max => ℝ → (Euc d → ℝ) → (Euc d → ℝ) → Euc d → ℝ
/-! ### Section 1: Constants and Signed Power (`main.tex` L568–579) -/
/-- Tug-of-war weight $\beta = \frac{p - 2}{p + d}$. -/
def betaParam (d : ℕ) (p : ℝ) : ℝ := (p - 2) / (p + (d : ℝ))
/-- Tug-of-war radius factor $\gamma = \sqrt{2(p + d)}$. -/
def gammaParam (d : ℕ) (p : ℝ) : ℝ := Real.sqrt (2 * (p + (d : ℝ)))
/-- Variational exponent $\alpha = \frac{p - 2}{p - 1}$. -/
def alphaParam (p : ℝ) : ℝ := (p - 2) / (p - 1)
/-- Signed $\frac{1}{p - 1}$-power $J_p(\xi) = |\xi|^{\frac{1}{p - 1}} \mathrm{sgn}(\xi)$. -/
def signedPower (p ξ : ℝ) : ℝ := if 0 ≤ ξ then ξ ^ (1 / (p - 1)) else -((-ξ) ^ (1 / (p - 1)))
local notation "gball(" d ", " p ", " x ", " r ")" => ball x (gammaParam d p * r)
local notation "gvol(" d ", " p ", " x ", " r ")" => bvol(x, gammaParam d p * r)
local notation "rPos(" p ", " ε ", " c ")" => ε ^ 2 * c ^ (1 - alphaParam p)
local notation "rTow(" p ", " ε ", " c ")" => ε * c ^ (-alphaParam p / 2)
section ParamAPI
variable (d : ℕ) {p ξ : ℝ}
theorem betaParam_def (p : ℝ) : betaParam d p = (p - 2) / (p + (d : ℝ)) := by rfl
theorem gammaParam_def (p : ℝ) : gammaParam d p = Real.sqrt (2 * (p + (d : ℝ))) := by rfl
theorem alphaParam_def (p : ℝ) : alphaParam p = (p - 2) / (p - 1) := by rfl
theorem signedPower_def (p ξ : ℝ) :
    signedPower p ξ = if 0 ≤ ξ then ξ ^ (1 / (p - 1)) else -((-ξ) ^ (1 / (p - 1))) := by rfl
private lemma pd_pos {d : ℕ} (hp : 2 ≤ p) : 0 < p + (d : ℝ) := by linarith [d.cast_nonneg (α := ℝ)]
theorem betaParam_pos (hp : 2 < p) : 0 < betaParam d p := div_pos (by linarith) (pd_pos hp.le)
theorem betaParam_nonneg (hp : 2 ≤ p) : 0 ≤ betaParam d p := div_nonneg (by linarith) (pd_pos hp).le
theorem one_sub_betaParam (hp : 2 ≤ p) : 1 - betaParam d p = ((d : ℝ) + 2) / (p + (d : ℝ)) := by
  rw [betaParam_def, one_sub_div (pd_pos hp).ne']; ring
theorem one_sub_betaParam_pos (hp : 2 ≤ p) : 0 < 1 - betaParam d p := by
  rw [one_sub_betaParam d hp]; exact div_pos (by positivity) (pd_pos hp)
theorem betaParam_lt_one (hp : 2 ≤ p) : betaParam d p < 1 := sub_pos.mp (one_sub_betaParam_pos d hp)
theorem gammaParam_pos (hp : 2 ≤ p) : 0 < gammaParam d p :=
  Real.sqrt_pos.mpr (mul_pos two_pos (pd_pos hp))
theorem gammaParam_nonneg (p : ℝ) : 0 ≤ gammaParam d p := Real.sqrt_nonneg _
theorem gammaParam_sq (hp : 2 ≤ p) : gammaParam d p ^ 2 = 2 * (p + (d : ℝ)) :=
  Real.sq_sqrt (mul_pos two_pos (pd_pos hp)).le
theorem alphaParam_pos (hp : 2 < p) : 0 < alphaParam p := div_pos (by linarith) (by linarith)
theorem one_sub_alphaParam (hp : 1 < p) : 1 - alphaParam p = 1 / (p - 1) := by
  rw [alphaParam_def, one_sub_div (by linarith)]; ring
theorem one_sub_alphaParam_pos (hp : 1 < p) : 0 < 1 - alphaParam p := by
  rw [one_sub_alphaParam hp]; exact div_pos one_pos (by linarith)
theorem alphaParam_lt_one (hp : 1 < p) : alphaParam p < 1 := sub_pos.mp (one_sub_alphaParam_pos hp)
theorem signedPower_of_nonneg (p : ℝ) (hξ : 0 ≤ ξ) : signedPower p ξ = ξ ^ (1 / (p - 1)) := by
  simp [signedPower_def, hξ]
theorem signedPower_of_neg (p : ℝ) (hξ : ξ < 0) : signedPower p ξ = -((-ξ) ^ (1 / (p - 1))) := by
  simp [signedPower_def, not_le.mpr hξ]
@[simp] theorem signedPower_zero (hp : 1 < p) : signedPower p 0 = 0 := by
  rw [signedPower_of_nonneg p le_rfl]; exact Real.zero_rpow (one_div_ne_zero (by linarith))
theorem signedPower_of_nonpos (hp : 1 < p) (hξ : ξ ≤ 0) :
    signedPower p ξ = -((-ξ) ^ (1 / (p - 1))) := by
  rcases hξ.lt_or_eq with hlt | rfl; · exact signedPower_of_neg p hlt
  rw [signedPower_zero hp, neg_zero, Real.zero_rpow (one_div_ne_zero (by linarith)), neg_zero]
@[simp] theorem signedPower_neg (hp : 1 < p) (ξ : ℝ) : signedPower p (-ξ) = -signedPower p ξ := by
  rcases lt_trichotomy ξ 0 with h | rfl | h
  · rw [signedPower_of_nonneg p (by linarith), signedPower_of_neg p h, neg_neg]
  · simp [signedPower_zero hp]
  · rw [signedPower_of_neg p (by linarith), signedPower_of_nonneg p h.le, neg_neg]
theorem abs_signedPower (_hp : 1 < p) (ξ : ℝ) : |signedPower p ξ| = |ξ| ^ (1 / (p - 1)) := by
  rcases le_or_gt 0 ξ with h | h
  · rw [signedPower_of_nonneg p h, abs_of_nonneg h, abs_of_nonneg (Real.rpow_nonneg h _)]
  · rw [signedPower_of_neg p h, abs_neg, abs_of_neg h,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
theorem strictMono_signedPower (hp : 1 < p) : StrictMono (signedPower p) := by
  have hq : 0 < 1 / (p - 1) := div_pos one_pos (by linarith); intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · rw [signedPower_of_nonneg p hx, signedPower_of_nonneg p (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy hq
  · rcases le_or_gt y 0 with hy | hy
    · rw [signedPower_of_neg p hx, signedPower_of_nonpos hp hy, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (by linarith) (by linarith) hq
    · rw [signedPower_of_neg p hx, signedPower_of_nonneg p hy.le]
      linarith [Real.rpow_pos_of_pos (neg_pos.mpr hx) (1 / (p - 1)),
        Real.rpow_pos_of_pos hy (1 / (p - 1))]
theorem continuous_signedPower (hp : 1 < p) : Continuous (signedPower p) := by
  have hq : 0 < 1 / (p - 1) := div_pos one_pos (by linarith); rw [continuous_iff_continuousAt]
  intro x; rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (((continuousAt_id.neg).rpow_const (Or.inr hq.le)).neg).congr
      (eventuallyEq_of_mem (Iio_mem_nhds hx) fun _ hξ ↦ (signedPower_of_neg p hξ).symm)
  · rw [ContinuousAt, signedPower_zero hp]
    refine squeeze_zero_norm (fun ξ ↦ by rw [Real.norm_eq_abs, abs_signedPower hp]) ?_
    have hc : ContinuousAt (fun ξ : ℝ ↦ |ξ| ^ (1 / (p - 1))) 0 :=
      continuous_abs.continuousAt.rpow_const (Or.inr hq.le)
    rwa [ContinuousAt, abs_zero, Real.zero_rpow hq.ne'] at hc
  · exact (continuousAt_id.rpow_const (Or.inr hq.le)).congr
      (eventuallyEq_of_mem (Ioi_mem_nhds hx) fun _ hξ ↦ (signedPower_of_nonneg p hξ.le).symm)
theorem mul_rpow_one_div_sub_one_eq (hp : 2 < p) {g t : ℝ} (hg : 0 < g) (ht : 0 ≤ t) :
    (g ^ (p - 2) * t) ^ (1 / (p - 1)) = g ^ alphaParam p * t ^ (1 - alphaParam p) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hg.le _) ht, ← Real.rpow_mul hg.le,
    one_sub_alphaParam (by linarith), alphaParam_def]; congr 2; ring
theorem signedPower_mul_rpow (hp : 2 < p) {g : ℝ} (hg : 0 < g) (t : ℝ) :
    signedPower p (g ^ (p - 2) * t) = g ^ alphaParam p * signedPower p t := by
  have h0 {s} (hs : 0 ≤ s) : signedPower p (g ^ (p - 2) * s) = g ^ alphaParam p * signedPower p s :=
    by rw [signedPower_of_nonneg p (mul_nonneg (Real.rpow_nonneg hg.le _) hs),
      mul_rpow_one_div_sub_one_eq hp hg hs, signedPower_of_nonneg p hs,
      one_sub_alphaParam (by linarith)]
  rcases le_total 0 t with ht | ht; · exact h0 ht
  rw [show g ^ (p - 2) * t = -(g ^ (p - 2) * (-t)) by ring, signedPower_neg (by linarith),
    h0 (neg_nonneg.mpr ht), signedPower_neg (by linarith), mul_neg, neg_neg]
end ParamAPI
theorem alphaParam_add_one_sub_mul_betaParam_lt_one {d} (_hd : 0 < d) {p} (hp : 2 < p) :
    alphaParam p + (1 - alphaParam p) * betaParam d p < 1 := by
  nlinarith [mul_pos (one_sub_alphaParam_pos (by linarith : 1 < p)) (one_sub_betaParam_pos d hp.le)]
/-! ### Section 2: Appendix A — Geometric Mean as Infimum of Arithmetic Means -/
private lemma tendsto_rpow_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun ε : ℝ ↦ ε ^ q) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ ε ^ q) 0 := continuousAt_id.rpow_const (Or.inr hq.le)
  rw [ContinuousAt, Real.zero_rpow hq.ne'] at hc; exact hc.mono_left nhdsWithin_le_nhds
private lemma rpow_anti_of_nonpos {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hq : q ≤ 0) :
    b ^ q ≤ a ^ q := by
  rw [← neg_neg q, Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hab (neg_nonneg.mpr hq))
private lemma geom_mean_le_arith_term {a b α c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα₀ : 0 < α)
    (hα₁ : α < 1) (hc : 0 < c) :
    a ^ α * b ^ (1 - α) ≤ α * c ^ (1 - α) * a + (1 - α) * c ^ (-α) * b := by
  have h := Real.geom_mean_le_arith_mean2_weighted hα₀.le (by linarith : 0 ≤ 1 - α)
    (mul_nonneg (Real.rpow_nonneg hc.le (1 - α)) ha)
    (mul_nonneg (Real.rpow_nonneg hc.le (-α)) hb) (by ring)
  have hc0 : c ^ ((1 - α) * α) * c ^ (-α * (1 - α)) = 1 := by
    rw [← Real.rpow_add hc, show (1 - α) * α + -α * (1 - α) = 0 by ring, Real.rpow_zero]
  rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) ha, Real.mul_rpow (Real.rpow_nonneg hc.le _) hb,
    ← Real.rpow_mul hc.le, ← Real.rpow_mul hc.le] at h
  linarith [show (c ^ ((1 - α) * α) * a ^ α) * (c ^ (-α * (1 - α)) * b ^ (1 - α)) =
    a ^ α * b ^ (1 - α) by linear_combination (a ^ α * b ^ (1 - α)) * hc0]
private lemma arith_term_parts {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b / a) ^ (1 - α) * a = a ^ α * b ^ (1 - α) ∧ (b / a) ^ (-α) * b = a ^ α * b ^ (1 - α) := by
  have ha1 : a ^ (α - 1) * a = a ^ α := by rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
  have hb1 : b ^ (-α) * b = b ^ (1 - α) := by rw [← Real.rpow_add_one hb.ne']; congr 1; ring
  exact ⟨by rw [div_eq_mul_inv, Real.mul_rpow hb.le (inv_nonneg.mpr ha.le), Real.inv_rpow ha.le,
      ← Real.rpow_neg ha.le, show -(1 - α) = α - 1 by ring, mul_assoc, ha1, mul_comm],
    by rw [div_eq_mul_inv, Real.mul_rpow hb.le (inv_nonneg.mpr ha.le), Real.inv_rpow ha.le,
      ← Real.rpow_neg ha.le, neg_neg, mul_right_comm, hb1, mul_comm]⟩
/-- **Lemma A.1** (`\label{lem:ident-crucial}`, `main.tex` L1878–1883). -/
theorem geom_mean_eq_ciInf_arith_mean {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα₀ : 0 < α)
    (hα₁ : α < 1) : a ^ α * b ^ (1 - α) =
      sInf ((fun c : ℝ ↦ α * c ^ (1 - α) * a + (1 - α) * c ^ (-α) * b) '' Ioi 0) := by
  set F : ℝ → ℝ := fun c ↦ α * c ^ (1 - α) * a + (1 - α) * c ^ (-α) * b
  have hlo : ∀ y ∈ F '' Ioi 0, a ^ α * b ^ (1 - α) ≤ y := fun _ ⟨_, hc, h⟩ ↦
    h ▸ geom_mean_le_arith_term ha hb hα₀ hα₁ hc
  refine le_antisymm (le_csInf ⟨_, 1, mem_Ioi.mpr zero_lt_one, rfl⟩ hlo) ?_
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [Real.zero_rpow hα₀.ne', zero_mul]; refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨c, hc_pos, hc_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((((tendsto_rpow_neg_atTop hα₀).const_mul (1 - α)).mul_const b).eventually
        (Iio_mem_nhds (by simpa using hδ)))).exists
    exact (csInf_le ⟨_, hlo⟩ ⟨c, hc_pos, rfl⟩).trans_lt (by simpa [F] using hc_lt)
  · rcases hb.eq_or_lt with rfl | hb_pos
    · rw [Real.zero_rpow (by linarith), mul_zero]; refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      have ht := ((tendsto_rpow_nhdsGT_zero (by linarith : 0 < 1 - α)).const_mul α).mul_const a
      obtain ⟨c, hc_lt, hc_pos⟩ :=
        ((ht.eventually (Iio_mem_nhds (by simpa using hδ))).and self_mem_nhdsWithin).exists
      exact (csInf_le ⟨_, hlo⟩ ⟨c, hc_pos, rfl⟩).trans_lt (by simpa [F] using hc_lt)
    · obtain ⟨hp1, hp2⟩ := arith_term_parts (α := α) ha_pos hb_pos
      exact (csInf_le ⟨_, hlo⟩ ⟨b / a, div_pos hb_pos ha_pos, rfl⟩).trans_eq
        (by dsimp [F]; linear_combination α * hp1 + (1 - α) * hp2)
theorem geom_mean_le_csInf_Icc {a b α m M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα₀ : 0 < α)
    (hα₁ : α < 1) (hm : 0 < m) (hmM : m ≤ M) : a ^ α * b ^ (1 - α) ≤
      sInf ((fun c : ℝ ↦ α * c ^ (1 - α) * a + (1 - α) * c ^ (-α) * b) '' Icc m M) :=
  le_csInf ⟨_, m, ⟨le_rfl, hmM⟩, rfl⟩ fun _ ⟨_, hc, h⟩ ↦
    h ▸ geom_mean_le_arith_term ha hb hα₀ hα₁ (hm.trans_le hc.1)
/-- **Lemma A.2** (`\label{lem:gm-am-aprox}`, `main.tex` L1896–1901). -/
theorem abs_geom_mean_sub_csInf_Icc_le {a b α m M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα₀ : 0 < α)
    (hα₁ : α < 1) (hm : 0 < m) (hmM : m ≤ M) : |a ^ α * b ^ (1 - α) -
      sInf ((fun c : ℝ ↦ α * c ^ (1 - α) * a + (1 - α) * c ^ (-α) * b) '' Icc m M)| ≤
      α * a * m ^ (1 - α) + (1 - α) * b * M ^ (-α) := by
  set F : ℝ → ℝ := fun c ↦ α * c ^ (1 - α) * a + (1 - α) * c ^ (-α) * b; have hM := hm.trans_le hmM
  have hbdd : BddBelow (F '' Icc m M) := ⟨a ^ α * b ^ (1 - α), fun _ ⟨_, hc, h⟩ ↦
    h ▸ geom_mean_le_arith_term ha hb hα₀ hα₁ (hm.trans_le hc.1)⟩
  have herr_m := mul_nonneg (mul_nonneg hα₀.le ha) (Real.rpow_nonneg hm.le (1 - α))
  have herr_M := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - α) hb) (Real.rpow_nonneg hM.le (-α))
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (geom_mean_le_csInf_Icc ha hb hα₀ hα₁ hm hmM)),
    sub_le_iff_le_add]
  suffices ∃ c ∈ Icc m M, F c ≤ α * a * m ^ (1 - α) + (1 - α) * b * M ^ (-α) + a ^ α * b ^ (1 - α)
    by obtain ⟨c, hc, h⟩ := this; exact (csInf_le hbdd ⟨c, hc, rfl⟩).trans h
  rcases ha.eq_or_lt with rfl | ha_pos
  · exact ⟨M, ⟨hmM, le_rfl⟩, by rw [Real.zero_rpow hα₀.ne']; dsimp [F]; linarith⟩
  · rcases hb.eq_or_lt with rfl | hb_pos
    · exact ⟨m, ⟨le_rfl, hmM⟩, by rw [Real.zero_rpow (by linarith)]; dsimp [F]; linarith⟩
    · obtain ⟨hp1, hp2⟩ := arith_term_parts (α := α) ha_pos hb_pos
      have hgm := mul_nonneg (Real.rpow_nonneg ha_pos.le α) (Real.rpow_nonneg hb_pos.le (1 - α))
      rcases lt_or_ge (b / a) m with hbm | hbm
      · refine ⟨m, ⟨le_rfl, hmM⟩, ?_⟩; dsimp [F]
        nlinarith [mul_le_mul_of_nonneg_right
          (rpow_anti_of_nonpos (div_pos hb_pos ha_pos) hbm.le (neg_nonpos.mpr hα₀.le)) hb_pos.le]
      · rcases lt_or_ge M (b / a) with hbM | hbM
        · refine ⟨M, ⟨hmM, le_rfl⟩, ?_⟩; dsimp [F]
          nlinarith [mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hM.le hbM.le (by linarith : 0 ≤ 1 - α)) ha_pos.le]
        · exact ⟨b / a, ⟨hbm, hbM⟩, by dsimp [F]; nlinarith⟩
/-! ### Section 3: Truncation Functions `(M-m)` and `(H_T)` (`main.tex` L596, L921–929) -/
/-- Explicit lower truncation scale $m(\varepsilon) = \varepsilon^{\frac{2}{2 + \alpha}}$. -/
def truncLower (p ε : ℝ) : ℝ := ε ^ (2 / (2 + alphaParam p))
/-- Explicit upper truncation scale $M(\varepsilon) = \varepsilon^{-\frac{2}{2 - \alpha}}$. -/
def truncUpper (p ε : ℝ) : ℝ := ε ^ (-2 / (2 - alphaParam p))
/-- General truncation hypothesis `(H_T)` (`\eqref{as:trunc2}`, `main.tex` L921–926). -/
structure IsTruncationPair (p : ℝ) (m M : ℝ → ℝ) : Prop where
  /-- Positivity of $m(\varepsilon)$. -/ m_pos : ∀ ⦃ε : ℝ⦄, 0 < ε → 0 < m ε
  /-- Positivity of $M(\varepsilon)$. -/ M_pos : ∀ ⦃ε : ℝ⦄, 0 < ε → 0 < M ε
  /-- Monotonicity of $m$ on $(0, \infty)$. -/ m_mono : MonotoneOn m (Ioi 0)
  /-- Antitonicity of $M$ on $(0, \infty)$. -/ M_anti : AntitoneOn M (Ioi 0)
  /-- Vanishing $m(\varepsilon) \to 0$. -/ tendsto_m : Tendsto m (𝓝[>] 0) (𝓝 0)
  /-- Blow-up $M(\varepsilon) \to +\infty$. -/ tendsto_M : Tendsto M (𝓝[>] 0) atTop
  /-- Step. -/ tendsto_step_m : Tendsto (fun ε ↦ rTow(p, ε, m ε)) (𝓝[>] 0) (𝓝 0)
  /-- Step. -/ tendsto_step_M : Tendsto (fun ε ↦ rPos(p, ε, M ε)) (𝓝[>] 0) (𝓝 0)
section TruncAPI
variable {p ε : ℝ} {m M : ℝ → ℝ}
theorem truncLower_def (p ε : ℝ) : truncLower p ε = ε ^ (2 / (2 + alphaParam p)) := by rfl
theorem truncUpper_def (p ε : ℝ) : truncUpper p ε = ε ^ (-2 / (2 - alphaParam p)) := by rfl
theorem truncLower_pos (p : ℝ) (hε : 0 < ε) : 0 < truncLower p ε := Real.rpow_pos_of_pos hε _
theorem truncUpper_pos (p : ℝ) (hε : 0 < ε) : 0 < truncUpper p ε := Real.rpow_pos_of_pos hε _
private lemma qLo_pos (hp : 2 < p) : 0 < 2 / (2 + alphaParam p) :=
  div_pos two_pos (by linarith [alphaParam_pos hp])
private lemma qHi_neg (hp : 2 < p) : -2 / (2 - alphaParam p) < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (by linarith [alphaParam_lt_one (by linarith : 1 < p)])
theorem truncLower_le_truncUpper (hp : 2 < p) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    truncLower p ε ≤ truncUpper p ε :=
  Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁ ((qHi_neg hp).le.trans (qLo_pos hp).le)
theorem truncUpper_lt_truncLower_of_one_lt (hp : 2 < p) (hε : 1 < ε) :
    truncUpper p ε < truncLower p ε :=
  Real.rpow_lt_rpow_of_exponent_lt hε ((qHi_neg hp).trans (qLo_pos hp))
theorem truncLower_rpow_one_sub_alphaParam (hp : 2 < p) (hε : 0 < ε) :
    (truncLower p ε) ^ (1 - alphaParam p) = ε ^ (2 / (3 * p - 4)) := by
  rw [truncLower_def, ← Real.rpow_mul hε.le, alphaParam_def]; congr 1; grind
theorem truncUpper_rpow_neg_alphaParam (hp : 2 < p) (hε : 0 < ε) :
    (truncUpper p ε) ^ (-alphaParam p) = ε ^ (2 * (p - 2) / p) := by
  rw [truncUpper_def, ← Real.rpow_mul hε.le, alphaParam_def]; congr 1; grind
theorem sq_mul_truncUpper_rpow_two_mul_one_sub_alphaParam (hp : 2 < p) (hε : 0 < ε) :
    ε ^ 2 * (truncUpper p ε) ^ (2 * (1 - alphaParam p)) = ε ^ (2 * (p - 2) / p) := by
  rw [truncUpper_def, ← Real.rpow_mul hε.le, ← Real.rpow_natCast ε 2, ← Real.rpow_add hε,
    alphaParam_def]; congr 1; push_cast; grind
theorem mul_truncLower_rpow_neg_three_halves_alphaParam (hp : 2 < p) (hε : 0 < ε) :
    ε * (truncLower p ε) ^ (-(3 / 2 : ℝ) * alphaParam p) = ε ^ (2 / (3 * p - 4)) := by
  rw [truncLower_def, ← Real.rpow_mul hε.le]; conv_lhs => enter [1]; rw [← Real.rpow_one ε]
  rw [← Real.rpow_add hε, alphaParam_def]; congr 1; grind
theorem IsTruncationPair.eventually_lt (hT : IsTruncationPair p m M) :
    ∀ᶠ ε in 𝓝[>] 0, m ε < M ε := by
  filter_upwards [hT.tendsto_m.eventually (Iio_mem_nhds one_pos),
    hT.tendsto_M.eventually (eventually_gt_atTop 1)] with _ hm hM using by linarith
theorem IsTruncationPair.eventually_le (hT : IsTruncationPair p m M) :
    ∀ᶠ ε in 𝓝[>] 0, m ε ≤ M ε := hT.eventually_lt.mono fun _ ↦ le_of_lt
theorem IsTruncationPair.tendsto_m_rpow_one_sub_alpha (hT : IsTruncationPair p m M) (hp : 2 < p) :
    Tendsto (fun ε ↦ (m ε) ^ (1 - alphaParam p)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_rpow_nhdsGT_zero (one_sub_alphaParam_pos (by linarith))).comp <|
    tendsto_nhdsWithin_iff.mpr ⟨hT.tendsto_m, eventually_nhdsWithin_of_forall fun _ h ↦ hT.m_pos h⟩
theorem IsTruncationPair.tendsto_M_rpow_neg_alpha (hT : IsTruncationPair p m M) (hp : 2 < p) :
    Tendsto (fun ε ↦ (M ε) ^ (-alphaParam p)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_rpow_neg_atTop (alphaParam_pos hp)).comp hT.tendsto_M
private lemma tendsto_rpow_eq {q : ℝ} (hq : 0 < q) {f : ℝ → ℝ} (hf : ∀ ε > 0, f ε = ε ^ q) :
    Tendsto f (𝓝[>] 0) (𝓝 0) :=
  (tendsto_rpow_nhdsGT_zero hq).congr' (eventually_nhdsWithin_of_forall fun ε h ↦ (hf ε h).symm)
/-- **Remark (`main.tex` L927)**: `(M-m)` satisfies `(H_T)` for every $2 < p$. -/
theorem isTruncationPair_truncLower_truncUpper (hp : 2 < p) :
    IsTruncationPair p (truncLower p) (truncUpper p) where
  m_pos _ := truncLower_pos p; M_pos _ := truncUpper_pos p
  m_mono _ ha _ _ hab := Real.rpow_le_rpow ha.le hab (qLo_pos hp).le
  M_anti _ ha _ _ hab := rpow_anti_of_nonpos ha hab (qHi_neg hp).le
  tendsto_m := tendsto_rpow_nhdsGT_zero (qLo_pos hp)
  tendsto_M := (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_rpow_nhdsGT_zero (q := 2 / (2 - alphaParam p))
      (div_pos two_pos (by linarith [alphaParam_lt_one (by linarith : 1 < p)])),
      eventually_nhdsWithin_of_forall fun _ hε ↦ Real.rpow_pos_of_pos hε _⟩)).congr'
    (eventually_nhdsWithin_of_forall fun ε hε ↦ by
      rw [truncUpper_def, show -2 / (2 - alphaParam p) = -(2 / (2 - alphaParam p)) by ring,
        Real.rpow_neg hε.le]; rfl)
  tendsto_step_m := tendsto_rpow_eq (q := (2 * p - 2) / (3 * p - 4))
    (div_pos (by linarith) (by linarith)) fun ε hε ↦ by
      rw [truncLower_def, ← Real.rpow_mul hε.le]; conv_lhs => enter [1]; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε, alphaParam_def]; congr 1; grind
  tendsto_step_M := tendsto_rpow_eq (q := 2 * (p - 1) / p) (div_pos (by linarith) (by linarith))
    fun ε hε ↦ by rw [truncUpper_def, ← Real.rpow_mul hε.le, ← Real.rpow_natCast ε 2,
      ← Real.rpow_add hε, alphaParam_def]; congr 1; push_cast; grind
end TruncAPI
/-! ### Section 4: Classical and Normalized `p`-Laplacian (`main.tex` L263–274) -/
/-- Normalized $p$-Laplace operator $\Delta_p^{\mathrm{N}} \varphi(x)$ (`main.tex` L269). -/
def normalizedPLaplacian {d} (p : ℝ) (φ : Euc d → ℝ) (x : Euc d) : ℝ :=
  LinearMap.trace ℝ (Euc d) (hessianOperator φ x : Euc d →ₗ[ℝ] Euc d) +
    (p - 2) * ⟪hessianOperator φ x ((‖∇ φ x‖)⁻¹ • ∇ φ x), (‖∇ φ x‖)⁻¹ • ∇ φ x⟫_ℝ
section NormPLap
variable {d : ℕ} (p : ℝ) (φ : Euc d → ℝ) (x : Euc d)
theorem normalizedPLaplacian_def : normalizedPLaplacian p φ x =
    LinearMap.trace ℝ (Euc d) (hessianOperator φ x : Euc d →ₗ[ℝ] Euc d) +
      (p - 2) * ⟪hessianOperator φ x ((‖∇ φ x‖)⁻¹ • ∇ φ x), (‖∇ φ x‖)⁻¹ • ∇ φ x⟫_ℝ := by rfl
theorem classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian {x} (hg : ∇ φ x ≠ 0) :
    classicalPLaplacian p φ x = ‖∇ φ x‖ ^ (p - 2) * normalizedPLaplacian p φ x := by
  have h2 : ‖∇ φ x‖ ^ (p - 4) * (‖∇ φ x‖ * ‖∇ φ x‖) = ‖∇ φ x‖ ^ (p - 2) := by
    rw [← sq, ← Real.rpow_natCast ‖∇ φ x‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hg)]
    congr 1; push_cast; ring
  have hpow : ‖∇ φ x‖ ^ (p - 2) * (‖∇ φ x‖⁻¹ * ‖∇ φ x‖⁻¹) = ‖∇ φ x‖ ^ (p - 4) := by
    field_simp [(norm_pos_iff.mpr hg).ne'] at h2 ⊢; linarith
  rw [classicalPLaplacian_eq_trace_add, infinityLaplacian_def, normalizedPLaplacian_def, map_smul,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination (p - 2) * ⟪hessianOperator φ x (∇ φ x), ∇ φ x⟫_ℝ * hpow.symm
@[simp] theorem normalizedPLaplacian_neg :
    normalizedPLaplacian p (-φ) x = -normalizedPLaplacian p φ x := by
  rw [normalizedPLaplacian_def, normalizedPLaplacian_def, show hessianOperator (-φ) x =
      -hessianOperator φ x by rw [← fderiv_gradient, ← fderiv_gradient,
        show ∇ (-φ) = -∇ φ from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg],
    ContinuousLinearMap.toLinearMap_neg, map_neg, TauCeti.gradient_neg, norm_neg, smul_neg,
    ContinuousLinearMap.map_neg, neg_apply, inner_neg_right, neg_neg]; ring
private lemma gradient_add_const_eq (c : ℝ) : ∇ (fun y ↦ φ y + c) = ∇ φ := by
  ext y; simp [gradient, fderiv_add_const]
@[simp] theorem normalizedPLaplacian_add_const (c : ℝ) :
    normalizedPLaplacian p (fun y ↦ φ y + c) x = normalizedPLaplacian p φ x := by
  have hgrad := gradient_add_const_eq φ c; rw [normalizedPLaplacian_def, normalizedPLaplacian_def,
    show hessianOperator (fun y ↦ φ y + c) x = hessianOperator φ x by
      rw [← fderiv_gradient, ← fderiv_gradient, hgrad], congrFun hgrad x]
/-- Equivalence of $p$-harmonicity (`\eqref{eq:equivalencepharmonic}`, `main.tex` L272). -/
theorem classicalPLaplacian_eq_zero_iff_normalizedPLaplacian_eq_zero {u : Euc d → ℝ} {x}
    (hg : ∇ u x ≠ 0) : classicalPLaplacian p u x = 0 ↔ normalizedPLaplacian p u x = 0 := by
  rw [classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p u hg, mul_eq_zero]
  exact or_iff_right (Real.rpow_pos_of_pos (norm_pos_iff.mpr hg) _).ne'
end NormPLap
/-! ### Section 5: Averaging Operators and Lemma 3.2 (`main.tex` L279, L599–672, L941–951) -/
/-- Tug-of-war-with-noise mean $\mathcal{M}_r[\varphi](x)$ (`main.tex` L279). -/
def tugOfWarMean (d : ℕ) (p r : ℝ) (φ : Euc d → ℝ) (x : Euc d) : ℝ :=
  betaParam d p * ((1 / 2) * sSup (φ '' gball(d, p, x, r)) +
    (1 / 2) * sInf (φ '' gball(d, p, x, r))) + (1 - betaParam d p) * (⨍ y in gball(d, p, x, r), φ y)
local notation "posCand(" d ", " p ", " ε ", " φ ", " x ", " c ")" =>
  alphaParam p * sSup (Set.image φ (ball x rPos(p, ε, c))) +
    (1 - alphaParam p) * tugOfWarMean d p rTow(p, ε, c) φ x
local notation "negCand(" d ", " p ", " ε ", " φ ", " x ", " c ")" =>
  alphaParam p * sInf (Set.image φ (ball x rPos(p, ε, c))) +
    (1 - alphaParam p) * tugOfWarMean d p rTow(p, ε, c) φ x
/-- Upper averaging operator $\mathcal{A}_\varepsilon^+[\varphi](x)$ (`main.tex` L600). -/
def avgOpPos (d : ℕ) (p : ℝ) (m M : ℝ → ℝ) (ε : ℝ) (φ : Euc d → ℝ) (x : Euc d) : ℝ :=
  sInf ((fun c ↦ posCand(d, p, ε, φ, x, c)) '' Icc (m ε) (M ε))
/-- Lower averaging operator $\mathcal{A}_\varepsilon^-[\varphi](x)$ (`main.tex` L604). -/
def avgOpNeg (d : ℕ) (p : ℝ) (m M : ℝ → ℝ) (ε : ℝ) (φ : Euc d → ℝ) (x : Euc d) : ℝ :=
  sSup ((fun c ↦ negCand(d, p, ε, φ, x, c)) '' Icc (m ε) (M ε))
/-- Smooth-regime averaging operator $\mathcal{A}_\varepsilon[\varphi](x)$ (`main.tex` L615). -/
def avgOpSmooth (d : ℕ) (p : ℝ) (m M : ℝ → ℝ) (ε : ℝ) (φ : Euc d → ℝ) (x : Euc d) : ℝ :=
  if 0 ≤ classicalPLaplacian p φ x then avgOpPos d p m M ε φ x else avgOpNeg d p m M ε φ x
/-- Upper source-dependent operator $\overline{\mathcal{A}}_\varepsilon[\varphi; f](x)$ (L665). -/
def avgOpUpper (d : ℕ) (p : ℝ) (m M : ℝ → ℝ) (ε : ℝ) (φ f : Euc d → ℝ) (x : Euc d) : ℝ :=
  if 0 ≤ f x then avgOpPos d p m M ε φ x else avgOpNeg d p m M ε φ x
/-- Lower source-dependent operator $\underline{\mathcal{A}}_\varepsilon[\varphi; f](x)$ (L668). -/
def avgOpLower (d : ℕ) (p : ℝ) (m M : ℝ → ℝ) (ε : ℝ) (φ f : Euc d → ℝ) (x : Euc d) : ℝ :=
  if 0 < f x then avgOpPos d p m M ε φ x else avgOpNeg d p m M ε φ x
private lemma sSup_image_neg {α} (f : α → ℝ) (s : Set α) : sSup ((-f) '' s) = -sInf (f '' s) := by
  rw [show (-f) '' s = -(f '' s) by ext; simp [Set.mem_neg, neg_eq_iff_eq_neg], Real.sSup_neg]
private lemma sInf_image_neg {α} (f : α → ℝ) (s : Set α) : sInf ((-f) '' s) = -sSup (f '' s) := by
  have h := sSup_image_neg (-f) s; rw [neg_neg] at h; linarith
section AvgBasic
variable (d : ℕ) (p : ℝ) (m M : ℝ → ℝ) (ε : ℝ) (φ f : Euc d → ℝ) (x : Euc d)
theorem tugOfWarMean_def (r : ℝ) : tugOfWarMean d p r φ x = betaParam d p *
    ((1 / 2) * sSup (φ '' gball(d, p, x, r)) + (1 / 2) * sInf (φ '' gball(d, p, x, r))) +
    (1 - betaParam d p) * (⨍ y in gball(d, p, x, r), φ y) := by rfl
theorem avgOpPos_def : avgOpPos d p m M ε φ x =
    sInf ((fun c ↦ posCand(d, p, ε, φ, x, c)) '' Icc (m ε) (M ε)) := by rfl
theorem avgOpNeg_def : avgOpNeg d p m M ε φ x =
    sSup ((fun c ↦ negCand(d, p, ε, φ, x, c)) '' Icc (m ε) (M ε)) := by rfl
theorem avgOpSmooth_def : avgOpSmooth d p m M ε φ x = if 0 ≤ classicalPLaplacian p φ x
    then avgOpPos d p m M ε φ x else avgOpNeg d p m M ε φ x := by rfl
theorem avgOpUpper_def : avgOpUpper d p m M ε φ f x =
    if 0 ≤ f x then avgOpPos d p m M ε φ x else avgOpNeg d p m M ε φ x := by rfl
theorem avgOpLower_def : avgOpLower d p m M ε φ f x =
    if 0 < f x then avgOpPos d p m M ε φ x else avgOpNeg d p m M ε φ x := by rfl
@[simp] theorem tugOfWarMean_neg (r : ℝ) : tugOfWarMean d p r (-φ) x = -tugOfWarMean d p r φ x := by
  rw [tugOfWarMean, tugOfWarMean, sSup_image_neg, sInf_image_neg, average_neg]; ring
@[simp] theorem avgOpPos_neg : avgOpPos d p m M ε (-φ) x = -avgOpNeg d p m M ε φ x := by
  rw [avgOpPos, avgOpNeg, ← sInf_image_neg]; congr 1; refine image_congr fun c _ ↦ ?_
  rw [sSup_image_neg, tugOfWarMean_neg]; simp only [Pi.neg_apply]; ring
@[simp] theorem avgOpNeg_neg : avgOpNeg d p m M ε (-φ) x = -avgOpPos d p m M ε φ x := by
  have h := avgOpPos_neg d p m M ε (-φ) x; rw [neg_neg] at h; linarith
@[simp] theorem avgOpUpper_neg :
    avgOpUpper d p m M ε (-φ) (-f) x = -avgOpLower d p m M ε φ f x := by
  rw [avgOpUpper, avgOpLower]
  simp only [Pi.neg_apply, avgOpPos_neg, avgOpNeg_neg]; split_ifs <;> linarith
@[simp] theorem avgOpLower_neg :
    avgOpLower d p m M ε (-φ) (-f) x = -avgOpUpper d p m M ε φ f x := by
  have h := avgOpUpper_neg d p m M ε (-φ) (-f) x; rw [neg_neg, neg_neg] at h; linarith
end AvgBasic
private lemma sSup_image_add_const {α} {s : Set α} (hs : s.Nonempty) {f : α → ℝ}
    (hb : BddAbove (f '' s)) (k : ℝ) : sSup ((fun y ↦ f y + k) '' s) = sSup (f '' s) + k := by
  have hle {g : α → ℝ} (hg : BddAbove (g '' s)) (c : ℝ) :
      sSup ((fun y ↦ g y + c) '' s) ≤ sSup (g '' s) + c :=
    csSup_le (hs.image _) fun _ ⟨y, hy, h⟩ ↦ by linarith [h, le_csSup hg ⟨y, hy, rfl⟩]
  obtain ⟨B, hB⟩ := hb; refine le_antisymm (hle ⟨B, hB⟩ k) ?_; have h2 := hle (g := fun y ↦ f y + k)
    ⟨B + k, fun _ ⟨y, hy, h⟩ ↦ by linarith [h, hB ⟨y, hy, rfl⟩]⟩ (-k)
  rw [show (fun y ↦ f y + k + -k) = f by ext; ring] at h2; linarith
private lemma sInf_image_add_const {α} {s : Set α} (hs : s.Nonempty) {f : α → ℝ}
    (hb : BddBelow (f '' s)) (k : ℝ) : sInf ((fun y ↦ f y + k) '' s) = sInf (f '' s) + k := by
  obtain ⟨B, hB⟩ := hb; have h := sSup_image_add_const (f := -f) hs
    ⟨-B, fun _ ⟨y, hy, h⟩ ↦ by simp only [Pi.neg_apply] at h; linarith [hB ⟨y, hy, rfl⟩]⟩ (-k)
  rw [show (fun y ↦ (-f) y + -k) = -(fun y ↦ f y + k) by ext; simp; ring,
    sSup_image_neg, sSup_image_neg] at h; linarith
private lemma sSup_mono' {α} {s : Set α} (hs : s.Nonempty) {f g : α → ℝ}
    (hg : BddAbove (g '' s)) (hfg : ∀ y ∈ s, f y ≤ g y) : sSup (f '' s) ≤ sSup (g '' s) :=
  csSup_le (hs.image _) fun _ ⟨y, hy, h⟩ ↦ h ▸ (hfg y hy).trans (le_csSup hg ⟨y, hy, rfl⟩)
private lemma sInf_mono' {α} {s : Set α} (hs : s.Nonempty) {f g : α → ℝ}
    (hf : BddBelow (f '' s)) (hfg : ∀ y ∈ s, f y ≤ g y) : sInf (f '' s) ≤ sInf (g '' s) :=
  le_csInf (hs.image _) fun _ ⟨y, hy, h⟩ ↦ h ▸ (csInf_le hf ⟨y, hy, rfl⟩).trans (hfg y hy)
private lemma integrableOn_ball_of_bdd {d} {x : Euc d} {R B : ℝ} {φ : Euc d → ℝ}
    (hm : AEStronglyMeasurable φ bvol(x, R)) (hB : ∀ y ∈ ball x R, |φ y| ≤ B) :
    IntegrableOn φ (ball x R) volume := have : Fact (volume (ball x R) < ⊤) := ⟨measure_ball_lt_top⟩
  Integrable.of_bound hm B (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hB y hy)
private lemma bddAbove_of_abs {α} {s : Set α} {B : ℝ} {φ : α → ℝ} (hB : ∀ y ∈ s, |φ y| ≤ B) :
    BddAbove (φ '' s) := ⟨B, by rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self _).trans (hB y hy)⟩
private lemma bddBelow_of_abs {α} {s : Set α} {B : ℝ} {φ : α → ℝ} (hB : ∀ y ∈ s, |φ y| ≤ B) :
    BddBelow (φ '' s) := ⟨-B, fun _ ⟨y, hy, h⟩ ↦ by linarith [h, abs_le.mp (hB y hy)]⟩
theorem tugOfWarMean_add_const {d} {p r : ℝ} (hp : 2 ≤ p) (hr : 0 < r) {φ : Euc d → ℝ} {x}
    (hmeas : AEStronglyMeasurable φ gvol(d, p, x, r))
    (hbdd : ∃ B, ∀ y ∈ gball(d, p, x, r), |φ y| ≤ B) (k : ℝ) :
    tugOfWarMean d p r (fun y ↦ φ y + k) x = tugOfWarMean d p r φ x + k := by
  obtain ⟨B, hB⟩ := hbdd; have hne := nonempty_ball (x := x).mpr (mul_pos (gammaParam_pos d hp) hr)
  rw [tugOfWarMean, tugOfWarMean, sSup_image_add_const hne (bddAbove_of_abs hB) k,
    sInf_image_add_const hne (bddBelow_of_abs hB) k, setAverage_fun_add
      (integrableOn_ball_of_bdd hmeas hB) (integrableOn_const measure_ball_lt_top.ne),
    setAverage_const (isOpen_ball.measure_ne_zero volume hne) measure_ball_lt_top.ne k]; ring
theorem tugOfWarMean_mono {d} {p r : ℝ} (hp : 2 ≤ p) (hr : 0 < r) {φ ψ : Euc d → ℝ} {x}
    (hφm : AEStronglyMeasurable φ gvol(d, p, x, r)) (hψm : AEStronglyMeasurable ψ gvol(d, p, x, r))
    (hφb : ∃ B, ∀ y ∈ gball(d, p, x, r), |φ y| ≤ B) (hψb : ∃ B, ∀ y ∈ gball(d, p, x, r), |ψ y| ≤ B)
    (hφψ : ∀ y ∈ gball(d, p, x, r), φ y ≤ ψ y) :
    tugOfWarMean d p r φ x ≤ tugOfWarMean d p r ψ x := by
  obtain ⟨B₁, hB₁⟩ := hφb; obtain ⟨B₂, hB₂⟩ := hψb
  have hne := nonempty_ball (x := x).mpr (mul_pos (gammaParam_pos d hp) hr)
  have hsub := setAverage_sub (integrableOn_ball_of_bdd hψm hB₂) (integrableOn_ball_of_bdd hφm hB₁)
  simp only [Pi.sub_apply] at hsub; have hnn := average_nonneg_of_ae (μ := gvol(d, p, x, r))
    (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ sub_nonneg.mpr (hφψ y hy))
  rw [tugOfWarMean, tugOfWarMean]; nlinarith [sSup_mono' hne (bddAbove_of_abs hB₂) hφψ,
    sInf_mono' hne (bddBelow_of_abs hB₁) hφψ, betaParam_nonneg d hp, one_sub_betaParam_pos d hp]
private lemma tugOfWarMean_le_of_bdd {d} {p r B : ℝ} {φ : Euc d → ℝ} {x} (hp : 2 ≤ p) (hr : 0 < r)
    (hB0 : 0 ≤ B) (hm : AEStronglyMeasurable φ gvol(d, p, x, r))
    (hB : ∀ y ∈ gball(d, p, x, r), |φ y| ≤ B) : tugOfWarMean d p r φ x ≤ B := by
  have hne := nonempty_ball (x := x).mpr (mul_pos (gammaParam_pos d hp) hr)
  refine (tugOfWarMean_mono hp hr hm aestronglyMeasurable_const ⟨B, hB⟩
    ⟨B, fun _ _ ↦ by rw [abs_of_nonneg hB0]⟩ fun y hy ↦ (le_abs_self _).trans (hB y hy)).trans_eq ?_
  rw [tugOfWarMean, hne.image_const B, csSup_singleton, csInf_singleton,
    setAverage_const (isOpen_ball.measure_ne_zero volume hne) measure_ball_lt_top.ne B]; ring
section BallAPI
variable {d : ℕ} {p ε R : ℝ} {m M : ℝ → ℝ} {x : Euc d} (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε)
  (hR₁ : rPos(p, ε, M ε) ≤ R) (hR₂ : gammaParam d p * rTow(p, ε, m ε) ≤ R)
include hp hε hm hR₁ hR₂
private lemma radii_sub {c : ℝ} (hc : c ∈ Icc (m ε) (M ε)) :
    0 < rPos(p, ε, c) ∧ ball x rPos(p, ε, c) ⊆ ball x R ∧ 0 < rTow(p, ε, c) ∧
      gball(d, p, x, rTow(p, ε, c)) ⊆ ball x R := by
  have hc_pos : 0 < c := hm.trans_le hc.1
  have hc_step : c ^ (-alphaParam p / 2) ≤ (m ε) ^ (-alphaParam p / 2) :=
    rpow_anti_of_nonpos hm hc.1 (by linarith [alphaParam_pos hp])
  exact ⟨mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos hc_pos _), ball_subset_ball
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc_pos.le hc.2
      (one_sub_alphaParam_pos (by linarith)).le) (sq_nonneg ε)).trans hR₁),
    mul_pos hε (Real.rpow_pos_of_pos hc_pos _), ball_subset_ball ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc_step hε.le) (gammaParam_nonneg d p)).trans hR₂)⟩
private lemma posTerm_le {ψ : Euc d → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hmψ : AEStronglyMeasurable ψ bvol(x, R)) (hB : ∀ y ∈ ball x R, |ψ y| ≤ B)
    {c : ℝ} (hc : c ∈ Icc (m ε) (M ε)) : posCand(d, p, ε, ψ, x, c) ≤ B := by
  obtain ⟨hr1, hs1, hr2, hs2⟩ := radii_sub hp hε hm hR₁ hR₂ hc
  have hsup : sSup (ψ '' ball x rPos(p, ε, c)) ≤ B := csSup_le ((nonempty_ball.mpr hr1).image _)
    (by rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self _).trans (hB y (hs1 hy)))
  nlinarith [hsup, tugOfWarMean_le_of_bdd hp.le hr2 hB0 (hmψ.mono_set hs2) fun y hy ↦ hB y (hs2 hy),
    alphaParam_pos hp, one_sub_alphaParam_pos (by linarith : 1 < p)]
private lemma bdd_terms {φ : Euc d → ℝ} {B : ℝ}
    (hmeas : AEStronglyMeasurable φ bvol(x, R)) (hB : ∀ y ∈ ball x R, |φ y| ≤ B) :
    (∀ c ∈ Icc (m ε) (M ε), |posCand(d, p, ε, φ, x, c)| ≤ B) ∧
    (∀ c ∈ Icc (m ε) (M ε), |negCand(d, p, ε, φ, x, c)| ≤ B) := by
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩ <;> (
    obtain ⟨hr1, hs1, _, _⟩ := radii_sub hp hε hm hR₁ hR₂ hc
    have hx := mem_ball_self (x := x) hr1; have hB0 := (abs_nonneg _).trans (hB x (hs1 hx))
    have hhi := posTerm_le hp hε hm hR₁ hR₂ hB0 hmeas hB hc
    have hlo := posTerm_le hp hε hm hR₁ hR₂ hB0 hmeas.neg
      (fun y hy ↦ by rw [Pi.neg_apply, abs_neg]; exact hB y hy) hc
    rw [sSup_image_neg, tugOfWarMean_neg] at hlo
    have hle := (csInf_le (bddBelow_of_abs fun y hy ↦ hB y (hs1 hy)) (mem_image_of_mem φ hx)).trans
      (le_csSup (bddAbove_of_abs fun y hy ↦ hB y (hs1 hy)) (mem_image_of_mem φ hx))
    exact abs_le.mpr ⟨by nlinarith [alphaParam_pos hp], by nlinarith [alphaParam_pos hp]⟩)
theorem avgOpPos_congr_ball {φ ψ : Euc d → ℝ} (heq : EqOn φ ψ (ball x R)) :
    avgOpPos d p m M ε φ x = avgOpPos d p m M ε ψ x := by
  rw [avgOpPos, avgOpPos]; congr 1; refine image_congr fun c hc ↦ ?_
  obtain ⟨_, hs1, _, hs2⟩ := radii_sub hp hε hm hR₁ hR₂ hc
  rw [(heq.mono hs1).image_eq, tugOfWarMean, tugOfWarMean, (heq.mono hs2).image_eq,
    setAverage_congr_fun measurableSet_ball (Eventually.of_forall (heq.mono hs2))]
theorem avgOpNeg_congr_ball {φ ψ : Euc d → ℝ} (heq : EqOn φ ψ (ball x R)) :
    avgOpNeg d p m M ε φ x = avgOpNeg d p m M ε ψ x := by
  have h := avgOpPos_congr_ball (x := x) hp hε hm hR₁ hR₂ (φ := -φ) (ψ := -ψ)
    fun y hy ↦ by simp [heq hy]
  rw [avgOpPos_neg, avgOpPos_neg] at h; linarith
section AddConst
variable (hmM : m ε ≤ M ε) {φ : Euc d → ℝ} (hmeas : AEStronglyMeasurable φ bvol(x, R))
  (hbdd : ∃ B, ∀ y ∈ ball x R, |φ y| ≤ B)
include hmM hmeas hbdd
theorem avgOpPos_add_const (k : ℝ) :
    avgOpPos d p m M ε (fun y ↦ φ y + k) x = avgOpPos d p m M ε φ x + k := by
  obtain ⟨B, hB⟩ := hbdd; have hG := bddBelow_of_abs (bdd_terms hp hε hm hR₁ hR₂ hmeas hB).1
  rw [avgOpPos, avgOpPos, ← sInf_image_add_const (nonempty_Icc.mpr hmM) hG k]; congr 1
  refine image_congr fun c hc ↦ ?_; obtain ⟨hr1, hs1, hr2, hs2⟩ := radii_sub hp hε hm hR₁ hR₂ hc
  rw [sSup_image_add_const (nonempty_ball.mpr hr1) (bddAbove_of_abs fun y hy ↦ hB y (hs1 hy)) k,
    tugOfWarMean_add_const hp.le hr2 (hmeas.mono_set hs2) ⟨B, fun y hy ↦ hB y (hs2 hy)⟩ k]; ring
theorem avgOpNeg_add_const (k : ℝ) :
    avgOpNeg d p m M ε (fun y ↦ φ y + k) x = avgOpNeg d p m M ε φ x + k := by
  obtain ⟨B, hB⟩ := hbdd
  have h := avgOpPos_add_const hp hε hm hR₁ hR₂ hmM hmeas.neg ⟨B, fun y hy ↦ by simp [hB y hy]⟩ (-k)
  rw [show (fun y ↦ (-φ) y + -k) = -(fun y ↦ φ y + k) by ext; simp; ring,
    avgOpPos_neg, avgOpPos_neg] at h; linarith
theorem avgOpUpper_add_const (f : Euc d → ℝ) (k : ℝ) :
    avgOpUpper d p m M ε (fun y ↦ φ y + k) f x = avgOpUpper d p m M ε φ f x + k := by
  simp only [avgOpUpper]; split_ifs; exacts [avgOpPos_add_const hp hε hm hR₁ hR₂ hmM hmeas hbdd k,
    avgOpNeg_add_const hp hε hm hR₁ hR₂ hmM hmeas hbdd k]
theorem avgOpLower_add_const (f : Euc d → ℝ) (k : ℝ) :
    avgOpLower d p m M ε (fun y ↦ φ y + k) f x = avgOpLower d p m M ε φ f x + k := by
  simp only [avgOpLower]; split_ifs; exacts [avgOpPos_add_const hp hε hm hR₁ hR₂ hmM hmeas hbdd k,
    avgOpNeg_add_const hp hε hm hR₁ hR₂ hmM hmeas hbdd k]
end AddConst
section Mono
variable (hmM : m ε ≤ M ε) {φ ψ : Euc d → ℝ}
  (hφm : AEStronglyMeasurable φ bvol(x, R)) (hψm : AEStronglyMeasurable ψ bvol(x, R))
  (hφb : ∃ B, ∀ y ∈ ball x R, |φ y| ≤ B) (hψb : ∃ B, ∀ y ∈ ball x R, |ψ y| ≤ B)
  (hφψ : ∀ y ∈ ball x R, φ y ≤ ψ y)
include hmM hφm hψm hφb hψb hφψ
theorem avgOpPos_mono : avgOpPos d p m M ε φ x ≤ avgOpPos d p m M ε ψ x := by
  obtain ⟨B₁, hB₁⟩ := hφb; obtain ⟨B₂, hB₂⟩ := hψb
  refine sInf_mono' (nonempty_Icc.mpr hmM)
    (bddBelow_of_abs (bdd_terms hp hε hm hR₁ hR₂ hφm hB₁).1) fun c hc ↦ ?_
  obtain ⟨hr1, hs1, hr2, hs2⟩ := radii_sub hp hε hm hR₁ hR₂ hc
  nlinarith [sSup_mono' (nonempty_ball.mpr hr1)
      (bddAbove_of_abs fun y hy ↦ hB₂ y (hs1 hy)) (fun y hy ↦ hφψ y (hs1 hy)),
    tugOfWarMean_mono hp.le hr2 (hφm.mono_set hs2) (hψm.mono_set hs2)
      ⟨B₁, fun y hy ↦ hB₁ y (hs2 hy)⟩ ⟨B₂, fun y hy ↦ hB₂ y (hs2 hy)⟩
      (fun y hy ↦ hφψ y (hs2 hy)), alphaParam_pos hp, one_sub_alphaParam_pos (by linarith : 1 < p)]
theorem avgOpNeg_mono : avgOpNeg d p m M ε φ x ≤ avgOpNeg d p m M ε ψ x := by
  obtain ⟨B₁, hB₁⟩ := hφb; obtain ⟨B₂, hB₂⟩ := hψb
  have h := avgOpPos_mono hp hε hm hR₁ hR₂ hmM hψm.neg hφm.neg ⟨B₂, fun y hy ↦ by simp [hB₂ y hy]⟩
    ⟨B₁, fun y hy ↦ by simp [hB₁ y hy]⟩ (fun y hy ↦ neg_le_neg (hφψ y hy))
  rw [avgOpPos_neg, avgOpPos_neg] at h; linarith
theorem avgOpUpper_mono (f : Euc d → ℝ) :
    avgOpUpper d p m M ε φ f x ≤ avgOpUpper d p m M ε ψ f x := by
  simp only [avgOpUpper]; split_ifs; exacts [avgOpPos_mono hp hε hm hR₁ hR₂ hmM hφm hψm hφb hψb hφψ,
    avgOpNeg_mono hp hε hm hR₁ hR₂ hmM hφm hψm hφb hψb hφψ]
theorem avgOpLower_mono (f : Euc d → ℝ) :
    avgOpLower d p m M ε φ f x ≤ avgOpLower d p m M ε ψ f x := by
  simp only [avgOpLower]; split_ifs; exacts [avgOpPos_mono hp hε hm hR₁ hR₂ hmM hφm hψm hφb hψb hφψ,
    avgOpNeg_mono hp hε hm hR₁ hR₂ hmM hφm hψm hφb hψb hφψ]
end Mono
end BallAPI
/-- **Lemma 3.2** (`main.tex` L941–951): well-definedness of `avgOpPos` and `avgOpNeg` (`(H_T)`). -/
theorem exists_eps_wellDefined_avgOp {d} (_hd : 0 < d) {p ε₀ : ℝ} (hp : 2 < p)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) (x : Euc d) {m M} (hT : IsTruncationPair p m M) {φ : Euc d → ℝ}
    (hmeas : AEStronglyMeasurable φ bvol(x, ε₀)) (hbdd : ∃ B, ∀ y ∈ ball x ε₀, |φ y| ≤ B) :
    ∃ ε_bar ∈ Ioo (0 : ℝ) ε₀, ∀ ε ∈ Ioo 0 ε_bar, let I := Icc (m ε) (M ε)
      let F₁ := fun c ↦ posCand(d, p, ε, φ, x, c); let F₂ := fun c ↦ negCand(d, p, ε, φ, x, c)
      I.Nonempty ∧ m ε ≤ M ε ∧ rPos(p, ε, M ε) < ε₀ ∧ gammaParam d p * rTow(p, ε, m ε) < ε₀ ∧
      (∀ c ∈ I, let B₁ := ball x rPos(p, ε, c); let B₂ := gball(d, p, x, rTow(p, ε, c))
        B₁ ⊆ ball x ε₀ ∧ B₂ ⊆ ball x ε₀ ∧ (φ '' B₁).Nonempty ∧ BddAbove (φ '' B₁) ∧
        BddBelow (φ '' B₁) ∧ (φ '' B₂).Nonempty ∧ BddAbove (φ '' B₂) ∧ BddBelow (φ '' B₂) ∧
        IntegrableOn φ B₂ volume) ∧ (F₁ '' I).Nonempty ∧ BddBelow (F₁ '' I) ∧
      BddAbove (F₁ '' I) ∧ (F₂ '' I).Nonempty ∧ BddBelow (F₂ '' I) ∧ BddAbove (F₂ '' I) := by
  obtain ⟨B, hB⟩ := hbdd; have hs2 : Tendsto (fun ε ↦ gammaParam d p * rTow(p, ε, m ε))
    (𝓝[>] 0) (𝓝 0) := by simpa using hT.tendsto_step_m.const_mul (gammaParam d p)
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hT.eventually_le.and ((hT.tendsto_step_M.eventually (Iio_mem_nhds hε₀.1)).and
      (hs2.eventually (Iio_mem_nhds hε₀.1)))))
  refine ⟨min δ (ε₀ / 2), ⟨lt_min hδ (half_pos hε₀.1),
    (min_le_right δ (ε₀ / 2)).trans_lt (half_lt_self hε₀.1)⟩, fun ε hε ↦ ?_⟩
  have hεδ : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2.trans_le (min_le_left _ _)
  obtain ⟨hmM, hR₁, hR₂⟩ := hδp hεδ hε.1; have hm := hT.m_pos hε.1; have hne := nonempty_Icc.mpr hmM
  have hbd := bdd_terms hp hε.1 hm hR₁.le hR₂.le hmeas hB
  refine ⟨hne, hmM, hR₁, hR₂, fun c hc ↦ ?_, hne.image _, bddBelow_of_abs hbd.1,
    bddAbove_of_abs hbd.1, hne.image _, bddBelow_of_abs hbd.2, bddAbove_of_abs hbd.2⟩
  obtain ⟨hr1, hs1, hr2, hs2⟩ := radii_sub hp hε.1 hm hR₁.le hR₂.le hc
  have hb1 : ∀ y ∈ ball x rPos(p, ε, c), |φ y| ≤ B := fun y hy ↦ hB y (hs1 hy)
  have hb2 : ∀ y ∈ gball(d, p, x, rTow(p, ε, c)), |φ y| ≤ B := fun y hy ↦ hB y (hs2 hy)
  exact ⟨hs1, hs2, (nonempty_ball.mpr hr1).image _, bddAbove_of_abs hb1, bddBelow_of_abs hb1,
    (nonempty_ball.mpr (mul_pos (gammaParam_pos d hp.le) hr2)).image _, bddAbove_of_abs hb2,
    bddBelow_of_abs hb2, integrableOn_ball_of_bdd (hmeas.mono_set hs2) hb2⟩
/-! ### Section 6: Domain Regularity and Appendix B Viscosity Definitions -/
/-- Uniform exterior ball domain regularity condition `(A_Ω)` (`\eqref{as:regudom}`). -/
def HasUniformExteriorBall {d} (Ω : Set (Euc d)) : Prop := IsOpen Ω ∧ Bornology.IsBounded Ω ∧
  ∃ R > 0, ∀ x₀ ∈ frontier Ω, ∃ z₀ ∉ Ω, closedBall z₀ R ∩ closure Ω = {x₀}
theorem hasUniformExteriorBall_def {d} (Ω : Set (Euc d)) : HasUniformExteriorBall Ω ↔
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      ∃ R > 0, ∀ x₀ ∈ frontier Ω, ∃ z₀ ∉ Ω, closedBall z₀ R ∩ closure Ω = {x₀} := by rfl
/-- Non-vacuity of `(A_Ω)` on Euclidean open balls $B_r(c)$ ($0 < d$, $0 < r$). -/
theorem hasUniformExteriorBall_ball {d : ℕ} (_hd : 0 < d) (c : Euc d) {r : ℝ} (hr : 0 < r) :
    HasUniformExteriorBall (ball c r) := by
  refine ⟨isOpen_ball, isBounded_ball, r, hr, fun x₀ hx₀ ↦ ?_⟩
  rw [frontier, interior_eq_iff_isOpen.mpr isOpen_ball] at hx₀
  have hcl {y} (hy : y ∈ closure (ball c r)) : ‖y - c‖ ≤ r := by
    simpa [dist_eq_norm] using mem_closedBall.mp (closure_ball_subset_closedBall hy)
  have hx₀_eq := le_antisymm (hcl hx₀.1) (by simpa [mem_ball, dist_eq_norm] using hx₀.2)
  refine ⟨x₀ + (x₀ - c), ?_, eq_singleton_iff_unique_mem.mpr ⟨?_, fun y ⟨hy_z, hy_cl⟩ ↦ ?_⟩⟩
  · simp only [mem_ball, dist_eq_norm, not_lt]; rw [show x₀ + (x₀ - c) - c = (2 : ℝ) • (x₀ - c) by
      rw [two_smul]; abel, norm_smul, Real.norm_of_nonneg (by positivity), hx₀_eq]; linarith
  · exact ⟨by rw [mem_closedBall, dist_eq_norm, show x₀ - (x₀ + (x₀ - c)) = -(x₀ - c) by abel,
      norm_neg, hx₀_eq], hx₀.1⟩
  · have hy_z' : ‖x₀ + (x₀ - c) - y‖ ≤ r := by
      simpa [dist_eq_norm, norm_sub_rev] using mem_closedBall.mp hy_z
    have hpar := parallelogram_law_with_norm ℝ (y - c) (x₀ + (x₀ - c) - y)
    rw [show (y - c) + (x₀ + (x₀ - c) - y) = (2 : ℝ) • (x₀ - c) by rw [two_smul]; abel,
      show (y - c) - (x₀ + (x₀ - c) - y) = (2 : ℝ) • (y - x₀) by rw [two_smul]; abel,
      norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), hx₀_eq] at hpar
    exact sub_eq_zero.mp <| norm_eq_zero.mp <| mul_self_eq_zero.mp <| by
      nlinarith [mul_self_le_mul_self (norm_nonneg _) (hcl hy_cl),
        mul_self_le_mul_self (norm_nonneg _) hy_z', mul_self_nonneg ‖y - x₀‖]
/-- Local $B_R(x_0)$ difference-inequality formulation of viscosity subsolutions (L1941). -/
def IsBallPLaplaceSubsolOn {d} (p : ℝ) (Ω : Set (Euc d)) (f u : Euc d → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ R > 0, ∀ φ, ContDiffOn ℝ 2 φ (ball x₀ R) →
    (∀ x ∈ (ball x₀ R \ {x₀}) ∩ Ω, φ x₀ - u x₀ ≤ φ x - u x) →
    (f x₀ = 0 → ∇ φ x₀ ≠ 0) → f x₀ ≤ classicalPLaplacian p φ x₀
/-- Local $B_R(x_0)$ difference-inequality formulation of viscosity supersolutions (L1941). -/
def IsBallPLaplaceSupersolOn {d} (p : ℝ) (Ω : Set (Euc d)) (f u : Euc d → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ R > 0, ∀ φ, ContDiffOn ℝ 2 φ (ball x₀ R) →
    (∀ x ∈ (ball x₀ R \ {x₀}) ∩ Ω, φ x - u x ≤ φ x₀ - u x₀) →
    (f x₀ = 0 → ∇ φ x₀ ≠ 0) → classicalPLaplacian p φ x₀ ≤ f x₀
/-- Local $B_R(x_0)$ difference-inequality formulation of viscosity solutions (L1941). -/
def IsBallPLaplaceSolOn {d} (p : ℝ) (Ω : Set (Euc d)) (f u : Euc d → ℝ) : Prop :=
  IsBallPLaplaceSubsolOn p Ω f u ∧ IsBallPLaplaceSupersolOn p Ω f u
/-- Viscosity subsolution of the Dirichlet $p$-Laplace BVP (L2027). -/
structure IsDirichletPLaplaceSubsol {d} (p : ℝ) (Ω : Set (Euc d)) (f g u : Euc d → ℝ) : Prop where
  /-- Boundedness on $\overline{\Omega}$. -/ bddOn : Bornology.IsBounded (u '' closure Ω)
  /-- USC on $\overline{\Omega}$. -/ uscOn : UpperSemicontinuousOn u (closure Ω)
  /-- Interior subsolution on $\Omega$. -/ subsolOn : IsPLaplaceSubsolOn p Ω f u
  /-- Boundary inequality on $\partial\Omega$. -/ le_on_frontier : ∀ x ∈ frontier Ω, u x ≤ g x
/-- Viscosity supersolution of the Dirichlet $p$-Laplace BVP (L2027). -/
structure IsDirichletPLaplaceSupersol {d} (p : ℝ) (Ω : Set (Euc d)) (f g u : Euc d → ℝ) : Prop where
  /-- Boundedness on $\overline{\Omega}$. -/ bddOn : Bornology.IsBounded (u '' closure Ω)
  /-- LSC on $\overline{\Omega}$. -/ lscOn : LowerSemicontinuousOn u (closure Ω)
  /-- Interior supersolution on $\Omega$. -/ supersolOn : IsPLaplaceSupersolOn p Ω f u
  /-- Boundary inequality on $\partial\Omega$. -/ ge_on_frontier : ∀ x ∈ frontier Ω, g x ≤ u x
/-- Viscosity solution of the Dirichlet $p$-Laplace BVP (L2027). -/
structure IsDirichletPLaplaceSol {d} (p : ℝ) (Ω : Set (Euc d)) (f g u : Euc d → ℝ) : Prop where
  /-- Boundedness on $\overline{\Omega}$. -/ bddOn : Bornology.IsBounded (u '' closure Ω)
  /-- Continuity on $\overline{\Omega}$. -/ continuousOn : ContinuousOn u (closure Ω)
  /-- Interior solution on $\Omega$. -/ solOn : IsPLaplaceSolOn p Ω f u
  /-- Boundary equality on $\partial\Omega$. -/ eq_on_frontier : ∀ x ∈ frontier Ω, u x = g x
/-- Viscosity subsolution of the asymptotic mean value property (`\label{def:asMVPviscosity}`). -/
def IsAMVPSubsolOn {d} (p : ℝ) (A : AvgFam d) (Ω : Set (Euc d)) (f u : Euc d → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ R > 0, ∀ φ, ContDiffOn ℝ ∞ φ (ball x₀ R) →
    (∀ x ∈ (ball x₀ R \ {x₀}) ∩ Ω, φ x₀ - u x₀ ≤ φ x - u x) →
    (f x₀ = 0 → ∇ φ x₀ ≠ 0 ∧ classicalPLaplacian p φ x₀ ≠ 0) → ∃ r : ℝ → ℝ,
      r =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) ∧ ∀ᶠ ε in 𝓝[>] 0,
        ε ^ 2 * signedPower p (f x₀) + r ε ≤ A ε φ f x₀ - φ x₀
/-- Viscosity supersolution of the asymptotic mean value property (`\label{def:asMVPviscosity}`). -/
def IsAMVPSupersolOn {d} (p : ℝ) (A : AvgFam d) (Ω : Set (Euc d)) (f u : Euc d → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ R > 0, ∀ φ, ContDiffOn ℝ ∞ φ (ball x₀ R) →
    (∀ x ∈ (ball x₀ R \ {x₀}) ∩ Ω, φ x - u x ≤ φ x₀ - u x₀) →
    (f x₀ = 0 → ∇ φ x₀ ≠ 0 ∧ classicalPLaplacian p φ x₀ ≠ 0) → ∃ r : ℝ → ℝ,
      r =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) ∧ ∀ᶠ ε in 𝓝[>] 0,
        A ε φ f x₀ - φ x₀ ≤ ε ^ 2 * signedPower p (f x₀) + r ε
/-- Viscosity solution of the asymptotic mean value property (`\label{def:asMVPviscosity}`). -/
def IsAMVPSolOn {d} (p : ℝ) (A : AvgFam d) (Ω : Set (Euc d)) (f u : Euc d → ℝ) : Prop :=
  IsAMVPSubsolOn p A Ω f u ∧ IsAMVPSupersolOn p A Ω f u
section ViscosityAPI
variable {d : ℕ} {p : ℝ} {A : AvgFam d} {Ω : Set (Euc d)} {f g u : Euc d → ℝ}
theorem isBallPLaplaceSolOn_iff : IsBallPLaplaceSolOn p Ω f u ↔
    IsBallPLaplaceSubsolOn p Ω f u ∧ IsBallPLaplaceSupersolOn p Ω f u := by rfl
theorem isAMVPSolOn_iff : IsAMVPSolOn p A Ω f u ↔
    IsAMVPSubsolOn p A Ω f u ∧ IsAMVPSupersolOn p A Ω f u := by rfl
private lemma exists_ball_of_strictTouches {φ : Euc d → ℝ} {x₀ : Euc d}
    (hst : StrictTouchesFromAboveOn Ω u φ x₀) :
    ∃ R > 0, ∀ x ∈ (ball x₀ R \ {x₀}) ∩ Ω, φ x₀ - u x₀ ≤ φ x - u x := by
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (strictTouchesFromAboveOn_iff.mp hst).2.2)
  exact ⟨R, hR, fun x hx ↦ by
    linarith [hball (mem_ball.mp hx.1.1) hx.2 hx.1.2, (strictTouchesFromAboveOn_iff.mp hst).2.1]⟩
private lemma ball_subsol_neg_iff {k : ℕ∞ω} {P : (Euc d → ℝ) → Euc d → Prop}
    (hP : ∀ {φ x₀}, P φ x₀ → P (-φ) x₀) : (∀ x₀ ∈ Ω, ∀ R > 0, ∀ φ, ContDiffOn ℝ k φ (ball x₀ R) →
      (∀ x ∈ (ball x₀ R \ {x₀}) ∩ Ω, φ x₀ - (-u) x₀ ≤ φ x - (-u) x) →
      ((-f) x₀ = 0 → P φ x₀) → (-f) x₀ ≤ classicalPLaplacian p φ x₀) ↔
    ∀ x₀ ∈ Ω, ∀ R > 0, ∀ φ, ContDiffOn ℝ k φ (ball x₀ R) →
      (∀ x ∈ (ball x₀ R \ {x₀}) ∩ Ω, φ x - u x ≤ φ x₀ - u x₀) →
      (f x₀ = 0 → P φ x₀) → classicalPLaplacian p φ x₀ ≤ f x₀ := by
  constructor <;> intro h x₀ hx₀ R hR φ hφ hd hg <;> (
    have hs := h x₀ hx₀ R hR (-φ) hφ.neg
      (fun x hx ↦ by simp only [Pi.neg_apply] at hd ⊢; linarith [hd x hx])
      fun hf0 ↦ hP (hg (by simp at hf0 ⊢; linarith))
    rw [classicalPLaplacian_neg] at hs; simp only [Pi.neg_apply] at hs ⊢; linarith)
theorem isBallPLaplaceSubsolOn_iff_isPLaplaceSubsolOn :
    IsBallPLaplaceSubsolOn p Ω f u ↔ IsPLaplaceSubsolOn p Ω f u := by
  refine ⟨fun h ↦ isPLaplaceSubsolOn_iff_smooth.mpr fun x₀ hx₀ φ hφ hst hg ↦ ?_,
    fun hu x₀ hx₀ R hR φ hφ hdiff hg ↦ ?_⟩
  · obtain ⟨R, hR, hb⟩ := exists_ball_of_strictTouches hst
    exact h x₀ hx₀ R hR φ (hφ.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffOn hb hg
  · set ψ : Euc d → ℝ := fun x ↦ φ x + (u x₀ - φ x₀)
    have ht : TouchesFromAboveOn Ω u ψ x₀ := touchesFromAboveOn_iff.mpr ⟨hx₀, by simp [ψ],
      eventually_nhdsWithin_iff.mpr (eventually_of_mem (ball_mem_nhds x₀ hR) fun x hxb hxΩ ↦ by
        rcases eq_or_ne x x₀ with rfl | hne; · simp [ψ]
        linarith [hdiff x ⟨⟨hxb, hne⟩, hxΩ⟩])⟩
    simpa only [ψ, classicalPLaplacian_add_const] using isPLaplaceSubsolOn_iff.mp hu
      x₀ hx₀ ψ ((hφ.contDiffAt (ball_mem_nhds x₀ hR)).add contDiffAt_const) ht
      fun hf0 ↦ by rw [congrFun (gradient_add_const_eq φ _) x₀]; exact hg hf0
theorem isBallPLaplaceSupersolOn_iff_isPLaplaceSupersolOn :
    IsBallPLaplaceSupersolOn p Ω f u ↔ IsPLaplaceSupersolOn p Ω f u := by
  rw [isPLaplaceSupersolOn_iff_subsol_neg, ← isBallPLaplaceSubsolOn_iff_isPLaplaceSubsolOn]
  exact (ball_subsol_neg_iff fun h ↦ by simpa [TauCeti.gradient_neg] using h).symm
theorem isBallPLaplaceSolOn_iff_isPLaplaceSolOn :
    IsBallPLaplaceSolOn p Ω f u ↔ IsPLaplaceSolOn p Ω f u := by
  rw [IsBallPLaplaceSolOn, isPLaplaceSolOn_iff, isBallPLaplaceSubsolOn_iff_isPLaplaceSubsolOn,
    isBallPLaplaceSupersolOn_iff_isPLaplaceSupersolOn]
/-- **Appendix B Remarks B.1–B.4 bridge (subsolutions)**. -/
theorem isPLaplaceSubsolOn_iff_ball_smooth_ne_zero (hd : 0 < d) (hp : 2 < p) :
    IsPLaplaceSubsolOn p Ω f u ↔ ∀ x₀ ∈ Ω, ∀ R > 0, ∀ φ, ContDiffOn ℝ ∞ φ (ball x₀ R) →
      (∀ x ∈ (ball x₀ R \ {x₀}) ∩ Ω, φ x₀ - u x₀ ≤ φ x - u x) →
      (f x₀ = 0 → ∇ φ x₀ ≠ 0 ∧ classicalPLaplacian p φ x₀ ≠ 0) →
      f x₀ ≤ classicalPLaplacian p φ x₀ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd; have : Nontrivial (Euc d) := inferInstance
  refine ⟨fun hu x₀ hx₀ R hR φ hφ hdiff hg ↦ isBallPLaplaceSubsolOn_iff_isPLaplaceSubsolOn.mpr hu
    x₀ hx₀ R hR φ (hφ.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)) hdiff fun hf0 ↦ (hg hf0).1, fun h ↦ ?_⟩
  rw [isPLaplaceSubsolOn_iff_smooth_ne_zero hp]; intro x₀ hx₀ φ hφ hst hg hnz
  obtain ⟨R, hR, hb⟩ := exists_ball_of_strictTouches hst
  exact h x₀ hx₀ R hR φ hφ.contDiffOn hb fun hf0 ↦ ⟨hg hf0, hnz (hg hf0)⟩
/-- **Appendix B Remarks B.1–B.4 bridge (supersolutions)**. -/
theorem isPLaplaceSupersolOn_iff_ball_smooth_ne_zero (hd : 0 < d) (hp : 2 < p) :
    IsPLaplaceSupersolOn p Ω f u ↔ ∀ x₀ ∈ Ω, ∀ R > 0, ∀ φ, ContDiffOn ℝ ∞ φ (ball x₀ R) →
      (∀ x ∈ (ball x₀ R \ {x₀}) ∩ Ω, φ x - u x ≤ φ x₀ - u x₀) →
      (f x₀ = 0 → ∇ φ x₀ ≠ 0 ∧ classicalPLaplacian p φ x₀ ≠ 0) →
      classicalPLaplacian p φ x₀ ≤ f x₀ := by
  rw [isPLaplaceSupersolOn_iff_subsol_neg, isPLaplaceSubsolOn_iff_ball_smooth_ne_zero hd hp]
  exact ball_subsol_neg_iff fun ⟨h1, h2⟩ ↦
    ⟨by simpa [TauCeti.gradient_neg] using h1, by simpa [classicalPLaplacian_neg] using h2⟩
theorem isDirichletPLaplaceSol_iff : IsDirichletPLaplaceSol p Ω f g u ↔
    IsDirichletPLaplaceSubsol p Ω f g u ∧ IsDirichletPLaplaceSupersol p Ω f g u :=
  ⟨fun ⟨hb, hc, hs, hf⟩ ↦ ⟨⟨hb, hc.upperSemicontinuousOn, hs.subsol, fun x hx ↦ (hf x hx).le⟩,
      ⟨hb, hc.lowerSemicontinuousOn, hs.supersol, fun x hx ↦ (hf x hx).ge⟩⟩,
    fun ⟨⟨hb, hu, hs1, hle⟩, ⟨_, hl, hs2, hge⟩⟩ ↦
      ⟨hb, continuousOn_iff_lower_upperSemicontinuousOn.mpr ⟨hl, hu⟩,
        isPLaplaceSolOn_iff.mpr ⟨hs1, hs2⟩, fun x hx ↦ le_antisymm (hle x hx) (hge x hx)⟩⟩
theorem exists_isLittleO_le_iff_forall_pos_eventually (L : ℝ) (g : ℝ → ℝ) :
    (∃ r : ℝ → ℝ, r =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧ ∀ᶠ ε in 𝓝[>] 0, ε ^ 2 * L + r ε ≤ g ε) ↔
      ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 * (L - δ) ≤ g ε := by
  refine ⟨fun ⟨r, hr, hle⟩ δ hδ ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [hr.bound hδ, hle] with ε hrb hge
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ε)] at hrb; nlinarith [abs_le.mp hrb]
  · refine ⟨fun ε ↦ min 0 (g ε - ε ^ 2 * L), isLittleO_iff.mpr fun δ hδ ↦ ?_,
      Eventually.of_forall fun ε ↦ by linarith [min_le_right 0 (g ε - ε ^ 2 * L)]⟩
    filter_upwards [h δ hδ] with ε hε; have h0 := sq_nonneg ε
    have hlo : -δ * ε ^ 2 ≤ min 0 (g ε - ε ^ 2 * L) := le_min (by nlinarith) (by linarith)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg h0, abs_of_nonpos (min_le_left _ _)]; linarith
theorem exists_le_isLittleO_iff_forall_pos_eventually (L : ℝ) (g : ℝ → ℝ) :
    (∃ r : ℝ → ℝ, r =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧ ∀ᶠ ε in 𝓝[>] 0, g ε ≤ ε ^ 2 * L + r ε) ↔
      ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ≤ ε ^ 2 * (L + δ) := by
  refine Iff.trans ?_ ((exists_isLittleO_le_iff_forall_pos_eventually (-L) (-g)).trans ?_)
  · exact ⟨fun ⟨r, hr, hle⟩ ↦ ⟨-r, hr.neg_left, hle.mono fun _ h ↦ by simp at h ⊢; linarith⟩,
      fun ⟨r, hr, hle⟩ ↦ ⟨-r, hr.neg_left, hle.mono fun _ h ↦ by simp at h ⊢; linarith⟩⟩
  · exact forall₂_congr fun _ _ ↦ eventually_congr (Eventually.of_forall fun _ ↦ by
      simp only [Pi.neg_apply]; constructor <;> intro h <;> linarith)
theorem isAMVPSubsolOn_iff_forall_pos_eventually : IsAMVPSubsolOn p A Ω f u ↔
    ∀ x₀ ∈ Ω, ∀ R > 0, ∀ φ, ContDiffOn ℝ ∞ φ (ball x₀ R) →
      (∀ x ∈ (ball x₀ R \ {x₀}) ∩ Ω, φ x₀ - u x₀ ≤ φ x - u x) →
      (f x₀ = 0 → ∇ φ x₀ ≠ 0 ∧ classicalPLaplacian p φ x₀ ≠ 0) →
      ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 * (signedPower p (f x₀) - δ) ≤ A ε φ f x₀ - φ x₀ := by
  simp only [IsAMVPSubsolOn, exists_isLittleO_le_iff_forall_pos_eventually]
theorem isAMVPSupersolOn_iff_forall_pos_eventually : IsAMVPSupersolOn p A Ω f u ↔
    ∀ x₀ ∈ Ω, ∀ R > 0, ∀ φ, ContDiffOn ℝ ∞ φ (ball x₀ R) →
      (∀ x ∈ (ball x₀ R \ {x₀}) ∩ Ω, φ x - u x ≤ φ x₀ - u x₀) →
      (f x₀ = 0 → ∇ φ x₀ ≠ 0 ∧ classicalPLaplacian p φ x₀ ≠ 0) →
      ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), A ε φ f x₀ - φ x₀ ≤ ε ^ 2 * (signedPower p (f x₀) + δ) := by
  simp only [IsAMVPSupersolOn, exists_le_isLittleO_iff_forall_pos_eventually]
end ViscosityAPI
end Papers.arxiv_2412_19410
