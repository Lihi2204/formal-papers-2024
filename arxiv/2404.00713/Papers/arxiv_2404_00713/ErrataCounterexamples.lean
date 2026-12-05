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

public import Papers.arxiv_2404_00713.Basic

import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Explicit Counterexamples to Source Discrepancies

This module formalizes explicit, self-contained counterexamples under standard Lean axioms
on `EuclideanSpace ℝ (Fin 2)` (plus a `Fin 3` companion for `\label{example:Haar}`) refuting
unqualified claims in *Computing Proximity Operators of Scale and Signed Permutation Invariant
Functions* (`arXiv:2404.00713v1`). Every witness satisfies all standing assumptions of the paper,
including properness, lower semicontinuity ($\Gamma(\mathbb{R}^n)$), the relevant invariance
hypotheses, and nonempty compact proximity sets.

## Main declarations

- **Erratum 1 (orthant inclusion & WRD at zero coordinates)**:
  `Papers.arxiv_2404_00713.negL1EReal`,
  `Papers.arxiv_2404_00713.erratum_prox_orthant_negL1`,
  `Papers.arxiv_2404_00713.negH1Sqrt2EReal`,
  `Papers.arxiv_2404_00713.erratum_prox_orthant_negH1Sqrt2`.
- **Erratum 2 ($\ell_0$ $\vw$-step branch 4)**:
  `Papers.arxiv_2404_00713.erratum_example_haar_fin2`,
  `Papers.arxiv_2404_00713.erratum_example_haar_fin3`.
- **Erratum 3 ($h_2$ boundary last-coordinate vanishing)**:
  `Papers.arxiv_2404_00713.erratum_h2_last_coord_zero`.
- **Erratum 4 ($h_1$ zero-tail vanishing without $x \ne 0$)**:
  `Papers.arxiv_2404_00713.erratum_h1_zero_tail`.

## Source correspondence and errata

- `\label{lemma:prox}` (lines 407–409) and `\label{thm:main}` (lines 437–456) of
  `MP_Main.tex`: refuted when `x` has a zero coordinate by
  `erratum_prox_orthant_negL1` (signed permutation invariant `negL1EReal`) and
  `erratum_prox_orthant_negH1Sqrt2` (scale and signed permutation invariant `negH1Sqrt2EReal`).
- `\label{example:Haar}` (lines 529–530): literal `[p]` and `|S| \ge 1` in branch 4 omit global
  minimizers of `wrdG (l0EReal n) ρ x` on `unitSpherePlus n`, witnessed by
  `erratum_example_haar_fin2` and `erratum_example_haar_fin3`.
- Section 3.2 unnumbered theorem (lines 814–816): omitting `x ≠ α e` and strict inequality
  falsifies `(wStar)_n = 0`, witnessed at `x = ![1, 1]`, `ρ = 2` by `erratum_h2_last_coord_zero`.
- `\label{thm:h1:n>2-xn=0}` (lines 1433–1440): omitting `x ≠ 0` falsifies zero-tail vanishing,
  witnessed at `x = 0` by `erratum_h1_zero_tail`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2404_00713

/-! ### 1. Erratum 1: Orthant inclusion (`lemma:prox`) and WRD (`thm:main`) -/

section ErratumOne

/-- Negated $\ell_1$ norm $u \mapsto -\|u\|_1$ on $\mathbb{R}^2$. -/
noncomputable def negL1EReal (u : EuclideanSpace ℝ (Fin 2)) : EReal :=
  -(EuclideanSpace.l1Norm u : EReal)

/-- Defining formula for `negL1EReal`. -/
lemma negL1EReal_def (u : EuclideanSpace ℝ (Fin 2)) :
    negL1EReal u = -(EuclideanSpace.l1Norm u : EReal) := rfl

theorem isSignedPermInvariant_negL1EReal : IsSignedPermInvariant negL1EReal := by
  intro p u
  simp [negL1EReal_def, l1Norm_signedPermAct]

theorem lowerSemicontinuous_negL1EReal : LowerSemicontinuous negL1EReal := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ -EuclideanSpace.l1Norm u) :=
    EuclideanSpace.continuous_l1Norm.neg
  have hcontE : Continuous negL1EReal := by
    have heq : negL1EReal = fun u : EuclideanSpace ℝ (Fin 2) ↦
        ((-EuclideanSpace.l1Norm u : ℝ) : EReal) := by
      ext u; simp [negL1EReal_def, EReal.coe_neg]
    rw [heq]
    exact continuous_coe_real_ereal.comp hcont
  exact hcontE.lowerSemicontinuous

theorem isProperLsc_negL1EReal : IsProperLsc negL1EReal :=
  ⟨fun u ↦ by simp [negL1EReal_def, ← EReal.coe_neg],
   ⟨0, by simp [negL1EReal_def]⟩,
   lowerSemicontinuous_negL1EReal⟩

private lemma negL1EReal_obj_eval (v : EuclideanSpace ℝ (Fin 2)) :
    ((1 / (2 * (1 : ℝ)) * ‖v - WithLp.toLp 2 ![1, 0]‖ ^ 2 : ℝ) : EReal) + negL1EReal v =
      (((1 / 2 * (v 0 - 1) ^ 2 - |v 0|) + (1 / 2 * (v 1) ^ 2 - |v 1|) : ℝ) : EReal) := by
  rw [negL1EReal_def, ← EReal.coe_neg, ← EReal.coe_add]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.l1Norm_def,
    Fin.sum_univ_two]
  change 1 / (2 * 1) * ((v 0 - 1) ^ 2 + (v 1 - 0) ^ 2) + -(|v 0| + |v 1|) = _
  ring

private lemma negL1_coord0_ge (t : ℝ) :
    -3 / 2 ≤ 1 / 2 * (t - 1) ^ 2 - |t| ∧
      (1 / 2 * (t - 1) ^ 2 - |t| = -3 / 2 ↔ t = 2) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have hid : 1 / 2 * (t - 1) ^ 2 - t = 1 / 2 * (t - 2) ^ 2 - 3 / 2 := by ring
    rw [hid]
    refine ⟨by nlinarith [sq_nonneg (t - 2)], ⟨fun h ↦ ?_, fun h ↦ by subst h; norm_num⟩⟩
    have hsq : (t - 2) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rw [abs_of_neg ht]
    have hid : 1 / 2 * (t - 1) ^ 2 - -t = 1 / 2 * t ^ 2 + 1 / 2 := by ring
    rw [hid]
    refine ⟨by nlinarith [sq_nonneg t], ⟨fun h ↦ by nlinarith [sq_nonneg t], fun h ↦ by linarith⟩⟩

private lemma negL1_coord1_ge (t : ℝ) :
    -1 / 2 ≤ 1 / 2 * t ^ 2 - |t| ∧
      (1 / 2 * t ^ 2 - |t| = -1 / 2 ↔ t = 1 ∨ t = -1) := by
  have hid : 1 / 2 * t ^ 2 - |t| = 1 / 2 * (|t| - 1) ^ 2 - 1 / 2 := by
    rw [← sq_abs t]; ring
  rw [hid]
  refine ⟨by nlinarith [sq_nonneg (|t| - 1)], ⟨fun h ↦ ?_, ?_⟩⟩
  · have hsq : (|t| - 1) ^ 2 = 0 := by linarith
    have habs : |t| = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact abs_eq zero_le_one |>.mp habs
  · rintro (rfl | rfl) <;> norm_num

theorem proxOp_negL1EReal_eq :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    proxOp negL1EReal 1 x = {WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![2, -1]} := by
  intro x
  let uPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let uNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
  have huPos_val :
      ((1 / (2 * (1 : ℝ)) * ‖uPos - x‖ ^ 2 : ℝ) : EReal) + negL1EReal uPos =
        ((-2 : ℝ) : EReal) := by
    rw [negL1EReal_obj_eval]
    change (((1 / 2 * ((2 : ℝ) - 1) ^ 2 - |(2 : ℝ)|) +
      (1 / 2 * (1 : ℝ) ^ 2 - |(1 : ℝ)|) : ℝ) : EReal) = _
    congr 1; norm_num
  have huNeg_val :
      ((1 / (2 * (1 : ℝ)) * ‖uNeg - x‖ ^ 2 : ℝ) : EReal) + negL1EReal uNeg =
        ((-2 : ℝ) : EReal) := by
    rw [negL1EReal_obj_eval]
    change (((1 / 2 * ((2 : ℝ) - 1) ^ 2 - |(2 : ℝ)|) +
      (1 / 2 * (-1 : ℝ) ^ 2 - |(-1 : ℝ)|) : ℝ) : EReal) = _
    congr 1; norm_num
  have hge : ∀ v : EuclideanSpace ℝ (Fin 2),
      ((-2 : ℝ) : EReal) ≤
        ((1 / (2 * (1 : ℝ)) * ‖v - x‖ ^ 2 : ℝ) : EReal) + negL1EReal v := by
    intro v
    rw [negL1EReal_obj_eval, EReal.coe_le_coe_iff]
    linarith [(negL1_coord0_ge (v 0)).1, (negL1_coord1_ge (v 1)).1]
  ext u
  rw [mem_proxOp_iff one_pos, isMinOn_univ_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hmin
    have hle : ((1 / (2 * (1 : ℝ)) * ‖u - x‖ ^ 2 : ℝ) : EReal) + negL1EReal u ≤
        ((-2 : ℝ) : EReal) := huPos_val ▸ hmin uPos
    have heq : ((1 / (2 * (1 : ℝ)) * ‖u - x‖ ^ 2 : ℝ) : EReal) + negL1EReal u =
        ((-2 : ℝ) : EReal) := le_antisymm hle (hge u)
    rw [negL1EReal_obj_eval, EReal.coe_eq_coe_iff] at heq
    have h0_ge := (negL1_coord0_ge (u 0)).1
    have h1_ge := (negL1_coord1_ge (u 1)).1
    have h0_eq : u 0 = 2 := (negL1_coord0_ge (u 0)).2.mp (by linarith)
    have h1_eq : u 1 = 1 ∨ u 1 = -1 := (negL1_coord1_ge (u 1)).2.mp (by linarith)
    rcases h1_eq with h1 | h1
    · left; ext i; fin_cases i <;> simp [h0_eq, h1]
    · right; ext i; fin_cases i <;> simp [h0_eq, h1]
  · rintro (rfl | rfl) v
    · exact huPos_val ▸ hge v
    · exact huNeg_val ▸ hge v

theorem nonempty_proxOp_negL1EReal :
    (proxOp negL1EReal 1 (WithLp.toLp 2 ![1, 0])).Nonempty := by
  rw [proxOp_negL1EReal_eq]
  exact ⟨WithLp.toLp 2 ![2, 1], by simp⟩

theorem isCompact_proxOp_negL1EReal :
    IsCompact (proxOp negL1EReal 1 (WithLp.toLp 2 ![1, 0])) := by
  rw [proxOp_negL1EReal_eq]
  exact (Set.toFinite _).isCompact

/-- Counterexample witnessing that orthant inclusion fails for signed permutation invariant
`negL1EReal` in $\Gamma(\mathbb{R}^2)$ when $x = (1, 0)$ has a zero entry. -/
theorem erratum_prox_orthant_negL1 :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
    x ∈ monotoneCone 2 ∧
    IsSignedPermInvariant negL1EReal ∧
    IsProperLsc negL1EReal ∧
    (proxOp negL1EReal 1 x).Nonempty ∧
    IsCompact (proxOp negL1EReal 1 x) ∧
    u ∈ proxOp negL1EReal 1 x ∧
    u 1 < 0 ∧
    ¬ (proxOp negL1EReal 1 x ⊆ nonnegOrthant 2) := by
  intro x u
  have hx : x ∈ monotoneCone 2 := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [x]
    · fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hu : u ∈ proxOp negL1EReal 1 x := by
    rw [proxOp_negL1EReal_eq]
    simp [u]
  have hu1 : u 1 < 0 := by simp [u]
  have hnsub : ¬ (proxOp negL1EReal 1 x ⊆ nonnegOrthant 2) := fun hsub ↦
    not_le_of_gt hu1 (hsub hu 1)
  exact ⟨hx, isSignedPermInvariant_negL1EReal, isProperLsc_negL1EReal,
    nonempty_proxOp_negL1EReal, isCompact_proxOp_negL1EReal, hu, hu1, hnsub⟩

/-- Scale and signed permutation invariant function on $\mathbb{R}^2$ equal to $-\sqrt{2}$ at $0$
and $-h_1(u)$ away from $0$. -/
noncomputable def negH1Sqrt2EReal (u : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if u = 0 then (-Real.sqrt 2 : EReal) else -(h1Fun u : EReal)

/-- Defining formula for `negH1Sqrt2EReal`. -/
lemma negH1Sqrt2EReal_def (u : EuclideanSpace ℝ (Fin 2)) :
    negH1Sqrt2EReal u = if u = 0 then (-Real.sqrt 2 : EReal) else -(h1Fun u : EReal) := rfl

private lemma negH1Sqrt2EReal_ne_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    negH1Sqrt2EReal u = ((-(hpFun 1 u) : ℝ) : EReal) := by
  rw [negH1Sqrt2EReal_def, ite_eq_right hu, ← EReal.coe_neg]

theorem isScaleInvariant_negH1Sqrt2EReal : IsScaleInvariant negH1Sqrt2EReal := by
  intro α hα u
  by_cases hu : u = 0
  · simp [negH1Sqrt2EReal_def, hu]
  · have hαu : α • u ≠ 0 := smul_ne_zero hα.ne' hu
    rw [negH1Sqrt2EReal_ne_zero hαu, negH1Sqrt2EReal_ne_zero hu, hpFun_smul hα 1 u]

theorem isSignedPermInvariant_negH1Sqrt2EReal : IsSignedPermInvariant negH1Sqrt2EReal := by
  intro p u
  by_cases hu : u = 0
  · simp [negH1Sqrt2EReal_def, hu]
  · have hpu : signedPermAct p u ≠ 0 := fun h0 ↦
      hu (signedPermAct_injective p (h0.trans (signedPermAct_zero p).symm))
    rw [negH1Sqrt2EReal_ne_zero hpu, negH1Sqrt2EReal_ne_zero hu, hpFun_signedPermAct 1 p u]

private lemma negH1Sqrt2EReal_ge (u : EuclideanSpace ℝ (Fin 2)) :
    ((-Real.sqrt 2 : ℝ) : EReal) ≤ negH1Sqrt2EReal u := by
  by_cases hu : u = 0
  · simp [negH1Sqrt2EReal_def, hu, EReal.coe_neg]
  · rw [negH1Sqrt2EReal_ne_zero hu, EReal.coe_le_coe_iff]
    have hbd : hpFun 1 u ≤ Real.sqrt 2 := by
      simpa using hpFun_le_sqrt_pow 1 u
    linarith

theorem lowerSemicontinuous_negH1Sqrt2EReal : LowerSemicontinuous negH1Sqrt2EReal := by
  intro x y hy
  induction y with
  | bot =>
    refine Filter.Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.mpr ?_
    rw [negH1Sqrt2EReal_def]; split_ifs <;> simp [← EReal.coe_neg, EReal.coe_ne_bot]
  | top => exact False.elim (not_top_lt hy)
  | coe r =>
    by_cases hx0 : x = 0
    · have hry : r < -Real.sqrt 2 := by
        change (r : EReal) < negH1Sqrt2EReal x at hy
        rwa [hx0, negH1Sqrt2EReal_def, ite_eq_left rfl, ← EReal.coe_neg,
          EReal.coe_lt_coe_iff] at hy
      refine Filter.Eventually.of_forall fun z ↦ ?_
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hry) (negH1Sqrt2EReal_ge z)
    · have hry : r < -hpFun 1 x := by
        change (r : EReal) < negH1Sqrt2EReal x at hy
        rwa [negH1Sqrt2EReal_ne_zero hx0, EReal.coe_lt_coe_iff] at hy
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -(EuclideanSpace.l1Norm z / ‖z‖)
      have hg_cont : ContinuousAt g x := by
        have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        have hl1 : Continuous (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin 2) → ℝ) :=
          EuclideanSpace.continuous_l1Norm
        fun_prop (disch := exact hnorm)
      have hev_ne : ∀ᶠ z in nhds x, z ≠ 0 := isOpen_ne.mem_nhds hx0
      have hev_lt : ∀ᶠ z in nhds x, r < g z := by
        have hgx : r < g x := by
          simpa [g, hpFun_ne_zero 1 hx0] using hry
        exact hg_cont.eventually (Ioi_mem_nhds hgx)
      filter_upwards [hev_ne, hev_lt] with z hz0 hgz
      change (r : EReal) < negH1Sqrt2EReal z
      rw [negH1Sqrt2EReal_ne_zero hz0, EReal.coe_lt_coe_iff, hpFun_ne_zero 1 hz0, pow_one]
      exact hgz

theorem isProperLsc_negH1Sqrt2EReal : IsProperLsc negH1Sqrt2EReal := by
  refine ⟨fun u ↦ ?_, ⟨0, ?_⟩, lowerSemicontinuous_negH1Sqrt2EReal⟩
  · by_cases hu : u = 0
    · simp [negH1Sqrt2EReal_def, hu, ← EReal.coe_neg, EReal.coe_ne_bot]
    · simp [negH1Sqrt2EReal_def, hu, ← EReal.coe_neg, EReal.coe_ne_bot]
  · simp [negH1Sqrt2EReal_def, ← EReal.coe_neg, EReal.coe_ne_top]

theorem nonempty_proxOp_negH1Sqrt2EReal {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2)) : (proxOp negH1Sqrt2EReal lam x).Nonempty :=
  PaperLib.Optimization.nonempty_moreauYosidaResolvent_of_bddBelow (Real.toNNReal_pos.mpr hlam)
    isProperLsc_negH1Sqrt2EReal.1 isProperLsc_negH1Sqrt2EReal.2.1
    lowerSemicontinuous_negH1Sqrt2EReal ⟨-Real.sqrt 2, negH1Sqrt2EReal_ge⟩ x

theorem isCompact_proxOp_negH1Sqrt2EReal {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2)) : IsCompact (proxOp negH1Sqrt2EReal lam x) := by
  let φ : EuclideanSpace ℝ (Fin 2) → EReal := fun v ↦
    ((1 / (2 * lam) * ‖v - x‖ ^ 2 : ℝ) : EReal) + negH1Sqrt2EReal v
  have hφ_lsc : LowerSemicontinuous φ := by
    have hq : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ 1 / (2 * lam) * ‖v - x‖ ^ 2) := by
      fun_prop
    intro z y hy
    induction y with
    | bot =>
      exact Filter.Eventually.of_forall fun _ ↦
        bot_lt_iff_ne_bot.mpr (EReal.add_ne_bot_iff.mpr
          ⟨EReal.coe_ne_bot _, isProperLsc_negH1Sqrt2EReal.1 _⟩)
    | top => exact False.elim (not_top_lt hy)
    | coe r =>
      have hfz : ((r - 1 / (2 * lam) * ‖z - x‖ ^ 2 : ℝ) : EReal) < negH1Sqrt2EReal z := by
        have hbot : negH1Sqrt2EReal z ≠ ⊥ := isProperLsc_negH1Sqrt2EReal.1 z
        have htop : negH1Sqrt2EReal z ≠ ⊤ := by
          rw [negH1Sqrt2EReal_def]; split_ifs <;> simp [← EReal.coe_neg, EReal.coe_ne_top]
        change (r : EReal) < ((1 / (2 * lam) * ‖z - x‖ ^ 2 : ℝ) : EReal) + negH1Sqrt2EReal z at hy
        rw [← EReal.coe_toReal htop hbot] at hy ⊢
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
        rw [EReal.coe_lt_coe_iff]
        linarith
      obtain ⟨t, ht1, ht2⟩ := exists_between hfz
      have ht_real : ∃ s : ℝ, t = (s : EReal) := by
        induction t with
        | bot => exact False.elim (not_lt_bot ht1)
        | top => exact False.elim (not_top_lt ht2)
        | coe s => exact ⟨s, rfl⟩
      rcases ht_real with ⟨s, rfl⟩
      have hrs : r - 1 / (2 * lam) * ‖z - x‖ ^ 2 < s := EReal.coe_lt_coe_iff.1 ht1
      have hq_ev : ∀ᶠ w in nhds z, r - s < 1 / (2 * lam) * ‖w - x‖ ^ 2 :=
        (hq.continuousAt (x := z)).eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [lowerSemicontinuous_negH1Sqrt2EReal z (s : EReal) ht2, hq_ev] with w hfw hqw
      calc (r : EReal) = (((r - s) + s : ℝ) : EReal) := by congr 1; ring
        _ = ((r - s : ℝ) : EReal) + (s : EReal) := EReal.coe_add _ _
        _ ≤ ((1 / (2 * lam) * ‖w - x‖ ^ 2 : ℝ) : EReal) + (s : EReal) :=
          add_le_add (EReal.coe_le_coe_iff.2 hqw.le) le_rfl
        _ < φ w := EReal.add_lt_add_left_coe hfw _
  have hEq : proxOp negH1Sqrt2EReal lam x = ⋂ v : EuclideanSpace ℝ (Fin 2), {u | φ u ≤ φ v} := by
    ext u
    rw [mem_proxOp_iff hlam, isMinOn_univ_iff, Set.mem_iInter]
    rfl
  have hClosed : IsClosed (proxOp negH1Sqrt2EReal lam x) := by
    rw [hEq]
    exact isClosed_iInter fun v ↦ hφ_lsc.isClosed_preimage (φ v)
  have hSub : proxOp negH1Sqrt2EReal lam x ⊆ Metric.closedBall x ‖x‖ := by
    intro u hu
    rw [mem_proxOp_iff hlam, isMinOn_univ_iff] at hu
    have h0 := hu 0
    have hfu_ge := negH1Sqrt2EReal_ge u
    have hf0 : negH1Sqrt2EReal 0 = ((-Real.sqrt 2 : ℝ) : EReal) := by
      simp [negH1Sqrt2EReal_def, ← EReal.coe_neg]
    have h1 : ((1 / (2 * lam) * ‖u - x‖ ^ 2 + (-Real.sqrt 2) : ℝ) : EReal) ≤ φ u := by
      rw [EReal.coe_add]
      exact add_le_add le_rfl hfu_ge
    have h2 : φ 0 = ((1 / (2 * lam) * ‖x‖ ^ 2 + (-Real.sqrt 2) : ℝ) : EReal) := by
      simp [φ, hf0, EReal.coe_add]
    have hle := (h1.trans h0).trans_eq h2
    rw [EReal.coe_le_coe_iff] at hle
    have hc : 0 < 1 / (2 * lam) := by positivity
    have hsq : ‖u - x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
    have hnorm : ‖u - x‖ ≤ ‖x‖ := by
      nlinarith [norm_nonneg (u - x), norm_nonneg x]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
  exact (isCompact_closedBall x ‖x‖).of_isClosed_subset hClosed hSub

private lemma wrdF_negH1Sqrt2_test_lt :
    wrdF negH1Sqrt2EReal 1 (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 1 / 2]) <
      ((-1 : ℝ) : EReal) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h1 : v₀ 0 = 0 := by rw [h0]; rfl
    simp [v₀] at h1
  have hnorm_diff : ‖v₀ - x‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (v₀ 0 - x 0) ^ 2 + (v₀ 1 - x 1) ^ 2 = 1 / 4
    simp [v₀, x]; norm_num
  have hnorm_v₀ : ‖v₀‖ = Real.sqrt 5 / 2 := by
    have hsq : ‖v₀‖ ^ 2 = (Real.sqrt 5 / 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, div_pow, Real.sq_sqrt (by norm_num)]
      change (v₀ 0) ^ 2 + (v₀ 1) ^ 2 = 5 / 2 ^ 2
      simp [v₀]; norm_num
    have hpos : 0 ≤ Real.sqrt 5 / 2 := by positivity
    exact (sq_eq_sq₀ (norm_nonneg v₀) hpos).mp hsq
  have hl1_v₀ : EuclideanSpace.l1Norm v₀ = 3 / 2 := by
    rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_two]
    change |v₀ 0| + |v₀ 1| = 3 / 2
    simp [v₀]; norm_num
  have hf_v₀ : negH1Sqrt2EReal v₀ = ((-(3 / Real.sqrt 5) : ℝ) : EReal) := by
    rw [negH1Sqrt2EReal_ne_zero hv₀_ne, hpFun_ne_zero 1 hv₀_ne, pow_one, hl1_v₀, hnorm_v₀]
    congr 2; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']
  rw [wrdF_def, hnorm_diff, hf_v₀, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_lt : 3 * Real.sqrt 5 < 8 := by
    have hsq : (3 * Real.sqrt 5) ^ 2 < 8 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have hdiv : (9 : ℝ) / 8 < 3 / Real.sqrt 5 := by
    rw [lt_div_iff₀ hsqrt5_pos]
    linarith
  linarith

private lemma wrdF_negH1Sqrt2_ge_of_snd_eq_zero {v : EuclideanSpace ℝ (Fin 2)} (hv1 : v 1 = 0) :
    ((-1 : ℝ) : EReal) ≤ wrdF negH1Sqrt2EReal 1 (WithLp.toLp 2 ![1, 0]) v := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  change ((-1 : ℝ) : EReal) ≤ wrdF negH1Sqrt2EReal 1 x v
  by_cases hv0 : v = 0
  · subst hv0
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - x‖ ^ 2 = 1 := by
      rw [zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change (x 0) ^ 2 + (x 1) ^ 2 = 1
      simp [x]
    have hf0 : negH1Sqrt2EReal 0 = ((-Real.sqrt 2 : ℝ) : EReal) := by
      simp [negH1Sqrt2EReal_def, ← EReal.coe_neg]
    rw [wrdF_def, hnorm, hf0, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      have hsq : (Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  · have hv0_ne : v 0 ≠ 0 := fun h0 ↦ hv0 (by
      ext i; fin_cases i
      · exact h0
      · exact hv1)
    have hnorm_v : ‖v‖ = |v 0| := by
      have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change (v 0) ^ 2 + (v 1) ^ 2 = |v 0| ^ 2
        rw [hv1, zero_pow two_ne_zero, add_zero, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg v) (abs_nonneg _)).mp hsq
    have hl1_v : EuclideanSpace.l1Norm v = |v 0| := by
      rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_two]
      change |v 0| + |v 1| = |v 0|
      rw [hv1, abs_zero, add_zero]
    have hf_v : negH1Sqrt2EReal v = ((-1 : ℝ) : EReal) := by
      rw [negH1Sqrt2EReal_ne_zero hv0, hpFun_ne_zero 1 hv0, pow_one, hl1_v, hnorm_v,
        div_self (abs_pos.mpr hv0_ne).ne']
    rw [wrdF_def, hf_v, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hquad : 0 ≤ 1 / 2 * ‖v - x‖ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    linarith

/-- Counterexample witnessing that orthant inclusion and the forward direction of the WRD
characterization fail for scale and signed permutation invariant `negH1Sqrt2EReal` in
$\Gamma(\mathbb{R}^2)$ when $x = (1, 0)$ has a zero entry. -/
theorem erratum_prox_orthant_negH1Sqrt2 :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    x ∈ monotoneCone 2 ∧
    IsScaleInvariant negH1Sqrt2EReal ∧
    IsSignedPermInvariant negH1Sqrt2EReal ∧
    IsProperLsc negH1Sqrt2EReal ∧
    (proxOp negH1Sqrt2EReal 1 x).Nonempty ∧
    IsCompact (proxOp negH1Sqrt2EReal 1 x) ∧
    (∃ u ∈ proxOp negH1Sqrt2EReal 1 x, u ∉ nonnegOrthant 2) ∧
    (∃ u ∈ proxOp negH1Sqrt2EReal 1 x,
      u ≠ 0 ∧ ∀ wStar ∈ unitSpherePlus 2, u ≠ ⟪x, wStar⟫_ℝ • wStar) := by
  intro x
  have hx : x ∈ monotoneCone 2 := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [x]
    · fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hne := nonempty_proxOp_negH1Sqrt2EReal one_pos x
  have hcomp := isCompact_proxOp_negH1Sqrt2EReal one_pos x
  obtain ⟨uStar, huStar⟩ := nonempty_proxOp_negH1Sqrt2EReal one_pos x
  have huStar_min : IsMinOn (wrdF negH1Sqrt2EReal 1 x) Set.univ uStar := by
    have huStar' : uStar ∈ proxOp negH1Sqrt2EReal (1 / 1) x := by simpa using huStar
    exact (mem_proxOp_inv_iff one_pos).mp huStar'
  have huStar_lt : wrdF negH1Sqrt2EReal 1 x uStar < ((-1 : ℝ) : EReal) :=
    (huStar_min (Set.mem_univ _)).trans_lt wrdF_negH1Sqrt2_test_lt
  have huStar_1_ne : uStar 1 ≠ 0 := fun h1 ↦
    not_lt_of_ge (wrdF_negH1Sqrt2_ge_of_snd_eq_zero h1) huStar_lt
  have hBad : ∃ u ∈ proxOp negH1Sqrt2EReal 1 x, u ∉ nonnegOrthant 2 := by
    rcases lt_or_gt_of_ne huStar_1_ne with hu_neg | hu_pos
    · exact ⟨uStar, huStar, fun hnn ↦ not_le_of_gt hu_neg (hnn 1)⟩
    · classical
      let p : SignedPerm 2 := ⟨1, fun i ↦ decide (i = 1)⟩
      have hp_perm : p.perm⁻¹ = 1 := inv_one
      have hpx : signedPermAct p x = x := by
        ext i
        rw [signedPermAct_apply, hp_perm, Equiv.Perm.one_apply]
        fin_cases i <;> simp [p, x]
      have hu_mem : signedPermAct p uStar ∈ proxOp negH1Sqrt2EReal 1 x := by
        have h := (proxOp_signedPermInvariant isSignedPermInvariant_negH1Sqrt2EReal p one_pos).mp
          huStar
        rwa [hpx] at h
      have hu_neg : (signedPermAct p uStar) 1 < 0 := by
        have h1 : (signedPermAct p uStar) 1 = -uStar 1 := by
          rw [signedPermAct_apply, hp_perm, Equiv.Perm.one_apply]
          simp [p]
        linarith
      exact ⟨signedPermAct p uStar, hu_mem, fun hnn ↦ not_le_of_gt hu_neg (hnn 1)⟩
  obtain ⟨u, hu_mem, hu_nmem⟩ := hBad
  have hwrd_fail : u ≠ 0 ∧ ∀ wStar ∈ unitSpherePlus 2, u ≠ ⟪x, wStar⟫_ℝ • wStar := by
    refine ⟨?_, fun wStar hwStar heq ↦ ?_⟩
    · rintro rfl; exact hu_nmem (zero_mem_nonnegOrthant 2)
    · have hnn : ⟪x, wStar⟫_ℝ • wStar ∈ nonnegOrthant 2 :=
        smul_mem_nonnegOrthant (inner_nonneg_of_mem_orthant hx.1 hwStar.2) hwStar.2
      exact hu_nmem (heq ▸ hnn)
  exact ⟨hx, isScaleInvariant_negH1Sqrt2EReal, isSignedPermInvariant_negH1Sqrt2EReal,
    isProperLsc_negH1Sqrt2EReal, hne, hcomp, ⟨u, hu_mem, hu_nmem⟩, ⟨u, hu_mem, hwrd_fail⟩⟩

end ErratumOne

/-! ### 2. Erratum 2: $\ell_0$ $\vw$-step branch 4 (`example:Haar`) -/

section ErratumTwo

/-- Counterexample in `Fin 2` witnessing that branch 4 of the $\ell_0$ $\vw$-step misses
minimizers both under literal `S ⊆ [p]` (`|S| \ge 1`) and under `|S| \ge 1` on the plateau. -/
theorem erratum_example_haar_fin2 :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, Real.sqrt 2]
    let wFull : EuclideanSpace ℝ (Fin 2) := (‖x‖)⁻¹ • x
    let wHead : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    x ∈ monotoneCone 2 ∧
    Real.sqrt (2 / 1) < x 0 ∧
    x 1 = Real.sqrt (2 / 1) ∧
    wFull ∈ unitSpherePlus 2 ∧
    IsMinOn (wrdG (l0EReal 2) 1 x) (unitSpherePlus 2) wFull ∧
    wHead ∈ unitSpherePlus 2 ∧
    IsMinOn (wrdG (l0EReal 2) 1 x) (unitSpherePlus 2) wHead ∧
    (∀ S : Finset (Fin 2), S ⊆ ({0} : Finset (Fin 2)) → S.Nonempty →
      (‖restrictVec x ({0} ∪ S)‖)⁻¹ • restrictVec x ({0} ∪ S) = wHead ∧ wHead ≠ wFull) ∧
    (∀ S : Finset (Fin 2), S ⊆ ({1} : Finset (Fin 2)) → S.Nonempty →
      (‖restrictVec x ({0} ∪ S)‖)⁻¹ • restrictVec x ({0} ∪ S) = wFull ∧ wFull ≠ wHead) := by
  intro x wFull wHead
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have hsq : (Real.sqrt 2) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hx : x ∈ monotoneCone 2 := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · simp [x]
      · simp [x, Real.sqrt_nonneg]
    · fin_cases i <;> fin_cases j
      · simp
      · simp [x, hsqrt2_lt.le]
      · simp at hij
      · simp
  have hx0_gt : Real.sqrt (2 / 1) < x 0 := by simp [x]
  have hx1_eq : x 1 = Real.sqrt (2 / 1) := by simp [x]
  have hiff : ∀ w : EuclideanSpace ℝ (Fin 2),
      (w ∈ unitSpherePlus 2 ∧ IsMinOn (wrdG (l0EReal 2) 1 x) (unitSpherePlus 2) w) ↔
        ∃ S : Finset (Fin 2), (∀ i ∈ S, 1 ≤ i.val ∧ i.val < 2) ∧
          w = (‖restrictVec x (Finset.univ.filter (fun i : Fin 2 ↦ i.val < 1) ∪ S)‖)⁻¹ •
            restrictVec x (Finset.univ.filter (fun i : Fin 2 ↦ i.val < 1) ∪ S) := by
    intro w
    refine isMinOn_wrdG_l0Norm_gt_with_eq_iff one_pos hx 1 1 one_pos
      (fun i hi ↦ ?_) (fun i hi1 hi2 ↦ ?_) (fun i hi ↦ by omega)
    · have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0; exact hx0_gt
    · have hi1' : i = 1 := Fin.ext (by omega)
      subst hi1'; exact hx1_eq
  have hfilt0 : Finset.univ.filter (fun i : Fin 2 ↦ i.val < 1) = ({0} : Finset (Fin 2)) := by
    ext i; fin_cases i <;> simp
  have hr0 : restrictVec x {0} = WithLp.toLp 2 ![2, 0] := by
    ext i; fin_cases i <;> simp [restrictVec_apply, x]
  have hnorm_r0 : ‖restrictVec x {0}‖ = 2 := by
    have hsq : ‖restrictVec x {0}‖ ^ 2 = 2 ^ 2 := by
      rw [hr0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change (2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 2 ^ 2
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hwHead_eq :
      (‖restrictVec x {0}‖)⁻¹ • restrictVec x {0} = wHead := by
    rw [hnorm_r0, hr0]
    ext i; fin_cases i <;> simp [wHead]
  have hHead : wHead ∈ unitSpherePlus 2 ∧
      IsMinOn (wrdG (l0EReal 2) 1 x) (unitSpherePlus 2) wHead := by
    rw [hiff wHead, hfilt0]
    refine ⟨∅, fun i hi ↦ absurd hi (Finset.notMem_empty i), ?_⟩
    simpa [Finset.union_empty] using hwHead_eq.symm
  have hr01 : restrictVec x ({0} ∪ ({1} : Finset (Fin 2))) = x := by
    ext i; fin_cases i <;> simp [restrictVec_apply]
  have hFull : wFull ∈ unitSpherePlus 2 ∧
      IsMinOn (wrdG (l0EReal 2) 1 x) (unitSpherePlus 2) wFull := by
    rw [hiff wFull, hfilt0]
    refine ⟨{1}, fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; decide, ?_⟩
    rw [hr01]
  have hne : wHead ≠ wFull := fun heq ↦ by
    have h1 : wHead 1 = wFull 1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by
      have : x 0 = 0 := by rw [h0]; rfl
      simp [x] at this
    have hwF1 : 0 < wFull 1 := by
      change 0 < (‖x‖)⁻¹ * x 1
      rw [show x 1 = Real.sqrt 2 by rfl]
      exact mul_pos (inv_pos.mpr hnorm_pos) (Real.sqrt_pos.mpr (by norm_num))
    have hwH1 : wHead 1 = 0 := by simp [wHead]
    linarith
  refine ⟨hx, hx0_gt, hx1_eq, hFull.1, hFull.2, hHead.1, hHead.2, ?_, ?_⟩
  · intro S hS hSne
    have hSeq : S = {0} := (Finset.subset_singleton_iff.mp hS).resolve_left hSne.ne_empty
    rw [hSeq, Finset.union_idempotent, hwHead_eq]
    exact ⟨rfl, hne⟩
  · intro S hS hSne
    have hSeq : S = {1} := (Finset.subset_singleton_iff.mp hS).resolve_left hSne.ne_empty
    rw [hSeq, hr01]
    exact ⟨rfl, hne.symm⟩

/-- Interior `Fin 3` companion witness for branch 4 of the $\ell_0$ $\vw$-step with strict
inequality $x_{k+p+1} = 0 < \sqrt{2/\rho}$. -/
theorem erratum_example_haar_fin3 :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, Real.sqrt 2, 0]
    let wFull : EuclideanSpace ℝ (Fin 3) := (‖x‖)⁻¹ • x
    let wHead : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
    x ∈ monotoneCone 3 ∧
    Real.sqrt (2 / 1) < x 0 ∧
    x 1 = Real.sqrt (2 / 1) ∧
    x 2 < Real.sqrt (2 / 1) ∧
    wFull ∈ unitSpherePlus 3 ∧
    IsMinOn (wrdG (l0EReal 3) 1 x) (unitSpherePlus 3) wFull ∧
    wHead ∈ unitSpherePlus 3 ∧
    IsMinOn (wrdG (l0EReal 3) 1 x) (unitSpherePlus 3) wHead ∧
    (∀ S : Finset (Fin 3), S ⊆ ({0} : Finset (Fin 3)) → S.Nonempty →
      (‖restrictVec x ({0} ∪ S)‖)⁻¹ • restrictVec x ({0} ∪ S) = wHead ∧ wHead ≠ wFull) ∧
    (∀ S : Finset (Fin 3), S ⊆ ({1} : Finset (Fin 3)) → S.Nonempty →
      (‖restrictVec x ({0} ∪ S)‖)⁻¹ • restrictVec x ({0} ∪ S) = wFull ∧ wFull ≠ wHead) := by
  intro x wFull wHead
  have hx : x ∈ monotoneCone 3 := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · simp [x]
      · simp [x, Real.sqrt_nonneg]
      · simp [x]
    · fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hx0_gt : Real.sqrt (2 / 1) < x 0 := by simp [x]
  have hx1_eq : x 1 = Real.sqrt (2 / 1) := by simp [x]
  have hx2_lt : x 2 < Real.sqrt (2 / 1) := by simp [x]
  have hiff : ∀ w : EuclideanSpace ℝ (Fin 3),
      (w ∈ unitSpherePlus 3 ∧ IsMinOn (wrdG (l0EReal 3) 1 x) (unitSpherePlus 3) w) ↔
        ∃ S : Finset (Fin 3), (∀ i ∈ S, 1 ≤ i.val ∧ i.val < 2) ∧
          w = (‖restrictVec x (Finset.univ.filter (fun i : Fin 3 ↦ i.val < 1) ∪ S)‖)⁻¹ •
            restrictVec x (Finset.univ.filter (fun i : Fin 3 ↦ i.val < 1) ∪ S) := by
    intro w
    refine isMinOn_wrdG_l0Norm_gt_with_eq_iff one_pos hx 1 1 one_pos
      (fun i hi ↦ ?_) (fun i hi1 hi2 ↦ ?_) (fun i hi ↦ ?_)
    · have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0; exact hx0_gt
    · have hi1' : i = 1 := Fin.ext (by omega)
      subst hi1'; exact hx1_eq
    · have hi2 : i = 2 := Fin.ext (by omega)
      subst hi2; exact hx2_lt
  have hfilt0 : Finset.univ.filter (fun i : Fin 3 ↦ i.val < 1) = ({0} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp
  have hr0 : restrictVec x {0} = WithLp.toLp 2 ![2, 0, 0] := by
    ext i; fin_cases i <;> simp [restrictVec_apply, x]
  have hnorm_r0 : ‖restrictVec x {0}‖ = 2 := by
    have hsq : ‖restrictVec x {0}‖ ^ 2 = 2 ^ 2 := by
      rw [hr0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 2 ^ 2
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hwHead_eq :
      (‖restrictVec x {0}‖)⁻¹ • restrictVec x {0} = wHead := by
    rw [hnorm_r0, hr0]
    ext i; fin_cases i <;> simp [wHead]
  have hHead : wHead ∈ unitSpherePlus 3 ∧
      IsMinOn (wrdG (l0EReal 3) 1 x) (unitSpherePlus 3) wHead := by
    rw [hiff wHead, hfilt0]
    refine ⟨∅, fun i hi ↦ absurd hi (Finset.notMem_empty i), ?_⟩
    simpa [Finset.union_empty] using hwHead_eq.symm
  have hr01 : restrictVec x ({0} ∪ ({1} : Finset (Fin 3))) = x := by
    ext i; fin_cases i <;> simp [restrictVec_apply, x]
  have hFull : wFull ∈ unitSpherePlus 3 ∧
      IsMinOn (wrdG (l0EReal 3) 1 x) (unitSpherePlus 3) wFull := by
    rw [hiff wFull, hfilt0]
    refine ⟨{1}, fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; decide, ?_⟩
    rw [hr01]
  have hne : wHead ≠ wFull := fun heq ↦ by
    have h1 : wHead 1 = wFull 1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) heq
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by
      have : x 0 = 0 := by rw [h0]; rfl
      simp [x] at this
    have hwF1 : 0 < wFull 1 := by
      change 0 < (‖x‖)⁻¹ * x 1
      rw [show x 1 = Real.sqrt 2 by rfl]
      exact mul_pos (inv_pos.mpr hnorm_pos) (Real.sqrt_pos.mpr (by norm_num))
    have hwH1 : wHead 1 = 0 := by simp [wHead]
    linarith
  refine ⟨hx, hx0_gt, hx1_eq, hx2_lt, hFull.1, hFull.2, hHead.1, hHead.2, ?_, ?_⟩
  · intro S hS hSne
    have hSeq : S = {0} := (Finset.subset_singleton_iff.mp hS).resolve_left hSne.ne_empty
    rw [hSeq, Finset.union_idempotent, hwHead_eq]
    exact ⟨rfl, hne⟩
  · intro S hS hSne
    have hSeq : S = {1} := (Finset.subset_singleton_iff.mp hS).resolve_left hSne.ne_empty
    rw [hSeq, hr01]
    exact ⟨rfl, hne.symm⟩

end ErratumTwo

/-! ### 3. Erratum 3: Section 3.2 unnumbered theorem on $(w^\star)_n = 0$ -/

section ErratumThree

/-- Counterexample witnessing that for `hpEReal 2` with $\rho = 2$ and $x = (1, 1)$, the
boundary condition $x_n \le \underline{\alpha} / (\rho \|x\|_1)$ holds while an optimal
solution $w^\star \in \mathbb{S}^1_+$ has nonzero last entry. -/
theorem erratum_h2_last_coord_zero :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let wStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    x ∈ monotoneCone 2 ∧
    wStar ∈ unitSpherePlus 2 ∧
    IsMinOn (wrdG (hpEReal 2) 2 x) (unitSpherePlus 2) wStar ∧
    x (Fin.last 1) ≤
      ((2 / 2 * ‖x‖ ^ 2 + 2) -
        Real.sqrt ((2 / 2 * ‖x‖ ^ 2 + 2) ^ 2 - 2 * 2 * EuclideanSpace.l1Norm x ^ 2)) /
        (2 * EuclideanSpace.l1Norm x) ∧
    wStar (Fin.last 1) ≠ 0 := by
  intro x wStar
  have hx : x ∈ monotoneCone 2 := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [x]
    · fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hwStar : wStar ∈ unitSpherePlus 2 := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [mem_unitSphere_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change (wStar 0) ^ 2 + (wStar 1) ^ 2 = 1
      simp only [wStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · fin_cases i <;> simp [wStar, hsqrt2_pos.le]
  have hG_zero : ∀ w ∈ unitSpherePlus 2, wrdG (hpEReal 2) 2 x w = 0 := by
    intro w hw
    have hw_ne0 : w ≠ 0 := fun h0 ↦ by
      have h1 := hw.1; rw [mem_unitSphere_iff, h0, norm_zero] at h1; norm_num at h1
    have hinner : ⟪x, w⟫_ℝ = w 0 + w 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change w 0 * x 0 + w 1 * x 1 = w 0 + w 1
      simp [x]
    have hl1 : EuclideanSpace.l1Norm w = w 0 + w 1 := by
      rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_two]
      rw [abs_of_nonneg (hw.2 0), abs_of_nonneg (hw.2 1)]
    have hhp : hpFun 2 w = (w 0 + w 1) ^ 2 := by
      rw [hpFun_ne_zero 2 hw_ne0, hl1, mem_unitSphere_iff.mp hw.1, div_one]
    rw [wrdG_def, hpEReal_def, ← EReal.coe_add]
    change ((-(2 / 2) * ⟪x, w⟫_ℝ ^ 2 + hpFun 2 w : ℝ) : EReal) = 0
    rw [hinner, hhp]
    congr 1; ring
  have hmin : IsMinOn (wrdG (hpEReal 2) 2 x) (unitSpherePlus 2) wStar := by
    intro w hw
    change wrdG (hpEReal 2) 2 x wStar ≤ wrdG (hpEReal 2) 2 x w
    rw [hG_zero wStar hwStar, hG_zero w hw]
  have hnorm_x_sq : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (x 0) ^ 2 + (x 1) ^ 2 = 2
    simp [x]; norm_num
  have hl1_x : EuclideanSpace.l1Norm x = 2 := by
    rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_two]
    change |x 0| + |x 1| = 2
    simp [x]; norm_num
  have hineq :
      x (Fin.last 1) ≤
        ((2 / 2 * ‖x‖ ^ 2 + 2) -
          Real.sqrt ((2 / 2 * ‖x‖ ^ 2 + 2) ^ 2 - 2 * 2 * EuclideanSpace.l1Norm x ^ 2)) /
          (2 * EuclideanSpace.l1Norm x) := by
    rw [hnorm_x_sq, hl1_x]
    have hxlast : x (Fin.last 1) = 1 := by simp [x]
    rw [hxlast]
    norm_num
  have hwlast : wStar (Fin.last 1) ≠ 0 := by
    change wStar 1 ≠ 0
    simp [wStar, hsqrt2_pos.ne']
  exact ⟨hx, hwStar, hmin, hineq, hwlast⟩

end ErratumThree

/-! ### 4. Erratum 4: Zero-tail theorem for $h_1$ (`thm:h1:n>2-xn=0`) -/

section ErratumFour

/-- Counterexample witnessing that for `hpEReal 1` with $\rho = 1$ and
$x = 0 \in \mathbb{R}^2_\downarrow$, the last entry of $x$ is zero yet
$e_2 = (0, 1) \in \mathbb{S}^1_+$ minimizes `wrdG` with nonzero second coordinate. -/
theorem erratum_h1_zero_tail :
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let wStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    x ∈ monotoneCone 2 ∧
    x 1 = 0 ∧
    wStar ∈ unitSpherePlus 2 ∧
    IsMinOn (wrdG (hpEReal 1) 1 x) (unitSpherePlus 2) wStar ∧
    wStar 1 ≠ 0 := by
  intro x wStar
  have hx : x ∈ monotoneCone 2 := zero_mem_monotoneCone 2
  have hx1 : x 1 = 0 := rfl
  have hwStar : wStar ∈ unitSpherePlus 2 := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [mem_unitSphere_iff]; simp [wStar]
    · by_cases hi : i = 1 <;> simp [wStar, PiLp.single_apply, hi]
  have hG_eval : ∀ w ∈ unitSpherePlus 2,
      wrdG (hpEReal 1) 1 x w = ((EuclideanSpace.l1Norm w : ℝ) : EReal) := by
    intro w hw
    have hw_ne0 : w ≠ 0 := fun h0 ↦ by
      have h1 := hw.1; rw [mem_unitSphere_iff, h0, norm_zero] at h1; norm_num at h1
    have hinner : ⟪x, w⟫_ℝ = 0 := by simp [x]
    rw [wrdG_def, hpEReal_def, hinner, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, zero_add,
      hpFun_ne_zero 1 hw_ne0, pow_one, mem_unitSphere_iff.mp hw.1, div_one]
  have hwStar_l1 : EuclideanSpace.l1Norm wStar = 1 := by simp [wStar]
  have hmin : IsMinOn (wrdG (hpEReal 1) 1 x) (unitSpherePlus 2) wStar := by
    intro w hw
    change wrdG (hpEReal 1) 1 x wStar ≤ wrdG (hpEReal 1) 1 x w
    rw [hG_eval wStar hwStar, hG_eval w hw, hwStar_l1, EReal.coe_le_coe_iff]
    exact EuclideanSpace.one_le_l1Norm_of_norm_eq_one hw.1
  have hwStar1 : wStar 1 ≠ 0 := by simp [wStar]
  exact ⟨hx, hx1, hwStar, hmin, hwStar1⟩

end ErratumFour

end Papers.arxiv_2404_00713
