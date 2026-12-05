module

/- Source paper attribution (adapted work):
Adapted from Stephen Simons, "Faces of quasidensity", arXiv:2407.00479
(staged source `FacesArx07.tex`, 2025-10-06), https://arxiv.org/abs/2407.00479.
Copyright © 2024–2025 Stephen Simons, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
warranties (Section 5, Disclaimer of Warranties and Limitation of Liability).
Modifications: AI-generated Lean 4 formalization adapted from the LaTeX preprint;
nothing in this adaptation implies endorsement by the original author or licensor. -/

public import Papers.arxiv_2407_00479.Preliminaries

import PaperLib.Analysis.Convex.MaxBiconjugate

/-!
# Limiting Results for Biconjugates and the $\mathcal{T}_{\mathcal{NW}}$ Topology

Biconjugate computations for elementary quadratic and linear functionals on $B = E \times E^*$,
simultaneous primal $\frac{1}{n}$-approximation of finite convex families alongside a
$\mathcal{PCLSC}(B)$ functional, the norm $\times\ w(E^{**}, E^*)$ product topology
$\mathcal{T}_{\mathcal{NW}}$ on $B^*$, and the biconjugate approximating net theorem for Stephen
Simons, *Faces of quasidensity* (`arXiv:2407.00479`, Section 12).

## Main declarations

* `primalHalfNormSq`, `dualShiftHalfNormSq`,
  `primalLinearEval`: the continuous convex functions
  $f_1(x, x^*) = \frac{1}{2}\|x\|^2$, $f_2(x, x^*) = \frac{1}{2}\|x^* - z^*\|^2$, and
  $h_{w^*}(x, x^*) = \langle x, w^* \rangle$ on `PrimalDualProd E`, together with their convexity,
  continuity, Fenchel conjugates (`simonsConj_*`), and biconjugate evaluations at `simonsL bStar`
  (`simonsBiconj_*_simonsL`).
* `exists_forall_le_simonsBiconj_simonsL_add_inv`,
  `exists_forall_le_toReal_simonsBiconj_simonsL_add_inv`: simultaneous
  primal
  $n^{-1}$-approximation of a `IsPCLSC` functional $f_0$ and a finite family of continuous convex
  real functions at `simonsL bStar`.
* `tnwTopology`, `tendsto_tnwTopology_iff`,
  `tendsto_tnwTopology_iff_norm_and_eval`,
  `tendsto_simonsL_tnwTopology_iff`: the $\mathcal{T}_{\mathcal{NW}}$
  topology on
  $B^*$ and its filter-convergence characterizations.
* `exists_net_simonsBiconj_simonsL`: existence of a directed net
  $b_\alpha$ in $B$
  achieving $\limsup_\alpha f_0(b_\alpha) \le f_0^{**}(\widetilde{L} b^*)$, norm-limsup bounds,
  convergence $L b_\alpha \to b^*$ in $\mathcal{T}_{\mathcal{NW}}$, and quadratic convergence
  $q(b_\alpha) \to \widetilde{q}(b^*)$.

## Source correspondence

Read against `FacesArx07.tex`:

* `\label{NETsec}`, `\label{CONJlem}`: `primalHalfNormSq`,
  `dualShiftHalfNormSq`, `primalLinearEval`,
  `simonsConj_primalHalfNormSq`,
  `simonsConj_dualShiftHalfNormSq`,
  `simonsConj_primalLinearEval`,
  `simonsBiconj_primalHalfNormSq_simonsL`,
  `simonsBiconj_dualShiftHalfNormSq_simonsL`,
  `simonsBiconj_primalLinearEval_simonsL`.
* `\label{NEWFlem}`: `exists_forall_le_simonsBiconj_simonsL_add_inv`,
  `exists_forall_le_toReal_simonsBiconj_simonsL_add_inv`.
* `\label{NWdef}`: `tnwTopology`,
  `tendsto_tnwTopology_iff`,
  `tendsto_tnwTopology_iff_norm_and_eval`,
  `tendsto_simonsL_tnwTopology_iff`.
* `\label{NETthm}`, `\eqref{NET1}`, `\eqref{NET2}`, `\eqref{NET3}`, `\eqref{NET4}`,
  `\eqref{NET5}`: `exists_net_simonsBiconj_simonsL`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology
namespace Papers.arxiv_2407_00479

/-! ### Private seminorm and extended-real helpers -/

section PrivateHelpers

private lemma convexOn_half_norm_sq_sub {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (c : X) : ConvexOn ℝ univ (fun x : X ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    calc a • x + b • y - c
        = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  have htri : ‖a • x + b • y - c‖ ≤ a * ‖x - c‖ + b * ‖y - c‖ := by
    rw [hcomb]
    exact (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖a • x + b • y - c‖ ^ 2 ≤ (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 =
      a * b * (‖x - c‖ - ‖y - c‖) ^ 2 := by
    calc a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - (a * ‖x - c‖ + b * ‖y - c‖) ^ 2
        = (a + b) * (a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2) -
            (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (‖x - c‖ - ‖y - c‖) ^ 2 := by ring
  nlinarith [sq_nonneg (‖x - c‖ - ‖y - c‖), mul_nonneg ha hb]

private lemma exists_norm_le_one_and_sub_le_dual_apply {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (φ : StrongDual ℝ X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : X, ‖u‖ ≤ 1 ∧ ‖φ‖ - δ ≤ φ u := by
  by_cases hφ : ‖φ‖ ≤ δ
  · exact ⟨0, by simp, by simpa using sub_nonpos.mpr hφ⟩
  · push Not at hφ
    have hr_pos : 0 < ‖φ‖ - δ := sub_pos.mpr hφ
    have hnot_le : ¬ ‖φ‖ ≤ ‖φ‖ - δ := by linarith
    obtain ⟨v, hv⟩ : ∃ v : X, (‖φ‖ - δ) * ‖v‖ < ‖φ v‖ := by
      by_contra! hall
      exact hnot_le (φ.opNorm_le_bound hr_pos.le hall)
    have hv_pos : 0 < ‖v‖ := by
      by_contra! hv0
      have hv_eq : ‖v‖ = 0 := le_antisymm hv0 (norm_nonneg v)
      have hφv0 : ‖φ v‖ ≤ 0 := by simpa [hv_eq] using φ.le_opNorm v
      linarith [(mul_nonneg hr_pos.le (norm_nonneg v)).trans_lt hv]
    set s : ℝ := if 0 ≤ φ v then (‖v‖)⁻¹ else -(‖v‖)⁻¹
    refine ⟨s • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs]
      have habs : |s| = (‖v‖)⁻¹ := by
        simp only [s]; split_ifs <;> simp [abs_of_pos (inv_pos.mpr hv_pos)]
      rw [habs, inv_mul_cancel₀ hv_pos.ne']
    · have hs_eq : φ (s • v) = ‖φ v‖ / ‖v‖ := by
        rw [map_smul, smul_eq_mul, Real.norm_eq_abs]; simp only [s]
        split_ifs with hφv
        · rw [abs_of_nonneg hφv, inv_mul_eq_div]
        · push Not at hφv; rw [abs_of_neg hφv, neg_mul, ← mul_neg, inv_mul_eq_div]
      rw [hs_eq, le_div_iff₀ hv_pos]
      exact hv.le

private lemma eq_top_of_forall_coe_lt {z : EReal} (h : ∀ M : ℝ, (M : EReal) < z) : z = ⊤ := by
  cases z with
  | bot => exact absurd (h 0) (not_lt_of_ge bot_le)
  | top => rfl
  | coe s => exact absurd (EReal.coe_lt_coe_iff.1 (h s)) (lt_irrefl s)

private lemma exists_gt_mul_of_ne_zero {a : ℝ} (ha : a ≠ 0) (M : ℝ) : ∃ t : ℝ, M < t * a :=
  ⟨(M + 1) / a, by rw [div_mul_cancel₀ _ ha]; linarith⟩

private lemma ereal_iSup_add_coe {ι : Sort*} (u : ι → EReal) (r : ℝ) :
    (⨆ i, u i) + (r : EReal) = ⨆ i, (u i + (r : EReal)) := by
  have h := EReal.iSup_sub_coe u (-r)
  simpa [EReal.coe_neg, sub_eq_add_neg, neg_neg] using h.symm

private lemma exists_pnat_inv_lt {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ+, ((n₀ : ℕ) : ℝ)⁻¹ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨⟨N + 1, Nat.succ_pos N⟩, ?_⟩
  simpa [one_div] using hN

private lemma iSup_sub_half_norm_sq_eq {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : StrongDual ℝ X) :
    (⨆ x : X, (((φ x - (1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))) =
      (((1 / 2 : ℝ) * ‖φ‖ ^ 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr ?_
    have hcs : φ x ≤ ‖φ‖ * ‖x‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using φ.le_opNorm x)
    nlinarith [sq_nonneg (‖x‖ - ‖φ‖)]
  · by_cases hφ0 : ‖φ‖ = 0
    · refine le_trans ?_
        (le_iSup (fun x : X ↦ (((φ x - (1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))) 0)
      simp [hφ0]
    · have hφ_pos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ0)
      refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
      rw [EReal.coe_le_coe_iff]
      by_contra! hlt
      set ε : ℝ := (1 / 2 : ℝ) * ‖φ‖ ^ 2 - z
      have hε : 0 < ε := sub_pos.mpr hlt
      obtain ⟨u, hu_norm, hu_val⟩ := exists_norm_le_one_and_sub_le_dual_apply φ (div_pos hε hφ_pos)
      set x : X := ‖φ‖ • u
      have hx_norm : ‖x‖ ≤ ‖φ‖ := by
        simpa [x, norm_smul, Real.norm_of_nonneg hφ_pos.le] using
          mul_le_of_le_one_right hφ_pos.le hu_norm
      have hx_sq : ‖x‖ ^ 2 ≤ ‖φ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_norm 2
      have hφx : ‖φ‖ ^ 2 - ε ≤ φ x := by
        have hmul := mul_le_mul_of_nonneg_left hu_val hφ_pos.le
        rw [mul_sub, mul_div_cancel₀ ε hφ_pos.ne', ← sq] at hmul
        simpa [x, map_smul, smul_eq_mul] using hmul
      have hval : z ≤ φ x - (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
        dsimp only [ε] at hφx; linarith
      exact hz.not_ge ((EReal.coe_le_coe_iff.mpr hval).trans
        (le_iSup (fun w : X ↦ (((φ w - (1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal))) x))

end PrivateHelpers

/-! ### Elementary convex functionals, their conjugates, and biconjugates at `L̃ b*` -/

section ConjugateCalculations

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Half the squared norm of the primal coordinate on `PrimalDualProd E`:
`f₁(x, x*) = (1 / 2) * ‖x‖²`. -/
def primalHalfNormSq (b : PrimalDualProd E) : ℝ := (1 / 2 : ℝ) * ‖b.fst‖ ^ 2

theorem primalHalfNormSq_def :
    primalHalfNormSq (E := E) = fun b ↦ (1 / 2 : ℝ) * ‖b.fst‖ ^ 2 := (rfl)

@[simp, grind =]
theorem primalHalfNormSq_apply (b : PrimalDualProd E) :
    primalHalfNormSq b = (1 / 2 : ℝ) * ‖b.fst‖ ^ 2 := (rfl)

/-- `primalHalfNormSq` is convex on `Set.univ`. -/
theorem convexOn_primalHalfNormSq : ConvexOn ℝ univ (primalHalfNormSq (E := E)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa [primalHalfNormSq_apply, WithLp.add_fst, WithLp.smul_fst] using
    (convexOn_half_norm_sq_sub (0 : E)).2 (mem_univ x.fst) (mem_univ y.fst) ha hb hab

/-- `primalHalfNormSq` is norm-continuous. -/
theorem continuous_primalHalfNormSq : Continuous (primalHalfNormSq (E := E)) :=
  continuous_const.mul ((WithLp.fstL 2 ℝ E (StrongDual ℝ E)).continuous.norm.pow 2)

/-- Half the squared norm of the shifted dual coordinate on `PrimalDualProd E`:
`f₂(x, x*) = (1 / 2) * ‖x* - z*‖²`. -/
def dualShiftHalfNormSq (zStar : StrongDual ℝ E) (b : PrimalDualProd E) : ℝ :=
  (1 / 2 : ℝ) * ‖b.snd - zStar‖ ^ 2

theorem dualShiftHalfNormSq_def (zStar : StrongDual ℝ E) :
    dualShiftHalfNormSq zStar = fun b ↦ (1 / 2 : ℝ) * ‖b.snd - zStar‖ ^ 2 := (rfl)

@[simp, grind =]
theorem dualShiftHalfNormSq_apply (zStar : StrongDual ℝ E) (b : PrimalDualProd E) :
    dualShiftHalfNormSq zStar b = (1 / 2 : ℝ) * ‖b.snd - zStar‖ ^ 2 := (rfl)

/-- For every `zStar : StrongDual ℝ E`, `dualShiftHalfNormSq zStar` is convex on `Set.univ`. -/
theorem convexOn_dualShiftHalfNormSq (zStar : StrongDual ℝ E) :
    ConvexOn ℝ univ (dualShiftHalfNormSq zStar) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa [dualShiftHalfNormSq_apply, WithLp.add_snd, WithLp.smul_snd] using
    (convexOn_half_norm_sq_sub zStar).2 (mem_univ x.snd) (mem_univ y.snd) ha hb hab

/-- For every `zStar : StrongDual ℝ E`, `dualShiftHalfNormSq zStar` is norm-continuous. -/
theorem continuous_dualShiftHalfNormSq (zStar : StrongDual ℝ E) :
    Continuous (dualShiftHalfNormSq zStar) :=
  continuous_const.mul
    (((WithLp.sndL 2 ℝ E (StrongDual ℝ E)).continuous.sub continuous_const).norm.pow 2)

/-- Evaluation of a fixed dual functional `wStar : StrongDual ℝ E` on the primal coordinate:
`h_{w*}(x, x*) = w*(x)`. -/
def primalLinearEval (wStar : StrongDual ℝ E) (b : PrimalDualProd E) : ℝ := wStar b.fst

theorem primalLinearEval_def (wStar : StrongDual ℝ E) :
    primalLinearEval wStar = fun b ↦ wStar b.fst := (rfl)

@[simp, grind =]
theorem primalLinearEval_apply (wStar : StrongDual ℝ E) (b : PrimalDualProd E) :
    primalLinearEval wStar b = wStar b.fst := (rfl)

/-- For every `wStar : StrongDual ℝ E`, `primalLinearEval wStar` is convex on `Set.univ`. -/
theorem convexOn_primalLinearEval (wStar : StrongDual ℝ E) :
    ConvexOn ℝ univ (primalLinearEval wStar) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp [primalLinearEval_apply, WithLp.add_fst, WithLp.smul_fst]

/-- For every `wStar : StrongDual ℝ E`, `primalLinearEval wStar` is norm-continuous. -/
theorem continuous_primalLinearEval (wStar : StrongDual ℝ E) :
    Continuous (primalLinearEval wStar) :=
  wStar.continuous.comp (WithLp.fstL 2 ℝ E (StrongDual ℝ E)).continuous

/-- Fenchel conjugate of `primalHalfNormSq` at `(y*, y**) ∈ B*`:
`f₁*(y*, y**) = (1 / 2) * ‖y*‖² + ι_{0}(y**)`. -/
theorem simonsConj_primalHalfNormSq (yStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsConj (fun b ↦ (primalHalfNormSq b : EReal)) yStar =
      (((1 / 2 : ℝ) * ‖yStar.fst‖ ^ 2 : ℝ) : EReal) +
        TauCeti.erealIndicator {(0 : StrongDual ℝ (StrongDual ℝ E))} yStar.snd := by
  by_cases hsnd : yStar.snd = 0
  · rw [hsnd, TauCeti.erealIndicator_of_mem (mem_singleton 0), add_zero, simonsConj_apply]
    refine le_antisymm (iSup_le fun b ↦ ?_) ?_
    · rw [primalDualPairing_apply, hsnd, zero_apply, add_zero,
        primalHalfNormSq_apply, ← EReal.coe_sub]
      exact (le_iSup
        (fun x : E ↦ (((yStar.fst x - (1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))) b.fst).trans_eq
        (iSup_sub_half_norm_sq_eq yStar.fst)
    · rw [← iSup_sub_half_norm_sq_eq yStar.fst]
      refine iSup_le fun x ↦ ?_
      have hle := le_iSup (fun b : PrimalDualProd E ↦
        ((primalDualPairing E b yStar : EReal) - (primalHalfNormSq b : EReal)))
        (WithLp.toLp 2 (x, (0 : StrongDual ℝ E)))
      have hval : (((yStar.fst x - (1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) =
          (primalDualPairing E (WithLp.toLp 2 (x, (0 : StrongDual ℝ E))) yStar : EReal) -
            (primalHalfNormSq (WithLp.toLp 2 (x, (0 : StrongDual ℝ E))) : EReal) := by
        simp [primalDualPairing_apply, primalHalfNormSq_apply]
      exact hval.le.trans hle
  · rw [TauCeti.erealIndicator_of_notMem hsnd, EReal.coe_add_top]
    obtain ⟨xStar, hxStar⟩ : ∃ xStar : StrongDual ℝ E, yStar.snd xStar ≠ 0 := by
      by_contra! hall
      exact hsnd (ContinuousLinearMap.ext hall)
    refine eq_top_of_forall_coe_lt fun M ↦ ?_
    obtain ⟨t, ht⟩ := exists_gt_mul_of_ne_zero hxStar M
    have hle := sub_le_simonsConj (fun b ↦ (primalHalfNormSq b : EReal))
      (WithLp.toLp 2 ((0 : E), t • xStar)) yStar
    have hval : ((t * yStar.snd xStar : ℝ) : EReal) =
        (primalDualPairing E (WithLp.toLp 2 ((0 : E), t • xStar)) yStar : EReal) -
          (primalHalfNormSq (WithLp.toLp 2 ((0 : E), t • xStar)) : EReal) := by
      simp [primalDualPairing_apply, primalHalfNormSq_apply]
    exact (EReal.coe_lt_coe_iff.mpr ht).trans_le (hval.symm ▸ hle)

/-- Fenchel conjugate of `dualShiftHalfNormSq z*` at `(y*, y**) ∈ B*`:
`f₂*(y*, y**) = ι_{0}(y*) + (1 / 2) * ‖y**‖² + ⟨z*, y**⟩`. -/
theorem simonsConj_dualShiftHalfNormSq (zStar : StrongDual ℝ E)
    (yStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsConj (fun b ↦ (dualShiftHalfNormSq zStar b : EReal)) yStar =
      TauCeti.erealIndicator {(0 : StrongDual ℝ E)} yStar.fst +
        (((1 / 2 : ℝ) * ‖yStar.snd‖ ^ 2 + yStar.snd zStar : ℝ) : EReal) := by
  by_cases hfst : yStar.fst = 0
  · rw [hfst, TauCeti.erealIndicator_of_mem (mem_singleton 0), zero_add, simonsConj_apply]
    have hadd : ((((1 / 2 : ℝ) * ‖yStar.snd‖ ^ 2 + yStar.snd zStar : ℝ) : EReal)) =
        (((1 / 2 : ℝ) * ‖yStar.snd‖ ^ 2 : ℝ) : EReal) + (yStar.snd zStar : EReal) := by
      rw [← EReal.coe_add]
    refine le_antisymm (iSup_le fun b ↦ ?_) ?_
    · rw [primalDualPairing_apply, hfst, zero_apply, zero_add,
        dualShiftHalfNormSq_apply, ← EReal.coe_sub, hadd,
        show yStar.snd b.snd - (1 / 2 : ℝ) * ‖b.snd - zStar‖ ^ 2 =
            (yStar.snd (b.snd - zStar) - (1 / 2 : ℝ) * ‖b.snd - zStar‖ ^ 2) + yStar.snd zStar by
          rw [map_sub]; ring,
        EReal.coe_add]
      refine add_le_add ?_ le_rfl
      exact (le_iSup (fun uStar : StrongDual ℝ E ↦
        (((yStar.snd uStar - (1 / 2 : ℝ) * ‖uStar‖ ^ 2 : ℝ) : EReal))) (b.snd - zStar)).trans_eq
        (iSup_sub_half_norm_sq_eq yStar.snd)
    · rw [hadd, ← iSup_sub_half_norm_sq_eq yStar.snd, ereal_iSup_add_coe]
      refine iSup_le fun uStar ↦ ?_
      have hle := le_iSup (fun b : PrimalDualProd E ↦
        ((primalDualPairing E b yStar : EReal) - (dualShiftHalfNormSq zStar b : EReal)))
        (WithLp.toLp 2 ((0 : E), uStar + zStar))
      have hterm :
          (primalDualPairing E (WithLp.toLp 2 ((0 : E), uStar + zStar)) yStar : EReal) -
            (dualShiftHalfNormSq zStar (WithLp.toLp 2 ((0 : E), uStar + zStar)) : EReal) =
          (((yStar.snd uStar - (1 / 2 : ℝ) * ‖uStar‖ ^ 2 : ℝ) : EReal)) +
            (yStar.snd zStar : EReal) := by
        simp only [primalDualPairing_apply, dualShiftHalfNormSq_apply, WithLp.toLp_fst,
          WithLp.toLp_snd, hfst, zero_apply, zero_add, map_add,
          add_sub_cancel_right, ← EReal.coe_sub, ← EReal.coe_add]
        congr 1; ring
      exact hterm ▸ hle
  · rw [TauCeti.erealIndicator_of_notMem hfst, EReal.top_add_coe]
    obtain ⟨x, hx⟩ : ∃ x : E, yStar.fst x ≠ 0 := by
      by_contra! hall
      exact hfst (ContinuousLinearMap.ext hall)
    refine eq_top_of_forall_coe_lt fun M ↦ ?_
    obtain ⟨t, ht⟩ := exists_gt_mul_of_ne_zero hx (M - yStar.snd zStar)
    have hle := sub_le_simonsConj (fun b ↦ (dualShiftHalfNormSq zStar b : EReal))
      (WithLp.toLp 2 (t • x, zStar)) yStar
    have hval : ((t * yStar.fst x + yStar.snd zStar : ℝ) : EReal) =
        (primalDualPairing E (WithLp.toLp 2 (t • x, zStar)) yStar : EReal) -
          (dualShiftHalfNormSq zStar (WithLp.toLp 2 (t • x, zStar)) : EReal) := by
      simp [primalDualPairing_apply, dualShiftHalfNormSq_apply]
    exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (hval.symm ▸ hle)

/-- Fenchel conjugate of `primalLinearEval w*` at `(y*, y**) ∈ B*`:
`h_{w*}*(y*, y**) = ι_{w*}(y*) + ι_{0}(y**)`. -/
theorem simonsConj_primalLinearEval (wStar : StrongDual ℝ E)
    (yStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsConj (fun b ↦ (primalLinearEval wStar b : EReal)) yStar =
      TauCeti.erealIndicator {wStar} yStar.fst +
        TauCeti.erealIndicator {(0 : StrongDual ℝ (StrongDual ℝ E))} yStar.snd := by
  by_cases hfst : yStar.fst = wStar
  · by_cases hsnd : yStar.snd = 0
    · rw [hfst, hsnd, TauCeti.erealIndicator_of_mem (mem_singleton wStar),
        TauCeti.erealIndicator_of_mem (mem_singleton 0), add_zero, simonsConj_apply]
      refine le_antisymm (iSup_le fun b ↦ ?_) ?_
      · simp [primalDualPairing_apply, primalLinearEval_apply, hfst, hsnd]
      · simpa [primalDualPairing_apply, primalLinearEval_apply] using
          le_iSup (fun b : PrimalDualProd E ↦
            ((primalDualPairing E b yStar : EReal) - (primalLinearEval wStar b : EReal))) 0
    · rw [hfst, TauCeti.erealIndicator_of_mem (mem_singleton wStar),
        TauCeti.erealIndicator_of_notMem hsnd, zero_add]
      obtain ⟨xStar, hxStar⟩ : ∃ xStar : StrongDual ℝ E, yStar.snd xStar ≠ 0 := by
        by_contra! hall
        exact hsnd (ContinuousLinearMap.ext hall)
      refine eq_top_of_forall_coe_lt fun M ↦ ?_
      obtain ⟨t, ht⟩ := exists_gt_mul_of_ne_zero hxStar M
      have hle := sub_le_simonsConj (fun b ↦ (primalLinearEval wStar b : EReal))
        (WithLp.toLp 2 ((0 : E), t • xStar)) yStar
      have hval : ((t * yStar.snd xStar : ℝ) : EReal) =
          (primalDualPairing E (WithLp.toLp 2 ((0 : E), t • xStar)) yStar : EReal) -
            (primalLinearEval wStar (WithLp.toLp 2 ((0 : E), t • xStar)) : EReal) := by
        simp [primalDualPairing_apply, primalLinearEval_apply]
      exact (EReal.coe_lt_coe_iff.mpr ht).trans_le (hval.symm ▸ hle)
  · rw [TauCeti.erealIndicator_of_notMem hfst,
      EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot _ _)]
    obtain ⟨x, hx⟩ : ∃ x : E, (yStar.fst - wStar) x ≠ 0 := by
      by_contra! hall
      exact hfst (sub_eq_zero.mp (ContinuousLinearMap.ext hall))
    refine eq_top_of_forall_coe_lt fun M ↦ ?_
    obtain ⟨t, ht⟩ := exists_gt_mul_of_ne_zero hx M
    have hle := sub_le_simonsConj (fun b ↦ (primalLinearEval wStar b : EReal))
      (WithLp.toLp 2 (t • x, (0 : StrongDual ℝ E))) yStar
    have hval : ((t * (yStar.fst - wStar) x : ℝ) : EReal) =
        (primalDualPairing E (WithLp.toLp 2 (t • x, (0 : StrongDual ℝ E))) yStar : EReal) -
          (primalLinearEval wStar (WithLp.toLp 2 (t • x, (0 : StrongDual ℝ E))) : EReal) := by
      simp only [primalDualPairing_apply, primalLinearEval_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        map_zero, add_zero, map_smul, smul_eq_mul, sub_apply, ← EReal.coe_sub]
      congr 1; ring
    exact (EReal.coe_lt_coe_iff.mpr ht).trans_le (hval.symm ▸ hle)

/-- Fenchel biconjugate of `primalHalfNormSq` at `simonsL bStar` equals `(1 / 2) * ‖bStar.snd‖²`. -/
theorem simonsBiconj_primalHalfNormSq_simonsL (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsBiconj (fun b ↦ (primalHalfNormSq b : EReal)) (simonsL bStar) =
      (((1 / 2 : ℝ) * ‖bStar.snd‖ ^ 2 : ℝ) : EReal) := by
  rw [simonsBiconj_apply]
  refine le_antisymm (iSup_le fun yStar ↦ ?_) ?_
  · rw [simonsConj_primalHalfNormSq]
    by_cases hsnd : yStar.snd = 0
    · rw [hsnd, TauCeti.erealIndicator_of_mem (mem_singleton 0), add_zero,
        primalDualPairing_simonsL, hsnd, zero_apply, add_zero, ← EReal.coe_sub]
      exact (le_iSup (fun wStar : StrongDual ℝ E ↦
        (((bStar.snd wStar - (1 / 2 : ℝ) * ‖wStar‖ ^ 2 : ℝ) : EReal))) yStar.fst).trans_eq
        (iSup_sub_half_norm_sq_eq bStar.snd)
    · rw [TauCeti.erealIndicator_of_notMem hsnd, EReal.coe_add_top, EReal.sub_top]
      exact bot_le
  · rw [← iSup_sub_half_norm_sq_eq bStar.snd]
    refine iSup_le fun wStar ↦ ?_
    have hle := le_iSup (fun yStar : PrimalDualProd (StrongDual ℝ E) ↦
      ((primalDualPairing (StrongDual ℝ E) yStar (simonsL bStar) : EReal) -
        simonsConj (fun b ↦ (primalHalfNormSq b : EReal)) yStar))
      (WithLp.toLp 2 (wStar, (0 : StrongDual ℝ (StrongDual ℝ E))))
    have hval : (((bStar.snd wStar - (1 / 2 : ℝ) * ‖wStar‖ ^ 2 : ℝ) : EReal)) =
        (primalDualPairing (StrongDual ℝ E)
          (WithLp.toLp 2 (wStar, (0 : StrongDual ℝ (StrongDual ℝ E)))) (simonsL bStar) : EReal) -
          simonsConj (fun b ↦ (primalHalfNormSq b : EReal))
            (WithLp.toLp 2 (wStar, (0 : StrongDual ℝ (StrongDual ℝ E)))) := by
      rw [simonsConj_primalHalfNormSq, primalDualPairing_simonsL]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd,
        TauCeti.erealIndicator_of_mem (mem_singleton (0 : StrongDual ℝ (StrongDual ℝ E))),
        add_zero, zero_apply, ← EReal.coe_sub]
    exact hval.le.trans hle

/-- Fenchel biconjugate of `dualShiftHalfNormSq bStar.fst` at `simonsL bStar` equals `0`. -/
theorem simonsBiconj_dualShiftHalfNormSq_simonsL (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsBiconj (fun b ↦ (dualShiftHalfNormSq bStar.fst b : EReal)) (simonsL bStar) = 0 := by
  rw [simonsBiconj_apply]
  refine le_antisymm (iSup_le fun yStar ↦ ?_) ?_
  · rw [simonsConj_dualShiftHalfNormSq]
    by_cases hfst : yStar.fst = 0
    · rw [hfst, TauCeti.erealIndicator_of_mem (mem_singleton 0), zero_add,
        primalDualPairing_simonsL, hfst, map_zero, zero_add, ← EReal.coe_sub, ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg ‖yStar.snd‖]
    · rw [TauCeti.erealIndicator_of_notMem hfst, EReal.top_add_coe, EReal.sub_top]
      exact bot_le
  · have hle := le_iSup (fun yStar : PrimalDualProd (StrongDual ℝ E) ↦
      ((primalDualPairing (StrongDual ℝ E) yStar (simonsL bStar) : EReal) -
        simonsConj (fun b ↦ (dualShiftHalfNormSq bStar.fst b : EReal)) yStar)) 0
    rw [simonsConj_dualShiftHalfNormSq, primalDualPairing_simonsL] at hle
    simpa using hle

/-- Fenchel biconjugate of `primalLinearEval wStar` at `simonsL bStar` equals `bStar.snd wStar`. -/
theorem simonsBiconj_primalLinearEval_simonsL (wStar : StrongDual ℝ E)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsBiconj (fun b ↦ (primalLinearEval wStar b : EReal)) (simonsL bStar) =
      ((bStar.snd wStar : ℝ) : EReal) := by
  rw [simonsBiconj_apply]
  refine le_antisymm (iSup_le fun yStar ↦ ?_) ?_
  · rw [simonsConj_primalLinearEval]
    by_cases hfst : yStar.fst = wStar
    · by_cases hsnd : yStar.snd = 0
      · rw [hfst, hsnd, TauCeti.erealIndicator_of_mem (mem_singleton wStar),
          TauCeti.erealIndicator_of_mem (mem_singleton 0), add_zero, sub_zero,
          primalDualPairing_simonsL, hfst, hsnd, zero_apply, add_zero]
      · rw [hfst, TauCeti.erealIndicator_of_mem (mem_singleton wStar),
          TauCeti.erealIndicator_of_notMem hsnd, zero_add, EReal.sub_top]
        exact bot_le
    · rw [TauCeti.erealIndicator_of_notMem hfst,
        EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot _ _), EReal.sub_top]
      exact bot_le
  · have hle := le_iSup (fun yStar : PrimalDualProd (StrongDual ℝ E) ↦
      ((primalDualPairing (StrongDual ℝ E) yStar (simonsL bStar) : EReal) -
        simonsConj (fun b ↦ (primalLinearEval wStar b : EReal)) yStar))
      (WithLp.toLp 2 (wStar, (0 : StrongDual ℝ (StrongDual ℝ E))))
    rw [simonsConj_primalLinearEval, primalDualPairing_simonsL] at hle
    simpa using hle

end ConjugateCalculations

/-! ### Simultaneous primal `n⁻¹`-approximation of finite biconjugate families -/

section FiniteFamilyApprox

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Simultaneous `n⁻¹`-approximation at `simonsL bStar`.** Given `f₀ ∈ PCLSC(B)`, a finite
family `f : Fin k → B → ℝ` of continuous convex functions, `n ≥ 1`, and `b* ∈ B*` at which all
biconjugates `f₀**(L̃ b*)` and `(f i)**(L̃ b*)` are finite, there exists `b ∈ B` simultaneously
satisfying `f₀(b) ≤ f₀**(L̃ b*) + n⁻¹` and `fᵢ(b) ≤ (fᵢ)**(L̃ b*) + n⁻¹` for every `i : Fin k`. -/
theorem exists_forall_le_simonsBiconj_simonsL_add_inv {k : ℕ} {f₀ : PrimalDualProd E → EReal}
    (hf₀ : IsPCLSC f₀) {f : Fin k → PrimalDualProd E → ℝ} (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_cont : ∀ i, Continuous (f i)) {n : ℕ} (hn : 1 ≤ n)
    (bStar : PrimalDualProd (StrongDual ℝ E))
    (h0_top : simonsBiconj f₀ (simonsL bStar) ≠ ⊤)
    (h0_bot : simonsBiconj f₀ (simonsL bStar) ≠ ⊥)
    (hi : ∀ i : Fin k,
      simonsBiconj (fun b ↦ (f i b : EReal)) (simonsL bStar) ≠ ⊤ ∧
        simonsBiconj (fun b ↦ (f i b : EReal)) (simonsL bStar) ≠ ⊥) :
    ∃ b : PrimalDualProd E,
      f₀ b ≤ simonsBiconj f₀ (simonsL bStar) + (((n : ℝ)⁻¹ : ℝ) : EReal) ∧
        ∀ i : Fin k,
          ((f i b : ℝ) : EReal) ≤
            simonsBiconj (fun z ↦ (f i z : EReal)) (simonsL bStar) + (((n : ℝ)⁻¹ : ℝ) : EReal) := by
  set r₀ : ℝ := (simonsBiconj f₀ (simonsL bStar)).toReal
  have hr₀ : (r₀ : EReal) = simonsBiconj f₀ (simonsL bStar) := EReal.coe_toReal h0_top h0_bot
  let r : Fin k → ℝ := fun i ↦ (simonsBiconj (fun z ↦ (f i z : EReal)) (simonsL bStar)).toReal
  have hr (i : Fin k) :
      (r i : EReal) = simonsBiconj (fun z ↦ (f i z : EReal)) (simonsL bStar) :=
    EReal.coe_toReal (hi i).1 (hi i).2
  let g₀ : PrimalDualProd E → EReal := fun b ↦ f₀ b + ((-r₀ : ℝ) : EReal)
  let g : Fin k → PrimalDualProd E → ℝ := fun i b ↦ f i b - r i
  have hg₀_prop : TauCeti.IsProper g₀ := by
    obtain ⟨b₀, hb₀⟩ := hf₀.exists_ne_top
    exact TauCeti.isProper_iff.2
      ⟨fun b ↦ EReal.add_ne_bot_iff.2 ⟨hf₀.ne_bot b, EReal.coe_ne_bot (-r₀)⟩,
        b₀, EReal.add_ne_top hb₀ (EReal.coe_ne_top (-r₀))⟩
  have hg₀_conv : Convex ℝ {p : PrimalDualProd E × ℝ | g₀ p.1 ≤ p.2} := by
    rintro ⟨b₁, t₁⟩ h₁ ⟨b₂, t₂⟩ h₂ a b ha hb hab
    simp only [g₀, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at h₁ h₂ ⊢
    have h1' : f₀ b₁ ≤ ((t₁ + r₀ : ℝ) : EReal) := by
      have hadd := add_le_add h₁ (le_rfl : (r₀ : EReal) ≤ r₀)
      rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero,
        ← EReal.coe_add] at hadd
    have h2' : f₀ b₂ ≤ ((t₂ + r₀ : ℝ) : EReal) := by
      have hadd := add_le_add h₂ (le_rfl : (r₀ : EReal) ≤ r₀)
      rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero,
        ← EReal.coe_add] at hadd
    have hconv := hf₀.convex_epigraph
      (show (b₁, t₁ + r₀) ∈ {p : PrimalDualProd E × ℝ | f₀ p.1 ≤ p.2} from h1')
      (show (b₂, t₂ + r₀) ∈ {p : PrimalDualProd E × ℝ | f₀ p.1 ≤ p.2} from h2') ha hb hab
    change f₀ (a • b₁ + b • b₂) ≤ ((a * (t₁ + r₀) + b * (t₂ + r₀) : ℝ) : EReal) at hconv
    have hr_comb : a * (t₁ + r₀) + b * (t₂ + r₀) = a * t₁ + b * t₂ + r₀ := by
      calc a * (t₁ + r₀) + b * (t₂ + r₀)
          = a * t₁ + b * t₂ + (a + b) * r₀ := by ring
        _ = a * t₁ + b * t₂ + r₀ := by rw [hab, one_mul]
    rw [hr_comb, EReal.coe_add] at hconv
    have hadd := add_le_add hconv (le_rfl : ((-r₀ : ℝ) : EReal) ≤ (-r₀ : ℝ))
    rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at hadd
  have hg₀_lsc : LowerSemicontinuous g₀ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    have heq : g₀ ⁻¹' Iic y = f₀ ⁻¹' Iic (y - ((-r₀ : ℝ) : EReal)) := by
      ext b; simp only [g₀, mem_preimage, mem_Iic]
      cases hb : f₀ b with
      | bot | top =>
        cases y with
        | bot | top => simp
        | coe t => rw [← EReal.coe_sub]; simp
      | coe s =>
        cases y with
        | bot | top => simp
        | coe t => norm_cast; constructor <;> intro hle <;> linarith
    exact heq ▸ (lowerSemicontinuous_iff_isClosed_preimage.1 hf₀.lowerSemicontinuous) _
  have hg_conv (i : Fin k) : ConvexOn ℝ univ (g i) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have h := (hf_conv i).2 (mem_univ x) (mem_univ y) ha hb hab
      have hri : a * r i + b * r i = r i := by rw [← add_mul, hab, one_mul]
      simp only [g, smul_eq_mul] at h ⊢; linarith⟩
  have hg_cont (i : Fin k) : Continuous (g i) := (hf_cont i).sub continuous_const
  have hε : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨b, hb₀, hbi⟩ := Convex.exists_forall_le_fenchelBiconjugate_pair_add_pos
    (primalDualPairing E) (primalDualPairing (StrongDual ℝ E))
    (primalDualDualEquiv E).toLinearEquiv
    (fun x y ↦ (primalDualDualEquiv_apply y x).symm)
    hg₀_prop hg₀_conv hg₀_lsc hg_conv hg_cont (simonsL bStar) hε
  have hg₀_biconj : simonsBiconj g₀ (simonsL bStar) = 0 := by
    dsimp only [g₀]
    rw [simonsBiconj_add_const, ← hr₀, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  rw [← simonsConj_def (E := E), ← simonsBiconj_def, hg₀_biconj, zero_add] at hb₀
  refine ⟨b, ?_, fun i ↦ ?_⟩
  · have hadd := add_le_add hb₀ (le_rfl : (r₀ : EReal) ≤ r₀)
    have hsum : g₀ b + (r₀ : EReal) = f₀ b := by
      dsimp only [g₀]
      rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
    rwa [hsum, add_comm (((n : ℝ)⁻¹ : ℝ) : EReal), hr₀] at hadd
  · have hi_b := hbi i
    rw [← simonsConj_def (E := E), ← simonsBiconj_def] at hi_b
    have hshift :
        (fun w ↦ (g i w : EReal)) = fun w ↦ (f i w : EReal) + ((-r i : ℝ) : EReal) := by
      ext w; dsimp only [g]; rw [← EReal.coe_add, sub_eq_add_neg]
    rw [hshift, simonsBiconj_add_const, ← hr i, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,
      zero_add] at hi_b
    have hreal : g i b ≤ (n : ℝ)⁻¹ := EReal.coe_le_coe_iff.mp hi_b
    rw [← hr i, ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [g] at hreal
    linarith

/-- Real-valued version of `exists_forall_le_simonsBiconj_simonsL_add_inv` for the finite family
`f : Fin k → PrimalDualProd E → ℝ`. -/
theorem exists_forall_le_toReal_simonsBiconj_simonsL_add_inv {k : ℕ}
    {f₀ : PrimalDualProd E → EReal} (hf₀ : IsPCLSC f₀)
    {f : Fin k → PrimalDualProd E → ℝ} (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_cont : ∀ i, Continuous (f i)) {n : ℕ} (hn : 1 ≤ n)
    (bStar : PrimalDualProd (StrongDual ℝ E))
    (h0_top : simonsBiconj f₀ (simonsL bStar) ≠ ⊤)
    (h0_bot : simonsBiconj f₀ (simonsL bStar) ≠ ⊥)
    (hi : ∀ i : Fin k,
      simonsBiconj (fun b ↦ (f i b : EReal)) (simonsL bStar) ≠ ⊤ ∧
        simonsBiconj (fun b ↦ (f i b : EReal)) (simonsL bStar) ≠ ⊥) :
    ∃ b : PrimalDualProd E,
      f₀ b ≤ simonsBiconj f₀ (simonsL bStar) + (((n : ℝ)⁻¹ : ℝ) : EReal) ∧
        ∀ i : Fin k,
          f i b ≤ (simonsBiconj (fun z ↦ (f i z : EReal)) (simonsL bStar)).toReal + (n : ℝ)⁻¹ := by
  obtain ⟨b, hb₀, hbi⟩ :=
    exists_forall_le_simonsBiconj_simonsL_add_inv hf₀ hf_conv hf_cont hn bStar h0_top h0_bot hi
  refine ⟨b, hb₀, fun i ↦ ?_⟩
  have hle := hbi i
  rw [← EReal.coe_toReal (hi i).1 (hi i).2, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact hle

end FiniteFamilyApprox

/-! ### The norm $\times\ w(E^{**}, E^*)$ topology $\mathcal{T}_{\mathcal{NW}}$ on $B^*$ -/

section TnwTopology

/-- The $\mathcal{T}_{\mathcal{NW}}$ topology on `PrimalDualProd (StrongDual ℝ E)`: the product
of the dual norm topology on `StrongDual ℝ E` and the weak-$*$ topology $w(E^{**}, E^*)$ on
`WeakDual ℝ (StrongDual ℝ E)`. -/
@[instance_reducible]
def tnwTopology (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    TopologicalSpace (PrimalDualProd (StrongDual ℝ E)) :=
  TopologicalSpace.induced (fun bStar ↦ (bStar.fst, StrongDual.toWeakDual bStar.snd))
    instTopologicalSpaceProd

theorem tnwTopology_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    tnwTopology E =
      TopologicalSpace.induced (fun bStar ↦ (bStar.fst, StrongDual.toWeakDual bStar.snd))
        instTopologicalSpaceProd :=
  (rfl)

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Filter convergence in `tnwTopology E` is equivalent to norm convergence of first coordinates and
$w(E^{**}, E^*)$ convergence of second coordinates. -/
theorem tendsto_tnwTopology_iff {ι : Type*} {u : ι → PrimalDualProd (StrongDual ℝ E)}
    {l : Filter ι} {bStar : PrimalDualProd (StrongDual ℝ E)} :
    Tendsto u l (@nhds _ (tnwTopology E) bStar) ↔
      Tendsto (fun i ↦ (u i).fst) l (𝓝 bStar.fst) ∧
        Tendsto (fun i ↦ StrongDual.toWeakDual (u i).snd) l
          (𝓝 (StrongDual.toWeakDual bStar.snd)) := by
  rw [tnwTopology_def, nhds_induced, tendsto_comap_iff]
  exact Prod.tendsto_iff
    (fun i ↦ ((u i).fst, StrongDual.toWeakDual (u i).snd))
    (bStar.fst, StrongDual.toWeakDual bStar.snd)

/-- Coordinatewise characterization of convergence in `tnwTopology E`:
`‖(u i).fst - b*.fst‖ → 0` and `(u i).snd w* → b*.snd w*` for every `w* : StrongDual ℝ E`. -/
theorem tendsto_tnwTopology_iff_norm_and_eval {ι : Type*} {u : ι → PrimalDualProd (StrongDual ℝ E)}
    {l : Filter ι} {bStar : PrimalDualProd (StrongDual ℝ E)} :
    Tendsto u l (@nhds _ (tnwTopology E) bStar) ↔
      Tendsto (fun i ↦ ‖(u i).fst - bStar.fst‖) l (𝓝 0) ∧
        ∀ wStar : StrongDual ℝ E, Tendsto (fun i ↦ (u i).snd wStar) l (𝓝 (bStar.snd wStar)) := by
  rw [tendsto_tnwTopology_iff, tendsto_iff_norm_sub_tendsto_zero,
    tendsto_iff_forall_eval_tendsto_topDualPairing]
  rfl

/-- Characterization of `simonsL (b i) → b*` in `tnwTopology E`:
`‖(b i).snd - b*.fst‖ → 0` and `StrongDual.toWeakDual (inclusionInDoubleDual ℝ E (b i).fst) →
StrongDual.toWeakDual b*.snd`. -/
theorem tendsto_simonsL_tnwTopology_iff {ι : Type*} {b : ι → PrimalDualProd E} {l : Filter ι}
    {bStar : PrimalDualProd (StrongDual ℝ E)} :
    Tendsto (fun i ↦ simonsL (b i)) l (@nhds _ (tnwTopology E) bStar) ↔
      Tendsto (fun i ↦ ‖(b i).snd - bStar.fst‖) l (𝓝 0) ∧
        Tendsto
          (fun i ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ E (b i).fst)) l
          (𝓝 (StrongDual.toWeakDual bStar.snd)) := by
  rw [tendsto_tnwTopology_iff]
  simp only [simonsL_fst, simonsL_snd]
  rw [tendsto_iff_norm_sub_tendsto_zero]

end TnwTopology

/-! ### Biconjugate approximation net theorem -/

section BiconjugateNetTheorem

universe u

private lemma exists_b_of_finset_pnat {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : PrimalDualProd E → EReal} (hf₀ : IsPCLSC f₀)
    (bStar : PrimalDualProd (StrongDual ℝ E))
    (h0_top : simonsBiconj f₀ (simonsL bStar) ≠ ⊤)
    (h0_bot : simonsBiconj f₀ (simonsL bStar) ≠ ⊥)
    (W : Finset (StrongDual ℝ E)) (n : ℕ+) :
    ∃ b : PrimalDualProd E,
      f₀ b ≤ simonsBiconj f₀ (simonsL bStar) + (((n : ℕ) : ℝ)⁻¹ : EReal) ∧
        (1 / 2 : ℝ) * ‖b.fst‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖bStar.snd‖ ^ 2 + ((n : ℕ) : ℝ)⁻¹ ∧
        (1 / 2 : ℝ) * ‖b.snd - bStar.fst‖ ^ 2 ≤ ((n : ℕ) : ℝ)⁻¹ ∧
        ∀ wStar ∈ W, wStar b.fst ≤ bStar.snd wStar + ((n : ℕ) : ℝ)⁻¹ := by
  classical
  let e := W.equivFin
  let w : Fin W.card → StrongDual ℝ E := fun i ↦ (e.symm i).1
  let f : Fin (2 + W.card) → PrimalDualProd E → ℝ :=
    Fin.addCases (fun j : Fin 2 ↦ if j = 0 then primalHalfNormSq else dualShiftHalfNormSq bStar.fst)
      (fun i : Fin W.card ↦ primalLinearEval (w i))
  have hf_conv (i : Fin (2 + W.card)) : ConvexOn ℝ univ (f i) := by
    refine Fin.addCases (motive := fun idx ↦ ConvexOn ℝ univ (f idx)) ?_ ?_ i
    · intro j
      dsimp only [f]
      rw [Fin.addCases_left]
      fin_cases j
      · simpa using convexOn_primalHalfNormSq (E := E)
      · simpa using convexOn_dualShiftHalfNormSq bStar.fst
    · intro j
      dsimp only [f]
      rw [Fin.addCases_right]
      exact convexOn_primalLinearEval (w j)
  have hf_cont (i : Fin (2 + W.card)) : Continuous (f i) := by
    refine Fin.addCases (motive := fun idx ↦ Continuous (f idx)) ?_ ?_ i
    · intro j
      dsimp only [f]
      rw [Fin.addCases_left]
      fin_cases j
      · simpa using continuous_primalHalfNormSq (E := E)
      · simpa using continuous_dualShiftHalfNormSq bStar.fst
    · intro j
      dsimp only [f]
      rw [Fin.addCases_right]
      exact continuous_primalLinearEval (w j)
  have hi (i : Fin (2 + W.card)) :
      simonsBiconj (fun b ↦ (f i b : EReal)) (simonsL bStar) ≠ ⊤ ∧
        simonsBiconj (fun b ↦ (f i b : EReal)) (simonsL bStar) ≠ ⊥ := by
    refine Fin.addCases (motive := fun idx ↦
      simonsBiconj (fun b ↦ (f idx b : EReal)) (simonsL bStar) ≠ ⊤ ∧
        simonsBiconj (fun b ↦ (f idx b : EReal)) (simonsL bStar) ≠ ⊥) ?_ ?_ i
    · intro j
      dsimp only [f]
      rw [Fin.addCases_left]
      fin_cases j
      · change simonsBiconj (fun b ↦ (primalHalfNormSq b : EReal)) (simonsL bStar) ≠ ⊤ ∧
            simonsBiconj (fun b ↦ (primalHalfNormSq b : EReal)) (simonsL bStar) ≠ ⊥
        rw [simonsBiconj_primalHalfNormSq_simonsL]
        exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      · change
            simonsBiconj (fun b ↦ (dualShiftHalfNormSq bStar.fst b : EReal)) (simonsL bStar) ≠ ⊤ ∧
            simonsBiconj (fun b ↦ (dualShiftHalfNormSq bStar.fst b : EReal)) (simonsL bStar) ≠ ⊥
        rw [simonsBiconj_dualShiftHalfNormSq_simonsL]
        exact ⟨EReal.zero_ne_top, EReal.zero_ne_bot⟩
    · intro j
      dsimp only [f]
      rw [Fin.addCases_right, simonsBiconj_primalLinearEval_simonsL]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  obtain ⟨b, hb₀, hbi⟩ := exists_forall_le_toReal_simonsBiconj_simonsL_add_inv hf₀ hf_conv hf_cont
    n.pos bStar h0_top h0_bot hi
  refine ⟨b, hb₀, ?_, ?_, fun wStar hwStar ↦ ?_⟩
  · have h0 := hbi (Fin.castAdd W.card 0)
    dsimp only [f] at h0
    rw [Fin.addCases_left] at h0
    change primalHalfNormSq b ≤
        (simonsBiconj (fun z ↦ (primalHalfNormSq z : EReal)) (simonsL bStar)).toReal +
          ((n : ℕ) : ℝ)⁻¹ at h0
    rw [simonsBiconj_primalHalfNormSq_simonsL, EReal.toReal_coe, primalHalfNormSq_apply] at h0
    exact h0
  · have h1 := hbi (Fin.castAdd W.card 1)
    dsimp only [f] at h1
    rw [Fin.addCases_left] at h1
    change dualShiftHalfNormSq bStar.fst b ≤
        (simonsBiconj (fun z ↦ (dualShiftHalfNormSq bStar.fst z : EReal))
          (simonsL bStar)).toReal + ((n : ℕ) : ℝ)⁻¹ at h1
    rw [simonsBiconj_dualShiftHalfNormSq_simonsL, EReal.toReal_zero, zero_add,
      dualShiftHalfNormSq_apply] at h1
    exact h1
  · have hj := hbi (Fin.natAdd 2 (e ⟨wStar, hwStar⟩))
    dsimp only [f] at hj
    rw [Fin.addCases_right, simonsBiconj_primalLinearEval_simonsL, EReal.toReal_coe,
      primalLinearEval_apply] at hj
    have hw_eq : w (e ⟨wStar, hwStar⟩) = wStar := by simp [w, e]
    rwa [hw_eq] at hj

/-- **Biconjugate approximation net theorem.** Let `E` be a real normed space, `f₀ ∈ PCLSC(B)`,
and `b* = (z*, z**) ∈ B*` satisfy `f₀**(L̃ b*) ∈ ℝ`. Then there exists a nonempty directed set
`(D, ≤)` and a net `b : D → B` satisfying:
* `limsup_α f₀(b_α) ≤ f₀**(L̃ b*)`,
* `limsup ‖(b_α).fst‖² ≤ ‖b*.snd‖²` and `limsup ‖(b_α).fst‖ ≤ ‖b*.snd‖`,
* `‖(b_α).snd - b*.fst‖ → 0` and `(b_α).fst^ → b*.snd` in `w(E**, E*)`,
* `L(b_α) → b*` in `tnwTopology E`,
* `limsup ‖b_α‖ ≤ ‖b*‖` and `q(b_α) → q̃(b*)`. -/
theorem exists_net_simonsBiconj_simonsL {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : PrimalDualProd E → EReal} (hf₀ : IsPCLSC f₀)
    (bStar : PrimalDualProd (StrongDual ℝ E))
    (h0_top : simonsBiconj f₀ (simonsL bStar) ≠ ⊤)
    (h0_bot : simonsBiconj f₀ (simonsL bStar) ≠ ⊥) :
    ∃ (D : Type u) (_ : Preorder D) (_ : IsDirected D (· ≤ ·)) (_ : Nonempty D)
      (b : D → PrimalDualProd E),
      Filter.limsup (fun α ↦ f₀ (b α)) Filter.atTop ≤ simonsBiconj f₀ (simonsL bStar) ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun α ↦ ‖(b α).fst‖ ^ 2) ∧
        Filter.limsup (fun α ↦ ‖(b α).fst‖ ^ 2) Filter.atTop ≤ ‖bStar.snd‖ ^ 2 ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun α ↦ ‖(b α).fst‖) ∧
        Filter.limsup (fun α ↦ ‖(b α).fst‖) Filter.atTop ≤ ‖bStar.snd‖ ∧
        Filter.Tendsto (fun α ↦ ‖(b α).snd - bStar.fst‖) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto
          (fun α ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ E (b α).fst))
          Filter.atTop (𝓝 (StrongDual.toWeakDual bStar.snd)) ∧
        Filter.Tendsto (fun α ↦ simonsL (b α)) Filter.atTop (@nhds _ (tnwTopology E) bStar) ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun α ↦ ‖b α‖) ∧
        Filter.limsup (fun α ↦ ‖b α‖) Filter.atTop ≤ ‖bStar‖ ∧
        Filter.Tendsto (fun α ↦ simonsQ (b α)) Filter.atTop (𝓝 (simonsQ bStar)) := by
  classical
  let D := Finset (StrongDual ℝ E) × ℕ+
  let Wsym : Finset (StrongDual ℝ E) → Finset (StrongDual ℝ E) :=
    fun W ↦ W ∪ W.image (- ·) ∪ {bStar.fst, -bStar.fst}
  have hspec (α : D) :=
    exists_b_of_finset_pnat hf₀ bStar h0_top h0_bot (Wsym α.1) α.2
  let b : D → PrimalDualProd E := fun α ↦ Classical.choose (hspec α)
  have hb_f₀ (α : D) :
      f₀ (b α) ≤ simonsBiconj f₀ (simonsL bStar) + (((α.2 : ℕ) : ℝ)⁻¹ : EReal) :=
    (Classical.choose_spec (hspec α)).1
  have hb_fst (α : D) :
      (1 / 2 : ℝ) * ‖(b α).fst‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖bStar.snd‖ ^ 2 + ((α.2 : ℕ) : ℝ)⁻¹ :=
    (Classical.choose_spec (hspec α)).2.1
  have hb_snd (α : D) :
      (1 / 2 : ℝ) * ‖(b α).snd - bStar.fst‖ ^ 2 ≤ ((α.2 : ℕ) : ℝ)⁻¹ :=
    (Classical.choose_spec (hspec α)).2.2.1
  have hb_lin (α : D) {wStar : StrongDual ℝ E} (hw : wStar ∈ Wsym α.1) :
      wStar (b α).fst ≤ bStar.snd wStar + ((α.2 : ℕ) : ℝ)⁻¹ :=
    (Classical.choose_spec (hspec α)).2.2.2 wStar hw
  have hinv_le (n₀ : ℕ+) : ∀ᶠ α : D in Filter.atTop, ((α.2 : ℕ) : ℝ)⁻¹ ≤ ((n₀ : ℕ) : ℝ)⁻¹ :=
    Filter.eventually_atTop.mpr ⟨(∅, n₀), fun α hα ↦ by
      have hn : (n₀ : ℕ) ≤ (α.2 : ℕ) := hα.2
      exact inv_anti₀ (Nat.cast_pos.mpr n₀.pos) (Nat.cast_le.mpr hn)⟩
  have hinv_tendsto : Filter.Tendsto (fun α : D ↦ ((α.2 : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := exists_pnat_inv_lt hε
    refine ⟨(∅, n₀), fun α hα ↦ ?_⟩
    have hn : (n₀ : ℕ) ≤ (α.2 : ℕ) := hα.2
    have hpos : (0 : ℝ) < ((α.2 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr α.2.pos)
    have hle : ((α.2 : ℕ) : ℝ)⁻¹ ≤ ((n₀ : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr n₀.pos) (Nat.cast_le.mpr hn)
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact hle.trans_lt hn₀
  have hf₀_limsup :
      Filter.limsup (fun α ↦ f₀ (b α)) Filter.atTop ≤ simonsBiconj f₀ (simonsL bStar) := by
    set r₀ : ℝ := (simonsBiconj f₀ (simonsL bStar)).toReal
    have hr₀ : (r₀ : EReal) = simonsBiconj f₀ (simonsL bStar) := EReal.coe_toReal h0_top h0_bot
    have hfor :
        ∀ ε > 0, Filter.limsup (fun α ↦ f₀ (b α)) Filter.atTop ≤ ((r₀ + ε : ℝ) : EReal) := by
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := exists_pnat_inv_lt hε
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hinv_le n₀] with α hα
      have hα_le : ((α.2 : ℕ) : ℝ)⁻¹ ≤ ε := hα.trans hn₀.le
      calc f₀ (b α) ≤ simonsBiconj f₀ (simonsL bStar) + (((α.2 : ℕ) : ℝ)⁻¹ : EReal) := hb_f₀ α
        _ = (r₀ : EReal) + (((α.2 : ℕ) : ℝ)⁻¹ : EReal) := by rw [hr₀]
        _ ≤ (r₀ : EReal) + (ε : EReal) :=
          add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hα_le)
        _ = ((r₀ + ε : ℝ) : EReal) := by rw [← EReal.coe_add]
    rw [← hr₀]
    cases hL : Filter.limsup (fun α ↦ f₀ (b α)) Filter.atTop with
    | bot => exact bot_le
    | top =>
      have h1 := hfor 1 zero_lt_one
      rw [hL] at h1
      exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := hfor ε hε
      rw [hL, EReal.coe_le_coe_iff] at h1
      exact h1
  have hfst_sq_all (α : D) : ‖(b α).fst‖ ^ 2 ≤ ‖bStar.snd‖ ^ 2 + 2 * ((α.2 : ℕ) : ℝ)⁻¹ := by
    linarith [hb_fst α]
  have hfst_sq_bdd :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun α ↦ ‖(b α).fst‖ ^ 2) := by
    refine Filter.isBoundedUnder_of ⟨‖bStar.snd‖ ^ 2 + 2, fun α ↦ ?_⟩
    have h1 : ((α.2 : ℕ) : ℝ)⁻¹ ≤ 1 := by
      have hge1 : (1 : ℝ) ≤ (α.2 : ℕ) := by exact_mod_cast α.2.pos
      exact inv_le_one_of_one_le₀ hge1
    linarith [hfst_sq_all α]
  have hfst_sq_cobdd :
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun α ↦ ‖(b α).fst‖ ^ 2) :=
    (Filter.isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun α ↦ sq_nonneg _⟩).isCoboundedUnder_le
  have hfst_sq_limsup :
      Filter.limsup (fun α ↦ ‖(b α).fst‖ ^ 2) Filter.atTop ≤ ‖bStar.snd‖ ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n₀, hn₀⟩ := exists_pnat_inv_lt (half_pos hε)
    refine Filter.limsup_le_of_le hfst_sq_cobdd ?_
    filter_upwards [hinv_le n₀] with α hα
    have hα_le : 2 * ((α.2 : ℕ) : ℝ)⁻¹ ≤ ε := by linarith
    linarith [hfst_sq_all α]
  have hfst_bdd :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun α ↦ ‖(b α).fst‖) := by
    refine Filter.isBoundedUnder_of ⟨‖bStar.snd‖ + 2, fun α ↦ ?_⟩
    have h1 : ((α.2 : ℕ) : ℝ)⁻¹ ≤ 1 := by
      have hge1 : (1 : ℝ) ≤ (α.2 : ℕ) := by exact_mod_cast α.2.pos
      exact inv_le_one_of_one_le₀ hge1
    have hsq : ‖(b α).fst‖ ^ 2 ≤ (‖bStar.snd‖ + 2) ^ 2 := by
      nlinarith [hfst_sq_all α, norm_nonneg bStar.snd]
    nlinarith [norm_nonneg (b α).fst, norm_nonneg bStar.snd]
  have hfst_cobdd :
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun α ↦ ‖(b α).fst‖) :=
    (Filter.isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun α ↦ norm_nonneg _⟩).isCoboundedUnder_le
  have hfst_limsup :
      Filter.limsup (fun α ↦ ‖(b α).fst‖) Filter.atTop ≤ ‖bStar.snd‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n₀, hn₀⟩ := exists_pnat_inv_lt (half_pos (sq_pos_of_pos hε))
    refine Filter.limsup_le_of_le hfst_cobdd ?_
    filter_upwards [hinv_le n₀] with α hα
    have hα_le : 2 * ((α.2 : ℕ) : ℝ)⁻¹ ≤ ε ^ 2 := by linarith
    have hsq : ‖(b α).fst‖ ^ 2 ≤ (‖bStar.snd‖ + ε) ^ 2 := by
      nlinarith [hfst_sq_all α, norm_nonneg bStar.snd]
    nlinarith [norm_nonneg (b α).fst, norm_nonneg bStar.snd]
  have hsnd_tendsto :
      Filter.Tendsto (fun α ↦ ‖(b α).snd - bStar.fst‖) Filter.atTop (𝓝 0) := by
    have hsq_tendsto :
        Filter.Tendsto (fun α ↦ ‖(b α).snd - bStar.fst‖ ^ 2) Filter.atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hinv_tendsto.const_mul 2) (fun α ↦ sq_nonneg _) (fun α ↦ ?_)
      linarith [hb_snd α]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hweak_tendsto :
      Filter.Tendsto
        (fun α ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ E (b α).fst))
        Filter.atTop (𝓝 (StrongDual.toWeakDual bStar.snd)) := by
    rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
    intro wStar
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tendsto
      (Filter.Eventually.of_forall fun α ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (({wStar}, 1) : D)] with α hα
    have hw_in : wStar ∈ Wsym α.1 :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (hα.1 (Finset.mem_singleton_self wStar)))
    have hnegw_in : -wStar ∈ Wsym α.1 :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨wStar, hα.1 (Finset.mem_singleton_self wStar), rfl⟩))
    have h1 := hb_lin α hw_in
    have h2 := hb_lin α hnegw_in
    simp only [neg_apply, map_neg] at h2
    change ‖wStar (b α).fst - bStar.snd wStar‖ ≤ ((α.2 : ℕ) : ℝ)⁻¹
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  have htnw_tendsto :
      Filter.Tendsto (fun α ↦ simonsL (b α)) Filter.atTop (@nhds _ (tnwTopology E) bStar) :=
    (tendsto_simonsL_tnwTopology_iff).2 ⟨hsnd_tendsto, hweak_tendsto⟩
  have hq_tendsto :
      Filter.Tendsto (fun α ↦ simonsQ (b α)) Filter.atTop (𝓝 (simonsQ bStar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound (α : D) :
        ‖simonsQ (b α) - simonsQ bStar‖ ≤
          (‖bStar.snd‖ + 2) * ‖(b α).snd - bStar.fst‖ + ((α.2 : ℕ) : ℝ)⁻¹ := by
      rw [Real.norm_eq_abs, simonsQ_def, simonsQ_def]
      have hsplit :
          (b α).snd (b α).fst - bStar.snd bStar.fst =
            ((b α).snd - bStar.fst) (b α).fst + (bStar.fst (b α).fst - bStar.snd bStar.fst) := by
        simp only [sub_apply]; ring
      have h1 : |((b α).snd - bStar.fst) (b α).fst| ≤
          ‖(b α).snd - bStar.fst‖ * (‖bStar.snd‖ + 2) := by
        have hop := ((b α).snd - bStar.fst).le_opNorm (b α).fst
        rw [Real.norm_eq_abs] at hop
        have hfst_le : ‖(b α).fst‖ ≤ ‖bStar.snd‖ + 2 := by
          have h1 : ((α.2 : ℕ) : ℝ)⁻¹ ≤ 1 := by
            have hge1 : (1 : ℝ) ≤ (α.2 : ℕ) := by exact_mod_cast α.2.pos
            exact inv_le_one_of_one_le₀ hge1
          have hsq : ‖(b α).fst‖ ^ 2 ≤ (‖bStar.snd‖ + 2) ^ 2 := by
            nlinarith [hfst_sq_all α, norm_nonneg bStar.snd]
          nlinarith [norm_nonneg (b α).fst, norm_nonneg bStar.snd]
        exact hop.trans (mul_le_mul_of_nonneg_left hfst_le (norm_nonneg _))
      have h2 : |bStar.fst (b α).fst - bStar.snd bStar.fst| ≤ ((α.2 : ℕ) : ℝ)⁻¹ := by
        have hpos_mem : bStar.fst ∈ Wsym α.1 :=
          Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        have hneg_mem : -bStar.fst ∈ Wsym α.1 :=
          Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have ha := hb_lin α hpos_mem
        have hb := hb_lin α hneg_mem
        simp only [neg_apply, map_neg] at hb
        rw [abs_sub_le_iff]
        exact ⟨by linarith, by linarith⟩
      calc |(b α).snd (b α).fst - bStar.snd bStar.fst|
          = |((b α).snd - bStar.fst) (b α).fst + (bStar.fst (b α).fst - bStar.snd bStar.fst)| :=
            by rw [hsplit]
        _ ≤ |((b α).snd - bStar.fst) (b α).fst| + |bStar.fst (b α).fst - bStar.snd bStar.fst| :=
            abs_add_le _ _
        _ ≤ ‖(b α).snd - bStar.fst‖ * (‖bStar.snd‖ + 2) + ((α.2 : ℕ) : ℝ)⁻¹ :=
            add_le_add h1 h2
        _ = (‖bStar.snd‖ + 2) * ‖(b α).snd - bStar.fst‖ + ((α.2 : ℕ) : ℝ)⁻¹ := by ring
    have hrhs_tendsto :
        Filter.Tendsto
          (fun α : D ↦ (‖bStar.snd‖ + 2) * ‖(b α).snd - bStar.fst‖ + ((α.2 : ℕ) : ℝ)⁻¹)
          Filter.atTop (𝓝 0) := by
      simpa using (hsnd_tendsto.const_mul (‖bStar.snd‖ + 2)).add hinv_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tendsto
      (fun α ↦ norm_nonneg _) hbound
  have hsnd_norm_sq_tendsto :
      Filter.Tendsto (fun α ↦ ‖(b α).snd‖ ^ 2) Filter.atTop (𝓝 (‖bStar.fst‖ ^ 2)) := by
    have hsnd_lim : Filter.Tendsto (fun α ↦ (b α).snd) Filter.atTop (𝓝 bStar.fst) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hsnd_tendsto
    exact hsnd_lim.norm.pow 2
  have hnorm_ev (ε : ℝ) (hε : 0 < ε) : ∀ᶠ α : D in Filter.atTop, ‖b α‖ ≤ ‖bStar‖ + ε := by
    have hfst_ev : ∀ᶠ α : D in Filter.atTop, ‖(b α).fst‖ ^ 2 ≤ ‖bStar.snd‖ ^ 2 + ε ^ 2 / 2 := by
      obtain ⟨n₀, hn₀⟩ := exists_pnat_inv_lt (show 0 < ε ^ 2 / 4 by positivity)
      filter_upwards [hinv_le n₀] with α hα
      linarith [hfst_sq_all α]
    have hsnd_ev : ∀ᶠ α : D in Filter.atTop, ‖(b α).snd‖ ^ 2 ≤ ‖bStar.fst‖ ^ 2 + ε ^ 2 / 2 := by
      have hlt : ‖bStar.fst‖ ^ 2 < ‖bStar.fst‖ ^ 2 + ε ^ 2 / 2 :=
        lt_add_of_pos_right _ (by positivity)
      exact ((tendsto_order.1 hsnd_norm_sq_tendsto).2 _ hlt).mono fun α h ↦ h.le
    filter_upwards [hfst_ev, hsnd_ev] with α h1 h2
    have hbstar_sq : ‖bStar‖ ^ 2 = ‖bStar.fst‖ ^ 2 + ‖bStar.snd‖ ^ 2 :=
      norm_sq_primalDualProd bStar
    have hsq : ‖b α‖ ^ 2 ≤ (‖bStar‖ + ε) ^ 2 := by
      rw [norm_sq_primalDualProd (b α)]
      nlinarith [norm_nonneg bStar, hbstar_sq]
    nlinarith [norm_nonneg (b α), norm_nonneg bStar]
  have hnorm_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun α ↦ ‖b α‖) :=
    Filter.isBoundedUnder_of_eventually_le (hnorm_ev 1 zero_lt_one)
  have hnorm_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun α ↦ ‖b α‖) :=
    (Filter.isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun α ↦ norm_nonneg _⟩).isCoboundedUnder_le
  have hnorm_limsup : Filter.limsup (fun α ↦ ‖b α‖) Filter.atTop ≤ ‖bStar‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact Filter.limsup_le_of_le hnorm_cobdd (hnorm_ev ε hε)
  refine ⟨D, inferInstance, inferInstance, ⟨(∅, 1)⟩, b, hf₀_limsup, hfst_sq_bdd, hfst_sq_limsup,
    hfst_bdd, hfst_limsup, hsnd_tendsto, hweak_tendsto, htnw_tendsto, hnorm_bdd, hnorm_limsup,
    hq_tendsto⟩

end BiconjugateNetTheorem

end Papers.arxiv_2407_00479
end
end
