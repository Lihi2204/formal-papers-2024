module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.MonodromyResonantSplitting
public import Papers.arxiv_2405_14593.MonodromyResonance

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monodromy Eigenvalue Asymptotics and Resonance Errata

Repaired versions and compiling counterexamples for Theorem `\ref{prop:eigenvalues_monodromy}` of
Section 3.2 in `arXiv:2405.14593v1` (compiled `Averaged.tex`, Sections 3.2 and 5.2), together with
eigenvalue bridge estimates shared with the stability corollary and refined bounds.

## Main declarations

* `exclZero`, `exclRes`: exclusion neighborhoods `I_{\pm,\nu}^{(0)}(\delta)` around
  `\frac{m}{2} \pm C_0 \delta` (using `C0True`) and `I_\nu^{(k)}(\delta)` around
  `\hat{\Gamma}_0^{(k)}`.
* `prop_eigenvalues_monodromy_near_zero`: full `O(\delta^{3/2})` monodromy eigenvalue approximation
  near `k = 0` (`\sigma_0 \le 0.12`) with no resonant exclusions.
* `prop_eigenvalues_monodromy_repaired`: `O(\delta^{3/2})` monodromy eigenvalue approximation
  everywhere on `\sigma_0 \le 0.12` and outside `c \delta^{1/2}` neighborhoods of
  `\hat{\Gamma}_0^{(1,2)}`.
* `erratum_prop_eigenvalues_monodromy_resonance`: compiling `k = 1, 2` resonant counterexamples
  (`c_1 = 2`, `c_2 = 0.1`) and fixed `s_0 = \hat{\Gamma}_0^{(1)}` counterexample (`c_1' = 1`)
  refuting Theorem `\ref{prop:eigenvalues_monodromy}` without resonant exclusions.

## Source correspondence

- Compiled source `Averaged.tex` (`arXiv:2405.14593v1`), Section 3.2 (L1110–1129) and Section
  5.2.3 (L3482–3564).

## Formalization notes

- Because Lemma `\ref{lem:trace_fondamental_matrix}` fails at `O(\delta^2)` near `k = 1, 2`
  parametric resonances (`Averaged.tex` L3448–3467), Theorem `\ref{prop:eigenvalues_monodromy}`
  requires excluding `O(\delta^{1/2})` neighborhoods of `\hat{\Gamma}_0^{(1,2)}`.
-/

public section

namespace Papers.arxiv_2405_14593

open Real Filter Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

/-! ### Section 1: Eigenvalue Bridge and `[0.11, 0.495]` Elliptic Phase Bounds -/

/-- Zeroth-order elliptic monodromy phase
`\phi_0(\sigma) = \frac{\pi}{2} \frac{-\mathbf{a}(\sigma)}{1 + 2\sigma}`. -/
noncomputable def phi0Circ (σ : ℝ) : ℝ := (Real.pi / 2) * (-aCirc σ) / (1 + 2 * σ)

/-- Near-parabolic exclusion set `I_{\pm,\nu}^{(0)}(\delta)` around `\frac{m}{2} \pm C_0 \delta`
using `C0True`. -/
def exclZero (C ν d σ : ℝ) : Prop :=
  |σ - (mResonance / 2 + C0True * d)| ≤ C * d ^ ν ∨
    |σ - (mResonance / 2 - C0True * d)| ≤ C * d ^ ν

/-- Resonant exclusion set `I_\nu^{(k)}(\delta)` around `\hat{\Gamma}_0^{(k)}` (`k = 1, 2`). -/
def exclRes (k : ℕ) (C ν d σ : ℝ) : Prop :=
  |σ - (if k = 1 then hatGamma0_1 else hatGamma0_2)| ≤ C * d ^ ((1 + ν) / 2)

lemma phi0Circ_def (σ : ℝ) : phi0Circ σ = (Real.pi / 2) * (-aCirc σ) / (1 + 2 * σ) := by rfl

lemma exclZero_def (C ν d σ : ℝ) :
    exclZero C ν d σ =
      (|σ - (mResonance / 2 + C0True * d)| ≤ C * d ^ ν ∨
        |σ - (mResonance / 2 - C0True * d)| ≤ C * d ^ ν) := by rfl

lemma exclRes_def (k : ℕ) (C ν d σ : ℝ) :
    exclRes k C ν d σ =
      (|σ - (if k = 1 then hatGamma0_1 else hatGamma0_2)| ≤ C * d ^ ((1 + ν) / 2)) := by rfl

lemma hatMcal_neg_of_mem_11_495 {σ d : ℝ} (hσ : σ ∈ Set.Icc (0.11 : ℝ) 0.495)
    (hd : d ∈ Set.Icc 0 deltaMax) :
    aDeltaPlus σ d < 0 ∧ aDeltaMinus σ d < 0 ∧ hatMcal σ d < 0 := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have ha_neg : aCirc σ ≤ -1.002 := by
    rw [aCirc_def]; nlinarith [hσ.1, hσ.2]
  have hb_bd : |bCirc σ| ≤ 8 := bCirc_abs_le (σ := σ) ⟨by linarith [hσ.1], hσ.2⟩
  have hfac : 1 ≤ 1 + U2_00 / 2 * d := by rw [U2_00_def]; nlinarith [hd.1]
  have hprod : aCirc σ * (1 + U2_00 / 2 * d) ≤ -1.002 := by nlinarith [ha_neg, hfac]
  have h1 (sgn : ℝ) (hsgn : |sgn| = 1) : aDelta sgn σ d < 0 := by
    have hbd : |sgn * (5 * U2_10 / 3) * d * bCirc σ| ≤ 8 * d := by
      rw [abs_mul, abs_mul, abs_mul, hsgn, one_mul,
        abs_of_pos (by rw [U2_10_def]; positivity), abs_of_nonneg hd.1, U2_10_def]
      nlinarith [abs_le.mp hb_bd, hd.1]
    rw [aDelta_def]; linarith [(abs_le.mp hbd).2, hd.1, hd_lt, hprod]
  have hp := h1 1 (by norm_num); rw [aDelta_one] at hp
  have hm := h1 (-1) (by norm_num); rw [aDelta_neg_one] at hm
  exact ⟨hp, hm, by rw [hatMcal_def]; nlinarith⟩

lemma abs_distPiNat_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |distPiNat x - distPiNat y| ≤ |x - y| := by
  obtain ⟨⟨kx, hkx⟩, hlex, _⟩ := rem_mathbfL hx
  obtain ⟨⟨ky, hky⟩, hley, _⟩ := rem_mathbfL hy
  have h1 : distPiNat x - distPiNat y ≤ |x - y| := by
    have hdx := hlex ky
    have hsub := abs_sub_abs_le_abs_sub (x - (ky : ℝ) * Real.pi) (y - (ky : ℝ) * Real.pi)
    rw [show (x - (ky : ℝ) * Real.pi) - (y - (ky : ℝ) * Real.pi) = x - y by ring] at hsub
    rw [hky]; linarith [hsub]
  have h2 : distPiNat y - distPiNat x ≤ |x - y| := by
    have hdy := hley kx
    have hsub := abs_sub_abs_le_abs_sub (y - (kx : ℝ) * Real.pi) (x - (kx : ℝ) * Real.pi)
    rw [show (y - (kx : ℝ) * Real.pi) - (x - (kx : ℝ) * Real.pi) = y - x by ring,
      abs_sub_comm y x] at hsub
    rw [hkx]; linarith [hsub]
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma cosh_ge_one_add_sq_div_two (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  wlog ht : 0 ≤ t
  · simpa [Real.cosh_neg, neg_sq] using this (-t) (by linarith)
  have hsh : ∀ u : ℝ, 0 ≤ u → u ≤ Real.sinh u := fun u hu ↦ by
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun s _ ↦ ((Real.hasDerivAt_sinh s).sub (hasDerivAt_id' s)).hasDerivWithinAt)
      (fun s _ ↦ sub_nonneg.mpr (Real.one_le_cosh s)) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hu) hu
    simp only [Pi.sub_apply, id_eq, Real.sinh_zero, sub_zero] at hm; linarith
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.cosh s - (1 + s ^ 2 / 2)) (Set.Ici 0) :=
    (Real.continuous_cosh.sub (continuous_const.add ((continuous_pow 2).div_const 2))).continuousOn
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
    (fun s _ ↦ ((Real.hasDerivAt_cosh s).sub ((hasDerivAt_const s (1 : ℝ)).add
      (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)))).hasDerivWithinAt)
    (fun s hs ↦ sub_nonneg.mpr
      (by simpa only [zero_add] using hsh s (Set.mem_Ici.mp (interior_subset hs))))
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at hm
  linarith

lemma two_sub_two_abs_cos_ge (x : ℝ) (hx : 0 ≤ x) :
    (2 / 5 : ℝ) * distPiNat x ^ 2 ≤ 2 - |2 * Real.cos x| := by
  have hrem := rem_mathbfL hx
  obtain ⟨k, hk⟩ := hrem.1
  have hL_nn := hrem.2.2.1; have hL_pi := hrem.2.2.2.1
  have hcos_eq : |Real.cos x| = Real.cos (distPiNat x) := by
    have hcos_k : |Real.cos x| = |Real.cos (x - (k : ℝ) * Real.pi)| := by
      conv_lhs => rw [show x = (x - (k : ℝ) * Real.pi) + (k : ℤ) * Real.pi by push_cast; ring]
      rw [Real.cos_add_int_mul_pi, abs_mul, zpow_natCast, abs_pow, abs_neg, abs_one, one_pow,
        one_mul]
    rw [hcos_k, ← Real.cos_abs, ← hk, abs_of_nonneg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hL_pi⟩
  have hpi := Real.pi_lt_d2
  have hcos_le := Real.cos_le_one_sub_mul_cos_sq
    (by rw [abs_of_nonneg hL_nn]; linarith [Real.pi_pos] : |distPiNat x| ≤ Real.pi)
  have hfac : (1 / 5 : ℝ) ≤ 2 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  rw [abs_mul, abs_of_pos (by norm_num), hcos_eq]
  nlinarith [sq_nonneg (distPiNat x)]

lemma hatPsi0_trace_eigBranch {σ d hatT : ℝ} (hT : 0 ≤ hatT) :
    let τ0 := (hatPsi0 σ d hatT).trace
    (0 ≤ hatMcal σ d → τ0 = 2 * Real.cosh (hatT * ‖hatLambdaAV σ d‖) ∧
      eigBranch 1 τ0 = Complex.exp ((hatT : ℂ) * hatLambdaAV σ d)) ∧
    (hatMcal σ d < 0 → τ0 = 2 * Real.cos (hatT * ‖hatLambdaAV σ d‖) ∧
      ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
        eigBranch sgn τ0 = Complex.exp ((hatT : ℂ) * hatLambdaAV σ d)) := by
  intro τ0
  have he := exp_hatLambdaAV_eq_eigBranch (σ := σ) (d := d) hT
  dsimp only at he
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hnorm : ‖hatLambdaAV σ d‖ = Real.sqrt (hatMcal σ d) := by
      rw [norm_hatLambdaAV_eq, abs_of_nonneg hm]
    have hτ : τ0 = 2 * Real.cosh (hatT * ‖hatLambdaAV σ d‖) := by
      rcases eq_or_lt_of_le hm with h0 | hpos
      · dsimp [τ0]; rw [hatPsi0_trace_of_zero h0.symm hatT, hnorm, ← h0, Real.sqrt_zero,
          mul_zero, Real.cosh_zero]; norm_num
      · dsimp [τ0]; rw [hatPsi0_trace_of_pos hpos hatT, hnorm, mul_comm hatT]
    exact ⟨hτ, hτ ▸ he.1 hm⟩
  · have hnorm : ‖hatLambdaAV σ d‖ = Real.sqrt (-hatMcal σ d) := by
      rw [norm_hatLambdaAV_eq, abs_of_neg hm]
    have hτ : τ0 = 2 * Real.cos (hatT * ‖hatLambdaAV σ d‖) := by
      dsimp [τ0]; rw [hatPsi0_trace_of_neg hm hatT, hnorm, mul_comm hatT]
    obtain ⟨sgn, hsgn, hbr⟩ := he.2 hm
    exact ⟨hτ, sgn, hsgn, hτ ▸ hbr⟩

lemma monodromy4D_eigBranch_isRoot {L Γ0 : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L))
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    ((monodromy4D L Γ0).map Complex.ofReal).charpoly.IsRoot
        (eigBranch sgn (monodromyNormal L Γ0).trace) ∧
      ((monodromyNormal L Γ0).map Complex.ofReal).charpoly.IsRoot
        (eigBranch sgn (monodromyNormal L Γ0).trace) := by
  have hdet := monodromyNormal_det hL hE
  have hrN := charpoly_isRoot_eigBranch hdet hsgn
  have hcp := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (monodromy4D_charpoly_eq hL hE)
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one] at hcp
  refine ⟨?_, hrN⟩
  have h4 : (monodromy4D L Γ0).map Complex.ofReal = (monodromy4D L Γ0).map (algebraMap ℝ ℂ) := by
    ext; rfl
  have hN :
      (monodromyNormal L Γ0).map Complex.ofReal =
        (monodromyNormal L Γ0).map (algebraMap ℝ ℂ) := by
    ext; rfl
  rw [Polynomial.IsRoot.def, h4, Matrix.charpoly_map, hcp, Polynomial.eval_mul,
    ← Matrix.charpoly_map, ← hN, Polynomial.IsRoot.def.mp hrN, zero_mul]

lemma eigPlus_mul_eigMinus (τ : ℝ) : eigBranch 1 τ * eigBranch (-1) τ = 1 := by
  simp only [eigBranch_def, Complex.ofReal_one, Complex.ofReal_neg]
  linear_combination -(1 / 4 : ℂ) * csqrtDisc_sq τ

lemma monodromy_eig_sub_muCP0_le {L Γ0 M_T : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ0 : Γ0 ∈ Set.Icc 0 (0.49 * L))
    (hE : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L))
    (hMT : ∀ d ∈ Set.Icc 0 deltaMax, ∀ s0 ∈ Set.Icc (0 : ℝ) 0.49,
      hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d) →
      let σ0 := hatGammaCP0 s0 d
      ‖Complex.exp ((hatT0 σ0 d : ℂ) * hatLambdaAV σ0 d) -
        Complex.exp ((hatPeriodOfEnergy d (hatHCPCirc s0 0 d) : ℂ) * hatLambdaAV σ0 d)‖ ≤
        M_T * d ^ 2) :
    let d := delta L; let s0 := Γ0 / L; let σ0 := sigma0OfInit s0 d
    let hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
    let τ := (monodromyNormal L Γ0).trace; let τ0 := (hatPsi0 σ0 d hatT).trace
    ∃ μ : ℂ, ((monodromy4D L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
      ((monodromyNormal L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
      ‖μ - muCP0True (GammaCP0 Γ0 L) L‖ ≤ (|τ - τ0| + deltaMu τ τ0) / 2 + M_T * d ^ 2 := by
  intro d s0 σ0 hatT τ τ0
  obtain ⟨hd, hs0, hEhat, _, hT_pos, _, _⟩ := monodromy_setup hL hΓ0 hE
  have hexp_per := hMT d ⟨hd.1.le, hd.2⟩ s0 hs0 hEhat
  dsimp only at hexp_per
  have hσ_eq : σ0 = hatGammaCP0 s0 d := by
    dsimp [σ0]; rw [sigma0OfInit_def, hatGammaCP0_def]
  have hmu0_eq : muCP0True (GammaCP0 Γ0 L) L =
      Complex.exp ((hatT0 σ0 d : ℂ) * hatLambdaAV σ0 d) := by
    rw [muCP0True_GammaCP0_eq_hat hL.1.ne', hσ_eq]
  have he := hatPsi0_trace_eigBranch (σ := σ0) (d := d) hT_pos.le
  dsimp only at he
  obtain ⟨sgn, hsgn, hbr⟩ : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      eigBranch sgn τ0 = Complex.exp ((hatT : ℂ) * hatLambdaAV σ0 d) := by
    rcases le_or_gt 0 (hatMcal σ0 d) with hm | hm
    · exact ⟨1, Or.inl rfl, (he.1 hm).2⟩
    · exact (he.2 hm).2
  obtain ⟨hr4, hrN⟩ := monodromy4D_eigBranch_isRoot hL hE hsgn
  have h1 := norm_eigBranch_sub_le hsgn τ τ0
  have htri : ‖eigBranch sgn τ - muCP0True (GammaCP0 Γ0 L) L‖ ≤
      ‖eigBranch sgn τ - eigBranch sgn τ0‖ +
        ‖eigBranch sgn τ0 - muCP0True (GammaCP0 Γ0 L) L‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  conv_rhs at htri => rw [hbr, hmu0_eq]
  rw [← hσ_eq, norm_sub_rev] at hexp_per
  rw [hbr] at h1
  have h1' : ‖eigBranch sgn τ - Complex.exp ((hatT : ℂ) * hatLambdaAV σ0 d)‖ ≤
      (|τ - τ0| + deltaMu τ τ0) / 2 := by linarith only [h1]
  exact ⟨eigBranch sgn τ, hr4, hrN, htri.trans (add_le_add h1' hexp_per)⟩

lemma phi0Circ_eq_pi_one : phi0Circ hatGamma0_1 = 1 * Real.pi := by
  rw [phi0Circ, aCirc_def]
  have h1 : 0 < 1 + 2 * hatGamma0_1 := by linarith [hatGamma0_1_bounds.1]
  have heq : -(1 - 16 * hatGamma0_1 - 20 * hatGamma0_1 ^ 2) = 2 * (1 + 2 * hatGamma0_1) := by
    linear_combination hatGamma0_1_eq
  rw [heq]; field_simp [h1.ne']

lemma phi0Circ_eq_pi_two : phi0Circ hatGamma0_2 = 2 * Real.pi := by
  rw [phi0Circ, aCirc_def]
  have h1 : 0 < 1 + 2 * hatGamma0_2 := by linarith [hatGamma0_2_bounds.1]
  have heq : -(1 - 16 * hatGamma0_2 - 20 * hatGamma0_2 ^ 2) = 4 * (1 + 2 * hatGamma0_2) := by
    linear_combination hatGamma0_2_eq
  rw [heq]; field_simp [h1.ne']; ring

lemma phi0Circ_sub_eq {x y : ℝ} (hx : 1 + 2 * x ≠ 0) (hy : 1 + 2 * y ≠ 0) :
    phi0Circ x - phi0Circ y = (Real.pi / 2) *
      ((20 * (x + y) + 40 * x * y + 18) * (x - y)) / ((1 + 2 * x) * (1 + 2 * y)) := by
  rw [phi0Circ, phi0Circ, aCirc_def, aCirc_def]; field_simp [hx, hy]; ring

lemma hatPhase_sub_phi0Circ_le :
    ∃ Cx2 > 0, ∀ s0 ∈ Set.Icc (0 : ℝ) 0.49, ∀ d ∈ Set.Icc 0 deltaMax,
      hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d) →
      let σ0 := sigma0OfInit s0 d
      σ0 ∈ Set.Icc (0.11 : ℝ) 0.495 →
      |hatPeriodOfEnergy d (hatHCPCirc s0 0 d) * ‖hatLambdaAV σ0 d‖ - phi0Circ σ0| ≤
        Cx2 * d ^ 2 := by
  obtain ⟨M0, hM0_pos, hMT⟩ := hatT0_sub_hatPeriodOfEnergy_le
  refine ⟨4 * M0 + 256, by positivity, fun s0 hs0 d hd hEhat ↦ ?_⟩
  intro σ0 hσ0
  have hσ_nn : 0 ≤ σ0 := by linarith [hσ0.1]
  have hm_neg := (hatMcal_neg_of_mem_11_495 hσ0 hd).2.2
  have hT_sub : |hatPeriodOfEnergy d (hatHCPCirc s0 0 d) - hatT0 σ0 d| ≤ M0 * d ^ 2 := by
    rw [show σ0 = hatGammaCP0 s0 d by dsimp [σ0]; rw [sigma0OfInit_def, hatGammaCP0_def],
      abs_sub_comm]
    exact hMT d hd s0 hs0 hEhat
  have hlam_bd : ‖hatLambdaAV σ0 d‖ ≤ 4 := by
    have ha_bd := aCirc_abs_le (σ := σ0) ⟨hσ_nn, hσ0.2⟩
    have hU0 := U2_00_def
    have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
    have hm_le : -hatMcal σ0 d ≤ (1.05 * 12 / 4) ^ 2 := by
      rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def]
      have hsq : aCirc σ0 ^ 2 ≤ 12 ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha_bd 2
      have hf : 1 + U2_00 / 2 * d ≤ 1.05 := by rw [hU0]; nlinarith [hd.1]
      have hpos : 0 ≤ 1 + U2_00 / 2 * d := by rw [hU0]; linarith [hd.1]
      have h1 : (aCirc σ0 * (1 + U2_00 / 2 * d)) ^ 2 ≤ (1.05 * 12) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact (mul_le_mul hsq (pow_le_pow_left₀ hpos hf 2) (sq_nonneg _)
          (by positivity)).trans_eq (by ring)
      nlinarith [sq_nonneg ((5 * U2_10 / 3) * d * bCirc σ0)]
    rw [norm_hatLambdaAV_eq, abs_of_neg hm_neg]
    exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have ht1 : |hatPeriodOfEnergy d (hatHCPCirc s0 0 d) * ‖hatLambdaAV σ0 d‖ - resPhase σ0 d| ≤
      4 * M0 * d ^ 2 := by
    rw [resPhase_def, ← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_mul hT_sub hlam_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hres_sq_diff : |resPhase σ0 d ^ 2 - phi0Circ σ0 ^ 2| ≤ 256 * d ^ 2 := by
    have hu_pos : 0 < 1 + d * U2_00 / 2 := by rw [U2_00_def]; positivity [hd.1]
    have hv_pos : 0 < 1 + 2 * σ0 := by linarith [hσ0.1]
    have ha0_abs : |hatA0 σ0 d| = (1 + 2 * σ0) * (1 + d * U2_00 / 2) := by
      rw [hatA0_def, abs_mul, abs_neg, abs_of_pos hv_pos, abs_of_pos hu_pos]
    have hm_eq : -hatMcal σ0 d = (1 / 16 : ℝ) * (aCirc σ0 ^ 2 * (1 + d * U2_00 / 2) ^ 2 -
        (5 * U2_10 / 3 * d * bCirc σ0) ^ 2) := by
      rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def]; ring
    have hid : resPhase σ0 d ^ 2 - phi0Circ σ0 ^ 2 = -(Real.pi ^ 2 / 4) *
        (((5 * U2_10 / 3) * d * bCirc σ0) / ((1 + 2 * σ0) * (1 + d * U2_00 / 2))) ^ 2 := by
      rw [resPhase_def, mul_pow, hatT0_def, div_pow, ha0_abs, norm_hatLambdaAV_eq,
        Real.sq_sqrt (abs_nonneg _), abs_of_neg hm_neg, hm_eq, phi0Circ]
      set u := 1 + d * U2_00 / 2; set v := 1 + 2 * σ0
      have hu0 : u ≠ 0 := hu_pos.ne'; have hv0 : v ≠ 0 := hv_pos.ne'
      field_simp [hv0, hu0]; ring
    rw [hid, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg (sq_nonneg _)]
    have hpi2 : Real.pi ^ 2 / 4 ≤ 4 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have hq_abs : |((5 * U2_10 / 3) * d * bCirc σ0) /
        ((1 + 2 * σ0) * (1 + d * U2_00 / 2))| ≤ 8 * d := by
      have hb := bCirc_abs_le (σ := σ0) ⟨hσ_nn, hσ0.2⟩
      have hden : 1 ≤ (1 + 2 * σ0) * (1 + d * U2_00 / 2) := by nlinarith [hσ0.1, hd.1, U2_00_pos]
      rw [abs_div, abs_of_pos (mul_pos hv_pos hu_pos)]
      refine (div_le_self (abs_nonneg _) hden).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by rw [U2_10_def]; positivity), abs_of_nonneg hd.1,
        U2_10_def]
      nlinarith [abs_le.mp hb, hd.1]
    have hq_sq : (((5 * U2_10 / 3) * d * bCirc σ0) /
        ((1 + 2 * σ0) * (1 + d * U2_00 / 2))) ^ 2 ≤ 64 * d ^ 2 := by
      simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hq_abs 2).trans_eq (by ring)
    exact (mul_le_mul hpi2 hq_sq (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  have hphi_ge : 1 ≤ phi0Circ σ0 := by
    have h011 : 1 ≤ phi0Circ 0.11 := by
      rw [phi0Circ, aCirc_def, le_div_iff₀ (by norm_num)]
      have hpi := Real.pi_gt_three; nlinarith
    have hm := phi0Circ_sub_eq (by linarith [hσ0.1] : 1 + 2 * σ0 ≠ 0)
      (by norm_num : 1 + 2 * (0.11 : ℝ) ≠ 0)
    have hge : 0 ≤ (Real.pi / 2) * ((20 * (σ0 + 0.11) + 40 * σ0 * 0.11 + 18) * (σ0 - 0.11)) /
        ((1 + 2 * σ0) * (1 + 2 * 0.11)) :=
      div_nonneg (mul_nonneg (by positivity [Real.pi_pos])
        (mul_nonneg (by nlinarith [hσ0.1]) (by linarith [hσ0.1])))
        (by nlinarith [hσ0.1])
    linarith [hm, h011, hge]
  have hsum_ge : 1 ≤ resPhase σ0 d + phi0Circ σ0 := by
    have hres_nn : 0 ≤ resPhase σ0 d := by
      rw [resPhase_def]; exact mul_nonneg (hatT0_pos hσ_nn hd.1).le (norm_nonneg _)
    linarith
  have ht2 : |resPhase σ0 d - phi0Circ σ0| ≤ 256 * d ^ 2 := by
    have heq : resPhase σ0 d - phi0Circ σ0 =
        (resPhase σ0 d ^ 2 - phi0Circ σ0 ^ 2) / (resPhase σ0 d + phi0Circ σ0) := by
      field_simp [(by linarith : resPhase σ0 d + phi0Circ σ0 ≠ 0)]; ring
    rw [heq, abs_div, abs_of_pos (by linarith : 0 < resPhase σ0 d + phi0Circ σ0)]
    exact (div_le_self (abs_nonneg _) hsum_ge).trans hres_sq_diff
  rw [show hatPeriodOfEnergy d (hatHCPCirc s0 0 d) * ‖hatLambdaAV σ0 d‖ - phi0Circ σ0 =
      (hatPeriodOfEnergy d (hatHCPCirc s0 0 d) * ‖hatLambdaAV σ0 d‖ - resPhase σ0 d) +
        (resPhase σ0 d - phi0Circ σ0) by ring]
  exact (abs_add_le _ _).trans (by linarith)

lemma distPiNat_phi0Circ_ge {σ : ℝ} (hσ : σ ∈ Set.Icc (0.11 : ℝ) 0.495) :
    min 0.08 (min (6 * |σ - hatGamma0_1|) (6 * |σ - hatGamma0_2|)) ≤ distPiNat (phi0Circ σ) := by
  have hmono {a b : ℝ} (ha : a ∈ Set.Icc (0.11 : ℝ) 0.495) (hb : b ∈ Set.Icc (0.11 : ℝ) 0.495)
      (hab : a ≤ b) : phi0Circ a ≤ phi0Circ b := by
    have h1 := phi0Circ_sub_eq (by linarith [hb.1] : 1 + 2 * b ≠ 0)
      (by linarith [ha.1] : 1 + 2 * a ≠ 0)
    have hpos : 0 ≤ phi0Circ b - phi0Circ a := by
      rw [h1]
      exact div_nonneg (mul_nonneg (by positivity [Real.pi_pos])
        (mul_nonneg (by nlinarith [ha.1, hb.1]) (sub_nonneg.mpr hab))) (by nlinarith [ha.1, hb.1])
    linarith
  have hslope {a b : ℝ} (ha : a ∈ Set.Icc (0.11 : ℝ) 0.495) (hb : b ∈ Set.Icc (0.11 : ℝ) 0.495) :
      6 * |a - b| ≤ |phi0Circ a - phi0Circ b| := by
    have hden_pos : 0 < (1 + 2 * a) * (1 + 2 * b) := by nlinarith [ha.1, hb.1]
    have hnum_pos : 0 < 20 * (a + b) + 40 * a * b + 18 := by nlinarith [ha.1, hb.1]
    rw [phi0Circ_sub_eq (by linarith [ha.1] : 1 + 2 * a ≠ 0) (by linarith [hb.1] : 1 + 2 * b ≠ 0),
      abs_div, abs_mul, abs_mul, abs_of_pos (div_pos Real.pi_pos zero_lt_two),
      abs_of_pos hnum_pos, abs_of_pos hden_pos, le_div_iff₀ hden_pos]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hnum : (24 : ℝ) ≤ (Real.pi / 2) * (20 * (a + b) + 40 * a * b + 18) := by
      have h1 : 18 ≤ 20 * (a + b) + 40 * a * b + 18 := by nlinarith [ha.1, hb.1]
      nlinarith
    have hden : (1 + 2 * a) * (1 + 2 * b) ≤ 4 := by nlinarith [ha.2, hb.2, ha.1, hb.1]
    nlinarith [abs_nonneg (a - b)]
  have hlo : 0.08 ≤ phi0Circ σ := by
    have h1 : 0.08 ≤ phi0Circ 0.11 := by
      rw [phi0Circ, aCirc_def, le_div_iff₀ (by norm_num)]
      have hpi := Real.pi_gt_three; nlinarith
    exact h1.trans (hmono ⟨le_rfl, by norm_num⟩ hσ hσ.1)
  have hhi : phi0Circ σ ≤ 3 * Real.pi - 0.08 := by
    have h1 : phi0Circ 0.495 ≤ 3 * Real.pi - 0.08 := by
      rw [phi0Circ, aCirc_def]
      have hpi := Real.pi_gt_d4
      have hrat : (-(1 - 16 * (0.495 : ℝ) - 20 * (0.495 : ℝ) ^ 2)) / (1 + 2 * 0.495) ≤ 5.941 := by
        norm_num
      have hm : (Real.pi / 2) * (-(1 - 16 * (0.495 : ℝ) - 20 * (0.495 : ℝ) ^ 2)) /
          (1 + 2 * 0.495) ≤ (Real.pi / 2) * 5.941 := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrat (by positivity [Real.pi_pos])
      linarith
    exact (hmono hσ ⟨by norm_num, le_rfl⟩ hσ.2).trans h1
  have hnn : 0 ≤ phi0Circ σ := by linarith
  obtain ⟨⟨k, hk⟩, _⟩ := rem_mathbfL hnn
  rw [hk]
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · interval_cases k
    · simp only [Nat.cast_zero, zero_mul, sub_zero]
      exact (min_le_left _ _).trans (hlo.trans (le_abs_self _))
    · simp only [Nat.cast_one, one_mul]; rw [← one_mul Real.pi, ← phi0Circ_eq_pi_one]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (hslope hσ ⟨by linarith [hatGamma0_1_bounds.1], by linarith [hatGamma0_1_bounds.2]⟩)
    · simp only [Nat.cast_ofNat]; rw [← phi0Circ_eq_pi_two]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans
        (hslope hσ ⟨by linarith [hatGamma0_2_bounds.1], by linarith [hatGamma0_2_bounds.2]⟩)
  · have hk_ge : 3 * Real.pi ≤ (k : ℝ) * Real.pi := by
      have : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk3
      nlinarith [Real.pi_pos]
    exact (min_le_left _ _).trans
      ((by linarith : 0.08 ≤ (k : ℝ) * Real.pi - phi0Circ σ).trans
        (by rw [abs_sub_comm]; exact le_abs_self _))

/-! ### Section 2: Near-`k = 0` Regime and `prop:eigenvalues_monodromy` -/

lemma hatLambdaAV_near_zero_bds {σ d : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 0.12)
    (hd : d ∈ Set.Icc 0 deltaMax) :
    (0 ≤ hatMcal σ d → ‖hatLambdaAV σ d‖ ≤ 2 * d) ∧
      (hatMcal σ d < 0 → ‖hatLambdaAV σ d‖ ≤ 0.33) := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hb := bCirc_abs_le (σ := σ) ⟨hσ.1, by linarith [hσ.2]⟩
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hdiff : |aDeltaPlus σ d - aDeltaMinus σ d| ≤ 16 * d := by
      rw [aDeltaPlus_def, aDeltaMinus_def, show aCirc σ * (1 + U2_00 / 2 * d) +
          5 * U2_10 / 3 * d * bCirc σ - (aCirc σ * (1 + U2_00 / 2 * d) -
          5 * U2_10 / 3 * d * bCirc σ) = (10 * U2_10 / 3) * d * bCirc σ by ring,
        abs_mul, abs_mul, abs_of_pos (by rw [U2_10_def]; positivity), abs_of_nonneg hd.1,
        U2_10_def]
      nlinarith [abs_le.mp hb, hd.1]
    have hm_le : hatMcal σ d ≤ (2 * d) ^ 2 := by
      rw [hatMcal_def]
      have hsq : -(aDeltaPlus σ d * aDeltaMinus σ d) ≤
          ((aDeltaPlus σ d - aDeltaMinus σ d) / 2) ^ 2 := by
        nlinarith [sq_nonneg (aDeltaPlus σ d + aDeltaMinus σ d)]
      have hdiff_sq : (aDeltaPlus σ d - aDeltaMinus σ d) ^ 2 ≤ (16 * d) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      nlinarith [hsq, hdiff_sq]
    rw [norm_hatLambdaAV_eq, abs_of_nonneg hm]
    exact (Real.sqrt_le_left (by positivity [hd.1])).mpr hm_le
  · have ha_bd : |aCirc σ| ≤ 1.21 := by
      rw [aCirc_def, abs_le]; constructor <;> nlinarith [hσ.1, hσ.2]
    have ha_sq : aCirc σ ^ 2 ≤ 1.21 ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha_bd 2
    have hm_le : -hatMcal σ d ≤ 0.33 ^ 2 := by
      rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def]
      have h1 : (aCirc σ * (1 + U2_00 / 2 * d)) ^ 2 ≤ (1.21 * 1.05) ^ 2 := by
        rw [mul_pow, mul_pow]
        have hf : 1 + U2_00 / 2 * d ≤ 1.05 := by rw [U2_00_def]; nlinarith [hd.1]
        have hpos : 0 ≤ 1 + U2_00 / 2 * d := by rw [U2_00_def]; positivity [hd.1]
        exact mul_le_mul ha_sq (pow_le_pow_left₀ hpos hf 2) (sq_nonneg _) (by positivity)
      nlinarith [sq_nonneg (5 * U2_10 / 3 * d * bCirc σ), h1]
    rw [norm_hatLambdaAV_eq, abs_of_neg hm]
    exact (Real.sqrt_le_left (by norm_num)).mpr hm_le

lemma monodromy_near_zero_regime :
    ∃ d0 ∈ Set.Ioc 0 deltaMax, ∃ C0_nz > 0, ∀ L ∈ Set.Ioc 0 LMax,
      ∀ Γ0 ∈ Set.Icc 0 (0.49 * L),
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
      let d := delta L; let s0 := Γ0 / L; let σ0 := sigma0OfInit s0 d
      let hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
      let x := hatT * ‖hatLambdaAV σ0 d‖
      d ≤ d0 → σ0 ≤ 0.12 →
      ∃ μ : ℂ, ((monodromy4D L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
        ((monodromyNormal L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
        ‖μ - muCP0True (GammaCP0 Γ0 L) L‖ ≤ C0_nz * d ^ ((3 : ℝ) / 2) ∧
        (d ^ ((3 : ℝ) / 2) ≤ x →
          ‖μ - muCP0True (GammaCP0 Γ0 L) L‖ ≤ C0_nz * (d ^ 3 / x + d ^ 2)) := by
  obtain ⟨Mtr, hMtr_pos, hTr⟩ := lem_trace_fondamental_matrix_near_zero
  obtain ⟨MT1, hMT1_pos, hPer1⟩ := hatPeriodOfEnergy_first_order
  obtain ⟨MT_exp, hMT_exp_pos, hExp⟩ := exp_hatT0_sub_exp_hatPeriodOfEnergy_le
  obtain ⟨dL, hdL_mem, C_lem, hC_lem_pos, M_lem, hM_lem_pos, hL_thm⟩ :=
    lem_mathbfL (C1 := 32) (C2 := 1) (M1 := 6 * Mtr) (M2 := 33 * Mtr)
      (by norm_num) (by norm_num) (by positivity) (by positivity)
  let d0 : ℝ := min dL (min 0.02 (0.3 / (MT1 + 1)))
  have hd0_pos : 0 < d0 := by positivity [hdL_mem.1]
  have hd0_max : d0 ≤ deltaMax := (min_le_left _ _).trans hdL_mem.2.le
  let C0_nz : ℝ := (17 * Mtr + max M_lem (C_lem * 2.2) + 1) / 2 + MT_exp + 1
  refine ⟨d0, ⟨hd0_pos, hd0_max⟩, C0_nz, by positivity, fun L hL Γ0 hΓ0 hE ↦ ?_⟩
  intro d s0 σ0 hatT x hd_le hσ0_12
  obtain ⟨hd, hs0, hEhat, hσ0, hT_pos, _, hT_16⟩ := monodromy_setup hL hΓ0 hE
  have htr_bd := hTr L hL Γ0 hΓ0 hE ⟨hσ0.1, hσ0_12⟩
  obtain ⟨μ, hr4, hrN, hμ_gen⟩ := monodromy_eig_sub_muCP0_le hL hΓ0 hE hExp
  set τ := (monodromyNormal L Γ0).trace; set τ0 := (hatPsi0 σ0 d hatT).trace
  have hd_dL : d ∈ Set.Icc 0 dL := ⟨hd.1.le, hd_le.trans (min_le_left _ _)⟩
  have hd_02 : d ≤ 0.02 := hd_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd_MT1 : MT1 * d ≤ 0.3 := by
    have h1 : d ≤ 0.3 / (MT1 + 1) := hd_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith [hd.1]
  have hτ_17 : |τ - τ0| ≤ 17 * Mtr * d ^ 2 := by
    have h3 : d ^ 3 ≤ d ^ 2 := by nlinarith [hd.1, hd_02, sq_nonneg d]
    have h16 : (‖hatLambdaAV σ0 d‖ * hatT) * d ^ 2 ≤ 16 * d ^ 2 := by
      have hlam4 : ‖hatLambdaAV σ0 d‖ ≤ 1 := by
        have hnz := hatLambdaAV_near_zero_bds ⟨hσ0.1, hσ0_12⟩ ⟨hd.1.le, hd.2⟩
        rcases le_or_gt 0 (hatMcal σ0 d) with hm | hm
        · exact (hnz.1 hm).trans (by linarith)
        · exact (hnz.2 hm).trans (by norm_num)
      have hm1 : ‖hatLambdaAV σ0 d‖ * hatT ≤ 16 := by nlinarith [hT_pos, hT_16, hlam4]
      exact mul_le_mul_of_nonneg_right hm1 (sq_nonneg d)
    nlinarith [htr_bd]
  have hx_nn : 0 ≤ x := mul_nonneg hT_pos.le (norm_nonneg _)
  have he_br := hatPsi0_trace_eigBranch (σ := σ0) (d := d) hT_pos.le
  dsimp only at he_br
  have hT_le_66 : hatT ≤ 6.6 := by
    have h1 := hPer1 d s0 ⟨hd.1.le, hd.2⟩ ⟨hs0.1, by linarith [hs0.2]⟩ hEhat
    have h2 : 2 * Real.pi / (1 + 2 * s0) ≤ 2 * Real.pi :=
      div_le_self (by positivity) (by linarith [hs0.1])
    linarith [(abs_le.mp h1).2, Real.pi_lt_d2]
  have hnz := hatLambdaAV_near_zero_bds ⟨hσ0.1, hσ0_12⟩ ⟨hd.1.le, hd.2⟩
  have h_dm : deltaMu τ τ0 ≤ M_lem * d ^ ((3 : ℝ) / 2) ∧
      (d ^ ((3 : ℝ) / 2) ≤ x → deltaMu τ τ0 ≤ max M_lem (C_lem * 2.2) * (d ^ 3 / x + d ^ 2)) := by
    rcases le_or_gt 0 (hatMcal σ0 d) with hm | hm
    · have hτ0_eq : τ0 = 2 * Real.cosh x := (he_br.1 hm).1
      have hx_le : x ≤ 32 * d := by
        have := hnz.1 hm
        nlinarith [hT_pos, hT_16, hd.1]
      have htau_small : x ≤ 32 * d → |τ - τ0| ≤ 33 * Mtr * d ^ 3 := fun hx32 ↦ by
        rw [show ‖hatLambdaAV σ0 d‖ * hatT = x by dsimp [x]; ring] at htr_bd
        nlinarith [htr_bd, sq_nonneg d]
      have hl := hL_thm d hd_dL x hx_nn τ τ0 x (Or.inr ⟨hτ0_eq, rfl, hx_le⟩) htau_small
      refine ⟨hl.2.2.2, fun hxd32 ↦ ?_⟩
      have h2 := (hl.2.1 (by simpa only [one_mul] using hxd32) hx_le).1
      have hnon : 0 ≤ d ^ 3 / x := by positivity [hd.1, hx_nn]
      have hmul := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (a := d ^ 3 / x) (sq_nonneg d)) hC_lem_pos.le
      have hcmax : C_lem ≤ max M_lem (C_lem * 2.2) := by
        linarith [le_max_right M_lem (C_lem * 2.2)]
      exact ((h2.trans_eq (mul_div_assoc C_lem (d ^ 3) x)).trans hmul).trans
        (mul_le_mul_of_nonneg_right hcmax (add_nonneg hnon (sq_nonneg d)))
    · have hτ0_eq : τ0 = 2 * Real.cos x := (he_br.2 hm).1
      have hx_le_22 : x ≤ 2.2 := by
        have := hnz.2 hm; dsimp [x]; nlinarith [hT_pos, hT_le_66]
      have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
      have hdist_sub : distPiNat x ≤ 32 * d → x = distPiNat x := fun hL32 ↦ by
        have hfl := distPiNat_eq_min_floor hx_nn
        have hk0 : ⌊x / Real.pi⌋₊ = 0 := Nat.floor_eq_zero.mpr (div_lt_one Real.pi_pos |>.mpr
          (by linarith))
        simp only [hk0, Nat.cast_zero, zero_mul, sub_zero, zero_add, Nat.cast_one, one_mul] at hfl
        have hpx : 0.9 < Real.pi - x := by linarith
        have hmin_lt : distPiNat x < 0.9 := hL32.trans_lt (by linarith)
        rw [hfl] at hmin_lt ⊢
        exact (min_eq_left (by
          by_contra hgt; push Not at hgt; rw [min_eq_right hgt.le] at hmin_lt; linarith)).symm
      have hx_le_5L : x ≤ 5 * distPiNat x := by
        have hfl := distPiNat_eq_min_floor hx_nn
        have hk0 : ⌊x / Real.pi⌋₊ = 0 := Nat.floor_eq_zero.mpr (div_lt_one Real.pi_pos |>.mpr
          (by linarith))
        simp only [hk0, Nat.cast_zero, zero_mul, sub_zero, zero_add, Nat.cast_one, one_mul] at hfl
        rw [hfl]; rcases le_total x (Real.pi - x) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      have hl := hL_thm d hd_dL x hx_nn τ τ0 (distPiNat x)
        (Or.inl ⟨hτ0_eq, rfl, fun h32L ↦ by
          have hd_le_L : d ≤ distPiNat x := by linarith [hd.1]
          have h3 : d ^ 3 ≤ distPiNat x * d ^ 2 := by nlinarith [sq_nonneg d]
          have hx_mul : x * d ^ 2 ≤ 5 * distPiNat x * d ^ 2 :=
            mul_le_mul_of_nonneg_right hx_le_5L (sq_nonneg d)
          rw [show ‖hatLambdaAV σ0 d‖ * hatT = x by dsimp [x]; ring] at htr_bd
          nlinarith [htr_bd]⟩)
        (fun hL32 ↦ by
          have hxeq := hdist_sub hL32
          rw [show ‖hatLambdaAV σ0 d‖ * hatT = x by dsimp [x]; ring] at htr_bd
          nlinarith [htr_bd, sq_nonneg d])
      refine ⟨hl.2.2.2, fun hxd32 ↦ ?_⟩
      have hcmax : C_lem ≤ max M_lem (C_lem * 2.2) := by
        linarith [le_max_right M_lem (C_lem * 2.2)]
      rcases le_or_gt (32 * d) (distPiNat x) with hbig | hsm
      · have h1 := (hl.1 hbig ⟨rfl, hτ0_eq⟩).trans
          (mul_le_mul_of_nonneg_right hcmax (sq_nonneg d))
        exact h1.trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (by positivity [hd.1, hx_nn])) (by positivity))
      · have hxeq := hdist_sub hsm.le
        have h2 := (hl.2.1 (by simpa only [one_mul] using hxeq ▸ hxd32) hsm.le).1
        rw [← hxeq] at h2
        have hnon : 0 ≤ d ^ 3 / x := by positivity [hd.1, hx_nn]
        exact ((h2.trans_eq (mul_div_assoc C_lem (d ^ 3) x)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg d)) hC_lem_pos.le)).trans
            (mul_le_mul_of_nonneg_right hcmax (by positivity))
  have hd_le1 : d ≤ 1 := by linarith [hd_02]
  have hd2_le_32 : d ^ 2 ≤ d ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast d 2, show ((2 : ℕ) : ℝ) = 3 / 2 + 1 / 2 by norm_num,
      Real.rpow_add_of_nonneg hd.1.le (by norm_num) (by norm_num)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hd.1.le _)
      (Real.rpow_le_one hd.1.le hd_le1 (by norm_num))
  have hμ_d : ‖μ - muCP0True (GammaCP0 Γ0 L) L‖ ≤ (|τ - τ0| + deltaMu τ τ0) / 2 + MT_exp * d ^ 2 :=
    hμ_gen
  refine ⟨μ, hr4, hrN, ?_, fun hxd32 ↦ ?_⟩
  · have hr32 : 0 ≤ d ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hd.1.le ((3 : ℝ) / 2)
    have hτ_32 : |τ - τ0| ≤ 17 * Mtr * d ^ ((3 : ℝ) / 2) :=
      hτ_17.trans (mul_le_mul_of_nonneg_left hd2_le_32 (by positivity))
    have hMT_32 : MT_exp * d ^ 2 ≤ MT_exp * d ^ ((3 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hd2_le_32 hMT_exp_pos.le
    have hm_max := mul_le_mul_of_nonneg_right (le_max_left M_lem (C_lem * 2.2)) hr32
    dsimp [C0_nz]; linarith only [hμ_d, hτ_32, h_dm.1, hMT_32, hm_max, hr32]
  · have h_dm2 := h_dm.2 hxd32
    have hsum_nn : 0 ≤ d ^ 3 / x + d ^ 2 := by positivity [hd.1, hx_nn]
    have hxd : d ^ 2 ≤ d ^ 3 / x + d ^ 2 := le_add_of_nonneg_left (by positivity [hd.1, hx_nn])
    have hτ_x : |τ - τ0| ≤ 17 * Mtr * (d ^ 3 / x + d ^ 2) :=
      hτ_17.trans (mul_le_mul_of_nonneg_left hxd (by positivity))
    have hMT_x : MT_exp * d ^ 2 ≤ MT_exp * (d ^ 3 / x + d ^ 2) :=
      mul_le_mul_of_nonneg_left hxd hMT_exp_pos.le
    dsimp [C0_nz]; linarith only [hμ_d, hτ_x, h_dm2, hMT_x, hsum_nn]

/-- Near-`k = 0` (`\sigma_0 \le 0.12`) `O(\delta^{3/2})` approximation for Proposition
`\ref{prop:eigenvalues_monodromy}`, unconditionally without resonant exclusions. -/
theorem prop_eigenvalues_monodromy_near_zero :
    ∃ d0 ∈ Set.Ioc 0 deltaMax, ∃ Cstar > 0, ∀ L ∈ Set.Ioc 0 LMax,
      ∀ Γ0 ∈ Set.Icc 0 (0.49 * L),
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
      let d := delta L; d ≤ d0 → sigma0OfInit (Γ0 / L) d ≤ 0.12 →
      ∃ μ : ℂ, ((monodromy4D L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
        ((monodromyNormal L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
        ‖μ - muCP0True (GammaCP0 Γ0 L) L‖ ≤ Cstar * d ^ ((3 : ℝ) / 2) := by
  obtain ⟨d0, hd0, C0_nz, hC0_pos, hnz⟩ := monodromy_near_zero_regime
  refine ⟨d0, hd0, C0_nz, hC0_pos, fun L hL Γ0 hΓ0 hE ↦ ?_⟩
  intro d hd hσ0
  obtain ⟨μ, hr4, hrN, hbd, _⟩ := hnz L hL Γ0 hΓ0 hE hd hσ0
  exact ⟨μ, hr4, hrN, hbd⟩

/-- Repaired Proposition `\ref{prop:eigenvalues_monodromy}`: `O(\delta^{3/2})` monodromy
eigenvalue approximation everywhere on `\sigma_0 \le 0.12` and outside
`c \delta^{1/2}`-neighborhoods of the `k = 1, 2` parametric resonances `\hat{\Gamma}_0^{(1,2)}`.
-/
theorem prop_eigenvalues_monodromy_repaired {c : ℝ} (hc : 0 < c) :
    ∃ d0 ∈ Set.Ioc 0 deltaMax, ∃ Cstar > 0, ∀ L ∈ Set.Ioc 0 LMax,
      ∀ Γ0 ∈ Set.Icc 0 (0.49 * L),
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
      let d := delta L; let s0 := Γ0 / L; let σ0 := sigma0OfInit s0 d
      d ≤ d0 →
      (σ0 ≤ 0.12 ∨ (c * d ^ ((1 : ℝ) / 2) ≤ |s0 - hatGamma0_1| ∧
        c * d ^ ((1 : ℝ) / 2) ≤ |s0 - hatGamma0_2|)) →
      ∃ μ : ℂ, ((monodromy4D L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
        ((monodromyNormal L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
        ‖μ - muCP0True (GammaCP0 Γ0 L) L‖ ≤ Cstar * d ^ ((3 : ℝ) / 2) := by
  obtain ⟨d_nz, hd_nz_mem, C_nz, hC_nz_pos, hnz⟩ := monodromy_near_zero_regime
  obtain ⟨M_glob, hM_glob_pos, hGlob⟩ := monodromyNormal_trace_global_bound
  obtain ⟨Cx2, hCx2_pos, hPhase⟩ := hatPhase_sub_phi0Circ_le
  obtain ⟨MT_exp, hMT_exp_pos, hExp⟩ := exp_hatT0_sub_exp_hatPeriodOfEnergy_le
  obtain ⟨C_ell, hC_ell_pos, hEll⟩ := deltaMu_elliptic_of_distPiNat_ge hM_glob_pos.le
  let c1 : ℝ := min 1 (4 * c)
  have hc1_pos : 0 < c1 := by positivity
  let d0 : ℝ := min d_nz (min (min 0.01 (0.04 / (c + 1)) ^ 2) (min (1 / (Cx2 + 2) ^ 2) (c ^ 2 / 4)))
  have hd0_pos : 0 < d0 := by positivity [hd_nz_mem.1]
  have hd0_max : d0 ≤ deltaMax := (min_le_left _ _).trans hd_nz_mem.2
  let Cstar : ℝ := max C_nz ((M_glob + C_ell / c1) / 2 + MT_exp + 1)
  refine ⟨d0, ⟨hd0_pos, hd0_max⟩, Cstar, lt_of_lt_of_le hC_nz_pos (le_max_left _ _),
    fun L hL Γ0 hΓ0 hE ↦ ?_⟩
  intro d s0 σ0 hd hcond
  rcases le_or_gt σ0 0.12 with hle12 | hgt12
  · obtain ⟨μ, hr4, hrN, hbd, _⟩ := hnz L hL Γ0 hΓ0 hE (hd.trans (min_le_left _ _)) hle12
    exact ⟨μ, hr4, hrN, hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (delta_pos hL.1).le _))⟩
  · have haway : c * d ^ ((1 : ℝ) / 2) ≤ |s0 - hatGamma0_1| ∧
        c * d ^ ((1 : ℝ) / 2) ≤ |s0 - hatGamma0_2| :=
      hcond.resolve_left hgt12.not_ge
    obtain ⟨hd_pos_max, hs0, hEhat, hσ0, hT_pos, _, _⟩ := monodromy_setup hL hΓ0 hE
    have hd_pos : 0 < d := hd_pos_max.1
    have hd_max : d ≤ deltaMax := hd_pos_max.2
    have hσ0_11 : σ0 ∈ Set.Icc (0.11 : ℝ) 0.495 := ⟨by linarith only [hgt12], hσ0.2⟩
    have hm_neg := (hatMcal_neg_of_mem_11_495 hσ0_11 ⟨hd_pos.le, hd_max⟩).2.2
    obtain ⟨μ, hr4, hrN, hμ_gen⟩ := monodromy_eig_sub_muCP0_le hL hΓ0 hE hExp
    set hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
    set x := hatT * ‖hatLambdaAV σ0 d‖
    have hτ0_eq : (hatPsi0 σ0 d hatT).trace = 2 * Real.cos x :=
      ((hatPsi0_trace_eigBranch hT_pos.le).2 hm_neg).1
    have htr_bd := hGlob L hL Γ0 hΓ0 hE; dsimp only at htr_bd
    rw [hτ0_eq] at htr_bd
    have hx_nn : 0 ≤ x := mul_nonneg hT_pos.le (norm_nonneg _)
    have h_ell := (hEll d ⟨hd_pos.le, hd_max⟩ x hx_nn
      (monodromyNormal L Γ0).trace htr_bd).2
    have hC0_bd := (hatC_bounds hs0 ⟨hd_pos.le, hd_max⟩).2.1
    have hC0_nn := (hatC_bounds hs0 ⟨hd_pos.le, hd_max⟩).1
    have hd_sq_c : d ≤ c ^ 2 / 4 :=
      hd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hd_12_sq : (d ^ ((1 : ℝ) / 2)) ^ 2 = d := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd_pos.le]; norm_num
    have hd_12_nn : 0 ≤ d ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hd_pos.le ((1 : ℝ) / 2)
    have hd_12_le_d : d ≤ (c / 2) * d ^ ((1 : ℝ) / 2) := by
      have h12 : d ^ ((1 : ℝ) / 2) ≤ c / 2 := le_of_not_gt fun hlt ↦ by
        have hlt2 := pow_lt_pow_left₀ hlt (by linarith only [hc]) (by norm_num : 2 ≠ 0)
        rw [hd_12_sq] at hlt2
        nlinarith only [hlt2, hd_sq_c]
      have hd_eq : d = d ^ ((1 : ℝ) / 2) * d ^ ((1 : ℝ) / 2) := by rw [← sq, hd_12_sq]
      conv_lhs => rw [hd_eq]
      rw [mul_comm (c / 2)]
      exact mul_le_mul_of_nonneg_left h12 hd_12_nn
    have hsig_diff (sk : ℝ) (hask : c * d ^ ((1 : ℝ) / 2) ≤ |s0 - sk|) :
        (7 / 8 : ℝ) * c * d ^ ((1 : ℝ) / 2) ≤ |σ0 - sk| := by
      have hs0_σ0 : |s0 - σ0| ≤ 0.25 * d := by
        dsimp [σ0]; rw [abs_sub_comm, sigma0OfInit_def, add_sub_cancel_left, abs_mul,
          abs_of_nonneg hd_pos.le, abs_of_nonneg hC0_nn, mul_comm]
        exact mul_le_mul_of_nonneg_right hC0_bd hd_pos.le
      have h025 : 0.25 * d ≤ (1 / 8 : ℝ) * c * d ^ ((1 : ℝ) / 2) := by linarith only [hd_12_le_d]
      have htri := abs_sub_abs_le_abs_sub (s0 - sk) (s0 - σ0)
      rw [show (s0 - sk) - (s0 - σ0) = σ0 - sk by ring] at htri
      linarith only [htri, hs0_σ0, h025, hask]
    have hd_cx : d ≤ 1 / (Cx2 + 2) ^ 2 :=
      hd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hCx2_d : Cx2 * d ^ 2 ≤ c * d ^ ((1 : ℝ) / 2) := by
      have hcx_le : Cx2 * d ^ ((1 : ℝ) / 2) ≤ 1 := by
        have h12 : d ^ ((1 : ℝ) / 2) ≤ 1 / (Cx2 + 2) := le_of_not_gt fun hlt ↦ by
          have h2 := pow_lt_pow_left₀ hlt (div_nonneg zero_le_one (by positivity [hCx2_pos]))
            (by norm_num : 2 ≠ 0)
          rw [hd_12_sq, div_pow, one_pow] at h2; linarith only [h2, hd_cx]
        rw [le_div_iff₀ (by linarith only [hCx2_pos])] at h12
        linarith only [h12, hd_12_nn]
      have hd_sq_id : d ^ ((1 : ℝ) / 2) * d ^ ((1 : ℝ) / 2) = d := by rw [← sq, hd_12_sq]
      have h12_1 : d ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hd_pos.le
        (by linarith only [hd_max, deltaMax_bounds.2]) (by norm_num)
      calc Cx2 * d ^ 2 = (Cx2 * d ^ ((1 : ℝ) / 2)) * (d ^ ((1 : ℝ) / 2) * d) := by
            rw [← mul_assoc, mul_assoc Cx2, hd_sq_id]; ring
        _ ≤ 1 * (d ^ ((1 : ℝ) / 2) * d) :=
            mul_le_mul_of_nonneg_right hcx_le (mul_nonneg hd_12_nn hd_pos.le)
        _ ≤ 1 * (1 * d) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h12_1 hd_pos.le) zero_le_one
        _ = d := by ring
        _ ≤ (c / 2) * d ^ ((1 : ℝ) / 2) := hd_12_le_d
        _ ≤ c * d ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hc]) hd_12_nn
    have hL_ge : c1 * d ^ ((1 : ℝ) / 2) ≤ distPiNat x := by
      have hp := hPhase s0 hs0 d ⟨hd_pos.le, hd_max⟩ hEhat hσ0_11
      have hphi_nn : 0 ≤ phi0Circ σ0 := by
        rw [phi0Circ_def, aCirc_def]; have := Real.pi_pos
        exact div_nonneg (mul_nonneg (by positivity) (by nlinarith only [hσ0_11.1, hσ0_11.2]))
          (by linarith only [hσ0_11.1])
      have hdL := abs_distPiNat_sub_le hx_nn hphi_nn
      have hphi_ge := distPiNat_phi0Circ_ge hσ0_11
      have hd_04 : d ^ ((1 : ℝ) / 2) ≤ 0.04 / (c + 1) := le_of_not_gt fun hlt ↦ by
        have h2 := pow_lt_pow_left₀ hlt (div_nonneg (by norm_num) (by linarith only [hc]))
          (by norm_num : 2 ≠ 0)
        rw [hd_12_sq] at h2
        have h3 : d ≤ min 0.01 (0.04 / (c + 1)) ^ 2 :=
          hd.trans ((min_le_right _ _).trans (min_le_left _ _))
        have h4 : min 0.01 (0.04 / (c + 1)) ^ 2 ≤ (0.04 / (c + 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity [hc]) (min_le_right _ _) 2
        linarith only [h2, h3, h4]
      have hcd : c * d ^ ((1 : ℝ) / 2) ≤ 0.04 := by
        have h1 : c * (0.04 / (c + 1)) ≤ 0.04 := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith only [hc])]; linarith only [hc]
        exact (mul_le_mul_of_nonneg_left hd_04 hc.le).trans h1
      have h_c1 : c1 * d ^ ((1 : ℝ) / 2) ≤ 0.04 := by
        have h04 : d ^ ((1 : ℝ) / 2) ≤ 0.04 := hd_04.trans (div_le_self (by norm_num)
          (by linarith only [hc]))
        exact (mul_le_mul (min_le_left 1 (4 * c)) h04 hd_12_nn zero_le_one).trans_eq (one_mul _)
      have hc1_le_08 : c1 * d ^ ((1 : ℝ) / 2) + c * d ^ ((1 : ℝ) / 2) ≤ 0.08 := by
        linarith only [h_c1, hcd]
      have hc1_4c : c1 ≤ 4 * c := min_le_right _ _
      have h6_1 : c1 * d ^ ((1 : ℝ) / 2) + c * d ^ ((1 : ℝ) / 2) ≤ 6 * |σ0 - hatGamma0_1| := by
        have hs1 := hsig_diff hatGamma0_1 haway.1
        have h5 : c1 + c ≤ (21 / 4 : ℝ) * c := by linarith only [hc1_4c, hc]
        calc c1 * d ^ ((1 : ℝ) / 2) + c * d ^ ((1 : ℝ) / 2)
            = (c1 + c) * d ^ ((1 : ℝ) / 2) := by ring
          _ ≤ ((21 / 4 : ℝ) * c) * d ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right h5 hd_12_nn
          _ = 6 * ((7 / 8 : ℝ) * c * d ^ ((1 : ℝ) / 2)) := by ring
          _ ≤ 6 * |σ0 - hatGamma0_1| := mul_le_mul_of_nonneg_left hs1 (by norm_num)
      have h6_2 : c1 * d ^ ((1 : ℝ) / 2) + c * d ^ ((1 : ℝ) / 2) ≤ 6 * |σ0 - hatGamma0_2| := by
        have hs2 := hsig_diff hatGamma0_2 haway.2
        have h5 : c1 + c ≤ (21 / 4 : ℝ) * c := by linarith only [hc1_4c, hc]
        calc c1 * d ^ ((1 : ℝ) / 2) + c * d ^ ((1 : ℝ) / 2)
            = (c1 + c) * d ^ ((1 : ℝ) / 2) := by ring
          _ ≤ ((21 / 4 : ℝ) * c) * d ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right h5 hd_12_nn
          _ = 6 * ((7 / 8 : ℝ) * c * d ^ ((1 : ℝ) / 2)) := by ring
          _ ≤ 6 * |σ0 - hatGamma0_2| := mul_le_mul_of_nonneg_left hs2 (by norm_num)
      have hmin : c1 * d ^ ((1 : ℝ) / 2) + c * d ^ ((1 : ℝ) / 2) ≤
          min 0.08 (min (6 * |σ0 - hatGamma0_1|) (6 * |σ0 - hatGamma0_2|)) :=
        le_min hc1_le_08 (le_min h6_1 h6_2)
      have hmin1 := hmin.trans hphi_ge
      have hdL_lo : distPiNat (phi0Circ σ0) - distPiNat x ≤ |x - phi0Circ σ0| := by
        linarith only [(abs_le.mp hdL).1]
      linarith only [hmin1, hdL_lo, hp, hCx2_d]
    have hr_pos : 0 < c1 * d ^ ((1 : ℝ) / 2) :=
      mul_pos hc1_pos (Real.rpow_pos_of_pos hd_pos _)
    have hdm := h_ell (c1 * d ^ ((1 : ℝ) / 2)) hr_pos hL_ge
    have hdiv_eq : C_ell * d ^ 2 / (c1 * d ^ ((1 : ℝ) / 2)) =
        (C_ell / c1) * d ^ ((3 : ℝ) / 2) := by
      have hd32 : d ^ 2 = d ^ ((3 : ℝ) / 2) * d ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd_pos]; norm_num
      rw [hd32]; field_simp [hc1_pos.ne', (Real.rpow_pos_of_pos hd_pos ((1 : ℝ) / 2)).ne']
    have hd_le1 : d ≤ 1 := by linarith only [hd_max, deltaMax_bounds.2]
    have hd2_le_32 : d ^ 2 ≤ d ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast d 2, show ((2 : ℕ) : ℝ) = 3 / 2 + 1 / 2 by norm_num,
        Real.rpow_add_of_nonneg hd_pos.le (by norm_num) (by norm_num)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hd_pos.le _)
        (Real.rpow_le_one hd_pos.le hd_le1 (by norm_num))
    rw [hdiv_eq] at hdm
    have hμ_d : ‖μ - muCP0True (GammaCP0 Γ0 L) L‖ ≤
        (|(monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace| +
          deltaMu (monodromyNormal L Γ0).trace (hatPsi0 σ0 d hatT).trace) / 2 + MT_exp * d ^ 2 :=
      hμ_gen
    rw [hτ0_eq] at hμ_d
    have htr_d : |(monodromyNormal L Γ0).trace - 2 * Real.cos x| ≤ M_glob * d ^ 2 := htr_bd
    have hr32 : 0 ≤ d ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hd_pos.le _
    have hτ_32 : |(monodromyNormal L Γ0).trace - 2 * Real.cos x| ≤
        M_glob * d ^ ((3 : ℝ) / 2) :=
      htr_d.trans (mul_le_mul_of_nonneg_left hd2_le_32 hM_glob_pos.le)
    have hMT_32 : MT_exp * d ^ 2 ≤ MT_exp * d ^ ((3 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hd2_le_32 hMT_exp_pos.le
    have hbd1 : (|(monodromyNormal L Γ0).trace - 2 * Real.cos x| +
        deltaMu (monodromyNormal L Γ0).trace (2 * Real.cos x)) / 2 + MT_exp * d ^ 2 ≤
        ((M_glob + C_ell / c1) / 2 + MT_exp + 1) * d ^ ((3 : ℝ) / 2) := by
      linarith only [hτ_32, hdm, hMT_32, hr32]
    exact ⟨μ, hr4, hrN, (hμ_d.trans hbd1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr32)⟩

lemma offDiagScale_11_40_le {σ d hatT : ℝ} (hσ : σ ∈ Set.Icc (0.11 : ℝ) 0.40)
    (hd : d ∈ Set.Icc 0 deltaMax) :
    ∀ k : ℕ, offDiagScale σ d hatT ≤
      20 * |hatT * ‖hatLambdaAV σ d‖ - (k : ℝ) * Real.pi| := by
  intro k
  have hm_neg := (hatMcal_neg_of_mem_11_495 ⟨hσ.1, by linarith [hσ.2]⟩ hd).2.2
  have ha_neg : -aCirc σ ≥ 1.002 := by rw [aCirc_def]; nlinarith [hσ.1, hσ.2]
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hb_nonneg : 0 ≤ bCirc σ := bCirc_nonneg σ (by linarith [hσ.1])
  have hb_bd : bCirc σ ≤ 5.2 := by
    have h11 : bCirc 0.11 ≤ 5.2 := by
      rw [bCirc_def]
      have hsq : Real.sqrt (3 - 4 * (0.11 : ℝ) - 4 * 0.11 ^ 2) < 1.59 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      nlinarith [Real.sqrt_nonneg (3 - 4 * (0.11 : ℝ) - 4 * 0.11 ^ 2)]
    have hanti := bCirc_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hσ.1
    linarith
  have hM_lo : (0.04 : ℝ) ≤ -hatMcal σ d := by
    rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def]
    have hf : 1 ≤ 1 + U2_00 / 2 * d := by rw [U2_00_def]; nlinarith [hd.1]
    have h1a : 1.002 ≤ |aCirc σ * (1 + U2_00 / 2 * d)| := by
      rw [abs_mul, abs_of_neg (by linarith), abs_of_nonneg (by linarith)]
      nlinarith [ha_neg, hf]
    have h1 : 1 ≤ (aCirc σ * (1 + U2_00 / 2 * d)) ^ 2 := by
      simpa only [sq_abs] using
        (by norm_num : (1 : ℝ) ≤ 1.002 ^ 2).trans (pow_le_pow_left₀ (by norm_num) h1a 2)
    have h2 : (5 * U2_10 / 3 * d * bCirc σ) ^ 2 ≤ 0.6 ^ 2 := by
      have hU10 : 0 ≤ 5 * U2_10 / 3 * d * bCirc σ := by
        rw [U2_10_def]; positivity [hd.1]
      have h3 : 5 * U2_10 / 3 * d * bCirc σ ≤ 0.6 := by
        rw [U2_10_def]; nlinarith [hd.1]
      exact pow_le_pow_left₀ hU10 h3 2
    nlinarith [h1, h2]
  have hw_lo : 0.2 ≤ Real.sqrt (-hatMcal σ d) := Real.le_sqrt_of_sq_le (by linarith)
  have hlam_eq : ‖hatLambdaAV σ d‖ = Real.sqrt (-hatMcal σ d) := by
    rw [norm_hatLambdaAV_eq, abs_of_neg hm_neg]
  rw [offDiagScale_def, hatPsi0_trace_of_neg hm_neg hatT, hatPsi0_eq_of_neg hm_neg hatT,
    show 2 * Real.cos (Real.sqrt (-hatMcal σ d) * hatT) / 2 =
      Real.cos (Real.sqrt (-hatMcal σ d) * hatT) by ring,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (by linarith : 0 < Real.sqrt (-hatMcal σ d))]
  have hsin_eq : |Real.sin (Real.sqrt (-hatMcal σ d) * hatT)| ≤
      |hatT * ‖hatLambdaAV σ d‖ - (k : ℝ) * Real.pi| := by
    rw [hlam_eq, mul_comm hatT]
    have hsin_k : Real.sin (Real.sqrt (-hatMcal σ d) * hatT) =
        (-1 : ℝ) ^ k * Real.sin (Real.sqrt (-hatMcal σ d) * hatT - (k : ℝ) * Real.pi) := by
      have := Real.sin_add_int_mul_pi (Real.sqrt (-hatMcal σ d) * hatT - (k : ℝ) * Real.pi) k
      rw [show Real.sqrt (-hatMcal σ d) * hatT - (k : ℝ) * Real.pi + (k : ℤ) * Real.pi =
        Real.sqrt (-hatMcal σ d) * hatT by push_cast; ring, zpow_natCast] at this
      rw [this, mul_comm]
    rw [hsin_k, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact Real.abs_sin_le_abs
  have hX0 := norm_hatX0_le (σ := σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hd
  have hdiv_le : |Real.sin (Real.sqrt (-hatMcal σ d) * hatT)| / Real.sqrt (-hatMcal σ d) ≤
      5 * |hatT * ‖hatLambdaAV σ d‖ - (k : ℝ) * Real.pi| := by
    rw [div_le_iff₀ (by linarith)]
    calc |Real.sin (Real.sqrt (-hatMcal σ d) * hatT)|
        ≤ |hatT * ‖hatLambdaAV σ d‖ - (k : ℝ) * Real.pi| := hsin_eq
      _ = 5 * |hatT * ‖hatLambdaAV σ d‖ - (k : ℝ) * Real.pi| * 0.2 := by ring
      _ ≤ 5 * |hatT * ‖hatLambdaAV σ d‖ - (k : ℝ) * Real.pi| * Real.sqrt (-hatMcal σ d) :=
        mul_le_mul_of_nonneg_left hw_lo (by positivity)
  have hmul := mul_le_mul hdiv_le hX0 (norm_nonneg _) (by positivity)
  exact hmul.trans (by nlinarith [abs_nonneg (hatT * ‖hatLambdaAV σ d‖ - (k : ℝ) * Real.pi)])

lemma hatC0_near_hatGamma0_1 {s0 d : ℝ} (hs : |s0 - hatGamma0_1| ≤ 0.0005)
    (hd : d ∈ Set.Icc (0 : ℝ) 0.002) :
    0.146 ≤ hatC0 s0 d ∧ hatC0 s0 d ≤ 0.148 := by
  have hs1 := hatGamma0_1_bounds
  have hs_mem : s0 ∈ Set.Icc (0.189 : ℝ) 0.191 := by
    rw [abs_le] at hs; constructor <;> linarith
  have hs_nn : 0 ≤ s0 := by linarith [hs_mem.1]
  have hrad_bds : 2.087 < (1 - 2 * s0) * (3 + 2 * s0) ∧ (1 - 2 * s0) * (3 + 2 * s0) < 2.104 := by
    rw [show (1 - 2 * s0) * (3 + 2 * s0) = 3 - 4 * s0 - 4 * s0 ^ 2 by ring]
    constructor <;> nlinarith [hs_mem.1, hs_mem.2]
  have hsq_lo : 1.444 < Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) :=
    Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have hsq_hi : Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) < 1.451 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; linarith)
  have ha_neg := hatA0_neg hs_nn hd.1
  have hden_pos : 0 < 24 * (-hatA0 s0 d) := by linarith
  have hden_bds : 33.072 ≤ 24 * (-hatA0 s0 d) ∧ 24 * (-hatA0 s0 d) ≤ 33.202 := by
    rw [hatA0_def, U2_00_def]; constructor <;> nlinarith [hs_mem.1, hs_mem.2, hd.1, hd.2]
  have heq : hatC0 s0 d =
      (4 * U2_10 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) +
        U2_20 * (1 - 2 * s0) * (3 + 2 * s0)) / (24 * (-hatA0 s0 d)) := by
    rw [hatC0_eq_hatHCP1Star_div (hatA0_ne_zero hs_nn hd.1), hatHCP1Star_def, Real.cos_zero,
      show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero, mul_one, mul_one]
    field_simp [hatA0_ne_zero hs_nn hd.1]; ring
  rw [heq, le_div_iff₀ hden_pos, div_le_iff₀ hden_pos, U2_10_def, U2_20_def]
  constructor <;> nlinarith [hs_mem.1, hs_mem.2, hrad_bds.1, hrad_bds.2, hsq_lo, hsq_hi]

lemma sin_ge_099_half_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 0.05) :
    0.99 * u ^ 2 ≤ 2 - 2 * Real.cos u := by
  have h1 : 2 - 2 * Real.cos u = 4 * Real.sin (u / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ u two_ne_zero]; ring
  have h2 := Real.sin_ge_sub_cube (by positivity : 0 ≤ u / 2)
  have hsq_u : u ^ 2 ≤ 0.05 ^ 2 := by nlinarith [hu0, hu1]
  have hcube : (u / 2) ^ 3 ≤ 0.001 * u := by
    rw [div_pow]; nlinarith [hsq_u, hu0]
  have hsin_ge : 0.498 * u ≤ Real.sin (u / 2) := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) hsin_ge 2
  rw [h1]; nlinarith [sq_nonneg u]

lemma norm_sub_ge_of_trace_gt_two {τ : ℝ} {c d : ℝ} (hd : 0 < d)
    (hc : 0 < c) (hcd : c * d ^ 2 ≤ 1) (htr : 2 + c * d ^ 2 < |τ|)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (μ0 : ℂ) (hμ0 : ‖μ0‖ = 1) :
    (Real.sqrt c / 2) * d ≤ ‖eigBranch sgn τ - μ0‖ := by
  have hcd_pos : 0 < c * d ^ 2 := mul_pos hc (sq_pos_of_pos hd)
  have hτ2 : 4 < τ ^ 2 := by
    have : (2 + c * d ^ 2) ^ 2 < τ ^ 2 := by
      simpa only [sq_abs] using pow_lt_pow_left₀ htr (by positivity) (by norm_num : 2 ≠ 0)
    nlinarith [sq_nonneg (c * d ^ 2)]
  have hdisc_gt : 2 * Real.sqrt c * d < Real.sqrt (τ ^ 2 - 4) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have h4a : 4 * c * d ^ 2 < τ ^ 2 - 4 := by
      have : (2 + c * d ^ 2) ^ 2 < τ ^ 2 := by
        simpa only [sq_abs] using pow_lt_pow_left₀ htr (by positivity) (by norm_num : 2 ≠ 0)
      nlinarith [sq_nonneg (c * d ^ 2)]
    rw [mul_pow, mul_pow, Real.sq_sqrt hc.le]; linarith
  have hcdisc : csqrtDisc τ = (Real.sqrt (τ ^ 2 - 4) : ℂ) := by
    rw [csqrtDisc_def]; split_ifs with h
    · rfl
    · exact absurd hτ2.le h
  set r : ℝ := Real.sqrt (τ ^ 2 - 4)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  set big : ℝ := (|τ| + r) / 2
  have hbig_gt : 1 + Real.sqrt c * d < big := by dsimp [big, r]; linarith
  have hsc : Real.sqrt c * d ≤ 1 := by
    have hsq : (Real.sqrt c * d) ^ 2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt hc.le]; exact hcd
    nlinarith [Real.sqrt_nonneg c]
  have hsub_one_div (denom : ℝ) (hden_gt : 1 + Real.sqrt c * d < denom) :
      (Real.sqrt c / 2) * d ≤ 1 - 1 / denom := by
    have hscd_nn : 0 ≤ Real.sqrt c * d := mul_nonneg (Real.sqrt_nonneg c) hd.le
    have hden_pos : 0 < denom := by linarith
    have hinv : 1 / denom ≤ 1 / (1 + Real.sqrt c * d) :=
      one_div_le_one_div_of_le (by linarith) hden_gt.le
    have hfrac : (Real.sqrt c / 2) * d ≤ Real.sqrt c * d / (1 + Real.sqrt c * d) := by
      rw [show (Real.sqrt c / 2) * d = (Real.sqrt c * d) / 2 by ring,
        div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have h1eq : 1 - 1 / (1 + Real.sqrt c * d) = Real.sqrt c * d / (1 + Real.sqrt c * d) := by
      field_simp [(by linarith : 1 + Real.sqrt c * d ≠ 0)]; ring
    linarith
  rcases le_or_gt 0 τ with hpos | hneg
  · have hτ_pos : 0 < τ := by linarith [abs_of_nonneg hpos]
    have hbr_re : eigBranch sgn τ = (((τ + sgn * r) / 2 : ℝ) : ℂ) := by
      rw [eigBranch_def, hcdisc]; push_cast; ring
    have hnorm_eq : ‖eigBranch sgn τ‖ = |(τ + sgn * r) / 2| := by
      rw [hbr_re, Complex.norm_real, Real.norm_eq_abs]
    have hprod_eq : ((τ + r) / 2) * ((τ - r) / 2) = 1 := by
      have : r ^ 2 = τ ^ 2 - 4 := Real.sq_sqrt (by linarith)
      linear_combination -(1 / 4 : ℝ) * this
    have hr_lt : r < τ := (Real.sqrt_lt' hτ_pos).mpr (by linarith)
    rcases hsgn with rfl | rfl
    · have hge : 1 + Real.sqrt c * d < ‖eigBranch 1 τ‖ := by
        rw [hnorm_eq, one_mul, abs_of_pos (by linarith)]
        dsimp [big] at hbig_gt; rwa [abs_of_nonneg hpos] at hbig_gt
      have htri : ‖eigBranch 1 τ‖ - ‖μ0‖ ≤ ‖eigBranch 1 τ - μ0‖ :=
        sub_le_iff_le_add.mpr (by simpa using norm_add_le (eigBranch 1 τ - μ0) μ0)
      rw [hμ0] at htri
      linarith [show (Real.sqrt c / 2) * d ≤ Real.sqrt c * d by nlinarith [Real.sqrt_nonneg c]]
    · have hnorm_sm : ‖eigBranch (-1) τ‖ = 1 / ((τ + r) / 2) := by
        rw [hnorm_eq, abs_of_pos (by linarith : 0 < (τ + (-1) * r) / 2),
          eq_div_iff (by linarith : (τ + r) / 2 ≠ 0)]
        linear_combination hprod_eq
      have hden_ge : 1 + Real.sqrt c * d < (τ + r) / 2 := by
        dsimp [big] at hbig_gt; rwa [abs_of_nonneg hpos] at hbig_gt
      have hsub := hsub_one_div ((τ + r) / 2) hden_ge
      have htri : ‖μ0‖ - ‖eigBranch (-1) τ‖ ≤ ‖eigBranch (-1) τ - μ0‖ := by
        rw [norm_sub_rev]
        exact sub_le_iff_le_add.mpr
          (by simpa using norm_add_le (μ0 - eigBranch (-1) τ) (eigBranch (-1) τ))
      rw [hμ0, hnorm_sm] at htri; linarith
  · have hbr_re : eigBranch sgn τ = (((τ + sgn * r) / 2 : ℝ) : ℂ) := by
      rw [eigBranch_def, hcdisc]; push_cast; ring
    have hnorm_eq : ‖eigBranch sgn τ‖ = |(τ + sgn * r) / 2| := by
      rw [hbr_re, Complex.norm_real, Real.norm_eq_abs]
    have hprod_eq : ((-τ + r) / 2) * ((-τ - r) / 2) = 1 := by
      have : r ^ 2 = τ ^ 2 - 4 := Real.sq_sqrt (by linarith)
      linear_combination -(1 / 4 : ℝ) * this
    have hr_lt : r < -τ := (Real.sqrt_lt' (by linarith)).mpr (by linarith)
    rcases hsgn with rfl | rfl
    · have hnorm_sm : ‖eigBranch 1 τ‖ = 1 / ((-τ + r) / 2) := by
        rw [hnorm_eq, one_mul, abs_of_neg (by linarith : (τ + r) / 2 < 0),
          eq_div_iff (by linarith : (-τ + r) / 2 ≠ 0)]
        linear_combination hprod_eq
      have hden_ge : 1 + Real.sqrt c * d < (-τ + r) / 2 := by
        dsimp [big] at hbig_gt; rwa [abs_of_neg hneg] at hbig_gt
      have hsub := hsub_one_div ((-τ + r) / 2) hden_ge
      have htri : ‖μ0‖ - ‖eigBranch 1 τ‖ ≤ ‖eigBranch 1 τ - μ0‖ := by
        rw [norm_sub_rev]
        exact sub_le_iff_le_add.mpr
          (by simpa using norm_add_le (μ0 - eigBranch 1 τ) (eigBranch 1 τ))
      rw [hμ0, hnorm_sm] at htri; linarith
    · have hge : 1 + Real.sqrt c * d < ‖eigBranch (-1) τ‖ := by
        rw [hnorm_eq, neg_one_mul, ← sub_eq_add_neg, abs_of_neg (by linarith)]
        rw [show -((τ - r) / 2) = (-τ + r) / 2 by ring]
        dsimp [big] at hbig_gt; rwa [abs_of_neg hneg] at hbig_gt
      have htri : ‖eigBranch (-1) τ‖ - ‖μ0‖ ≤ ‖eigBranch (-1) τ - μ0‖ :=
        sub_le_iff_le_add.mpr (by simpa using norm_add_le (eigBranch (-1) τ - μ0) μ0)
      rw [hμ0] at htri
      linarith [show (Real.sqrt c / 2) * d ≤ Real.sqrt c * d by nlinarith [Real.sqrt_nonneg c]]

lemma norm_muCP0True_eq_one_of_neg {L Γ : ℝ} (hL : L ≠ 0)
    (hm : hatMcal (Γ / L) (delta L) < 0) : ‖muCP0True Γ L‖ = 1 := by
  have hlam : hatLambdaAV (Γ / L) (delta L) =
      Complex.I * (Real.sqrt (-hatMcal (Γ / L) (delta L)) : ℂ) := by
    rw [hatLambdaAV_def]; split_ifs with h <;> [linarith; rfl]
  rw [muCP0True_eq_hat hL, hlam, show (hatT0 (Γ / L) (delta L) : ℂ) *
      (Complex.I * (Real.sqrt (-hatMcal (Γ / L) (delta L)) : ℂ)) =
      ((hatT0 (Γ / L) (delta L) * Real.sqrt (-hatMcal (Γ / L) (delta L)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma roots_of_monodromy4D_cases {L Γ0 : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L)) {μ : ℂ}
    (hr : ((monodromy4D L Γ0).map Complex.ofReal).charpoly.IsRoot μ) :
    μ = 1 ∨ μ = eigBranch 1 (monodromyNormal L Γ0).trace ∨
      μ = eigBranch (-1) (monodromyNormal L Γ0).trace := by
  have hcp := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (monodromy4D_charpoly_eq hL hE)
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one] at hcp
  have h4 : (monodromy4D L Γ0).map Complex.ofReal = (monodromy4D L Γ0).map (algebraMap ℝ ℂ) := by
    ext; rfl
  have hN :
      (monodromyNormal L Γ0).map Complex.ofReal =
        (monodromyNormal L Γ0).map (algebraMap ℝ ℂ) := by
    ext; rfl
  rw [Polynomial.IsRoot.def, h4, Matrix.charpoly_map, hcp, Polynomial.eval_mul,
    ← Matrix.charpoly_map, ← hN, mul_eq_zero] at hr
  rcases hr with hrN | hr1
  · have hdet := monodromyNormal_det hL hE
    rw [← Polynomial.IsRoot.def, Polynomial.IsRoot.def, ODE.isPlanarCharRoot_iff_charpoly,
      ODE.isPlanarCharRoot_iff, ← Matrix.trace_fin_two, ← Matrix.det_fin_two, hdet,
      Complex.ofReal_one] at hrN
    set τ := (monodromyNormal L Γ0).trace
    have hfac : (μ - eigBranch 1 τ) * (μ - eigBranch (-1) τ) = 0 := by
      have hsum : eigBranch 1 τ + eigBranch (-1) τ = (τ : ℂ) := by
        simp only [eigBranch_def, Complex.ofReal_one, Complex.ofReal_neg]; ring
      have hprod := eigPlus_mul_eigMinus τ
      linear_combination hrN - μ * hsum + hprod
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h2))
  · left; simpa [sub_eq_zero] using hr1

lemma fixed_hatGamma0_1_trace_lt :
    ∃ d0 ∈ Set.Ioc 0 deltaMax, ∀ L ∈ Set.Ioc 0 LMax, delta L ≤ d0 →
      let Γ0 := hatGamma0_1 * L
      Γ0 ∈ Set.Icc 0 (0.49 * L) ∧
        calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) ∧
        (monodromyNormal L Γ0).trace < -2 - 8 * (delta L) ^ 2 ∧
        0.5 ≤ ‖(1 : ℂ) - muCP0True (GammaCP0 Γ0 L) L‖ := by
  obtain ⟨MM, hMM_pos, hMaster⟩ := monodromyNormal_trace_master
  obtain ⟨dN, hdN_pos, rN, hrN_pos, MN, hMN_pos, hdN_le, hNdet⟩ :=
    hatN1_det_near_resonance 1 (Or.inl rfl)
  obtain ⟨Cx2, hCx2_pos, hPhase⟩ := hatPhase_sub_phi0Circ_le
  let d0 : ℝ := min (min dN 0.001) (min (0.05 / (Cx2 + 1)) (min (0.01 / (MN + 1))
    (0.1 / (MM * 80 + 100))))
  have hd0_pos : 0 < d0 := by positivity
  have hd0_max : d0 ≤ deltaMax := ((min_le_left _ _).trans (min_le_left _ _)).trans hdN_le
  refine ⟨d0, ⟨hd0_pos, hd0_max⟩, fun L hL hd_le ↦ ?_⟩
  intro Γ0
  set d := delta L; set s0 := hatGamma0_1; set σ0 := sigma0OfInit s0 d
  have hd_pos : 0 < d := delta_pos hL.1
  have hd_dN : d ∈ Set.Ioc 0 dN :=
    ⟨hd_pos, hd_le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hd_001 : d ≤ 0.001 := hd_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs0_mem : s0 ∈ Set.Icc (0 : ℝ) 0.49 :=
    ⟨by linarith only [hatGamma0_1_bounds.1], by linarith only [hatGamma0_1_bounds.2]⟩
  have hΓ0_mem : Γ0 ∈ Set.Icc 0 (0.49 * L) :=
    ⟨mul_nonneg hs0_mem.1 hL.1.le, by nlinarith only [hs0_mem.2, hL.1]⟩
  have hEhat := hatHCPCirc_admissible_of_le_40 ⟨hd_pos.le, hd_le.trans hd0_max⟩
    ⟨hs0_mem.1, by linarith only [hatGamma0_1_bounds.2]⟩
  have hE_mem : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) := by
    have hE_eq := calHCPCirc_eq_hatHCPCirc (L := L) (s := s0) (h := 0) hL.1
    have hG_eq : L * s0 = Γ0 := by dsimp [Γ0]; ring
    rw [hG_eq] at hE_eq
    change calHCP L 0 Γ0 0 0 = _ at hE_eq
    rw [hE_eq, EMin_eq hL.1, EMax_eq hL.1]
    have hk : 0 ≤ rho0 / (16 * L ^ 6) := by positivity [rho0_pos]
    exact ⟨mul_le_mul_of_nonneg_left hEhat.1 hk, mul_le_mul_of_nonneg_left hEhat.2 hk⟩
  have hC0 := hatC0_near_hatGamma0_1 (s0 := s0) (d := d)
    (by simp [s0]; norm_num) ⟨hd_pos.le, by linarith only [hd_001]⟩
  have hσ0_19 : σ0 ∈ Set.Icc (0.189 : ℝ) 0.191 := by
    have h1_lo : (0.189897 : ℝ) < s0 := hatGamma0_1_bounds.1
    have h1_hi : s0 < (0.189898 : ℝ) := hatGamma0_1_bounds.2
    have hmul_nn : 0 ≤ d * hatC0 s0 d := mul_nonneg hd_pos.le (by linarith only [hC0.1])
    have hmul : d * hatC0 s0 d ≤ 0.001 * 0.148 :=
      mul_le_mul hd_001 hC0.2 (by linarith only [hC0.1]) (by norm_num)
    dsimp [σ0]; rw [sigma0OfInit_def]
    exact ⟨by linarith only [h1_lo, hmul_nn], by linarith only [h1_hi, hmul]⟩
  have hσ0_11 : σ0 ∈ Set.Icc (0.11 : ℝ) 0.495 :=
    ⟨by linarith only [hσ0_19.1], by linarith only [hσ0_19.2]⟩
  have hm_neg : hatMcal σ0 d < 0 :=
    (hatMcal_neg_of_mem_11_495 hσ0_11 ⟨hd_pos.le, hd_le.trans hd0_max⟩).2.2
  set hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
  set x := hatT * ‖hatLambdaAV σ0 d‖
  have hp_bd := hPhase s0 hs0_mem d ⟨hd_pos.le, hd_le.trans hd0_max⟩ hEhat hσ0_11
  have hphi_sub : phi0Circ σ0 - Real.pi =
      (Real.pi / 2) * ((20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18) *
        (d * hatC0 s0 d)) / ((1 + 2 * σ0) * (1 + 2 * hatGamma0_1)) := by
    conv_lhs => rw [← one_mul Real.pi, ← phi0Circ_eq_pi_one]
    rw [phi0Circ_sub_eq (by linarith only [hσ0_19.1]) (by linarith only [hatGamma0_1_bounds.1])]
    dsimp [σ0]; rw [sigma0OfInit_def, show s0 + d * hatC0 s0 d - hatGamma0_1 = d * hatC0 s0 d by
      dsimp [s0]; ring]
  have hslope_hi : (Real.pi / 2) * (20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18) /
      ((1 + 2 * σ0) * (1 + 2 * hatGamma0_1)) ≤ 22.5 := by
    have hnum_le : 20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18 ≤ 27.1 := by
      nlinarith only [hσ0_19.1, hσ0_19.2, hatGamma0_1_bounds.1, hatGamma0_1_bounds.2]
    have hden_ge : 1.901 ≤ (1 + 2 * σ0) * (1 + 2 * hatGamma0_1) := by
      nlinarith only [hσ0_19.1, hatGamma0_1_bounds.1]
    have hpi := Real.pi_lt_d4
    rw [div_le_iff₀ (by linarith only [hden_ge])]
    nlinarith only [hnum_le, hden_ge, hpi]
  have hx_pi : |x - Real.pi| ≤ 3.4 * d := by
    have hCx2_d : Cx2 * d ≤ 0.05 := by
      have h1 : d ≤ 0.05 / (Cx2 + 1) :=
        hd_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by linarith only [hCx2_pos])] at h1
      nlinarith only [h1, hd_pos]
    have hphi_bd : |phi0Circ σ0 - Real.pi| ≤ 3.35 * d := by
      have h1 : 0 ≤ (Real.pi / 2) * (20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18) /
          ((1 + 2 * σ0) * (1 + 2 * hatGamma0_1)) :=
        div_nonneg (mul_nonneg (by positivity [Real.pi_pos])
          (by nlinarith only [hσ0_19.1, hatGamma0_1_bounds.1]))
          (by nlinarith only [hσ0_19.1, hatGamma0_1_bounds.1])
      rw [hphi_sub, show (Real.pi / 2) * ((20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18) *
          (d * hatC0 s0 d)) / ((1 + 2 * σ0) * (1 + 2 * hatGamma0_1)) =
        ((Real.pi / 2) * (20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18) /
          ((1 + 2 * σ0) * (1 + 2 * hatGamma0_1))) * (d * hatC0 s0 d) by ring,
        abs_mul, abs_of_nonneg h1, abs_mul, abs_of_pos hd_pos,
        abs_of_nonneg (by linarith only [hC0.1])]
      calc _ ≤ 22.5 * (d * 0.148) :=
            mul_le_mul hslope_hi (mul_le_mul_of_nonneg_left hC0.2 hd_pos.le)
              (mul_nonneg hd_pos.le (by linarith only [hC0.1])) (by norm_num)
        _ ≤ 3.35 * d := by nlinarith only [hd_pos]
    rw [show x - Real.pi = (x - phi0Circ σ0) + (phi0Circ σ0 - Real.pi) by ring]
    exact (abs_add_le _ _).trans (by nlinarith only [hp_bd, hCx2_d, hphi_bd, hd_pos])
  have hτ0_eq : (hatPsi0 σ0 d hatT).trace = 2 * Real.cos x :=
    ((hatPsi0_trace_eigBranch (σ := σ0) (d := d)
      (hatPeriodOfEnergy_pos ⟨hd_pos.le, hd_le.trans hd0_max⟩ hEhat).le).2 hm_neg).1
  have hτ0_ub : (hatPsi0 σ0 d hatT).trace ≤ -2 + (3.4 * d) ^ 2 := by
    rw [hτ0_eq, show 2 * Real.cos x = -2 * Real.cos (x - Real.pi) by
      rw [Real.cos_sub_pi]; ring]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := x - Real.pi)
    have hsq : (x - Real.pi) ^ 2 ≤ (3.4 * d) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx_pi 2
    linarith only [hcos, hsq]
  have hN_det := (hNdet d hd_dN s0 (by simpa using hrN_pos.le)).2.2.2
  simp only [↓reduceIte, sub_self, abs_zero, zero_add] at hN_det
  have hMN_d : MN * d ≤ 0.01 := by
    have h1 : d ≤ 0.01 / (MN + 1) :=
      hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by linarith only [hMN_pos])] at h1
    nlinarith only [h1, hd_pos]
  have hdet_lb : 20.69 ≤ -(hatN1 s0 d hatT).det := by
    rw [hatN1Limit_det_one] at hN_det
    linarith only [(abs_le.mp hN_det).2, hatN1ResCoeff1_sq_bounds.1, hMN_d]
  have hoff_le : offDiagScale σ0 d hatT ≤ 68 * d := by
    refine (offDiagScale_11_40_le ⟨by linarith only [hσ0_19.1], by linarith only [hσ0_19.2]⟩
      ⟨hd_pos.le, hd_le.trans hd0_max⟩ 1).trans ?_
    have hx' : |hatT * ‖hatLambdaAV σ0 d‖ - ((1 : ℕ) : ℝ) * Real.pi| ≤ 3.4 * d := by
      simpa only [Nat.cast_one, one_mul] using hx_pi
    exact (mul_le_mul_of_nonneg_left hx' (by norm_num)).trans_eq (by ring)
  have hdiv_eq : Γ0 / L = s0 := by dsimp [Γ0]; field_simp [hL.1.ne']; rfl
  have hm_bd : |(monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace -
      -(1 / 2) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det| ≤
      MM * (offDiagScale σ0 d hatT * d ^ 2 + d ^ 3) := by
    have hm_raw := hMaster L hL Γ0 hΓ0_mem hE_mem
    dsimp only at hm_raw
    rwa [hdiv_eq] at hm_raw
  have hMM_d : MM * (68 * d * d ^ 2 + d ^ 3) ≤ 0.1 * d ^ 2 := by
    have h1 : d ≤ 0.1 / (MM * 80 + 100) :=
      hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by linarith only [hMM_pos])] at h1
    nlinarith only [h1, sq_nonneg d, hd_pos, hMM_pos]
  have hτ0_ge_neg2 : -2 ≤ (hatPsi0 σ0 d hatT).trace := by
    rw [hτ0_eq]; linarith only [Real.neg_one_le_cos x]
  have hτ0_le_neg199 : (hatPsi0 σ0 d hatT).trace ≤ -1.99 := by
    nlinarith only [hτ0_ub, hd_001, hd_pos]
  have hshift_ub : -(1 / 2 : ℝ) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det ≤
      -20.58 * d ^ 2 := by
    set τ0 := (hatPsi0 σ0 d hatT).trace
    set detN := (hatN1 s0 d hatT).det
    have h1 : 1.99 / 2 * 20.69 ≤ (-(1 / 2 : ℝ) * τ0) * (-detN) :=
      mul_le_mul (by linarith only [hτ0_le_neg199]) hdet_lb (by norm_num)
        (by linarith only [hτ0_le_neg199])
    have h2 : (-(1 / 2 : ℝ) * τ0) * (-detN) * d ^ 2 =
        -(-(1 / 2 : ℝ) * τ0 * d ^ 2 * detN) := by ring
    have h1' := mul_le_mul_of_nonneg_right h1 (sq_nonneg d)
    rw [h2] at h1'
    have h3 : 20.58 * d ^ 2 ≤ 1.99 / 2 * 20.69 * d ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg d)
    linarith only [h1', h3]
  have htr_lt : (monodromyNormal L Γ0).trace < -2 - 8 * d ^ 2 := by
    have hm_rhs : MM * (offDiagScale σ0 d hatT * d ^ 2 + d ^ 3) ≤
        MM * (68 * d * d ^ 2 + d ^ 3) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hoff_le (sq_nonneg d)) le_rfl) hMM_pos.le
    have hm1 : (monodromyNormal L Γ0).trace ≤ (hatPsi0 σ0 d hatT).trace +
        (-(1 / 2 : ℝ) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det) +
        MM * (68 * d * d ^ 2 + d ^ 3) := by
      linarith only [(abs_le.mp hm_bd).2, hm_rhs]
    have hd2_pos := sq_pos_of_pos hd_pos
    have hsq34 : (3.4 * d) ^ 2 = 11.56 * d ^ 2 := by ring
    linarith only [hm1, hτ0_ub, hshift_ub, hMM_d, hd2_pos, hsq34]
  have hmu_1 : 0.5 ≤ ‖(1 : ℂ) - muCP0True (GammaCP0 Γ0 L) L‖ := by
    have heq_hat := muCP0True_GammaCP0_eq_hat (Γ0 := Γ0) hL.1.ne'
    have hdiv : Γ0 / L = s0 := by dsimp [Γ0]; field_simp [hL.1.ne']; rfl
    rw [hdiv] at heq_hat
    have hσ_eq : hatGammaCP0 s0 d = σ0 := by
      dsimp [σ0]; rw [hatGammaCP0_def, sigma0OfInit_def]
    have hres_eq : (hatT0 σ0 d : ℂ) * hatLambdaAV σ0 d = Complex.I * (resPhase σ0 d : ℂ) := by
      have hlam : hatLambdaAV σ0 d = Complex.I * (‖hatLambdaAV σ0 d‖ : ℂ) := by
        rw [norm_hatLambdaAV_eq, abs_of_neg hm_neg, hatLambdaAV_def]
        split_ifs with h <;> [exact absurd h hm_neg.not_ge; rfl]
      rw [hlam, resPhase_def]; push_cast; ring
    have hres_diff : |resPhase σ0 d - Real.pi| ≤ 0.1 := by
      have hid : resPhase σ0 d - Real.pi =
          (resPhase σ0 d - phi0Circ σ0) + (phi0Circ σ0 - Real.pi) := by ring
      have hres_phi : |resPhase σ0 d - phi0Circ σ0| ≤ 0.05 := by
        have hres_sq : |resPhase σ0 d ^ 2 - phi0Circ σ0 ^ 2| ≤ 256 * d ^ 2 := by
          have hu_pos : 0 < 1 + d * U2_00 / 2 := by rw [U2_00_def]; positivity [hd_pos]
          have hv_pos : 0 < 1 + 2 * σ0 := by linarith only [hσ0_11.1]
          have ha0_abs : |hatA0 σ0 d| = (1 + 2 * σ0) * (1 + d * U2_00 / 2) := by
            rw [hatA0_def, abs_mul, abs_neg, abs_of_pos hv_pos, abs_of_pos hu_pos]
          have hm_eq : -hatMcal σ0 d = (1 / 16 : ℝ) * (aCirc σ0 ^ 2 * (1 + d * U2_00 / 2) ^ 2 -
              (5 * U2_10 / 3 * d * bCirc σ0) ^ 2) := by
            rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def]; ring
          have hid2 : resPhase σ0 d ^ 2 - phi0Circ σ0 ^ 2 = -(Real.pi ^ 2 / 4) *
              (((5 * U2_10 / 3) * d * bCirc σ0) / ((1 + 2 * σ0) * (1 + d * U2_00 / 2))) ^ 2 := by
            rw [resPhase_def, mul_pow, hatT0_def, div_pow, ha0_abs, norm_hatLambdaAV_eq,
              Real.sq_sqrt (abs_nonneg _), abs_of_neg hm_neg, hm_eq, phi0Circ_def]
            set u := 1 + d * U2_00 / 2; set v := 1 + 2 * σ0
            have hu0 : u ≠ 0 := hu_pos.ne'; have hv0 : v ≠ 0 := hv_pos.ne'
            field_simp [hv0, hu0]; ring
          rw [hid2, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg (sq_nonneg _)]
          have hpi2 : Real.pi ^ 2 / 4 ≤ 4 := by
            nlinarith only [Real.pi_lt_four, Real.pi_pos]
          have hq_abs : |((5 * U2_10 / 3) * d * bCirc σ0) /
              ((1 + 2 * σ0) * (1 + d * U2_00 / 2))| ≤ 8 * d := by
            have hb := bCirc_abs_le (σ := σ0) ⟨by linarith only [hσ0_11.1], hσ0_11.2⟩
            have hdu : 0 ≤ d * U2_00 / 2 := mul_nonneg (mul_nonneg hd_pos.le U2_00_pos.le)
              (by norm_num)
            have hden : 1 ≤ (1 + 2 * σ0) * (1 + d * U2_00 / 2) := by
              nlinarith only [hσ0_11.1, hdu]
            rw [abs_div, abs_of_pos (mul_pos hv_pos hu_pos)]
            refine (div_le_self (abs_nonneg _) hden).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos (by rw [U2_10_def]; positivity),
              abs_of_nonneg hd_pos.le, U2_10_def]
            nlinarith only [hb, hd_pos]
          have hq_sq : (((5 * U2_10 / 3) * d * bCirc σ0) /
              ((1 + 2 * σ0) * (1 + d * U2_00 / 2))) ^ 2 ≤ 64 * d ^ 2 := by
            simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hq_abs 2).trans_eq (by ring)
          exact (mul_le_mul hpi2 hq_sq (sq_nonneg _) (by norm_num)).trans_eq (by ring)
        have hphi1 : 1 ≤ phi0Circ σ0 := by
          rw [phi0Circ_def, aCirc_def]; have hpi := Real.pi_gt_three
          have ha_ge : 2.0 ≤ -(1 - 16 * σ0 - 20 * σ0 ^ 2) := by
            nlinarith only [hσ0_19.1, hσ0_19.2]
          rw [le_div_iff₀ (by linarith only [hσ0_19.1])]
          nlinarith only [hpi, ha_ge, hσ0_19.1, hσ0_19.2]
        have hsum1 : 1 ≤ resPhase σ0 d + phi0Circ σ0 := by
          have hres_nn : 0 ≤ resPhase σ0 d := by
            rw [resPhase_def]
            exact mul_nonneg (hatT0_pos (by linarith only [hσ0_11.1]) hd_pos.le).le (norm_nonneg _)
          linarith only [hphi1, hres_nn]
        have hdiff_eq : resPhase σ0 d - phi0Circ σ0 =
            (resPhase σ0 d ^ 2 - phi0Circ σ0 ^ 2) / (resPhase σ0 d + phi0Circ σ0) := by
          field_simp [(by linarith only [hsum1] : resPhase σ0 d + phi0Circ σ0 ≠ 0)]; ring
        rw [hdiff_eq, abs_div, abs_of_pos (by linarith only [hsum1] :
          0 < resPhase σ0 d + phi0Circ σ0)]
        exact ((div_le_self (abs_nonneg _) hsum1).trans hres_sq).trans
          (by nlinarith only [hd_pos, hd_001])
      have hphi_01 : |phi0Circ σ0 - Real.pi| ≤ 0.01 := by
        have h1 : 0 ≤ (Real.pi / 2) * (20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18) /
            ((1 + 2 * σ0) * (1 + 2 * hatGamma0_1)) :=
          div_nonneg (mul_nonneg (by positivity [Real.pi_pos])
            (by nlinarith only [hσ0_19.1, hatGamma0_1_bounds.1]))
            (by nlinarith only [hσ0_19.1, hatGamma0_1_bounds.1])
        rw [hphi_sub, show (Real.pi / 2) *
            ((20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18) * (d * hatC0 s0 d)) /
            ((1 + 2 * σ0) * (1 + 2 * hatGamma0_1)) =
          ((Real.pi / 2) * (20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18) /
            ((1 + 2 * σ0) * (1 + 2 * hatGamma0_1))) * (d * hatC0 s0 d) by ring,
          abs_mul, abs_of_nonneg h1, abs_mul, abs_of_pos hd_pos,
          abs_of_nonneg (by linarith only [hC0.1])]
        calc _ ≤ 22.5 * (d * 0.148) :=
              mul_le_mul hslope_hi (mul_le_mul_of_nonneg_left hC0.2 hd_pos.le)
                (mul_nonneg hd_pos.le (by linarith only [hC0.1])) (by norm_num)
          _ ≤ 0.01 := by nlinarith only [hd_pos, hd_001]
      rw [hid]; exact (abs_add_le _ _).trans (by linarith only [hres_phi, hphi_01])
    have hre_neg : (muCP0True (GammaCP0 Γ0 L) L).re ≤ -0.9 := by
      have heq_c : muCP0True (GammaCP0 Γ0 L) L =
          Complex.exp ((resPhase σ0 d : ℂ) * Complex.I) := by
        rw [heq_hat, hσ_eq, hres_eq, mul_comm]
      rw [heq_c, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
        Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero]
      rw [show Real.cos (resPhase σ0 d) = -Real.cos (resPhase σ0 d - Real.pi) by
        rw [Real.cos_sub_pi]; ring]
      have hcos_ge := Real.one_sub_sq_div_two_le_cos (x := resPhase σ0 d - Real.pi)
      have hsq_r : (resPhase σ0 d - Real.pi) ^ 2 ≤ 0.1 ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hres_diff 2
      linarith only [hcos_ge, hsq_r]
    have hre_sub : (1.9 : ℝ) ≤ ((1 : ℂ) - muCP0True (GammaCP0 Γ0 L) L).re := by
      simp only [Complex.sub_re, Complex.one_re]; linarith only [hre_neg]
    exact (by norm_num : (0.5 : ℝ) ≤ 1.9).trans (hre_sub.trans (Complex.re_le_norm _))
  exact ⟨hΓ0_mem, hE_mem, htr_lt, hmu_1⟩

/-- Resonant counterexamples refuting Theorem `\ref{prop:eigenvalues_monodromy}` at `k = 1, 2`
exact resonances (`c_1 = 2`, `c_2 = 0.1`) and at fixed `s_0 = \hat{\Gamma}_0^{(1)}`. -/
theorem erratum_prop_eigenvalues_monodromy_resonance :
    (∀ k : ℕ, k = 1 ∨ k = 2 →
      let c : ℝ := if k = 1 then 2 else 0.1
      ∃ d0 ∈ Set.Ioc 0 deltaMax, ∀ d ∈ Set.Ioc 0 d0,
        let L := LOfDelta d
        ∃ Γ0 ∈ Set.Icc 0 (0.49 * L),
          L ∈ Set.Ioc 0 LMax ∧ calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) ∧
          ∀ μ : ℂ, ((monodromyNormal L Γ0).map Complex.ofReal).charpoly.IsRoot μ →
            c * d ≤ ‖μ - muCP0True (GammaCP0 Γ0 L) L‖) ∧
    (∃ d0 ∈ Set.Ioc 0 deltaMax, ∀ L ∈ Set.Ioc 0 LMax, delta L ≤ d0 →
      let Γ0 := hatGamma0_1 * L
      Γ0 ∈ Set.Icc 0 (0.49 * L) ∧ calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) ∧
        ∀ μ : ℂ, ((monodromy4D L Γ0).map Complex.ofReal).charpoly.IsRoot μ →
          delta L ≤ ‖μ - muCP0True (GammaCP0 Γ0 L) L‖) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · intro c
    obtain ⟨d0, hd0_pos, hd0_max, hRes⟩ := erratum_lem_trace_fondamental_matrix_resonance k hk
    obtain ⟨MT, _, hPer⟩ := hatPeriodOfEnergy_first_order
    let ctr : ℝ := if k = 1 then 20 else 0.08
    let d1 : ℝ := min d0 (min 0.05 (0.2 / (MT + 1)))
    have hd1_pos : 0 < d1 := by positivity
    refine ⟨d1, ⟨hd1_pos, (min_le_left _ _).trans hd0_max⟩, fun d hd ↦ ?_⟩
    obtain ⟨Γ0, hΓ0, hL, hE, hphi_eq, _, _, _, htr_gt⟩ :=
      hRes d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩
    refine ⟨Γ0, hΓ0, hL, hE, fun μ hrN ↦ ?_⟩
    set L := LOfDelta d
    have hdL : delta L = d := delta_LOfDelta hd.1.le
    obtain ⟨hd_set, hs0_mem, hEhat, hσ0_495, _, _, _⟩ := monodromy_setup hL hΓ0 hE
    have hd_max' : d ≤ deltaMax := hdL ▸ hd_set.2
    rw [hdL] at hσ0_495 hEhat
    have hT_le_65 : hatPeriodOfEnergy d (hatHCPCirc (Γ0 / L) 0 d) ≤ 6.5 := by
      have h1 := hPer d (Γ0 / L) ⟨hd.1.le, hd_max'⟩ ⟨hs0_mem.1, by linarith [hs0_mem.2]⟩ hEhat
      have h2 : 2 * Real.pi / (1 + 2 * (Γ0 / L)) ≤ 2 * Real.pi :=
        div_le_self (by positivity) (by linarith [hs0_mem.1])
      have hMTd : MT * d ≤ 0.2 := by
        have hd_m := hd.2.trans ((min_le_right _ _).trans (min_le_right _ _))
        rw [le_div_iff₀ (by positivity)] at hd_m; nlinarith [hd.1]
      linarith [(abs_le.mp h1).2, Real.pi_lt_d2]
    have hσ0_gt_11 : 0.11 < sigma0OfInit (Γ0 / L) d := by
      by_contra hle; push Not at hle
      have hnz := hatLambdaAV_near_zero_bds ⟨hσ0_495.1, by linarith⟩ ⟨hd.1.le, hd_max'⟩
      have hd_05 : d ≤ 0.05 := hd.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hlam_le : ‖hatLambdaAV (sigma0OfInit (Γ0 / L) d) d‖ ≤ 0.33 := by
        rcases le_or_gt 0 (hatMcal (sigma0OfInit (Γ0 / L) d) d) with hm | hm
        · exact (hnz.1 hm).trans (by linarith)
        · exact (hnz.2 hm).trans (by norm_num)
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by rcases hk with rfl | rfl <;> norm_num
      have hx_lt : hatPeriodOfEnergy d (hatHCPCirc (Γ0 / L) 0 d) *
          ‖hatLambdaAV (sigma0OfInit (Γ0 / L) d) d‖ < (k : ℝ) * Real.pi := by
        have hpi := Real.pi_gt_three
        have hm1 : hatPeriodOfEnergy d (hatHCPCirc (Γ0 / L) 0 d) *
            ‖hatLambdaAV (sigma0OfInit (Γ0 / L) d) d‖ ≤ 6.5 * 0.33 :=
          mul_le_mul hT_le_65 hlam_le (norm_nonneg _) (by positivity)
        nlinarith [Real.pi_pos]
      exact hx_lt.ne hphi_eq
    have hm_neg : hatMcal (GammaCP0 Γ0 L / L) (delta L) < 0 := by
      rw [GammaCP0_div_eq hL.1.ne', hdL,
        show hatGammaCP0 (Γ0 / L) d = sigma0OfInit (Γ0 / L) d by
          rw [hatGammaCP0_def, sigma0OfInit_def]]
      exact (hatMcal_neg_of_mem_11_495 ⟨hσ0_gt_11.le, hσ0_495.2⟩ ⟨hd.1.le, hd_max'⟩).2.2
    have hdet := monodromyNormal_det hL hE
    rw [Polynomial.IsRoot.def, ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
      ← Matrix.trace_fin_two, ← Matrix.det_fin_two, hdet, Complex.ofReal_one] at hrN
    have hfac : (μ - eigBranch 1 (monodromyNormal L Γ0).trace) *
        (μ - eigBranch (-1) (monodromyNormal L Γ0).trace) = 0 := by
      have hsum : eigBranch 1 (monodromyNormal L Γ0).trace +
          eigBranch (-1) (monodromyNormal L Γ0).trace =
          ((monodromyNormal L Γ0).trace : ℂ) := by
        simp only [eigBranch_def, Complex.ofReal_one, Complex.ofReal_neg]; ring
      linear_combination hrN - μ * hsum + eigPlus_mul_eigMinus (monodromyNormal L Γ0).trace
    have hctr_pos : 0 < ctr := by rcases hk with rfl | rfl <;> norm_num [ctr]
    have htr_abs : 2 + ctr * d ^ 2 < |(monodromyNormal L Γ0).trace| := by
      have hsign : |(-1 : ℝ) ^ k| = 1 := by rcases hk with rfl | rfl <;> norm_num
      calc 2 + ctr * d ^ 2 < (-1 : ℝ) ^ k * (monodromyNormal L Γ0).trace := htr_gt
        _ ≤ |(-1 : ℝ) ^ k * (monodromyNormal L Γ0).trace| := le_abs_self _
        _ = |(monodromyNormal L Γ0).trace| := by rw [abs_mul, hsign, one_mul]
    have hμ0_1 : ‖muCP0True (GammaCP0 Γ0 L) L‖ = 1 :=
      norm_muCP0True_eq_one_of_neg hL.1.ne' hm_neg
    have hcd1 : ctr * d ^ 2 ≤ 1 := by
      have : ctr ≤ 20 := by rcases hk with rfl | rfl <;> norm_num [ctr]
      have : d ≤ 0.05 := hd.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      nlinarith [sq_nonneg d, hd.1]
    have hc_le : c ≤ Real.sqrt ctr / 2 := by
      rcases hk with rfl | rfl <;> simp only [c, ctr, ↓reduceIte, Nat.reduceEqDiff]
      · have := Real.lt_sqrt_of_sq_lt (by norm_num : (4 : ℝ) ^ 2 < 20); linarith
      · have := Real.lt_sqrt_of_sq_lt (by norm_num : (0.2 : ℝ) ^ 2 < 0.08); linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [sub_eq_zero.mp h1]
      exact (mul_le_mul_of_nonneg_right hc_le hd.1.le).trans
        (norm_sub_ge_of_trace_gt_two hd.1 hctr_pos hcd1 htr_abs 1 (Or.inl rfl) _ hμ0_1)
    · rw [sub_eq_zero.mp h2]
      exact (mul_le_mul_of_nonneg_right hc_le hd.1.le).trans
        (norm_sub_ge_of_trace_gt_two hd.1 hctr_pos hcd1 htr_abs (-1) (Or.inr rfl) _ hμ0_1)
  · obtain ⟨d0, hd0_mem, hFix⟩ := fixed_hatGamma0_1_trace_lt
    refine ⟨min d0 0.002, ⟨lt_min hd0_mem.1 (by norm_num), (min_le_left _ _).trans hd0_mem.2⟩,
      fun L hL hd_le ↦ ?_⟩
    set Γ0 : ℝ := hatGamma0_1 * L
    obtain ⟨hΓ0_mem, hE_mem, htr_lt, hmu_1⟩ := hFix L hL (hd_le.trans (min_le_left _ _))
    refine ⟨hΓ0_mem, hE_mem, fun μ hr4 ↦ ?_⟩
    set d := delta L
    have hd_pos := delta_pos hL.1
    have hd_002 : d ≤ 0.002 := hd_le.trans (min_le_right _ _)
    have htr_abs : 2 + 8 * d ^ 2 < |(monodromyNormal L Γ0).trace| := by
      rw [abs_of_neg (by linarith [sq_nonneg d] : (monodromyNormal L Γ0).trace < 0)]
      linarith
    have hσ0_19 : GammaCP0 Γ0 L / L ∈ Set.Icc (0.11 : ℝ) 0.495 := by
      rw [GammaCP0_div_eq hL.1.ne', show Γ0 / L = hatGamma0_1 by dsimp [Γ0]; field_simp [hL.1.ne']]
      have hC0 := hatC0_near_hatGamma0_1
        (by rw [sub_self, abs_zero]; norm_num) ⟨hd_pos.le, hd_002⟩
      rw [hatGammaCP0_def]; exact ⟨by nlinarith [hatGamma0_1_bounds.1, hd_pos],
        by nlinarith [hatGamma0_1_bounds.2, hd_pos, hd_002]⟩
    have hm_neg :=
      (hatMcal_neg_of_mem_11_495 hσ0_19 ⟨hd_pos.le, delta_le_deltaMax hL.1.le hL.2⟩).2.2
    have hμ0_1 : ‖muCP0True (GammaCP0 Γ0 L) L‖ = 1 :=
      norm_muCP0True_eq_one_of_neg hL.1.ne' hm_neg
    have hcd1 : 8 * d ^ 2 ≤ 1 := by nlinarith [sq_nonneg d, hd_002, hd_pos]
    have hc_le : 1 ≤ Real.sqrt 8 / 2 := by
      have := Real.lt_sqrt_of_sq_lt (by norm_num : (2 : ℝ) ^ 2 < 8); linarith
    have hd_le_sq8 : d ≤ (Real.sqrt 8 / 2) * d := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc_le hd_pos.le
    rcases roots_of_monodromy4D_cases hL hE_mem hr4 with rfl | rfl | rfl
    · exact (by linarith : d ≤ 0.5).trans hmu_1
    · exact hd_le_sq8.trans
        (norm_sub_ge_of_trace_gt_two hd_pos (by norm_num) hcd1 htr_abs 1 (Or.inl rfl) _ hμ0_1)
    · exact hd_le_sq8.trans
        (norm_sub_ge_of_trace_gt_two hd_pos (by norm_num) hcd1 htr_abs (-1) (Or.inr rfl) _ hμ0_1)

end Papers.arxiv_2405_14593

end
