module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho-Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces III",
   arXiv:2408.10180, https://arxiv.org/abs/2408.10180, DOI:
   https://doi.org/10.1016/j.jmaa.2024.129023. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10180.BMOJohnNirenberg
public import Papers.arxiv_2408_10180.LogPowerBenchmark

import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition

/-!
# Vector-Valued Chen–Zhu Interpolation Inequality and Strict $BMO \cap L^1 \subsetneq \bigcap L^r$

Formalizes the vector-valued Chen–Zhu interpolation inequality on bounded intervals $(t_0, t_1)$ via
the one-dimensional Calderón–Zygmund decomposition and interval John–Nirenberg oscillation moments,
constructs the half-interval logarithmic-power benchmark $\psi_\gamma$ ($\gamma > 0$) lying in
$K_\gamma(t_0, t_1; X) \setminus BMO(t_0, t_1; X)$ whenever $t_0 < t_1$ and $x \ne 0$, and proves
$BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) \subsetneq \bigcap_{r \ge 1} L^r(t_0, t_1; X)$ on
nontrivial Banach spaces for $t_0 < t_1$, together with bare-seminorm and degenerate contrasts.

## Main declarations

- `Papers.«arxiv-2408.10180».intervalBMONorm`, `Papers.«arxiv-2408.10180».chenZhuConst`,
  `Papers.«arxiv-2408.10180».eLpNorm_toReal_le_chenZhu`,
  `Papers.«arxiv-2408.10180».norm_toLp_le_chenZhu`,
  `Papers.«arxiv-2408.10180».exists_pos_chenZhu_ineq`: full $BMO \cap L^1$ norm, explicit constant,
  and uniform Chen–Zhu bound ($r \ge 1$).
- `Papers.«arxiv-2408.10180».exists_const_not_norm_toLp_le_mul_intervalBMOSeminorm`,
  `Papers.«arxiv-2408.10180».not_exists_norm_toLp_le_mul_intervalBMOSeminorm`: nonzero constant
  counterexamples disproving the Chen–Zhu bound with $[f]_{BMO}$ alone ($r > 1$).
- `Papers.«arxiv-2408.10180».halfIntervalLogInvPowVec`,
  `Papers.«arxiv-2408.10180».memKR_halfIntervalLogInvPowVec`,
  `Papers.«arxiv-2408.10180».not_memIntervalBMO_halfIntervalLogInvPowVec`: half-interval benchmark
  $\psi_\gamma$ ($\gamma > 0$) in $K_\sigma(t_0, t_1; X)$ ($\sigma \ge \gamma$) outside $BMO$.
- `Papers.«arxiv-2408.10180».intervalBMOSubmodule_inf_lpSubmodule_one_lt_interAllLpSubmodule`,
  `Papers.«arxiv-2408.10180».intervalBMOSubmodule_eq_interAllLpSubmodule_subsingleton`,
  `Papers.«arxiv-2408.10180».intervalBMOSubmodule_eq_interAllLpSubmodule_of_ge`: strict inclusion
  under `[Nontrivial X]` and $t_0 < t_1$, with `[Subsingleton X]` and $t_1 \le t_0$ contrasts.

## Source correspondence

* `main.tex` (Section 4.1, Theorem 17, `\label{iterbmo}`,
  lines 347–361): `Papers.«arxiv-2408.10180».intervalBMONorm`,
  `Papers.«arxiv-2408.10180».norm_toLp_le_chenZhu`,
  `Papers.«arxiv-2408.10180».exists_pos_chenZhu_ineq`,
  `Papers.«arxiv-2408.10180».exists_const_not_norm_toLp_le_mul_intervalBMOSeminorm`,
  `Papers.«arxiv-2408.10180».halfIntervalLogInvPowVec`,
  `Papers.«arxiv-2408.10180».memKR_halfIntervalLogInvPowVec`,
  `Papers.«arxiv-2408.10180».not_memIntervalBMO_halfIntervalLogInvPowVec`,
  `Papers.«arxiv-2408.10180».intervalBMOSubmodule_inf_lpSubmodule_one_lt_interAllLpSubmodule`.

## Formalization notes

1. **Undefined norm $\|f\|_{BMO(t_0, t_1; X)}$ and quantifier order in `\label{iterbmo}`
   (lines 348–350)**: Definition 12 defines only $[f]_{BMO(t_0, t_1; X)}$; under $[f]_{BMO}$,
   `\eqref{iterbmo}` fails for every nonzero constant $f \equiv x \ne 0$ and $r > 1$ because
   $[x]_{BMO} = 0 < (t_1 - t_0)^{1/r}\|x\| = \|x\|_{L^r}$
   (`Papers.«arxiv-2408.10180».exists_const_not_norm_toLp_le_mul_intervalBMOSeminorm`). With
   $\|f\|_{BMO} = \|f\|_{L^1} + [f]_{BMO}$ (`Papers.«arxiv-2408.10180».intervalBMONorm`),
   `\eqref{iterbmo}` holds with $C > 0$ depending only on $(t_0, t_1)$ (uniform in $r \ge 1, f$).
2. **Implicit nontriviality in Theorem 17 (line 348)**: strictness fails on the zero Banach space
   (`Subsingleton X`), where both sides equal $\{0\}$
   (`Papers.«arxiv-2408.10180».intervalBMOSubmodule_eq_interAllLpSubmodule_subsingleton`); proved
   under `[Nontrivial X]` together with the manuscript's standing assumption $t_0 < t_1$.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Full $BMO \cap L^1$ norm and bare-seminorm counterexample -/

section IntervalBMONorm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Full $BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X)$ norm
$\|f\|_{BMO(t_0, t_1; X)} = \|f\|_{L^1(t_0, t_1; X)} + [f]_{BMO(t_0, t_1; X)}$. -/
noncomputable def intervalBMONorm (t₀ t₁ : ℝ) (f : ℝ → X) : ℝ :=
  (eLpNorm f 1 (volume.restrict (Ioo t₀ t₁))).toReal + intervalBMOSeminorm t₀ t₁ f

lemma intervalBMONorm_def (t₀ t₁ : ℝ) (f : ℝ → X) : intervalBMONorm t₀ t₁ f =
    (eLpNorm f 1 (volume.restrict (Ioo t₀ t₁))).toReal + intervalBMOSeminorm t₀ t₁ f := by rfl

/-- Nonnegativity of `intervalBMONorm`. -/
theorem intervalBMONorm_nonneg (t₀ t₁ : ℝ) (f : ℝ → X) : 0 ≤ intervalBMONorm t₀ t₁ f :=
  add_nonneg ENNReal.toReal_nonneg (intervalBMOSeminorm_nonneg t₀ t₁ f)

/-- The $L^1(t_0, t_1; X)$ norm is bounded by `intervalBMONorm t₀ t₁ f`. -/
theorem eLpNorm_one_toReal_le_intervalBMONorm (t₀ t₁ : ℝ) (f : ℝ → X) :
    (eLpNorm f 1 (volume.restrict (Ioo t₀ t₁))).toReal ≤ intervalBMONorm t₀ t₁ f :=
  le_add_of_nonneg_right (intervalBMOSeminorm_nonneg t₀ t₁ f)

/-- The BMO seminorm $[f]_{BMO(t_0, t_1; X)}$ is bounded by `intervalBMONorm t₀ t₁ f`. -/
theorem intervalBMOSeminorm_le_intervalBMONorm (t₀ t₁ : ℝ) (f : ℝ → X) :
    intervalBMOSeminorm t₀ t₁ f ≤ intervalBMONorm t₀ t₁ f :=
  le_add_of_nonneg_left ENNReal.toReal_nonneg

@[simp] theorem intervalBMONorm_zero (t₀ t₁ : ℝ) : intervalBMONorm t₀ t₁ (0 : ℝ → X) = 0 := by
  simp [intervalBMONorm_def]

/-- Almost-everywhere congruence invariance of `intervalBMONorm` on $(t_0, t_1)$. -/
theorem intervalBMONorm_congr_ae {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Ioo t₀ t₁)] g) :
    intervalBMONorm t₀ t₁ f = intervalBMONorm t₀ t₁ g := by
  rw [intervalBMONorm_def, intervalBMONorm_def, eLpNorm_congr_ae hfg,
    intervalBMOSeminorm_congr_ae hfg]

/-- On a nontrivial Banach space with $t_0 < t_1$ and $r > 1$, any nonzero constant function has
positive $L^r(t_0, t_1; X)$ norm while its bare BMO seminorm vanishes, refuting a multiplicative
Chen–Zhu bound in terms of $[f]_{BMO(t_0, t_1; X)}$ alone. -/
theorem exists_const_not_norm_toLp_le_mul_intervalBMOSeminorm [CompleteSpace X] [Nontrivial X]
    {t₀ t₁ r : ℝ} (ht : t₀ < t₁) (hr : 1 < r) (C : ℝ) :
    ∃ x : X, x ≠ 0 ∧ ¬ ‖((memIntervalBMO_const t₀ t₁ x).memLp hr.le).toLp (fun _ ↦ x)‖ ≤
      C * r * ‖(memLp_one_iff_integrable.mpr
        (memIntervalBMO_const t₀ t₁ x).integrableOn).toLp (fun _ ↦ x)‖ ^ (1 / r) *
          (intervalBMOSeminorm t₀ t₁ (fun _ ↦ x)) ^ (1 - 1 / r) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X); have hr_pos : 0 < r := zero_lt_one.trans hr
  have hexp_pos : 0 < 1 - 1 / r := sub_pos.mpr ((div_lt_one hr_pos).mpr hr)
  have hd : 0 < t₁ - t₀ := sub_pos.mpr ht; have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨x, hx, ?_⟩
  rw [intervalBMOSeminorm_const, Real.zero_rpow hexp_pos.ne', mul_zero, not_le, Lp.norm_toLp,
    eLpNorm_const' x (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top,
    Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal hr_pos.le, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_pos hd, ← ENNReal.ofReal_mul hx_pos.le,
    ENNReal.toReal_ofReal (by positivity)]
  positivity

/-- No constant $C \in \mathbb{R}$ can make
$\|f\|_{L^r} \le C r \|f\|_{L^1}^{1/r} [f]_{BMO}^{1 - 1/r}$ hold for all $f \in BMO(t_0, t_1; X)$
when $X$ is a nontrivial Banach space, $t_0 < t_1$, and $r > 1$. -/
theorem not_exists_norm_toLp_le_mul_intervalBMOSeminorm [CompleteSpace X] [Nontrivial X]
    {t₀ t₁ r : ℝ} (ht : t₀ < t₁) (hr : 1 < r) :
    ¬ ∃ C : ℝ, ∀ (f : ℝ → X) (hf : MemIntervalBMO t₀ t₁ f), ‖(hf.memLp hr.le).toLp f‖ ≤
      C * r * ‖(memLp_one_iff_integrable.mpr hf.integrableOn).toLp f‖ ^ (1 / r) *
        (intervalBMOSeminorm t₀ t₁ f) ^ (1 - 1 / r) := by
  rintro ⟨C, hC⟩
  obtain ⟨x, _, hnot⟩ := exists_const_not_norm_toLp_le_mul_intervalBMOSeminorm (X := X) ht hr C
  exact hnot (hC (fun _ ↦ x) (memIntervalBMO_const t₀ t₁ x))

end IntervalBMONorm

/-! ### Calderón–Zygmund proof of the vector-valued Chen–Zhu inequality -/

section ChenZhuInequality

/-- Explicit constant $(16 / \log 2) \max(1, (t_1 - t_0)^{-1})$ in the Chen–Zhu inequality. -/
noncomputable def chenZhuConst (t₀ t₁ : ℝ) : ℝ := (16 / Real.log 2) * max 1 (t₁ - t₀)⁻¹

lemma chenZhuConst_def (t₀ t₁ : ℝ) :
    chenZhuConst t₀ t₁ = (16 / Real.log 2) * max 1 (t₁ - t₀)⁻¹ := by rfl

/-- Strict positivity of `chenZhuConst t₀ t₁` for all $t_0, t_1 \in \mathbb{R}$. -/
theorem chenZhuConst_pos (t₀ t₁ : ℝ) : 0 < chenZhuConst t₀ t₁ := by
  rw [chenZhuConst_def]; have := Real.log_pos one_lt_two
  have : (0 : ℝ) < max 1 (t₁ - t₀)⁻¹ := zero_lt_one.trans_le (le_max_left _ _); positivity

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact (Real.log_lt_log two_pos h2e).trans_eq (Real.log_exp 1)
private lemma gamma_add_one_le_rpow_self {r : ℝ} (hr : 1 ≤ r) : Real.Gamma (r + 1) ≤ r ^ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hG_pos : 0 < Real.Gamma (r + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hG_pos.le (1 / r))
    (rpow_Gamma_add_one_inv_le_self hr) hr_pos.le
  rwa [← Real.rpow_mul hG_pos.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one] at h1
private lemma dyadicCube_unit_eq_preimage_Ico (k : ℤ) (m : Unit → ℤ) : TauCeti.dyadicCube k m =
    (MeasurableEquiv.funUnique Unit ℝ) ⁻¹' Ico ((m () : ℝ) * 2 ^ k) ((m () + 1) * 2 ^ k) := by
  rw [TauCeti.dyadicCube_eq_pi]; ext x
  simp only [mem_univ_pi, mem_Ico, mem_preimage, MeasurableEquiv.funUnique_apply, Unique.forall_iff]
private lemma unit_dyadicCube_zero_eq_preimage_Ico :
    TauCeti.dyadicCube 0 (0 : Unit → ℤ) = (MeasurableEquiv.funUnique Unit ℝ) ⁻¹' Ico 0 1 := by
  simpa using dyadicCube_unit_eq_preimage_Ico 0 (0 : Unit → ℤ)
private lemma subinterval_bounds_of_dyadicCube_subset_unit {k : ℤ} {m : Unit → ℤ}
    (hsub : TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube 0 (0 : Unit → ℤ)) :
    0 ≤ (m () : ℝ) * 2 ^ k ∧ (m () : ℝ) * 2 ^ k < (m () + 1) * 2 ^ k ∧
      ((m () + 1 : ℝ) * 2 ^ k) ≤ 1 := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hab : (m () : ℝ) * 2 ^ k < (m () + 1) * 2 ^ k := by linarith
  rw [dyadicCube_unit_eq_preimage_Ico, unit_dyadicCube_zero_eq_preimage_Ico,
    (MeasurableEquiv.funUnique Unit ℝ).surjective.preimage_subset_preimage_iff] at hsub
  refine ⟨(hsub ⟨le_rfl, hab⟩).1, hab, ?_⟩
  by_contra hgt; push Not at hgt
  rcases lt_or_ge ((m () : ℝ) * 2 ^ k) 1 with hlt1 | hge1
  · exact (lt_irrefl (1 : ℝ)) (hsub ⟨hlt1.le, hgt⟩).2
  · exact (lt_irrefl (1 : ℝ)) (hge1.trans_lt (hsub ⟨le_rfl, hab⟩).2)

section Complete
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma chenZhu_cube_lintegral_le {r B : ℝ} {g : ℝ → X}
    (hg : MemIntervalBMO 0 1 g) (hr : 1 ≤ r) (hB : 0 < B) (hMB : intervalBMOSeminorm 0 1 g ≤ B)
    {q : ℤ × (Unit → ℤ)}
    (hq : q ∈ TauCeti.calderonZygmundCubes
      ((TauCeti.dyadicCube 0 (0 : Unit → ℤ)).indicator fun x ↦
        ‖g (MeasurableEquiv.funUnique Unit ℝ x)‖ₑ) (ENNReal.ofReal (2 * B)))
    (hsub : TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube 0 (0 : Unit → ℤ)) :
    ∫⁻ x in TauCeti.dyadicCube q.1 q.2, ‖g (MeasurableEquiv.funUnique Unit ℝ x)‖ₑ ^ r ≤
      ENNReal.ofReal (3 * (8 / Real.log 2) ^ r * r ^ r * B ^ r) *
        volume (TauCeti.dyadicCube q.1 q.2) := by
  let e := MeasurableEquiv.funUnique Unit ℝ
  have hmp : MeasurePreserving e (volume : Measure (Unit → ℝ)) volume :=
    volume_preserving_funUnique Unit ℝ
  have he_smul : (volume : Measure (Unit → ℝ)).map e = (1 : ℝ≥0∞) • volume := by
    rw [one_smul]; exact hmp.map_eq
  obtain ⟨ha, hab, hb⟩ := subinterval_bounds_of_dyadicCube_subset_unit hsub
  let a := (q.2 () : ℝ) * 2 ^ q.1; let b := (q.2 () + 1 : ℝ) * 2 ^ q.1
  have hba : 0 < b - a := sub_pos.mpr hab; have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; have hlog2_lt1 := log_two_lt_one
  have hvol_Q : volume (TauCeti.dyadicCube q.1 q.2) = ENNReal.ofReal (b - a) := by
    rw [dyadicCube_unit_eq_preimage_Ico, hmp.measure_preimage measurableSet_Ico.nullMeasurableSet,
      Real.volume_Ico]
  let c : X := ⨍ u in Ioo a b, g u
  have hc_enorm : ‖c‖ₑ ≤ ENNReal.ofReal (4 * B) := by
    have hcz := TauCeti.setLAverage_le_of_mem_calderonZygmundCubes hq
    have hG_on : ∫⁻ x in TauCeti.dyadicCube q.1 q.2,
          (TauCeti.dyadicCube 0 (0 : Unit → ℤ)).indicator (fun y ↦ ‖g (e y)‖ₑ) x =
        ∫⁻ x in TauCeti.dyadicCube q.1 q.2, ‖g (e x)‖ₑ :=
      setLIntegral_congr_fun (TauCeti.measurableSet_dyadicCube q.1 q.2) fun x hx ↦
        indicator_of_mem (hsub hx) _
    have hlavg_eq : (⨍⁻ x in TauCeti.dyadicCube q.1 q.2,
          (TauCeti.dyadicCube 0 (0 : Unit → ℤ)).indicator (fun y ↦ ‖g (e y)‖ₑ) x) =
        ⨍⁻ u in Ioo a b, ‖g u‖ₑ := by
      rw [setLAverage_eq, hG_on, ← setLAverage_eq, dyadicCube_unit_eq_preimage_Ico,
        TauCeti.setLAverage_comp_preimage_of_map_eq_smul he_smul one_ne_zero ENNReal.one_ne_top
          (fun u ↦ ‖g u‖ₑ) (Ico a b), setLAverage_congr Ioo_ae_eq_Ico.symm]
    exact (TauCeti.enorm_setAverage_le_setLAverage volume g _).trans
      ((hlavg_eq ▸ hcz).trans_eq (by
        rw [Fintype.card_unit, pow_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring))
  have hpt (u : ℝ) : ‖g u‖ₑ ^ r ≤ ENNReal.ofReal (2 ^ r) *
      (ENNReal.ofReal (‖g u - c‖ ^ r) + ENNReal.ofReal ((4 * B) ^ r)) := by
    have htri : ‖g u‖ₑ ≤ ‖g u - c‖ₑ + ENNReal.ofReal (4 * B) :=
      (sub_add_cancel (g u) c ▸ eNorm_add_le (g u - c) c).trans (add_le_add le_rfl hc_enorm)
    refine (ENNReal.rpow_le_rpow htri hr_pos.le).trans
      ((ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hr_pos.le).trans_eq ?_)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_rpow_of_pos two_pos,
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le,
      ENNReal.ofReal_rpow_of_pos (by positivity)]
  have hosc : ∫⁻ u in Ioo a b, ENNReal.ofReal (‖g u - c‖ ^ r) ≤
      ENNReal.ofReal (2 * (b - a) * (4 * B / Real.log 2) ^ r * r ^ r) := by
    refine (lintegral_Ioo_norm_sub_setAverage_rpow_le hg ha hab hb hr).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have := intervalBMOSeminorm_nonneg 0 1 g
    have : 0 < Real.Gamma (r + 1) := Real.Gamma_pos_of_pos (by linarith)
    have := gamma_add_one_le_rpow_self hr; gcongr
  have h4_le : 4 * B ≤ 4 * B / Real.log 2 := by
    simpa using div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * B) hlog2 hlog2_lt1.le
  have havg_term : (4 * B) ^ r ≤ (4 * B / Real.log 2) ^ r * r ^ r :=
    (Real.rpow_le_rpow (by positivity) h4_le hr_pos.le).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr hr_pos.le))
  calc ∫⁻ x in TauCeti.dyadicCube q.1 q.2, ‖g (e x)‖ₑ ^ r
      = ∫⁻ u in Ioo a b, ‖g u‖ₑ ^ r := by
        rw [dyadicCube_unit_eq_preimage_Ico]
        exact (TauCeti.setLIntegral_comp_preimage_of_map_eq_smul he_smul
          (fun u ↦ ‖g u‖ₑ ^ r) (Ico a b)).trans
          (by rw [one_mul, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm])
    _ ≤ ∫⁻ u in Ioo a b, ENNReal.ofReal (2 ^ r) *
          (ENNReal.ofReal (‖g u - c‖ ^ r) + ENNReal.ofReal ((4 * B) ^ r)) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ r) * ((∫⁻ u in Ioo a b, ENNReal.ofReal (‖g u - c‖ ^ r)) +
          ENNReal.ofReal ((4 * B) ^ r) * ENNReal.ofReal (b - a)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo]
    _ ≤ ENNReal.ofReal (2 ^ r) *
          (ENNReal.ofReal (2 * (b - a) * (4 * B / Real.log 2) ^ r * r ^ r) +
            ENNReal.ofReal ((4 * B / Real.log 2) ^ r * r ^ r) * ENNReal.ofReal (b - a)) := by gcongr
    _ = ENNReal.ofReal (3 * (8 / Real.log 2) ^ r * r ^ r * B ^ r) *
          volume (TauCeti.dyadicCube q.1 q.2) := by
        rw [hvol_Q, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h24 : 2 ^ r * (4 * B / Real.log 2) ^ r = (8 / Real.log 2) ^ r * B ^ r := by
          rw [← Real.mul_rpow zero_le_two (by positivity),
            show 2 * (4 * B / Real.log 2) = (8 / Real.log 2) * B by ring,
            Real.mul_rpow (by positivity) hB.le]
        linear_combination 3 * r ^ r * (b - a) * h24

private lemma eLpNorm_toReal_le_chenZhu_unit {r : ℝ} {g : ℝ → X}
    (hg : MemIntervalBMO 0 1 g) (hr : 1 ≤ r) :
    (eLpNorm g (ENNReal.ofReal r) (volume.restrict (Ioo 0 1))).toReal ≤
      (16 / Real.log 2) * r * (eLpNorm g 1 (volume.restrict (Ioo 0 1))).toReal ^ (1 / r) *
        (intervalBMONorm 0 1 g) ^ (1 - 1 / r) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L := (eLpNorm g 1 (volume.restrict (Ioo 0 1))).toReal
  let M := intervalBMOSeminorm 0 1 g; let B := intervalBMONorm 0 1 g
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg; have hB_nn : 0 ≤ B := intervalBMONorm_nonneg 0 1 g
  have hg1 : MemLp g 1 (volume.restrict (Ioo 0 1)) := memLp_one_iff_integrable.mpr hg.integrableOn
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · have hen0 : eLpNorm g 1 (volume.restrict (Ioo 0 1)) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hL0.symm).resolve_right (memLp_iff.mp hg1).ne
    rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff one_ne_zero).mp hen0), eLpNorm_zero,
      ENNReal.toReal_zero]; positivity
  · have hLB : L ≤ B := eLpNorm_one_toReal_le_intervalBMONorm 0 1 g
    have hMB : M ≤ B := intervalBMOSeminorm_le_intervalBMONorm 0 1 g
    have hB_pos : 0 < B := hL_pos.trans_le hLB
    let e := MeasurableEquiv.funUnique Unit ℝ
    have hmp : MeasurePreserving e (volume : Measure (Unit → ℝ)) volume :=
      volume_preserving_funUnique Unit ℝ
    have he_smul : (volume : Measure (Unit → ℝ)).map e = (1 : ℝ≥0∞) • volume := by
      rw [one_smul]; exact hmp.map_eq
    let Q₀ := TauCeti.dyadicCube 0 (0 : Unit → ℤ)
    let G : (Unit → ℝ) → ℝ≥0∞ := Q₀.indicator fun x ↦ ‖g (e x)‖ₑ
    let t : ℝ≥0∞ := ENNReal.ofReal (2 * B)
    have ht_ne0 : t ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hG_int_eq : ∫⁻ x, G x = ENNReal.ofReal L := by
      rw [lintegral_indicator (TauCeti.measurableSet_dyadicCube 0 0),
        unit_dyadicCube_zero_eq_preimage_Ico,
        TauCeti.setLIntegral_comp_preimage_of_map_eq_smul he_smul (fun u ↦ ‖g u‖ₑ) (Ico 0 1),
        one_mul, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm,
        ← eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
        ENNReal.ofReal_toReal (memLp_iff.mp hg1).ne]
    have hG_int_ne_top : ∫⁻ x, G x ≠ ⊤ := hG_int_eq ▸ ENNReal.ofReal_ne_top
    have hG_meas : AEMeasurable G volume := by
      have hg_Ico : AEStronglyMeasurable g (volume.restrict (Ico 0 1)) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]; exact hg.aestronglyMeasurable
      have hG_comp : G = ((Ico 0 1).indicator fun u ↦ ‖g u‖ₑ) ∘ e := by
        ext x; dsimp only [G, Q₀, Function.comp_apply]; by_cases hx : e x ∈ Ico (0 : ℝ) 1
        · rw [indicator_of_mem (by rwa [unit_dyadicCube_zero_eq_preimage_Ico]), indicator_of_mem hx]
        · rw [indicator_of_notMem (by rwa [unit_dyadicCube_zero_eq_preimage_Ico]),
            indicator_of_notMem hx]
      exact hG_comp ▸ ((aemeasurable_indicator_iff measurableSet_Ico).mpr
        hg_Ico.eNorm).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    have hQ₀_avg_le : (⨍⁻ x in Q₀, ‖g (e x)‖ₑ) ≤ t := by
      rw [setLAverage_eq, ← lintegral_indicator (TauCeti.measurableSet_dyadicCube 0 0), hG_int_eq,
        TauCeti.volume_dyadicCube, Fintype.card_unit, zpow_zero, pow_one, ENNReal.ofReal_one,
        div_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    let C := TauCeti.calderonZygmundCubes G t
    let U := ⋃ q ∈ C, TauCeti.dyadicCube q.1 q.2
    have hU_meas : MeasurableSet U := TauCeti.measurableSet_biUnion_calderonZygmundCubes G t
    have hq_sub {q : ℤ × (Unit → ℤ)} (hq : q ∈ C) : TauCeti.dyadicCube q.1 q.2 ⊆ Q₀ :=
      TauCeti.dyadicCube_subset_of_mem_calderonZygmundCubes_indicator (q₀ := (0, 0)) hQ₀_avg_le hq
    have hvol_U : ENNReal.ofReal (2 * B) * volume U ≤ ENNReal.ofReal L :=
      TauCeti.mul_volume_biUnion_calderonZygmundCubes_le.trans
        ((setLIntegral_le_lintegral _ _).trans_eq hG_int_eq)
    have hbad_le : ∫⁻ x in U, G x ^ r ≤
        ENNReal.ofReal ((3 / 2) * (8 / Real.log 2) ^ r * r ^ r * L * B ^ (r - 1)) := by
      let K_const := ENNReal.ofReal (3 * (8 / Real.log 2) ^ r * r ^ r * B ^ r)
      have hcube (q : C) : ∫⁻ x in TauCeti.dyadicCube q.1.1 q.1.2, G x ^ r ≤
          K_const * volume (TauCeti.dyadicCube q.1.1 q.1.2) := by
        refine (setLIntegral_congr_fun (g := fun x ↦ ‖g (e x)‖ₑ ^ r)
          (TauCeti.measurableSet_dyadicCube _ _) fun x hx ↦ by
            simp [G, indicator_of_mem (hq_sub q.2 hx)]).trans_le ?_
        exact chenZhu_cube_lintegral_le hg hr hB_pos hMB q.2 (hq_sub q.2)
      have hsum : ∫⁻ x in U, G x ^ r ≤ K_const * volume U := by
        rw [lintegral_biUnion (to_countable _) (fun q _ ↦ TauCeti.measurableSet_dyadicCube _ _)
            TauCeti.pairwiseDisjoint_calderonZygmundCubes,
          measure_biUnion (to_countable _) TauCeti.pairwiseDisjoint_calderonZygmundCubes
            (fun q _ ↦ TauCeti.measurableSet_dyadicCube _ _), ← ENNReal.tsum_mul_left]
        exact tsum_le_tsum hcube
      have hBU : ENNReal.ofReal (B ^ r) * volume U ≤
          ENNReal.ofReal ((1 / 2) * L * B ^ (r - 1)) := by
        have hsplit : B ^ r = ((1 / 2) * B ^ (r - 1)) * (2 * B) := by
          nth_rw 1 [← sub_add_cancel r 1]; rw [Real.rpow_add hB_pos, Real.rpow_one]; ring
        rw [hsplit, ENNReal.ofReal_mul (by positivity), mul_assoc]
        exact (mul_le_mul' le_rfl hvol_U).trans_eq
          (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)
      refine hsum.trans ?_; dsimp [K_const]; rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact (mul_le_mul' le_rfl hBU).trans_eq
        (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)
    have hgood_le : ∫⁻ x in Uᶜ, G x ^ r ≤
        ENNReal.ofReal ((1 / 2) * (8 / Real.log 2) ^ r * r ^ r * L * B ^ (r - 1)) := by
      have hae_off := TauCeti.ae_le_of_forall_notMem_calderonZygmundCubes hG_meas
        (le_rfl : (1 : ℝ) ≤ 1) (by simpa using hG_int_ne_top) ht_ne0
      have hpt_good : ∀ᵐ x ∂volume.restrict Uᶜ,
          G x ^ r ≤ ENNReal.ofReal ((2 * B) ^ (r - 1)) * G x := by
        filter_upwards [ae_restrict_mem hU_meas.compl, ae_restrict_of_ae hae_off] with x hxU hle
        have hGx : G x ≤ ENNReal.ofReal (2 * B) := hle fun q hq hxq ↦ hxU (mem_biUnion hq hxq)
        nth_rw 1 [show r = (r - 1) + 1 by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hr) zero_le_one, ENNReal.rpow_one,
          ← ENNReal.ofReal_rpow_of_pos (by positivity)]
        exact mul_le_mul' (ENNReal.rpow_le_rpow hGx (sub_nonneg.mpr hr)) le_rfl
      have h2_le_8 : (2 : ℝ) ^ (r - 1) ≤ (1 / 2) * (8 / Real.log 2) ^ r * r ^ r := by
        have h28 : (2 : ℝ) ≤ 8 / Real.log 2 := by
          have := log_two_lt_one; rw [le_div_iff₀ hlog2]; linarith
        have hpow2 : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by
          nth_rw 1 [show r = 1 + (r - 1) by ring]; rw [Real.rpow_add two_pos, Real.rpow_one]
        have hle1 : (2 : ℝ) ^ r ≤ (8 / Real.log 2) ^ r * r ^ r :=
          (Real.rpow_le_rpow zero_le_two h28 hr_pos.le).trans
            (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr hr_pos.le))
        linarith
      refine (lintegral_mono_ae hpt_good).trans ?_
      rw [lintegral_const_mul'' _ hG_meas.restrict]
      refine (mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans_eq hG_int_eq)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow zero_le_two hB_pos.le]
      nlinarith [mul_nonneg hL_pos.le (Real.rpow_nonneg hB_pos.le (r - 1))]
    have htotal : ∫⁻ u in Ioo 0 1, ‖g u‖ₑ ^ r ≤
        ENNReal.ofReal (2 * (8 / Real.log 2) ^ r * r ^ r * L * B ^ (r - 1)) := by
      have hind_pow : (fun x ↦ G x ^ r) = Q₀.indicator fun x ↦ ‖g (e x)‖ₑ ^ r := by
        ext x; by_cases hx : x ∈ Q₀ <;> simp [G, hx, ENNReal.zero_rpow_of_pos hr_pos]
      have hlhs : ∫⁻ u in Ioo 0 1, ‖g u‖ₑ ^ r = ∫⁻ x, G x ^ r := by
        rw [hind_pow, lintegral_indicator (TauCeti.measurableSet_dyadicCube 0 0),
          unit_dyadicCube_zero_eq_preimage_Ico,
          TauCeti.setLIntegral_comp_preimage_of_map_eq_smul he_smul (fun u ↦ ‖g u‖ₑ ^ r) (Ico 0 1),
          one_mul, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
      rw [hlhs, ← lintegral_add_compl _ hU_meas]; refine (add_le_add hbad_le hgood_le).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have heLp : eLpNorm g (ENNReal.ofReal r) (volume.restrict (Ioo 0 1)) ≤
        ENNReal.ofReal ((16 / Real.log 2) * r * L ^ (1 / r) * B ^ (1 - 1 / r)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
        ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hr_pos.le]
      refine (ENNReal.rpow_le_rpow htotal (one_div_nonneg.mpr hr_pos.le)).trans ?_
      rw [ENNReal.ofReal_rpow_of_pos (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
      have h2_rpow : (2 : ℝ) ^ (1 / r) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ hr hr_pos.le)
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hL_pos.le,
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow zero_le_two (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hB_pos.le,
        mul_one_div_cancel hr_pos.ne',
        show (r - 1) * (1 / r) = 1 - 1 / r by field_simp [hr_pos.ne']]
      simp only [Real.rpow_one]
      calc 2 ^ (1 / r) * (8 / Real.log 2) * r * L ^ (1 / r) * B ^ (1 - 1 / r)
          ≤ 2 * (8 / Real.log 2) * r * L ^ (1 / r) * B ^ (1 - 1 / r) := by gcongr
        _ = (16 / Real.log 2) * r * L ^ (1 / r) * B ^ (1 - 1 / r) := by ring
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

/-- **Explicit Chen–Zhu interpolation inequality** in `eLpNorm.toReal` form: for every Banach space
$X$, $t_0, t_1 \in \mathbb{R}$, $r \ge 1$, and $f \in BMO(t_0, t_1; X)$,
$\|f\|_{L^r} \le \mathrm{chenZhuConst}(t_0, t_1)\, r\, \|f\|_{L^1}^{1/r} \|f\|_{BMO}^{1 - 1/r}$. -/
theorem eLpNorm_toReal_le_chenZhu {t₀ t₁ r : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (hr : 1 ≤ r) :
    (eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))).toReal ≤
      chenZhuConst t₀ t₁ * r * (eLpNorm f 1 (volume.restrict (Ioo t₀ t₁))).toReal ^ (1 / r) *
        (intervalBMONorm t₀ t₁ f) ^ (1 - 1 / r) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hC_pos := chenZhuConst_pos t₀ t₁; have hB_nn := intervalBMONorm_nonneg t₀ t₁ f
  rcases le_or_gt t₁ t₀ with ht | ht
  · rw [Ioo_eq_empty ht.not_gt, Measure.restrict_empty, eLpNorm_measure_zero, ENNReal.toReal_zero]
    positivity
  · have hd : 0 < t₁ - t₀ := sub_pos.mpr ht; let d := t₁ - t₀
    let e : ℝ ≃ᵐ ℝ :=
      ((Homeomorph.mulLeft₀ d hd.ne').trans (Homeomorph.addLeft t₀)).toMeasurableEquiv
    have he_apply (u : ℝ) : e u = t₀ + d * u := rfl
    have he_map : (volume : Measure ℝ).map e = ENNReal.ofReal d⁻¹ • volume := by
      rw [show ⇑e = (t₀ + ·) ∘ (d * ·) from funext he_apply,
        ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
        Real.map_volume_mul_left hd.ne', Measure.map_smul, map_add_left_eq_self,
        abs_of_pos (inv_pos.mpr hd)]
      exact (measurable_const_add _).aemeasurable
    have hpre : e ⁻¹' Ioo t₀ t₁ = Ioo 0 1 := by
      ext u; simp only [mem_preimage, mem_Ioo, he_apply]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
    let g : ℝ → X := f ∘ e
    have hfg_comp : (fun s ↦ g ((s - t₀) / (t₁ - t₀))) = f := by
      ext s; simp [g, Function.comp_apply, he_apply, d, mul_div_cancel₀ _ hd.ne']
    have hg_int : IntegrableOn g (Ioo 0 1) := by
      rw [← hpre]; refine e.measurableEmbedding.integrableOn_map_iff.mp ?_
      rw [he_map, IntegrableOn, Measure.restrict_smul]
      exact hf.integrableOn.smul_measure ENNReal.ofReal_ne_top
    have hg_bmo : MemIntervalBMO 0 1 g := memIntervalBMO_iff.mpr ⟨hg_int.locallyIntegrableOn, by
      rw [← intervalBMOENorm_comp_affine ht g, hfg_comp]; exact hf.intervalBMOENorm_lt_top⟩
    have hsemi_eq : intervalBMOSeminorm 0 1 g = intervalBMOSeminorm t₀ t₁ f := by
      rw [← intervalBMOSeminorm_comp_affine ht g, hfg_comp]
    have hLp_scale (q : ℝ) (hq : 1 ≤ q) :
        (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ioo t₀ t₁))).toReal =
          d ^ (1 / q) * (eLpNorm g (ENNReal.ofReal q) (volume.restrict (Ioo 0 1))).toReal := by
      have hq_pos : 0 < q := zero_lt_one.trans_le hq
      have hlint : ∫⁻ u in Ioo 0 1, ‖g u‖ₑ ^ q =
          ENNReal.ofReal d⁻¹ * ∫⁻ s in Ioo t₀ t₁, ‖f s‖ₑ ^ q := by
        rw [← hpre]; exact TauCeti.setLIntegral_comp_preimage_of_map_eq_smul he_map
          (fun s ↦ ‖f s‖ₑ ^ q) (Ioo t₀ t₁)
      have he_norm : eLpNorm g (ENNReal.ofReal q) (volume.restrict (Ioo 0 1)) =
          ENNReal.ofReal (d⁻¹ ^ (1 / q)) *
            eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ioo t₀ t₁)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
            ENNReal.ofReal_ne_top hg_int.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
            ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
          ENNReal.toReal_ofReal hq_pos.le, hlint,
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le),
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hd)]
      rw [he_norm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← mul_assoc,
        ← Real.mul_rpow hd.le (inv_nonneg.mpr hd.le), mul_inv_cancel₀ hd.ne', Real.one_rpow,
        one_mul]
    have hL1_scale : (eLpNorm g 1 (volume.restrict (Ioo 0 1))).toReal =
        d⁻¹ * (eLpNorm f 1 (volume.restrict (Ioo t₀ t₁))).toReal := by
      have h1 := hLp_scale 1 le_rfl; rw [ENNReal.ofReal_one, div_one, Real.rpow_one] at h1
      rw [h1, inv_mul_cancel_left₀ hd.ne']
    have hBg_le : intervalBMONorm 0 1 g ≤ max 1 d⁻¹ * intervalBMONorm t₀ t₁ f := by
      rw [intervalBMONorm_def, intervalBMONorm_def, hL1_scale, hsemi_eq, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right 1 d⁻¹) ENNReal.toReal_nonneg)
        (by simpa using
          mul_le_mul_of_nonneg_right (le_max_left 1 d⁻¹) (intervalBMOSeminorm_nonneg t₀ t₁ f))
    have hexp_nn : 0 ≤ 1 - 1 / r := sub_nonneg.mpr (div_le_one_of_le₀ hr hr_pos.le)
    have hmax1 : 1 ≤ max 1 d⁻¹ := le_max_left _ _
    have hmax_pow : (max 1 d⁻¹) ^ (1 - 1 / r) ≤ max 1 d⁻¹ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hmax1 (sub_le_self 1 (by positivity))
    have hBg_pow : (intervalBMONorm 0 1 g) ^ (1 - 1 / r) ≤
        max 1 d⁻¹ * (intervalBMONorm t₀ t₁ f) ^ (1 - 1 / r) :=
      (Real.rpow_le_rpow (intervalBMONorm_nonneg 0 1 g) hBg_le hexp_nn).trans <|
        (Real.mul_rpow (zero_le_one.trans hmax1) hB_nn).trans_le <|
          mul_le_mul_of_nonneg_right hmax_pow (Real.rpow_nonneg hB_nn _)
    have hd_cancel : d ^ (1 / r) * (eLpNorm g 1 (volume.restrict (Ioo 0 1))).toReal ^ (1 / r) =
        (eLpNorm f 1 (volume.restrict (Ioo t₀ t₁))).toReal ^ (1 / r) := by
      rw [hL1_scale, Real.mul_rpow (inv_nonneg.mpr hd.le) ENNReal.toReal_nonneg, ← mul_assoc,
        ← Real.mul_rpow hd.le (inv_nonneg.mpr hd.le), mul_inv_cancel₀ hd.ne', Real.one_rpow,
        one_mul]
    rw [hLp_scale r hr]
    refine (mul_le_mul_of_nonneg_left (eLpNorm_toReal_le_chenZhu_unit hg_bmo hr)
      (by positivity)).trans ?_
    have hstep1 : d ^ (1 / r) * ((16 / Real.log 2) * r *
        (eLpNorm g 1 (volume.restrict (Ioo 0 1))).toReal ^ (1 / r) *
          (intervalBMONorm 0 1 g) ^ (1 - 1 / r)) =
        (16 / Real.log 2) * r * (eLpNorm f 1 (volume.restrict (Ioo t₀ t₁))).toReal ^ (1 / r) *
          (intervalBMONorm 0 1 g) ^ (1 - 1 / r) := by rw [← hd_cancel]; ring
    rw [hstep1]
    refine (mul_le_mul_of_nonneg_left hBg_pow
      (by have := Real.log_pos one_lt_two; positivity)).trans_eq ?_
    rw [chenZhuConst_def]; dsimp [d]; ring

/-- **Explicit Chen–Zhu interpolation inequality** on bundled `Lp` elements: for every Banach space
$X$, $t_0, t_1 \in \mathbb{R}$, $r \ge 1$, and $f \in BMO(t_0, t_1; X)$,
$\|f\|_{L^r} \le \mathrm{chenZhuConst}(t_0, t_1)\, r\, \|f\|_{L^1}^{1/r} \|f\|_{BMO}^{1 - 1/r}$. -/
theorem norm_toLp_le_chenZhu {t₀ t₁ r : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (hr : 1 ≤ r) :
    ‖(hf.memLp hr).toLp f‖ ≤ chenZhuConst t₀ t₁ * r *
      ‖(memLp_one_iff_integrable.mpr hf.integrableOn).toLp f‖ ^ (1 / r) *
        (intervalBMONorm t₀ t₁ f) ^ (1 - 1 / r) := by
  rw [Lp.norm_toLp, Lp.norm_toLp]; exact eLpNorm_toReal_le_chenZhu hf hr

variable (X) in
/-- **Uniform Chen–Zhu interpolation inequality**: for any Banach space $X$ and $t_0, t_1 \in
\mathbb{R}$, there exists $C > 0$ (depending only on $t_0, t_1$) such that for all $r \ge 1$ and
$f \in BMO(t_0, t_1; X)$, $\|f\|_{L^r} \le C r \|f\|_{L^1}^{1/r} \|f\|_{BMO}^{1 - 1/r}$. -/
theorem exists_pos_chenZhu_ineq (t₀ t₁ : ℝ) :
    ∃ C > 0, ∀ {r : ℝ} (hr : 1 ≤ r) {f : ℝ → X} (hf : MemIntervalBMO t₀ t₁ f),
      ‖(hf.memLp hr).toLp f‖ ≤
        C * r * ‖(memLp_one_iff_integrable.mpr hf.integrableOn).toLp f‖ ^ (1 / r) *
          (intervalBMONorm t₀ t₁ f) ^ (1 - 1 / r) :=
  ⟨chenZhuConst t₀ t₁, chenZhuConst_pos t₀ t₁, fun hr _ hf ↦ norm_toLp_le_chenZhu hf hr⟩

end Complete
end ChenZhuInequality

/-! ### Half-interval logarithmic-power witness $\psi_\gamma$ and strict inclusion -/

section HalfIntervalLogWitness
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Half-interval logarithmic-power benchmark
$\psi_\gamma(t) = \mathbf{1}_{(m, t_1]}(t) [\log((t_1 - t_0)/(t - m))]^\gamma x$. -/
noncomputable def halfIntervalLogInvPowVec (γ t₀ t₁ : ℝ) (x : X) (t : ℝ) : X :=
  (Ioc ((t₀ + t₁) / 2) t₁).indicator
    (fun s ↦ (Real.log ((t₁ - t₀) / (s - (t₀ + t₁) / 2))) ^ γ • x) t

@[simp, grind =] theorem halfIntervalLogInvPowVec_apply (γ t₀ t₁ : ℝ) (x : X) (t : ℝ) :
    halfIntervalLogInvPowVec γ t₀ t₁ x t = (Ioc ((t₀ + t₁) / 2) t₁).indicator
      (fun s ↦ (Real.log ((t₁ - t₀) / (s - (t₀ + t₁) / 2))) ^ γ • x) t := by rfl

@[simp] theorem halfIntervalLogInvPowVec_zero_right (γ t₀ t₁ : ℝ) :
    halfIntervalLogInvPowVec γ t₀ t₁ (0 : X) = 0 := by ext; simp

/-- Strong measurability of `halfIntervalLogInvPowVec γ t₀ t₁ x`. -/
theorem stronglyMeasurable_halfIntervalLogInvPowVec (γ t₀ t₁ : ℝ) (x : X) :
    StronglyMeasurable (halfIntervalLogInvPowVec γ t₀ t₁ x) := by
  have hm : Measurable fun s : ℝ ↦ (Real.log ((t₁ - t₀) / (s - (t₀ + t₁) / 2))) ^ γ := by fun_prop
  exact (hm.stronglyMeasurable.smul stronglyMeasurable_const).indicator measurableSet_Ioc

/-- For $0 < \gamma \le \sigma$, `halfIntervalLogInvPowVec γ t₀ t₁ x` lies in $K_\sigma$. -/
theorem memKR_halfIntervalLogInvPowVec {γ σ : ℝ} (hγ : 0 < γ) (hγσ : γ ≤ σ)
    (t₀ t₁ : ℝ) (x : X) : MemKR σ t₀ t₁ (halfIntervalLogInvPowVec γ t₀ t₁ x) := by
  rcases le_or_gt t₁ t₀ with ht | ht
  · exact MemKR.of_krENorm_lt_top (by rw [krENorm_def]; simp [Ioo_eq_empty ht.not_gt])
  · let m := (t₀ + t₁) / 2; let g : ℝ → X := fun s ↦ (Real.log ((t₁ - t₀) / (s - m))) ^ γ • x
    have hae : (Ioo m t₁).indicator g =ᵐ[volume.restrict (Ioo t₀ t₁)]
        halfIntervalLogInvPowVec γ t₀ t₁ x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hiff : s ∈ Ioo m t₁ ↔ s ∈ Ioc m t₁ := ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, hs.2⟩⟩
      by_cases hsm : s ∈ Ioo m t₁
      · simp [g, m, indicator_of_mem hsm, indicator_of_mem (hiff.mp hsm)]
      · simp [g, m, indicator_of_notMem hsm, indicator_of_notMem (mt hiff.mpr hsm)]
    refine (memKR_congr_ae hae).mp
      ((memKR_indicator_Ioo_iff (by dsimp [m]; linarith) le_rfl).mpr ?_)
    let h : ℝ → X := (fun _ ↦ ((2 : ℝ) ^ γ * (Real.log 2) ^ γ) • x) +
      ((2 : ℝ) ^ γ) • intervalLogInvPowVec γ m t₁ x
    have hh_kr : MemKR σ m t₁ h := (memKR_const (hγ.le.trans hγσ) m t₁ _).add
      ((memKR_intervalLogInvPowVec_of_ge hγ hγσ m t₁ x).const_smul ((2 : ℝ) ^ γ))
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo m t₁)) := by
      have hm : Measurable fun s : ℝ ↦ (Real.log ((t₁ - t₀) / (s - m))) ^ γ := by fun_prop
      exact (hm.stronglyMeasurable.smul stronglyMeasurable_const).aestronglyMeasurable
    have hdom : ∀ᵐ s ∂volume.restrict (Ioo m t₁), ‖g s‖ ≤ ‖h s‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsm : 0 < s - m := sub_pos.mpr hs.1; have htm : s - m < t₁ - m := by linarith [hs.2]
      have hlog2 := Real.log_pos one_lt_two
      have hlog_s := Real.log_pos ((one_lt_div hsm).mpr htm)
      have hlog_eq : Real.log ((t₁ - t₀) / (s - m)) =
          Real.log 2 + Real.log ((t₁ - m) / (s - m)) := by
        rw [show t₁ - t₀ = 2 * (t₁ - m) by dsimp [m]; ring, mul_div_assoc,
          Real.log_mul two_ne_zero (div_pos (by linarith) hsm).ne']
      let u := Real.log 2; let v := Real.log ((t₁ - m) / (s - m))
      have hrpow_sum : (u + v) ^ γ ≤ (2 : ℝ) ^ γ * (u ^ γ + v ^ γ) :=
        (Real.rpow_le_rpow (by positivity)
          (by linarith [le_max_left u v, le_max_right u v] : u + v ≤ 2 * max u v) hγ.le).trans <|
          (Real.mul_rpow zero_le_two (hlog2.le.trans (le_max_left _ _))).trans_le <|
            mul_le_mul_of_nonneg_left (by
              rcases max_cases u v with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩ <;> rw [hm_eq]
              · exact le_add_of_nonneg_right (Real.rpow_nonneg hlog_s.le γ)
              · exact le_add_of_nonneg_left (Real.rpow_nonneg hlog2.le γ)) (by positivity)
      have hh_eq : h s = ((2 : ℝ) ^ γ * (u ^ γ + v ^ γ)) • x := by
        dsimp [h, u, v]; rw [intervalLogInvPowVec_apply, smul_smul, ← add_smul, mul_add]
      have hg_eq : g s = (u + v) ^ γ • x := by dsimp [g, u, v]; rw [hlog_eq]
      rw [hg_eq, hh_eq, norm_smul, norm_smul, Real.norm_of_nonneg (by dsimp [u, v]; positivity),
        Real.norm_of_nonneg (by dsimp [u, v]; positivity)]
      exact mul_le_mul_of_nonneg_right hrpow_sum (norm_nonneg x)
    refine MemKR.of_krENorm_lt_top
      ((krENorm_le_iff.mpr fun r hr ↦ ?_).trans_lt hh_kr.krENorm_lt_top)
    exact (mul_le_mul' le_rfl (eLpNorm_mono_ae hg_meas hdom)).trans (le_krENorm_of_one_le hr h)

/-- For $\gamma > 0$ and $r \ge 1$, `halfIntervalLogInvPowVec γ t₀ t₁ x` belongs to $L^r$. -/
theorem memLp_halfIntervalLogInvPowVec {γ r : ℝ} (hγ : 0 < γ) (hr : 1 ≤ r) (t₀ t₁ : ℝ) (x : X) :
    MemLp (halfIntervalLogInvPowVec γ t₀ t₁ x) (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) :=
  (memKR_halfIntervalLogInvPowVec hγ le_rfl t₀ t₁ x).memLp hr

/-- For $\gamma > 0$, `halfIntervalLogInvPowVec γ t₀ t₁ x` is Bochner integrable on $(t_0, t_1)$. -/
theorem integrableOn_halfIntervalLogInvPowVec {γ : ℝ} (hγ : 0 < γ) (t₀ t₁ : ℝ) (x : X) :
    IntegrableOn (halfIntervalLogInvPowVec γ t₀ t₁ x) (Ioo t₀ t₁) :=
  (memKR_halfIntervalLogInvPowVec hγ le_rfl t₀ t₁ x).integrableOn

/-- For $\gamma > 0$, the equivalence class of `halfIntervalLogInvPowVec γ t₀ t₁ x` lies in
$\bigcap_{r \ge 1} L^r(t_0, t_1; X)$. -/
theorem mem_interAllLpSubmodule_halfIntervalLogInvPowVec {γ : ℝ} (hγ : 0 < γ) (t₀ t₁ : ℝ) (x : X) :
    AEEqFun.mk (halfIntervalLogInvPowVec γ t₀ t₁ x)
      (stronglyMeasurable_halfIntervalLogInvPowVec γ t₀ t₁ x).aestronglyMeasurable ∈
        interAllLpSubmodule X t₀ t₁ :=
  krSubmodule_le_interAllLpSubmodule γ t₀ t₁ <| mem_krSubmodule_iff.mpr <|
    (memKR_halfIntervalLogInvPowVec hγ le_rfl t₀ t₁ x).congr_ae (AEEqFun.coeFn_mk _ _).symm

/-- For $\gamma > 0$, $t_0 < t_1$, and $x \ne 0$ in a Banach space $X$, the jump from $0$ on
$(t_0, m]$ to logarithmic blowup on $(m, t_1]$ forces `intervalBMOENorm = ⊤`. -/
theorem intervalBMOENorm_halfIntervalLogInvPowVec_eq_top [CompleteSpace X]
    {γ t₀ t₁ : ℝ} {x : X} (hγ : 0 < γ) (ht : t₀ < t₁) (hx : x ≠ 0) :
    intervalBMOENorm t₀ t₁ (halfIntervalLogInvPowVec γ t₀ t₁ x) = ⊤ := by
  have hd : 0 < t₁ - t₀ := sub_pos.mpr ht; have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let m := (t₀ + t₁) / 2; let d := t₁ - t₀; let φ : ℝ → ℝ := halfIntervalLogInvPowVec γ t₀ t₁ 1
  have hψ_eq (s : ℝ) : halfIntervalLogInvPowVec γ t₀ t₁ x s = φ s • x := by
    dsimp [φ]; by_cases hs : s ∈ Ioc ((t₀ + t₁) / 2) t₁ <;> simp [hs]
  have hφ_loc : LocallyIntegrableOn φ (Ioo t₀ t₁) :=
    (integrableOn_halfIntervalLogInvPowVec hγ t₀ t₁ (1 : ℝ)).locallyIntegrableOn
  have hstep (n : ℕ) (hn : 2 ≤ n) : ENNReal.ofReal ((1 / 4) * (n : ℝ) ^ γ * ‖x‖) ≤
      intervalBMOENorm t₀ t₁ (halfIntervalLogInvPowVec γ t₀ t₁ x) := by
    let δ := d * Real.exp (-(n : ℝ))
    have hexp2_gt4 : (4 : ℝ) < Real.exp 2 := by
      have h2 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hexp_lt : Real.exp (-(n : ℝ)) < 1 / 4 :=
      (Real.exp_monotone (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn] : -(n : ℝ) ≤ -2))
        |>.trans_lt <| by
          rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) hexp2_gt4
    have hδ_pos : 0 < δ := mul_pos hd (Real.exp_pos _)
    have hδ_lt : δ < d / 4 := by dsimp [δ]; nlinarith
    let a := m - δ; let b := m + δ
    have ha : t₀ < a := by dsimp [a, m, d] at *; linarith
    have hab : a < b := by dsimp [a, b]; linarith
    have hb : b < t₁ := by dsimp [b, m, d] at *; linarith
    have hba : b - a = 2 * δ := by dsimp [a, b]; ring
    have hφ_int_ab := integrableOn_Icc_of_locallyIntegrableOn hφ_loc ha hb
    have hφ_nn (u : ℝ) (hu : u ∈ Icc a b) : 0 ≤ φ u := by
      dsimp [φ]; rw [halfIntervalLogInvPowVec_apply]
      by_cases hmem : u ∈ Ioc m t₁
      · rw [indicator_of_mem hmem, smul_eq_mul, mul_one]
        exact Real.rpow_nonneg (Real.log_pos ((one_lt_div (sub_pos.mpr hmem.1)).mpr
          (by dsimp [b, m, d] at hu ⊢; linarith [hu.2]))).le γ
      · rw [indicator_of_notMem hmem]
    have hlog_δ : Real.log (d / δ) = (n : ℝ) := by
      dsimp [δ]
      rw [div_mul_eq_div_div, div_self hd.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have havg_φ_ge : (1 / 2) * (n : ℝ) ^ γ ≤ ⨍ u in Icc a b, φ u := by
      have hsub_r : Ioo m b ⊆ Icc a b := fun u hu ↦ ⟨by dsimp [a]; linarith [hu.1], hu.2.le⟩
      have hint_r : ∫ _ in Ioo m b, (n : ℝ) ^ γ ≤ ∫ u in Icc a b, φ u := by
        refine (setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
          (hφ_int_ab.mono_set hsub_r) measurableSet_Ioo fun u hu ↦ ?_).trans
          (setIntegral_mono_set hφ_int_ab (ae_restrict_of_forall_mem measurableSet_Icc hφ_nn)
            (Eventually.of_forall hsub_r))
        have hu_ioc : u ∈ Ioc m t₁ := ⟨hu.1, hu.2.le.trans hb.le⟩
        dsimp [φ]
        rw [halfIntervalLogInvPowVec_apply, indicator_of_mem hu_ioc, smul_eq_mul, mul_one, ← hlog_δ]
        have hdiv_le : d / δ ≤ d / (u - m) :=
          div_le_div_of_nonneg_left hd.le (sub_pos.mpr hu.1) (by dsimp [b] at hu; linarith [hu.2])
        exact Real.rpow_le_rpow (by rw [hlog_δ]; positivity)
          (Real.log_le_log (div_pos hd hδ_pos) hdiv_le) hγ.le
      have hconst_r : ∫ _ in Ioo m b, (n : ℝ) ^ γ = δ * (n : ℝ) ^ γ := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo, show b - m = δ by dsimp [b]; ring,
          ENNReal.toReal_ofReal hδ_pos.le, smul_eq_mul]
      rw [setAverage_eq, Real.volume_real_Icc_of_le hab.le, hba, smul_eq_mul]
      exact (by field_simp [hδ_pos.ne'] : (1 / 2) * (n : ℝ) ^ γ =
        (2 * δ)⁻¹ * (δ * (n : ℝ) ^ γ)).trans_le
        (mul_le_mul_of_nonneg_left (hconst_r ▸ hint_r) (by positivity))
    have havg_ψ : (⨍ u in Icc a b, halfIntervalLogInvPowVec γ t₀ t₁ x u) =
        (⨍ u in Icc a b, φ u) • x := by
      simp_rw [hψ_eq]; rw [setAverage_eq, setAverage_eq, integral_smul_const, smul_assoc]
    have hl_le : ENNReal.ofReal ((1 / 2) * (n : ℝ) ^ γ * ‖x‖) * ENNReal.ofReal δ ≤
        ∫⁻ s in Icc a b, ‖halfIntervalLogInvPowVec γ t₀ t₁ x s -
          ⨍ u in Icc a b, halfIntervalLogInvPowVec γ t₀ t₁ x u‖ₑ := by
      calc ENNReal.ofReal ((1 / 2) * (n : ℝ) ^ γ * ‖x‖) * ENNReal.ofReal δ
          = ∫⁻ _ in Icc a m, ENNReal.ofReal ((1 / 2) * (n : ℝ) ^ γ * ‖x‖) := by
              rw [setLIntegral_const, Real.volume_Icc, show m - a = δ by dsimp [a]; ring]
        _ ≤ ∫⁻ s in Icc a m, ‖halfIntervalLogInvPowVec γ t₀ t₁ x s -
              ⨍ u in Icc a b, halfIntervalLogInvPowVec γ t₀ t₁ x u‖ₑ := by
              refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
              have havg_nn : 0 ≤ ⨍ u in Icc a b, φ u :=
                (by positivity : 0 ≤ (1 / 2) * (n : ℝ) ^ γ).trans havg_φ_ge
              rw [havg_ψ, halfIntervalLogInvPowVec_apply,
                indicator_of_notMem (fun h : s ∈ Ioc m t₁ ↦ h.1.not_ge hs.2), zero_sub, eNorm_neg,
                ← ofReal_norm, norm_smul, Real.norm_of_nonneg havg_nn]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right havg_φ_ge hx_pos.le)
        _ ≤ _ := lintegral_mono_set (Icc_subset_Icc_right (by dsimp [b]; linarith))
    refine le_trans ?_ (setLAverage_Icc_le_intervalBMOENorm ha hab hb _)
    rw [setLAverage_eq, Real.volume_Icc, hba]
    refine (ENNReal.div_le_div_right hl_le _).trans_eq' ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1; field_simp [hδ_pos.ne']; ring
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  have htend : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (n : ℝ) ^ γ * ‖x‖) atTop atTop :=
    (((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 4)).atTop_mul_const hx_pos
  obtain ⟨n, hnM, hn2⟩ := ((htend.eventually_ge_atTop (M : ℝ)).and (eventually_ge_atTop 2)).exists
  exact (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hnM).trans (hstep n hn2)

/-- For $\gamma > 0$, $t_0 < t_1$, and $x \ne 0$ in a Banach space $X$,
`halfIntervalLogInvPowVec γ t₀ t₁ x` does not belong to $BMO(t_0, t_1; X)$. -/
theorem not_memIntervalBMO_halfIntervalLogInvPowVec [CompleteSpace X]
    {γ t₀ t₁ : ℝ} {x : X} (hγ : 0 < γ) (ht : t₀ < t₁) (hx : x ≠ 0) :
    ¬ MemIntervalBMO t₀ t₁ (halfIntervalLogInvPowVec γ t₀ t₁ x) :=
  fun h ↦ h.intervalBMOENorm_ne_top (intervalBMOENorm_halfIntervalLogInvPowVec_eq_top hγ ht hx)

variable (X)

/-- $BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) \subseteq \bigcap_{r \ge 1} L^r(t_0, t_1; X)$ for every
Banach space $X$ and $t_0, t_1 \in \mathbb{R}$. -/
theorem intervalBMOSubmodule_inf_lpSubmodule_one_le_interAllLpSubmodule [CompleteSpace X]
    (t₀ t₁ : ℝ) :
    intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) ≤
      interAllLpSubmodule X t₀ t₁ := by
  rw [intervalBMOSubmodule_inf_lpSubmodule_one_eq]
  exact intervalBMOSubmodule_le_interAllLpSubmodule X t₀ t₁

/-- On any nontrivial Banach space $X$ with $t_0 < t_1$,
$BMO(t_0, t_1; X) \subsetneq \bigcap_{r \ge 1} L^r(t_0, t_1; X)$ is strict. -/
theorem intervalBMOSubmodule_lt_interAllLpSubmodule [CompleteSpace X] [Nontrivial X]
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    intervalBMOSubmodule X t₀ t₁ < interAllLpSubmodule X t₀ t₁ := by
  refine lt_of_le_not_ge (intervalBMOSubmodule_le_interAllLpSubmodule X t₀ t₁) fun hge ↦ ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let ψ : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X := AEEqFun.mk (halfIntervalLogInvPowVec 1 t₀ t₁ x)
    (stronglyMeasurable_halfIntervalLogInvPowVec 1 t₀ t₁ x).aestronglyMeasurable
  have hψ_mem := mem_interAllLpSubmodule_halfIntervalLogInvPowVec zero_lt_one t₀ t₁ x
  exact not_memIntervalBMO_halfIntervalLogInvPowVec zero_lt_one ht hx
    ((mem_intervalBMOSubmodule_iff.mp (hge hψ_mem)).congr_ae (AEEqFun.coeFn_mk _ _))

/-- **Strictness of $BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) \subsetneq \bigcap_{r \ge 1} L^r$**:
holds whenever $X$ is a nontrivial Banach space and $t_0 < t_1$. -/
theorem intervalBMOSubmodule_inf_lpSubmodule_one_lt_interAllLpSubmodule [CompleteSpace X]
    [Nontrivial X] {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) <
      interAllLpSubmodule X t₀ t₁ := by
  rw [intervalBMOSubmodule_inf_lpSubmodule_one_eq]
  exact intervalBMOSubmodule_lt_interAllLpSubmodule X ht

/-- On a subsingleton normed space, $BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) =
\bigcap_{r \ge 1} L^r(t_0, t_1; X)$, showing `[Nontrivial X]` is necessary for strictness. -/
theorem intervalBMOSubmodule_eq_interAllLpSubmodule_subsingleton [Subsingleton X] (t₀ t₁ : ℝ) :
    intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) =
      interAllLpSubmodule X t₀ t₁ := by
  ext f; have hf0 : f = 0 := AEEqFun.ext
    ((EventuallyEq.of_eq (funext fun s ↦ Subsingleton.elim (f s) 0)).trans AEEqFun.coeFn_zero.symm)
  subst hf0; exact ⟨fun _ ↦ (interAllLpSubmodule X t₀ t₁).zero_mem, fun _ ↦ Submodule.zero_mem _⟩

/-- When $t_1 \le t_0$, $(t_0, t_1)$ is empty so $BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) =
\bigcap_{r \ge 1} L^r(t_0, t_1; X)$, showing $t_0 < t_1$ is necessary for strictness. -/
theorem intervalBMOSubmodule_eq_interAllLpSubmodule_of_ge {t₀ t₁ : ℝ} (ht : t₁ ≤ t₀) :
    intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) =
      interAllLpSubmodule X t₀ t₁ := by
  ext f; have hf0 : f = 0 := by
    apply AEEqFun.ext; rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (Set.subset_univ _) (by simp [Ioo_eq_empty ht.not_gt])
  subst hf0; exact ⟨fun _ ↦ (interAllLpSubmodule X t₀ t₁).zero_mem, fun _ ↦ Submodule.zero_mem _⟩

end HalfIntervalLogWitness

end Papers.arxiv_2408_10180
