module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV",
   arXiv:2410.00830, https://arxiv.org/abs/2410.00830v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2410_00830.Defs
public import Papers.arxiv_2410_00830.FractionalCalculus
public import Papers.arxiv_2410_00830.SupercriticalContinuity

/-!
# Critical Case $\alpha = 1/p$: BMO Space, Karapetyants-Rubin Space, and Remark 3

Formalizes Section 2 Part 3 (`\label{sec3}`, lines 405–439) and Section 1 items (ii)(b1)–(b2)
(lines 170–172) of Paulo M. Carvalho Neto and Renato Fehlberg Júnior,
*The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV* (`arXiv:2410.00830v1`):

1. **Basic Properties of $BMO(t_0, t_1; X)$, $K_\gamma(t_0, t_1; X)$, and
   $BK_\gamma^{n, p}(t_0, t_1; X)$**:
   Nonnegativity, upper-bound criteria, almost-everywhere congruence of `intervalAvg`,
   `intervalMeanOsc`, `bmoIntervalSeminorm`, `krNorm`, `bmoKrNorm`, and `bochnerBKNorm`, and the
   centered oscillation inequality
   $\mathrm{intervalMeanOsc}\ a\ b\ g \le \frac{2}{b - a} \int_a^b \|g(t) - c\|_X \, dt$.
2. **Karapetyants-Rubin Space Bound for $J_{t_0, t}^{1/p}$**
   (`\cite[Theorems 28 and 31]{CarFe2}`, Remark 3 lines 429–439 & Section 1 (ii)(b1)–(b2)):
   For $p \in (1, \infty)$, $t_0 < t_1$, $\gamma \ge 1 / p'$, and $f \in L^p(t_0, t_1; X)$,
   $J_{t_0, \cdot}^{1/p} f \in K_\gamma(t_0, t_1; X)$ with
   $\|J_{t_0, \cdot}^{1/p} f\|_{K_\gamma(t_0, t_1; X)}
     \le K_{\mathrm{KR}} \|f\|_{L^p(t_0, t_1; X)}$.
3. **BMO Space Bound for $J_{t_0, t}^{1/p}$ and Remark 3**
   (`\cite[Theorem 31]{CarFe2}`, Remark 3 lines 429–439):
   For $p \in (1, \infty)$, $t_0 < t_1$, $\gamma \ge 1 / p'$, and $f \in L^p(t_0, t_1; X)$,
   $J_{t_0, \cdot}^{1/p} f \in BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ with
   $\|J_{t_0, \cdot}^{1/p} f\|_\gamma \le K \|f\|_{L^p(t_0, t_1; X)}$.
-/

@[expose] public section

namespace Papers.arxiv_2410_00830

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X]

/-! ## Section 1: Basic Properties of BMO, Karapetyants-Rubin, and $BK_\gamma^{n, p}$ Spaces -/

section BasicProperties

variable [NormedSpace ℝ X]

/-- For $a \le b$, the mean oscillation `intervalMeanOsc a b f` is nonnegative. -/
theorem intervalMeanOsc_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → X) :
    0 ≤ intervalMeanOsc a b f := by
  rw [intervalMeanOsc_def]
  exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hab)) (integral_nonneg fun _ ↦ norm_nonneg _)

/-- For $t_0 < t_1$, the BMO seminorm `[f]_{BMO(t_0, t_1; X)}` is nonnegative. -/
theorem bmoIntervalSeminorm_nonneg {t₀ t₁ : ℝ} (ht : t₀ < t₁) (f : ℝ → X) :
    0 ≤ bmoIntervalSeminorm t₀ t₁ f := by
  let S := { r : ℝ | ∃ a b : ℝ, t₀ < a ∧ a < b ∧ b < t₁ ∧ r = intervalMeanOsc a b f }
  let a := (2 * t₀ + t₁) / 3
  let b := (t₀ + 2 * t₁) / 3
  have ha : t₀ < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb : b < t₁ := by dsimp [b]; linarith
  have hmem : intervalMeanOsc a b f ∈ S := ⟨a, b, ha, hab, hb, rfl⟩
  have h0 : 0 ≤ intervalMeanOsc a b f := intervalMeanOsc_nonneg hab.le f
  by_cases hbdd : BddAbove S
  · exact h0.trans (le_csSup hbdd hmem)
  · rw [bmoIntervalSeminorm_def, csSup_of_not_bddAbove hbdd, Real.sSup_empty]

/-- Upper bound criterion for `bmoIntervalSeminorm`: if `intervalMeanOsc a b f ≤ M` for all
$t_0 < a < b < t_1$, then `bmoIntervalSeminorm t₀ t₁ f ≤ M`. -/
theorem bmoIntervalSeminorm_le_of_forall_le {t₀ t₁ M : ℝ} (ht : t₀ < t₁) {f : ℝ → X}
    (h : ∀ a b : ℝ, t₀ < a → a < b → b < t₁ → intervalMeanOsc a b f ≤ M) :
    bmoIntervalSeminorm t₀ t₁ f ≤ M := by
  let S := { r : ℝ | ∃ a b : ℝ, t₀ < a ∧ a < b ∧ b < t₁ ∧ r = intervalMeanOsc a b f }
  let a := (2 * t₀ + t₁) / 3
  let b := (t₀ + 2 * t₁) / 3
  have hne : S.Nonempty := ⟨intervalMeanOsc a b f, a, b, by dsimp [a]; linarith,
    by dsimp [a, b]; linarith, by dsimp [b]; linarith, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨a', b', ha', hab', hb', rfl⟩
  exact h a' b' ha' hab' hb'

omit [NormedSpace ℝ X] in
/-- The Karapetyants-Rubin norm $\|f\|_{K_\gamma(t_0, t_1; X)}$ is nonnegative. -/
theorem krNorm_nonneg (γ t₀ t₁ : ℝ) (f : ℝ → X) : 0 ≤ krNorm γ t₀ t₁ f := by
  let S := { y : ℝ | ∃ r : ℝ,
    1 ≤ r ∧ y = r ^ (-γ) * bochnerLpNorm (ENNReal.ofReal r) t₀ t₁ f }
  have hmem : (1 : ℝ) ^ (-γ) * bochnerLpNorm (ENNReal.ofReal 1) t₀ t₁ f ∈ S := ⟨1, le_rfl, rfl⟩
  have h0 : 0 ≤ (1 : ℝ) ^ (-γ) * bochnerLpNorm (ENNReal.ofReal 1) t₀ t₁ f :=
    mul_nonneg (by positivity) (bochnerLpNorm_nonneg _ _ _ _)
  by_cases hbdd : BddAbove S
  · exact h0.trans (le_csSup hbdd hmem)
  · rw [krNorm_def, csSup_of_not_bddAbove hbdd, Real.sSup_empty]

omit [NormedSpace ℝ X] in
/-- Upper bound criterion for `krNorm`: if $r^{-\gamma} \|f\|_{L^r(t_0, t_1; X)} \le M$ for all
$r \ge 1$, then `krNorm γ t₀ t₁ f ≤ M`. -/
theorem krNorm_le_of_forall_le {γ t₀ t₁ M : ℝ} {f : ℝ → X}
    (h : ∀ r : ℝ, 1 ≤ r → r ^ (-γ) * bochnerLpNorm (ENNReal.ofReal r) t₀ t₁ f ≤ M) :
    krNorm γ t₀ t₁ f ≤ M := by
  let S := { y : ℝ | ∃ r : ℝ,
    1 ≤ r ∧ y = r ^ (-γ) * bochnerLpNorm (ENNReal.ofReal r) t₀ t₁ f }
  have hne : S.Nonempty :=
    ⟨(1 : ℝ) ^ (-γ) * bochnerLpNorm (ENNReal.ofReal 1) t₀ t₁ f, 1, le_rfl, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr

/-- For $t_0 < t_1$, the combined norm `bmoKrNorm γ t₀ t₁ f` is nonnegative. -/
theorem bmoKrNorm_nonneg {γ t₀ t₁ : ℝ} (ht : t₀ < t₁) (f : ℝ → X) : 0 ≤ bmoKrNorm γ t₀ t₁ f :=
  add_nonneg (bmoIntervalSeminorm_nonneg ht f) (krNorm_nonneg γ t₀ t₁ f)

/-- Almost-everywhere congruence of `intervalAvg` on subintervals $[a, b] \subseteq [t_0, t_1]$. -/
theorem intervalAvg_congr_ae {t₀ t₁ a b : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) (ha : t₀ ≤ a) (hb : b ≤ t₁) :
    intervalAvg a b f = intervalAvg a b g := by
  rw [intervalAvg_def, intervalAvg_def]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) hfg)

/-- Almost-everywhere congruence of `intervalMeanOsc` on subintervals
$[a, b] \subseteq [t_0, t_1]$. -/
theorem intervalMeanOsc_congr_ae {t₀ t₁ a b : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) (ha : t₀ ≤ a) (hb : b ≤ t₁) :
    intervalMeanOsc a b f = intervalMeanOsc a b g := by
  rw [intervalMeanOsc_def, intervalMeanOsc_def, intervalAvg_congr_ae hfg ha hb]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) hfg] with s hs
  rw [hs]

/-- Almost-everywhere congruence of `bmoIntervalSeminorm` on $[t_0, t_1]$. -/
theorem bmoIntervalSeminorm_congr_ae {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) :
    bmoIntervalSeminorm t₀ t₁ f = bmoIntervalSeminorm t₀ t₁ g := by
  rw [bmoIntervalSeminorm_def, bmoIntervalSeminorm_def]
  congr 1; ext r
  refine ⟨fun ⟨a, b, ha, hab, hb, hr⟩ ↦ ⟨a, b, ha, hab, hb, ?_⟩,
    fun ⟨a, b, ha, hab, hb, hr⟩ ↦ ⟨a, b, ha, hab, hb, ?_⟩⟩
  · rwa [← intervalMeanOsc_congr_ae hfg ha.le hb.le]
  · rwa [intervalMeanOsc_congr_ae hfg ha.le hb.le]

omit [NormedSpace ℝ X] in
/-- Almost-everywhere congruence of `MemL1LocInterval` on $[t_0, t_1]$. -/
theorem memL1LocInterval_congr_ae {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) :
    MemL1LocInterval t₀ t₁ f ↔ MemL1LocInterval t₀ t₁ g :=
  ⟨fun hf K hK hKc ↦ (hf K hK hKc).congr
    (ae_restrict_of_ae_restrict_of_subset (hK.trans Ioo_subset_Icc_self) hfg),
   fun hg K hK hKc ↦ (hg K hK hKc).congr
    (ae_restrict_of_ae_restrict_of_subset (hK.trans Ioo_subset_Icc_self) hfg.symm)⟩

/-- Almost-everywhere congruence of `MemBMOInterval` on $[t_0, t_1]$. -/
theorem memBMOInterval_congr_ae {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) :
    MemBMOInterval t₀ t₁ f ↔ MemBMOInterval t₀ t₁ g := by
  have hset :
      { r : ℝ | ∃ a b : ℝ, t₀ < a ∧ a < b ∧ b < t₁ ∧ r = intervalMeanOsc a b f } =
      { r : ℝ | ∃ a b : ℝ, t₀ < a ∧ a < b ∧ b < t₁ ∧ r = intervalMeanOsc a b g } := by
    ext r
    refine ⟨fun ⟨a, b, ha, hab, hb, hr⟩ ↦ ⟨a, b, ha, hab, hb, ?_⟩,
      fun ⟨a, b, ha, hab, hb, hr⟩ ↦ ⟨a, b, ha, hab, hb, ?_⟩⟩
    · rwa [← intervalMeanOsc_congr_ae hfg ha.le hb.le]
    · rwa [intervalMeanOsc_congr_ae hfg ha.le hb.le]
  exact and_congr (memL1LocInterval_congr_ae hfg) (by rw [hset])

omit [NormedSpace ℝ X] in
/-- Almost-everywhere congruence of `krNorm` on $[t_0, t_1]$. -/
theorem krNorm_congr_ae {γ t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) :
    krNorm γ t₀ t₁ f = krNorm γ t₀ t₁ g := by
  rw [krNorm_def, krNorm_def]; congr 1; ext y; simp_rw [bochnerLpNorm_congr_ae hfg]

omit [NormedSpace ℝ X] in
/-- Almost-everywhere congruence of `MemKarapetyantsRubin` on $[t_0, t_1]$. -/
theorem memKarapetyantsRubin_congr_ae {γ t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) :
    MemKarapetyantsRubin γ t₀ t₁ f ↔ MemKarapetyantsRubin γ t₀ t₁ g := by
  have hset :
      { y : ℝ | ∃ r : ℝ, 1 ≤ r ∧ y = r ^ (-γ) * bochnerLpNorm (ENNReal.ofReal r) t₀ t₁ f } =
      { y : ℝ | ∃ r : ℝ, 1 ≤ r ∧ y = r ^ (-γ) * bochnerLpNorm (ENNReal.ofReal r) t₀ t₁ g } := by
    ext y; simp_rw [bochnerLpNorm_congr_ae hfg]
  exact and_congr ⟨fun h r hr ↦ (h r hr).congr_ae hfg,
    fun h r hr ↦ (h r hr).congr_ae hfg.symm⟩ (by rw [hset])

/-- Almost-everywhere congruence of `bmoKrNorm` on $[t_0, t_1]$. -/
theorem bmoKrNorm_congr_ae {γ t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) :
    bmoKrNorm γ t₀ t₁ f = bmoKrNorm γ t₀ t₁ g := by
  rw [bmoKrNorm_def, bmoKrNorm_def, bmoIntervalSeminorm_congr_ae hfg, krNorm_congr_ae hfg]

/-- Almost-everywhere congruence of `MemBMOKR` on $[t_0, t_1]$. -/
theorem memBMOKR_congr_ae {γ t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) :
    MemBMOKR γ t₀ t₁ f ↔ MemBMOKR γ t₀ t₁ g :=
  and_congr (memBMOInterval_congr_ae hfg) (memKarapetyantsRubin_congr_ae hfg)

/-- If $D$ is an iterated weak derivative chain of order $n$ for $f$ on $(t_0, t_1)$, then
$\|f\|_{BK_\gamma^{n, p}(t_0, t_1; X)}
  = \sum_{j=0}^n \|D_j\|_{L^p(t_0, t_1; X)} + \|D_n\|_\gamma$. -/
theorem HasWeakIteratedDeriv.bochnerBKNorm_eq {t₀ t₁ : ℝ} {n : ℕ} {p γ : ℝ}
    {f : ℝ → X} {D : ℕ → ℝ → X} (h : HasWeakIteratedDeriv t₀ t₁ n f D) :
    bochnerBKNorm n p γ t₀ t₁ f =
      (∑ j ∈ Finset.range (n + 1), bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (D j)) +
        bmoKrNorm γ t₀ t₁ (D n) := by
  rw [bochnerBKNorm_def, h.bochnerSobolevNorm_eq,
    bmoKrNorm_congr_ae (h.weakIteratedDeriv_ae_eq n le_rfl)]

/-- For $a < b$, any integrable $g : \mathbb{R} \to X$ on $[a, b]$, and any constant $c \in X$,
$\|\mathrm{avg}_{[a, b]}(g) - c\|_X \le \frac{1}{b - a} \int_a^b \|g(s) - c\|_X \, ds$. -/
theorem norm_intervalAvg_sub_const_le [CompleteSpace X] {a b : ℝ} (hab : a < b) {g : ℝ → X}
    (hg : IntegrableOn g (Icc a b) volume) (c : X) :
    ‖intervalAvg a b g - c‖ ≤ (b - a)⁻¹ * ∫ s in Icc a b, ‖g s - c‖ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmeas_ab : volume.real (Icc a b) = b - a := by
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hba.le]
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Icc a b) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have h_id : intervalAvg a b g - c = (b - a)⁻¹ • ∫ s in Icc a b, (g s - c) := by
    rw [integral_sub hg hc_int, setIntegral_const, hmeas_ab, smul_sub,
      inv_smul_smul₀ hba.ne' c, intervalAvg_def]
  rw [h_id, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hba.le)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hba.le)

/-- **Standard centered oscillation bound on $[a, b]$** ($a < b$):
For any integrable $g : \mathbb{R} \to X$ on $[a, b]$ and any center vector $c \in X$,
$\mathrm{intervalMeanOsc}\ a\ b\ g \le \frac{2}{b - a} \int_a^b \|g(t) - c\|_X \, dt$. -/
theorem intervalMeanOsc_le_two_mul_average_sub_const [CompleteSpace X]
    {a b : ℝ} (hab : a < b) {g : ℝ → X}
    (hg : IntegrableOn g (Icc a b) volume) (c : X) :
    intervalMeanOsc a b g ≤ 2 / (b - a) * ∫ t in Icc a b, ‖g t - c‖ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmeas_ab : volume.real (Icc a b) = b - a := by
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hba.le]
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Icc a b) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hgc_int : IntegrableOn (fun t ↦ ‖g t - c‖) (Icc a b) volume := (hg.sub hc_int).norm
  have hgavg_int : IntegrableOn (fun t ↦ ‖g t - intervalAvg a b g‖) (Icc a b) volume :=
    (hg.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))).norm
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ ‖intervalAvg a b g - c‖) (Icc a b) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have h_pt : ∀ t : ℝ, ‖g t - intervalAvg a b g‖ ≤ ‖g t - c‖ + ‖intervalAvg a b g - c‖ := fun t ↦ by
    calc ‖g t - intervalAvg a b g‖ = ‖(g t - c) - (intervalAvg a b g - c)‖ := by abel_nf
      _ ≤ ‖g t - c‖ + ‖intervalAvg a b g - c‖ := norm_sub_le _ _
  have h_int_le :
      (∫ t in Icc a b, ‖g t - intervalAvg a b g‖) ≤ 2 * ∫ t in Icc a b, ‖g t - c‖ := by
    calc (∫ t in Icc a b, ‖g t - intervalAvg a b g‖)
        ≤ ∫ t in Icc a b, (‖g t - c‖ + ‖intervalAvg a b g - c‖) :=
          integral_mono hgavg_int (hgc_int.add hconst_int) h_pt
      _ = (∫ t in Icc a b, ‖g t - c‖) + (b - a) * ‖intervalAvg a b g - c‖ := by
          rw [integral_add hgc_int hconst_int, setIntegral_const, hmeas_ab, smul_eq_mul]
      _ ≤ (∫ t in Icc a b, ‖g t - c‖) + (b - a) * ((b - a)⁻¹ * ∫ t in Icc a b, ‖g t - c‖) := by
          gcongr; exact norm_intervalAvg_sub_const_le hab hg c
      _ = 2 * ∫ t in Icc a b, ‖g t - c‖ := by rw [← mul_assoc, mul_inv_cancel₀ hba.ne']; ring
  rw [intervalMeanOsc_def, div_eq_mul_inv, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr hba.le)).trans_eq (by ring)

end BasicProperties

/-! ## Section 2: Karapetyants-Rubin Space Bound for $J_{t_0, t}^{1/p}$
  (`\cite[Theorems 28 and 31]{CarFe2}`, Remark 3 & Section 1 (ii)(b1)–(b2)) -/

section KarapetyantsRubinBound

variable [NormedSpace ℝ X]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- For $x > 0$ and $u \in [0, 1]$, $x^u \le \max(1, x)$. -/
theorem rpow_le_max_one_of_pos {x u : ℝ} (hx : 0 < x) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    x ^ u ≤ max 1 x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 hu0).trans
      ((Real.rpow_zero x).trans_le (le_max_left 1 x))
  · exact (Real.rpow_le_rpow_of_exponent_le hx1.le hu1).trans
      ((Real.rpow_one x).trans_le (le_max_right 1 x))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- For $r \ge 1$, $r^{1/r} \le e$. -/
theorem rpow_inv_le_exp_one {r : ℝ} (hr : 1 ≤ r) : r ^ (1 / r) ≤ Real.exp 1 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [Real.rpow_def_of_pos hr0, Real.exp_le_exp, mul_one_div]
  exact (div_le_one hr0).mpr ((Real.log_le_sub_one_of_pos hr0).trans (by linarith))

omit [NormedSpace ℝ X] in
/-- Hölder `eLpNorm` embedding on $[t_0, t_1]$ for $1 \le r \le p$:
$\|u\|_{L^r(t_0, t_1; X)} \le (t_1 - t_0)^{1/r - 1/p} \|u\|_{L^p(t_0, t_1; X)}$. -/
theorem eLpNorm_ofReal_le_of_le {r p t₀ t₁ : ℝ} (hr : 1 ≤ r) (hrp : r ≤ p)
    {u : ℝ → X} (hu : AEStronglyMeasurable u (volume.restrict (Icc t₀ t₁))) :
    eLpNorm u (ENNReal.ofReal r) (volume.restrict (Icc t₀ t₁)) ≤
      ENNReal.ofReal (t₁ - t₀) ^ (1 / r - 1 / p) *
        eLpNorm u (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp0 : 0 < p := hr0.trans_le hrp
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := by positivity
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by positivity
  let μ := volume.restrict (Icc t₀ t₁)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne0 ENNReal.ofReal_ne_top hu,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hu,
    ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal hp0.le]
  let a := r / p
  let b := 1 - r / p
  have ha0 : 0 ≤ a := div_nonneg hr0.le hp0.le
  have hb0 : 0 ≤ b := sub_nonneg.mpr (div_le_one_of_le₀ hrp hp0.le)
  have h_eq : (∫⁻ t, ‖u t‖ₑ ^ r ∂μ) = ∫⁻ t, (‖u t‖ₑ ^ p) ^ a * (1 : ℝ≥0∞) ^ b ∂μ := by
    refine lintegral_congr fun t ↦ ?_
    rw [ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul]
    congr 1; exact (mul_div_cancel₀ r hp0.ne').symm
  have h_holder := ENNReal.lintegral_mul_norm_pow_le
    (hu.eNorm.pow_const p) (aemeasurable_const (b := (1 : ℝ≥0∞))) ha0 hb0 (add_sub_cancel _ _)
  change (∫⁻ t, (‖u t‖ₑ ^ p) ^ a * (1 : ℝ≥0∞) ^ b ∂μ) ≤
      (∫⁻ t, ‖u t‖ₑ ^ p ∂μ) ^ a * (∫⁻ _, (1 : ℝ≥0∞) ∂μ) ^ b at h_holder
  rw [← h_eq, lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Icc] at h_holder
  calc (∫⁻ t, ‖u t‖ₑ ^ r ∂μ) ^ (1 / r)
      ≤ ((∫⁻ t, ‖u t‖ₑ ^ p ∂μ) ^ a * ENNReal.ofReal (t₁ - t₀) ^ b) ^ (1 / r) := by gcongr
    _ = ENNReal.ofReal (t₁ - t₀) ^ (1 / r - 1 / p) * (∫⁻ t, ‖u t‖ₑ ^ p ∂μ) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_comm]
        have hr_ne : r ≠ 0 := hr0.ne'
        have hp_ne : p ≠ 0 := hp0.ne'
        congr 2 <;> { dsimp [a, b]; field_simp }

omit [NormedSpace ℝ X] in
/-- For $p \ge 1$ and $f \in L^p(t_0, t_1; X)$, we have $f \in L^1(t_0, t_1; X)$. -/
theorem MemBochnerLp.to_one {p t₀ t₁ : ℝ} (hp : 1 ≤ p)
    {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    MemBochnerLp 1 t₀ t₁ f := by
  rw [memBochnerLp_iff, memLp_iff, ← ENNReal.ofReal_one]
  refine (eLpNorm_ofReal_le_of_le le_rfl hp hf.aestronglyMeasurable).trans_lt ?_
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hp))
      ENNReal.ofReal_ne_top)
    hf.eLpNorm_lt_top

omit [NormedSpace ℝ X] in
/-- **3-way Hölder kernel-function pointwise estimate on $(t_0, t)$** for $\alpha = 1/p$
when $r \ge p > 1$: for $s = (1/p' + 1/r)^{-1}$ and $\beta = s/r > 0$,
$\left(\int_{u \in (t_0, t)}^- (t - u)^{1/p - 1} \|f(u)\|_e \, du\right)^r
  \le \left(\int_{u \in (t_0, t)}^- (t - u)^{\beta - 1} \|f(u)\|_e^p \, du\right)
    \left(\frac{(t - t_0)^\beta}{\beta}\right)^{r / p'}
    \left(\int_{u \in (t_0, t)}^- \|f(u)\|_e^p \, du\right)^{r / p - 1}$. -/
theorem lintegral_Ioo_critical_rpow_le {p r t₀ t : ℝ} (hp : 1 < p) (hrp : p ≤ r) (ht : t₀ ≤ t)
    {f : ℝ → X} (hf : AEStronglyMeasurable f (volume.restrict (Ioo t₀ t))) :
    let q := holderConjugate p
    let s := (1 / q + 1 / r)⁻¹
    let β := s / r
    (∫⁻ u in Ioo t₀ t, ENNReal.ofReal ((t - u) ^ (1 / p - 1)) * ‖f u‖ₑ) ^ r ≤
      (∫⁻ u in Ioo t₀ t, ENNReal.ofReal ((t - u) ^ (β - 1)) * ‖f u‖ₑ ^ p) *
        ENNReal.ofReal ((t - t₀) ^ β / β) ^ (r / q) *
        (∫⁻ u in Ioo t₀ t, ‖f u‖ₑ ^ p) ^ (r / p - 1) := by
  intro q s β
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr1 : 1 < r := hp.trans_le hrp
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hq0 : 0 < q := holderConjugate_pos hp
  have hpq : 1 / p + 1 / q = 1 := by simpa [one_div] using inv_add_inv_holderConjugate hp
  have hs_inv_pos : 0 < 1 / q + 1 / r := add_pos (one_div_pos.mpr hq0) (one_div_pos.mpr hr0)
  have hs0 : 0 < s := inv_pos.mpr hs_inv_pos
  have hβ0 : 0 < β := div_pos hs0 hr0
  have hβ_sub : β - 1 = s * (1 / p - 1) := by
    dsimp [β, s]
    have h1 : 1 / p - 1 = -(1 / q) := by linarith
    have hne : 1 / q + 1 / r ≠ 0 := hs_inv_pos.ne'
    have hr_ne : r ≠ 0 := hr0.ne'
    have hq_ne : q ≠ 0 := hq0.ne'
    rw [h1]; field_simp; ring
  let ν := volume.restrict (Ioo t₀ t)
  let K : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((t - u) ^ (β - 1))
  let F : ℝ → ℝ≥0∞ := fun u ↦ ‖f u‖ₑ ^ p
  have hK_meas : AEMeasurable K ν :=
    (((measurable_const.sub measurable_id).pow_const (β - 1)).ennreal_ofReal).aemeasurable
  have hF_meas : AEMeasurable F ν := hf.eNorm.pow_const p
  let θ := 1 - 1 / r
  have hθ0 : 0 < θ := sub_pos.mpr ((div_lt_one hr0).mpr hr1)
  let a := (1 / q) / θ
  let b := (1 / p - 1 / r) / θ
  have ha0 : 0 ≤ a := div_nonneg (by positivity) hθ0.le
  have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hrp)) hθ0.le
  have hab : a + b = 1 := by
    dsimp [a, b, θ]; rw [← add_div, div_eq_one_iff_eq hθ0.ne']; linarith
  have h_decomp :
      (∫⁻ u, ENNReal.ofReal ((t - u) ^ (1 / p - 1)) * ‖f u‖ₑ ∂ν) =
        ∫⁻ u, (K u * F u) ^ (1 / r) * (K u ^ a * F u ^ b) ^ θ ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have htu : 0 < t - u := sub_pos.mpr hu.2
    have hK_eq : ENNReal.ofReal ((t - u) ^ (1 / p - 1)) = K u ^ (1 / r) * (K u ^ a) ^ θ := by
      dsimp [K]
      rw [← ENNReal.rpow_mul (ENNReal.ofReal ((t - u) ^ (β - 1))) a θ,
        div_mul_cancel₀ _ hθ0.ne',
        ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos htu _),
        ← Real.rpow_mul htu.le, hβ_sub]
      congr 2; dsimp [s]
      rw [add_comm (1 / r) (1 / q), mul_right_comm, inv_mul_cancel₀ hs_inv_pos.ne', one_mul]
    have hF_eq : ‖f u‖ₑ = F u ^ (1 / r) * (F u ^ b) ^ θ := by
      dsimp [F]
      have hpr : 0 ≤ 1 / p - 1 / r := sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hrp)
      rw [← ENNReal.rpow_mul (‖f u‖ₑ ^ p) b θ, div_mul_cancel₀ _ hθ0.ne',
        ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hpr, add_sub_cancel,
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    rw [hK_eq, hF_eq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ hθ0.le]
    ring
  have h_holder1 := ENNReal.lintegral_mul_norm_pow_le
    (hK_meas.mul hF_meas) ((hK_meas.pow_const a).mul (hF_meas.pow_const b))
    (by positivity : 0 ≤ 1 / r) hθ0.le (add_sub_cancel (1 / r) 1)
  change (∫⁻ u, (K u * F u) ^ (1 / r) * (K u ^ a * F u ^ b) ^ θ ∂ν) ≤
      (∫⁻ u, K u * F u ∂ν) ^ (1 / r) * (∫⁻ u, K u ^ a * F u ^ b ∂ν) ^ θ at h_holder1
  rw [← h_decomp] at h_holder1
  have h_holder2 := ENNReal.lintegral_mul_norm_pow_le hK_meas hF_meas ha0 hb0 hab
  have hθr : θ * r = r - 1 := by
    dsimp [θ]; rw [sub_mul, one_mul, one_div_mul_cancel hr0.ne']
  have har : a * (r - 1) = r / q := by
    rw [← hθr, ← mul_assoc, div_mul_cancel₀ _ hθ0.ne', one_div_mul_eq_div]
  have hbr : b * (r - 1) = r / p - 1 := by
    rw [← hθr, ← mul_assoc, div_mul_cancel₀ _ hθ0.ne', sub_mul, one_div_mul_eq_div,
      one_div_mul_cancel hr0.ne']
  have hr1_nn : 0 ≤ r - 1 := sub_nonneg.mpr hr1.le
  calc (∫⁻ u, ENNReal.ofReal ((t - u) ^ (1 / p - 1)) * ‖f u‖ₑ ∂ν) ^ r
      ≤ ((∫⁻ u, K u * F u ∂ν) ^ (1 / r) * (∫⁻ u, K u ^ a * F u ^ b ∂ν) ^ θ) ^ r := by gcongr
    _ = (∫⁻ u, K u * F u ∂ν) * (∫⁻ u, K u ^ a * F u ^ b ∂ν) ^ (r - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul, hθr]
    _ ≤ (∫⁻ u, K u * F u ∂ν) * ((∫⁻ u, K u ∂ν) ^ a * (∫⁻ u, F u ∂ν) ^ b) ^ (r - 1) := by gcongr
    _ = (∫⁻ u, K u * F u ∂ν) * ENNReal.ofReal ((t - t₀) ^ β / β) ^ (r / q) *
          (∫⁻ u, F u ∂ν) ^ (r / p - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr1_nn, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          har, hbr, lintegral_Ioo_sub_rpow hβ0 ht, ← mul_assoc]

/-- **`eLpNorm` bound for $J_{t_0, \cdot}^{1/p} f$ in $L^r(t_0, t_1; X)$ when $r \ge p > 1$**
(`\cite[Theorem 28]{CarFe2}`, Remark 3): for $s = (1/p' + 1/r)^{-1}$,
$\|J_{t_0, \cdot}^{1/p} f\|_{L^r(t_0, t_1; X)}
  \le \frac{(t_1 - t_0)^{1/r} (r / s)^{1/s}}{\Gamma(1/p)} \|f\|_{L^p(t_0, t_1; X)}$. -/
theorem eLpNorm_rlFractionalIntegral_critical_le_of_ge {p r t₀ t₁ : ℝ}
    (hp : 1 < p) (hrp : p ≤ r) (ht : t₀ ≤ t₁) {f : ℝ → X}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁))) :
    let q := holderConjugate p
    let s := (1 / q + 1 / r)⁻¹
    eLpNorm (rlFractionalIntegral (1 / p) t₀ f) (ENNReal.ofReal r)
      (volume.restrict (Icc t₀ t₁)) ≤
      ENNReal.ofReal ((t₁ - t₀) ^ (1 / r) * (r / s) ^ (1 / s) / Real.Gamma (1 / p)) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
  intro q s
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < 1 / p := one_div_pos.mpr hp0
  have hr1 : 1 < r := hp.trans_le hrp
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hq0 : 0 < q := holderConjugate_pos hp
  have hs0 : 0 < s := inv_pos.mpr (add_pos (one_div_pos.mpr hq0) (one_div_pos.mpr hr0))
  let β := s / r
  have hβ0 : 0 < β := div_pos hs0 hr0
  have hΓ : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos hα0
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := by positivity
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by positivity
  let μ := volume.restrict (Icc t₀ t₁)
  have hsm := aestronglyMeasurable_rlFractionalIntegral (1 / p) t₀ t₁ hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne0 ENNReal.ofReal_ne_top hsm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal hp0.le]
  let C_ker := ENNReal.ofReal ((t₁ - t₀) ^ β / β)
  let I_f := ∫⁻ u in Icc t₀ t₁, ‖f u‖ₑ ^ p
  have h_pt : ∀ᵐ t ∂μ,
      ‖rlFractionalIntegral (1 / p) t₀ f t‖ₑ ^ r ≤
        (ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ ^ r * C_ker ^ (r / q) * I_f ^ (r / p - 1)) *
          ∫⁻ u in Ioo t₀ t, ENNReal.ofReal ((t - u) ^ (β - 1)) * ‖f u‖ₑ ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht_mem
    have hsub : Ioo t₀ t ⊆ Icc t₀ t₁ := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2)
    have h_crit := lintegral_Ioo_critical_rpow_le hp hrp ht_mem.1 (hf.mono_set hsub)
    have h_ker_mono : ENNReal.ofReal ((t - t₀) ^ β / β) ^ (r / q) ≤ C_ker ^ (r / q) := by
      dsimp [C_ker]
      gcongr
      · exact sub_nonneg.mpr ht_mem.1
      · exact ht_mem.2
    have h_If_mono : (∫⁻ u in Ioo t₀ t, ‖f u‖ₑ ^ p) ^ (r / p - 1) ≤ I_f ^ (r / p - 1) :=
      ENNReal.rpow_le_rpow (lintegral_mono_set hsub) (sub_nonneg.mpr ((one_le_div hp0).mpr hrp))
    calc ‖rlFractionalIntegral (1 / p) t₀ f t‖ₑ ^ r
        ≤ (ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ *
            ∫⁻ u in Ioo t₀ t, ENNReal.ofReal ((t - u) ^ (1 / p - 1)) * ‖f u‖ₑ) ^ r := by
          gcongr; exact enorm_rlFractionalIntegral_le_lintegral hα0 f t
      _ = ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ ^ r *
            (∫⁻ u in Ioo t₀ t, ENNReal.ofReal ((t - u) ^ (1 / p - 1)) * ‖f u‖ₑ) ^ r :=
          ENNReal.mul_rpow_of_nonneg _ _ hr0.le
      _ ≤ ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ ^ r *
            ((∫⁻ u in Ioo t₀ t, ENNReal.ofReal ((t - u) ^ (β - 1)) * ‖f u‖ₑ ^ p) *
              ENNReal.ofReal ((t - t₀) ^ β / β) ^ (r / q) *
              (∫⁻ u in Ioo t₀ t, ‖f u‖ₑ ^ p) ^ (r / p - 1)) := by gcongr
      _ ≤ ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ ^ r *
            ((∫⁻ u in Ioo t₀ t, ENNReal.ofReal ((t - u) ^ (β - 1)) * ‖f u‖ₑ ^ p) *
              C_ker ^ (r / q) * I_f ^ (r / p - 1)) := by gcongr
      _ = (ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ ^ r * C_ker ^ (r / q) * I_f ^ (r / p - 1)) *
            ∫⁻ u in Ioo t₀ t, ENNReal.ofReal ((t - u) ^ (β - 1)) * ‖f u‖ₑ ^ p := by ring
  have h_tonelli := lintegral_Icc_lintegral_Ioo_rpow_mul_le hβ0 (hf.eNorm.pow_const p)
  have h_meas_inner : AEMeasurable
      (fun t ↦ ∫⁻ u in Ioo t₀ t, ENNReal.ofReal ((t - u) ^ (β - 1)) * ‖f u‖ₑ ^ p) μ := by
    let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | t₀ < p.2 ∧ p.2 < p.1 }
    let H : ℝ → ℝ → ℝ≥0∞ := fun t u ↦
      S.indicator (fun x ↦ ENNReal.ofReal ((x.1 - x.2) ^ (β - 1)) * ‖f x.2‖ₑ ^ p) (t, u)
    have hH : AEMeasurable (Function.uncurry H) (μ.prod μ) := by
      have h1 : AEMeasurable
          (fun x : ℝ × ℝ ↦ ENNReal.ofReal ((x.1 - x.2) ^ (β - 1))) (μ.prod μ) :=
        (((measurable_fst.sub measurable_snd).pow_const (β - 1)).ennreal_ofReal).aemeasurable
      have h2 : AEMeasurable (fun x : ℝ × ℝ ↦ ‖f x.2‖ₑ ^ p) (μ.prod μ) :=
        (hf.eNorm.pow_const p).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact (h1.mul h2).indicator (measurableSet_rlTriangle t₀)
    refine hH.lintegral_prod_right'.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht_mem
    have h_ind : (fun u ↦ Function.uncurry H (t, u)) =
        (Ioo t₀ t).indicator fun u ↦ ENNReal.ofReal ((t - u) ^ (β - 1)) * ‖f u‖ₑ ^ p := by
      ext u; rfl
    rw [h_ind, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2))]
  have h_int :
      (∫⁻ t, ‖rlFractionalIntegral (1 / p) t₀ f t‖ₑ ^ r ∂μ) ≤
        ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ ^ r * C_ker ^ (r / s) * I_f ^ (r / p) := by
    calc (∫⁻ t, ‖rlFractionalIntegral (1 / p) t₀ f t‖ₑ ^ r ∂μ)
        ≤ ∫⁻ t in Icc t₀ t₁,
            (ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ ^ r * C_ker ^ (r / q) * I_f ^ (r / p - 1)) *
              ∫⁻ u in Ioo t₀ t, ENNReal.ofReal ((t - u) ^ (β - 1)) * ‖f u‖ₑ ^ p :=
          lintegral_mono_ae h_pt
      _ = (ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ ^ r * C_ker ^ (r / q) * I_f ^ (r / p - 1)) *
            ∫⁻ t in Icc t₀ t₁,
              ∫⁻ u in Ioo t₀ t, ENNReal.ofReal ((t - u) ^ (β - 1)) * ‖f u‖ₑ ^ p :=
          lintegral_const_mul'' _ h_meas_inner
      _ ≤ (ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ ^ r * C_ker ^ (r / q) * I_f ^ (r / p - 1)) *
            (C_ker * I_f) := by gcongr
      _ = ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ ^ r *
            (C_ker ^ (r / q) * C_ker ^ (1 : ℝ)) * (I_f ^ (r / p - 1) * I_f ^ (1 : ℝ)) := by
          rw [ENNReal.rpow_one, ENNReal.rpow_one]; ring
      _ = ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ ^ r * C_ker ^ (r / s) * I_f ^ (r / p) := by
          have hrs : r / q + 1 = r / s := by
            dsimp [s]; rw [div_inv_eq_mul, mul_add, mul_one_div, mul_one_div, div_self hr0.ne']
          have hrp_sub : 0 ≤ r / p - 1 := sub_nonneg.mpr ((one_le_div hp0).mpr hrp)
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_one, hrs,
            ← ENNReal.rpow_add_of_nonneg _ _ hrp_sub zero_le_one, sub_add_cancel]
  have hC_rewrite :
      ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ * C_ker ^ (1 / s) =
        ENNReal.ofReal ((t₁ - t₀) ^ (1 / r) * (r / s) ^ (1 / s) / Real.Gamma (1 / p)) := by
    have hdt : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht
    have hdiv_nn : 0 ≤ (t₁ - t₀) ^ β / β := div_nonneg (Real.rpow_nonneg hdt _) hβ0.le
    change ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ *
        ENNReal.ofReal ((t₁ - t₀) ^ β / β) ^ (1 / s) = _
    rw [ENNReal.ofReal_rpow_of_nonneg hdiv_nn (by positivity),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓ.le)]
    congr 1; dsimp [β]
    rw [div_div_eq_mul_div, Real.div_rpow (mul_nonneg (Real.rpow_nonneg hdt _) hr0.le) hs0.le,
      Real.mul_rpow (Real.rpow_nonneg hdt _) hr0.le, ← Real.rpow_mul hdt,
      Real.div_rpow hr0.le hs0.le]
    have hs_ne : s ≠ 0 := hs0.ne'
    have hexp : s / r * (1 / s) = 1 / r := by field_simp
    rw [hexp]; ring
  calc (∫⁻ t, ‖rlFractionalIntegral (1 / p) t₀ f t‖ₑ ^ r ∂μ) ^ (1 / r)
      ≤ (ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ ^ r *
          C_ker ^ (r / s) * I_f ^ (r / p)) ^ (1 / r) := by gcongr
    _ = (ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ * C_ker ^ (1 / s)) * I_f ^ (1 / p) := by
        have hr_ne : r ≠ 0 := hr0.ne'
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_one_div_cancel hr_ne, ENNReal.rpow_one]
        have h1 : r / s * (1 / r) = 1 / s := by field_simp
        have h2 : r / p * (1 / r) = 1 / p := by field_simp
        rw [h1, h2]
    _ = ENNReal.ofReal ((t₁ - t₀) ^ (1 / r) * (r / s) ^ (1 / s) / Real.Gamma (1 / p)) *
          I_f ^ (1 / p) := by rw [hC_rewrite]

/-- **`L^r(t_0, t_1; X)` Membership of $J_{t_0, \cdot}^{1/p} f$ for all $r \ge 1$**
(`\cite[Theorem 28]{CarFe2}`, Section 1 item (ii)(b1)):
For $p \in (1, \infty)$, $t_0 \le t_1$, $r \ge 1$, and $f \in L^p(t_0, t_1; X)$,
$J_{t_0, \cdot}^{1/p} f \in L^r(t_0, t_1; X)$. -/
theorem memBochnerLp_rlFractionalIntegral_critical {p r t₀ t₁ : ℝ}
    (hp : 1 < p) (hr : 1 ≤ r) (ht : t₀ ≤ t₁) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    MemBochnerLp (ENNReal.ofReal r) t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < 1 / p := one_div_pos.mpr hp0
  have hsm := aestronglyMeasurable_rlFractionalIntegral (1 / p) t₀ t₁ hf.aestronglyMeasurable
  rw [memBochnerLp_iff, memLp_iff]
  rcases le_or_gt r p with hrp | hpr
  · have hJp := memBochnerLp_rlFractionalIntegral_ofReal hα0 hp.le hf
    refine (eLpNorm_ofReal_le_of_le hr hrp hsm).trans_lt ?_
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg
        (sub_nonneg.mpr (one_div_le_one_div_of_le (zero_lt_one.trans_le hr) hrp))
        ENNReal.ofReal_ne_top)
      hJp.eLpNorm_lt_top
  · exact (eLpNorm_rlFractionalIntegral_critical_le_of_ge hp hpr.le ht
      hf.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Explicit Karapetyants-Rubin constant
$K_{\mathrm{KR}}(p, t_0, t_1) := \frac{p e \max(1, t_1 - t_0)}{\Gamma(1 / p)} > 0$. -/
noncomputable def krBoundConst (p t₀ t₁ : ℝ) : ℝ :=
  p * Real.exp 1 * max 1 (t₁ - t₀) / Real.Gamma (1 / p)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem krBoundConst_pos {p : ℝ} (hp : 1 < p) (t₀ t₁ : ℝ) : 0 < krBoundConst p t₀ t₁ := by
  unfold krBoundConst
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hΓ : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  have hmax : 0 < max 1 (t₁ - t₀) := zero_lt_one.trans_le (le_max_left 1 (t₁ - t₀))
  positivity

/-- **Uniform $L^r$ Growth Estimate for $J_{t_0, \cdot}^{1/p} f$**
(`\cite[Theorems 28 and 31]{CarFe2}`, Remark 3):
For $p \in (1, \infty)$, $t_0 < t_1$, $\gamma \ge 1 / p'$, $r \ge 1$, and
$f \in L^p(t_0, t_1; X)$,
$r^{-\gamma} \|J_{t_0, \cdot}^{1/p} f\|_{L^r(t_0, t_1; X)}
  \le K_{\mathrm{KR}}(p, t_0, t_1) \|f\|_{L^p(t_0, t_1; X)}$. -/
theorem rpow_neg_mul_bochnerLpNorm_rlFractionalIntegral_critical_le
    {p γ r t₀ t₁ : ℝ} (hp : 1 < p) (hγ : 1 / holderConjugate p ≤ γ) (hr : 1 ≤ r) (ht : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    r ^ (-γ) * bochnerLpNorm (ENNReal.ofReal r) t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) ≤
      krBoundConst p t₀ t₁ * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < 1 / p := one_div_pos.mpr hp0
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hq0 : 0 < holderConjugate p := holderConjugate_pos hp
  have hγ0 : 0 < γ := (one_div_pos.mpr hq0).trans_le hγ
  have hΓ : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos hα0
  have hdt : 0 < t₁ - t₀ := sub_pos.mpr ht
  have hdt_max : (t₁ - t₀) ^ (1 / r) ≤ max 1 (t₁ - t₀) :=
    rpow_le_max_one_of_pos hdt (by positivity) (div_le_one_of_le₀ hr hr0.le)
  have hsm := aestronglyMeasurable_rlFractionalIntegral (1 / p) t₀ t₁ hf.aestronglyMeasurable
  rcases le_or_gt r p with hrp | hpr
  · have h_elp :
        eLpNorm (rlFractionalIntegral (1 / p) t₀ f) (ENNReal.ofReal r)
          (volume.restrict (Icc t₀ t₁)) ≤
        ENNReal.ofReal ((t₁ - t₀) ^ (1 / r) / Real.Gamma (1 / p + 1)) *
          eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
      have h1 := eLpNorm_ofReal_le_of_le hr hrp hsm
      have h2 := eLpNorm_ofReal_rlFractionalIntegral_le hα0 hp.le hf.aestronglyMeasurable
      refine h1.trans ((mul_le_mul_right h2 _).trans_eq ?_)
      rw [← mul_assoc]; congr 1
      rw [ENNReal.ofReal_rpow_of_pos hdt, ← ENNReal.ofReal_mul (Real.rpow_nonneg hdt.le _)]
      congr 1; rw [mul_div_assoc', ← Real.rpow_add hdt, sub_add_cancel]
    have h_norm :
        bochnerLpNorm (ENNReal.ofReal r) t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) ≤
          ((t₁ - t₀) ^ (1 / r) / Real.Gamma (1 / p + 1)) *
            bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
      have hΓ1 : 0 < Real.Gamma (1 / p + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hpos : 0 ≤ (t₁ - t₀) ^ (1 / r) / Real.Gamma (1 / p + 1) := by positivity
      rw [bochnerLpNorm_def, bochnerLpNorm_def, ← ENNReal.toReal_ofReal hpos, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) h_elp
    have hr_neg : r ^ (-γ) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hr (neg_nonpos.mpr hγ0.le)).trans_eq (Real.rpow_zero r)
    have h_const :
        r ^ (-γ) * ((t₁ - t₀) ^ (1 / r) / Real.Gamma (1 / p + 1)) ≤ krBoundConst p t₀ t₁ := by
      unfold krBoundConst
      rw [Real.Gamma_add_one hα0.ne', one_div_mul_eq_div, div_div_eq_mul_div, mul_comm _ p]
      have h1 : r ^ (-γ) * (p * (t₁ - t₀) ^ (1 / r) / Real.Gamma (1 / p)) ≤
          1 * (p * max 1 (t₁ - t₀) / Real.Gamma (1 / p)) := by gcongr
      refine h1.trans ?_
      rw [one_mul]
      have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hmax0 : 0 ≤ max 1 (t₁ - t₀) := zero_le_one.trans (le_max_left 1 (t₁ - t₀))
      calc p * max 1 (t₁ - t₀) / Real.Gamma (1 / p)
          = p * 1 * max 1 (t₁ - t₀) / Real.Gamma (1 / p) := by ring
        _ ≤ p * Real.exp 1 * max 1 (t₁ - t₀) / Real.Gamma (1 / p) := by gcongr
    calc r ^ (-γ) * bochnerLpNorm (ENNReal.ofReal r) t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f)
        ≤ r ^ (-γ) * (((t₁ - t₀) ^ (1 / r) / Real.Gamma (1 / p + 1)) *
            bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f) :=
          mul_le_mul_of_nonneg_left h_norm (by positivity)
      _ = (r ^ (-γ) * ((t₁ - t₀) ^ (1 / r) / Real.Gamma (1 / p + 1))) *
            bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by ring
      _ ≤ krBoundConst p t₀ t₁ * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f :=
          mul_le_mul_of_nonneg_right h_const (bochnerLpNorm_nonneg _ _ _ _)
  · let q := holderConjugate p
    let s := (1 / q + 1 / r)⁻¹
    have hs_inv_pos : 0 < 1 / q + 1 / r := add_pos (one_div_pos.mpr hq0) (one_div_pos.mpr hr0)
    have hs0 : 0 < s := inv_pos.mpr hs_inv_pos
    have hs1 : 1 ≤ s := by
      dsimp [s]; rw [one_le_inv₀ hs_inv_pos]
      have hpq : 1 / p + 1 / q = 1 := by simpa [one_div] using inv_add_inv_holderConjugate hp
      have hpr_inv : 1 / r ≤ 1 / p := one_div_le_one_div_of_le hp0 hpr.le
      linarith
    have h_elp := eLpNorm_rlFractionalIntegral_critical_le_of_ge hp hpr.le ht.le
      hf.aestronglyMeasurable
    have hpos : 0 ≤ (t₁ - t₀) ^ (1 / r) * (r / s) ^ (1 / s) / Real.Gamma (1 / p) := by positivity
    have h_norm :
        bochnerLpNorm (ENNReal.ofReal r) t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) ≤
          ((t₁ - t₀) ^ (1 / r) * (r / s) ^ (1 / s) / Real.Gamma (1 / p)) *
            bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
      rw [bochnerLpNorm_def, bochnerLpNorm_def, ← ENNReal.toReal_ofReal hpos, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) h_elp
    have hrs_le : (r / s) ^ (1 / s) ≤ Real.exp 1 * r ^ γ := by
      have h2 : (r / s) ^ (1 / s) ≤ r ^ (1 / s) :=
        Real.rpow_le_rpow (by positivity) (div_le_self hr0.le hs1) (by positivity)
      have h3 : r ^ (1 / s) = r ^ (1 / r) * r ^ (1 / q) := by
        dsimp [s]; rw [one_div, inv_inv, add_comm, Real.rpow_add hr0]
      exact h2.trans (h3.trans_le (mul_le_mul (rpow_inv_le_exp_one hr)
        (Real.rpow_le_rpow_of_exponent_le hr hγ) (by positivity) (by positivity)))
    have h_const :
        r ^ (-γ) * ((t₁ - t₀) ^ (1 / r) * (r / s) ^ (1 / s) / Real.Gamma (1 / p)) ≤
          krBoundConst p t₀ t₁ := by
      unfold krBoundConst
      have hr_cancel : r ^ (-γ) * r ^ γ = 1 := by
        rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
      have hmax0 : 0 ≤ max 1 (t₁ - t₀) := zero_le_one.trans (le_max_left 1 (t₁ - t₀))
      have hp1 : 1 ≤ p := hp.le
      calc r ^ (-γ) * ((t₁ - t₀) ^ (1 / r) * (r / s) ^ (1 / s) / Real.Gamma (1 / p))
          ≤ r ^ (-γ) * (max 1 (t₁ - t₀) * (Real.exp 1 * r ^ γ) / Real.Gamma (1 / p)) := by gcongr
        _ = (r ^ (-γ) * r ^ γ) * Real.exp 1 * max 1 (t₁ - t₀) / Real.Gamma (1 / p) := by ring
        _ = 1 * Real.exp 1 * max 1 (t₁ - t₀) / Real.Gamma (1 / p) := by rw [hr_cancel]
        _ ≤ p * Real.exp 1 * max 1 (t₁ - t₀) / Real.Gamma (1 / p) := by gcongr
    calc r ^ (-γ) * bochnerLpNorm (ENNReal.ofReal r) t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f)
        ≤ r ^ (-γ) * (((t₁ - t₀) ^ (1 / r) * (r / s) ^ (1 / s) / Real.Gamma (1 / p)) *
            bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f) :=
          mul_le_mul_of_nonneg_left h_norm (by positivity)
      _ = (r ^ (-γ) * ((t₁ - t₀) ^ (1 / r) * (r / s) ^ (1 / s) / Real.Gamma (1 / p))) *
            bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by ring
      _ ≤ krBoundConst p t₀ t₁ * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f :=
          mul_le_mul_of_nonneg_right h_const (bochnerLpNorm_nonneg _ _ _ _)

/-- **Karapetyants-Rubin Space Membership of $J_{t_0, \cdot}^{1/p} f$**
(`\cite[Theorem 31]{CarFe2}`, Remark 3 & Section 1 item (ii)(b2)):
For $p \in (1, \infty)$, $t_0 < t_1$, $\gamma \ge 1 / p'$, and $f \in L^p(t_0, t_1; X)$,
$J_{t_0, \cdot}^{1/p} f \in K_\gamma(t_0, t_1; X)$. -/
theorem memKarapetyantsRubin_rlFractionalIntegral_critical
    {p γ t₀ t₁ : ℝ} (hp : 1 < p) (hγ : 1 / holderConjugate p ≤ γ) (ht : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    MemKarapetyantsRubin γ t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) := by
  refine ⟨fun r hr ↦ memBochnerLp_rlFractionalIntegral_critical hp hr ht.le hf,
    krBoundConst p t₀ t₁ * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact rpow_neg_mul_bochnerLpNorm_rlFractionalIntegral_critical_le hp hγ hr ht hf

/-- **Karapetyants-Rubin Norm Bound for $J_{t_0, \cdot}^{1/p} f$**
(`\cite[Theorem 31]{CarFe2}`, Remark 3):
For $p \in (1, \infty)$, $t_0 < t_1$, $\gamma \ge 1 / p'$, and $f \in L^p(t_0, t_1; X)$,
$\|J_{t_0, \cdot}^{1/p} f\|_{K_\gamma(t_0, t_1; X)}
  \le K_{\mathrm{KR}}(p, t_0, t_1) \|f\|_{L^p(t_0, t_1; X)}$. -/
theorem krNorm_rlFractionalIntegral_critical_le
    {p γ t₀ t₁ : ℝ} (hp : 1 < p) (hγ : 1 / holderConjugate p ≤ γ) (ht : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    krNorm γ t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) ≤
      krBoundConst p t₀ t₁ * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f :=
  krNorm_le_of_forall_le fun _ hr ↦
    rpow_neg_mul_bochnerLpNorm_rlFractionalIntegral_critical_le hp hγ hr ht hf

end KarapetyantsRubinBound

/-! ## Section 3: BMO Space Bound for $J_{t_0, t}^{1/p}$ and Remark 3
  (`\cite[Theorem 31]{CarFe2}`, Remark 3 lines 429–439) -/

section BMOBound

variable [NormedSpace ℝ X]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Elementary power-difference inequality for $p > 1$ and $0 < x \le y$:
$x^{1 / p - 1} - y^{1 / p - 1} \le (y - x) x^{1 / p - 2}$. -/
theorem rpow_one_div_sub_one_sub_le {p x y : ℝ} (hp : 1 < p) (hx : 0 < x) (hxy : x ≤ y) :
    x ^ (1 / p - 1) - y ^ (1 / p - 1) ≤ (y - x) * x ^ (1 / p - 2) := by
  have hy : 0 < y := hx.trans_le hxy
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hθ1 : 1 - 1 / p ≤ 1 := sub_le_self 1 (by positivity)
  have h_pow : x / y ≤ (x / y) ^ (1 - 1 / p) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hx hy) (div_le_one_of_le₀ hxy hy.le) hθ1
  rw [Real.div_rpow hx.le hy.le] at h_pow
  have h_sub : 1 - x ^ (1 - 1 / p) / y ^ (1 - 1 / p) ≤ (y - x) / x := by
    calc 1 - x ^ (1 - 1 / p) / y ^ (1 - 1 / p) ≤ 1 - x / y := sub_le_sub_left h_pow 1
      _ = (y - x) / y := by rw [sub_div, div_self hy.ne']
      _ ≤ (y - x) / x := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hx hxy
  have h_mul := mul_le_mul_of_nonneg_left h_sub (Real.rpow_nonneg hx.le (1 / p - 1))
  have h_lhs :
      x ^ (1 / p - 1) * (1 - x ^ (1 - 1 / p) / y ^ (1 - 1 / p)) =
        x ^ (1 / p - 1) - y ^ (1 / p - 1) := by
    rw [mul_sub, mul_one, ← mul_div_assoc, ← Real.rpow_add hx]
    have h0 : 1 / p - 1 + (1 - 1 / p) = 0 := by ring
    have hneg : -(1 - 1 / p) = 1 / p - 1 := by ring
    rw [h0, Real.rpow_zero, one_div (y ^ (1 - 1 / p)), ← Real.rpow_neg hy.le, hneg]
  have h_rhs : x ^ (1 / p - 1) * ((y - x) / x) = (y - x) * x ^ (1 / p - 2) := by
    rw [div_eq_mul_inv (y - x) x, ← mul_assoc, mul_comm (x ^ (1 / p - 1)) (y - x), mul_assoc,
      ← Real.rpow_neg_one x, ← Real.rpow_add hx]
    congr 2; ring
  rwa [h_lhs, h_rhs] at h_mul

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Far-field power integral bound: for $p > 1$, $q = \mathrm{holderConjugate}\ p$, and $a < b$,
$\int_{s \in Ioo\ t_0\ (2a - b)}^- \mathrm{ENNReal.ofReal}\big((a - s)^{q(1 / p - 2)}\big)
  \le \mathrm{ENNReal.ofReal}\big((b - a)^{-q}\big)$. -/
theorem lintegral_Ioo_far_rpow_le {p t₀ a b : ℝ} (hp : 1 < p) (hab : a < b) :
    let q := holderConjugate p
    (∫⁻ s in Ioo t₀ (2 * a - b), ENNReal.ofReal ((a - s) ^ (q * (1 / p - 2)))) ≤
      ENNReal.ofReal ((b - a) ^ (-q)) := by
  intro q
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq1 : 1 < q := one_lt_holderConjugate hp
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hba : 0 < b - a := sub_pos.mpr hab
  rcases le_or_gt (2 * a - b) t₀ with hle | hlt
  · rw [Ioo_eq_empty_of_le hle, Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  · have hexp : q * (1 / p - 2) = -q - 1 := by
      have hpq : 1 / p + 1 / q = 1 := by simpa [one_div] using inv_add_inv_holderConjugate hp
      have h1 : 1 / p - 2 = -(1 / q) - 1 := by linarith
      have hq_ne : q ≠ 0 := hq0.ne'
      rw [h1]; field_simp; ring
    have hcont : ContinuousOn (fun s : ℝ ↦ (a - s) ^ (q * (1 / p - 2))) (Icc t₀ (2 * a - b)) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
        Or.inl (by linarith [hs.2] : 0 < a - s).ne'
    have hint : IntegrableOn (fun s : ℝ ↦ (a - s) ^ (q * (1 / p - 2)))
        (Ioo t₀ (2 * a - b)) volume := hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hnn : ∀ᵐ s ∂volume.restrict (Ioo t₀ (2 * a - b)), 0 ≤ (a - s) ^ (q * (1 / p - 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact Real.rpow_nonneg (by linarith [hs.2] : 0 ≤ a - s) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hexp, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
      intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (-q - 1)) a]
    have hsub1 : a - (2 * a - b) = b - a := by ring
    have h0_not_mem : (0 : ℝ) ∉ uIcc (b - a) (a - t₀) := by
      rw [uIcc_of_le (by linarith)]; intro h0; linarith [h0.1]
    have hsim : -q - 1 + 1 = -q := by ring
    rw [hsub1, integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩), hsim]
    have h_at0_nn : 0 ≤ (a - t₀) ^ (-q) := Real.rpow_nonneg (by linarith : 0 ≤ a - t₀) _
    calc ((a - t₀) ^ (-q) - (b - a) ^ (-q)) / (-q)
        = ((b - a) ^ (-q) - (a - t₀) ^ (-q)) / q := by ring
      _ ≤ (b - a) ^ (-q) / q := div_le_div_of_nonneg_right (sub_le_self _ h_at0_nn) hq0.le
      _ ≤ (b - a) ^ (-q) := div_le_self (Real.rpow_nonneg hba.le _) hq1.le

omit [NormedSpace ℝ X] in
/-- Far-field Hölder `lintegral` estimate on $Ioo\ t_0\ a$ for $p > 1$ and $t_0 < a < b < t_1$. -/
theorem lintegral_Ioo_far_mul_enorm_le {p t₀ t₁ a b : ℝ}
    (hp : 1 < p) (hab : a < b) (hb : b < t₁)
    {f : ℝ → X} (hf : AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁))) :
    (∫⁻ s in Ioo t₀ a,
      (Ioo t₀ (2 * a - b)).indicator
        (fun s ↦ ENNReal.ofReal ((a - s) ^ (1 / p - 2)) * ‖f s‖ₑ) s) ≤
      ENNReal.ofReal ((b - a)⁻¹) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by positivity
  let q := holderConjugate p
  have hq0 : 0 < q := holderConjugate_pos hp
  have hpq : 1 / q + 1 / p = 1 := by
    rw [add_comm]; simpa [one_div] using inv_add_inv_holderConjugate hp
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsub_far : Ioo t₀ (2 * a - b) ⊆ Ioo t₀ a := Ioo_subset_Ioo_right (by linarith)
  have hsub_all : Ioo t₀ (2 * a - b) ⊆ Icc t₀ t₁ :=
    hsub_far.trans (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hab.trans hb).le))
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub_far]
  let ν := volume.restrict (Ioo t₀ (2 * a - b))
  let K : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((a - s) ^ (q * (1 / p - 2)))
  let F : ℝ → ℝ≥0∞ := fun s ↦ ‖f s‖ₑ ^ p
  have hK_meas : AEMeasurable K ν :=
    (((measurable_const.sub measurable_id).pow_const (q * (1 / p - 2))).ennreal_ofReal).aemeasurable
  have hF_meas : AEMeasurable F ν := (hf.mono_set hsub_all).eNorm.pow_const p
  have h_eq :
      (∫⁻ s, ENNReal.ofReal ((a - s) ^ (1 / p - 2)) * ‖f s‖ₑ ∂ν) =
        ∫⁻ s, K s ^ (1 / q) * F s ^ (1 / p) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsa : 0 < a - s := by linarith [hs.2]
    dsimp [K, F]
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hsa _),
      ← Real.rpow_mul hsa.le, mul_comm q, mul_assoc, mul_one_div_cancel hq0.ne', mul_one,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have h_holder := ENNReal.lintegral_mul_norm_pow_le hK_meas hF_meas
    (by positivity : 0 ≤ 1 / q) (by positivity : 0 ≤ 1 / p) hpq
  change (∫⁻ s, K s ^ (1 / q) * F s ^ (1 / p) ∂ν) ≤
      (∫⁻ s, K s ∂ν) ^ (1 / q) * (∫⁻ s, F s ∂ν) ^ (1 / p) at h_holder
  rw [← h_eq] at h_holder
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp0.le]
  have hK_int : (∫⁻ s, K s ∂ν) ^ (1 / q) ≤ ENNReal.ofReal ((b - a)⁻¹) := by
    calc (∫⁻ s, K s ∂ν) ^ (1 / q)
        ≤ ENNReal.ofReal ((b - a) ^ (-q)) ^ (1 / q) :=
          ENNReal.rpow_le_rpow (lintegral_Ioo_far_rpow_le hp hab) (by positivity)
      _ = ENNReal.ofReal ((b - a)⁻¹) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hba _),
            ← Real.rpow_mul hba.le, neg_mul, mul_one_div_cancel hq0.ne', Real.rpow_neg_one]
  exact h_holder.trans (mul_le_mul' hK_int
    (ENNReal.rpow_le_rpow (lintegral_mono_set hsub_all) (by positivity)))

omit [NormedSpace ℝ X] in
/-- Near-field `lintegral` estimate on $Ioo\ t_0\ a$ for $p > 1$ and $t_0 < a < b < t_1$. -/
theorem lintegral_Ioo_near_mul_enorm_le {p t₀ t₁ a b : ℝ}
    (hp : 1 < p) (hab : a < b) (hb : b < t₁)
    {f : ℝ → X} (hf : AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁))) :
    (∫⁻ s in Ioo t₀ a,
      (Ici (2 * a - b)).indicator
        (fun s ↦ ENNReal.ofReal (2 * p * (b - a) ^ (1 / p)) * ‖f s‖ₑ) s) ≤
      ENNReal.ofReal (2 * p * (b - a)) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsub_near : Ioo t₀ a ∩ Ici (2 * a - b) ⊆ Icc (max t₀ (2 * a - b)) a :=
    fun _ ⟨⟨hst₀, hsa⟩, hs2⟩ ↦ ⟨max_le hst₀.le hs2, hsa.le⟩
  let c := max t₀ (2 * a - b)
  have hsub_all : Icc c a ⊆ Icc t₀ t₁ :=
    Icc_subset_Icc (le_max_left t₀ (2 * a - b)) (hab.trans hb).le
  have hf_sub : AEStronglyMeasurable f (volume.restrict (Icc c a)) := hf.mono_set hsub_all
  have h_l1 :
      (∫⁻ s in Icc c a, ‖f s‖ₑ) ≤
        ENNReal.ofReal ((b - a) ^ (1 - 1 / p)) *
          eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
    have h1 := eLpNorm_ofReal_le_of_le le_rfl hp.le hf_sub
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hf_sub, one_div_one] at h1
    have hac_le : a - c ≤ b - a := by dsimp [c]; linarith [le_max_right t₀ (2 * a - b)]
    have h_pow : ENNReal.ofReal (a - c) ^ (1 - 1 / p) ≤
        ENNReal.ofReal ((b - a) ^ (1 - 1 / p)) := by
      rw [← ENNReal.ofReal_rpow_of_pos hba]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hac_le)
        (sub_nonneg.mpr (div_le_one_of_le₀ hp.le hp0.le))
    exact h1.trans (mul_le_mul' h_pow
      (eLpNorm_mono_measure f (Measure.restrict_mono hsub_all le_rfl)))
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_comm]
  calc (∫⁻ s in Ioo t₀ a ∩ Ici (2 * a - b),
        ENNReal.ofReal (2 * p * (b - a) ^ (1 / p)) * ‖f s‖ₑ)
      ≤ ∫⁻ s in Icc c a, ENNReal.ofReal (2 * p * (b - a) ^ (1 / p)) * ‖f s‖ₑ :=
        lintegral_mono_set hsub_near
    _ = ENNReal.ofReal (2 * p * (b - a) ^ (1 / p)) * ∫⁻ s in Icc c a, ‖f s‖ₑ :=
        lintegral_const_mul'' _ hf_sub.eNorm
    _ ≤ ENNReal.ofReal (2 * p * (b - a) ^ (1 / p)) *
          (ENNReal.ofReal ((b - a) ^ (1 - 1 / p)) *
            eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁))) := by gcongr
    _ = ENNReal.ofReal (2 * p * (b - a)) *
          eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
        rw [← mul_assoc]; congr 1
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [mul_assoc, ← Real.rpow_add hba, add_sub_cancel, Real.rpow_one]

omit [NormedSpace ℝ X] in
/-- Combined 2D `lintegral` bound for Term 1 on $(a, b) \times (t_0, a)$. -/
theorem lintegral_Icc_lintegral_Ioo_term1_le {p t₀ t₁ a b : ℝ}
    (hp : 1 < p) (hab : a < b) (hb : b < t₁)
    {f : ℝ → X} (hf : AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁))) :
    (∫⁻ t in Icc a b, ∫⁻ s in Ioo t₀ a,
      ENNReal.ofReal ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) * ‖f s‖ₑ) ≤
      ENNReal.ofReal ((2 * p + 1) * (b - a)) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < 1 / p := one_div_pos.mpr hp0
  have h1p_le : 1 / p - 1 ≤ 0 := sub_nonpos.mpr (div_le_one_of_le₀ hp.le hp0.le)
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [← restrict_Ioo_eq_restrict_Icc a b]
  let μ₁ := volume.restrict (Ioo a b)
  let μ₂ := volume.restrict (Ioo t₀ a)
  have hsub₂ : Ioo t₀ a ⊆ Icc t₀ t₁ :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hab.trans hb).le)
  have hf₂ : AEStronglyMeasurable f μ₂ := hf.mono_set hsub₂
  let H : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    ENNReal.ofReal ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) * ‖f s‖ₑ
  have hH_meas : AEMeasurable (Function.uncurry H) (μ₁.prod μ₂) := by
    have h1 : AEMeasurable
        (fun x : ℝ × ℝ ↦ ENNReal.ofReal ((x.1 - x.2) ^ (1 / p - 1) - (b - x.2) ^ (1 / p - 1)))
        (μ₁.prod μ₂) :=
      ((((measurable_fst.sub measurable_snd).pow_const (1 / p - 1)).sub
        ((measurable_const.sub measurable_snd).pow_const (1 / p - 1))).ennreal_ofReal).aemeasurable
    exact h1.mul (hf₂.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [show (∫⁻ t, ∫⁻ s, H t s ∂μ₂ ∂μ₁) = ∫⁻ s, ∫⁻ t, H t s ∂μ₁ ∂μ₂ from
    lintegral_lintegral_swap hH_meas]
  have h_inner_le : ∀ᵐ s ∂μ₂,
      (∫⁻ t, H t s ∂μ₁) ≤
        (Ioo t₀ (2 * a - b)).indicator
          (fun s ↦ ENNReal.ofReal ((b - a) ^ 2) *
            (ENNReal.ofReal ((a - s) ^ (1 / p - 2)) * ‖f s‖ₑ)) s +
        (Ici (2 * a - b)).indicator
          (fun s ↦ ENNReal.ofReal (2 * p * (b - a) ^ (1 / p)) * ‖f s‖ₑ) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h_meas_ker : Measurable fun t : ℝ ↦
        ENNReal.ofReal ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) :=
      (((measurable_id.sub_const s).pow_const (1 / p - 1)).sub measurable_const).ennreal_ofReal
    dsimp [H]; rw [lintegral_mul_const _ h_meas_ker]
    rcases lt_or_ge s (2 * a - b) with hfar | hnear
    · rw [indicator_of_mem (⟨hs.1, hfar⟩ : s ∈ Ioo t₀ (2 * a - b))]
      refine le_trans ?_ le_self_add
      rw [← mul_assoc]; gcongr
      have hsa : 0 < a - s := sub_pos.mpr hs.2
      have h_diff := rpow_one_div_sub_one_sub_le hp hsa (sub_le_sub_right hab.le s)
      have h_sub_eq : b - s - (a - s) = b - a := by ring
      rw [h_sub_eq] at h_diff
      have h_pt : ∀ᵐ t ∂μ₁,
          ENNReal.ofReal ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) ≤
            ENNReal.ofReal ((b - a) * (a - s) ^ (1 / p - 2)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        refine ENNReal.ofReal_le_ofReal ?_
        have h_ts : (t - s) ^ (1 / p - 1) ≤ (a - s) ^ (1 / p - 1) :=
          Real.rpow_le_rpow_of_nonpos hsa (sub_le_sub_right ht.1.le s) h1p_le
        linarith
      calc (∫⁻ t, ENNReal.ofReal ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) ∂μ₁)
          ≤ ∫⁻ _, ENNReal.ofReal ((b - a) * (a - s) ^ (1 / p - 2)) ∂μ₁ := lintegral_mono_ae h_pt
        _ = ENNReal.ofReal ((b - a) * (a - s) ^ (1 / p - 2)) * ENNReal.ofReal (b - a) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
        _ = ENNReal.ofReal ((b - a) ^ 2) * ENNReal.ofReal ((a - s) ^ (1 / p - 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    · refine le_trans ?_ le_add_self
      rw [indicator_of_mem (hnear : s ∈ Ici (2 * a - b))]
      gcongr
      have hbs_le : b - s ≤ 2 * (b - a) := by linarith
      have hbs_pos : 0 < b - s := sub_pos.mpr (hs.2.trans hab)
      have h2_pow : (2 : ℝ) ^ (1 / p) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_one_of_le₀ hp.le hp0.le)).trans_eq (Real.rpow_one 2)
      calc (∫⁻ t, ENNReal.ofReal ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) ∂μ₁)
          ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal ((t - s) ^ (1 / p - 1)) :=
            lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal
              (sub_le_self _ (Real.rpow_nonneg hbs_pos.le _))
        _ ≤ ∫⁻ t in Ioo s b, ENNReal.ofReal ((t - s) ^ (1 / p - 1)) :=
            lintegral_mono_set (Ioo_subset_Ioo_left hs.2.le)
        _ = ENNReal.ofReal ((b - s) ^ (1 / p) / (1 / p)) :=
            lintegral_Ioo_rpow_sub hα0 (hs.2.trans hab).le
        _ ≤ ENNReal.ofReal (2 * p * (b - a) ^ (1 / p)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_div_eq_mul_div, div_one, mul_comm _ p]
            have h1 : (b - s) ^ (1 / p) ≤ (2 * (b - a)) ^ (1 / p) :=
              Real.rpow_le_rpow hbs_pos.le hbs_le hα0.le
            have h2 : (2 * (b - a)) ^ (1 / p) ≤ 2 * (b - a) ^ (1 / p) := by
              rw [Real.mul_rpow zero_le_two hba.le]
              exact mul_le_mul_of_nonneg_right h2_pow (Real.rpow_nonneg hba.le _)
            exact (mul_le_mul_of_nonneg_left (h1.trans h2) hp0.le).trans_eq (by ring)
  have h_ind1_meas : AEMeasurable
      ((Ioo t₀ (2 * a - b)).indicator
        (fun s ↦ ENNReal.ofReal ((b - a) ^ 2) *
          (ENNReal.ofReal ((a - s) ^ (1 / p - 2)) * ‖f s‖ₑ))) μ₂ :=
    (aemeasurable_const.mul
      ((((measurable_const.sub measurable_id).pow_const (1 / p - 2)).ennreal_ofReal
        ).aemeasurable.mul hf₂.eNorm)).indicator measurableSet_Ioo
  have h_far_pull :
      (∫⁻ s, (Ioo t₀ (2 * a - b)).indicator
        (fun s ↦ ENNReal.ofReal ((b - a) ^ 2) *
          (ENNReal.ofReal ((a - s) ^ (1 / p - 2)) * ‖f s‖ₑ)) s ∂μ₂) =
      ENNReal.ofReal ((b - a) ^ 2) *
        ∫⁻ s, (Ioo t₀ (2 * a - b)).indicator
          (fun s ↦ ENNReal.ofReal ((a - s) ^ (1 / p - 2)) * ‖f s‖ₑ) s ∂μ₂ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioo t₀ (2 * a - b) <;> simp [hs]
  calc (∫⁻ s, ∫⁻ t, H t s ∂μ₁ ∂μ₂)
      ≤ ∫⁻ s, ((Ioo t₀ (2 * a - b)).indicator
          (fun s ↦ ENNReal.ofReal ((b - a) ^ 2) *
            (ENNReal.ofReal ((a - s) ^ (1 / p - 2)) * ‖f s‖ₑ)) s +
        (Ici (2 * a - b)).indicator
          (fun s ↦ ENNReal.ofReal (2 * p * (b - a) ^ (1 / p)) * ‖f s‖ₑ) s) ∂μ₂ :=
        lintegral_mono_ae h_inner_le
    _ = (∫⁻ s, (Ioo t₀ (2 * a - b)).indicator
          (fun s ↦ ENNReal.ofReal ((b - a) ^ 2) *
            (ENNReal.ofReal ((a - s) ^ (1 / p - 2)) * ‖f s‖ₑ)) s ∂μ₂) +
        ∫⁻ s, (Ici (2 * a - b)).indicator
          (fun s ↦ ENNReal.ofReal (2 * p * (b - a) ^ (1 / p)) * ‖f s‖ₑ) s ∂μ₂ :=
        lintegral_add_left' h_ind1_meas _
    _ ≤ ENNReal.ofReal ((b - a) ^ 2) *
          (ENNReal.ofReal ((b - a)⁻¹) *
            eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁))) +
        ENNReal.ofReal (2 * p * (b - a)) *
          eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
        rw [h_far_pull]
        exact add_le_add
          (mul_le_mul_right (lintegral_Ioo_far_mul_enorm_le hp hab hb hf) _)
          (lintegral_Ioo_near_mul_enorm_le hp hab hb hf)
    _ = ENNReal.ofReal ((2 * p + 1) * (b - a)) *
          eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
        rw [← mul_assoc, ← add_mul]; congr 1
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; have hba_ne : b - a ≠ 0 := hba.ne'; field_simp; ring

omit [NormedSpace ℝ X] in
/-- Combined 2D `lintegral` bound for Term 2 on $\{(t, s) : a < s < t < b\}$. -/
theorem lintegral_Icc_lintegral_Ioo_term2_le {p t₀ t₁ a b : ℝ}
    (hp : 1 < p) (ha : t₀ < a) (hab : a < b) (hb : b < t₁)
    {f : ℝ → X} (hf : AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁))) :
    (∫⁻ t in Icc a b, ∫⁻ s in Ioo a t,
      ENNReal.ofReal ((t - s) ^ (1 / p - 1)) * ‖f s‖ₑ) ≤
      ENNReal.ofReal (p * (b - a)) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < 1 / p := one_div_pos.mpr hp0
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsub : Icc a b ⊆ Icc t₀ t₁ := Icc_subset_Icc ha.le hb.le
  have hf_sub : AEStronglyMeasurable f (volume.restrict (Icc a b)) := hf.mono_set hsub
  have h_tonelli := lintegral_Icc_lintegral_Ioo_rpow_mul_le hα0 hf_sub.eNorm
  have h_l1 := eLpNorm_ofReal_le_of_le le_rfl hp.le hf_sub
  rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hf_sub, one_div_one] at h_l1
  have h_mono : eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc a b)) ≤
      eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) :=
    eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl)
  calc (∫⁻ t in Icc a b, ∫⁻ s in Ioo a t, ENNReal.ofReal ((t - s) ^ (1 / p - 1)) * ‖f s‖ₑ)
      ≤ ENNReal.ofReal ((b - a) ^ (1 / p) / (1 / p)) * ∫⁻ s in Icc a b, ‖f s‖ₑ := h_tonelli
    _ ≤ ENNReal.ofReal ((b - a) ^ (1 / p) / (1 / p)) *
          (ENNReal.ofReal (b - a) ^ (1 - 1 / p) *
            eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁))) :=
        mul_le_mul_right (h_l1.trans (mul_le_mul_right h_mono _)) _
    _ = ENNReal.ofReal (p * (b - a)) *
          eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
        rw [← mul_assoc]; congr 1
        rw [ENNReal.ofReal_rpow_of_pos hba, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_div_eq_mul_div, div_one, mul_comm _ p, mul_assoc, ← Real.rpow_add hba,
          add_sub_cancel, Real.rpow_one]

/-- Explicit BMO constant for $J_{t_0, \cdot}^{1/p}$:
$K_{\mathrm{BMO}}(p) := \frac{2(3p + 1)}{\Gamma(1 / p)} > 0$. -/
noncomputable def bmoBoundConst (p : ℝ) : ℝ := 2 * (3 * p + 1) / Real.Gamma (1 / p)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem bmoBoundConst_pos {p : ℝ} (hp : 1 < p) : 0 < bmoBoundConst p := by
  unfold bmoBoundConst
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hΓ : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  positivity

/-- **Mean Oscillation Bound on $[a, b] \subset (t_0, t_1)$ for $J_{t_0, \cdot}^{1/p} f$**
(`\cite[Theorem 31]{CarFe2}`, Remark 3). -/
theorem intervalMeanOsc_rlFractionalIntegral_critical_le
    {p t₀ t₁ a b : ℝ} (hp : 1 < p) (ha : t₀ < a) (hab : a < b) (hb : b < t₁)
    {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    intervalMeanOsc a b (rlFractionalIntegral (1 / p) t₀ f) ≤
      bmoBoundConst p * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < 1 / p := one_div_pos.mpr hp0
  have h1p_le : 1 / p - 1 ≤ 0 := sub_nonpos.mpr (div_le_one_of_le₀ hp.le hp0.le)
  have hΓ : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos hα0
  have hba : 0 < b - a := sub_pos.mpr hab
  have h_rhs_nn : 0 ≤ bmoBoundConst p * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f :=
    mul_nonneg (bmoBoundConst_pos hp).le (bochnerLpNorm_nonneg _ _ _ _)
  by_cases hX : CompleteSpace X
  · have hf1 : MemBochnerLp 1 t₀ t₁ f := hf.to_one hp.le
    have hJ1 : MemBochnerLp 1 t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) :=
      memBochnerLp_one_rlFractionalIntegral hα0 hf1
    have hsub_ab : Icc a b ⊆ Icc t₀ t₁ := Icc_subset_Icc ha.le hb.le
    have hJ_int_ab : IntegrableOn (rlFractionalIntegral (1 / p) t₀ f) (Icc a b) volume :=
      (hJ1.integrableOn le_rfl).mono_set hsub_ab
    let c : X := (Real.Gamma (1 / p))⁻¹ • ∫ s in Ioo t₀ a, (b - s) ^ (1 / p - 1) • f s
    have h_osc := intervalMeanOsc_le_two_mul_average_sub_const hab hJ_int_ab c
    have hc_ker_int : IntegrableOn (fun s ↦ (b - s) ^ (1 / p - 1) • f s) (Ioo t₀ a) volume := by
      have hsub_ta : Ioo t₀ a ⊆ Icc t₀ t₁ :=
        Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hab.trans hb).le)
      have hf_int_ta : IntegrableOn f (Ioo t₀ a) volume :=
        (hf1.integrableOn le_rfl).mono_set hsub_ta
      have hpow_m : AEStronglyMeasurable (fun s ↦ (b - s) ^ (1 / p - 1))
          (volume.restrict (Ioo t₀ a)) :=
        ((measurable_const.sub measurable_id).pow_const (1 / p - 1)
          ).aemeasurable.aestronglyMeasurable
      refine (hf_int_ta.norm.const_mul ((b - a) ^ (1 / p - 1))).mono'
        (hpow_m.smul hf_int_ta.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hbs : 0 < b - s := sub_pos.mpr (hs.2.trans hab)
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hbs.le _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hba (sub_le_sub_left hs.2.le b) h1p_le) (norm_nonneg _)
    have h_ae_int : ∀ᵐ t ∂volume.restrict (Icc a b),
        IntegrableOn (fun s ↦ (t - s) ^ (1 / p - 1) • f s) (Ioo t₀ t) volume :=
      ae_restrict_of_ae_restrict_of_subset hsub_ab
        (ae_integrableOn_rlKernel_of_memBochnerLp_one hα0 hf1)
    have h_pt_enorm : ∀ᵐ t ∂volume.restrict (Icc a b),
        ‖rlFractionalIntegral (1 / p) t₀ f t - c‖ₑ ≤
          ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ *
            ((∫⁻ s in Ioo t₀ a,
              ENNReal.ofReal ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) * ‖f s‖ₑ) +
            ∫⁻ s in Ioo a t, ENNReal.ofReal ((t - s) ^ (1 / p - 1)) * ‖f s‖ₑ) := by
      filter_upwards [h_ae_int, ae_restrict_mem measurableSet_Icc] with t ht_int ht_mem
      have hta : a ≤ t := ht_mem.1
      have htb : t ≤ b := ht_mem.2
      have h_split := setIntegral_Ioo_split ha.le hta ht_int
      have ht_int_ta : IntegrableOn (fun s ↦ (t - s) ^ (1 / p - 1) • f s) (Ioo t₀ a) volume :=
        ht_int.mono_set (Ioo_subset_Ioo_right hta)
      have h_diff_eq :
          rlFractionalIntegral (1 / p) t₀ f t - c =
            (Real.Gamma (1 / p))⁻¹ •
              ((∫ s in Ioo t₀ a, ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) • f s) +
                ∫ s in Ioo a t, (t - s) ^ (1 / p - 1) • f s) := by
        dsimp [c]
        rw [rlFractionalIntegral_apply, ← smul_sub, h_split, add_sub_right_comm,
          ← integral_sub ht_int_ta hc_ker_int]
        congr 2; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (sub_smul _ _ _).symm
      rw [h_diff_eq, eNorm_smul, Real.eNorm_of_nonneg (inv_nonneg.mpr hΓ.le)]
      gcongr
      refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t - s := sub_pos.mpr (hs.2.trans_le hta)
        have h_ge : (b - s) ^ (1 / p - 1) ≤ (t - s) ^ (1 / p - 1) :=
          Real.rpow_le_rpow_of_nonpos hts (sub_le_sub_right htb s) h1p_le
        rw [eNorm_smul, Real.eNorm_of_nonneg (sub_nonneg.mpr h_ge)]
      · refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]
    have h_meas1 : AEMeasurable
        (fun t ↦ ∫⁻ s in Ioo t₀ a,
          ENNReal.ofReal ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) * ‖f s‖ₑ)
        (volume.restrict (Icc a b)) := by
      let μ₁ := volume.restrict (Icc a b)
      let μ₂ := volume.restrict (Ioo t₀ a)
      have hsub₂ : Ioo t₀ a ⊆ Icc t₀ t₁ :=
        Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hab.trans hb).le)
      have hf₂ : AEStronglyMeasurable f μ₂ := hf.aestronglyMeasurable.mono_set hsub₂
      have h1 : AEMeasurable
          (fun x : ℝ × ℝ ↦
            ENNReal.ofReal ((x.1 - x.2) ^ (1 / p - 1) - (b - x.2) ^ (1 / p - 1)))
          (μ₁.prod μ₂) :=
        ((((measurable_fst.sub measurable_snd).pow_const (1 / p - 1)).sub
          ((measurable_const.sub measurable_snd).pow_const (1 / p - 1))
          ).ennreal_ofReal).aemeasurable
      exact (h1.mul
        (hf₂.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
        ).lintegral_prod_right'
    have h_lint :
        (∫⁻ t in Icc a b, ‖rlFractionalIntegral (1 / p) t₀ f t - c‖ₑ) ≤
          ENNReal.ofReal ((3 * p + 1) * (b - a) / Real.Gamma (1 / p)) *
            eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
      calc (∫⁻ t in Icc a b, ‖rlFractionalIntegral (1 / p) t₀ f t - c‖ₑ)
          ≤ ∫⁻ t in Icc a b, ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ *
              ((∫⁻ s in Ioo t₀ a,
                ENNReal.ofReal ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) * ‖f s‖ₑ) +
              ∫⁻ s in Ioo a t, ENNReal.ofReal ((t - s) ^ (1 / p - 1)) * ‖f s‖ₑ) :=
            lintegral_mono_ae h_pt_enorm
        _ = ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ *
              ((∫⁻ t in Icc a b, ∫⁻ s in Ioo t₀ a,
                ENNReal.ofReal ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) * ‖f s‖ₑ) +
              ∫⁻ t in Icc a b, ∫⁻ s in Ioo a t,
                ENNReal.ofReal ((t - s) ^ (1 / p - 1)) * ‖f s‖ₑ) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' h_meas1]
        _ ≤ ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ *
              (ENNReal.ofReal ((2 * p + 1) * (b - a)) *
                eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) +
              ENNReal.ofReal (p * (b - a)) *
                eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁))) := by
            gcongr
            · exact lintegral_Icc_lintegral_Ioo_term1_le hp hab hb hf.aestronglyMeasurable
            · exact lintegral_Icc_lintegral_Ioo_term2_le hp ha hab hb hf.aestronglyMeasurable
        _ = ENNReal.ofReal ((3 * p + 1) * (b - a) / Real.Gamma (1 / p)) *
              eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
            rw [← add_mul, ← mul_assoc]; congr 1
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓ.le)]
            congr 1; ring
    have h_int_norm :
        (∫ t in Icc a b, ‖rlFractionalIntegral (1 / p) t₀ f t - c‖) ≤
          ((3 * p + 1) * (b - a) / Real.Gamma (1 / p)) *
            bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
      have hdiff_int : IntegrableOn (fun t ↦ rlFractionalIntegral (1 / p) t₀ f t - c)
          (Icc a b) volume := hJ_int_ab.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
      have h_eq_toReal :
          (∫ t in Icc a b, ‖rlFractionalIntegral (1 / p) t₀ f t - c‖) =
            (∫⁻ t in Icc a b, ‖rlFractionalIntegral (1 / p) t₀ f t - c‖ₑ).toReal := by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hdiff_int,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hpos : 0 ≤ (3 * p + 1) * (b - a) / Real.Gamma (1 / p) := by positivity
      rw [h_eq_toReal, bochnerLpNorm_def, ← ENNReal.toReal_ofReal hpos, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) h_lint
    calc intervalMeanOsc a b (rlFractionalIntegral (1 / p) t₀ f)
        ≤ 2 / (b - a) * ∫ t in Icc a b, ‖rlFractionalIntegral (1 / p) t₀ f t - c‖ := h_osc
      _ ≤ 2 / (b - a) * (((3 * p + 1) * (b - a) / Real.Gamma (1 / p)) *
            bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f) :=
          mul_le_mul_of_nonneg_left h_int_norm (by positivity)
      _ = bmoBoundConst p * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
          unfold bmoBoundConst; have hba_ne : b - a ≠ 0 := hba.ne'; field_simp
  · have hJ0 : rlFractionalIntegral (1 / p) t₀ f = 0 := by
      ext t
      rw [rlFractionalIntegral_apply, integral_of_not_completeSpace hX, smul_zero, Pi.zero_apply]
    have hosc0 : intervalMeanOsc a b (rlFractionalIntegral (1 / p) t₀ f) = 0 := by
      rw [hJ0, intervalMeanOsc_def, intervalAvg_def]; simp
    rw [hosc0]; exact h_rhs_nn

/-- **BMO Space Membership of $J_{t_0, \cdot}^{1/p} f$**
(`\cite[Theorem 31]{CarFe2}`, Remark 3 & Section 1 item (ii)(b2)). -/
theorem memBMOInterval_rlFractionalIntegral_critical
    {p t₀ t₁ : ℝ} (hp : 1 < p) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    MemBMOInterval t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hJ1 : MemBochnerLp 1 t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) :=
    memBochnerLp_one_rlFractionalIntegral (one_div_pos.mpr hp0) (hf.to_one hp.le)
  refine ⟨hJ1.memL1LocInterval le_rfl,
    bmoBoundConst p * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f, ?_⟩
  rintro _ ⟨a, b, ha, hab, hb, rfl⟩
  exact intervalMeanOsc_rlFractionalIntegral_critical_le hp ha hab hb hf

/-- **BMO Seminorm Bound for $J_{t_0, \cdot}^{1/p} f$** (`\cite[Theorem 31]{CarFe2}`, Remark 3). -/
theorem bmoIntervalSeminorm_rlFractionalIntegral_critical_le
    {p t₀ t₁ : ℝ} (hp : 1 < p) (ht : t₀ < t₁) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    bmoIntervalSeminorm t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) ≤
      bmoBoundConst p * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f :=
  bmoIntervalSeminorm_le_of_forall_le ht fun _ _ ha hab hb ↦
    intervalMeanOsc_rlFractionalIntegral_critical_le hp ha hab hb hf

/-- Combined constant for **Remark 3**:
$K_{\mathrm{BMOKR}}(p, t_0, t_1) := K_{\mathrm{BMO}}(p) + K_{\mathrm{KR}}(p, t_0, t_1) > 0$. -/
noncomputable def bmoKrBoundConst (p t₀ t₁ : ℝ) : ℝ := bmoBoundConst p + krBoundConst p t₀ t₁

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem bmoKrBoundConst_pos {p : ℝ} (hp : 1 < p) (t₀ t₁ : ℝ) : 0 < bmoKrBoundConst p t₀ t₁ :=
  add_pos (bmoBoundConst_pos hp) (krBoundConst_pos hp t₀ t₁)

/-- **Membership of $J_{t_0, \cdot}^{1/p} f$ in $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$**
(Remark 3, lines 429–439 & Section 1 item (ii)(b2)). -/
theorem memBMOKR_rlFractionalIntegral_critical
    {p γ t₀ t₁ : ℝ} (hp : 1 < p) (hγ : 1 / holderConjugate p ≤ γ) (ht : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    MemBMOKR γ t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) :=
  ⟨memBMOInterval_rlFractionalIntegral_critical hp hf,
    memKarapetyantsRubin_rlFractionalIntegral_critical hp hγ ht hf⟩

/-- **Explicit Norm Bound for $J_{t_0, \cdot}^{1/p} f$ in
$BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$** (Remark 3, lines 433–438). -/
theorem bmoKrNorm_rlFractionalIntegral_critical_le
    {p γ t₀ t₁ : ℝ} (hp : 1 < p) (hγ : 1 / holderConjugate p ≤ γ) (ht : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    bmoKrNorm γ t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) ≤
      bmoKrBoundConst p t₀ t₁ * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  rw [bmoKrNorm_def, bmoKrBoundConst, add_mul]
  exact add_le_add (bmoIntervalSeminorm_rlFractionalIntegral_critical_le hp ht hf)
    (krNorm_rlFractionalIntegral_critical_le hp hγ ht hf)

/-- **Remark 3 (`\cite[Theorem 31]{CarFe2}`, lines 429–439)**:
For $p > 1$, $t_0 < t_1$, and $\gamma \ge 1 / p'$, there exists $K > 0$ such that for every
$f \in L^p(t_0, t_1; X)$, $J_{t_0, \cdot}^{1/p} f \in BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$
and $\|J_{t_0, \cdot}^{1/p} f\|_\gamma \le K \|f\|_{L^p(t_0, t_1; X)}$. -/
theorem remark3_bmoKr_bounded
    {p γ t₀ t₁ : ℝ} (hp : 1 < p) (hγ : 1 / holderConjugate p ≤ γ) (ht : t₀ < t₁) :
    ∃ K > 0, ∀ f : ℝ → X, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f →
      MemBMOKR γ t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) ∧
        bmoKrNorm γ t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) ≤
          K * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f :=
  ⟨bmoKrBoundConst p t₀ t₁, bmoKrBoundConst_pos hp t₀ t₁, fun _ hf ↦
    ⟨memBMOKR_rlFractionalIntegral_critical hp hγ ht hf,
      bmoKrNorm_rlFractionalIntegral_critical_le hp hγ ht hf⟩⟩

end BMOBound

end Papers.arxiv_2410_00830

end
