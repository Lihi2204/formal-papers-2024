module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.IsentropicLaw
public import Papers.arxiv_2411_09086.IsentropicWave

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic Six-Point Wave Cycle in Isentropic Gas Dynamics

Global parametric wave-curve operators, vacuum-infinity shock asymptotics, exact construction of
the six-point state-space cycle behind a persistent backward shock, forward simple-wave
collinearity, the exact Riemann-coordinate difference identity, necessary and sufficient closure
criterion, and continuity of the return map from Section 9.3 of Manas Bhatnagar and Robin Young,
*Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`), formalized on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

## Main declarations

* `IsentropicPressureLaw.IsCycleAdmissible`, `isCycleAdmissible_gammaPressureLaw`.
* `IsentropicPressureLaw.invRiemannCoord`, `IsentropicPressureLaw.shockBehindPressure`,
  `IsentropicPressureLaw.shockAheadPressure`, `IsentropicPressureLaw.shockExcessBehindPressure`.
* `IsentropicPressureLaw.simpleWaveCurve`, `IsentropicPressureLaw.simpleWaveCurveTranspose`,
  `IsentropicPressureLaw.shockWaveCurve`, `IsentropicPressureLaw.shockWaveCurveTranspose`.
* `IsentropicPressureLaw.cyclePoint1`, `IsentropicPressureLaw.cyclePoint4`,
  `IsentropicPressureLaw.cycleForwardStrength`, `IsentropicPressureLaw.cyclePoint2`,
  `IsentropicPressureLaw.cyclePoint3`, `IsentropicPressureLaw.cyclePoint5`,
  `IsentropicPressureLaw.cycleZ5`.
* `IsentropicPressureLaw.cycle_collinear_on_forwardSimpleWave`,
  `IsentropicPressureLaw.cycleZ5_sub_eq`, `IsentropicPressureLaw.cycle_closure_existsUnique`,
  `IsentropicPressureLaw.cycle_closure_iff`, `IsentropicPressureLaw.continuousOn_cycleZ5`.

## Source correspondence

* Wave curve operators $W_\pm$, $W_\pm^\top$, $S_\pm$, $S_\pm^\top$: `\eqref{gdwvs}`.
* Six-point state-space cycle $(w_0, w_1, w_4, w_2, w_3, w_5)$: `\eqref{cycle}`.
* Closure criterion $z_5 < z_0$ and shock pair `\eqref{leq}`: first half of `\label{lem:cycle}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter
open scoped Topology

/-! ### Monotone Root-Finding and Implicit Continuity Helpers -/

private lemma existsUnique_Ioi_of_strictMonoOn {f : ℝ → ℝ} {a y : ℝ}
    (hcont : ContinuousOn f (Ici a)) (hmono : StrictMonoOn f (Ici a))
    (hfa : f a < y) (htop : Tendsto f atTop atTop) :
    ∃! x, a < x ∧ f x = y := by
  obtain ⟨B, hB₁, hB₂⟩ := ((eventually_ge_atTop (a + 1)).and
    (tendsto_atTop.mp htop (y + 1))).exists
  have hab : a < B := by linarith
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc hab.le
    (hcont.mono Icc_subset_Ici_self) ⟨hfa.le, by linarith⟩
  have hax : a < x := lt_of_le_of_ne hx_mem.1 fun h ↦ by subst h; linarith
  exact ⟨x, ⟨hax, hfx⟩, fun x' ⟨hax', hfx'⟩ ↦
    hmono.injOn hax'.le hax.le (hfx'.trans hfx.symm)⟩

private lemma existsUnique_Ioo_of_strictAntiOn {f : ℝ → ℝ} {b y : ℝ} (hb : 0 < b)
    (hcont : ContinuousOn f (Ioc 0 b)) (hanti : StrictAntiOn f (Ioc 0 b))
    (hfb : f b < y) (hzero : Tendsto f (𝓝[>] 0) atTop) :
    ∃! x, x ∈ Ioo 0 b ∧ f x = y := by
  obtain ⟨a, ha_mem, hfa⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsGT hb) (tendsto_atTop.mp hzero (y + 1)))
  have hfa' : y + 1 ≤ f a := hfa
  have hsub : Icc a b ⊆ Ioc 0 b := fun t ht ↦ ⟨ha_mem.1.trans_le ht.1, ht.2⟩
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc' ha_mem.2.le
    (hcont.mono hsub) ⟨hfb.le, by linarith⟩
  have hxb : x < b := lt_of_le_of_ne hx_mem.2 fun h ↦ by subst h; linarith
  exact ⟨x, ⟨⟨ha_mem.1.trans_le hx_mem.1, hxb⟩, hfx⟩, fun x' ⟨hx', hfx'⟩ ↦
    hanti.injOn ⟨hx'.1, hx'.2.le⟩ ⟨ha_mem.1.trans_le hx_mem.1, hxb.le⟩ (hfx'.trans hfx.symm)⟩

private lemma continuousAt_of_strictMono_Ioi {F : ℝ → ℝ → ℝ} {a y g : ℝ → ℝ} {x₀ : ℝ}
    {U : Set ℝ} (hU : U ∈ 𝓝 x₀)
    (hy : ∀ x ∈ U, a x < y x ∧ StrictMonoOn (F x) (Ici (a x)) ∧ F x (y x) = g x)
    (ha : ContinuousAt a x₀) (hg : ContinuousAt g x₀)
    (hF : ∀ t > a x₀, ContinuousAt (fun x ↦ F x t) x₀) :
    ContinuousAt y x₀ := by
  obtain ⟨hay₀, hmono₀, hfy₀⟩ := hy x₀ (mem_of_mem_nhds hU)
  rw [ContinuousAt, tendsto_order]; constructor
  · intro l hl
    let t₁ := max l ((a x₀ + y x₀) / 2)
    have hat₁ : a x₀ < t₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ht₁y : t₁ < y x₀ := max_lt hl (by linarith)
    have hFt₁ : F x₀ t₁ - g x₀ < 0 := sub_neg.mpr (hfy₀ ▸ hmono₀ hat₁.le hay₀.le ht₁y)
    filter_upwards [hU, ha.eventually (Iio_mem_nhds hat₁),
      ((hF t₁ hat₁).sub hg).eventually (Iio_mem_nhds hFt₁)] with x hxU hax hsub
    change F x t₁ - g x < 0 at hsub
    obtain ⟨hay, hmono, hfy⟩ := hy x hxU
    exact (le_max_left _ _).trans_lt
      ((hmono.lt_iff_lt hax.le hay.le).mp (by linarith [hfy]))
  · intro u hu
    have hau : a x₀ < u := hay₀.trans hu
    have hFu : 0 < F x₀ u - g x₀ := sub_pos.mpr (hfy₀ ▸ hmono₀ hay₀.le hau.le hu)
    filter_upwards [hU, ha.eventually (Iio_mem_nhds hau),
      ((hF u hau).sub hg).eventually (Ioi_mem_nhds hFu)] with x hxU hax hsub
    change 0 < F x u - g x at hsub
    obtain ⟨hay, hmono, hfy⟩ := hy x hxU
    exact (hmono.lt_iff_lt hay.le hax.le).mp (by linarith [hfy])

private lemma continuousAt_of_strictAnti_Ioo {F : ℝ → ℝ → ℝ} {b y g : ℝ → ℝ} {x₀ : ℝ}
    {U : Set ℝ} (hU : U ∈ 𝓝 x₀)
    (hy : ∀ x ∈ U, y x ∈ Ioo 0 (b x) ∧ StrictAntiOn (F x) (Ioc 0 (b x)) ∧ F x (y x) = g x)
    (hb : ContinuousAt b x₀) (hg : ContinuousAt g x₀)
    (hF : ∀ t ∈ Ioo 0 (b x₀), ContinuousAt (fun x ↦ F x t) x₀) :
    ContinuousAt y x₀ := by
  obtain ⟨hy₀, hanti₀, hfy₀⟩ := hy x₀ (mem_of_mem_nhds hU)
  rw [ContinuousAt, tendsto_order]; constructor
  · intro l hl
    let t₁ := max l (y x₀ / 2)
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos hy₀.1) (le_max_right _ _)
    have ht₁y : t₁ < y x₀ := max_lt hl (half_lt_self hy₀.1)
    have ht₁b : t₁ < b x₀ := ht₁y.trans hy₀.2
    have hFt₁ : 0 < F x₀ t₁ - g x₀ :=
      sub_pos.mpr (hfy₀ ▸ hanti₀ ⟨ht₁_pos, ht₁b.le⟩ ⟨hy₀.1, hy₀.2.le⟩ ht₁y)
    filter_upwards [hU, hb.eventually (Ioi_mem_nhds ht₁b),
      ((hF t₁ ⟨ht₁_pos, ht₁b⟩).sub hg).eventually (Ioi_mem_nhds hFt₁)] with x hxU hbx hsub
    change 0 < F x t₁ - g x at hsub
    obtain ⟨hyx, hanti, hfy⟩ := hy x hxU
    exact (le_max_left _ _).trans_lt
      ((hanti.lt_iff_gt ⟨hyx.1, hyx.2.le⟩ ⟨ht₁_pos, hbx.le⟩).mp (by linarith [hfy]))
  · intro u hu
    let t₂ := min u ((y x₀ + b x₀) / 2)
    have hyt₂ : y x₀ < t₂ := lt_min hu (by linarith [hy₀.2])
    have ht₂b : t₂ < b x₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith [hy₀.2])
    have ht₂_pos : 0 < t₂ := hy₀.1.trans hyt₂
    have hFt₂ : F x₀ t₂ - g x₀ < 0 :=
      sub_neg.mpr (hfy₀ ▸ hanti₀ ⟨hy₀.1, hy₀.2.le⟩ ⟨ht₂_pos, ht₂b.le⟩ hyt₂)
    filter_upwards [hU, hb.eventually (Ioi_mem_nhds ht₂b),
      ((hF t₂ ⟨ht₂_pos, ht₂b⟩).sub hg).eventually (Iio_mem_nhds hFt₂)] with x hxU hbx hsub
    change F x t₂ - g x < 0 at hsub
    obtain ⟨hyx, hanti, hfy⟩ := hy x hxU
    exact ((hanti.lt_iff_gt ⟨ht₂_pos, hbx.le⟩ ⟨hyx.1, hyx.2.le⟩).mp
      (by linarith [hfy])).trans_le (min_le_left _ _)

/-! ### Cycle-Admissible Barotropic Laws and Polytropic Instantiation -/

namespace IsentropicPressureLaw

variable (P : IsentropicPressureLaw)

/-- Asymptotic admissibility conditions on a barotropic pressure law $P$ ensuring global
bijectivity $z : (0, \infty) \to (0, \infty)$ normalized at vacuum ($z(0^+) = 0$), unbounded
specific volume at vacuum ($v(0^+) = +\infty$), and unbounded shock excess as behind pressure
diverges ($\lim_{p_b \to \infty} E(p_a, p_b) = +\infty$). -/
@[expose] def IsCycleAdmissible : Prop :=
  Tendsto P.riemannCoord (𝓝[>] 0) (𝓝 0) ∧
    Tendsto P.riemannCoord atTop atTop ∧
    Tendsto P.specVol (𝓝[>] 0) atTop ∧
    ∀ p_a > 0, Tendsto (fun p_b ↦ P.shockExcess p_a p_b) atTop atTop

theorem isCycleAdmissible_def :
    P.IsCycleAdmissible ↔
      Tendsto P.riemannCoord (𝓝[>] 0) (𝓝 0) ∧
        Tendsto P.riemannCoord atTop atTop ∧
        Tendsto P.specVol (𝓝[>] 0) atTop ∧
        ∀ p_a > 0, Tendsto (fun p_b ↦ P.shockExcess p_a p_b) atTop atTop :=
  Iff.rfl

end IsentropicPressureLaw

/-- Every polytropic $\gamma$-law gas with $\gamma > 1$ satisfies `IsCycleAdmissible`. -/
theorem isCycleAdmissible_gammaPressureLaw {γ : ℝ} (hγ : 1 < γ) :
    (gammaPressureLaw γ (zero_lt_one.trans hγ)).IsCycleAdmissible := by
  have hγ₀ : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : γ ≠ 1 := hγ.ne'
  let P := gammaPressureLaw γ hγ₀
  let α := (γ - 1) / (2 * γ)
  let C := 2 * Real.sqrt γ / (γ - 1)
  have hα : 0 < α := div_pos (sub_pos.mpr hγ) (by positivity)
  have hC : 0 < C := div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hγ₀)) (sub_pos.mpr hγ)
  have hz_eq : ∀ p, P.riemannCoord p = C * p ^ α := fun p ↦
    riemannCoord_gammaPressureLaw_of_ne_one hγ₀ hγ1 p
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : Tendsto (fun p : ℝ ↦ C * p ^ α) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα.ne'] using
        ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto).const_mul C
    exact (h0.mono_left nhdsWithin_le_nhds).congr fun p ↦ (hz_eq p).symm
  · exact (Tendsto.const_mul_atTop hC (tendsto_rpow_atTop hα)).congr fun p ↦ (hz_eq p).symm
  · have hinv0 : 0 < 1 / γ := div_pos zero_lt_one hγ₀
    have h0_pow : Tendsto (fun p : ℝ ↦ p ^ (1 / γ)) (𝓝 0) (𝓝 0) := by
      have ht := (Real.continuousAt_rpow_const 0 (1 / γ) (Or.inr hinv0.le)).tendsto
      rwa [Real.zero_rpow hinv0.ne'] at ht
    have hp0 : Tendsto (fun p : ℝ ↦ p ^ (1 / γ)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h0_pow.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun p hp ↦ Real.rpow_pos_of_pos hp _⟩
    refine (tendsto_inv_nhdsGT_zero.comp hp0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    simp only [Function.comp_apply, specVol_gammaPressureLaw,
      show -1 / γ = -(1 / γ) by ring, Real.rpow_neg hp.le]
  · intro p_a hp_a
    have hva : 0 < P.specVol p_a := P.specVol_pos p_a hp_a
    have hv_top : Tendsto P.specVol atTop (𝓝 0) := by
      refine (tendsto_rpow_neg_atTop (div_pos zero_lt_one hγ₀)).congr fun p ↦ ?_
      simp only [P, specVol_gammaPressureLaw]; congr 1; ring
    let K := Real.sqrt (P.specVol p_a / 4)
    have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
    have hβ : 0 < 1 / 2 - α := by
      have : α < 1 / 2 := by
        dsimp [α]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
      linarith
    have hgrow : Tendsto (fun p : ℝ ↦ p ^ α * (K * p ^ (1 / 2 - α) - C) + P.riemannCoord p_a)
        atTop atTop :=
      ((tendsto_rpow_atTop hα).atTop_mul_atTop₀
        ((Tendsto.const_mul_atTop hK (tendsto_rpow_atTop hβ)).atTop_add
          tendsto_const_nhds)).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ hgrow
    filter_upwards [eventually_ge_atTop (max (2 * p_a) 1),
      hv_top.eventually (Iio_mem_nhds (half_pos hva))] with p hp hv_lt
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hp)
    have hp2 : 2 * p_a ≤ p := (le_max_left _ _).trans hp
    have hprod : P.specVol p_a / 4 * p ≤ (p - p_a) * (P.specVol p_a - P.specVol p) := by nlinarith
    have hphi : K * p ^ (1 / 2 : ℝ) ≤ P.shockVelJump p_a p := by
      rw [IsentropicPressureLaw.shockVelJump_def, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hprod
    have hpow : K * p ^ (1 / 2 : ℝ) - C * p ^ α = p ^ α * (K * p ^ (1 / 2 - α) - C) := by
      have : p ^ (1 / 2 : ℝ) = p ^ α * p ^ (1 / 2 - α) := by
        rw [← Real.rpow_add hp_pos]; congr 1; ring
      rw [this]; ring
    rw [IsentropicPressureLaw.shockExcess_def, hz_eq p]
    linarith [hphi, hpow]

namespace IsentropicPressureLaw

variable (P : IsentropicPressureLaw)

/-! ### Inverse Riemann Coordinate and Shock Curve Solvers -/

/-- Strict positivity $z(p) > 0$ for every $p > 0$ under `IsCycleAdmissible`. -/
theorem riemannCoord_pos (hP : P.IsCycleAdmissible) {p : ℝ} (hp : 0 < p) :
    0 < P.riemannCoord p := by
  by_contra! hle
  have hz_half : P.riemannCoord (p / 2) < 0 :=
    (P.strictMonoOn_riemannCoord (half_pos hp) hp (half_lt_self hp)).trans_le hle
  obtain ⟨q, hq_mem, hzq⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsGT (half_pos hp)) (hP.1.eventually (Ioi_mem_nhds hz_half)))
  exact (P.strictMonoOn_riemannCoord hq_mem.1 (half_pos hp) hq_mem.2).not_gt hzq

private lemma existsUnique_invRiemannCoord (hP : P.IsCycleAdmissible) {z : ℝ} (hz : 0 < z) :
    ∃! p, 0 < p ∧ P.riemannCoord p = z := by
  obtain ⟨a, ha_pos, hza⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem self_mem_nhdsWithin (hP.1.eventually (Iio_mem_nhds hz)))
  obtain ⟨b, hb_ge, hzb⟩ := ((eventually_ge_atTop (a + 1)).and
    (tendsto_atTop.mp hP.2.1 (z + 1))).exists
  have hab : a < b := by linarith
  obtain ⟨p, hp_mem, hfp⟩ := intermediate_value_Icc hab.le
    (P.continuousOn_riemannCoord.mono fun q hq ↦ ha_pos.trans_le hq.1) ⟨hza.le, by linarith⟩
  have hp_pos : 0 < p := ha_pos.trans_le hp_mem.1
  exact ⟨p, ⟨hp_pos, hfp⟩, fun p' ⟨hp'_pos, hfp'⟩ ↦
    P.strictMonoOn_riemannCoord.injOn hp'_pos hp_pos (hfp'.trans hfp.symm)⟩

/-- Inverse Riemann coordinate $z^{-1} : (0, \infty) \to (0, \infty)$ under `IsCycleAdmissible`
(totalized to $0$ outside $(0, \infty)$). -/
noncomputable def invRiemannCoord (z : ℝ) : ℝ := by
  classical
  exact if h : P.IsCycleAdmissible ∧ 0 < z then
    (P.existsUnique_invRiemannCoord h.1 h.2).choose else 0

theorem invRiemannCoord_pos (hP : P.IsCycleAdmissible) {z : ℝ} (hz : 0 < z) :
    0 < P.invRiemannCoord z := by
  classical
  have h : P.IsCycleAdmissible ∧ 0 < z := ⟨hP, hz⟩
  simp only [invRiemannCoord, h]
  exact (P.existsUnique_invRiemannCoord hP hz).choose_spec.1.1

@[simp] theorem riemannCoord_invRiemannCoord (hP : P.IsCycleAdmissible) {z : ℝ} (hz : 0 < z) :
    P.riemannCoord (P.invRiemannCoord z) = z := by
  classical
  have h : P.IsCycleAdmissible ∧ 0 < z := ⟨hP, hz⟩
  simp only [invRiemannCoord, h]
  exact (P.existsUnique_invRiemannCoord hP hz).choose_spec.1.2

@[simp] theorem invRiemannCoord_riemannCoord (hP : P.IsCycleAdmissible) {p : ℝ} (hp : 0 < p) :
    P.invRiemannCoord (P.riemannCoord p) = p :=
  P.strictMonoOn_riemannCoord.injOn
    (P.invRiemannCoord_pos hP (P.riemannCoord_pos hP hp)) hp
    (P.riemannCoord_invRiemannCoord hP (P.riemannCoord_pos hP hp))

theorem strictMonoOn_invRiemannCoord (hP : P.IsCycleAdmissible) :
    StrictMonoOn P.invRiemannCoord (Ioi 0) := fun z₁ hz₁ z₂ hz₂ hz ↦
  (P.strictMonoOn_riemannCoord.lt_iff_lt
    (P.invRiemannCoord_pos hP hz₁) (P.invRiemannCoord_pos hP hz₂)).mp
    (by rwa [P.riemannCoord_invRiemannCoord hP hz₁, P.riemannCoord_invRiemannCoord hP hz₂])

theorem continuousOn_invRiemannCoord (hP : P.IsCycleAdmissible) :
    ContinuousOn P.invRiemannCoord (Ioi 0) := by
  intro z₀ (hz₀ : 0 < z₀)
  let p₀ := P.invRiemannCoord (z₀ / 2) / 2
  have hp₀ : 0 < p₀ := half_pos (P.invRiemannCoord_pos hP (half_pos hz₀))
  refine (continuousAt_of_strictMono_Ioi (F := fun _ p ↦ P.riemannCoord p) (a := fun _ ↦ p₀)
    (y := P.invRiemannCoord) (g := id) (Ioi_mem_nhds (half_lt_self hz₀)) (fun z hz ↦ ?_)
    continuousAt_const continuousAt_id (fun _ _ ↦ continuousAt_const)).continuousWithinAt
  have hz_pos : 0 < z := (half_pos hz₀).trans hz
  exact ⟨(half_lt_self (P.invRiemannCoord_pos hP (half_pos hz₀))).trans
    (P.strictMonoOn_invRiemannCoord hP (half_pos hz₀) hz_pos hz),
    P.strictMonoOn_riemannCoord.mono fun _ hp ↦ hp₀.trans_le hp,
    P.riemannCoord_invRiemannCoord hP hz_pos⟩

/-- Vacuum limit $z^{-1}(z) \to 0^+$ as $z \to 0^+$ under `IsCycleAdmissible`. -/
theorem tendsto_invRiemannCoord_nhdsGT_zero (hP : P.IsCycleAdmissible) :
    Tendsto P.invRiemannCoord (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_nhdsWithin_of_forall fun z hz ↦ P.invRiemannCoord_pos hP hz⟩
  rw [tendsto_order]; constructor
  · intro l hl
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    exact hl.trans (P.invRiemannCoord_pos hP hz)
  · intro u hu
    filter_upwards [Ioo_mem_nhdsGT (P.riemannCoord_pos hP hu)] with z hz
    have := P.strictMonoOn_invRiemannCoord hP hz.1 (P.riemannCoord_pos hP hu) hz.2
    rwa [P.invRiemannCoord_riemannCoord hP hu] at this

private lemma continuousOn_shockVelJump_right {p_a : ℝ} (hpa : 0 < p_a) :
    ContinuousOn (P.shockVelJump p_a) (Ici p_a) :=
  ((continuousOn_id.sub continuousOn_const).mul
    (continuousOn_const.sub (P.contDiffOn_specVol.continuousOn.mono
      fun _ hp ↦ hpa.trans_le hp))).sqrt

private lemma continuousOn_shockVelJump_left {p_b : ℝ} :
    ContinuousOn (fun p ↦ P.shockVelJump p p_b) (Ioc 0 p_b) :=
  ((continuousOn_const.sub continuousOn_id).mul
    ((P.contDiffOn_specVol.continuousOn.mono Ioc_subset_Ioi_self).sub continuousOn_const)).sqrt

/-- Unbounded growth of `shockStrengthMag p_a` as $p_b \to +\infty$ under `IsCycleAdmissible`. -/
theorem tendsto_shockStrengthMag_right_atTop (hP : P.IsCycleAdmissible) {p_a : ℝ} (hpa : 0 < p_a) :
    Tendsto (P.shockStrengthMag p_a) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2⁻¹) (hP.2.2.2 p_a hpa))
  filter_upwards [eventually_ge_atTop p_a] with p_b hpb
  have hz : P.riemannCoord p_a ≤ P.riemannCoord p_b :=
    P.strictMonoOn_riemannCoord.monotoneOn hpa (hpa.trans_le hpb) hpb
  rw [shockStrengthMag_def, shockExcess_def]; linarith

/-- Vacuum divergence $\lim_{p_a \to 0^+} \Phi(p_a, p_b) = +\infty$ under `IsCycleAdmissible`. -/
theorem tendsto_shockVelJump_left_nhdsGT_zero (hP : P.IsCycleAdmissible) {p_b : ℝ} (hpb : 0 < p_b) :
    Tendsto (fun p_a ↦ P.shockVelJump p_a p_b) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun p_a ↦ Real.sqrt (p_b / 2 * (P.specVol p_a - P.specVol p_b)))
      (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    have hgt : Tendsto (fun p_a ↦ p_b / 2 * (P.specVol p_a - P.specVol p_b)) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (half_pos hpb) (hP.2.2.1.atTop_add tendsto_const_nhds)
    filter_upwards [tendsto_atTop.mp hgt (max B 0 ^ 2)] with p_a hpa
    exact (le_max_left B 0).trans
      ((Real.le_sqrt (le_max_right B 0) ((sq_nonneg _).trans hpa)).mpr hpa)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ h1
  filter_upwards [Ioo_mem_nhdsGT (half_pos hpb)] with p_a hpa
  have hdv : 0 ≤ P.specVol p_a - P.specVol p_b :=
    sub_nonneg.mpr (P.strictAntiOn_specVol hpa.1 hpb (hpa.2.trans (half_lt_self hpb))).le
  rw [shockVelJump_def]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith [hpa.2]) hdv)

/-- Vacuum divergence $\lim_{p_a \to 0^+} \mathrm{shockStrengthMag}(p_a, p_b) = +\infty$. -/
theorem tendsto_shockStrengthMag_left_nhdsGT_zero (hP : P.IsCycleAdmissible) {p_b : ℝ}
    (hpb : 0 < p_b) : Tendsto (fun p_a ↦ P.shockStrengthMag p_a p_b) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2⁻¹)
      (P.tendsto_shockVelJump_left_nhdsGT_zero hP hpb))
  filter_upwards [Ioo_mem_nhdsGT hpb] with p_a hpa
  have hz : P.riemannCoord p_a ≤ P.riemannCoord p_b :=
    (P.strictMonoOn_riemannCoord hpa.1 hpb hpa.2).le
  rw [shockStrengthMag_def]; linarith

/-- Vacuum divergence $\lim_{p_a \to 0^+} E(p_a, p_b) = +\infty$ under `IsCycleAdmissible`. -/
theorem tendsto_shockExcess_left_nhdsGT_zero (hP : P.IsCycleAdmissible) {p_b : ℝ}
    (hpb : 0 < p_b) : Tendsto (fun p_a ↦ P.shockExcess p_a p_b) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    ((P.tendsto_shockVelJump_left_nhdsGT_zero hP hpb).atTop_add
      (tendsto_const_nhds (x := -P.riemannCoord p_b)))
  filter_upwards [self_mem_nhdsWithin] with p_a (hpa : 0 < p_a)
  rw [shockExcess_def]; linarith [P.riemannCoord_pos hP hpa]

private lemma tendsto_shockVelJump_sub_left_nhdsGT_zero (hP : P.IsCycleAdmissible)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (h12 : p₁ < p₂) :
    Tendsto (fun p_L ↦ P.shockVelJump p_L p₂ - P.shockVelJump p_L p₁) (𝓝[>] 0) atTop := by
  have hp₂ : 0 < p₂ := hp₁.trans h12
  let K : ℝ := (p₂ - p₁) / (4 * Real.sqrt p₂)
  have hK : 0 < K := div_pos (sub_pos.mpr h12) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hp₂))
  have hsqrt : Tendsto (fun p_L ↦ K * Real.sqrt (P.specVol p_L)) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [tendsto_atTop.mp hP.2.2.1 ((max (B / K) 0) ^ 2)] with p_L hL
    have h1 : max (B / K) 0 ≤ Real.sqrt (P.specVol p_L) :=
      (Real.le_sqrt (le_max_right _ _) ((sq_nonneg _).trans hL)).mpr hL
    calc B = K * (B / K) := (mul_div_cancel₀ B hK.ne').symm
      _ ≤ K * Real.sqrt (P.specVol p_L) :=
        mul_le_mul_of_nonneg_left ((le_max_left _ _).trans h1) hK.le
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hsqrt
  let V₀ : ℝ := 2 * p₂ * P.specVol p₂ / (p₂ - p₁)
  filter_upwards [Ioo_mem_nhdsGT hp₁, tendsto_atTop.mp hP.2.2.1 V₀] with p_L hL hVL
  have hL1 : p_L < p₁ := hL.2
  have hL2 : p_L < p₂ := hL1.trans h12
  have hvL : 0 < P.specVol p_L := P.specVol_pos p_L hL.1
  have hv1 : 0 < P.specVol p₁ := P.specVol_pos p₁ hp₁
  have hv2 : 0 < P.specVol p₂ := P.specVol_pos p₂ hp₂
  have hdv1 : 0 < P.specVol p_L - P.specVol p₁ := sub_pos.mpr (P.strictAntiOn_specVol hL.1 hp₁ hL1)
  have hdv2 : 0 < P.specVol p_L - P.specVol p₂ := sub_pos.mpr (P.strictAntiOn_specVol hL.1 hp₂ hL2)
  have hφ1 : 0 < P.shockVelJump p_L p₁ := P.shockVelJump_pos hL.1 hL1
  have hφ2 : 0 < P.shockVelJump p_L p₂ := P.shockVelJump_pos hL.1 hL2
  have hsum_pos : 0 < P.shockVelJump p_L p₂ + P.shockVelJump p_L p₁ := add_pos hφ2 hφ1
  have hsq1 : P.shockVelJump p_L p₁ ^ 2 = (p₁ - p_L) * (P.specVol p_L - P.specVol p₁) :=
    Real.sq_sqrt (mul_pos (sub_pos.mpr hL1) hdv1).le
  have hsq2 : P.shockVelJump p_L p₂ ^ 2 = (p₂ - p_L) * (P.specVol p_L - P.specVol p₂) :=
    Real.sq_sqrt (mul_pos (sub_pos.mpr hL2) hdv2).le
  have hnum : (p₂ - p₁) / 2 * P.specVol p_L ≤
      P.shockVelJump p_L p₂ ^ 2 - P.shockVelJump p_L p₁ ^ 2 := by
    have hV' : 2 * p₂ * P.specVol p₂ ≤ (p₂ - p₁) * P.specVol p_L := by
      linarith [(div_le_iff₀ (sub_pos.mpr h12)).mp hVL]
    have hpos_term : 0 < (p₁ - p_L) * P.specVol p₁ := mul_pos (sub_pos.mpr hL1) hv1
    nlinarith [hsq1, hsq2, hL.1, hv2]
  have hden1 : P.shockVelJump p_L p₁ ≤ Real.sqrt p₂ * Real.sqrt (P.specVol p_L) := by
    rw [shockVelJump_def, ← Real.sqrt_mul hp₂.le]
    exact Real.sqrt_le_sqrt (by nlinarith [hL.1, h12, hv1])
  have hden2 : P.shockVelJump p_L p₂ ≤ Real.sqrt p₂ * Real.sqrt (P.specVol p_L) := by
    rw [shockVelJump_def, ← Real.sqrt_mul hp₂.le]
    exact Real.sqrt_le_sqrt (by nlinarith [hL.1, hv2])
  have hden : P.shockVelJump p_L p₂ + P.shockVelJump p_L p₁ ≤
      2 * Real.sqrt p₂ * Real.sqrt (P.specVol p_L) := by linarith
  have hdiff_eq : P.shockVelJump p_L p₂ - P.shockVelJump p_L p₁ =
      (P.shockVelJump p_L p₂ ^ 2 - P.shockVelJump p_L p₁ ^ 2) /
        (P.shockVelJump p_L p₂ + P.shockVelJump p_L p₁) := by
    rw [eq_div_iff hsum_pos.ne']; ring
  rw [hdiff_eq, le_div_iff₀ hsum_pos]
  calc K * Real.sqrt (P.specVol p_L) * (P.shockVelJump p_L p₂ + P.shockVelJump p_L p₁)
      ≤ K * Real.sqrt (P.specVol p_L) * (2 * Real.sqrt p₂ * Real.sqrt (P.specVol p_L)) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
    _ = (p₂ - p₁) / 2 * P.specVol p_L := by
        dsimp [K]; have hsp2 := (Real.sqrt_pos.mpr hp₂).ne'
        have : Real.sqrt (P.specVol p_L) * Real.sqrt (P.specVol p_L) = P.specVol p_L :=
          Real.mul_self_sqrt hvL.le
        field_simp; nlinarith
    _ ≤ P.shockVelJump p_L p₂ ^ 2 - P.shockVelJump p_L p₁ ^ 2 := hnum

private lemma existsUnique_shockBehindPressure (hP : P.IsCycleAdmissible) {p_a s : ℝ}
    (hpa : 0 < p_a) (hs : 0 < s) : ∃! p_b, p_a < p_b ∧ P.shockStrengthMag p_a p_b = s :=
  existsUnique_Ioi_of_strictMonoOn
    (continuousOn_const.mul ((P.continuousOn_shockVelJump_right hpa).add
      ((P.continuousOn_riemannCoord.mono fun _ hp ↦ hpa.trans_le hp).sub continuousOn_const)))
    (P.strictMonoOn_shockStrengthMag_right hpa) (by simpa using hs)
    (P.tendsto_shockStrengthMag_right_atTop hP hpa)

/-- Unique behind pressure $p_b > p_a$ solving `P.shockStrengthMag p_a p_b = s` for $p_a, s > 0$
under `IsCycleAdmissible` (totalized to $0$ outside the domain). -/
noncomputable def shockBehindPressure (p_a s : ℝ) : ℝ := by
  classical
  exact if h : P.IsCycleAdmissible ∧ 0 < p_a ∧ 0 < s then
    (P.existsUnique_shockBehindPressure h.1 h.2.1 h.2.2).choose else 0

theorem shockBehindPressure_gt (hP : P.IsCycleAdmissible) {p_a s : ℝ}
    (hpa : 0 < p_a) (hs : 0 < s) : p_a < P.shockBehindPressure p_a s := by
  classical
  have h : P.IsCycleAdmissible ∧ 0 < p_a ∧ 0 < s := ⟨hP, hpa, hs⟩
  simp only [shockBehindPressure, h]
  exact (P.existsUnique_shockBehindPressure hP hpa hs).choose_spec.1.1

theorem shockBehindPressure_pos (hP : P.IsCycleAdmissible) {p_a s : ℝ}
    (hpa : 0 < p_a) (hs : 0 < s) : 0 < P.shockBehindPressure p_a s :=
  hpa.trans (P.shockBehindPressure_gt hP hpa hs)

@[simp] theorem shockStrengthMag_shockBehindPressure (hP : P.IsCycleAdmissible) {p_a s : ℝ}
    (hpa : 0 < p_a) (hs : 0 < s) : P.shockStrengthMag p_a (P.shockBehindPressure p_a s) = s := by
  classical
  have h : P.IsCycleAdmissible ∧ 0 < p_a ∧ 0 < s := ⟨hP, hpa, hs⟩
  simp only [shockBehindPressure, h]
  exact (P.existsUnique_shockBehindPressure hP hpa hs).choose_spec.1.2

theorem shockBehindPressure_eq_of_eq (hP : P.IsCycleAdmissible) {p_a p_b s : ℝ}
    (hpa : 0 < p_a) (hs : 0 < s) (hlt : p_a < p_b) (heq : P.shockStrengthMag p_a p_b = s) :
    P.shockBehindPressure p_a s = p_b :=
  (P.strictMonoOn_shockStrengthMag_right hpa).injOn
    (P.shockBehindPressure_gt hP hpa hs).le hlt.le
    ((P.shockStrengthMag_shockBehindPressure hP hpa hs).trans heq.symm)

private lemma existsUnique_shockAheadPressure (hP : P.IsCycleAdmissible) {p_b s : ℝ}
    (hpb : 0 < p_b) (hs : 0 < s) : ∃! p_a, p_a ∈ Ioo 0 p_b ∧ P.shockStrengthMag p_a p_b = s :=
  existsUnique_Ioo_of_strictAntiOn hpb
    (continuousOn_const.mul (P.continuousOn_shockVelJump_left.add
      (continuousOn_const.sub (P.continuousOn_riemannCoord.mono Ioc_subset_Ioi_self))))
    P.strictAntiOn_shockStrengthMag_left (by simpa using hs)
    (P.tendsto_shockStrengthMag_left_nhdsGT_zero hP hpb)

/-- Unique ahead pressure $p_a \in (0, p_b)$ solving `P.shockStrengthMag p_a p_b = s` for
$p_b, s > 0$ under `IsCycleAdmissible` (totalized to $0$ outside the domain). -/
noncomputable def shockAheadPressure (p_b s : ℝ) : ℝ := by
  classical
  exact if h : P.IsCycleAdmissible ∧ 0 < p_b ∧ 0 < s then
    (P.existsUnique_shockAheadPressure h.1 h.2.1 h.2.2).choose else 0

theorem shockAheadPressure_mem (hP : P.IsCycleAdmissible) {p_b s : ℝ}
    (hpb : 0 < p_b) (hs : 0 < s) : P.shockAheadPressure p_b s ∈ Ioo 0 p_b := by
  classical
  have h : P.IsCycleAdmissible ∧ 0 < p_b ∧ 0 < s := ⟨hP, hpb, hs⟩
  simp only [shockAheadPressure, h]
  exact (P.existsUnique_shockAheadPressure hP hpb hs).choose_spec.1.1

theorem shockAheadPressure_pos (hP : P.IsCycleAdmissible) {p_b s : ℝ}
    (hpb : 0 < p_b) (hs : 0 < s) : 0 < P.shockAheadPressure p_b s :=
  (P.shockAheadPressure_mem hP hpb hs).1

theorem shockAheadPressure_lt (hP : P.IsCycleAdmissible) {p_b s : ℝ}
    (hpb : 0 < p_b) (hs : 0 < s) : P.shockAheadPressure p_b s < p_b :=
  (P.shockAheadPressure_mem hP hpb hs).2

@[simp] theorem shockStrengthMag_shockAheadPressure (hP : P.IsCycleAdmissible) {p_b s : ℝ}
    (hpb : 0 < p_b) (hs : 0 < s) : P.shockStrengthMag (P.shockAheadPressure p_b s) p_b = s := by
  classical
  have h : P.IsCycleAdmissible ∧ 0 < p_b ∧ 0 < s := ⟨hP, hpb, hs⟩
  simp only [shockAheadPressure, h]
  exact (P.existsUnique_shockAheadPressure hP hpb hs).choose_spec.1.2

theorem shockAheadPressure_eq_of_eq (hP : P.IsCycleAdmissible) {p_a p_b s : ℝ}
    (hpb : 0 < p_b) (hs : 0 < s) (hmem : p_a ∈ Ioo 0 p_b) (heq : P.shockStrengthMag p_a p_b = s) :
    P.shockAheadPressure p_b s = p_a :=
  P.strictAntiOn_shockStrengthMag_left.injOn
    ⟨(P.shockAheadPressure_pos hP hpb hs), (P.shockAheadPressure_lt hP hpb hs).le⟩
    ⟨hmem.1, hmem.2.le⟩ ((P.shockStrengthMag_shockAheadPressure hP hpb hs).trans heq.symm)

private lemma existsUnique_shockExcessBehindPressure (hP : P.IsCycleAdmissible) {p_a e : ℝ}
    (hpa : 0 < p_a) (he : 0 < e) : ∃! p_b, p_a < p_b ∧ P.shockExcess p_a p_b = e :=
  existsUnique_Ioi_of_strictMonoOn
    ((P.continuousOn_shockVelJump_right hpa).sub
      ((P.continuousOn_riemannCoord.mono fun _ hp ↦ hpa.trans_le hp).sub continuousOn_const))
    (P.strictMonoOn_shockExcess_right hpa) (by simpa using he) (hP.2.2.2 p_a hpa)

/-- Unique behind pressure $p_b > p_a$ solving `P.shockExcess p_a p_b = e` for $p_a, e > 0$ under
`IsCycleAdmissible` (totalized to $0$ outside the domain). -/
noncomputable def shockExcessBehindPressure (p_a e : ℝ) : ℝ := by
  classical
  exact if h : P.IsCycleAdmissible ∧ 0 < p_a ∧ 0 < e then
    (P.existsUnique_shockExcessBehindPressure h.1 h.2.1 h.2.2).choose else 0

theorem shockExcessBehindPressure_gt (hP : P.IsCycleAdmissible) {p_a e : ℝ}
    (hpa : 0 < p_a) (he : 0 < e) : p_a < P.shockExcessBehindPressure p_a e := by
  classical
  have h : P.IsCycleAdmissible ∧ 0 < p_a ∧ 0 < e := ⟨hP, hpa, he⟩
  simp only [shockExcessBehindPressure, h]
  exact (P.existsUnique_shockExcessBehindPressure hP hpa he).choose_spec.1.1

theorem shockExcessBehindPressure_pos (hP : P.IsCycleAdmissible) {p_a e : ℝ}
    (hpa : 0 < p_a) (he : 0 < e) : 0 < P.shockExcessBehindPressure p_a e :=
  hpa.trans (P.shockExcessBehindPressure_gt hP hpa he)

@[simp] theorem shockExcess_shockExcessBehindPressure (hP : P.IsCycleAdmissible) {p_a e : ℝ}
    (hpa : 0 < p_a) (he : 0 < e) :
    P.shockExcess p_a (P.shockExcessBehindPressure p_a e) = e := by
  classical
  have h : P.IsCycleAdmissible ∧ 0 < p_a ∧ 0 < e := ⟨hP, hpa, he⟩
  simp only [shockExcessBehindPressure, h]
  exact (P.existsUnique_shockExcessBehindPressure hP hpa he).choose_spec.1.2

theorem shockExcessBehindPressure_eq_of_eq (hP : P.IsCycleAdmissible) {p_a p_b e : ℝ}
    (hpa : 0 < p_a) (he : 0 < e) (hlt : p_a < p_b) (heq : P.shockExcess p_a p_b = e) :
    P.shockExcessBehindPressure p_a e = p_b :=
  (P.strictMonoOn_shockExcess_right hpa).injOn
    (P.shockExcessBehindPressure_gt hP hpa he).le hlt.le
    ((P.shockExcess_shockExcessBehindPressure hP hpa he).trans heq.symm)

/-! ### Parametric Wave-Curve Operators -/

/-- Simple-wave curve $W_\pm(w_a, \zeta)$ returning the behind state $w_b$ from ahead state $w_a$
and signed strength $\zeta$ (valid for $0 < w_a 0$ and $\zeta < z(w_a 0)$). -/
noncomputable def simpleWaveCurve (k : Fin 2) (w_a : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  pairVec (P.invRiemannCoord (P.riemannCoord (w_a 0) - ζ))
    (w_a 1 + if k = 0 then ζ else -ζ)

theorem simpleWaveCurve_def (k : Fin 2) (w_a : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.simpleWaveCurve k w_a ζ =
      pairVec (P.invRiemannCoord (P.riemannCoord (w_a 0) - ζ))
        (w_a 1 + if k = 0 then ζ else -ζ) := by
  rfl

@[simp] theorem simpleWaveCurve_zero (k : Fin 2) (w_a : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.simpleWaveCurve k w_a ζ 0 = P.invRiemannCoord (P.riemannCoord (w_a 0) - ζ) := by
  rw [simpleWaveCurve_def, pairVec_zero]

@[simp] theorem simpleWaveCurve_one (k : Fin 2) (w_a : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.simpleWaveCurve k w_a ζ 1 = w_a 1 + if k = 0 then ζ else -ζ := by
  rw [simpleWaveCurve_def, pairVec_one]

/-- Transpose simple-wave curve $W_\pm^\top(w_b, \zeta)$ recovering the ahead state $w_a$ from
behind state $w_b$ and signed strength $\zeta$
(valid for $0 < w_b 0$ and $0 < z(w_b 0) + \zeta$). -/
noncomputable def simpleWaveCurveTranspose (k : Fin 2) (w_b : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  pairVec (P.invRiemannCoord (P.riemannCoord (w_b 0) + ζ))
    (w_b 1 + if k = 0 then -ζ else ζ)

theorem simpleWaveCurveTranspose_def (k : Fin 2) (w_b : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.simpleWaveCurveTranspose k w_b ζ =
      pairVec (P.invRiemannCoord (P.riemannCoord (w_b 0) + ζ))
        (w_b 1 + if k = 0 then -ζ else ζ) := by
  rfl

@[simp] theorem simpleWaveCurveTranspose_zero (k : Fin 2) (w_b : EuclideanSpace ℝ (Fin 2))
    (ζ : ℝ) :
    P.simpleWaveCurveTranspose k w_b ζ 0 = P.invRiemannCoord (P.riemannCoord (w_b 0) + ζ) := by
  rw [simpleWaveCurveTranspose_def, pairVec_zero]

@[simp] theorem simpleWaveCurveTranspose_one (k : Fin 2) (w_b : EuclideanSpace ℝ (Fin 2))
    (ζ : ℝ) :
    P.simpleWaveCurveTranspose k w_b ζ 1 = w_b 1 + if k = 0 then -ζ else ζ := by
  rw [simpleWaveCurveTranspose_def, pairVec_one]

/-- Lax shock curve $S_\pm(w_a, \zeta)$ returning the behind state $w_b$ from ahead state $w_a$
and negative shock strength $\zeta < 0$. -/
noncomputable def shockWaveCurve (k : Fin 2) (w_a : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let p_b := P.shockBehindPressure (w_a 0) (-ζ)
  pairVec p_b (w_a 1 + if k = 0 then -P.shockVelJump (w_a 0) p_b else P.shockVelJump (w_a 0) p_b)

theorem shockWaveCurve_def (k : Fin 2) (w_a : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.shockWaveCurve k w_a ζ =
      pairVec (P.shockBehindPressure (w_a 0) (-ζ))
        (w_a 1 + if k = 0 then -P.shockVelJump (w_a 0) (P.shockBehindPressure (w_a 0) (-ζ))
          else P.shockVelJump (w_a 0) (P.shockBehindPressure (w_a 0) (-ζ))) := by
  rfl

@[simp] theorem shockWaveCurve_zero (k : Fin 2) (w_a : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.shockWaveCurve k w_a ζ 0 = P.shockBehindPressure (w_a 0) (-ζ) := by
  rw [shockWaveCurve_def, pairVec_zero]

@[simp] theorem shockWaveCurve_one (k : Fin 2) (w_a : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.shockWaveCurve k w_a ζ 1 = w_a 1 +
      if k = 0 then -P.shockVelJump (w_a 0) (P.shockBehindPressure (w_a 0) (-ζ))
      else P.shockVelJump (w_a 0) (P.shockBehindPressure (w_a 0) (-ζ)) := by
  rw [shockWaveCurve_def, pairVec_one]

/-- Transpose Lax shock curve $S_\pm^\top(w_b, \zeta)$ recovering the ahead state $w_a$ from
behind state $w_b$ and negative shock strength $\zeta < 0$. -/
noncomputable def shockWaveCurveTranspose (k : Fin 2) (w_b : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let p_a := P.shockAheadPressure (w_b 0) (-ζ)
  pairVec p_a (w_b 1 + if k = 0 then P.shockVelJump p_a (w_b 0) else -P.shockVelJump p_a (w_b 0))

theorem shockWaveCurveTranspose_def (k : Fin 2) (w_b : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.shockWaveCurveTranspose k w_b ζ =
      pairVec (P.shockAheadPressure (w_b 0) (-ζ))
        (w_b 1 + if k = 0 then P.shockVelJump (P.shockAheadPressure (w_b 0) (-ζ)) (w_b 0)
          else -P.shockVelJump (P.shockAheadPressure (w_b 0) (-ζ)) (w_b 0)) := by
  rfl

@[simp] theorem shockWaveCurveTranspose_zero (k : Fin 2) (w_b : EuclideanSpace ℝ (Fin 2))
    (ζ : ℝ) : P.shockWaveCurveTranspose k w_b ζ 0 = P.shockAheadPressure (w_b 0) (-ζ) := by
  rw [shockWaveCurveTranspose_def, pairVec_zero]

@[simp] theorem shockWaveCurveTranspose_one (k : Fin 2) (w_b : EuclideanSpace ℝ (Fin 2))
    (ζ : ℝ) : P.shockWaveCurveTranspose k w_b ζ 1 = w_b 1 +
      if k = 0 then P.shockVelJump (P.shockAheadPressure (w_b 0) (-ζ)) (w_b 0)
      else -P.shockVelJump (P.shockAheadPressure (w_b 0) (-ζ)) (w_b 0) := by
  rw [shockWaveCurveTranspose_def, pairVec_one]

theorem isSimpleWave_simpleWaveCurve (hP : P.IsCycleAdmissible) (k : Fin 2)
    {w_a : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ} (hw : 0 < w_a 0) (hζ : ζ < P.riemannCoord (w_a 0)) :
    (k = 0 → P.IsSimpleWave 0 w_a (P.simpleWaveCurve 0 w_a ζ) ∧
      P.waveStrength 0 w_a (P.simpleWaveCurve 0 w_a ζ) = ζ) ∧
    (k = 1 → P.IsSimpleWave 1 (P.simpleWaveCurve 1 w_a ζ) w_a ∧
      P.waveStrength 1 (P.simpleWaveCurve 1 w_a ζ) w_a = ζ) := by
  have hz : 0 < P.riemannCoord (w_a 0) - ζ := sub_pos.mpr hζ
  have hpb : 0 < P.invRiemannCoord (P.riemannCoord (w_a 0) - ζ) := P.invRiemannCoord_pos hP hz
  have hzb : P.riemannCoord (P.invRiemannCoord (P.riemannCoord (w_a 0) - ζ)) =
      P.riemannCoord (w_a 0) - ζ := P.riemannCoord_invRiemannCoord hP hz
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hs : P.IsSimpleWave 0 w_a (P.simpleWaveCurve 0 w_a ζ) :=
      ⟨hw, hpb, by simp [hzb]⟩
    exact ⟨hs, by rw [P.waveStrength_of_isSimpleWave hs]; simp [hzb]⟩
  · have hs : P.IsSimpleWave 1 (P.simpleWaveCurve 1 w_a ζ) w_a :=
      ⟨hpb, hw, by simp [hzb]⟩
    exact ⟨hs, by rw [P.waveStrength_of_isSimpleWave hs]; simp [hzb]⟩

theorem simpleWaveCurveTranspose_simpleWaveCurve (hP : P.IsCycleAdmissible) (k : Fin 2)
    {w_a : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ} (hw : 0 < w_a 0) (hζ : ζ < P.riemannCoord (w_a 0)) :
    P.simpleWaveCurveTranspose k (P.simpleWaveCurve k w_a ζ) ζ = w_a := by
  have hz : 0 < P.riemannCoord (w_a 0) - ζ := sub_pos.mpr hζ
  ext i; fin_cases i
  · simp [P.riemannCoord_invRiemannCoord hP hz, P.invRiemannCoord_riemannCoord hP hw]
  · fin_cases k <;> simp

theorem simpleWaveCurve_simpleWaveCurveTranspose (hP : P.IsCycleAdmissible) (k : Fin 2)
    {w_b : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ} (hw : 0 < w_b 0)
    (hζ : 0 < P.riemannCoord (w_b 0) + ζ) :
    P.simpleWaveCurve k (P.simpleWaveCurveTranspose k w_b ζ) ζ = w_b := by
  ext i; fin_cases i
  · simp [P.riemannCoord_invRiemannCoord hP hζ, P.invRiemannCoord_riemannCoord hP hw]
  · fin_cases k <;> simp

theorem isShockWave_shockWaveCurve (hP : P.IsCycleAdmissible) (k : Fin 2)
    {w_a : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ} (hw : 0 < w_a 0) (hζ : ζ < 0) :
    (k = 0 → P.IsShockWave 0 w_a (P.shockWaveCurve 0 w_a ζ) ∧
      P.waveStrength 0 w_a (P.shockWaveCurve 0 w_a ζ) = ζ) ∧
    (k = 1 → P.IsShockWave 1 (P.shockWaveCurve 1 w_a ζ) w_a ∧
      P.waveStrength 1 (P.shockWaveCurve 1 w_a ζ) w_a = ζ) := by
  have hs : 0 < -ζ := neg_pos.mpr hζ
  have hgt : w_a 0 < P.shockBehindPressure (w_a 0) (-ζ) := P.shockBehindPressure_gt hP hw hs
  have hpb : 0 < P.shockBehindPressure (w_a 0) (-ζ) := hw.trans hgt
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hsh : P.IsShockWave 0 w_a (P.shockWaveCurve 0 w_a ζ) := ⟨hw, hpb, hgt, by simp⟩
    exact ⟨hsh, by rw [P.waveStrength_of_isShockWave hsh]; simp [hP, hw, hs]⟩
  · have hsh : P.IsShockWave 1 (P.shockWaveCurve 1 w_a ζ) w_a := ⟨hpb, hw, hgt, by simp⟩
    exact ⟨hsh, by rw [P.waveStrength_of_isShockWave hsh]; simp [hP, hw, hs]⟩

theorem isShockWave_shockWaveCurveTranspose (hP : P.IsCycleAdmissible) (k : Fin 2)
    {w_b : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ} (hw : 0 < w_b 0) (hζ : ζ < 0) :
    (k = 0 → P.IsShockWave 0 (P.shockWaveCurveTranspose 0 w_b ζ) w_b ∧
      P.waveStrength 0 (P.shockWaveCurveTranspose 0 w_b ζ) w_b = ζ) ∧
    (k = 1 → P.IsShockWave 1 w_b (P.shockWaveCurveTranspose 1 w_b ζ) ∧
      P.waveStrength 1 w_b (P.shockWaveCurveTranspose 1 w_b ζ) = ζ) := by
  have hs : 0 < -ζ := neg_pos.mpr hζ
  have hpa : 0 < P.shockAheadPressure (w_b 0) (-ζ) := P.shockAheadPressure_pos hP hw hs
  have hlt : P.shockAheadPressure (w_b 0) (-ζ) < w_b 0 := P.shockAheadPressure_lt hP hw hs
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hsh : P.IsShockWave 0 (P.shockWaveCurveTranspose 0 w_b ζ) w_b := ⟨hpa, hw, hlt, by simp⟩
    exact ⟨hsh, by rw [P.waveStrength_of_isShockWave hsh]; simp [hP, hw, hs]⟩
  · have hsh : P.IsShockWave 1 w_b (P.shockWaveCurveTranspose 1 w_b ζ) := ⟨hw, hpa, hlt, by simp⟩
    exact ⟨hsh, by rw [P.waveStrength_of_isShockWave hsh]; simp [hP, hw, hs]⟩

theorem shockWaveCurveTranspose_shockWaveCurve (hP : P.IsCycleAdmissible) (k : Fin 2)
    {w_a : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ} (hw : 0 < w_a 0) (hζ : ζ < 0) :
    P.shockWaveCurveTranspose k (P.shockWaveCurve k w_a ζ) ζ = w_a := by
  have hs : 0 < -ζ := neg_pos.mpr hζ
  have hgt : w_a 0 < P.shockBehindPressure (w_a 0) (-ζ) := P.shockBehindPressure_gt hP hw hs
  have hpa_eq : P.shockAheadPressure (P.shockBehindPressure (w_a 0) (-ζ)) (-ζ) = w_a 0 :=
    P.shockAheadPressure_eq_of_eq hP (hw.trans hgt) hs ⟨hw, hgt⟩
      (P.shockStrengthMag_shockBehindPressure hP hw hs)
  ext i; fin_cases i
  · simp [hpa_eq]
  · fin_cases k <;> simp [hpa_eq]

theorem shockWaveCurve_shockWaveCurveTranspose (hP : P.IsCycleAdmissible) (k : Fin 2)
    {w_b : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ} (hw : 0 < w_b 0) (hζ : ζ < 0) :
    P.shockWaveCurve k (P.shockWaveCurveTranspose k w_b ζ) ζ = w_b := by
  have hs : 0 < -ζ := neg_pos.mpr hζ
  have hmem := P.shockAheadPressure_mem hP hw hs
  have hpb_eq : P.shockBehindPressure (P.shockAheadPressure (w_b 0) (-ζ)) (-ζ) = w_b 0 :=
    P.shockBehindPressure_eq_of_eq hP hmem.1 hs hmem.2
      (P.shockStrengthMag_shockAheadPressure hP hw hs)
  ext i; fin_cases i
  · simp [hpb_eq]
  · fin_cases k <;> simp [hpb_eq]

/-! ### Exact Six-Point State-Space Cycle -/

/-- First cycle point $w_1 := W_-(w_0, \zeta)$. -/
noncomputable def cyclePoint1 (w₀ : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  P.simpleWaveCurve 0 w₀ ζ

/-- Fourth cycle point $w_4 := S_-(w_1, -\zeta)$. -/
noncomputable def cyclePoint4 (w₀ : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  P.shockWaveCurve 0 (P.cyclePoint1 w₀ ζ) (-ζ)

/-- Unique forward shock strength $\beta > 0$ such that $w_2 = S_+(w_4, -\beta)$ lies on the
forward simple-wave curve through $w_1$. -/
noncomputable def cycleForwardStrength (w₀ : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) : ℝ :=
  P.shockStrengthMag (P.cyclePoint4 w₀ ζ 0)
    (P.shockExcessBehindPressure (P.cyclePoint4 w₀ ζ 0) (2 * ζ))

/-- Second cycle point $w_2 := S_+(w_4, -\beta)$. -/
noncomputable def cyclePoint2 (w₀ : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  P.shockWaveCurve 1 (P.cyclePoint4 w₀ ζ) (-P.cycleForwardStrength w₀ ζ)

/-- Third cycle point $w_3 := W_-^\top(w_2, \zeta)$. -/
noncomputable def cyclePoint3 (w₀ : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  P.simpleWaveCurveTranspose 0 (P.cyclePoint2 w₀ ζ) ζ

/-- Fifth cycle point $w_5 := S_-^\top(w_3, -\zeta)$. -/
noncomputable def cyclePoint5 (w₀ : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  P.shockWaveCurveTranspose 0 (P.cyclePoint3 w₀ ζ) (-ζ)

/-- Return Riemann coordinate $z_5(z_0, \zeta)$ of the six-point cycle starting from reference
Riemann coordinate $z_0 > 0$ and strength $\zeta \in (0, z_0)$. -/
noncomputable def cycleZ5 (z₀ ζ : ℝ) : ℝ :=
  P.riemannCoord (P.cyclePoint5 (pairVec (P.invRiemannCoord z₀) 0) ζ 0)

theorem cyclePoint1_def (w₀ : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.cyclePoint1 w₀ ζ = P.simpleWaveCurve 0 w₀ ζ := by
  rfl

theorem cyclePoint4_def (w₀ : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.cyclePoint4 w₀ ζ = P.shockWaveCurve 0 (P.cyclePoint1 w₀ ζ) (-ζ) := by
  rfl

theorem cycleForwardStrength_def (w₀ : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.cycleForwardStrength w₀ ζ = P.shockStrengthMag (P.cyclePoint4 w₀ ζ 0)
      (P.shockExcessBehindPressure (P.cyclePoint4 w₀ ζ 0) (2 * ζ)) := by
  rfl

theorem cyclePoint2_def (w₀ : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.cyclePoint2 w₀ ζ = P.shockWaveCurve 1 (P.cyclePoint4 w₀ ζ) (-P.cycleForwardStrength w₀ ζ) :=
  by rfl

theorem cyclePoint3_def (w₀ : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.cyclePoint3 w₀ ζ = P.simpleWaveCurveTranspose 0 (P.cyclePoint2 w₀ ζ) ζ := by
  rfl

theorem cyclePoint5_def (w₀ : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    P.cyclePoint5 w₀ ζ = P.shockWaveCurveTranspose 0 (P.cyclePoint3 w₀ ζ) (-ζ) := by
  rfl

theorem cycleZ5_def (z₀ ζ : ℝ) :
    P.cycleZ5 z₀ ζ = P.riemannCoord (P.cyclePoint5 (pairVec (P.invRiemannCoord z₀) 0) ζ 0) := by
  rfl

theorem cyclePoint1_pos (hP : P.IsCycleAdmissible) {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ}
    (hζz : ζ < P.riemannCoord (w₀ 0)) : 0 < P.cyclePoint1 w₀ ζ 0 :=
  P.invRiemannCoord_pos hP (sub_pos.mpr hζz)

theorem cyclePoint4_pos (hP : P.IsCycleAdmissible) {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ}
    (hζ : 0 < ζ) (hζz : ζ < P.riemannCoord (w₀ 0)) : 0 < P.cyclePoint4 w₀ ζ 0 := by
  rw [cyclePoint4_def, shockWaveCurve_zero, neg_neg]
  exact P.shockBehindPressure_pos hP (P.cyclePoint1_pos hP hζz) hζ

theorem cycleForwardStrength_pos (hP : P.IsCycleAdmissible) {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ}
    (hζ : 0 < ζ) (hζz : ζ < P.riemannCoord (w₀ 0)) : 0 < P.cycleForwardStrength w₀ ζ := by
  have hp4 := P.cyclePoint4_pos hP hζ hζz
  exact P.shockStrengthMag_pos hp4 (P.shockExcessBehindPressure_gt hP hp4 (by linarith))

theorem cyclePoint2_zero (hP : P.IsCycleAdmissible) {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ}
    (hζ : 0 < ζ) (hζz : ζ < P.riemannCoord (w₀ 0)) :
    P.cyclePoint2 w₀ ζ 0 = P.shockExcessBehindPressure (P.cyclePoint4 w₀ ζ 0) (2 * ζ) := by
  have hp4 := P.cyclePoint4_pos hP hζ hζz
  have hβ := P.cycleForwardStrength_pos hP hζ hζz
  rw [cyclePoint2_def, shockWaveCurve_zero, neg_neg]
  exact P.shockBehindPressure_eq_of_eq hP hp4 hβ
    (P.shockExcessBehindPressure_gt hP hp4 (by linarith)) rfl

theorem cyclePoint2_pos (hP : P.IsCycleAdmissible) {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ}
    (hζ : 0 < ζ) (hζz : ζ < P.riemannCoord (w₀ 0)) : 0 < P.cyclePoint2 w₀ ζ 0 := by
  rw [P.cyclePoint2_zero hP hζ hζz]
  exact P.shockExcessBehindPressure_pos hP (P.cyclePoint4_pos hP hζ hζz) (by linarith)

theorem cyclePoint3_pos (hP : P.IsCycleAdmissible) {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ}
    (hζ : 0 < ζ) (hζz : ζ < P.riemannCoord (w₀ 0)) : 0 < P.cyclePoint3 w₀ ζ 0 := by
  rw [cyclePoint3_def, simpleWaveCurveTranspose_zero]
  exact P.invRiemannCoord_pos hP (add_pos (P.riemannCoord_pos hP (P.cyclePoint2_pos hP hζ hζz)) hζ)

theorem cyclePoint5_pos (hP : P.IsCycleAdmissible) {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ}
    (hζ : 0 < ζ) (hζz : ζ < P.riemannCoord (w₀ 0)) : 0 < P.cyclePoint5 w₀ ζ 0 := by
  rw [cyclePoint5_def, shockWaveCurveTranspose_zero, neg_neg]
  exact P.shockAheadPressure_pos hP (P.cyclePoint3_pos hP hζ hζz) hζ

/-- Pressure independence of velocity translation: `cyclePoint5 w₀ ζ 0` depends only on `w₀ 0`. -/
theorem riemannCoord_cyclePoint5_eq_cycleZ5 (hP : P.IsCycleAdmissible)
    {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ} (hw : 0 < w₀ 0) :
    P.riemannCoord (P.cyclePoint5 w₀ ζ 0) = P.cycleZ5 (P.riemannCoord (w₀ 0)) ζ := by
  have hp : P.invRiemannCoord (P.riemannCoord (w₀ 0)) = w₀ 0 := P.invRiemannCoord_riemannCoord hP hw
  let w₀' := pairVec (P.invRiemannCoord (P.riemannCoord (w₀ 0))) 0
  have h1 : P.cyclePoint1 w₀ ζ 0 = P.cyclePoint1 w₀' ζ 0 := by
    simp [cyclePoint1_def, w₀', hp]
  have h4 : P.cyclePoint4 w₀ ζ 0 = P.cyclePoint4 w₀' ζ 0 := by
    simp [cyclePoint4_def, h1]
  have hβ : P.cycleForwardStrength w₀ ζ = P.cycleForwardStrength w₀' ζ := by
    simp [cycleForwardStrength_def, h4]
  have h2 : P.cyclePoint2 w₀ ζ 0 = P.cyclePoint2 w₀' ζ 0 := by
    simp [cyclePoint2_def, h4, hβ]
  have h3 : P.cyclePoint3 w₀ ζ 0 = P.cyclePoint3 w₀' ζ 0 := by
    simp [cyclePoint3_def, h2]
  have h5 : P.cyclePoint5 w₀ ζ 0 = P.cyclePoint5 w₀' ζ 0 := by
    simp [cyclePoint5_def, h3]
  rw [cycleZ5_def, h5]

/-- Exact forward simple-wave collinearity: $w_1$, $w_2$, and $w_5$ share the same forward
Riemann invariant $u - z(p)$, so all three pairs form forward simple waves. -/
theorem cycle_collinear_on_forwardSimpleWave (hP : P.IsCycleAdmissible)
    {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ} (_hw : 0 < w₀ 0) (hζ : 0 < ζ)
    (hζz : ζ < P.riemannCoord (w₀ 0)) :
    let w₁ := P.cyclePoint1 w₀ ζ
    let w₂ := P.cyclePoint2 w₀ ζ
    let w₅ := P.cyclePoint5 w₀ ζ
    P.IsSimpleWave 1 w₁ w₂ ∧ P.IsSimpleWave 1 w₁ w₅ ∧ P.IsSimpleWave 1 w₅ w₂ := by
  intro w₁ w₂ w₅
  have hp1 := P.cyclePoint1_pos hP hζz
  have hp4 := P.cyclePoint4_pos hP hζ hζz
  have hp2 := P.cyclePoint2_pos hP hζ hζz
  have hp3 := P.cyclePoint3_pos hP hζ hζz
  have hp5 := P.cyclePoint5_pos hP hζ hζz
  have h4_eq : P.shockStrengthMag (w₁ 0) (P.cyclePoint4 w₀ ζ 0) = ζ := by
    rw [cyclePoint4_def, shockWaveCurve_zero, neg_neg]
    exact P.shockStrengthMag_shockBehindPressure hP hp1 hζ
  have h2_ex : P.shockExcess (P.cyclePoint4 w₀ ζ 0) (w₂ 0) = 2 * ζ := by
    dsimp only [w₂]; rw [P.cyclePoint2_zero hP hζ hζz]
    exact P.shockExcess_shockExcessBehindPressure hP hp4 (by linarith)
  have h3_z : P.riemannCoord (P.cyclePoint3 w₀ ζ 0) = P.riemannCoord (w₂ 0) + ζ := by
    rw [cyclePoint3_def, simpleWaveCurveTranspose_zero]
    exact P.riemannCoord_invRiemannCoord hP (add_pos (P.riemannCoord_pos hP hp2) hζ)
  have h5_eq : P.shockStrengthMag (w₅ 0) (P.cyclePoint3 w₀ ζ 0) = ζ := by
    dsimp only [w₅]; rw [cyclePoint5_def, shockWaveCurveTranspose_zero, neg_neg]
    exact P.shockStrengthMag_shockAheadPressure hP hp3 hζ
  have hu4 : P.cyclePoint4 w₀ ζ 1 = w₁ 1 - P.shockVelJump (w₁ 0) (P.cyclePoint4 w₀ ζ 0) := by
    rw [cyclePoint4_def, shockWaveCurve_one]; simp [sub_eq_add_neg]; rfl
  have hu2 : w₂ 1 = P.cyclePoint4 w₀ ζ 1 + P.shockVelJump (P.cyclePoint4 w₀ ζ 0) (w₂ 0) := by
    dsimp only [w₂]; rw [cyclePoint2_def, shockWaveCurve_one]; simp
  have hu3 : P.cyclePoint3 w₀ ζ 1 = w₂ 1 - ζ := by
    dsimp only [w₂]; rw [cyclePoint3_def, simpleWaveCurveTranspose_one]
    simp only [↓reduceIte]; ring
  have hu5 : w₅ 1 = P.cyclePoint3 w₀ ζ 1 + P.shockVelJump (w₅ 0) (P.cyclePoint3 w₀ ζ 0) := by
    dsimp only [w₅]; rw [cyclePoint5_def, shockWaveCurveTranspose_one]; simp
  rw [shockStrengthMag_def] at h4_eq h5_eq
  rw [shockExcess_def] at h2_ex
  have hinv12 : P.riemannInv 1 w₂ = P.riemannInv 1 w₁ := by
    rw [riemannInv_one, riemannInv_one]; linarith
  have hinv52 : P.riemannInv 1 w₅ = P.riemannInv 1 w₂ := by
    rw [riemannInv_one, riemannInv_one]; linarith
  exact ⟨(P.isSimpleWave_iff_riemannInv_eq 1 w₁ w₂).mpr ⟨hp1, hp2, hinv12⟩,
    (P.isSimpleWave_iff_riemannInv_eq 1 w₁ w₅).mpr ⟨hp1, hp5, hinv52.trans hinv12⟩,
    (P.isSimpleWave_iff_riemannInv_eq 1 w₅ w₂).mpr ⟨hp5, hp2, hinv52.symm⟩⟩

/-- Exact Riemann-coordinate decomposition along the six-point cycle:
$z_5 - z_0 = (z_5 - z_2) - \zeta + \beta - (z_0 - z_4)$ together with the exact positive shock
excess identities $z_0 - z_4 = E(p_1, p_4) / 2 > 0$, $z_5 - z_2 = E(p_5, p_3) / 2 > 0$,
$\beta = \zeta + z_2 - z_4 = z_3 - z_4$, and $u_5 - u_0 = 2\zeta + z_5 - z_0$. -/
theorem cycleZ5_sub_eq (hP : P.IsCycleAdmissible) {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ}
    (hw : 0 < w₀ 0) (hζ : 0 < ζ) (hζz : ζ < P.riemannCoord (w₀ 0)) :
    let w₁ := P.cyclePoint1 w₀ ζ
    let w₄ := P.cyclePoint4 w₀ ζ
    let w₂ := P.cyclePoint2 w₀ ζ
    let w₃ := P.cyclePoint3 w₀ ζ
    let w₅ := P.cyclePoint5 w₀ ζ
    let β := P.cycleForwardStrength w₀ ζ
    P.riemannCoord (w₅ 0) - P.riemannCoord (w₀ 0) =
        (P.riemannCoord (w₅ 0) - P.riemannCoord (w₂ 0)) + (-ζ) + β -
          (P.riemannCoord (w₀ 0) - P.riemannCoord (w₄ 0)) ∧
      P.riemannCoord (w₀ 0) - P.riemannCoord (w₄ 0) = P.shockExcess (w₁ 0) (w₄ 0) / 2 ∧
      0 < P.riemannCoord (w₀ 0) - P.riemannCoord (w₄ 0) ∧
      P.riemannCoord (w₅ 0) - P.riemannCoord (w₂ 0) = P.shockExcess (w₅ 0) (w₃ 0) / 2 ∧
      0 < P.riemannCoord (w₅ 0) - P.riemannCoord (w₂ 0) ∧
      β = ζ + (P.riemannCoord (w₂ 0) - P.riemannCoord (w₄ 0)) ∧
      w₅ 1 - w₀ 1 = 2 * ζ + (P.riemannCoord (w₅ 0) - P.riemannCoord (w₀ 0)) := by
  intro w₁ w₄ w₂ w₃ w₅ β
  have hp1 := P.cyclePoint1_pos hP hζz
  have hp4 := P.cyclePoint4_pos hP hζ hζz
  have hp2 := P.cyclePoint2_pos hP hζ hζz
  have hp3 := P.cyclePoint3_pos hP hζ hζz
  have hp5 := P.cyclePoint5_pos hP hζ hζz
  have h14 : w₁ 0 < w₄ 0 := by
    dsimp only [w₄]; rw [cyclePoint4_def, shockWaveCurve_zero, neg_neg]
    exact P.shockBehindPressure_gt hP hp1 hζ
  have h53 : w₅ 0 < w₃ 0 := by
    dsimp only [w₅]; rw [cyclePoint5_def, shockWaveCurveTranspose_zero, neg_neg]
    exact P.shockAheadPressure_lt hP hp3 hζ
  have hz1 : P.riemannCoord (w₁ 0) = P.riemannCoord (w₀ 0) - ζ := by
    dsimp only [w₁]; rw [cyclePoint1_def, simpleWaveCurve_zero]
    exact P.riemannCoord_invRiemannCoord hP (sub_pos.mpr hζz)
  have hz3 : P.riemannCoord (w₃ 0) = P.riemannCoord (w₂ 0) + ζ := by
    dsimp only [w₃]; rw [cyclePoint3_def, simpleWaveCurveTranspose_zero]
    exact P.riemannCoord_invRiemannCoord hP (add_pos (P.riemannCoord_pos hP hp2) hζ)
  have h4_mag : P.shockStrengthMag (w₁ 0) (w₄ 0) = ζ := by
    dsimp only [w₄]; rw [cyclePoint4_def, shockWaveCurve_zero, neg_neg]
    exact P.shockStrengthMag_shockBehindPressure hP hp1 hζ
  have h5_mag : P.shockStrengthMag (w₅ 0) (w₃ 0) = ζ := by
    dsimp only [w₅]; rw [cyclePoint5_def, shockWaveCurveTranspose_zero, neg_neg]
    exact P.shockStrengthMag_shockAheadPressure hP hp3 hζ
  have h2_ex : P.shockExcess (w₄ 0) (w₂ 0) = 2 * ζ := by
    dsimp only [w₂]; rw [P.cyclePoint2_zero hP hζ hζz]
    exact P.shockExcess_shockExcessBehindPressure hP hp4 (by linarith)
  have hβ_eq : β = P.shockStrengthMag (w₄ 0) (w₂ 0) := by
    dsimp only [β, w₂]; rw [P.cyclePoint2_zero hP hζ hζz, cycleForwardStrength_def]
  have hcol := (P.cycle_collinear_on_forwardSimpleWave hP hw hζ hζz).2.1
  have hinv := ((P.isSimpleWave_iff_riemannInv_eq 1 w₁ w₅).mp hcol).2.2
  rw [riemannInv_one, riemannInv_one] at hinv
  have hu1 : w₁ 1 = w₀ 1 + ζ := by dsimp only [w₁]; rw [cyclePoint1_def, simpleWaveCurve_one]; simp
  rw [shockStrengthMag_def] at h4_mag h5_mag hβ_eq
  rw [shockExcess_def] at h2_ex
  have he14 : 0 < P.shockExcess (w₁ 0) (w₄ 0) := P.shockExcess_pos hp1 h14
  have he53 : 0 < P.shockExcess (w₅ 0) (w₃ 0) := P.shockExcess_pos hp5 h53
  have hz04 : P.riemannCoord (w₀ 0) - P.riemannCoord (w₄ 0) = P.shockExcess (w₁ 0) (w₄ 0) / 2 := by
    rw [shockExcess_def]; linarith
  have hz52 : P.riemannCoord (w₅ 0) - P.riemannCoord (w₂ 0) = P.shockExcess (w₅ 0) (w₃ 0) / 2 := by
    rw [shockExcess_def]; linarith
  have hβ_form : β = ζ + (P.riemannCoord (w₂ 0) - P.riemannCoord (w₄ 0)) := by linarith
  refine ⟨by linarith, hz04, by linarith, hz52, by linarith, hβ_form, by linarith⟩

/-- Unique closure of the six-point cycle behind a persistent backward shock: when $z_5 < z_0$,
there exists a unique ahead state $w_L$ (with $w_L 0 > 0$) and unique strength ratio $\alpha > 0$
such that $w_5 = S_-(w_L, -\alpha \zeta)$ and $w_0 = S_-(w_L, -(1 + \alpha)\zeta)$. -/
theorem cycle_closure_existsUnique (hP : P.IsCycleAdmissible) {w₀ : EuclideanSpace ℝ (Fin 2)}
    {ζ : ℝ} (hw : 0 < w₀ 0) (hζ : 0 < ζ) (hζz : ζ < P.riemannCoord (w₀ 0))
    (hlt : P.riemannCoord (P.cyclePoint5 w₀ ζ 0) < P.riemannCoord (w₀ 0)) :
    ∃! pair : EuclideanSpace ℝ (Fin 2) × ℝ,
      0 < pair.1 0 ∧ 0 < pair.2 ∧
      P.IsShockWave 0 pair.1 (P.cyclePoint5 w₀ ζ) ∧
      P.waveStrength 0 pair.1 (P.cyclePoint5 w₀ ζ) = -pair.2 * ζ ∧
      P.IsShockWave 0 pair.1 w₀ ∧
      P.waveStrength 0 pair.1 w₀ = -(1 + pair.2) * ζ := by
  let w₃ := P.cyclePoint3 w₀ ζ
  let w₅ := P.cyclePoint5 w₀ ζ
  have hp3 := P.cyclePoint3_pos hP hζ hζz
  have hp5 := P.cyclePoint5_pos hP hζ hζz
  have hp50 : w₅ 0 < w₀ 0 := (P.strictMonoOn_riemannCoord.lt_iff_lt hp5 hw).mp hlt
  have hsub := P.cycleZ5_sub_eq hP hw hζ hζz
  have hu50 : w₅ 1 - w₀ 1 = 2 * ζ + (P.riemannCoord (w₅ 0) - P.riemannCoord (w₀ 0)) :=
    hsub.2.2.2.2.2.2
  have hz03 : P.riemannCoord (w₀ 0) < P.riemannCoord (w₃ 0) := by
    have hz3 : P.riemannCoord (w₃ 0) = P.riemannCoord (P.cyclePoint2 w₀ ζ 0) + ζ := by
      dsimp only [w₃]; rw [cyclePoint3_def, simpleWaveCurveTranspose_zero]
      exact P.riemannCoord_invRiemannCoord hP
        (add_pos (P.riemannCoord_pos hP (P.cyclePoint2_pos hP hζ hζz)) hζ)
    have hp42 : P.cyclePoint4 w₀ ζ 0 < P.cyclePoint2 w₀ ζ 0 := by
      rw [P.cyclePoint2_zero hP hζ hζz]
      exact P.shockExcessBehindPressure_gt hP (P.cyclePoint4_pos hP hζ hζz) (by linarith)
    have hp14 : P.cyclePoint1 w₀ ζ 0 < P.cyclePoint4 w₀ ζ 0 := by
      rw [cyclePoint4_def, shockWaveCurve_zero, neg_neg]
      exact P.shockBehindPressure_gt hP (P.cyclePoint1_pos hP hζz) hζ
    have hz1 : P.riemannCoord (P.cyclePoint1 w₀ ζ 0) = P.riemannCoord (w₀ 0) - ζ := by
      rw [cyclePoint1_def, simpleWaveCurve_zero]
      exact P.riemannCoord_invRiemannCoord hP (sub_pos.mpr hζz)
    have hz12 : P.riemannCoord (P.cyclePoint1 w₀ ζ 0) < P.riemannCoord (P.cyclePoint2 w₀ ζ 0) :=
      P.strictMonoOn_riemannCoord (P.cyclePoint1_pos hP hζz) (P.cyclePoint2_pos hP hζ hζz)
        (hp14.trans hp42)
    linarith
  have hp03 : w₀ 0 < w₃ 0 := (P.strictMonoOn_riemannCoord.lt_iff_lt hw hp3).mp hz03
  have h5_mag : P.shockStrengthMag (w₅ 0) (w₃ 0) = ζ := by
    dsimp only [w₅]; rw [cyclePoint5_def, shockWaveCurveTranspose_zero, neg_neg]
    exact P.shockStrengthMag_shockAheadPressure hP hp3 hζ
  let g : ℝ → ℝ := fun p_L ↦ P.shockVelJump p_L (w₀ 0) - P.shockVelJump p_L (w₅ 0)
  have hg_cont : ContinuousOn g (Ioc 0 (w₅ 0)) :=
    (P.continuousOn_shockVelJump_left.mono (Ioc_subset_Ioc_right hp50.le)).sub
      P.continuousOn_shockVelJump_left
  have hg_anti : StrictAntiOn g (Ioc 0 (w₅ 0)) := fun a₁ ha₁ a₂ ha₂ h12 ↦ by
    by_cases h2 : a₂ = w₅ 0
    · subst h2
      have hadd := P.shockVelJump_add_lt ha₁.1 h12 hp50
      dsimp only [g]; rw [P.shockVelJump_self]; linarith
    · have hsubm := P.shockVelJump_submodular ha₁.1 h12 (lt_of_le_of_ne ha₂.2 h2) hp50
      dsimp only [g]; linarith
  have hgp5 : g (w₅ 0) < w₅ 1 - w₀ 1 := by
    dsimp only [g]; rw [P.shockVelJump_self, sub_zero]
    have hphi_lt : P.shockVelJump (w₅ 0) (w₀ 0) < P.shockVelJump (w₅ 0) (w₃ 0) := by
      have hadd := P.shockVelJump_add_lt hp5 hp50 hp03
      linarith [P.shockVelJump_pos hw hp03]
    rw [shockStrengthMag_def] at h5_mag
    linarith
  obtain ⟨p_L, ⟨hpL_mem, hgpL⟩, hpL_uniq⟩ := existsUnique_Ioo_of_strictAntiOn hp5 hg_cont hg_anti
    hgp5 (P.tendsto_shockVelJump_sub_left_nhdsGT_zero hP hp5 hp50)
  let w_L : EuclideanSpace ℝ (Fin 2) := pairVec p_L (w₀ 1 + P.shockVelJump p_L (w₀ 0))
  let α : ℝ := P.shockStrengthMag p_L (w₅ 0) / ζ
  have hpL0 : p_L < w₀ 0 := hpL_mem.2.trans hp50
  have hα_pos : 0 < α := div_pos (P.shockStrengthMag_pos hpL_mem.1 hpL_mem.2) hζ
  have hsh5 : P.IsShockWave 0 w_L w₅ :=
    ⟨hpL_mem.1, hp5, hpL_mem.2, by
      dsimp only [w_L, g] at hgpL ⊢
      simp only [aheadPressure_zero, behindPressure_zero, pairVec_zero, pairVec_one]; linarith⟩
  have hsh0 : P.IsShockWave 0 w_L w₀ := ⟨hpL_mem.1, hw, hpL0, by simp [w_L]⟩
  have hstr5 : P.waveStrength 0 w_L w₅ = -α * ζ := by
    rw [P.waveStrength_of_isShockWave hsh5]; dsimp only [w_L, α]
    simp only [aheadPressure_zero, behindPressure_zero, pairVec_zero, neg_mul]
    rw [div_mul_cancel₀ _ hζ.ne']
  have hstr0 : P.waveStrength 0 w_L w₀ = -(1 + α) * ζ := by
    rw [P.waveStrength_of_isShockWave hsh0]; dsimp only [w_L, α, g] at hgpL ⊢
    simp only [aheadPressure_zero, behindPressure_zero, pairVec_zero]
    rw [shockStrengthMag_def, shockStrengthMag_def]
    have hne : ζ ≠ 0 := hζ.ne'
    have hmul : (1 + 2⁻¹ *
          (P.shockVelJump p_L (w₅ 0) + (P.riemannCoord (w₅ 0) - P.riemannCoord p_L)) / ζ) * ζ =
        ζ + 2⁻¹ * (P.shockVelJump p_L (w₅ 0) + (P.riemannCoord (w₅ 0) - P.riemannCoord p_L)) := by
      field_simp
    linarith
  refine ⟨⟨w_L, α⟩, ⟨hpL_mem.1, hα_pos, hsh5, hstr5, hsh0, hstr0⟩, ?_⟩
  rintro ⟨w', α'⟩ ⟨hw', hα', hsh5', hstr5', hsh0', hstr0'⟩
  have hp'_eq : w' 0 = p_L := by
    refine hpL_uniq (w' 0) ⟨⟨hw', hsh5'.2.2.1⟩, ?_⟩
    dsimp only [g]
    have hu5' := hsh5'.2.2.2; have hu0' := hsh0'.2.2.2
    simp only [aheadPressure_zero, behindPressure_zero] at hu5' hu0'
    linarith
  have hw'1 : w' 1 = w_L 1 := by
    have hu0' := hsh0'.2.2.2; simp only [aheadPressure_zero, behindPressure_zero] at hu0'
    simp only [w_L, pairVec_one]; rw [← hp'_eq]; linarith
  have hw'_eq : w' = w_L := by ext i; fin_cases i <;> [exact hp'_eq; exact hw'1]
  have hα'_eq : α' = α := by
    rw [P.waveStrength_of_isShockWave hsh5', aheadPressure_zero, behindPressure_zero] at hstr5'
    rw [hp'_eq] at hstr5'
    dsimp only [α]; rw [eq_div_iff hζ.ne']; linarith
  exact Prod.ext hw'_eq hα'_eq

/-- Necessary and sufficient closure criterion for the six-point cycle: the cycle closes behind a
persistent backward shock $w_L$ with strengths $-\alpha\zeta$ and $-(1 + \alpha)\zeta$
($\alpha > 0$) if and only if $z_5 < z_0$. -/
theorem cycle_closure_iff (hP : P.IsCycleAdmissible) {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ}
    (hw : 0 < w₀ 0) (hζ : 0 < ζ) (hζz : ζ < P.riemannCoord (w₀ 0)) :
    P.riemannCoord (P.cyclePoint5 w₀ ζ 0) < P.riemannCoord (w₀ 0) ↔
      ∃ w_L : EuclideanSpace ℝ (Fin 2), 0 < w_L 0 ∧ ∃ α : ℝ, 0 < α ∧
        P.IsShockWave 0 w_L (P.cyclePoint5 w₀ ζ) ∧
        P.waveStrength 0 w_L (P.cyclePoint5 w₀ ζ) = -α * ζ ∧
        P.IsShockWave 0 w_L w₀ ∧
        P.waveStrength 0 w_L w₀ = -(1 + α) * ζ := by
  constructor
  · intro hlt
    obtain ⟨⟨w_L, α⟩, hspec, _⟩ := P.cycle_closure_existsUnique hP hw hζ hζz hlt
    exact ⟨w_L, hspec.1, α, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩
  · rintro ⟨w_L, hwL, α, _, hsh5, hstr5, hsh0, hstr0⟩
    rw [P.waveStrength_of_isShockWave hsh5, aheadPressure_zero, behindPressure_zero] at hstr5
    rw [P.waveStrength_of_isShockWave hsh0, aheadPressure_zero, behindPressure_zero] at hstr0
    have hlt_mag : P.shockStrengthMag (w_L 0) (P.cyclePoint5 w₀ ζ 0) <
        P.shockStrengthMag (w_L 0) (w₀ 0) := by linarith
    have hp50 : P.cyclePoint5 w₀ ζ 0 < w₀ 0 :=
      ((P.strictMonoOn_shockStrengthMag_right hwL).lt_iff_lt
        hsh5.2.2.1.le hsh0.2.2.1.le).mp hlt_mag
    exact P.strictMonoOn_riemannCoord (P.cyclePoint5_pos hP hζ hζz) hw hp50

/-! ### Continuity of the Six-Point Cycle Return Map -/

private lemma continuousAt_shockVelJump_left_of_cont {a : ℝ → ℝ} {t x₀ : ℝ}
    (ha : ContinuousAt a x₀) (ha0 : 0 < a x₀) (_hat : a x₀ < t) :
    ContinuousAt (fun x ↦ P.shockVelJump (a x) t) x₀ :=
  (((continuousAt_const.sub ha).mul
    (((P.contDiffOn_specVol.continuousOn.continuousAt (isOpen_Ioi.mem_nhds ha0)).comp ha).sub
      continuousAt_const)).sqrt)

private lemma continuousAt_shockVelJump_right_of_cont {b : ℝ → ℝ} {t x₀ : ℝ}
    (hb : ContinuousAt b x₀) (hb0 : 0 < b x₀) (_htb : t < b x₀) :
    ContinuousAt (fun x ↦ P.shockVelJump t (b x)) x₀ :=
  (((hb.sub continuousAt_const).mul
    (continuousAt_const.sub
      ((P.contDiffOn_specVol.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hb0)).comp hb))).sqrt)

/-- Continuity of the cycle return map $\zeta \mapsto z_5(z_0, \zeta)$ on $(0, z_0)$. -/
theorem continuousOn_cycleZ5 (hP : P.IsCycleAdmissible) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    ContinuousOn (P.cycleZ5 z₀) (Ioo 0 z₀) := by
  intro ζ₀ hζ₀
  let w₀ := pairVec (P.invRiemannCoord z₀) 0
  have hw₀ : 0 < w₀ 0 := P.invRiemannCoord_pos hP hz₀
  have hzw₀ : P.riemannCoord (w₀ 0) = z₀ := P.riemannCoord_invRiemannCoord hP hz₀
  have hU : Ioo 0 z₀ ∈ 𝓝 ζ₀ := isOpen_Ioo.mem_nhds hζ₀
  have hp1_cont : ContinuousAt (fun ζ ↦ P.cyclePoint1 w₀ ζ 0) ζ₀ := by
    have hsub : ContinuousAt (fun ζ ↦ z₀ - ζ) ζ₀ := continuousAt_const.sub continuousAt_id
    have hinv := (P.continuousOn_invRiemannCoord hP).continuousAt
      (isOpen_Ioi.mem_nhds (sub_pos.mpr hζ₀.2))
    refine (hinv.comp hsub).congr (Filter.Eventually.of_forall fun ζ ↦ ?_)
    simp [cyclePoint1_def, hzw₀]
  have hp4_cont : ContinuousAt (fun ζ ↦ P.cyclePoint4 w₀ ζ 0) ζ₀ := by
    refine continuousAt_of_strictMono_Ioi
      (F := fun ζ p ↦ P.shockStrengthMag (P.cyclePoint1 w₀ ζ 0) p)
      (a := fun ζ ↦ P.cyclePoint1 w₀ ζ 0) (g := id) hU (fun ζ hζ ↦ ?_) hp1_cont continuousAt_id
      (fun t ht ↦ ?_)
    · have hp1 := P.cyclePoint1_pos hP (hzw₀.symm ▸ hζ.2)
      refine ⟨?_, P.strictMonoOn_shockStrengthMag_right hp1, ?_⟩
      · rw [cyclePoint4_def, shockWaveCurve_zero, neg_neg]
        exact P.shockBehindPressure_gt hP hp1 hζ.1
      · rw [cyclePoint4_def, shockWaveCurve_zero, neg_neg]
        exact P.shockStrengthMag_shockBehindPressure hP hp1 hζ.1
    · have hp1₀ := P.cyclePoint1_pos hP (hzw₀.symm ▸ hζ₀.2)
      have hz1_c : ContinuousAt (fun ζ ↦ P.riemannCoord (P.cyclePoint1 w₀ ζ 0)) ζ₀ :=
        (P.continuousOn_riemannCoord.continuousAt (isOpen_Ioi.mem_nhds hp1₀)).comp
          (f := fun ζ ↦ P.cyclePoint1 w₀ ζ 0) hp1_cont
      exact continuousAt_const.mul
        ((P.continuousAt_shockVelJump_left_of_cont hp1_cont hp1₀ ht).add
          (continuousAt_const.sub hz1_c))
  have hp2_cont : ContinuousAt (fun ζ ↦ P.cyclePoint2 w₀ ζ 0) ζ₀ := by
    refine continuousAt_of_strictMono_Ioi (F := fun ζ p ↦ P.shockExcess (P.cyclePoint4 w₀ ζ 0) p)
      (a := fun ζ ↦ P.cyclePoint4 w₀ ζ 0) (g := fun ζ ↦ 2 * ζ) hU (fun ζ hζ ↦ ?_) hp4_cont
      (continuousAt_const.mul continuousAt_id) (fun t ht ↦ ?_)
    · have hp4 := P.cyclePoint4_pos hP hζ.1 (hzw₀.symm ▸ hζ.2)
      rw [P.cyclePoint2_zero hP hζ.1 (hzw₀.symm ▸ hζ.2)]
      exact ⟨P.shockExcessBehindPressure_gt hP hp4 (by linarith [hζ.1]),
        P.strictMonoOn_shockExcess_right hp4,
        P.shockExcess_shockExcessBehindPressure hP hp4 (by linarith [hζ.1])⟩
    · have hp4₀ := P.cyclePoint4_pos hP hζ₀.1 (hzw₀.symm ▸ hζ₀.2)
      have hz4_c : ContinuousAt (fun ζ ↦ P.riemannCoord (P.cyclePoint4 w₀ ζ 0)) ζ₀ :=
        (P.continuousOn_riemannCoord.continuousAt (isOpen_Ioi.mem_nhds hp4₀)).comp
          (f := fun ζ ↦ P.cyclePoint4 w₀ ζ 0) hp4_cont
      exact (P.continuousAt_shockVelJump_left_of_cont hp4_cont hp4₀ ht).sub
        (continuousAt_const.sub hz4_c)
  have hp3_cont : ContinuousAt (fun ζ ↦ P.cyclePoint3 w₀ ζ 0) ζ₀ := by
    have hp2₀ := P.cyclePoint2_pos hP hζ₀.1 (hzw₀.symm ▸ hζ₀.2)
    have hz2_c : ContinuousAt (fun ζ ↦ P.riemannCoord (P.cyclePoint2 w₀ ζ 0)) ζ₀ :=
      (P.continuousOn_riemannCoord.continuousAt (isOpen_Ioi.mem_nhds hp2₀)).comp
        (f := fun ζ ↦ P.cyclePoint2 w₀ ζ 0) hp2_cont
    have hsum : ContinuousAt (fun ζ ↦ P.riemannCoord (P.cyclePoint2 w₀ ζ 0) + ζ) ζ₀ :=
      hz2_c.add continuousAt_id
    have hpos : 0 < P.riemannCoord (P.cyclePoint2 w₀ ζ₀ 0) + ζ₀ :=
      add_pos (P.riemannCoord_pos hP hp2₀) hζ₀.1
    refine (((P.continuousOn_invRiemannCoord hP).continuousAt (isOpen_Ioi.mem_nhds hpos)).comp
      (f := fun ζ ↦ P.riemannCoord (P.cyclePoint2 w₀ ζ 0) + ζ) hsum).congr
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    simp [cyclePoint3_def]
  have hp5_cont : ContinuousAt (fun ζ ↦ P.cyclePoint5 w₀ ζ 0) ζ₀ := by
    refine continuousAt_of_strictAnti_Ioo
      (F := fun ζ p ↦ P.shockStrengthMag p (P.cyclePoint3 w₀ ζ 0))
      (b := fun ζ ↦ P.cyclePoint3 w₀ ζ 0) (g := id) hU (fun ζ hζ ↦ ?_) hp3_cont continuousAt_id
      (fun t ht ↦ ?_)
    · have hp3 := P.cyclePoint3_pos hP hζ.1 (hzw₀.symm ▸ hζ.2)
      refine ⟨?_, P.strictAntiOn_shockStrengthMag_left, ?_⟩
      · rw [cyclePoint5_def, shockWaveCurveTranspose_zero, neg_neg]
        exact P.shockAheadPressure_mem hP hp3 hζ.1
      · rw [cyclePoint5_def, shockWaveCurveTranspose_zero, neg_neg]
        exact P.shockStrengthMag_shockAheadPressure hP hp3 hζ.1
    · have hp3₀ := P.cyclePoint3_pos hP hζ₀.1 (hzw₀.symm ▸ hζ₀.2)
      have hz3_c : ContinuousAt (fun ζ ↦ P.riemannCoord (P.cyclePoint3 w₀ ζ 0)) ζ₀ :=
        (P.continuousOn_riemannCoord.continuousAt (isOpen_Ioi.mem_nhds hp3₀)).comp
          (f := fun ζ ↦ P.cyclePoint3 w₀ ζ 0) hp3_cont
      exact continuousAt_const.mul
        ((P.continuousAt_shockVelJump_right_of_cont hp3_cont hp3₀ ht.2).add
          (hz3_c.sub continuousAt_const))
  have hp5₀ := P.cyclePoint5_pos hP hζ₀.1 (hzw₀.symm ▸ hζ₀.2)
  have hz5_c : ContinuousAt (fun ζ ↦ P.riemannCoord (P.cyclePoint5 w₀ ζ 0)) ζ₀ :=
    (P.continuousOn_riemannCoord.continuousAt (isOpen_Ioi.mem_nhds hp5₀)).comp
      (f := fun ζ ↦ P.cyclePoint5 w₀ ζ 0) hp5_cont
  exact hz5_c.continuousWithinAt.congr (fun ζ _ ↦ (P.cycleZ5_def z₀ ζ).symm)
    (P.cycleZ5_def z₀ ζ₀).symm

end IsentropicPressureLaw

end Papers.arxiv_2411_09086
