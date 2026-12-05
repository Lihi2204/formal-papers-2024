module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Knopova, Yana Mokanu, "On ergodic
   property of the solution to a Lévy-driven SDE", arXiv:2409.01720,
   https://arxiv.org/abs/2409.01720. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01720/README.md.
-/

public import Papers.arxiv_2409_01720.ErgodicityTheorem
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Examples 2 and 3: Drift-Noise Interplay and Multidimensional Rotated Jumps

Formalizes Examples 2 and 3 (`UnbddArxiv2025.tex:602–640`) from Knopova–Mokanu
(`arXiv:2409.01720`) under standard Lean axioms, including the repaired Example 2 ball factor
$(1 - p) K^2$, the repaired Example 3 threshold $\frac{p}{2} R^2 (2 - p - C^{ball}) I_{lb}$, and
concrete $C^\infty$ and Householder witnesses.
-/

public section

namespace Papers.arxiv_2409_01720

open MeasureTheory Filter Bornology
open scoped Topology ENNReal

section Helpers

private lemma cobounded_neBot {d : ℕ} [NeZero d] : NeBot (cobounded (State d)) :=
  have : Nontrivial (State d) := ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    simpa using congr_arg (fun v : State d ↦ v 0) h⟩⟩
  NormedSpace.cobounded_neBot ℝ (State d)

private lemma limsup_coe_eq_of_eventuallyEq {d : ℕ} [NeZero d] {f : State d → ℝ} {c : ℝ}
    (h : ∀ᶠ x in cobounded (State d), f x = c) :
    limsup (fun x ↦ ((f x : ℝ) : EReal)) (cobounded (State d)) = (c : EReal) :=
  have : NeBot (cobounded (State d)) := cobounded_neBot
  (continuous_coe_real_ereal.continuousAt.tendsto.comp
    (tendsto_const_nhds.congr' (h.mono fun _ hx ↦ hx.symm))).limsup_eq

private lemma rpow_sub_one_mul_self {r a : ℝ} (hr : 0 < r) : r ^ (a - 1) * r = r ^ a := by
  simpa [Real.rpow_one, sub_add_cancel] using (Real.rpow_add hr (a - 1) 1).symm

private lemma angleCos_neg_right {d : ℕ} (x v : State d) : angleCos x (-v) = -angleCos x v := by
  have huv : unitVec (-v) = -unitVec v := by
    by_cases hv : v = 0
    · simp [hv, unitVec_zero]
    · simp [unitVec_of_ne_zero hv, unitVec_of_ne_zero (neg_ne_zero.mpr hv), smul_neg]
  rw [angleCos_def, huv, inner_neg_right, angleCos_def]

private lemma angleCos_smul_pos {d : ℕ} {x v : State d} {c : ℝ} (hc : 0 < c) :
    angleCos x (c • v) = angleCos x v := by
  by_cases hv : v = 0
  · simp [hv]
  · have huv : unitVec (c • v) = unitVec v := by
      rw [unitVec_of_ne_zero (smul_ne_zero hc.ne' hv), unitVec_of_ne_zero hv, norm_smul,
        Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul,
        show (‖v‖)⁻¹ * c⁻¹ * c = (‖v‖)⁻¹ by field_simp [hc.ne', norm_ne_zero_iff.mpr hv]]
    rw [angleCos_def, huv, angleCos_def]

private lemma angleCos_self_of_ne_zero {d : ℕ} {x : State d} (hx : x ≠ 0) : angleCos x x = 1 := by
  rw [angleCos_def, real_inner_self_eq_norm_sq, norm_unitVec_of_ne_zero hx, one_pow]

private lemma norm_lp2_one (a : ℝ) : ‖(!₂[a] : State 1)‖ = |a| := by
  have hsq : ‖(!₂[a] : State 1)‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [sq_abs]
  nlinarith [norm_nonneg (!₂[a] : State 1), abs_nonneg a]

private lemma angleCos_sq_state1 {x y : State 1} (hx : x ≠ 0) (hy : y ≠ 0) :
    angleCos x y ^ 2 = 1 := by
  have hnx : ‖x‖ ^ 2 = x 0 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hny : ‖y‖ ^ 2 = y 0 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
  have hy0 : y 0 ≠ 0 := fun h ↦ hy (by ext i; fin_cases i; exact h)
  rw [angleCos_eq_inner_div hx hy, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
    div_pow, mul_pow, mul_pow, hnx, hny, conj_trivial]
  rw [mul_comm (y 0 ^ 2)]; field_simp [hx0, hy0]

private lemma setIntegral_dirac_of_mem {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → E) {a : α} {s : Set α} (ha : a ∈ s) : ∫ x in s, f x ∂Measure.dirac a = f a := by
  classical
  rw [setIntegral_dirac f a s, ite_eq_left_iff.mpr fun h ↦ absurd ha h]

private lemma setIntegral_dirac_of_notMem {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → E) {a : α} {s : Set α} (ha : a ∉ s) : ∫ x in s, f x ∂Measure.dirac a = 0 := by
  classical
  rw [setIntegral_dirac f a s, ite_eq_right_iff.mpr fun h ↦ absurd h ha]

private lemma dirac_add_integrableOn {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (a b : State d) (f : State d → E) (S : Set (State d)) :
    IntegrableOn f S (Measure.dirac a + Measure.dirac b) := by
  rw [IntegrableOn, Measure.restrict_add, integrable_add_measure]
  exact ⟨(integrable_dirac eNorm_lt_top).mono_measure Measure.restrict_le_self,
    (integrable_dirac eNorm_lt_top).mono_measure Measure.restrict_le_self⟩

private lemma dirac_add_setIntegral {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : State d) (f : State d → E) (S : Set (State d)) :
    ∫ u in S, f u ∂(Measure.dirac a + Measure.dirac b) =
      ∫ u in S, f u ∂Measure.dirac a + ∫ u in S, f u ∂Measure.dirac b := by
  rw [Measure.restrict_add, integral_add_measure
    ((integrable_dirac eNorm_lt_top).mono_measure Measure.restrict_le_self)
    ((integrable_dirac eNorm_lt_top).mono_measure Measure.restrict_le_self)]

private lemma eventually_mul_rpow_le_rpow {d : ℕ} {c a b : ℝ} (hc : 0 < c) (hab : a < b) :
    ∀ᶠ x : State d in cobounded (State d), c * ‖x‖ ^ a ≤ ‖x‖ ^ b := by
  have ht : Tendsto (fun r : ℝ ↦ r ^ (a - b)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg, neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    (ht.comp tendsto_norm_cobounded_atTop).eventually (eventually_le_nhds (inv_pos.mpr hc))]
    with x hx (hle : ‖x‖ ^ (a - b) ≤ c⁻¹)
  rw [show c * ‖x‖ ^ a = (c * ‖x‖ ^ (a - b)) * ‖x‖ ^ b by
    rw [mul_assoc, ← Real.rpow_add hx, sub_add_cancel]]
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hle hc.le).trans_eq
    (mul_inv_cancel₀ hc.ne')) (Real.rpow_nonneg hx.le _)).trans_eq (one_mul _)

private lemma eventually_lt_mul_rpow {d : ℕ} {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (M : ℝ) :
    ∀ᶠ x : State d in cobounded (State d), M < c * ‖x‖ ^ a :=
  ((tendsto_rpow_atTop ha).comp tendsto_norm_cobounded_atTop).const_mul_atTop hc |>.eventually
    (eventually_gt_atTop M)

private lemma satisfiesGeneratorLyapunov_of_eventually_le_neg_mul_norm_rpow {d : ℕ}
    {ℓ : State d → State d} {k : State d → State d → State d} {ν : Measure (State d)}
    {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ) {p γ C : ℝ}
    (hp0 : 0 < p) (hγ0 : 0 < γ) (hγp : γ ≤ p) (hC : 0 < C)
    (hL_bdd : ∀ S : Set (State d), IsCompact S →
      BddAbove (extendedGenerator ℓ k ν (radialLyapunov φ p) '' S))
    (hev : ∀ᶠ x in cobounded (State d),
      extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤ -C * ‖x‖ ^ γ) :
    ∃ C' > 0, SatisfiesGeneratorLyapunov ℓ k ν (radialLyapunov φ p)
      (fun u ↦ C * u ^ (γ / p)) C' := by
  rcases (Metric.isCobounded_iff_closedBall_compl_subset (0 : State d)).mp hev with ⟨R₀, hR₀⟩
  set R := max R₀ 1
  have hB : IsCompact (Metric.closedBall (0 : State d) R) := isCompact_closedBall 0 R
  rcases hL_bdd _ hB with ⟨M_L, hM_L⟩
  have hV_cont : Continuous (radialLyapunov φ p) := by
    rw [show radialLyapunov φ p = fun x ↦ 1 + φ x ^ p from funext (radialLyapunov_def φ p)]
    exact continuous_const.add (((isSmoothRadialLyapunovBase_def φ).mp hφ).1.continuous.rpow_const
      fun _ ↦ Or.inr hp0.le)
  have hCV_cont : Continuous (fun x : State d ↦ C * radialLyapunov φ p x ^ (γ / p)) :=
    continuous_const.mul (hV_cont.rpow_const fun x ↦
      Or.inl (lt_of_lt_of_le zero_lt_one (one_le_radialLyapunov hφ p x)).ne')
  rcases (hB.image hCV_cont).bddAbove with ⟨M_V, hM_V⟩
  refine ⟨max C (M_L + M_V), lt_of_lt_of_le hC (le_max_left _ _),
    (satisfiesGeneratorLyapunov_def _ _ _ _ _ _).mpr ⟨lt_of_lt_of_le hC (le_max_left _ _),
      isNormLike_radialLyapunov hφ hp0, isValidRateFunction_rpow hC hγ0 hγp,
      one_le_radialLyapunov hφ p, fun x ↦ ?_⟩⟩
  rcases le_or_gt ‖x‖ R with hxR | hxR
  · have hxB : x ∈ Metric.closedBall (0 : State d) R := by simpa [dist_zero_right] using hxR
    linarith [hM_L ⟨x, hxB, rfl⟩, hM_V ⟨x, hxB, rfl⟩, le_max_right C (M_L + M_V)]
  · have hVr : radialLyapunov φ p x ^ (γ / p) ≤ 1 + ‖x‖ ^ γ := by
      rw [radialLyapunov_eq_of_one_lt_norm hφ p (lt_of_le_of_lt (le_max_right R₀ 1) hxR)]
      simpa [Real.one_rpow, ← Real.rpow_mul (norm_nonneg x), mul_div_cancel₀ _ hp0.ne'] using
        Real.rpow_add_le_add_rpow zero_le_one (Real.rpow_nonneg (norm_nonneg x) p)
          (div_nonneg hγ0.le hp0.le) ((div_le_one hp0).mpr hγp)
    linarith [(mul_le_mul_of_nonneg_left hVr hC.le).trans_eq (by rw [mul_add, mul_one]),
      (hR₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using
        not_le.mpr (lt_of_le_of_lt (le_max_left R₀ 1) hxR))).trans_eq (neg_mul C _),
      le_max_left C (M_L + M_V)]

private lemma smoothFlatRadialBase_extendedGenerator_bddAbove {d : ℕ}
    {ℓ : State d → State d} {k : State d → State d → State d} {ν : Measure (State d)}
    [IsFiniteMeasure ν] {p : ℝ} (hp0 : 0 < p)
    (hℓ_bdd : ∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, ∀ x : State d, ‖x‖ ≤ R → ‖ℓ x‖ ≤ B)
    (hk_bdd : ∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, 0 ≤ B ∧ ∀ x : State d, ‖x‖ ≤ R → ∀ᵐ u ∂ν, ‖k x u‖ ≤ B)
    (S : Set (State d)) (hS : IsCompact S) :
    BddAbove (extendedGenerator ℓ k ν (radialLyapunov (smoothFlatRadialBase d) p) '' S) := by
  set V := radialLyapunov (smoothFlatRadialBase d) p
  rcases hS.isBounded.subset_closedBall (0 : State d) with ⟨M, hM⟩; set M₀ := max M 0
  rcases hℓ_bdd M₀ (le_max_right _ _) with ⟨B_ℓ, hB_ℓ⟩
  rcases hk_bdd M₀ (le_max_right _ _) with ⟨B_k, hB_k0, hB_k⟩
  have hcd := contDiff_radialLyapunov_smoothFlatRadialBase d hp0
  rcases ((isCompact_closedBall (0 : State d) M₀).image
    (hcd.continuous_fderiv (by simp)).norm).bddAbove with ⟨B_D, hB_D⟩
  rcases ((isCompact_closedBall (0 : State d) (M₀ + B_k)).image hcd.continuous.abs).bddAbove
    with ⟨B_V, hB_V⟩
  have hB_D0 : 0 ≤ B_D := (norm_nonneg _).trans
    (hB_D ⟨0, Metric.mem_closedBall_self (le_max_right _ _), rfl⟩)
  have hB_V0 : 0 ≤ B_V := (abs_nonneg _).trans
    (hB_V ⟨0, Metric.mem_closedBall_self (add_nonneg (le_max_right _ _) hB_k0), rfl⟩)
  let C_int := 2 * B_V + B_D * B_k
  refine ⟨B_D * B_ℓ + C_int * ν.real Set.univ, fun _ ⟨x, hxS, hxe⟩ ↦ hxe ▸ ?_⟩
  have hxM₀ : ‖x‖ ≤ M₀ := le_trans (by simpa [dist_zero_right] using hM hxS) (le_max_left _ _)
  have hD_le : ‖fderiv ℝ V x‖ ≤ B_D :=
    hB_D ⟨x, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hxM₀), rfl⟩
  have hV_x : |V x| ≤ B_V := hB_V ⟨x, Metric.mem_closedBall.mpr
    (by simpa [dist_zero_right] using (by linarith : ‖x‖ ≤ M₀ + B_k)), rfl⟩
  rw [extendedGenerator_def]; refine add_le_add ((le_abs_self _).trans
    (((fderiv ℝ V x).le_opNorm (ℓ x)).trans
      (mul_le_mul hD_le (hB_ℓ x hxM₀) (norm_nonneg _) hB_D0))) ?_
  have hg_ae : ∀ᵐ u ∂(ν.restrict (puncturedState d)),
      ‖V (x + k x u) - V x - if ‖k x u‖ ≤ 1 then fderiv ℝ V x (k x u) else 0‖ ≤ C_int := by
    filter_upwards [ae_restrict_of_ae (hB_k x hxM₀)] with u hu
    have hV_y : |V (x + k x u)| ≤ B_V := hB_V ⟨x + k x u, Metric.mem_closedBall.mpr
      (by simpa [dist_zero_right] using (norm_add_le x (k x u)).trans (by linarith)), rfl⟩
    have hfd_k : |if ‖k x u‖ ≤ 1 then fderiv ℝ V x (k x u) else 0| ≤ B_D * B_k := by
      split_ifs
      · exact ((fderiv ℝ V x).le_opNorm _).trans (mul_le_mul hD_le hu (norm_nonneg _) hB_D0)
      · exact abs_zero.trans_le (mul_nonneg hB_D0 hB_k0)
    rw [Real.norm_eq_abs]
    exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) hfd_k)).trans (by dsimp [C_int]; linarith)
  exact ((le_abs_self _).trans (by simp)).trans ((norm_integral_le_of_norm_le_const hg_ae).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top ν Set.univ)
      (Measure.restrict_apply_le _ _)) (by dsimp [C_int]; positivity)))

private lemma measure_eq_zero_of_ae_notMem {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (h : ∀ᵐ u ∂μ, u ∉ S) : μ S = 0 := by
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp h

end Helpers

section Example2

private lemma example2_large_event {K β lam : ℝ} (hK : 0 < K) (hβ0 : 0 < β)
    (hβ_lam : β < lam) (hlam1 : lam < 1) :
    ∀ᶠ x : State 1 in cobounded (State 1),
      1 < ‖x‖ ∧ 1 < K * ‖x‖ ^ β ∧ K * ‖x‖ ^ β ≤ ‖x‖ ^ lam ∧ ‖x‖ ^ lam ≤ ‖x‖ := by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1),
    eventually_lt_mul_rpow hK hβ0 1, eventually_mul_rpow_le_rpow hK hβ_lam] with x hx1 hx2 hx3
  exact ⟨hx1, hx2, hx3, Real.rpow_le_self_of_one_le hx1.le hlam1.le⟩

private lemma example2_atom_facts {K : ℝ} (hK : 0 < K) (β : ℝ) (x : State 1) {a : ℝ}
    (ha : |a| = K) : (!₂[a] : State 1) ≠ 0 ∧ ‖‖x‖ ^ β • (!₂[a] : State 1)‖ = K * ‖x‖ ^ β :=
  ⟨norm_ne_zero_iff.mp (by rw [norm_lp2_one, ha]; exact hK.ne'), by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
      norm_lp2_one, ha, mul_comm]⟩

private lemma example2_drift_calc {K β : ℝ} (hK : 0 < K) (ℓ : State 1 → State 1)
    {φ : State 1 → ℝ} (hφ : IsSmoothRadialLyapunovBase φ) (p : ℝ) {x : State 1} (hx1 : 1 < ‖x‖)
    (hx_gt1 : 1 < K * ‖x‖ ^ β) (hx_le : K * ‖x‖ ^ β ≤ ‖x‖) :
    let k : State 1 → State 1 → State 1 := fun x u ↦ ‖x‖ ^ β • u
    let ν : Measure (State 1) := Measure.dirac (!₂[K] : State 1) + Measure.dirac (!₂[-K] : State 1)
    driftGeneratorPart ℓ k ν (radialLyapunov φ p) x =
      p * ‖x‖ ^ (p - 1) * (‖ℓ x‖ * angleCos x (ℓ x)) := by
  intro k ν
  have hm (a : ℝ) (ha : |a| = K) : (!₂[a] : State 1) ∈ puncturedState 1 ∩ jumpAnnulus k x 1 ‖x‖ :=
    ⟨mem_puncturedState_iff.mpr (example2_atom_facts hK β x ha).1, mem_jumpAnnulus_iff.mpr
      ⟨by simpa [k, (example2_atom_facts hK β x ha).2] using hx_gt1,
        by simpa [k, (example2_atom_facts hK β x ha).2] using hx_le⟩⟩
  rw [driftGeneratorPart_radialLyapunov_eq ℓ k ν hφ p hx1 (dirac_add_integrableOn _ _ _ _)]
  dsimp [ν]; rw [dirac_add_setIntegral, setIntegral_dirac_of_mem _ (hm K (abs_of_pos hK)),
    setIntegral_dirac_of_mem _ (hm (-K) ((abs_neg K).trans (abs_of_pos hK))),
    show k x (!₂[-K] : State 1) = -(k x (!₂[K] : State 1)) by
      dsimp [k]; rw [show (!₂[-K] : State 1) = -(!₂[K] : State 1) by ext i; fin_cases i; simp,
        smul_neg], norm_neg, angleCos_neg_right]; ring

/-- Exact growth functions `phiBallPlus`, `phiBallMinus`, `phiBig`, `phiLarge`, and `phiDrift`
for Example 2 (`UnbddArxiv2025.tex:602-611`) when `‖x‖` is large (`1 < K * ‖x‖ ^ β ≤ ‖x‖ ^ lam`
and `‖x‖ ^ lam ≤ ‖x‖`). -/
theorem example2_growth_formulas {K β lam p : ℝ} (hK : 0 < K)
    {ℓ : State 1 → State 1} {x : State 1} (hx1 : 1 < ‖x‖) (hx_gt1 : 1 < K * ‖x‖ ^ β)
    (hx_le_lam : K * ‖x‖ ^ β ≤ ‖x‖ ^ lam) (hlam_le : ‖x‖ ^ lam ≤ ‖x‖) :
    let k : State 1 → State 1 → State 1 := fun x u ↦ ‖x‖ ^ β • u
    let ν : Measure (State 1) := Measure.dirac (!₂[K] : State 1) + Measure.dirac (!₂[-K] : State 1)
    phiBallPlus k ν p lam x = 2 * K ^ 2 * ‖x‖ ^ (p - 2 + 2 * β) ∧
      phiBallMinus k ν p lam x = 2 * K ^ 2 * ‖x‖ ^ (p - 2 + 2 * β) ∧
      phiBig k ν p lam x = 0 ∧ phiLarge k ν p x = 0 ∧
      phiDrift ℓ k ν p x = ‖x‖ ^ (p - 1) * max ‖ℓ x‖ (2 * K * ‖x‖ ^ β) := by
  intro k ν
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h_pt (a : ℝ) (ha : |a| = K) :
      ‖k x (!₂[a] : State 1)‖ = K * ‖x‖ ^ β ∧ k x (!₂[a] : State 1) ≠ 0 ∧
        (!₂[a] : State 1) ∈ puncturedState 1 ∩ jumpBall k x (‖x‖ ^ lam) ∧
        (!₂[a] : State 1) ∈ puncturedState 1 ∩ jumpAnnulus k x 1 ‖x‖ ∧
        (!₂[a] : State 1) ∉ puncturedState 1 ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖ ∧
        (!₂[a] : State 1) ∉ puncturedState 1 ∩ (jumpBall k x ‖x‖)ᶜ := by
    rcases example2_atom_facts hK β x ha with ⟨ha0, hn⟩
    refine ⟨hn, norm_ne_zero_iff.mp (by dsimp [k]; rw [hn]; positivity),
      ⟨mem_puncturedState_iff.mpr ha0, mem_jumpBall_iff.mpr (by simpa [k, hn] using hx_le_lam)⟩,
      ⟨mem_puncturedState_iff.mpr ha0, mem_jumpAnnulus_iff.mpr
        ⟨by simpa [k, hn] using hx_gt1, by simpa [k, hn] using hx_le_lam.trans hlam_le⟩⟩,
      fun ⟨_, h⟩ ↦ by rw [mem_jumpAnnulus_iff] at h; dsimp [k] at h; rw [hn] at h; linarith,
      fun ⟨_, h⟩ ↦ h (mem_jumpBall_iff.mpr (by
        dsimp [k]; rw [hn]; exact hx_le_lam.trans hlam_le))⟩
  rcases h_pt K (abs_of_pos hK) with ⟨hn₁, hk₁_ne, hb₁, ha₁, hnb₁, hnl₁⟩
  rcases h_pt (-K) ((abs_neg K).trans (abs_of_pos hK)) with ⟨hn₂, hk₂_ne, hb₂, ha₂, hnb₂, hnl₂⟩
  have hpow : ‖x‖ ^ (p - 2) * (‖x‖ ^ β) ^ 2 = ‖x‖ ^ (p - 2 + 2 * β) := by
    rw [← Real.rpow_natCast (‖x‖ ^ β) 2, ← Real.rpow_mul hnorm_pos.le, Nat.cast_ofNat,
      ← Real.rpow_add hnorm_pos]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [phiBallPlus_def]; dsimp [ν]; rw [dirac_add_setIntegral, setIntegral_dirac_of_mem _ hb₁,
      setIntegral_dirac_of_mem _ hb₂, hn₁, hn₂, ← hpow]; ring
  · rw [phiBallMinus_def]; dsimp [ν]; rw [dirac_add_setIntegral, setIntegral_dirac_of_mem _ hb₁,
      setIntegral_dirac_of_mem _ hb₂, angleCos_sq_state1 hx0 hk₁_ne,
      angleCos_sq_state1 hx0 hk₂_ne, hn₁, hn₂, ← hpow]; ring
  · rw [phiBig_def]; dsimp [ν]; rw [dirac_add_setIntegral, setIntegral_dirac_of_notMem _ hnb₁,
      setIntegral_dirac_of_notMem _ hnb₂]; ring
  · rw [phiLarge_def]; dsimp [ν]; rw [dirac_add_setIntegral, setIntegral_dirac_of_notMem _ hnl₁,
      setIntegral_dirac_of_notMem _ hnl₂]; ring
  · rw [phiDrift_def]; dsimp [ν]; rw [dirac_add_setIntegral, setIntegral_dirac_of_mem _ ha₁,
      setIntegral_dirac_of_mem _ ha₂, hn₁, hn₂]; congr 2; ring

/-- Exact formula for the drift generator part $\mathcal{L}^{drift} V(x)$ in Example 2: the
symmetric jump terms in $\mathcal{A}_x(1, \|x\|)$ cancel, leaving $-p \|x\|^{p - 1 + \eta}$
(rather than $-p \phi^{drift}(x)$). -/
theorem example2_driftGeneratorPart_eq {K β p η : ℝ} (hK : 0 < K)
    {ℓ : State 1 → State 1} {φ : State 1 → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    {x : State 1} (hx1 : 1 < ‖x‖) (hx_gt1 : 1 < K * ‖x‖ ^ β) (hx_le : K * ‖x‖ ^ β ≤ ‖x‖)
    (hℓ_norm : ‖ℓ x‖ = ‖x‖ ^ η) (hℓ_cos : angleCos x (ℓ x) = -1) :
    let k : State 1 → State 1 → State 1 := fun x u ↦ ‖x‖ ^ β • u
    let ν : Measure (State 1) := Measure.dirac (!₂[K] : State 1) + Measure.dirac (!₂[-K] : State 1)
    driftGeneratorPart ℓ k ν (radialLyapunov φ p) x = -p * ‖x‖ ^ (p - 1 + η) := by
  intro k ν
  rw [example2_drift_calc hK ℓ hφ p hx1 hx_gt1 hx_le, hℓ_norm, hℓ_cos, Real.rpow_add (by linarith)]
  ring

/-- Exact asymptotic ratio constants in Example 2 (`constBig = 0`, `constLarge = 0`,
`constBall = 1`, `constTildeBall = 0`), together with `constTildeBallMinus = ⊤` (showing
that `phiDrift` is dominated by the symmetric jump integral `2 * K * ‖x‖ ^ β` when `η < β`). -/
theorem example2_ratio_constants {K β lam p η : ℝ} (hK : 0 < K) (hβ0 : 0 < β)
    (hβ_lam : β < lam) (hlam1 : lam < 1) {ℓ : State 1 → State 1}
    (hℓ_cob : ∀ᶠ x in cobounded (State 1), ‖ℓ x‖ = ‖x‖ ^ η ∧ angleCos x (ℓ x) = -1) :
    let k : State 1 → State 1 → State 1 := fun x u ↦ ‖x‖ ^ β • u
    let ν : Measure (State 1) := Measure.dirac (!₂[K] : State 1) + Measure.dirac (!₂[-K] : State 1)
    constBig ℓ k ν p lam = 0 ∧ constLarge ℓ k ν p = 0 ∧ constBall k ν p lam = 1 ∧
      constTildeBall k ν p lam = 0 ∧ constTildeBallMinus ℓ k ν p lam = ⊤ ∧
      (η < β → ∀ᶠ x in cobounded (State 1), phiDrift ℓ k ν p x = 2 * K * ‖x‖ ^ (p - 1 + β)) := by
  intro k ν
  have hev := (example2_large_event hK hβ0 hβ_lam hlam1).and hℓ_cob
  let hgf {x : State 1} (hx : (1 < ‖x‖ ∧ 1 < K * ‖x‖ ^ β ∧ K * ‖x‖ ^ β ≤ ‖x‖ ^ lam ∧
      ‖x‖ ^ lam ≤ ‖x‖) ∧ ‖ℓ x‖ = ‖x‖ ^ η ∧ angleCos x (ℓ x) = -1) :=
    example2_growth_formulas hK hx.1.1 hx.1.2.1 hx.1.2.2.1 hx.1.2.2.2 (ℓ := ℓ) (p := p)
  refine ⟨?_, ?_, ?_, ?_, ?_, fun hηβ ↦ ?_⟩
  · exact constBig_def .. ▸ limsup_coe_eq_of_eventuallyEq (hev.mono fun _ hx ↦ by
      dsimp [k, ν]; rw [(hgf hx).2.2.1, zero_div])
  · exact constLarge_def .. ▸ limsup_coe_eq_of_eventuallyEq (hev.mono fun _ hx ↦ by
      dsimp [k, ν]; rw [(hgf hx).2.2.2.1, zero_div])
  · exact constBall_def .. ▸ limsup_coe_eq_of_eventuallyEq (hev.mono fun x hx ↦ by
      have : 0 < ‖x‖ ^ (p - 2 + 2 * β) := Real.rpow_pos_of_pos (by linarith [hx.1.1]) _
      dsimp [k, ν]; rw [(hgf hx).1, (hgf hx).2.1, div_self (by positivity)])
  · exact constTildeBall_def .. ▸ limsup_coe_eq_of_eventuallyEq (hev.mono fun _ hx ↦ by
      dsimp [k, ν]; rw [(hgf hx).2.2.1, (hgf hx).2.2.2.1, max_self, zero_div])
  · rw [constTildeBallMinus_def]; refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
    have hfreq (M : ℝ) : (M : EReal) ≤ limsup (fun x : State 1 ↦
        ((phiDrift ℓ k ν p x / phiBallMinus k ν p lam x : ℝ) : EReal)) (cobounded (State 1)) := by
      refine Filter.le_limsup_of_frequently_le (Eventually.frequently ?_)
      filter_upwards [hev, eventually_lt_mul_rpow (d := 1) (inv_pos.mpr hK)
        (sub_pos.mpr (lt_trans hβ_lam hlam1)) M] with x hx hMx
      have hnorm_pos : 0 < ‖x‖ := by linarith [hx.1.1]
      have hxp : 0 < ‖x‖ ^ (p - 2 + 2 * β) := Real.rpow_pos_of_pos hnorm_pos _
      dsimp [k, ν]; rw [EReal.coe_le_coe_iff, (hgf hx).2.2.2.2, (hgf hx).2.1]
      refine hMx.le.trans ((le_of_eq ?_).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)))
      rw [show ‖x‖ ^ (1 - β) = ‖x‖ ^ (p - 1) * ‖x‖ ^ β / ‖x‖ ^ (p - 2 + 2 * β) by
        rw [← Real.rpow_add hnorm_pos, ← Real.rpow_sub hnorm_pos]; congr 1; ring]
      field_simp [hK.ne', hxp.ne']
    induction c using EReal.rec with
    | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe 0) (hfreq 0)
    | coe M => exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) (hfreq (M + 1))
    | top => exact absurd hc (lt_irrefl ⊤)
  · filter_upwards [hev, eventually_mul_rpow_le_rpow (inv_pos.mpr (by positivity : 0 < 2 * K))
        hηβ] with x hx hcmp
    have hnorm_pos : 0 < ‖x‖ := by linarith [hx.1.1]
    have hle : ‖x‖ ^ η ≤ 2 * K * ‖x‖ ^ β :=
      (inv_mul_le_iff₀ (by positivity : 0 < 2 * K)).mp hcmp
    dsimp [k, ν]
    rw [(hgf hx).2.2.2.2, hx.2.1, max_eq_right hle, mul_left_comm, ← Real.rpow_add hnorm_pos]

/-- **Repaired Example 2 generator upper bound** (`UnbddArxiv2025.tex:612-616`, eq. (L20)):
for every $\varepsilon > 0$, eventually as $\|x\| \to \infty$,
$$\mathcal{L} V(x) \le -p \|x\|^{p - 1}\left(\|x\|^\eta + (1 - \varepsilon)(1 - p) K^2
  \|x\|^{2\beta - 1}\right),$$
repairing the source paper's factor $\frac{1 - p}{2} K^2$ to $(1 - p) K^2$. -/
theorem example2_generator_bound {K β p η : ℝ} (hK : 0 < K) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp0 : 0 < p) (hp1 : p < 1) {ℓ : State 1 → State 1} {φ : State 1 → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ)
    (hℓ_cob : ∀ᶠ x in cobounded (State 1), ‖ℓ x‖ = ‖x‖ ^ η ∧ angleCos x (ℓ x) = -1) :
    let k : State 1 → State 1 → State 1 := fun x u ↦ ‖x‖ ^ β • u
    let ν : Measure (State 1) := Measure.dirac (!₂[K] : State 1) + Measure.dirac (!₂[-K] : State 1)
    ∀ ε > 0, ∀ᶠ x in cobounded (State 1),
      extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
        -p * ‖x‖ ^ (p - 1) * (‖x‖ ^ η + (1 - ε) * (1 - p) * K ^ 2 * ‖x‖ ^ (2 * β - 1)) := by
  intro k ν ε hε
  let lam := (β + 1) / 2; let ε₀ := ε * (1 - p) / (3 - p)
  have hβ_lam : β < lam := by dsimp [lam]; linarith
  have hlam1 : lam < 1 := by dsimp [lam]; linarith
  have hlem := lemma1_generator_upper_bound_asymptotic 0 k ν hφ hp0 hp1 (ζ := 0)
    (le_trans hβ0.le hβ_lam.le) hlam1
    (Eventually.of_forall fun x ↦ measurable_id.const_smul (‖x‖ ^ β))
    (Eventually.of_forall fun _ ↦ dirac_add_integrableOn _ _ _ _)
    (Eventually.of_forall fun _ ↦ dirac_add_integrableOn _ _ _ _)
    (Eventually.of_forall fun _ ↦ dirac_add_integrableOn _ _ _ _)
    ((example2_large_event hK hβ0 hβ_lam hlam1).mono fun x ⟨hx1, hx2, hx3, hx4⟩ ↦ by
      dsimp [k, ν]; rw [example2_drift_calc hK 0 hφ p hx1 hx2 (hx3.trans hx4)]; simp)
    ε₀ (div_pos (mul_pos hε (sub_pos.mpr hp1)) (by linarith))
  filter_upwards [example2_large_event hK hβ0 hβ_lam hlam1, hℓ_cob, hlem]
    with x ⟨hx1, hx2, hx3, hx4⟩ ⟨hℓn, hℓc⟩ hLx0
  have hnorm_pos : 0 < ‖x‖ := by linarith
  rcases example2_growth_formulas hK hx1 hx2 hx3 hx4 (ℓ := (0 : State 1 → State 1)) (p := p) with
    ⟨hbp, hbm, hbig, hlarge, _⟩
  have hsplit : extendedGenerator ℓ k ν (radialLyapunov φ p) x =
      fderiv ℝ (radialLyapunov φ p) x (ℓ x) + extendedGenerator 0 k ν (radialLyapunov φ p) x := by
    rw [extendedGenerator_def, extendedGenerator_def]; simp
  have hfd_ℓ : fderiv ℝ (radialLyapunov φ p) x (ℓ x) = -p * ‖x‖ ^ (p - 1) * ‖x‖ ^ η := by
    have hℓ_ne : ℓ x ≠ 0 := norm_ne_zero_iff.mp (hℓn ▸ (Real.rpow_pos_of_pos hnorm_pos _).ne')
    have hin := angleCos_eq_inner_div (norm_ne_zero_iff.mp hnorm_pos.ne') hℓ_ne
    rw [hℓn, hℓc, eq_div_iff (by positivity)] at hin
    rw [fderiv_radialLyapunov_of_one_lt_norm hφ p hx1, show inner ℝ x (ℓ x) = -(‖x‖ * ‖x‖ ^ η) by
      linarith, show p * ‖x‖ ^ (p - 2) * -(‖x‖ * ‖x‖ ^ η) =
      -p * (‖x‖ ^ ((p - 1) - 1) * ‖x‖) * ‖x‖ ^ η by ring_nf, rpow_sub_one_mul_self hnorm_pos]
  have hpow_b : ‖x‖ ^ (p - 1) * ‖x‖ ^ (2 * β - 1) = ‖x‖ ^ (p - 2 + 2 * β) := by
    rw [← Real.rpow_add hnorm_pos]; congr 1; ring
  dsimp [k, ν] at hLx0; rw [hbp, hbm, hbig, hlarge] at hLx0
  have hball_ub : extendedGenerator 0 k ν (radialLyapunov φ p) x ≤
      -p * ‖x‖ ^ (p - 1) * ((1 - ε) * (1 - p) * K ^ 2 * ‖x‖ ^ (2 * β - 1)) := hLx0.trans_eq
    (by rw [← hpow_b, show (1 - ε) * (1 - p) = -((1 + ε₀) + (1 - ε₀) * (p - 2)) by
      dsimp [ε₀]; field_simp [show 3 - p ≠ 0 by linarith]; ring]; ring)
  linarith [hsplit, hfd_ℓ, hball_ub]

/-- **Repaired Example 2, ball-dominant case** ($\eta \le 2\beta - 1$):
`SatisfiesGeneratorLyapunov` holds with rate $f(u) = C u^{(p - 2 + 2\beta)/p}$ for every
$0 < C < p (1 - p) K^2$. -/
theorem example2_lyapunov_ball_dominant {K β p η : ℝ} (hK : 0 < K) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hpη : 1 - p < η) (hη_le : η ≤ 2 * β - 1)
    {ℓ : State 1 → State 1} {φ : State 1 → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    (hℓ_cob : ∀ᶠ x in cobounded (State 1), ‖ℓ x‖ = ‖x‖ ^ η ∧ angleCos x (ℓ x) = -1)
    (hL_bdd : ∀ S : Set (State 1), IsCompact S →
      BddAbove (extendedGenerator ℓ (fun x u ↦ ‖x‖ ^ β • u)
        (Measure.dirac (!₂[K] : State 1) + Measure.dirac (!₂[-K] : State 1))
        (radialLyapunov φ p) '' S)) :
    ∀ C : ℝ, 0 < C → C < p * (1 - p) * K ^ 2 →
      ∃ C' > 0, SatisfiesGeneratorLyapunov ℓ (fun x u ↦ ‖x‖ ^ β • u)
        (Measure.dirac (!₂[K] : State 1) + Measure.dirac (!₂[-K] : State 1))
        (radialLyapunov φ p) (fun u ↦ C * u ^ ((p - 2 + 2 * β) / p)) C' := by
  intro C hC0 hC_lt
  let ε := 1 - C / (p * (1 - p) * K ^ 2); have hden : 0 < p * (1 - p) * K ^ 2 := by positivity
  have hC_eq : p * ((1 - ε) * (1 - p) * K ^ 2) = C := by dsimp [ε]; field_simp [hden.ne']; ring
  refine satisfiesGeneratorLyapunov_of_eventually_le_neg_mul_norm_rpow hφ hp0
    (by linarith) (by linarith) hC0 hL_bdd ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    example2_generator_bound hK hβ0 hβ1 hp0 hp1 hφ hℓ_cob ε
      (sub_pos.mpr ((div_lt_one hden).mpr hC_lt))] with x hx0 hLx
  have hpow : ‖x‖ ^ (p - 1) * ‖x‖ ^ (2 * β - 1) = ‖x‖ ^ (p - 2 + 2 * β) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  exact hLx.trans (by rw [← hC_eq, ← hpow]; nlinarith [show 0 ≤ p * ‖x‖ ^ (p - 1) by positivity,
    show 0 ≤ ‖x‖ ^ η by positivity])

/-- **Repaired Example 2, drift-dominant case** (covering $2\beta - 1 < \eta$, and in fact all
$1 - p < \eta$): `SatisfiesGeneratorLyapunov` holds with $f(u) = C u^{(p - 1 + \eta)/p}$ for
every $0 < C \le p$ when $\eta \le 1$, and with linear rate $f(u) = C u$ for every $C > 0$ when
$1 < \eta$. -/
theorem example2_lyapunov_drift_dominant {K β p η : ℝ} (hK : 0 < K) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hpη : 1 - p < η) {ℓ : State 1 → State 1} {φ : State 1 → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ)
    (hℓ_cob : ∀ᶠ x in cobounded (State 1), ‖ℓ x‖ = ‖x‖ ^ η ∧ angleCos x (ℓ x) = -1)
    (hL_bdd : ∀ S : Set (State 1), IsCompact S →
      BddAbove (extendedGenerator ℓ (fun x u ↦ ‖x‖ ^ β • u)
        (Measure.dirac (!₂[K] : State 1) + Measure.dirac (!₂[-K] : State 1))
        (radialLyapunov φ p) '' S)) :
    (η ≤ 1 → ∀ C : ℝ, 0 < C → C ≤ p → ∃ C' > 0,
      SatisfiesGeneratorLyapunov ℓ (fun x u ↦ ‖x‖ ^ β • u)
        (Measure.dirac (!₂[K] : State 1) + Measure.dirac (!₂[-K] : State 1))
        (radialLyapunov φ p) (fun u ↦ C * u ^ ((p - 1 + η) / p)) C') ∧
    (1 < η → ∀ C : ℝ, 0 < C → ∃ C' > 0,
      SatisfiesGeneratorLyapunov ℓ (fun x u ↦ ‖x‖ ^ β • u)
        (Measure.dirac (!₂[K] : State 1) + Measure.dirac (!₂[-K] : State 1))
        (radialLyapunov φ p) (fun u ↦ C * u) C') := by
  have hev_dr : ∀ᶠ x in cobounded (State 1), extendedGenerator ℓ (fun x u ↦ ‖x‖ ^ β • u)
      (Measure.dirac (!₂[K] : State 1) + Measure.dirac (!₂[-K] : State 1))
      (radialLyapunov φ p) x ≤ -p * ‖x‖ ^ (p - 1 + η) := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      example2_generator_bound hK hβ0 hβ1 hp0 hp1 hφ hℓ_cob (1 / 2) (by norm_num)] with x hx0 hLx
    have hxp_nn : 0 ≤ p * ‖x‖ ^ (p - 1) := by positivity
    have hball_nn : 0 ≤ (1 - (1 / 2 : ℝ)) * (1 - p) * K ^ 2 * ‖x‖ ^ (2 * β - 1) := by positivity
    rw [show -p * ‖x‖ ^ (p - 1 + η) = -p * ‖x‖ ^ (p - 1) * ‖x‖ ^ η by
      rw [mul_assoc, ← Real.rpow_add hx0]]; nlinarith
  refine ⟨fun hη1 C hC0 hCp ↦ satisfiesGeneratorLyapunov_of_eventually_le_neg_mul_norm_rpow hφ hp0
      (by linarith) (by linarith) hC0 hL_bdd (hev_dr.mono fun x hLx ↦ by
        linarith [mul_le_mul_of_nonneg_right (by linarith : -p ≤ -C)
          (Real.rpow_nonneg (norm_nonneg x) (p - 1 + η))]),
    fun hη1 C hC0 ↦ by
      simpa [div_self hp0.ne'] using satisfiesGeneratorLyapunov_of_eventually_le_neg_mul_norm_rpow
        hφ hp0 hp0 le_rfl hC0 hL_bdd (by
          filter_upwards [hev_dr, eventually_mul_rpow_le_rpow (div_pos hC0 hp0)
            (by linarith : p < p - 1 + η)] with x hLx hcmp
          have := mul_le_mul_of_nonneg_left hcmp hp0.le
          rw [← mul_assoc, mul_div_cancel₀ _ hp0.ne'] at this; linarith)⟩

/-- Concrete $C^\infty$ witness for Example 2 using `smoothFlatRadialBase 1` and
$\ell(x) = -\|x\|^{\eta - 1} x$, proving compact boundedness and all three Lyapunov regimes
under standard Lean axioms. -/
theorem example2_concrete_witness {K β p η : ℝ} (hK : 0 < K) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hpη : 1 - p < η) :
    let ℓ : State 1 → State 1 := fun x ↦ -(‖x‖ ^ (η - 1)) • x
    let k : State 1 → State 1 → State 1 := fun x u ↦ ‖x‖ ^ β • u
    let ν : Measure (State 1) := Measure.dirac (!₂[K] : State 1) + Measure.dirac (!₂[-K] : State 1)
    let V := radialLyapunov (smoothFlatRadialBase 1) p
    (∀ S : Set (State 1), IsCompact S → BddAbove (extendedGenerator ℓ k ν V '' S)) ∧
      (η ≤ 2 * β - 1 → ∀ C : ℝ, 0 < C → C < p * (1 - p) * K ^ 2 →
        ∃ C' > 0, SatisfiesGeneratorLyapunov ℓ k ν V
          (fun u ↦ C * u ^ ((p - 2 + 2 * β) / p)) C') ∧
      (η ≤ 1 → ∀ C : ℝ, 0 < C → C ≤ p →
        ∃ C' > 0, SatisfiesGeneratorLyapunov ℓ k ν V
          (fun u ↦ C * u ^ ((p - 1 + η) / p)) C') ∧
      (1 < η → ∀ C : ℝ, 0 < C →
        ∃ C' > 0, SatisfiesGeneratorLyapunov ℓ k ν V (fun u ↦ C * u) C') := by
  intro ℓ k ν V
  have hφ := isSmoothRadialLyapunovBase_smoothFlatRadialBase 1
  have hL_bdd : ∀ S : Set (State 1), IsCompact S → BddAbove (extendedGenerator ℓ k ν V '' S) :=
    smoothFlatRadialBase_extendedGenerator_bddAbove hp0
      (fun R hR ↦ ⟨R ^ η, fun x hx ↦ by
        by_cases hx0 : x = 0
        · simp [ℓ, hx0, Real.rpow_nonneg hR]
        · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          dsimp [ℓ]; rw [norm_smul, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _),
            rpow_sub_one_mul_self hnx]; exact Real.rpow_le_rpow hnx.le hx (by linarith)⟩)
      (fun R hR ↦ ⟨K * R ^ β, mul_nonneg hK.le (Real.rpow_nonneg hR _), fun x hx ↦ by
        have hle : K * ‖x‖ ^ β ≤ K * R ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg x) hx hβ0.le) hK.le
        rw [ae_iff]; simp [ν, k, not_le, (example2_atom_facts hK β x (abs_of_pos hK)).2,
          (example2_atom_facts hK β x ((abs_neg K).trans (abs_of_pos hK))).2, hle]⟩)
  have hℓ_cob : ∀ᶠ x in cobounded (State 1), ‖ℓ x‖ = ‖x‖ ^ η ∧ angleCos x (ℓ x) = -1 :=
    (tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ))).mono fun x hx0 ↦
      have hpow : 0 < ‖x‖ ^ (η - 1) := Real.rpow_pos_of_pos hx0 _
      ⟨by dsimp [ℓ]; rw [norm_smul, norm_neg, Real.norm_of_nonneg hpow.le,
          rpow_sub_one_mul_self hx0],
        by dsimp [ℓ]; rw [neg_smul, angleCos_neg_right, angleCos_smul_pos hpow,
          angleCos_self_of_ne_zero (norm_ne_zero_iff.mp hx0.ne')]⟩
  have hdd := example2_lyapunov_drift_dominant hK hβ0 hβ1 hp0 hp1 hpη hφ hℓ_cob hL_bdd
  exact ⟨hL_bdd, fun hη ↦ example2_lyapunov_ball_dominant hK hβ0 hβ1 hp0 hp1 hpη hη hφ hℓ_cob
    hL_bdd, hdd.1, hdd.2⟩

end Example2

section Example3

/-- By symmetry of $\nu$, the annulus integral in $\mathcal{L}^{drift}$ vanishes in Example 3,
so $\mathcal{L}^{drift} f(x) = 0$ for every $x$ and $f$. -/
theorem example3_driftGeneratorPart_eq_zero {d : ℕ} {β : ℝ} {ν : Measure (State d)}
    (hν_symm : Measure.map (-id) ν = ν) (U : State d → (State d →ₗᵢ[ℝ] State d))
    (f : State d → ℝ) (x : State d) :
    driftGeneratorPart 0 (fun x u ↦ ‖x‖ ^ β • U x u) ν f x = 0 := by
  let k : State d → State d → State d := fun x u ↦ ‖x‖ ^ β • U x u
  let S := puncturedState d ∩ jumpAnnulus k x 1 ‖x‖
  let e : State d ≃ᵐ State d := MeasurableEquiv.neg (State d)
  have hk_neg (u : State d) : k x (-u) = -(k x u) := by dsimp [k]; rw [map_neg, smul_neg]
  have hI : ∫ u in S, k x u ∂ν = -(∫ u in S, k x u ∂ν) := by
    nth_rw 1 [← hν_symm]; rw [show (-id : State d → State d) = ⇑e from rfl,
      setIntegral_map_equiv e (k x) S, show e ⁻¹' S = S by ext u; simp [S, e, hk_neg],
      ← integral_neg]; exact integral_congr_ae (Eventually.of_forall hk_neg)
  have hI0 : ∫ u in S, k x u ∂ν = 0 :=
    (smul_eq_zero.mp (show (2 : ℝ) • ∫ u in S, k x u ∂ν = 0 by
      rw [two_smul]; nth_rw 2 [hI]; exact add_neg_cancel _)).resolve_left two_ne_zero
  rw [driftGeneratorPart_def]; change fderiv ℝ f x (0 + ∫ u in S, k x u ∂ν) = 0
  rw [hI0, add_zero, map_zero]

private lemma example3_integrableOn_rpow {d : ℕ} {R β q : ℝ} (hq : 0 ≤ q)
    {ν : Measure (State d)} [IsFiniteMeasure ν] (hν_sphere : ∀ᵐ u ∂ν, ‖u‖ = R)
    (U : State d → (State d →ₗᵢ[ℝ] State d)) (x : State d) (S : Set (State d)) :
    IntegrableOn (fun u ↦ ‖‖x‖ ^ β • U x u‖ ^ q) S ν := by
  refine Integrable.mono' (integrableOn_const (C := (R * ‖x‖ ^ β) ^ q) (hs := measure_ne_top ν _))
    (((U x).continuous.const_smul (‖x‖ ^ β)).norm.rpow_const fun _ ↦
      Or.inr hq).measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae hν_sphere] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), LinearIsometry.norm_map, hu, mul_comm]

private lemma example3_eventually_constBall_lt {d : ℕ} [NeZero d] {β p lam C_ball ε : ℝ}
    {ν : Measure (State d)} (U : State d → (State d →ₗᵢ[ℝ] State d))
    (hC_ball : constBall (fun x u ↦ ‖x‖ ^ β • U x u) ν p lam = (C_ball : EReal)) (hε : 0 < ε) :
    ∀ᶠ x in cobounded (State d),
      phiBallPlus (fun x u ↦ ‖x‖ ^ β • U x u) ν p lam x /
        phiBallMinus (fun x u ↦ ‖x‖ ^ β • U x u) ν p lam x < C_ball + ε :=
  have : NeBot (cobounded (State d)) := cobounded_neBot
  (eventually_lt_of_limsup_lt (by rw [← constBall_def, hC_ball, EReal.coe_lt_coe_iff]; linarith)
    ).mono fun _ ↦ EReal.coe_lt_coe_iff.mp

/-- Exact growth formulas for Example 3 (`UnbddArxiv2025.tex:623-630`) eventually as
$\|x\| \to \infty$: $\phi^{big}(x) = \phi^{large}(x) = 0$, while
$\phi^{ball}_+(x) = \|x\|^{p - 2 + 2\beta} R^2 \nu(\mathbb{R}^d)$ and
$\phi^{ball}_-(x) = \|x\|^{p - 2 + 2\beta} R^2 \int \gamma_{x, U(x)u}^2\, \nu(du)$. -/
theorem example3_growth_formulas {d : ℕ} {R β lam p : ℝ} (hR : 0 < R)
    (hβ_lam : β < lam) (hlam1 : lam < 1) {ν : Measure (State d)}
    (hν_sphere : ∀ᵐ u ∂ν, ‖u‖ = R) (U : State d → (State d →ₗᵢ[ℝ] State d)) :
    let k : State d → State d → State d := fun x u ↦ ‖x‖ ^ β • U x u
    ∀ᶠ x in cobounded (State d),
      phiBig k ν p lam x = 0 ∧ phiLarge k ν p x = 0 ∧
      phiBallPlus k ν p lam x = ‖x‖ ^ (p - 2 + 2 * β) * R ^ 2 * ν.real Set.univ ∧
      phiBallMinus k ν p lam x =
        ‖x‖ ^ (p - 2 + 2 * β) * R ^ 2 * ∫ u, angleCos x (U x u) ^ 2 ∂ν := by
  intro k
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1),
    eventually_mul_rpow_le_rpow hR hβ_lam] with x hx1 hxR
  have hnorm_pos : 0 < ‖x‖ := by linarith
  have hlam_le : ‖x‖ ^ lam ≤ ‖x‖ := Real.rpow_le_self_of_one_le hx1.le hlam1.le
  have hae_norm : ∀ᵐ u ∂ν, ‖k x u‖ = R * ‖x‖ ^ β := hν_sphere.mono fun u hu ↦ by
    dsimp [k]; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hnorm_pos.le _),
      LinearIsometry.norm_map, hu, mul_comm]
  have hS_ball : ν.restrict (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) = ν :=
    (Measure.restrict_congr_set (eventuallyEqSet_univ.mpr (hν_sphere.mp (hae_norm.mono
      fun u hku hu ↦ ⟨mem_puncturedState_iff.mpr (norm_ne_zero_iff.mp (by rw [hu]; exact hR.ne')),
        mem_jumpBall_iff.mpr (by rw [hku]; exact hxR)⟩)))).trans Measure.restrict_univ
  have hpow : ‖x‖ ^ (p - 2) * (‖x‖ ^ β) ^ 2 = ‖x‖ ^ (p - 2 + 2 * β) := by
    rw [← Real.rpow_natCast (‖x‖ ^ β) 2, ← Real.rpow_mul hnorm_pos.le, Nat.cast_ofNat,
      ← Real.rpow_add hnorm_pos]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [phiBig_def, Measure.restrict_eq_zero.mpr (measure_eq_zero_of_ae_notMem (hae_norm.mono
      fun u hu hm ↦ by rw [Set.mem_inter_iff, mem_jumpAnnulus_iff, hu] at hm; linarith)),
      integral_zero_measure, mul_zero]
  · rw [phiLarge_def, Measure.restrict_eq_zero.mpr (measure_eq_zero_of_ae_notMem (hae_norm.mono
      fun u hu hm ↦ by
        rw [Set.mem_inter_iff, Set.mem_compl_iff, mem_jumpBall_iff, hu] at hm
        exact hm.2 (hxR.trans hlam_le))), integral_zero_measure]
  · rw [phiBallPlus_def, hS_ball, integral_congr_ae (g := fun _ : State d ↦ (R * ‖x‖ ^ β) ^ 2)
      (hae_norm.mono fun u hu ↦ by simp [hu]), integral_const, smul_eq_mul, ← hpow]; ring
  · rw [phiBallMinus_def, hS_ball, (integral_congr_ae (g := fun u ↦ ((‖x‖ ^ β) ^ 2 * R ^ 2) *
      angleCos x (U x u) ^ 2) (hae_norm.mono fun u hu ↦ by
        dsimp only; rw [hu]; dsimp [k]
        rw [angleCos_smul_pos (Real.rpow_pos_of_pos hnorm_pos _)]; ring)).trans
      (integral_const_mul _ _), ← hpow]; ring

/-- Under the spherical non-degeneracy assumption `I_lb ≤ ∫ u, angleCos x (U x u) ^ 2 ∂ν`
eventually, $1 \le C^{ball}$ automatically. -/
theorem example3_one_le_constBall {d : ℕ} [NeZero d] {R β lam p C_ball I_lb : ℝ}
    (hR : 0 < R) (hβ_lam : β < lam) (hlam1 : lam < 1)
    {ν : Measure (State d)} [IsFiniteMeasure ν] (hν_sphere : ∀ᵐ u ∂ν, ‖u‖ = R)
    (U : State d → (State d →ₗᵢ[ℝ] State d))
    (hC_ball : constBall (fun x u ↦ ‖x‖ ^ β • U x u) ν p lam = (C_ball : EReal))
    (hI_lb : 0 < I_lb)
    (hI_ev : ∀ᶠ x in cobounded (State d), I_lb ≤ ∫ u, angleCos x (U x u) ^ 2 ∂ν) :
    1 ≤ C_ball := by
  let k : State d → State d → State d := fun x u ↦ ‖x‖ ^ β • U x u
  have : NeBot (cobounded (State d)) := cobounded_neBot
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases ((example3_growth_formulas hR hβ_lam hlam1 hν_sphere U (p := p)).and
    (hI_ev.and ((example3_eventually_constBall_lt U hC_ball hε).and
      (tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1))))).exists with
    ⟨x, ⟨_, _, _, hbm⟩, hIx, hlt, hx1⟩
  have hbm_pos : 0 < phiBallMinus k ν p lam x := by
    rw [hbm]; exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (sq_pos_of_pos hR))
      (lt_of_lt_of_le hI_lb hIx)
  have hle : phiBallMinus k ν p lam x ≤ phiBallPlus k ν p lam x := by
    rw [phiBallMinus_def, phiBallPlus_def]
    refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (by dsimp [k]; simpa only [IntegrableOn, Real.rpow_two] using
        example3_integrableOn_rpow (q := 2) (by norm_num) hν_sphere U x _)
      (Eventually.of_forall fun u ↦ (mul_le_mul_of_nonneg_left ((sq_abs _).symm.trans_le
        (pow_le_one₀ (abs_nonneg _) (abs_angleCos_le_one x (k x u))))
        (sq_nonneg _)).trans_eq (mul_one _))) (Real.rpow_nonneg (norm_nonneg x) _)
  linarith [(one_le_div hbm_pos).mpr hle]

/-- **Repaired Example 3 Lyapunov ergodicity criterion** (`UnbddArxiv2025.tex:622-640`):
when $0 < p < \min(2 - C^{ball}, 1)$, $1 - p/2 < \beta < \lambda < 1$, and
$I_{lb} \le \int \gamma_{x, U(x)u}^2 \, \nu(du)$ eventually as $\|x\| \to \infty$,
the threshold $\frac{p}{2} R^2 (2 - p - C^{ball}) I_{lb}$ is strictly positive and
`SatisfiesGeneratorLyapunov` holds with $f(u) = C u^{(p - 2 + 2\beta)/p}$ for every
$0 < C < \frac{p}{2} R^2 (2 - p - C^{ball}) I_{lb}$. -/
theorem example3_lyapunov_ergodicity {d : ℕ} [NeZero d] {R β lam p C_ball I_lb : ℝ}
    (hR : 0 < R) (hβ_lam : β < lam) (hlam1 : lam < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hpβ : 1 - p / 2 < β)
    {ν : Measure (State d)} [IsFiniteMeasure ν] (hν_symm : Measure.map (-id) ν = ν)
    (hν_sphere : ∀ᵐ u ∂ν, ‖u‖ = R) (U : State d → (State d →ₗᵢ[ℝ] State d))
    {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    (hC_ball : constBall (fun x u ↦ ‖x‖ ^ β • U x u) ν p lam = (C_ball : EReal))
    (hp_lt : p < 2 - C_ball) (hI_lb : 0 < I_lb)
    (hI_ev : ∀ᶠ x in cobounded (State d), I_lb ≤ ∫ u, angleCos x (U x u) ^ 2 ∂ν)
    (hL_bdd : ∀ S : Set (State d), IsCompact S →
      BddAbove (extendedGenerator 0 (fun x u ↦ ‖x‖ ^ β • U x u) ν (radialLyapunov φ p) '' S)) :
    0 < (p / 2) * R ^ 2 * (2 - p - C_ball) * I_lb ∧
      ∀ C : ℝ, 0 < C → C < (p / 2) * R ^ 2 * (2 - p - C_ball) * I_lb →
        ∃ C' > 0, SatisfiesGeneratorLyapunov 0 (fun x u ↦ ‖x‖ ^ β • U x u) ν (radialLyapunov φ p)
          (fun u ↦ C * u ^ ((p - 2 + 2 * β) / p)) C' := by
  have hβ0 : 0 ≤ β := by linarith
  refine ⟨mul_pos (mul_pos (mul_pos (by linarith) (sq_pos_of_pos hR)) (by linarith)) hI_lb,
    fun C hC0 hC_lt ↦ ?_⟩
  let k : State d → State d → State d := fun x u ↦ ‖x‖ ^ β • U x u
  let g : ℝ → ℝ := fun ε ↦ (p / 2) * R ^ 2 * ((1 - ε) * (2 - p) - (1 + ε) * (C_ball + ε)) * I_lb
  rcases Metric.eventually_nhds_iff.mp (((by dsimp [g]; fun_prop : Continuous g).tendsto 0
      ).eventually (eventually_gt_nhds (by simpa [g] using hC_lt))) with ⟨r, hr, hball⟩
  set ε := min (r / 2) (1 / 2); have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hC_le_gε : C ≤ g ε := (hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]; linarith [min_le_left (r / 2) (1 / 2)])).le
  have hε_gap_pos : 0 < (1 - ε) * (2 - p) - (1 + ε) * (C_ball + ε) := by
    have hg_pos : 0 < g ε := lt_of_lt_of_le hC0 hC_le_gε; dsimp [g] at hg_pos
    nlinarith [show 0 < (p / 2) * R ^ 2 * I_lb by positivity]
  have hlem := lemma1_generator_upper_bound_asymptotic 0 k ν hφ hp0 hp1 (ζ := 0)
    (le_trans hβ0 hβ_lam.le) hlam1
    (Eventually.of_forall fun x ↦ ((U x).continuous.const_smul (‖x‖ ^ β)).measurable)
    (Eventually.of_forall fun x ↦ Integrable.mono'
      (integrableOn_const (C := R * ‖x‖ ^ β) (hs := measure_ne_top ν _))
      ((U x).continuous.const_smul (‖x‖ ^ β)).measurable.aestronglyMeasurable
      (ae_restrict_of_ae (hν_sphere.mono fun u hu ↦ by
        dsimp [k]; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
          LinearIsometry.norm_map, hu, mul_comm])))
    (Eventually.of_forall fun x ↦ (by
      dsimp [k]; simpa only [Real.rpow_two] using
        example3_integrableOn_rpow (q := 2) (by norm_num) hν_sphere U x _))
    (Eventually.of_forall fun x ↦ example3_integrableOn_rpow (q := p) hp0.le hν_sphere U x _)
    (Eventually.of_forall fun x ↦ (by
      dsimp [k]; rw [example3_driftGeneratorPart_eq_zero hν_symm U]; simp)) ε hε
  refine satisfiesGeneratorLyapunov_of_eventually_le_neg_mul_norm_rpow hφ hp0
    (by linarith) (by linarith [lt_trans hβ_lam hlam1]) hC0 hL_bdd ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1),
    example3_growth_formulas hR hβ_lam hlam1 hν_sphere U (p := p), hI_ev,
    example3_eventually_constBall_lt U hC_ball hε, hlem]
    with x hx1 ⟨hbig, hlarge, _, hbm⟩ hIx hcb hLx
  have hxp_pos : 0 < ‖x‖ ^ (p - 2 + 2 * β) := Real.rpow_pos_of_pos (by linarith) _
  have hbm_pos : 0 < phiBallMinus k ν p lam x := by
    rw [hbm]; exact mul_pos (mul_pos hxp_pos (sq_pos_of_pos hR)) (lt_of_lt_of_le hI_lb hIx)
  rw [hbig, hlarge] at hLx
  have h1 : extendedGenerator 0 k ν (radialLyapunov φ p) x ≤
      -(p / 2) * ((1 - ε) * (2 - p) - (1 + ε) * (C_ball + ε)) * phiBallMinus k ν p lam x := by
    linarith [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hbm_pos).mp hcb).le
      (by positivity : 0 ≤ (p / 2) * (1 + ε))]
  have h2 : g ε * ‖x‖ ^ (p - 2 + 2 * β) ≤
      (p / 2) * ((1 - ε) * (2 - p) - (1 + ε) * (C_ball + ε)) * phiBallMinus k ν p lam x := by
    rw [hbm, show g ε * ‖x‖ ^ (p - 2 + 2 * β) = (p / 2) * ((1 - ε) * (2 - p) - (1 + ε) *
        (C_ball + ε)) * (‖x‖ ^ (p - 2 + 2 * β) * R ^ 2 * I_lb) by dsimp [g]; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIx (by positivity))
      (mul_nonneg (by linarith) hε_gap_pos.le)
  linarith [mul_le_mul_of_nonneg_right hC_le_gε hxp_pos.le]

/-- Householder reflection aligning vectors of equal norm in `State d`. -/
noncomputable def householderAlign {d : ℕ} (e₀ u : State d) : State d →ₗᵢ[ℝ] State d :=
  (Submodule.reflection (ℝ ∙ (e₀ - u))ᗮ).toLinearIsometry

theorem householderAlign_def {d : ℕ} (e₀ u : State d) :
    householderAlign e₀ u = (Submodule.reflection (ℝ ∙ (e₀ - u))ᗮ).toLinearIsometry := by rfl

@[simp]
theorem householderAlign_apply {d : ℕ} (e₀ u v : State d) :
    householderAlign e₀ u v = Submodule.reflection (ℝ ∙ (e₀ - u))ᗮ v := by rfl

theorem householderAlign_apply_of_norm_eq {d : ℕ} {e₀ u : State d} (h : ‖e₀‖ = ‖u‖) :
    householderAlign e₀ u e₀ = u := by exact Submodule.reflection_sub h

/-- Concrete $d$-dimensional Householder witness for Example 3 (`UnbddArxiv2025.tex:622-640`):
for every dimension $d \ge 1$, radius $R > 0$, $p \in (0, 1)$, and $1 - p/2 < \beta < \lambda < 1$,
taking $\nu = \delta_{R e_0} + \delta_{-R e_0}$ and $U(x) = \text{householderAlign } e_0\, e_x$
yields $C^{ball} = 1$, $\int \gamma_{x, U(x)u}^2 d\nu = 2$ for $x \ne 0$, compact boundedness for
`smoothFlatRadialBase d`, and `SatisfiesGeneratorLyapunov` for every
$0 < C < \frac{p}{2} R^2 (1 - p) \cdot 2$. -/
theorem example3_householder_witness {d : ℕ} [NeZero d] {R β lam p : ℝ}
    (hR : 0 < R) (hβ_lam : β < lam) (hlam1 : lam < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hpβ : 1 - p / 2 < β) :
    let e₀ : State d := EuclideanSpace.single 0 (1 : ℝ)
    let U : State d → (State d →ₗᵢ[ℝ] State d) := fun x ↦ householderAlign e₀ (unitVec x)
    let k : State d → State d → State d := fun x u ↦ ‖x‖ ^ β • U x u
    let ν : Measure (State d) := Measure.dirac (R • e₀) + Measure.dirac (-(R • e₀))
    let V := radialLyapunov (smoothFlatRadialBase d) p
    IsFiniteMeasure ν ∧ Measure.map (-id) ν = ν ∧ (∀ᵐ u ∂ν, ‖u‖ = R) ∧
      (∀ x : State d, x ≠ 0 → ∫ u, angleCos x (U x u) ^ 2 ∂ν = 2) ∧
      ν.real Set.univ = 2 ∧ constBall k ν p lam = (1 : EReal) ∧
      (∀ S : Set (State d), IsCompact S → BddAbove (extendedGenerator 0 k ν V '' S)) ∧
      ∀ C : ℝ, 0 < C → C < (p / 2) * R ^ 2 * (1 - p) * 2 →
        ∃ C' > 0, SatisfiesGeneratorLyapunov 0 k ν V
          (fun u ↦ C * u ^ ((p - 2 + 2 * β) / p)) C' := by
  intro e₀ U k ν V
  have hβ0 : 0 ≤ β := by linarith
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hν_symm : Measure.map (-id) ν = ν := by
    let hm : Measurable (-id : State d → State d) := measurable_neg
    dsimp [ν]; rw [Measure.map_add _ _ hm, Measure.map_dirac' hm, Measure.map_dirac' hm]
    simp [add_comm]
  have hν_sphere : ∀ᵐ u ∂ν, ‖u‖ = R := by
    rw [ae_iff]; simp [ν, norm_smul, Real.norm_of_nonneg hR.le, he₀_norm, norm_neg]
  have hI : ∀ x : State d, x ≠ 0 → ∫ u, angleCos x (U x u) ^ 2 ∂ν = 2 := fun x hx ↦ by
    have hU_pos : U x (R • e₀) = R • unitVec x := by
      rw [map_smul]; exact congr_arg (R • ·)
        (householderAlign_apply_of_norm_eq (by rw [he₀_norm, norm_unitVec_of_ne_zero hx]))
    dsimp [ν]; rw [integral_add_measure (integrable_dirac eNorm_lt_top)
        (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac, map_neg, hU_pos,
      angleCos_neg_right, angleCos_smul_pos hR, unitVec_of_ne_zero hx,
      angleCos_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), angleCos_self_of_ne_zero hx]; norm_num
  have hν_real : ν.real Set.univ = 2 := by simp [ν, Measure.real_def]; norm_num
  have hC_ball : constBall k ν p lam = (1 : EReal) := by
    rw [constBall_def]; refine limsup_coe_eq_of_eventuallyEq ?_
    filter_upwards [example3_growth_formulas hR hβ_lam hlam1 hν_sphere U (p := p),
      tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1)] with x ⟨_, _, hbp, hbm⟩ hx1
    have : 0 < ‖x‖ ^ (p - 2 + 2 * β) := Real.rpow_pos_of_pos (by linarith) _
    rw [hbp, hbm, hν_real, hI x (norm_ne_zero_iff.mp (by linarith)), div_self (by positivity)]
  have hL_bdd : ∀ S : Set (State d), IsCompact S → BddAbove (extendedGenerator 0 k ν V '' S) :=
    smoothFlatRadialBase_extendedGenerator_bddAbove hp0 (fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
      (fun R₀ hR₀ ↦ ⟨R * R₀ ^ β, mul_nonneg hR.le (Real.rpow_nonneg hR₀ _), fun x hx ↦
        hν_sphere.mono fun u hu ↦ by
          dsimp [k]; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
            LinearIsometry.norm_map, hu, mul_comm]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg x) hx hβ0) hR.le⟩)
  exact ⟨inferInstance, hν_symm, hν_sphere, hI, hν_real, hC_ball, hL_bdd, fun C hC0 hC_lt ↦
    (example3_lyapunov_ergodicity hR hβ_lam hlam1 hp0 hp1 hpβ hν_symm hν_sphere U
      (isSmoothRadialLyapunovBase_smoothFlatRadialBase d) hC_ball (by linarith) (I_lb := 2)
      (by norm_num) ((tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)).mono
        fun x hx0 ↦ by rw [hI x (norm_ne_zero_iff.mp hx0.ne')]) hL_bdd).2 C hC0 (by linarith)⟩

end Example3
end Papers.arxiv_2409_01720
