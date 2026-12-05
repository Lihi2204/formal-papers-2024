module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v1, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Papers.arxiv_2406_06249.EffectiveActivity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Pressure, Stability Threshold, and Correlation Factor Asymptotics

Super-exponential series bounds $\sum_{k \ge j} e^{-r b^k}$, homogeneous correlation factors
$R_j$, partial pressures $p_j$, the thermodynamic pressure $p$, the stability threshold
$\theta^*$, and logarithmic asymptotics of effective activities and correlation factors for
homogeneous activities on hierarchical dyadic cubes, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_06249.summable_exp_neg_mul_zpow`,
  `Papers.arxiv_2406_06249.exp_neg_mul_zpow_le_tsum`,
  `Papers.arxiv_2406_06249.tsum_exp_neg_mul_zpow_le`,
  `Papers.arxiv_2406_06249.exp_neg_mul_zpow_subtype_bounds`: two-sided bounds on the
  super-exponential series $\sum_{k \ge j} e^{-r b^k}$.
* `Papers.arxiv_2406_06249.homCorrFactor`, `Papers.arxiv_2406_06249.partialPressureENNReal`,
  `Papers.arxiv_2406_06249.partialPressure`, `Papers.arxiv_2406_06249.pressureENNReal`,
  `Papers.arxiv_2406_06249.pressure`, `Papers.arxiv_2406_06249.stabilityThreshold`:
  homogeneous correlation factor, partial pressures, pressure, and stability threshold.
* `Papers.arxiv_2406_06249.two_zpow_neg_mul_log_partitionFn_eq_partialPressure`,
  `Papers.arxiv_2406_06249.tendsto_log_partitionFn_pressure`,
  `Papers.arxiv_2406_06249.effActivity_originCube_eq_mul_exp_neg_partialPressure`:
  finite-volume partition function logarithm identity, thermodynamic pressure limit, and
  exponential partial-pressure representation of $\widehat z_j$.
* `Papers.arxiv_2406_06249.pressureENNReal_lt_top_of_summable`,
  `Papers.arxiv_2406_06249.stabilityThreshold_le_pressure_of_summable`,
  `Papers.arxiv_2406_06249.tendsto_scale_mul_pressure_sub_partialPressure`,
  `Papers.arxiv_2406_06249.tendsto_homCorrFactor_zero`,
  `Papers.arxiv_2406_06249.limsup_log_effActivity_eq_sub`,
  `Papers.arxiv_2406_06249.limsup_log_homCorrFactor_eq_limsup_log_effActivity`,
  `Papers.arxiv_2406_06249.stabilityThreshold_sub_pressure_nonpos`: asymptotic analysis of
  $p - p_{j - 1}$, $\widehat z_j$, and $R_j$ under the homogeneous Gibbs summability conditions.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249v1`), Sections 2.3 (pressure $p$ and stability threshold
$\theta^*$ definitions and finiteness) and 3.3 (`lem:gamma-series-summand-equivalence` and
`lem:R-asymptotics-general`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open Filter Set
open scoped ENNReal NNReal Topology

section SuperExponentialSeries

private lemma exp_mul_log_intCast {b : ℝ} (hb : 0 < b) (n : ℤ) :
    Real.exp (Real.log b * (n : ℝ)) = b ^ n := by
  rw [← Real.rpow_def_of_pos hb, Real.rpow_intCast]

private lemma sum_range_exp_neg_mul_zpow_succ_le {r b : ℝ} (hr : 0 < r) (hb : 1 < b) (j : ℤ)
    (N : ℕ) :
    (∑ m ∈ Finset.range N, Real.exp (-r * b ^ (j + ((m + 1 : ℕ) : ℤ)))) ≤
      Real.exp (-r * b ^ j) / (r * Real.log b * b ^ j) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hbj : 0 < b ^ j := zpow_pos hb0 j
  set c : ℝ := r * Real.log b * b ^ j
  have hc : 0 < c := by positivity
  let u : ℝ → ℝ := fun x ↦ -r * Real.exp (Real.log b * x)
  let g : ℝ → ℝ := fun x ↦ -Real.exp (u x) / c
  let g' : ℝ → ℝ := fun x ↦ Real.exp (u x) * (Real.exp (Real.log b * x) / b ^ j)
  have hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have hu : HasDerivAt u (-r * (Real.exp (Real.log b * x) * Real.log b)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ Real.log b * y) (Real.log b * 1) x :=
        (hasDerivAt_id x).const_mul (Real.log b)
      rw [mul_one] at hlin
      exact hlin.exp.const_mul (-r)
    have hg0 : HasDerivAt g
        (-((Real.exp (u x) * (-r * (Real.exp (Real.log b * x) * Real.log b)))) / c) x :=
      (hu.exp.neg).div_const c
    refine hg0.congr_deriv ?_
    have hrl : r * Real.log b ≠ 0 := by positivity
    dsimp only [g', c]
    field_simp
  have hstep : ∀ m : ℕ, Real.exp (-r * b ^ (j + ((m + 1 : ℕ) : ℤ))) ≤
      g ((j : ℝ) + (m + 1 : ℕ)) - g ((j : ℝ) + m) := fun m ↦ by
    set a : ℝ := (j : ℝ) + m
    set b₁ : ℝ := (j : ℝ) + (m + 1 : ℕ)
    set K : ℝ := Real.exp (-r * b ^ (j + ((m + 1 : ℕ) : ℤ)))
    have hab : a ≤ b₁ := by dsimp [a, b₁]; push_cast; linarith
    let f : ℝ → ℝ := fun x ↦ g a + K * (x - a)
    have hf_deriv : ∀ x : ℝ, HasDerivAt f K x := fun x ↦
      ((((hasDerivAt_id x).sub_const a).const_mul K).const_add (g a)).congr_deriv (by ring)
    have hle_b : f b₁ ≤ g b₁ :=
      image_le_of_deriv_right_le_deriv_boundary
        (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hf_deriv x).hasDerivWithinAt)
        (by simp [f])
        (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hderiv x).hasDerivWithinAt)
        (fun ξ hξ ↦ by
          have hξ_ge : (j : ℝ) ≤ ξ := by
            have : (j : ℝ) ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
            exact this.trans hξ.1
          have hξ_le : ξ ≤ ((j + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
            have : b₁ = ((j + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by dsimp [b₁]; push_cast; ring
            exact hξ.2.le.trans_eq this
          have hf1 : K ≤ Real.exp (u ξ) := by
            dsimp only [K, u]
            rw [← exp_mul_log_intCast hb0 (j + ((m + 1 : ℕ) : ℤ))]
            refine Real.exp_le_exp.2 ?_
            have hexp : Real.exp (Real.log b * ξ) ≤
                Real.exp (Real.log b * ((j + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)) :=
              Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hξ_le hlog.le)
            nlinarith
          have hf2 : 1 ≤ Real.exp (Real.log b * ξ) / b ^ j := by
            rw [one_le_div hbj, ← exp_mul_log_intCast hb0 j]
            exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hξ_ge hlog.le)
          calc K = K * 1 := (mul_one _).symm
            _ ≤ Real.exp (u ξ) * (Real.exp (Real.log b * ξ) / b ^ j) :=
                mul_le_mul hf1 hf2 zero_le_one (Real.exp_pos _).le)
        (right_mem_Icc.2 hab)
    have hdiff : b₁ - a = 1 := by dsimp [a, b₁]; push_cast; ring
    dsimp only [f] at hle_b
    rw [hdiff, mul_one] at hle_b
    linarith
  calc (∑ m ∈ Finset.range N, Real.exp (-r * b ^ (j + ((m + 1 : ℕ) : ℤ))))
      ≤ ∑ m ∈ Finset.range N, (g ((j : ℝ) + (m + 1 : ℕ)) - g ((j : ℝ) + m)) :=
        Finset.sum_le_sum fun m _ ↦ hstep m
    _ = g ((j : ℝ) + N) - g ((j : ℝ) + (0 : ℕ)) :=
        Finset.sum_range_sub (fun m : ℕ ↦ g ((j : ℝ) + m)) N
    _ ≤ 0 - g (j : ℝ) := by
        rw [Nat.cast_zero, add_zero]
        have hg_nonpos : g ((j : ℝ) + N) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.exp_pos _).le) hc.le
        linarith
    _ = Real.exp (-r * b ^ j) / (r * Real.log b * b ^ j) := by
        dsimp only [g, u, c]
        rw [exp_mul_log_intCast hb0 j, zero_sub, neg_div, neg_neg]

private lemma sum_range_exp_neg_mul_zpow_le {r b : ℝ} (hr : 0 < r) (hb : 1 < b) (j : ℤ) (N : ℕ) :
    (∑ k ∈ Finset.range N, Real.exp (-r * b ^ (j + (k : ℤ)))) ≤
      Real.exp (-r * b ^ j) * (1 + 1 / (r * Real.log b * b ^ j)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hbj : 0 < b ^ j := zpow_pos hb0 j
  cases N with
  | zero =>
    rw [Finset.sum_range_zero]
    positivity
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero]
    have htail := sum_range_exp_neg_mul_zpow_succ_le hr hb j N
    linarith [show Real.exp (-r * b ^ j) * (1 + 1 / (r * Real.log b * b ^ j)) =
      Real.exp (-r * b ^ j) + Real.exp (-r * b ^ j) / (r * Real.log b * b ^ j) by ring]

/-- The super-exponential series `∑_{k ≥ 0} exp (-r * b ^ (j + k))` is summable for `r > 0`
and `b > 1`. -/
theorem summable_exp_neg_mul_zpow {r b : ℝ} (hr : 0 < r) (hb : 1 < b) (j : ℤ) :
    Summable (fun k : ℕ ↦ Real.exp (-r * b ^ (j + (k : ℤ)))) :=
  summable_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) (sum_range_exp_neg_mul_zpow_le hr hb j)

/-- Lower bound on the super-exponential tail series by its leading `k = 0` term. -/
theorem exp_neg_mul_zpow_le_tsum {r b : ℝ} (hr : 0 < r) (hb : 1 < b) (j : ℤ) :
    Real.exp (-r * b ^ j) ≤ ∑' k : ℕ, Real.exp (-r * b ^ (j + (k : ℤ))) := by
  simpa using (summable_exp_neg_mul_zpow hr hb j).le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le

/-- Upper bound on the super-exponential tail series `∑_{k ≥ 0} exp (-r * b ^ (j + k))`. -/
theorem tsum_exp_neg_mul_zpow_le {r b : ℝ} (hr : 0 < r) (hb : 1 < b) (j : ℤ) :
    (∑' k : ℕ, Real.exp (-r * b ^ (j + (k : ℤ)))) ≤
      Real.exp (-r * b ^ j) * (1 + 1 / (r * Real.log b * b ^ j)) :=
  (summable_exp_neg_mul_zpow hr hb j).tsum_le_of_sum_range_le
    (sum_range_exp_neg_mul_zpow_le hr hb j)

/-- Subtype-indexed two-sided bounds on `∑_{k ≥ j} exp (-r * b ^ k)` over `{k : ℤ // j ≤ k}`. -/
theorem exp_neg_mul_zpow_subtype_bounds {r b : ℝ} (hr : 0 < r) (hb : 1 < b) (j : ℤ) :
    Real.exp (-r * b ^ j) ≤ (∑' k : {k : ℤ // j ≤ k}, Real.exp (-r * b ^ k.1)) ∧
      (∑' k : {k : ℤ // j ≤ k}, Real.exp (-r * b ^ k.1)) ≤
        Real.exp (-r * b ^ j) * (1 + 1 / (r * Real.log b * b ^ j)) := by
  let e : ℕ ≃ {k : ℤ // j ≤ k} :=
    ⟨fun k ↦ ⟨j + k, by omega⟩, fun k ↦ (k.1 - j).toNat,
      fun k ↦ by dsimp; omega, fun ⟨k, hk⟩ ↦ Subtype.ext (by dsimp; omega)⟩
  have heq : (∑' k : {k : ℤ // j ≤ k}, Real.exp (-r * b ^ k.1)) =
      ∑' k : ℕ, Real.exp (-r * b ^ (j + (k : ℤ))) := by
    rw [← e.tsum_eq]; rfl
  rw [heq]
  exact ⟨exp_neg_mul_zpow_le_tsum hr hb j, tsum_exp_neg_mul_zpow_le hr hb j⟩

end SuperExponentialSeries

section DefinitionsAndBasicProperties

variable {d : ℕ} [NeZero d]

/-- Homogeneous scale-indexed correlation factor
`R_j = ∏'_{k : ℕ} (1 + effActivity z (originCube d (j + k))) - 1` in `ℝ≥0∞`. -/
noncomputable def homCorrFactor (z : HierCube d → ℝ≥0) (j : ℤ) : ℝ≥0∞ :=
  (∏' k : ℕ, (1 + (effActivity z (originCube d (j + (k : ℤ))) : ℝ≥0∞))) - 1

theorem homCorrFactor_def (z : HierCube d → ℝ≥0) (j : ℤ) :
    homCorrFactor z j =
      (∏' k : ℕ, (1 + (effActivity z (originCube d (j + (k : ℤ))) : ℝ≥0∞))) - 1 := by
  rw [homCorrFactor]

/-- Adding `1` to `homCorrFactor z j` recovers the ancestor-scale infinite product. -/
@[simp] theorem one_add_homCorrFactor (z : HierCube d → ℝ≥0) (j : ℤ) :
    1 + homCorrFactor z j =
      ∏' k : ℕ, (1 + (effActivity z (originCube d (j + (k : ℤ))) : ℝ≥0∞)) := by
  rw [homCorrFactor_def]
  exact add_tsub_cancel_of_le (one_le_tprod fun _ ↦ le_self_add)

/-- `homCorrFactor z` is antitone in the scale `j : ℤ`. -/
theorem homCorrFactor_antitone (z : HierCube d → ℝ≥0) : Antitone (homCorrFactor z) := by
  intro i j hij
  rw [homCorrFactor_def, homCorrFactor_def]
  refine tsub_le_tsub_right ?_ 1
  let m : ℕ := (j - i).toNat
  have hprod : ∏' k : ℕ, (1 + (effActivity z (originCube d (j + (k : ℤ))) : ℝ≥0∞)) =
      ∏' k : ℕ, (1 + (effActivity z (originCube d (i + ((k + m : ℕ) : ℤ))) : ℝ≥0∞)) :=
    tprod_congr fun k ↦ by rw [show j + (k : ℤ) = i + ((k + m : ℕ) : ℤ) by omega]
  rw [hprod]
  exact (ennreal_multipliable_of_one_le fun _ ↦ le_self_add).tprod_le_tprod_of_inj
    (fun k : ℕ ↦ k + m) (add_left_injective m) (fun _ _ ↦ le_self_add) (fun _ ↦ le_rfl)
    (ennreal_multipliable_of_one_le fun _ ↦ le_self_add)

/-- For a homogeneous activity `z`, the ancestor product over `blocksAbove B` equals
`1 + homCorrFactor z B.scale`. -/
theorem tprod_blocksAbove_eq_homCorrFactor {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    (B : HierCube d) :
    ∏' B' : blocksAbove B, (1 + (effActivity z B'.1 : ℝ≥0∞)) = 1 + homCorrFactor z B.scale := by
  rw [one_add_homCorrFactor, ← (blocksAboveEquivNat B).symm.tprod_eq]
  refine tprod_congr fun k ↦ congrArg (fun x : ℝ≥0 ↦ 1 + (x : ℝ≥0∞)) ?_
  exact hz.effActivity.eq_of_scale_eq (by simp [blocksAboveEquivNat_symm_apply])

/-- Extended-nonnegative-real partial pressure at scale `j : ℤ`:
`∑'_{k ≤ j} 2^{-d k} log (1 + effActivity z (originCube d k))`. -/
noncomputable def partialPressureENNReal (z : HierCube d → ℝ≥0) (j : ℤ) : ℝ≥0∞ :=
  ∑' k : {k : ℤ // k ≤ j},
    ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ) * k.1) *
      Real.log (1 + (effActivity z (originCube d k.1) : ℝ)))

theorem partialPressureENNReal_def (z : HierCube d → ℝ≥0) (j : ℤ) :
    partialPressureENNReal z j =
      ∑' k : {k : ℤ // k ≤ j},
        ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ) * k.1) *
          Real.log (1 + (effActivity z (originCube d k.1) : ℝ))) := by
  rw [partialPressureENNReal]

/-- Real-valued partial pressure `p_j = (partialPressureENNReal z j).toReal` at scale `j : ℤ`. -/
noncomputable def partialPressure (z : HierCube d → ℝ≥0) (j : ℤ) : ℝ :=
  (partialPressureENNReal z j).toReal

theorem partialPressure_def (z : HierCube d → ℝ≥0) (j : ℤ) :
    partialPressure z j = (partialPressureENNReal z j).toReal := by
  rw [partialPressure]

/-- Extended-nonnegative-real thermodynamic pressure
`∑'_{j : ℤ} 2^{-d j} log (1 + effActivity z (originCube d j))`. -/
noncomputable def pressureENNReal (z : HierCube d → ℝ≥0) : ℝ≥0∞ :=
  ∑' j : ℤ,
    ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ) * j) *
      Real.log (1 + (effActivity z (originCube d j) : ℝ)))

theorem pressureENNReal_def (z : HierCube d → ℝ≥0) :
    pressureENNReal z =
      ∑' j : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ) * j) *
          Real.log (1 + (effActivity z (originCube d j) : ℝ))) := by
  rw [pressureENNReal]

/-- Thermodynamic pressure `p = (pressureENNReal z).toEReal` in `EReal`. -/
noncomputable def pressure (z : HierCube d → ℝ≥0) : EReal :=
  (pressureENNReal z).toEReal

theorem pressure_def (z : HierCube d → ℝ≥0) :
    pressure z = (pressureENNReal z).toEReal := by
  rw [pressure]

/-- Stability threshold `θ^* = limsup_{j → ∞} 2^{-d j} log (z (originCube d j))` in `EReal`. -/
noncomputable def stabilityThreshold (z : HierCube d → ℝ≥0) : EReal :=
  Filter.limsup
    (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
      ENNReal.log (z (originCube d j) : ℝ≥0∞))
    Filter.atTop

omit [NeZero d] in
theorem stabilityThreshold_def (z : HierCube d → ℝ≥0) :
    stabilityThreshold z =
      Filter.limsup
        (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
          ENNReal.log (z (originCube d j) : ℝ≥0∞))
        Filter.atTop := by
  rw [stabilityThreshold]

private lemma filter_map_natCast_atTop :
    Filter.map (Nat.cast : ℕ → ℤ) Filter.atTop = Filter.atTop := by
  ext s
  simp only [Filter.mem_map, Filter.mem_atTop_sets, Set.mem_preimage]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨(N : ℤ), fun j hj ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M.toNat, fun n hn ↦ ?_⟩⟩
  · have hj0 : 0 ≤ j := le_trans (Nat.cast_nonneg N) hj
    simpa [Int.toNat_of_nonneg hj0] using hN j.toNat (by omega)
  · exact hM (n : ℤ) (by omega)

omit [NeZero d] in
/-- The stability threshold along `j : ℤ` coincides with the `limsup` along `j : ℕ`. -/
theorem stabilityThreshold_eq_limsup_nat (z : HierCube d → ℝ≥0) :
    stabilityThreshold z =
      Filter.limsup
        (fun j : ℕ ↦ (((2 : ℝ) ^ (-(d : ℤ) * (j : ℤ)) : ℝ) : EReal) *
          ENNReal.log (z (originCube d (j : ℤ)) : ℝ≥0∞))
        Filter.atTop := by
  rw [stabilityThreshold_def, ← filter_map_natCast_atTop]
  simp only [Filter.limsup, Filter.map_map, Function.comp_def]

end DefinitionsAndBasicProperties

section PartitionFunctionLogAndAsymptotics

variable {d : ℕ} [NeZero d]

private lemma ennreal_log_tprod_eq_coe_tsum {ι : Type*} {g : ι → ℝ≥0∞}
    (h1 : ∀ i, 1 ≤ g i) (hfin : ∀ i, g i ≠ ⊤) :
    ENNReal.log (∏' i, g i) =
      ((∑' i, ENNReal.ofReal (Real.log (g i).toReal) : ℝ≥0∞) : EReal) := by
  have hlog_eq : ∀ i, ENNReal.log (g i) =
      ((ENNReal.ofReal (Real.log (g i).toReal) : ℝ≥0∞) : EReal) := fun i ↦ by
    have hne0 : g i ≠ 0 := (zero_lt_one.trans_le (h1 i)).ne'
    have hto1 : 1 ≤ (g i).toReal := by
      simpa using ENNReal.toReal_mono (hfin i) (h1 i)
    have hlog_nonneg : 0 ≤ Real.log (g i).toReal := Real.log_nonneg hto1
    rw [ENNReal.log_pos_real hne0 (hfin i), EReal.coe_ennreal_ofReal, max_eq_left hlog_nonneg]
  have hfin_eq : ∀ F : Finset ι, ENNReal.log (∏ i ∈ F, g i) =
      ((∑ i ∈ F, ENNReal.ofReal (Real.log (g i).toReal) : ℝ≥0∞) : EReal) := by
    classical
    intro F; induction F using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ENNReal.log_mul_add, hlog_eq a, ih,
        EReal.coe_ennreal_add]
  have hhp : Tendsto (fun F : Finset ι ↦ ∏ i ∈ F, g i) atTop (𝓝 (∏' i, g i)) := by
    simpa only [HasProd, SummationFilter.unconditional_filter] using
      (ennreal_multipliable_of_one_le h1).hasProd
  have hlhs : Tendsto (fun F : Finset ι ↦ ENNReal.log (∏ i ∈ F, g i)) atTop
      (𝓝 (ENNReal.log (∏' i, g i))) :=
    (ENNReal.continuous_log.tendsto _).comp hhp
  have hhs : Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, ENNReal.ofReal (Real.log (g i).toReal)) atTop
      (𝓝 (∑' i, ENNReal.ofReal (Real.log (g i).toReal))) := by
    simpa only [HasSum, SummationFilter.unconditional_filter] using
      CompleteLattice.summable.hasSum
  have hrhs : Tendsto
      (fun F : Finset ι ↦ ((∑ i ∈ F, ENNReal.ofReal (Real.log (g i).toReal) : ℝ≥0∞) : EReal))
      atTop (𝓝 ((∑' i, ENNReal.ofReal (Real.log (g i).toReal) : ℝ≥0∞) : EReal)) :=
    EReal.tendsto_coe_ennreal.2 hhs
  simp_rw [hfin_eq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

private lemma tprod_blocksBelow_originCube_of_isHomogeneous {z : HierCube d → ℝ≥0}
    (hz : IsHomogeneous z) (j : ℤ) :
    ∏' B : blocksBelow (originCube d j), (1 + (effActivity z B.1 : ℝ≥0∞)) =
      ∏' k : {k : ℤ // k ≤ j},
        (1 + (effActivity z (originCube d k.1) : ℝ≥0∞)) ^ (2 ^ (d * (j - k.1).toNat)) := by
  let f : HierCube d → ℝ≥0∞ := fun B ↦ 1 + (effActivity z B : ℝ≥0∞)
  let slice (k : ℤ) : Finset (HierCube d) :=
    (truncBlocksBelow (originCube d j) k).filter (fun B ↦ B.scale = k)
  let S : Set ℤ := {k : ℤ | k ≤ j}
  have hunion : blocksBelow (originCube d j) = ⋃ k ∈ S, (slice k : Set (HierCube d)) := by
    ext B
    simp only [mem_blocksBelow, mem_iUnion₂, S, mem_ofPred_eq, Finset.mem_coe, slice,
      Finset.mem_filter, mem_truncBlocksBelow]
    refine ⟨fun hB ↦ ?_, fun ⟨_, _, ⟨hB, _⟩, _⟩ ↦ hB⟩
    have hs : B.scale ≤ j := (scale_le_of_le hB).trans_eq (originCube_scale d j)
    exact ⟨B.scale, hs, ⟨hB, le_rfl⟩, rfl⟩
  have hdisj : S.PairwiseDisjoint (fun k ↦ (slice k : Set (HierCube d))) :=
    fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.2 fun B h₁ h₂ ↦
      hne ((Finset.mem_filter.1 h₁).2.symm.trans (Finset.mem_filter.1 h₂).2)
  rw [tprod_congr_set_coe f hunion,
    ennreal_tprod_biUnion_of_one_le (f := f) (fun _ ↦ le_self_add) hdisj]
  refine tprod_congr fun k ↦ ?_
  rw [Finset.tprod_subtype' (slice k.1) f]
  have hconst : ∀ B ∈ slice k.1, f B = 1 + (effActivity z (originCube d k.1) : ℝ≥0∞) :=
    fun B hB ↦ congrArg (fun x : ℝ≥0 ↦ 1 + (x : ℝ≥0∞)) <|
      hz.effActivity.eq_of_scale_eq ((Finset.mem_filter.1 hB).2.trans (originCube_scale d k.1).symm)
  have hk : k.1 ≤ (originCube d j).scale := by
    simpa only [S, mem_ofPred_eq, originCube_scale] using k.2
  rw [Finset.prod_congr rfl hconst, Finset.prod_const,
    card_truncBlocksBelow_filter_scale (originCube d j) hk]
  simp only [originCube_scale]

private lemma ennreal_log_partitionFn_originCube_eq {z : HierCube d → ℝ≥0}
    (hz : IsHomogeneous z) {j : ℤ} (hfin : partitionFn z (originCube d j) < ⊤) :
    ENNReal.log (partitionFn z (originCube d j)) =
      ((ENNReal.ofReal ((2 : ℝ) ^ ((d : ℤ) * j)) * partialPressureENNReal z j : ℝ≥0∞) : EReal) := by
  rw [partitionFn_eq_tprod_of_lt_top hfin, tprod_blocksBelow_originCube_of_isHomogeneous hz j]
  let g : {k : ℤ // k ≤ j} → ℝ≥0∞ := fun k ↦
    (1 + (effActivity z (originCube d k.1) : ℝ≥0∞)) ^ (2 ^ (d * (j - k.1).toNat))
  have hg1 : ∀ k, 1 ≤ g k := fun _ ↦ one_le_pow₀ le_self_add
  have hgfin : ∀ k, g k ≠ ⊤ := fun _ ↦
    ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩)
  rw [ennreal_log_tprod_eq_coe_tsum hg1 hgfin, partialPressureENNReal_def, ← ENNReal.tsum_mul_left]
  refine congrArg ((↑) : ℝ≥0∞ → EReal) (tsum_congr fun k ↦ ?_)
  have htoReal : (g k).toReal =
      (1 + (effActivity z (originCube d k.1) : ℝ)) ^ (2 ^ (d * (j - k.1).toNat)) := by
    dsimp only [g]
    rw [ENNReal.toReal_pow, ← ENNReal.coe_one, ← ENNReal.coe_add, ENNReal.coe_toReal]
    rfl
  have hpow_eq : ((2 ^ (d * (j - k.1).toNat) : ℕ) : ℝ) =
      (2 : ℝ) ^ ((d : ℤ) * j) * (2 : ℝ) ^ (-(d : ℤ) * k.1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]
    refine congrArg ((2 : ℝ) ^ ·) ?_
    have hk : k.1 ≤ j := k.2
    push_cast
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ j - k.1)]
    ring
  rw [htoReal, Real.log_pow, hpow_eq, mul_assoc,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ ((d : ℤ) * j))]

/-- When `Ξ_{originCube d j}(z) < ⊤` for a homogeneous activity `z`, the partial pressure
`partialPressureENNReal z j` is finite. -/
theorem partialPressureENNReal_lt_top {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z) {j : ℤ}
    (hfin : partitionFn z (originCube d j) < ⊤) :
    partialPressureENNReal z j < ⊤ := by
  have hlog : ENNReal.log (partitionFn z (originCube d j)) < ⊤ := ENNReal.log_lt_top_iff.2 hfin
  rw [ennreal_log_partitionFn_originCube_eq hz hfin] at hlog
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hc_ne : ENNReal.ofReal ((2 : ℝ) ^ ((d : ℤ) * j)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [htop, ENNReal.mul_top hc_ne, EReal.coe_ennreal_top] at hlog
  exact lt_irrefl ⊤ hlog

/-- Exact finite-volume identity `2^{-d j} log Ξ_{[0, 2^j)^d}(z) = p_j` for homogeneous `z`. -/
theorem two_zpow_neg_mul_log_partitionFn_eq_partialPressure {z : HierCube d → ℝ≥0}
    (hz : IsHomogeneous z) {j : ℤ} (hfin : partitionFn z (originCube d j) < ⊤) :
    (2 : ℝ) ^ (-(d : ℤ) * j) * Real.log (partitionFn z (originCube d j)).toReal =
      partialPressure z j := by
  have hpfin : partialPressureENNReal z j < ⊤ := partialPressureENNReal_lt_top hz hfin
  have hlog := ennreal_log_partitionFn_originCube_eq hz hfin
  rw [ENNReal.log_pos_real (partitionFn_ne_zero z _) hfin.ne] at hlog
  have hrhs_ne : ENNReal.ofReal ((2 : ℝ) ^ ((d : ℤ) * j)) * partialPressureENNReal z j ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpfin.ne
  rw [← EReal.coe_ennreal_toReal hrhs_ne] at hlog
  have hreal : Real.log (partitionFn z (originCube d j)).toReal =
      (2 : ℝ) ^ ((d : ℤ) * j) * partialPressure z j := by
    have h1 := EReal.coe_injective hlog
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← partialPressure_def] at h1
  rw [hreal, ← mul_assoc, ← zpow_add₀ two_ne_zero]
  have hzero : -(d : ℤ) * j + (d : ℤ) * j = 0 := by ring
  rw [hzero, zpow_zero, one_mul]

/-- When all origin cubes have finite partition functions, `2^{-d j} log Ξ_{[0, 2^j)^d}(z)`
converges to `pressure z` as `j → ∞` in `EReal`. -/
theorem tendsto_log_partitionFn_pressure {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    (hfin : ∀ j : ℤ, partitionFn z (originCube d j) < ⊤) :
    Filter.Tendsto
      (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
        ENNReal.log (partitionFn z (originCube d j)))
      Filter.atTop (nhds (pressure z)) := by
  let a : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ) * k) * Real.log (1 + (effActivity z (originCube d k) : ℝ)))
  have hmono : Monotone (partialPressureENNReal z) := fun j₁ j₂ hj ↦ by
    rw [partialPressureENNReal_def, partialPressureENNReal_def]
    change (∑' k : ↑{k : ℤ | k ≤ j₁}, a k.1) ≤ ∑' k : ↑{k : ℤ | k ≤ j₂}, a k.1
    rw [tsum_subtype {k : ℤ | k ≤ j₁} a, tsum_subtype {k : ℤ | k ≤ j₂} a]
    exact tsum_le_tsum fun k ↦ Set.indicator_le_indicator_of_subset
      (fun _ hk ↦ le_trans hk hj) (fun _ ↦ zero_le) k
  have hsup : ⨆ j : ℤ, partialPressureENNReal z j = pressureENNReal z := by
    refine le_antisymm (iSup_le fun j ↦ ?_) ?_
    · rw [partialPressureENNReal_def, pressureENNReal_def]
      exact tsum_comp_le_tsum_of_injective Subtype.val_injective a
    · rw [pressureENNReal_def]
      change (∑' k : ℤ, a k) ≤ _
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ ?_
      let J : ℤ := (F.sup Int.natAbs : ℕ)
      refine le_iSup_of_le J ?_
      rw [partialPressureENNReal_def]
      change (∑ k ∈ F, a k) ≤ ∑' k : ↑{k : ℤ | k ≤ J}, a k.1
      rw [tsum_subtype {k : ℤ | k ≤ J} a]
      calc ∑ k ∈ F, a k
          = ∑ k ∈ F, ({k : ℤ | k ≤ J}).indicator a k := Finset.sum_congr rfl fun k hk ↦ by
              have hle : k.natAbs ≤ F.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hk
              exact (Set.indicator_of_mem (by simp only [mem_ofPred_eq, J]; omega) a).symm
        _ ≤ ∑' k : ℤ, ({k : ℤ | k ≤ J}).indicator a k := sum_le_tsum F
  have htend : Tendsto (fun j : ℤ ↦ (partialPressureENNReal z j : EReal)) atTop
      (𝓝 (pressure z)) := by
    rw [pressure_def, ← hsup]
    exact EReal.tendsto_coe_ennreal.2 (tendsto_atTop_iSup hmono)
  refine htend.congr fun j ↦ ?_
  have hpj : partialPressureENNReal z j ≠ ⊤ := (partialPressureENNReal_lt_top hz (hfin j)).ne
  rw [ENNReal.log_pos_real (partitionFn_ne_zero z _) (hfin j).ne, ← EReal.coe_mul,
    two_zpow_neg_mul_log_partitionFn_eq_partialPressure hz (hfin j), partialPressure_def,
    EReal.coe_ennreal_toReal hpj]

/-- Exponential partial-pressure representation
`effActivity z (originCube d j) = z_j * exp (-2^{d j} p_{j - 1})` for homogeneous activities
when `Ξ_{[0, 2^{j - 1})^d}(z) < ⊤`. -/
theorem effActivity_originCube_eq_mul_exp_neg_partialPressure {z : HierCube d → ℝ≥0}
    (hz : IsHomogeneous z) {j : ℤ} (hfin : partitionFn z (originCube d (j - 1)) < ⊤) :
    (effActivity z (originCube d j) : ℝ) =
      (z (originCube d j) : ℝ) *
        Real.exp (-(2 : ℝ) ^ ((d : ℤ) * j) * partialPressure z (j - 1)) := by
  have hcoe : (effActivity z (originCube d j) : ℝ≥0∞) =
      (z (originCube d j) : ℝ≥0∞) / (partitionFn z (originCube d (j - 1))) ^ (2 ^ d) := by
    rw [coe_effActivity, prod_children_partitionFn_of_isHomogeneous hz (originCube d j),
      originCube_scale]
  have htoReal := congrArg ENNReal.toReal hcoe
  simp only [ENNReal.coe_toReal, ENNReal.toReal_div, ENNReal.toReal_pow] at htoReal
  set X : ℝ := (partitionFn z (originCube d (j - 1))).toReal
  have hX_pos : 0 < X := ENNReal.toReal_pos (partitionFn_ne_zero z _) hfin.ne
  have hlogX : Real.log X = (2 : ℝ) ^ ((d : ℤ) * (j - 1)) * partialPressure z (j - 1) := by
    rw [← two_zpow_neg_mul_log_partitionFn_eq_partialPressure hz hfin, ← mul_assoc,
      ← zpow_add₀ two_ne_zero]
    have hzero : (d : ℤ) * (j - 1) + -(d : ℤ) * (j - 1) = 0 := by ring
    rw [hzero, zpow_zero, one_mul]
  have hX_pow : X ^ (2 ^ d) = Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * partialPressure z (j - 1)) := by
    conv_lhs => rw [← Real.exp_log hX_pos, ← Real.exp_nat_mul]
    rw [hlogX, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) d, ← mul_assoc,
      ← zpow_add₀ two_ne_zero]
    have hexp : (d : ℤ) + (d : ℤ) * (j - 1) = (d : ℤ) * j := by ring
    rw [hexp]
  rw [htoReal, hX_pow, div_eq_mul_inv, ← Real.exp_neg, neg_mul]

private lemma partitionFn_lt_top_of_summable {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    (h₁ : Summable (fun j : ℕ ↦ (2 : ℝ≥0) ^ (d * j) * z (originCube d (-(j : ℤ)))))
    (Λ : HierCube d) : partitionFn z Λ < ⊤ :=
  (partitionFn_lt_top_iff_summable z Λ).2 ((summable_blocksBelow_iff_of_isHomogeneous hz Λ).2 h₁)

private lemma tendsto_tsum_nat_add_real_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun n : ℕ ↦ ∑' m : ℕ, f (n + m)) atTop (𝓝 0) := by
  have heq : ∀ n : ℕ, (∑' m : ℕ, f (n + m)) = (∑' k : ℕ, f k) - ∑ k ∈ Finset.range n, f k :=
    fun n ↦ by
      have h := hf.sum_add_tsum_nat_add n
      have hcomm : (∑' i : ℕ, f (i + n)) = ∑' m : ℕ, f (n + m) :=
        tsum_congr fun m ↦ congrArg f (add_comm m n)
      linarith
  simp_rw [heq]
  have ht := (tendsto_const_nhds (x := ∑' k : ℕ, f k)).sub hf.hasSum.tendsto_sum_nat
  simpa only [sub_self] using ht

private lemma tendsto_tsum_nat_add_ennreal_zero {f : ℕ → ℝ≥0} (hf : Summable f) :
    Tendsto (fun n : ℕ ↦ ∑' m : ℕ, (f (n + m) : ℝ≥0∞)) atTop (𝓝 0) := by
  have hreal : Summable (fun k : ℕ ↦ (f k : ℝ)) := NNReal.summable_coe.2 hf
  have hsn : ∀ n : ℕ, Summable (fun m : ℕ ↦ f (n + m)) := fun n ↦
    NNReal.summable_coe.1 (((summable_nat_add_iff n).2 hreal).congr fun m ↦ by
      rw [add_comm m n])
  have ht_nn : Tendsto (fun n : ℕ ↦ ∑' m : ℕ, f (n + m)) atTop (𝓝 (0 : ℝ≥0)) := by
    rw [← NNReal.tendsto_coe, NNReal.coe_zero]
    have ht_r := tendsto_tsum_nat_add_real_zero hreal
    exact ht_r.congr fun n ↦ (NNReal.coe_tsum (f := fun m : ℕ ↦ f (n + m))).symm
  have ht_enn : Tendsto (fun n : ℕ ↦ ((∑' m : ℕ, f (n + m) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [ENNReal.coe_zero] using ENNReal.tendsto_coe.2 ht_nn
  exact ht_enn.congr fun n ↦ ENNReal.coe_tsum (hsn n)

/-- Under the homogeneous-scale summability hypotheses, `pressureENNReal z` is finite. -/
theorem pressureENNReal_lt_top_of_summable {z : HierCube d → ℝ≥0}
    (h₁ : Summable (fun j : ℕ ↦ (2 : ℝ≥0) ^ (d * j) * z (originCube d (-(j : ℤ)))))
    (h₂ : Summable (fun j : ℕ ↦ effActivity z (originCube d (j : ℤ)))) :
    pressureENNReal z < ⊤ := by
  let a : ℤ → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ) * j) * Real.log (1 + (effActivity z (originCube d j) : ℝ)))
  let S : Set ℤ := {j : ℤ | 0 ≤ j}
  have hsplit : pressureENNReal z =
      (∑' n : ℕ, a (n : ℤ)) + ∑' n : ℕ, a (-((n + 1 : ℕ) : ℤ)) := by
    have hpt : ∀ j : ℤ, a j = S.indicator a j + Sᶜ.indicator a j := fun j ↦ by
      by_cases hj : j ∈ S <;> simp [hj]
    rw [pressureENNReal_def]
    change (∑' j : ℤ, a j) = _
    conv_lhs => rw [show a = fun j ↦ S.indicator a j + Sᶜ.indicator a j from funext hpt]
    rw [tsum_add, ← tsum_subtype S a, ← tsum_subtype Sᶜ a]
    let e₁ : ℕ ≃ S :=
      ⟨fun n ↦ ⟨(n : ℤ), by simp [S]⟩,
       fun j ↦ j.1.toNat,
       Int.toNat_natCast,
       fun ⟨j, hj⟩ ↦ Subtype.ext (by simp only [S, mem_ofPred_eq] at hj; dsimp; omega)⟩
    let e₂ : ℕ ≃ (Sᶜ : Set ℤ) :=
      ⟨fun n ↦ ⟨-((n + 1 : ℕ) : ℤ), by simp only [S, mem_compl_iff, mem_ofPred_eq]; omega⟩,
       fun j ↦ (-j.1 - 1).toNat,
       fun n ↦ by dsimp; omega,
       fun ⟨j, hj⟩ ↦ Subtype.ext (by
         simp only [S, mem_compl_iff, mem_ofPred_eq] at hj; dsimp; omega)⟩
    rw [← e₁.tsum_eq, ← e₂.tsum_eq]; rfl
  rw [hsplit]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · have hle : ∀ n : ℕ, a (n : ℤ) ≤ (effActivity z (originCube d (n : ℤ)) : ℝ≥0∞) := fun n ↦ by
      dsimp only [a]
      set u : ℝ := (effActivity z (originCube d (n : ℤ)) : ℝ)
      have hu : 0 ≤ u := NNReal.coe_nonneg _
      have hlog : Real.log (1 + u) ≤ u := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u)]
      have hpow : (2 : ℝ) ^ (-(d : ℤ) * (n : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ one_le_two
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg d)) (Nat.cast_nonneg n))
      have hmul : (2 : ℝ) ^ (-(d : ℤ) * (n : ℤ)) * Real.log (1 + u) ≤ u :=
        (mul_le_of_le_one_left (Real.log_nonneg (by linarith)) hpow).trans hlog
      exact (ENNReal.ofReal_le_ofReal hmul).trans_eq ENNReal.ofReal_coe_nnreal
    exact (tsum_le_tsum hle).trans_lt
      (lt_top_iff_ne_top.2 (ENNReal.tsum_coe_ne_top_iff_summable.2 h₂))
  · have hle : ∀ n : ℕ, a (-((n + 1 : ℕ) : ℤ)) ≤
        ((2 : ℝ≥0) ^ (d * (n + 1)) * z (originCube d (-((n + 1 : ℕ) : ℤ))) : ℝ≥0∞) := fun n ↦ by
      dsimp only [a]
      set u : ℝ := (effActivity z (originCube d (-((n + 1 : ℕ) : ℤ))) : ℝ)
      set w : ℝ≥0 := (2 : ℝ≥0) ^ (d * (n + 1)) * z (originCube d (-((n + 1 : ℕ) : ℤ)))
      have hlog : Real.log (1 + u) ≤ (z (originCube d (-((n + 1 : ℕ) : ℤ))) : ℝ) := by
        have h1 : Real.log (1 + u) ≤ u := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u)]
        exact h1.trans (NNReal.coe_le_coe.2 (effActivity_le z _))
      have hpow : (2 : ℝ) ^ (-(d : ℤ) * -((n + 1 : ℕ) : ℤ)) =
          ((2 : ℝ≥0) ^ (d * (n + 1)) : ℝ) := by
        have hexp : -(d : ℤ) * -((n + 1 : ℕ) : ℤ) = ((d * (n + 1) : ℕ) : ℤ) := by push_cast; ring
        rw [hexp, zpow_natCast]; push_cast; rfl
      rw [hpow]
      have hmul : ((2 : ℝ≥0) ^ (d * (n + 1)) : ℝ) * Real.log (1 + u) ≤ (w : ℝ) := by
        dsimp only [w]; rw [NNReal.coe_mul]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
      exact (ENNReal.ofReal_le_ofReal hmul).trans_eq ENNReal.ofReal_coe_nnreal
    have hcomp : ∑' n : ℕ,
        ((2 : ℝ≥0) ^ (d * (n + 1)) * z (originCube d (-((n + 1 : ℕ) : ℤ))) : ℝ≥0∞) ≤
        ∑' k : ℕ, ((2 : ℝ≥0) ^ (d * k) * z (originCube d (-(k : ℤ))) : ℝ≥0∞) :=
      tsum_comp_le_tsum_of_injective Nat.succ_injective
        (fun k : ℕ ↦ ((2 : ℝ≥0) ^ (d * k) * z (originCube d (-(k : ℤ))) : ℝ≥0∞))
    exact ((tsum_le_tsum hle).trans hcomp).trans_lt
      (lt_top_iff_ne_top.2 (ENNReal.tsum_coe_ne_top_iff_summable.2 h₁))

/-- Under `IsHomogeneous z` and small-scale summability, `stabilityThreshold z ≤ pressure z`. -/
theorem stabilityThreshold_le_pressure_of_summable {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    (h₁ : Summable (fun j : ℕ ↦ (2 : ℝ≥0) ^ (d * j) * z (originCube d (-(j : ℤ))))) :
    stabilityThreshold z ≤ pressure z := by
  have hfin : ∀ j : ℤ, partitionFn z (originCube d j) < ⊤ := fun j ↦
    partitionFn_lt_top_of_summable hz h₁ (originCube d j)
  have hle : ∀ j : ℤ,
      (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) * ENNReal.log (z (originCube d j) : ℝ≥0∞) ≤
        (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) * ENNReal.log (partitionFn z (originCube d j)) :=
    fun j ↦ by
      have hc : (0 : EReal) ≤ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) :=
        EReal.coe_nonneg.2 (by positivity)
      have hz_le : (z (originCube d j) : ℝ≥0∞) ≤ partitionFn z (originCube d j) :=
        le_self_add.trans_eq (partitionFn_recurrence z (originCube d j)).symm
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hz_le) hc
  rw [stabilityThreshold_def, ← (tendsto_log_partitionFn_pressure hz hfin).limsup_eq]
  exact Filter.limsup_le_limsup (Eventually.of_forall hle)

/-- Under the homogeneous-scale summability hypotheses, `2^{d j} (p - p_{j - 1}) → 0` as `j → ∞`.
-/
theorem tendsto_scale_mul_pressure_sub_partialPressure {z : HierCube d → ℝ≥0}
    (h₁ : Summable (fun j : ℕ ↦ (2 : ℝ≥0) ^ (d * j) * z (originCube d (-(j : ℤ)))))
    (h₂ : Summable (fun j : ℕ ↦ effActivity z (originCube d (j : ℤ)))) :
    Filter.Tendsto
      (fun j : ℤ ↦ (2 : ℝ) ^ ((d : ℤ) * j) *
        ((pressureENNReal z).toReal - partialPressure z (j - 1)))
      Filter.atTop (nhds 0) := by
  have hpfin : pressureENNReal z < ⊤ := pressureENNReal_lt_top_of_summable h₁ h₂
  let a : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ) * k) * Real.log (1 + (effActivity z (originCube d k) : ℝ)))
  have hsplit : ∀ j : ℤ, pressureENNReal z =
      partialPressureENNReal z (j - 1) + ∑' m : ℕ, a (j + (m : ℤ)) := fun j ↦ by
    let S : Set ℤ := {k : ℤ | k ≤ j - 1}
    have hpt : ∀ k : ℤ, a k = S.indicator a k + Sᶜ.indicator a k := fun k ↦ by
      by_cases hk : k ∈ S <;> simp [hk]
    rw [pressureENNReal_def]
    change (∑' k : ℤ, a k) = _
    conv_lhs => rw [show a = fun k ↦ S.indicator a k + Sᶜ.indicator a k from funext hpt]
    rw [tsum_add, ← tsum_subtype S a, ← tsum_subtype Sᶜ a, partialPressureENNReal_def]
    refine congrArg (partialPressureENNReal z (j - 1) + ·) ?_
    let e : ℕ ≃ (Sᶜ : Set ℤ) :=
      ⟨fun m ↦ ⟨j + m, by simp only [S, mem_compl_iff, mem_ofPred_eq]; omega⟩,
       fun k ↦ (k.1 - j).toNat,
       fun m ↦ by dsimp; omega,
       fun ⟨k, hk⟩ ↦ Subtype.ext (by
         simp only [S, mem_compl_iff, mem_ofPred_eq] at hk; dsimp; omega)⟩
    rw [← e.tsum_eq]; rfl
  have hnonneg : ∀ j : ℤ,
      0 ≤ (2 : ℝ) ^ ((d : ℤ) * j) * ((pressureENNReal z).toReal - partialPressure z (j - 1)) :=
    fun j ↦ by
      have hle : partialPressureENNReal z (j - 1) ≤ pressureENNReal z := by
        rw [hsplit j]; exact le_self_add
      exact mul_nonneg (by positivity)
        (sub_nonneg.2 (partialPressure_def z (j - 1) ▸ ENNReal.toReal_mono hpfin.ne hle))
  have htoNat : Tendsto Int.toNat atTop atTop :=
    tendsto_atTop.2 fun N ↦ eventually_atTop.2 ⟨(N : ℤ), fun j hj ↦ by omega⟩
  have hreal_sum : Summable (fun k : ℕ ↦ (effActivity z (originCube d (k : ℤ)) : ℝ)) :=
    NNReal.summable_coe.2 h₂
  have hupper_tend : Tendsto
      (fun j : ℤ ↦ ∑' m : ℕ, (effActivity z (originCube d ((j.toNat + m : ℕ) : ℤ)) : ℝ))
      atTop (𝓝 0) :=
    (tendsto_tsum_nat_add_real_zero hreal_sum).comp htoNat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
    (Eventually.of_forall hnonneg) ?_
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with j hj0
  have hrem_eq : (pressureENNReal z).toReal - partialPressure z (j - 1) =
      (∑' m : ℕ, a (j + (m : ℤ))).toReal := by
    have hrem_lt : ∑' m : ℕ, a (j + (m : ℤ)) < ⊤ :=
      le_add_self.trans_lt ((hsplit j).symm ▸ hpfin)
    have hpart_lt : partialPressureENNReal z (j - 1) < ⊤ :=
      le_self_add.trans_lt ((hsplit j).symm ▸ hpfin)
    rw [hsplit j, partialPressure_def, ENNReal.toReal_add hpart_lt.ne hrem_lt.ne,
      add_sub_cancel_left]
  rw [hrem_eq]
  have hscale_mul : (2 : ℝ) ^ ((d : ℤ) * j) * (∑' m : ℕ, a (j + (m : ℤ))).toReal =
      (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((d : ℤ) * j)) * a (j + (m : ℤ))).toReal := by
    rw [ENNReal.tsum_mul_left, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [hscale_mul]
  have hterm : ∀ m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((d : ℤ) * j)) * a (j + (m : ℤ)) ≤
      (effActivity z (originCube d ((j.toNat + m : ℕ) : ℤ)) : ℝ≥0∞) := fun m ↦ by
    have hjm : j + (m : ℤ) = ((j.toNat + m : ℕ) : ℤ) := by omega
    dsimp only [a]; rw [hjm]
    set u : ℝ := (effActivity z (originCube d ((j.toNat + m : ℕ) : ℤ)) : ℝ)
    have hu0 : 0 ≤ u := NNReal.coe_nonneg _
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ ((d : ℤ) * j)), ← mul_assoc,
      ← zpow_add₀ two_ne_zero]
    have hexp : (d : ℤ) * j + -(d : ℤ) * ((j.toNat + m : ℕ) : ℤ) = -(d : ℤ) * (m : ℤ) := by
      have hj_eq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
      push_cast; rw [hj_eq]; ring
    rw [hexp]
    have hpow : (2 : ℝ) ^ (-(d : ℤ) * (m : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ one_le_two
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg d)) (Nat.cast_nonneg m))
    have hlog : Real.log (1 + u) ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u)]
    have hmul : (2 : ℝ) ^ (-(d : ℤ) * (m : ℤ)) * Real.log (1 + u) ≤ u :=
      (mul_le_of_le_one_left (Real.log_nonneg (by linarith)) hpow).trans hlog
    exact (ENNReal.ofReal_le_ofReal hmul).trans_eq ENNReal.ofReal_coe_nnreal
  have hsum_m : Summable (fun m : ℕ ↦ effActivity z (originCube d ((j.toNat + m : ℕ) : ℤ))) :=
    NNReal.summable_coe.1 (((summable_nat_add_iff j.toNat).2 hreal_sum).congr fun m ↦ by
      rw [add_comm m j.toNat])
  have hrhs_ne : ∑' m : ℕ, (effActivity z (originCube d ((j.toNat + m : ℕ) : ℤ)) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.tsum_coe_ne_top_iff_summable.2 hsum_m
  have hle_enn := ENNReal.toReal_mono hrhs_ne (tsum_le_tsum hterm)
  rwa [← ENNReal.coe_tsum hsum_m, ENNReal.coe_toReal, NNReal.coe_tsum] at hle_enn

/-- Under `hz` and ancestor effective-activity summability, `homCorrFactor z j < ⊤` for all `j`. -/
theorem homCorrFactor_lt_top_of_summable {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    (h₂ : Summable (fun j : ℕ ↦ effActivity z (originCube d (j : ℤ)))) (j : ℤ) :
    homCorrFactor z j < ⊤ := by
  have hsum : Summable (fun k : ℕ ↦ effActivity z (originCube d (j + (k : ℤ)))) := by
    have h := (summable_blocksAbove_effActivity_iff_scale_add_of_isHomogeneous hz
      (originCube d j)).1 ((summable_blocksAbove_effActivity_iff_of_isHomogeneous hz
        (originCube d j)).2 h₂)
    simpa only [originCube_scale] using h
  have hprod : ∏' k : ℕ, (1 + (effActivity z (originCube d (j + (k : ℤ))) : ℝ≥0∞)) < ⊤ :=
    (ennreal_tprod_one_add_coe_lt_top_iff_summable _).2 hsum
  rw [homCorrFactor_def]
  exact tsub_le_self.trans_lt hprod

/-- Under `hz` and ancestor effective-activity summability, `homCorrFactor z j → 0` as `j → ∞`. -/
theorem tendsto_homCorrFactor_zero {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    (h₂ : Summable (fun j : ℕ ↦ effActivity z (originCube d (j : ℤ)))) :
    Filter.Tendsto (fun j : ℤ ↦ homCorrFactor z j) Filter.atTop (nhds 0) := by
  have h0_fin : 1 + homCorrFactor z 0 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (homCorrFactor_lt_top_of_summable hz h₂ 0).ne⟩
  have htoNat : Tendsto Int.toNat atTop atTop :=
    tendsto_atTop.2 fun N ↦ eventually_atTop.2 ⟨(N : ℤ), fun j hj ↦ by omega⟩
  have htail_j : Tendsto
      (fun j : ℤ ↦ ∑' m : ℕ, (effActivity z (originCube d ((j.toNat + m : ℕ) : ℤ)) : ℝ≥0∞))
      atTop (𝓝 0) :=
    (tendsto_tsum_nat_add_ennreal_zero (f := fun k ↦ effActivity z (originCube d (k : ℤ))) h₂).comp
      htoNat
  have hprod_tend : Tendsto
      (fun j : ℤ ↦ (1 + homCorrFactor z 0) *
        ∑' m : ℕ, (effActivity z (originCube d ((j.toNat + m : ℕ) : ℤ)) : ℝ≥0∞))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul htail_j (Or.inr h0_fin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_tend
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with j hj0
  calc homCorrFactor z j
      ≤ (1 + homCorrFactor z j) *
          ∑' m : ℕ, (effActivity z (originCube d (j + (m : ℤ))) : ℝ≥0∞) := by
        rw [one_add_homCorrFactor]; nth_rw 1 [homCorrFactor_def]
        exact tprod_one_add_sub_one_le _
    _ ≤ (1 + homCorrFactor z 0) *
          ∑' m : ℕ, (effActivity z (originCube d ((j.toNat + m : ℕ) : ℤ)) : ℝ≥0∞) := by
        refine mul_le_mul' (by gcongr; exact homCorrFactor_antitone z hj0) ?_
        refine le_of_eq (tsum_congr fun m ↦ ?_)
        rw [show j + (m : ℤ) = ((j.toNat + m : ℕ) : ℤ) by omega]

private lemma ereal_coe_mul_add_coe_of_pos {c : ℝ} (hc : 0 < c) (x : EReal) (u : ℝ) :
    (c : EReal) * (x + (u : EReal)) = (c : EReal) * x + ((c * u : ℝ) : EReal) := by
  induction x with
  | bot =>
    rw [EReal.bot_add, EReal.coe_mul_bot_of_pos hc, EReal.bot_add]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, mul_add]
  | top =>
    rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hc, EReal.top_add_coe]

/-- Under the homogeneous Gibbs summability hypotheses,
`limsup_{j → ∞} 2^{-d j} log (effActivity z (originCube d j)) = stabilityThreshold z - pressure z`.
-/
theorem limsup_log_effActivity_eq_sub {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    (h₁ : Summable (fun j : ℕ ↦ (2 : ℝ≥0) ^ (d * j) * z (originCube d (-(j : ℤ)))))
    (h₂ : Summable (fun j : ℕ ↦ effActivity z (originCube d (j : ℤ)))) :
    Filter.limsup
      (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
        ENNReal.log (effActivity z (originCube d j) : ℝ≥0∞))
      Filter.atTop = stabilityThreshold z - pressure z := by
  have hpfin : pressureENNReal z < ⊤ := pressureENNReal_lt_top_of_summable h₁ h₂
  have hfin : ∀ j : ℤ, partitionFn z (originCube d j) < ⊤ := fun j ↦
    partitionFn_lt_top_of_summable hz h₁ (originCube d j)
  let A : ℤ → EReal := fun j ↦
    (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) * ENNReal.log (z (originCube d j) : ℝ≥0∞)
  let B : ℤ → EReal := fun j ↦ ((-partialPressure z (j - 1) : ℝ) : EReal)
  have hpt : ∀ j : ℤ,
      (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
        ENNReal.log (effActivity z (originCube d j) : ℝ≥0∞) = A j + B j := fun j ↦ by
    have heff := effActivity_originCube_eq_mul_exp_neg_partialPressure hz (hfin (j - 1))
    have heff_enn : (effActivity z (originCube d j) : ℝ≥0∞) =
        (z (originCube d j) : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-(2 : ℝ) ^ ((d : ℤ) * j) * partialPressure z (j - 1))) := by
      rw [← ENNReal.ofReal_coe_nnreal, heff, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal]
    rw [heff_enn, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
      ereal_coe_mul_add_coe_of_pos (by positivity)]
    refine congrArg (A j + ·) (congrArg ((↑) : ℝ → EReal) ?_)
    rw [← mul_assoc, mul_neg, ← zpow_add₀ two_ne_zero]
    have hzero : -(d : ℤ) * j + (d : ℤ) * j = 0 := by ring
    rw [hzero, zpow_zero, neg_one_mul]
  have htend_sub : Tendsto (fun j : ℤ ↦ j - 1) atTop atTop :=
    tendsto_atTop.2 fun N ↦ eventually_atTop.2 ⟨N + 1, fun j hj ↦ by omega⟩
  have htend_part_enn : Tendsto (fun j : ℤ ↦ partialPressureENNReal z (j - 1)) atTop
      (𝓝 (pressureENNReal z)) := by
    have h : Tendsto (partialPressureENNReal z) atTop (𝓝 (pressureENNReal z)) := by
      rw [← EReal.tendsto_coe_ennreal, ← pressure_def]
      refine (tendsto_log_partitionFn_pressure hz hfin).congr fun j ↦ ?_
      have hpj : partialPressureENNReal z j ≠ ⊤ := (partialPressureENNReal_lt_top hz (hfin j)).ne
      rw [ENNReal.log_pos_real (partitionFn_ne_zero z _) (hfin j).ne, ← EReal.coe_mul,
        two_zpow_neg_mul_log_partitionFn_eq_partialPressure hz (hfin j), partialPressure_def,
        EReal.coe_ennreal_toReal hpj]
    exact h.comp htend_sub
  have htend_part : Tendsto (fun j : ℤ ↦ partialPressure z (j - 1)) atTop
      (𝓝 (pressureENNReal z).toReal) := by
    simp_rw [partialPressure_def]
    exact (ENNReal.tendsto_toReal hpfin.ne).comp htend_part_enn
  have htend_B : Tendsto B atTop (𝓝 ((-(pressureENNReal z).toReal : ℝ) : EReal)) :=
    EReal.tendsto_coe.2 htend_part.neg
  have hp_eq : pressure z = ((pressureENNReal z).toReal : EReal) := by
    rw [pressure_def, EReal.coe_ennreal_toReal hpfin.ne]
  simp_rw [hpt]
  have hle1 : Filter.limsup (fun j ↦ A j + B j) atTop ≤
      Filter.limsup A atTop + Filter.limsup B atTop :=
    EReal.limsup_add_le (Or.inr (by rw [htend_B.limsup_eq]; exact EReal.coe_ne_top _))
      (Or.inr (by rw [htend_B.limsup_eq]; exact EReal.coe_ne_bot _))
  have hle2 : Filter.limsup A atTop + Filter.liminf B atTop ≤
      Filter.limsup (fun j ↦ A j + B j) atTop := EReal.le_limsup_add
  rw [htend_B.limsup_eq] at hle1
  rw [htend_B.liminf_eq] at hle2
  rw [le_antisymm hle1 hle2, ← stabilityThreshold_def, hp_eq, EReal.coe_neg]
  rfl

/-- Under `IsHomogeneous z` and positive-scale effective-activity summability,
`2^{-d j} log (homCorrFactor z j)` and `2^{-d j} log (effActivity z (originCube d j))` have the
same `limsup` as `j → ∞`. -/
theorem limsup_log_homCorrFactor_eq_limsup_log_effActivity {z : HierCube d → ℝ≥0}
    (hz : IsHomogeneous z)
    (h₂ : Summable (fun j : ℕ ↦ effActivity z (originCube d (j : ℤ)))) :
    Filter.limsup
      (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) * ENNReal.log (homCorrFactor z j))
      Filter.atTop =
    Filter.limsup
      (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
        ENNReal.log (effActivity z (originCube d j) : ℝ≥0∞))
      Filter.atTop := by
  set uR : ℤ → EReal := fun j ↦
    (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) * ENNReal.log (homCorrFactor z j)
  set uz : ℤ → EReal := fun j ↦
    (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
      ENNReal.log (effActivity z (originCube d j) : ℝ≥0∞)
  refine le_antisymm ?_ ?_
  · have hLR_le_zero : Filter.limsup uR atTop ≤ 0 := by
      have hev : ∀ᶠ j : ℤ in atTop, homCorrFactor z j < 1 :=
        (tendsto_homCorrFactor_zero hz h₂).eventually (gt_mem_nhds zero_lt_one)
      rw [← Filter.limsup_const (f := (atTop : Filter ℤ)) (0 : EReal)]
      refine Filter.limsup_le_limsup (hev.mono fun j hj ↦ ?_)
      have hlog : ENNReal.log (homCorrFactor z j) ≤ 0 := ENNReal.log_le_zero_iff.2 hj.le
      exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (by positivity)) hlog
    by_contra hnot
    rw [not_le] at hnot
    have hLR_lt_top : Filter.limsup uR atTop < ⊤ := hLR_le_zero.trans_lt (EReal.coe_lt_top 0)
    have hLR_ne_bot : Filter.limsup uR atTop ≠ ⊥ := (bot_le.trans_lt hnot).ne'
    set a : ℝ := (Filter.limsup uR atTop).toReal
    have ha_eq : (a : EReal) = Filter.limsup uR atTop := EReal.coe_toReal hLR_lt_top.ne hLR_ne_bot
    have ha_nonpos : a ≤ 0 := EReal.coe_le_coe_iff.1 (ha_eq.trans_le hLR_le_zero)
    have hex_r : ∃ r : ℝ, 0 < r ∧ Filter.limsup uz atTop < (-r : EReal) ∧
        (-r : EReal) < (a : EReal) := by
      rcases eq_or_ne (Filter.limsup uz atTop) ⊥ with hbot | hnbot
      · refine ⟨-a + 1, by linarith, ?_, ?_⟩
        · rw [hbot, ← EReal.coe_neg]; exact EReal.bot_lt_coe _
        · rw [← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.2 (by linarith)
      · have huz_lt_top : Filter.limsup uz atTop < ⊤ := hnot.trans hLR_lt_top
        set c : ℝ := (Filter.limsup uz atTop).toReal
        have hc_eq : (c : EReal) = Filter.limsup uz atTop := EReal.coe_toReal huz_lt_top.ne hnbot
        have hca : c < a := EReal.coe_lt_coe_iff.1 (hc_eq.trans_lt (hnot.trans_eq ha_eq.symm))
        refine ⟨-(c + a) / 2, by linarith, ?_, ?_⟩
        · rw [← hc_eq, ← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.2 (by linarith)
        · rw [← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.2 (by linarith)
    obtain ⟨r, hr, huz_lt, hr_lt_a⟩ := hex_r
    let b : ℝ := (2 : ℝ) ^ d
    have hb : 1 < b := one_lt_pow₀ one_lt_two (NeZero.ne d)
    have hb0 : 0 < b := zero_lt_one.trans hb
    have hlogb : 0 < Real.log b := Real.log_pos hb
    have hev_z : ∀ᶠ k : ℤ in atTop,
        (effActivity z (originCube d k) : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-r * b ^ k)) := by
      refine (eventually_lt_of_limsup_lt huz_lt).mono fun k hk ↦ ?_
      by_cases hx : effActivity z (originCube d k) = 0
      · simp [hx]
      · dsimp only [uz] at hk
        rw [ENNReal.log_of_nnreal hx, ← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_lt_coe_iff] at hk
        have hbk : b ^ k = (2 : ℝ) ^ ((d : ℤ) * k) := by
          dsimp only [b]; rw [← zpow_natCast (2 : ℝ) d, ← zpow_mul]
        have hlog_lt : Real.log (effActivity z (originCube d k) : ℝ) < -r * b ^ k := by
          have hpos : 0 < b ^ k := zpow_pos hb0 k
          have hmul := mul_lt_mul_of_pos_left hk hpos
          rw [hbk, ← mul_assoc, ← zpow_add₀ two_ne_zero] at hmul
          have hzero : (d : ℤ) * k + -(d : ℤ) * k = 0 := by ring
          rw [hzero, zpow_zero, one_mul, ← hbk] at hmul
          linarith
        have hexp_le : (effActivity z (originCube d k) : ℝ) ≤ Real.exp (-r * b ^ k) := by
          have hx_pos : 0 < (effActivity z (originCube d k) : ℝ) :=
            NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx)
          exact (Real.exp_log hx_pos).symm.le.trans (Real.exp_le_exp.2 hlog_lt.le)
        exact ENNReal.ofReal_coe_nnreal.symm.le.trans (ENNReal.ofReal_le_ofReal hexp_le)
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 hev_z
    have hR0_lt : homCorrFactor z 0 < ⊤ := homCorrFactor_lt_top_of_summable hz h₂ 0
    set C : ℝ := (1 + (homCorrFactor z 0).toReal) * (1 + 1 / (r * Real.log b))
    have hC_pos : 0 < C := by positivity
    have hbound : ∀ᶠ j : ℤ in atTop,
        uR j ≤ (((2 : ℝ) ^ (-(d : ℤ) * j) * Real.log C + (-r) : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop (max J₀ 0)] with j hj
      have hjJ : J₀ ≤ j := (le_max_left J₀ 0).trans hj
      have hj0 : 0 ≤ j := (le_max_right J₀ 0).trans hj
      have hbj1 : 1 ≤ b ^ j := one_le_zpow₀ hb.le hj0
      have htsum_le : ∑' m : ℕ, (effActivity z (originCube d (j + (m : ℤ))) : ℝ≥0∞) ≤
          ENNReal.ofReal (Real.exp (-r * b ^ j) * (1 + 1 / (r * Real.log b))) := by
        calc ∑' m : ℕ, (effActivity z (originCube d (j + (m : ℤ))) : ℝ≥0∞)
            ≤ ∑' m : ℕ, ENNReal.ofReal (Real.exp (-r * b ^ (j + (m : ℤ)))) :=
              tsum_le_tsum fun m ↦ hJ₀ (j + m) (by omega)
          _ = ENNReal.ofReal (∑' m : ℕ, Real.exp (-r * b ^ (j + (m : ℤ)))) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
                (summable_exp_neg_mul_zpow hr hb j)).symm
          _ ≤ ENNReal.ofReal (Real.exp (-r * b ^ j) * (1 + 1 / (r * Real.log b * b ^ j))) :=
              ENNReal.ofReal_le_ofReal (tsum_exp_neg_mul_zpow_le hr hb j)
          _ ≤ ENNReal.ofReal (Real.exp (-r * b ^ j) * (1 + 1 / (r * Real.log b))) := by
              refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
              have hden : r * Real.log b ≤ r * Real.log b * b ^ j :=
                le_mul_of_one_le_right (by positivity) hbj1
              exact add_le_add_right (one_div_le_one_div_of_le (by positivity) hden) 1
      have h1R0 : 1 + homCorrFactor z 0 = ENNReal.ofReal (1 + (homCorrFactor z 0).toReal) := by
        rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal hR0_lt.ne]
      have hRj_le : homCorrFactor z j ≤ ENNReal.ofReal (C * Real.exp (-r * b ^ j)) := by
        calc homCorrFactor z j
            ≤ (1 + homCorrFactor z j) *
                ∑' m : ℕ, (effActivity z (originCube d (j + (m : ℤ))) : ℝ≥0∞) := by
              rw [one_add_homCorrFactor]; nth_rw 1 [homCorrFactor_def]
              exact tprod_one_add_sub_one_le _
          _ ≤ (1 + homCorrFactor z 0) *
                ENNReal.ofReal (Real.exp (-r * b ^ j) * (1 + 1 / (r * Real.log b))) :=
              mul_le_mul' (by gcongr; exact homCorrFactor_antitone z hj0) htsum_le
          _ = ENNReal.ofReal (C * Real.exp (-r * b ^ j)) := by
              rw [h1R0, ← ENNReal.ofReal_mul (by positivity)]
              exact congrArg ENNReal.ofReal (by dsimp [C]; ring)
      have hlog_le : ENNReal.log (homCorrFactor z j) ≤
          ((Real.log C + (-r * b ^ j) : ℝ) : EReal) := by
        calc ENNReal.log (homCorrFactor z j)
            ≤ ENNReal.log (ENNReal.ofReal (C * Real.exp (-r * b ^ j))) :=
              ENNReal.log_monotone hRj_le
          _ = ((Real.log C + (-r * b ^ j) : ℝ) : EReal) := by
              rw [ENNReal.log_ofReal_of_pos (mul_pos hC_pos (Real.exp_pos _)),
                Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      dsimp only [uR]
      calc (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) * ENNReal.log (homCorrFactor z j)
          ≤ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
              ((Real.log C + (-r * b ^ j) : ℝ) : EReal) :=
            mul_le_mul_of_nonneg_left hlog_le (EReal.coe_nonneg.2 (by positivity))
        _ = (((2 : ℝ) ^ (-(d : ℤ) * j) * Real.log C + (-r) : ℝ) : EReal) := by
            rw [← EReal.coe_mul]
            refine congrArg ((↑) : ℝ → EReal) ?_
            have hbj_eq : b ^ j = (2 : ℝ) ^ ((d : ℤ) * j) := by
              dsimp only [b]; rw [← zpow_natCast (2 : ℝ) d, ← zpow_mul]
            rw [mul_add, hbj_eq, mul_comm (-r), ← mul_assoc, ← zpow_add₀ two_ne_zero]
            have hzero : -(d : ℤ) * j + (d : ℤ) * j = 0 := by ring
            rw [hzero, zpow_zero, one_mul]
    have htend_rhs : Tendsto
        (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) * Real.log C + (-r) : ℝ) : EReal))
        atTop (𝓝 (-r : EReal)) := by
      rw [← EReal.coe_neg]
      refine EReal.tendsto_coe.2 ?_
      have htoNat : Tendsto Int.toNat atTop atTop :=
        tendsto_atTop.2 fun N ↦ eventually_atTop.2 ⟨(N : ℤ), fun j hj ↦ by omega⟩
      have hpow0 : Tendsto (fun n : ℕ ↦ (b⁻¹) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)
      have hzpow0 : Tendsto (fun j : ℤ ↦ (2 : ℝ) ^ (-(d : ℤ) * j)) atTop (𝓝 0) := by
        refine (hpow0.comp htoNat).congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℤ)] with j hj0
        dsimp only [Function.comp_def, b]
        rw [inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
        refine congrArg ((2 : ℝ) ^ ·) ?_
        have hj_eq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
        push_cast; rw [hj_eq]; ring
      simpa using (hzpow0.mul_const (Real.log C)).add tendsto_const_nhds
    have hLR_le_r : Filter.limsup uR atTop ≤ (-r : EReal) :=
      (Filter.limsup_le_limsup hbound).trans_eq htend_rhs.limsup_eq
    exact not_lt_of_ge hLR_le_r (hr_lt_a.trans_eq ha_eq)
  · refine Filter.limsup_le_limsup (Eventually.of_forall fun j ↦ ?_)
    have hle : (effActivity z (originCube d j) : ℝ≥0∞) ≤ homCorrFactor z j := by
      rw [← ENNReal.add_le_add_iff_left ENNReal.one_ne_top, one_add_homCorrFactor]
      calc 1 + (effActivity z (originCube d j) : ℝ≥0∞)
          = 1 + (effActivity z (originCube d (j + (0 : ℕ))) : ℝ≥0∞) := by simp
        _ ≤ 1 + ∑' k : ℕ, (effActivity z (originCube d (j + (k : ℤ))) : ℝ≥0∞) := by
            gcongr
            exact le_tsum (fun k : ℕ ↦ (effActivity z (originCube d (j + (k : ℤ))) : ℝ≥0∞)) 0
        _ ≤ ∏' k : ℕ, (1 + (effActivity z (originCube d (j + (k : ℤ))) : ℝ≥0∞)) :=
            one_add_tsum_le_tprod_one_add _
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hle)
      (EReal.coe_nonneg.2 (by positivity))

/-- Under the homogeneous Gibbs summability hypotheses, `stabilityThreshold z - pressure z ≤ 0`. -/
theorem stabilityThreshold_sub_pressure_nonpos {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    (h₁ : Summable (fun j : ℕ ↦ (2 : ℝ≥0) ^ (d * j) * z (originCube d (-(j : ℤ)))))
    (h₂ : Summable (fun j : ℕ ↦ effActivity z (originCube d (j : ℤ)))) :
    stabilityThreshold z - pressure z ≤ 0 := by
  have hpfin : pressureENNReal z < ⊤ := pressureENNReal_lt_top_of_summable h₁ h₂
  have hle : stabilityThreshold z ≤ pressure z :=
    stabilityThreshold_le_pressure_of_summable hz h₁
  have hp_eq : pressure z = ((pressureENNReal z).toReal : EReal) := by
    rw [pressure_def, EReal.coe_ennreal_toReal hpfin.ne]
  rw [hp_eq] at hle ⊢
  calc stabilityThreshold z - ((pressureENNReal z).toReal : EReal)
      = stabilityThreshold z + (-(pressureENNReal z).toReal : EReal) := rfl
    _ ≤ ((pressureENNReal z).toReal : EReal) + (-(pressureENNReal z).toReal : EReal) := by gcongr
    _ = 0 := by rw [← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

end PartitionFunctionLogAndAsymptotics

end Papers.arxiv_2406_06249
