module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragicevic, Masakazu Onitsuka,
   "$(L^p, L^q)$ Hyers-Ulam stability", arXiv:2409.14108, https://arxiv.org/abs/2409.14108.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14108.Defs

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stable Subspaces, Projections, and Forcing Operators for the Converse Theorem

This module develops the functional-analytic and variation-of-constants machinery used in the
proof of the converse theorem of `arXiv:2409.14108` under standard Lean axioms:

- `Papers.arxiv_2409_14108.HasBoundedGrowthWith`, `Papers.arxiv_2409_14108.HasBoundedGrowth`:
  uniform exponential growth bounds on $T(t, s)$ for $t \ge s \ge 0$, together with compact-interval
  operator bounds.
- `Papers.arxiv_2409_14108.stableSubspace`: the linear subspace
  $X_s = \{v \in X : t \mapsto T(t, 0)v \in L^p([0, \infty), X)\}$ and its Closed Graph Theorem
  norm bound `exists_stableSubspace_eLpNorm_le`.
- `Papers.arxiv_2409_14108.bumpScalar`, `Papers.arxiv_2409_14108.bumpForcing`,
  `Papers.arxiv_2409_14108.bumpResponse`: normalized compactly supported $C^1$ bump forcing
  on $[s, s + 1]$ and its variation-of-constants response.
- `Papers.arxiv_2409_14108.dichotomyProj`: the propagated projections
  $P(s) = T(s, 0) P_0 T(0, s)$, their invariant range/kernel characterizations, uniform operator
  norm bound `exists_dichotomyProj_opNorm_le`, and uniform $L^p$ estimates on stable and unstable
  trajectories.

## Source correspondence

Corresponds to the setup and projection estimates in the proof of Theorem 2
of `arXiv:2409.14108`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_14108

/-! ### 1. Bounded growth and compact-interval operator bounds -/

section BoundedGrowth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `x' = A(t) x` has bounded growth on `[0, ∞)` with constants `C > 0` and `a > 0`. -/
def HasBoundedGrowthWith (A : ℝ → X →L[ℝ] X) (C a : ℝ) : Prop :=
  0 < C ∧ 0 < a ∧ ∀ t ≥ 0, ∀ s ≥ 0, s ≤ t → ‖evolFamily A t s‖ ≤ C * Real.exp (a * (t - s))

lemma hasBoundedGrowthWith_def (A : ℝ → X →L[ℝ] X) (C a : ℝ) :
    HasBoundedGrowthWith A C a =
      (0 < C ∧ 0 < a ∧ ∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
        ‖evolFamily A t s‖ ≤ C * Real.exp (a * (t - s))) := rfl

@[simp, grind =]
lemma hasBoundedGrowthWith_iff {A : ℝ → X →L[ℝ] X} {C a : ℝ} :
    HasBoundedGrowthWith A C a ↔
      0 < C ∧ 0 < a ∧ ∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
        ‖evolFamily A t s‖ ≤ C * Real.exp (a * (t - s)) := Iff.rfl

/-- `x' = A(t) x` has bounded growth on `[0, ∞)`. -/
def HasBoundedGrowth (A : ℝ → X →L[ℝ] X) : Prop :=
  ∃ C a : ℝ, HasBoundedGrowthWith A C a

lemma hasBoundedGrowth_def (A : ℝ → X →L[ℝ] X) :
    HasBoundedGrowth A = ∃ C a : ℝ, HasBoundedGrowthWith A C a := rfl

@[simp, grind =]
lemma hasBoundedGrowth_iff {A : ℝ → X →L[ℝ] X} :
    HasBoundedGrowth A ↔ ∃ C a : ℝ, HasBoundedGrowthWith A C a := Iff.rfl

lemma HasBoundedGrowthWith.hasBoundedGrowth {A : ℝ → X →L[ℝ] X} {C a : ℝ}
    (h : HasBoundedGrowthWith A C a) : HasBoundedGrowth A :=
  ⟨C, a, h⟩

lemma HasBoundedGrowthWith.opNorm_le_of_le {A : ℝ → X →L[ℝ] X} {C a : ℝ}
    (h : HasBoundedGrowthWith A C a) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖evolFamily A t s‖ ≤ C * Real.exp (a * (t - s)) :=
  h.2.2 t ht s hs hst

lemma HasBoundedGrowthWith.opNorm_le_of_mem_Icc {A : ℝ → X →L[ℝ] X} {C a : ℝ}
    (h : HasBoundedGrowthWith A C a) {s b t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc s (s + b)) :
    ‖evolFamily A t s‖ ≤ C * Real.exp (a * b) := by
  have hts : t - s ≤ b := sub_le_iff_le_add'.mpr ht.2
  have hexp : Real.exp (a * (t - s)) ≤ Real.exp (a * b) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hts h.2.1.le)
  exact (h.2.2 t (hs.trans ht.1) s hs ht.1).trans
    (mul_le_mul_of_nonneg_left hexp h.1.le)

lemma HasBoundedGrowthWith.opNorm_le_unit {A : ℝ → X →L[ℝ] X} {C a : ℝ}
    (h : HasBoundedGrowthWith A C a) {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc s (s + 1)) :
    ‖evolFamily A t s‖ ≤ C * Real.exp a := by
  simpa only [mul_one] using h.opNorm_le_of_mem_Icc hs ht

lemma exists_evolFamily_opNorm_bound_Icc [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) (b : ℝ) :
    ∃ M > 0, ∀ t ∈ Icc 0 b, ∀ s ∈ Icc 0 b, ‖evolFamily A t s‖ ≤ M := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.mono (fun _ hr ↦ hr.1) : ContinuousOn A (Icc 0 b))
  let K' : ℝ := max K 0
  refine ⟨Real.exp (K' * b), Real.exp_pos _, fun t ht s hs ↦ ?_⟩
  have hle : ‖evolFamily A t s‖ ≤ Real.exp (K' * |t - s|) :=
    evolFamily_norm_le_exp_Icc hA (fun r hr ↦ (hK r hr).trans (le_max_left K 0)) ht hs
  have habs : |t - s| ≤ b := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  exact hle.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs (le_max_right K 0)))

end BoundedGrowth

/-! ### 2. Stable subspace and Closed Graph Theorem bound -/

section StableSubspace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The stable subspace `X_s` of initial values `v ∈ X` whose forward trajectory
`t ↦ T(t, 0) v` belongs to `L^p([0, ∞), X)`. -/
def stableSubspace (A : ℝ → X →L[ℝ] X) (p : ℝ≥0∞) : Submodule ℝ X where
  carrier := {v : X | MemLp (fun t ↦ evolFamily A t 0 v) p halfLineVol}
  zero_mem' :=
    (MemLp.zero (μ := halfLineVol) (p := p)).ae_eq (.of_forall fun _ ↦ (map_zero _).symm)
  add_mem' {u v} hu hv :=
    (hu.add hv).ae_eq (.of_forall fun t ↦ (map_add (evolFamily A t 0) u v).symm)
  smul_mem' c {v} hv :=
    (hv.const_smul c).ae_eq (.of_forall fun t ↦ (map_smul (evolFamily A t 0) c v).symm)

@[simp, grind =]
lemma mem_stableSubspace_iff {A : ℝ → X →L[ℝ] X} {p : ℝ≥0∞} {v : X} :
    v ∈ stableSubspace A p ↔ MemLp (fun t ↦ evolFamily A t 0 v) p halfLineVol := Iff.rfl

lemma isClosed_stableSubspace_of_proj {A : ℝ → X →L[ℝ] X} {p : ℝ≥0∞} {P₀ : X →L[ℝ] X}
    (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p) :
    IsClosed (stableSubspace A p : Set X) := by
  have heq : (stableSubspace A p : Set X) = {v : X | P₀ v = v} := by
    ext v
    change v ∈ stableSubspace A p ↔ P₀ v = v
    rw [← hP₀_range]
    constructor
    · rintro ⟨u, rfl⟩
      exact DFunLike.congr_fun hP₀_idem u
    · intro hv
      exact ⟨v, hv⟩
  rw [heq]
  exact isClosed_eq P₀.continuous continuous_id

/-- Closed Graph Theorem bound on `stableSubspace A p`: if `stableSubspace A p` is closed in `X`,
then `v ↦ (t ↦ T(t, 0) v)` is a bounded linear operator from `stableSubspace A p` to
`L^p([0, ∞), X)`. -/
theorem exists_stableSubspace_eLpNorm_le [CompleteSpace X] {A : ℝ → X →L[ℝ] X} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hclosed : IsClosed (stableSubspace A p : Set X)) :
    ∃ M₁ > 0, ∀ v ∈ stableSubspace A p,
      eLpNorm (fun t ↦ evolFamily A t 0 v) p halfLineVol ≤ ENNReal.ofReal (M₁ * ‖v‖) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have : CompleteSpace (stableSubspace A p) :=
    completeSpace_coe_iff_isComplete.mpr hclosed.isComplete
  let Φ : stableSubspace A p →ₗ[ℝ] Lp X p halfLineVol :=
    { toFun := fun v ↦ v.2.toLp (fun t ↦ evolFamily A t 0 v.1)
      map_add' := fun u v ↦ by
        ext1
        filter_upwards [(u + v).2.coeFn_toLp,
          Lp.coeFn_add (u.2.toLp _) (v.2.toLp _), u.2.coeFn_toLp, v.2.coeFn_toLp] with t h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        exact map_add (evolFamily A t 0) u.1 v.1
      map_smul' := fun c v ↦ by
        ext1
        filter_upwards [(c • v).2.coeFn_toLp,
          Lp.coeFn_smul c (v.2.toLp _), v.2.coeFn_toLp] with t h1 h2 h3
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3]
        exact map_smul (evolFamily A t 0) c v.1 }
  have hgraph : ∀ (u : ℕ → stableSubspace A p) (x : stableSubspace A p) (y : Lp X p halfLineVol),
      Tendsto u atTop (𝓝 x) → Tendsto (Φ ∘ u) atTop (𝓝 y) → y = Φ x := by
    intro u x y hu hΦu
    obtain ⟨ns, hns, hae_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hΦu).exists_seq_tendsto_ae
    have hae_u : ∀ᵐ t ∂halfLineVol, ∀ n : ℕ, (Φ (u n)) t = evolFamily A t 0 (u n).1 :=
      ae_all_iff.mpr fun n ↦ (u n).2.coeFn_toLp
    have hae_x : (Φ x) =ᵐ[halfLineVol] fun t ↦ evolFamily A t 0 x.1 := x.2.coeFn_toLp
    have hsub : Tendsto (fun i ↦ (u (ns i)).1) atTop (𝓝 x.1) :=
      ((continuous_subtype_val.tendsto x).comp hu).comp hns.tendsto_atTop
    ext1
    filter_upwards [hae_lim, hae_u, hae_x] with t ht_lim ht_u ht_x
    have ht_lim' : Tendsto (fun i ↦ evolFamily A t 0 (u (ns i)).1) atTop (𝓝 (y t)) := by
      simpa only [Function.comp_apply, ht_u] using ht_lim
    have ht_x' : Tendsto (fun i ↦ evolFamily A t 0 (u (ns i)).1) atTop (𝓝 ((Φ x) t)) := by
      rw [ht_x]
      exact ((evolFamily A t 0).continuous.tendsto x.1).comp hsub
    exact tendsto_nhds_unique ht_lim' ht_x'
  let ΦL : stableSubspace A p →L[ℝ] Lp X p halfLineVol :=
    ContinuousLinearMap.ofSeqClosedGraph hgraph
  refine ⟨‖ΦL‖ + 1, add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one, fun v hv ↦ ?_⟩
  let vSub : stableSubspace A p := ⟨v, hv⟩
  have hnorm : ‖ΦL vSub‖ ≤ (‖ΦL‖ + 1) * ‖v‖ := by
    have h1 := ΦL.le_opNorm vSub
    have h2 : ‖vSub‖ = ‖v‖ := rfl
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg v))
  have heLp_eq : eLpNorm (fun t ↦ evolFamily A t 0 v) p halfLineVol =
      eLpNorm (ΦL vSub) p halfLineVol :=
    (eLpNorm_congr_ae hv.coeFn_toLp).symm
  rw [heLp_eq, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (ΦL vSub)), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal hnorm

end StableSubspace

/-! ### 3. `L^p` / `L^1` measure-restriction helpers -/

section LpHelpers

private lemma continuousOn_Icc_memLp {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {p : ℝ≥0∞} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    MemLp f p (volume.restrict (Icc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) (max C 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hC t ht).trans (le_max_left C 0)

private lemma eLpNorm_restrict_Icc_le_of_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {p : ℝ≥0∞} {a b M : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hbound : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) :
    eLpNorm f p (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal M * ENNReal.ofReal (b - a) ^ (1 / p.toReal) := by
  have hae : ∀ᵐ t ∂volume.restrict (Icc a b), ‖f t‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hbound t ht
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hle := eLpNorm_le_of_ae_bound (p := p) hf hae
  have hvol : volume.restrict (Icc a b) univ = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
  rw [hvol, mul_comm, ← one_div] at hle
  exact hle

private lemma eLpNorm_restrict_Icc_unit_le_eLpNorm {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hf : MemLp f p halfLineVol) {a : ℝ} (ha : 0 ≤ a) :
    eLpNorm f 1 (volume.restrict (Icc a (a + 1))) ≤ eLpNorm f p halfLineVol := by
  let μ₁ : Measure ℝ := volume.restrict (Icc a (a + 1))
  have hsub : Icc a (a + 1) ⊆ Ici (0 : ℝ) := fun _ ht ↦ ha.trans ht.1
  have hμ₁_le : μ₁ ≤ halfLineVol := Measure.restrict_mono hsub le_rfl
  have hmeas : AEStronglyMeasurable f μ₁ := hf.aestronglyMeasurable.mono_measure hμ₁_le
  have hvol : μ₁ univ = 1 := by
    simp [μ₁, Real.volume_Icc]
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hmeas
  rw [hvol, ENNReal.one_rpow, mul_one] at hcomp
  exact hcomp.trans (eLpNorm_mono_measure f hμ₁_le)

private lemma le_mul_toReal_eLpNorm_of_Icc_unit {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hf : MemLp f p halfLineVol)
    {a c K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc a (a + 1), c ≤ K * ‖f t‖) :
    c ≤ K * ENNReal.toReal (eLpNorm f p halfLineVol) := by
  by_cases hc : c ≤ 0
  · exact hc.trans (mul_nonneg hK ENNReal.toReal_nonneg)
  push Not at hc
  let μ₁ : Measure ℝ := volume.restrict (Icc a (a + 1))
  have hvol : μ₁ univ = 1 := by
    simp [μ₁, Real.volume_Icc]
  have hconst : eLpNorm (fun _ : ℝ ↦ c) 1 μ₁ = ENNReal.ofReal c := by
    rw [eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_const]
    simp only [Real.eNorm_eq_ofReal hc.le, lintegral_const, hvol, mul_one]
  have hae : ∀ᵐ t ∂μ₁, ‖c‖ ≤ ‖K * ‖f t‖‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (mul_nonneg hK (norm_nonneg _))]
    exact hbound t ht
  have hle1 : ENNReal.ofReal c ≤ eLpNorm (fun t ↦ K * ‖f t‖) 1 μ₁ := by
    rw [← hconst]
    exact eLpNorm_mono_ae aestronglyMeasurable_const hae
  have hle2 : eLpNorm (fun t ↦ K * ‖f t‖) 1 μ₁ = ENNReal.ofReal K * eLpNorm f 1 μ₁ := by
    have hsmul : (fun t ↦ K * ‖f t‖) = K • (fun t ↦ ‖f t‖) := rfl
    have hf_meas : AEStronglyMeasurable f μ₁ :=
      hf.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (fun _ (ht : _ ∈ Icc a (a + 1)) ↦ ha.trans ht.1) le_rfl)
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal hK, eLpNorm_norm f]
    exact hf_meas
  have hle3 : ENNReal.ofReal c ≤ ENNReal.ofReal K * eLpNorm f p halfLineVol := by
    calc ENNReal.ofReal c
        ≤ eLpNorm (fun t ↦ K * ‖f t‖) 1 μ₁ := hle1
      _ = ENNReal.ofReal K * eLpNorm f 1 μ₁ := hle2
      _ ≤ ENNReal.ofReal K * eLpNorm f p halfLineVol := by
          gcongr
          exact eLpNorm_restrict_Icc_unit_le_eLpNorm hp1 hf ha
  have hne_top : eLpNorm f p halfLineVol ≠ ∞ := hf.eLpNorm_lt_top.ne
  rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_mul hK] at hle3
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK ENNReal.toReal_nonneg)).mp hle3

end LpHelpers

/-! ### 4. Compactly supported `C¹` bump forcing and variation-of-constants response -/

section BumpForcing

/-- Normalized parabolic bump function supported on `[s, s + 1]` with integral `1`. -/
noncomputable def bumpScalar (s τ : ℝ) : ℝ :=
  if s ≤ τ ∧ τ ≤ s + 1 then 6 * (τ - s) * (s + 1 - τ) else 0

lemma bumpScalar_def (s τ : ℝ) :
    bumpScalar s τ = if s ≤ τ ∧ τ ≤ s + 1 then 6 * (τ - s) * (s + 1 - τ) else 0 := rfl

lemma bumpScalar_of_mem_Icc {s τ : ℝ} (h : τ ∈ Icc s (s + 1)) :
    bumpScalar s τ = 6 * (τ - s) * (s + 1 - τ) :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

lemma bumpScalar_of_lt {s τ : ℝ} (h : τ < s) : bumpScalar s τ = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h'.1 (not_le_of_gt h)

lemma bumpScalar_of_gt {s τ : ℝ} (h : s + 1 < τ) : bumpScalar s τ = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h'.2 (not_le_of_gt h)

lemma bumpScalar_eq_max (s τ : ℝ) :
    bumpScalar s τ = max 0 (6 * (τ - s) * (s + 1 - τ)) := by
  rw [bumpScalar_def]
  split_ifs with h
  · symm
    have hnn : 0 ≤ 6 * (τ - s) * (s + 1 - τ) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h.1)) (sub_nonneg.mpr h.2)
    exact max_eq_right hnn
  · symm
    rw [max_eq_left_iff]
    push Not at h
    by_cases hs : s ≤ τ
    · have hgt : s + 1 < τ := h hs
      have h1 : 0 ≤ 6 * (τ - s) := mul_nonneg (by norm_num) (sub_nonneg.mpr hs)
      exact mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr hgt.le)
    · push Not at hs
      have h1 : 6 * (τ - s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hs.le)
      have h2 : 0 ≤ s + 1 - τ := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2

lemma continuous_bumpScalar (s : ℝ) : Continuous (bumpScalar s) := by
  have heq : bumpScalar s = fun τ ↦ max 0 (6 * (τ - s) * (s + 1 - τ)) :=
    funext (bumpScalar_eq_max s)
  rw [heq]
  exact continuous_const.max (by fun_prop)

lemma bumpScalar_nonneg (s τ : ℝ) : 0 ≤ bumpScalar s τ := by
  rw [bumpScalar_eq_max]
  exact le_max_left 0 _

lemma bumpScalar_le (s τ : ℝ) : bumpScalar s τ ≤ 3 / 2 := by
  rw [bumpScalar_eq_max, max_le_iff]
  refine ⟨by norm_num, ?_⟩
  nlinarith [sq_nonneg (τ - s - 1 / 2)]

lemma norm_bumpScalar_le (s τ : ℝ) : ‖bumpScalar s τ‖ ≤ 3 / 2 := by
  rw [Real.norm_of_nonneg (bumpScalar_nonneg s τ)]
  exact bumpScalar_le s τ

lemma integral_bumpScalar (s : ℝ) : ∫ τ in s..(s + 1), bumpScalar s τ = 1 := by
  have hcongr : EqOn (bumpScalar s) (fun τ ↦ 6 * (τ - s) * (s + 1 - τ)) (uIcc s (s + 1)) := by
    intro τ hτ
    rw [uIcc_of_le (by linarith)] at hτ
    exact bumpScalar_of_mem_Icc hτ
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun τ ↦ 3 * (τ - s) ^ 2 - 2 * (τ - s) ^ 3
  have hderiv : ∀ τ ∈ uIcc s (s + 1), HasDerivAt F (6 * (τ - s) * (s + 1 - τ)) τ := by
    intro τ _
    have h1 : HasDerivAt (fun r ↦ r - s) 1 τ := (hasDerivAt_id τ).sub_const s
    have h2 : HasDerivAt F (3 * (2 * (τ - s) ^ 1 * 1) - 2 * (3 * (τ - s) ^ 2 * 1)) τ :=
      ((h1.pow 2).const_mul 3).sub ((h1.pow 3).const_mul 2)
    exact h2.congr_deriv (by ring)
  have hint_poly : IntervalIntegrable (fun τ ↦ 6 * (τ - s) * (s + 1 - τ)) volume s (s + 1) :=
    Continuous.intervalIntegrable (by fun_prop) s (s + 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_poly]
  dsimp [F]
  ring

lemma eLpNorm_bumpScalar_le {s : ℝ} (hs : 0 ≤ s) (q : ℝ≥0∞) :
    eLpNorm (bumpScalar s) q halfLineVol ≤ ENNReal.ofReal (3 / 2) := by
  have hsupp : ∀ τ : ℝ, ‖bumpScalar s τ‖ ≤
      ‖Set.indicator (Icc s (s + 1)) (bumpScalar s) τ‖ := by
    intro τ
    by_cases hτ : τ ∈ Icc s (s + 1)
    · simp [Set.indicator_of_mem hτ]
    · have h0 : bumpScalar s τ = 0 :=
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hτ
      simp [h0]
  have hle1 : eLpNorm (bumpScalar s) q halfLineVol ≤
      eLpNorm (Set.indicator (Icc s (s + 1)) (bumpScalar s)) q halfLineVol :=
    eLpNorm_mono (continuous_bumpScalar s).aestronglyMeasurable hsupp
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,
    halfLineVol_def, Measure.restrict_restrict measurableSet_Icc] at hle1
  have hinter : Icc s (s + 1) ∩ Ici (0 : ℝ) = Icc s (s + 1) :=
    inter_eq_left.mpr fun _ hτ ↦ hs.trans hτ.1
  rw [hinter] at hle1
  have hle2 := eLpNorm_restrict_Icc_le_of_bound (p := q) (a := s) (b := s + 1)
    (continuous_bumpScalar s).aestronglyMeasurable (fun τ _ ↦ norm_bumpScalar_le s τ)
  have hsub : (s + 1) - s = 1 := by ring
  rw [hsub, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one] at hle2
  rw [halfLineVol_def]
  exact hle1.trans hle2

lemma memLp_bumpScalar {s : ℝ} (q : ℝ≥0∞) :
    MemLp (bumpScalar s) q halfLineVol := by
  have hind : Set.indicator (Icc s (s + 1)) (bumpScalar s) = bumpScalar s := by
    ext τ
    by_cases hτ : τ ∈ Icc s (s + 1)
    · exact Set.indicator_of_mem hτ _
    · rw [Set.indicator_of_notMem hτ]
      exact (ite_eq_right_iff.mpr fun h' ↦ absurd h' hτ).symm
  have h1 : MemLp (Set.indicator (Icc s (s + 1)) (bumpScalar s)) q volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      (continuousOn_Icc_memLp (continuous_bumpScalar s).continuousOn)
  rw [← hind]
  exact h1.mono_measure Measure.restrict_le_self

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Compactly supported forcing supported on `[s, s + 1]` pushing along `T(τ, s) v`. -/
noncomputable def bumpForcing (A : ℝ → X →L[ℝ] X) (s : ℝ) (v : X) (τ : ℝ) : X :=
  bumpScalar s τ • evolFamily A τ s v

lemma bumpForcing_def (A : ℝ → X →L[ℝ] X) (s : ℝ) (v : X) (τ : ℝ) :
    bumpForcing A s v τ = bumpScalar s τ • evolFamily A τ s v := rfl

/-- Variation-of-constants response `y(t) = ∫_0^t T(t, τ) w(τ) dτ` to `w = bumpForcing A s v`. -/
noncomputable def bumpResponse (A : ℝ → X →L[ℝ] X) (s : ℝ) (v : X) (t : ℝ) : X :=
  ∫ τ in (0 : ℝ)..t, evolFamily A t τ (bumpForcing A s v τ)

lemma bumpResponse_def (A : ℝ → X →L[ℝ] X) (s : ℝ) (v : X) (t : ℝ) :
    bumpResponse A s v t = ∫ τ in (0 : ℝ)..t, evolFamily A t τ (bumpForcing A s v τ) := rfl

section BumpComplete

variable [CompleteSpace X]

lemma continuous_bumpForcing {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (s : ℝ) (v : X) :
    Continuous (bumpForcing A s v) :=
  (continuous_bumpScalar s).smul (evolFamily_continuous_fst hA s v)

lemma eLpNorm_bumpForcing_le {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {C a : ℝ} (hbg : HasBoundedGrowthWith A C a) {s : ℝ} (hs : 0 ≤ s) (v : X) (q : ℝ≥0∞) :
    eLpNorm (bumpForcing A s v) q halfLineVol ≤
      ENNReal.ofReal ((3 / 2) * C * Real.exp a * ‖v‖) := by
  have hsupp : ∀ τ : ℝ, ‖bumpForcing A s v τ‖ ≤
      ‖Set.indicator (Icc s (s + 1)) (bumpForcing A s v) τ‖ := by
    intro τ
    by_cases hτ : τ ∈ Icc s (s + 1)
    · simp [Set.indicator_of_mem hτ]
    · have h0 : bumpScalar s τ = 0 :=
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hτ
      simp [bumpForcing_def, h0]
  have hle1 : eLpNorm (bumpForcing A s v) q halfLineVol ≤
      eLpNorm (Set.indicator (Icc s (s + 1)) (bumpForcing A s v)) q halfLineVol :=
    eLpNorm_mono (continuous_bumpForcing hA s v).aestronglyMeasurable hsupp
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,
    halfLineVol_def, Measure.restrict_restrict measurableSet_Icc] at hle1
  have hinter : Icc s (s + 1) ∩ Ici (0 : ℝ) = Icc s (s + 1) :=
    inter_eq_left.mpr fun _ hτ ↦ hs.trans hτ.1
  rw [hinter] at hle1
  have hbound : ∀ τ ∈ Icc s (s + 1), ‖bumpForcing A s v τ‖ ≤ (3 / 2) * C * Real.exp a * ‖v‖ := by
    intro τ hτ
    rw [bumpForcing_def, norm_smul, Real.norm_of_nonneg (bumpScalar_nonneg s τ)]
    have hb1 : bumpScalar s τ ≤ 3 / 2 := bumpScalar_le s τ
    have hb2 : ‖evolFamily A τ s v‖ ≤ C * Real.exp a * ‖v‖ :=
      ((evolFamily A τ s).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hbg.opNorm_le_unit hs hτ) (norm_nonneg v))
    calc bumpScalar s τ * ‖evolFamily A τ s v‖
        ≤ (3 / 2) * (C * Real.exp a * ‖v‖) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) (by norm_num)
      _ = (3 / 2) * C * Real.exp a * ‖v‖ := by ring
  have hle2 := eLpNorm_restrict_Icc_le_of_bound (p := q) (a := s) (b := s + 1)
    (continuous_bumpForcing hA s v).aestronglyMeasurable hbound
  have hsub : (s + 1) - s = 1 := by ring
  rw [hsub, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one] at hle2
  rw [halfLineVol_def]
  exact hle1.trans hle2

lemma memLp_bumpForcing {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    (s : ℝ) (v : X) (q : ℝ≥0∞) :
    MemLp (bumpForcing A s v) q halfLineVol := by
  have hind : Set.indicator (Icc s (s + 1)) (bumpForcing A s v) = bumpForcing A s v := by
    ext τ
    by_cases hτ : τ ∈ Icc s (s + 1)
    · exact Set.indicator_of_mem hτ _
    · rw [Set.indicator_of_notMem hτ]
      have h0 : bumpScalar s τ = 0 :=
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hτ
      simp [bumpForcing_def, h0]
  have h1 : MemLp (Set.indicator (Icc s (s + 1)) (bumpForcing A s v)) q volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      (continuousOn_Icc_memLp (continuous_bumpForcing hA s v).continuousOn)
  rw [← hind]
  exact h1.mono_measure Measure.restrict_le_self

lemma bumpResponse_eq_integral_smul {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    (s : ℝ) (v : X) (t : ℝ) :
    bumpResponse A s v t = (∫ τ in (0 : ℝ)..t, bumpScalar s τ) • evolFamily A t s v := by
  rw [bumpResponse_def]
  have hcongr : ∀ τ : ℝ, evolFamily A t τ (bumpForcing A s v τ) =
      bumpScalar s τ • evolFamily A t s v := fun τ ↦ by
    rw [bumpForcing_def, map_smul, evolFamily_comp_apply hA t τ s v]
  simp_rw [hcongr]
  exact intervalIntegral.integral_smul_const (bumpScalar s) (evolFamily A t s v)

lemma bumpResponse_hasDerivAt {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    (s : ℝ) (v : X) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (bumpResponse A s v) (A t (bumpResponse A s v t) + bumpForcing A s v t) t := by
  have heq : bumpResponse A s v =
      fun r ↦ (∫ τ in (0 : ℝ)..r, bumpScalar s τ) • evolFamily A r s v :=
    funext (bumpResponse_eq_integral_smul hA s v)
  rw [heq]
  have hint : IntervalIntegrable (bumpScalar s) volume 0 t :=
    (continuous_bumpScalar s).intervalIntegrable 0 t
  have hd1 : HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r, bumpScalar s τ) (bumpScalar s t) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      ((continuous_bumpScalar s).stronglyMeasurableAtFilter volume (𝓝 t))
      (continuous_bumpScalar s).continuousAt
  have hd2 : HasDerivAt (fun r ↦ evolFamily A r s v) (A t (evolFamily A t s v)) t := by
    simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (evolFamily_hasDerivAt_fst hA ht s).clm_apply (hasDerivAt_const t v)
  refine (hd1.smul hd2).congr_deriv ?_
  rw [← heq, bumpResponse_eq_integral_smul hA s v t, bumpForcing_def, map_smul, add_comm]

lemma bumpResponse_isC1OnHalfLine {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    (s : ℝ) (v : X) :
    IsC1OnHalfLine (bumpResponse A s v) := by
  have hsol : IsSemilinearSol A (fun t _ ↦ bumpForcing A s v t) (bumpResponse A s v) :=
    fun t ht ↦ (bumpResponse_hasDerivAt hA s v ht).hasDerivWithinAt
  have hf : ContinuousOn (Function.uncurry fun t (_ : X) ↦ bumpForcing A s v t) (Ici 0 ×ˢ univ) :=
    ((continuous_bumpForcing hA s v).comp continuous_fst).continuousOn
  exact hsol.isC1OnHalfLine hA hf

lemma bumpResponse_derivWithin_sub {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    (s : ℝ) (v : X) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (bumpResponse A s v) (Ici 0) t - A t (bumpResponse A s v t) =
      bumpForcing A s v t := by
  have hd := (bumpResponse_hasDerivAt hA s v ht).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Ici (0 : ℝ)) t ht)
  rw [hd]
  exact add_sub_cancel_left _ _

lemma bumpResponse_eq_zero_of_le {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {s t : ℝ} (hs : 0 ≤ s) (hts : t ≤ s) (v : X) :
    bumpResponse A s v t = 0 := by
  rw [bumpResponse_eq_integral_smul hA s v t]
  have hcongr : EqOn (bumpScalar s) 0 (uIcc 0 t) := by
    intro τ hτ
    have hτ_le : τ ≤ s := by
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t] at hτ
        exact hτ.2.trans hts
      · rw [uIcc_of_ge ht0] at hτ
        exact hτ.2.trans hs
    by_cases hlt : τ < s
    · exact bumpScalar_of_lt hlt
    · have heq : τ = s := le_antisymm hτ_le (not_lt.mp hlt)
      change bumpScalar s τ = 0
      rw [heq, bumpScalar_of_mem_Icc ⟨le_rfl, by linarith⟩]
      ring
  rw [intervalIntegral.integral_congr hcongr]
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, zero_smul]

lemma bumpResponse_eq_evolFamily_of_ge {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s + 1 ≤ t) (v : X) :
    bumpResponse A s v t = evolFamily A t s v := by
  rw [bumpResponse_eq_integral_smul hA s v t]
  have hint_all : ∀ a b : ℝ, IntervalIntegrable (bumpScalar s) volume a b :=
    fun a b ↦ (continuous_bumpScalar s).intervalIntegrable a b
  have h1 : ∫ τ in (0 : ℝ)..s, bumpScalar s τ = 0 := by
    have hcongr : EqOn (bumpScalar s) 0 (uIcc 0 s) := by
      intro τ hτ
      rw [uIcc_of_le hs] at hτ
      by_cases hlt : τ < s
      · exact bumpScalar_of_lt hlt
      · have heq : τ = s := le_antisymm hτ.2 (not_lt.mp hlt)
        change bumpScalar s τ = 0
        rw [heq, bumpScalar_of_mem_Icc ⟨le_rfl, by linarith⟩]
        ring
    rw [intervalIntegral.integral_congr hcongr]
    simp only [Pi.zero_apply, intervalIntegral.integral_zero]
  have h3 : ∫ τ in (s + 1)..t, bumpScalar s τ = 0 := by
    have hcongr : EqOn (bumpScalar s) 0 (uIcc (s + 1) t) := by
      intro τ hτ
      rw [uIcc_of_le hst] at hτ
      by_cases hgt : s + 1 < τ
      · exact bumpScalar_of_gt hgt
      · have heq : τ = s + 1 := le_antisymm (not_lt.mp hgt) hτ.1
        change bumpScalar s τ = 0
        rw [heq, bumpScalar_of_mem_Icc ⟨by linarith, le_rfl⟩]
        ring
    rw [intervalIntegral.integral_congr hcongr]
    simp only [Pi.zero_apply, intervalIntegral.integral_zero]
  have hsplit : ∫ τ in (0 : ℝ)..t, bumpScalar s τ = 1 := by
    calc ∫ τ in (0 : ℝ)..t, bumpScalar s τ
        = (∫ τ in (0 : ℝ)..(s + 1), bumpScalar s τ) + ∫ τ in (s + 1)..t, bumpScalar s τ :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hint_all 0 (s + 1)) (hint_all (s + 1) t)).symm
      _ = ((∫ τ in (0 : ℝ)..s, bumpScalar s τ) + ∫ τ in s..(s + 1), bumpScalar s τ) +
            ∫ τ in (s + 1)..t, bumpScalar s τ := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hint_all 0 s) (hint_all s (s + 1))]
      _ = 1 := by rw [h1, integral_bumpScalar s, h3]; ring
  rw [hsplit, one_smul]

lemma norm_bumpResponse_le_of_mem_Icc {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {C a : ℝ} (hbg : HasBoundedGrowthWith A C a) {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ∈ Icc s (s + 1)) (v : X) :
    ‖bumpResponse A s v t‖ ≤ C * Real.exp a * ‖v‖ := by
  rw [bumpResponse_eq_integral_smul hA s v t, norm_smul]
  have hint_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..t, bumpScalar s τ :=
    intervalIntegral.integral_nonneg (hs.trans ht.1) fun τ _ ↦ bumpScalar_nonneg s τ
  have hint_le : ∫ τ in (0 : ℝ)..t, bumpScalar s τ ≤ 1 := by
    have h1 : ∫ τ in (0 : ℝ)..(s + 1), bumpScalar s τ = 1 := by
      have h0s : ∫ τ in (0 : ℝ)..s, bumpScalar s τ = 0 := by
        have hcongr : EqOn (bumpScalar s) 0 (uIcc 0 s) := by
          intro τ hτ
          rw [uIcc_of_le hs] at hτ
          by_cases hlt : τ < s
          · exact bumpScalar_of_lt hlt
          · have heq : τ = s := le_antisymm hτ.2 (not_lt.mp hlt)
            change bumpScalar s τ = 0
            rw [heq, bumpScalar_of_mem_Icc ⟨le_rfl, by linarith⟩]
            ring
        rw [intervalIntegral.integral_congr hcongr]
        simp only [Pi.zero_apply, intervalIntegral.integral_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_bumpScalar s).intervalIntegrable 0 s)
        ((continuous_bumpScalar s).intervalIntegrable s (s + 1)),
        h0s, integral_bumpScalar s, zero_add]
    calc ∫ τ in (0 : ℝ)..t, bumpScalar s τ
        ≤ ∫ τ in (0 : ℝ)..(s + 1), bumpScalar s τ :=
          intervalIntegral.integral_mono_interval le_rfl (hs.trans ht.1) ht.2
            (Filter.Eventually.of_forall fun τ ↦ bumpScalar_nonneg s τ)
            ((continuous_bumpScalar s).intervalIntegrable 0 (s + 1))
      _ = 1 := h1
  rw [Real.norm_of_nonneg hint_nonneg]
  have hv_le : ‖evolFamily A t s v‖ ≤ C * Real.exp a * ‖v‖ :=
    ((evolFamily A t s).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hbg.opNorm_le_unit hs ht) (norm_nonneg v))
  calc (∫ τ in (0 : ℝ)..t, bumpScalar s τ) * ‖evolFamily A t s v‖
      ≤ 1 * (C * Real.exp a * ‖v‖) :=
        mul_le_mul hint_le hv_le (norm_nonneg _) zero_le_one
    _ = C * Real.exp a * ‖v‖ := one_mul _

end BumpComplete

end BumpForcing

/-! ### 5. Dichotomy projections and uniform operator norm bound -/

section DichotomyProjections

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Propagated dichotomy projection `P(s) = T(s, 0) P₀ T(0, s)` for `s ≥ 0`. -/
noncomputable def dichotomyProj (A : ℝ → X →L[ℝ] X) (P₀ : X →L[ℝ] X) (s : ℝ) : X →L[ℝ] X :=
  (evolFamily A s 0).comp (P₀.comp (evolFamily A 0 s))

lemma dichotomyProj_def (A : ℝ → X →L[ℝ] X) (P₀ : X →L[ℝ] X) (s : ℝ) :
    dichotomyProj A P₀ s = (evolFamily A s 0).comp (P₀.comp (evolFamily A 0 s)) := rfl

@[simp, grind =]
lemma dichotomyProj_apply (A : ℝ → X →L[ℝ] X) (P₀ : X →L[ℝ] X) (s : ℝ) (v : X) :
    dichotomyProj A P₀ s v = evolFamily A s 0 (P₀ (evolFamily A 0 s v)) := rfl

section DichotomyProjectionsComplete

variable [CompleteSpace X]

@[simp]
lemma dichotomyProj_zero {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (P₀ : X →L[ℝ] X) :
    dichotomyProj A P₀ 0 = P₀ := by
  simp [dichotomyProj_def, evolFamily_self A hA 0]

lemma dichotomyProj_comp_self {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {P₀ : X →L[ℝ] X} (hP₀ : P₀.comp P₀ = P₀) (s : ℝ) :
    (dichotomyProj A P₀ s).comp (dichotomyProj A P₀ s) = dichotomyProj A P₀ s := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, dichotomyProj_apply, evolFamily_comp_symm_apply hA]
  have hPP : P₀ (P₀ (evolFamily A 0 s v)) = P₀ (evolFamily A 0 s v) :=
    DFunLike.congr_fun hP₀ (evolFamily A 0 s v)
  rw [hPP]

lemma dichotomyProj_comp_self_apply {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {P₀ : X →L[ℝ] X} (hP₀ : P₀.comp P₀ = P₀) (s : ℝ) (v : X) :
    dichotomyProj A P₀ s (dichotomyProj A P₀ s v) = dichotomyProj A P₀ s v :=
  DFunLike.congr_fun (dichotomyProj_comp_self hA hP₀ s) v

lemma evolFamily_comp_dichotomyProj {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    (P₀ : X →L[ℝ] X) (t s : ℝ) :
    (evolFamily A t s).comp (dichotomyProj A P₀ s) =
      (dichotomyProj A P₀ t).comp (evolFamily A t s) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, dichotomyProj_apply, evolFamily_comp_apply hA]

lemma evolFamily_dichotomyProj_apply {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    (P₀ : X →L[ℝ] X) (t s : ℝ) (v : X) :
    evolFamily A t s (dichotomyProj A P₀ s v) = dichotomyProj A P₀ t (evolFamily A t s v) :=
  DFunLike.congr_fun (evolFamily_comp_dichotomyProj hA P₀ t s) v

lemma mem_range_dichotomyProj_iff_memLp {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {p : ℝ≥0∞} {P₀ : X →L[ℝ] X} (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p)
    (s : ℝ) (v : X) :
    v ∈ LinearMap.range (dichotomyProj A P₀ s : X →ₗ[ℝ] X) ↔
      MemLp (fun t ↦ evolFamily A t s v) p halfLineVol := by
  constructor
  · rintro ⟨u, rfl⟩
    let w₀ : X := P₀ (evolFamily A 0 s u)
    have hw₀ : w₀ ∈ stableSubspace A p := by
      rw [← hP₀_range]
      exact ⟨evolFamily A 0 s u, rfl⟩
    have heq : (fun t ↦ evolFamily A t s ((dichotomyProj A P₀ s : X →ₗ[ℝ] X) u)) =
        (fun t ↦ evolFamily A t 0 w₀) :=
      funext fun t ↦ evolFamily_comp_apply hA t s 0 w₀
    rw [heq]
    exact hw₀
  · intro hmem
    let w₀ : X := evolFamily A 0 s v
    have hw₀ : w₀ ∈ stableSubspace A p := by
      rw [mem_stableSubspace_iff]
      have heq : (fun t ↦ evolFamily A t 0 w₀) = (fun t ↦ evolFamily A t s v) :=
        funext fun t ↦ evolFamily_comp_apply hA t 0 s v
      rw [heq]
      exact hmem
    rw [← hP₀_range] at hw₀
    rcases hw₀ with ⟨u₀, hu₀⟩
    have hPw₀ : P₀ w₀ = w₀ := by
      rw [← hu₀]
      exact DFunLike.congr_fun hP₀_idem u₀
    refine ⟨v, ?_⟩
    change dichotomyProj A P₀ s v = v
    rw [dichotomyProj_apply]
    change evolFamily A s 0 (P₀ w₀) = v
    rw [hPw₀]
    exact evolFamily_comp_symm_apply hA s 0 v

lemma mem_range_dichotomyProj_iff_memLp_Ici_add_one {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p : ℝ≥0∞} {P₀ : X →L[ℝ] X}
    (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p)
    {s : ℝ} (hs : 0 ≤ s) (v : X) :
    v ∈ LinearMap.range (dichotomyProj A P₀ s : X →ₗ[ℝ] X) ↔
      MemLp (fun t ↦ evolFamily A t s v) p (volume.restrict (Ici (s + 1))) := by
  rw [mem_range_dichotomyProj_iff_memLp hA hP₀_idem hP₀_range s v]
  constructor
  · intro hmem
    have hsub : Ici (s + 1) ⊆ Ici (0 : ℝ) := fun _ ht ↦ (by linarith : (0 : ℝ) ≤ s + 1).trans ht
    exact hmem.mono_measure (Measure.restrict_mono hsub le_rfl)
  · intro htail
    have hhead : MemLp (fun t ↦ evolFamily A t s v) p (volume.restrict (Icc 0 (s + 1))) :=
      continuousOn_Icc_memLp (evolFamily_continuous_fst hA s v).continuousOn
    have hunion : Ici (0 : ℝ) = Icc 0 (s + 1) ∪ Ici (s + 1) :=
      (Icc_union_Ici_eq_Ici (by linarith : (0 : ℝ) ≤ s + 1)).symm
    have hmeas_le : halfLineVol ≤
        volume.restrict (Icc 0 (s + 1)) + volume.restrict (Ici (s + 1)) := by
      rw [halfLineVol_def, hunion]
      exact Measure.restrict_union_le _ _
    exact (hhead.add_measure htail).mono_measure hmeas_le

lemma eq_zero_of_mem_ker_dichotomyProj_of_memLp {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p : ℝ≥0∞} {P₀ : X →L[ℝ] X}
    (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p)
    (s : ℝ) {v : X} (hker : v ∈ LinearMap.ker (dichotomyProj A P₀ s : X →ₗ[ℝ] X))
    (hmem : MemLp (fun t ↦ evolFamily A t s v) p halfLineVol) :
    v = 0 := by
  have hrng : v ∈ LinearMap.range (dichotomyProj A P₀ s : X →ₗ[ℝ] X) :=
    (mem_range_dichotomyProj_iff_memLp hA hP₀_idem hP₀_range s v).mpr hmem
  rcases hrng with ⟨u, rfl⟩
  have hPv : dichotomyProj A P₀ s (dichotomyProj A P₀ s u) = dichotomyProj A P₀ s u :=
    dichotomyProj_comp_self_apply hA hP₀_idem s u
  have h0 : dichotomyProj A P₀ s (dichotomyProj A P₀ s u) = 0 := hker
  exact hPv.symm.trans h0

lemma eq_zero_of_mem_ker_dichotomyProj_of_memLp_Ici_add_one {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p : ℝ≥0∞} {P₀ : X →L[ℝ] X}
    (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p)
    {s : ℝ} (hs : 0 ≤ s) {v : X}
    (hker : v ∈ LinearMap.ker (dichotomyProj A P₀ s : X →ₗ[ℝ] X))
    (hmem : MemLp (fun t ↦ evolFamily A t s v) p (volume.restrict (Ici (s + 1)))) :
    v = 0 :=
  eq_zero_of_mem_ker_dichotomyProj_of_memLp hA hP₀_idem hP₀_range s hker
    ((mem_range_dichotomyProj_iff_memLp hA hP₀_idem hP₀_range s v).mp
      ((mem_range_dichotomyProj_iff_memLp_Ici_add_one hA hP₀_idem hP₀_range hs v).mpr hmem))

end DichotomyProjectionsComplete

/-- Key variation-of-constants decomposition for `bumpResponse A s v`: under HUS, bounded growth,
and a continuous projection `P₀` onto `stableSubspace A p`, there exists `x₀ ∈ ker P₀` with
`T(s, 0) x₀ = (Id - P(s)) v` such that `t ↦ bumpResponse A s v t - T(t, 0) x₀` lies in
`L^p([0, ∞), X)` with norm bounded by `K_z * ‖v‖` uniformly in `s ≥ 0` and `v ∈ X`. -/
theorem exists_bumpResponse_ker_sol [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    {L C a : ℝ} (hHUS : IsHUSConstant A (fun _ _ ↦ 0) p q L)
    (hbg : HasBoundedGrowthWith A C a) {P₀ : X →L[ℝ] X}
    (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p) :
    ∃ K_z > 0, ∀ s ≥ 0, ∀ v : X, ∃ x₀ : X,
      evolFamily A s 0 x₀ = (ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s) v ∧
      MemLp (fun t ↦ bumpResponse A s v t - evolFamily A t 0 x₀) p halfLineVol ∧
      eLpNorm (fun t ↦ bumpResponse A s v t - evolFamily A t 0 x₀) p halfLineVol ≤
        ENNReal.ofReal (K_z * ‖v‖) := by
  have hclosed := isClosed_stableSubspace_of_proj hP₀_idem hP₀_range
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_stableSubspace_eLpNorm_le hp1 hclosed
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_evolFamily_opNorm_bound_Icc hA 1
  let c₀ : ℝ := (3 / 2) * C * Real.exp a
  have hc₀_pos : 0 < c₀ := by
    have hC := hbg.1
    have hexp := Real.exp_pos a
    positivity
  let K_z : ℝ := (L + M₁ * ‖P₀‖ * M₀ * (L + M₀)) * c₀
  have hK_z_pos : 0 < K_z := by
    have hL := hHUS.1
    have hP₀_nn : 0 ≤ ‖P₀‖ := norm_nonneg P₀
    have h1 : 0 < L + M₁ * ‖P₀‖ * M₀ * (L + M₀) := by positivity
    exact mul_pos h1 hc₀_pos
  refine ⟨K_z, hK_z_pos, fun s hs v ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0
    refine ⟨0, by simp, ?_, ?_⟩
    · have hzero : (fun t ↦ bumpResponse A s (0 : X) t - evolFamily A t 0 (0 : X)) = 0 := by
        ext t
        rw [bumpResponse_eq_integral_smul hA s 0 t]
        simp
      rw [hzero]
      exact MemLp.zero
    · have hzero : (fun t ↦ bumpResponse A s (0 : X) t - evolFamily A t 0 (0 : X)) = 0 := by
        ext t
        rw [bumpResponse_eq_integral_smul hA s 0 t]
        simp
      rw [hzero, eLpNorm_zero]
      exact bot_le
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let ε : ℝ := c₀ * ‖v‖
    have hε_pos : 0 < ε := mul_pos hc₀_pos hv_pos
    let y : ℝ → X := bumpResponse A s v
    have hy_c1 : IsC1OnHalfLine y := bumpResponse_isC1OnHalfLine hA s v
    have hy_res_ae : (fun t ↦ derivWithin y (Ici 0) t - A t (y t) - (0 : X)) =ᵐ[halfLineVol]
        bumpForcing A s v := by
      filter_upwards [halfLineVol_ae_nonneg] with t ht
      simp [y, bumpResponse_derivWithin_sub hA s v ht]
    have hbf_mem : MemLp (bumpForcing A s v) q halfLineVol :=
      memLp_bumpForcing hA s v q
    have hbf_norm : eLpNorm (bumpForcing A s v) q halfLineVol ≤ ENNReal.ofReal ε := by
      simpa only [ε, c₀] using eLpNorm_bumpForcing_le hA hbg hs v q
    obtain ⟨x, hx_sol, hx_mem, hx_norm⟩ := hHUS.2 ε hε_pos y hy_c1
      (hbf_mem.ae_eq hy_res_ae.symm) ((eLpNorm_congr_ae hy_res_ae).trans_le hbf_norm)
    have hx_lin : IsLinearSol A x := isSemilinearSol_zero_iff.mp hx_sol
    let x0_raw : X := x 0
    let x₀ : X := (ContinuousLinearMap.id ℝ X - P₀) x0_raw
    let p₀ : X := P₀ x0_raw
    have hx0_decomp : x0_raw = p₀ + x₀ := by
      simp [p₀, x₀]
    have hPx₀ : P₀ x₀ = 0 := by
      have hPP : P₀ (P₀ x0_raw) = P₀ x0_raw := DFunLike.congr_fun hP₀_idem x0_raw
      simp [x₀, hPP]
    have hx_eq_add : ∀ t ≥ 0, x t - evolFamily A t 0 x₀ = evolFamily A t 0 p₀ := by
      intro t ht
      rw [hx_lin.eq_evolFamily hA ht le_rfl]
      change evolFamily A t 0 x0_raw - evolFamily A t 0 x₀ = evolFamily A t 0 p₀
      rw [hx0_decomp, map_add, add_sub_cancel_right]
    have hy_Icc_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖y t‖ ≤ M₀ * ε := by
      intro t ht
      have hint_norm : IntervalIntegrable (fun τ ↦ ‖bumpForcing A s v τ‖) volume 0 t :=
        ((continuous_bumpForcing hA s v).norm).intervalIntegrable 0 t
      have hle_int : ‖y t‖ ≤ ∫ τ in (0 : ℝ)..t, M₀ * ‖bumpForcing A s v τ‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Filter.Eventually.of_forall ?_)
          (hint_norm.const_mul M₀)
        intro τ hτ
        have ht1 : t ∈ Icc (0 : ℝ) 1 := ht
        have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        exact ((evolFamily A t τ).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hM₀ t ht1 τ hτ1) (norm_nonneg _))
      have hint_all : IntervalIntegrable (fun τ ↦ M₀ * ‖bumpForcing A s v τ‖) volume 0 1 :=
        (((continuous_bumpForcing hA s v).norm).const_mul M₀).intervalIntegrable 0 1
      have hmono : ∫ τ in (0 : ℝ)..t, M₀ * ‖bumpForcing A s v τ‖ ≤
          ∫ τ in (0 : ℝ)..1, M₀ * ‖bumpForcing A s v τ‖ :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hM₀_pos.le (norm_nonneg _)) hint_all
      have h_int1 : ∫ τ in (0 : ℝ)..1, ‖bumpForcing A s v τ‖ =
          ENNReal.toReal (eLpNorm (bumpForcing A s v) 1 (volume.restrict (Icc 0 1))) := by
        have hmeas : AEStronglyMeasurable (bumpForcing A s v) (volume.restrict (Icc 0 1)) :=
          (continuous_bumpForcing hA s v).aestronglyMeasurable
        rw [intervalIntegral.integral_of_le zero_le_one,
          setIntegral_congr_set Ioc_ae_eq_Icc,
          eLpNorm_one_eq_lintegral_eNorm hmeas,
          integral_norm_eq_lintegral_eNorm hmeas]
      have h_lp1 :
          ENNReal.toReal (eLpNorm (bumpForcing A s v) 1 (volume.restrict (Icc 0 1))) ≤ ε := by
        have h1 := (eLpNorm_restrict_Icc_unit_le_eLpNorm hq1 hbf_mem le_rfl).trans hbf_norm
        rw [zero_add] at h1
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h1
        rwa [ENNReal.toReal_ofReal hε_pos.le] at h2
      calc ‖y t‖
          ≤ ∫ τ in (0 : ℝ)..1, M₀ * ‖bumpForcing A s v τ‖ := hle_int.trans hmono
        _ = M₀ * ∫ τ in (0 : ℝ)..1, ‖bumpForcing A s v τ‖ :=
            intervalIntegral.integral_const_mul M₀ _
        _ = M₀ * ENNReal.toReal (eLpNorm (bumpForcing A s v) 1 (volume.restrict (Icc 0 1))) := by
            rw [h_int1]
        _ ≤ M₀ * ε := mul_le_mul_of_nonneg_left h_lp1 hM₀_pos.le
    have hy_cont : Continuous y := by
      have heq : y = fun t ↦ (∫ τ in (0 : ℝ)..t, bumpScalar s τ) • evolFamily A t s v :=
        funext (bumpResponse_eq_integral_smul hA s v)
      rw [heq]
      exact (intervalIntegral.continuous_primitive
        (fun a b ↦ (continuous_bumpScalar s).intervalIntegrable a b) 0).smul
        (evolFamily_continuous_fst hA s v)
    have hsub01 : Icc (0 : ℝ) 1 ⊆ Ici (0 : ℝ) := fun _ ht ↦ ht.1
    have hy_Icc_lp : eLpNorm y p (volume.restrict (Icc 0 1)) ≤ ENNReal.ofReal (M₀ * ε) := by
      have hle := eLpNorm_restrict_Icc_le_of_bound (p := p) (a := 0) (b := 1)
        hy_cont.aestronglyMeasurable hy_Icc_bound
      simpa using hle
    have hxy_Icc_lp : eLpNorm (x - y) p (volume.restrict (Icc 0 1)) ≤ ENNReal.ofReal (L * ε) :=
      (eLpNorm_mono_measure (x - y) (Measure.restrict_mono hsub01 le_rfl)).trans hx_norm
    have hx_Icc_lp : eLpNorm x p (volume.restrict (Icc 0 1)) ≤ ENNReal.ofReal ((L + M₀) * ε) := by
      have hdecomp : x = (x - y) + y := (sub_add_cancel x y).symm
      have hmeas1 : AEStronglyMeasurable (x - y) (volume.restrict (Icc 0 1)) :=
        hx_mem.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub01 le_rfl)
      have hmeas2 : AEStronglyMeasurable y (volume.restrict (Icc 0 1)) :=
        hy_cont.aestronglyMeasurable
      calc eLpNorm x p (volume.restrict (Icc 0 1))
          = eLpNorm ((x - y) + y) p (volume.restrict (Icc 0 1)) := by rw [← hdecomp]
        _ ≤ eLpNorm (x - y) p (volume.restrict (Icc 0 1)) +
              eLpNorm y p (volume.restrict (Icc 0 1)) := eLpNorm_add_le hp1
        _ ≤ ENNReal.ofReal (L * ε) + ENNReal.ofReal (M₀ * ε) := add_le_add hxy_Icc_lp hy_Icc_lp
        _ = ENNReal.ofReal ((L + M₀) * ε) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hHUS.1.le hε_pos.le)
              (mul_nonneg hM₀_pos.le hε_pos.le), add_mul]
    let x_cut : ℝ → X := Set.indicator (Icc 0 1) x
    have hind_eq : Set.indicator (Ici (0 : ℝ)) x_cut = Set.indicator (Icc 0 1) x := by
      ext t
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · simp [x_cut, ht, ht.1]
      · simp [x_cut, ht]
    have hx_cut_mem : MemLp x_cut p halfLineVol := by
      have hmem1 : MemLp x p (volume.restrict (Icc 0 1)) := by
        have hmem_sub : MemLp (x - y) p (volume.restrict (Icc 0 1)) :=
          hx_mem.mono_measure (Measure.restrict_mono hsub01 le_rfl)
        have hmem_y : MemLp y p (volume.restrict (Icc 0 1)) :=
          continuousOn_Icc_memLp hy_cont.continuousOn
        simpa using hmem_sub.add hmem_y
      rw [memLp_halfLineVol_iff_indicator, hind_eq,
        memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
      exact hmem1
    have hx_cut_lp : eLpNorm x_cut p halfLineVol ≤ ENNReal.ofReal ((L + M₀) * ε) := by
      rw [← eLpNorm_indicator_Ici_eq, hind_eq,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet]
      exact hx_Icc_lp
    have hx0_raw_le : ‖x0_raw‖ ≤ M₀ * ((L + M₀) * ε) := by
      have hbound : ∀ t ∈ Icc (0 : ℝ) (0 + 1), ‖x0_raw‖ ≤ M₀ * ‖x_cut t‖ := by
        intro t ht
        rw [zero_add] at ht
        have heq_t : x0_raw = evolFamily A 0 t (x t) :=
          (evolFamily_comp_symm_apply hA 0 t x0_raw).symm.trans
            (by rw [← hx_lin.eq_evolFamily hA ht.1 le_rfl])
        have hcut_t : x_cut t = x t := Set.indicator_of_mem ht x
        rw [hcut_t]
        calc ‖x0_raw‖ = ‖evolFamily A 0 t (x t)‖ := by rw [heq_t]
          _ ≤ ‖evolFamily A 0 t‖ * ‖x t‖ := (evolFamily A 0 t).le_opNorm (x t)
          _ ≤ M₀ * ‖x t‖ :=
              mul_le_mul_of_nonneg_right (hM₀ 0 ⟨le_rfl, zero_le_one⟩ t ht) (norm_nonneg _)
      have h1 := le_mul_toReal_eLpNorm_of_Icc_unit hp1 hx_cut_mem le_rfl hM₀_pos.le hbound
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hx_cut_lp
      rw [ENNReal.toReal_ofReal (mul_nonneg (add_nonneg hHUS.1.le hM₀_pos.le) hε_pos.le)] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hM₀_pos.le)
    have hp₀_mem_sub : p₀ ∈ stableSubspace A p := by
      rw [← hP₀_range]
      exact ⟨x0_raw, rfl⟩
    have hp₀_lp : eLpNorm (fun t ↦ evolFamily A t 0 p₀) p halfLineVol ≤
        ENNReal.ofReal (M₁ * ‖P₀‖ * M₀ * (L + M₀) * ε) := by
      refine (hM₁ p₀ hp₀_mem_sub).trans (ENNReal.ofReal_le_ofReal ?_)
      have hp₀_norm : ‖p₀‖ ≤ ‖P₀‖ * (M₀ * ((L + M₀) * ε)) :=
        (P₀.le_opNorm x0_raw).trans (mul_le_mul_of_nonneg_left hx0_raw_le (norm_nonneg P₀))
      calc M₁ * ‖p₀‖
          ≤ M₁ * (‖P₀‖ * (M₀ * ((L + M₀) * ε))) :=
            mul_le_mul_of_nonneg_left hp₀_norm hM₁_pos.le
        _ = M₁ * ‖P₀‖ * M₀ * (L + M₀) * ε := by ring
    let z : ℝ → X := fun t ↦ y t - evolFamily A t 0 x₀
    have hz_ae : z =ᵐ[halfLineVol] fun t ↦ -((x - y) t) + evolFamily A t 0 p₀ := by
      filter_upwards [halfLineVol_ae_nonneg] with t ht
      have h1 := hx_eq_add t ht
      dsimp [z]
      calc y t - evolFamily A t 0 x₀
          = -(x t - y t) + (x t - evolFamily A t 0 x₀) := by abel
        _ = -((x - y) t) + evolFamily A t 0 p₀ := by rw [h1]; rfl
    have hz_mem : MemLp z p halfLineVol :=
      (hx_mem.neg.add hp₀_mem_sub).ae_eq hz_ae.symm
    have hz_lp : eLpNorm z p halfLineVol ≤ ENNReal.ofReal (K_z * ‖v‖) := by
      have hneg_eq : eLpNorm (fun t ↦ -((x - y) t)) p halfLineVol = eLpNorm (x - y) p halfLineVol :=
        eLpNorm_neg (x - y) p halfLineVol
      calc eLpNorm z p halfLineVol
          = eLpNorm (fun t ↦ -((x - y) t) + evolFamily A t 0 p₀) p halfLineVol :=
            eLpNorm_congr_ae hz_ae
        _ ≤ eLpNorm (fun t ↦ -((x - y) t)) p halfLineVol +
              eLpNorm (fun t ↦ evolFamily A t 0 p₀) p halfLineVol := eLpNorm_add_le hp1
        _ = eLpNorm (x - y) p halfLineVol +
              eLpNorm (fun t ↦ evolFamily A t 0 p₀) p halfLineVol := by rw [hneg_eq]
        _ ≤ ENNReal.ofReal (L * ε) + ENNReal.ofReal (M₁ * ‖P₀‖ * M₀ * (L + M₀) * ε) :=
            add_le_add hx_norm hp₀_lp
        _ = ENNReal.ofReal (K_z * ‖v‖) := by
            have hnn1 : 0 ≤ L * ε := mul_nonneg hHUS.1.le hε_pos.le
            have hnn2 : 0 ≤ M₁ * ‖P₀‖ * M₀ * (L + M₀) * ε := by
              have hM₁_nn := hM₁_pos.le
              have hM₀_nn := hM₀_pos.le
              have hL_nn := hHUS.1.le
              have hP₀_nn := norm_nonneg P₀
              positivity
            rw [← ENNReal.ofReal_add hnn1 hnn2]
            congr 1
            dsimp [K_z, ε]
            ring
    let u_s : X := evolFamily A s 0 x₀
    have hPu_s : dichotomyProj A P₀ s u_s = 0 := by
      dsimp [u_s]
      rw [evolFamily_comp_symm_apply hA, hPx₀, map_zero]
    have htail_mem :
        MemLp (fun t ↦ evolFamily A t s (v - u_s)) p (volume.restrict (Ici (s + 1))) := by
      have hsub : Ici (s + 1) ⊆ Ici (0 : ℝ) :=
        fun _ ht ↦ (by linarith : (0 : ℝ) ≤ s + 1).trans ht
      have hz_tail : MemLp z p (volume.restrict (Ici (s + 1))) :=
        hz_mem.mono_measure (Measure.restrict_mono hsub le_rfl)
      have heq_tail : (fun t ↦ evolFamily A t s (v - u_s)) =ᵐ[volume.restrict (Ici (s + 1))] z := by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        dsimp [z, y]
        rw [bumpResponse_eq_evolFamily_of_ge hA hs ht v, map_sub]
        dsimp [u_s]
        rw [evolFamily_comp_apply hA t s 0 x₀]
      exact hz_tail.ae_eq heq_tail.symm
    have hv_sub_rng : v - u_s ∈ LinearMap.range (dichotomyProj A P₀ s : X →ₗ[ℝ] X) :=
      (mem_range_dichotomyProj_iff_memLp_Ici_add_one hA hP₀_idem hP₀_range hs (v - u_s)).mpr
        htail_mem
    have hPv_sub : dichotomyProj A P₀ s (v - u_s) = v - u_s := by
      rcases hv_sub_rng with ⟨w, hw⟩
      rw [← hw]
      exact dichotomyProj_comp_self_apply hA hP₀_idem s w
    have hu_s_eq : u_s = (ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s) v := by
      rw [map_sub, hPu_s, sub_zero] at hPv_sub
      simp only [sub_apply, ContinuousLinearMap.id_apply]
      rw [hPv_sub]
      abel
    exact ⟨x₀, hu_s_eq, hz_mem, hz_lp⟩

/-- Uniform operator norm bound on the propagated projections `P(s) = T(s, 0) P₀ T(0, s)` for
all `s ≥ 0`. -/
theorem exists_dichotomyProj_opNorm_le [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    {L C a : ℝ} (hHUS : IsHUSConstant A (fun _ _ ↦ 0) p q L)
    (hbg : HasBoundedGrowthWith A C a) {P₀ : X →L[ℝ] X}
    (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p) :
    ∃ M_P > 0, ∀ s ≥ 0, ∀ v : X, ‖dichotomyProj A P₀ s v‖ ≤ M_P * ‖v‖ := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_evolFamily_opNorm_bound_Icc hA 1
  obtain ⟨K_z, hK_z_pos, hker_sol⟩ :=
    exists_bumpResponse_ker_sol hA hp1 hq1 hHUS hbg hP₀_idem hP₀_range
  let M_P : ℝ := max (M₀ * ‖P₀‖ * M₀ + 1) (1 + C * Real.exp a * K_z)
  have hM_P_pos : 0 < M_P := by
    have h1 : 0 < M₀ * ‖P₀‖ * M₀ + 1 := by positivity
    exact h1.trans_le (le_max_left _ _)
  refine ⟨M_P, hM_P_pos, fun s hs v ↦ ?_⟩
  by_cases hs1 : s ≤ 1
  · have hP_bound : ‖dichotomyProj A P₀ s v‖ ≤ M₀ * ‖P₀‖ * M₀ * ‖v‖ := by
      rw [dichotomyProj_apply]
      have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hs1⟩
      have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      calc ‖evolFamily A s 0 (P₀ (evolFamily A 0 s v))‖
          ≤ ‖evolFamily A s 0‖ * ‖P₀ (evolFamily A 0 s v)‖ := (evolFamily A s 0).le_opNorm _
        _ ≤ M₀ * (‖P₀‖ * (M₀ * ‖v‖)) :=
            mul_le_mul (hM₀ s hs_mem 0 h0_mem)
              ((P₀.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left ((evolFamily A 0 s).le_opNorm v |>.trans
                  (mul_le_mul_of_nonneg_right (hM₀ 0 h0_mem s hs_mem) (norm_nonneg v)))
                  (norm_nonneg P₀)))
              (norm_nonneg _) hM₀_pos.le
        _ = M₀ * ‖P₀‖ * M₀ * ‖v‖ := by ring
    have hMP1 : M₀ * ‖P₀‖ * M₀ ≤ M_P :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    exact hP_bound.trans (mul_le_mul_of_nonneg_right hMP1 (norm_nonneg v))
  · push Not at hs1
    obtain ⟨x₀, hx₀_s, hz_mem, hz_lp⟩ := hker_sol s hs v
    let u_s : X := (ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s) v
    let z : ℝ → X := fun t ↦ bumpResponse A s v t - evolFamily A t 0 x₀
    have hz_Icc : ∀ t ∈ Icc (s - 1) s, z t = -evolFamily A t s u_s := by
      intro t ht
      dsimp [z, u_s]
      rw [bumpResponse_eq_zero_of_le hA hs ht.2 v, zero_sub, ← hx₀_s,
        evolFamily_comp_apply hA t s 0 x₀]
    have hu_s_le : ‖u_s‖ ≤ C * Real.exp a * K_z * ‖v‖ := by
      have hbound : ∀ t ∈ Icc (s - 1) ((s - 1) + 1), ‖u_s‖ ≤ (C * Real.exp a) * ‖z t‖ := by
        intro t ht
        have ht' : t ∈ Icc (s - 1) s := by
          refine ⟨ht.1, ?_⟩
          linarith [ht.2]
        rw [hz_Icc t ht', norm_neg]
        have heq_u : u_s = evolFamily A s t (evolFamily A t s u_s) :=
          (evolFamily_comp_symm_apply hA s t u_s).symm
        calc ‖u_s‖
            = ‖evolFamily A s t (evolFamily A t s u_s)‖ := by conv_lhs => rw [heq_u]
          _ ≤ ‖evolFamily A s t‖ * ‖evolFamily A t s u_s‖ := (evolFamily A s t).le_opNorm _
          _ ≤ (C * Real.exp a) * ‖evolFamily A t s u_s‖ :=
              mul_le_mul_of_nonneg_right (hbg.opNorm_le_unit (by linarith [ht'.1, hs1])
                ⟨ht'.2, by linarith [ht'.1]⟩) (norm_nonneg _)
      have h1 := le_mul_toReal_eLpNorm_of_Icc_unit hp1 hz_mem (by linarith)
        (mul_nonneg hbg.1.le (Real.exp_pos a).le) hbound
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hz_lp
      rw [ENNReal.toReal_ofReal (mul_nonneg hK_z_pos.le (norm_nonneg v))] at h2
      calc ‖u_s‖
          ≤ (C * Real.exp a) * ENNReal.toReal (eLpNorm z p halfLineVol) := h1
        _ ≤ (C * Real.exp a) * (K_z * ‖v‖) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hbg.1.le (Real.exp_pos a).le)
        _ = C * Real.exp a * K_z * ‖v‖ := by ring
    have hPv_eq : dichotomyProj A P₀ s v = v - u_s := by
      dsimp [u_s]
      simp only [sub_apply, ContinuousLinearMap.id_apply]
      abel
    calc ‖dichotomyProj A P₀ s v‖
        = ‖v - u_s‖ := by rw [hPv_eq]
      _ ≤ ‖v‖ + ‖u_s‖ := norm_sub_le v u_s
      _ ≤ ‖v‖ + C * Real.exp a * K_z * ‖v‖ := add_le_add_right hu_s_le _
      _ = (1 + C * Real.exp a * K_z) * ‖v‖ := by ring
      _ ≤ M_P * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)

/-- Uniform `L^p([s, ∞))` norm bound for trajectories starting in `range P(s)`. -/
theorem exists_stable_range_eLpNorm_le [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    {L C a : ℝ} (hHUS : IsHUSConstant A (fun _ _ ↦ 0) p q L)
    (hbg : HasBoundedGrowthWith A C a) {P₀ : X →L[ℝ] X}
    (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p) :
    ∃ M_s > 0, ∀ s ≥ 0, ∀ w ∈ LinearMap.range (dichotomyProj A P₀ s : X →ₗ[ℝ] X),
      MemLp (fun t ↦ evolFamily A t s w) p (volume.restrict (Ici s)) ∧
      eLpNorm (fun t ↦ evolFamily A t s w) p (volume.restrict (Ici s)) ≤
        ENNReal.ofReal (M_s * ‖w‖) := by
  obtain ⟨K_z, hK_z_pos, hker_sol⟩ :=
    exists_bumpResponse_ker_sol hA hp1 hq1 hHUS hbg hP₀_idem hP₀_range
  let M_s : ℝ := K_z + C * Real.exp a
  have hM_s_pos : 0 < M_s :=
    add_pos_of_pos_of_nonneg hK_z_pos (mul_nonneg hbg.1.le (Real.exp_pos a).le)
  refine ⟨M_s, hM_s_pos, fun s hs w hw ↦ ?_⟩
  have hPw : dichotomyProj A P₀ s w = w := by
    rcases hw with ⟨u, rfl⟩
    exact dichotomyProj_comp_self_apply hA hP₀_idem s u
  obtain ⟨x₀, hx₀_s, hz_mem, hz_lp⟩ := hker_sol s hs w
  have hx₀_s_zero : evolFamily A s 0 x₀ = 0 := by
    rw [hx₀_s, sub_apply, ContinuousLinearMap.id_apply, hPw, sub_self]
  have hx₀_zero : ∀ t : ℝ, evolFamily A t 0 x₀ = 0 := fun t ↦ by
    rw [← evolFamily_comp_apply hA t s 0 x₀, hx₀_s_zero, map_zero]
  have hz_eq_bump : (fun t ↦ bumpResponse A s w t - evolFamily A t 0 x₀) = bumpResponse A s w := by
    ext t
    rw [hx₀_zero t, sub_zero]
  rw [hz_eq_bump] at hz_mem hz_lp
  have htail : eLpNorm (fun t ↦ evolFamily A t s w) p (volume.restrict (Ici (s + 1))) ≤
      ENNReal.ofReal (K_z * ‖w‖) := by
    have hsub : Ici (s + 1) ⊆ Ici (0 : ℝ) := fun _ ht ↦ (by linarith : (0 : ℝ) ≤ s + 1).trans ht
    have heq : (fun t ↦ evolFamily A t s w) =ᵐ[volume.restrict (Ici (s + 1))]
        bumpResponse A s w := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact (bumpResponse_eq_evolFamily_of_ge hA hs ht w).symm
    rw [eLpNorm_congr_ae heq]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans hz_lp
  have hhead : eLpNorm (fun t ↦ evolFamily A t s w) p (volume.restrict (Icc s (s + 1))) ≤
      ENNReal.ofReal (C * Real.exp a * ‖w‖) := by
    have hbound : ∀ t ∈ Icc s (s + 1), ‖evolFamily A t s w‖ ≤ C * Real.exp a * ‖w‖ := fun t ht ↦
      ((evolFamily A t s).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hbg.opNorm_le_unit hs ht) (norm_nonneg w))
    have hle := eLpNorm_restrict_Icc_le_of_bound (p := p) (a := s) (b := s + 1)
      (evolFamily_continuous_fst hA s w).aestronglyMeasurable hbound
    have hsub : (s + 1) - s = 1 := by ring
    rwa [hsub, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one] at hle
  have hmem_half : MemLp (fun t ↦ evolFamily A t s w) p halfLineVol :=
    (mem_range_dichotomyProj_iff_memLp hA hP₀_idem hP₀_range s w).mp hw
  have hmem_Ici : MemLp (fun t ↦ evolFamily A t s w) p (volume.restrict (Ici s)) :=
    hmem_half.mono_measure (Measure.restrict_mono (fun _ ht ↦ hs.trans ht) le_rfl)
  let f_traj : ℝ → X := fun t ↦ evolFamily A t s w
  have hsplit_ae : f_traj =ᵐ[volume.restrict (Ici s)]
      Set.indicator (Icc s (s + 1)) f_traj + Set.indicator (Ioi (s + 1)) f_traj := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    simp only [Pi.add_apply]
    by_cases ht1 : t ≤ s + 1
    · have hmem1 : t ∈ Icc s (s + 1) := ⟨ht, ht1⟩
      have hmem2 : t ∉ Ioi (s + 1) := not_lt.mpr ht1
      simp [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hmem2]
    · push Not at ht1
      have hmem1 : t ∉ Icc s (s + 1) := fun h ↦ not_lt_of_ge h.2 ht1
      have hmem2 : t ∈ Ioi (s + 1) := ht1
      simp [Set.indicator_of_notMem hmem1, Set.indicator_of_mem hmem2]
  have hlp_Ici : eLpNorm f_traj p (volume.restrict (Ici s)) ≤
      ENNReal.ofReal (M_s * ‖w‖) := by
    calc eLpNorm f_traj p (volume.restrict (Ici s))
        = eLpNorm (Set.indicator (Icc s (s + 1)) f_traj + Set.indicator (Ioi (s + 1)) f_traj) p
            (volume.restrict (Ici s)) := eLpNorm_congr_ae hsplit_ae
      _ ≤ eLpNorm (Set.indicator (Icc s (s + 1)) f_traj) p (volume.restrict (Ici s)) +
            eLpNorm (Set.indicator (Ioi (s + 1)) f_traj) p (volume.restrict (Ici s)) :=
          eLpNorm_add_le hp1
      _ ≤ eLpNorm f_traj p (volume.restrict (Icc s (s + 1))) +
            eLpNorm f_traj p (volume.restrict (Ici (s + 1))) := by
          rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,
            eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet,
            Measure.restrict_restrict measurableSet_Icc,
            Measure.restrict_restrict measurableSet_Ioi]
          have h1 : Icc s (s + 1) ∩ Ici s = Icc s (s + 1) := inter_eq_left.mpr fun _ h ↦ h.1
          have h2 : Ioi (s + 1) ∩ Ici s ⊆ Ici (s + 1) := fun _ h ↦ h.1.le
          rw [h1]
          exact add_le_add_right (eLpNorm_mono_measure f_traj (Measure.restrict_mono h2 le_rfl)) _
      _ ≤ ENNReal.ofReal (C * Real.exp a * ‖w‖) + ENNReal.ofReal (K_z * ‖w‖) :=
          add_le_add hhead htail
      _ = ENNReal.ofReal (M_s * ‖w‖) := by
          have hnn1 : 0 ≤ C * Real.exp a * ‖w‖ :=
            mul_nonneg (mul_nonneg hbg.1.le (Real.exp_pos a).le) (norm_nonneg w)
          have hnn2 : 0 ≤ K_z * ‖w‖ := mul_nonneg hK_z_pos.le (norm_nonneg w)
          rw [← ENNReal.ofReal_add hnn1 hnn2]
          congr 1
          dsimp [M_s]
          ring
  exact ⟨hmem_Ici, hlp_Ici⟩

/-- Uniform `L^p` bounds for `bumpResponse A s (P(s) v)` on `[0, ∞)` and `T(·, s) P(s) v` on
`[s, ∞)`. -/
theorem exists_bumpResponse_dichotomyProj_eLpNorm_le [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    {L C a : ℝ} (hHUS : IsHUSConstant A (fun _ _ ↦ 0) p q L)
    (hbg : HasBoundedGrowthWith A C a) {P₀ : X →L[ℝ] X}
    (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p) :
    ∃ M_b > 0, ∀ s ≥ 0, ∀ v : X,
      MemLp (bumpResponse A s (dichotomyProj A P₀ s v)) p halfLineVol ∧
      eLpNorm (bumpResponse A s (dichotomyProj A P₀ s v)) p halfLineVol ≤
        ENNReal.ofReal (M_b * ‖v‖) ∧
      eLpNorm (fun t ↦ evolFamily A t s (dichotomyProj A P₀ s v)) p (volume.restrict (Ici s)) ≤
        ENNReal.ofReal (M_b * ‖v‖) := by
  obtain ⟨K_z, hK_z_pos, hker_sol⟩ :=
    exists_bumpResponse_ker_sol hA hp1 hq1 hHUS hbg hP₀_idem hP₀_range
  obtain ⟨M_s, hM_s_pos, hstable⟩ :=
    exists_stable_range_eLpNorm_le hA hp1 hq1 hHUS hbg hP₀_idem hP₀_range
  obtain ⟨M_P, hM_P_pos, hMP⟩ :=
    exists_dichotomyProj_opNorm_le hA hp1 hq1 hHUS hbg hP₀_idem hP₀_range
  let M_b : ℝ := max K_z M_s * M_P
  have hM_b_pos : 0 < M_b := mul_pos (lt_of_lt_of_le hK_z_pos (le_max_left _ _)) hM_P_pos
  refine ⟨M_b, hM_b_pos, fun s hs v ↦ ?_⟩
  let w : X := dichotomyProj A P₀ s v
  have hw_rng : w ∈ LinearMap.range (dichotomyProj A P₀ s : X →ₗ[ℝ] X) := ⟨v, rfl⟩
  have hPw : dichotomyProj A P₀ s w = w := dichotomyProj_comp_self_apply hA hP₀_idem s v
  obtain ⟨x₀, hx₀_s, hz_mem, hz_lp⟩ := hker_sol s hs w
  have hx₀_s_zero : evolFamily A s 0 x₀ = 0 := by
    rw [hx₀_s, sub_apply, ContinuousLinearMap.id_apply, hPw, sub_self]
  have hx₀_zero : ∀ t : ℝ, evolFamily A t 0 x₀ = 0 := fun t ↦ by
    rw [← evolFamily_comp_apply hA t s 0 x₀, hx₀_s_zero, map_zero]
  have hz_eq_bump : (fun t ↦ bumpResponse A s w t - evolFamily A t 0 x₀) = bumpResponse A s w := by
    ext t
    rw [hx₀_zero t, sub_zero]
  rw [hz_eq_bump] at hz_mem hz_lp
  have hw_norm : ‖w‖ ≤ M_P * ‖v‖ := hMP s hs v
  refine ⟨hz_mem, ?_, ?_⟩
  · refine hz_lp.trans (ENNReal.ofReal_le_ofReal ?_)
    calc K_z * ‖w‖
        ≤ max K_z M_s * (M_P * ‖v‖) :=
          mul_le_mul (le_max_left _ _) hw_norm (norm_nonneg w)
            (le_trans hK_z_pos.le (le_max_left _ _))
      _ = M_b * ‖v‖ := by dsimp [M_b]; ring
  · refine (hstable s hs w hw_rng).2.trans (ENNReal.ofReal_le_ofReal ?_)
    calc M_s * ‖w‖
        ≤ max K_z M_s * (M_P * ‖v‖) :=
          mul_le_mul (le_max_right _ _) hw_norm (norm_nonneg w)
            (le_trans hM_s_pos.le (le_max_right _ _))
      _ = M_b * ‖v‖ := by dsimp [M_b]; ring

/-- Uniform `L^p([0, s])` norm bound for trajectories starting in `ker P(s)`. -/
theorem exists_unstable_ker_eLpNorm_le [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    {L C a : ℝ} (hHUS : IsHUSConstant A (fun _ _ ↦ 0) p q L)
    (hbg : HasBoundedGrowthWith A C a) {P₀ : X →L[ℝ] X}
    (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p) :
    ∃ M_u > 0, ∀ s ≥ 0, ∀ w ∈ LinearMap.ker (dichotomyProj A P₀ s : X →ₗ[ℝ] X),
      MemLp (fun t ↦ evolFamily A t s w) p (volume.restrict (Icc 0 s)) ∧
      eLpNorm (fun t ↦ evolFamily A t s w) p (volume.restrict (Icc 0 s)) ≤
        ENNReal.ofReal (M_u * ‖w‖) := by
  obtain ⟨K_z, hK_z_pos, hker_sol⟩ :=
    exists_bumpResponse_ker_sol hA hp1 hq1 hHUS hbg hP₀_idem hP₀_range
  refine ⟨K_z, hK_z_pos, fun s hs w hw ↦ ?_⟩
  have hPw0 : dichotomyProj A P₀ s w = 0 := hw
  obtain ⟨x₀, hx₀_s, hz_mem, hz_lp⟩ := hker_sol s hs w
  have hx₀_s_eq : evolFamily A s 0 x₀ = w := by
    rw [hx₀_s, sub_apply, ContinuousLinearMap.id_apply, hPw0, sub_zero]
  have heq_Icc : (fun t ↦ evolFamily A t s w) =ᵐ[volume.restrict (Icc 0 s)]
      fun t ↦ -(bumpResponse A s w t - evolFamily A t 0 x₀) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [bumpResponse_eq_zero_of_le hA hs ht.2 w, zero_sub, neg_neg,
      ← hx₀_s_eq, evolFamily_comp_apply hA t s 0 x₀]
  have hsub : Icc (0 : ℝ) s ⊆ Ici (0 : ℝ) := fun _ ht ↦ ht.1
  have hmem_Icc : MemLp (fun t ↦ evolFamily A t s w) p (volume.restrict (Icc 0 s)) :=
    (hz_mem.neg.mono_measure (Measure.restrict_mono hsub le_rfl)).ae_eq heq_Icc.symm
  have hlp_Icc : eLpNorm (fun t ↦ evolFamily A t s w) p (volume.restrict (Icc 0 s)) ≤
      ENNReal.ofReal (K_z * ‖w‖) := by
    rw [eLpNorm_congr_ae heq_Icc]
    change eLpNorm (-(fun t ↦ bumpResponse A s w t - evolFamily A t 0 x₀)) p
      (volume.restrict (Icc 0 s)) ≤ _
    rw [eLpNorm_neg]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans hz_lp
  exact ⟨hmem_Icc, hlp_Icc⟩

/-- Uniform `L^p([0, s])` norm bound for `t ↦ T(t, s) (Id - P(s)) v` for all `s ≥ 0` and
`v ∈ X`. -/
theorem exists_evolFamily_sub_dichotomyProj_eLpNorm_le [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    {L C a : ℝ} (hHUS : IsHUSConstant A (fun _ _ ↦ 0) p q L)
    (hbg : HasBoundedGrowthWith A C a) {P₀ : X →L[ℝ] X}
    (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p) :
    ∃ M_u' > 0, ∀ s ≥ 0, ∀ v : X,
      MemLp (fun t ↦ evolFamily A t s ((ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s) v))
        p (volume.restrict (Icc 0 s)) ∧
      eLpNorm (fun t ↦ evolFamily A t s ((ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s) v))
        p (volume.restrict (Icc 0 s)) ≤ ENNReal.ofReal (M_u' * ‖v‖) := by
  obtain ⟨M_u, hM_u_pos, hunstable⟩ :=
    exists_unstable_ker_eLpNorm_le hA hp1 hq1 hHUS hbg hP₀_idem hP₀_range
  obtain ⟨M_P, hM_P_pos, hMP⟩ :=
    exists_dichotomyProj_opNorm_le hA hp1 hq1 hHUS hbg hP₀_idem hP₀_range
  refine ⟨M_u * (1 + M_P), mul_pos hM_u_pos (add_pos zero_lt_one hM_P_pos), fun s hs v ↦ ?_⟩
  let w : X := (ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s) v
  have hw_ker : w ∈ LinearMap.ker (dichotomyProj A P₀ s : X →ₗ[ℝ] X) := by
    change dichotomyProj A P₀ s ((ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s) v) = 0
    rw [sub_apply, ContinuousLinearMap.id_apply, map_sub,
      dichotomyProj_comp_self_apply hA hP₀_idem s v, sub_self]
  obtain ⟨hmem, hlp⟩ := hunstable s hs w hw_ker
  refine ⟨hmem, hlp.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hw_norm : ‖w‖ ≤ (1 + M_P) * ‖v‖ := by
    dsimp [w]
    simp only [sub_apply, ContinuousLinearMap.id_apply]
    calc ‖v - dichotomyProj A P₀ s v‖
        ≤ ‖v‖ + ‖dichotomyProj A P₀ s v‖ := norm_sub_le _ _
      _ ≤ ‖v‖ + M_P * ‖v‖ := add_le_add_right (hMP s hs v) _
      _ = (1 + M_P) * ‖v‖ := by ring
  calc M_u * ‖w‖
      ≤ M_u * ((1 + M_P) * ‖v‖) := mul_le_mul_of_nonneg_left hw_norm hM_u_pos.le
    _ = M_u * (1 + M_P) * ‖v‖ := by ring

end DichotomyProjections

end Papers.arxiv_2409_14108
