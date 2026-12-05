module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nascimento, R. Sanchis, D. Ungaretti,
   "Percolation with random one-dimensional reinforcements", arXiv:2406.08614,
   https://arxiv.org/abs/2406.08614, DOI: https://doi.org/10.1016/j.spa.2025.104704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2406_08614.Defs
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Statistics.TimeSeries.FunctionalDependence
import Mathlib.Analysis.SpecialFunctions.Log.Summable
/-!
# Stack Model Vertical Reflection Symmetry and Good Environment Events
(`arxiv-2406.08614`, Section 4)
Vertical reflection isomorphism `(v, z) ↦ (v, -z)` on `G □ SimpleGraph.hasse ℤ`, environment index
reflection `Λ ↦ (n ↦ Λ (-n))`, and Lemma 3 establishing positivity,
shift-invariance, and bilateral recurrence of `stackGoodEvent`.
## Main declarations
- **Vertical reflection symmetry**: `verticalReflectIso`, `stackEnvReflect`,
  `measurePreserving_stackEnvReflect`, `stackCenter_stackEnvReflect`,
  `verticalReflectIso_image_box`, `verticalReflectIso_image_stackBox`,
  `verticalReflectIso_image_stackRegion`, `verticalReflectIso_image_stackUpperRegion`,
  `verticalReflectIso_image_stackLowerRegion`.
- **Good environment events**: `stackMinCutoff`, `stackGoodEvent`,
  `measurableSet_stackGoodEvent`, `envMeasure_real_stackGoodEvent_eq`,
  `envMeasure_real_stackGoodEvent_pos`, `ae_infinite_stackGoodEvent_both_sides`.
## Source correspondence
- `main.tex`: `\label{lema:stackAk}` (`stackMinCutoff`,
  `stackGoodEvent`, `envMeasure_real_stackGoodEvent_eq`, `envMeasure_real_stackGoodEvent_pos`,
  `ae_infinite_stackGoodEvent_both_sides`).
## Formalization notes
- Line 638: the proof assumes $X$ is unbounded; bounded $X$ is handled
  separately via deterministic finite cylinders in `Papers.arxiv_2406_08614.Stack`.
## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2406_08614
open MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped ENNReal Topology
/-! ### 1. Vertical Reflection Symmetry of the Stack Model -/
section VerticalReflection
/-- Vertical reflection automorphism `(v, z) ↦ (v, -z)` of `G □ SimpleGraph.hasse ℤ`. -/
def verticalReflectIso {V : Type*} (G : SimpleGraph V) : G □ hasse ℤ ≃g G □ hasse ℤ where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := Prod.ext rfl (neg_neg p.2)
  right_inv p := Prod.ext rfl (neg_neg p.2)
  map_rel_iff' := fun {x y} ↦ by
    simp only [Equiv.coe_fn_mk, boxProd_adj, adj_hasse_int_iff, neg_inj]
    rw [show -x.2 + 1 = -y.2 ↔ y.2 + 1 = x.2 by omega,
      show -y.2 + 1 = -x.2 ↔ x.2 + 1 = y.2 by omega]; tauto
theorem verticalReflectIso_def {V : Type*} (G : SimpleGraph V) :
    (verticalReflectIso G : V × ℤ → V × ℤ) = fun p ↦ (p.1, -p.2) := rfl
@[simp, grind =] theorem verticalReflectIso_apply {V : Type*} (G : SimpleGraph V)
    (v : V) (z : ℤ) : verticalReflectIso G (v, z) = (v, -z) := rfl
@[simp] theorem verticalReflectIso_symm {V : Type*} (G : SimpleGraph V) :
    (verticalReflectIso G).symm = verticalReflectIso G := by
  ext ⟨v, z⟩ <;> rfl
/-- Environment index reflection `Λ ↦ (n ↦ Λ (-n))` on `ℤ → ℕ+`. -/
def stackEnvReflect (Λ : ℤ → ℕ+) : ℤ → ℕ+ := fun n ↦ Λ (-n)
theorem stackEnvReflect_def (Λ : ℤ → ℕ+) : stackEnvReflect Λ = fun n ↦ Λ (-n) := rfl
@[simp, grind =] theorem stackEnvReflect_apply (Λ : ℤ → ℕ+) (n : ℤ) :
    stackEnvReflect Λ n = Λ (-n) := rfl
@[simp] theorem stackEnvReflect_involutive (Λ : ℤ → ℕ+) :
    stackEnvReflect (stackEnvReflect Λ) = Λ := by funext n; simp [stackEnvReflect]
/-- `stackEnvReflect` preserves the i.i.d. environment law `envMeasure μ`. -/
theorem measurePreserving_stackEnvReflect (μ : Measure ℕ+) [IsProbabilityMeasure μ] :
    MeasurePreserving stackEnvReflect (envMeasure μ) (envMeasure μ) := by
  refine ⟨Measurable.of_eval fun n ↦ measurable_pi_apply (-n), ?_⟩
  rw [envMeasure_def, show (stackEnvReflect : (ℤ → ℕ+) → (ℤ → ℕ+)) = fun Λ n ↦ Λ (-n) from rfl]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ μ) neg_injective
/-- Reflecting the environment negates `stackCenter`: `Z_{Λ∘neg}(n) = - Z_Λ(-n)`. -/
@[simp] theorem stackCenter_stackEnvReflect (Λ : ℤ → ℕ+) (n : ℤ) :
    stackCenter (stackEnvReflect Λ) n = -stackCenter Λ (-n) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [stackCenter_neg (stackEnvReflect Λ) (by omega), stackCenter_pos Λ (by omega)]
    simp [stackEnvReflect]; ring
  · simp
  · rw [stackCenter_pos (stackEnvReflect Λ) (by omega), stackCenter_neg Λ (by omega)]
    simp [stackEnvReflect]; ring
@[simp] theorem verticalReflectIso_image_box {V : Type*} (G : SimpleGraph V)
    (x : V) (a : ℤ) (r : ℝ) :
    verticalReflectIso G '' box G x a r = box G x (-a) r := by
  ext ⟨v, z⟩
  simp only [Set.mem_image, mem_box, Prod.exists, verticalReflectIso_apply, Prod.mk.injEq,
    Int.cast_neg]
  constructor
  · rintro ⟨w, m, hw, rfl, rfl⟩
    refine ⟨hw.1, ?_, ?_⟩ <;> push_cast <;> linarith [hw.2.1, hw.2.2]
  · intro hvz
    refine ⟨v, -z, ⟨hvz.1, ?_, ?_⟩, rfl, neg_neg z⟩ <;> push_cast <;> linarith [hvz.2.1, hvz.2.2]
@[simp] theorem verticalReflectIso_image_stackBox {V : Type*} (G : SimpleGraph V) (o : V)
    (Λ : ℤ → ℕ+) (n : ℤ) :
    verticalReflectIso G '' stackBox G o Λ n = stackBox G o (stackEnvReflect Λ) (-n) := by
  rw [stackBox_def, stackBox_def, verticalReflectIso_image_box, stackCenter_stackEnvReflect,
    neg_neg, stackEnvReflect_apply, neg_neg]
@[simp] theorem verticalReflectIso_image_stackRegion {V : Type*} (G : SimpleGraph V) (o : V)
    (Λ : ℤ → ℕ+) :
    verticalReflectIso G '' stackRegion G o Λ = stackRegion G o (stackEnvReflect Λ) := by
  rw [stackRegion_def, stackRegion_def, Set.image_iUnion]
  ext u; simp only [Set.mem_iUnion, verticalReflectIso_image_stackBox]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨-n, by simpa using hn⟩⟩
@[simp] theorem verticalReflectIso_image_stackUpperRegion {V : Type*} (G : SimpleGraph V) (o : V)
    (Λ : ℤ → ℕ+) (k : ℤ) :
    verticalReflectIso G '' stackUpperRegion G o Λ k =
      stackLowerRegion G o (stackEnvReflect Λ) (-k) := by
  ext u; simp only [Set.mem_image, mem_stackUpperRegion, mem_stackLowerRegion]
  constructor
  · rintro ⟨w, ⟨n, hkn, hwn⟩, rfl⟩
    exact ⟨-n, by omega, by rw [← verticalReflectIso_image_stackBox]; exact ⟨w, hwn, rfl⟩⟩
  · rintro ⟨n, hnk, hun⟩
    obtain ⟨w, hw, rfl⟩ := (by simpa [verticalReflectIso_image_stackBox] using hun :
      u ∈ verticalReflectIso G '' stackBox G o Λ (-n))
    exact ⟨w, ⟨-n, by omega, hw⟩, rfl⟩
@[simp] theorem verticalReflectIso_image_stackLowerRegion {V : Type*} (G : SimpleGraph V) (o : V)
    (Λ : ℤ → ℕ+) (k : ℤ) :
    verticalReflectIso G '' stackLowerRegion G o Λ k =
      stackUpperRegion G o (stackEnvReflect Λ) (-k) := by
  have h := verticalReflectIso_image_stackUpperRegion G o (stackEnvReflect Λ) (-k)
  rw [stackEnvReflect_involutive, neg_neg] at h
  have himg := congrArg (fun S ↦ verticalReflectIso G '' S) h.symm
  rwa [← Set.image_comp, show (verticalReflectIso G ∘ verticalReflectIso G) = id from
    funext fun ⟨v, z⟩ ↦ Prod.ext rfl (neg_neg z), Set.image_id] at himg
end VerticalReflection
/-! ### 2. Lemma 3: Good Environment Events `A_k` and Shift Recurrence -/
section StackGoodEvent
/-- Minimum integer cutoff `L = min {l ∈ ℕ | μ(φ(X) ≤ l) > 0}`. -/
noncomputable def stackMinCutoff (μ : Measure ℕ+) (φ : ℝ → ℝ) : ℕ :=
  sInf {l : ℕ | 0 < μ.real {k : ℕ+ | φ (k : ℝ) ≤ (l : ℝ)}}
theorem stackMinCutoff_def (μ : Measure ℕ+) (φ : ℝ → ℝ) :
    stackMinCutoff μ φ = sInf {l : ℕ | 0 < μ.real {k : ℕ+ | φ (k : ℝ) ≤ (l : ℝ)}} := rfl
/-- `stackMinCutoff μ φ` achieves positive probability `μ(φ(X) ≤ L) > 0` for any probability
measure `μ` on `ℕ+`. -/
theorem measureReal_stackMinCutoff_pos (μ : Measure ℕ+) [IsProbabilityMeasure μ] (φ : ℝ → ℝ) :
    0 < μ.real {k : ℕ+ | φ (k : ℝ) ≤ (stackMinCutoff μ φ : ℝ)} := by
  have hne : ({l : ℕ | 0 < μ.real {k : ℕ+ | φ (k : ℝ) ≤ (l : ℝ)}} : Set ℕ).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ l : ℕ, μ {k : ℕ+ | φ (k : ℝ) ≤ (l : ℝ)} = 0 := fun l ↦ by
      have hle : μ.real {k : ℕ+ | φ (k : ℝ) ≤ (l : ℝ)} ≤ 0 := by
        by_contra! hgt; exact Set.notMem_empty l (hemp ▸ hgt)
      exact (measureReal_eq_zero_iff (h := measure_ne_top μ _)).mp
        (le_antisymm hle measureReal_nonneg)
    have huniv : (⋃ l : ℕ, {k : ℕ+ | φ (k : ℝ) ≤ (l : ℝ)}) = Set.univ := by
      ext k; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge (φ (k : ℝ))
    have h1 : μ Set.univ = 0 := by rw [← huniv]; exact measure_iUnion_null hall0
    simp at h1
  exact Nat.sInf_mem hne
/-- Good environment event `A_k`: `l₀ ≤ Λ_k ≤ 2 l₀` and
`Λ_{k ± j} ≤ ψ(j + L)` for all `j ≥ 1`. -/
def stackGoodEvent (ψ : ℝ → ℝ) (L l₀ : ℕ) (k : ℤ) : Set (ℤ → ℕ+) :=
  {Λ | l₀ ≤ (Λ k : ℕ) ∧ (Λ k : ℕ) ≤ 2 * l₀ ∧
    ∀ j : ℕ, 1 ≤ j →
      ((Λ (k + (j : ℤ)) : ℝ) ≤ ψ ((j : ℝ) + (L : ℝ)) ∧
       (Λ (k - (j : ℤ)) : ℝ) ≤ ψ ((j : ℝ) + (L : ℝ)))}
theorem stackGoodEvent_def (ψ : ℝ → ℝ) (L l₀ : ℕ) (k : ℤ) :
    stackGoodEvent ψ L l₀ k =
      {Λ | l₀ ≤ (Λ k : ℕ) ∧ (Λ k : ℕ) ≤ 2 * l₀ ∧
        ∀ j : ℕ, 1 ≤ j →
          ((Λ (k + (j : ℤ)) : ℝ) ≤ ψ ((j : ℝ) + (L : ℝ)) ∧
           (Λ (k - (j : ℤ)) : ℝ) ≤ ψ ((j : ℝ) + (L : ℝ)))} := rfl
@[simp, grind =] theorem mem_stackGoodEvent {ψ : ℝ → ℝ} {L l₀ : ℕ} {k : ℤ} {Λ : ℤ → ℕ+} :
    Λ ∈ stackGoodEvent ψ L l₀ k ↔
      l₀ ≤ (Λ k : ℕ) ∧ (Λ k : ℕ) ≤ 2 * l₀ ∧
      ∀ j : ℕ, 1 ≤ j →
        ((Λ (k + (j : ℤ)) : ℝ) ≤ ψ ((j : ℝ) + (L : ℝ)) ∧
         (Λ (k - (j : ℤ)) : ℝ) ≤ ψ ((j : ℝ) + (L : ℝ))) := Iff.rfl
/-- `stackGoodEvent ψ L l₀ k` is symmetric under `stackEnvReflect`. -/
theorem stackEnvReflect_mem_stackGoodEvent_iff (ψ : ℝ → ℝ) (L l₀ : ℕ) (k : ℤ)
    (Λ : ℤ → ℕ+) :
    stackEnvReflect Λ ∈ stackGoodEvent ψ L l₀ k ↔ Λ ∈ stackGoodEvent ψ L l₀ (-k) := by
  simp only [mem_stackGoodEvent, stackEnvReflect_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [show -(k + (j : ℤ)) = -k - (j : ℤ) by omega,
    show -(k - (j : ℤ)) = -k + (j : ℤ) by omega, and_comm]
private lemma intShift_iterate_mem_stackGoodEvent_iff (ψ : ℝ → ℝ) (L l₀ : ℕ) (k : ℤ) (n : ℕ)
    (Λ : ℤ → ℕ+) :
    (intShift ℕ+)^[n] Λ ∈ stackGoodEvent ψ L l₀ k ↔ Λ ∈ stackGoodEvent ψ L l₀ (k + (n : ℤ)) := by
  simp only [mem_stackGoodEvent, intShift_iterate_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [show k + (j : ℤ) + (n : ℤ) = k + (n : ℤ) + (j : ℤ) by omega,
    show k - (j : ℤ) + (n : ℤ) = k + (n : ℤ) - (j : ℤ) by omega]
theorem measurableSet_stackGoodEvent (ψ : ℝ → ℝ) (L l₀ : ℕ) (k : ℤ) :
    MeasurableSet (stackGoodEvent ψ L l₀ k) := by
  have heq : stackGoodEvent ψ L l₀ k =
      ((fun Λ : ℤ → ℕ+ ↦ Λ k) ⁻¹' {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀}) ∩
      ⋂ (j : ℕ) (_ : 1 ≤ j),
        (((fun Λ : ℤ → ℕ+ ↦ Λ (k + (j : ℤ))) ⁻¹' {m : ℕ+ | (m : ℝ) ≤ ψ ((j : ℝ) + (L : ℝ))}) ∩
         ((fun Λ : ℤ → ℕ+ ↦ Λ (k - (j : ℤ))) ⁻¹' {m : ℕ+ | (m : ℝ) ≤ ψ ((j : ℝ) + (L : ℝ))})) := by
    ext Λ; simp only [stackGoodEvent_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, and_assoc]
  rw [heq]
  exact (MeasurableSet.preimage .of_discrete (measurable_pi_apply k)).inter
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      (MeasurableSet.preimage .of_discrete (measurable_pi_apply _)).inter
        (MeasurableSet.preimage .of_discrete (measurable_pi_apply _)))
private lemma integrable_nonneg_iff_summable_tail_real (μ : Measure ℕ+) [IsProbabilityMeasure μ]
    {f : ℕ+ → ℝ} (hf_nn : ∀ k : ℕ+, 0 ≤ f k) :
    Integrable f μ → Summable (fun n : ℕ ↦ μ.real {k : ℕ+ | (n : ℝ) < f k}) := by
  intro hint
  have h_lint : (∑' n : ℕ, μ {k : ℕ+ | n + 1 ≤ ⌊f k⌋₊}) ≤ ∫⁻ k : ℕ+, ‖f k‖ₑ ∂μ := by
    have hsum_eq : (∑' n : ℕ, μ {k : ℕ+ | n + 1 ≤ ⌊f k⌋₊}) =
        ∫⁻ k : ℕ+, (⌊f k⌋₊ : ℝ≥0∞) ∂μ := by
      rw [lintegral_countable']
      have hsplit : ∀ k : ℕ+, (⌊f k⌋₊ : ℝ≥0∞) * μ {k} =
          ∑' n : ℕ, if n + 1 ≤ ⌊f k⌋₊ then μ {k} else 0 := fun k ↦ by
        have hfin : ∑' n : ℕ, (if n + 1 ≤ ⌊f k⌋₊ then (1 : ℝ≥0∞) else 0) = (⌊f k⌋₊ : ℝ≥0∞) := by
          rw [tsum_eq_sum (s := Finset.range ⌊f k⌋₊) fun n hn ↦ by
            simp [Finset.mem_range.not.mp hn]]
          have h1 : ∑ n ∈ Finset.range ⌊f k⌋₊, (if n + 1 ≤ ⌊f k⌋₊ then (1 : ℝ≥0∞) else 0) =
              ∑ _n ∈ Finset.range ⌊f k⌋₊, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun n hn ↦ by simp [Nat.succ_le_of_lt (Finset.mem_range.mp hn)]
          rw [h1]; simp
        rw [← hfin, ← ENNReal.tsum_mul_right]; exact tsum_congr fun n ↦ by split_ifs <;> simp
      simp_rw [hsplit]; rw [tsum_comm]; refine tsum_congr fun n ↦ ?_
      rw [(lintegral_indicator_one .of_discrete).symm, lintegral_countable']
      exact tsum_congr fun k ↦ by
        by_cases hk : n + 1 ≤ ⌊f k⌋₊
        · simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, hk, ↓reduceIte, one_mul]
        · simp only [Set.indicator, Set.mem_ofPred_eq, hk, ↓reduceIte, zero_mul]
    rw [hsum_eq]
    refine lintegral_mono fun k ↦ ?_
    rw [Real.eNorm_of_nonneg (hf_nn k), ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (hf_nn k))
  have hsum_floor : Summable (fun n : ℕ ↦ μ.real {k : ℕ+ | n + 1 ≤ ⌊f k⌋₊}) :=
    (tsum_measure_ne_top_iff_summable_measureReal
      (fun n : ℕ ↦ {k : ℕ+ | n + 1 ≤ ⌊f k⌋₊})).mp
      (ne_top_of_le_ne_top hint.hasFiniteIntegral.ne h_lint)
  let tail : ℕ → ℝ := fun n ↦ μ.real {k : ℕ+ | (n : ℝ) < f k}
  suffices Summable (fun n : ℕ ↦ tail (n + 1)) from (summable_nat_add_iff (f := tail) 1).mp this
  refine hsum_floor.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono ?_
  intro k hk; change ((n + 1 : ℕ) : ℝ) < f k at hk; by_contra hnot
  change ¬ n + 1 ≤ ⌊f k⌋₊ at hnot
  have hfl : (⌊f k⌋₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  have hlt1 : f k < (⌊f k⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (f k)
  push_cast at hk; linarith
/-- Translation invariance of `envMeasure` on `stackGoodEvent`:
`(envMeasure μ).real (stackGoodEvent ψ L l₀ k)` is independent of `k ∈ ℤ`. -/
theorem envMeasure_real_stackGoodEvent_eq (μ : Measure ℕ+) [IsProbabilityMeasure μ]
    (ψ : ℝ → ℝ) (L l₀ : ℕ) (k : ℤ) :
    (envMeasure μ).real (stackGoodEvent ψ L l₀ k) =
      (envMeasure μ).real (stackGoodEvent ψ L l₀ 0) := by
  let shiftK : (ℤ → ℕ+) → (ℤ → ℕ+) := fun Λ n ↦ Λ (n + k)
  have hmp : MeasurePreserving shiftK (envMeasure μ) (envMeasure μ) :=
    ⟨Measurable.of_eval fun n ↦ measurable_pi_apply (n + k), by
      rw [envMeasure_def]
      exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ μ) (add_left_injective k)⟩
  have hpre : shiftK ⁻¹' stackGoodEvent ψ L l₀ 0 = stackGoodEvent ψ L l₀ k := by
    ext Λ; simp only [Set.mem_preimage, mem_stackGoodEvent, shiftK, zero_add]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
    rw [show (j : ℤ) + k = k + (j : ℤ) by omega, show (0 : ℤ) - (j : ℤ) + k = k - (j : ℤ) by omega]
  rw [← hpre, measureReal_def,
    hmp.measure_preimage (measurableSet_stackGoodEvent ψ L l₀ 0).nullMeasurableSet,
    ← measureReal_def]
/-- **Lemma 3**: suppose `φ ≥ 0` on `ℕ+` has `E[φ(X)] < ∞`, `ψ` satisfies
`φ(m) ≤ y → m ≤ ψ(y)` for all `m : ℕ+` and `y ≥ 0`, `L = stackMinCutoff μ φ`, and `l₀` satisfies
`μ{l₀ ≤ X ≤ 2 l₀} > 0`. Then `(envMeasure μ).real (stackGoodEvent ψ L l₀ k) > 0` for every `k : ℤ`,
and its value is constant in `k`. -/
theorem envMeasure_real_stackGoodEvent_pos (μ : Measure ℕ+) [IsProbabilityMeasure μ]
    {φ ψ : ℝ → ℝ} (hφ_nn : ∀ m : ℕ+, 0 ≤ φ (m : ℝ))
    (hint : Integrable (fun m : ℕ+ ↦ φ (m : ℝ)) μ)
    (hφψ : ∀ (m : ℕ+) {y : ℝ}, 0 ≤ y → φ (m : ℝ) ≤ y → (m : ℝ) ≤ ψ y)
    {l₀ : ℕ} (hl₀ : 0 < μ.real {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀}) (k : ℤ) :
    0 < (envMeasure μ).real (stackGoodEvent ψ (stackMinCutoff μ φ) l₀ k) := by
  rw [envMeasure_real_stackGoodEvent_eq]
  set L := stackMinCutoff μ φ
  have hL_pos : 0 < μ.real {m : ℕ+ | φ (m : ℝ) ≤ (L : ℝ)} := measureReal_stackMinCutoff_pos μ φ
  let q : ℕ → ℝ := fun n ↦ μ.real {m : ℕ+ | ((n + 1 + L : ℕ) : ℝ) < φ (m : ℝ)}
  have hq_sum : Summable q := by
    have htail := integrable_nonneg_iff_summable_tail_real μ hφ_nn hint
    exact (summable_nat_add_iff (f := fun r : ℕ ↦ μ.real {m : ℕ+ | (r : ℝ) < φ (m : ℝ)})
      (L + 1)).mpr htail |>.congr fun n ↦ by congr 2; ext m; push_cast; ring_nf
  have h1_sub_pos : ∀ n : ℕ, 0 < 1 - q n := fun n ↦ by
    have hcompl : 1 - q n = μ.real {m : ℕ+ | φ (m : ℝ) ≤ ((n + 1 + L : ℕ) : ℝ)} := by
      have hm : MeasurableSet {m : ℕ+ | ((n + 1 + L : ℕ) : ℝ) < φ (m : ℝ)} := .of_discrete
      rw [← probReal_compl_eq_one_sub hm]; congr 1; ext m; simp
    rw [hcompl]
    refine hL_pos.trans_le (measureReal_mono fun m (hm : φ (m : ℝ) ≤ (L : ℝ)) ↦ hm.trans ?_)
    exact_mod_cast Nat.le_add_left L (n + 1)
  have hq_nn : ∀ n : ℕ, 0 ≤ q n := fun _ ↦ measureReal_nonneg
  have hnorm_q : Summable (fun n : ℕ ↦ ‖-q n‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hq_nn _)] using hq_sum
  have hmult : Multipliable (fun n : ℕ ↦ 1 - q n) := multipliable_one_sub_of_summable
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (hq_nn _)] using hq_sum)
  have htprod_ne : (∏' n : ℕ, (1 - q n)) ≠ 0 := by
    simpa [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable
      (f := fun n ↦ -q n) (fun n ↦ by linarith [h1_sub_pos n]) hnorm_q
  have htprod_pos : 0 < ∏' n : ℕ, (1 - q n) :=
    lt_of_le_of_ne (tprod_nonneg fun n ↦ (h1_sub_pos n).le) htprod_ne.symm
  let E : ℕ → Set (ℤ → ℕ+) := fun N ↦
    {Λ | l₀ ≤ (Λ 0 : ℕ) ∧ (Λ 0 : ℕ) ≤ 2 * l₀ ∧
      ∀ n ∈ Finset.range N,
        ((Λ ((n + 1 : ℕ) : ℤ) : ℝ) ≤ ψ (((n + 1 : ℕ) : ℝ) + (L : ℝ)) ∧
         (Λ (-((n + 1 : ℕ) : ℤ)) : ℝ) ≤ ψ (((n + 1 : ℕ) : ℝ) + (L : ℝ)))}
  have hE_eq : (⋂ N : ℕ, E N) = stackGoodEvent ψ L l₀ 0 := by
    ext Λ; simp only [Set.mem_iInter, E, mem_stackGoodEvent, zero_add, zero_sub, Finset.mem_range]
    refine ⟨fun h ↦ ⟨(h 0).1, (h 0).2.1, fun j hj ↦ ?_⟩,
      fun ⟨h1, h2, h3⟩ N ↦ ⟨h1, h2, fun n _ ↦ h3 (n + 1) (Nat.succ_pos n)⟩⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (h (n + 1)).2.2 n (Nat.lt_succ_self n)
  have hE_anti : Antitone E := fun _ _ hle _ ⟨h1, h2, h3⟩ ↦
    ⟨h1, h2, fun n hn ↦ h3 n (Finset.mem_range.mpr ((Finset.mem_range.mp hn).trans_le hle))⟩
  have hE_meas : ∀ N : ℕ, MeasurableSet (E N) := fun N ↦ by
    have heq : E N =
        ((fun Λ : ℤ → ℕ+ ↦ Λ 0) ⁻¹' {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀}) ∩
        ⋂ n ∈ Finset.range N,
          (((fun Λ : ℤ → ℕ+ ↦ Λ ((n + 1 : ℕ) : ℤ)) ⁻¹'
              {m : ℕ+ | (m : ℝ) ≤ ψ (((n + 1 : ℕ) : ℝ) + (L : ℝ))}) ∩
           ((fun Λ : ℤ → ℕ+ ↦ Λ (-((n + 1 : ℕ) : ℤ))) ⁻¹'
              {m : ℕ+ | (m : ℝ) ≤ ψ (((n + 1 : ℕ) : ℝ) + (L : ℝ))})) := by
      ext Λ; simp only [E, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
        Finset.mem_range, and_assoc]
    rw [heq]
    exact (MeasurableSet.preimage .of_discrete (measurable_pi_apply 0)).inter
      (Finset.measurableSet_biInter _ fun _ _ ↦
        (MeasurableSet.preimage .of_discrete (measurable_pi_apply _)).inter
          (MeasurableSet.preimage .of_discrete (measurable_pi_apply _)))
  have hE_ge : ∀ N : ℕ,
      μ.real {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀} *
        (∏ n ∈ Finset.range N, (1 - q n)) ^ 2 ≤ (envMeasure μ).real (E N) := fun N ↦ by
    let F : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let C : ℤ → Set ℕ+ := fun z ↦
      if z = 0 then {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀}
      else {m : ℕ+ | (m : ℝ) ≤ ψ ((z.natAbs : ℝ) + (L : ℝ))}
    have hsub : Set.pi (F : Set ℤ) C ⊆ E N := fun Λ hΛ ↦ by
      have hc0 := hΛ 0 (by simp [F]); simp only [C, ↓reduceIte, Set.mem_ofPred_eq] at hc0
      refine ⟨hc0.1, hc0.2, fun n hn ↦ ?_⟩
      have hn' : n < N := Finset.mem_range.mp hn
      have hcp := hΛ ((n + 1 : ℕ) : ℤ) (by simp [F]; omega)
      have hcm := hΛ (-((n + 1 : ℕ) : ℤ)) (by simp [F]; omega)
      simp only [C, show ((n + 1 : ℕ) : ℤ) ≠ 0 by omega, show (-((n + 1 : ℕ) : ℤ)) ≠ 0 by omega,
        ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, Set.mem_ofPred_eq] at hcp hcm
      exact ⟨hcp, hcm⟩
    have hpi_prob : (envMeasure μ).real (Set.pi (F : Set ℤ) C) = ∏ z ∈ F, μ.real (C z) := by
      rw [measureReal_def, envMeasure_def, Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete,
        ENNReal.toReal_prod]; rfl
    let posSet : Finset ℤ := (Finset.range N).image fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ)
    let negSet : Finset ℤ := (Finset.range N).image fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)
    have hsplit_F : F = insert 0 (posSet ∪ negSet) := by
      ext z; simp only [F, posSet, negSet, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Finset.mem_range]
      constructor
      · intro hz; rcases lt_trichotomy z 0 with hlt | rfl | hgt
        · exact Or.inr (Or.inr ⟨(-z - 1).toNat, by omega, by omega⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨(z - 1).toNat, by omega, by omega⟩)
      · rintro (rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> omega
    have hdisj0 : (0 : ℤ) ∉ posSet ∪ negSet := by
      simp only [posSet, negSet, Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or,
        not_exists, not_and]
      exact ⟨fun n _ h ↦ by omega, fun n _ h ↦ by omega⟩
    have hdisj_pm : Disjoint posSet negSet := by
      rw [Finset.disjoint_left]; simp only [posSet, negSet, Finset.mem_image, Finset.mem_range,
        forall_exists_index, and_imp, not_exists, not_and]; omega
    have hprod_eq : ∏ z ∈ F, μ.real (C z) =
        μ.real {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀} *
          (∏ n ∈ Finset.range N,
            μ.real {m : ℕ+ | (m : ℝ) ≤ ψ (((n + 1 : ℕ) : ℝ) + (L : ℝ))}) ^ 2 := by
      rw [hsplit_F, Finset.prod_insert hdisj0, Finset.prod_union hdisj_pm,
        Finset.prod_image (fun _ _ _ _ h ↦ by omega),
        Finset.prod_image (fun _ _ _ _ h ↦ by omega), sq]
      simp only [C, ↓reduceIte]
      have h1 : (∏ x ∈ Finset.range N, μ.real (if ((x + 1 : ℕ) : ℤ) = 0 then
            {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀}
            else {m : ℕ+ | (m : ℝ) ≤ ψ (((((x + 1 : ℕ) : ℤ).natAbs : ℝ) + (L : ℝ)))})) =
          ∏ n ∈ Finset.range N,
            μ.real {m : ℕ+ | (m : ℝ) ≤ ψ (((n + 1 : ℕ) : ℝ) + (L : ℝ))} :=
        Finset.prod_congr rfl fun n _ ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Int.natAbs_natCast]
      have h2 : (∏ x ∈ Finset.range N, μ.real (if (-((x + 1 : ℕ) : ℤ)) = 0 then
            {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀}
            else {m : ℕ+ | (m : ℝ) ≤ ψ ((((-((x + 1 : ℕ) : ℤ)).natAbs : ℝ) + (L : ℝ)))})) =
          ∏ n ∈ Finset.range N,
            μ.real {m : ℕ+ | (m : ℝ) ≤ ψ (((n + 1 : ℕ) : ℝ) + (L : ℝ))} :=
        Finset.prod_congr rfl fun n _ ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Int.natAbs_neg,
            Int.natAbs_natCast]
      rw [h1, h2]
    have hterm_ge : ∀ n : ℕ, 1 - q n ≤
        μ.real {m : ℕ+ | (m : ℝ) ≤ ψ (((n + 1 : ℕ) : ℝ) + (L : ℝ))} := fun n ↦ by
      have hm : MeasurableSet {m : ℕ+ | ((n + 1 + L : ℕ) : ℝ) < φ (m : ℝ)} := .of_discrete
      rw [show 1 - q n = μ.real {m : ℕ+ | φ (m : ℝ) ≤ ((n + 1 + L : ℕ) : ℝ)} by
        rw [← probReal_compl_eq_one_sub hm]; congr 1; ext m; simp]
      refine measureReal_mono fun m hm ↦ hφψ m (by positivity) ?_
      simpa [Nat.cast_add, add_assoc] using hm
    calc μ.real {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀} *
            (∏ n ∈ Finset.range N, (1 - q n)) ^ 2
        ≤ μ.real {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀} *
            (∏ n ∈ Finset.range N,
              μ.real {m : ℕ+ | (m : ℝ) ≤ ψ (((n + 1 : ℕ) : ℝ) + (L : ℝ))}) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (Finset.prod_nonneg fun n _ ↦ (h1_sub_pos n).le)
            (Finset.prod_le_prod₀ (fun n _ ↦ (h1_sub_pos n).le) fun n _ ↦ hterm_ge n) 2)
            measureReal_nonneg
      _ = (envMeasure μ).real (Set.pi (F : Set ℤ) C) := by rw [hpi_prob, hprod_eq]
      _ ≤ (envMeasure μ).real (E N) := measureReal_mono hsub
  have htend_E : Tendsto (fun N : ℕ ↦ (envMeasure μ).real (E N)) atTop
      (nhds ((envMeasure μ).real (stackGoodEvent ψ L l₀ 0))) := by
    rw [← hE_eq]; simp only [measureReal_def]
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
      (tendsto_measure_iInter_atTop (fun N ↦ (hE_meas N).nullMeasurableSet)
        hE_anti ⟨0, measure_ne_top _ _⟩)
  have htend_prod : Tendsto
      (fun N : ℕ ↦ μ.real {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀} *
        (∏ n ∈ Finset.range N, (1 - q n)) ^ 2) atTop
      (nhds (μ.real {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀} *
        (∏' n : ℕ, (1 - q n)) ^ 2)) :=
    ((hmult.hasProd.tendsto_prod_nat).pow 2).const_mul _
  exact lt_of_lt_of_le (mul_pos hl₀ (sq_pos_of_pos htprod_pos))
    (le_of_tendsto_of_tendsto htend_prod htend_E (Eventually.of_forall hE_ge))
/-- By Birkhoff's Pointwise Ergodic Theorem on the two-sided i.i.d. Bernoulli shift
(`ergodic_intShift_infinitePi_const` + `Ergodic.ae_tendsto_birkhoffAverage_indicator_prob`),
whenever `(envMeasure μ).real (stackGoodEvent ψ L l₀ 0) > 0`, almost every environment `Λ` hits
`stackGoodEvent ψ L l₀` infinitely often along both `+ℕ` and `-ℕ`. -/
theorem ae_infinite_stackGoodEvent_both_sides (μ : Measure ℕ+) [IsProbabilityMeasure μ]
    {ψ : ℝ → ℝ} {L l₀ : ℕ}
    (hpos : 0 < (envMeasure μ).real (stackGoodEvent ψ L l₀ 0)) :
    ∀ᵐ Λ ∂(envMeasure μ),
      (∀ M : ℕ, ∃ k ≥ M, Λ ∈ stackGoodEvent ψ L l₀ (k : ℤ)) ∧
      (∀ M : ℕ, ∃ k ≥ M, Λ ∈ stackGoodEvent ψ L l₀ (-(k : ℤ))) := by
  have herg : Ergodic (intShift ℕ+) (envMeasure μ) := by
    rw [envMeasure_def]; exact ergodic_intShift_infinitePi_const μ
  have hm0 : MeasurableSet (stackGoodEvent ψ L l₀ 0) := measurableSet_stackGoodEvent ψ L l₀ 0
  have hae_pos : ∀ᵐ Λ ∂(envMeasure μ), ∀ M : ℕ, ∃ k ≥ M, Λ ∈ stackGoodEvent ψ L l₀ (k : ℤ) := by
    filter_upwards [herg.ae_tendsto_birkhoffAverage_indicator_prob hm0] with Λ htend M
    by_contra! hfin
    have hsum_bdd : ∀ n : ℕ,
        birkhoffSum (intShift ℕ+) ((stackGoodEvent ψ L l₀ 0).indicator (1 : (ℤ → ℕ+) → ℝ)) n Λ ≤
          (M : ℝ) := fun n ↦ by
      rw [birkhoffSum]
      calc ∑ k ∈ Finset.range n,
            (stackGoodEvent ψ L l₀ 0).indicator (1 : (ℤ → ℕ+) → ℝ) ((intShift ℕ+)^[k] Λ)
          ≤ ∑ k ∈ Finset.range (max n M),
              (stackGoodEvent ψ L l₀ 0).indicator (1 : (ℤ → ℕ+) → ℝ) ((intShift ℕ+)^[k] Λ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left n M))
              fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        _ = ∑ k ∈ Finset.range M,
              (stackGoodEvent ψ L l₀ 0).indicator (1 : (ℤ → ℕ+) → ℝ) ((intShift ℕ+)^[k] Λ) := by
            refine (Finset.sum_subset (Finset.range_mono (le_max_right n M))
              fun k _ hkM ↦ ?_).symm
            have hnot : (intShift ℕ+)^[k] Λ ∉ stackGoodEvent ψ L l₀ 0 := by
              rw [intShift_iterate_mem_stackGoodEvent_iff, zero_add]
              exact hfin k (not_lt.mp (Finset.mem_range.not.mp hkM))
            exact Set.indicator_of_notMem hnot _
        _ ≤ ∑ _k ∈ Finset.range M, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
        _ = (M : ℝ) := by simp
    have htend0 : Tendsto
        (fun n : ℕ ↦ birkhoffAverage ℝ (intShift ℕ+)
          ((stackGoodEvent ψ L l₀ 0).indicator (1 : (ℤ → ℕ+) → ℝ)) n Λ) atTop (nhds 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg
        (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        (eventually_gt_atTop 0 |>.mono fun n _ ↦ ?_)
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ ↦ (M : ℝ) / (n : ℝ)) atTop (nhds 0))
      change (n : ℝ)⁻¹ * birkhoffSum (intShift ℕ+) _ n Λ ≤ (M : ℝ) / (n : ℝ)
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hsum_bdd n) (inv_nonneg.mpr (Nat.cast_nonneg n))
    linarith [tendsto_nhds_unique htend htend0]
  have hae_neg : ∀ᵐ Λ ∂(envMeasure μ), ∀ M : ℕ, ∃ k ≥ M, Λ ∈ stackGoodEvent ψ L l₀ (-(k : ℤ)) := by
    filter_upwards [(measurePreserving_stackEnvReflect μ).quasiMeasurePreserving.ae hae_pos]
      with Λ hΛ M
    obtain ⟨k, hkM, hmem⟩ := hΛ M
    exact ⟨k, hkM, (stackEnvReflect_mem_stackGoodEvent_iff ψ L l₀ (k : ℤ) Λ).mp hmem⟩
  filter_upwards [hae_pos, hae_neg] with Λ h1 h2 using ⟨h1, h2⟩
end StackGoodEvent
end Papers.arxiv_2406_08614
