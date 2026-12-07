module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sridharan, Seung Won Wilson Yoo,
   "Online Learning with Unknown Constraints", arXiv:2403.04033 (v1),
   https://arxiv.org/abs/2403.04033. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04033.MainUpperBound
public import Papers.arxiv_2403_04033.RelaxationMappings
public import Papers.arxiv_2403_04033.LinearConstructiveOracle
public import PaperLib.Probability.Decision.OnlineRegret.VovkAzouryWarmuth

import PaperLib.Probability.Martingale.Azuma
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Linear Eluder Complexity, Shifted VAW Oracle, and Polytopic Relaxations

Formalization of the bounded-action linear eluder dimension bridge, shifted Vovk–Azoury–Warmuth
(`VAW`) online regression oracle, Section 6.1 and Appendix D polytopic relaxation bounds
(`lem:ap:scalingpoly` and `lem:ex:multilinearrelaxation`), and the finite-sample polytopic
algorithm bound (`cor:ex:linearalgorithmbound` in `sec_extensions.tex`) for Karthik Sridharan and
Seung Won Wilson Yoo, *"Online Learning with Unknown Constraints"* (`arXiv:2403.04033v1`), under
standard Lean axioms.

## Source correspondence

- `sec_examples.tex`: linear eluder complexity and shifted VAW oracle (`sec_examples.tex:42–55`).
- `sec_extensions.tex`: Section 6.1, Lemma 6.1, Corollary 6.2 (lines 2–17).
- `sec_appendix.tex`: Lemma D.1 (lines 619–645) and proof of Lemma 6.1 (lines 646–676).
-/

public section

namespace Papers.arxiv_2403_04033

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Bounded-Action Linear Eluder Dimension and Width Bridge -/

/-- Unit-ball linear constraint class restricted to `{a : EuclideanSpace ℝ (Fin d) // a ∈ X_act}`
(`sec_examples.tex:49`). -/
def linearActionClassSub {d : ℕ} (X_act : Set (EuclideanSpace ℝ (Fin d))) (b : ℝ) :
    Set ({a : EuclideanSpace ℝ (Fin d) // a ∈ X_act} → ℝ) :=
  {f | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ ∀ a, f a = @inner ℝ _ _ w a.1 - b}

/-- Definitional expansion of `linearActionClassSub`. -/
theorem linearActionClassSub_def {d : ℕ} (X_act : Set (EuclideanSpace ℝ (Fin d))) (b : ℝ) :
    linearActionClassSub X_act b =
      {f | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ ∀ a, f a = @inner ℝ _ _ w a.1 - b} :=
  by rfl

/-- Membership characterization for `linearActionClassSub`. -/
@[simp] theorem mem_linearActionClassSub_iff {d : ℕ} {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {b : ℝ} {f : {a : EuclideanSpace ℝ (Fin d) // a ∈ X_act} → ℝ} :
    f ∈ linearActionClassSub X_act b ↔
      ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ ∀ a, f a = @inner ℝ _ _ w a.1 - b := by rfl

/-- Uniform pointwise bound on `linearActionClassSub X_act b` when `X_act` is bounded by `D_a`. -/
theorem abs_le_of_mem_linearActionClassSub {d : ℕ} {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {b D_a : ℝ} (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    {f : {a : EuclideanSpace ℝ (Fin d) // a ∈ X_act} → ℝ}
    (hf : f ∈ linearActionClassSub X_act b) (a : {a : EuclideanSpace ℝ (Fin d) // a ∈ X_act}) :
    |f a| ≤ D_a + |b| := by
  obtain ⟨w, hw, hfw⟩ := hf; rw [hfw a]
  linarith [abs_sub (@inner ℝ _ _ w a.1) b, (abs_real_inner_le_norm w a.1).trans
    (by simpa using mul_le_mul hw (hX_bdd a.1 a.2) (norm_nonneg a.1) zero_le_one)]

/-- **Logarithmic eluder dimension bound for `linearActionClassSub`** on any `D_a`-bounded action
subset `X_act ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem eluderDim_linearActionClass_sub_le {d : ℕ} (_hd : 1 ≤ d)
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {b D_a ε : ℝ} (hDa : 0 ≤ D_a) (hε : 0 < ε)
    (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a) :
    ProbabilityTheory.eluderDim (linearActionClassSub X_act b) ε ≤
      (⌊(2 * (d : ℝ) / Real.log (3 / 2)) *
        Real.log (5 * (1 + 4 * D_a ^ 2 / ε ^ 2))⌋₊ : ℕ∞) := by
  rcases hDa.eq_or_lt with rfl | hDa_pos
  · refine (ProbabilityTheory.eluderDim_le_iff.mpr fun m _ _ seq hseq ↦ ?_).trans bot_le
    cases m with
    | zero => exact bot_le
    | succ k =>
      obtain ⟨f, hf, f', hf', _, hlt⟩ := (ProbabilityTheory.isEpsIndependent_iff_exists _ _ _ _).mp
        ((ProbabilityTheory.isEpsIndependentSeq_def _ _ _).mp hseq 0)
      obtain ⟨w, _, hfw⟩ := mem_linearActionClassSub_iff.mp hf
      obtain ⟨w', _, hfw'⟩ := mem_linearActionClassSub_iff.mp hf'
      have ha0 : (seq 0).1 = 0 := norm_le_zero_iff.mp (hX_bdd (seq 0).1 (seq 0).2)
      rw [hfw (seq 0), hfw' (seq 0), ha0, inner_zero_right, inner_zero_right, sub_self] at hlt
      linarith [Real.sqrt_nonneg ((List.ofFn (fun j : Fin (0 : Fin (k + 1)).1 ↦
        seq ⟨j.1, lt_trans j.2 (0 : Fin (k + 1)).2⟩)).map (fun v ↦ (f v - f' v) ^ 2)).sum]
  · have hdim := @ProbabilityTheory.eluderDim_linearClass_le d 1 D_a b ε one_pos hDa_pos hε
    simp only [one_pow, mul_one] at hdim
    refine (ProbabilityTheory.eluderDim_le_iff.mpr fun m ε' hε' seq hseq ↦ ?_).trans hdim
    let seq' : Fin m → {a : EuclideanSpace ℝ (Fin d) // ‖a‖ ≤ D_a} :=
      fun i ↦ ⟨(seq i).1, hX_bdd (seq i).1 (seq i).2⟩
    refine ProbabilityTheory.le_eluderDim_of_isEpsIndependentSeq
      (F := ProbabilityTheory.linearActionClass d 1 D_a b) hε' (seq := seq') ?_
    rw [ProbabilityTheory.isEpsIndependentSeq_def] at hseq ⊢; intro i
    obtain ⟨f, hf, f', hf', hdist, hgap⟩ :=
      (ProbabilityTheory.isEpsIndependent_iff_exists _ _ _ _).mp (hseq i)
    obtain ⟨w, hw, hfw⟩ := mem_linearActionClassSub_iff.mp hf
    obtain ⟨w', hw', hfw'⟩ := mem_linearActionClassSub_iff.mp hf'
    exact (ProbabilityTheory.isEpsIndependent_iff_exists _ _ _ _).mpr
      ⟨fun a ↦ @inner ℝ _ _ w a.1 - b,
       ProbabilityTheory.mem_linearActionClass_iff.mpr ⟨w, hw, fun _ ↦ rfl⟩,
       fun a ↦ @inner ℝ _ _ w' a.1 - b,
       ProbabilityTheory.mem_linearActionClass_iff.mpr ⟨w', hw', fun _ ↦ rfl⟩,
       by simpa [List.map_ofFn, Function.comp_def, hfw, hfw', seq'] using hdist,
       by simpa [hfw, hfw', seq'] using hgap⟩

private lemma classWidth_eq_of_bij {α β : Type*} {G : Set (α → ℝ)} {H : Set (β → ℝ)}
    {u : α} {v : β} (hGH : ∀ f ∈ G, ∃ g ∈ H, g v = f u) (hHG : ∀ g ∈ H, ∃ f ∈ G, f u = g v) :
    ProbabilityTheory.classWidth G u = ProbabilityTheory.classWidth H v := by
  rw [ProbabilityTheory.classWidth_def, ProbabilityTheory.classWidth_def]; congr 1; ext r
  exact ⟨fun ⟨f, hf, f', hf', hr⟩ ↦ let ⟨g, hg, h1⟩ := hGH f hf; let ⟨g', hg', h2⟩ := hGH f' hf'
      ⟨g, hg, g', hg', by rw [h1, h2, hr]⟩,
    fun ⟨g, hg, g', hg', hr⟩ ↦ let ⟨f, hf, h1⟩ := hHG g hg; let ⟨f', hf', h2⟩ := hHG g' hg'
      ⟨f, hf, f', hf', by rw [h1, h2, hr]⟩⟩

private lemma sum_classWidth_linear_eq_sub {d T : ℕ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {b regOR : ℝ}
    {a : ℕ → EuclideanSpace ℝ (Fin d)} {zHat : ℕ → ℝ} (ha : ∀ t < T, a t ∈ X_act)
    (a_sub : ℕ → {x : EuclideanSpace ℝ (Fin d) // x ∈ X_act})
    (ha_sub : ∀ (t : ℕ) (ht : t < T), a_sub t = ⟨a t, ha t ht⟩) :
    ∑ t ∈ Finset.range T, ProbabilityTheory.classWidth
        (versionSpace (unitLinearConstraintClass d b) a (fun _ ↦ ()) zHat regOR t) (a t, ()) =
      ∑ t ∈ Finset.range T, ProbabilityTheory.classWidth
        (ProbabilityTheory.sqConfidenceSet (linearActionClassSub X_act b) a_sub zHat regOR t)
        (a_sub t) := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_; have ht' := Finset.mem_range.mp ht
  refine classWidth_eq_of_bij (fun f hf ↦ ?_) (fun g hg ↦ ?_)
  · obtain ⟨hf0, hsum⟩ := mem_versionSpace_iff.mp hf
    obtain ⟨w, hw, hfw⟩ := mem_unitLinearConstraintClass_iff.mp hf0
    exact ⟨fun x ↦ @inner ℝ _ _ w x.1 - b, ProbabilityTheory.mem_sqConfidenceSet_iff.mpr
      ⟨mem_linearActionClassSub_iff.mpr ⟨w, hw, fun _ ↦ rfl⟩,
       (le_of_eq (Finset.sum_congr rfl fun s hs ↦ by
         rw [ha_sub s ((Finset.mem_range.mp hs).trans ht'), hfw (a s, ())])).trans hsum⟩,
      by rw [ha_sub t ht', hfw (a t, ())]⟩
  · obtain ⟨hg0, hsum⟩ := ProbabilityTheory.mem_sqConfidenceSet_iff.mp hg
    obtain ⟨w, hw, hgw⟩ := mem_linearActionClassSub_iff.mp hg0
    exact ⟨fun p ↦ @inner ℝ _ _ w p.1 - b, mem_versionSpace_iff.mpr
      ⟨mem_unitLinearConstraintClass_iff.mpr ⟨w, hw, fun _ ↦ rfl⟩,
       (le_of_eq (Finset.sum_congr rfl fun s hs ↦ by
         rw [hgw (a_sub s), ha_sub s ((Finset.mem_range.mp hs).trans ht')])).trans hsum⟩,
      by rw [hgw (a_sub t), ha_sub t ht']⟩

/-- **Cumulative version-space width bound on bounded action sets (unconditional regime)**. -/
theorem sum_versionSpace_width_linear_le_bounded {d : ℕ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {b D_a regOR : ℝ} {T : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin d)} {zHat : ℕ → ℝ}
    (hB : 0 < D_a + |b|) (hX_bdd : ∀ x ∈ X_act, ‖x‖ ≤ D_a)
    (hreg : 0 ≤ regOR) (ha : ∀ t < T, a t ∈ X_act) :
    ∑ t ∈ Finset.range T, ProbabilityTheory.classWidth
        (versionSpace (unitLinearConstraintClass d b) a (fun _ ↦ ()) zHat regOR t) (a t, ()) ≤
      eluderComplexityBoundBounded (linearActionClassSub X_act b) (D_a + |b|) regOR T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [eluderComplexityBoundBounded_nonneg _ hB.le hreg 0]
  · let a_sub : ℕ → {x : EuclideanSpace ℝ (Fin d) // x ∈ X_act} :=
      fun t ↦ if ht : t < T then ⟨a t, ha t ht⟩ else ⟨a 0, ha 0 hT⟩
    rw [sum_classWidth_linear_eq_sub ha a_sub fun t ht ↦ by simp [a_sub, ht]]
    exact sum_classWidth_le_eluderComplexityBoundBounded hB
      (fun f hf x ↦ abs_le_of_mem_linearActionClassSub hX_bdd hf x) hreg T

/-- **Cumulative version-space width bound on bounded action sets
(`(D_a + |b|) ^ 2 / 2 ≤ regOR`)**. -/
theorem sum_versionSpace_width_linear_le {d : ℕ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {b D_a regOR : ℝ} {T : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin d)} {zHat : ℕ → ℝ}
    (hB : 0 < D_a + |b|) (hX_bdd : ∀ x ∈ X_act, ‖x‖ ≤ D_a)
    (hreg : (D_a + |b|) ^ 2 / 2 ≤ regOR) (ha : ∀ t < T, a t ∈ X_act) :
    ∑ t ∈ Finset.range T, ProbabilityTheory.classWidth
        (versionSpace (unitLinearConstraintClass d b) a (fun _ ↦ ()) zHat regOR t) (a t, ()) ≤
      eluderComplexityBound (linearActionClassSub X_act b) regOR T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [eluderComplexityBound_nonneg _ (by nlinarith) 0]
  · let a_sub : ℕ → {x : EuclideanSpace ℝ (Fin d) // x ∈ X_act} :=
      fun t ↦ if ht : t < T then ⟨a t, ha t ht⟩ else ⟨a 0, ha 0 hT⟩
    rw [sum_classWidth_linear_eq_sub ha a_sub fun t ht ↦ by simp [a_sub, ht]]
    exact sum_classWidth_le_eluderComplexityBound hB
      (fun f hf x ↦ abs_le_of_mem_linearActionClassSub hX_bdd hf x) hreg T

/-- Evaluating `eluderComplexityBoundBounded` for `linearActionClassSub` at `α = 1 / √T`. -/
theorem eluderComplexityBoundBounded_linear_le_sqrtT {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {b D_a regOR : ℝ}
    (hb : 0 < b) (hDa : 0 ≤ D_a) (hreg : 0 ≤ regOR) (hX_bdd : ∀ a' ∈ X_act, ‖a'‖ ≤ D_a) :
    eluderComplexityBoundBounded (linearActionClassSub X_act b) (D_a + b) regOR T ≤
      Real.sqrt T + (20 * regOR * Real.sqrt T + 4 * (D_a + b)) *
        (⌊(2 * (d : ℝ) / Real.log (3 / 2)) *
          Real.log (5 * (1 + 4 * D_a ^ 2 * (T : ℝ)))⌋₊ : ℝ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hBf_pos : 0 < D_a + b := by positivity
  have hα_pos : 0 < 1 / Real.sqrt T := by positivity
  have h1 := eluderDim_linearActionClass_sub_le (b := b) hd hDa hα_pos hX_bdd
  rw [one_div, inv_pow, div_inv_eq_mul, Real.sq_sqrt hT_pos.le] at h1
  have hfin : ProbabilityTheory.eluderDim (linearActionClassSub X_act b) (1 / Real.sqrt T) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (by simpa only [one_div] using h1)
  have hEdim : ((ProbabilityTheory.eluderDim (linearActionClassSub X_act b)
      (1 / Real.sqrt T)).toNat : ℝ) ≤ (⌊(2 * (d : ℝ) / Real.log (3 / 2)) *
        Real.log (5 * (1 + 4 * D_a ^ 2 * (T : ℝ)))⌋₊ : ℝ) :=
    Nat.cast_le.mpr (by simpa only [one_div] using ENat.toNat_le_of_le_natCast h1)
  have hw := eluderComplexityBoundBounded_le_term (F₀ := linearActionClassSub X_act b)
    hBf_pos.le hreg hα_pos hfin (T := T)
  rw [eluderComplexityTermBounded_def,
    show (1 / Real.sqrt T) * (T : ℝ) = Real.sqrt T by
      rw [one_div, inv_mul_eq_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hT_pos),
        Real.mul_self_sqrt hT_pos.le],
    show 20 * regOR / (1 / Real.sqrt T) = 20 * regOR * Real.sqrt T by
      rw [one_div, div_inv_eq_mul]] at hw
  linarith [mul_le_mul_of_nonneg_left hEdim
    (show 0 ≤ 20 * regOR * Real.sqrt T + 4 * (D_a + b) by positivity)]

private lemma log_two_add_div_ge {m T d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hT : 1 ≤ T) (hd : 1 ≤ d)
    (hδ : 0 < δ) : (1 / 2 : ℝ) ≤ Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ)) := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have : Real.log (1 / 2) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
    linarith
  exact h2.trans (Real.log_le_log two_pos
    (by linarith [show 0 < (m : ℝ) * T / ((d : ℝ) * δ) by positivity]))

/-- Optimizing `eluderComplexityBoundBounded` for `linearActionClassSub` at
`α = √((20 * regOR + 4 * (D_a + b) + 1) * d * L / T)` yields linear scaling in `d * √T * L`. -/
theorem eluderComplexityBoundBounded_linear_le_optimal {d m T : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hT : 1 ≤ T) {X_act : Set (EuclideanSpace ℝ (Fin d))} {b D_a regOR δ : ℝ}
    (hb : 0 < b) (hDa : 0 ≤ D_a) (hreg : 0 ≤ regOR) (hδ : δ ∈ Set.Ioo 0 1)
    (hX_bdd : ∀ a' ∈ X_act, ‖a'‖ ≤ D_a) :
    let L := Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ))
    let U := (20 * regOR + 4 * (D_a + b) + 1) * (d : ℝ) * L
    let C_E := (2 / Real.log (3 / 2)) * (2 * Real.log (5 * max 5 (8 * D_a ^ 2)) + 1)
    eluderComplexityBoundBounded (linearActionClassSub X_act b) (D_a + b) regOR T ≤
      (1 + C_E) * Real.sqrt (U * (T : ℝ)) + 4 * (D_a + b) * C_E * (d : ℝ) * L := by
  dsimp only
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have h1m : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hδ0 := hδ.1; have hBf_pos : 0 < D_a + b := by positivity
  have hc32 : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set Q : ℝ := (m : ℝ) * T / ((d : ℝ) * δ); have hQ_pos : 0 < Q := by positivity
  set L : ℝ := Real.log (2 + Q); have hL_ge := log_two_add_div_ge hm hT hd hδ0
  have hL_pos : 0 < L := by linarith
  set R : ℝ := 20 * regOR + 4 * (D_a + b) + 1; have hR_ge : 1 ≤ R := by dsimp [R]; linarith
  set U : ℝ := R * (d : ℝ) * L
  have hU_ge : (d : ℝ) / 2 ≤ U := by
    have : (1 / 2 : ℝ) ≤ R * L := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hd_pos.le]
  have hU_pos : 0 < U := by linarith
  set α : ℝ := Real.sqrt (U / (T : ℝ)); have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hinv_α : 1 / α ^ 2 ≤ 2 * Q := by
    rw [one_div, Real.sq_sqrt (by positivity), inv_div]
    have h1 := div_le_div_of_nonneg_left hT_pos.le (by positivity : (0 : ℝ) < d / 2) hU_ge
    have h3 : (T : ℝ) / (d : ℝ) ≤ Q := by
      dsimp [Q]; rw [div_le_div_iff₀ hd_pos (mul_pos hd_pos hδ0)]
      have hTδ : (T : ℝ) * ((d : ℝ) * δ) ≤ (T : ℝ) * ((d : ℝ) * 1) := by gcongr; exact hδ.2.le
      nlinarith [mul_le_mul_of_nonneg_right h1m (by positivity : 0 ≤ (T : ℝ) * d)]
    linarith [show (T : ℝ) / ((d : ℝ) / 2) = 2 * ((T : ℝ) / (d : ℝ)) by ring]
  set M_a : ℝ := max 5 (8 * D_a ^ 2)
  have hM5 : 5 ≤ M_a := le_max_left _ _; have hM8 : 8 * D_a ^ 2 ≤ M_a := le_max_right _ _
  have hlog_arg : 5 * (1 + 4 * D_a ^ 2 / α ^ 2) ≤ (5 * M_a) * (2 + Q) := by
    have : 4 * D_a ^ 2 / α ^ 2 ≤ 8 * D_a ^ 2 * Q := by
      rw [div_eq_mul_one_div]; linarith [mul_le_mul_of_nonneg_left hinv_α (sq_nonneg (2 * D_a))]
    nlinarith [mul_le_mul_of_nonneg_right hM8 hQ_pos.le]
  have hlog_le : Real.log (5 * (1 + 4 * D_a ^ 2 / α ^ 2)) ≤ (2 * Real.log (5 * M_a) + 1) * L := by
    have h1 := (Real.log_le_log (by positivity) hlog_arg).trans_eq
      (Real.log_mul (by positivity) (by positivity))
    have hM_nn : 0 ≤ Real.log (5 * M_a) := Real.log_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 2 * L) hM_nn]
  have hdim_raw := eluderDim_linearActionClass_sub_le (b := b) hd hDa hα_pos hX_bdd
  have hfin : ProbabilityTheory.eluderDim (linearActionClassSub X_act b) α ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdim_raw
  set C_E : ℝ := (2 / Real.log (3 / 2)) * (2 * Real.log (5 * M_a) + 1)
  have hCE_pos : 0 < C_E := by
    have : 0 ≤ Real.log (5 * M_a) := Real.log_nonneg (by linarith); dsimp [C_E]; positivity
  have hlog_nn : 0 ≤ Real.log (5 * (1 + 4 * D_a ^ 2 / α ^ 2)) :=
    Real.log_nonneg (by linarith [show 0 ≤ 4 * D_a ^ 2 / α ^ 2 by positivity])
  have hEdim : ((ProbabilityTheory.eluderDim (linearActionClassSub X_act b) α).toNat : ℝ) ≤
      C_E * (d : ℝ) * L :=
    (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast hdim_raw)).trans ((Nat.floor_le
      (by positivity)).trans ((mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq
        (by dsimp [C_E]; ring)))
  have hαT : α * (T : ℝ) = Real.sqrt (U * (T : ℝ)) := by
    rw [← Real.sqrt_sq (mul_nonneg hα_pos.le hT_pos.le), mul_pow]
    dsimp [α]; rw [Real.sq_sqrt (by positivity)]; congr 1; field_simp [hT_pos.ne']
  have hU_div_α : U / α = Real.sqrt (U * (T : ℝ)) := by
    rw [← Real.sqrt_sq (div_nonneg hU_pos.le hα_pos.le), div_pow]
    dsimp [α]; rw [Real.sq_sqrt (by positivity)]; congr 1; field_simp [hT_pos.ne']
  have h20_le : (20 * regOR / α) *
      ((ProbabilityTheory.eluderDim (linearActionClassSub X_act b) α).toNat : ℝ) ≤
      C_E * Real.sqrt (U * (T : ℝ)) := by
    have h1 : 20 * regOR / α ≤ (U / ((d : ℝ) * L)) / α := div_le_div_of_nonneg_right (by
      rw [show U / ((d : ℝ) * L) = R by dsimp [U]; field_simp [hd_pos.ne', hL_pos.ne']]
      dsimp [R]; linarith) hα_pos.le
    exact (mul_le_mul h1 hEdim (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← hU_div_α]; field_simp [hd_pos.ne', hL_pos.ne', hα_pos.ne'])
  have hw := eluderComplexityBoundBounded_le_term (F₀ := linearActionClassSub X_act b)
    hBf_pos.le hreg hα_pos hfin (T := T)
  rw [eluderComplexityTermBounded_def, add_mul, hαT] at hw
  have h4 := (mul_le_mul_of_nonneg_left hEdim (show 0 ≤ 4 * (D_a + b) by positivity)).trans_eq
    (by ring : 4 * (D_a + b) * (C_E * (d : ℝ) * L) = 4 * (D_a + b) * C_E * (d : ℝ) * L)
  linarith

/-! ### Private Topological, Probability, and Width Helpers -/

/-- Closedness of `pessimisticSet X_act G ()` for closed `X_act` and
`G ⊆ unitLinearConstraintClass d b`. -/
theorem isClosed_pessimisticSet_linear {d : ℕ} {b : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {G : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    (hX : IsClosed X_act) (hG : G ⊆ unitLinearConstraintClass d b) :
    IsClosed (pessimisticSet X_act G ()) := by
  rw [show pessimisticSet X_act G () = X_act ∩ ⋂ f ∈ G, (fun a ↦ f (a, ())) ⁻¹' Set.Iic 0 by
    ext a; simp [mem_pessimisticSet_iff]]
  refine hX.inter (isClosed_biInter fun f hf ↦ ?_)
  obtain ⟨w, _, hfw⟩ := mem_unitLinearConstraintClass_iff.mp (hG hf)
  rw [show (fun a : EuclideanSpace ℝ (Fin d) ↦ f (a, ())) = fun a ↦ @inner ℝ _ _ w a - b from
    funext fun a ↦ hfw (a, ())]
  exact isClosed_Iic.preimage ((continuous_const.inner continuous_id).sub continuous_const)

/-- Compactness of `optimisticSet X_act G ()` for closed bounded `X_act` and
`G ⊆ unitLinearConstraintClass d b`. -/
theorem isCompact_optimisticSet_linear {d : ℕ} {b D_a : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {G : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    (hX_closed : IsClosed X_act) (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hG : G ⊆ unitLinearConstraintClass d b) : IsCompact (optimisticSet X_act G ()) := by
  have hclosed : IsClosed (optimisticSet X_act G ()) := by
    by_cases hGne : G.Nonempty
    · let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun a ↦ sInf ((fun f ↦ f (a, ())) '' G)
      have hBdd : ∀ a, BddBelow ((fun f ↦ f (a, ())) '' G) := fun a ↦ ⟨-(‖a‖ + |b|), by
        rintro _ ⟨f, hf, rfl⟩
        obtain ⟨w, hw, hfw⟩ := mem_unitLinearConstraintClass_iff.mp (hG hf)
        change -(‖a‖ + |b|) ≤ f (a, ()); rw [hfw (a, ())]
        have h1 := (abs_real_inner_le_norm w a).trans
          (by simpa using mul_le_mul hw le_rfl (norm_nonneg a) zero_le_one)
        exact (abs_le.mp ((abs_sub (@inner ℝ _ _ w a) b).trans (add_le_add h1 le_rfl))).1⟩
      have hhalf : ∀ a a', φ a - φ a' ≤ ‖a - a'‖ := fun a a' ↦ by
        have hgoal : φ a - ‖a - a'‖ ≤ φ a' := by
          refine le_csInf (hGne.image _) ?_; rintro _ ⟨f, hf, rfl⟩
          obtain ⟨w, hw, hfw⟩ := mem_unitLinearConstraintClass_iff.mp (hG hf)
          have h1 : f (a, ()) - ‖a - a'‖ ≤ f (a', ()) := by
            rw [hfw (a, ()), hfw (a', ())]
            have := (real_inner_le_norm w (a - a')).trans
              (by simpa using mul_le_mul hw le_rfl (norm_nonneg _) zero_le_one)
            rw [inner_sub_right] at this; linarith
          exact (sub_le_sub_right (csInf_le (hBdd a) ⟨f, hf, rfl⟩) _).trans h1
        linarith
      have hlip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun a a' ↦ by
        rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
        exact abs_sub_le_iff.mpr ⟨hhalf a a', by simpa [norm_sub_rev] using hhalf a' a⟩
      rw [show optimisticSet X_act G () = X_act ∩ φ ⁻¹' Set.Iic 0 by
        ext a; simp [mem_optimisticSet_iff, hGne, φ]]
      exact hX_closed.inter (isClosed_Iic.preimage hlip.continuous)
    · rw [show optimisticSet X_act G () = X_act by
        ext a; simp [mem_optimisticSet_iff, Set.not_nonempty_iff_eq_empty.mp hGne]]
      exact hX_closed
  exact (isCompact_closedBall 0 D_a).of_isClosed_subset hclosed fun a ha ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hX_bdd a (optimisticSet_subset X_act G () ha)

/-- `0 ∈ optimisticSet X_act G ()` when `0 ≤ b`, `0 ∈ X_act`, and
`G ⊆ unitLinearConstraintClass d b`. -/
theorem zero_mem_optimisticSet_linear {d : ℕ} {b : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {G : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    (hb : 0 ≤ b) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act)
    (hG : G ⊆ unitLinearConstraintClass d b) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ optimisticSet X_act G () := by
  rw [mem_optimisticSet_iff]; refine ⟨h0, fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨w, _, hfw⟩ := mem_unitLinearConstraintClass_iff.mp (hG hf)
  have hle : sInf ((fun g ↦ g (0, ())) '' G) ≤ f (0, ()) := csInf_le ⟨-b, by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨w', _, hgw⟩ := mem_unitLinearConstraintClass_iff.mp (hG hg)
    change -b ≤ g (0, ()); rw [hgw (0, ()), inner_zero_right]; linarith⟩ ⟨f, hf, rfl⟩
  rw [hfw (0, ()), inner_zero_right] at hle; linarith

/-- `0 ∈ pessimisticSet X_act G ()` when `0 ≤ b`, `0 ∈ X_act`, and
`G ⊆ unitLinearConstraintClass d b`. -/
theorem zero_mem_pessimisticSet_linear {d : ℕ} {b : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {G : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    (hb : 0 ≤ b) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act)
    (hG : G ⊆ unitLinearConstraintClass d b) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ pessimisticSet X_act G () :=
  mem_pessimisticSet_iff.mpr ⟨h0, fun f hf ↦ by
    obtain ⟨w, _, hfw⟩ := mem_unitLinearConstraintClass_iff.mp (hG hf)
    rw [hfw (0, ()), inner_zero_right]; linarith⟩

/-- Finite-intersection probability lower bound via union bound. -/
theorem measureReal_inter_fintype_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m) {E : Fin m → Set Ω} {δ : ℝ}
    (hmeas : ∀ i, MeasurableSet (E i)) (hprob : ∀ i, 1 - δ / (m : ℝ) ≤ P.real (E i)) :
    1 - δ ≤ P.real (⋂ i : Fin m, E i) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hunion : P.real (⋃ i : Fin m, (E i)ᶜ) ≤ δ :=
    (measureReal_iUnion_fintype_le fun i ↦ (E i)ᶜ).trans (by
      calc ∑ i : Fin m, P.real (E i)ᶜ ≤ ∑ _i : Fin m, δ / (m : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by
              linarith [probReal_compl_eq_one_sub (μ := P) (hmeas i), hprob i]
        _ = δ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hm_pos.ne'])
  have hc := probReal_compl_eq_one_sub (μ := P) (MeasurableSet.iInter hmeas)
  rw [Set.compl_iInter E] at hc; linarith

/-- Triple-intersection probability lower bound. -/
theorem measureReal_inter₃_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ E₃ : Set Ω} {δ₁ δ₂ δ₃ : ℝ} (hE₁ : MeasurableSet E₁)
    (hE₃ : MeasurableSet E₃) (h₁ : 1 - δ₁ ≤ P.real E₁) (h₂ : 1 - δ₂ ≤ P.real E₂)
    (h₃ : 1 - δ₃ ≤ P.real E₃) : 1 - δ₁ - δ₂ - δ₃ ≤ P.real (E₁ ∩ E₂ ∩ E₃) := by
  have hc := probReal_compl_eq_one_sub (μ := P) (hE₁.inter hE₃)
  have h13 : 1 - (δ₁ + δ₃) ≤ P.real (E₁ ∩ E₃) := by
    have hle := measureReal_union_le (μ := P) E₁ᶜ E₃ᶜ; rw [← Set.compl_inter E₁ E₃] at hle
    linarith [probReal_compl_eq_one_sub (μ := P) hE₁, probReal_compl_eq_one_sub (μ := P) hE₃]
  have hs : P.real (E₂ ∩ (E₁ ∩ E₃)) + P.real (E₂ \ (E₁ ∩ E₃)) = P.real E₂ :=
    measureReal_inter_add_sdiff (hE₁.inter hE₃)
  have hd : P.real (E₂ \ (E₁ ∩ E₃)) ≤ P.real (E₁ ∩ E₃)ᶜ := measureReal_mono fun _ h ↦ h.2
  rw [show E₂ ∩ (E₁ ∩ E₃) = E₁ ∩ E₂ ∩ E₃ by ext ω; simp only [Set.mem_inter_iff]; tauto] at hs
  linarith

/-- Azuma–Hoeffding concentration for sums of bounded differences around conditional
expectations. -/
theorem azuma_sum_sub_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Z M : ℕ → Ω → ℝ} {T : ℕ} {a_lo b_hi δ : ℝ} (hab : a_lo ≤ b_hi) (hδ : δ ∈ Set.Ioo 0 1)
    (hZ_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (Z t))
    (hZ_bdd : ∀ t < T, ∀ᵐ ω ∂P, Z t ω ∈ Set.Icc a_lo b_hi)
    (hcond : ∀ t < T, P[Z t | ℱ t] =ᵐ[P] M t) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧
      ∀ ω ∈ E, ∑ t ∈ Finset.range T, (Z t ω - M t ω) ≤
        (b_hi - a_lo) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) := by
  let D : ℕ → Ω → ℝ := fun t ω ↦ if t < T then Z t ω - P[Z t | ℱ t] ω else 0
  let X : ℕ → Ω → ℝ := fun n ω ↦ ∑ t ∈ Finset.range n, D t ω
  have hZ_int : ∀ t < T, Integrable (Z t) P := fun t ht ↦
    Integrable.of_bound ((hZ_meas t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable
      (max |a_lo| |b_hi|) ((hZ_bdd t ht).mono fun _ hω ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr
          ⟨by linarith [neg_abs_le a_lo, le_max_left |a_lo| |b_hi|, hω.1],
           by linarith [le_abs_self b_hi, le_max_right |a_lo| |b_hi|, hω.2]⟩)
  have hD_bdd : ∀ t < T, ∀ᵐ ω ∂P, |D t ω| ≤ b_hi - a_lo := fun t ht ↦ by
    have hlo : (fun _ : Ω ↦ a_lo) ≤ᵐ[P] P[Z t | ℱ t] := by
      simpa [condExp_const (ℱ.le t)] using condExp_mono (m := ℱ t) (integrable_const a_lo)
        (hZ_int t ht) ((hZ_bdd t ht).mono fun _ hω ↦ hω.1)
    have hhi : P[Z t | ℱ t] ≤ᵐ[P] fun _ : Ω ↦ b_hi := by
      simpa [condExp_const (ℱ.le t)] using condExp_mono (m := ℱ t) (hZ_int t ht)
        (integrable_const b_hi) ((hZ_bdd t ht).mono fun _ hω ↦ hω.2)
    filter_upwards [hZ_bdd t ht, hlo, hhi] with ω h1 _ _
    simp only [D, ht, ↓reduceIte]; exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hSup : Supermartingale X ℱ P := by
    have h0 := supermartingale_sum_sub_mul_of_condExp_le (ℱ := ℱ) (I := D) (p := 0)
      (fun t ↦ by
        by_cases ht : t < T
        · have : D t = fun ω ↦ Z t ω - P[Z t | ℱ t] ω := funext fun _ ↦ by simp [D, ht]
          rw [this]
          exact (hZ_meas t ht).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ t)))
        · have : D t = 0 := funext fun _ ↦ by simp [D, ht]
          rw [this]; exact stronglyMeasurable_const)
      (fun t ↦ by
        by_cases ht : t < T
        · have : D t = fun ω ↦ Z t ω - P[Z t | ℱ t] ω := funext fun _ ↦ by simp [D, ht]
          rw [this]; exact (hZ_int t ht).sub integrable_condExp
        · have : D t = 0 := funext fun _ ↦ by simp [D, ht]
          rw [this]; exact integrable_zero _ _ _)
      (fun t ↦ by
        by_cases ht : t < T
        · have : D t = fun ω ↦ Z t ω - P[Z t | ℱ t] ω := funext fun _ ↦ by simp [D, ht]
          rw [this]
          filter_upwards [condExp_sub (hZ_int t ht) integrable_condExp (ℱ t),
            condExp_condExp_of_le (le_rfl : ℱ t ≤ ℱ t) (ℱ.le t) (f := Z t)] with ω h1 h2
          exact le_of_eq (h1.trans ((Pi.sub_apply _ _ ω).trans (by rw [h2, sub_self])))
        · have : D t = 0 := funext fun _ ↦ by simp [D, ht]
          rw [this, condExp_zero]; exact Filter.Eventually.of_forall fun _ ↦ le_rfl)
    simpa only [X, mul_zero, sub_zero] using h0
  set p : ℝ := b_hi - a_lo; have hp : 0 ≤ p := sub_nonneg.mpr hab
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · exact ⟨Set.univ, MeasurableSet.univ, by rw [probReal_univ]; linarith [hδ.1], fun _ _ ↦ by simp⟩
  · have hae_cond : ∀ᵐ ω ∂P, ∀ t < T, P[Z t | ℱ t] ω = M t ω :=
      ((ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr
        (fun t ht ↦ hcond t (Finset.mem_range.mp ht))).mono fun ω hω t ht ↦
        hω t (Finset.mem_range.mpr ht)
    rcases eq_or_lt_of_le hp with hp0 | _
    · have hae_zero : ∀ᵐ ω ∂P, ∀ t < T, Z t ω - M t ω = 0 := by
        have hb0 : ∀ᵐ ω ∂P, ∀ t < T, |D t ω| ≤ 0 :=
          ((ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr
            (fun t ht ↦ hD_bdd t (Finset.mem_range.mp ht))).mono fun ω hω t ht ↦ by
            simpa [hp0] using hω t (Finset.mem_range.mpr ht)
        filter_upwards [hb0, hae_cond] with ω h1 h2 t ht
        exact abs_nonpos_iff.mp (by simpa [D, ht, h2 t ht] using h1 t ht)
      obtain ⟨N₀, hsubN₀, hmeasN₀, hnullN₀⟩ :=
        exists_measurable_superset_of_null (ae_iff.mp hae_zero)
      refine ⟨N₀ᶜ, hmeasN₀.compl, ?_, fun ω hω ↦ ?_⟩
      · rw [probReal_compl_eq_one_sub hmeasN₀, measureReal_def, hnullN₀, ENNReal.toReal_zero]
        linarith [hδ.1]
      · rw [← hp0, zero_mul]
        exact le_of_eq (Finset.sum_eq_zero fun t ht ↦ by
          by_contra hnot; exact hω (hsubN₀ fun hall ↦ hnot (hall t (Finset.mem_range.mp ht))))
    · set ε : ℝ := p * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))
      have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)
      have htail : P.real {ω | ε ≤ X T ω - X 0 ω} ≤ δ := by
        refine (hSup.measureReal_sub_ge_le_exp_const hp T (fun k hk ↦ (hD_bdd k hk).mono fun _ hω ↦
          by simpa only [X, Finset.sum_range_succ, add_sub_cancel_left] using hω)
          (by positivity)).trans_eq ?_
        have hden : 2 * (T : ℝ) * p ^ 2 ≠ 0 := by positivity
        have hsq : ε ^ 2 = p ^ 2 * (2 * (T : ℝ) * Real.log (1 / δ)) := by
          dsimp [ε]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [show -ε ^ 2 / (2 * (T : ℝ) * p ^ 2) = Real.log δ by
          rw [hsq, one_div, Real.log_inv]; field_simp [hden], Real.exp_log hδ.1]
      let S : Set Ω := {ω | X T ω < ε}
      have hS_meas : MeasurableSet S :=
        measurableSet_lt ((hSup.1 T).mono (ℱ.le T)).measurable measurable_const
      obtain ⟨N, hsubN, hmeasN, hnullN⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_cond)
      refine ⟨S ∩ Nᶜ, hS_meas.inter hmeasN.compl, ?_, fun ω ⟨hωS, hωN⟩ ↦ ?_⟩
      · have hN_real : P.real N = 0 := by rw [measureReal_def, hnullN, ENNReal.toReal_zero]
        have hu := measureReal_union_le (μ := P) Sᶜ N
        have hc_inter := probReal_compl_eq_one_sub (μ := P) (hS_meas.inter hmeasN.compl)
        have hcS := probReal_compl_eq_one_sub (μ := P) hS_meas
        have hSc : Sᶜ = {ω | ε ≤ X T ω - X 0 ω} := by ext ω; simp [S, X]
        rw [show (S ∩ Nᶜ)ᶜ = Sᶜ ∪ N by ext ω; simp [or_comm]] at hc_inter
        rw [hSc] at hu hcS hc_inter; linarith
      · have hωM : ∀ t < T, P[Z t | ℱ t] ω = M t ω := fun t ht ↦ by
          by_contra hnot; exact hωN (hsubN fun hall ↦ hnot (hall t ht))
        exact (Finset.sum_congr rfl fun t ht ↦ by
          have ht' := Finset.mem_range.mp ht; simp only [D, ht', ↓reduceIte, hωM t ht'] :
          ∑ t ∈ Finset.range T, (Z t ω - M t ω) = X T ω).trans_le (le_of_lt hωS)

/-! ### Shifted VAW Forecaster & Played-Distribution Definitions -/

/-- Shifted Vovk–Azoury–Warmuth predictor for `⟪wStar, a⟫ - b` from observations `zObs`. -/
noncomputable def linearVawZHat {d : ℕ} (lam B_y b : ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (zObs : ℕ → ℝ) (t : ℕ) : ℝ :=
  ProbabilityTheory.vawClippedPredictEuclidean lam (B_y + b) a (fun r ↦ zObs r + b) t - b

/-- Definitional expansion of `linearVawZHat`. -/
theorem linearVawZHat_def {d : ℕ} (lam B_y b : ℝ) (a : ℕ → EuclideanSpace ℝ (Fin d))
    (zObs : ℕ → ℝ) (t : ℕ) : linearVawZHat lam B_y b a zObs t =
      ProbabilityTheory.vawClippedPredictEuclidean lam (B_y + b) a (fun r ↦ zObs r + b) t - b :=
  by rfl

/-- Online squared-error budget for `linearVawZHat` at confidence `δ` over `T` rounds. -/
noncomputable def linearVawRegOR (d T : ℕ) (lam D_a B_y b δ : ℝ) : ℝ :=
  2 * (lam + (B_y + b) ^ 2 * (d : ℝ) *
      Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam))) +
    (40 / 3 : ℝ) * (B_y + b) ^ 2 * Real.log (1 / δ)

/-- Definitional expansion of `linearVawRegOR`. -/
theorem linearVawRegOR_def (d T : ℕ) (lam D_a B_y b δ : ℝ) :
    linearVawRegOR d T lam D_a B_y b δ =
      2 * (lam + (B_y + b) ^ 2 * (d : ℝ) *
          Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam))) +
        (40 / 3 : ℝ) * (B_y + b) ^ 2 * Real.log (1 / δ) := by rfl

/-- Shifted VAW squared-error version space at round `t` for `unitLinearConstraintClass d b`. -/
noncomputable def linearVawVersionSpace {d : ℕ} (T : ℕ) (lam D_a B_y b δ : ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (zObs : ℕ → ℝ) (t : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ) :=
  versionSpace (unitLinearConstraintClass d b) a (fun _ ↦ ())
    (linearVawZHat lam B_y b a zObs) (linearVawRegOR d T lam D_a B_y b δ) t

/-- Definitional expansion of `linearVawVersionSpace`. -/
theorem linearVawVersionSpace_def {d : ℕ} (T : ℕ) (lam D_a B_y b δ : ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (zObs : ℕ → ℝ) (t : ℕ) :
    linearVawVersionSpace T lam D_a B_y b δ a zObs t =
      versionSpace (unitLinearConstraintClass d b) a (fun _ ↦ ())
        (linearVawZHat lam B_y b a zObs) (linearVawRegOR d T lam D_a B_y b δ) t := by rfl

/-- Played action distribution at round `t` for `m` parallel linear constraints, applying
`linearScalingMapping` onto `polytopicPessimisticSet` to the constructive OGD oracle over
`polytopicOptimisticSet`. -/
noncomputable def polytopicScaledOracleDist {Ω : Type*} {d m : ℕ} (_hm : 1 ≤ m) (T : ℕ)
    (lam D_a D_ℓ B_y b δ : ℝ) (X_act : Set (EuclideanSpace ℝ (Fin d)))
    (a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (zVec : Fin m → ℕ → Ω → ℝ)
    (a_init : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  let F_seq : Ω → ℕ → Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ) := fun ω' s i ↦
    if s < T then linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω') (zVec i · ω') s
    else unitLinearConstraintClass d b
  linearScalingMapping (linearConstructiveOracleDist (fun s ω' ↦
    X_act ∩ ⋂ i : Fin m, optimisticSet X_act (F_seq ω' s i) ()) g (ogdStepSize D_a D_ℓ T)
    a_init t ω)
    (X_act ∩ ⋂ i : Fin m, pessimisticSet X_act (F_seq ω t i) ())

/-- Definitional expansion of `polytopicScaledOracleDist`. -/
theorem polytopicScaledOracleDist_def {Ω : Type*} {d m : ℕ} (_hm : 1 ≤ m) (T : ℕ)
    (lam D_a D_ℓ B_y b δ : ℝ) (X_act : Set (EuclideanSpace ℝ (Fin d)))
    (a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (zVec : Fin m → ℕ → Ω → ℝ)
    (a_init : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    polytopicScaledOracleDist _hm T lam D_a D_ℓ B_y b δ X_act a g zVec a_init t ω =
      let F_seq : Ω → ℕ → Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ) := fun ω' s i ↦
        if s < T then linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω') (zVec i · ω') s
        else unitLinearConstraintClass d b
      linearScalingMapping (linearConstructiveOracleDist (fun s ω' ↦
        X_act ∩ ⋂ i : Fin m, optimisticSet X_act (F_seq ω' s i) ()) g (ogdStepSize D_a D_ℓ T)
        a_init t ω)
        (X_act ∩ ⋂ i : Fin m, pessimisticSet X_act (F_seq ω t i) ()) := by rfl

/-- Played action distribution at round `t` for a single linear constraint, applying
`linearScalingMapping` onto `pessimisticSet` to the constructive OGD oracle over
`optimisticSet`. -/
noncomputable def linearScaledOracleDist {Ω : Type*} {d : ℕ} (T : ℕ)
    (lam D_a D_ℓ B_y b δ : ℝ) (X_act : Set (EuclideanSpace ℝ (Fin d)))
    (a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (zScalar : ℕ → Ω → ℝ)
    (a_init : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  let F_seq : Ω → ℕ → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ) := fun ω' s ↦
    if s < T then linearVawVersionSpace T lam D_a B_y b δ (a · ω') (zScalar · ω') s
    else unitLinearConstraintClass d b
  linearScalingMapping (linearConstructiveOracleDist (fun s ω' ↦
    optimisticSet X_act (F_seq ω' s) ()) g (ogdStepSize D_a D_ℓ T) a_init t ω)
    (pessimisticSet X_act (F_seq ω t) ())

/-- Definitional expansion of `linearScaledOracleDist`. -/
theorem linearScaledOracleDist_def {Ω : Type*} {d : ℕ} (T : ℕ)
    (lam D_a D_ℓ B_y b δ : ℝ) (X_act : Set (EuclideanSpace ℝ (Fin d)))
    (a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (zScalar : ℕ → Ω → ℝ)
    (a_init : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    linearScaledOracleDist T lam D_a D_ℓ B_y b δ X_act a g zScalar a_init t ω =
      let F_seq : Ω → ℕ → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ) := fun ω' s ↦
        if s < T then linearVawVersionSpace T lam D_a B_y b δ (a · ω') (zScalar · ω') s
        else unitLinearConstraintClass d b
      linearScalingMapping (linearConstructiveOracleDist (fun s ω' ↦
        optimisticSet X_act (F_seq ω' s) ()) g (ogdStepSize D_a D_ℓ T) a_init t ω)
        (pessimisticSet X_act (F_seq ω t) ()) := by rfl

private lemma vaw_shifted_regressionOracle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {d : ℕ} (hd : 1 ≤ d)
    {b lam D_a B_y δ : ℝ} (hlam : 0 < lam) (hBy : 0 ≤ B_y) (hb : 0 < b)
    (hδ : δ ∈ Set.Ioo 0 1) {T : ℕ} {a : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {zObs : ℕ → Ω → ℝ} {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : ‖wStar‖ ≤ 1)
    (ha_meas : ∀ t < T, StronglyMeasurable[𝒢 t] (a t))
    (hz_meas : ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zObs t))
    (ha_bdd : ∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a) (hz_bdd : ∀ t < T, ∀ ω, |zObs t ω| ≤ B_y)
    (hmean : ∀ t < T, P[zObs t | 𝒢 t] =ᵐ[P] fun ω ↦ @inner ℝ _ _ wStar (a t ω) - b) :
    SatisfiesOnlineRegressionOracle P (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
        @inner ℝ _ _ wStar p.1 - b) T δ a (fun _ _ ↦ ())
      (fun t ω ↦ linearVawZHat lam B_y b (a · ω) (zObs · ω) t)
      (linearVawRegOR d T lam D_a B_y b δ) := by
  let Y : ℝ := B_y + b; have hY : 0 < Y := by positivity
  let yShift : ℕ → Ω → ℝ := fun t ω ↦ zObs t ω + b
  have hy_bdd : ∀ t < T, ∀ ω, |yShift t ω| ≤ Y := fun t ht ω ↦
    (abs_add_le (zObs t ω) b).trans (by rw [abs_of_pos hb]; exact add_le_add (hz_bdd t ht ω) le_rfl)
  have hy_mean : ∀ t < T, P[yShift t | 𝒢 t] =ᵐ[P] fun ω ↦ @inner ℝ _ _ wStar (a t ω) :=
    fun t ht ↦ by
      have hz_int : Integrable (zObs t) P :=
        Integrable.of_bound ((hz_meas t ht).mono (𝒢.le (t + 1))).aestronglyMeasurable B_y
          (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hz_bdd t ht ω)
      filter_upwards [condExp_add hz_int (integrable_const b) (𝒢 t), hmean t ht] with ω h1 h2
      have h1' : P[yShift t | 𝒢 t] ω = P[zObs t | 𝒢 t] ω + P[fun _ ↦ b | 𝒢 t] ω := h1
      rw [h1', h2, condExp_const (𝒢.le t)]; ring
  have hvaw := ProbabilityTheory.vaw_euclidean_sq_error_prob_le (P := P) (ℱ := 𝒢) hd (L := D_a)
    hlam hY hδ.1 ha_meas (fun t ht ↦ (hz_meas t ht).add stronglyMeasurable_const) ha_bdd hy_bdd
    hy_mean
  rw [satisfiesOnlineRegressionOracle_iff]
  refine hvaw.trans (measureReal_mono fun ω hω ↦ ?_); simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [show ∑ t ∈ Finset.range T,
      (linearVawZHat lam B_y b (a · ω) (zObs · ω) t - (@inner ℝ _ _ wStar (a t ω) - b)) ^ 2 =
    ∑ t ∈ Finset.range T, (ProbabilityTheory.vawClippedPredictEuclidean lam Y (fun s ↦ a s ω)
      (fun s ↦ yShift s ω) t - @inner ℝ _ _ wStar (a t ω)) ^ 2 from
    Finset.sum_congr rfl fun t _ ↦ by rw [linearVawZHat_def]; dsimp [yShift, Y]; ring]
  have hw_sq : ‖wStar‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg wStar]
  exact hω.trans (by rw [linearVawRegOR_def]; dsimp [Y]; nlinarith)

private lemma vaw_shifted_meas {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ} {d : ℕ} (lam B_y b : ℝ) {T : ℕ}
    {a : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {zObs : ℕ → Ω → ℝ}
    (ha_meas : ∀ t < T, StronglyMeasurable[𝒢 t] (a t))
    (hz_meas : ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zObs t)) :
    ∀ t < T, Measurable fun ω ↦ linearVawZHat lam B_y b (a · ω) (zObs · ω) t := fun t ht ↦ by
  have hofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  have hsm := ProbabilityTheory.stronglyMeasurable_vawClippedPredict (ι := Fin d) (ℱ := 𝒢) lam
    (B_y + b) (x := fun s ω ↦ WithLp.ofLp (a s ω)) (y := fun s ω ↦ zObs s ω + b) (t := t)
    (fun s hs ↦ hofLp.comp_stronglyMeasurable (ha_meas s (lt_of_le_of_lt hs ht)))
    (fun s hs ↦ (hz_meas s (lt_trans hs ht)).add stronglyMeasurable_const)
  rw [show (fun ω ↦ linearVawZHat lam B_y b (a · ω) (zObs · ω) t) =
      (fun ω ↦ ProbabilityTheory.vawClippedPredict lam (B_y + b) (fun s ↦ WithLp.ofLp (a s ω))
        (fun s ↦ zObs s ω + b) t - b) from
    funext fun ω ↦ congrArg (· - b) (ProbabilityTheory.vawClippedPredictEuclidean_def _ _ _ _ _)]
  exact ((hsm.sub stronglyMeasurable_const).mono (𝒢.le t)).measurable

private lemma measurable_fStar_linear {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ} {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d)) (b : ℝ) {T : ℕ}
    {a : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (ha_meas : ∀ t < T, StronglyMeasurable[𝒢 t] (a t)) :
    ∀ t < T, Measurable fun ω ↦ @inner ℝ _ _ wStar (a t ω) - b := fun t ht ↦
  (((continuous_const.inner continuous_id).sub continuous_const).comp_stronglyMeasurable
    (ha_meas t ht) |>.mono (𝒢.le t)).measurable

/-- Uniform bound `|f (a', ())| ≤ D_a + b` on `D_a`-bounded `X_act` for
`f ∈ unitLinearConstraintClass d b`. -/
theorem abs_le_of_mem_unitLinearConstraintClass {d : ℕ} {b D_a : ℝ} (hb : 0 < b)
    {X_act : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : ∀ a' ∈ X_act, ‖a'‖ ≤ D_a) :
    ∀ f ∈ unitLinearConstraintClass d b, ∀ a' ∈ X_act, |f (a', ())| ≤ D_a + b := by
  intro f hf a' ha'
  obtain ⟨w, hw, hfw⟩ := mem_unitLinearConstraintClass_iff.mp hf; rw [hfw (a', ())]
  have h1 := (abs_real_inner_le_norm w a').trans
    (by simpa using mul_le_mul hw (hX_bdd a' ha') (norm_nonneg a') zero_le_one)
  exact (abs_sub (@inner ℝ _ _ w a') b).trans (by rw [abs_of_pos hb]; linarith)

/-! ### Section 6.1 & Appendix D: Multiple Polytopic Linear Constraints -/

/-- Joint pessimistic set `P_t = X_act ∩ ⋂ i : Fin m, pessimisticSet X_act (F_t i) ()` for `m`
parallel linear constraints (`sec_extensions.tex:7`). -/
def polytopicPessimisticSet {d m : ℕ} (X_act : Set (EuclideanSpace ℝ (Fin d)))
    (F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  X_act ∩ ⋂ i : Fin m, pessimisticSet X_act (F_t i) ()

/-- Membership characterization for `polytopicPessimisticSet`. -/
@[simp] theorem mem_polytopicPessimisticSet_iff {d m : ℕ} {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)} {a : EuclideanSpace ℝ (Fin d)} :
    a ∈ polytopicPessimisticSet X_act F_t ↔
      a ∈ X_act ∧ ∀ i : Fin m, a ∈ pessimisticSet X_act (F_t i) () := by
  simp [polytopicPessimisticSet]

/-- Joint optimistic set `O_t = X_act ∩ ⋂ i : Fin m, optimisticSet X_act (F_t i) ()` for `m`
parallel linear constraints (`sec_extensions.tex:7`). -/
noncomputable def polytopicOptimisticSet {d m : ℕ} (X_act : Set (EuclideanSpace ℝ (Fin d)))
    (F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  X_act ∩ ⋂ i : Fin m, optimisticSet X_act (F_t i) ()

/-- Membership characterization for `polytopicOptimisticSet`. -/
@[simp] theorem mem_polytopicOptimisticSet_iff {d m : ℕ} {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)} {a : EuclideanSpace ℝ (Fin d)} :
    a ∈ polytopicOptimisticSet X_act F_t ↔
      a ∈ X_act ∧ ∀ i : Fin m, a ∈ optimisticSet X_act (F_t i) () := by
  simp [polytopicOptimisticSet]

/-- `polytopicPessimisticSet` is always contained in `X_act`. -/
theorem polytopicPessimisticSet_subset {d m : ℕ} (X_act : Set (EuclideanSpace ℝ (Fin d)))
    (F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)) :
    polytopicPessimisticSet X_act F_t ⊆ X_act := Set.inter_subset_left

/-- `polytopicOptimisticSet` is always contained in `X_act`. -/
theorem polytopicOptimisticSet_subset {d m : ℕ} (X_act : Set (EuclideanSpace ℝ (Fin d)))
    (F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)) :
    polytopicOptimisticSet X_act F_t ⊆ X_act := Set.inter_subset_left

/-- Polytopic maximum width `Δ_{F_t}(a) := max_{i ∈ [m]} classWidth (F_t i) (a, ())`
(`sec_extensions.tex:7`). -/
noncomputable def polytopicWidth {d m : ℕ} (hm : 1 ≤ m)
    (F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ))
    (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦
    ProbabilityTheory.classWidth (F_t i) (a, ())

/-- Definitional expansion of `polytopicWidth`. -/
theorem polytopicWidth_def {d m : ℕ} (hm : 1 ≤ m)
    (F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ))
    (a : EuclideanSpace ℝ (Fin d)) :
    polytopicWidth hm F_t a = Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦
      ProbabilityTheory.classWidth (F_t i) (a, ()) := by rfl

/-- Nonnegativity of `polytopicWidth`. -/
theorem polytopicWidth_nonneg {d m : ℕ} (hm : 1 ≤ m)
    (F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ))
    (a : EuclideanSpace ℝ (Fin d)) : 0 ≤ polytopicWidth hm F_t a :=
  (ProbabilityTheory.classWidth_nonneg (F_t ⟨0, hm⟩) (a, ())).trans
    (Finset.le_sup' (fun i ↦ ProbabilityTheory.classWidth (F_t i) (a, ())) (Finset.mem_univ _))

/-- Pointwise coordinate bound `classWidth (F_t i) (a, ()) ≤ polytopicWidth hm F_t a`. -/
theorem classWidth_le_polytopicWidth {d m : ℕ} (hm : 1 ≤ m)
    (F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ))
    (a : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    ProbabilityTheory.classWidth (F_t i) (a, ()) ≤ polytopicWidth hm F_t a :=
  Finset.le_sup' (fun j ↦ ProbabilityTheory.classWidth (F_t j) (a, ())) (Finset.mem_univ i)

/-- **Upper bound of maximum by sum (Lemma 6.1)**: `polytopicWidth hm F_t a ≤ ∑ i, classWidth`. -/
theorem polytopicWidth_le_sum {d m : ℕ} (hm : 1 ≤ m)
    (F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ))
    (a : EuclideanSpace ℝ (Fin d)) :
    polytopicWidth hm F_t a ≤ ∑ i : Fin m, ProbabilityTheory.classWidth (F_t i) (a, ()) :=
  Finset.sup'_le _ _ fun i _ ↦ Finset.single_le_sum
    (fun j _ ↦ ProbabilityTheory.classWidth_nonneg (F_t j) (a, ())) (Finset.mem_univ i)

/-- Positive homogeneity `polytopicWidth hm F_t (γ • a) = γ * polytopicWidth hm F_t a` for
`0 ≤ γ`. -/
theorem polytopicWidth_smul {d m : ℕ} (hm : 1 ≤ m) {b γ : ℝ}
    {F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    (hF : ∀ i, F_t i ⊆ unitLinearConstraintClass d b) (hγ : 0 ≤ γ)
    (a : EuclideanSpace ℝ (Fin d)) :
    polytopicWidth hm F_t (γ • a) = γ * polytopicWidth hm F_t a := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · rw [classWidth_linear_smul (hF i) hγ a]
    exact mul_le_mul_of_nonneg_left (classWidth_le_polytopicWidth hm F_t a i) hγ
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      fun j ↦ ProbabilityTheory.classWidth (F_t j) (a, ())
    rw [polytopicWidth_def, hi, ← classWidth_linear_smul (hF i) hγ a]
    exact classWidth_le_polytopicWidth hm F_t (γ • a) i

/-- **Lemma D.1 (`lem:ap:scalingpoly`, `sec_appendix.tex:619-645`)**: for `aTilde ∈ O_t`,
`b / (b + polytopicWidth hm F_t aTilde) ≤ scalingFactor (polytopicPessimisticSet X_act F_t) aTilde`.
-/
theorem le_scalingFactor_polytopicPessimisticSet {d m : ℕ} (hm : 1 ≤ m) {b : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {aTilde : EuclideanSpace ℝ (Fin d)} (hb : 0 < b)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hconv : Convex ℝ X_act)
    (hF : ∀ i, F_t i ⊆ unitLinearConstraintClass d b)
    (ha : aTilde ∈ polytopicOptimisticSet X_act F_t) :
    b / (b + polytopicWidth hm F_t aTilde) ≤
      scalingFactor (polytopicPessimisticSet X_act F_t) aTilde := by
  set Δ := polytopicWidth hm F_t aTilde; have hΔ0 := polytopicWidth_nonneg hm F_t aTilde
  have hden : 0 < b + Δ := by linarith
  set α := b / (b + Δ)
  have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hb.le hden.le, (div_le_one hden).mpr (by linarith)⟩
  have hαX : α • aTilde ∈ X_act := by
    simpa using hconv h0 (polytopicOptimisticSet_subset X_act F_t ha)
      (sub_nonneg.mpr hα_Icc.2) hα_Icc.1 (by ring)
  refine le_scalingFactor_of_mem hα_Icc (mem_polytopicPessimisticSet_iff.mpr ⟨hαX, fun i ↦
    mem_pessimisticSet_iff.mpr ⟨hαX, fun f hf ↦ ?_⟩⟩)
  have hf_le := eval_le_classWidth_of_mem_optimisticSet ((mem_polytopicOptimisticSet_iff.mp ha).2 i)
    hf (B := ‖aTilde‖ + |b|) fun g hg ↦ by
      obtain ⟨w, hw, hgw⟩ := mem_unitLinearConstraintClass_iff.mp (hF i hg); rw [hgw (aTilde, ())]
      linarith [abs_real_inner_le_norm w aTilde,
        mul_le_mul_of_nonneg_right hw (norm_nonneg aTilde), abs_sub (inner ℝ w aTilde) b]
  have hwi := classWidth_le_polytopicWidth hm F_t aTilde i
  obtain ⟨w, _, hfw⟩ := mem_unitLinearConstraintClass_iff.mp (hF i hf)
  rw [hfw (aTilde, ())] at hf_le; rw [hfw (α • aTilde, ()), inner_smul_right]
  have := mul_le_mul_of_nonneg_left (by linarith : @inner ℝ _ _ w aTilde ≤ b + Δ) hα_Icc.1
  linarith [div_mul_cancel₀ b hden.ne']

/-- Polytopic per-round tradeoff functional using `polytopicWidth`. -/
noncomputable def polytopicStepTradeoff {d m : ℕ} {Y : Type*} (hm : 1 ≤ m)
    (ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ) (κ : ℝ)
    (pTilde p : Measure (EuclideanSpace ℝ (Fin d)))
    (F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)) : ℝ :=
  sSup (Set.range fun y : Y ↦ (∫ a, ℓ a () y ∂p) - (∫ a, ℓ a () y ∂pTilde)) -
    κ * (∫ a, polytopicWidth hm F_t a ∂p)

/-- Definitional expansion of `polytopicStepTradeoff`. -/
theorem polytopicStepTradeoff_def {d m : ℕ} {Y : Type*} (hm : 1 ≤ m)
    (ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ) (κ : ℝ)
    (pTilde p : Measure (EuclideanSpace ℝ (Fin d)))
    (F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)) :
    polytopicStepTradeoff hm ℓ κ pTilde p F_t =
      sSup (Set.range fun y : Y ↦ (∫ a, ℓ a () y ∂p) - (∫ a, ℓ a () y ∂pTilde)) -
        κ * (∫ a, polytopicWidth hm F_t a ∂p) := by rfl

/-- Optimal polytopic tradeoff ratio `κ*` in `ℝ≥0∞` over distributions supported on
`polytopicOptimisticSet` (`sec_extensions.tex:9`, `sec_appendix.tex:665`). -/
noncomputable def polytopicOptimalKappa {d m : ℕ} {Y : Type*} (hm : 1 ≤ m)
    (X_act : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ) (T : ℕ)
    (F_seq : ℕ → Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ))
    (M : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) →
      Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ t < T, ∃ pTilde : Measure (EuclideanSpace ℝ (Fin d)),
    IsSupportedProbMeasure pTilde (polytopicOptimisticSet X_act (F_seq t)) ∧
    ∃ y : Y, r =
      ENNReal.ofReal ((∫ a, ℓ a () y ∂(M pTilde (polytopicPessimisticSet X_act (F_seq t)))) -
        (∫ a, ℓ a () y ∂pTilde)) /
      ENNReal.ofReal (∫ a, polytopicWidth hm (F_seq t) a
        ∂(M pTilde (polytopicPessimisticSet X_act (F_seq t))))}

/-- Definitional expansion of `polytopicOptimalKappa`. -/
theorem polytopicOptimalKappa_def {d m : ℕ} {Y : Type*} (hm : 1 ≤ m)
    (X_act : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ) (T : ℕ)
    (F_seq : ℕ → Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ))
    (M : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) →
      Measure (EuclideanSpace ℝ (Fin d))) :
    polytopicOptimalKappa hm X_act ℓ T F_seq M =
      sSup {r : ℝ≥0∞ | ∃ t < T, ∃ pTilde : Measure (EuclideanSpace ℝ (Fin d)),
        IsSupportedProbMeasure pTilde (polytopicOptimisticSet X_act (F_seq t)) ∧
        ∃ y : Y, r =
          ENNReal.ofReal ((∫ a, ℓ a () y ∂(M pTilde (polytopicPessimisticSet X_act (F_seq t)))) -
            (∫ a, ℓ a () y ∂pTilde)) /
          ENNReal.ofReal (∫ a, polytopicWidth hm (F_seq t) a
            ∂(M pTilde (polytopicPessimisticSet X_act (F_seq t))))} := by rfl

private lemma classWidth_lipschitz_of_subset_unitLinear {d : ℕ} {b : ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    (hG : G ⊆ unitLinearConstraintClass d b) (x x' : EuclideanSpace ℝ (Fin d)) :
    |ProbabilityTheory.classWidth G (x, ()) - ProbabilityTheory.classWidth G (x', ())| ≤
      2 * ‖x - x'‖ := by
  have hsub : ∀ u v : EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.classWidth G (u, ()) - ProbabilityTheory.classWidth G (v, ()) ≤
        2 * ‖u - v‖ := fun u v ↦ by
    have hbv := ProbabilityTheory.bddAbove_diff_of_abs_le (G := G) (u := (v, ()))
      (B := ‖v‖ + |b|) fun f hf ↦ by
        obtain ⟨w, hw, hfw⟩ := mem_unitLinearConstraintClass_iff.mp (hG hf); rw [hfw (v, ())]
        linarith [abs_sub (@inner ℝ _ _ w v) b, (abs_real_inner_le_norm w v).trans
          (by simpa using mul_le_mul hw le_rfl (norm_nonneg v) zero_le_one)]
    have hle := ProbabilityTheory.classWidth_le (u := (u, ()))
      (add_nonneg (ProbabilityTheory.classWidth_nonneg G (v, ()))
        (mul_nonneg zero_le_two (norm_nonneg (u - v))))
      fun f hf f' hf' ↦ by
        obtain ⟨w, hw, hfw⟩ := mem_unitLinearConstraintClass_iff.mp (hG hf)
        obtain ⟨w', hw', hf'w⟩ := mem_unitLinearConstraintClass_iff.mp (hG hf')
        have hw1 : f (u, ()) - f (v, ()) ≤ ‖u - v‖ := by
          rw [hfw (u, ()), hfw (v, ()),
            show (@inner ℝ _ _ w u - b) - (@inner ℝ _ _ w v - b) =
              @inner ℝ _ _ w (u - v) by rw [inner_sub_right]; ring]
          exact (real_inner_le_norm w (u - v)).trans
            (by simpa using mul_le_mul hw le_rfl (norm_nonneg _) zero_le_one)
        have hw2 : f' (v, ()) - f' (u, ()) ≤ ‖u - v‖ := by
          rw [hf'w (v, ()), hf'w (u, ()),
            show (@inner ℝ _ _ w' v - b) - (@inner ℝ _ _ w' u - b) =
              @inner ℝ _ _ w' (v - u) by rw [inner_sub_right]; ring]
          exact (real_inner_le_norm w' (v - u)).trans
            ((by simpa using mul_le_mul hw' le_rfl (norm_nonneg _) zero_le_one :
              ‖w'‖ * ‖v - u‖ ≤ ‖v - u‖).trans_eq (norm_sub_rev v u))
        have hdiff := ProbabilityTheory.sub_le_classWidth hbv hf hf'
        linarith
    linarith [hle]
  exact abs_sub_le_iff.mpr ⟨hsub x x', by simpa [norm_sub_rev] using hsub x' x⟩

private lemma polytopicWidth_lipschitzOn {d m : ℕ} (hm : 1 ≤ m) {b : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    (hF : ∀ i, F_t i ⊆ unitLinearConstraintClass d b) :
    ∀ a ∈ X_act, ∀ a' ∈ X_act,
      |polytopicWidth hm F_t a - polytopicWidth hm F_t a'| ≤ 2 * ‖a - a'‖ := by
  have hhalf : ∀ a a', polytopicWidth hm F_t a - polytopicWidth hm F_t a' ≤ 2 * ‖a - a'‖ :=
    fun a a' ↦ sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun i _ ↦ by
      linarith [(abs_le.mp (classWidth_lipschitz_of_subset_unitLinear (hF i) a a')).2,
        classWidth_le_polytopicWidth hm F_t a' i])
  exact fun a _ a' _ ↦ abs_sub_le_iff.mpr ⟨hhalf a a', by simpa [norm_sub_rev] using hhalf a' a⟩

private lemma integrable_on_supported {d : ℕ} {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hX_closed : IsClosed X_act) (hμ : IsSupportedProbMeasure μ X_act)
    (hg : ContinuousOn g X_act) (hbdd : ∀ a ∈ X_act, |g a| ≤ C) : Integrable g μ := by
  have : IsProbabilityMeasure μ := (isSupportedProbMeasure_iff.mp hμ).1
  have haesm : AEStronglyMeasurable g μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_of_isSupportedProbMeasure hμ)]
    exact hg.aestronglyMeasurable hX_closed.measurableSet
  refine Integrable.of_bound haesm C ((ae_mem_of_isSupportedProbMeasure hμ).mono fun a ha ↦ ?_)
  simpa [Real.norm_eq_abs] using hbdd a ha

/-- Closedness of `polytopicPessimisticSet X_act F_t` for closed `X_act` and linear classes.
-/
theorem isClosed_polytopicPessimisticSet {d m : ℕ} {b : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    (hX : IsClosed X_act) (hF : ∀ i, F_t i ⊆ unitLinearConstraintClass d b) :
    IsClosed (polytopicPessimisticSet X_act F_t) :=
  hX.inter (isClosed_iInter fun i ↦ isClosed_pessimisticSet_linear hX (hF i))

private lemma isCompact_polytopicOptimisticSet {d m : ℕ} {b D_a : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    (hX_closed : IsClosed X_act) (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hF : ∀ i, F_t i ⊆ unitLinearConstraintClass d b) :
    IsCompact (polytopicOptimisticSet X_act F_t) :=
  (isCompact_closedBall 0 D_a).of_isClosed_subset
    (hX_closed.inter (isClosed_iInter fun i ↦
      (isCompact_optimisticSet_linear hX_closed hX_bdd (hF i)).isClosed))
    fun a ha ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hX_bdd a (polytopicOptimisticSet_subset X_act F_t ha)

/-- **Lemma 6.1 (`lem:ex:multilinearrelaxation`, per-round expectation bound)**: under
Assumption 5.2 and `F_t i ⊆ unitLinearConstraintClass d b` for all `i : Fin m`, the expected
loss difference under `linearScalingMapping` onto `polytopicPessimisticSet` is at most
`(D_ℓ * D_a / b)` times expected `polytopicWidth`. -/
theorem polytopic_loss_diff_le_mul_width {d m : ℕ} {Y : Type*} (hm : 1 ≤ m) {b D_ℓ D_a : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ}
    {pTilde : Measure (EuclideanSpace ℝ (Fin d))} (y : Y)
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hX_closed : IsClosed X_act)
    (hconv : Convex ℝ X_act) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act)
    (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hF : ∀ i, F_t i ⊆ unitLinearConstraintClass d b)
    (hp : IsSupportedProbMeasure pTilde (polytopicOptimisticSet X_act F_t)) :
    (∫ a, ℓ a () y ∂(linearScalingMapping pTilde (polytopicPessimisticSet X_act F_t))) -
        (∫ a, ℓ a () y ∂pTilde) ≤
      (D_ℓ * D_a / b) * ∫ a, polytopicWidth hm F_t a
        ∂(linearScalingMapping pTilde (polytopicPessimisticSet X_act F_t)) := by
  set P_t := polytopicPessimisticSet X_act F_t
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun a ↦ scalingFactor P_t a • a
  have hP_closed : IsClosed P_t := isClosed_polytopicPessimisticSet hX_closed hF
  have h0_P : (0 : EuclideanSpace ℝ (Fin d)) ∈ P_t :=
    mem_polytopicPessimisticSet_iff.mpr ⟨h0, fun i ↦ zero_mem_pessimisticSet_linear hb.le h0 (hF i)⟩
  have hφ_meas : Measurable φ := measurable_scalingFactor_smul hP_closed
  have hp_X := (isSupportedProbMeasure_linearScalingMapping hp h0_P hP_closed).mono
    (polytopicPessimisticSet_subset X_act F_t)
  have hℓ_cont : ContinuousOn (fun a ↦ ℓ a () y) X_act := by
    rw [Metric.continuousOn_iff]; intro a ha ε hε
    refine ⟨ε / (D_ℓ + 1), div_pos hε (by linarith), fun a' ha' hdist ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hdist
    have h1 := hℓ_lip a' ha' a ha; have h2 := mul_le_mul_of_nonneg_left hdist.le hD_ℓ
    have hpos : 0 < D_ℓ + 1 := by linarith
    nlinarith [div_pos hε hpos, mul_div_cancel₀ ε hpos.ne']
  have hℓ_bdd : ∀ a ∈ X_act, |ℓ a () y| ≤ |ℓ 0 () y| + D_ℓ * D_a := fun a ha ↦ by
    have := hℓ_lip a ha 0 h0
    have := mul_le_mul_of_nonneg_left (sub_zero a ▸ hX_bdd a ha) hD_ℓ
    linarith [abs_sub_abs_le_abs_sub (ℓ a () y) (ℓ 0 () y)]
  have hW_cont : ContinuousOn (polytopicWidth hm F_t) X_act := by
    rw [Metric.continuousOn_iff]; intro a ha ε hε
    refine ⟨ε / 3, by positivity, fun a' ha' hdist ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hdist
    linarith [polytopicWidth_lipschitzOn hm hF a' ha' a ha]
  have hW_bdd : ∀ a ∈ X_act, |polytopicWidth hm F_t a| ≤ 2 * (D_a + b) := fun a ha ↦ by
    rw [abs_of_nonneg (polytopicWidth_nonneg hm F_t a), polytopicWidth_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ProbabilityTheory.classWidth_le_two_mul (by positivity)
      fun f hf ↦ abs_le_of_mem_unitLinearConstraintClass hb hX_bdd f (hF i hf) a ha
  have hInt_ℓ_p := integrable_on_supported hX_closed hp_X hℓ_cont hℓ_bdd
  have hInt_ℓ_q := integrable_on_supported hX_closed
    (hp.mono (polytopicOptimisticSet_subset X_act F_t)) hℓ_cont hℓ_bdd
  have hInt_W_p := integrable_on_supported hX_closed hp_X hW_cont hW_bdd
  have hInt_ℓ_p' : Integrable (fun a ↦ ℓ a () y) (Measure.map φ pTilde) := by
    rw [← linearScalingMapping_def]; exact hInt_ℓ_p
  have hInt_W_p' : Integrable (polytopicWidth hm F_t) (Measure.map φ pTilde) := by
    rw [← linearScalingMapping_def]; exact hInt_W_p
  have hInt_ℓ_c : Integrable (fun aTilde ↦ ℓ (φ aTilde) () y) pTilde :=
    (integrable_map_measure hInt_ℓ_p'.aestronglyMeasurable hφ_meas.aemeasurable).mp hInt_ℓ_p'
  have hInt_W_c : Integrable (fun aTilde ↦ polytopicWidth hm F_t (φ aTilde)) pTilde :=
    (integrable_map_measure hInt_W_p'.aestronglyMeasurable hφ_meas.aemeasurable).mp hInt_W_p'
  rw [linearScalingMapping_def, integral_map hφ_meas.aemeasurable hInt_ℓ_p'.aestronglyMeasurable,
    integral_map hφ_meas.aemeasurable hInt_W_p'.aestronglyMeasurable,
    ← integral_sub hInt_ℓ_c hInt_ℓ_q, ← integral_const_mul]
  refine integral_mono_ae (hInt_ℓ_c.sub hInt_ℓ_q) (hInt_W_c.const_mul _) ?_
  filter_upwards [ae_mem_of_isSupportedProbMeasure hp] with aTilde haO
  have haX := polytopicOptimisticSet_subset X_act F_t haO
  have hφX := polytopicPessimisticSet_subset X_act F_t
    (scalingFactor_smul_mem h0_P hP_closed aTilde)
  set γ := scalingFactor P_t aTilde; have hγ_Icc := scalingFactor_mem_Icc P_t aTilde
  set Δ := polytopicWidth hm F_t aTilde; have hΔ0 := polytopicWidth_nonneg hm F_t aTilde
  have hnorm_diff : ‖φ aTilde - aTilde‖ ≤ (1 - γ) * D_a := by
    rw [show φ aTilde - aTilde = (γ - 1) • aTilde by dsimp [φ]; rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hγ_Icc.2]), neg_sub]
    exact mul_le_mul_of_nonneg_left (hX_bdd aTilde haX) (by linarith [hγ_Icc.2])
  have hlip_step : ℓ (φ aTilde) () y - ℓ aTilde () y ≤ D_ℓ * D_a * (1 - γ) := by
    have := (abs_le.mp (hℓ_lip (φ aTilde) hφX aTilde haX)).2
    linarith [mul_le_mul_of_nonneg_left hnorm_diff hD_ℓ]
  have hb_mul : b * (1 - γ) ≤ γ * Δ := by
    have := (div_le_iff₀ (by linarith : 0 < b + Δ)).mp
      (le_scalingFactor_polytopicPessimisticSet hm hb h0 hconv hF haO)
    nlinarith
  dsimp [φ]; rw [polytopicWidth_smul hm hF hγ_Icc.1 aTilde]
  exact hlip_step.trans ((by field_simp [hb.ne'] :
    D_ℓ * D_a * (1 - γ) = (D_ℓ * D_a / b) * (b * (1 - γ))).trans_le
    (mul_le_mul_of_nonneg_left hb_mul (by positivity)))

/-- **Lemma 6.1 (`lem:ex:multilinearrelaxation`, `polytopicOptimalKappa ≤ D_ℓ * D_a / b`)**. -/
theorem polytopic_optimalKappa_le {d m : ℕ} {Y : Type*} (hm : 1 ≤ m) {b D_ℓ D_a : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_seq : ℕ → Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ} {T : ℕ}
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hX_closed : IsClosed X_act)
    (hconv : Convex ℝ X_act) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act)
    (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Y, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hF : ∀ t < T, ∀ i, F_seq t i ⊆ unitLinearConstraintClass d b) :
    polytopicOptimalKappa hm X_act ℓ T F_seq linearScalingMapping ≤
      ENNReal.ofReal (D_ℓ * D_a / b) := by
  rw [polytopicOptimalKappa_def]; refine sSup_le ?_
  rintro r ⟨t, ht, pTilde, hp, y, rfl⟩
  set p := linearScalingMapping pTilde (polytopicPessimisticSet X_act (F_seq t))
  have hmul := polytopic_loss_diff_le_mul_width hm y hb hD_ℓ hD_a hX_closed hconv h0 hX_bdd
    (fun a ha a' ha' ↦ hℓ_lip a ha a' ha' y) (hF t ht) hp
  set num := (∫ a, ℓ a () y ∂p) - (∫ a, ℓ a () y ∂pTilde)
  set den := ∫ a, polytopicWidth hm (F_seq t) a ∂p
  have hden0 : 0 ≤ den := integral_nonneg fun a ↦ polytopicWidth_nonneg hm (F_seq t) a
  rcases eq_or_lt_of_le hden0 with hden_eq | hden_pos
  · have hnum0 : num ≤ 0 := by rwa [← hden_eq, mul_zero] at hmul
    rw [ENNReal.ofReal_eq_zero.mpr hnum0, ENNReal.zero_div]
    exact zero_le
  · exact ENNReal.div_le_of_le_mul <| by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hmul

/-- **Lemma 6.1 (`lem:ex:multilinearrelaxation`, `polytopicStepTradeoff ≤ 0` for
`κ ≥ D_ℓ * D_a / b`)**. -/
theorem polytopic_stepTradeoff_le_zero {d m : ℕ} {Y : Type*} (hm : 1 ≤ m) {b D_ℓ D_a κ : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_t : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ}
    {pTilde : Measure (EuclideanSpace ℝ (Fin d))}
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hX_closed : IsClosed X_act)
    (hconv : Convex ℝ X_act) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act)
    (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Y, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hF : ∀ i, F_t i ⊆ unitLinearConstraintClass d b)
    (hp : IsSupportedProbMeasure pTilde (polytopicOptimisticSet X_act F_t))
    (hκ : D_ℓ * D_a / b ≤ κ) :
    polytopicStepTradeoff hm ℓ κ pTilde
        (linearScalingMapping pTilde (polytopicPessimisticSet X_act F_t)) F_t ≤ 0 := by
  rw [polytopicStepTradeoff_def]
  set den := ∫ a, polytopicWidth hm F_t a
    ∂(linearScalingMapping pTilde (polytopicPessimisticSet X_act F_t))
  have hden0 : 0 ≤ den := integral_nonneg fun a ↦ polytopicWidth_nonneg hm F_t a
  have hsup : sSup (Set.range fun y : Y ↦
      (∫ a, ℓ a () y ∂(linearScalingMapping pTilde (polytopicPessimisticSet X_act F_t))) -
        (∫ a, ℓ a () y ∂pTilde)) ≤ κ * den := by
    refine Real.sSup_le ?_ (mul_nonneg ((by positivity : 0 ≤ D_ℓ * D_a / b).trans hκ) hden0)
    rintro _ ⟨y, rfl⟩
    exact (polytopic_loss_diff_le_mul_width hm y hb hD_ℓ hD_a hX_closed hconv h0 hX_bdd
      (fun a ha a' ha' ↦ hℓ_lip a ha a' ha' y) hF hp).trans (mul_le_mul_of_nonneg_right hκ hden0)
  linarith

/-! ### Corollaries 6.2 & 5.4: End-to-End Polytopic and Single-Constraint Bounds -/

/-- **Corollary 6.2 (`cor:ex:linearalgorithmbound`, `sec_extensions.tex:12-17`, finite-sample)**:
running `m` parallel shifted VAW forecasters each at failure probability `δ / m` (`1 ≤ m`, `1 ≤ d`),
Algorithm 3 (OGD + Carathéodory on `polytopicOptimisticSet`), and radial scaling onto
`polytopicPessimisticSet`, with probability at least `1 - 3 * δ` every played action satisfies all
`m` linear constraints simultaneously (`∀ i t, ⟪wStar i, a t ω⟫ - b ≤ 0`) and achieves the
infimized eluder-complexity regret bound. -/
theorem cor_polytopic_algorithm_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℕ mΩ} {d m : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) {T : ℕ} (hT : 1 ≤ T) {b lam D_a D_ℓ B_y δ : ℝ}
    (hb : 0 < b) (hlam : 0 < lam) (hDa : 0 ≤ D_a) (hDℓ : 0 ≤ D_ℓ) (hBy : 0 ≤ B_y)
    (hδ : δ ∈ Set.Ioo 0 1) {X_act A₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hX_closed : IsClosed X_act) (hX_conv : Convex ℝ X_act)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hX_bdd : ∀ a' ∈ X_act, ‖a'‖ ≤ D_a)
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ X_act)
    (hA₀_ball : A₀ ⊆ {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b})
    {wStar : Fin m → EuclideanSpace ℝ (Fin d)} (hwStar : ∀ i, ‖wStar i‖ ≤ 1)
    {a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (zVec : Fin m → ℕ → Ω → ℝ)
    (a_init : EuclideanSpace ℝ (Fin d)) (ha_meas : ∀ t < T, StronglyMeasurable[𝒢 t] (a t))
    (hz_meas : ∀ i, ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zVec i t))
    (ha_bdd : ∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a) (hg_bdd : ∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_ℓ)
    (hz_bdd : ∀ i, ∀ t < T, ∀ ω, |zVec i t ω| ≤ B_y)
    (hmean : ∀ i, ∀ t < T, P[zVec i t | 𝒢 t] =ᵐ[P] fun ω ↦ @inner ℝ _ _ (wStar i) (a t ω) - b)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω)))
    (hW_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ polytopicWidth hm (fun i ↦
      linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t) (a t ω)))
    (hcond_ℓ : ∀ t < T, P[fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω) | ℱ t] =ᵐ[P] fun ω ↦
      ∫ a', @inner ℝ _ _ (g t ω) a'
        ∂(polytopicScaledOracleDist hm T lam D_a D_ℓ B_y b δ X_act a g zVec a_init t ω))
    (hcond_W : ∀ t < T, P[fun ω ↦ polytopicWidth hm (fun i ↦
        linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t) (a t ω) | ℱ t] =ᵐ[P]
      fun ω ↦ ∫ a', polytopicWidth hm (fun i ↦
        linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t) a'
        ∂(polytopicScaledOracleDist hm T lam D_a D_ℓ B_y b δ X_act a g zVec a_init t ω))
    (ha_pess : ∀ t < T, ∀ ω, a t ω ∈ polytopicPessimisticSet X_act
      (fun i ↦ linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t)) :
    let regOR_m := linearVawRegOR d T lam D_a B_y b (δ / m)
    let B_f := D_a + b; let κ_bar := D_ℓ * D_a / b
    1 - 3 * δ ≤ P.real {ω |
      (∀ i : Fin m, ∀ t < T, IsSafeAction (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
        @inner ℝ _ _ (wStar i) p.1 - b) (a t ω) ()) ∧
      cumLoss (linearLoss d Unit) T (a · ω) (fun _ ↦ ()) (g · ω) -
        sInf ((fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) (g · ω)) ''
          {a' ∈ X_act | ∀ i : Fin m, @inner ℝ _ _ (wStar i) a' - b ≤ 0}) ≤
        κ_bar * eluderComplexityBoundBounded (linearActionClassSub X_act b) B_f regOR_m T *
          (m : ℝ) + 2 * D_ℓ * D_a * Real.sqrt T +
          (2 * D_ℓ * D_a + 2 * B_f * κ_bar) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))} := by
  dsimp only; set regOR_m := linearVawRegOR d T lam D_a B_y b (δ / m)
  set B_f := D_a + b; set κ_bar := D_ℓ * D_a / b
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1m : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hδm : δ / m ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hδ.1 hm_pos, (div_lt_one hm_pos).mpr (hδ.2.trans_le h1m)⟩
  let fStar : Fin m → EuclideanSpace ℝ (Fin d) × Unit → ℝ :=
    fun i p ↦ @inner ℝ _ _ (wStar i) p.1 - b
  let F_seq : Ω → ℕ → Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ) := fun ω s i ↦
    if s < T then linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) s
    else unitLinearConstraintClass d b
  let O_seq : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d)) :=
    fun s ω ↦ polytopicOptimisticSet X_act (F_seq ω s)
  let pTilde := linearConstructiveOracleDist O_seq g (ogdStepSize D_a D_ℓ T) a_init
  let p : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun t ω ↦ linearScalingMapping (pTilde t ω) (polytopicPessimisticSet X_act (F_seq ω t))
  have hBf_pos : 0 < B_f := by positivity
  have hκ_nn : 0 ≤ κ_bar := by positivity
  have hreg_nn : 0 ≤ regOR_m := by
    have : 0 ≤ Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have : 0 ≤ Real.log (1 / (δ / m)) := Real.log_nonneg ((one_le_div hδm.1).mpr hδm.2.le)
    dsimp [regOR_m]; rw [linearVawRegOR_def]; positivity
  have hF_unit : ∀ ω s i, F_seq ω s i ⊆ unitLinearConstraintClass d b := fun ω s i ↦ by
    dsimp [F_seq]; split_ifs <;> [exact versionSpace_subset _ _ _ _ _ s; exact Set.Subset.rfl]
  have hF_lt : ∀ t < T, ∀ ω, F_seq ω t = fun i ↦
      linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t := fun t ht ω ↦
    funext fun i ↦ by dsimp [F_seq]; split_ifs; rfl
  have ha_pess_F : ∀ t < T, ∀ ω, a t ω ∈ polytopicPessimisticSet X_act (F_seq ω t) :=
    fun t ht ω ↦ by rw [hF_lt t ht ω]; exact ha_pess t ht ω
  have hW_meas_F : ∀ t < T, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ polytopicWidth hm (F_seq ω t) (a t ω)) := fun t ht ↦ by
    simpa [show (fun ω ↦ polytopicWidth hm (F_seq ω t) (a t ω)) = _ from
      funext fun ω ↦ by rw [hF_lt t ht ω]] using hW_meas t ht
  have ha_X : ∀ t < T, ∀ ω, a t ω ∈ X_act :=
    fun t ht ω ↦ polytopicPessimisticSet_subset X_act (F_seq ω t) (ha_pess_F t ht ω)
  have hF_bdd_on := abs_le_of_mem_unitLinearConstraintClass hb hX_bdd
  let E_OR : Fin m → Set Ω := fun i ↦ {ω | ∑ t ∈ Finset.range T,
    (linearVawZHat lam B_y b (a · ω) (zVec i · ω) t - fStar i (a t ω, ())) ^ 2 ≤ regOR_m}
  have hOR_meas : ∀ i : Fin m, MeasurableSet (E_OR i) := fun i ↦
    measurableSet_le (Finset.measurable_sum _ fun t ht ↦
      ((vaw_shifted_meas lam B_y b ha_meas (hz_meas i) t (Finset.mem_range.mp ht)).sub
        (measurable_fStar_linear (wStar i) b ha_meas t (Finset.mem_range.mp ht))).pow_const 2)
      measurable_const
  have hOR_all : 1 - δ ≤ P.real (⋂ i : Fin m, E_OR i) :=
    measureReal_inter_fintype_ge hm hOR_meas fun i ↦ by
      have h := vaw_shifted_regressionOracle hd hlam hBy hb hδm (hwStar i) ha_meas (hz_meas i)
        ha_bdd (hz_bdd i) (hmean i)
      rwa [satisfiesOnlineRegressionOracle_def] at h
  have hOL : SatisfiesOnlineLearningOracle P (linearLoss d Unit) T δ
      (fun t ω ↦ O_seq t ω) (fun _ _ ↦ ()) g pTilde (2 * D_ℓ * D_a * Real.sqrt T) :=
    satisfiesOnlineLearningOracle_linearConstructiveOracle_sharp P T hδ.1.le O_seq
      (fun _ _ ↦ ()) g a_init hDa hDℓ
      (fun t _ ω ↦ isCompact_polytopicOptimisticSet hX_closed hX_bdd (hF_unit ω t))
      (fun t _ ω a' ha' ↦ hX_bdd a' (polytopicOptimisticSet_subset X_act (F_seq ω t) ha'))
      hg_bdd (fun ω ↦ ⟨0, Set.mem_iInter₂.mpr fun t _ ↦ mem_polytopicOptimisticSet_iff.mpr
        ⟨h0, fun i ↦ zero_mem_optimisticSet_linear hb.le h0 (hF_unit ω t i)⟩⟩)
  let Z : ℕ → Ω → ℝ :=
    fun t ω ↦ @inner ℝ _ _ (g t ω) (a t ω) - κ_bar * polytopicWidth hm (F_seq ω t) (a t ω)
  let M : ℕ → Ω → ℝ := fun t ω ↦ (∫ a', @inner ℝ _ _ (g t ω) a' ∂(p t ω)) -
    κ_bar * (∫ a', polytopicWidth hm (F_seq ω t) a' ∂(p t ω))
  have hW_bdd : ∀ t < T, ∀ ω, polytopicWidth hm (F_seq ω t) (a t ω) ≤ 2 * B_f := fun t ht ω ↦
    Finset.sup'_le _ _ fun i _ ↦ ProbabilityTheory.classWidth_le_two_mul hBf_pos.le
      fun f hf ↦ hF_bdd_on f (hF_unit ω t i hf) (a t ω) (ha_X t ht ω)
  have hZ_bdd : ∀ t < T, ∀ᵐ ω ∂P,
      Z t ω ∈ Set.Icc (-(D_ℓ * D_a) - 2 * B_f * κ_bar) (D_ℓ * D_a) := fun t ht ↦
    Filter.Eventually.of_forall fun ω ↦ by
      obtain ⟨hl1, hl2⟩ := abs_le.mp ((abs_real_inner_le_norm (g t ω) (a t ω)).trans
        (mul_le_mul (hg_bdd t ht ω) (ha_bdd t ht ω) (norm_nonneg _) hDℓ))
      have := polytopicWidth_nonneg hm (F_seq ω t) (a t ω); have := hW_bdd t ht ω
      dsimp [Z]; exact ⟨by nlinarith, by nlinarith⟩
  have hcond_Z : ∀ t < T, P[Z t | ℱ t] =ᵐ[P] M t := fun t ht ↦ by
    have hℓ_int : Integrable (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω)) P :=
      Integrable.of_bound ((hg_meas t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable (D_ℓ * D_a)
        (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).symm ▸
          (abs_real_inner_le_norm (g t ω) (a t ω)).trans
            (mul_le_mul (hg_bdd t ht ω) (ha_bdd t ht ω) (norm_nonneg _) hDℓ))
    have hW_int : Integrable (fun ω ↦ polytopicWidth hm (F_seq ω t) (a t ω)) P :=
      Integrable.of_bound ((hW_meas_F t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable (2 * B_f)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (polytopicWidth_nonneg hm (F_seq ω t) (a t ω))]
          exact hW_bdd t ht ω)
    have hW_eq1 : (fun ω ↦ polytopicWidth hm (F_seq ω t) (a t ω)) = fun ω ↦ polytopicWidth hm
        (fun i ↦ linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t) (a t ω) :=
      funext fun ω ↦ by rw [hF_lt t ht ω]
    filter_upwards [condExp_sub hℓ_int (hW_int.const_mul κ_bar) (ℱ t),
      condExp_smul (m := ℱ t) (μ := P) κ_bar (fun ω ↦ polytopicWidth hm (F_seq ω t) (a t ω)),
      hcond_ℓ t ht, hcond_W t ht] with ω hsub hsm h1 h2
    have h1' : P[fun ω' ↦ @inner ℝ _ _ (g t ω') (a t ω') | ℱ t] ω =
        ∫ a', @inner ℝ _ _ (g t ω) a' ∂(p t ω) := by
      rw [h1, polytopicScaledOracleDist_def]; rfl
    have h2' : P[fun ω' ↦ polytopicWidth hm (F_seq ω' t) (a t ω') | ℱ t] ω =
        ∫ a', polytopicWidth hm (F_seq ω t) a' ∂(p t ω) := by
      rw [hW_eq1, h2, polytopicScaledOracleDist_def]
      dsimp only [p, pTilde, O_seq, F_seq]
      congr 1; funext a'; congr 1; exact (hF_lt t ht ω).symm
    have hsub' : P[Z t | ℱ t] ω = P[fun ω' ↦ @inner ℝ _ _ (g t ω') (a t ω') | ℱ t] ω -
        P[fun ω' ↦ κ_bar * polytopicWidth hm (F_seq ω' t) (a t ω') | ℱ t] ω := hsub
    have hsm' : P[fun ω' ↦ κ_bar * polytopicWidth hm (F_seq ω' t) (a t ω') | ℱ t] ω =
        κ_bar * P[fun ω' ↦ polytopicWidth hm (F_seq ω' t) (a t ω') | ℱ t] ω := hsm
    dsimp [M]; rw [hsub', hsm', h1', h2']
  obtain ⟨E_az, hmeas_az, hprob_az, hle_az⟩ := azuma_sum_sub_condExp_le
    (by nlinarith : -(D_ℓ * D_a) - 2 * B_f * κ_bar ≤ D_ℓ * D_a) hδ
    (fun t ht ↦ (hg_meas t ht).sub ((hW_meas_F t ht).const_mul κ_bar)) hZ_bdd hcond_Z
  rw [satisfiesOnlineLearningOracle_def] at hOL
  have hinter :=
    measureReal_inter₃_ge (MeasurableSet.iInter hOR_meas) hmeas_az hOR_all hOL.2 hprob_az
  refine (by linarith : 1 - 3 * δ ≤ 1 - δ - δ - δ).trans (hinter.trans (measureReal_mono ?_))
  rintro ω ⟨⟨hω_OR, hω_OL⟩, hω_az⟩; simp only [Set.mem_ofPred_eq] at hω_OL ⊢
  have hf_mem : ∀ i : Fin m, ∀ t < T, fStar i ∈ F_seq ω t i := fun i t ht ↦ by
    dsimp [F_seq]; split_ifs
    exact fStar_mem_versionSpace_of_sq_error_le (F₀ := unitLinearConstraintClass d b)
      (mem_unitLinearConstraintClass_iff.mpr ⟨wStar i, hwStar i, fun _ ↦ rfl⟩)
      (Set.mem_iInter.mp hω_OR i) t ht.le
  have hsafe : ∀ i : Fin m, ∀ t < T, IsSafeAction (fStar i) (a t ω) () := fun i t ht ↦
    isSafeAction_iff.mpr (mem_safeSet_iff.mp (pessimisticSet_subset_safeSet (A_set := X_act)
      (hf_mem i t ht) () ((mem_polytopicPessimisticSet_iff.mp (ha_pess_F t ht ω)).2 i))).2
  let S_safe : Set (EuclideanSpace ℝ (Fin d)) :=
    {a' ∈ X_act | ∀ i : Fin m, @inner ℝ _ _ (wStar i) a' - b ≤ 0}
  have hS_ne : S_safe.Nonempty := hA₀_ne.mono fun a' ha' ↦ ⟨hA₀_sub ha', fun i ↦ by
    linarith [(real_inner_le_norm (wStar i) a').trans
      (mul_le_mul (hwStar i) (hA₀_ball ha') (norm_nonneg a') zero_le_one)]⟩
  have hbest_le : sInf ((fun a' ↦ ∑ t ∈ Finset.range T, linearLoss d Unit a' () (g t ω)) ''
        (⋂ t ∈ Finset.range T, O_seq t ω)) ≤
      sInf ((fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) (g · ω)) ''
        S_safe) := by
    refine csInf_le_csInf ⟨(T : ℝ) * -(D_ℓ * D_a), ?_⟩ (hS_ne.image _) ?_
    · rintro _ ⟨a', ha', rfl⟩
      have ha'X := polytopicOptimisticSet_subset X_act (F_seq ω 0)
        (Set.mem_iInter₂.mp ha' 0 (Finset.mem_range.mpr hT))
      calc
        (T : ℝ) * -(D_ℓ * D_a)
          = ∑ _t ∈ Finset.range T, -(D_ℓ * D_a) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range T, linearLoss d Unit a' () (g t ω) :=
            Finset.sum_le_sum fun t ht ↦ by
              rw [linearLoss_apply]
              exact (abs_le.mp ((abs_real_inner_le_norm (g t ω) a').trans
                (mul_le_mul (hg_bdd t (Finset.mem_range.mp ht) ω) (hX_bdd a' ha'X)
                  (norm_nonneg _) hDℓ))).1
    · rw [show (fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) (g · ω)) =
        fun a' ↦ ∑ t ∈ Finset.range T, linearLoss d Unit a' () (g t ω) from
        funext fun a' ↦ fixedActionLoss_def _ _ _ _ _]
      refine Set.image_mono fun a' ⟨haX, hasafe⟩ ↦ Set.mem_iInter₂.mpr fun t ht ↦
        mem_polytopicOptimisticSet_iff.mpr ⟨haX, fun i ↦ safeSet_subset_optimisticSet (L := -B_f)
          (hf_mem i t (Finset.mem_range.mp ht))
          (fun a'' ha'' f hf ↦ (abs_le.mp (hF_bdd_on f (hF_unit ω t i hf) a'' ha'')).1)
          (mem_safeSet_iff.mpr ⟨haX, hasafe i⟩)⟩
  have hstep_sum :
      ∑ t ∈ Finset.range T, ((∫ a', linearLoss d Unit a' () (g t ω) ∂(p t ω)) -
          (∫ a', linearLoss d Unit a' () (g t ω) ∂(pTilde t ω))) ≤
        κ_bar * ∑ t ∈ Finset.range T, ∫ a', polytopicWidth hm (F_seq ω t) a' ∂(p t ω) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    refine polytopic_loss_diff_le_mul_width hm (g t ω) hb hDℓ hDa hX_closed hX_conv h0 hX_bdd
      (fun a₁ _ a₂ _ ↦ by
        rw [linearLoss_apply, linearLoss_apply, ← inner_sub_right]
        exact (abs_real_inner_le_norm (g t ω) (a₁ - a₂)).trans
          (mul_le_mul_of_nonneg_right (hg_bdd t ht' ω) (norm_nonneg _)))
      (hF_unit ω t) (hOL.1 t ht' ω)
  have haz : ∑ t ∈ Finset.range T, (Z t ω - M t ω) ≤
      (2 * D_ℓ * D_a + 2 * B_f * κ_bar) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) := by
    have haz0 := hle_az ω hω_az
    rwa [show D_ℓ * D_a - (-(D_ℓ * D_a) - 2 * B_f * κ_bar) = 2 * D_ℓ * D_a + 2 * B_f * κ_bar by
      ring] at haz0
  have hcum_split : cumLoss (linearLoss d Unit) T (a · ω) (fun _ ↦ ()) (g · ω) =
      (∑ t ∈ Finset.range T, (Z t ω - M t ω)) + (∑ t ∈ Finset.range T,
        ((∫ a', linearLoss d Unit a' () (g t ω) ∂(p t ω)) -
          (∫ a', linearLoss d Unit a' () (g t ω) ∂(pTilde t ω)))) +
      (∑ t ∈ Finset.range T, ∫ a', linearLoss d Unit a' () (g t ω) ∂(pTilde t ω)) +
      κ_bar * (∑ t ∈ Finset.range T, polytopicWidth hm (F_seq ω t) (a t ω)) -
      κ_bar * (∑ t ∈ Finset.range T, ∫ a', polytopicWidth hm (F_seq ω t) a' ∂(p t ω)) := by
    rw [cumLoss_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp [Z, M]; simp only [linearLoss_apply]; ring
  have hpoly_sum : ∑ t ∈ Finset.range T, polytopicWidth hm (F_seq ω t) (a t ω) ≤
      eluderComplexityBoundBounded (linearActionClassSub X_act b) B_f regOR_m T * (m : ℝ) := by
    have h1 : ∑ t ∈ Finset.range T, polytopicWidth hm (F_seq ω t) (a t ω) ≤
        ∑ i : Fin m, ∑ t ∈ Finset.range T, ProbabilityTheory.classWidth
          (linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t)
          (a t ω, ()) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun t ht ↦ by
        rw [hF_lt t (Finset.mem_range.mp ht) ω]; exact polytopicWidth_le_sum hm _ (a t ω)
    have h2 : ∑ i : Fin m, ∑ t ∈ Finset.range T, ProbabilityTheory.classWidth
          (linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t)
          (a t ω, ()) ≤
        ∑ _i : Fin m, eluderComplexityBoundBounded (linearActionClassSub X_act b) B_f regOR_m T :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [show eluderComplexityBoundBounded (linearActionClassSub X_act b) B_f regOR_m T =
            eluderComplexityBoundBounded (linearActionClassSub X_act b) (D_a + |b|) regOR_m T by
          simp only [B_f, abs_of_pos hb]]
        exact sum_versionSpace_width_linear_le_bounded
          (by rw [abs_of_pos hb]; exact hBf_pos) hX_bdd hreg_nn (fun t ht ↦ ha_X t ht ω)
    exact h1.trans (h2.trans_eq (by simp [mul_comm]))
  exact ⟨hsafe, by linarith [mul_le_mul_of_nonneg_left hpoly_sum hκ_nn]⟩

end Papers.arxiv_2403_04033
