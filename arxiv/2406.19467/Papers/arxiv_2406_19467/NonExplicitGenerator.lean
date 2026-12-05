module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Emanuele Viola, "Resilient
   functions: Optimized, simplified, and generalized", arXiv:2406.19467,
   https://arxiv.org/abs/2406.19467. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19467.Defs
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Explicit Sampler and Design Existence (`lem:exists-shifted-sampler-1`)

Formalizes Section 2.1 (`AL_june26.tex`, `arXiv:2406.19467`): probabilistic existence of a
`(2, 1)`-sampler and `⌊w / 2⌋`-design via McDiarmid's bounded-differences inequality.
-/

public section

namespace Papers.arxiv_2406_19467

open Finset
open Cslib.Probability
open Cslib.Probability.PMF
open scoped BigOperators

/-! ### Section 4: Non-Explicit Existence Lemma (`lem:exists-shifted-sampler-1`) -/

/-- **Non-explicit existence lemma (`lem:exists-shifted-sampler-1`, `AL_june26.tex:530-596`)**:
for `2 ≤ w ≤ v`, `3 ≤ u` with `v^2 · 2^(2w) · ln v ≤ u` and design union-bound
`(u v)^2 · 2^w / v^(w - ⌊w/2⌋ + 1) < 1/2`, there exists `G : Fin u → Fin w → Fin v` that is
simultaneously a `(2, 1)`-sampler with constant `6` (in fact `IsSamplerNonzero G 2 1 6` and
`IsSampler G 2 1 6`) and a `⌊w / 2⌋`-design. -/
theorem lem_exists_shifted_sampler {u v w : ℕ}
    (hw : 2 ≤ w) (hwv : w ≤ v) (hu3 : 3 ≤ u)
    (hu_lo : (v : ℝ) ^ 2 * (2 : ℝ) ^ (2 * w) * Real.log (v : ℝ) ≤ (u : ℝ))
    (hdes_small : ((u : ℝ) * (v : ℝ)) ^ 2 * (2 : ℝ) ^ w / (v : ℝ) ^ (w - w / 2 + 1) < 1 / 2) :
    ∃ G : Fin u → Fin w → Fin v,
      IsSamplerNonzero G 2 1 6 ∧ IsSampler G 2 1 6 ∧ IsDesign G ((w / 2 : ℕ) : ℝ) := by
  have hv2 : 2 ≤ v := by omega
  have hv_pos : 0 < v := by omega
  have hu_pos : 0 < u := by omega
  have : NeZero v := ⟨hv_pos.ne'⟩
  have : Nonempty (Fin v) := ⟨⟨0, hv_pos⟩⟩
  have : Nonempty (Fin w → Fin v) := ⟨fun _ => ⟨0, hv_pos⟩⟩
  let P_row : PMF (Fin w → Fin v) := uniformOfFintype (Fin w → Fin v)
  let P_G : PMF (Fin u → Fin w → Fin v) := Cslib.Probability.PMF.pi (fun _ : Fin u => P_row)
  -- Helper: weight of a binary family `f : Fin w → Fin v → Bool`
  let wt : (Fin w → Fin v → Bool) → ℕ := fun f =>
    #(Finset.univ.filter fun p : Fin w × Fin v => f p.1 p.2 = true)
  have hmean_wt : ∀ f : Fin w → Fin v → Bool, coordMean f = (wt f : ℝ) / (v : ℝ) := by
    intro f
    rw [coordMean_eq_sum_card_div]
    congr 1
    have hcard : wt f = ∑ k : Fin w, #(Finset.univ.filter fun r : Fin v => f k r = true) := by
      simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
    exact_mod_cast hcard.symm
  -- Bad event 1: failure of the nonzero sampler property for some `f` with `1 ≤ wt f ≤ v / 2`
  let badSampOf : (Fin w → Fin v → Bool) → Set (Fin u → Fin w → Fin v) := fun f =>
    {G | 6 * (1 : ℝ) * 2 * coordMean f <
      𝔼 i : Fin u, if coordSum f (G i) ≠ 0 then (2 : ℝ) ^ coordSum f (G i) else 0}
  -- Wait: for `wt f = 0`, `coordSum f _ = 0` so `badSampOf f = ∅`!
  -- Also for any `f` with `coordMean f ≤ 1 / (2 * 1 * ln u)`, since `ln u ≥ ln 3 > 1`,
  -- `coordMean f ≤ 1 / 2`, hence `wt f ≤ v / 2`!
  have hlnu_gt1 : 1 < Real.log (u : ℝ) := by
    have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hu_gt : Real.exp 1 < (u : ℝ) := h3.trans_le (by exact_mod_cast hu3)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hu_gt
  have hbadSamp_f : ∀ f : Fin w → Fin v → Bool, 1 ≤ wt f → 2 * wt f ≤ v →
      (P_G.toOuterMeasure (badSampOf f)).toReal ≤ (v : ℝ) ^ (-8 * ((wt f : ℝ) ^ 2)) := by
    intro f hwt1 hwt2
    set t : ℕ := wt f
    set μ : ℝ := coordMean f
    have hμ_eq : μ = (t : ℝ) / (v : ℝ) := hmean_wt f
    have hμ_nn : 0 ≤ μ := coordMean_nonneg f
    have h2μ : 2 * μ ≤ 1 := by
      rw [hμ_eq]
      have : (2 * t : ℝ) ≤ (v : ℝ) := by exact_mod_cast hwt2
      rw [mul_div_assoc', div_le_one (by positivity)]; linarith
    let score : (Fin w → Fin v) → ℝ := fun y =>
      if coordSum f y ≠ 0 then (2 : ℝ) ^ coordSum f y else 0
    let S_f : (Fin u → Fin w → Fin v) → ℝ := fun G => ∑ i : Fin u, score (G i)
    have hscore_bd : ∀ y : Fin w → Fin v, 0 ≤ score y ∧ score y ≤ (2 : ℝ) ^ w := by
      intro y
      dsimp only [score]
      split_ifs
      · refine ⟨by positivity, pow_le_pow_right₀ (by norm_num) ?_⟩
        calc coordSum f y = ∑ k : Fin w, (f k (y k)).toNat := rfl
          _ ≤ ∑ _k : Fin w, 1 := Finset.sum_le_sum fun k _ => by cases f k (y k) <;> simp
          _ = w := by simp
      · exact ⟨le_rfl, by positivity⟩
    have hbd : HasBoundedDifferences S_f (fun _ : Fin u => (2 : ℝ) ^ w) :=
      hasBoundedDifferences_sum fun _ a b => by
        rw [abs_le]
        constructor <;>
          linarith [(hscore_bd a).1, (hscore_bd a).2, (hscore_bd b).1, (hscore_bd b).2]
    -- Mean bound `𝔼_G [S_f G] ≤ 4 * u * μ` via `fact_nonzero_to_zero`
    have hmean_row : ∑ y : Fin w → Fin v, (P_row y).toReal * score y ≤ 4 * μ := by
      have hpi_eq :
          P_row = Cslib.Probability.PMF.pi (fun _ : Fin w => uniformOfFintype (Fin v)) := by
        ext y
        simp only [P_row, uniformOfFintype_apply, pi_apply, Fintype.card_fun, Fintype.card_fin,
          Finset.prod_const, Finset.card_univ]
        rw [Nat.cast_pow, ENNReal.inv_pow]
      rw [hpi_eq]
      have hμ_sum : ∑ k : Fin w, ∑ a : Fin v,
          (uniformOfFintype (Fin v) a).toReal * ((f k a).toNat : ℝ) = μ := by
        rw [show μ = coordMean f from rfl, coordMean_eq_sum_expect]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul _
      have hfact := fact_nonzero_to_zero (p := fun _ : Fin w => uniformOfFintype (Fin v))
        f (α := 2) (by norm_num) (by rw [hμ_sum]; linarith)
      refine le_trans (le_of_eq ?_) (hfact.2.trans_eq (by rw [hμ_sum]; ring))
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [score]
      rw [coordSum_eq_sum]
    have hmean_S : ∑ G : Fin u → Fin w → Fin v, (P_G G).toReal * S_f G ≤ 4 * (u : ℝ) * μ := by
      simp only [S_f]
      rw [Cslib.Probability.PMF.sum_pi_mul_sum]
      calc (∑ _i : Fin u, ∑ y : Fin w → Fin v, (P_row y).toReal * score y)
          ≤ ∑ _i : Fin u, (4 * μ) := Finset.sum_le_sum fun _ _ => hmean_row
        _ = 4 * (u : ℝ) * μ := by simp; ring
    -- Apply McDiarmid's inequality with `ε = 8 * u * μ` (`4 u μ + 8 u μ = 12 u μ`)
    have hsub_ev : badSampOf f ⊆
        {G | (∑ H, (P_G H).toReal * S_f H) + 8 * (u : ℝ) * μ ≤ S_f G} := by
      intro G hG
      simp only [badSampOf, Set.mem_ofPred_eq] at hG
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin] at hG
      have hS_gt : 12 * (u : ℝ) * μ < S_f G := by
        have h1 : 6 * (1 : ℝ) * 2 * μ * (u : ℝ) < S_f G :=
          (lt_div_iff₀ (by positivity)).mp hG
        linarith
      simp only [Set.mem_ofPred_eq]
      linarith
    have hmcd := hbd.pi_ge_mean_add (fun _ : Fin u => P_row) (ε := 8 * (u : ℝ) * μ) (by positivity)
    have hmono : (P_G.toOuterMeasure (badSampOf f)).toReal ≤
        (P_G.toOuterMeasure {G | (∑ H, (P_G H).toReal * S_f H) + 8 * (u : ℝ) * μ ≤ S_f G}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub_ev)
    refine (hmono.trans hmcd).trans ?_
    have hdenom : ∑ _i : Fin u, ((2 : ℝ) ^ w) ^ 2 = (u : ℝ) * (2 : ℝ) ^ (2 * w) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← pow_mul, mul_comm w 2]
    rw [hdenom]
    have hexp_le : -2 * (8 * (u : ℝ) * μ) ^ 2 / ((u : ℝ) * (2 : ℝ) ^ (2 * w)) ≤
        -8 * (t : ℝ) ^ 2 * Real.log (v : ℝ) := by
      rw [hμ_eq]
      have hu_ne : (u : ℝ) ≠ 0 := by positivity
      have hv_ne : (v : ℝ) ≠ 0 := by positivity
      have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * w) := by positivity
      have hlhs : -2 * (8 * (u : ℝ) * ((t : ℝ) / (v : ℝ))) ^ 2 / ((u : ℝ) * (2 : ℝ) ^ (2 * w)) =
          -(128 * (u : ℝ) * (t : ℝ) ^ 2) / ((v : ℝ) ^ 2 * (2 : ℝ) ^ (2 * w)) := by
        field_simp [hu_ne, hv_ne, h2w_pos.ne']; ring
      rw [hlhs, div_le_iff₀ (by positivity)]
      have ht2 : 0 ≤ (t : ℝ) ^ 2 := sq_nonneg _
      have hlogv_nn : 0 ≤ Real.log (v : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ v))
      nlinarith [hu_lo]
    calc Real.exp (-2 * (8 * (u : ℝ) * μ) ^ 2 / ((u : ℝ) * (2 : ℝ) ^ (2 * w)))
        ≤ Real.exp (-8 * (t : ℝ) ^ 2 * Real.log (v : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = (v : ℝ) ^ (-8 * (t : ℝ) ^ 2) := by
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < v)]; congr 1; ring
  -- Union bound over all `f` with `1 ≤ wt f ≤ v / 2`
  let F_all : Finset (Fin w → Fin v → Bool) := Finset.univ.filter fun f => 1 ≤ wt f ∧ 2 * wt f ≤ v
  have hbadSamp_sum :
      ∑ f ∈ F_all, (P_G.toOuterMeasure (badSampOf f)).toReal < 1 / 2 := by
    let slice : ℕ → Finset (Fin w → Fin v → Bool) := fun t => Finset.univ.filter fun f => wt f = t
    have hF_sub : F_all ⊆ (Finset.Icc 1 (v / 2)).biUnion slice := by
      intro f hf
      simp only [F_all, mem_filter, mem_univ, true_and] at hf
      simp only [mem_biUnion, mem_Icc, slice, mem_filter, mem_univ, true_and]
      exact ⟨wt f, ⟨hf.1, by omega⟩, rfl⟩
    have hslice_card : ∀ t : ℕ, #(slice t) ≤ (v : ℕ) ^ (2 * t) := by
      intro t
      have hbij : #(slice t) = #((Finset.univ : Finset (Fin w × Fin v)).powersetCard t) := by
        refine Finset.card_bij
          (fun f _ => Finset.univ.filter fun p : Fin w × Fin v => f p.1 p.2 = true) ?_ ?_ ?_
        · intro f hf
          simp only [slice, mem_filter, mem_univ, true_and] at hf
          simp only [mem_powersetCard, subset_univ, true_and]
          exact hf
        · intro f1 _ f2 _ hEq
          funext k r
          have hmem : (k, r) ∈ (Finset.univ.filter fun p : Fin w × Fin v => f1 p.1 p.2 = true) ↔
              (k, r) ∈ (Finset.univ.filter fun p : Fin w × Fin v => f2 p.1 p.2 = true) := by
            rw [hEq]
          simp only [mem_filter, mem_univ, true_and] at hmem
          cases h1 : f1 k r <;> cases h2 : f2 k r <;> simp_all
        · intro S hS
          simp only [mem_powersetCard, subset_univ, true_and] at hS
          refine ⟨fun k r => decide ((k, r) ∈ S), ?_, ?_⟩
          · simp only [slice, mem_filter, mem_univ, true_and, wt]
            have : (Finset.univ.filter fun p : Fin w × Fin v => decide (p ∈ S) = true) = S := by
              ext p; simp
            rw [this, hS]
          · ext p; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      calc Nat.choose (w * v) t ≤ (w * v) ^ t := Nat.choose_le_pow _ _
        _ ≤ (v * v) ^ t := Nat.pow_le_pow_left (Nat.mul_le_mul_right v hwv) t
        _ = v ^ (2 * t) := by rw [← sq, ← pow_mul]
    have hsum_slice : ∀ t ∈ Finset.Icc 1 (v / 2),
        ∑ f ∈ slice t, (P_G.toOuterMeasure (badSampOf f)).toReal ≤ ((v : ℝ) ^ 6)⁻¹ ^ t := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have ht2 : 2 * t ≤ v := by have := (Finset.mem_Icc.mp ht).2; omega
      calc ∑ f ∈ slice t, (P_G.toOuterMeasure (badSampOf f)).toReal
          ≤ ∑ _f ∈ slice t, (v : ℝ) ^ (-8 * (t : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun f hf => ?_
            have hwt : wt f = t := (Finset.mem_filter.mp hf).2
            simpa only [hwt] using hbadSamp_f f (by omega) (by omega)
        _ = (#(slice t) : ℝ) * (v : ℝ) ^ (-8 * (t : ℝ) ^ 2) := by simp
        _ ≤ ((v : ℝ) ^ (2 * t)) * (v : ℝ) ^ (-8 * (t : ℝ) ^ 2) := by
            gcongr; exact_mod_cast hslice_card t
        _ = (v : ℝ) ^ ((2 * t : ℝ) + (-8 * (t : ℝ) ^ 2)) := by
            rw [← Real.rpow_natCast (v : ℝ) (2 * t), ← Real.rpow_add (by positivity)]
            push_cast; rfl
        _ ≤ (v : ℝ) ^ (-(6 * (t : ℝ))) := by
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ v)) ?_
            have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
            nlinarith
        _ = ((v : ℝ) ^ 6)⁻¹ ^ t := by
            rw [inv_pow, ← pow_mul, ← Real.rpow_natCast (v : ℝ) (6 * t),
              ← Real.rpow_neg (by positivity)]
            push_cast; ring_nf
    have hgeom : ∑ t ∈ Finset.Icc 1 (v / 2), (((v : ℝ) ^ 6)⁻¹) ^ t < 1 / 2 := by
      set r0 : ℝ := ((v : ℝ) ^ 6)⁻¹
      have hr0_nn : 0 ≤ r0 := by positivity
      have hr0_le : r0 ≤ 1 / 64 := by
        dsimp only [r0]
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        have : (2 : ℝ) ^ 6 ≤ (v : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hv2) 6
        norm_num at this ⊢; linarith
      have hterm_le :
          ∀ t ∈ Finset.Icc 1 (v / 2), r0 ^ t ≤ (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ (t - 1) := by
        intro t ht
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ']
        have hr0_half : r0 ≤ 1 / 2 := by linarith
        exact mul_le_mul hr0_le (pow_le_pow_left₀ hr0_nn hr0_half _) (by positivity) (by norm_num)
      calc ∑ t ∈ Finset.Icc 1 (v / 2), r0 ^ t
          ≤ ∑ t ∈ Finset.Icc 1 (v / 2), (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ (t - 1) :=
            Finset.sum_le_sum hterm_le
        _ = (1 / 64 : ℝ) * ∑ t ∈ Finset.Icc 1 (v / 2), (1 / 2 : ℝ) ^ (t - 1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 64 : ℝ) * 2 := by
            gcongr
            have hshift : ∑ t ∈ Finset.Icc 1 (v / 2), (1 / 2 : ℝ) ^ (t - 1) =
                ∑ k ∈ Finset.range (v / 2), (1 / 2 : ℝ) ^ k := by
              refine Finset.sum_nbij (fun t => t - 1) ?_ ?_ ?_ ?_
              · intro t ht; simp only [mem_Icc, mem_range] at ht ⊢; omega
              · intro a ha b hb h
                dsimp only at h; simp only [Finset.mem_coe, mem_Icc] at ha hb; omega
              · intro k hk; simp only [Finset.mem_coe, mem_range] at hk
                exact ⟨k + 1, by simp only [Finset.mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
              · intro t _; rfl
            rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (v / 2) := by positivity
            have hdiv : ((1 / 2 : ℝ) ^ (v / 2) - 1) / (1 / 2 - 1) =
                2 - 2 * (1 / 2 : ℝ) ^ (v / 2) := by ring
            linarith
        _ < 1 / 2 := by norm_num
    have hdisj_slice : Set.PairwiseDisjoint (↑(Finset.Icc 1 (v / 2)) : Set ℕ) slice := by
      intro t1 _ t2 _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    calc ∑ f ∈ F_all, (P_G.toOuterMeasure (badSampOf f)).toReal
        ≤ ∑ f ∈ (Finset.Icc 1 (v / 2)).biUnion slice, (P_G.toOuterMeasure (badSampOf f)).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ => ENNReal.toReal_nonneg
      _ = ∑ t ∈ Finset.Icc 1 (v / 2), ∑ f ∈ slice t, (P_G.toOuterMeasure (badSampOf f)).toReal :=
          Finset.sum_biUnion hdisj_slice
      _ ≤ ∑ t ∈ Finset.Icc 1 (v / 2), (((v : ℝ) ^ 6)⁻¹) ^ t := Finset.sum_le_sum hsum_slice
      _ < 1 / 2 := hgeom
  -- Bad event 2: failure of `(w / 2)`-design on some distinct pair `i ≠ i'` and shifts `j, j'`
  set m : ℕ := w - w / 2 + 1
  have hm_le : m ≤ w := by omega
  let badDesPairs := (Finset.univ : Finset ((Fin u × Fin u) × (Fin v × Fin v))).filter
    fun p => p.1.1 ≠ p.1.2
  let badDesOf : ((Fin u × Fin u) × (Fin v × Fin v)) → Set (Fin u → Fin w → Fin v) := fun p =>
    {G | m ≤ #(shiftedSet (G p.1.1) p.2.1 ∩ shiftedSet (G p.1.2) p.2.2)}
  have hbadDes_pair : ∀ p ∈ badDesPairs,
      (P_G.toOuterMeasure (badDesOf p)).toReal ≤ (2 : ℝ) ^ w / (v : ℝ) ^ m := by
    intro ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩ hp
    have hne : i1 ≠ i2 := (Finset.mem_filter.mp hp).2
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    -- Bound the indicator `m ≤ |S(G i1, j1) ∩ S(G i2, j2)|` by the sum over `m`-subsets `T ⊆ Fin w`
    have hpt : ∀ G : Fin u → Fin w → Fin v,
        (if G ∈ badDesOf ((i1, i2), (j1, j2)) then (1 : ℝ) else 0) ≤
          ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard m,
            if ∀ k ∈ T, shiftedRow (G i1 k) j1 = shiftedRow (G i2 k) j2 then (1 : ℝ) else 0 := by
      intro G
      by_cases hG : G ∈ badDesOf ((i1, i2), (j1, j2))
      · rw [ite_eq_left hG]
        set Mset : Finset (Fin w) := Finset.univ.filter fun k =>
          shiftedRow (G i1 k) j1 = shiftedRow (G i2 k) j2
        have hMcard : m ≤ #Mset := by
          simp only [badDesOf, Set.mem_ofPred_eq, card_inter_shiftedSet_shiftedSet,
            Finset.sum_boole, Nat.cast_id] at hG
          exact hG
        obtain ⟨T0, hT0sub, hT0card⟩ := Finset.exists_subset_card_eq hMcard
        have hT0mem : T0 ∈ (Finset.univ : Finset (Fin w)).powersetCard m :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT0card⟩
        have hT0hit : ∀ k ∈ T0, shiftedRow (G i1 k) j1 = shiftedRow (G i2 k) j2 := fun k hk =>
          (Finset.mem_filter.mp (hT0sub hk)).2
        calc (1 : ℝ) = if ∀ k ∈ T0, shiftedRow (G i1 k) j1 = shiftedRow (G i2 k) j2 then 1 else 0 :=
              (ite_eq_left hT0hit).symm
          _ ≤ _ := Finset.single_le_sum
              (f := fun T =>
                if ∀ k ∈ T, shiftedRow (G i1 k) j1 = shiftedRow (G i2 k) j2
                  then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hT0mem
      · rw [ite_eq_right hG]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hsum_le :
        ∑ G, (P_G G).toReal * (if G ∈ badDesOf ((i1, i2), (j1, j2)) then (1 : ℝ) else 0) ≤
          ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard m,
            ∑ G, (P_G G).toReal *
              (if ∀ k ∈ T, shiftedRow (G i1 k) j1 = shiftedRow (G i2 k) j2
                then (1 : ℝ) else 0) := by
      calc _ ≤ ∑ G, (P_G G).toReal *
              ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard m,
                if ∀ k ∈ T, shiftedRow (G i1 k) j1 = shiftedRow (G i2 k) j2 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (hpt G) ENNReal.toReal_nonneg
        _ = _ := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    -- For each `T` of size `m`, `i1 ≠ i2`, so resampling `G i1` gives probability `v^(-m)`
    have hT_prob : ∀ T ∈ (Finset.univ : Finset (Fin w)).powersetCard m,
        ∑ G, (P_G G).toReal *
            (if ∀ k ∈ T, shiftedRow (G i1 k) j1 = shiftedRow (G i2 k) j2 then (1 : ℝ) else 0) =
          1 / (v : ℝ) ^ m := by
      intro T hT
      have hTcard : #T = m := (Finset.mem_powersetCard.mp hT).2
      -- Switch to `𝔼 G` via `sum_pi_uniformOfFintype_toReal_mul`
      rw [Cslib.Probability.PMF.sum_pi_uniformOfFintype_toReal_mul]
      -- Condition on all coordinates except `i1` using `Fintype.expect_expect_update`
      rw [← Fintype.expect_expect_update (i := i1)
        (F := fun G : Fin u → Fin w → Fin v =>
          if ∀ k ∈ T, shiftedRow (G i1 k) j1 = shiftedRow (G i2 k) j2 then (1 : ℝ) else 0)]
      have hinner : ∀ G : Fin u → Fin w → Fin v,
          (𝔼 y : Fin w → Fin v,
            if ∀ k ∈ T, shiftedRow (Function.update G i1 y i1 k) j1 =
                shiftedRow (Function.update G i1 y i2 k) j2 then (1 : ℝ) else 0) =
            1 / (v : ℝ) ^ m := by
        intro G
        simp only [Function.update_self, Function.update_of_ne hne.symm]
        let target : Fin w → Fin v := fun k => unshiftedRow j1 (shiftedRow (G i2 k) j2)
        have hiff : ∀ y : Fin w → Fin v,
            (∀ k ∈ T, shiftedRow (y k) j1 = shiftedRow (G i2 k) j2) ↔
              ∀ k ∈ T, y k = target k := fun y => forall₂_congr fun k _ => by
          constructor
          · intro h
            have h1 : shiftedRow j1 (y k) = shiftedRow (G i2 k) j2 := by
              rw [shiftedRow_comm, h]
            have h2 := congrArg (unshiftedRow j1) h1
            rwa [unshiftedRow_shiftedRow] at h2
          · intro h
            rw [h]
            have h1 : shiftedRow j1 (target k) = shiftedRow (G i2 k) j2 :=
              shiftedRow_unshiftedRow j1 _
            rw [shiftedRow_comm, h1]
        have hrew : (𝔼 y : Fin w → Fin v,
            if ∀ k ∈ T, shiftedRow (y k) j1 = shiftedRow (G i2 k) j2 then (1 : ℝ) else 0) =
            𝔼 y : Fin w → Fin v, if ∀ k ∈ T, y k = target k then (1 : ℝ) else 0 :=
          expect_congr rfl fun y _ => by simp only [hiff y]
        rw [hrew, Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
        let A : Fin w → Finset (Fin v) := fun k => if k ∈ T then {target k} else Finset.univ
        have hfilt : (Finset.univ.filter fun y : Fin w → Fin v => ∀ k ∈ T, y k = target k) =
            Fintype.piFinset A := by
          ext y
          simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, A]
          refine forall_congr' fun k => by by_cases hk : k ∈ T <;> simp [hk]
        rw [hfilt, Fintype.card_piFinset]
        have hcard_prod : (∏ k : Fin w, #(A k)) = v ^ (w - m) := by
          have h1 : (∏ k : Fin w, #(A k)) =
              ∏ k ∈ (Finset.univ : Finset (Fin w)).filter (fun k => k ∉ T), v := by
            rw [← Finset.prod_subset (Finset.filter_subset (fun k : Fin w => k ∉ T) Finset.univ)]
            · refine Finset.prod_congr rfl fun k hk => ?_
              simp [A, (Finset.mem_filter.mp hk).2]
            · intro k _ hk
              have hmem : k ∈ T := by
                simp only [mem_filter, mem_univ, true_and, not_not] at hk; exact hk
              simp [A, hmem]
          rw [h1, Finset.prod_const]
          congr 1
          have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w)))
            (p := fun k => k ∈ T)
          have hmemT : #((Finset.univ : Finset (Fin w)).filter fun k => k ∈ T) = #T := by
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hmemT, hTcard, Finset.card_univ, Fintype.card_fin] at hadd
          omega
        rw [hcard_prod]
        push_cast
        have hv_ne : (v : ℝ) ≠ 0 := by positivity
        rw [div_eq_div_iff (pow_ne_zero _ hv_ne) (pow_ne_zero _ hv_ne), one_mul,
          ← pow_add, Nat.sub_add_cancel hm_le]
      simp_rw [hinner]
      exact Fintype.expect_const _
    refine hsum_le.trans ?_
    rw [Finset.sum_congr rfl hT_prob, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hchoose_le : (Nat.choose w m : ℝ) ≤ (2 : ℝ) ^ w := by
      have hsum := Nat.sum_range_choose w
      have hmem : m ∈ Finset.range (w + 1) := Finset.mem_range.mpr (by omega)
      have hle : Nat.choose w m ≤ 2 ^ w :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans_eq hsum
      exact_mod_cast hle
    calc (Nat.choose w m : ℝ) * (1 / (v : ℝ) ^ m)
        ≤ (2 : ℝ) ^ w * (1 / (v : ℝ) ^ m) := by gcongr
      _ = (2 : ℝ) ^ w / (v : ℝ) ^ m := by ring
  have hbadDes_sum :
      ∑ p ∈ badDesPairs, (P_G.toOuterMeasure (badDesOf p)).toReal < 1 / 2 := by
    have hcard_le : (#badDesPairs : ℝ) ≤ ((u : ℝ) * (v : ℝ)) ^ 2 := by
      have hle : #badDesPairs ≤ (u * v) ^ 2 := by
        calc #badDesPairs ≤ #(Finset.univ : Finset ((Fin u × Fin u) × (Fin v × Fin v))) :=
              Finset.card_filter_le _ _
          _ = u * u * (v * v) := by simp [Fintype.card_prod]
          _ = (u * v) ^ 2 := by ring
      exact_mod_cast hle
    calc ∑ p ∈ badDesPairs, (P_G.toOuterMeasure (badDesOf p)).toReal
        ≤ ∑ _p ∈ badDesPairs, (2 : ℝ) ^ w / (v : ℝ) ^ m := Finset.sum_le_sum hbadDes_pair
      _ = (#badDesPairs : ℝ) * ((2 : ℝ) ^ w / (v : ℝ) ^ m) := by simp
      _ ≤ ((u : ℝ) * (v : ℝ)) ^ 2 * ((2 : ℝ) ^ w / (v : ℝ) ^ m) := by gcongr
      _ = ((u : ℝ) * (v : ℝ)) ^ 2 * (2 : ℝ) ^ w / (v : ℝ) ^ m := by ring
      _ < 1 / 2 := hdes_small
  -- Combine both bad events via the probabilistic method (`∑ P_G(G) * (1_{bad}) < 1`)
  let isBad : (Fin u → Fin w → Fin v) → Prop := fun G =>
    (∃ f ∈ F_all, G ∈ badSampOf f) ∨ (∃ p ∈ badDesPairs, G ∈ badDesOf p)
  have hbad_lt_one :
      ∑ G : Fin u → Fin w → Fin v, (P_G G).toReal * (if isBad G then (1 : ℝ) else 0) < 1 := by
    have hpt : ∀ G : Fin u → Fin w → Fin v,
        (if isBad G then (1 : ℝ) else 0) ≤
          (∑ f ∈ F_all, if G ∈ badSampOf f then (1 : ℝ) else 0) +
          (∑ p ∈ badDesPairs, if G ∈ badDesOf p then (1 : ℝ) else 0) := by
      intro G
      by_cases hG : isBad G
      · rw [ite_eq_left hG]
        rcases hG with ⟨f, hf, hGf⟩ | ⟨p, hp, hGp⟩
        · have h1 : (1 : ℝ) ≤ ∑ f' ∈ F_all, if G ∈ badSampOf f' then (1 : ℝ) else 0 :=
            (ite_eq_left hGf).symm.trans_le
              (Finset.single_le_sum (f := fun f' => if G ∈ badSampOf f' then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hf)
          have h2 : 0 ≤ ∑ p' ∈ badDesPairs, if G ∈ badDesOf p' then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          linarith
        · have h1 : 0 ≤ ∑ f' ∈ F_all, if G ∈ badSampOf f' then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have h2 : (1 : ℝ) ≤ ∑ p' ∈ badDesPairs, if G ∈ badDesOf p' then (1 : ℝ) else 0 :=
            (ite_eq_left hGp).symm.trans_le
              (Finset.single_le_sum (f := fun p' => if G ∈ badDesOf p' then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hp)
          linarith
      · rw [ite_eq_right hG]
        exact add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have hsum_le :
        ∑ G, (P_G G).toReal * (if isBad G then (1 : ℝ) else 0) ≤
          (∑ f ∈ F_all, (P_G.toOuterMeasure (badSampOf f)).toReal) +
          (∑ p ∈ badDesPairs, (P_G.toOuterMeasure (badDesOf p)).toReal) := by
      calc _ ≤ ∑ G, (P_G G).toReal *
              ((∑ f ∈ F_all, if G ∈ badSampOf f then (1 : ℝ) else 0) +
               (∑ p ∈ badDesPairs, if G ∈ badDesOf p then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (hpt G) ENNReal.toReal_nonneg
        _ = (∑ G, (P_G G).toReal * ∑ f ∈ F_all, if G ∈ badSampOf f then (1 : ℝ) else 0) +
            (∑ G, (P_G G).toReal * ∑ p ∈ badDesPairs, if G ∈ badDesOf p then (1 : ℝ) else 0) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ = (∑ f ∈ F_all, ∑ G, (P_G G).toReal * if G ∈ badSampOf f then (1 : ℝ) else 0) +
            (∑ p ∈ badDesPairs, ∑ G, (P_G G).toReal * if G ∈ badDesOf p then (1 : ℝ) else 0) := by
            congr 1 <;> (simp_rw [Finset.mul_sum]; exact Finset.sum_comm)
        _ = _ := by
            congr 1 <;> refine Finset.sum_congr rfl fun _ _ =>
              (Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite P_G _).symm
    linarith
  have hexists : ∃ G : Fin u → Fin w → Fin v, ¬isBad G := by
    by_contra hall
    push Not at hall
    have h1 :
        ∑ G : Fin u → Fin w → Fin v, (P_G G).toReal * (if isBad G then (1 : ℝ) else 0) = 1 := by
      have : ∀ G, (P_G G).toReal * (if isBad G then (1 : ℝ) else 0) = (P_G G).toReal := fun G => by
        rw [ite_eq_left (hall G), mul_one]
      simp_rw [this]
      exact Cslib.Probability.PMF.sum_toReal P_G
    linarith
  obtain ⟨G, hG⟩ := hexists
  have hG_samp : IsSamplerNonzero G 2 1 6 := by
    intro f hμ
    rcases Nat.eq_zero_or_pos (wt f) with h0 | hpos
    · have hf0 : ∀ k r, f k r = false := by
        intro k r
        by_contra hne
        have ht : f k r = true := by cases h : f k r <;> simp_all
        have hmem : (k, r) ∈ Finset.univ.filter fun p : Fin w × Fin v => f p.1 p.2 = true := by
          simp [ht]
        have : 0 < wt f := Finset.card_pos.mpr ⟨(k, r), hmem⟩
        omega
      have hcs0 : ∀ y, coordSum f y = 0 := fun y => coordSum_eq_zero_of_eq_false hf0 y
      simp only [hcs0, ne_eq, not_true_eq_false, ↓reduceIte, Finset.expect_const_zero]
      have hμ0 := coordMean_nonneg f
      positivity
    · have hwt2 : 2 * wt f ≤ v := by
        have hhalf : coordMean f ≤ 1 / 2 := by
          refine hμ.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        rw [hmean_wt f, div_le_iff₀ (by positivity)] at hhalf
        have : (2 * wt f : ℝ) ≤ (v : ℝ) := by linarith
        exact_mod_cast this
      have hfmem : f ∈ F_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hwt2⟩
      have hnotbad : G ∉ badSampOf f := fun h => hG (Or.inl ⟨f, hfmem, h⟩)
      simp only [badSampOf, Set.mem_ofPred_eq, not_lt] at hnotbad
      exact hnotbad
  have hG_des : IsDesign G ((w / 2 : ℕ) : ℝ) := by
    intro i1 i2 j1 j2 hne
    by_cases hi : i1 = i2
    · subst hi
      have hj : j1 ≠ j2 := fun h => hne (Prod.ext rfl h)
      have hdisj := disjoint_shiftedSet (G i1) hj
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, Nat.cast_zero]
      have : (w / 2 : ℕ) ≤ w := Nat.div_le_self w 2
      have : ((w / 2 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast this
      linarith
    · have hpmem : ((i1, i2), (j1, j2)) ∈ badDesPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hnotbad : G ∉ badDesOf ((i1, i2), (j1, j2)) := fun h => hG (Or.inr ⟨_, hpmem, h⟩)
      simp only [badDesOf, Set.mem_ofPred_eq, not_le] at hnotbad
      have hle_nat : #(shiftedSet (G i1) j1 ∩ shiftedSet (G i2) j2) ≤ w - w / 2 := by omega
      have hle_real :
          (#(shiftedSet (G i1) j1 ∩ shiftedSet (G i2) j2) : ℝ) ≤ ((w - w / 2 : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      have hsub_cast : ((w - w / 2 : ℕ) : ℝ) = (w : ℝ) - ((w / 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.div_le_self w 2)]
      linarith
  exact ⟨G, hG_samp, hG_samp.to_isSampler hu_pos, hG_des⟩

end Papers.arxiv_2406_19467
