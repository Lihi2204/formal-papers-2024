module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Günter Rote, Moritz Rüber, Morteza
   Saghafian, "Grid Peeling of Parabolas", arXiv:2402.15787 (v1),
   https://arxiv.org/abs/2402.15787v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15787.PredictedPeel

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2402_15787.SymmetryAndPeriod

/-!
# Exact Peeling Dynamics and Periodicity of the Grid Parabola

Exact identification of the iterated peeled integer epigraph of `gridParabolaInt t` with
`predEpigraph t m`, formalization of Observation 2, Lemma 5, Proposition 4, and Theorem 2
(reproduction after `t` steps for odd `t` and `t + 1` steps for even `t`), and the exact
average vertical speed `1 / (2 * (t / 2) + 1)` of `gridParabolaInt t`.

## Main declarations

* `Papers.arxiv_2402_15787.peelStep_predEpigraph`,
  `Papers.arxiv_2402_15787.peelIter_gridEpigraph_gridParabolaInt_eq_predEpigraph`:
  exact equivalence `peelIter m (gridEpigraph (gridParabolaInt t)) = predEpigraph t m`.
* `Papers.arxiv_2402_15787.obs_simpleproperties`:
  Observation 2 describing supporting-line segments, shrinking, and jumps.
* `Papers.arxiv_2402_15787.lem_predict`:
  Lemma 5 (no skipped grid line, filling property, jump position, no gaps, breakpoint position).
* `Papers.arxiv_2402_15787.prop_leftEndpoints`:
  Proposition 4 (left endpoint range `[L_s - ⌊t / 2⌋, L_s + ⌊t / 2⌋]` and full surjectivity).
* `Papers.arxiv_2402_15787.peelIter_period_gridParabolaInt`,
  `Papers.arxiv_2402_15787.peelCurve_period_gridParabolaInt`,
  `Papers.arxiv_2402_15787.hasAverageSpeed_gridParabolaInt`,
  `Papers.arxiv_2402_15787.thm_reproduce`:
  Theorem 2 (periodic vertical reproduction and exact average speed of `gridParabolaInt t`).

## Source correspondence

* `arXiv:2402.15787v1`, Section 2 and Section 4
  (, Observation 2 , Lemma 5 ,
  and Proposition 4 ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15787

open Set Filter

/-! ### 1. Covering by Predicted Segments and Exact Peeling Characterization -/

private theorem natCast_intStripRight_ge {t : ℕ} (ht : 1 ≤ t) (N : ℕ) :
    (N : ℤ) * (t : ℤ) + ((t / 2 : ℕ) : ℤ) ≤ intStripRight t (N : ℚ) := by
  rw [intStripRight_def, intChainRightVertex_def]
  split_ifs with h0
  · dsimp only
    have hsub : Finset.image (Nat.cast : ℕ → ℚ) (Finset.Icc 1 N) ⊆
        slopeIocFinset t 0 (N : ℚ) := by
      intro q hq
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
      exact mem_slopeIocFinset.mpr
        ⟨natCast_mem_slopeSet ht k, by exact_mod_cast hk1, by exact_mod_cast hkN⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ slopeVector_fst_nonneg t r
    rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)] at hsum
    have hconst : ∀ k ∈ Finset.Icc 1 N, (slopeVector t (k : ℚ)).1 = (t : ℤ) := fun k _ ↦ by
      simp [slopeVector_fst, Rat.den_natCast]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul] at hsum
    linarith
  · exfalso; exact h0 (Nat.cast_nonneg N)

private theorem natCast_intStripLeft_neg_le {t : ℕ} (ht : 1 ≤ t) (N : ℕ) :
    intStripLeft t (-(N : ℚ)) ≤ -((N : ℤ) * (t : ℤ) + ((t / 2 : ℕ) : ℤ)) := by
  have hL := chainLeftVertex_neg ht (natCast_mem_slopeSet ht N)
  have h1 := congrArg Prod.fst hL
  rw [← stripLeft_def, ← stripRight_def, stripLeft_eq_intStripLeft,
    stripRight_eq_intStripRight] at h1
  have hshift : 0 ≤ gridShift t := by
    rw [gridShift_def]; split_ifs <;> norm_num
  have hZ : (intStripLeft t (-(N : ℚ)) : ℝ) ≤ -(intStripRight t (N : ℚ) : ℝ) := by linarith
  have hZ' : intStripLeft t (-(N : ℚ)) ≤ -intStripRight t (N : ℚ) := by exact_mod_cast hZ
  linarith [natCast_intStripRight_ge ht N]

private theorem exists_slope_predLeft_fst_le_le_predRight_fst {t m : ℕ} (ht : 1 ≤ t) (x : ℤ) :
    ∃ s ∈ slopeSet t, (predLeft t m s).1 ≤ x ∧ x ≤ (predRight t m s).1 := by
  let N : ℕ := x.natAbs + t + 1
  have hNS : (N : ℚ) ∈ slopeSet t := natCast_mem_slopeSet ht N
  have hnegNS : -(N : ℚ) ∈ slopeSet t := neg_mem_slopeSet_iff.mpr hNS
  have ht1 : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  have hNt : (N : ℤ) ≤ (N : ℤ) * (t : ℤ) := le_mul_of_one_le_right (by positivity) ht1
  have hx_lt_N : x < (predLeft t m (N : ℚ)).1 := by
    have hbd := (predLeft_fst_bounds hNS m).1
    rw [intExtStripLeft_def, intStripLeft_def, intChainLeftVertex_fst, ← intStripRight_def,
      show (slopeVector t (N : ℚ)).1 = (t : ℤ) by simp [Rat.den_natCast]] at hbd
    have hge := natCast_intStripRight_ge ht N
    omega
  have hnegN_le_x : (predLeft t m (-(N : ℚ))).1 ≤ x := by
    have hbd := (predLeft_fst_bounds hnegNS m).2
    have hle := natCast_intStripLeft_neg_le ht N
    omega
  let A : Finset ℚ := insert (-(N : ℚ)) (slopeIocFinset t (-(N : ℚ)) (N : ℚ))
  let F : Finset ℚ := A.filter fun r ↦ (predLeft t m r).1 ≤ x
  have hNmemF : -(N : ℚ) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hnegN_le_x⟩
  let s : ℚ := F.max' ⟨-(N : ℚ), hNmemF⟩
  have hsF : s ∈ F := Finset.max'_mem F ⟨-(N : ℚ), hNmemF⟩
  obtain ⟨hsA, hsL⟩ := Finset.mem_filter.mp hsF
  have hsS : s ∈ slopeSet t := by
    rcases Finset.mem_insert.mp hsA with hs_eq | hsIoc
    · rw [hs_eq]; exact hnegNS
    · exact (mem_slopeIocFinset.mp hsIoc).1
  refine ⟨s, hsS, hsL, ?_⟩
  by_contra! hxR
  have hsleN : s ≤ (N : ℚ) := by
    rcases Finset.mem_insert.mp hsA with hs_eq | hsIoc
    · rw [hs_eq]; linarith [show (0 : ℚ) ≤ (N : ℚ) by positivity]
    · exact (mem_slopeIocFinset.mp hsIoc).2.2
  have hsltN : s < (N : ℚ) := lt_of_le_of_ne hsleN fun h ↦ by rw [h] at hsL; omega
  obtain ⟨s', hs'con⟩ := exists_isConsecutiveSlope_right ht hsS
  have hs'leN : s' ≤ (N : ℚ) := by
    by_contra! hNs'
    exact (isConsecutiveSlope_iff_forall_not_between.mp hs'con).2.2.2 (N : ℚ) hNS ⟨hsltN, hNs'⟩
  have hNs : -(N : ℚ) ≤ s := Finset.le_max' F (-(N : ℚ)) hNmemF
  have hs'A : s' ∈ A := Finset.mem_insert_of_mem
    (mem_slopeIocFinset.mpr ⟨hs'con.right_mem, hNs.trans_lt hs'con.lt, hs'leN⟩)
  have hs'L : (predLeft t m s').1 ≤ x := by
    rw [← predRight_eq_predLeft hs'con m]; exact hxR.le
  have hle_max := Finset.le_max' F s' (Finset.mem_filter.mpr ⟨hs'A, hs'L⟩)
  exact not_lt_of_ge hle_max hs'con.lt

private theorem not_both_shrink_of_isConsecutiveSlope {t m : ℕ} {s s' : ℚ}
    (h : IsConsecutiveSlope t s s')
    (hs : predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s))
    (hs' : predStepIdx t m s' + 1 < extStripLineSteps t s' (predLevel t m s')) : False := by
  have hlo := predRight_fst_shrink_bounds h.left_mem hs
  have hhi := predLeft_fst_shrink_bounds h.right_mem hs'
  rw [predRight_eq_predLeft h m, ← h.intStripLeft_eq_right] at hlo
  have hlt : (t : ℤ) < (s.den : ℤ) + (s'.den : ℤ) := by exact_mod_cast h.lt_add_den
  omega

/-- Single grid-peeling step on `predEpigraph t m` advances it to `predEpigraph t (m + 1)`. -/
theorem peelStep_predEpigraph {t m : ℕ} (ht : 1 ≤ t) :
    peelStep (predEpigraph t m) = predEpigraph t (m + 1) := by
  ext p
  rw [mem_peelStep]
  constructor
  · rintro ⟨hp, hpExt⟩
    rw [mem_predEpigraph]
    intro s hs
    have hpm : predLevel t m s ≤ slopeForm s p := mem_predEpigraph.mp hp s hs
    by_cases hsh : predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s)
    · rwa [(predLeft_succ_of_shrink hsh).1]
    · rw [(predLeft_succ_of_jump hsh).1]
      by_contra! hlt
      have hlev : slopeForm s p = predLevel t m s := by omega
      have hmem_supp : p ∈ supportLatticePts (predEpigraph t m) s :=
        mem_supportLatticePts.mpr ⟨hp, by rw [supportLevel_predEpigraph hs, hlev]⟩
      obtain ⟨i, hi, hp_eq⟩ := (mem_supportLatticePts_predEpigraph_iff_index hs).mp hmem_supp
      have hidx_eq : predStepIdx t m s = extStripLineSteps t s (predLevel t m s) - 1 := by
        have := predStepIdx_lt hs m; omega
      have hjb := extStripLine_jump_bounds hs (predLevel t m s)
      dsimp only at hjb
      rw [← hidx_eq, ← predLeft_def, ← predRight_def] at hjb
      have hdiff1 := congrArg Prod.fst (predRight_sub_predLeft hs m)
      rw [Prod.fst_sub, primSlopeVec_zsmul_fst] at hdiff1
      set d : ℕ := (extStripLineCount t s (predLevel t m s) - 1) - 2 * predStepIdx t m s
      have hb0 : (0 : ℤ) < (s.den : ℤ) := by exact_mod_cast s.pos
      have hd01 : d = 0 ∨ d = 1 := by
        rcases hjb.1 with h0 | h1
        · left
          have hdz : (d : ℤ) = 0 := by nlinarith
          exact_mod_cast hdz
        · right
          have hdz : (d : ℤ) = 1 := by nlinarith
          exact_mod_cast hdz
      have hi0d : i = 0 ∨ i = d := by omega
      rcases hi0d with rfl | rfl
      · simp only [Nat.cast_zero, zero_smul, add_zero] at hp_eq
        subst hp_eq
        exact hpExt (predLeft_mem_extremePoints hs)
      · have hpR : p = predRight t m s := by
          rw [hp_eq, ← predRight_sub_predLeft hs m, add_sub_cancel]
        subst hpR
        exact hpExt (predRight_mem_extremePoints hs)
  · intro hp1
    have hp : p ∈ predEpigraph t m := predEpigraph_succ_subset t m hp1
    refine ⟨hp, fun hpExt ↦ ?_⟩
    obtain ⟨s, hs, hxL, hxR⟩ := exists_slope_predLeft_fst_le_le_predRight_fst (m := m) ht p.1
    have hpm : predLevel t m s ≤ slopeForm s p := mem_predEpigraph.mp hp s hs
    have hp1_s : predLevel t (m + 1) s ≤ slopeForm s p := mem_predEpigraph.mp hp1 s hs
    rcases lt_or_eq_of_le hpm with hgt | hlev
    · -- Case A: `predLevel t m s + 1 ≤ slopeForm s p` (`p` lies strictly above line `s`).
      let L : ℤ × ℤ := predLeft t m s
      let R : ℤ × ℤ := predRight t m s
      have hxL' : L.1 ≤ p.1 := hxL
      have hxR' : p.1 ≤ R.1 := hxR
      have hLq : intCastPoint L ∈ convexHull ℝ (intCastPoint '' predEpigraph t m) :=
        subset_convexHull ℝ _ ⟨L, predLeft_mem_predEpigraph hs, rfl⟩
      have hRq : intCastPoint R ∈ convexHull ℝ (intCastPoint '' predEpigraph t m) :=
        subset_convexHull ℝ _ ⟨R, predRight_mem_predEpigraph hs, rfl⟩
      have hq₀ : ∃ q₀ ∈ convexHull ℝ (intCastPoint '' predEpigraph t m),
          q₀.1 = (p.1 : ℝ) ∧
            (s.den : ℝ) * q₀.2 - (s.num : ℝ) * (p.1 : ℝ) = (predLevel t m s : ℝ) := by
        rcases eq_or_lt_of_le (predLeft_fst_le_predRight_fst hs m) with hLR | hLR
        · have hx_eq : (p.1 : ℝ) = (L.1 : ℝ) := by
            exact_mod_cast (by dsimp only [L, R] at *; omega : p.1 = L.1)
          have hsf : (s.den : ℝ) * (L.2 : ℝ) - (s.num : ℝ) * (L.1 : ℝ) =
              (predLevel t m s : ℝ) := by
            have := slopeForm_predLeft t m s; rw [slopeForm_apply] at this; exact_mod_cast this
          exact ⟨intCastPoint L, hLq, by rw [intCastPoint_fst, hx_eq],
            by rw [intCastPoint_snd, hx_eq, hsf]⟩
        · have hdenR : (0 : ℝ) < (R.1 : ℝ) - (L.1 : ℝ) := by
            have : (L.1 : ℝ) < (R.1 : ℝ) := by exact_mod_cast hLR
            linarith
          let a : ℝ := ((R.1 : ℝ) - (p.1 : ℝ)) / ((R.1 : ℝ) - (L.1 : ℝ))
          let b : ℝ := ((p.1 : ℝ) - (L.1 : ℝ)) / ((R.1 : ℝ) - (L.1 : ℝ))
          have ha0 : 0 ≤ a := div_nonneg (by exact_mod_cast (by omega : 0 ≤ R.1 - p.1)) hdenR.le
          have hb0 : 0 ≤ b := div_nonneg (by exact_mod_cast (by omega : 0 ≤ p.1 - L.1)) hdenR.le
          have hab : a + b = 1 := by
            dsimp [a, b]
            rw [← add_div, show ((R.1 : ℝ) - (p.1 : ℝ)) + ((p.1 : ℝ) - (L.1 : ℝ)) =
                (R.1 : ℝ) - (L.1 : ℝ) by ring, div_self hdenR.ne']
          refine ⟨a • intCastPoint L + b • intCastPoint R,
            (convex_convexHull ℝ _ ) hLq hRq ha0 hb0 hab, ?_, ?_⟩
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, intCastPoint_fst]
            dsimp [a, b]; field_simp; ring
          · have hL_eq : (s.den : ℝ) * (L.2 : ℝ) - (s.num : ℝ) * (L.1 : ℝ) =
                (predLevel t m s : ℝ) := by
              have := slopeForm_predLeft t m s; rw [slopeForm_apply] at this; exact_mod_cast this
            have hR_eq : (s.den : ℝ) * (R.2 : ℝ) - (s.num : ℝ) * (R.1 : ℝ) =
                (predLevel t m s : ℝ) := by
              have := slopeForm_predRight t m s; rw [slopeForm_apply] at this; exact_mod_cast this
            have hfst_eq : a * (L.1 : ℝ) + b * (R.1 : ℝ) = (p.1 : ℝ) := by
              dsimp [a, b]; field_simp; ring
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, intCastPoint_snd]
            calc (s.den : ℝ) * (a * (L.2 : ℝ) + b * (R.2 : ℝ)) - (s.num : ℝ) * (p.1 : ℝ)
                = a * ((s.den : ℝ) * (L.2 : ℝ) - (s.num : ℝ) * (L.1 : ℝ)) +
                    b * ((s.den : ℝ) * (R.2 : ℝ) - (s.num : ℝ) * (R.1 : ℝ)) := by
                  rw [← hfst_eq]; ring
              _ = (a + b) * (predLevel t m s : ℝ) := by rw [hL_eq, hR_eq]; ring
              _ = (predLevel t m s : ℝ) := by rw [hab, one_mul]
      obtain ⟨q₀, hq₀_hull, hq₀_fst, hq₀_lin⟩ := hq₀
      have hden0 : (0 : ℝ) < (s.den : ℝ) := by exact_mod_cast s.pos
      have hp_lin : (predLevel t m s : ℝ) + 1 ≤
          (s.den : ℝ) * (p.2 : ℝ) - (s.num : ℝ) * (p.1 : ℝ) := by
        rw [slopeForm_apply] at hgt; exact_mod_cast (by omega : predLevel t m s + 1 ≤
          (s.den : ℤ) * p.2 - s.num * p.1)
      have hq₀_lt : q₀.2 < (p.2 : ℝ) := by nlinarith
      let q₁ : ℝ × ℝ := intCastPoint (p.1, p.2 + 1)
      have hq₁_hull : q₁ ∈ convexHull ℝ (intCastPoint '' predEpigraph t m) :=
        subset_convexHull ℝ _ ⟨(p.1, p.2 + 1), isUpwardClosed_iff.mp
          (isUpwardClosed_predEpigraph t m) p hp, rfl⟩
      have hgap : 0 < (p.2 : ℝ) + 1 - q₀.2 := by linarith
      let α : ℝ := 1 / ((p.2 : ℝ) + 1 - q₀.2)
      let β : ℝ := ((p.2 : ℝ) - q₀.2) / ((p.2 : ℝ) + 1 - q₀.2)
      have hα : 0 < α := by positivity
      have hβ : 0 < β := div_pos (by linarith) hgap
      have hαβ : α + β = 1 := by
        dsimp [α, β]
        rw [← add_div, show (1 : ℝ) + ((p.2 : ℝ) - q₀.2) = (p.2 : ℝ) + 1 - q₀.2 by ring,
          div_self hgap.ne']
      have hseg : intCastPoint p ∈ openSegment ℝ q₀ q₁ := by
        refine ⟨α, β, hα, hβ, hαβ, ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, q₁, intCastPoint_fst, hq₀_fst]
          calc α * (p.1 : ℝ) + β * (p.1 : ℝ) = (α + β) * (p.1 : ℝ) := by ring
            _ = (p.1 : ℝ) := by rw [hαβ, one_mul]
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, q₁, intCastPoint_snd, Int.cast_add,
            Int.cast_one]
          dsimp [α, β]; field_simp; ring
      have heq := (mem_extremePoints_iff_left.mp hpExt).2 q₀ hq₀_hull q₁ hq₁_hull hseg
      have hsnd := congrArg Prod.snd heq
      rw [intCastPoint_snd] at hsnd
      linarith
    · -- Case B: `slopeForm s p = predLevel t m s` (`p` lies on supporting segment `s`).
      have hsh : predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s) := by
        by_contra hnot
        rw [(predLeft_succ_of_jump hnot).1] at hp1_s
        omega
      have hmem_supp : p ∈ supportLatticePts (predEpigraph t m) s :=
        mem_supportLatticePts.mpr ⟨hp, by rw [supportLevel_predEpigraph hs, ← hlev]⟩
      obtain ⟨i, hi, hp_eq⟩ := (mem_supportLatticePts_predEpigraph_iff_index hs).mp hmem_supp
      set d : ℕ := (extStripLineCount t s (predLevel t m s) - 1) - 2 * predStepIdx t m s
      have hi0 : i ≠ 0 := by
        rintro rfl
        simp only [Nat.cast_zero, zero_smul, add_zero] at hp_eq
        obtain ⟨s₀, hs₀⟩ := exists_isConsecutiveSlope_left ht hs
        have hj0 : ¬ predStepIdx t m s₀ + 1 < extStripLineSteps t s₀ (predLevel t m s₀) :=
          fun hsh0 ↦ not_both_shrink_of_isConsecutiveSlope hs₀ hsh0 hsh
        have hlev0 : slopeForm s₀ p = predLevel t m s₀ := by
          rw [hp_eq, ← predRight_eq_predLeft hs₀ m, slopeForm_predRight]
        have hp1_0 := mem_predEpigraph.mp hp1 s₀ hs₀.left_mem
        rw [(predLeft_succ_of_jump hj0).1] at hp1_0
        omega
      have hid : i ≠ d := by
        rintro rfl
        have hpR : p = predRight t m s := by
          rw [hp_eq, ← predRight_sub_predLeft hs m, add_sub_cancel]
        obtain ⟨s₁, hs₁⟩ := exists_isConsecutiveSlope_right ht hs
        have hj1 : ¬ predStepIdx t m s₁ + 1 < extStripLineSteps t s₁ (predLevel t m s₁) :=
          fun hsh1 ↦ not_both_shrink_of_isConsecutiveSlope hs₁ hsh hsh1
        have hlev1 : slopeForm s₁ p = predLevel t m s₁ := by
          rw [hpR, predRight_eq_predLeft hs₁ m, slopeForm_predLeft]
        have hp1_1 := mem_predEpigraph.mp hp1 s₁ hs₁.right_mem
        rw [(predLeft_succ_of_jump hj1).1] at hp1_1
        omega
      have hi_lo : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hi_hi : i + 1 ≤ d := by omega
      have hqL_mem : predLeft t m s + ((i - 1 : ℕ) : ℤ) • primSlopeVec s ∈ predEpigraph t m :=
        predLeft_add_zsmul_mem_predEpigraph hs (by omega)
      have hqR_mem : predLeft t m s + ((i + 1 : ℕ) : ℤ) • primSlopeVec s ∈ predEpigraph t m :=
        predLeft_add_zsmul_mem_predEpigraph hs hi_hi
      have hseg : intCastPoint p ∈
          openSegment ℝ (intCastPoint (predLeft t m s + ((i - 1 : ℕ) : ℤ) • primSlopeVec s))
            (intCastPoint (predLeft t m s + ((i + 1 : ℕ) : ℤ) • primSlopeVec s)) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        have hc1 : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
        rw [hp_eq]
        ext <;> [ (simp [hc1]; ring); (simp [hc1]; ring) ]
      have heq := (mem_extremePoints_iff_left.mp hpExt).2
        _ (subset_convexHull ℝ _ ⟨_, hqL_mem, rfl⟩)
        _ (subset_convexHull ℝ _ ⟨_, hqR_mem, rfl⟩) hseg
      have hfst := congrArg Prod.fst heq
      simp only [intCastPoint_fst, Prod.fst_add, primSlopeVec_zsmul_fst, hp_eq,
        Int.cast_add, Int.cast_mul, Int.cast_natCast] at hfst
      have hb0 : (0 : ℝ) < (s.den : ℝ) := by exact_mod_cast s.pos
      have hi_eq : ((i - 1 : ℕ) : ℝ) = (i : ℝ) := by
        have : (((i - 1 : ℕ) : ℝ) - (i : ℝ)) * (s.den : ℝ) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · linarith
        · linarith
      have hi_eqN : i - 1 = i := Nat.cast_injective hi_eq
      omega

/-- At every peeling step `m`, `peelIter m (gridEpigraph (gridParabolaInt t))` coincides exactly
with `predEpigraph t m`. -/
theorem peelIter_gridEpigraph_gridParabolaInt_eq_predEpigraph {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    peelIter m (gridEpigraph (gridParabolaInt t)) = predEpigraph t m := by
  induction m with
  | zero => rw [peelIter_zero, predEpigraph_zero ht]
  | succ m ih => rw [peelIter_succ_right, ih, peelStep_predEpigraph ht]

/-! ### 2. Observation 2 and Lemma 5 -/

/-- **Observation 2 (`simpleproperties`)**: throughout the peeling process on `gridParabolaInt t`,
for every slope `s = a / b ∈ S_t`:
(i) the supporting line intersects `U_m` in a finite lattice progression `[L, R]` (possibly a
    point);
(ii) if it has `k ≥ 1` lattice points, its horizontal length is `(k - 1) b`;
(iii) every step peels `L` and `R` while preserving strict interior points of the segment;
(iv) when `k ≥ 3`, the supporting level is unchanged and `k` drops by `2` (shrink);
(v) when `k = 1` or `k = 2`, the supporting level strictly advances (jump). -/
theorem obs_simpleproperties {t : ℕ} (ht : 1 ≤ t) (m : ℕ) {s : ℚ} (hs : s ∈ slopeSet t) :
    let U := peelIter m (gridEpigraph (gridParabolaInt t))
    let k := extStripLineCount t s (predLevel t m s) - 2 * predStepIdx t m s
    let L := leftSlopeEndpoint U s
    let R := rightSlopeEndpoint U s
    1 ≤ k ∧
      (supportLatticePts U s =
        { p : ℤ × ℤ | ∃ i ≤ k - 1, p = L + (i : ℤ) • primSlopeVec s }) ∧
      (R.1 - L.1 = ((k - 1 : ℕ) : ℤ) * (s.den : ℤ)) ∧
      (L ∉ peelStep U ∧ R ∉ peelStep U ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ k - 2 → L + (i : ℤ) • primSlopeVec s ∈ peelStep U) ∧
      (3 ≤ k → supportLevel (peelStep U) s = supportLevel U s ∧
        extStripLineCount t s (predLevel t (m + 1) s) - 2 * predStepIdx t (m + 1) s = k - 2) ∧
      ((k = 1 ∨ k = 2) → supportLevel U s < supportLevel (peelStep U) s) := by
  dsimp only
  have hU : peelIter m (gridEpigraph (gridParabolaInt t)) = predEpigraph t m :=
    peelIter_gridEpigraph_gridParabolaInt_eq_predEpigraph ht m
  have hU1 : peelStep (peelIter m (gridEpigraph (gridParabolaInt t))) = predEpigraph t (m + 1) := by
    rw [hU, peelStep_predEpigraph ht]
  have hcnt := two_le_extStripLineCount hs (predLevel t m s)
  have hidx := predStepIdx_lt hs m
  have hsteps : extStripLineSteps t s (predLevel t m s) =
      (extStripLineCount t s (predLevel t m s) + 1) / 2 := extStripLineSteps_def _ _ _
  have hk1 : 1 ≤ extStripLineCount t s (predLevel t m s) - 2 * predStepIdx t m s := by omega
  have hL : leftSlopeEndpoint (peelIter m (gridEpigraph (gridParabolaInt t))) s =
      predLeft t m s := by rw [hU, leftSlopeEndpoint_predEpigraph hs]
  have hR : rightSlopeEndpoint (peelIter m (gridEpigraph (gridParabolaInt t))) s =
      predRight t m s := by rw [hU, rightSlopeEndpoint_predEpigraph hs]
  have hsh_iff : 3 ≤ extStripLineCount t s (predLevel t m s) - 2 * predStepIdx t m s ↔
      predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s) := by omega
  refine ⟨hk1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU, leftSlopeEndpoint_predEpigraph hs]
    ext p; rw [mem_supportLatticePts_predEpigraph_iff_index hs, mem_ofPred_eq]
    exact exists_congr fun i ↦ and_congr_left fun _ ↦ by omega
  · have hdiff := congrArg Prod.fst (predRight_sub_predLeft hs m)
    simp only [Prod.fst_sub, primSlopeVec_zsmul_fst] at hdiff
    rw [hL, hR, hdiff]
    congr 2
    omega
  · rw [hU1, hL, hR]
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · rw [← peelStep_predEpigraph ht, mem_peelStep] at hmem
      exact hmem.2 (predLeft_mem_extremePoints hs)
    · rw [← peelStep_predEpigraph ht, mem_peelStep] at hmem
      exact hmem.2 (predRight_mem_extremePoints hs)
    · have h3 : 3 ≤ extStripLineCount t s (predLevel t m s) - 2 * predStepIdx t m s := by omega
      have hsh := hsh_iff.mp h3
      obtain ⟨hlv, hix, hpL, _⟩ := predLeft_succ_of_shrink hsh
      have hi' : i - 1 ≤ (extStripLineCount t s (predLevel t (m + 1) s) - 1) -
          2 * predStepIdx t (m + 1) s := by rw [hlv, hix]; omega
      have hmem := predLeft_add_zsmul_mem_predEpigraph hs hi'
      rw [hpL] at hmem
      have hrew : predLeft t m s + primSlopeVec s + ((i - 1 : ℕ) : ℤ) • primSlopeVec s =
          predLeft t m s + (i : ℤ) • primSlopeVec s := by
        have hc : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
        ext <;> [ (simp [hc]; ring); (simp [hc]; ring) ]
      rwa [hrew] at hmem
  · intro h3
    have hsh := hsh_iff.mp h3
    obtain ⟨hlv, hix, _, _⟩ := predLeft_succ_of_shrink hsh
    rw [hU, peelStep_predEpigraph ht, supportLevel_predEpigraph hs,
      supportLevel_predEpigraph hs, hlv, hix]
    exact ⟨rfl, by omega⟩
  · intro hk12
    have hnot : ¬ predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s) := by omega
    rw [hU, peelStep_predEpigraph ht, supportLevel_predEpigraph hs,
      supportLevel_predEpigraph hs, (predLeft_succ_of_jump hnot).1]
    omega

/-- **Lemma 5 (`predict`)**: all five structural invariants throughout the grid-peeling process
on `gridParabolaInt t`:
(1) on a jump, the supporting grid line advances by `+1` (no grid line is skipped);
(2) after a jump, the supporting segment fills `extStripLinePts`;
(3) a jump occurs iff the left (resp. right) endpoint lies in `[L_s + ⌊t/2⌋ - (b-1), L_s + ⌊t/2⌋]`
    (resp. `[R_s - ⌊t/2⌋, R_s - ⌊t/2⌋ + (b-1)]`);
(4) for consecutive slopes `s < s'` in `slopeSet t`, the right endpoint of `s` equals the left
    endpoint of `s'`;
(5) their common breakpoint lies within `[X - ⌊t/2⌋, X + ⌊t/2⌋]` around `X = R_s = L_{s'}`. -/
theorem lem_predict {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    (∀ s ∈ slopeSet t,
      let U := peelIter m (gridEpigraph (gridParabolaInt t))
      let U' := peelIter (m + 1) (gridEpigraph (gridParabolaInt t))
      (supportLevel U s < supportLevel U' s → supportLevel U' s = supportLevel U s + 1) ∧
      (supportLevel U s < supportLevel U' s →
        supportLatticePts U' s = extStripLinePts t s (supportLevel U' s)) ∧
      (supportLevel U s < supportLevel U' s ↔
        intStripLeft t s + ((t / 2 : ℕ) : ℤ) - ((s.den : ℤ) - 1) ≤ (leftSlopeEndpoint U s).1 ∧
          (leftSlopeEndpoint U s).1 ≤ intStripLeft t s + ((t / 2 : ℕ) : ℤ)) ∧
      (supportLevel U s < supportLevel U' s ↔
        intStripRight t s - ((t / 2 : ℕ) : ℤ) ≤ (rightSlopeEndpoint U s).1 ∧
          (rightSlopeEndpoint U s).1 ≤
            intStripRight t s - ((t / 2 : ℕ) : ℤ) + ((s.den : ℤ) - 1))) ∧
    (∀ s s' : ℚ, IsConsecutiveSlope t s s' →
      let U := peelIter m (gridEpigraph (gridParabolaInt t))
      let X := intStripRight t s
      rightSlopeEndpoint U s = leftSlopeEndpoint U s' ∧
        X - ((t / 2 : ℕ) : ℤ) ≤ (rightSlopeEndpoint U s).1 ∧
        (rightSlopeEndpoint U s).1 ≤ X + ((t / 2 : ℕ) : ℤ)) := by
  have hU : peelIter m (gridEpigraph (gridParabolaInt t)) = predEpigraph t m :=
    peelIter_gridEpigraph_gridParabolaInt_eq_predEpigraph ht m
  have hU' : peelIter (m + 1) (gridEpigraph (gridParabolaInt t)) = predEpigraph t (m + 1) :=
    peelIter_gridEpigraph_gridParabolaInt_eq_predEpigraph ht (m + 1)
  refine ⟨fun s hs ↦ ?_, fun s s' hcon ↦ ?_⟩
  · dsimp only
    rw [hU, hU', supportLevel_predEpigraph hs, supportLevel_predEpigraph hs,
      leftSlopeEndpoint_predEpigraph hs, rightSlopeEndpoint_predEpigraph hs]
    have hjump_iff : predLevel t m s < predLevel t (m + 1) s ↔
        ¬ predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s) := by
      by_cases hsh : predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s)
      · rw [(predLeft_succ_of_shrink hsh).1]; simp [hsh]
      · rw [(predLeft_succ_of_jump hsh).1]; simp [hsh]
    refine ⟨fun hlt ↦ (predLeft_succ_of_jump (hjump_iff.mp hlt)).1, fun hlt ↦ ?_,
      hjump_iff.trans (predLeft_fst_jump_iff hs), hjump_iff.trans (predRight_fst_jump_iff hs)⟩
    obtain ⟨hlv, hix, hpL, _⟩ := predLeft_succ_of_jump (hjump_iff.mp hlt)
    ext p
    rw [mem_supportLatticePts_predEpigraph_iff_index hs, mem_extStripLinePts_iff_exists_index hs,
      hpL, hix, hlv]
    have hcnt := two_le_extStripLineCount hs (predLevel t m s + 1)
    exact exists_congr fun i ↦ and_congr_left fun _ ↦ by omega
  · dsimp only
    rw [hU, rightSlopeEndpoint_predEpigraph hcon.left_mem,
      leftSlopeEndpoint_predEpigraph hcon.right_mem, predRight_eq_predLeft hcon m]
    refine ⟨rfl, ?_, ?_⟩
    · rw [← predRight_eq_predLeft hcon m]
      exact (predRight_fst_bounds hcon.left_mem m).1
    · rw [← hcon.intStripLeft_eq_right]
      exact (predLeft_fst_bounds hcon.right_mem m).2

/-! ### 3. Periodic State Machine, Proposition 4, and Theorem 2 -/

private theorem segStep_iterate_lt {t : ℕ} {s : ℚ} {c : ℤ} {j : ℕ}
    (hj : j < extStripLineSteps t s c) :
    (segStep t s)^[j] (c, 0) = (c, j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hj), segStep_def]
    dsimp only
    split_ifs
    rfl

private theorem segStep_iterate_extStripLineSteps {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t)
    (c : ℤ) :
    (segStep t s)^[extStripLineSteps t s c] (c, 0) = (c + 1, 0) := by
  have hpos := extStripLineSteps_pos hs c
  rw [← Nat.sub_add_cancel hpos, Function.iterate_succ_apply',
    segStep_iterate_lt (Nat.sub_lt hpos Nat.zero_lt_one), segStep_def]
  dsimp only
  split_ifs with hlt
  · exfalso; omega
  · rfl

private theorem segStep_iterate_sum_extStripLineSteps {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t)
    (c₀ : ℤ) (k : ℕ) :
    (segStep t s)^[∑ i ∈ Finset.range k, extStripLineSteps t s (c₀ + (i : ℤ))] (c₀, 0) =
      (c₀ + (k : ℤ), 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_comm, Function.iterate_add_apply, ih,
      segStep_iterate_extStripLineSteps hs (c₀ + (k : ℤ))]
    ext <;> [ (push_cast; ring); rfl ]

private theorem segStep_iterate_period_zero {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (c₀ : ℤ) :
    (segStep t s)^[2 * (t / 2) + 1] (c₀, 0) = (c₀ + (s.den : ℤ), 0) := by
  rw [← sum_range_extStripLineSteps t s c₀]
  exact segStep_iterate_sum_extStripLineSteps hs c₀ s.den

theorem segState_add_period {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (m : ℕ) :
    segState t s (m + (2 * (t / 2) + 1)) =
      (predLevel t m s + (s.den : ℤ), predStepIdx t m s) := by
  let T : ℕ := 2 * (t / 2) + 1
  have hidx := predStepIdx_lt hs m
  have hcur : (segStep t s)^[predStepIdx t m s] (predLevel t m s, 0) = segState t s m := by
    rw [segStep_iterate_lt hidx, predLevel_def, predStepIdx_def]
  have hidx' : predStepIdx t m s < extStripLineSteps t s (predLevel t m s + (s.den : ℤ)) := by
    simpa [extStripLineSteps_add_den] using hidx
  calc segState t s (m + T)
      = (segStep t s)^[T] (segState t s m) := by
          rw [segState_def, add_comm m T, Function.iterate_add_apply, ← segState_def]
    _ = (segStep t s)^[T] ((segStep t s)^[predStepIdx t m s] (predLevel t m s, 0)) := by
          rw [hcur]
    _ = (segStep t s)^[predStepIdx t m s] ((segStep t s)^[T] (predLevel t m s, 0)) := by
          rw [← Function.iterate_add_apply, add_comm T _, Function.iterate_add_apply]
    _ = (predLevel t m s + (s.den : ℤ), predStepIdx t m s) := by
          rw [segStep_iterate_period_zero hs (predLevel t m s), segStep_iterate_lt hidx']

theorem predLevel_add_period {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (m : ℕ) :
    predLevel t (m + (2 * (t / 2) + 1)) s = predLevel t m s + (s.den : ℤ) := by
  rw [predLevel_def, segState_add_period hs m]

theorem predStepIdx_add_period {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (m : ℕ) :
    predStepIdx t (m + (2 * (t / 2) + 1)) s = predStepIdx t m s := by
  rw [predStepIdx_def, segState_add_period hs m]

theorem predLeft_add_period {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (m : ℕ) :
    predLeft t (m + (2 * (t / 2) + 1)) s = ((predLeft t m s).1, (predLeft t m s).2 + 1) := by
  rw [predLeft_def, predLeft_def, predLevel_add_period hs m, predStepIdx_add_period hs m,
    extStripLineLeft_add_den]
  ext <;> [simp; (simp; ring)]

private theorem segState_lex_lt_succ (t m : ℕ) (s : ℚ) :
    predLevel t m s < predLevel t (m + 1) s ∨
      (predLevel t m s = predLevel t (m + 1) s ∧ predStepIdx t m s < predStepIdx t (m + 1) s) := by
  by_cases hsh : predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s)
  · obtain ⟨hlv, hix, _, _⟩ := predLeft_succ_of_shrink hsh
    exact Or.inr ⟨hlv.symm, by omega⟩
  · obtain ⟨hlv, _, _, _⟩ := predLeft_succ_of_jump hsh
    exact Or.inl (by omega)

private theorem segState_lex_lt_of_lt {t m₁ m₂ : ℕ} (hm : m₁ < m₂) (s : ℚ) :
    predLevel t m₁ s < predLevel t m₂ s ∨
      (predLevel t m₁ s = predLevel t m₂ s ∧ predStepIdx t m₁ s < predStepIdx t m₂ s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
  induction k with
  | zero => simpa using segState_lex_lt_succ t m₁ s
  | succ k ih =>
    have hih := ih (by omega)
    have hstep := segState_lex_lt_succ t (m₁ + k + 1) s
    rw [show m₁ + (k + 1) + 1 = (m₁ + k + 1) + 1 by ring]
    rcases hih with h1 | ⟨h1, h2⟩ <;> rcases hstep with h3 | ⟨h3, h4⟩
    · exact Or.inl (h1.trans h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩

private theorem extStripLineLeft_fst_injOn_Icc {t : ℕ} {s : ℚ} (c₁ c₂ : ℤ)
    (hc : (extStripLineLeft t s c₁).1 = (extStripLineLeft t s c₂).1) :
    (s.den : ℤ) ∣ c₂ - c₁ := by
  let b : ℤ := (s.den : ℤ)
  have hgcd : (Int.gcd s.num b : ℤ) = 1 := by
    exact_mod_cast (by simpa [b, Int.gcd] using s.reduced.gcd_eq_one : Int.gcd s.num b = 1)
  have hbez := Int.gcd_eq_gcd_ab s.num b
  rw [hgcd] at hbez
  have hcop : IsCoprime (Int.gcdA s.num b) b :=
    ⟨s.num, Int.gcdB s.num b, by linear_combination -hbez⟩
  have hmod : (-c₁ * Int.gcdA s.num b - intExtStripLeft t s) % b =
      (-c₂ * Int.gcdA s.num b - intExtStripLeft t s) % b := by
    rw [extStripLineLeft_def, extStripLineLeft_def] at hc
    dsimp only at hc
    linarith
  have hdvd : b ∣ Int.gcdA s.num b * (c₂ - c₁) := by
    convert Int.ModEq.dvd hmod.symm using 1; ring
  exact hcop.symm.dvd_of_dvd_mul_left hdvd

/-- **Proposition 4 (`left-endpoints`)**: for every slope `s ∈ slopeSet t`, the x-coordinate of
the left endpoint of slope `s` stays within `⌊t / 2⌋` of `intStripLeft t s`, and every integer
in `[intStripLeft t s - ⌊t / 2⌋, intStripLeft t s + ⌊t / 2⌋]` occurs as such an endpoint
(within the first `2 * ⌊t / 2⌋ + 1` steps). -/
theorem prop_leftEndpoints {t : ℕ} (ht : 1 ≤ t) {s : ℚ} (hs : s ∈ slopeSet t) :
    (∀ m : ℕ,
      intStripLeft t s - ((t / 2 : ℕ) : ℤ) ≤
          (leftSlopeEndpoint (peelIter m (gridEpigraph (gridParabolaInt t))) s).1 ∧
        (leftSlopeEndpoint (peelIter m (gridEpigraph (gridParabolaInt t))) s).1 ≤
          intStripLeft t s + ((t / 2 : ℕ) : ℤ)) ∧
    (∀ x : ℤ, intStripLeft t s - ((t / 2 : ℕ) : ℤ) ≤ x →
        x ≤ intStripLeft t s + ((t / 2 : ℕ) : ℤ) →
      ∃ m < 2 * (t / 2) + 1,
        (leftSlopeEndpoint (peelIter m (gridEpigraph (gridParabolaInt t))) s).1 = x) := by
  let T : ℕ := 2 * (t / 2) + 1
  have hbd_pred : ∀ m : ℕ, (predLeft t m s).1 ∈
      Finset.Icc (intStripLeft t s - ((t / 2 : ℕ) : ℤ))
        (intStripLeft t s + ((t / 2 : ℕ) : ℤ)) := fun m ↦ by
    have h := predLeft_fst_bounds hs m
    rw [intExtStripLeft_def] at h
    exact Finset.mem_Icc.mpr h
  refine ⟨fun m ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
  · rw [peelIter_gridEpigraph_gridParabolaInt_eq_predEpigraph ht m,
      leftSlopeEndpoint_predEpigraph hs]
    exact Finset.mem_Icc.mp (hbd_pred m)
  · let f : ℕ → ℤ := fun m ↦ (predLeft t m s).1
    have hsub : (Finset.range T).image f ⊆
        Finset.Icc (intStripLeft t s - ((t / 2 : ℕ) : ℤ))
          (intStripLeft t s + ((t / 2 : ℕ) : ℤ)) := by
      intro y hy
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hy
      exact hbd_pred m
    have hinj : Set.InjOn f (Finset.range T) := by
      intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
      wlog hlt : m₁ < m₂ generalizing m₁ m₂
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
        · rfl
        · exact (this hm₂ hm₁ heq.symm hgt).symm
      have hlex := segState_lex_lt_of_lt (t := t) hlt s
      have hle_m2 : predLevel t m₂ s ≤ predLevel t (m₁ + T) s :=
        predLevel_mono (by omega : m₂ ≤ m₁ + T) s
      rw [predLevel_add_period hs m₁] at hle_m2
      have hle_m1 : predLevel t m₁ s ≤ predLevel t m₂ s := predLevel_mono hlt.le s
      have hL1 := extStripLineLeft_fst_bounds t s (predLevel t m₁ s)
      have hL2 := extStripLineLeft_fst_bounds t s (predLevel t m₂ s)
      have hfeq : (extStripLineLeft t s (predLevel t m₁ s)).1 +
            (predStepIdx t m₁ s : ℤ) * (s.den : ℤ) =
          (extStripLineLeft t s (predLevel t m₂ s)).1 +
            (predStepIdx t m₂ s : ℤ) * (s.den : ℤ) := by
        simpa [f, predLeft_def, Prod.fst_add, primSlopeVec_zsmul_fst] using heq
      have hb0 : (0 : ℤ) < (s.den : ℤ) := by exact_mod_cast s.pos
      have hdvd_diff : (s.den : ℤ) ∣
          (extStripLineLeft t s (predLevel t m₂ s)).1 -
            (extStripLineLeft t s (predLevel t m₁ s)).1 :=
        ⟨(predStepIdx t m₁ s : ℤ) - (predStepIdx t m₂ s : ℤ), by linarith⟩
      have hL_eq : (extStripLineLeft t s (predLevel t m₁ s)).1 =
          (extStripLineLeft t s (predLevel t m₂ s)).1 := by
        obtain ⟨k, hk⟩ := hdvd_diff
        have hk0 : k = 0 := by
          by_cases hkneg : k ≤ -1
          · have : (s.den : ℤ) * k ≤ -(s.den : ℤ) := by nlinarith
            linarith
          · by_cases hkpos : 1 ≤ k
            · have : (s.den : ℤ) ≤ (s.den : ℤ) * k := by nlinarith
              linarith
            · omega
        linarith [show (s.den : ℤ) * k = 0 by rw [hk0, mul_zero]]
      have hdvd_c := extStripLineLeft_fst_injOn_Icc _ _ hL_eq
      obtain ⟨k, hk⟩ := hdvd_c
      have hk01 : k = 0 ∨ k = 1 := by
        by_cases hkneg : k ≤ -1
        · have : (s.den : ℤ) * k ≤ -(s.den : ℤ) := by nlinarith
          omega
        · by_cases hkge2 : 2 ≤ k
          · have : 2 * (s.den : ℤ) ≤ (s.den : ℤ) * k := by nlinarith
            omega
          · omega
      have hidx_eq : predStepIdx t m₁ s = predStepIdx t m₂ s := by
        have hmul : ((predStepIdx t m₁ s : ℤ) - (predStepIdx t m₂ s : ℤ)) * (s.den : ℤ) = 0 := by
          linarith
        rcases mul_eq_zero.mp hmul with h0 | h0
        · omega
        · linarith
      rcases hk01 with rfl | rfl
      · rw [mul_zero] at hk
        have hceq : predLevel t m₁ s = predLevel t m₂ s := by omega
        omega
      · rw [mul_one] at hk
        have hceq : predLevel t m₂ s = predLevel t (m₁ + T) s := by
          rw [predLevel_add_period hs m₁]; omega
        have hideq : predStepIdx t m₂ s = predStepIdx t (m₁ + T) s := by
          rw [predStepIdx_add_period hs m₁, hidx_eq]
        have hlexT := segState_lex_lt_of_lt (t := t) (by omega : m₂ < m₁ + T) s
        omega
    have hcard_Icc : (Finset.Icc (intStripLeft t s - ((t / 2 : ℕ) : ℤ))
        (intStripLeft t s + ((t / 2 : ℕ) : ℤ))).card = T := by
      rw [Int.card_Icc]
      have hnn : (0 : ℤ) ≤ intStripLeft t s + ((t / 2 : ℕ) : ℤ) + 1 -
          (intStripLeft t s - ((t / 2 : ℕ) : ℤ)) := by omega
      have heqZ : intStripLeft t s + ((t / 2 : ℕ) : ℤ) + 1 -
          (intStripLeft t s - ((t / 2 : ℕ) : ℤ)) = (T : ℤ) := by omega
      rw [heqZ, Int.toNat_natCast]
    have himg_eq : (Finset.range T).image f =
        Finset.Icc (intStripLeft t s - ((t / 2 : ℕ) : ℤ))
          (intStripLeft t s + ((t / 2 : ℕ) : ℤ)) :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcard_Icc])
    have hx_mem : x ∈ (Finset.range T).image f := himg_eq ▸ Finset.mem_Icc.mpr ⟨hx1, hx2⟩
    obtain ⟨m, hmT, hfm⟩ := Finset.mem_image.mp hx_mem
    refine ⟨m, Finset.mem_range.mp hmT, ?_⟩
    rw [peelIter_gridEpigraph_gridParabolaInt_eq_predEpigraph ht m,
      leftSlopeEndpoint_predEpigraph hs]
    exact hfm

private theorem predEpigraph_add_period {t : ℕ} (m : ℕ) :
    predEpigraph t (m + (2 * (t / 2) + 1)) =
      (fun p : ℤ × ℤ ↦ p + (0, 1)) '' predEpigraph t m := by
  ext p
  rw [mem_predEpigraph, mem_image]
  constructor
  · intro hp
    refine ⟨(p.1, p.2 - 1), mem_predEpigraph.mpr fun s hs ↦ ?_,
      Prod.ext (add_zero p.1) (sub_add_cancel p.2 1)⟩
    have hp_add := hp s hs
    rw [predLevel_add_period hs m] at hp_add
    simp only [slopeForm_apply] at hp_add ⊢
    linarith
  · rintro ⟨q, hq, rfl⟩ s hs
    rw [predLevel_add_period hs m]
    have hq_s := mem_predEpigraph.mp hq s hs
    simp only [slopeForm_apply, Prod.fst_add, Prod.snd_add, add_zero] at hq_s ⊢
    linarith

/-- After `2 * (t / 2) + 1` grid-peeling steps (`t` for odd `t`, `t + 1` for even `t`), the
integer epigraph of `gridParabolaInt t` reproduces itself translated vertically by `(0, 1)`. -/
theorem peelIter_period_gridParabolaInt {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    peelIter (m + (2 * (t / 2) + 1)) (gridEpigraph (gridParabolaInt t)) =
      (fun p : ℤ × ℤ ↦ p + (0, 1)) '' peelIter m (gridEpigraph (gridParabolaInt t)) := by
  rw [peelIter_gridEpigraph_gridParabolaInt_eq_predEpigraph ht,
    peelIter_gridEpigraph_gridParabolaInt_eq_predEpigraph ht, predEpigraph_add_period m]

private theorem peelIter_mul_period_gridParabolaInt {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    peelIter (k * (2 * (t / 2) + 1)) (gridEpigraph (gridParabolaInt t)) =
      (fun p : ℤ × ℤ ↦ p + (0, (k : ℤ))) '' gridEpigraph (gridParabolaInt t) := by
  induction k with
  | zero =>
    rw [zero_mul, peelIter_zero]
    ext p
    exact ⟨fun hp ↦ ⟨p, hp, add_zero p⟩, fun ⟨q, hq, hqp⟩ ↦ by simpa [← hqp] using hq⟩
  | succ k ih =>
    rw [Nat.succ_mul, peelIter_period_gridParabolaInt ht (k * (2 * (t / 2) + 1)), ih,
      ← image_comp]
    refine image_congr fun p _ ↦ ?_
    ext <;> [simp; (simp; push_cast; ring)]

private theorem peelCurve_zero_gridParabolaInt {t : ℕ} (ht : 1 ≤ t) (x : ℝ) :
    peelCurve 0 (gridParabolaInt t) x = gridParabolaInt t x := by
  refine le_antisymm ?_ (le_peelCurve (convexOn_gridParabolaInt t) 0 x)
  obtain ⟨s, hs, hxL, hxR⟩ := exists_mem_strip ht (x + gridShift t)
  rw [stripLeft_eq_intStripLeft, intStripLeft_def] at hxL
  rw [stripRight_eq_intStripRight, intStripRight_def] at hxR
  let L : ℤ × ℤ := intChainLeftVertex t s
  let R : ℤ × ℤ := intChainRightVertex t s
  have hLmem : intCastPoint L ∈ peelHull 0 (gridParabolaInt t) := by
    rw [peelHull_def, peelIter_zero]
    exact subset_convexHull ℝ _ ⟨L, intChainLeftVertex_mem_gridEpigraph ht hs, rfl⟩
  have hRmem : intCastPoint R ∈ peelHull 0 (gridParabolaInt t) := by
    rw [peelHull_def, peelIter_zero]
    exact subset_convexHull ℝ _ ⟨R, intChainRightVertex_mem_gridEpigraph ht hs, rfl⟩
  have hLltR : L.1 < R.1 := by
    have hlt := intStripLeft_lt_intStripRight hs
    rwa [intStripLeft_def, intStripRight_def] at hlt
  have hden0 : (0 : ℝ) < (R.1 : ℝ) - (L.1 : ℝ) := by
    have : (L.1 : ℝ) < (R.1 : ℝ) := by exact_mod_cast hLltR
    linarith
  let a : ℝ := ((R.1 : ℝ) - x) / ((R.1 : ℝ) - (L.1 : ℝ))
  let b : ℝ := (x - (L.1 : ℝ)) / ((R.1 : ℝ) - (L.1 : ℝ))
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hden0.le
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hden0.le
  have hab : a + b = 1 := by
    dsimp [a, b]; rw [← add_div, sub_add_sub_cancel]; exact div_self hden0.ne'
  have hpt : a • intCastPoint L + b • intCastPoint R = (x, gridParabolaInt t x) := by
    have hgx : gridParabolaInt t x = chainSupportLine t s (x + gridShift t) := by
      rw [gridParabolaInt_apply]
      exact gridParabola_eq_on_strip ht hs
        (by rw [stripLeft_eq_intStripLeft, intStripLeft_def]; exact hxL)
        (by rw [stripRight_eq_intStripRight, intStripRight_def]; exact hxR)
    have hL2 : (L.2 : ℝ) = (chainLeftVertex t s).2 := by
      rw [chainLeftVertex_eq_intChainLeftVertex]
    have hR2 : (R.2 : ℝ) = (chainRightVertex t s).2 := by
      rw [chainRightVertex_eq_intChainRightVertex]
    have hL1 : (chainLeftVertex t s).1 = (L.1 : ℝ) + gridShift t := by
      rw [chainLeftVertex_eq_intChainLeftVertex]
    have hR1 : (chainRightVertex t s).1 = (R.1 : ℝ) + gridShift t := by
      rw [chainRightVertex_eq_intChainRightVertex]
    have hslope : (R.2 : ℝ) - (L.2 : ℝ) = (s : ℝ) * ((R.1 : ℝ) - (L.1 : ℝ)) := by
      have h1 := chainSupportLine_eq_right t s (chainRightVertex t s).1
      rw [chainSupportLine_apply, sub_self, mul_zero, add_zero] at h1
      rw [hL2, hR2, ← h1, hR1, hL1]; ring
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, intCastPoint_fst]
      dsimp [a, b]; field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, intCastPoint_snd]
      rw [hgx, chainSupportLine_apply, ← hL2, hL1,
        show x + gridShift t - ((L.1 : ℝ) + gridShift t) = x - (L.1 : ℝ) by ring]
      dsimp [a, b]; field_simp; linear_combination (x - (L.1 : ℝ)) * hslope
  have hx_mem : (x, gridParabolaInt t x) ∈ peelHull 0 (gridParabolaInt t) := by
    rw [← hpt]
    exact (convex_peelHull 0 (gridParabolaInt t)) hLmem hRmem ha0 hb0 hab
  rw [peelCurve_apply]
  exact csInf_le (bddBelow_fiber_peelHull (convexOn_gridParabolaInt t) 0 x) hx_mem

private theorem csInf_image_snd_add_const {A : Set (ℝ × ℝ)} {x c : ℝ}
    (hne : { y : ℝ | (x, y) ∈ A }.Nonempty) (hbdd : BddBelow { y : ℝ | (x, y) ∈ A }) :
    sInf { y : ℝ | (x, y) ∈ (fun q : ℝ × ℝ ↦ (q.1, q.2 + c)) '' A } =
      sInf { y : ℝ | (x, y) ∈ A } + c := by
  have hset : { y : ℝ | (x, y) ∈ (fun q : ℝ × ℝ ↦ (q.1, q.2 + c)) '' A } =
      (· + c) '' { y₀ : ℝ | (x, y₀) ∈ A } := by
    ext y; simp only [mem_ofPred, mem_image]; constructor
    · rintro ⟨⟨u₁, u₂⟩, hu, hxy⟩
      rw [Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      exact ⟨u₂, hu, rfl⟩
    · rintro ⟨y₀, hy₀, rfl⟩
      exact ⟨(x, y₀), hy₀, rfl⟩
  rw [hset]
  have hbdd' : BddBelow ((· + c) '' { y₀ : ℝ | (x, y₀) ∈ A }) :=
    ⟨sInf { y₀ : ℝ | (x, y₀) ∈ A } + c, by
      rintro _ ⟨y₀, hy₀, rfl⟩; exact add_le_add_left (csInf_le hbdd hy₀) c⟩
  refine le_antisymm ?_ (le_csInf (hne.image _) ?_)
  · linarith [le_csInf hne fun y₀ hy₀ ↦ sub_le_iff_le_add.mpr (csInf_le hbdd' ⟨y₀, hy₀, rfl⟩)]
  · rintro _ ⟨y₀, hy₀, rfl⟩; exact add_le_add_left (csInf_le hbdd hy₀) c

private theorem peelCurve_mul_period_gridParabolaInt {t : ℕ} (ht : 1 ≤ t) (k : ℕ) (x : ℝ) :
    peelCurve (k * (2 * (t / 2) + 1)) (gridParabolaInt t) x =
      gridParabolaInt t x + (k : ℝ) := by
  let L : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) := AffineEquiv.constVAdd ℝ (ℝ × ℝ) (0, (k : ℝ))
  have hcoe : (L.toAffineMap : (ℝ × ℝ) → (ℝ × ℝ)) = L := rfl
  have himg : intCastPoint '' peelIter (k * (2 * (t / 2) + 1)) (gridEpigraph (gridParabolaInt t)) =
      L '' (intCastPoint '' gridEpigraph (gridParabolaInt t)) := by
    rw [peelIter_mul_period_gridParabolaInt ht k, ← image_comp, ← image_comp]
    refine image_congr fun p _ ↦ ?_
    ext <;> [simp [L]; simp [L, add_comm]]
  have hhull : peelHull (k * (2 * (t / 2) + 1)) (gridParabolaInt t) =
      (fun q : ℝ × ℝ ↦ (q.1, q.2 + (k : ℝ))) '' peelHull 0 (gridParabolaInt t) := by
    rw [peelHull_def, peelHull_def, peelIter_zero, himg, ← hcoe,
      ← L.toAffineMap.image_convexHull, hcoe]
    refine image_congr fun q _ ↦ ?_
    ext <;> [simp [L]; simp [L, add_comm]]
  rw [peelCurve_apply, hhull,
    csInf_image_snd_add_const (nonempty_fiber_peelHull 0 (gridParabolaInt t) x)
      (bddBelow_fiber_peelHull (convexOn_gridParabolaInt t) 0 x)]
  rw [← peelCurve_apply, peelCurve_zero_gridParabolaInt ht x]

/-- After `2 * (t / 2) + 1` grid-peeling steps (`t` for odd `t`, `t + 1` for even `t`), the
lower-envelope curve of `gridParabolaInt t` shifts vertically upward by `1`. -/
theorem peelCurve_period_gridParabolaInt {t : ℕ} (ht : 1 ≤ t) (x : ℝ) :
    peelCurve (2 * (t / 2) + 1) (gridParabolaInt t) x = gridParabolaInt t x + 1 := by
  simpa using peelCurve_mul_period_gridParabolaInt ht 1 x

private theorem peelIter_anti {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (U : Set (ℤ × ℤ)) :
    peelIter m₂ U ⊆ peelIter m₁ U := by
  rw [← Nat.sub_add_cancel hm, peelIter_add]
  exact peelIter_subset (m₂ - m₁) (peelIter m₁ U)

private theorem peelCurve_mono_steps {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (x : ℝ) : peelCurve m₁ g x ≤ peelCurve m₂ g x := by
  rw [peelCurve_apply, peelCurve_apply]
  have hhull : peelHull m₂ g ⊆ peelHull m₁ g := by
    rw [peelHull_def, peelHull_def]
    exact convexHull_mono (image_mono (peelIter_anti hm (gridEpigraph g)))
  exact csInf_le_csInf (bddBelow_fiber_peelHull hg m₁ x) (nonempty_fiber_peelHull m₂ g x)
    fun _ hy ↦ hhull hy

private theorem peelCurve_gridParabolaInt_bounds {t : ℕ} (ht : 1 ≤ t) (m : ℕ) (x : ℝ) :
    let T := 2 * (t / 2) + 1
    gridParabolaInt t x + ((m / T : ℕ) : ℝ) ≤ peelCurve m (gridParabolaInt t) x ∧
      peelCurve m (gridParabolaInt t) x ≤ gridParabolaInt t x + ((m / T : ℕ) : ℝ) + 1 := by
  let T : ℕ := 2 * (t / 2) + 1
  have hTpos : 0 < T := by omega
  have hlo : (m / T) * T ≤ m := Nat.div_mul_le_self m T
  have hhi : m ≤ (m / T + 1) * T := by
    rw [Nat.add_mul, one_mul]
    exact (Nat.lt_div_mul_add hTpos).le
  have h1 := peelCurve_mono_steps (convexOn_gridParabolaInt t) hlo x
  have h2 := peelCurve_mono_steps (convexOn_gridParabolaInt t) hhi x
  rw [peelCurve_mul_period_gridParabolaInt ht (m / T) x] at h1
  rw [peelCurve_mul_period_gridParabolaInt ht (m / T + 1) x, Nat.cast_add, Nat.cast_one,
    ← add_assoc] at h2
  exact ⟨h1, h2⟩

/-- **Exact average vertical speed of `gridParabolaInt t`**: for `1 ≤ t`, `gridParabolaInt t`
has finite average vertical speed `1 / (2 * (t / 2) + 1)` (namely `1 / t` when `t` is odd and
`1 / (t + 1)` when `t` is even). -/
theorem hasAverageSpeed_gridParabolaInt {t : ℕ} (ht : 1 ≤ t) :
    HasAverageSpeed (gridParabolaInt t) (1 / ((2 * (t / 2) + 1 : ℕ) : ℝ)) := by
  let T : ℕ := 2 * (t / 2) + 1
  have hTpos : 0 < T := by omega
  have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
  have hv_lo : (1 / (T : ℝ) : EReal) ≤ lowerAvgSpeed (gridParabolaInt t) := by
    rw [lowerAvgSpeed_def]
    have hdiv : ∀ m : ℕ, (((m / T : ℕ) : ℝ) : EReal) / (m : EReal) ≤
        sSup (lowerShiftSet m (gridParabolaInt t)) / (m : EReal) := fun m ↦ by
      refine EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' m) (le_sSup ?_)
      exact mem_lowerShiftSet.mpr ⟨((m / T : ℕ) : ℝ), rfl,
        fun x ↦ (peelCurve_gridParabolaInt_bounds ht m x).1⟩
    have htend : Filter.Tendsto (fun m : ℕ ↦ (((m / T : ℕ) : ℝ) : EReal) / (m : EReal))
        Filter.atTop (nhds (1 / (T : ℝ) : EReal)) := by
      have hreal : Filter.Tendsto (fun m : ℕ ↦ ((m / T : ℕ) : ℝ) / (m : ℝ))
          Filter.atTop (nhds (1 / (T : ℝ))) := by
        rw [← tendsto_sub_nhds_zero_iff]
        have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_div_atTop_nhds_zero_nat 1
        refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩) h0
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hdiv_le : ((m / T : ℕ) : ℝ) * (T : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self m T
        have hdiv_lt : (m : ℝ) < (((m / T : ℕ) : ℝ) + 1) * (T : ℝ) := by
          exact_mod_cast (by
            have := Nat.lt_div_mul_add hTpos (a := m)
            simpa [Nat.add_mul] using this : m < (m / T + 1) * T)
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have : 1 / (T : ℝ) - ((m / T : ℕ) : ℝ) / (m : ℝ) ≤ 1 / (m : ℝ) := by
            rw [div_sub_div _ _ hTR.ne' hmpos.ne', div_le_div_iff₀ (mul_pos hTR hmpos) hmpos]
            nlinarith
          linarith
        · have : ((m / T : ℕ) : ℝ) / (m : ℝ) - 1 / (T : ℝ) ≤ 0 := by
            rw [div_sub_div _ _ hmpos.ne' hTR.ne']
            exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (mul_pos hmpos hTR).le
          have : -(1 / (m : ℝ)) ≤ 0 := by rw [neg_nonpos]; positivity
          linarith
      have heq : (fun m : ℕ ↦ (((m / T : ℕ) : ℝ) : EReal) / (m : EReal)) =ᶠ[Filter.atTop]
          (fun m : ℕ ↦ ((((m / T : ℕ) : ℝ) / (m : ℝ) : ℝ) : EReal)) := by
        refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
        dsimp only; rw [← EReal.coe_natCast, ← EReal.coe_div]
      exact (EReal.tendsto_coe.mpr hreal).congr' heq.symm
    have hlim : Filter.liminf (fun m : ℕ ↦ (((m / T : ℕ) : ℝ) : EReal) / (m : EReal))
        Filter.atTop = (1 / (T : ℝ) : EReal) := htend.liminf_eq
    exact hlim ▸ Filter.liminf_le_liminf (Filter.Eventually.of_forall hdiv)
  have hv_hi : upperAvgSpeed (gridParabolaInt t) ≤ (1 / (T : ℝ) : EReal) := by
    rw [upperAvgSpeed_def]
    have hdiv : ∀ m : ℕ, sInf (upperShiftSet m (gridParabolaInt t)) / (m : EReal) ≤
        ((((m / T : ℕ) : ℝ) + 1 : ℝ) : EReal) / (m : EReal) := fun m ↦ by
      refine EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' m) (sInf_le ?_)
      exact mem_upperShiftSet.mpr ⟨((m / T : ℕ) : ℝ) + 1, rfl,
        fun x ↦ by
          have hb := (peelCurve_gridParabolaInt_bounds ht m x).2
          dsimp only [T]
          linarith⟩
    have htend : Filter.Tendsto (fun m : ℕ ↦ ((((m / T : ℕ) : ℝ) + 1 : ℝ) : EReal) / (m : EReal))
        Filter.atTop (nhds (1 / (T : ℝ) : EReal)) := by
      have hreal : Filter.Tendsto (fun m : ℕ ↦ (((m / T : ℕ) : ℝ) + 1) / (m : ℝ))
          Filter.atTop (nhds (1 / (T : ℝ))) := by
        rw [← tendsto_sub_nhds_zero_iff]
        have h0 : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_div_atTop_nhds_zero_nat 2
        refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩) h0
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hdiv_le : ((m / T : ℕ) : ℝ) * (T : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self m T
        have hdiv_lt : (m : ℝ) < (((m / T : ℕ) : ℝ) + 1) * (T : ℝ) := by
          exact_mod_cast (by
            have := Nat.lt_div_mul_add hTpos (a := m)
            simpa [Nat.add_mul] using this : m < (m / T + 1) * T)
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTpos
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have : 0 ≤ (((m / T : ℕ) : ℝ) + 1) / (m : ℝ) - 1 / (T : ℝ) := by
            rw [div_sub_div _ _ hmpos.ne' hTR.ne']
            exact div_nonneg (by nlinarith) (mul_pos hmpos hTR).le
          have : -(2 / (m : ℝ)) ≤ 0 := by rw [neg_nonpos]; positivity
          linarith
        · rw [div_sub_div _ _ hmpos.ne' hTR.ne', div_le_div_iff₀ (mul_pos hmpos hTR) hmpos]
          nlinarith
      have heq : (fun m : ℕ ↦ ((((m / T : ℕ) : ℝ) + 1 : ℝ) : EReal) / (m : EReal)) =ᶠ[Filter.atTop]
          (fun m : ℕ ↦ (((((m / T : ℕ) : ℝ) + 1) / (m : ℝ) : ℝ) : EReal)) := by
        refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
        dsimp only; rw [← EReal.coe_natCast, ← EReal.coe_div]
      exact (EReal.tendsto_coe.mpr hreal).congr' heq.symm
    have hlim : Filter.limsup (fun m : ℕ ↦ ((((m / T : ℕ) : ℝ) + 1 : ℝ) : EReal) / (m : EReal))
        Filter.atTop = (1 / (T : ℝ) : EReal) := htend.limsup_eq
    exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hdiv)).trans hlim.le
  exact hasAverageSpeed_iff.mpr
    ⟨le_antisymm ((lowerAvgSpeed_le_upperAvgSpeed _).trans hv_hi) hv_lo,
     le_antisymm hv_hi (hv_lo.trans (lowerAvgSpeed_le_upperAvgSpeed _))⟩

/-- **Theorem 2 (`th:reproduce`)**: for odd `t`, the integer-aligned grid parabola
`gridParabolaInt t` repeats one unit higher after `t` peeling steps; for even `t` (`1 ≤ t`),
`gridParabola t` repeats one unit higher after `t + 1` peeling steps. -/
theorem thm_reproduce {t : ℕ} (ht : 1 ≤ t) :
    (Odd t →
      peelIter t (gridEpigraph (gridParabolaInt t)) =
        (fun p : ℤ × ℤ ↦ p + (0, 1)) '' gridEpigraph (gridParabolaInt t) ∧
      (∀ x : ℝ, peelCurve t (gridParabolaInt t) x = gridParabolaInt t x + 1) ∧
      HasAverageSpeed (gridParabolaInt t) (1 / (t : ℝ))) ∧
    (Even t →
      peelIter (t + 1) (gridEpigraph (gridParabola t)) =
        (fun p : ℤ × ℤ ↦ p + (0, 1)) '' gridEpigraph (gridParabola t) ∧
      (∀ x : ℝ, peelCurve (t + 1) (gridParabola t) x = gridParabola t x + 1) ∧
      HasAverageSpeed (gridParabola t) (1 / ((t + 1 : ℕ) : ℝ))) := by
  refine ⟨fun hodd ↦ ?_, fun hev ↦ ?_⟩
  · have hT : 2 * (t / 2) + 1 = t := by
      obtain ⟨k, rfl⟩ := hodd; omega
    refine ⟨?_, ?_, ?_⟩
    · simpa [hT] using peelIter_period_gridParabolaInt ht 0
    · intro x; simpa [hT] using peelCurve_period_gridParabolaInt ht x
    · simpa [hT] using hasAverageSpeed_gridParabolaInt ht
  · have hT : 2 * (t / 2) + 1 = t + 1 := by
      obtain ⟨k, rfl⟩ := hev; omega
    have hP : gridParabolaInt t = gridParabola t := funext (gridParabolaInt_of_even hev)
    refine ⟨?_, ?_, ?_⟩
    · simpa [hT, hP] using peelIter_period_gridParabolaInt ht 0
    · intro x; simpa [hT, hP] using peelCurve_period_gridParabolaInt ht x
    · simpa [hT, hP] using hasAverageSpeed_gridParabolaInt ht

end Papers.arxiv_2402_15787
