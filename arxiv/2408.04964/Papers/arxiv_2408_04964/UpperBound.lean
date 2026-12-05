module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Cabello, Panos Giannopoulos,
   "Searching in Euclidean Spaces with Predictions", arXiv:2408.04964,
   https://arxiv.org/abs/2408.04964. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04964.OneStep

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Searching in Euclidean Spaces with Predictions — Upper Bounds

Formalization of Theorems `thm:knownc` (`main.tex:904-911`) and `thm:unknownc`
(`main.tex:942-948`) from Section 4 of Sergio Cabello and Panos Giannopoulos,
"Searching in Euclidean Spaces with Predictions" (`arXiv:2408.04964`).

## Main results

* `Papers.arxiv_2408_04964.exists_searchStrategy_known_c`: Theorem `thm:knownc`
  (`main.tex:904-911`), constructing a deterministic online search strategy for known
  prediction factor `c* ≥ 1` with competitive ratio `2 * 6^d * (c*)^(d + 1)`.
* `Papers.arxiv_2408_04964.exists_searchStrategy_unknown_c`: Theorem `thm:unknownc`
  (`main.tex:942-948`), constructing a single deterministic online search strategy independent
  of `c*` with competitive ratio `(12 * c*)^(d + 1)` for every `c* ≥ 1`.
-/

public section

namespace Papers.arxiv_2408_04964

open scoped ENNReal unitInterval Topology
open Filter Set

/-! ### Theorem `thm:knownc` (`main.tex:904-911`) -/

/-- Candidate list for one stage of the known-`c*` strategy: snake grid for `d ∈ {1, 2, 3}`,
tight `ε`-net for `d ≥ 4`. -/
private noncomputable def knownCList {d : ℕ} (cStar : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : List (EuclideanSpace ℝ (Fin d)) :=
  if 0 < r then
    if d ≤ 3 then
      (snakeList (⌈2 * Real.sqrt (d : ℝ) * cStar⌉₊) d).map (gridPoint p r)
    else
      canonicalNetList p r cStar
  else []

/-- Single stage path for the known-`c*` strategy. -/
private noncomputable def knownCStagePath {d : ℕ} (cStar : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    C(I, EuclideanSpace ℝ (Fin d)) :=
  listSearchPath p (knownCList cStar p (f p)) (f p / 2) f

private theorem two_mul_five_pow_le_six_pow : ∀ d : ℕ, 4 ≤ d → (2 : ℝ) * 5 ^ d ≤ 6 ^ d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    have h6 : (0 : ℝ) ≤ 6 ^ k := by positivity
    linarith

/-- **Theorem `thm:knownc`** (`main.tex:904-911`): for any dimension `d` and known prediction
factor `c* ≥ 1` (in particular `c* > 1`), there is a deterministic online search strategy in
`ℝ^d` with competitive ratio `2 * 6^d * (c*)^(d + 1)`. -/
theorem exists_searchStrategy_known_c (d : ℕ) {cStar : ℝ} (hcStar : 1 ≤ cStar) :
    ∃ S : SearchStrategy d (IsCPredictionFamily cStar),
      S.IsCompetitive (2 * 6 ^ d * cStar ^ (d + 1)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let S : SearchStrategy 0 (IsCPredictionFamily cStar) :=
      { path := fun _ _ => ContinuousMap.const I 0
        start_zero := fun _ _ => rfl
        causal := fun _ _ _ _ _ _ _ _ => rfl }
    refine ⟨S, ?_⟩
    rw [SearchStrategy.isCompetitive_iff]
    intro t f _
    exact ⟨Subsingleton.elim _ _, by simp [S]⟩
  · let stepState : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) → ℝ) →
        EuclideanSpace ℝ (Fin d) := fun p f => knownCStagePath cStar p f 1
    let stateSeq : (EuclideanSpace ℝ (Fin d) → ℝ) → ℕ → EuclideanSpace ℝ (Fin d) :=
      fun f n => Nat.rec 0 (fun _ p => stepState p f) n
    have hstate0 (f : EuclideanSpace ℝ (Fin d) → ℝ) : stateSeq f 0 = 0 := rfl
    have hstateS (f : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
        stateSeq f (n + 1) = stepState (stateSeq f n) f := rfl
    have hmatch (f : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
        knownCStagePath cStar (stateSeq f n) f 1 =
          knownCStagePath cStar (stateSeq f (n + 1)) f 0 := by
      rw [hstateS]
      change stepState (stateSeq f n) f =
        listSearchPath (stepState (stateSeq f n) f) _ _ f 0
      rw [listSearchPath_zero]
    let kGrid : ℕ := ⌈2 * Real.sqrt (d : ℝ) * cStar⌉₊
    have hkGrid_pos : 0 < kGrid := by
      have h1 : 0 < 2 * Real.sqrt (d : ℝ) * cStar := by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        positivity
      exact Nat.ceil_pos.mpr h1
    have hstage_props {t p : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (hf : IsCPrediction cStar t f) :
        f (knownCStagePath cStar p f 1) ≤ f p / 2 ∧
        pathLength (knownCStagePath cStar p f) ≤
          ENNReal.ofReal ((6 ^ d * cStar ^ d) * f p) ∧
        (∀ s : I, dist (knownCStagePath cStar p f s) t ≤ (Real.sqrt (d : ℝ) + 1) * f p) := by
      have hfp_nn : 0 ≤ f p := hf.nonneg p
      rcases hfp_nn.eq_or_lt with hfp0 | hfp_pos
      · have hL0 : knownCList cStar p (f p) = [] := by
          unfold knownCList; rw [← hfp0]; simp
        have hnone : firstHit (knownCList cStar p (f p)) (f p / 2) f = none := by
          rw [hL0, firstHit_eq_none_iff]; intro i hi; simp at hi
        have h1 : knownCStagePath cStar p f 1 = p :=
          listSearchPath_one_of_none p _ _ f hnone
        have hlen := pathLength_listSearchPath_ball_le p (knownCList cStar p (f p))
          hfp_nn (by simp [hL0]) (f p / 2) f
        have hball : ∀ s : I, knownCStagePath cStar p f s ∈ Metric.closedBall p 0 := fun s =>
          listSearchPath_mem_convex p _ _ f (convex_closedBall p 0)
            (Metric.mem_closedBall_self le_rfl) (by simp [hL0]) s
        refine ⟨by rw [h1, ← hfp0]; norm_num, ?_, ?_⟩
        · unfold knownCStagePath
          simpa [hL0, ← hfp0] using hlen
        · intro s
          have hs := Metric.mem_closedBall.mp (hball s)
          have hpt : dist p t = 0 := le_antisymm (hfp0 ▸ hf.dist_le p) dist_nonneg
          rw [← hfp0, mul_zero]
          linarith [dist_triangle (knownCStagePath cStar p f s) p t]
      · by_cases hd3 : d ≤ 3
        · have hLeq : knownCList cStar p (f p) = (snakeList kGrid d).map (gridPoint p (f p)) := by
            unfold knownCList
            simp only [hfp_pos, hd3, ↓reduceIte, kGrid]
          have ht_in : t ∈ Metric.closedBall p (f p) := by
            rw [Metric.mem_closedBall, dist_comm]; exact hf.dist_le p
          obtain ⟨u, hu⟩ := exists_gridPoint_near hkGrid_pos p hfp_pos ht_in
          have hmem : gridPoint p (f p) u ∈ knownCList cStar p (f p) := by
            rw [hLeq]; exact List.mem_map_of_mem (mem_snakeList kGrid u)
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
          have hhit_le : f (knownCList cStar p (f p))[i] ≤ f p / 2 := by
            rw [hget]
            have hk_ge : 2 * Real.sqrt (d : ℝ) * cStar ≤ (kGrid : ℝ) := Nat.le_ceil _
            have hk_pos : (0 : ℝ) < kGrid := Nat.cast_pos.mpr hkGrid_pos
            have hdist_le : dist (gridPoint p (f p) u) t ≤ f p / (2 * cStar) := by
              rw [dist_comm]
              refine hu.trans ?_
              rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * cStar)]
              have h1 : Real.sqrt (d : ℝ) * (f p / (kGrid : ℝ)) * (2 * cStar) =
                  (2 * Real.sqrt (d : ℝ) * cStar / (kGrid : ℝ)) * f p := by ring
              rw [h1]
              have hfrac : 2 * Real.sqrt (d : ℝ) * cStar / (kGrid : ℝ) ≤ 1 :=
                (div_le_one hk_pos).mpr hk_ge
              nlinarith
            have hc_pos : 0 < cStar := by linarith
            calc f (gridPoint p (f p) u)
                ≤ cStar * dist (gridPoint p (f p) u) t := hf.le_mul_dist _
              _ ≤ cStar * (f p / (2 * cStar)) :=
                  mul_le_mul_of_nonneg_left hdist_le hc_pos.le
              _ = f p / 2 := by field_simp [hc_pos.ne']
          have hfh_some : ∃ i₀, firstHit (knownCList cStar p (f p)) (f p / 2) f = some i₀ := by
            cases hfh : firstHit (knownCList cStar p (f p)) (f p / 2) f with
            | some i₀ => exact ⟨i₀, rfl⟩
            | none => exfalso; linarith [(firstHit_eq_none_iff.mp hfh) i hi]
          obtain ⟨i₀, hfh⟩ := hfh_some
          obtain ⟨_, h1, hle1⟩ := listSearchPath_one_of_hit p _ _ f hfh
          have hlen_snake : pathLength (knownCStagePath cStar p f) ≤
              ENNReal.ofReal ((Real.sqrt (d : ℝ) + 2 * (kGrid : ℝ) ^ (d - 1)) * f p) := by
            unfold knownCStagePath
            rw [hLeq]
            refine pathLength_listSearchPath_snake_le hd hkGrid_pos p hfp_nn (f p / 2) f ?_
            exact ⟨i, hLeq ▸ hi, by simpa [hLeq] using hhit_le⟩
          have hconst_le : Real.sqrt (d : ℝ) + 2 * (kGrid : ℝ) ^ (d - 1) ≤ 6 ^ d * cStar ^ d := by
            have hk_lt : (kGrid : ℝ) < 2 * Real.sqrt (d : ℝ) * cStar + 1 :=
              Nat.ceil_lt_add_one (by positivity)
            have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
            rcases hd_cases with rfl | rfl | rfl
            · norm_num
              linarith
            · push_cast at hk_lt
              have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
                rw [Real.sqrt_lt' (by norm_num)]
                norm_num
              have hk_bound : (kGrid : ℝ) ≤ 4 * cStar := by
                have : (2 : ℝ) * Real.sqrt 2 * cStar + 1 < 4 * cStar := by nlinarith
                linarith
              push_cast
              have h1 : Real.sqrt 2 + 2 * (kGrid : ℝ) ^ (2 - 1) ≤ 3 / 2 + 8 * cStar := by
                simp only [Nat.reduceSub, pow_one]
                linarith
              nlinarith [sq_nonneg (cStar - 1)]
            · push_cast at hk_lt
              have hsqrt3 : Real.sqrt 3 < 2 := by
                rw [Real.sqrt_lt' (by norm_num)]
                norm_num
              have hk_bound : (kGrid : ℝ) ≤ 5 * cStar := by
                have : (2 : ℝ) * Real.sqrt 3 * cStar + 1 < 5 * cStar := by nlinarith
                linarith
              push_cast
              have hk_nn : 0 ≤ (kGrid : ℝ) := Nat.cast_nonneg _
              have hk_sq : (kGrid : ℝ) ^ 2 ≤ 25 * cStar ^ 2 := by nlinarith
              have hc_pow : cStar ^ 2 ≤ cStar ^ 3 := by
                rw [pow_succ]; nlinarith [sq_nonneg cStar]
              have hc_one : (1 : ℝ) ≤ cStar ^ 3 := one_le_pow₀ hcStar
              nlinarith
          have hball_sub : ∀ q ∈ knownCList cStar p (f p),
              q ∈ Metric.closedBall p (Real.sqrt (d : ℝ) * f p) := by
            intro q hq
            rw [hLeq] at hq
            obtain ⟨u', _, rfl⟩ := List.mem_map.mp hq
            exact Metric.mem_closedBall.mpr (dist_gridPoint_self_le hkGrid_pos p hfp_nn u')
          refine ⟨by rw [knownCStagePath, h1]; exact hle1,
            hlen_snake.trans (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right hconst_le hfp_nn)), ?_⟩
          intro s
          have hmem := listSearchPath_mem_convex p _ (f p / 2) f
            (convex_closedBall p (Real.sqrt (d : ℝ) * f p))
            (Metric.mem_closedBall_self (by positivity)) hball_sub s
          rw [Metric.mem_closedBall] at hmem
          unfold knownCStagePath
          linarith [dist_triangle (listSearchPath p (knownCList cStar p (f p)) (f p / 2) f s) p t,
            hf.dist_le p]
        · have hd4 : 4 ≤ d := by omega
          have hLeq : knownCList cStar p (f p) = canonicalNetList p (f p) cStar := by
            unfold knownCList
            simp only [hfp_pos, hd3, ↓reduceIte]
          obtain ⟨hsub, hcov, htight, _⟩ := canonicalNetList_spec p hfp_pos hcStar
          have ht_in : t ∈ Metric.closedBall p (f p) := by
            rw [Metric.mem_closedBall, dist_comm]; exact hf.dist_le p
          obtain ⟨q, hqL, hqt⟩ := hcov t ht_in
          have hqK : q ∈ knownCList cStar p (f p) := hLeq ▸ hqL
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hqK
          have hhit_le : f (knownCList cStar p (f p))[i] ≤ f p / 2 := by
            rw [hget]
            have hc_pos : 0 < cStar := by linarith
            have hdist : dist q t ≤ f p / (2 * cStar) := by rwa [dist_comm]
            calc f q ≤ cStar * dist q t := hf.le_mul_dist _
              _ ≤ cStar * (f p / (2 * cStar)) :=
                  mul_le_mul_of_nonneg_left hdist hc_pos.le
              _ = f p / 2 := by field_simp [hc_pos.ne']
          have hfh_some : ∃ i₀, firstHit (knownCList cStar p (f p)) (f p / 2) f = some i₀ := by
            cases hfh : firstHit (knownCList cStar p (f p)) (f p / 2) f with
            | some i₀ => exact ⟨i₀, rfl⟩
            | none => exfalso; linarith [(firstHit_eq_none_iff.mp hfh) i hi]
          obtain ⟨i₀, hfh⟩ := hfh_some
          obtain ⟨_, h1, hle1⟩ := listSearchPath_one_of_hit p _ _ f hfh
          have hlen_net : pathLength (knownCStagePath cStar p f) ≤
              ENNReal.ofReal ((6 ^ d * cStar ^ d) * f p) := by
            unfold knownCStagePath
            rw [hLeq]
            refine (pathLength_listSearchPath_ball_le p _ hfp_nn hsub _ f).trans ?_
            refine ENNReal.ofReal_le_ofReal ?_
            have h5 : (1 + 4 * cStar) ^ d ≤ (5 * cStar) ^ d :=
              pow_le_pow_left₀ (by positivity) (by linarith) d
            have h256 := two_mul_five_pow_le_six_pow d hd4
            have hcoef :
                2 * ((canonicalNetList p (f p) cStar).length : ℝ) ≤ 6 ^ d * cStar ^ d := by
              calc 2 * ((canonicalNetList p (f p) cStar).length : ℝ)
                  ≤ 2 * (1 + 4 * cStar) ^ d := by linarith
                _ ≤ 2 * (5 * cStar) ^ d := by linarith
                _ = (2 * 5 ^ d) * cStar ^ d := by rw [mul_pow]; ring
                _ ≤ 6 ^ d * cStar ^ d :=
                    mul_le_mul_of_nonneg_right h256 (pow_nonneg (by linarith) d)
            exact mul_le_mul_of_nonneg_right hcoef hfp_nn
          refine ⟨by rw [knownCStagePath, h1]; exact hle1, hlen_net, ?_⟩
          intro s
          have hmem := listSearchPath_mem_convex p _ (f p / 2) f
            (convex_closedBall p (f p)) (Metric.mem_closedBall_self hfp_nn)
            (hLeq ▸ hsub) s
          rw [Metric.mem_closedBall] at hmem
          have hsqrt1 : 1 ≤ Real.sqrt (d : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
            exact_mod_cast hd
          unfold knownCStagePath
          have htri := dist_triangle (listSearchPath p (knownCList cStar p (f p)) (f p / 2) f s) p t
          have hpt := hf.dist_le p
          nlinarith
    have hdecay {t : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (hf : IsCPrediction cStar t f) :
        ∀ n : ℕ, f (stateSeq f n) ≤ f 0 * (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp [hstate0]
      | succ n ih =>
        rw [hstateS, pow_succ]
        have h1 := (hstage_props (p := stateSeq f n) hf).1
        linarith
    have hlim_proof {t : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (hf : IsCPrediction cStar t f) :
        ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : I,
          dist (knownCStagePath cStar (stateSeq f n) f s) t ≤ ε := by
      intro ε hε
      let C : ℝ := (Real.sqrt (d : ℝ) + 1) * f 0 + 1
      have hC_pos : 0 < C := by
        have := hf.nonneg 0
        positivity
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC_pos)
        (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨N, fun n hn s => ?_⟩
      have hbound := (hstage_props (p := stateSeq f n) hf).2.2 s
      have hdec := hdecay hf n
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hlt : (1 / 2 : ℝ) ^ n * C < ε := by
        have h1 : (1 / 2 : ℝ) ^ n < ε / C := hpow.trans_lt hN
        exact (lt_div_iff₀ hC_pos).mp h1
      have hC_ge : (Real.sqrt (d : ℝ) + 1) * f 0 ≤ C := by dsimp [C]; linarith
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      calc dist (knownCStagePath cStar (stateSeq f n) f s) t
          ≤ (Real.sqrt (d : ℝ) + 1) * f (stateSeq f n) := hbound
        _ ≤ (Real.sqrt (d : ℝ) + 1) * (f 0 * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
        _ = (1 / 2 : ℝ) ^ n * ((Real.sqrt (d : ℝ) + 1) * f 0) := by ring
        _ ≤ (1 / 2 : ℝ) ^ n * C := mul_le_mul_of_nonneg_left hC_ge hpow_nn
        _ ≤ ε := hlt.le
    have hstage_causal : ∀ (p : EuclideanSpace ℝ (Fin d))
        (f g : EuclideanSpace ℝ (Fin d) → ℝ) (r : I),
        (∀ u ≤ r, f (knownCStagePath cStar p f u) = g (knownCStagePath cStar p f u)) →
        ∀ u ≤ r, knownCStagePath cStar p f u = knownCStagePath cStar p g u := by
      intro p f g r hfg u hu
      have hfp_eq : f p = g p := by
        have h := hfg 0 (Set.Icc.coe_nonneg r)
        rwa [knownCStagePath, listSearchPath_zero] at h
      have hLeq : knownCList cStar p (f p) = knownCList cStar p (g p) := by rw [hfp_eq]
      unfold knownCStagePath
      rw [← hLeq, ← hfp_eq]
      exact listSearchPath_causal p (knownCList cStar p (f p)) (f p / 2) r hfg u hu
    have hstep_causal : ∀ (p : EuclideanSpace ℝ (Fin d))
        (f g : EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ u : I, f (knownCStagePath cStar p f u) = g (knownCStagePath cStar p f u)) →
        stepState p f = stepState p g := by
      intro p f g hfg
      exact hstage_causal p f g 1 (fun u _ => hfg u) 1 le_rfl
    let S : SearchStrategy d (IsCPredictionFamily cStar) :=
      { path := fun f hf =>
          dyadicConcat (fun n => knownCStagePath cStar (stateSeq f n) f) (hmatch f)
            (isCPredictionFamily_iff.mp hf).choose
            (hlim_proof (isCPredictionFamily_iff.mp hf).choose_spec)
        start_zero := fun f hf => by
          rw [dyadicConcat_zero, hstate0, knownCStagePath, listSearchPath_zero]
        causal := fun f hf g hg s hfg u hu =>
          dyadicConcat_causal 0 stepState (knownCStagePath cStar) hstage_causal hstep_causal
            stateSeq hstate0 hstateS (hmatch f)
            (hlim_proof (isCPredictionFamily_iff.mp hf).choose_spec)
            (hmatch g) (hlim_proof (isCPredictionFamily_iff.mp hg).choose_spec) s hfg u hu }
    refine ⟨S, ?_⟩
    rw [SearchStrategy.isCompetitive_iff]
    intro t f hf
    have ht_eq : (isCPredictionFamily_iff.mp hf.mem_family).choose = t := by
      have h1 : f (isCPredictionFamily_iff.mp hf.mem_family).choose = 0 :=
        (isCPredictionFamily_iff.mp hf.mem_family).choose_spec.apply_target
      exact (hf.apply_eq_zero_iff _).mp h1
    refine ⟨?_, ?_⟩
    · change dyadicConcat _ _ (isCPredictionFamily_iff.mp hf.mem_family).choose _ 1 = t
      rw [dyadicConcat_one, ht_eq]
    · change pathLength (dyadicConcat (fun n => knownCStagePath cStar (stateSeq f n) f)
          (hmatch f) (isCPredictionFamily_iff.mp hf.mem_family).choose
          (hlim_proof (isCPredictionFamily_iff.mp hf.mem_family).choose_spec)) ≤
        ENNReal.ofReal (2 * 6 ^ d * cStar ^ (d + 1) * dist 0 t)
      refine (pathLength_dyadicConcat_le _ _ _ _).trans ?_
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N => ?_
      have hsum_le :
          ∑ n ∈ Finset.range N, pathLength (knownCStagePath cStar (stateSeq f n) f) ≤
            ENNReal.ofReal
              (∑ n ∈ Finset.range N, (6 ^ d * cStar ^ d) * (f 0 * (1 / 2 : ℝ) ^ n)) := by
        calc ∑ n ∈ Finset.range N, pathLength (knownCStagePath cStar (stateSeq f n) f)
            ≤ ∑ n ∈ Finset.range N,
                ENNReal.ofReal ((6 ^ d * cStar ^ d) * (f 0 * (1 / 2 : ℝ) ^ n)) := by
              refine Finset.sum_le_sum fun n _ => ?_
              refine (hstage_props (p := stateSeq f n) hf).2.1.trans ?_
              refine ENNReal.ofReal_le_ofReal ?_
              exact mul_le_mul_of_nonneg_left (hdecay hf n) (by positivity)
          _ = ENNReal.ofReal (∑ n ∈ Finset.range N,
                (6 ^ d * cStar ^ d) * (f 0 * (1 / 2 : ℝ) ^ n)) := by
              symm
              refine ENNReal.ofReal_sum_of_nonneg fun n _ => ?_
              have := hf.nonneg 0
              positivity
      refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
      have hgeom : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hrew : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
        rw [hrew]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
        linarith
      have hfact :
          ∑ n ∈ Finset.range N, (6 ^ d * cStar ^ d) * (f 0 * (1 / 2 : ℝ) ^ n) =
            (6 ^ d * cStar ^ d * f 0) * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hfact]
      have hf0_le : f 0 ≤ cStar * dist 0 t := hf.le_mul_dist 0
      have hf0_nn : 0 ≤ f 0 := hf.nonneg 0
      have hpow_nn : 0 ≤ (6 : ℝ) ^ d * cStar ^ d := by positivity
      calc (6 ^ d * cStar ^ d * f 0) * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n
          ≤ (6 ^ d * cStar ^ d * f 0) * 2 :=
            mul_le_mul_of_nonneg_left hgeom (mul_nonneg hpow_nn hf0_nn)
        _ ≤ (6 ^ d * cStar ^ d * (cStar * dist 0 t)) * 2 := by
            have h1 := mul_le_mul_of_nonneg_left hf0_le hpow_nn
            linarith
        _ = 2 * 6 ^ d * cStar ^ (d + 1) * dist 0 t := by rw [pow_succ]; ring

/-! ### Theorem `thm:unknownc` (`main.tex:942-948`) -/

/-- State of the exponential-doubling unknown-`c` search strategy (`main.tex:950-973`). -/
private structure UnknownCState (d : ℕ) where
  pos : EuclideanSpace ℝ (Fin d)
  guessExp : ℕ
  halvings : ℕ

/-- Transition function for `UnknownCState`. -/
private noncomputable def unknownCStep {d : ℕ} (st : UnknownCState d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : UnknownCState d := by
  classical
  let c : ℝ := (2 : ℝ) ^ st.guessExp
  exact if oneStepSucceeded st.pos c f then
    ⟨oneStepPath st.pos c f 1, st.guessExp, st.halvings + 1⟩
  else
    ⟨st.pos, st.guessExp + 1, st.halvings⟩

/-- Stage path for `UnknownCState`. -/
private noncomputable def unknownCStagePath {d : ℕ} (st : UnknownCState d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : C(I, EuclideanSpace ℝ (Fin d)) :=
  oneStepPath st.pos ((2 : ℝ) ^ st.guessExp) f

/-- **Theorem `thm:unknownc`** (`main.tex:942-948`): for any dimension `d`, there is a single
deterministic online search strategy (independent of the unknown prediction factor `c* ≥ 1`)
achieving competitive ratio `(12 * c*)^(d + 1)`. -/
theorem exists_searchStrategy_unknown_c (d : ℕ) :
    ∃ S : SearchStrategy d IsPrediction,
      S.IsUnknownCCompetitive (fun cStar => (12 * cStar) ^ (d + 1)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let S : SearchStrategy 0 IsPrediction :=
      { path := fun _ _ => ContinuousMap.const I 0
        start_zero := fun _ _ => rfl
        causal := fun _ _ _ _ _ _ _ _ => rfl }
    refine ⟨S, ?_⟩
    rw [SearchStrategy.isUnknownCCompetitive_iff]
    intro cStar _ t f _
    exact ⟨Subsingleton.elim _ _, by simp [S]⟩
  · let initSt : UnknownCState d := ⟨0, 1, 0⟩
    let stateSeq : (EuclideanSpace ℝ (Fin d) → ℝ) → ℕ → UnknownCState d :=
      fun f n => Nat.rec initSt (fun _ st => unknownCStep st f) n
    have hseq0 (f : EuclideanSpace ℝ (Fin d) → ℝ) : stateSeq f 0 = initSt := rfl
    have hseqS (f : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
        stateSeq f (n + 1) = unknownCStep (stateSeq f n) f := rfl
    have hmatch (f : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
        unknownCStagePath (stateSeq f n) f 1 =
          unknownCStagePath (stateSeq f (n + 1)) f 0 := by
      rw [hseqS]
      unfold unknownCStagePath
      rw [oneStepPath_zero]
      classical
      unfold unknownCStep
      dsimp only
      split_ifs with hok
      · rfl
      · rw [oneStepSucceeded_iff] at hok
        push Not at hok
        have hnone : firstHit (canonicalNetList (stateSeq f n).pos
            (f (stateSeq f n).pos) ((2 : ℝ) ^ (stateSeq f n).guessExp))
            (f (stateSeq f n).pos / 2) f = none := by
          cases hfh : firstHit _ _ f with
          | none => rfl
          | some _ => simp [hfh] at hok
        rw [oneStepPath_eq]
        exact listSearchPath_one_of_none _ _ _ f hnone
    have hstage_causal : ∀ (st : UnknownCState d) (f g : EuclideanSpace ℝ (Fin d) → ℝ) (r : I),
        (∀ u ≤ r, f (unknownCStagePath st f u) = g (unknownCStagePath st f u)) →
        ∀ u ≤ r, unknownCStagePath st f u = unknownCStagePath st g u := by
      intro st f g r hfg u hu
      have hfp_eq : f st.pos = g st.pos := by
        have h := hfg 0 (Set.Icc.coe_nonneg r)
        rwa [unknownCStagePath, oneStepPath_zero] at h
      have hLeq : canonicalNetList st.pos (f st.pos) ((2 : ℝ) ^ st.guessExp) =
          canonicalNetList st.pos (g st.pos) ((2 : ℝ) ^ st.guessExp) := by rw [hfp_eq]
      unfold unknownCStagePath
      rw [oneStepPath_eq, oneStepPath_eq, ← hLeq, ← hfp_eq]
      exact listSearchPath_causal st.pos _ (f st.pos / 2) r
        (by simpa only [unknownCStagePath, oneStepPath_eq] using hfg) u hu
    have hstep_causal : ∀ (st : UnknownCState d) (f g : EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ u : I, f (unknownCStagePath st f u) = g (unknownCStagePath st f u)) →
        unknownCStep st f = unknownCStep st g := by
      intro st f g hfg
      have hfp_eq : f st.pos = g st.pos := by
        have h := hfg 0
        rwa [unknownCStagePath, oneStepPath_zero] at h
      have hpath_eq : ∀ u : I, unknownCStagePath st f u = unknownCStagePath st g u :=
        fun u => hstage_causal st f g 1 (fun v _ => hfg v) u u.2.2
      have h1_eq : oneStepPath st.pos ((2 : ℝ) ^ st.guessExp) f 1 =
          oneStepPath st.pos ((2 : ℝ) ^ st.guessExp) g 1 := hpath_eq 1
      let L := canonicalNetList st.pos (f st.pos) ((2 : ℝ) ^ st.guessExp)
      have hL_eq : canonicalNetList st.pos (g st.pos) ((2 : ℝ) ^ st.guessExp) = L := by
        rw [← hfp_eq]
      have hsuc_iff : oneStepSucceeded st.pos ((2 : ℝ) ^ st.guessExp) f ↔
          oneStepSucceeded st.pos ((2 : ℝ) ^ st.guessExp) g := by
        rw [oneStepSucceeded_iff, oneStepSucceeded_iff, hL_eq, ← hfp_eq]
        constructor
        · rintro (hle | hsome)
          · exact Or.inl hle
          · right
            rcases Option.isSome_iff_exists.mp hsome with ⟨i₀, hfh⟩
            obtain ⟨hi₀, hfi₀, hno_f⟩ := firstHit_eq_some_iff.mp hfh
            have hfg_i (i : ℕ) (hi : i < L.length)
                (hno : ∀ j (hj : j < i), f st.pos / 2 < f (L[j]'(hj.trans hi))) :
                f L[i] = g L[i] := by
              let m := L.length + 1
              have hm : 0 < m := Nat.succ_pos L.length
              let tTime : I := ⟨((i + 1 : ℕ) : ℝ) / m, by
                refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hm)).mpr ?_⟩
                exact_mod_cast (by omega : i + 1 ≤ m)⟩
              have hval : unknownCStagePath st f tTime = L[i] := by
                unfold unknownCStagePath
                rw [oneStepPath_eq]
                exact listSearchPath_at_before st.pos L (f st.pos / 2) f hi
                  (fun j hj => hno j hj)
              have h := hfg tTime
              rwa [hval] at h
            have hgi₀ : g L[i₀] ≤ f st.pos / 2 := by
              rw [← hfg_i i₀ hi₀ (fun j hj => hno_f j hj)]
              exact hfi₀
            have hne : firstHit L (f st.pos / 2) g ≠ none := by
              intro hnone
              linarith [(firstHit_eq_none_iff.mp hnone) i₀ hi₀]
            exact Option.isSome_iff_ne_none.mpr hne
        · rintro (hle | hsome)
          · exact Or.inl hle
          · right
            by_contra hnot
            have hnone : firstHit L (f st.pos / 2) f = none :=
              Option.not_isSome_iff_eq_none.mp hnot
            have hall_f := firstHit_eq_none_iff.mp hnone
            rcases Option.isSome_iff_exists.mp hsome with ⟨i₀, hfh⟩
            obtain ⟨hi₀, hgi₀, _⟩ := firstHit_eq_some_iff.mp hfh
            let m := L.length + 1
            have hm : 0 < m := Nat.succ_pos L.length
            let tTime : I := ⟨((i₀ + 1 : ℕ) : ℝ) / m, by
              refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hm)).mpr ?_⟩
              exact_mod_cast (by omega : i₀ + 1 ≤ m)⟩
            have hval : unknownCStagePath st f tTime = L[i₀] := by
              unfold unknownCStagePath
              rw [oneStepPath_eq]
              exact listSearchPath_at_before st.pos L (f st.pos / 2) f hi₀
                (fun j hj => hall_f j (hj.trans hi₀))
            have h := hfg tTime
            rw [hval] at h
            linarith [hall_f i₀ hi₀]
      classical
      unfold unknownCStep
      simp only [hsuc_iff, h1_eq]
    have hrun_props {cStar : ℝ} (hcStar : 1 ≤ cStar)
        {t : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (hf : IsCPrediction cStar t f) :
        (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : I,
          dist (unknownCStagePath (stateSeq f n) f s) t ≤ ε) ∧
        (∑' n, pathLength (unknownCStagePath (stateSeq f n) f)) ≤
          ENNReal.ofReal ((12 * cStar) ^ (d + 1) * dist 0 t) := by
      have hexK : ∃ k : ℕ, 1 ≤ k ∧ cStar ≤ (2 : ℝ) ^ k := by
        obtain ⟨k, hk⟩ := exists_nat_gt cStar
        refine ⟨k + 1, by omega, ?_⟩
        have hpow : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
        push_cast at hpow
        linarith
      classical
      set K : ℕ := Nat.find hexK
      have hKspec : 1 ≤ K ∧ cStar ≤ (2 : ℝ) ^ K := Nat.find_spec hexK
      have hK1 : 1 ≤ K := hKspec.1
      have hKc : cStar ≤ (2 : ℝ) ^ K := hKspec.2
      have h2K_le : (2 : ℝ) ^ K ≤ 2 * cStar := by
        rcases eq_or_lt_of_le hK1 with hKeq | hKgt
        · rw [← hKeq, pow_one]; linarith
        · have hmin := Nat.find_min hexK (Nat.sub_lt (by omega) Nat.zero_lt_one)
          have h1 : 1 ≤ K - 1 := by omega
          have hlt : (2 : ℝ) ^ (K - 1) < cStar := by
            by_contra hle
            push Not at hle
            exact hmin ⟨h1, hle⟩
          have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          linarith
      have hinv : ∀ n : ℕ,
          1 ≤ (stateSeq f n).guessExp ∧
          (stateSeq f n).guessExp ≤ K ∧
          (stateSeq f n).halvings + ((stateSeq f n).guessExp - 1) = n ∧
          f (stateSeq f n).pos ≤ f 0 * (1 / 2 : ℝ) ^ (stateSeq f n).halvings := by
        intro n
        induction n with
        | zero => simp [hseq0, initSt, hK1]
        | succ n ih =>
          obtain ⟨hge1, hleK, hsum, hdec⟩ := ih
          rw [hseqS]
          unfold unknownCStep
          dsimp only
          set p := (stateSeq f n).pos
          set j := (stateSeq f n).guessExp
          set i := (stateSeq f n).halvings
          have h2j_ge1 : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          split_ifs with hok
          · refine ⟨hge1, hleK, by dsimp; omega, ?_⟩
            dsimp only
            rw [pow_succ, oneStepPath_eq]
            rw [oneStepSucceeded_iff] at hok
            rcases hok with hfp0 | hsome
            · have hfp_eq : f p = 0 := le_antisymm hfp0 (hf.nonneg p)
              have hL0 : canonicalNetList p (f p) ((2 : ℝ) ^ j) = [] := by
                rw [hfp_eq]; exact canonicalNetList_zero p _
              have hnone :
                  firstHit (canonicalNetList p (f p) ((2 : ℝ) ^ j)) (f p / 2) f = none := by
                rw [hL0, firstHit_eq_none_iff]; intro k hk; simp at hk
              have h1 := listSearchPath_one_of_none p _ _ f hnone
              rw [h1, hfp_eq]
              have := hf.nonneg 0
              positivity
            · rcases Option.isSome_iff_exists.mp hsome with ⟨i₀, hfh⟩
              obtain ⟨_, h1, hle⟩ := listSearchPath_one_of_hit p _ _ f hfh
              rw [h1]
              linarith
          · have hjltK : j < K := by
              rw [oneStepSucceeded_iff] at hok
              push Not at hok
              obtain ⟨hfp_pos, hnotSome⟩ := hok
              have hnone :
                  firstHit (canonicalNetList p (f p) ((2 : ℝ) ^ j)) (f p / 2) f = none :=
                Option.not_isSome_iff_eq_none.mp hnotSome
              obtain ⟨_, hcov, _, _⟩ := canonicalNetList_spec p hfp_pos h2j_ge1
              have ht_in : t ∈ Metric.closedBall p (f p) := by
                rw [Metric.mem_closedBall, dist_comm]; exact hf.dist_le p
              obtain ⟨q, hqL, hqt⟩ := hcov t ht_in
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hqL
              have hgt := (firstHit_eq_none_iff.mp hnone) k hk
              have hdist : dist (canonicalNetList p (f p) ((2 : ℝ) ^ j))[k] t ≤
                  f p / (2 * (2 : ℝ) ^ j) := by rwa [dist_comm]
              have hle := (hf.le_mul_dist _).trans
                (mul_le_mul_of_nonneg_left hdist (by linarith : (0 : ℝ) ≤ cStar))
              have hlt_c : (2 : ℝ) ^ j < cStar := by
                by_contra hge
                push Not at hge
                have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
                have hbound : cStar * (f p / (2 * (2 : ℝ) ^ j)) ≤ f p / 2 := by
                  have h1 : cStar * (f p / (2 * (2 : ℝ) ^ j)) =
                      (cStar / (2 : ℝ) ^ j) * (f p / 2) := by field_simp [h2j_pos.ne']
                  rw [h1]
                  have hdiv : cStar / (2 : ℝ) ^ j ≤ 1 := (div_le_one h2j_pos).mpr hge
                  nlinarith
                linarith
              have hpow_lt : (2 : ℝ) ^ j < (2 : ℝ) ^ K := hlt_c.trans_le hKc
              by_contra hgeK
              push Not at hgeK
              have hle_pow : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ j :=
                pow_le_pow_right₀ (by norm_num) hgeK
              linarith
            refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, hdec⟩
      have hhalv_mono : Monotone (fun n => (stateSeq f n).halvings) := by
        refine monotone_nat_of_le_succ fun n => ?_
        rw [hseqS]; unfold unknownCStep; dsimp only; split_ifs <;> simp
      have hguess_mono : Monotone (fun n => (stateSeq f n).guessExp) := by
        refine monotone_nat_of_le_succ fun n => ?_
        rw [hseqS]; unfold unknownCStep; dsimp only; split_ifs <;> simp
      have hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : I,
          dist (unknownCStagePath (stateSeq f n) f s) t ≤ ε := by
        intro ε hε
        let C : ℝ := 2 * f 0 + 1
        have hC_pos : 0 < C := by have := hf.nonneg 0; positivity
        obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε hC_pos)
          (show (1 / 2 : ℝ) < 1 by norm_num)
        refine ⟨M + K, fun n hn s => ?_⟩
        obtain ⟨hge1, hleK, hsum, hdec⟩ := hinv n
        have hiM : M ≤ (stateSeq f n).halvings := by omega
        have h2j_ge1 : 1 ≤ (2 : ℝ) ^ (stateSeq f n).guessExp := one_le_pow₀ (by norm_num)
        have hfp_nn : 0 ≤ f (stateSeq f n).pos := hf.nonneg _
        have hsub : ∀ q ∈ canonicalNetList (stateSeq f n).pos (f (stateSeq f n).pos)
            ((2 : ℝ) ^ (stateSeq f n).guessExp),
            q ∈ Metric.closedBall (stateSeq f n).pos (f (stateSeq f n).pos) := by
          rcases hfp_nn.eq_or_lt with hfp0 | hfp_pos
          · intro q hq
            have hL0 : canonicalNetList (stateSeq f n).pos (f (stateSeq f n).pos)
                ((2 : ℝ) ^ (stateSeq f n).guessExp) = [] := by
              rw [← hfp0]; exact canonicalNetList_zero _ _
            rw [hL0] at hq; simp at hq
          · exact (canonicalNetList_spec _ hfp_pos h2j_ge1).1
        have hmem := listSearchPath_mem_convex (stateSeq f n).pos _
          (f (stateSeq f n).pos / 2) f
          (convex_closedBall _ _) (Metric.mem_closedBall_self hfp_nn) hsub s
        rw [Metric.mem_closedBall] at hmem
        have hdist2 :
            dist (unknownCStagePath (stateSeq f n) f s) t ≤ 2 * f (stateSeq f n).pos := by
          unfold unknownCStagePath
          rw [oneStepPath_eq]
          linarith [dist_triangle
            (listSearchPath (stateSeq f n).pos
              (canonicalNetList (stateSeq f n).pos (f (stateSeq f n).pos)
                ((2 : ℝ) ^ (stateSeq f n).guessExp))
              (f (stateSeq f n).pos / 2) f s)
            (stateSeq f n).pos t, hf.dist_le (stateSeq f n).pos]
        have hpow : (1 / 2 : ℝ) ^ (stateSeq f n).halvings ≤ (1 / 2 : ℝ) ^ M :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hiM
        have hlt : (1 / 2 : ℝ) ^ (stateSeq f n).halvings * C < ε :=
          (lt_div_iff₀ hC_pos).mp (hpow.trans_lt hM)
        have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (stateSeq f n).halvings := by positivity
        calc dist (unknownCStagePath (stateSeq f n) f s) t
            ≤ 2 * f (stateSeq f n).pos := hdist2
          _ ≤ 2 * (f 0 * (1 / 2 : ℝ) ^ (stateSeq f n).halvings) := by linarith
          _ = (1 / 2 : ℝ) ^ (stateSeq f n).halvings * (2 * f 0) := by ring
          _ ≤ (1 / 2 : ℝ) ^ (stateSeq f n).halvings * C :=
              mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hpow_nn
          _ ≤ ε := hlt.le
      have hlen : (∑' n, pathLength (unknownCStagePath (stateSeq f n) f)) ≤
          ENNReal.ofReal ((12 * cStar) ^ (d + 1) * dist 0 t) := by
        rw [ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun N => ?_
        have hstage_len (n : ℕ) :
            pathLength (unknownCStagePath (stateSeq f n) f) ≤
              ENNReal.ofReal (2 * (6 * (2 : ℝ) ^ (stateSeq f n).guessExp) ^ d *
                (f 0 * (1 / 2 : ℝ) ^ (stateSeq f n).halvings)) := by
          obtain ⟨hge1, _, _, hdec⟩ := hinv n
          have h2j_ge1 : 1 ≤ (2 : ℝ) ^ (stateSeq f n).guessExp := one_le_pow₀ (by norm_num)
          have hfp_nn : 0 ≤ f (stateSeq f n).pos := hf.nonneg _
          have h1 : pathLength (unknownCStagePath (stateSeq f n) f) ≤
              ENNReal.ofReal (2 * (6 * (2 : ℝ) ^ (stateSeq f n).guessExp) ^ d *
                f (stateSeq f n).pos) := by
            unfold unknownCStagePath
            rw [oneStepPath_eq]
            rcases hfp_nn.eq_or_lt with hfp0 | hfp_pos
            · have hL0 : canonicalNetList (stateSeq f n).pos (f (stateSeq f n).pos)
                  ((2 : ℝ) ^ (stateSeq f n).guessExp) = [] := by
                rw [← hfp0]; exact canonicalNetList_zero _ _
              rw [hL0]
              have h := pathLength_listSearchPath_ball_le (stateSeq f n).pos [] hfp_nn
                (by simp) (f (stateSeq f n).pos / 2) f
              simpa [← hfp0] using h
            · obtain ⟨hsub, _, _, h6⟩ := canonicalNetList_spec _ hfp_pos h2j_ge1
              refine (pathLength_listSearchPath_ball_le _ _ hfp_nn hsub _ f).trans ?_
              refine ENNReal.ofReal_le_ofReal ?_
              have := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 2 by norm_num)
              exact mul_le_mul_of_nonneg_right this hfp_nn
          exact h1.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hdec (by positivity)))
        let O1 : Finset ℕ := (Finset.range N).filter fun n =>
          oneStepSucceeded (stateSeq f n).pos ((2 : ℝ) ^ (stateSeq f n).guessExp) f
        let O2 : Finset ℕ := (Finset.range N).filter fun n =>
          ¬ oneStepSucceeded (stateSeq f n).pos ((2 : ℝ) ^ (stateSeq f n).guessExp) f
        have hsplit :
            ∑ n ∈ Finset.range N, pathLength (unknownCStagePath (stateSeq f n) f) =
              (∑ n ∈ O1, pathLength (unknownCStagePath (stateSeq f n) f)) +
              (∑ n ∈ O2, pathLength (unknownCStagePath (stateSeq f n) f)) :=
          (Finset.sum_filter_add_sum_filter_not (Finset.range N) _ _).symm
        rw [hsplit]
        have hf0_nn : 0 ≤ f 0 := hf.nonneg 0
        have hO1_le : ∑ n ∈ O1, pathLength (unknownCStagePath (stateSeq f n) f) ≤
            ENNReal.ofReal (4 * (12 * cStar) ^ d * f 0) := by
          have hinj1 : Set.InjOn (fun n => (stateSeq f n).halvings) (O1 : Set ℕ) := by
            intro a ha b hb hab
            by_contra hne
            have hstep_inc (k : ℕ) (hk : k ∈ O1) :
                (stateSeq f k).halvings + 1 = (stateSeq f (k + 1)).halvings := by
              have hok := (Finset.mem_filter.mp hk).2
              rw [hseqS]; unfold unknownCStep; simp only [hok, ↓reduceIte]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h1 := hstep_inc a ha
              have h2 := hhalv_mono (Nat.succ_le_of_lt hlt)
              dsimp only at hab h2
              rw [Nat.succ_eq_add_one] at h2
              omega
            · have h1 := hstep_inc b hb
              have h2 := hhalv_mono (Nat.succ_le_of_lt hgt)
              dsimp only at hab h2
              rw [Nat.succ_eq_add_one] at h2
              omega
          have hterm1 : ∀ n ∈ O1, pathLength (unknownCStagePath (stateSeq f n) f) ≤
              ENNReal.ofReal
                (2 * (12 * cStar) ^ d * (f 0 * (1 / 2 : ℝ) ^ (stateSeq f n).halvings)) := by
            intro n _
            refine (hstage_len n).trans (ENNReal.ofReal_le_ofReal ?_)
            have hleK := (hinv n).2.1
            have hpow : (2 : ℝ) ^ (stateSeq f n).guessExp ≤ 2 * cStar :=
              (pow_le_pow_right₀ (by norm_num) hleK).trans h2K_le
            have h6 : (6 * (2 : ℝ) ^ (stateSeq f n).guessExp) ^ d ≤ (12 * cStar) ^ d :=
              pow_le_pow_left₀ (by positivity) (by linarith) d
            have hfac_nn : 0 ≤ f 0 * (1 / 2 : ℝ) ^ (stateSeq f n).halvings := by positivity
            have h2 := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 2 by norm_num)
            exact mul_le_mul_of_nonneg_right h2 hfac_nn
          let M1 : ℕ := N + 1
          have hmaps1 : Set.MapsTo (fun n => (stateSeq f n).halvings) (O1 : Set ℕ)
              (Finset.range M1 : Set ℕ) := by
            intro n hn
            have hnN := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
            have hsum := (hinv n).2.2.1
            dsimp only
            exact Finset.mem_range.mpr (by omega)
          calc ∑ n ∈ O1, pathLength (unknownCStagePath (stateSeq f n) f)
              ≤ ∑ n ∈ O1, ENNReal.ofReal
                  (2 * (12 * cStar) ^ d * (f 0 * (1 / 2 : ℝ) ^ (stateSeq f n).halvings)) :=
                Finset.sum_le_sum hterm1
            _ = ∑ i ∈ O1.image (fun n => (stateSeq f n).halvings), ENNReal.ofReal
                  (2 * (12 * cStar) ^ d * (f 0 * (1 / 2 : ℝ) ^ i)) :=
                (Finset.sum_image
                  (f := fun i => ENNReal.ofReal (2 * (12 * cStar) ^ d * (f 0 * (1 / 2 : ℝ) ^ i)))
                  (fun a ha b hb hab => hinj1 ha hb hab)).symm
            _ ≤ ∑ i ∈ Finset.range M1, ENNReal.ofReal
                  (2 * (12 * cStar) ^ d * (f 0 * (1 / 2 : ℝ) ^ i)) :=
                Finset.sum_le_sum_of_subset
                  (Finset.image_subset_iff.mpr fun n hn => hmaps1 hn)
            _ = ENNReal.ofReal (∑ i ∈ Finset.range M1,
                  2 * (12 * cStar) ^ d * (f 0 * (1 / 2 : ℝ) ^ i)) := by
                symm
                exact ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
            _ ≤ ENNReal.ofReal (4 * (12 * cStar) ^ d * f 0) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hgeom : ∑ i ∈ Finset.range M1, (1 / 2 : ℝ) ^ i ≤ 2 := by
                  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                  have hrew :
                      ((1 / 2 : ℝ) ^ M1 - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M1 := by ring
                  rw [hrew]
                  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M1 := by positivity
                  linarith
                have hfact :
                    ∑ i ∈ Finset.range M1, 2 * (12 * cStar) ^ d * (f 0 * (1 / 2 : ℝ) ^ i) =
                      (2 * (12 * cStar) ^ d * f 0) * ∑ i ∈ Finset.range M1, (1 / 2 : ℝ) ^ i := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                rw [hfact]
                have hnn : 0 ≤ 2 * (12 * cStar) ^ d * f 0 := by positivity
                nlinarith
        have hO2_le : ∑ n ∈ O2, pathLength (unknownCStagePath (stateSeq f n) f) ≤
            ENNReal.ofReal (4 * (12 * cStar) ^ d * f 0) := by
          have hinj2 : Set.InjOn (fun n => (stateSeq f n).guessExp) (O2 : Set ℕ) := by
            intro a ha b hb hab
            by_contra hne
            have hstep_inc (k : ℕ) (hk : k ∈ O2) :
                (stateSeq f k).guessExp + 1 = (stateSeq f (k + 1)).guessExp := by
              have hnok := (Finset.mem_filter.mp hk).2
              rw [hseqS]; unfold unknownCStep; simp only [hnok, ↓reduceIte]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h1 := hstep_inc a ha
              have h2 := hguess_mono (Nat.succ_le_of_lt hlt)
              dsimp only at hab h2
              rw [Nat.succ_eq_add_one] at h2
              omega
            · have h1 := hstep_inc b hb
              have h2 := hguess_mono (Nat.succ_le_of_lt hgt)
              dsimp only at hab h2
              rw [Nat.succ_eq_add_one] at h2
              omega
          have hmaps2 : Set.MapsTo (fun n => (stateSeq f n).guessExp) (O2 : Set ℕ)
              (Finset.Ico 1 K : Set ℕ) := by
            intro n hn
            have hnok := (Finset.mem_filter.mp hn).2
            have hge1 := (hinv n).1
            have hnext_leK := (hinv (n + 1)).2.1
            have hinc : (stateSeq f (n + 1)).guessExp = (stateSeq f n).guessExp + 1 := by
              rw [hseqS]; unfold unknownCStep; simp only [hnok, ↓reduceIte]
            dsimp only
            exact Finset.mem_Ico.mpr ⟨hge1, by omega⟩
          have hterm2 : ∀ n ∈ O2, pathLength (unknownCStagePath (stateSeq f n) f) ≤
              ENNReal.ofReal (2 * (6 * (2 : ℝ) ^ (stateSeq f n).guessExp) ^ d * f 0) := by
            intro n _
            refine (hstage_len n).trans (ENNReal.ofReal_le_ofReal ?_)
            have hpow_le : (1 / 2 : ℝ) ^ (stateSeq f n).halvings ≤ 1 :=
              pow_le_one₀ (by norm_num) (by norm_num)
            have hmul : f 0 * (1 / 2 : ℝ) ^ (stateSeq f n).halvings ≤ f 0 := by nlinarith
            exact mul_le_mul_of_nonneg_left hmul (by positivity)
          calc ∑ n ∈ O2, pathLength (unknownCStagePath (stateSeq f n) f)
              ≤ ∑ n ∈ O2, ENNReal.ofReal
                  (2 * (6 * (2 : ℝ) ^ (stateSeq f n).guessExp) ^ d * f 0) :=
                Finset.sum_le_sum hterm2
            _ = ∑ j ∈ O2.image (fun n => (stateSeq f n).guessExp),
                  ENNReal.ofReal (2 * (6 * (2 : ℝ) ^ j) ^ d * f 0) :=
                (Finset.sum_image
                  (f := fun j => ENNReal.ofReal (2 * (6 * (2 : ℝ) ^ j) ^ d * f 0))
                  (fun a ha b hb hab => hinj2 ha hb hab)).symm
            _ ≤ ∑ j ∈ Finset.Ico 1 K, ENNReal.ofReal (2 * (6 * (2 : ℝ) ^ j) ^ d * f 0) :=
                Finset.sum_le_sum_of_subset
                  (Finset.image_subset_iff.mpr fun n hn => hmaps2 hn)
            _ = ENNReal.ofReal (∑ j ∈ Finset.Ico 1 K, 2 * (6 * (2 : ℝ) ^ j) ^ d * f 0) := by
                symm
                exact ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
            _ ≤ ENNReal.ofReal (4 * (12 * cStar) ^ d * f 0) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hrew :
                    ∑ j ∈ Finset.Ico 1 K, 2 * (6 * (2 : ℝ) ^ j) ^ d * f 0 =
                      (2 * 6 ^ d * f 0) * ∑ j ∈ Finset.Ico 1 K, ((2 : ℝ) ^ d) ^ j := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [mul_pow, ← pow_mul, mul_comm j d, pow_mul]
                  ring
                rw [hrew]
                set r : ℝ := (2 : ℝ) ^ d
                have hr2 : 2 ≤ r := by
                  have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
                  simpa [r] using h1
                have hr_ne1 : r ≠ 1 := by linarith
                have hgeom_Ico : ∑ j ∈ Finset.Ico 1 K, r ^ j ≤ r ^ K / (r - 1) := by
                  have hsub : Finset.Ico 1 K ⊆ Finset.range K :=
                    fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
                  have hle : ∑ j ∈ Finset.Ico 1 K, r ^ j ≤ ∑ j ∈ Finset.range K, r ^ j :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
                  refine hle.trans ?_
                  rw [geom_sum_eq hr_ne1]
                  have hr1_pos : 0 < r - 1 := by linarith
                  rw [div_le_div_iff_of_pos_right hr1_pos]
                  linarith
                have hrK : r ^ K ≤ (2 * cStar) ^ d := by
                  dsimp [r]
                  rw [← pow_mul, mul_comm d K, pow_mul]
                  exact pow_le_pow_left₀ (by positivity) h2K_le d
                have hfrac : 2 * (6 : ℝ) ^ d / (r - 1) ≤ 4 * (3 : ℝ) ^ d := by
                  have hr1_pos : 0 < r - 1 := by linarith
                  rw [div_le_iff₀ hr1_pos]
                  have h6r : (6 : ℝ) ^ d = r * (3 : ℝ) ^ d := by
                    dsimp [r]; rw [← mul_pow]; norm_num
                  rw [h6r]
                  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) d]
                have h6_le_12 : (3 : ℝ) ^ d * (2 * cStar) ^ d ≤ (12 * cStar) ^ d := by
                  rw [← mul_pow]
                  exact pow_le_pow_left₀ (by positivity) (by linarith) d
                calc (2 * 6 ^ d * f 0) * ∑ j ∈ Finset.Ico 1 K, r ^ j
                    ≤ (2 * 6 ^ d * f 0) * (r ^ K / (r - 1)) :=
                      mul_le_mul_of_nonneg_left hgeom_Ico (by positivity)
                  _ = (2 * 6 ^ d / (r - 1)) * r ^ K * f 0 := by ring
                  _ ≤ (4 * 3 ^ d) * (2 * cStar) ^ d * f 0 := by
                      have h1 := mul_le_mul hfrac hrK (by positivity) (by positivity)
                      exact mul_le_mul_of_nonneg_right h1 hf0_nn
                  _ = 4 * ((3 : ℝ) ^ d * (2 * cStar) ^ d) * f 0 := by ring
                  _ ≤ 4 * (12 * cStar) ^ d * f 0 := by
                      have h1 := mul_le_mul_of_nonneg_left h6_le_12 (show (0 : ℝ) ≤ 4 by norm_num)
                      exact mul_le_mul_of_nonneg_right h1 hf0_nn
        calc (∑ n ∈ O1, pathLength (unknownCStagePath (stateSeq f n) f)) +
              (∑ n ∈ O2, pathLength (unknownCStagePath (stateSeq f n) f))
            ≤ ENNReal.ofReal (4 * (12 * cStar) ^ d * f 0) +
              ENNReal.ofReal (4 * (12 * cStar) ^ d * f 0) := add_le_add hO1_le hO2_le
          _ = ENNReal.ofReal (8 * (12 * cStar) ^ d * f 0) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
          _ ≤ ENNReal.ofReal ((12 * cStar) ^ (d + 1) * dist 0 t) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hf0_le : f 0 ≤ cStar * dist 0 t := hf.le_mul_dist 0
              have h12_nn : 0 ≤ (12 * cStar) ^ d := by positivity
              calc 8 * (12 * cStar) ^ d * f 0
                  ≤ 8 * (12 * cStar) ^ d * (cStar * dist 0 t) :=
                    mul_le_mul_of_nonneg_left hf0_le (by positivity)
                _ ≤ 12 * (12 * cStar) ^ d * (cStar * dist 0 t) := by
                    nlinarith [mul_nonneg h12_nn (mul_nonneg (by linarith : 0 ≤ cStar)
                      (dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin d))) (y := t)))]
                _ = (12 * cStar) ^ (d + 1) * dist 0 t := by rw [pow_succ]; ring
      exact ⟨hlim, hlen⟩
    have hlim_pred {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsPrediction f) :
        ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : I,
          dist (unknownCStagePath (stateSeq f n) f s)
            (isPrediction_iff.mp hf).choose_spec.2.choose ≤ ε :=
      (hrun_props (isPrediction_iff.mp hf).choose_spec.1
        (isPrediction_iff.mp hf).choose_spec.2.choose_spec).1
    let S : SearchStrategy d IsPrediction :=
      { path := fun f hf =>
          dyadicConcat (fun n => unknownCStagePath (stateSeq f n) f) (hmatch f)
            (isPrediction_iff.mp hf).choose_spec.2.choose (hlim_pred hf)
        start_zero := fun f hf => by
          rw [dyadicConcat_zero, hseq0, unknownCStagePath, oneStepPath_zero]
        causal := fun f hf g hg s hfg u hu =>
          dyadicConcat_causal initSt unknownCStep unknownCStagePath hstage_causal hstep_causal
            stateSeq hseq0 hseqS (hmatch f) (hlim_pred hf)
            (hmatch g) (hlim_pred hg) s hfg u hu }
    refine ⟨S, ?_⟩
    rw [SearchStrategy.isUnknownCCompetitive_iff]
    intro cStar hcStar t f hf
    have hP : IsPrediction f := hf.isPrediction hcStar
    have ht_eq : (isPrediction_iff.mp hP).choose_spec.2.choose = t := by
      have h0 : f (isPrediction_iff.mp hP).choose_spec.2.choose = 0 :=
        (isPrediction_iff.mp hP).choose_spec.2.choose_spec.apply_target
      exact (hf.apply_eq_zero_iff _).mp h0
    refine ⟨?_, ?_⟩
    · change dyadicConcat _ _ (isPrediction_iff.mp hP).choose_spec.2.choose _ 1 = t
      rw [dyadicConcat_one, ht_eq]
    · change pathLength (dyadicConcat (fun n => unknownCStagePath (stateSeq f n) f)
          (hmatch f) (isPrediction_iff.mp hP).choose_spec.2.choose (hlim_pred hP)) ≤
        ENNReal.ofReal ((12 * cStar) ^ (d + 1) * dist 0 t)
      exact (pathLength_dyadicConcat_le _ _ _ _).trans (hrun_props hcStar hf).2

end Papers.arxiv_2408_04964
