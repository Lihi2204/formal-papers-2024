module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v1), https://arxiv.org/abs/2403.01192v1. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01192.RecursiveGrouping

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Composite Separability Grouping (`csgRun`) and Adaptive Algorithms

Formalization of the full executable Composite Separability Grouping (CSG) algorithm from Tian,
Chen, Du, Tang, Jin, and Yen, *"A Composite Decomposition Method for Large-Scale Global
Optimization"* (`arXiv:2403.01192v1`, Section III):

1. **Golden-section coordinate minimizer (`csgGssMin`)**: executes `Optimization.GoldenSection`
   minimization of `-fun t ↦ f (coordReplace cv i t)` over `[lb i, ub i]` for
   `gssMaxItersCorrected (lb i) (ub i) ε` contractions, proving box feasibility
   (`csgGssMin_mem_Icc`) and `ε / 2` convergence under strict unimodality
   (`abs_csgGssMin_sub_le_half`).
2. **Adaptive perturbation probe loop (`probeLoopAux`) and Stage 3–4 classifiers**: faithful
   implementation of the `while` loop in Algorithms 2 (`gsvdPred`, lines 6–13) and 5
   (`rgdInteractsOn`, `rgdFindGroupsOnF`, lines 4–19), proving out-of-bounds/nonzero exit
   soundness (`probeLoopAux_nonzero_or_oob`), single-step evaluation lemmas
   (`probeLoopAux_step_zero`, `probeLoopAux_out_of_bounds_step_zero`), and an explicit Algorithm 5
   multi-group cancellation witness (`rgd_multi_group_cancellation_witness`).
3. **End-to-end `csgRun` pipeline and invariants**: combines `csgBuildArchive` with `csgGssMin`,
   `gsvdPred`, and `nvgRunOnF`, proving unconditional coordinate partition invariants
   (`csgRun_partitions_coords`) and exact reduction to connected-component NVG under
   non-cancellation (`nvgRunOnF_eq_nvgRun_of_agree`).

## Main declarations

- `Papers.arxiv_2403_01192.csgGssMin`, `csgGssMin_mem_Icc`, `abs_csgGssMin_sub_le_half`.
- `Papers.arxiv_2403_01192.gsvdMaxSteps`, `probeLoopAux`, `probeLoopAux_step_zero`,
  `probeLoopAux_out_of_bounds_step_zero`, `probeLoopAux_nonzero_or_oob`, `probeLoopAux_fst_lt`,
  `probeLoopAux_snd_gt`.
- `Papers.arxiv_2403_01192.gsvdPred`, `rgdInteractsOn`, `rgdFindGroupsOnF`, `nvgRunOnF`,
  `rgdFindGroups_congr`, `nvgRunOnF_partition`, `nvgRunOnF_eq_nvgRun_of_agree`,
  `rgd_multi_group_cancellation_witness`.
- `Papers.arxiv_2403_01192.csgRun`, `csgRun_partitions_coords`.

## Source correspondence

Anchored to `TAI_template.tex` (`arXiv:2403.01192v1`, Section III):
- Algorithm 1 (`\label{algorithm_CSG}`, lines 502–539): `csgGssMin`, `csgRun`.
- Algorithm 2 (`\label{algorithm_GSVD}`, lines 577–603): `gsvdMaxSteps`, `probeLoopAux`,
  `gsvdPred`.
- Algorithms 4–5 (`\label{algorithm_NVG}`, lines 705–781):
  `rgdInteractsOn`, `rgdFindGroupsOnF`, `nvgRunOnF`, `rgd_multi_group_cancellation_witness`.
- Equation (13) (`\label{com}`, lines 820–830): `abs_csgGssMin_sub_le_half`.

## Formalization Notes

Algorithm 5 (`\label{algorithm_RGD}`, lines 758–776) tests interaction against the union of active
candidate groups `N`; when multiple interacting groups exert canceling effects at `ub` (witnessed by
`rgd_multi_group_cancellation_witness`), RGD returns `∅` despite individual-group interactions.
Under non-cancellation on unions inside `V`, `nvgRunOnF_eq_nvgRun_of_agree` certifies exact match
with `nvgRun` connected components.
-/

public section

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. Golden-Section Coordinate Minimizer (`csgGssMin`) -/

section GssMinimizer

private lemma goldenLeft_self (a : ℝ) : GoldenSection.goldenLeft a a = a := by
  rw [GoldenSection.goldenLeft_eq_add_div_sq, sub_self, zero_div, add_zero]

private lemma goldenRight_self (a : ℝ) : GoldenSection.goldenRight a a = a := by
  rw [GoldenSection.goldenRight_eq_add_div, sub_self, zero_div, add_zero]

private lemma iterMax_mk_self (g : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    (GoldenSection.Bracket.mk a a).iterMax g n = ⟨a, a⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GoldenSection.Bracket.iterMax_succ, ih, GoldenSection.Bracket.stepMax_def]
    split_ifs
    · exact GoldenSection.Bracket.ext rfl (goldenRight_self a)
    · exact GoldenSection.Bracket.ext (goldenLeft_self a) rfl

/-- Coordinatewise golden-section search minimizer (Algorithm 1, lines 16–17) using
`gssMaxItersCorrected (lb i) (ub i) ε` bracket contractions on `-fun t ↦ f (coordReplace cv i t)`.
-/
noncomputable def csgGssMin {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (ε : ℝ)
    (i : Fin D) (cv : Fin D → ℝ) : ℝ :=
  let Iₘ := (GoldenSection.Bracket.mk (lb i) (ub i)).iterMax
    (-fun t ↦ f (coordReplace cv i t)) (gssMaxItersCorrected (lb i) (ub i) ε)
  (Iₘ.left + Iₘ.right) / 2

theorem csgGssMin_def {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (ε : ℝ)
    (i : Fin D) (cv : Fin D → ℝ) :
    csgGssMin f lb ub ε i cv =
      let Iₘ := (GoldenSection.Bracket.mk (lb i) (ub i)).iterMax
        (-fun t ↦ f (coordReplace cv i t)) (gssMaxItersCorrected (lb i) (ub i) ε)
      (Iₘ.left + Iₘ.right) / 2 := by rfl

/-- Box feasibility `csgGssMin f lb ub ε i cv ∈ Set.Icc (lb i) (ub i)` whenever `lb i ≤ ub i`. -/
theorem csgGssMin_mem_Icc {D : ℕ} (f : (Fin D → ℝ) → ℝ) {lb ub : Fin D → ℝ} {i : Fin D}
    (hlu : lb i ≤ ub i) (ε : ℝ) (cv : Fin D → ℝ) :
    csgGssMin f lb ub ε i cv ∈ Set.Icc (lb i) (ub i) := by
  rcases hlu.eq_or_lt with hEq | hLt
  · rw [csgGssMin_def, ← hEq, iterMax_mk_self]; simp
  · let g : ℝ → ℝ := -fun t ↦ f (coordReplace cv i t)
    let m : ℕ := gssMaxItersCorrected (lb i) (ub i) ε
    let Iₘ := (GoldenSection.Bracket.mk (lb i) (ub i)).iterMax g m
    have hLR : Iₘ.left < Iₘ.right :=
      GoldenSection.Bracket.left_lt_right_iterMax g (I := ⟨lb i, ub i⟩) hLt m
    have hSub : Set.Icc Iₘ.left Iₘ.right ⊆ Set.Icc (lb i) (ub i) :=
      GoldenSection.Bracket.Icc_iterMax_subset g (I := ⟨lb i, ub i⟩) hLt m
    rw [csgGssMin_def]
    exact hSub ⟨by dsimp only [Iₘ, g, m]; linarith, by dsimp only [Iₘ, g, m]; linarith⟩

/-- Coordinatewise `ε / 2` optimality guarantee under strict unimodality of the negated slice
`-fun t ↦ f (coordReplace cv i t)` on `[lb i, ub i]`. -/
theorem abs_csgGssMin_sub_le_half {D : ℕ} {f : (Fin D → ℝ) → ℝ} {lb ub : Fin D → ℝ} {ε : ℝ}
    {i : Fin D} {cv : Fin D → ℝ} {xstar : ℝ} (hlu : lb i < ub i) (hε : 0 < ε)
    (hUni : GoldenSection.IsStrictlyUnimodalOn
      (-fun t ↦ f (coordReplace cv i t)) (lb i) (ub i) xstar) :
    |csgGssMin f lb ub ε i cv - xstar| ≤ ε / 2 := by
  let slice : ℝ → ℝ := fun t ↦ f (coordReplace cv i t)
  let g : ℝ → ℝ := -slice
  let m : ℕ := gssMaxItersCorrected (lb i) (ub i) ε
  let Iₘ := (GoldenSection.Bracket.mk (lb i) (ub i)).iterMax g m
  have hMem : xstar ∈ Set.Icc Iₘ.left Iₘ.right :=
    GoldenSection.mem_Icc_iterMax_of_isStrictlyUnimodalOn (I := ⟨lb i, ub i⟩) hlu hUni m
  have hWid : Iₘ.width ≤ ε := width_iterMax_gssMaxItersCorrected_le slice hlu hε
  rw [GoldenSection.Bracket.width_def] at hWid
  rw [csgGssMin_def]
  change |(Iₘ.left + Iₘ.right) / 2 - xstar| ≤ ε / 2
  rw [abs_le]
  exact ⟨by linarith [hMem.2, hWid], by linarith [hMem.1, hWid]⟩

end GssMinimizer

/-! ### 2. Adaptive Probe Loop, GSVD Predicate, and RGD/NVG Execution -/

section AdaptiveProbeAndStages

/-- Maximum adaptive step-growth index exceeding `(ub - lb) / δ`, guaranteeing out-of-bounds
termination of `probeLoopAux` when zero differences persist. -/
noncomputable def gsvdMaxSteps (lb ub δ : ℝ) : ℕ :=
  Int.toNat ⌈max 0 ((ub - lb) / δ)⌉ + 2

theorem gsvdMaxSteps_def (lb ub δ : ℝ) :
    gsvdMaxSteps lb ub δ = Int.toNat ⌈max 0 ((ub - lb) / δ)⌉ + 2 := by rfl

theorem two_le_gsvdMaxSteps (lb ub δ : ℝ) : 2 ≤ gsvdMaxSteps lb ub δ := by
  rw [gsvdMaxSteps_def]; omega

/-- Adaptive perturbation loop shared by Algorithm 2 (GSVD, lines 6–13) and Algorithm 5 (RGD,
lines 4–11): doubles perturbation exponentially by `10 ^ t` until leaving `[lb i, ub i]` or
observing nonzero fitness differences on both sides. -/
noncomputable def probeLoopAux {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub base : Fin D → ℝ)
    (i : Fin D) (δ : ℝ) (t maxT : ℕ) : ℝ × ℝ :=
  let xl := base i - gsvdStepRadius δ t
  let xr := base i + gsvdStepRadius δ t
  if xl < lb i ∨ ub i < xr then (xl, xr)
  else
    let dl := f (coordReplace base i xl) - f base
    let dr := f (coordReplace base i xr) - f base
    if dl = 0 ∨ dr = 0 then
      if t + 1 < maxT then probeLoopAux f lb ub base i δ (t + 1) maxT else (xl, xr)
    else (xl, xr)
termination_by maxT - t

/-- Single-step evaluation of `probeLoopAux` at `t = 0` when both probes stay in bounds and yield
nonzero fitness differences. -/
theorem probeLoopAux_step_zero {D : ℕ} {f : (Fin D → ℝ) → ℝ} {lb ub base : Fin D → ℝ}
    {i : Fin D} {δ : ℝ} {maxT : ℕ}
    (hLeft : lb i ≤ base i - δ) (hRight : base i + δ ≤ ub i)
    (hdl : f (coordReplace base i (base i - δ)) - f base ≠ 0)
    (hdr : f (coordReplace base i (base i + δ)) - f base ≠ 0) :
    probeLoopAux f lb ub base i δ 0 maxT = (base i - δ, base i + δ) := by
  rw [probeLoopAux]
  simp only [gsvdStepRadius_zero, not_lt.mpr hLeft, not_lt.mpr hRight, or_self, ↓reduceIte,
    hdl, hdr, or_self]

/-- Immediate out-of-bounds termination of `probeLoopAux` at `t = 0`. -/
theorem probeLoopAux_out_of_bounds_step_zero {D : ℕ} (f : (Fin D → ℝ) → ℝ)
    {lb ub base : Fin D → ℝ} {i : Fin D} {δ : ℝ} (maxT : ℕ)
    (hoob : base i - δ < lb i ∨ ub i < base i + δ) :
    probeLoopAux f lb ub base i δ 0 maxT = (base i - δ, base i + δ) := by
  rw [probeLoopAux]
  simp only [gsvdStepRadius_zero, hoob, ↓reduceIte]

private lemma nat_lt_ten_pow_real (n : ℕ) : (n : ℝ) < (10 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ n from one_le_pow₀ (by norm_num)]

private lemma probeLoopAux_nonzero_or_oob_aux {D : ℕ} (f : (Fin D → ℝ) → ℝ)
    {lb ub base : Fin D → ℝ} {i : Fin D} {δ : ℝ} (hBase : base i ∈ Set.Icc (lb i) (ub i))
    (hδ : 0 < δ) :
    let T := Int.toNat ⌈max 0 ((ub i - lb i) / δ)⌉
    ∀ k t : ℕ, k = T + 2 - t → t ≤ T →
      let lr := probeLoopAux f lb ub base i δ t (T + 2)
      (lr.1 < lb i ∨ ub i < lr.2) ∨
        (f (coordReplace base i lr.1) - f base ≠ 0 ∧
          f (coordReplace base i lr.2) - f base ≠ 0) := by
  intro T k
  induction k with
  | zero => intro t hk ht; omega
  | succ k ih =>
    intro t hk ht
    rw [probeLoopAux]
    set xl := base i - gsvdStepRadius δ t
    set xr := base i + gsvdStepRadius δ t
    by_cases hoob : xl < lb i ∨ ub i < xr
    · rw [ite_eq_left hoob]; exact Or.inl hoob
    · rw [ite_eq_right hoob]
      by_cases hzero : f (coordReplace base i xl) - f base = 0 ∨
          f (coordReplace base i xr) - f base = 0
      · rw [ite_eq_left hzero]
        have htLt : t < T := by
          rcases lt_or_eq_of_le ht with hlt | rfl
          · exact hlt
          · exfalso
            have hTge : (ub i - lb i) / δ ≤ (T : ℝ) := by
              have h1 : (ub i - lb i) / δ ≤ max 0 ((ub i - lb i) / δ) := le_max_right _ _
              have h2 : max 0 ((ub i - lb i) / δ) ≤ (⌈max 0 ((ub i - lb i) / δ)⌉ : ℝ) :=
                Int.le_ceil _
              have h3 : (⌈max 0 ((ub i - lb i) / δ)⌉ : ℝ) ≤ (T : ℝ) := by
                exact_mod_cast Int.self_le_toNat ⌈max 0 ((ub i - lb i) / δ)⌉
              linarith
            have hW : ub i - lb i < gsvdStepRadius δ T := by
              have hLt := hTge.trans_lt (nat_lt_ten_pow_real T)
              rwa [gsvdStepRadius_def, mul_comm, ← div_lt_iff₀ hδ]
            exact hoob (Or.inl (by linarith [hBase.2]))
        have ht1 : t + 1 < T + 2 := by omega
        rw [ite_eq_left ht1]
        exact ih (t + 1) (by omega) (by omega)
      · rw [ite_eq_right hzero]
        exact Or.inr (not_or.mp hzero)

/-- Unconditional soundness of `probeLoopAux` with bound `gsvdMaxSteps`: whenever `base i ∈
[lb i, ub i]` and `0 < δ`, the loop exits either outside `[lb i, ub i]` or with nonzero fitness
differences on both probes (never silently exhausting `maxT` inside `[lb i, ub i]`). -/
theorem probeLoopAux_nonzero_or_oob {D : ℕ} (f : (Fin D → ℝ) → ℝ) {lb ub base : Fin D → ℝ}
    {i : Fin D} {δ : ℝ} (hBase : base i ∈ Set.Icc (lb i) (ub i)) (hδ : 0 < δ) :
    let lr := probeLoopAux f lb ub base i δ 0 (gsvdMaxSteps (lb i) (ub i) δ)
    (lr.1 < lb i ∨ ub i < lr.2) ∨
      (f (coordReplace base i lr.1) - f base ≠ 0 ∧
        f (coordReplace base i lr.2) - f base ≠ 0) :=
  probeLoopAux_nonzero_or_oob_aux f hBase hδ _ 0 rfl (Nat.zero_le _)

private lemma probeLoopAux_bounds_aux {D : ℕ} (f : (Fin D → ℝ) → ℝ)
    (lb ub base : Fin D → ℝ) (i : Fin D) {δ : ℝ} (hδ : 0 < δ) :
    ∀ k t maxT : ℕ, maxT - t ≤ k →
      (probeLoopAux f lb ub base i δ t maxT).1 < base i ∧
        base i < (probeLoopAux f lb ub base i δ t maxT).2
  | 0, t, maxT, hk => by
    rw [probeLoopAux]; dsimp only
    have hPos := gsvdStepRadius_pos hδ t
    split_ifs with hoob hz hlt
    · exact ⟨by linarith, by linarith⟩
    · omega
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  | k + 1, t, maxT, hk => by
    rw [probeLoopAux]; dsimp only
    have hPos := gsvdStepRadius_pos hδ t
    split_ifs
    · exact ⟨by linarith, by linarith⟩
    · exact probeLoopAux_bounds_aux f lb ub base i hδ k (t + 1) maxT (by omega)
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

/-- Strict lower-probe inequality `(probeLoopAux ...).1 < base i` whenever `0 < δ`. -/
theorem probeLoopAux_fst_lt {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub base : Fin D → ℝ)
    (i : Fin D) {δ : ℝ} (hδ : 0 < δ) (t maxT : ℕ) :
    (probeLoopAux f lb ub base i δ t maxT).1 < base i :=
  (probeLoopAux_bounds_aux f lb ub base i hδ (maxT - t) t maxT le_rfl).1

/-- Strict upper-probe inequality `base i < (probeLoopAux ...).2` whenever `0 < δ`. -/
theorem probeLoopAux_snd_gt {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub base : Fin D → ℝ)
    (i : Fin D) {δ : ℝ} (hδ : 0 < δ) (t maxT : ℕ) :
    base i < (probeLoopAux f lb ub base i δ t maxT).2 :=
  (probeLoopAux_bounds_aux f lb ub base i hδ (maxT - t) t maxT le_rfl).2

/-- Stage-3 GSVD separability classifier (Algorithm 2, lines 2–16): fixes `(S \ {i})` to `ub`
over `cArc i`, runs `probeLoopAux`, and returns `true` iff both probes strictly exceed `f base`.
-/
noncomputable def gsvdPred {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (cArc : Fin D → Fin D → ℝ) (δ : ℝ) (S : Finset (Fin D)) (i : Fin D) : Bool :=
  let base := coordSplice ((S.erase i : Finset (Fin D)) : Set (Fin D)) (cArc i) ub
  let lr := probeLoopAux f lb ub base i δ 0 (gsvdMaxSteps (lb i) (ub i) δ)
  decide (f (coordReplace base i lr.1) - f base > 0 ∧ f (coordReplace base i lr.2) - f base > 0)

theorem gsvdPred_def {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (cArc : Fin D → Fin D → ℝ) (δ : ℝ) (S : Finset (Fin D)) (i : Fin D) :
    gsvdPred f lb ub cArc δ S i =
      (let base := coordSplice ((S.erase i : Finset (Fin D)) : Set (Fin D)) (cArc i) ub
      let lr := probeLoopAux f lb ub base i δ 0 (gsvdMaxSteps (lb i) (ub i) δ)
      decide (f (coordReplace base i lr.1) - f base > 0 ∧
        f (coordReplace base i lr.2) - f base > 0)) := by rfl

/-- Stage-4 RGD variable-to-group-union interaction test (Algorithm 5, lines 1–19): fixes `U` to
`ub` over `cArc i`, runs `probeLoopAux`, and returns `true` iff either probe strictly improves
upon `f base`. -/
noncomputable def rgdInteractsOn {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (cArc : Fin D → Fin D → ℝ) (δ : ℝ) (i : Fin D) (U : Finset (Fin D)) : Bool :=
  let base := coordSplice (U : Set (Fin D)) (cArc i) ub
  let lr := probeLoopAux f lb ub base i δ 0 (gsvdMaxSteps (lb i) (ub i) δ)
  decide (f (coordReplace base i lr.1) - f base < 0 ∨ f (coordReplace base i lr.2) - f base < 0)

theorem rgdInteractsOn_def {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (cArc : Fin D → Fin D → ℝ) (δ : ℝ) (i : Fin D) (U : Finset (Fin D)) :
    rgdInteractsOn f lb ub cArc δ i U =
      (let base := coordSplice (U : Set (Fin D)) (cArc i) ub
      let lr := probeLoopAux f lb ub base i δ 0 (gsvdMaxSteps (lb i) (ub i) δ)
      decide (f (coordReplace base i lr.1) - f base < 0 ∨
        f (coordReplace base i lr.2) - f base < 0)) := by rfl

/-- Evaluative single-step equivalence for `gsvdPred` when initial probes `base i ± δ` lie in
bounds and evaluate cleanly without equality. -/
theorem gsvdPred_eq_decide_of_inBounds {D : ℕ} {f : (Fin D → ℝ) → ℝ} {lb ub : Fin D → ℝ}
    {cArc : Fin D → Fin D → ℝ} {δ : ℝ} {S : Finset (Fin D)} {i : Fin D}
    (hLeft : lb i ≤ cArc i i - δ) (hRight : cArc i i + δ ≤ ub i)
    (hdl : let base := coordSplice ((S.erase i : Finset (Fin D)) : Set (Fin D)) (cArc i) ub
      f (coordReplace base i (base i - δ)) - f base ≠ 0)
    (hdr : let base := coordSplice ((S.erase i : Finset (Fin D)) : Set (Fin D)) (cArc i) ub
      f (coordReplace base i (base i + δ)) - f base ≠ 0) :
    let base := coordSplice ((S.erase i : Finset (Fin D)) : Set (Fin D)) (cArc i) ub
    gsvdPred f lb ub cArc δ S i =
      decide (f (coordReplace base i (base i - δ)) - f base > 0 ∧
        f (coordReplace base i (base i + δ)) - f base > 0) := by
  intro base
  have hBaseI : base i = cArc i i := by simp [base]
  rw [← hBaseI] at hLeft hRight
  rw [gsvdPred_def]; change decide _ = decide _
  rw [probeLoopAux_step_zero hLeft hRight hdl hdr]

/-- Evaluative single-step equivalence for `rgdInteractsOn` when initial probes `base i ± δ` lie in
bounds and evaluate cleanly without equality. -/
theorem rgdInteractsOn_eq_decide_of_inBounds {D : ℕ} {f : (Fin D → ℝ) → ℝ} {lb ub : Fin D → ℝ}
    {cArc : Fin D → Fin D → ℝ} {δ : ℝ} {i : Fin D} {U : Finset (Fin D)} (hiU : i ∉ U)
    (hLeft : lb i ≤ cArc i i - δ) (hRight : cArc i i + δ ≤ ub i)
    (hdl : let base := coordSplice (U : Set (Fin D)) (cArc i) ub
      f (coordReplace base i (base i - δ)) - f base ≠ 0)
    (hdr : let base := coordSplice (U : Set (Fin D)) (cArc i) ub
      f (coordReplace base i (base i + δ)) - f base ≠ 0) :
    let base := coordSplice (U : Set (Fin D)) (cArc i) ub
    rgdInteractsOn f lb ub cArc δ i U =
      decide (f (coordReplace base i (base i - δ)) - f base < 0 ∨
        f (coordReplace base i (base i + δ)) - f base < 0) := by
  intro base
  have hBaseI : base i = cArc i i := by simp [base, hiU]
  rw [← hBaseI] at hLeft hRight
  rw [rgdInteractsOn_def]; change decide _ = decide _
  rw [probeLoopAux_step_zero hLeft hRight hdl hdr]

/-- Evaluative recursive group detection (Algorithm 5) querying `rgdInteractsOn` directly on `f`.
-/
noncomputable def rgdFindGroupsOnF {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (cArc : Fin D → Fin D → ℝ) (δ : ℝ) (i : Fin D) :
    List (Finset (Fin D)) → List (Finset (Fin D)) :=
  rgdFindGroups (rgdInteractsOn f lb ub cArc δ i)

theorem rgdFindGroupsOnF_def {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (cArc : Fin D → Fin D → ℝ) (δ : ℝ) (i : Fin D) :
    rgdFindGroupsOnF f lb ub cArc δ i = rgdFindGroups (rgdInteractsOn f lb ub cArc δ i) := by rfl

/-- Evaluative sequential NVG grouping (Algorithms 4–5) built over `rgdFindGroupsOnF`. -/
noncomputable def nvgRunOnF {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (cArc : Fin D → Fin D → ℝ) (δ : ℝ) : List (Fin D) → List (Finset (Fin D))
  | [] => []
  | v :: rest =>
    rest.foldl (fun gs x ↦ nvgStep gs (rgdFindGroupsOnF f lb ub cArc δ x gs) x) [{v}]

@[simp, grind =] theorem nvgRunOnF_nil {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (cArc : Fin D → Fin D → ℝ) (δ : ℝ) : nvgRunOnF f lb ub cArc δ [] = [] := by rfl

theorem nvgRunOnF_cons {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (cArc : Fin D → Fin D → ℝ) (δ : ℝ) (v : Fin D) (rest : List (Fin D)) :
    nvgRunOnF f lb ub cArc δ (v :: rest) =
      rest.foldl (fun gs x ↦ nvgStep gs (rgdFindGroupsOnF f lb ub cArc δ x gs) x) [{v}] := by
  rfl

/-- Every group returned by `rgdFindGroups test gs` belongs to `gs`. -/
theorem mem_of_mem_rgdFindGroups {α : Type*} [DecidableEq α] {test : Finset α → Bool} :
    ∀ {gs : List (Finset α)} {g : Finset α}, g ∈ rgdFindGroups test gs → g ∈ gs := by
  intro gs
  induction hn : gs.length using Nat.strong_induction_on generalizing gs with
  | ind n ih =>
    subst hn
    match gs with
    | [] => intro g hg; rw [rgdFindGroups_nil] at hg; simp at hg
    | [g₀] =>
      intro g hg
      rw [rgdFindGroups_singleton] at hg
      split_ifs at hg
      · exact hg
      · simp at hg
    | g₁ :: g₂ :: rest =>
      intro g hg
      let cur := g₁ :: g₂ :: rest
      rw [rgdFindGroups_cons₂] at hg
      change g ∈ (if test (rgdGroupUnion cur) = true then
        rgdFindGroups test (cur.take (cur.length / 2)) ++
          rgdFindGroups test (cur.drop (cur.length / 2)) else []) at hg
      split_ifs at hg with hAct
      · rcases List.mem_append.mp hg with hL | hR
        · exact List.mem_of_mem_take (ih _ (by simp [cur]; omega) rfl hL)
        · exact List.mem_of_mem_drop (ih _ (by simp [cur]; omega) rfl hR)
      · simp at hg

/-- Congruence of `rgdFindGroups` when two interaction tests agree on subsets of `S`. -/
theorem rgdFindGroups_congr {α : Type*} [DecidableEq α] {test₁ test₂ : Finset α → Bool}
    {S : Finset α} (hEq : ∀ U ⊆ S, test₁ U = test₂ U) :
    ∀ {gs : List (Finset α)}, rgdGroupUnion gs ⊆ S →
      rgdFindGroups test₁ gs = rgdFindGroups test₂ gs := by
  intro gs
  induction hn : gs.length using Nat.strong_induction_on generalizing gs with
  | ind n ih =>
    subst hn
    match gs with
    | [] => intro _; rw [rgdFindGroups_nil, rgdFindGroups_nil]
    | [g] =>
      intro hSub
      rw [rgdFindGroups_singleton, rgdFindGroups_singleton]
      have hSub' : rgdGroupUnion [g] ⊆ S := hSub
      rw [hEq _ hSub']
    | g₁ :: g₂ :: rest =>
      intro hSub
      let cur := g₁ :: g₂ :: rest
      have hSubL : rgdGroupUnion (cur.take (cur.length / 2)) ⊆ S := fun u hu ↦ by
        obtain ⟨g, hg, hug⟩ := mem_rgdGroupUnion.mp hu
        exact hSub (mem_rgdGroupUnion.mpr ⟨g, List.mem_of_mem_take hg, hug⟩)
      have hSubR : rgdGroupUnion (cur.drop (cur.length / 2)) ⊆ S := fun u hu ↦ by
        obtain ⟨g, hg, hug⟩ := mem_rgdGroupUnion.mp hu
        exact hSub (mem_rgdGroupUnion.mpr ⟨g, List.mem_of_mem_drop hg, hug⟩)
      have hrec₁ := ih _ (by simp [cur]; omega) rfl hSubL
      have hrec₂ := ih _ (by simp [cur]; omega) rfl hSubR
      rw [rgdFindGroups_cons₂, rgdFindGroups_cons₂]
      change (if test₁ (rgdGroupUnion cur) = true then
        rgdFindGroups test₁ (cur.take (cur.length / 2)) ++
          rgdFindGroups test₁ (cur.drop (cur.length / 2)) else []) =
        if test₂ (rgdGroupUnion cur) = true then
          rgdFindGroups test₂ (cur.take (cur.length / 2)) ++
            rgdFindGroups test₂ (cur.drop (cur.length / 2)) else []
      rw [hEq _ hSub, hrec₁, hrec₂]

private lemma pairwise_disjoint_eq_local {α : Type*} {gs : List (Finset α)}
    (hPair : gs.Pairwise Disjoint) {g₁ g₂ : Finset α} (hg₁ : g₁ ∈ gs) (hg₂ : g₂ ∈ gs)
    {u : α} (hu₁ : u ∈ g₁) (hu₂ : u ∈ g₂) : g₁ = g₂ := by
  induction gs with
  | nil => simp at hg₁
  | cons hd tl ih =>
    obtain ⟨hHdTl, hTl⟩ := List.pairwise_cons.mp hPair
    rcases List.mem_cons.mp hg₁ with rfl | h1 <;> rcases List.mem_cons.mp hg₂ with rfl | h2
    exacts [rfl, False.elim (Finset.disjoint_left.mp (hHdTl g₂ h2) hu₁ hu₂),
      False.elim (Finset.disjoint_left.mp (hHdTl g₁ h1) hu₂ hu₁), ih hTl h1 h2]

private structure NvgPartitionState {α : Type*} [DecidableEq α] (S : Finset α)
    (groups : List (Finset α)) : Prop where
  nonempty : ∀ g ∈ groups, g.Nonempty
  union_eq : rgdGroupUnion groups = S
  pairwise_disj : groups.Pairwise Disjoint

private lemma foldl_nvgStep_partition {α : Type*} [DecidableEq α]
    (findG : α → List (Finset α) → List (Finset α))
    (hSub : ∀ x gs g, g ∈ findG x gs → g ∈ gs) :
    ∀ (vs : List α) (S : Finset α) (groups : List (Finset α)),
      vs.Nodup → (∀ z ∈ vs, z ∉ S) → NvgPartitionState S groups →
      NvgPartitionState (S ∪ vs.toFinset)
        (vs.foldl (fun gs x ↦ nvgStep gs (findG x gs) x) groups)
  | [], _, _, _, _, hPart => by simpa using hPart
  | x :: vs, S, groups, hNodup, hDisj, hPart => by
    obtain ⟨hxVs, hNodupVs⟩ := List.nodup_cons.mp hNodup
    have hDisjVs : ∀ z ∈ vs, z ∉ insert x S := fun z hz hzMem ↦
      (Finset.mem_insert.mp hzMem).elim (fun hzx ↦ hxVs (hzx ▸ hz))
        (hDisj z (List.mem_cons_of_mem x hz))
    have hStep : NvgPartitionState (insert x S) (nvgStep groups (findG x groups) x) := by
      have hSubX : ∀ g ∈ findG x groups, g ∈ groups := fun g hg ↦ hSub x groups g hg
      have hxS : x ∉ S := hDisj x List.mem_cons_self
      have hUnion' : rgdGroupUnion (nvgStep groups (findG x groups) x) = insert x S := by
        rw [nvgStep_eq_merge, rgdGroupUnion_append, rgdGroupUnion_cons, rgdGroupUnion_nil,
          Finset.union_empty, Finset.union_insert, ← hPart.union_eq]
        congr 1; ext u; simp only [Finset.mem_union, mem_rgdGroupUnion]
        constructor
        · rintro (⟨g, hg, hu⟩ | ⟨g, hg, hu⟩)
          · exact ⟨g, (List.mem_filter.mp hg).1, hu⟩
          · exact ⟨g, hSubX g hg, hu⟩
        · rintro ⟨g, hg, hu⟩
          by_cases hcn : (findG x groups).contains g
          · exact Or.inr ⟨g, List.mem_of_elem_eq_true (by simpa using hcn), hu⟩
          · exact Or.inl ⟨g, List.mem_filter.mpr ⟨hg,
              by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact hcn⟩, hu⟩
      have hPair' : (nvgStep groups (findG x groups) x).Pairwise Disjoint := by
        rw [nvgStep_eq_merge, List.pairwise_append]
        refine ⟨hPart.pairwise_disj.filter _,
          List.pairwise_singleton Disjoint (insert x (rgdGroupUnion (findG x groups))),
          fun g hg g' hg' ↦ ?_⟩
        rw [List.mem_singleton.mp hg']; obtain ⟨hgG, hgNotN⟩ := List.mem_filter.mp hg
        refine Finset.disjoint_left.mpr fun u huG huNew ↦ (Finset.mem_insert.mp huNew).elim
          (fun hux ↦ hxS (hux ▸ hPart.union_eq ▸ mem_rgdGroupUnion.mpr ⟨g, hgG, huG⟩)) fun huNS ↦ ?_
        obtain ⟨h, hhNS, huH⟩ := mem_rgdGroupUnion.mp huNS
        have hEq := pairwise_disjoint_eq_local hPart.pairwise_disj hgG (hSubX h hhNS) huG huH
        have hgNotMem : g ∉ findG x groups := by
          simpa [List.contains_iff_mem] using hgNotN
        exact hgNotMem (hEq ▸ hhNS)
      have hNe' : ∀ g ∈ nvgStep groups (findG x groups) x, g.Nonempty := by
        rw [nvgStep_eq_merge]; intro g hg
        rcases List.mem_append.mp hg with hgK | hgS
        · exact hPart.nonempty g (List.mem_filter.mp hgK).1
        · rw [List.mem_singleton.mp hgS]; exact ⟨x, Finset.mem_insert_self x _⟩
      exact ⟨hNe', hUnion', hPair'⟩
    have ih := foldl_nvgStep_partition findG hSub vs (insert x S) _ hNodupVs hDisjVs hStep
    rw [List.foldl_cons]
    rwa [← show insert x S ∪ vs.toFinset = S ∪ (x :: vs).toFinset by ext z; simp]

/-- Unconditional partition invariants of `nvgRunOnF`: on any duplicate-free coordinate list `vs`,
`nvgRunOnF` produces nonempty, pairwise-disjoint groups whose union equals `vs.toFinset`. -/
theorem nvgRunOnF_partition {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (cArc : Fin D → Fin D → ℝ) (δ : ℝ) {vs : List (Fin D)} (hNodup : vs.Nodup) :
    let gs := nvgRunOnF f lb ub cArc δ vs
    (∀ g ∈ gs, g.Nonempty) ∧ rgdGroupUnion gs = vs.toFinset ∧ gs.Pairwise Disjoint := by
  match vs with
  | [] => exact ⟨by simp [nvgRunOnF_nil], by simp [nvgRunOnF_nil], List.Pairwise.nil⟩
  | v :: rest =>
    obtain ⟨hvRest, hNodupRest⟩ := List.nodup_cons.mp hNodup
    have hBase : NvgPartitionState ({v} : Finset (Fin D)) [{v}] :=
      ⟨fun g hg ↦ List.mem_singleton.mp hg ▸ ⟨v, Finset.mem_singleton_self v⟩, by simp,
        List.pairwise_singleton Disjoint {v}⟩
    have hRes := foldl_nvgStep_partition (rgdFindGroupsOnF f lb ub cArc δ)
      (fun _ _ _ hg ↦ by rw [rgdFindGroupsOnF_def] at hg; exact mem_of_mem_rgdFindGroups hg)
      rest {v} [{v}] hNodupRest (fun z hz hzv ↦ hvRest (Finset.mem_singleton.mp hzv ▸ hz)) hBase
    rw [show ({v} : Finset (Fin D)) ∪ rest.toFinset = (v :: rest).toFinset by ext z; simp] at hRes
    exact ⟨hRes.nonempty, hRes.union_eq, hRes.pairwise_disj⟩

private lemma foldl_nvgStep_eq_of_agree {α : Type*} [DecidableEq α]
    {adj : α → α → Bool} {test : α → Finset α → Bool} {V : Finset α}
    (hAgree : ∀ x ∈ V, ∀ U ⊆ V \ {x}, test x U = nvgSetInteracts adj x U) :
    ∀ (vs : List α) (S : Finset α) (groups : List (Finset α)),
      vs.Nodup → S ⊆ V → vs.toFinset ⊆ V → (∀ z ∈ vs, z ∉ S) →
      rgdGroupUnion groups = S →
      vs.foldl (fun gs x ↦ nvgStep gs (rgdFindGroups (test x) gs) x) groups =
        vs.foldl (fun gs x ↦ nvgStep gs (rgdFindGroups (nvgSetInteracts adj x) gs) x) groups
  | [], _, _, _, _, _, _, _ => rfl
  | x :: vs, S, groups, hNodup, hSV, hVsV, hDisj, hUnion => by
    obtain ⟨hxVs, hNodupVs⟩ := List.nodup_cons.mp hNodup
    have hxV : x ∈ V := hVsV (by simp)
    have hxS : x ∉ S := hDisj x List.mem_cons_self
    have hSSub : rgdGroupUnion groups ⊆ V \ {x} := fun u hu ↦ by
      rw [hUnion] at hu
      exact Finset.mem_sdiff.mpr ⟨hSV hu, fun hux ↦ hxS (Finset.mem_singleton.mp hux ▸ hu)⟩
    have hStepEq : rgdFindGroups (test x) groups = rgdFindGroups (nvgSetInteracts adj x) groups :=
      rgdFindGroups_congr (hAgree x hxV) hSSub
    let gs' := nvgStep groups (rgdFindGroups (nvgSetInteracts adj x) groups) x
    have hUnion' : rgdGroupUnion gs' = insert x S := by
      dsimp only [gs']; rw [nvgStep_eq_merge, rgdGroupUnion_append, rgdGroupUnion_cons,
        rgdGroupUnion_nil, Finset.union_empty, Finset.union_insert, ← hUnion]
      congr 1; ext u; simp only [Finset.mem_union, mem_rgdGroupUnion]
      constructor
      · rintro (⟨g, hg, hu⟩ | ⟨g, hg, hu⟩)
        · exact ⟨g, (List.mem_filter.mp hg).1, hu⟩
        · exact ⟨g, mem_of_mem_rgdFindGroups hg, hu⟩
      · rintro ⟨g, hg, hu⟩
        by_cases hcn : (rgdFindGroups (nvgSetInteracts adj x) groups).contains g
        · exact Or.inr ⟨g, List.mem_of_elem_eq_true (by simpa using hcn), hu⟩
        · exact Or.inl ⟨g, List.mem_filter.mpr ⟨hg,
            by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact hcn⟩, hu⟩
    have hDisjVs : ∀ z ∈ vs, z ∉ insert x S := fun z hz hzMem ↦
      (Finset.mem_insert.mp hzMem).elim (fun hzx ↦ hxVs (hzx ▸ hz))
        (hDisj z (List.mem_cons_of_mem x hz))
    have hInsSub : insert x S ⊆ V := Finset.insert_subset_iff.mpr ⟨hxV, hSV⟩
    have hRestSub : vs.toFinset ⊆ V := fun z hz ↦
      hVsV (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hz)))
    rw [List.foldl_cons, List.foldl_cons, hStepEq]
    exact foldl_nvgStep_eq_of_agree hAgree vs (insert x S) gs' hNodupVs hInsSub hRestSub hDisjVs
      hUnion'

/-- Exact equality `nvgRunOnF f lb ub cArc δ vs = nvgRun adj vs` whenever `rgdInteractsOn` agrees
with `nvgSetInteracts adj x` on all subsets `U ⊆ vs.toFinset \ {x}` (non-cancellation). -/
theorem nvgRunOnF_eq_nvgRun_of_agree {D : ℕ} {f : (Fin D → ℝ) → ℝ} {lb ub : Fin D → ℝ}
    {cArc : Fin D → Fin D → ℝ} {δ : ℝ} {adj : Fin D → Fin D → Bool} {vs : List (Fin D)}
    (hNodup : vs.Nodup)
    (hAgree : ∀ x ∈ vs.toFinset, ∀ U ⊆ vs.toFinset \ {x},
      rgdInteractsOn f lb ub cArc δ x U = nvgSetInteracts adj x U) :
    nvgRunOnF f lb ub cArc δ vs = nvgRun adj vs := by
  match vs with
  | [] => rw [nvgRunOnF_nil, nvgRun_nil]
  | v :: rest =>
    obtain ⟨hvRest, hNodupRest⟩ := List.nodup_cons.mp hNodup
    rw [nvgRunOnF_cons, nvgRun_cons]
    simp_rw [rgdFindGroupsOnF_def]
    exact foldl_nvgStep_eq_of_agree hAgree rest {v} [{v}] hNodupRest
      (Finset.singleton_subset_iff.mpr (by simp))
      (fun z hz ↦ List.mem_toFinset.mpr (List.mem_cons_of_mem v (List.mem_toFinset.mp hz)))
      (fun z hz hzv ↦ hvRest (Finset.mem_singleton.mp hzv ▸ hz)) (by simp)

/-- Algorithm 5 multi-group cancellation witness: on `f x = (x 0 - x 1 + x 2) ^ 2` over `[-1, 2]³`
with `cArc _ = 0` and `δ = 1 / 4`, coordinate `0` interacts with `{1}` and `{2}` individually,
yet `rgdInteractsOn ... 0 {1, 2} = false` and `rgdFindGroupsOnF ... 0 [{1}, {2}] = []`. -/
theorem rgd_multi_group_cancellation_witness :
    let f : (Fin 3 → ℝ) → ℝ := fun x ↦ (x 0 - x 1 + x 2) ^ 2
    let lb : Fin 3 → ℝ := fun _ ↦ -1
    let ub : Fin 3 → ℝ := fun _ ↦ 2
    let cArc : Fin 3 → Fin 3 → ℝ := fun _ ↦ 0
    rgdInteractsOn f lb ub cArc (1 / 4) 0 ({1} : Finset (Fin 3)) = true ∧
      rgdInteractsOn f lb ub cArc (1 / 4) 0 ({2} : Finset (Fin 3)) = true ∧
      rgdInteractsOn f lb ub cArc (1 / 4) 0 ({1, 2} : Finset (Fin 3)) = false ∧
      rgdFindGroupsOnF f lb ub cArc (1 / 4) 0 [{1}, {2}] = [] := by
  intro f lb ub cArc
  have h1 : rgdInteractsOn f lb ub cArc (1 / 4) 0 ({1} : Finset (Fin 3)) = true := by
    let base := coordSplice (({1} : Finset (Fin 3)) : Set (Fin 3)) (cArc 0) ub
    have hBase : base = ![0, 2, 0] := by ext j; fin_cases j <;> simp [base, cArc, ub]
    have h0 : f base = 4 := by rw [hBase]; norm_num [f]
    have hL : f (coordReplace base 0 (base 0 - 1 / 4)) = 81 / 16 := by
      rw [hBase]
      have h : coordReplace (![0, 2, 0] : Fin 3 → ℝ) 0 (-1 / 4) = ![-1 / 4, 2, 0] := by
        ext j; fin_cases j <;> norm_num
      simp only [show (![0, 2, 0] : Fin 3 → ℝ) 0 - 1 / 4 = -1 / 4 by norm_num, h]; norm_num [f]
    have hR : f (coordReplace base 0 (base 0 + 1 / 4)) = 49 / 16 := by
      rw [hBase]
      have h : coordReplace (![0, 2, 0] : Fin 3 → ℝ) 0 (1 / 4) = ![1 / 4, 2, 0] := by
        ext j; fin_cases j <;> norm_num
      simp only [show (![0, 2, 0] : Fin 3 → ℝ) 0 + 1 / 4 = 1 / 4 by norm_num, h]; norm_num [f]
    rw [rgdInteractsOn_eq_decide_of_inBounds (by decide) (by norm_num [cArc, lb])
      (by norm_num [cArc, ub]) (by dsimp only [base]; rw [hL, h0]; norm_num)
      (by dsimp only [base]; rw [hR, h0]; norm_num)]
    rw [hL, hR, h0]; norm_num
  have h2 : rgdInteractsOn f lb ub cArc (1 / 4) 0 ({2} : Finset (Fin 3)) = true := by
    let base := coordSplice (({2} : Finset (Fin 3)) : Set (Fin 3)) (cArc 0) ub
    have hBase : base = ![0, 0, 2] := by ext j; fin_cases j <;> simp [base, cArc, ub]
    have h0 : f base = 4 := by rw [hBase]; norm_num [f]
    have hL : f (coordReplace base 0 (base 0 - 1 / 4)) = 49 / 16 := by
      rw [hBase]
      have h : coordReplace (![0, 0, 2] : Fin 3 → ℝ) 0 (-1 / 4) = ![-1 / 4, 0, 2] := by
        ext j; fin_cases j <;> norm_num
      simp only [show (![0, 0, 2] : Fin 3 → ℝ) 0 - 1 / 4 = -1 / 4 by norm_num, h]; norm_num [f]
    have hR : f (coordReplace base 0 (base 0 + 1 / 4)) = 81 / 16 := by
      rw [hBase]
      have h : coordReplace (![0, 0, 2] : Fin 3 → ℝ) 0 (1 / 4) = ![1 / 4, 0, 2] := by
        ext j; fin_cases j <;> norm_num
      simp only [show (![0, 0, 2] : Fin 3 → ℝ) 0 + 1 / 4 = 1 / 4 by norm_num, h]; norm_num [f]
    rw [rgdInteractsOn_eq_decide_of_inBounds (by decide) (by norm_num [cArc, lb])
      (by norm_num [cArc, ub]) (by dsimp only [base]; rw [hL, h0]; norm_num)
      (by dsimp only [base]; rw [hR, h0]; norm_num)]
    rw [hL, hR, h0]; norm_num
  have h12 : rgdInteractsOn f lb ub cArc (1 / 4) 0 ({1, 2} : Finset (Fin 3)) = false := by
    let base := coordSplice (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) (cArc 0) ub
    have hBase : base = ![0, 2, 2] := by ext j; fin_cases j <;> simp [base, cArc, ub]
    have h0 : f base = 0 := by rw [hBase]; norm_num [f]
    have hL : f (coordReplace base 0 (base 0 - 1 / 4)) = 1 / 16 := by
      rw [hBase]
      have h : coordReplace (![0, 2, 2] : Fin 3 → ℝ) 0 (-1 / 4) = ![-1 / 4, 2, 2] := by
        ext j; fin_cases j <;> norm_num
      simp only [show (![0, 2, 2] : Fin 3 → ℝ) 0 - 1 / 4 = -1 / 4 by norm_num, h]; norm_num [f]
    have hR : f (coordReplace base 0 (base 0 + 1 / 4)) = 1 / 16 := by
      rw [hBase]
      have h : coordReplace (![0, 2, 2] : Fin 3 → ℝ) 0 (1 / 4) = ![1 / 4, 2, 2] := by
        ext j; fin_cases j <;> norm_num
      simp only [show (![0, 2, 2] : Fin 3 → ℝ) 0 + 1 / 4 = 1 / 4 by norm_num, h]; norm_num [f]
    rw [rgdInteractsOn_eq_decide_of_inBounds (by decide) (by norm_num [cArc, lb])
      (by norm_num [cArc, ub]) (by dsimp only [base]; rw [hL, h0]; norm_num)
      (by dsimp only [base]; rw [hR, h0]; norm_num)]
    rw [hL, hR, h0]; norm_num
  have hFG : rgdFindGroupsOnF f lb ub cArc (1 / 4) 0 [{1}, {2}] = [] := by
    rw [rgdFindGroupsOnF_def, rgdFindGroups_cons₂]
    have hU : rgdGroupUnion ([({1} : Finset (Fin 3)), {2}]) = {1, 2} := by
      simp [rgdGroupUnion_cons, rgdGroupUnion_nil]
    change (if rgdInteractsOn f lb ub cArc (1 / 4) 0 (rgdGroupUnion [{1}, {2}]) = true then
      _ else []) = []
    rw [hU, h12]; simp
  exact ⟨h1, h2, h12, hFG⟩

end AdaptiveProbeAndStages

/-! ### 3. End-to-End `csgRun` Pipeline and Coordinate Partition Theorem -/

section FullCSGPipeline

/-- Full executable Stage 1–4 Composite Separability Grouping (`csgRun`, Algorithm 1):
1. Runs `csgBuildArchive f lb ub ε₁ ε₂ (csgGssMin f lb ub ε)` (Stages 1–2 and reverse-order GSS).
2. Classifies remaining variables into `s3` via `gsvdPred` (Stage 3, Algorithm 2).
3. Groups remaining variables `V` via `nvgRunOnF` (Stage 4, Algorithms 4–5). -/
noncomputable def csgRun {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (ε₁ ε₂ ε δ : ℝ) : CsgOutput D :=
  let st := csgBuildArchive f lb ub ε₁ ε₂ (csgGssMin f lb ub ε)
  let rem12 := Finset.univ \ (st.s1 ∪ st.s2)
  { s1 := st.s1, s2 := st.s2, s3 := rem12.filter (fun i ↦ gsvdPred f lb ub st.cArc δ rem12 i),
    groups := nvgRunOnF f lb ub st.cArc δ
      ((rem12.filter (fun i ↦ !gsvdPred f lb ub st.cArc δ rem12 i)).sort (· ≤ ·)) }

theorem csgRun_def {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (ε₁ ε₂ ε δ : ℝ) :
    csgRun f lb ub ε₁ ε₂ ε δ =
      let st := csgBuildArchive f lb ub ε₁ ε₂ (csgGssMin f lb ub ε)
      let rem12 := Finset.univ \ (st.s1 ∪ st.s2)
      { s1 := st.s1, s2 := st.s2,
        s3 := rem12.filter (fun i ↦ gsvdPred f lb ub st.cArc δ rem12 i),
        groups := nvgRunOnF f lb ub st.cArc δ
          ((rem12.filter (fun i ↦ !gsvdPred f lb ub st.cArc δ rem12 i)).sort (· ≤ ·)) } := by
  rfl

/-- Unconditional coordinate-partition theorem for `csgRun`: `out.s1`, `out.s2`, `out.s3`, and
`out.groups` always form a nonempty, pairwise-disjoint covering partition of `Fin D`. -/
theorem csgRun_partitions_coords {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (ε₁ ε₂ ε δ : ℝ) :
    let out := csgRun f lb ub ε₁ ε₂ ε δ
    let st := csgBuildArchive f lb ub ε₁ ε₂ (csgGssMin f lb ub ε)
    let rem12 := Finset.univ \ (st.s1 ∪ st.s2)
    let V := rem12.filter (fun i ↦ !gsvdPred f lb ub st.cArc δ rem12 i)
    Disjoint out.s1 out.s2 ∧ Disjoint out.s1 out.s3 ∧ Disjoint out.s2 out.s3 ∧
      Disjoint out.s1 (rgdGroupUnion out.groups) ∧ Disjoint out.s2 (rgdGroupUnion out.groups) ∧
      Disjoint out.s3 (rgdGroupUnion out.groups) ∧ (∀ g ∈ out.groups, g.Nonempty) ∧
      out.groups.Pairwise Disjoint ∧ rgdGroupUnion out.groups = V ∧
      out.s1 ∪ out.s2 ∪ out.s3 ∪ rgdGroupUnion out.groups = Finset.univ := by
  intro out st rem12 V
  have hDisj12 : Disjoint st.s1 st.s2 :=
    csgBuildArchive_disjoint_s1_s2 f lb ub ε₁ ε₂ (csgGssMin f lb ub ε)
  have hToFin : (V.sort (· ≤ ·)).toFinset = V := by ext x; simp
  obtain ⟨hNe, hUnionV, hPairDisj⟩ :=
    nvgRunOnF_partition f lb ub st.cArc δ (Finset.sort_nodup V (· ≤ ·))
  rw [hToFin] at hUnionV
  change Disjoint st.s1 st.s2 ∧
    Disjoint st.s1 (rem12.filter (fun i ↦ gsvdPred f lb ub st.cArc δ rem12 i)) ∧
    Disjoint st.s2 (rem12.filter (fun i ↦ gsvdPred f lb ub st.cArc δ rem12 i)) ∧
    Disjoint st.s1 (rgdGroupUnion (nvgRunOnF f lb ub st.cArc δ (V.sort (· ≤ ·)))) ∧
    Disjoint st.s2 (rgdGroupUnion (nvgRunOnF f lb ub st.cArc δ (V.sort (· ≤ ·)))) ∧
    Disjoint (rem12.filter (fun i ↦ gsvdPred f lb ub st.cArc δ rem12 i))
      (rgdGroupUnion (nvgRunOnF f lb ub st.cArc δ (V.sort (· ≤ ·)))) ∧ _
  rw [hUnionV]
  refine ⟨hDisj12, Finset.disjoint_left.mpr fun i h1 h3 ↦ by simp [rem12, h1] at h3,
    Finset.disjoint_left.mpr fun i h2 h3 ↦ by simp [rem12, h2] at h3,
    Finset.disjoint_left.mpr fun i h1 hV ↦ by simp [V, rem12, h1] at hV,
    Finset.disjoint_left.mpr fun i h2 hV ↦ by simp [V, rem12, h2] at hV,
    Finset.disjoint_left.mpr fun i h3 hV ↦ by
      simp only [V, Finset.mem_filter] at h3 hV; simp [h3.2] at hV,
    hNe, hPairDisj, hUnionV, ?_⟩
  ext i; simp only [out, csgRun_def, Finset.mem_union, Finset.mem_filter,
    Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
  rw [hUnionV]
  simp only [V, rem12, st, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
    true_and, Bool.not_eq_true']
  by_cases h12 : i ∈ (csgBuildArchive f lb ub ε₁ ε₂ (csgGssMin f lb ub ε)).s1 ∨
      i ∈ (csgBuildArchive f lb ub ε₁ ε₂ (csgGssMin f lb ub ε)).s2
  · exact Or.inl (Or.inl h12)
  · cases gsvdPred f lb ub (csgBuildArchive f lb ub ε₁ ε₂ (csgGssMin f lb ub ε)).cArc δ
        (Finset.univ \ ((csgBuildArchive f lb ub ε₁ ε₂ (csgGssMin f lb ub ε)).s1 ∪
          (csgBuildArchive f lb ub ε₁ ε₂ (csgGssMin f lb ub ε)).s2)) i <;>
      [exact Or.inr ⟨h12, rfl⟩; exact Or.inl (Or.inr ⟨h12, rfl⟩)]

end FullCSGPipeline

end Papers.arxiv_2403_01192
