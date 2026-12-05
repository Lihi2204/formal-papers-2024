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

public import Papers.arxiv_2403_01192.AccuracyMetrics
public import Papers.arxiv_2403_01192.CompositeGrouping

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Honest Figure 1 Analysis, Archive Characterization, and End-to-End `csgRun` Recovery

Formalization of the honest Stage 2–3 degeneracy analysis of `fig1ExampleFun` (illustrated on
`fig1Box = [1, 4]⁷`), the general reverse-scan context archive specification
`csgBuildArchive_cArc_spec`, and full end-to-end `csgRun` Stage 1–4 execution achieving exact
`saMetric = 1`, `naMatchedMetric = 1`, and `naGreedyMetric = 1` on the interior 7-D composite
problem `fig1InteriorFun` over `[1, 5]⁷`:

1. **Honest Figure 1 analysis (`fig1ExampleFun`, illustrated on `fig1Box = [1, 4]⁷`)**:
   - Stage 3 GSVD evaluates `gsvdPred fig1ExampleFun ... i = false` unconditionally on `i ∈ {3, 4}`
     over every `(lb, ub)` (`fig1ExampleFun_gsvdPred_false`) and exits out of bounds at `t = 0` when
     `cArc i i = lb i` (`fig1ExampleFun_gsvd_boundary_exit`).
   - Stage 2 MSVD hits `prop1Extract fig1ExampleFun 6 ub = 0` whenever `ub 5 - (3 / 4) * ub 6 = 1`
     (in particular on `fig1Box = [1, 4]⁷`: `fig1_prop1Extract_coord_six_ub_eq_zero`), making the
     MSVD logarithmic residual depend on the extension value `L 0`
     (`fig1_msvd_coord_six_log_extension_dep`, vanishing when `L 0 = log 36`).
2. **General archive specification (`csgBuildArchive_cArc_spec`)**: exact characterization of
   `st.cv`, `st.cArc`, and coordinate-wise `csgGssMin` evaluations across reverse-order Stage 1–2
   scans.
3. **End-to-end `csgRun` accuracy on `fig1InteriorFun` over `[1, 5]⁷`**:
   - Proves global partial argmin separability across `fig1Groups`
     (`fig1InteriorFun_isArgminSeparableOn`, `isLSGOSeparableOn_fig1InteriorFun`) and full
     end-to-end `csgRun` recovery (`csgRun_fig1InteriorFun_accuracy`).

## Main declarations

- `Papers.arxiv_2403_01192.fig1_prop1Extract_coord_six_ub_eq_zero`,
  `fig1_msvd_coord_six_log_extension_dep`, `fig1ExampleFun_gsvdPred_false`,
  `fig1ExampleFun_gsvd_boundary_exit`.
- `Papers.arxiv_2403_01192.csgBuildArchive_cArc_spec`, `exp_one_hundredth_lt_ratio`,
  `isStrictlyUnimodalOn_neg_const_add_sq`, `isStrictlyUnimodalOn_neg_const_add_sqrt`.
- `Papers.arxiv_2403_01192.fig1InteriorFun`, `fig1IntLb`, `fig1IntUb`, `fig1IntBox`,
  `fig1InteriorFun_isArgminSeparableOn`, `isLSGOSeparableOn_fig1InteriorFun`,
  `csgRun_fig1InteriorFun_accuracy`.

## Source correspondence

Anchored to `TAI_template.tex` (`arXiv:2403.01192v1`, Section III):
- Algorithm 1 (`\label{algorithm_CSG}`, lines 502–563) and Figure 1 (`\label{pic4}`, lines 565–574).
- Algorithm 2 (`\label{algorithm_GSVD}`, lines 577–603) and Algorithm 3 (`\label{algorithm_MSVD}`,
  lines 661–679).

## Formalization Notes

Documents the literal Figure 1 boundary failure (`\label{pic4}`, lines 565–574, where the paper
omits the search box): at coordinates `3, 4` (`√(x₃ + x₄)`), `cArc i i = lb i` causes `gsvdPred`
to return `false` on any box (`fig1ExampleFun_gsvdPred_false`), and on boxes with
`ub 5 - (3 / 4) * ub 6 = 1` (illustrated on `fig1Box = [1, 4]⁷`), coordinate `6` has `F_{u,u} = 0`
so MSVD evaluates `ln |0|` (`fig1_msvd_coord_six_log_extension_dep`). Shifting the radical to an
interior minimum `√(1 + (x₃ - 2)² + (x₄ - 2)²)` on `[1, 5]⁷` (`fig1InteriorFun`) restores exact
Stage 1–4 `csgRun` recovery (`csgRun_fig1InteriorFun_accuracy`).
-/

public section

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. Honest Figure 1 (`fig1ExampleFun`) Degeneracy and Boundary Failure -/

section HonestFig1

/-- On `fig1ExampleFun` over `fig1Box = [1, 4]⁷`, the upper-upper Stage 2 MSVD extract at
coordinate `6` vanishes (`F_{u,u} = 0`). -/
theorem fig1_prop1Extract_coord_six_ub_eq_zero :
    prop1Extract fig1ExampleFun 6 fig1Ub = 0 := by
  rw [prop1Extract_def]; simp; ring_nf

/-- Convention dependence of Stage 2 MSVD on `fig1ExampleFun` at coordinate `6`: for any logarithm
extension `L : ℝ → ℝ` agreeing with `Real.log` on `(0, ∞)`, the residual equals `|L 0 - log 36|`;
in particular `L 0 = Real.log 36` sets the residual to `0` while Lean's `Real.log 0 = 0` yields
`Real.log 36`. -/
theorem fig1_msvd_coord_six_log_extension_dep :
    (∀ L : ℝ → ℝ, (∀ t > 0, L t = Real.log t) →
      |(L |prop1Extract fig1ExampleFun 6 fig1Lb| -
          L |prop1Extract fig1ExampleFun 6 (csgProbeUL fig1Lb fig1Ub 6)|) -
        (L |prop1Extract fig1ExampleFun 6 (csgProbeLU fig1Lb fig1Ub 6)| -
          L |prop1Extract fig1ExampleFun 6 fig1Ub|)| = |L 0 - Real.log 36|) ∧
      (∃ L : ℝ → ℝ, (∀ t > 0, L t = Real.log t) ∧
        |(L |prop1Extract fig1ExampleFun 6 fig1Lb| -
            L |prop1Extract fig1ExampleFun 6 (csgProbeUL fig1Lb fig1Ub 6)|) -
          (L |prop1Extract fig1ExampleFun 6 (csgProbeLU fig1Lb fig1Ub 6)| -
            L |prop1Extract fig1ExampleFun 6 fig1Ub|)| = 0) ∧
      msvdBeta2 fig1ExampleFun fig1Lb fig1Ub 6 = Real.log 36 := by
  have hF_ll : prop1Extract fig1ExampleFun 6 fig1Lb = 3 / 4 := by
    rw [prop1Extract_def]; simp; ring_nf
  have hF_ul : prop1Extract fig1ExampleFun 6 (csgProbeUL fig1Lb fig1Ub 6) = 12 := by
    rw [prop1Extract_def]; simp; ring_nf
  have hF_lu : prop1Extract fig1ExampleFun 6 (csgProbeLU fig1Lb fig1Ub 6) = -9 / 4 := by
    rw [prop1Extract_def]; simp; ring_nf
  have hF_uu := fig1_prop1Extract_coord_six_ub_eq_zero
  have hDep : ∀ L : ℝ → ℝ, (∀ t > 0, L t = Real.log t) →
      |(L |prop1Extract fig1ExampleFun 6 fig1Lb| -
          L |prop1Extract fig1ExampleFun 6 (csgProbeUL fig1Lb fig1Ub 6)|) -
        (L |prop1Extract fig1ExampleFun 6 (csgProbeLU fig1Lb fig1Ub 6)| -
          L |prop1Extract fig1ExampleFun 6 fig1Ub|)| = |L 0 - Real.log 36| := by
    intro L hL
    rw [hF_ll, hF_ul, hF_lu, hF_uu, show |(3 / 4 : ℝ)| = 3 / 4 by norm_num,
      show |(12 : ℝ)| = 12 by norm_num, show |(-9 / 4 : ℝ)| = 9 / 4 by norm_num, abs_zero,
      hL (3 / 4) (by norm_num), hL 12 (by norm_num), hL (9 / 4) (by norm_num)]
    have hEq : Real.log (3 / 4 : ℝ) - Real.log 12 - Real.log (9 / 4) = -Real.log 36 := by
      rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num),
        show (3 / 4 : ℝ) / 12 / (9 / 4) = (36 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [show Real.log (3 / 4) - Real.log 12 - (Real.log (9 / 4) - L 0) =
        L 0 + (Real.log (3 / 4) - Real.log 12 - Real.log (9 / 4)) by ring, hEq, ← sub_eq_add_neg]
  have hW := hDep (fun t ↦ if t = 0 then Real.log 36 else Real.log t) (fun _ ht ↦ by simp [ht.ne'])
  simp only [↓reduceIte, sub_self, abs_zero] at hW
  refine ⟨hDep, ⟨fun t ↦ if t = 0 then Real.log 36 else Real.log t,
    fun _ ht ↦ by simp [ht.ne'], hW⟩, ?_⟩
  rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def, hDep Real.log (fun _ _ ↦ rfl),
    Real.log_zero, zero_sub, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]

/-- Unconditional Stage 3 GSVD failure on the monotonic radical `√(x₃ + x₄)` in `fig1ExampleFun`:
for every box `(lb, ub)`, archive `cArc`, subset `S`, and positive step `δ`, `gsvdPred` returns
`false` on `i ∈ {3, 4}`. -/
theorem fig1ExampleFun_gsvdPred_false (lb ub : Fin 7 → ℝ) (cArc : Fin 7 → Fin 7 → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset (Fin 7)) {i : Fin 7} (hi : i = 3 ∨ i = 4) :
    gsvdPred fig1ExampleFun lb ub cArc δ S i = false := by
  rw [gsvdPred_def, decide_eq_false_iff_not]
  set base := coordSplice ((S.erase i : Finset (Fin 7)) : Set (Fin 7)) (cArc i) ub
  set lr := probeLoopAux fig1ExampleFun lb ub base i δ 0 (gsvdMaxSteps (lb i) (ub i) δ)
  have hlt : lr.1 < base i := probeLoopAux_fst_lt fig1ExampleFun lb ub base i hδ 0 _
  have hle : fig1ExampleFun (coordReplace base i lr.1) ≤ fig1ExampleFun base := by
    rcases hi with rfl | rfl
    · have hn : ∀ j : Fin 7, j ≠ 3 → coordReplace base 3 lr.1 j = base j :=
        fun _ hj ↦ coordReplace_ne _ _ hj
      simp only [fig1ExampleFun_apply, coordReplace_same, hn 0 (by decide), hn 1 (by decide),
        hn 2 (by decide), hn 4 (by decide), hn 5 (by decide), hn 6 (by decide)]
      linarith [Real.sqrt_le_sqrt (by linarith : lr.1 + base 4 ≤ base 3 + base 4)]
    · have hn : ∀ j : Fin 7, j ≠ 4 → coordReplace base 4 lr.1 j = base j :=
        fun _ hj ↦ coordReplace_ne _ _ hj
      simp only [fig1ExampleFun_apply, coordReplace_same, hn 0 (by decide), hn 1 (by decide),
        hn 2 (by decide), hn 3 (by decide), hn 5 (by decide), hn 6 (by decide)]
      linarith [Real.sqrt_le_sqrt (by linarith : base 3 + lr.1 ≤ base 3 + base 4)]
  intro ⟨hL, _⟩; linarith

/-- Boundary-minimum immediate `t = 0` exit of `probeLoopAux` in Stage 3 GSVD when
`cArc i i - δ < lb i` (in particular at the boundary minimizer `cArc i i = lb i`). -/
theorem fig1ExampleFun_gsvd_boundary_exit {lb ub : Fin 7 → ℝ} {cArc : Fin 7 → Fin 7 → ℝ}
    {δ : ℝ} (S : Finset (Fin 7)) (i : Fin 7) (hoob : cArc i i - δ < lb i) :
    let base := coordSplice ((S.erase i : Finset (Fin 7)) : Set (Fin 7)) (cArc i) ub
    probeLoopAux fig1ExampleFun lb ub base i δ 0 (gsvdMaxSteps (lb i) (ub i) δ) =
      (cArc i i - δ, cArc i i + δ) := by
  intro base
  have hBaseI : base i = cArc i i := by simp [base]
  simpa only [hBaseI] using
    probeLoopAux_out_of_bounds_step_zero fig1ExampleFun (gsvdMaxSteps (lb i) (ub i) δ)
      (base := base) (i := i) (Or.inl (by rwa [hBaseI]))

end HonestFig1

/-! ### 2. Reverse-Scan Context Archive Spec and General Optimality Helpers -/

section GeneralArchiveAndHelpers

private def revFinRange (D : ℕ) : ∀ b ≤ D, List (Fin D)
  | 0, _ => []
  | b + 1, hb => ⟨b, hb⟩ :: revFinRange D b (Nat.le_of_lt hb)

private lemma revFinRange_length (D b : ℕ) (hb : b ≤ D) :
    (revFinRange D b hb).length = b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [revFinRange, ih]

private lemma revFinRange_getElem (D b : ℕ) (hb : b ≤ D) (k : ℕ)
    (hk : k < (revFinRange D b hb).length) :
    ((revFinRange D b hb)[k]'hk).1 = b - 1 - k := by
  induction b generalizing k with
  | zero => simp [revFinRange_length] at hk
  | succ b ih =>
    cases k with
    | zero => simp [revFinRange]
    | succ k =>
      have hk' : k < (revFinRange D b (Nat.le_of_lt hb)).length := by
        simpa [revFinRange_length] using hk
      simp only [revFinRange, List.getElem_cons_succ]
      rw [ih (Nat.le_of_lt hb) k hk']; omega

private lemma list_finRange_reverse_eq (D : ℕ) :
    (List.finRange D).reverse = revFinRange D D le_rfl := by
  refine List.ext_getElem (by simp [revFinRange_length]) fun k hk1 hk2 ↦ Fin.ext ?_
  rw [List.getElem_reverse]; simp [revFinRange_getElem]

private lemma revFinRange_foldl_spec {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (ε₁ ε₂ : ℝ) (gssMin : Fin D → (Fin D → ℝ) → ℝ)
    (hgss : ∀ i cv, cv ∈ boxDomain lb ub → gssMin i cv ∈ Set.Icc (lb i) (ub i)) :
    let isSep : Fin D → Prop := fun i ↦ csgBeta1 f lb ub i < ε₁ ∨ msvdBeta2 f lb ub i < ε₂
    ∀ (b : ℕ) (hb : b ≤ D) (st : CsgArchiveState D),
      st.cv ∈ boxDomain lb ub → (∀ k, st.cArc k ∈ boxDomain lb ub) →
      (∀ j : Fin D, j.1 < b → st.cv j = midpointContext lb ub j) →
      (∀ j : Fin D, b ≤ j.1 →
        st.cv j = if isSep j then midpointContext lb ub j else st.cArc j j) →
      (∀ k : Fin D, b ≤ k.1 → ¬ isSep k → ∃ cv_k ∈ boxDomain lb ub,
        st.cArc k = coordReplace cv_k k (gssMin k cv_k) ∧
        (∀ j : Fin D, j.1 < k.1 → cv_k j = midpointContext lb ub j) ∧
        (∀ j : Fin D, k.1 < j.1 → cv_k j = st.cv j)) →
      let st' := (revFinRange D b hb).foldl (csgArchiveStep f lb ub ε₁ ε₂ gssMin) st
      st'.cv ∈ boxDomain lb ub ∧ (∀ k, st'.cArc k ∈ boxDomain lb ub) ∧
        (∀ j : Fin D,
          st'.cv j = if isSep j then midpointContext lb ub j else st'.cArc j j) ∧
        (∀ k : Fin D, ¬ isSep k → ∃ cv_k ∈ boxDomain lb ub,
          st'.cArc k = coordReplace cv_k k (gssMin k cv_k) ∧
          (∀ j : Fin D, j.1 < k.1 → cv_k j = midpointContext lb ub j) ∧
          (∀ j : Fin D, k.1 < j.1 → cv_k j = st'.cv j)) := by
  intro isSep b
  induction b with
  | zero =>
    intro hb st hcv hcArc _ hge hk; rw [revFinRange]
    exact ⟨hcv, hcArc, fun j ↦ hge j (Nat.zero_le _), fun k ↦ hk k (Nat.zero_le _)⟩
  | succ b ih =>
    intro hb st hcv hcArc hlt hge hk
    let i : Fin D := ⟨b, hb⟩
    let st₁ := csgArchiveStep f lb ub ε₁ ε₂ gssMin st i
    have hStep : st₁.cv ∈ boxDomain lb ub ∧ (∀ k, st₁.cArc k ∈ boxDomain lb ub) ∧
        (∀ j : Fin D, j.1 < b → st₁.cv j = midpointContext lb ub j) ∧
        (∀ j : Fin D, b ≤ j.1 →
          st₁.cv j = if isSep j then midpointContext lb ub j else st₁.cArc j j) ∧
        (∀ k : Fin D, b ≤ k.1 → ¬ isSep k → ∃ cv_k ∈ boxDomain lb ub,
          st₁.cArc k = coordReplace cv_k k (gssMin k cv_k) ∧
          (∀ j : Fin D, j.1 < k.1 → cv_k j = midpointContext lb ub j) ∧
          (∀ j : Fin D, k.1 < j.1 → cv_k j = st₁.cv j)) := by
      by_cases hsi : isSep i
      · have hSame : st₁.cv = st.cv ∧ st₁.cArc = st.cArc := by
          dsimp only [st₁]; rw [csgArchiveStep_def]; split_ifs with h1 h2
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact absurd hsi (not_or.mpr ⟨h1, h2⟩)
        refine ⟨hSame.1.symm ▸ hcv, hSame.2.symm ▸ hcArc,
          fun j hj ↦ hSame.1.symm ▸ hlt j (by omega), fun j hj ↦ ?_, fun k _ hkNS ↦ ?_⟩
        · rw [hSame.1, hSame.2]; by_cases hji : j = i
          · subst hji; simpa [hsi] using hlt i (Nat.lt_succ_self b)
          · exact hge j (by have : j.1 ≠ b := fun e ↦ hji (Fin.ext e); omega)
        · rw [hSame.1, hSame.2]; have hki : k ≠ i := fun e ↦ hkNS (e ▸ hsi)
          exact hk k (by have : k.1 ≠ b := fun e ↦ hki (Fin.ext e); omega) hkNS
      · obtain ⟨h1, h2⟩ := not_or.mp hsi
        dsimp only [st₁]; rw [csgArchiveStep_def]; simp only [h1, h2, ↓reduceIte]
        let cv' := coordReplace st.cv i (gssMin i st.cv)
        have hcv' : cv' ∈ boxDomain lb ub := coordReplace_mem_boxDomain hcv i (hgss i st.cv hcv)
        refine ⟨hcv', fun k ↦ by
            by_cases hki : k = i
            · rw [hki, Function.update_self]; exact hcv'
            · rw [Function.update_of_ne hki]; exact hcArc k,
          fun j hj ↦ by
            have hji : j ≠ i := fun e ↦ by have := congrArg Fin.val e; dsimp [i] at this; omega
            simp [coordReplace_ne _ _ hji, hlt j (by omega)],
          fun j hj ↦ by
            by_cases hji : j = i
            · subst hji; simp [hsi]
            · have hjb1 : b + 1 ≤ j.1 := by
                have : j.1 ≠ b := fun e ↦ hji (Fin.ext e); omega
              simp [coordReplace_ne _ _ hji, Function.update_of_ne hji, hge j hjb1],
          fun k _ hkNS ↦ ?_⟩
        by_cases hki : k = i
        · subst hki
          refine ⟨st.cv, hcv, by simp, fun j hj ↦ hlt j (by dsimp [i] at hj; omega),
            fun j hj ↦ ?_⟩
          have hji : j ≠ i := fun e ↦ by subst e; exact (lt_irrefl _) hj
          simp [coordReplace_ne _ _ hji]
        · have hkb1 : b + 1 ≤ k.1 := by have : k.1 ≠ b := fun e ↦ hki (Fin.ext e); omega
          obtain ⟨cv_k, hcvk_box, hk_eq, hk_lt, hk_gt⟩ := hk k hkb1 hkNS
          refine ⟨cv_k, hcvk_box, by simpa [Function.update_of_ne hki] using hk_eq, hk_lt,
            fun j hj ↦ ?_⟩
          have hji : j ≠ i := fun e ↦ by
            have := congrArg Fin.val e; dsimp [i] at this; omega
          rw [hk_gt j hj]; simp [coordReplace_ne _ _ hji]
    exact ih (Nat.le_of_lt hb) st₁ hStep.1 hStep.2.1 hStep.2.2.1 hStep.2.2.2.1 hStep.2.2.2.2

/-- Exact specification of `csgBuildArchive` along the reverse scan `(List.finRange D).reverse`:
all context rows stay in `boxDomain lb ub`, separable entries in `s1 ∪ s2` stay at
`midpointContext`, and every non-separable entry `k ∉ s1 ∪ s2` records `coordReplace cv_k k
(gssMin k cv_k)` for a feasible `cv_k` matching `midpointContext` below `k` and the final context
vector `st.cv` above `k`. -/
theorem csgBuildArchive_cArc_spec {D : ℕ} (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (ε₁ ε₂ : ℝ) (gssMin : Fin D → (Fin D → ℝ) → ℝ) (hlu : ∀ j, lb j ≤ ub j)
    (hgss : ∀ i cv, cv ∈ boxDomain lb ub → gssMin i cv ∈ Set.Icc (lb i) (ub i)) :
    let st := csgBuildArchive f lb ub ε₁ ε₂ gssMin
    st.cv ∈ boxDomain lb ub ∧
      (∀ k, st.cArc k ∈ boxDomain lb ub) ∧
      (∀ j, st.cv j = if j ∈ st.s1 ∪ st.s2 then midpointContext lb ub j else st.cArc j j) ∧
      (∀ k ∉ st.s1 ∪ st.s2, ∃ cv_k ∈ boxDomain lb ub,
        st.cArc k = coordReplace cv_k k (gssMin k cv_k) ∧
        (∀ j : Fin D, j.1 < k.1 → cv_k j = midpointContext lb ub j) ∧
        (∀ j : Fin D, k.1 < j.1 → cv_k j = st.cv j)) := by
  intro st
  have hmid : midpointContext lb ub ∈ boxDomain lb ub := midpointContext_mem_boxDomain hlu
  have hspec := revFinRange_foldl_spec f lb ub ε₁ ε₂ gssMin hgss D le_rfl
    { s1 := ∅, s2 := ∅, cv := midpointContext lb ub, cArc := fun _ ↦ midpointContext lb ub }
    hmid (fun _ ↦ hmid) (fun _ _ ↦ rfl) (fun j hj ↦ by omega) (fun k hk ↦ by omega)
  have hst : st = (revFinRange D D le_rfl).foldl (csgArchiveStep f lb ub ε₁ ε₂ gssMin)
      { s1 := ∅, s2 := ∅, cv := midpointContext lb ub, cArc := fun _ ↦ midpointContext lb ub } := by
    dsimp only [st]; rw [csgBuildArchive_def, list_finRange_reverse_eq]
  have hSep_iff : ∀ j : Fin D,
      (j ∈ st.s1 ∪ st.s2) ↔ (csgBeta1 f lb ub j < ε₁ ∨ msvdBeta2 f lb ub j < ε₂) := by
    intro j
    simp only [st, Finset.mem_union, mem_s1_csgBuildArchive_iff, mem_s2_csgBuildArchive_iff]
    tauto
  rw [← hst] at hspec
  refine ⟨hspec.1, hspec.2.1, fun j ↦ ?_, fun k hk ↦ ?_⟩
  · simpa only [hSep_iff j] using hspec.2.2.1 j
  · exact hspec.2.2.2 k ((hSep_iff k).not.mp hk)

/-- Elementary exponential upper bound `Real.exp (1 / 100) < 102 / 100`. -/
theorem exp_one_hundredth_lt_ratio : Real.exp (1 / 100 : ℝ) < 102 / 100 := by
  have hB := Real.exp_bound (show |(1 / 100 : ℝ)| ≤ 1 by norm_num) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_zero, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat, pow_two] at hB
  norm_num at hB; linarith [(abs_le.mp hB).2]

/-- Strict unimodality of `t ↦ -(C + (t - m) ^ 2)` on `[a, b]` whenever `m ∈ [a, b]`. -/
theorem isStrictlyUnimodalOn_neg_const_add_sq {a b m C : ℝ} (hm : m ∈ Set.Icc a b) :
    GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -(C + (t - m) ^ 2)) a b m := by
  have hsq := GoldenSection.isStrictlyUnimodalOn_neg_sq_sub hm
  refine ⟨hm, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · have hlt := hsq.2.1 hx hy hxy; dsimp only at hlt ⊢; linarith
  · have hlt := hsq.2.2 hx hy hxy; dsimp only at hlt ⊢; linarith

/-- Strict unimodality of `t ↦ -(C + √(A + (t - m) ^ 2))` on `[a, b]` when `m ∈ [a, b]` and
`0 ≤ A`. -/
theorem isStrictlyUnimodalOn_neg_const_add_sqrt {a b m C A : ℝ} (hm : m ∈ Set.Icc a b)
    (hA : 0 ≤ A) :
    GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -(C + √(A + (t - m) ^ 2))) a b m := by
  refine ⟨hm, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · have hsq : (y - m) ^ 2 < (x - m) ^ 2 := by nlinarith [hx.2, hy.2]
    have hs := Real.sqrt_lt_sqrt (by positivity) (by linarith : A + (y - m) ^ 2 < A + (x - m) ^ 2)
    dsimp only; linarith
  · have hsq : (x - m) ^ 2 < (y - m) ^ 2 := by nlinarith [hx.1, hy.1]
    have hs := Real.sqrt_lt_sqrt (by positivity) (by linarith : A + (x - m) ^ 2 < A + (y - m) ^ 2)
    dsimp only; linarith

end GeneralArchiveAndHelpers

/-! ### 3. End-to-End `csgRun` Recovery on `fig1InteriorFun` over `[1, 5]⁷` -/

section Fig1InteriorRecovery

/-- Interior-minimum 7-D composite objective matching `fig1ExampleFun`'s four variable classes:
`x₀ + x₁ x₂ + √(1 + (x₃ - 2)² + (x₄ - 2)²) + (x₅ - x₆ - 1)²`. -/
noncomputable def fig1InteriorFun (x : Fin 7 → ℝ) : ℝ :=
  x 0 + x 1 * x 2 + √(1 + (x 3 - 2) ^ 2 + (x 4 - 2) ^ 2) + (x 5 - x 6 - 1) ^ 2

theorem fig1InteriorFun_def (x : Fin 7 → ℝ) :
    fig1InteriorFun x =
      x 0 + x 1 * x 2 + √(1 + (x 3 - 2) ^ 2 + (x 4 - 2) ^ 2) + (x 5 - x 6 - 1) ^ 2 := by rfl

@[simp, grind =] theorem fig1InteriorFun_apply (x : Fin 7 → ℝ) :
    fig1InteriorFun x =
      x 0 + x 1 * x 2 + √(1 + (x 3 - 2) ^ 2 + (x 4 - 2) ^ 2) + (x 5 - x 6 - 1) ^ 2 := by rfl

/-- Constant lower bound `1` on `[1, 5]⁷` for `fig1InteriorFun`. -/
def fig1IntLb : Fin 7 → ℝ := fun _ ↦ 1
theorem fig1IntLb_def : fig1IntLb = fun _ : Fin 7 ↦ (1 : ℝ) := by rfl
@[simp, grind =] theorem fig1IntLb_apply (i : Fin 7) : fig1IntLb i = 1 := by rfl

/-- Constant upper bound `5` on `[1, 5]⁷` for `fig1InteriorFun`. -/
def fig1IntUb : Fin 7 → ℝ := fun _ ↦ 5
theorem fig1IntUb_def : fig1IntUb = fun _ : Fin 7 ↦ (5 : ℝ) := by rfl
@[simp, grind =] theorem fig1IntUb_apply (i : Fin 7) : fig1IntUb i = 5 := by rfl

/-- Search box `[1, 5]⁷` for `fig1InteriorFun`. -/
def fig1IntBox : Set (Fin 7 → ℝ) := boxDomain fig1IntLb fig1IntUb
theorem fig1IntBox_eq_boxDomain : fig1IntBox = boxDomain fig1IntLb fig1IntUb := by rfl
@[simp, grind =] theorem mem_fig1IntBox_iff {x : Fin 7 → ℝ} :
    x ∈ fig1IntBox ↔ ∀ i : Fin 7, 1 ≤ x i ∧ x i ≤ 5 := by
  rw [fig1IntBox_eq_boxDomain, mem_boxDomain_iff]; simp

/-- Global partial argmin separability of `fig1InteriorFun` on `fig1IntBox = [1, 5]⁷` across
`fig1Groups = ![{0}, {1}, {2}, {3}, {4}, {5, 6}]`. -/
theorem fig1InteriorFun_isArgminSeparableOn {c : Fin 7 → ℝ} (hc : c ∈ fig1IntBox) :
    IsArgminSeparableOn fig1IntBox fig1Groups c fig1InteriorFun := by
  rw [isArgminSeparableOn_iff]; intro x hx
  let w : Fin 7 → ℝ := ![1, 1, 1, 2, 2, 3, 2]; let r56 : ℝ := (c 5 - c 6 - 1) ^ 2
  let S (k : Fin 6) (z : Fin 7 → ℝ) : ℝ := fig1InteriorFun (coordSplice (fig1Groups k) c z)
  have hwBox : w ∈ fig1IntBox := mem_fig1IntBox_iff.mpr fun j ↦ by fin_cases j <;> norm_num [w]
  have hcMem := mem_fig1IntBox_iff.mp hc; have hxMem := mem_fig1IntBox_iff.mp hx
  have hc1 := (hcMem 1).1; have hc2 := (hcMem 2).1
  have hx0 := (hxMem 0).1; have hx1 := (hxMem 1).1; have hx2 := (hxMem 2).1
  have hS0 (z) : S 0 z = z 0 + c 1 * c 2 + √(1 + (c 3 - 2) ^ 2 + (c 4 - 2) ^ 2) + r56 := by
    simp [S, r56, fig1Groups_def]
  have hS1 (z) : S 1 z = c 0 + z 1 * c 2 + √(1 + (c 3 - 2) ^ 2 + (c 4 - 2) ^ 2) + r56 := by
    simp [S, r56, fig1Groups_def]
  have hS2 (z) : S 2 z = c 0 + c 1 * z 2 + √(1 + (c 3 - 2) ^ 2 + (c 4 - 2) ^ 2) + r56 := by
    simp [S, r56, fig1Groups_def]
  have hS3 (z) : S 3 z = c 0 + c 1 * c 2 + √(1 + (z 3 - 2) ^ 2 + (c 4 - 2) ^ 2) + r56 := by
    simp [S, r56, fig1Groups_def]
  have hS4 (z) : S 4 z = c 0 + c 1 * c 2 + √(1 + (c 3 - 2) ^ 2 + (z 4 - 2) ^ 2) + r56 := by
    simp [S, r56, fig1Groups_def]
  have hS5 (z) : S 5 z = c 0 + c 1 * c 2 + √(1 + (c 3 - 2) ^ 2 + (c 4 - 2) ^ 2) +
      (z 5 - z 6 - 1) ^ 2 := by simp [S, fig1Groups_def]
  have hChar : (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 2 ∧ x 4 = 2 ∧ x 5 - x 6 - 1 = 0) →
      IsMinOn fig1InteriorFun fig1IntBox x ∧ ∀ k : Fin 6, IsMinOn (S k) fig1IntBox x := by
    rintro ⟨e0, e1, e2, e3, e4, e56⟩; refine ⟨fun y hy ↦ ?_, fun k y hy ↦ ?_⟩
    · have hyMem := mem_fig1IntBox_iff.mp hy
      have hy0 := (hyMem 0).1; have hy1 := (hyMem 1).1; have hy2 := (hyMem 2).1
      have hsqrt : (1 : ℝ) ≤ √(1 + (y 3 - 2) ^ 2 + (y 4 - 2) ^ 2) :=
        calc (1 : ℝ) = √1 := Real.sqrt_one.symm
          _ ≤ √(1 + (y 3 - 2) ^ 2 + (y 4 - 2) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 3 - 2), sq_nonneg (y 4 - 2)])
      change fig1InteriorFun x ≤ fig1InteriorFun y
      simp only [fig1InteriorFun_apply, e0, e1, e2, e3, e4, e56]
      norm_num; nlinarith [sq_nonneg (y 5 - y 6 - 1)]
    · have hyMem := mem_fig1IntBox_iff.mp hy; fin_cases k
      · change S 0 x ≤ S 0 y; rw [hS0 x, hS0 y, e0]; linarith [(hyMem 0).1]
      · change S 1 x ≤ S 1 y; rw [hS1 x, hS1 y, e1]; nlinarith [(hyMem 1).1]
      · change S 2 x ≤ S 2 y; rw [hS2 x, hS2 y, e2]; nlinarith [(hyMem 2).1]
      · change S 3 x ≤ S 3 y; rw [hS3 x, hS3 y, e3]
        linarith [Real.sqrt_le_sqrt (show 1 + (2 - 2 : ℝ) ^ 2 + (c 4 - 2) ^ 2 ≤
          1 + (y 3 - 2) ^ 2 + (c 4 - 2) ^ 2 by linarith [sq_nonneg (y 3 - 2)])]
      · change S 4 x ≤ S 4 y; rw [hS4 x, hS4 y, e4]
        linarith [Real.sqrt_le_sqrt (show 1 + (c 3 - 2) ^ 2 + (2 - 2 : ℝ) ^ 2 ≤
          1 + (c 3 - 2) ^ 2 + (y 4 - 2) ^ 2 by linarith [sq_nonneg (y 4 - 2)])]
      · change S 5 x ≤ S 5 y; rw [hS5 x, hS5 y, e56]; linarith [sq_nonneg (y 5 - y 6 - 1)]
  constructor
  · intro hMin; have hle : fig1InteriorFun x ≤ fig1InteriorFun w := hMin hwBox
    have hwVal : fig1InteriorFun w = 3 := by simp [w]; norm_num
    rw [hwVal, fig1InteriorFun_apply] at hle
    have hmul : 1 ≤ x 1 * x 2 := by nlinarith
    have hsqrt : (1 : ℝ) ≤ √(1 + (x 3 - 2) ^ 2 + (x 4 - 2) ^ 2) :=
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √(1 + (x 3 - 2) ^ 2 + (x 4 - 2) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg (x 3 - 2), sq_nonneg (x 4 - 2)])
    have hsq : 0 ≤ (x 5 - x 6 - 1) ^ 2 := sq_nonneg _
    have esum34 : (x 3 - 2) ^ 2 + (x 4 - 2) ^ 2 = 0 := by
      have hsqEq := congrArg (· ^ 2) (show √(1 + (x 3 - 2) ^ 2 + (x 4 - 2) ^ 2) = 1 by linarith)
      rw [Real.sq_sqrt (by positivity)] at hsqEq; linarith
    have h3 : (x 3 - 2) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (x 4 - 2)]) (sq_nonneg _)
    have h4 : (x 4 - 2) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (x 3 - 2)]) (sq_nonneg _)
    exact (hChar ⟨by linarith, by nlinarith, by nlinarith, by linarith [sq_eq_zero_iff.mp h3],
      by linarith [sq_eq_zero_iff.mp h4], sq_eq_zero_iff.mp (by linarith)⟩).2
  · intro hSlices; have hs (k : Fin 6) : S k x ≤ S k w := hSlices k hwBox
    have hs0 := hs 0; rw [hS0 x, hS0 w, show w 0 = 1 from rfl] at hs0
    have hs1 := hs 1; rw [hS1 x, hS1 w, show w 1 = 1 from rfl] at hs1
    have hs2 := hs 2; rw [hS2 x, hS2 w, show w 2 = 1 from rfl] at hs2
    have hs3 := hs 3; rw [hS3 x, hS3 w, show w 3 = 2 from rfl] at hs3
    have hs4 := hs 4; rw [hS4 x, hS4 w, show w 4 = 2 from rfl] at hs4
    have hs5 := hs 5; rw [hS5 x, hS5 w, show w 5 - w 6 - 1 = 0 by norm_num [w]] at hs5
    have hsqrt3 : √(1 + (x 3 - 2) ^ 2 + (c 4 - 2) ^ 2) ≤
        √(1 + (2 - 2 : ℝ) ^ 2 + (c 4 - 2) ^ 2) := by linarith
    have hsqrt4 : √(1 + (c 3 - 2) ^ 2 + (x 4 - 2) ^ 2) ≤
        √(1 + (c 3 - 2) ^ 2 + (2 - 2 : ℝ) ^ 2) := by linarith
    have e3 : x 3 = 2 := by
      have := (Real.sqrt_le_sqrt_iff (by positivity)).mp hsqrt3
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have e4 : x 4 = 2 := by
      have := (Real.sqrt_le_sqrt_iff (by positivity)).mp hsqrt4
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    exact (hChar ⟨by linarith, by nlinarith, by nlinarith, e3, e4,
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))⟩).1

/-- Box-domain separability `IsLSGOSeparableOn` and `IsPartiallySeparableOn` for
`fig1InteriorFun` across `fig1Groups` on `boxDomain fig1IntLb fig1IntUb`. -/
theorem isLSGOSeparableOn_fig1InteriorFun {cv : Fin 7 → ℝ}
    (hcv : cv ∈ boxDomain fig1IntLb fig1IntUb) :
    IsLSGOSeparableOn fig1IntLb fig1IntUb fig1Groups cv fig1InteriorFun ∧
      IsPartiallySeparableOn fig1IntLb fig1IntUb fig1Groups cv fig1InteriorFun := by
  have hSep : IsLSGOSeparableOn fig1IntLb fig1IntUb fig1Groups cv fig1InteriorFun := by
    rw [isLSGOSeparableOn_def, ← fig1IntBox_eq_boxDomain]
    exact fig1InteriorFun_isArgminSeparableOn (fig1IntBox_eq_boxDomain.symm ▸ hcv)
  exact ⟨hSep, isPartiallySeparableOn_iff.mpr
    ⟨by decide, by decide, isGroupPartition_fig1Groups, hSep⟩⟩

private lemma fig1Int_beta1_coord_zero :
    csgBeta1 fig1InteriorFun fig1IntLb fig1IntUb 0 = 0 := by
  refine csgBeta1_eq_zero_of_additivelySeparable (g := id)
    (R := fun x ↦ x 1 * x 2 + √(1 + (x 3 - 2) ^ 2 + (x 4 - 2) ^ 2) + (x 5 - x 6 - 1) ^ 2)
    (fun x ↦ by simp; ring) (dependsOnlyOn_iff.mpr fun x y hxy ↦ ?_)
  rw [hxy 1 (by decide), hxy 2 (by decide), hxy 3 (by decide), hxy 4 (by decide),
    hxy 5 (by decide), hxy 6 (by decide)]

private lemma fig1Int_beta1_gt {i : Fin 7} (hi : i ≠ 0) :
    (1 / 100 : ℝ) < csgBeta1 fig1InteriorFun fig1IntLb fig1IntUb i := by
  have hll : fig1InteriorFun fig1IntLb = 3 + √3 := by simp; norm_num; ring
  have huu : fig1InteriorFun fig1IntUb = 31 + √19 := by simp; norm_num; ring
  have h12 : ∀ k : Fin 7, k = 1 ∨ k = 2 →
      (1 / 100 : ℝ) < csgBeta1 fig1InteriorFun fig1IntLb fig1IntUb k := by
    intro k hk
    have hul : fig1InteriorFun (csgProbeUL fig1IntLb fig1IntUb k) = 7 + √3 := by
      rcases hk with rfl | rfl <;> (simp; norm_num; ring)
    have hlu : fig1InteriorFun (csgProbeLU fig1IntLb fig1IntUb k) = 11 + √19 := by
      rcases hk with rfl | rfl <;> (simp; norm_num; ring)
    rw [csgBeta1_def, csgDelta1_def, csgDelta2_def, hul, hll, huu, hlu]
    rw [show (7 + √3 - (3 + √3)) - (31 + √19 - (11 + √19)) = -16 by ring]; norm_num
  have h34 : ∀ k : Fin 7, k = 3 ∨ k = 4 →
      (1 / 100 : ℝ) < csgBeta1 fig1InteriorFun fig1IntLb fig1IntUb k := by
    intro k hk
    have hul : fig1InteriorFun (csgProbeUL fig1IntLb fig1IntUb k) = 3 + √11 := by
      rcases hk with rfl | rfl <;> (simp; norm_num; ring)
    have hlu : fig1InteriorFun (csgProbeLU fig1IntLb fig1IntUb k) = 31 + √11 := by
      rcases hk with rfl | rfl <;> (simp; norm_num; ring)
    rw [csgBeta1_def, csgDelta1_def, csgDelta2_def, hul, hll, huu, hlu]
    have h11 : 331 / 100 < √11 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h3 : √3 < 174 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h19 : √19 < 436 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [show (3 + √11 - (3 + √3)) - (31 + √19 - (31 + √11)) = 2 * √11 - (√3 + √19) by ring,
      abs_of_pos (by linarith)]; linarith
  fin_cases i
  · exact absurd rfl hi
  · exact h12 1 (Or.inl rfl)
  · exact h12 2 (Or.inr rfl)
  · exact h34 3 (Or.inl rfl)
  · exact h34 4 (Or.inr rfl)
  · change (1 / 100 : ℝ) < csgBeta1 fig1InteriorFun fig1IntLb fig1IntUb 5
    have hul : fig1InteriorFun (csgProbeUL fig1IntLb fig1IntUb 5) = 11 + √3 := by
      simp; norm_num; ring
    have hlu : fig1InteriorFun (csgProbeLU fig1IntLb fig1IntUb 5) = 55 + √19 := by
      simp; norm_num; ring
    rw [csgBeta1_def, csgDelta1_def, csgDelta2_def, hul, hll, huu, hlu]
    rw [show (11 + √3 - (3 + √3)) - (31 + √19 - (55 + √19)) = 32 by ring]; norm_num
  · change (1 / 100 : ℝ) < csgBeta1 fig1InteriorFun fig1IntLb fig1IntUb 6
    have hul : fig1InteriorFun (csgProbeUL fig1IntLb fig1IntUb 6) = 27 + √3 := by
      simp; norm_num; ring
    have hlu : fig1InteriorFun (csgProbeLU fig1IntLb fig1IntUb 6) = 39 + √19 := by
      simp; norm_num; ring
    rw [csgBeta1_def, csgDelta1_def, csgDelta2_def, hul, hll, huu, hlu]
    rw [show (27 + √3 - (3 + √3)) - (31 + √19 - (39 + √19)) = 32 by ring]; norm_num

private lemma fig1Int_beta2_coord_one_two :
    msvdBeta2 fig1InteriorFun fig1IntLb fig1IntUb 1 = 0 ∧
      msvdBeta2 fig1InteriorFun fig1IntLb fig1IntUb 2 = 0 := by
  have hDepR : DependsOnlyOn ({1, 2}ᶜ : Set (Fin 7))
      (fun x : Fin 7 → ℝ ↦
        x 0 + √(1 + (x 3 - 2) ^ 2 + (x 4 - 2) ^ 2) + (x 5 - x 6 - 1) ^ 2) :=
    dependsOnlyOn_iff.mpr fun x y hxy ↦ by
      rw [hxy 0 (by decide), hxy 3 (by decide), hxy 4 (by decide),
        hxy 5 (by decide), hxy 6 (by decide)]
  have hEq1 : ∀ x, fig1InteriorFun x = id (x 1) * x 2 +
      (x 0 + √(1 + (x 3 - 2) ^ 2 + (x 4 - 2) ^ 2) + (x 5 - x 6 - 1) ^ 2) := fun x ↦ by simp; ring
  have hEq2 : ∀ x, fig1InteriorFun x = id (x 2) * x 1 +
      (x 0 + √(1 + (x 3 - 2) ^ 2 + (x 4 - 2) ^ 2) + (x 5 - x 6 - 1) ^ 2) := fun x ↦ by simp; ring
  refine ⟨msvdBeta2_eq_zero hEq1 (dependsOnlyOn_iff.mpr fun _ _ hxy ↦ hxy 2 (by decide))
    (hDepR.mono fun j hj h1 ↦ hj (by simp at h1; simp [h1])) (by norm_num)
    (by norm_num) (by norm_num) (by simp),
    msvdBeta2_eq_zero hEq2 (dependsOnlyOn_iff.mpr fun _ _ hxy ↦ hxy 1 (by decide))
    (hDepR.mono fun j hj h2 ↦ hj (by simp at h2; simp [h2])) (by norm_num)
    (by norm_num) (by norm_num) (by simp)⟩

private lemma fig1Int_beta2_gt {i : Fin 7} (hi : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) :
    (1 / 100 : ℝ) < msvdBeta2 fig1InteriorFun fig1IntLb fig1IntUb i := by
  have hLogMono_rad : (1 / 100 : ℝ) < Real.log ((√(17 / 4) - √3) * (√19 - √(41 / 4)) /
      ((√11 - 3 / 2) * (7 / 2 - √11))) := by
    have h17_lb : 206 / 100 < √(17 / 4) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h3_ub : √3 < 174 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h19_lb : 435 / 100 < √19 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h41_ub : √(41 / 4) < 3205 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h11_lb : 331 / 100 < √11 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h11_ub : √11 < 332 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hB1 : 0 < √11 - 3 / 2 := sub_pos.mpr (by linarith)
    have hB2 : 0 < 7 / 2 - √11 := sub_pos.mpr (by linarith)
    have hNum : (32 / 100 : ℝ) * (1145 / 1000) < (√(17 / 4) - √3) * (√19 - √(41 / 4)) := by
      nlinarith
    have hDen : (√11 - 3 / 2) * (7 / 2 - √11) < (182 / 100 : ℝ) * (19 / 100) :=
      mul_lt_mul'' (by linarith) (by linarith) hB1.le hB2.le
    have hRatio : (102 / 100 : ℝ) < (√(17 / 4) - √3) * (√19 - √(41 / 4)) /
        ((√11 - 3 / 2) * (7 / 2 - √11)) := by
      rw [lt_div_iff₀ (mul_pos hB1 hB2)]; nlinarith
    rw [← Real.log_exp (1 / 100 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) (exp_one_hundredth_lt_ratio.trans hRatio)
  have hRadCase : ∀ k : Fin 7, k = 3 ∨ k = 4 →
      prop1Extract fig1InteriorFun k fig1IntLb = √3 - √(17 / 4) ∧
      prop1Extract fig1InteriorFun k (csgProbeUL fig1IntLb fig1IntUb k) = √11 - 3 / 2 ∧
      prop1Extract fig1InteriorFun k (csgProbeLU fig1IntLb fig1IntUb k) = √11 - 7 / 2 ∧
      prop1Extract fig1InteriorFun k fig1IntUb = √19 - √(41 / 4) := by
    intro k hk; rcases hk with rfl | rfl <;>
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [prop1Extract_def]
        simp only [fig1InteriorFun_apply, fig1IntLb_apply, coordReplace_def,
          Function.update_apply, Fin.reduceEq, ↓reduceIte]
        ring_nf
      · rw [prop1Extract_def]
        simp only [fig1InteriorFun_apply, fig1IntLb_apply, fig1IntUb_apply, csgProbeUL_apply,
          coordReplace_def, Function.update_apply, Fin.reduceEq, ↓reduceIte]
        ring_nf
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
      · rw [prop1Extract_def]
        simp only [fig1InteriorFun_apply, fig1IntLb_apply, fig1IntUb_apply, csgProbeLU_apply,
          coordReplace_def, Function.update_apply, Fin.reduceEq, ↓reduceIte]
        ring_nf
        rw [show (49 / 4 : ℝ) = (7 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
      · rw [prop1Extract_def]
        simp only [fig1InteriorFun_apply, fig1IntUb_apply, coordReplace_def,
          Function.update_apply, Fin.reduceEq, ↓reduceIte]
        ring_nf
  have hRadBeta : ∀ k : Fin 7, k = 3 ∨ k = 4 →
      (1 / 100 : ℝ) < msvdBeta2 fig1InteriorFun fig1IntLb fig1IntUb k := by
    intro k hk; obtain ⟨hll, hul, hlu, huu⟩ := hRadCase k hk
    have hN_ll : prop1Extract fig1InteriorFun k fig1IntLb < 0 := by
      rw [hll]; exact sub_neg.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have hP_ul : 0 < prop1Extract fig1InteriorFun k (csgProbeUL fig1IntLb fig1IntUb k) := by
      rw [hul, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have hN_lu : prop1Extract fig1InteriorFun k (csgProbeLU fig1IntLb fig1IntUb k) < 0 := by
      rw [hlu, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)]
      exact sub_neg.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have hP_uu : 0 < prop1Extract fig1InteriorFun k fig1IntUb := by
      rw [huu]; exact sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def, abs_of_neg hN_ll, abs_of_pos hP_ul,
      abs_of_neg hN_lu, abs_of_pos hP_uu, hll, hul, hlu, huu]
    have ha : 0 < √(17 / 4) - √3 := sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have hb : 0 < √11 - 3 / 2 := by linarith [hP_ul, hul]
    have hc : 0 < 7 / 2 - √11 := by linarith [hN_lu, hlu]
    have hd : 0 < √19 - √(41 / 4) := sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have hDiff : Real.log (-(√3 - √(17 / 4))) - Real.log (√11 - 3 / 2) -
        (Real.log (-(√11 - 7 / 2)) - Real.log (√19 - √(41 / 4))) =
        Real.log ((√(17 / 4) - √3) * (√19 - √(41 / 4)) / ((√11 - 3 / 2) * (7 / 2 - √11))) := by
      rw [neg_sub, neg_sub, Real.log_div (mul_pos ha hd).ne' (mul_pos hb hc).ne',
        Real.log_mul ha.ne' hd.ne', Real.log_mul hb.ne' hc.ne']; ring
    rw [hDiff, abs_of_pos (by linarith)]; exact hLogMono_rad
  rcases hi with rfl | rfl | rfl | rfl
  · exact hRadBeta 3 (Or.inl rfl)
  · exact hRadBeta 4 (Or.inr rfl)
  · have hll : prop1Extract fig1InteriorFun 5 fig1IntLb = -5 / 4 := by
      rw [prop1Extract_def]; simp; norm_num
    have hul : prop1Extract fig1InteriorFun 5 (csgProbeUL fig1IntLb fig1IntUb 5) = 35 / 4 := by
      rw [prop1Extract_def]; simp; norm_num
    have hlu : prop1Extract fig1InteriorFun 5 (csgProbeLU fig1IntLb fig1IntUb 5) = -21 / 4 := by
      rw [prop1Extract_def]; simp; norm_num
    have huu : prop1Extract fig1InteriorFun 5 fig1IntUb = -45 / 4 := by
      rw [prop1Extract_def]; simp; norm_num
    have hEq : Real.log (5 / 4 : ℝ) - Real.log (35 / 4) -
        (Real.log (21 / 4) - Real.log (45 / 4)) = Real.log (15 / 49) := by
      rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num),
        ← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def, hll, hul, hlu, huu,
      show |(-5 / 4 : ℝ)| = 5 / 4 by norm_num, show |(35 / 4 : ℝ)| = 35 / 4 by norm_num,
      show |(-21 / 4 : ℝ)| = 21 / 4 by norm_num, show |(-45 / 4 : ℝ)| = 45 / 4 by norm_num, hEq,
      abs_of_neg (Real.log_neg (by norm_num) (by norm_num)), ← Real.log_inv,
      show ((15 / 49 : ℝ))⁻¹ = 49 / 15 by norm_num, ← Real.log_exp (1 / 100 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) (exp_one_hundredth_lt_ratio.trans (by norm_num))
  · have hll : prop1Extract fig1InteriorFun 6 fig1IntLb = 3 / 4 := by
      rw [prop1Extract_def]; simp; norm_num
    have hul : prop1Extract fig1InteriorFun 6 (csgProbeUL fig1IntLb fig1IntUb 6) = 75 / 4 := by
      rw [prop1Extract_def]; simp; norm_num
    have hlu : prop1Extract fig1InteriorFun 6 (csgProbeLU fig1IntLb fig1IntUb 6) = -13 / 4 := by
      rw [prop1Extract_def]; simp; norm_num
    have huu : prop1Extract fig1InteriorFun 6 fig1IntUb = -5 / 4 := by
      rw [prop1Extract_def]; simp; norm_num
    have hEq : Real.log (3 / 4 : ℝ) - Real.log (75 / 4) -
        (Real.log (13 / 4) - Real.log (5 / 4)) = Real.log (1 / 65) := by
      rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num),
        ← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def, hll, hul, hlu, huu,
      show |(3 / 4 : ℝ)| = 3 / 4 by norm_num, show |(75 / 4 : ℝ)| = 75 / 4 by norm_num,
      show |(-13 / 4 : ℝ)| = 13 / 4 by norm_num, show |(-5 / 4 : ℝ)| = 5 / 4 by norm_num, hEq,
      abs_of_neg (Real.log_neg (by norm_num) (by norm_num)), ← Real.log_inv,
      show ((1 / 65 : ℝ))⁻¹ = 65 by norm_num, ← Real.log_exp (1 / 100 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) (exp_one_hundredth_lt_ratio.trans (by norm_num))

/-- End-to-end Stage 1–4 `csgRun` exact recovery on `fig1InteriorFun` over `[1, 5]⁷`:
with `ε₁ = ε₂ = 1/100`, `ε = 1/10`, and `δ = 1/4`, `csgRun` recovers `(s1 = {0}, s2 = {1, 2},
s3 = {3, 4}, groups = [{5, 6}])`, achieving `saMetric = 1`, `naMatchedMetric = 1`, and
`naGreedyMetric = 1` directly from the executable `csgRun` pipeline. -/
theorem csgRun_fig1InteriorFun_accuracy :
    let out : CsgOutput 7 :=
      csgRun fig1InteriorFun fig1IntLb fig1IntUb (1 / 100) (1 / 100) (1 / 10) (1 / 4)
    let sepStar : Finset (Fin 7) := {0, 1, 2, 3, 4}
    let sepFormed : Finset (Fin 7) := out.s1 ∪ out.s2 ∪ out.s3
    let gStar : Fin 1 → Finset (Fin 7) := fun _ ↦ {5, 6}
    let gFormed : Fin out.groups.length → Finset (Fin 7) := fun idx ↦ out.groups[idx]
    out.s1 = {0} ∧ out.s2 = {1, 2} ∧ out.s3 = {3, 4} ∧ out.groups = [{5, 6}] ∧
      saMetric sepStar sepFormed = 1 ∧
      naMatchedMetric gStar gFormed = 1 ∧
      naGreedyMetric gStar gFormed = 1 := by
  intro out sepStar sepFormed gStar gFormed
  let gss := csgGssMin fig1InteriorFun fig1IntLb fig1IntUb (1 / 10)
  let st := csgBuildArchive fig1InteriorFun fig1IntLb fig1IntUb (1 / 100) (1 / 100) gss
  have hs1 : st.s1 = {0} := by
    ext i; simp only [st, mem_s1_csgBuildArchive_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ by by_contra hne; linarith [fig1Int_beta1_gt hne],
      fun h ↦ by subst h; rw [fig1Int_beta1_coord_zero]; norm_num⟩
  have hs2 : st.s2 = {1, 2} := by
    ext i; simp only [st, mem_s2_csgBuildArchive_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hn1, h2⟩ ↦ ?_, fun hi ↦ ?_⟩
    · fin_cases i
      · exact absurd (by dsimp; rw [fig1Int_beta1_coord_zero]; norm_num) hn1
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (fig1Int_beta2_gt (Or.inl rfl)) (not_lt.mpr h2.le)
      · exact absurd (fig1Int_beta2_gt (Or.inr (Or.inl rfl))) (not_lt.mpr h2.le)
      · exact absurd (fig1Int_beta2_gt (Or.inr (Or.inr (Or.inl rfl)))) (not_lt.mpr h2.le)
      · exact absurd (fig1Int_beta2_gt (Or.inr (Or.inr (Or.inr rfl)))) (not_lt.mpr h2.le)
    · rcases hi with rfl | rfl
      · exact ⟨fun h ↦ by linarith [fig1Int_beta1_gt (by decide : (1 : Fin 7) ≠ 0)],
          by rw [fig1Int_beta2_coord_one_two.1]; norm_num⟩
      · exact ⟨fun h ↦ by linarith [fig1Int_beta1_gt (by decide : (2 : Fin 7) ≠ 0)],
          by rw [fig1Int_beta2_coord_one_two.2]; norm_num⟩
  have hNotSep : ∀ k : Fin 7, k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 → k ∉ st.s1 ∪ st.s2 := by
    intro k hk; rw [hs1, hs2]; rcases hk with rfl | rfl | rfl | rfl <;> decide
  have hSpec := csgBuildArchive_cArc_spec fig1InteriorFun fig1IntLb fig1IntUb (1 / 100) (1 / 100)
    gss (fun _ ↦ by norm_num) fun i cv _ ↦ csgGssMin_mem_Icc fig1InteriorFun (by norm_num) _ cv
  have hcArc6 : |st.cArc 6 6 - 2| ≤ 1 / 20 := by
    obtain ⟨cv₆, _, hcEq, hlt, _⟩ := hSpec.2.2.2 6 (hNotSep 6 (by simp))
    have h5 : cv₆ 5 = 3 := by
      have h := hlt 5 (by decide)
      simp only [midpointContext_apply, fig1IntLb_apply, fig1IntUb_apply] at h; linarith
    have hFun : (-fun t ↦ fig1InteriorFun (coordReplace cv₆ 6 t)) = fun t ↦
        -((cv₆ 0 + cv₆ 1 * cv₆ 2 + √(1 + (cv₆ 3 - 2) ^ 2 + (cv₆ 4 - 2) ^ 2)) + (t - 2) ^ 2) := by
      ext t; simp only [Pi.neg_apply, fig1InteriorFun_apply, coordReplace_same]
      have hn : ∀ j : Fin 7, j ≠ 6 → coordReplace cv₆ 6 t j = cv₆ j :=
        fun _ hj ↦ coordReplace_ne _ _ hj
      rw [hn 0 (by decide), hn 1 (by decide), hn 2 (by decide), hn 3 (by decide),
        hn 4 (by decide), hn 5 (by decide), h5]; ring
    have hUni : GoldenSection.IsStrictlyUnimodalOn
        (-fun t ↦ fig1InteriorFun (coordReplace cv₆ 6 t)) (fig1IntLb 6) (fig1IntUb 6) 2 := by
      rw [hFun]; exact isStrictlyUnimodalOn_neg_const_add_sq (by norm_num)
    have hBound := abs_csgGssMin_sub_le_half (ε := 1 / 10) (i := 6) (by norm_num) (by norm_num) hUni
    rw [show st.cArc 6 6 = gss 6 cv₆ by rw [hcEq, coordReplace_same]]; linarith
  have hcArc5 : |st.cArc 5 5 - (st.cArc 6 6 + 1)| ≤ 1 / 20 := by
    obtain ⟨cv₅, _, hcEq, _, hgt⟩ := hSpec.2.2.2 5 (hNotSep 5 (by simp))
    have h6 : cv₅ 6 = st.cArc 6 6 := by
      rw [hgt 6 (by decide), hSpec.2.2.1 6]
      split_ifs with hmem
      · exact absurd hmem (hNotSep 6 (by simp))
      · rfl
    have hmIn : st.cArc 6 6 + 1 ∈ Set.Icc (fig1IntLb 5) (fig1IntUb 5) := by
      simp only [fig1IntLb_apply, fig1IntUb_apply, Set.mem_Icc]
      have := abs_le.mp hcArc6; constructor <;> linarith
    have hFun : (-fun t ↦ fig1InteriorFun (coordReplace cv₅ 5 t)) = fun t ↦
        -((cv₅ 0 + cv₅ 1 * cv₅ 2 + √(1 + (cv₅ 3 - 2) ^ 2 + (cv₅ 4 - 2) ^ 2)) +
          (t - (st.cArc 6 6 + 1)) ^ 2) := by
      ext t; simp only [Pi.neg_apply, fig1InteriorFun_apply, coordReplace_same]
      have hn : ∀ j : Fin 7, j ≠ 5 → coordReplace cv₅ 5 t j = cv₅ j :=
        fun _ hj ↦ coordReplace_ne _ _ hj
      rw [hn 0 (by decide), hn 1 (by decide), hn 2 (by decide), hn 3 (by decide),
        hn 4 (by decide), hn 6 (by decide), h6]; ring
    have hUni : GoldenSection.IsStrictlyUnimodalOn
        (-fun t ↦ fig1InteriorFun (coordReplace cv₅ 5 t))
        (fig1IntLb 5) (fig1IntUb 5) (st.cArc 6 6 + 1) := by
      rw [hFun]; exact isStrictlyUnimodalOn_neg_const_add_sq hmIn
    have hBound := abs_csgGssMin_sub_le_half (ε := 1 / 10) (i := 5) (by norm_num) (by norm_num) hUni
    rw [show st.cArc 5 5 = gss 5 cv₅ by rw [hcEq, coordReplace_same]]; linarith
  have hcArc34 : ∀ k : Fin 7, k = 3 ∨ k = 4 → |st.cArc k k - 2| ≤ 1 / 20 := by
    intro k hk
    obtain ⟨cv_k, _, hcEq, _, _⟩ :=
      hSpec.2.2.2 k (hNotSep k (hk.elim (fun h ↦ h ▸ by simp) (fun h ↦ h ▸ by simp)))
    have hUni : GoldenSection.IsStrictlyUnimodalOn
        (-fun t ↦ fig1InteriorFun (coordReplace cv_k k t)) (fig1IntLb k) (fig1IntUb k) 2 := by
      rcases hk with rfl | rfl
      · have hFun : (-fun t ↦ fig1InteriorFun (coordReplace cv_k 3 t)) = fun t ↦
            -((cv_k 0 + cv_k 1 * cv_k 2 + (cv_k 5 - cv_k 6 - 1) ^ 2) +
              √((1 + (cv_k 4 - 2) ^ 2) + (t - 2) ^ 2)) := by
          ext t; simp only [Pi.neg_apply, fig1InteriorFun_apply, coordReplace_same]
          have hn : ∀ j : Fin 7, j ≠ 3 → coordReplace cv_k 3 t j = cv_k j :=
            fun _ hj ↦ coordReplace_ne _ _ hj
          rw [hn 0 (by decide), hn 1 (by decide), hn 2 (by decide), hn 4 (by decide),
            hn 5 (by decide), hn 6 (by decide)]; ring_nf
        rw [hFun]; exact isStrictlyUnimodalOn_neg_const_add_sqrt (by norm_num) (by positivity)
      · have hFun : (-fun t ↦ fig1InteriorFun (coordReplace cv_k 4 t)) = fun t ↦
            -((cv_k 0 + cv_k 1 * cv_k 2 + (cv_k 5 - cv_k 6 - 1) ^ 2) +
              √((1 + (cv_k 3 - 2) ^ 2) + (t - 2) ^ 2)) := by
          ext t; simp only [Pi.neg_apply, fig1InteriorFun_apply, coordReplace_same]
          have hn : ∀ j : Fin 7, j ≠ 4 → coordReplace cv_k 4 t j = cv_k j :=
            fun _ hj ↦ coordReplace_ne _ _ hj
          rw [hn 0 (by decide), hn 1 (by decide), hn 2 (by decide), hn 3 (by decide),
            hn 5 (by decide), hn 6 (by decide)]; ring_nf
        rw [hFun]; exact isStrictlyUnimodalOn_neg_const_add_sqrt (by norm_num) (by positivity)
    have hBound := abs_csgGssMin_sub_le_half (ε := 1 / 10) (i := k) (by norm_num) (by norm_num) hUni
    rw [show st.cArc k k = gss k cv_k by rw [hcEq, coordReplace_same]]; linarith
  let rem12 := Finset.univ \ (st.s1 ∪ st.s2)
  have hrem12 : rem12 = {3, 4, 5, 6} := by
    dsimp only [rem12]; rw [hs1, hs2]; ext j; fin_cases j <;> decide
  have hgsvd34 : ∀ k : Fin 7, k = 3 ∨ k = 4 →
      gsvdPred fig1InteriorFun fig1IntLb fig1IntUb st.cArc (1 / 4) rem12 k = true := by
    intro k hk; have hBk := abs_le.mp (hcArc34 k hk)
    let base := coordSplice ((rem12.erase k : Finset (Fin 7)) : Set (Fin 7)) (st.cArc k) fig1IntUb
    have hBaseI : base k = st.cArc k k := by simp [base]
    have hRadGt : ∀ d : ℝ, |d| = 1 / 4 →
        0 < fig1InteriorFun (coordReplace base k (base k + d)) - fig1InteriorFun base := by
      intro d hd
      have hSq : (base k - 2) ^ 2 < (base k + d - 2) ^ 2 := by
        rcases eq_or_eq_neg_of_abs_eq hd with rfl | rfl <;> nlinarith [hBk.1, hBk.2]
      rcases hk with rfl | rfl
      · have hn : ∀ j : Fin 7, j ≠ 3 → coordReplace base 3 (base 3 + d) j = base j :=
          fun _ hj ↦ coordReplace_ne _ _ hj
        simp only [fig1InteriorFun_apply, coordReplace_same, hn 0 (by decide), hn 1 (by decide),
          hn 2 (by decide), hn 4 (by decide), hn 5 (by decide), hn 6 (by decide)]
        linarith [Real.sqrt_lt_sqrt (by positivity) (show 1 + (base 3 - 2) ^ 2 + (base 4 - 2) ^ 2 <
          1 + (base 3 + d - 2) ^ 2 + (base 4 - 2) ^ 2 by linarith)]
      · have hn : ∀ j : Fin 7, j ≠ 4 → coordReplace base 4 (base 4 + d) j = base j :=
          fun _ hj ↦ coordReplace_ne _ _ hj
        simp only [fig1InteriorFun_apply, coordReplace_same, hn 0 (by decide), hn 1 (by decide),
          hn 2 (by decide), hn 3 (by decide), hn 5 (by decide), hn 6 (by decide)]
        linarith [Real.sqrt_lt_sqrt (by positivity) (show 1 + (base 3 - 2) ^ 2 + (base 4 - 2) ^ 2 <
          1 + (base 3 - 2) ^ 2 + (base 4 + d - 2) ^ 2 by linarith)]
    have hPosL := hRadGt (-1 / 4) (by norm_num); have hPosR := hRadGt (1 / 4) (by norm_num)
    rw [show base k + (-1 / 4) = base k - 1 / 4 by ring] at hPosL
    rw [gsvdPred_eq_decide_of_inBounds (by simp [fig1IntLb]; linarith)
      (by simp [fig1IntUb]; linarith) hPosL.ne' hPosR.ne']
    exact decide_eq_true ⟨hPosL, hPosR⟩
  have h5_bounds : (29 / 10 : ℝ) ≤ st.cArc 5 5 ∧ st.cArc 5 5 ≤ 31 / 10 := by
    have h6 := abs_le.mp hcArc6; have h5 := abs_le.mp hcArc5; constructor <;> linarith
  have h6_bounds : (39 / 20 : ℝ) ≤ st.cArc 6 6 ∧ st.cArc 6 6 ≤ 41 / 20 := by
    have h6 := abs_le.mp hcArc6; constructor <;> linarith
  have hgsvd5 : gsvdPred fig1InteriorFun fig1IntLb fig1IntUb st.cArc (1 / 4) rem12 5 = false := by
    let base := coordSplice ((rem12.erase 5 : Finset (Fin 7)) : Set (Fin 7)) (st.cArc 5) fig1IntUb
    have hB5 : base 5 = st.cArc 5 5 := by simp [base]
    have hB6 : base 6 = 5 := by simp [base, hrem12]
    have hDiff : ∀ t : ℝ, fig1InteriorFun (coordReplace base 5 t) - fig1InteriorFun base =
        (t - 6) ^ 2 - (base 5 - 6) ^ 2 := fun t ↦ by
      have hn : ∀ j : Fin 7, j ≠ 5 → coordReplace base 5 t j = base j :=
        fun _ hj ↦ coordReplace_ne _ _ hj
      simp only [fig1InteriorFun_apply, coordReplace_same, hn 0 (by decide), hn 1 (by decide),
        hn 2 (by decide), hn 3 (by decide), hn 4 (by decide), hn 6 (by decide), hB6]; ring
    have hPosL : 0 < fig1InteriorFun (coordReplace base 5 (base 5 - 1 / 4)) -
        fig1InteriorFun base := by rw [hDiff, hB5]; nlinarith [h5_bounds.1, h5_bounds.2]
    have hNegR : fig1InteriorFun (coordReplace base 5 (base 5 + 1 / 4)) -
        fig1InteriorFun base < 0 := by rw [hDiff, hB5]; nlinarith [h5_bounds.1, h5_bounds.2]
    rw [gsvdPred_eq_decide_of_inBounds (by simp [fig1IntLb]; linarith [h5_bounds.1])
      (by simp [fig1IntUb]; linarith [h5_bounds.2]) hPosL.ne' hNegR.ne]
    exact decide_eq_false (fun ⟨_, h⟩ ↦ hNegR.not_gt h)
  have h6_probe_sign : ∀ {U : Finset (Fin 7)}, (5 : Fin 7) ∈ U → (6 : Fin 7) ∉ U →
      let base := coordSplice (U : Set (Fin 7)) (st.cArc 6) fig1IntUb
      0 < fig1InteriorFun (coordReplace base 6 (base 6 - 1 / 4)) - fig1InteriorFun base ∧
        fig1InteriorFun (coordReplace base 6 (base 6 + 1 / 4)) - fig1InteriorFun base < 0 := by
    intro U h5U h6nU base
    have hB6 : base 6 = st.cArc 6 6 := by simp [base, h6nU]
    have hB5 : base 5 = 5 := by simp [base, h5U]
    have hDiff : ∀ t : ℝ, fig1InteriorFun (coordReplace base 6 t) - fig1InteriorFun base =
        (4 - t) ^ 2 - (4 - base 6) ^ 2 := fun t ↦ by
      have hn : ∀ j : Fin 7, j ≠ 6 → coordReplace base 6 t j = base j :=
        fun _ hj ↦ coordReplace_ne _ _ hj
      simp only [fig1InteriorFun_apply, coordReplace_same, hn 0 (by decide), hn 1 (by decide),
        hn 2 (by decide), hn 3 (by decide), hn 4 (by decide), hn 5 (by decide), hB5]; ring
    exact ⟨by rw [hDiff, hB6]; nlinarith [h6_bounds.1, h6_bounds.2],
      by rw [hDiff, hB6]; nlinarith [h6_bounds.1, h6_bounds.2]⟩
  have hgsvd6 : gsvdPred fig1InteriorFun fig1IntLb fig1IntUb st.cArc (1 / 4) rem12 6 = false := by
    obtain ⟨hPosL, hNegR⟩ := h6_probe_sign (U := rem12.erase 6)
      (by simp [hrem12]) (Finset.notMem_erase 6 rem12)
    rw [gsvdPred_eq_decide_of_inBounds (by simp [fig1IntLb]; linarith [h6_bounds.1])
      (by simp [fig1IntUb]; linarith [h6_bounds.2]) hPosL.ne' hNegR.ne]
    exact decide_eq_false (fun ⟨_, h⟩ ↦ hNegR.not_gt h)
  have hgsvdPred_iff : ∀ j ∈ rem12,
      gsvdPred fig1InteriorFun fig1IntLb fig1IntUb st.cArc (1 / 4) rem12 j =
        decide (j = 3 ∨ j = 4) := by
    intro j hj; rw [hrem12] at hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hgsvd34 3 (Or.inl rfl)
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hgsvd34 4 (Or.inr rfl)
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hgsvd5
        · rw [Finset.mem_singleton.mp hj]; exact hgsvd6
  have hout1 : out.s1 = {0} := by dsimp only [out]; rw [csgRun_def]; exact hs1
  have hout2 : out.s2 = {1, 2} := by dsimp only [out]; rw [csgRun_def]; exact hs2
  have hout3 : out.s3 = {3, 4} := by
    dsimp only [out]; rw [csgRun_def]
    change rem12.filter (fun i ↦ gsvdPred fig1InteriorFun fig1IntLb fig1IntUb st.cArc
      (1 / 4) rem12 i) = {3, 4}
    ext j; rw [Finset.mem_filter]; constructor
    · rintro ⟨hj, h⟩; rw [hgsvdPred_iff j hj] at h; simpa using h
    · intro h
      have hj : j ∈ rem12 := by
        rw [hrem12]; rcases Finset.mem_insert.mp h with rfl | h4
        · decide
        · rw [Finset.mem_singleton.mp h4]; decide
      refine ⟨hj, ?_⟩; rw [hgsvdPred_iff j hj]; simpa using h
  have houtG : out.groups = [{5, 6}] := by
    dsimp only [out]; rw [csgRun_def]
    have hV : rem12.filter (fun i ↦ !gsvdPred fig1InteriorFun fig1IntLb fig1IntUb st.cArc
        (1 / 4) rem12 i) = ({5, 6} : Finset (Fin 7)) := by
      ext j; rw [Finset.mem_filter]; constructor
      · rintro ⟨hj, h⟩; rw [hgsvdPred_iff j hj] at h; rw [hrem12] at hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp at h
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · simp at h
          · rcases Finset.mem_insert.mp hj with rfl | hj
            · simp
            · rw [Finset.mem_singleton.mp hj]; simp
      · intro h
        have hj : j ∈ rem12 := by
          rw [hrem12]; rcases Finset.mem_insert.mp h with rfl | h6
          · decide
          · rw [Finset.mem_singleton.mp h6]; decide
        refine ⟨hj, ?_⟩; rw [hgsvdPred_iff j hj]
        rcases Finset.mem_insert.mp h with rfl | h6
        · rfl
        · rw [Finset.mem_singleton.mp h6]; rfl
    have hSort : ({5, 6} : Finset (Fin 7)).sort (· ≤ ·) = [5, 6] := by
      apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ le_antisymm h1 h2)
        (Finset.pairwise_sort _ _) (by decide)
      exact (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)).mpr (fun x ↦ by simp)
    change nvgRunOnF fig1InteriorFun fig1IntLb fig1IntUb st.cArc (1 / 4)
      ((rem12.filter (fun i ↦ !gsvdPred fig1InteriorFun fig1IntLb fig1IntUb st.cArc
        (1 / 4) rem12 i)).sort (· ≤ ·)) = [{5, 6}]
    rw [hV, hSort, nvgRunOnF_cons, List.foldl_cons, List.foldl_nil]
    obtain ⟨hPosL, hNegR⟩ := h6_probe_sign (U := ({5} : Finset (Fin 7))) (by simp) (by decide)
    have hInt : rgdInteractsOn fig1InteriorFun fig1IntLb fig1IntUb st.cArc (1 / 4) 6
        ({5} : Finset (Fin 7)) = true := by
      rw [rgdInteractsOn_eq_decide_of_inBounds (by decide)
        (by simp [fig1IntLb]; linarith [h6_bounds.1])
        (by simp [fig1IntUb]; linarith [h6_bounds.2]) hPosL.ne' hNegR.ne]
      exact decide_eq_true (Or.inr hNegR)
    have hFind : rgdFindGroupsOnF fig1InteriorFun fig1IntLb fig1IntUb st.cArc (1 / 4) 6 [{5}] =
        [{5}] := by
      rw [rgdFindGroupsOnF_def, rgdFindGroups_singleton, rgdGroupUnion_cons, rgdGroupUnion_nil,
        Finset.union_empty, hInt]; rfl
    rw [hFind, nvgStep_eq_merge]
    simp only [rgdGroupUnion_cons, rgdGroupUnion_nil, Finset.union_empty, List.filter_cons,
      List.elem_cons, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.nil_append]
    rw [show ({6, 5} : Finset (Fin 7)) = {5, 6} by decide]
  have hsep : sepFormed = sepStar := by
    dsimp only [sepFormed, sepStar]; rw [hout1, hout2, hout3]; decide
  have hsa : saMetric sepStar sepFormed = 1 := by
    rw [hsep]; exact saMetric_self ⟨0, by simp [sepStar]⟩
  have hlen : out.groups.length = 1 := by simp [houtG]
  let σ : Fin 1 ≃ Fin out.groups.length :=
    { toFun := fun _ ↦ ⟨0, hlen ▸ Nat.zero_lt_one⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ (Fin.eq_zero i).symm
      right_inv := fun j ↦ Fin.ext (by omega) }
  have hna := naGreedyMetric_exact_recovery_equiv gStar gFormed σ (by decide)
    (fun _ ↦ ⟨5, by simp [gStar]⟩)
    (fun i j hij ↦ absurd (Fin.eq_zero i |>.trans (Fin.eq_zero j).symm) hij)
    (fun i ↦ by simp [gFormed, gStar, σ, houtG])
  exact ⟨hout1, hout2, hout3, houtG, hsa, hna.1, hna.2.2⟩

end Fig1InteriorRecovery

end Papers.arxiv_2403_01192
