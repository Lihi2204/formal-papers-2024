module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2404_04065.CurveTrees
public import Papers.arxiv_2404_04065.Defs
public import Papers.arxiv_2404_04065.VoronoiPointLocation
public import Papers.arxiv_2404_04065.WalkLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Curve Discrete Fréchet Distance Oracles for `k = 1, 2, 3` (Section 4.0–4.2)

Formalizes all results of Sections 4 (warm-up `k = 1`), 4.1 (`k = 2`), and 4.2 (`k = 3`) of
Aronov–Farhana–Katz–Ramesh (arXiv:2404.04065) unconditionally under standard Lean axioms:

* `discreteFrechet_one_le_iff` and `discreteFrechet_succ_le_iff`: layer-by-layer characterization
  of `discreteFrechet A B ≤ r` directly from monotone walks.
* Warm-up `k = 1` (`thm_oracle_1_full`, `thm_oracle_1_subcurve`).
* `k = 2`: Observation `obs:feasible-2` (`obs_feasible_2`), the `O(log³ n)` binary-search lemma
  (`lemma_oracle_2_log3` via `Cslib.Query.lowerBoundQ`), and Theorem `thm_oracle_2` (`O(n log n)`
  space, `O(log² n)` query for full `P` and arbitrary subcurves).
* `k = 3`: counterexamples (`counterexample_claim_feasible_3_literal`,
  `counterexample_oracle_3_unrepaired`), repaired Claim `cl:feasible-3`
  (`claim_feasible_3_repaired`), Observation `obs:feasible-3` (`obs_feasible_3`), and
  Lemma/Theorem `thm:oracle-3` (`lemma_oracle_3_correct`, `thm_oracle_3`: `O(n log n)` space,
  `O(log³ n)` query for full `P` and arbitrary subcurves, without distinctness assumptions).
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 2: Warm-Up `k = 1` Oracles (Section 4, Figure 1 Row 1) -/

/-- **Warm-up `k = 1` (full curve)**: `O(n)` space (`≤ 304 * n + 2` nodes) and `O(log n)` query
time computing `d_dF(P, (a)) = d_max(P, a)`. -/
theorem thm_oracle_1_full {n : ℕ} (hn : 1 ≤ n) (P : Curve Point2 n) :
    ∃ D : SearchDAG Point2,
      D.numNodes ≤ 304 * n + 2 ∧
      (∀ a : Point2,
        dist a (D.eval a) = discreteFrechet P ![a] (by omega) Nat.zero_lt_one ∧
        D.steps a ≤ 21 * (Nat.log 2 (2 * n + 4) + 1) + 12) := by
  classical
  let S : Finset Point2 := Finset.univ.image P
  have hSne : S.Nonempty := ⟨P ⟨0, by omega⟩, Finset.mem_image_of_mem P (Finset.mem_univ _)⟩
  have hScard : S.card ≤ n := (Finset.card_image_le).trans (by simp)
  obtain ⟨D, hnodes, hsteps, heval⟩ := exists_farthestVoronoiPointLocation S hSne
  refine ⟨D, hnodes.trans (by omega), fun a ↦ ?_⟩
  have hstep' : D.steps a ≤ 21 * (Nat.log 2 (2 * n + 4) + 1) + 12 :=
    (hsteps a).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 21 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)) 12)
  refine ⟨?_, hstep'⟩
  have heq1 : ![a] = (fun _ : Fin 1 ↦ a) := by funext i; fin_cases i; rfl
  rw [heq1, discreteFrechet_single_right]
  obtain ⟨hmem, hmax⟩ := heval a
  obtain ⟨i₀, _, hi₀eq⟩ := Finset.mem_image.mp hmem
  apply le_antisymm
  · rw [← hi₀eq, dist_comm]
    exact le_dMax P (by omega) a i₀
  · rw [dMax_le_iff]; intro i
    rw [dist_comm]; exact hmax (P i) (Finset.mem_image_of_mem P (Finset.mem_univ i))

/-- **Warm-up `k = 1` (subcurve)**: `O(n log n)` space (`FvdTree`) and `O(log² n)` query time
computing `d_dF(P[ql, qr], (a))` for any query subcurve `P[ql, qr]`. -/
theorem thm_oracle_1_subcurve {n : ℕ} (hn : 1 ≤ n) (P : Curve Point2 n) :
    ∃ T : FvdTree P,
      T.space ≤ 310 * (Nat.log 2 n + 2) * n ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a : Point2),
        (T.queryMax ql qr a).1 =
          discreteFrechet (subcurve P ql qr hqlr hqr) ![a] (by omega) Nat.zero_lt_one ∧
        (T.queryMax ql qr a).2 ≤ 60 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2)) := by
  obtain ⟨T, hsp, hmax, _, _, _⟩ := exists_fvdTree hn P
  refine ⟨T, hsp, fun ql qr hqlr hqr a ↦ ?_⟩
  have heq1 : ![a] = (fun _ : Fin 1 ↦ a) := by funext i; fin_cases i; rfl
  rw [heq1, discreteFrechet_single_right]
  exact hmax ql qr hqlr hqr a

/-! ### Section 3: `k = 2` Distance Oracles (Section 4.1) -/

/-- **Observation `obs:feasible-2`** (Section 4.1, line 676): For any `d ≥ Δ(P, (a, b))`, `d` is
feasible (`d_dF(P, (a, b)) ≤ d`) if and only if the longest feasible prefix `P_⊢(d)` and longest
feasible suffix `P_⊣(d)` cover `P` (equivalently `suffixStart P b d ≤ prefixLen P a d`). -/
theorem obs_feasible_2 {X : Type*} [PseudoMetricSpace X] {n : ℕ} (hn : 1 ≤ n)
    (P : Curve X n) (a b : X) (d : ℝ)
    (hΔ : max (dist (P ⟨0, by omega⟩) a) (dist (P ⟨n - 1, by omega⟩) b) ≤ d) :
    discreteFrechet P ![a, b] (by omega) (by omega) ≤ d ↔
      suffixStart P b d ≤ prefixLen P a d := by
  rw [discreteFrechet_succ_le_iff P ![a, b] (by omega) Nat.zero_lt_one d]
  constructor
  · rintro ⟨s, hs, hdp, hcase⟩
    rw [discreteFrechet_one_le_iff] at hdp
    have hs_le_pref : s + 1 ≤ prefixLen P a d := by
      rw [le_prefixLen_iff P a d (by omega)]
      intro t ht
      simpa [takeCurve_apply] using hdp ⟨t.val, by omega⟩
    rcases hcase with h1 | ⟨hlt, h2⟩
    · have hsuff : suffixStart P b d ≤ s := by
        rw [suffixStart_le_iff P b d (by omega)]
        intro t ht; exact h1 t ht
      omega
    · have hsuff : suffixStart P b d ≤ s + 1 := by
        rw [suffixStart_le_iff P b d (by omega)]
        intro t ht; exact h2 t ht
      omega
  · intro hcov
    have hpref_pos : 0 < prefixLen P a d :=
      prefixLen_pos P (by omega) a (le_trans (le_max_left _ _) hΔ)
    have hpref_le : prefixLen P a d ≤ n := prefixLen_le P a d
    have hsuff_lt : suffixStart P b d < n :=
      suffixStart_lt P (by omega) b (le_trans (le_max_right _ _) hΔ)
    by_cases hs0 : suffixStart P b d = 0
    · refine ⟨0, by omega, ?_, Or.inl fun t _ ↦ ?_⟩
      · rw [discreteFrechet_one_le_iff]; intro t
        have ht0 : t.val = 0 := by omega
        simpa [takeCurve_apply, ht0] using le_trans (le_max_left _ _) hΔ
      · exact dist_le_of_suffixStart_le P b d (t := t) (by omega)
    · refine ⟨suffixStart P b d - 1, by omega, ?_, Or.inr ⟨by omega, fun t ht ↦ ?_⟩⟩
      · rw [discreteFrechet_one_le_iff]; intro t
        have htl := t.isLt
        simpa [takeCurve_apply] using
          dist_le_of_lt_prefixLen P a d (t := ⟨t.val, by omega⟩) (by dsimp; omega)
      · exact dist_le_of_suffixStart_le P b d (t := t) (by omega)

/-- Exact split-index characterization of `d_dF(P, (a, b))` for curves of length `≥ 2`. -/
theorem discreteFrechet_two_eq_min_split {n : ℕ} (P : Curve Point2 n)
    {ql qr : ℕ} (hqlr : ql ≤ qr) (hqr : qr < n) (a b : Point2) :
    discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b] (by omega) (by omega) =
      if hlt : ql < qr then
        (Finset.Ico ql qr).inf' (Finset.nonempty_Ico.mpr hlt) fun s ↦
          max (fMax P a ql s) (fMax P b (s + 1) qr)
      else max (dist (P ⟨ql, by omega⟩) a) (dist (P ⟨ql, by omega⟩) b) := by
  split_ifs with hlt
  · apply le_antisymm
    · rw [Finset.le_inf'_iff]; intro s hs
      have hsi := Finset.mem_Ico.mp hs
      set r := max (fMax P a ql s) (fMax P b (s + 1) qr)
      rw [discreteFrechet_succ_le_iff _ ![a, b] (by omega) Nat.zero_lt_one r]
      refine ⟨s - ql, by omega, ?_, Or.inr ⟨by omega, fun t ht ↦ ?_⟩⟩
      · rw [discreteFrechet_one_le_iff]; intro t
        have hfA : fMax P a ql s = dMax (subcurve P ql s hsi.1 (by omega)) (by omega) a :=
          fMax_eq_dMax_subcurve P a hsi.1 (by omega)
        let t' : Fin (s - ql + 1) := ⟨t.val, by omega⟩
        have hsub : subcurve P ql s hsi.1 (by omega) t' =
            takeCurve (subcurve P ql qr hqlr hqr) (s - ql + 1) (by omega) t := rfl
        have h1 : dist (subcurve P ql s hsi.1 (by omega) t') a ≤ fMax P a ql s := by
          rw [hfA]; exact le_dMax _ (by omega) a t'
        have h2 : fMax P a ql s ≤ r := le_max_left _ _
        have h3 : takeCurve (![a, b] : Curve Point2 2) 1 (by omega) ⟨0, Nat.zero_lt_one⟩ = a := rfl
        rw [h3, ← hsub]; exact h1.trans h2
      · have hs1 : s + 1 ≤ qr := by omega
        have hfB : fMax P b (s + 1) qr = dMax (subcurve P (s + 1) qr hs1 hqr) (by omega) b :=
          fMax_eq_dMax_subcurve P b hs1 hqr
        let t' : Fin (qr - (s + 1) + 1) := ⟨ql + t.val - (s + 1), by omega⟩
        have hsub : subcurve P (s + 1) qr hs1 hqr t' = subcurve P ql qr hqlr hqr t := by
          simp only [subcurve_apply, t']; congr 1
          exact Fin.ext (show s + 1 + (ql + t.val - (s + 1)) = ql + t.val by omega)
        have h1 : dist (subcurve P (s + 1) qr hs1 hqr t') b ≤ fMax P b (s + 1) qr := by
          rw [hfB]; exact le_dMax _ (by omega) b t'
        have h2 : fMax P b (s + 1) qr ≤ r := le_max_right _ _
        change dist (subcurve P ql qr hqlr hqr t) b ≤ r
        rw [← hsub]; exact h1.trans h2
    · set d := discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b] (by omega) (by omega)
      have hle : discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b] (by omega) (by omega) ≤ d :=
        le_rfl
      rw [discreteFrechet_succ_le_iff _ ![a, b] (by omega) Nat.zero_lt_one d] at hle
      obtain ⟨s, hs, hdp, hcase⟩ := hle
      rw [discreteFrechet_one_le_iff] at hdp
      have hex_s' : ∃ s' ∈ Finset.Ico ql qr,
          fMax P a ql s' ≤ d ∧ fMax P b (s' + 1) qr ≤ d := by
        rcases hcase with h1 | ⟨hs_lt, h2⟩
        · by_cases hs_end : s = qr - ql
          · refine ⟨qr - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
            · rw [fMax_eq_dMax_subcurve P a (by omega) (by omega), dMax_le_iff]; intro t
              have h := hdp ⟨t.val, by omega⟩
              simpa [takeCurve_apply, subcurve_apply] using h
            · rw [fMax_eq_dMax_subcurve P b (by omega) hqr, dMax_le_iff]; intro t
              have h := h1 ⟨qr - ql, by omega⟩ (by dsimp; omega)
              have heq : qr - 1 + 1 + t.val = ql + (qr - ql) := by omega
              simp only [subcurve_apply] at h ⊢
              exact (congrArg (fun k ↦ dist (P k) b) (Fin.ext heq)).trans_le h
          · refine ⟨ql + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
            · rw [fMax_eq_dMax_subcurve P a (by omega) (by omega), dMax_le_iff]; intro t
              have h := hdp ⟨t.val, by omega⟩
              simpa [takeCurve_apply, subcurve_apply] using h
            · rw [fMax_eq_dMax_subcurve P b (by omega) hqr, dMax_le_iff]; intro t
              have h := h1 ⟨s + 1 + t.val, by omega⟩ (by dsimp; omega)
              have heq : ql + s + 1 + t.val = ql + (s + 1 + t.val) := by omega
              simp only [subcurve_apply] at h ⊢
              exact (congrArg (fun k ↦ dist (P k) b) (Fin.ext heq)).trans_le h
        · refine ⟨ql + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
          · rw [fMax_eq_dMax_subcurve P a (by omega) (by omega), dMax_le_iff]; intro t
            have h := hdp ⟨t.val, by omega⟩
            simpa [takeCurve_apply, subcurve_apply] using h
          · rw [fMax_eq_dMax_subcurve P b (by omega) hqr, dMax_le_iff]; intro t
            have h := h2 ⟨s + 1 + t.val, by omega⟩ (by dsimp; omega)
            have heq : ql + s + 1 + t.val = ql + (s + 1 + t.val) := by omega
            simp only [subcurve_apply] at h ⊢
            exact (congrArg (fun k ↦ dist (P k) b) (Fin.ext heq)).trans_le h
      obtain ⟨s', hs'mem, hA, hB⟩ := hex_s'
      exact (Finset.inf'_le (fun s ↦ max (fMax P a ql s) (fMax P b (s + 1) qr)) hs'mem).trans
        (max_le hA hB)
  · have heq : ql = qr := by omega
    subst heq
    apply le_antisymm
    · rw [discreteFrechet_succ_le_iff _ ![a, b] (by omega) Nat.zero_lt_one _]
      refine ⟨0, by omega, ?_, Or.inl fun t _ ↦ ?_⟩
      · rw [discreteFrechet_one_le_iff]; intro t
        have ht0 : t.val = 0 := by omega
        have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
        simp [takeCurve_apply, subcurve_apply, ht_eq]
      · have ht0 : t.val = 0 := by omega
        have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
        simp [subcurve_apply, ht_eq]
    · have h1 := max_endpoints_le_discreteFrechet
        (subcurve P ql ql hqlr hqr) ![a, b] (by omega) (by omega)
      simpa [subcurve_apply] using h1

private lemma subcurve_endpoints_eq {X : Type*} [PseudoMetricSpace X] {n : ℕ} (P : Curve X n)
    {ql qr : ℕ} (hqlr : ql ≤ qr) (hqr : qr < n) (a b : X) :
    max (dist (P ⟨ql, by omega⟩) a) (dist (P ⟨qr, hqr⟩) b) =
      max (dist (subcurve P ql qr hqlr hqr ⟨0, by omega⟩) a)
        (dist (subcurve P ql qr hqlr hqr ⟨qr - ql, by omega⟩) b) := by
  simp only [subcurve_apply, Nat.add_zero]
  congr 2; congr 1; exact Fin.ext (show qr = ql + (qr - ql) by omega)

/-- `O(log² n)` feasibility test for `k = 2` on `FvdTree` using Observation `obs:feasible-2`. -/
noncomputable def FvdTree.decide2 {n : ℕ} {P : Curve Point2 n} (T : FvdTree P)
    (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b : Point2) (d : ℝ) : Bool × ℕ :=
  if max (dist (P ⟨ql, by omega⟩) a) (dist (P ⟨qr, hqr⟩) b) ≤ d then
    let (i, s1) := T.queryPrefixLen ql qr a d
    let (j, s2) := T.querySuffixStart ql qr b d
    (decide (j ≤ i), s1 + s2 + 2)
  else
    (false, 2)

/-- Two-part `O(log³ n)` binary-search oracle for `k = 2` (Section 4.1 Lemma, lines 693–708),
implemented using `Cslib.Query.lowerBoundQ`. -/
noncomputable def FvdTree.queryFrechet2Log3 {n : ℕ} {P : Curve Point2 n} (T : FvdTree P)
    (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b : Point2) : ℝ × ℕ :=
  let Δ := max (dist (P ⟨ql, by omega⟩) a) (dist (P ⟨qr, hqr⟩) b)
  let m := qr - ql + 1
  -- Left-to-right binary search for smallest prefix-feasible `d_L = max Δ (d_max(P[ql..ql+k], a))`.
  let tL (k : ℕ) : Bool :=
    let d := max Δ (T.queryMax ql (ql + k) a).1
    !(T.decide2 ql qr hqlr hqr a b d).1
  let qL := Cslib.Query.lowerBoundQ 0 m
  let oL : {ι : Type} → Cslib.Query.ProbeQuery ι → ι := Cslib.Query.ProbeQuery.oracleOf tL
  let kL := qL.eval oL
  let dL := max Δ (T.queryMax ql (ql + min kL (m - 1)) a).1
  -- Right-to-left binary search for smallest suffix-feasible `d_R = max Δ (d_max(P[qr-k..qr], b))`.
  let tR (k : ℕ) : Bool :=
    let d := max Δ (T.queryMax (qr - k) qr b).1
    !(T.decide2 ql qr hqlr hqr a b d).1
  let qR := Cslib.Query.lowerBoundQ 0 m
  let oR : {ι : Type} → Cslib.Query.ProbeQuery ι → ι := Cslib.Query.ProbeQuery.oracleOf tR
  let kR := qR.eval oR
  let dR := max Δ (T.queryMax (qr - min kR (m - 1)) qr b).1
  let wL : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ := fun op ↦ match op with
    | .probe k =>
        let r := T.queryMax ql (ql + k) a
        r.2 + (T.decide2 ql qr hqlr hqr a b (max Δ r.1)).2
  let wR : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ := fun op ↦ match op with
    | .probe k =>
        let r := T.queryMax (qr - k) qr b
        r.2 + (T.decide2 ql qr hqlr hqr a b (max Δ r.1)).2
  (min dL dR, qL.cost oL wL + qR.cost oR wR +
    (T.queryMax ql (ql + min kL (m - 1)) a).2 + (T.queryMax (qr - min kR (m - 1)) qr b).2 + 2)

/-- **Section 4.1 Lemma** (line 701): The binary-search `k = 2` oracle outputs the exact discrete
Fréchet distance in `O(log³ n)` worst-case time (also supporting arbitrary query subcurves). -/
theorem lemma_oracle_2_log3 {n : ℕ} (hn : 1 ≤ n) (P : Curve Point2 n) :
    ∃ T : FvdTree P,
      T.space ≤ 310 * (Nat.log 2 n + 2) * n ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b : Point2),
        (T.queryFrechet2Log3 ql qr hqlr hqr a b).1 =
          discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b] (by omega) (by omega) ∧
        (T.queryFrechet2Log3 ql qr hqlr hqr a b).2 ≤
          700 * (Nat.log 2 n + 2) ^ 2 * (Nat.log 2 (2 * n + 4) + 2)) := by
  obtain ⟨T, hsp, hmax, hpref, hsuff, _⟩ := exists_fvdTree hn P
  refine ⟨T, hsp, fun ql qr hqlr hqr a b ↦ ?_⟩
  let sub := subcurve P ql qr hqlr hqr
  let dStar := discreteFrechet sub ![a, b] (by omega) (by omega)
  let Δ := max (dist (P ⟨ql, by omega⟩) a) (dist (P ⟨qr, hqr⟩) b)
  have hΔ_sub : Δ = max (dist (sub ⟨0, by omega⟩) a) (dist (sub ⟨qr - ql, by omega⟩) b) :=
    subcurve_endpoints_eq P hqlr hqr a b
  have hΔ_le : Δ ≤ dStar := by
    have h1 := max_endpoints_le_discreteFrechet sub ![a, b] (by omega) (by omega)
    simpa [hΔ_sub] using h1
  have hdec : ∀ d : ℝ, (T.decide2 ql qr hqlr hqr a b d).1 = true ↔ dStar ≤ d := by
    intro d; dsimp only [FvdTree.decide2]
    split_ifs with hge
    · simp only [decide_eq_true_eq]
      rw [(hpref ql qr hqlr hqr a d).1, (hsuff ql qr hqlr hqr b d).1]
      have hge' : max (dist (sub ⟨0, by omega⟩) a) (dist (sub ⟨qr - ql + 1 - 1, by omega⟩) b) ≤
          d := by
        have hidx : (⟨qr - ql + 1 - 1, by omega⟩ : Fin (qr - ql + 1)) = ⟨qr - ql, by omega⟩ :=
          Fin.ext (show qr - ql + 1 - 1 = qr - ql by omega)
        rw [hidx, ← hΔ_sub]
        exact hge
      exact (obs_feasible_2 (by omega) sub a b d hge').symm
    · simp only [false_iff, not_le]
      exact lt_of_lt_of_le (lt_of_not_ge hge) hΔ_le
  have hdec_steps : ∀ d : ℝ,
      (T.decide2 ql qr hqlr hqr a b d).2 ≤
        182 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2) := by
    intro d; dsimp only [FvdTree.decide2]
    set X := (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2)
    have hX : 1 ≤ X := Nat.mul_pos (by omega) (by omega)
    have h182 : 182 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2) = 182 * X := by
      dsimp only [X]; ring
    rw [h182]
    split_ifs
    · have h1 := (hpref ql qr hqlr hqr a d).2
      have h2 := (hsuff ql qr hqlr hqr b d).2
      have h90 : 90 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2) = 90 * X := by
        dsimp only [X]; ring
      rw [h90] at h1 h2; omega
    · omega
  let m := qr - ql + 1
  let fL (k : ℕ) : ℝ := max Δ (T.queryMax ql (ql + k) a).1
  let fR (k : ℕ) : ℝ := max Δ (T.queryMax (qr - k) qr b).1
  have hfL_mono : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ < m → fL k₁ ≤ fL k₂ := by
    intro k₁ k₂ h12 h2m
    dsimp only [fL]
    rw [(hmax ql (ql + k₁) (by omega) (by omega) a).1,
        (hmax ql (ql + k₂) (by omega) (by omega) a).1]
    refine max_le_max_left Δ ?_
    rw [dMax_le_iff]; intro t
    let t' : Fin (ql + k₂ - ql + 1) := ⟨t.val, by omega⟩
    have ht : subcurve P ql (ql + k₂) (by omega) (by omega) t' =
        subcurve P ql (ql + k₁) (by omega) (by omega) t := by simp [subcurve_apply, t']
    rw [← ht]
    exact le_dMax _ (by omega) a t'
  have hfR_mono : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ < m → fR k₁ ≤ fR k₂ := by
    intro k₁ k₂ h12 h2m
    dsimp only [fR]
    rw [(hmax (qr - k₁) qr (by omega) hqr b).1, (hmax (qr - k₂) qr (by omega) hqr b).1]
    refine max_le_max_left Δ ?_
    rw [dMax_le_iff]; intro t
    let t' : Fin (qr - (qr - k₂) + 1) := ⟨(k₂ - k₁) + t.val, by omega⟩
    have ht : subcurve P (qr - k₂) qr (by omega) hqr t' =
        subcurve P (qr - k₁) qr (by omega) hqr t := by
      simp only [subcurve_apply, t']; congr 1
      exact Fin.ext (show qr - k₂ + (k₂ - k₁ + t.val) = qr - k₁ + t.val by omega)
    rw [← ht]
    exact le_dMax _ (by omega) b t'
  have hfL_top : dStar ≤ fL (m - 1) := by
    have htop : (T.queryMax ql (ql + (m - 1)) a).1 = dMax sub (by omega) a := by
      rw [(hmax ql (ql + (m - 1)) (by omega) (by omega) a).1]
      apply le_antisymm
      · rw [dMax_le_iff]; intro t
        let t' : Fin (qr - ql + 1) := ⟨t.val, by omega⟩
        have h : sub t' = subcurve P ql (ql + (m - 1)) (by omega) (by omega) t := by
          simp only [sub, subcurve_apply, t']
        rw [← h]; exact le_dMax sub (by omega) a t'
      · rw [dMax_le_iff]; intro t
        let t' : Fin (ql + (m - 1) - ql + 1) := ⟨t.val, by omega⟩
        have h : subcurve P ql (ql + (m - 1)) (by omega) (by omega) t' = sub t := by
          simp only [sub, subcurve_apply, t']
        rw [← h]; exact le_dMax _ (by omega) a t'
    dsimp only [fL]; rw [htop]
    dsimp only [dStar]
    have hleΔ : max (dist (sub ⟨0, by omega⟩) a) (dist (sub ⟨qr - ql + 1 - 1, by omega⟩) b) ≤
        max Δ (dMax sub (by omega) a) := by
      simp [hΔ_sub]
    rw [obs_feasible_2 (by omega) sub a b _ hleΔ]
    have hpref_all : m ≤ prefixLen sub a (max Δ (dMax sub (by omega) a)) := by
      rw [le_prefixLen_iff sub a _ le_rfl]; intro t _
      exact (le_dMax sub (by omega) a t).trans (le_max_right _ _)
    exact (suffixStart_le sub b _).trans hpref_all
  have hfR_top : dStar ≤ fR (m - 1) := by
    have htop : (T.queryMax (qr - (m - 1)) qr b).1 = dMax sub (by omega) b := by
      rw [(hmax (qr - (m - 1)) qr (by omega) hqr b).1]
      apply le_antisymm
      · rw [dMax_le_iff]; intro t
        let t' : Fin (qr - ql + 1) := ⟨t.val, by omega⟩
        have h : sub t' = subcurve P (qr - (m - 1)) qr (by omega) hqr t := by
          simp only [sub, subcurve_apply, t']; congr 1
          exact Fin.ext (show ql + t.val = qr - (m - 1) + t.val by dsimp only [m]; omega)
        rw [← h]; exact le_dMax sub (by omega) b t'
      · rw [dMax_le_iff]; intro t
        let t' : Fin (qr - (qr - (m - 1)) + 1) := ⟨t.val, by omega⟩
        have h : subcurve P (qr - (m - 1)) qr (by omega) hqr t' = sub t := by
          simp only [sub, subcurve_apply, t']; congr 1
          exact Fin.ext (show qr - (m - 1) + t.val = ql + t.val by dsimp only [m]; omega)
        rw [← h]; exact le_dMax _ (by omega) b t'
    dsimp only [fR]; rw [htop]
    dsimp only [dStar]
    have hleΔ : max (dist (sub ⟨0, by omega⟩) a) (dist (sub ⟨qr - ql + 1 - 1, by omega⟩) b) ≤
        max Δ (dMax sub (by omega) b) := by
      simp [hΔ_sub]
    rw [obs_feasible_2 (by omega) sub a b _ hleΔ]
    have hsuff_all : suffixStart sub b (max Δ (dMax sub (by omega) b)) ≤ 0 := by
      rw [suffixStart_le_iff sub b _ (Nat.zero_le _)]; intro t _
      exact (le_dMax sub (by omega) b t).trans (le_max_right _ _)
    exact hsuff_all.trans (Nat.zero_le _)
  dsimp only [FvdTree.queryFrechet2Log3]
  let tL (k : ℕ) : Bool := !(T.decide2 ql qr hqlr hqr a b (fL k)).1
  let tR (k : ℕ) : Bool := !(T.decide2 ql qr hqlr hqr a b (fR k)).1
  have htL_mono : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ < m → tL k₂ = true → tL k₁ = true := by
    intro k₁ k₂ _ h12 h2m ht2
    simp only [tL, Bool.not_eq_true'] at ht2 ⊢
    exact Bool.eq_false_iff.mpr fun h1 ↦
      absurd ((hdec _).mpr (((hdec _).mp h1).trans (hfL_mono k₁ k₂ h12 h2m))) (by simp [ht2])
  have htR_mono : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ < m → tR k₂ = true → tR k₁ = true := by
    intro k₁ k₂ _ h12 h2m ht2
    simp only [tR, Bool.not_eq_true'] at ht2 ⊢
    exact Bool.eq_false_iff.mpr fun h1 ↦
      absurd ((hdec _).mpr (((hdec _).mp h1).trans (hfR_mono k₁ k₂ h12 h2m))) (by simp [ht2])
  have hspecL := Cslib.Algorithms.Lean.lowerBound_spec tL htL_mono
  have hspecR := Cslib.Algorithms.Lean.lowerBound_spec tR htR_mono
  have hkL_eq : (Cslib.Query.lowerBoundQ 0 m).eval (Cslib.Query.ProbeQuery.oracleOf tL) =
      Cslib.Algorithms.Lean.lowerBound tL 0 m := by
    rw [Cslib.Query.eval_lowerBoundQ]; rfl
  have hkR_eq : (Cslib.Query.lowerBoundQ 0 m).eval (Cslib.Query.ProbeQuery.oracleOf tR) =
      Cslib.Algorithms.Lean.lowerBound tR 0 m := by
    rw [Cslib.Query.eval_lowerBoundQ]; rfl
  generalize hkL_gen :
      (Cslib.Query.lowerBoundQ 0 m).eval (Cslib.Query.ProbeQuery.oracleOf tL) = kL at hkL_eq ⊢
  generalize hkR_gen :
      (Cslib.Query.lowerBoundQ 0 m).eval (Cslib.Query.ProbeQuery.oracleOf tR) = kR at hkR_eq ⊢
  rw [← hkL_eq] at hspecL; rw [← hkR_eq] at hspecR
  have hkL_lt : kL < m := by
    by_contra hge; push Not at hge
    have ht := hspecL.2.2.1 (m - 1) (Nat.zero_le _) (by omega)
    simp only [tL, Bool.not_eq_true'] at ht
    exact absurd ((hdec _).mpr hfL_top) (by simp [ht])
  have hkR_lt : kR < m := by
    by_contra hge; push Not at hge
    have ht := hspecR.2.2.1 (m - 1) (Nat.zero_le _) (by omega)
    simp only [tR, Bool.not_eq_true'] at ht
    exact absurd ((hdec _).mpr hfR_top) (by simp [ht])
  have hminL : min kL (m - 1) = kL := min_eq_left (by omega)
  have hminR : min kR (m - 1) = kR := min_eq_left (by omega)
  constructor
  · rw [hminL, hminR]
    change min (fL kL) (fR kR) = dStar
    have hdL_ge : dStar ≤ fL kL := by
      have hf := hspecL.2.2.2 kL le_rfl hkL_lt
      simp only [tL, Bool.not_eq_false'] at hf; exact (hdec _).mp hf
    have hdR_ge : dStar ≤ fR kR := by
      have hf := hspecR.2.2.2 kR le_rfl hkR_lt
      simp only [tR, Bool.not_eq_false'] at hf; exact (hdec _).mp hf
    apply le_antisymm _ (le_min hdL_ge hdR_ge)
    have hΔ_dStar : max (dist (sub ⟨0, by omega⟩) a) (dist (sub ⟨qr - ql, by omega⟩) b) ≤
      dStar := by
      rw [← hΔ_sub]; exact hΔ_le
    have hcov := (obs_feasible_2 (by omega) sub a b dStar hΔ_dStar).mp le_rfl
    have hpref_pos : 0 < prefixLen sub a dStar :=
      prefixLen_pos sub (by omega) a (le_trans (le_max_left _ _) hΔ_dStar)
    have hpref_le : prefixLen sub a dStar ≤ m := prefixLen_le sub a dStar
    have hsuff_lt : suffixStart sub b dStar < m :=
      suffixStart_lt sub (by omega) b (le_trans (le_max_right _ _) hΔ_dStar)
    -- Note `fL (prefixLen - 1) ≤ dStar` and `fR (m - 1 - suffixStart) ≤ dStar`!
    have hfL_pref : fL (prefixLen sub a dStar - 1) ≤ dStar := by
      dsimp only [fL]; rw [(hmax ql (ql + (prefixLen sub a dStar - 1)) (by omega) (by omega) a).1]
      refine max_le hΔ_le ?_
      rw [dMax_le_iff]; intro t
      exact dist_le_of_lt_prefixLen sub a dStar (t := ⟨t.val, by omega⟩) (by dsimp; omega)
    have hfR_suff : fR (m - 1 - suffixStart sub b dStar) ≤ dStar := by
      dsimp only [fR]
      rw [(hmax (qr - (m - 1 - suffixStart sub b dStar)) qr (by omega) hqr b).1]
      refine max_le hΔ_le ?_
      rw [dMax_le_iff]; intro t
      have heq : qr - (m - 1 - suffixStart sub b dStar) + t.val =
        ql + (suffixStart sub b dStar + t.val) := by
        omega
      have hle := dist_le_of_suffixStart_le sub b dStar
        (t := ⟨suffixStart sub b dStar + t.val, by omega⟩) (by dsimp; omega)
      simpa [sub, subcurve_apply, heq] using hle
    by_cases hL_eq : dStar ≤ fL (prefixLen sub a dStar - 1)
    · have hkL_le : kL ≤ prefixLen sub a dStar - 1 := by
        by_contra hgt; push Not at hgt
        have ht := hspecL.2.2.1 (prefixLen sub a dStar - 1) (Nat.zero_le _) hgt
        simp only [tL, Bool.not_eq_true'] at ht
        exact absurd ((hdec _).mpr hL_eq) (by simp [ht])
      exact (min_le_left _ _).trans ((hfL_mono kL _ hkL_le (by omega)).trans hfL_pref)
    · by_cases hR_eq : dStar ≤ fR (m - 1 - suffixStart sub b dStar)
      · have hkR_le : kR ≤ m - 1 - suffixStart sub b dStar := by
          by_contra hgt; push Not at hgt
          have ht := hspecR.2.2.1 (m - 1 - suffixStart sub b dStar) (Nat.zero_le _) hgt
          simp only [tR, Bool.not_eq_true'] at ht
          exact absurd ((hdec _).mpr hR_eq) (by simp [ht])
        exact (min_le_right _ _).trans ((hfR_mono kR _ hkR_le (by omega)).trans hfR_suff)
      · exfalso
        push Not at hL_eq hR_eq
        set r' := max (fL (prefixLen sub a dStar - 1)) (fR (m - 1 - suffixStart sub b dStar))
        have hr'_lt : r' < dStar := max_lt hL_eq hR_eq
        have hr'_geΔ : Δ ≤ r' := le_trans (le_max_left _ _) (le_max_left _ _)
        have hpref' : prefixLen sub a dStar ≤ prefixLen sub a r' := by
          rw [le_prefixLen_iff sub a r' hpref_le]; intro t ht
          have hle1 : dist (sub t) a ≤ (T.queryMax ql (ql + (prefixLen sub a dStar - 1)) a).1 := by
            rw [(hmax ql (ql + (prefixLen sub a dStar - 1)) (by omega) (by omega) a).1]
            let t' : Fin (ql + (prefixLen sub a dStar - 1) - ql + 1) := ⟨t.val, by omega⟩
            exact le_dMax (subcurve P ql _ (by omega) (by omega)) (by omega) a t'
          exact hle1.trans ((le_max_right _ _).trans (le_max_left _ _))
        have hsuff' : suffixStart sub b r' ≤ suffixStart sub b dStar := by
          rw [suffixStart_le_iff sub b r' (by omega)]; intro t ht
          have hle1 : dist (sub t) b ≤
              (T.queryMax (qr - (m - 1 - suffixStart sub b dStar)) qr b).1 := by
            rw [(hmax (qr - (m - 1 - suffixStart sub b dStar)) qr (by omega) hqr b).1]
            let t' : Fin (qr - (qr - (m - 1 - suffixStart sub b dStar)) + 1) :=
              ⟨t.val - suffixStart sub b dStar, by omega⟩
            have hsub : subcurve P (qr - (m - 1 - suffixStart sub b dStar)) qr (by omega) hqr t' =
                sub t := by
              simp only [sub, subcurve_apply, t']; congr 1
              exact Fin.ext (show qr - (m - 1 - suffixStart sub b dStar) +
                (t.val - suffixStart sub b dStar) = ql + t.val by omega)
            rw [← hsub]
            exact le_dMax (subcurve P _ qr (by omega) hqr) (by omega) b t'
          exact hle1.trans ((le_max_right _ _).trans (le_max_right _ _))
        have hfeas' : dStar ≤ r' :=
          (obs_feasible_2 (by omega) sub a b r' (hΔ_sub ▸ hr'_geΔ)).mpr
            (hsuff'.trans (hcov.trans hpref'))
        linarith
  · -- `O(log³ n)` step bound using `Cslib.Query.cost_lowerBoundQ_le`.
    set X := (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2)
    have hX : 1 ≤ X := Nat.mul_pos (by omega) (by omega)
    have h60X : 60 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2) = 60 * X := by
      dsimp only [X]; ring
    have h182X : 182 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2) = 182 * X := by
      dsimp only [X]; ring
    set B := 242 * X
    have hcL := Cslib.Query.cost_lowerBoundQ_le (Cslib.Query.ProbeQuery.oracleOf tL)
      (fun op ↦ match op with
        | .probe k =>
            let r := T.queryMax ql (ql + k) a
            r.2 + (T.decide2 ql qr hqlr hqr a b (max Δ r.1)).2)
      (c := B) (lo := 0) (hi := m) (fun k _ hkm ↦ by
        have h1 := (hmax ql (ql + k) (by omega) (by omega) a).2
        have h2 := hdec_steps (max Δ (T.queryMax ql (ql + k) a).1)
        rw [h60X] at h1; rw [h182X] at h2; dsimp only [B]; omega)
    have hcR := Cslib.Query.cost_lowerBoundQ_le (Cslib.Query.ProbeQuery.oracleOf tR)
      (fun op ↦ match op with
        | .probe k =>
            let r := T.queryMax (qr - k) qr b
            r.2 + (T.decide2 ql qr hqlr hqr a b (max Δ r.1)).2)
      (c := B) (lo := 0) (hi := m) (fun k _ hkm ↦ by
        have h1 := (hmax (qr - k) qr (by omega) hqr b).2
        have h2 := hdec_steps (max Δ (T.queryMax (qr - k) qr b).1)
        rw [h60X] at h1; rw [h182X] at h2; dsimp only [B]; omega)
    have hlogm : Nat.log 2 (m - 0) + 1 ≤ Nat.log 2 n + 2 := by
      have := Nat.log_mono_right (b := 2) (show m - 0 ≤ n by omega); omega
    have hfinalL := (hmax ql (ql + min kL (m - 1)) (by omega) (by omega) a).2
    have hfinalR := (hmax (qr - min kR (m - 1)) qr (by omega) hqr b).2
    rw [h60X] at hfinalL hfinalR
    have hmulL : B * (Nat.log 2 (m - 0) + 1) ≤ B * (Nat.log 2 n + 2) := Nat.mul_le_mul_left B hlogm
    have hmulR : B * (Nat.log 2 (m - 0) + 1) ≤ B * (Nat.log 2 n + 2) := Nat.mul_le_mul_left B hlogm
    set Y := (Nat.log 2 n + 2) ^ 2 * (Nat.log 2 (2 * n + 4) + 2)
    have hXY : X ≤ Y := by
      have h1 : 1 ≤ Nat.log 2 n + 2 := by omega
      have h2 := Nat.mul_le_mul_right X h1
      have hYeq : (Nat.log 2 n + 2) * X = Y := by dsimp only [X, Y]; ring
      omega
    have hcalc : B * (Nat.log 2 n + 2) = 242 * Y := by dsimp only [B, X, Y]; ring
    have h700 : 700 * (Nat.log 2 n + 2) ^ 2 * (Nat.log 2 (2 * n + 4) + 2) = 700 * Y := by
      dsimp only [Y]; ring
    have hcL' : _ ≤ 242 * Y := (hcL.trans hmulL).trans hcalc.le
    have hcR' : _ ≤ 242 * Y := (hcR.trans hmulR).trans hcalc.le
    rw [h700]
    refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hcL' hcR')
      hfinalL) hfinalR) 2).trans ?_
    omega

/-- **Theorem `thm:oracle-2`** (Section 4.1, line 713): Given a planar curve `P` of length `n`,
there exists a data structure (`FvdTree`) of size `O(n log n)` answering exact `k = 2` discrete
Fréchet distance queries `d_dF(P[ql, qr], (a, b))` in `O(log² n)` worst-case time for BOTH full
`P` and any query subcurve `P[ql, qr]`. -/
theorem thm_oracle_2 {n : ℕ} (hn : 1 ≤ n) (P : Curve Point2 n) :
    ∃ T : FvdTree P,
      T.space ≤ 310 * (Nat.log 2 n + 2) * n ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b : Point2),
        (T.queryFrechet2 ql qr hqr a b).1 =
          discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b] (by omega) (by omega) ∧
        (T.queryFrechet2 ql qr hqr a b).2 ≤
          200 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2)) := by
  obtain ⟨T, hsp, _, _, _, h2⟩ := exists_fvdTree hn P
  refine ⟨T, hsp, fun ql qr hqlr hqr a b ↦ ?_⟩
  obtain ⟨heq, hsteps⟩ := h2 ql qr hqlr hqr a b
  rw [discreteFrechet_two_eq_min_split P hqlr hqr a b]
  exact ⟨heq, hsteps⟩

/-! ### Section 4: `k = 3` Counterexamples, Repaired Feasibility, and Oracle (Section 4.2) -/

private lemma dist_mkPt2_x (x₁ x₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, 0] : Point2) (WithLp.toLp 2 ![x₂, 0]) = |x₁ - x₂| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- **Source Discrepancy Counterexample for Claim `cl:feasible-3` (line 749, Case (iii))**:
On the 4-vertex planar curve `P = ((0,0), (3/2,0), (2,0), (7/2,0))`, query curve
`Q = ((0,0), (-1,0), (7/2,0))`, and radius `d = 2 ≥ Δ = 0`:
* `P_⊢(2) = P[0..2]` (so `prefixLen = 3`, 1-indexed `i = 3`) and
* `P_⊣(2) = P[1..3]` (so `suffixStart = 1`, 1-indexed `j = 2 < 4 = i + 1`, Case (iii)),
* `d = 2` IS feasible (`d_dF(P, Q) ≤ 2`, via walk `(p_0, a), (p_0, b), (p_1, c), (p_2, c),`
  `(p_3, c)`),
* YET the paper's literal Case (iii) condition `d_min(P[j, i], b) ≤ d` (0-indexed `P[1..2]`)
  FAILS: `d_min(P[1..2], b) = 5/2 > 2`! -/
theorem counterexample_claim_feasible_3_literal :
    let P : Curve Point2 4 :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![3 / 2, 0],
        WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![7 / 2, 0]]
    let Q : Curve Point2 3 :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![7 / 2, 0]]
    let d : ℝ := 2
    max (dist (P 0) (Q 0)) (dist (P 3) (Q 2)) ≤ d ∧
    prefixLen P (Q 0) d = 3 ∧
    suffixStart P (Q 2) d = 1 ∧
    discreteFrechet P Q (by omega) (by omega) ≤ d ∧
    d < dMin (subcurve P 1 2 (by omega) (by omega)) (by omega) (Q 1) := by
  dsimp only
  set P : Curve Point2 4 :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![3 / 2, 0],
      WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![7 / 2, 0]]
  set Q : Curve Point2 3 :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![7 / 2, 0]]
  have hd0a : dist (P 0) (Q 0) = 0 := by simp [P, Q]
  have hd1a : dist (P 1) (Q 0) = 3 / 2 := by simp [P, Q, dist_mkPt2_x]; norm_num
  have hd2a : dist (P 2) (Q 0) = 2 := by simp [P, Q, dist_mkPt2_x]
  have hd3a : dist (P 3) (Q 0) = 7 / 2 := by simp [P, Q, dist_mkPt2_x]; norm_num
  have hd0c : dist (P 0) (Q 2) = 7 / 2 := by simp [P, Q, dist_mkPt2_x]; norm_num
  have hd1c : dist (P 1) (Q 2) = 2 := by simp [P, Q, dist_mkPt2_x]; norm_num
  have hd2c : dist (P 2) (Q 2) = 3 / 2 := by simp [P, Q, dist_mkPt2_x]; norm_num
  have hd3c : dist (P 3) (Q 2) = 0 := by simp [P, Q]
  have hd0b : dist (P 0) (Q 1) = 1 := by simp [P, Q, dist_mkPt2_x]
  have hd1b : dist (P 1) (Q 1) = 5 / 2 := by simp [P, Q, dist_mkPt2_x]; norm_num
  have hd2b : dist (P 2) (Q 1) = 3 := by simp [P, Q, dist_mkPt2_x]; norm_num
  refine ⟨by rw [hd0a, hd3c]; norm_num, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · by_contra hgt; push Not at hgt
      have h3 := dist_le_of_lt_prefixLen P (Q 0) 2 (t := 3) (by omega)
      linarith [hd3a]
    · rw [le_prefixLen_iff P (Q 0) 2 (by omega)]
      intro t ht
      fin_cases t
      · change dist (P 0) (Q 0) ≤ 2; linarith [hd0a]
      · change dist (P 1) (Q 0) ≤ 2; linarith [hd1a]
      · change dist (P 2) (Q 0) ≤ 2; linarith [hd2a]
      · dsimp at ht; omega
  · apply le_antisymm
    · rw [suffixStart_le_iff P (Q 2) 2 (by omega)]
      intro t ht
      fin_cases t
      · dsimp at ht; omega
      · change dist (P 1) (Q 2) ≤ 2; linarith [hd1c]
      · change dist (P 2) (Q 2) ≤ 2; linarith [hd2c]
      · change dist (P 3) (Q 2) ≤ 2; linarith [hd3c]
    · by_contra hlt; push Not at hlt
      have h0 := dist_le_of_suffixStart_le P (Q 2) 2 (t := 0) (by omega)
      linarith [hd0c]
  · rw [discreteFrechet_succ_le_iff P Q (by omega) (by omega) 2]
    refine ⟨0, by omega, ?_, Or.inr ⟨by omega, fun t ht ↦ ?_⟩⟩
    · rw [discreteFrechet_succ_le_iff _ _ (by omega) Nat.zero_lt_one 2]
      refine ⟨0, by omega, ?_, Or.inl fun t _ ↦ ?_⟩
      · rw [discreteFrechet_one_le_iff]; intro t
        have ht0 : t.val = 0 := by omega
        simpa [takeCurve_apply, ht0] using (show dist (P 0) (Q 0) ≤ 2 by linarith [hd0a])
      · have ht0 : t.val = 0 := by omega
        simpa [takeCurve_apply, ht0] using (show dist (P 0) (Q 1) ≤ 2 by linarith [hd0b])
    · fin_cases t
      · dsimp at ht; omega
      · change dist (P 1) (Q 2) ≤ 2; linarith [hd1c]
      · change dist (P 2) (Q 2) ≤ 2; linarith [hd2c]
      · change dist (P 3) (Q 2) ≤ 2; linarith [hd3c]
  · obtain ⟨t, ht⟩ := exists_dist_eq_dMin (subcurve P 1 2 (by omega) (by omega)) (by omega) (Q 1)
    rw [← ht]
    fin_cases t
    · change (2 : ℝ) < dist (P 1) (Q 1); linarith [hd1b]
    · change (2 : ℝ) < dist (P 2) (Q 1); linarith [hd2b]

/-- **Source Discrepancy Counterexample for Section 4.2 Optimization (lines 780–786)**:
On the same 4-vertex curve, the true distance is `d* = 2`, whereas evaluating the literal Case (iii)
formula `d_min(P[j, i], b)` at `d = 2` yields `5/2 > 2`, strictly missing `d*`. -/
theorem counterexample_oracle_3_unrepaired :
    let P : Curve Point2 4 :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![3 / 2, 0],
        WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![7 / 2, 0]]
    let Q : Curve Point2 3 :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![7 / 2, 0]]
    discreteFrechet P Q (by omega) (by omega) ≤ 2 ∧
    (5 / 2 : ℝ) ≤ dMin (subcurve P 1 2 (by omega) (by omega)) (by omega) (Q 1) := by
  dsimp only
  obtain ⟨_, _, _, hle, _⟩ := counterexample_claim_feasible_3_literal
  refine ⟨hle, ?_⟩
  set P : Curve Point2 4 :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![3 / 2, 0],
      WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![7 / 2, 0]]
  set Q : Curve Point2 3 :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![7 / 2, 0]]
  obtain ⟨t, ht⟩ := exists_dist_eq_dMin (subcurve P 1 2 (by omega) (by omega)) (by omega) (Q 1)
  rw [← ht]
  fin_cases t
  · change (5 / 2 : ℝ) ≤ dist (WithLp.toLp 2 ![3 / 2, 0] : Point2) (WithLp.toLp 2 ![-1, 0])
    rw [dist_mkPt2_x]; norm_num
  · change (5 / 2 : ℝ) ≤ dist (WithLp.toLp 2 ![2, 0] : Point2) (WithLp.toLp 2 ![-1, 0])
    rw [dist_mkPt2_x]; norm_num

/-- **Sharp Repaired Claim `cl:feasible-3`** (Section 4.2, line 745): For any curve `P` in any
pseudometric space, `Q = (a, b, c)`, and `d ≥ Δ = max(‖p_0 - a‖, ‖p_{n-1} - c‖)`, let
`i = prefixLen P a d` and `j = suffixStart P c d`. Then `d_dF(P, Q) ≤ d` iff:
* when `i < j` (paper's Case (i) `j_1 > i_1 + 1`): every vertex in `P[i .. j - 1]` lies within `d`
  of `b`;
* when `j ≤ i` (paper's Cases (ii) and (iii) unified and repaired): there exists a vertex in
  `P[j - 1 .. min (n - 1) i]` within `d` of `b` (including the boundary vertices `p_{j-1}` when
  `j > 0` and `p_i` when `i < n`). -/
theorem claim_feasible_3_repaired {X : Type*} [PseudoMetricSpace X] {n : ℕ} (hn : 1 ≤ n)
    (P : Curve X n) (a b c : X) (d : ℝ)
    (hΔ : max (dist (P ⟨0, by omega⟩) a) (dist (P ⟨n - 1, by omega⟩) c) ≤ d) :
    discreteFrechet P ![a, b, c] (by omega) (by omega) ≤ d ↔
      let i := prefixLen P a d
      let j := suffixStart P c d
      if i < j then
        ∀ t : Fin n, i ≤ t.val → t.val < j → dist (P t) b ≤ d
      else
        ∃ t : Fin n, j - 1 ≤ t.val ∧ t.val ≤ min (n - 1) i ∧ dist (P t) b ≤ d := by
  have hpref_pos : 0 < prefixLen P a d :=
    prefixLen_pos P (by omega) a (le_trans (le_max_left _ _) hΔ)
  have hpref_le : prefixLen P a d ≤ n := prefixLen_le P a d
  have hsuff_lt : suffixStart P c d < n :=
    suffixStart_lt P (by omega) c (le_trans (le_max_right _ _) hΔ)
  set i := prefixLen P a d
  set j := suffixStart P c d
  rw [discreteFrechet_succ_le_iff P ![a, b, c] (by omega) (by omega) d]
  constructor
  · rintro ⟨s₂, hs₂, hdp2, hcase2⟩
    rw [discreteFrechet_succ_le_iff _ _ (by omega) Nat.zero_lt_one d] at hdp2
    obtain ⟨s₁, hs₁, hdp1, hcase1⟩ := hdp2
    rw [discreteFrechet_one_le_iff] at hdp1
    have hs₁_lt_i : s₁ < i := by
      have : s₁ + 1 ≤ i := (le_prefixLen_iff P a d (by omega)).mpr fun t ht ↦ by
        simpa [takeCurve_apply] using hdp1 ⟨t.val, by omega⟩
      omega
    have hj_le_s₂1 : j ≤ s₂ + 1 := by
      rcases hcase2 with h2 | ⟨_, h2⟩
      · have : j ≤ s₂ := (suffixStart_le_iff P c d (by omega)).mpr fun t ht ↦ h2 t ht
        omega
      · exact (suffixStart_le_iff P c d (by omega)).mpr fun t ht ↦ h2 t ht
    dsimp only
    split_ifs with hij
    · intro t ht1 ht2
      rcases hcase1 with h1 | ⟨_, h1⟩
      · simpa [takeCurve_apply] using h1 ⟨t.val, by omega⟩ (by dsimp; omega)
      · simpa [takeCurve_apply] using h1 ⟨t.val, by omega⟩ (by dsimp; omega)
    · by_cases hs₂_le : s₂ ≤ i
      · refine ⟨⟨s₂, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
        rcases hcase1 with h1 | ⟨hlt1, h1⟩
        · simpa [takeCurve_apply] using h1 ⟨s₂, by omega⟩ (by dsimp; omega)
        · simpa [takeCurve_apply] using h1 ⟨s₂, by omega⟩ (by dsimp; omega)
      · refine ⟨⟨i, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
        rcases hcase1 with h1 | ⟨_, h1⟩
        · simpa [takeCurve_apply] using h1 ⟨i, by omega⟩ (by dsimp; omega)
        · simpa [takeCurve_apply] using h1 ⟨i, by omega⟩ (by dsimp; omega)
  · intro hcond
    dsimp only at hcond
    split_ifs at hcond with hij
    · refine ⟨j - 1, by omega, ?_, Or.inr ⟨by omega, fun t ht ↦ ?_⟩⟩
      · rw [discreteFrechet_succ_le_iff _ _ (by omega) Nat.zero_lt_one d]
        refine ⟨i - 1, by omega, ?_, Or.inr ⟨by omega, fun t ht ↦ ?_⟩⟩
        · rw [discreteFrechet_one_le_iff]; intro t
          have htl := t.isLt
          simpa [takeCurve_apply] using
            dist_le_of_lt_prefixLen P a d (t := ⟨t.val, by omega⟩) (by dsimp; omega)
        · simpa [takeCurve_apply] using hcond ⟨t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      · exact dist_le_of_suffixStart_le P c d (t := t) (by omega)
    · obtain ⟨t, ht1, ht2, htb⟩ := hcond
      refine ⟨t.val, by omega, ?_, ?_⟩
      · rw [discreteFrechet_succ_le_iff _ _ (by omega) Nat.zero_lt_one d]
        by_cases ht0 : t.val = 0
        · refine ⟨0, by omega, ?_, Or.inl fun u _ ↦ ?_⟩
          · rw [discreteFrechet_one_le_iff]; intro u
            have hul := u.isLt
            simpa [takeCurve_apply] using
              dist_le_of_lt_prefixLen P a d (t := ⟨u.val, by omega⟩) (by dsimp; omega)
          · have hul := u.isLt
            have hu : (⟨u.val, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
            simpa [takeCurve_apply, hu] using htb
        · refine ⟨t.val - 1, by omega, ?_, Or.inr ⟨by omega, fun u hu ↦ ?_⟩⟩
          · rw [discreteFrechet_one_le_iff]; intro u
            have hul := u.isLt
            simpa [takeCurve_apply] using
              dist_le_of_lt_prefixLen P a d (t := ⟨u.val, by omega⟩) (by dsimp; omega)
          · have hul := u.isLt
            have hu' : (⟨u.val, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
            simpa [takeCurve_apply, hu'] using htb
      · by_cases htlast : t.val = n - 1
        · left; intro u hu
          exact dist_le_of_suffixStart_le P c d (t := u) (by omega)
        · right; refine ⟨by omega, fun u hu ↦ ?_⟩
          exact dist_le_of_suffixStart_le P c d (t := u) (by omega)

/-- Combined `k = 3` data structure (`\Tfvd` + `\Tvd`). -/
structure CurveOracle3 {n : ℕ} (P : Curve Point2 n) where
  /-- Farthest-neighbor Voronoi segment tree over `P`. -/
  fvd : FvdTree P
  /-- Nearest-neighbor Voronoi segment tree over `P`. -/
  vd : VdTree P

/-- Total DAG node count of `CurveOracle3`. -/
def CurveOracle3.space {n : ℕ} {P : Curve Point2 n} (O : CurveOracle3 P) : ℕ :=
  O.fvd.space + O.vd.space

/-- Semantic space equation for `CurveOracle3`. -/
theorem CurveOracle3.space_eq {n : ℕ} {P : Curve Point2 n} (O : CurveOracle3 P) :
    O.space = O.fvd.space + O.vd.space := by
  dsimp only [CurveOracle3.space]

/-- Repaired `O(log² n)` subcurve feasibility test for `k = 3` (Observation `obs:feasible-3`). -/
noncomputable def CurveOracle3.decide3 {n : ℕ} {P : Curve Point2 n} (O : CurveOracle3 P)
    (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c : Point2) (d : ℝ) : Bool × ℕ :=
  if max (dist (P ⟨ql, by omega⟩) a) (dist (P ⟨qr, hqr⟩) c) ≤ d then
    let r1 := O.fvd.queryPrefixLen ql qr a d
    let r2 := O.fvd.querySuffixStart ql qr c d
    if r1.1 < r2.1 then
      let r3 := O.fvd.queryMax (ql + r1.1) (ql + r2.1 - 1) b
      (decide (r3.1 ≤ d), r1.2 + r2.2 + r3.2 + 2)
    else
      let lo := ql + (r2.1 - 1)
      let hi := ql + min (qr - ql) r1.1
      let r3 := O.vd.queryMin lo hi b
      (decide (r3.1 ≤ d), r1.2 + r2.2 + r3.2 + 2)
  else
    (false, 2)

/-- Helper: evaluate the repaired `b`-distance candidate at an infeasible threshold `r₀ ≥ Δ`. -/
noncomputable def CurveOracle3.evalMiddle3 {n : ℕ} {P : Curve Point2 n} (O : CurveOracle3 P)
    (ql qr : ℕ) (a b c : Point2) (r₀ : ℝ) : ℝ × ℕ :=
  let r1 := O.fvd.queryPrefixLen ql qr a r₀
  let r2 := O.fvd.querySuffixStart ql qr c r₀
  if r1.1 < r2.1 then
    let r3 := O.fvd.queryMax (ql + r1.1) (ql + r2.1 - 1) b
    (max r₀ r3.1, r1.2 + r2.2 + r3.2 + 2)
  else
    let lo := ql + (r2.1 - 1)
    let hi := ql + min (qr - ql) r1.1
    let r3 := O.vd.queryMin lo hi b
    (max r₀ r3.1, r1.2 + r2.2 + r3.2 + 2)

/-- Exact `O(log³ n)` optimization query for `k = 3` (no distinctness assumption needed),
returning `(d_dF(P[ql, qr], (a, b, c)), steps)` via `Cslib.Query.lowerBoundQ`. -/
noncomputable def CurveOracle3.queryFrechet3 {n : ℕ} {P : Curve Point2 n} (O : CurveOracle3 P)
    (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c : Point2) : ℝ × ℕ :=
  let Δ := max (dist (P ⟨ql, by omega⟩) a) (dist (P ⟨qr, hqr⟩) c)
  let m := qr - ql + 1
  let (feasΔ, sΔ) := O.decide3 ql qr hqlr hqr a b c Δ
  if feasΔ then
    (Δ, sΔ)
  else
    let tL (k : ℕ) : Bool :=
      !(O.decide3 ql qr hqlr hqr a b c (max Δ (O.fvd.queryMax ql (ql + k) a).1)).1
    let qL := Cslib.Query.lowerBoundQ 0 m
    let oL : {ι : Type} → Cslib.Query.ProbeQuery ι → ι := Cslib.Query.ProbeQuery.oracleOf tL
    let kL := qL.eval oL
    let tR (k : ℕ) : Bool :=
      !(O.decide3 ql qr hqlr hqr a b c (max Δ (O.fvd.queryMax (qr - k) qr c).1)).1
    let qR := Cslib.Query.lowerBoundQ 0 m
    let oR : {ι : Type} → Cslib.Query.ProbeQuery ι → ι := Cslib.Query.ProbeQuery.oracleOf tR
    let kR := qR.eval oR
    let (dBarL, sBL) :=
      if 0 < kL then
        let r := O.fvd.queryMax ql (ql + min (kL - 1) (m - 1)) a
        (max Δ r.1, r.2)
      else (Δ, 1)
    let (dBarR, sBR) :=
      if 0 < kR then
        let r := O.fvd.queryMax (qr - min (kR - 1) (m - 1)) qr c
        (max Δ r.1, r.2)
      else (Δ, 1)
    let (dMid, sMid) := O.evalMiddle3 ql qr a b c (max dBarL dBarR)
    let (ans1, sL) :=
      if kL < m then
        let r := O.fvd.queryMax ql (ql + kL) a
        (min dMid (max Δ r.1), r.2)
      else (dMid, 1)
    let (ans2, sR) :=
      if kR < m then
        let r := O.fvd.queryMax (qr - kR) qr c
        (min ans1 (max Δ r.1), r.2)
      else (ans1, 1)
    let wL : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ := fun op ↦ match op with
      | .probe k =>
          let r := O.fvd.queryMax ql (ql + k) a
          r.2 + (O.decide3 ql qr hqlr hqr a b c (max Δ r.1)).2
    let wR : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ := fun op ↦ match op with
      | .probe k =>
          let r := O.fvd.queryMax (qr - k) qr c
          r.2 + (O.decide3 ql qr hqlr hqr a b c (max Δ r.1)).2
    (ans2, sΔ + qL.cost oL wL + qR.cost oR wR + sBL + sBR + sMid + sL + sR + 4)

private lemma steps250_bound (n a b c : ℕ)
    (ha : a ≤ 90 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2))
    (hb : b ≤ 90 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2))
    (hc : c ≤ 60 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2)) :
    a + b + c + 2 ≤ 250 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) := by
  have hlog23 : Nat.log 2 (2 * n + 4) ≤ Nat.log 2 (3 * n + 4) := Nat.log_mono_right (by omega)
  have hX : 1 ≤ (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) := Nat.mul_pos (by omega) (by omega)
  have h23 : (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2) ≤
      (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- Semantic specification of `CurveOracle3.decide3` from any valid `(FvdTree, VdTree)` pair. -/
theorem CurveOracle3.decide3_spec {n : ℕ} {P : Curve Point2 n} (Tf : FvdTree P) (Tv : VdTree P)
    (hmax : ∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (q : Point2),
      (Tf.queryMax ql qr q).1 = dMax (subcurve P ql qr hqlr hqr) (by omega) q ∧
      (Tf.queryMax ql qr q).2 ≤ 60 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2))
    (hpref : ∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (q : Point2) (R : ℝ),
      (Tf.queryPrefixLen ql qr q R).1 = prefixLen (subcurve P ql qr hqlr hqr) q R ∧
      (Tf.queryPrefixLen ql qr q R).2 ≤ 90 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2))
    (hsuff : ∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (q : Point2) (R : ℝ),
      (Tf.querySuffixStart ql qr q R).1 = suffixStart (subcurve P ql qr hqlr hqr) q R ∧
      (Tf.querySuffixStart ql qr q R).2 ≤ 90 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2))
    (hmin : ∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (q : Point2),
      (Tv.queryMin ql qr q).1 = dMin (subcurve P ql qr hqlr hqr) (by omega) q ∧
      (Tv.queryMin ql qr q).2 ≤ 60 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2)) :
    let O : CurveOracle3 P := ⟨Tf, Tv⟩
    ∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c : Point2) (d : ℝ),
      ((O.decide3 ql qr hqlr hqr a b c d).1 = true ↔
        discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b, c] (by omega) (by omega) ≤ d) ∧
      (O.decide3 ql qr hqlr hqr a b c d).2 ≤
        250 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) := by
  intro O ql qr hqlr hqr a b c d
  have hlog23 : Nat.log 2 (2 * n + 4) ≤ Nat.log 2 (3 * n + 4) := Nat.log_mono_right (by omega)
  set sub := subcurve P ql qr hqlr hqr
  have hΔ_sub := subcurve_endpoints_eq P hqlr hqr a c
  dsimp only [CurveOracle3.decide3, O]
  by_cases hΔ : max (dist (P ⟨ql, by omega⟩) a) (dist (P ⟨qr, hqr⟩) c) ≤ d
  · simp only [hΔ, ↓reduceIte]
    rw [(hpref ql qr hqlr hqr a d).1, (hsuff ql qr hqlr hqr c d).1]
    set i := prefixLen sub a d
    set j := suffixStart sub c d
    have hΔ' : max (dist (sub ⟨0, by omega⟩) a) (dist (sub ⟨qr - ql, by omega⟩) c) ≤ d :=
      hΔ_sub ▸ hΔ
    have hi_pos : 0 < i := prefixLen_pos sub (by omega) a (le_trans (le_max_left _ _) hΔ')
    have hi_le : i ≤ qr - ql + 1 := prefixLen_le sub a d
    have hj_lt : j < qr - ql + 1 :=
      suffixStart_lt sub (by omega) c (le_trans (le_max_right _ _) hΔ')
    have hrep := claim_feasible_3_repaired (by omega) sub a b c d hΔ'
    dsimp only at hrep
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hqm := hmax (ql + i) (ql + j - 1) (by omega) (by omega) b
      constructor
      · have hij' : prefixLen sub a d < suffixStart sub c d := hij
        simp only [hij', ↓reduceIte] at hrep
        simp only [decide_eq_true_eq, hqm.1, hrep, dMax_le_iff]
        refine ⟨fun hall t ht1 ht2 ↦ ?_, fun hall s ↦ ?_⟩
        · have hs : subcurve P (ql + i) (ql + j - 1) (by omega) (by omega) ⟨t.val - i, by omega⟩ =
              sub t := by simp only [sub, subcurve_apply]; congr 1; exact Fin.ext (by dsimp; omega)
          exact hs ▸ hall ⟨t.val - i, by omega⟩
        · have ht : sub ⟨i + s.val, by omega⟩ =
              subcurve P (ql + i) (ql + j - 1) (by omega) (by omega) s := by
            simp only [sub, subcurve_apply]; congr 1; exact Fin.ext (by dsimp; omega)
          exact ht ▸ hall ⟨i + s.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      · exact steps250_bound n _ _ _ (hpref ql qr hqlr hqr a d).2 (hsuff ql qr hqlr hqr c d).2
          (hqm.2.trans (Nat.mul_le_mul_left _ (by omega)))
    · simp only [hij, ↓reduceIte]
      have hub_le1 : min (qr - ql) i ≤ qr - ql := min_le_left _ _
      have hub_le2 : min (qr - ql) i ≤ i := min_le_right _ _
      have hub_ge : j - 1 ≤ min (qr - ql) i := le_min (by omega) (by omega)
      have hle_min : ql + (j - 1) ≤ ql + min (qr - ql) i := by omega
      have hlt_min : ql + min (qr - ql) i < n := by omega
      have hqm := hmin (ql + (j - 1)) (ql + min (qr - ql) i) hle_min hlt_min b
      constructor
      · have hij' : ¬ prefixLen sub a d < suffixStart sub c d := hij
        simp only [hij', ↓reduceIte] at hrep
        simp only [decide_eq_true_eq, hqm.1, hrep, dMin_le_iff]
        constructor
        · rintro ⟨s, hsle⟩
          have hslt' : (j - 1) + s.val ≤ min (qr - ql) i := by have := s.isLt; omega
          have ht : sub ⟨(j - 1) + s.val, by omega⟩ =
              subcurve P (ql + (j - 1)) (ql + min (qr - ql) i) hle_min hlt_min s := by
            simp only [sub, subcurve_apply]; congr 1; exact Fin.ext (by dsimp; omega)
          exact ⟨⟨(j - 1) + s.val, by omega⟩, by dsimp; omega, by dsimp; omega, ht.symm ▸ hsle⟩
        · rintro ⟨t, ht1, ht2, htle⟩
          have htub : t.val ≤ min (qr - ql) i := by simpa [Nat.add_sub_cancel] using ht2
          have hidx_lt : t.val - (j - 1) < ql + min (qr - ql) i - (ql + (j - 1)) + 1 := by
            rw [Nat.add_sub_add_left]; exact Nat.lt_succ_of_le (Nat.sub_le_sub_right htub _)
          have hs : subcurve P (ql + (j - 1)) (ql + min (qr - ql) i) hle_min hlt_min
              ⟨t.val - (j - 1), hidx_lt⟩ = sub t := by
            simp only [sub, subcurve_apply]; congr 1
            exact Fin.ext (by dsimp; rw [Nat.add_assoc, Nat.add_sub_of_le ht1])
          exact ⟨⟨t.val - (j - 1), hidx_lt⟩, hs.symm ▸ htle⟩
      · exact steps250_bound n _ _ _ (hpref ql qr hqlr hqr a d).2 (hsuff ql qr hqlr hqr c d).2 hqm.2
  · simp only [hΔ, ↓reduceIte]
    constructor
    · simp only [Bool.false_eq_true, false_iff, not_le]
      have h1 := max_endpoints_le_discreteFrechet sub ![a, b, c] (by omega) (by omega)
      have h2 : max (dist (sub ⟨0, by omega⟩) a) (dist (sub ⟨qr - ql, by omega⟩) c) ≤
          discreteFrechet sub ![a, b, c] (by omega) (by omega) := by
        simpa [Nat.add_sub_cancel] using h1
      rw [← hΔ_sub] at h2
      exact lt_of_lt_of_le (lt_of_not_ge hΔ) h2
    · have hX : 1 ≤ (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) :=
        Nat.mul_pos (by omega) (by omega)
      rw [mul_assoc]; exact (show 2 ≤ 250 * 1 by omega).trans (Nat.mul_le_mul_left 250 hX)

/-- **Observation `obs:feasible-3`** (Section 4.2, line 763) and **Theorem `thm:oracle-3`**
(Section 4.2, lines 784 & 814): Given a planar curve `P` of length `n`, there exists a data
structure (`CurveOracle3`) of size `O(n log n)` supporting:
* `O(log² n)` exact subcurve `k = 3` feasibility testing (`decide3`), and
* `O(log³ n)` exact subcurve `k = 3` discrete Fréchet distance queries (`queryFrechet3`),
without any distinctness assumption on inter-point distances. -/
theorem thm_oracle_3 {n : ℕ} (hn : 1 ≤ n) (P : Curve Point2 n) :
    ∃ O : CurveOracle3 P,
      O.space ≤ 775 * (Nat.log 2 n + 2) * n ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c : Point2) (d : ℝ),
        ((O.decide3 ql qr hqlr hqr a b c d).1 = true ↔
          discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b, c] (by omega) (by omega) ≤ d) ∧
        (O.decide3 ql qr hqlr hqr a b c d).2 ≤
          250 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2)) ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c : Point2),
        (O.queryFrechet3 ql qr hqlr hqr a b c).1 =
          discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b, c] (by omega) (by omega) ∧
        (O.queryFrechet3 ql qr hqlr hqr a b c).2 ≤
          1000 * (Nat.log 2 n + 2) ^ 2 * (Nat.log 2 (3 * n + 4) + 2)) := by
  obtain ⟨Tf, hspf, hmax, hpref, hsuff, _⟩ := exists_fvdTree hn P
  obtain ⟨Tv, hspv, hmin⟩ := exists_vdTree hn P
  let O : CurveOracle3 P := ⟨Tf, Tv⟩
  have hlog23 : Nat.log 2 (2 * n + 4) ≤ Nat.log 2 (3 * n + 4) := Nat.log_mono_right (by omega)
  have hdecide_spec : ∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c : Point2) (d : ℝ),
      ((O.decide3 ql qr hqlr hqr a b c d).1 = true ↔
        discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b, c] (by omega) (by omega) ≤ d) ∧
      (O.decide3 ql qr hqlr hqr a b c d).2 ≤
        250 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) :=
    CurveOracle3.decide3_spec Tf Tv hmax hpref hsuff hmin
  refine ⟨O, by dsimp only [CurveOracle3.space, O]; nlinarith, hdecide_spec, ?_⟩
  intro ql qr hqlr hqr a b c
  let sub := subcurve P ql qr hqlr hqr
  let dStar := discreteFrechet sub ![a, b, c] (by omega) (by omega)
  let Δ := max (dist (P ⟨ql, by omega⟩) a) (dist (P ⟨qr, hqr⟩) c)
  have hΔ_sub : Δ = max (dist (sub ⟨0, by omega⟩) a) (dist (sub ⟨qr - ql, by omega⟩) c) :=
    subcurve_endpoints_eq P hqlr hqr a c
  have hΔ_le : Δ ≤ dStar := by
    have h1 := max_endpoints_le_discreteFrechet sub ![a, b, c] (by omega) (by omega)
    simpa [hΔ_sub] using h1
  let m := qr - ql + 1
  dsimp only [CurveOracle3.queryFrechet3]
  have hΔ_dec := hdecide_spec ql qr hqlr hqr a b c Δ
  rcases hfeq : O.decide3 ql qr hqlr hqr a b c Δ with ⟨feasΔ, sΔ⟩
  simp only [hfeq] at hΔ_dec ⊢
  cases feasΔ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hΔ_lt : Δ < dStar := by
      by_contra hle; push Not at hle; exact Bool.false_ne_true (hΔ_dec.1.mpr hle)
    let fL (k : ℕ) : ℝ := max Δ (Tf.queryMax ql (ql + k) a).1
    let fR (k : ℕ) : ℝ := max Δ (Tf.queryMax (qr - k) qr c).1
    have hfL_mono : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ < m → fL k₁ ≤ fL k₂ := by
      intro k₁ k₂ h12 h2m
      dsimp only [fL]
      rw [(hmax ql (ql + k₁) (by omega) (by omega) a).1,
          (hmax ql (ql + k₂) (by omega) (by omega) a).1]
      refine max_le_max_left Δ ?_
      rw [dMax_le_iff]; intro t
      let t' : Fin (ql + k₂ - ql + 1) := ⟨t.val, by omega⟩
      have ht : subcurve P ql (ql + k₂) (by omega) (by omega) t' =
          subcurve P ql (ql + k₁) (by omega) (by omega) t := by simp [subcurve_apply, t']
      rw [← ht]
      exact le_dMax _ (by omega) a t'
    have hfR_mono : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ < m → fR k₁ ≤ fR k₂ := by
      intro k₁ k₂ h12 h2m
      dsimp only [fR]
      rw [(hmax (qr - k₁) qr (by omega) hqr c).1, (hmax (qr - k₂) qr (by omega) hqr c).1]
      refine max_le_max_left Δ ?_
      rw [dMax_le_iff]; intro t
      let t' : Fin (qr - (qr - k₂) + 1) := ⟨(k₂ - k₁) + t.val, by omega⟩
      have ht : subcurve P (qr - k₂) qr (by omega) hqr t' =
          subcurve P (qr - k₁) qr (by omega) hqr t := by
        simp only [subcurve_apply, t']; congr 1
        exact Fin.ext (show qr - k₂ + (k₂ - k₁ + t.val) = qr - k₁ + t.val by omega)
      rw [← ht]
      exact le_dMax _ (by omega) c t'
    let tL (k : ℕ) : Bool := !(O.decide3 ql qr hqlr hqr a b c (fL k)).1
    let tR (k : ℕ) : Bool := !(O.decide3 ql qr hqlr hqr a b c (fR k)).1
    have htL_mono : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ < m → tL k₂ = true → tL k₁ = true := by
      intro k₁ k₂ _ h12 h2m ht2
      simp only [tL, Bool.not_eq_true'] at ht2 ⊢
      exact Bool.eq_false_iff.mpr fun h1 ↦
        absurd ((hdecide_spec ql qr hqlr hqr a b c _).1.mpr
          (((hdecide_spec ql qr hqlr hqr a b c _).1.mp h1).trans (hfL_mono k₁ k₂ h12 h2m)))
          (by simp [ht2])
    have htR_mono : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ < m → tR k₂ = true → tR k₁ = true := by
      intro k₁ k₂ _ h12 h2m ht2
      simp only [tR, Bool.not_eq_true'] at ht2 ⊢
      exact Bool.eq_false_iff.mpr fun h1 ↦
        absurd ((hdecide_spec ql qr hqlr hqr a b c _).1.mpr
          (((hdecide_spec ql qr hqlr hqr a b c _).1.mp h1).trans (hfR_mono k₁ k₂ h12 h2m)))
          (by simp [ht2])
    have hspecL := Cslib.Algorithms.Lean.lowerBound_spec tL htL_mono
    have hspecR := Cslib.Algorithms.Lean.lowerBound_spec tR htR_mono
    have hkL_eq0 : (Cslib.Query.lowerBoundQ 0 m).eval (Cslib.Query.ProbeQuery.oracleOf tL) =
        Cslib.Algorithms.Lean.lowerBound tL 0 m := by
      rw [Cslib.Query.eval_lowerBoundQ]; rfl
    have hkR_eq0 : (Cslib.Query.lowerBoundQ 0 m).eval (Cslib.Query.ProbeQuery.oracleOf tR) =
        Cslib.Algorithms.Lean.lowerBound tR 0 m := by
      rw [Cslib.Query.eval_lowerBoundQ]; rfl
    generalize hkL_gen :
        (Cslib.Query.lowerBoundQ 0 m).eval (Cslib.Query.ProbeQuery.oracleOf tL) = kL at hkL_eq0 ⊢
    generalize hkR_gen :
        (Cslib.Query.lowerBoundQ 0 m).eval (Cslib.Query.ProbeQuery.oracleOf tR) = kR at hkR_eq0 ⊢
    rw [← hkL_eq0] at hspecL; rw [← hkR_eq0] at hspecR
    clear hkL_gen hkR_gen hkL_eq0 hkR_eq0
    have hkL_le : kL ≤ m := by simpa using hspecL.2.1
    have hkR_le : kR ≤ m := by simpa using hspecR.2.1
    have hfL0 : fL 0 = Δ := by
      dsimp only [fL]; rw [(hmax ql (ql + 0) (by omega) (by omega) a).1]
      apply max_eq_left
      rw [dMax_le_iff]; intro t
      have hsub : subcurve P ql (ql + 0) (by omega) (by omega) t = P ⟨ql, by omega⟩ := by
        simp only [subcurve_apply]; congr 1; exact Fin.ext (show ql + t.val = ql by omega)
      rw [hsub]; exact le_max_left _ _
    have hfR0 : fR 0 = Δ := by
      dsimp only [fR]; rw [(hmax (qr - 0) qr (by omega) hqr c).1]
      apply max_eq_left
      rw [dMax_le_iff]; intro t
      have hsub : subcurve P (qr - 0) qr (by omega) hqr t = P ⟨qr, hqr⟩ := by
        simp only [subcurve_apply]; congr 1; exact Fin.ext (show qr - 0 + t.val = qr by omega)
      rw [hsub]; exact le_max_right _ _
    have hkL_pos : 0 < kL := by
      by_contra h0; have hk0 : kL = 0 := by omega
      have hf := hspecL.2.2.2 0 (by omega) (by omega)
      simp only [tL, Bool.not_eq_false', hfL0] at hf
      linarith [(hdecide_spec ql qr hqlr hqr a b c Δ).1.mp hf]
    have hkR_pos : 0 < kR := by
      by_contra h0; have hk0 : kR = 0 := by omega
      have hf := hspecR.2.2.2 0 (by omega) (by omega)
      simp only [tR, Bool.not_eq_false', hfR0] at hf
      linarith [(hdecide_spec ql qr hqlr hqr a b c Δ).1.mp hf]
    set dBarL := fL (kL - 1)
    set dBarR := fR (kR - 1)
    have hdBarL_lt : dBarL < dStar := by
      have ht := hspecL.2.2.1 (kL - 1) (Nat.zero_le _) (by omega)
      simp only [tL, Bool.not_eq_true'] at ht
      by_contra hge; push Not at hge
      have htr := (hdecide_spec ql qr hqlr hqr a b c dBarL).1.mpr hge
      dsimp only [dBarL] at htr; rw [ht] at htr; exact Bool.false_ne_true htr
    have hdBarR_lt : dBarR < dStar := by
      have ht := hspecR.2.2.1 (kR - 1) (Nat.zero_le _) (by omega)
      simp only [tR, Bool.not_eq_true'] at ht
      by_contra hge; push Not at hge
      have htr := (hdecide_spec ql qr hqlr hqr a b c dBarR).1.mpr hge
      dsimp only [dBarR] at htr; rw [ht] at htr; exact Bool.false_ne_true htr
    set r₀ := max dBarL dBarR
    have hr₀_geΔ : Δ ≤ r₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hr₀_lt : r₀ < dStar := max_lt hdBarL_lt hdBarR_lt
    -- `evalMiddle3` ALWAYS returns a feasible value (`≥ dStar`), and equals `dStar` when `dStar <
    -- dL, dR`!
    have hmid_spec : dStar ≤ (O.evalMiddle3 ql qr a b c r₀).1 ∧
        (prefixLen sub a r₀ = prefixLen sub a dStar →
          suffixStart sub c r₀ = suffixStart sub c dStar →
          (O.evalMiddle3 ql qr a b c r₀).1 = dStar) ∧
        (O.evalMiddle3 ql qr a b c r₀).2 ≤
          250 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) := by
      dsimp only [CurveOracle3.evalMiddle3, O]
      rw [(hpref ql qr hqlr hqr a r₀).1, (hsuff ql qr hqlr hqr c r₀).1]
      set i₀ := prefixLen sub a r₀
      set j₀ := suffixStart sub c r₀
      have hr₀_geΔ' : max (dist (sub ⟨0, by omega⟩) a) (dist (sub ⟨qr - ql, by omega⟩) c) ≤ r₀ := by
        rw [← hΔ_sub]; exact hr₀_geΔ
      have hi₀_pos : 0 < i₀ := prefixLen_pos sub (by omega) a (le_trans (le_max_left _ _) hr₀_geΔ')
      have hi₀_le : i₀ ≤ m := prefixLen_le sub a r₀
      have hj₀_lt : j₀ < m :=
        suffixStart_lt sub (by omega) c (le_trans (le_max_right _ _) hr₀_geΔ')
      by_cases hij : i₀ < j₀
      · simp only [hij, ↓reduceIte]
        have hqm := hmax (ql + i₀) (ql + j₀ - 1) (by omega) (by omega) b
        set dm := (Tf.queryMax (ql + i₀) (ql + j₀ - 1) b).1
        have hfeas : dStar ≤ max r₀ dm := by
          rw [claim_feasible_3_repaired (by omega) sub a b c (max r₀ dm)
            (le_trans hr₀_geΔ' (le_max_left _ _))]
          have hi_ge : i₀ ≤ prefixLen sub a (max r₀ dm) := prefixLen_mono sub a (le_max_left _ _)
          have hj_le : suffixStart sub c (max r₀ dm) ≤ j₀ :=
            suffixStart_anti sub c (le_max_left _ _)
          dsimp only
          split_ifs with hij'
          · intro t ht1 ht2
            rw [hqm.1]
            let s : Fin (ql + j₀ - 1 - (ql + i₀) + 1) := ⟨t.val - i₀, by omega⟩
            have hs : subcurve P (ql + i₀) (ql + j₀ - 1) (by omega) (by omega) s = sub t := by
              simp only [sub, subcurve_apply, s]; congr 1
              exact Fin.ext (show ql + i₀ + (t.val - i₀) = ql + t.val by omega)
            rw [← hs]
            exact (le_dMax (subcurve P _ _ (by omega) (by omega)) (by omega) b s).trans
              (le_max_right _ _)
          · let tv := max i₀ (suffixStart sub c (max r₀ dm) - 1)
            have htv1 : i₀ ≤ tv := le_max_left _ _
            have htv2 : suffixStart sub c (max r₀ dm) - 1 ≤ tv := le_max_right _ _
            have htv3 : tv ≤ j₀ - 1 := max_le (by omega) (by omega)
            have htv4 : tv ≤ prefixLen sub a (max r₀ dm) := max_le hi_ge (by omega)
            refine ⟨⟨tv, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
            rw [hqm.1]
            let s : Fin (ql + j₀ - 1 - (ql + i₀) + 1) := ⟨tv - i₀, by omega⟩
            have hs : subcurve P (ql + i₀) (ql + j₀ - 1) (by omega) (by omega) s =
                sub ⟨tv, by omega⟩ := by
              simp only [sub, subcurve_apply, s]; congr 1
              exact Fin.ext (show ql + i₀ + (tv - i₀) = ql + tv by omega)
            rw [← hs]
            exact (le_dMax (subcurve P _ _ (by omega) (by omega)) (by omega) b s).trans
              (le_max_right _ _)
        refine ⟨hfeas, fun hp hs ↦ le_antisymm (max_le hr₀_lt.le ?_) hfeas, ?_⟩
        · have hΔ_le' : max (dist (sub ⟨0, by omega⟩) a)
              (dist (sub ⟨qr - ql + 1 - 1, by omega⟩) c) ≤ dStar := by
            have hidx : (⟨qr - ql + 1 - 1, by omega⟩ : Fin (qr - ql + 1)) = ⟨qr - ql, by omega⟩ :=
              Fin.ext (show qr - ql + 1 - 1 = qr - ql by omega)
            rw [hidx, ← hΔ_sub]; exact hΔ_le
          have hd := (claim_feasible_3_repaired (by omega) sub a b c dStar hΔ_le').mp le_rfl
          dsimp only at hd
          rw [← hp, ← hs] at hd; simp only [hij, ↓reduceIte] at hd
          rw [hqm.1, dMax_le_iff]; intro s
          let t : Fin m := ⟨i₀ + s.val, by omega⟩
          have ht : sub t = subcurve P (ql + i₀) (ql + j₀ - 1) (by omega) (by omega) s := by
            simp only [sub, subcurve_apply, t]; congr 1
            exact Fin.ext (show ql + (i₀ + s.val) = ql + i₀ + s.val by omega)
          rw [← ht]; exact hd t (by dsimp [t]; omega) (by dsimp [t]; omega)
        · have h3 : (Tf.queryMax (ql + i₀) (ql + j₀ - 1) b).2 ≤
              60 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) :=
            hqm.2.trans (Nat.mul_le_mul_left (60 * (Nat.log 2 n + 2)) (by omega))
          exact steps250_bound n _ _ _ (hpref ql qr hqlr hqr a r₀).2
            (hsuff ql qr hqlr hqr c r₀).2 h3
      · simp only [hij, ↓reduceIte]
        have hle_min0 : ql + (j₀ - 1) ≤ ql + min (qr - ql) i₀ := by omega
        have hlt_min0 : ql + min (qr - ql) i₀ < n := by omega
        have hqm := hmin (ql + (j₀ - 1)) (ql + min (qr - ql) i₀) hle_min0 hlt_min0 b
        set dm := (Tv.queryMin (ql + (j₀ - 1)) (ql + min (qr - ql) i₀) b).1
        have hfeas : dStar ≤ max r₀ dm := by
          rw [claim_feasible_3_repaired (by omega) sub a b c (max r₀ dm)
            (le_trans hr₀_geΔ' (le_max_left _ _))]
          have hi_ge : i₀ ≤ prefixLen sub a (max r₀ dm) := prefixLen_mono sub a (le_max_left _ _)
          have hj_le : suffixStart sub c (max r₀ dm) ≤ j₀ :=
            suffixStart_anti sub c (le_max_left _ _)
          dsimp only
          have hnot_lt : ¬ prefixLen sub a (max r₀ dm) < suffixStart sub c (max r₀ dm) := by omega
          simp only [hnot_lt, ↓reduceIte]
          obtain ⟨s, hseq⟩ := exists_dist_eq_dMin
            (subcurve P (ql + (j₀ - 1)) (ql + min (qr - ql) i₀) hle_min0 hlt_min0) (by omega) b
          have hsle : dist (subcurve P (ql + (j₀ - 1)) (ql +
              min (qr - ql) i₀) hle_min0 hlt_min0 s) b ≤ dm := by rw [hqm.1, hseq]
          let t : Fin m := ⟨(j₀ - 1) + s.val, by omega⟩
          have ht : sub t =
              subcurve P (ql + (j₀ - 1)) (ql + min (qr - ql) i₀) hle_min0 hlt_min0 s := by
            simp only [sub, subcurve_apply, t]; congr 1
            exact Fin.ext (show ql + (j₀ - 1 + s.val) = ql + (j₀ - 1) + s.val by omega)
          exact ⟨t, by dsimp [t]; omega, by dsimp [t]; omega,
            (ht.symm ▸ hsle).trans (le_max_right _ _)⟩
        refine ⟨hfeas, fun hp hs ↦ le_antisymm (max_le hr₀_lt.le ?_) hfeas, ?_⟩
        · have hΔ_le' : max (dist (sub ⟨0, by omega⟩) a)
              (dist (sub ⟨qr - ql + 1 - 1, by omega⟩) c) ≤ dStar := by
            have hidx : (⟨qr - ql + 1 - 1, by omega⟩ : Fin (qr - ql + 1)) = ⟨qr - ql, by omega⟩ :=
              Fin.ext (show qr - ql + 1 - 1 = qr - ql by omega)
            rw [hidx, ← hΔ_sub]; exact hΔ_le
          have hd := (claim_feasible_3_repaired (by omega) sub a b c dStar hΔ_le').mp le_rfl
          dsimp only at hd
          rw [← hp, ← hs] at hd; simp only [hij, ↓reduceIte] at hd
          obtain ⟨t, ht1, ht2, htb⟩ := hd
          rw [hqm.1]
          let s : Fin (ql + min (qr - ql) i₀ - (ql + (j₀ - 1)) + 1) := ⟨t.val - (j₀ - 1), by omega⟩
          have hs' : subcurve P (ql + (j₀ - 1)) (ql + min (qr - ql) i₀) hle_min0 hlt_min0 s =
              sub t := by
            simp only [sub, subcurve_apply, s]; congr 1
            exact Fin.ext (show ql + (j₀ - 1) + (t.val - (j₀ - 1)) = ql + t.val by omega)
          exact (dMin_le (subcurve P _ _ hle_min0 hlt_min0) (by omega) b s).trans
            (hs'.symm ▸ htb)
        · exact steps250_bound n _ _ _ (hpref ql qr hqlr hqr a r₀).2
            (hsuff ql qr hqlr hqr c r₀).2 hqm.2
    have hminBL : min (kL - 1) (qr - ql + 1 - 1) = kL - 1 := min_eq_left (by omega)
    have hminBR : min (kR - 1) (qr - ql + 1 - 1) = kR - 1 := min_eq_left (by omega)
    simp only [hkL_pos, hkR_pos, ↓reduceIte, hminBL, hminBR]
    change let (dMid, sMid) := O.evalMiddle3 ql qr a b c r₀
      let (ans1, sL) :=
        if kL < m then (min dMid (fL kL), (Tf.queryMax ql (ql + kL) a).2) else (dMid, 1)
      let (ans2, sR) :=
        if kR < m then (min ans1 (fR kR), (Tf.queryMax (qr - kR) qr c).2) else (ans1, 1)
      ans2 = dStar ∧ _
    rcases hmeq : O.evalMiddle3 ql qr a b c r₀ with ⟨dMid, sMid⟩
    rw [hmeq] at hmid_spec; dsimp only at hmid_spec ⊢
    constructor
    · -- Prove `ans2 = dStar` by checking `dStar ≤ ans2` and `ans2 ≤ dStar` across all 3 cases!
      have hdL_ge : kL < m → dStar ≤ fL kL := fun hlt ↦ by
        have hf := hspecL.2.2.2 kL le_rfl hlt
        simp only [tL, Bool.not_eq_false'] at hf
        exact (hdecide_spec ql qr hqlr hqr a b c _).1.mp hf
      have hdR_ge : kR < m → dStar ≤ fR kR := fun hlt ↦ by
        have hf := hspecR.2.2.2 kR le_rfl hlt
        simp only [tR, Bool.not_eq_false'] at hf
        exact (hdecide_spec ql qr hqlr hqr a b c _).1.mp hf
      have hans1_ge : dStar ≤ (if kL < m then min dMid (fL kL) else dMid) := by
        by_cases hlt : kL < m
        · simp only [hlt, ↓reduceIte]; exact le_min hmid_spec.1 (hdL_ge hlt)
        · simp only [hlt, ↓reduceIte]; exact hmid_spec.1
      have hans2_ge : dStar ≤
          (if kR < m then min (if kL < m then min dMid (fL kL) else dMid) (fR kR)
           else (if kL < m then min dMid (fL kL) else dMid)) := by
        by_cases hlt : kR < m
        · simp only [hlt, ↓reduceIte]; exact le_min hans1_ge (hdR_ge hlt)
        · simp only [hlt, ↓reduceIte]; exact hans1_ge
      have hfst :
          (if kR < m then
            (min (if kL < m then (min dMid (fL kL), (Tf.queryMax ql (ql + kL) a).2)
              else (dMid, 1)).1 (fR kR), (Tf.queryMax (qr - kR) qr c).2)
           else ((if kL < m then (min dMid (fL kL), (Tf.queryMax ql (ql + kL) a).2)
              else (dMid, 1)).1, 1)).1 =
          (if kR < m then min (if kL < m then min dMid (fL kL) else dMid) (fR kR)
           else (if kL < m then min dMid (fL kL) else dMid)) := by
        by_cases hR : kR < m <;> by_cases hL : kL < m <;> simp [hR, hL]
      rw [hfst]
      apply le_antisymm _ hans2_ge
      clear hfst hans1_ge hans2_ge hdL_ge hdR_ge hspecL hspecR htL_mono htR_mono hfL_mono hfR_mono
      -- Either `kL < m ∧ fL kL ≤ dStar`, or `kR < m ∧ fR kR ≤ dStar`, or BOTH `prefixLen r₀ =
      -- prefixLen dStar`
      -- and `suffixStart r₀ = suffixStart dStar` (giving `dMid = dStar`)!
      by_cases hhitL : kL < m ∧ fL kL ≤ dStar
      · have h1 : (if kL < m then min dMid (fL kL) else dMid) ≤ dStar := by
          simp only [hhitL.1, ↓reduceIte]; exact (min_le_right _ _).trans hhitL.2
        by_cases hR : kR < m
        · simp only [hR, ↓reduceIte]; exact (min_le_left _ _).trans h1
        · simp only [hR, ↓reduceIte]; exact h1
      · by_cases hhitR : kR < m ∧ fR kR ≤ dStar
        · simp only [hhitR.1, ↓reduceIte]; exact (min_le_right _ _).trans hhitR.2
        · have hp_eq : prefixLen sub a r₀ = prefixLen sub a dStar := by
            apply le_antisymm (prefixLen_mono sub a hr₀_lt.le)
            have hkL_le_pr : kL ≤ prefixLen sub a r₀ := by
              rw [le_prefixLen_iff sub a r₀ hkL_le]; intro t ht
              have hle1 : dist (sub t) a ≤ (Tf.queryMax ql (ql + (kL - 1)) a).1 := by
                have hqle : ql ≤ ql + (kL - 1) := Nat.le_add_right _ _
                have hqlt : ql + (kL - 1) < n := by omega
                rw [(hmax ql (ql + (kL - 1)) hqle hqlt a).1]
                let t' : Fin (ql + (kL - 1) - ql + 1) := ⟨t.val, by omega⟩
                have hsub : subcurve P ql (ql + (kL - 1)) hqle hqlt t' = sub t := by
                  simp only [sub, subcurve_apply, t']
                rw [← hsub]
                exact le_dMax (subcurve P ql (ql + (kL - 1)) hqle hqlt) (Nat.succ_pos _) a t'
              exact hle1.trans ((le_max_right Δ _).trans (le_max_left _ _))
            have hpr_le_kL : prefixLen sub a dStar ≤ kL := by
              by_contra hgt; push Not at hgt
              have hkL_lt : kL < m := lt_of_lt_of_le hgt (prefixLen_le sub a dStar)
              have hfL_le : fL kL ≤ dStar := by
                have hqle : ql ≤ ql + kL := Nat.le_add_right _ _
                have hqlt : ql + kL < n := by omega
                dsimp only [fL]; rw [(hmax ql (ql + kL) hqle hqlt a).1]
                refine max_le hΔ_le ?_
                rw [dMax_le_iff]; intro t
                have ht_lt : t.val < qr - ql + 1 := by have := t.isLt; omega
                have hle := dist_le_of_lt_prefixLen sub a dStar
                  (t := ⟨t.val, ht_lt⟩) (by have := t.isLt; dsimp; omega)
                have hsub : sub ⟨t.val, ht_lt⟩ = subcurve P ql (ql + kL) hqle hqlt t := by
                  simp only [sub, subcurve_apply]
                rwa [hsub] at hle
              exact hhitL ⟨hkL_lt, hfL_le⟩
            omega
          have hs_eq : suffixStart sub c r₀ = suffixStart sub c dStar := by
            apply le_antisymm _ (suffixStart_anti sub c hr₀_lt.le)
            have hsu_le : suffixStart sub c r₀ ≤ m - kR := by
              rw [suffixStart_le_iff sub c r₀ (by omega)]; intro t ht
              have hle1 : dist (sub t) c ≤ (Tf.queryMax (qr - (kR - 1)) qr c).1 := by
                have hqle : qr - (kR - 1) ≤ qr := Nat.sub_le _ _
                rw [(hmax (qr - (kR - 1)) qr hqle hqr c).1]
                let t' : Fin (qr - (qr - (kR - 1)) + 1) := ⟨t.val - (m - kR), by omega⟩
                have hsub : subcurve P (qr - (kR - 1)) qr hqle hqr t' = sub t := by
                  simp only [sub, subcurve_apply, t']; congr 1
                  exact Fin.ext (show qr - (kR - 1) + (t.val - (m - kR)) = ql + t.val by omega)
                rw [← hsub]
                exact le_dMax (subcurve P (qr - (kR - 1)) qr hqle hqr) (Nat.succ_pos _) c t'
              exact hle1.trans ((le_max_right Δ _).trans (le_max_right _ _))
            have hm_le_su : m - kR ≤ suffixStart sub c dStar := by
              by_contra hlt; push Not at hlt
              have hkR_lt : kR < m := by omega
              have hfR_le : fR kR ≤ dStar := by
                have hqle : qr - kR ≤ qr := Nat.sub_le _ _
                dsimp only [fR]; rw [(hmax (qr - kR) qr hqle hqr c).1]
                refine max_le hΔ_le ?_
                rw [dMax_le_iff]; intro t
                have ht_lt : qr - kR - ql + t.val < qr - ql + 1 := by have := t.isLt; omega
                have hle := dist_le_of_suffixStart_le sub c dStar
                  (t := ⟨qr - kR - ql + t.val, ht_lt⟩) (by dsimp; omega)
                have hsub : sub ⟨qr - kR - ql + t.val, ht_lt⟩ =
                    subcurve P (qr - kR) qr hqle hqr t := by
                  simp only [sub, subcurve_apply]; congr 1
                  exact Fin.ext (show ql + (qr - kR - ql + t.val) = qr - kR + t.val by omega)
                rwa [hsub] at hle
              exact hhitR ⟨hkR_lt, hfR_le⟩
            omega
          have hdMid_eq : dMid = dStar := hmid_spec.2.1 hp_eq hs_eq
          have h1 : (if kL < m then min dMid (fL kL) else dMid) ≤ dStar := by
            by_cases hL : kL < m
            · simp only [hL, ↓reduceIte]; exact (min_le_left _ _).trans hdMid_eq.le
            · simp only [hL, ↓reduceIte]; exact hdMid_eq.le
          by_cases hR : kR < m
          · simp only [hR, ↓reduceIte]; exact (min_le_left _ _).trans h1
          · simp only [hR, ↓reduceIte]; exact h1
    · set X := (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2)
      have hX : 1 ≤ X := Nat.mul_pos (by omega) (by omega)
      have h23 : (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2) ≤ X :=
        Nat.mul_le_mul_left _ (by omega)
      have h60X : 60 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2) ≤ 60 * X := by
        have := Nat.mul_le_mul_left 60 h23; linarith
      have h250X : 250 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) = 250 * X := by
        dsimp only [X]; ring
      set B := 310 * X
      have hcL := Cslib.Query.cost_lowerBoundQ_le (Cslib.Query.ProbeQuery.oracleOf tL)
        (fun op ↦ match op with
          | .probe k =>
              let r := Tf.queryMax ql (ql + k) a
              r.2 + (O.decide3 ql qr hqlr hqr a b c (max Δ r.1)).2)
        (c := B) (lo := 0) (hi := m) (fun k _ hkm ↦ by
          have h1 := (hmax ql (ql + k) (by omega) (by omega) a).2
          have h2 := (hdecide_spec ql qr hqlr hqr a b c (max Δ (Tf.queryMax ql (ql + k) a).1)).2
          rw [h250X] at h2; dsimp only [B]; omega)
      have hcR := Cslib.Query.cost_lowerBoundQ_le (Cslib.Query.ProbeQuery.oracleOf tR)
        (fun op ↦ match op with
          | .probe k =>
              let r := Tf.queryMax (qr - k) qr c
              r.2 + (O.decide3 ql qr hqlr hqr a b c (max Δ r.1)).2)
        (c := B) (lo := 0) (hi := m) (fun k _ hkm ↦ by
          have h1 := (hmax (qr - k) qr (by omega) hqr c).2
          have h2 := (hdecide_spec ql qr hqlr hqr a b c (max Δ (Tf.queryMax (qr - k) qr c).1)).2
          rw [h250X] at h2; dsimp only [B]; omega)
      have hlogm : Nat.log 2 (m - 0) + 1 ≤ Nat.log 2 n + 2 := by
        have := Nat.log_mono_right (b := 2) (show m - 0 ≤ n by omega); omega
      have hmulL : B * (Nat.log 2 (m - 0) + 1) ≤ B * (Nat.log 2 n + 2) :=
        Nat.mul_le_mul_left B hlogm
      have hmulR : B * (Nat.log 2 (m - 0) + 1) ≤ B * (Nat.log 2 n + 2) :=
        Nat.mul_le_mul_left B hlogm
      set Y := (Nat.log 2 n + 2) ^ 2 * (Nat.log 2 (3 * n + 4) + 2)
      have hXY : 2 * X ≤ Y := by
        have h1 : 2 ≤ Nat.log 2 n + 2 := by omega
        have h2 := Nat.mul_le_mul_right X h1
        have hYeq : (Nat.log 2 n + 2) * X = Y := by dsimp only [X, Y]; ring
        omega
      have hcalc : B * (Nat.log 2 n + 2) = 310 * Y := by dsimp only [B, X, Y]; ring
      have hcL' : _ ≤ 310 * Y := (hcL.trans hmulL).trans hcalc.le
      have hcR' : _ ≤ 310 * Y := (hcR.trans hmulR).trans hcalc.le
      have hsBL : (Tf.queryMax ql (ql + (kL - 1)) a).2 ≤ 60 * X :=
        ((hmax ql (ql + (kL - 1)) (by omega) (by omega) a).2).trans h60X
      have hsBR : (Tf.queryMax (qr - (kR - 1)) qr c).2 ≤ 60 * X :=
        ((hmax (qr - (kR - 1)) qr (by omega) hqr c).2).trans h60X
      have hsL : (if kL < m then (min dMid (fL kL), (Tf.queryMax ql (ql + kL) a).2)
          else (dMid, 1)).2 ≤ 60 * X := by
        by_cases hlt : kL < m
        · simp only [hlt, ↓reduceIte]
          exact ((hmax ql (ql + kL) (by omega) (by omega) a).2).trans h60X
        · simp only [hlt, ↓reduceIte]; omega
      have hsR : (if kR < m then
            (min (if kL < m then (min dMid (fL kL), (Tf.queryMax ql (ql + kL) a).2)
              else (dMid, 1)).1 (fR kR), (Tf.queryMax (qr - kR) qr c).2)
          else ((if kL < m then (min dMid (fL kL), (Tf.queryMax ql (ql + kL) a).2)
              else (dMid, 1)).1, 1)).2 ≤ 60 * X := by
        by_cases hlt : kR < m
        · simp only [hlt, ↓reduceIte]
          exact ((hmax (qr - kR) qr (by omega) hqr c).2).trans h60X
        · simp only [hlt, ↓reduceIte]; omega
      have hsΔ_le : sΔ ≤ 250 * X := by rw [← h250X]; exact hΔ_dec.2
      have hsMid_le : sMid ≤ 250 * X := by rw [← h250X]; exact hmid_spec.2.2
      have h1000 : 1000 * (Nat.log 2 n + 2) ^ 2 * (Nat.log 2 (3 * n + 4) + 2) = 1000 * Y := by
        dsimp only [Y]; ring
      rw [h1000]
      refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsΔ_le hcL') hcR')
          hsBL) hsBR) hsMid_le) hsL) hsR) 4).trans ?_
      omega
  · -- `feasΔ = true`: `dStar = Δ` immediately!
    simp only [↓reduceIte]
    refine ⟨le_antisymm hΔ_le (hΔ_dec.1.mp rfl), ?_⟩
    set X := (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2)
    set Y := (Nat.log 2 n + 2) ^ 2 * (Nat.log 2 (3 * n + 4) + 2)
    have hXY : X ≤ Y := by
      have h1 : 1 ≤ Nat.log 2 n + 2 := by omega
      have h2 := Nat.mul_le_mul_right X h1
      have hYeq : (Nat.log 2 n + 2) * X = Y := by dsimp only [X, Y]; ring
      omega
    have h250 : 250 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) = 250 * X := by
      dsimp only [X]; ring
    have h1000 : 1000 * (Nat.log 2 n + 2) ^ 2 * (Nat.log 2 (3 * n + 4) + 2) = 1000 * Y := by
      dsimp only [Y]; ring
    have hsΔ_le := hΔ_dec.2
    rw [h250] at hsΔ_le; rw [h1000]; omega

end Papers.arxiv_2404_04065
