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


public import Papers.arxiv_2404_04065.Defs
public import Papers.arxiv_2404_04065.WalkLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Curve Concatenation Recurrences and Tree Dynamic Programming (Section 2.2)

Formalizes the concatenation identities and dynamic programming reduction of Section 2.2 of
Aronov–Farhana–Katz–Ramesh (arXiv:2404.04065) unconditionally under standard Lean axioms:

* `discreteFrechet_append_le_iff`: two-piece concatenation characterization of `d_dF(L1 ++ L2, Q)`.
* `tree_base_case_eq`: Equation (1) (line 414) for `k = 1`.
* `tree_split_eq`: Equation (2) (line 429) for `k ≥ 2`.
* `counterexample_tree_dp_typo`: discrepancy counterexample for the literal DP index set
  `ℓ' ∈ {ℓ, ℓ + 1} ∧ ℓ < ℓ' ≤ k` in line 454 (`arXiv:2404.04065`).
* `treeDP` & `treeDP_eq_discreteFrechet`: repaired bottom-up DP exact for all `m ≥ 1, k ≥ 1`.
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 1: Curve Concatenation, Equations (1)–(2), L454 Counterexample, and `treeDP` -/

/-- Convert a list of points `L : List X` into a `Curve X L.length`. -/
@[expose] def listCurve {X : Type*} (L : List X) : Curve X L.length :=
  fun i ↦ L[i]

/-- Indexing evaluation of `listCurve`. -/
theorem listCurve_apply {X : Type*} (L : List X) (i : Fin L.length) :
    listCurve L i = L[i] := rfl

lemma discreteFrechet_eq_of_eq {X : Type*} [PseudoMetricSpace X]
    {n1 n2 m : ℕ} (hn1 : 0 < n1) (hn2 : 0 < n2) (hm : 0 < m)
    (A1 : Curve X n1) (A2 : Curve X n2) (B : Curve X m)
    (hLen : n1 = n2) (hPt : ∀ (i : ℕ) (h1 : i < n1) (h2 : i < n2), A1 ⟨i, h1⟩ = A2 ⟨i, h2⟩) :
    discreteFrechet A1 B hn1 hm = discreteFrechet A2 B hn2 hm := by
  subst hLen
  have hA : A1 = A2 := funext fun i ↦ hPt i.val i.isLt i.isLt
  subst hA; rfl

lemma discreteFrechet_right_eq_of_eq {X : Type*} [PseudoMetricSpace X]
    {n m1 m2 : ℕ} (hn : 0 < n) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (A : Curve X n) (B1 : Curve X m1) (B2 : Curve X m2)
    (hLen : m1 = m2) (hPt : ∀ (i : ℕ) (h1 : i < m1) (h2 : i < m2), B1 ⟨i, h1⟩ = B2 ⟨i, h2⟩) :
    discreteFrechet A B1 hn hm1 = discreteFrechet A B2 hn hm2 := by
  rw [discreteFrechet_comm A B1, discreteFrechet_comm A B2]
  exact discreteFrechet_eq_of_eq hm1 hm2 hn B1 B2 A hLen hPt

lemma flatten_length_pos {X : Type*} (Ps : List (List X))
    (hPs : Ps ≠ []) (hne : ∀ L ∈ Ps, 0 < L.length) : 0 < Ps.flatten.length := by
  cases Ps with
  | nil => exact absurd rfl hPs
  | cons L rest =>
    simp only [List.flatten_cons, List.length_append]
    have hL := hne L (by simp)
    omega

private lemma isFrechetWalk_ne_nil {m n : ℕ} {hm : 0 < m} {hn : 0 < n}
    {w : List (Fin m × Fin n)} (hw : IsFrechetWalk m n hm hn w) : w ≠ [] :=
  hw.ne_nil

private lemma isFrechetWalk_head {m n : ℕ} {hm : 0 < m} {hn : 0 < n}
    {w : List (Fin m × Fin n)} (hw : IsFrechetWalk m n hm hn w) :
    w[0]'(List.length_pos_of_ne_nil (isFrechetWalk_ne_nil hw)) = (⟨0, hm⟩, ⟨0, hn⟩) := by
  have hne := isFrechetWalk_ne_nil hw
  have h1 := hw.1
  rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem_zero] at h1
  exact h1

private lemma isFrechetWalk_last {m n : ℕ} {hm : 0 < m} {hn : 0 < n}
    {w : List (Fin m × Fin n)} (hw : IsFrechetWalk m n hm hn w) :
    w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil (isFrechetWalk_ne_nil hw))
      Nat.zero_lt_one) =
      (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩, ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) := by
  have hne := isFrechetWalk_ne_nil hw
  have h1 := hw.2.1
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at h1
  exact h1

private lemma isFrechetWalk_step {m n : ℕ} {hm : 0 < m} {hn : 0 < n}
    {w : List (Fin m × Fin n)} (hw : IsFrechetWalk m n hm hn w) (i : ℕ) (hi : i + 1 < w.length) :
    WalkStep (w[i]'(by omega)) (w[i + 1]'hi) :=
  List.isChain_iff_getElem.mp hw.2.2 i hi

private lemma isFrechetWalk_of_getElem {m n : ℕ} {hm : 0 < m} {hn : 0 < n}
    {w : List (Fin m × Fin n)} (hne : w ≠ [])
    (h0 : w[0]'(List.length_pos_of_ne_nil hne) = (⟨0, hm⟩, ⟨0, hn⟩))
    (hlast : w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) =
      (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩, ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩))
    (hstep : ∀ i (hi : i + 1 < w.length), WalkStep (w[i]'(by omega)) (w[i + 1]'hi)) :
    IsFrechetWalk m n hm hn w :=
  ⟨by rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, h0],
   by rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, hlast],
   List.isChain_iff_getElem.mpr hstep⟩

/-- Monotonicity of coordinates along any valid Fréchet walk. -/
private lemma frechetWalk_mono {n m : ℕ} {hn : 0 < n} {hm : 0 < m} {w : List (Fin n × Fin m)}
    (hw : IsFrechetWalk n m hn hm w) :
    ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length), i ≤ j →
      (w[i]'hi).1.val ≤ (w[j]'hj).1.val ∧ (w[i]'hi).2.val ≤ (w[j]'hj).2.val := by
  intro i j hi hj hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    have hprev : i + k < w.length := by omega
    have hstep := isFrechetWalk_step hw (i + k) (by omega)
    have heq : w[i + (k + 1)]'hj = w[i + k + 1]'(by omega) := by congr 1
    rw [heq]
    obtain ⟨h1, h2⟩ := ih hprev (by omega)
    rcases hstep with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega

/-- **Two-piece concatenation characterization**: `d_dF(L1 ++ L2, Q) ≤ r` if and only if there
exist `ℓ ≤ ℓ' < k` with `ℓ' ∈ {ℓ, ℓ + 1}` such that `d_dF(L1, Q[0..ℓ]) ≤ r` and
`d_dF(L2, Q[ℓ'..k-1]) ≤ r`. -/
theorem discreteFrechet_append_le_iff {X : Type*} [PseudoMetricSpace X]
    (L1 L2 : List X) (h1 : 0 < L1.length) (h2 : 0 < L2.length)
    {k : ℕ} (hk : 0 < k) (Q : Curve X k) (r : ℝ) :
    discreteFrechet (listCurve (L1 ++ L2)) Q (by simp; omega) hk ≤ r ↔
      ∃ (ℓ ℓ' : ℕ) (hℓ : ℓ < k) (hℓ' : ℓ' < k), (ℓ' = ℓ ∨ ℓ' = ℓ + 1) ∧
        discreteFrechet (listCurve L1) (subcurve Q 0 ℓ (Nat.zero_le _) hℓ) h1 (by omega) ≤ r ∧
        discreteFrechet (listCurve L2) (subcurve Q ℓ' (k - 1) (by omega) (by omega)) h2
          (by omega) ≤ r := by
  classical
  by_cases hr : 0 ≤ r
  · constructor
    · intro hle
      obtain ⟨w, hw, hmax⟩ := (discreteFrechet_le_iff _ _ _ _ hr).mp hle
      have hw_pos : 0 < w.length := List.length_pos_of_ne_nil (isFrechetWalk_ne_nil hw)
      let S : Finset ℕ := (Finset.range w.length).filter fun idx ↦
        if h : idx < w.length then (w[idx]'h).1.val < L1.length else False
      have h0_mem : 0 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range, hw_pos, ↓reduceDIte, true_and]
        rw [isFrechetWalk_head hw]; exact h1
      have hSne : S.Nonempty := ⟨0, h0_mem⟩
      let idx := S.max' hSne
      have hidx_mem : idx ∈ S := Finset.max'_mem S hSne
      have hidx_lt : idx < w.length := (Finset.mem_range.mp (Finset.mem_filter.mp hidx_mem).1)
      have hidx_L1 : (w[idx]'hidx_lt).1.val < L1.length := by
        have := (Finset.mem_filter.mp hidx_mem).2
        simpa [hidx_lt] using this
      have hlast_ge : L1.length ≤ (w[w.length - 1]'(by omega)).1.val := by
        rw [isFrechetWalk_last hw]; dsimp only; rw [List.length_append]; omega
      have hidx_lt_last : idx + 1 < w.length := by
        by_contra hge
        have heq : idx = w.length - 1 := by omega
        have hweq : w[idx]'hidx_lt = w[w.length - 1]'(by omega) := by congr 1
        rw [hweq] at hidx_L1; omega
      have hnext_ge : L1.length ≤ (w[idx + 1]'hidx_lt_last).1.val := by
        by_contra hlt; push Not at hlt
        have hmem : idx + 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range, hidx_lt_last, ↓reduceDIte, hlt,
            and_self]
        have := Finset.le_max' S (idx + 1) hmem
        omega
      have hstep := isFrechetWalk_step hw idx hidx_lt_last
      have hidx_eq : (w[idx]'hidx_lt).1.val = L1.length - 1 := by
        rcases hstep with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
      have hnext_eq : (w[idx + 1]'hidx_lt_last).1.val = L1.length := by
        rcases hstep with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
      let ℓ := (w[idx]'hidx_lt).2.val
      let ℓ' := (w[idx + 1]'hidx_lt_last).2.val
      have hℓ : ℓ < k := (w[idx]'hidx_lt).2.isLt
      have hℓ' : ℓ' < k := (w[idx + 1]'hidx_lt_last).2.isLt
      have hstep_ℓ : ℓ' = ℓ ∨ ℓ' = ℓ + 1 := by
        rcases hstep with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;> dsimp only [ℓ, ℓ'] <;> omega
      refine ⟨ℓ, ℓ', hℓ, hℓ', hstep_ℓ, ?_, ?_⟩
      · -- Prefix walk `w₁` on `(L1, Q[0..ℓ])`.
        rw [discreteFrechet_le_iff _ _ _ _ hr]
        let w₁ : List (Fin L1.length × Fin (ℓ - 0 + 1)) :=
          (List.finRange (idx + 1)).map fun (t : Fin (idx + 1)) ↦
            have ht : t.val < w.length := by omega
            have hm := frechetWalk_mono hw t.val idx ht hidx_lt (by omega)
            (⟨(w[t.val]'ht).1.val, by omega⟩, ⟨(w[t.val]'ht).2.val, by dsimp [ℓ]; omega⟩)
        refine ⟨w₁, isFrechetWalk_of_getElem (by simp [w₁]) ?_ ?_ ?_, ?_⟩
        · simp only [w₁, List.getElem_map, List.getElem_finRange]
          have h0 := isFrechetWalk_head hw
          ext <;> simp [h0]
        · simp only [w₁, List.length_map, List.length_finRange, List.getElem_map,
            List.getElem_finRange, Fin.val_cast, Nat.add_sub_cancel]
          ext
          · dsimp only; exact hidx_eq
          · dsimp only [ℓ]; omega
        · intro i hi
          simp only [w₁, List.length_map, List.length_finRange] at hi
          simp only [w₁, List.getElem_map, List.getElem_finRange, Fin.val_cast]
          have hs := isFrechetWalk_step hw i (by omega)
          rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨ha, hb⟩
          · exact Or.inr (Or.inl ⟨ha, hb⟩)
          · exact Or.inr (Or.inr ⟨ha, hb⟩)
        · intro p hp
          simp only [w₁, List.mem_map, List.mem_finRange, true_and] at hp
          obtain ⟨t, rfl⟩ := hp
          have ht : t.val < w.length := by omega
          have hm := frechetWalk_mono hw t.val idx ht hidx_lt (by omega)
          have hmem_w : w[t.val]'ht ∈ w := List.getElem_mem ht
          have hdist := hmax (w[t.val]'ht) hmem_w
          have hL1_eq : listCurve L1 ⟨(w[t.val]'ht).1.val, by omega⟩ =
              listCurve (L1 ++ L2) (w[t.val]'ht).1 := by
            change L1[(w[t.val]'ht).1.val]'(by omega) = (L1 ++ L2)[(w[t.val]'ht).1.val]'_
            exact (List.getElem_append_left (by omega)).symm
          have hQ_eq : subcurve Q 0 ℓ (Nat.zero_le _) hℓ ⟨(w[t.val]'ht).2.val, by omega⟩ =
              Q (w[t.val]'ht).2 := by
            simp only [subcurve_apply, Nat.zero_add]
          dsimp only; rw [hL1_eq, hQ_eq]; exact hdist
      · -- Suffix walk `w₂` on `(L2, Q[ℓ'..k-1])`.
        rw [discreteFrechet_le_iff _ _ _ _ hr]
        let len2 := w.length - (idx + 1)
        have hlen2_pos : 0 < len2 := by omega
        let w₂ : List (Fin L2.length × Fin (k - 1 - ℓ' + 1)) :=
          (List.finRange len2).map fun (t : Fin len2) ↦
            have ht : idx + 1 + t.val < w.length := by dsimp [len2]; omega
            have hm := frechetWalk_mono hw (idx + 1) (idx + 1 + t.val) hidx_lt_last ht (by omega)
            have h1lt : (w[idx + 1 + t.val]'ht).1.val < L1.length + L2.length := by
              simpa [List.length_append] using (w[idx + 1 + t.val]'ht).1.isLt
            have h2lt : (w[idx + 1 + t.val]'ht).2.val < k := (w[idx + 1 + t.val]'ht).2.isLt
            (⟨(w[idx + 1 + t.val]'ht).1.val - L1.length, by omega⟩,
             ⟨(w[idx + 1 + t.val]'ht).2.val - ℓ', by dsimp [ℓ']; omega⟩)
        refine ⟨w₂, isFrechetWalk_of_getElem
            (by simp only [w₂, ne_eq, List.map_eq_nil_iff, List.finRange_eq_nil_iff]; omega)
            ?_ ?_ ?_, ?_⟩
        · simp only [w₂, List.getElem_map, List.getElem_finRange, Fin.val_cast, Nat.add_zero]
          ext
          · dsimp only; omega
          · dsimp only [ℓ']; omega
        · simp only [w₂, List.length_map, List.length_finRange, List.getElem_map,
            List.getElem_finRange, Fin.val_cast]
          have hlast := isFrechetWalk_last hw
          have heq_idx : idx + 1 + (len2 - 1) = w.length - 1 := by dsimp [len2]; omega
          have h1e : (w[idx + 1 + (len2 - 1)]'(by omega)).1.val = L1.length + L2.length - 1 := by
            have : w[idx + 1 + (len2 - 1)]'(by omega) = w[w.length - 1]'(by omega) := by congr 1
            rw [this, hlast]; simp [List.length_append]
          have h2e : (w[idx + 1 + (len2 - 1)]'(by omega)).2.val = k - 1 := by
            have : w[idx + 1 + (len2 - 1)]'(by omega) = w[w.length - 1]'(by omega) := by congr 1
            rw [this, hlast]
          ext
          · dsimp only; omega
          · dsimp only; omega
        · intro i hi
          simp only [w₂, List.length_map, List.length_finRange] at hi
          simp only [w₂, List.getElem_map, List.getElem_finRange, Fin.val_cast]
          have ht1 : idx + 1 + i < w.length := by omega
          have ht2 : idx + 1 + (i + 1) < w.length := by omega
          have hm1 := frechetWalk_mono hw (idx + 1) (idx + 1 + i) hidx_lt_last ht1 (by omega)
          have hs := isFrechetWalk_step hw (idx + 1 + i) (by omega)
          have hidx_add : idx + 1 + i + 1 = idx + 1 + (i + 1) := by omega
          have hstep' : WalkStep (w[idx + 1 + i]'ht1) (w[idx + 1 + (i + 1)]'ht2) := by
            convert hs using 2
          rcases hstep' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨by dsimp; omega, by dsimp [ℓ'] at hm1 ⊢; omega⟩
          · exact Or.inr (Or.inl ⟨by dsimp; omega, by dsimp [ℓ'] at hm1 ⊢; omega⟩)
          · exact Or.inr (Or.inr ⟨by dsimp; omega, by dsimp [ℓ'] at hm1 ⊢; omega⟩)
        · intro p hp
          simp only [w₂, List.mem_map, List.mem_finRange, true_and] at hp
          obtain ⟨t, rfl⟩ := hp
          have ht : idx + 1 + t.val < w.length := by dsimp [len2]; omega
          have hm := frechetWalk_mono hw (idx + 1) (idx + 1 + t.val) hidx_lt_last ht (by omega)
          have hmem_w : w[idx + 1 + t.val]'ht ∈ w := List.getElem_mem ht
          have hdist := hmax (w[idx + 1 + t.val]'ht) hmem_w
          have h1lt' : (w[idx + 1 + t.val]'ht).1.val < L1.length + L2.length := by
            have := (w[idx + 1 +
              t.val]'ht).1.isLt; simp only [List.length_append] at this; exact this
          have hL2_eq : listCurve L2 ⟨(w[idx + 1 + t.val]'ht).1.val - L1.length, by omega⟩ =
              listCurve (L1 ++ L2) (w[idx + 1 + t.val]'ht).1 := by
            change L2[(w[idx + 1 + t.val]'ht).1.val - L1.length]'(by omega) =
              (L1 ++ L2)[(w[idx + 1 + t.val]'ht).1.val]'_
            exact (List.getElem_append_right (by omega)).symm
          have hQ_eq : subcurve Q ℓ' (k - 1) (by omega) (by omega)
                ⟨(w[idx + 1 + t.val]'ht).2.val - ℓ', by
                  have := (w[idx + 1 + t.val]'ht).2.isLt; omega⟩ =
              Q (w[idx + 1 + t.val]'ht).2 := by
            simp only [subcurve_apply]; congr 1
            exact Fin.ext (show ℓ' + ((w[idx + 1 + t.val]'ht).2.val - ℓ') =
              (w[idx + 1 + t.val]'ht).2.val by dsimp [ℓ'] at hm ⊢; omega)
          dsimp only; rw [hL2_eq, hQ_eq]; exact hdist
    · rintro ⟨ℓ, ℓ', hℓ, hℓ', hstep_ℓ, hd1, hd2⟩
      obtain ⟨w₁, hw1, hmax1⟩ := (discreteFrechet_le_iff _ _ _ _ hr).mp hd1
      obtain ⟨w₂, hw2, hmax2⟩ := (discreteFrechet_le_iff _ _ _ _ hr).mp hd2
      rw [discreteFrechet_le_iff _ _ _ _ hr]
      let f1 : Fin L1.length × Fin (ℓ - 0 + 1) → Fin (L1 ++ L2).length × Fin k :=
        fun p ↦ (⟨p.1.val, by rw [List.length_append]; omega⟩, ⟨p.2.val, by omega⟩)
      let f2 : Fin L2.length × Fin (k - 1 - ℓ' + 1) → Fin (L1 ++ L2).length × Fin k :=
        fun p ↦ (⟨L1.length + p.1.val, by rw [List.length_append]; omega⟩,
          ⟨ℓ' + p.2.val, by omega⟩)
      let w := w₁.map f1 ++ w₂.map f2
      have hw1_ne := isFrechetWalk_ne_nil hw1
      have hw2_ne := isFrechetWalk_ne_nil hw2
      have hw1_pos : 0 < w₁.length := List.length_pos_of_ne_nil hw1_ne
      have hw2_pos : 0 < w₂.length := List.length_pos_of_ne_nil hw2_ne
      refine ⟨w, isFrechetWalk_of_getElem (by simp [w, hw1_ne]) ?_ ?_ ?_, ?_⟩
      · have h0lt : 0 < (w₁.map f1).length := by simp [hw1_pos]
        simp only [w, List.getElem_append_left h0lt, List.getElem_map]
        rw [isFrechetWalk_head hw1]
      · have hlen_w : w.length = w₁.length + w₂.length := by simp [w]
        have hge : (w₁.map f1).length ≤ w.length - 1 := by simp [hlen_w]; omega
        simp only [w, List.getElem_append_right hge, List.getElem_map, List.length_map]
        have heq_i : w.length - 1 - w₁.length = w₂.length - 1 := by omega
        have hlast := isFrechetWalk_last hw2
        have : w₂[w.length - 1 - w₁.length]'(by omega) = w₂[w₂.length - 1]'(by omega) := by congr 1
        rw [this, hlast]
        ext
        · simp [f2, List.length_append]; omega
        · simp [f2]; omega
      · intro i hi
        simp only [w, List.length_append, List.length_map] at hi
        by_cases hi1 : i + 1 < w₁.length
        · have hi1' : i < (w₁.map f1).length := by simp; omega
          have hi2' : i + 1 < (w₁.map f1).length := by simp; omega
          simp only [w, List.getElem_append_left hi1', List.getElem_append_left hi2',
            List.getElem_map]
          have hs := isFrechetWalk_step hw1 i hi1
          rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨ha, hb⟩
          · exact Or.inr (Or.inl ⟨ha, hb⟩)
          · exact Or.inr (Or.inr ⟨ha, hb⟩)
        · by_cases hieq : i + 1 = w₁.length
          · have hi1' : i < (w₁.map f1).length := by simp; omega
            have hi2' : (w₁.map f1).length ≤ i + 1 := by simp; omega
            simp only [w, List.getElem_append_left hi1', List.getElem_append_right hi2',
              List.getElem_map, List.length_map]
            have hlast1 := isFrechetWalk_last hw1
            have hhead2 := isFrechetWalk_head hw2
            have he1 : w₁[i]'(by omega) = w₁[w₁.length - 1]'(by omega) := by congr 1; omega
            have he2 : w₂[i + 1 - w₁.length]'(by omega) = w₂[0]'hw2_pos := by congr 1; omega
            rw [he1, hlast1, he2, hhead2]
            rcases hstep_ℓ with hEq | hSucc
            · exact Or.inl ⟨by simp [f1, f2]; omega, by simp [f1, f2]; omega⟩
            · exact Or.inr (Or.inr ⟨by simp [f1, f2]; omega, by simp [f1, f2]; omega⟩)
          · have hi1' : (w₁.map f1).length ≤ i := by simp; omega
            have hi2' : (w₁.map f1).length ≤ i + 1 := by simp; omega
            simp only [w, List.getElem_append_right hi1', List.getElem_append_right hi2',
              List.getElem_map, List.length_map]
            have hs := isFrechetWalk_step hw2 (i - w₁.length) (by omega)
            have heq_sub : i + 1 - w₁.length = (i - w₁.length) + 1 := by omega
            have hstep' : WalkStep (w₂[i - w₁.length]'(by omega))
                (w₂[i + 1 - w₁.length]'(by omega)) := by convert hs using 2
            rcases hstep' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inl ⟨by simp [f2]; omega, by simp [f2]; omega⟩
            · exact Or.inr (Or.inl ⟨by simp [f2]; omega, by simp [f2]; omega⟩)
            · exact Or.inr (Or.inr ⟨by simp [f2]; omega, by simp [f2]; omega⟩)
      · intro p hp
        simp only [w, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · have hdist := hmax1 q hq
          have hL : listCurve (L1 ++ L2) (f1 q).1 = listCurve L1 q.1 := by
            change (L1 ++ L2)[q.1.val]'(by rw [List.length_append]; omega) = L1[q.1.val]'q.1.isLt
            exact List.getElem_append_left q.1.isLt
          have hQ : Q (f1 q).2 = subcurve Q 0 ℓ (Nat.zero_le _) hℓ q.2 := by
            simp only [subcurve_apply, f1, Nat.zero_add]
          rw [hL, hQ]; exact hdist
        · have hdist := hmax2 q hq
          have hL : listCurve (L1 ++ L2) (f2 q).1 = listCurve L2 q.1 := by
            change (L1 ++ L2)[L1.length + q.1.val]'(by rw [List.length_append]; omega) =
              L2[q.1.val]'q.1.isLt
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          have hQ : Q (f2 q).2 = subcurve Q ℓ' (k - 1) (by omega) (by omega) q.2 := by
            simp only [subcurve_apply, f2]
          rw [hL, hQ]; exact hdist
  · constructor
    · intro hle; linarith [discreteFrechet_nonneg (listCurve (L1 ++ L2)) Q (by simp; omega) hk]
    · rintro ⟨ℓ, _, hℓ, _, _, hd1, _⟩
      linarith [discreteFrechet_nonneg (listCurve L1) (subcurve Q 0 ℓ (Nat.zero_le _) hℓ)
        h1 (by omega)]

/-- **Equation (1)** (Section 2.2, line 414): For `k = 1`, the discrete Fréchet distance from a
concatenation `P_1 · ... · P_m` to `(q)` is the maximum over `i` of `d_dF(P_i, (q))`. -/
theorem tree_base_case_eq {X : Type*} [PseudoMetricSpace X] (Ps : List (List X))
    (hPs : Ps ≠ []) (hne : ∀ L ∈ Ps, 0 < L.length) (q : X) :
    discreteFrechet (listCurve Ps.flatten) ![q] (flatten_length_pos Ps hPs hne) Nat.zero_lt_one =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, List.length_pos_of_ne_nil hPs⟩⟩)
        fun i : Fin Ps.length ↦
          discreteFrechet (listCurve Ps[i]) ![q] (hne Ps[i] (List.getElem_mem _))
            Nat.zero_lt_one := by
  have h1 : ∀ {n : ℕ} (hn : 0 < n) (A : Curve X n) (r : ℝ),
      discreteFrechet A ![q] hn Nat.zero_lt_one ≤ r ↔ ∀ t : Fin n, dist (A t) q ≤ r := by
    intro n hn A r; exact discreteFrechet_one_le_iff _ _ _ _
  apply le_antisymm
  · rw [h1]; intro t
    have hmem : Ps.flatten[t.val] ∈ Ps.flatten := List.getElem_mem t.isLt
    rw [List.mem_flatten] at hmem
    obtain ⟨L, hLmem, hxL⟩ := hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hLmem
    obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hxL
    have hle_i : dist (listCurve Ps.flatten t) q ≤
        discreteFrechet (listCurve Ps[i]) ![q] (hne _ (List.getElem_mem hi)) Nat.zero_lt_one := by
      have hall := (h1 (hne _ (List.getElem_mem hi)) (listCurve Ps[i]) _).mp le_rfl
      simpa [listCurve, hxj] using hall ⟨j, hj⟩
    exact hle_i.trans (Finset.le_sup' (f := fun idx : Fin Ps.length ↦
      discreteFrechet (listCurve Ps[idx]) ![q] (hne _ (List.getElem_mem _)) Nat.zero_lt_one)
      (Finset.mem_univ ⟨i, hi⟩))
  · apply Finset.sup'_le; intro i _
    rw [h1]; intro s
    have hmem : Ps[i][s.val] ∈ Ps.flatten :=
      List.mem_flatten.mpr ⟨Ps[i], List.getElem_mem i.isLt, List.getElem_mem s.isLt⟩
    obtain ⟨t, ht, hxt⟩ := List.mem_iff_getElem.mp hmem
    have hall := (h1 (flatten_length_pos Ps hPs hne) (listCurve Ps.flatten) _).mp le_rfl
    simpa [listCurve, hxt] using hall ⟨t, ht⟩

/-- **Equation (2)** (Section 2.2, line 429): For `k ≥ 2`, `d_dF(P_1 · ... · P_m, Q) ≤ r` if and
only if there exist a last subpath `P_j` assigned `q_1` (`0 ≤ j < m`) and last query vertex `q_ℓ`
on `P_j` (`0 ≤ ℓ < k`) such that `P_1···P_{j-1}` stays within `r` of `q_1`,
`d_dF(P_j, Q[0..ℓ]) ≤ r`, and either `j = m - 1 ∧ ℓ = k - 1` or `j + 1 < m` with `0 < ℓ' < k`,
`ℓ' ∈ {ℓ, ℓ + 1}`, and `d_dF(P_{j+1}···P_m, Q[ℓ'..k-1]) ≤ r`. -/
theorem tree_split_eq {X : Type*} [PseudoMetricSpace X] (Ps : List (List X))
    (hPs : Ps ≠ []) (hne : ∀ L ∈ Ps, 0 < L.length)
    {k : ℕ} (hk : 2 ≤ k) (Q : Curve X k) (r : ℝ) :
    discreteFrechet (listCurve Ps.flatten) Q (flatten_length_pos Ps hPs hne) (by omega) ≤ r ↔
      ∃ (j : Fin Ps.length) (ℓ : ℕ) (hℓ : ℓ < k),
        (∀ hpos : 0 < j.val,
          discreteFrechet (listCurve (Ps.take j.val).flatten) ![Q ⟨0, by omega⟩]
            (flatten_length_pos (Ps.take j.val)
              (by simp [List.take_eq_nil_iff, hPs]; omega)
              (fun L hL ↦ hne L (List.mem_of_mem_take hL))) Nat.zero_lt_one ≤ r) ∧
        discreteFrechet (listCurve Ps[j]) (subcurve Q 0 ℓ (Nat.zero_le _) hℓ)
          (hne Ps[j] (List.getElem_mem j.isLt)) (by omega) ≤ r ∧
        (if hj : j.val + 1 < Ps.length then
          ∃ (ℓ' : ℕ) (hℓ' : ℓ' < k), 0 < ℓ' ∧ (ℓ' = ℓ ∨ ℓ' = ℓ + 1) ∧
            discreteFrechet (listCurve (Ps.drop (j.val + 1)).flatten)
              (subcurve Q ℓ' (k - 1) (by omega) (by omega))
              (flatten_length_pos (Ps.drop (j.val + 1))
                (by simp [List.drop_eq_nil_iff]; omega)
                (fun L hL ↦ hne L (List.mem_of_mem_drop hL))) (by omega) ≤ r
        else ℓ = k - 1) := by
  classical
  induction Ps with
  | nil => exact absurd rfl hPs
  | cons L rest ih =>
    have hL_pos : 0 < L.length := hne L (by simp)
    cases rest with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.length_singleton]
      constructor
      · intro hle
        refine ⟨⟨0, Nat.zero_lt_one⟩, k - 1, by omega, fun h0 ↦ by omega, ?_, ?_⟩
        · change discreteFrechet (listCurve L) (subcurve Q 0 (k - 1) (Nat.zero_le _) (by omega))
            hL_pos (by omega) ≤ r
          have heq := discreteFrechet_right_eq_of_eq hL_pos (by omega) (by omega) (listCurve L)
            (subcurve Q 0 (k - 1) (Nat.zero_le _) (by omega)) Q (by omega) (fun i _ _ ↦ by
              simp [subcurve_apply])
          rw [heq]
          have hL_app := discreteFrechet_eq_of_eq hL_pos (by simp [hL_pos]) (by omega)
            (listCurve L) (listCurve (L ++ [])) Q (by simp) (fun i _ _ ↦ by simp [listCurve])
          rw [hL_app]; exact hle
        · simp
      · rintro ⟨j, ℓ, hℓ, _, hmid, htail⟩
        have hj0 : j.val = 0 := by omega
        simp only [hj0, Nat.zero_add, lt_self_iff_false, ↓reduceDIte] at htail
        subst htail
        have hj_eq : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hj0
        subst hj_eq
        change discreteFrechet (listCurve L) (subcurve Q 0 (k - 1) (Nat.zero_le _) hℓ)
          hL_pos (by omega) ≤ r at hmid
        have heq := discreteFrechet_right_eq_of_eq hL_pos (by omega) (by omega) (listCurve L)
          (subcurve Q 0 (k - 1) (Nat.zero_le _) hℓ) Q (by omega)
          (fun i _ _ ↦ by simp [subcurve_apply])
        rw [heq] at hmid
        have hL_app := discreteFrechet_eq_of_eq (by simp [hL_pos]) hL_pos (by omega)
          (listCurve (L ++ [])) (listCurve L) Q (by simp) (fun i _ _ ↦ by simp [listCurve])
        rw [hL_app]; exact hmid
    | cons L2 rest2 =>
      have hrest_ne : L2 :: rest2 ≠ [] := List.cons_ne_nil _ _
      have hrest_hne : ∀ M ∈ L2 :: rest2, 0 < M.length := fun M hM ↦ hne M (by simp [hM])
      have hrest_pos : 0 < (L2 :: rest2).flatten.length :=
        flatten_length_pos (L2 :: rest2) hrest_ne hrest_hne
      have hflat_eq : (L :: L2 :: rest2).flatten = L ++ (L2 :: rest2).flatten := rfl
      have hcur_eq := discreteFrechet_eq_of_eq (flatten_length_pos (L :: L2 :: rest2) hPs hne)
        (by simp [hL_pos]) (by omega)
        (listCurve (L :: L2 :: rest2).flatten) (listCurve (L ++ (L2 :: rest2).flatten)) Q
        (by rw [hflat_eq]) (fun i _ _ ↦ by simp only [listCurve, hflat_eq])
      rw [hcur_eq, discreteFrechet_append_le_iff L (L2 :: rest2).flatten hL_pos hrest_pos
        (by omega) Q r]
      constructor
      · rintro ⟨ℓ, ℓ', hℓ, hℓ', hstep, h1, h2⟩
        by_cases hℓ'0 : ℓ' = 0
        · -- `q_0` is ALSO assigned to `L2 :: rest2`: so `ℓ = 0` and we apply `ih` to `L2 :: rest2`!
          have hℓ0 : ℓ = 0 := by omega
          subst hℓ0; subst hℓ'0
          have hQ2_eq : discreteFrechet (listCurve (L2 :: rest2).flatten)
              (subcurve Q 0 (k - 1) (Nat.zero_le _) (by omega)) hrest_pos (by omega) =
              discreteFrechet (listCurve (L2 :: rest2).flatten) Q hrest_pos (by omega) :=
            discreteFrechet_right_eq_of_eq hrest_pos (by omega) (by omega) _ _ _ (by omega)
              (fun i _ _ ↦ by simp [subcurve_apply])
          rw [hQ2_eq] at h2
          obtain ⟨j, ℓ2, hℓ2, hpre, hmid, htail⟩ := (ih hrest_ne hrest_hne).mp h2
          refine ⟨⟨j.val + 1, by simp; omega⟩, ℓ2, hℓ2, ?_, ?_, ?_⟩
          · intro _
            have htake : ((L :: L2 :: rest2).take (j.val + 1)).flatten =
                L ++ ((L2 :: rest2).take j.val).flatten := by simp
            have hL_q0 : discreteFrechet (listCurve L) ![Q ⟨0, by omega⟩] hL_pos Nat.zero_lt_one ≤
                r := by
              have heq := discreteFrechet_right_eq_of_eq hL_pos (by omega) Nat.zero_lt_one
                (listCurve L) (subcurve Q 0 0 (Nat.zero_le _) hℓ) ![Q ⟨0, by omega⟩] (by omega)
                (fun i h1' _ ↦ by
                  have : i = 0 := by omega
                  subst this; simp [subcurve_apply])
              rwa [← heq]
            by_cases hj0 : j.val = 0
            · have heq := discreteFrechet_eq_of_eq
                (flatten_length_pos ((L :: L2 :: rest2).take (j.val + 1)) (by simp)
                  (fun M hM ↦ hne M (List.mem_of_mem_take hM))) hL_pos Nat.zero_lt_one
                (listCurve ((L :: L2 :: rest2).take (j.val + 1)).flatten) (listCurve L)
                ![Q ⟨0, by omega⟩] (by simp [hj0]) (fun i h1' h2' ↦ by
                  simp only [listCurve, hj0, List.take_succ_cons, List.take_zero, List.flatten_cons,
                    List.flatten_nil, List.append_nil]; rfl)
              rw [heq]; exact hL_q0
            · have hpre_j := hpre (by omega)
              have htake_eq := discreteFrechet_eq_of_eq
                (flatten_length_pos ((L :: L2 :: rest2).take (j.val + 1)) (by simp)
                  (fun M hM ↦ hne M (List.mem_of_mem_take hM)))
                (by simp; omega) Nat.zero_lt_one
                (listCurve ((L :: L2 :: rest2).take (j.val + 1)).flatten)
                (listCurve (L ++ ((L2 :: rest2).take j.val).flatten))
                ![Q ⟨0, by omega⟩] (by rw [htake]) (fun i h1' h2' ↦ by
                  simp only [listCurve, htake]; rfl)
              rw [htake_eq, discreteFrechet_one_le_iff]; intro t
              have h1' := (discreteFrechet_one_le_iff _ _ _ _).mp hL_q0
              have h2' := (discreteFrechet_one_le_iff _ _ _ _).mp hpre_j
              by_cases htL : t.val < L.length
              · have hget : listCurve (L ++ ((L2 :: rest2).take j.val).flatten) t =
                    listCurve L ⟨t.val, htL⟩ := by
                  change (L ++ ((L2 :: rest2).take j.val).flatten)[t.val]'t.isLt = L[t.val]'htL
                  exact List.getElem_append_left htL
                rw [hget]; exact h1' ⟨t.val, htL⟩
              · have htR : t.val - L.length < ((L2 :: rest2).take j.val).flatten.length := by
                  have ht := t.isLt; simp only [List.length_append] at ht; omega
                have hget : listCurve (L ++ ((L2 :: rest2).take j.val).flatten) t =
                    listCurve ((L2 :: rest2).take j.val).flatten ⟨t.val - L.length, htR⟩ := by
                  change (L ++ ((L2 :: rest2).take j.val).flatten)[t.val]'t.isLt =
                    ((L2 :: rest2).take j.val).flatten[t.val - L.length]'htR
                  exact List.getElem_append_right (by omega)
                rw [hget]; exact h2' ⟨t.val - L.length, htR⟩
          · exact hmid
          · by_cases hj : j.val + 1 < (L2 :: rest2).length
            · have hj' : (j.val + 1) + 1 < (L :: L2 :: rest2).length := by
                simp only [List.length_cons] at hj ⊢; omega
              simp only [hj, ↓reduceDIte] at htail
              simp only [hj', ↓reduceDIte]
              exact htail
            · have hj' : ¬ (j.val + 1) + 1 < (L :: L2 :: rest2).length := by
                simp only [List.length_cons] at hj ⊢; omega
              simp only [hj, ↓reduceDIte] at htail
              simp only [hj', ↓reduceDIte]
              exact htail
        · -- `0 < ℓ'`: so `j = 0` (`L` is the last subpath assigned `q_0`)!
          refine ⟨⟨0, Nat.zero_lt_succ _⟩, ℓ, hℓ, fun h0 ↦ by dsimp at h0; omega, ?_, ?_⟩
          · exact h1
          · have hj' : (⟨0, Nat.zero_lt_succ _⟩ : Fin (L :: L2 :: rest2).length).val + 1 <
                (L :: L2 :: rest2).length := by simp
            simp only [hj', ↓reduceDIte]
            exact ⟨ℓ', hℓ', by omega, hstep, h2⟩
      · rintro ⟨j, ℓ, hℓ, hpre, hmid, htail⟩
        by_cases hj0 : j.val = 0
        · have hj' : j.val + 1 < (L :: L2 :: rest2).length := by simp [hj0]
          simp only [hj', ↓reduceDIte] at htail
          obtain ⟨ℓ', hℓ', _, hstep, h2⟩ := htail
          have hj_eq : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj0
          subst hj_eq
          exact ⟨ℓ, ℓ', hℓ, hℓ', hstep, hmid, h2⟩
        · -- `j ≥ 1`: peel off `L` mapped to `Q 0` (`ℓ = 0, ℓ' = 0`) and use `ih` on `L2 :: rest2`!
          refine ⟨0, 0, by omega, by omega, Or.inl rfl, ?_, ?_⟩
          · have hpre_j := hpre (by omega)
            have hL_q0 : discreteFrechet (listCurve L) ![Q ⟨0, by omega⟩] hL_pos Nat.zero_lt_one ≤
                r := by
              rw [discreteFrechet_one_le_iff]; intro t
              have hall := (discreteFrechet_one_le_iff _ _ _ _).mp hpre_j
              have htake : ((L :: L2 :: rest2).take j.val).flatten =
                  L ++ ((L2 :: rest2).take (j.val - 1)).flatten := by
                cases hv : j.val with
                | zero => omega
                | succ m => simp
              have hti : t.val < ((L :: L2 :: rest2).take j.val).flatten.length := by
                rw [htake, List.length_append]; omega
              have hget := hall ⟨t.val, hti⟩
              have heq_pt : listCurve ((L :: L2 :: rest2).take j.val).flatten ⟨t.val, hti⟩ =
                  listCurve L t := by
                change ((L :: L2 :: rest2).take j.val).flatten[t.val]'hti = L[t.val]'t.isLt
                simp only [htake]; exact List.getElem_append_left t.isLt
              rwa [heq_pt] at hget
            have heq := discreteFrechet_right_eq_of_eq hL_pos (by omega) Nat.zero_lt_one
              (listCurve L) (subcurve Q 0 0 (Nat.zero_le _) (by omega)) ![Q ⟨0, by omega⟩]
              (by omega) (fun i h1' _ ↦ by
                have : i = 0 := by omega
                subst this; simp [subcurve_apply])
            rwa [heq]
          · have hQ2_eq : discreteFrechet (listCurve (L2 :: rest2).flatten)
                (subcurve Q 0 (k - 1) (Nat.zero_le _) (by omega)) hrest_pos (by omega) =
                discreteFrechet (listCurve (L2 :: rest2).flatten) Q hrest_pos (by omega) :=
              discreteFrechet_right_eq_of_eq hrest_pos (by omega) (by omega) _ _ _ (by omega)
                (fun i _ _ ↦ by simp [subcurve_apply])
            rw [hQ2_eq, ih hrest_ne hrest_hne]
            let j' : Fin (L2 :: rest2).length := ⟨j.val - 1, by
              have hjl := j.isLt; simp only [List.length_cons] at hjl ⊢; omega⟩
            refine ⟨j', ℓ, hℓ, ?_, ?_, ?_⟩
            · intro hj'_pos
              have hpre_j := hpre (by omega)
              rw [discreteFrechet_one_le_iff]; intro t
              have hall := (discreteFrechet_one_le_iff _ _ _ _).mp hpre_j
              have htake : ((L :: L2 :: rest2).take j.val).flatten =
                  L ++ ((L2 :: rest2).take j'.val).flatten := by
                cases hv : j.val with
                | zero => omega
                | succ m => simp [j', hv]
              have hti : L.length + t.val < ((L :: L2 :: rest2).take j.val).flatten.length := by
                rw [htake, List.length_append]; omega
              have hget := hall ⟨L.length + t.val, hti⟩
              have heq_pt : listCurve ((L :: L2 :: rest2).take j.val).flatten
                    ⟨L.length + t.val, hti⟩ =
                  listCurve ((L2 :: rest2).take j'.val).flatten t := by
                change ((L :: L2 :: rest2).take j.val).flatten[L.length + t.val]'hti =
                  ((L2 :: rest2).take j'.val).flatten[t.val]'t.isLt
                simp only [htake]
                rw [List.getElem_append_right (by omega)]
                congr 1; omega
              rwa [heq_pt] at hget
            · have heqL : (L2 :: rest2)[j'] = (L :: L2 :: rest2)[j] := by
                rcases j with ⟨v, hv⟩
                cases v with
                | zero => simp at hj0
                | succ m => rfl
              have hcur := discreteFrechet_eq_of_eq (hrest_hne _ (List.getElem_mem j'.isLt))
                (hne _ (List.getElem_mem j.isLt)) (by omega)
                (listCurve (L2 :: rest2)[j']) (listCurve (L :: L2 :: rest2)[j])
                (subcurve Q 0 ℓ (Nat.zero_le _) hℓ)
                (congrArg List.length heqL) (fun i _ _ ↦ by simp only [listCurve, heqL]; rfl)
              rw [hcur]; exact hmid
            · by_cases hlt : j'.val + 1 < (L2 :: rest2).length
              · have hlt' : j.val + 1 < (L :: L2 :: rest2).length := by
                  dsimp [j'] at hlt; simp only [List.length_cons] at hlt ⊢; omega
                simp only [hlt', ↓reduceDIte] at htail
                simp only [hlt, ↓reduceDIte]
                have hdrop : (L2 :: rest2).drop (j'.val + 1) =
                    (L :: L2 :: rest2).drop (j.val + 1) := by
                  rcases j with ⟨v, hv⟩
                  cases v with
                  | zero => simp at hj0
                  | succ m => rfl
                obtain ⟨ℓ', hℓ', hpos', hstep', hdf⟩ := htail
                refine ⟨ℓ', hℓ', hpos', hstep', ?_⟩
                have hcur := discreteFrechet_eq_of_eq
                  (flatten_length_pos ((L2 :: rest2).drop (j'.val + 1))
                    (by rw [ne_eq, List.drop_eq_nil_iff]; omega)
                    (fun M hM ↦ hrest_hne M (List.mem_of_mem_drop hM)))
                  (flatten_length_pos ((L :: L2 :: rest2).drop (j.val + 1))
                    (by rw [ne_eq, List.drop_eq_nil_iff]; omega)
                    (fun M hM ↦ hne M (List.mem_of_mem_drop hM)))
                  (by omega)
                  (listCurve ((L2 :: rest2).drop (j'.val + 1)).flatten)
                  (listCurve ((L :: L2 :: rest2).drop (j.val + 1)).flatten)
                  (subcurve Q ℓ' (k - 1) (by omega) (by omega))
                  (by rw [hdrop]) (fun i _ _ ↦ by simp only [listCurve, hdrop]; rfl)
                rw [hcur]; exact hdf
              · have hlt' : ¬ j.val + 1 < (L :: L2 :: rest2).length := by
                  dsimp [j'] at hlt; simp only [List.length_cons] at hlt ⊢; omega
                simp only [hlt', ↓reduceDIte] at htail
                simp only [hlt, ↓reduceDIte]
                exact htail

private lemma dist_pt2Tree_x (x1 x2 : ℝ) :
    dist (WithLp.toLp 2 ![x1, (0 : ℝ)] : Point2) (WithLp.toLp 2 ![x2, (0 : ℝ)] : Point2) =
      |x1 - x2| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- **Discrepancy Counterexample for the literal Section 2.2 DP index set** (`main.tex`
line 454, `arXiv:2404.04065`): For `P₁ = ((0, 0), (10, 0))`, `P₂ = ((10, 0), (20, 0))`, and
`Q = ((0, 0), (10, 0), (20, 0))` (`m = 2, k = 3`), the true distance `d_dF(P₁ · P₂, Q)` is `0`,
yet every candidate triple `(j, ℓ, ℓ')` allowed by the literal condition `ℓ' ∈ {ℓ, ℓ + 1} ∧
ℓ < ℓ' ≤ k` in line 454 (which forces `ℓ' = ℓ + 1`, forbidding shared query vertex `ℓ' = ℓ = 2`
across the boundary) yields objective value at least `10 > 0`. -/
theorem counterexample_tree_dp_typo :
    let p0 : Point2 := WithLp.toLp 2 ![(0 : ℝ), 0]
    let p10 : Point2 := WithLp.toLp 2 ![(10 : ℝ), 0]
    let p20 : Point2 := WithLp.toLp 2 ![(20 : ℝ), 0]
    let P1 : List Point2 := [p0, p10]
    let P2 : List Point2 := [p10, p20]
    let Q : Curve Point2 3 := ![p0, p10, p20]
    discreteFrechet (listCurve (P1 ++ P2)) Q (by simp [P1]) (by omega) = 0 ∧
    (∀ (j ℓ ℓ' : ℕ) (hℓ : ℓ < 3) (hℓ' : ℓ' < 3), j < 2 → ℓ < ℓ' →
      (if j = 0 then
        max (discreteFrechet (listCurve P1) (subcurve Q 0 ℓ (Nat.zero_le _) hℓ)
              (by simp [P1]) (by omega))
            (discreteFrechet (listCurve P2) (subcurve Q ℓ' 2 (by omega) (by omega))
              (by simp [P2]) (by omega))
       else
        max (discreteFrechet (listCurve P1) ![Q ⟨0, by omega⟩] (by simp [P1]) Nat.zero_lt_one)
            (discreteFrechet (listCurve P2) (subcurve Q 0 ℓ (Nat.zero_le _) hℓ)
              (by simp [P2]) (by omega))) ≥ 10) := by
  intro p0 p10 p20 P1 P2 Q
  have hd01 : dist p0 p10 = 10 := by dsimp [p0, p10]; rw [dist_pt2Tree_x]; norm_num
  have hd12 : dist p10 p20 = 10 := by dsimp [p10, p20]; rw [dist_pt2Tree_x]; norm_num
  constructor
  · apply le_antisymm _ (discreteFrechet_nonneg _ _ _ _)
    rw [discreteFrechet_append_le_iff P1 P2 (by simp [P1]) (by simp [P2]) (by omega) Q 0]
    refine ⟨1, 1, by omega, by omega, Or.inl rfl, ?_, ?_⟩
    · rw [discreteFrechet_le_iff _ _ _ _ le_rfl]
      refine ⟨[(⟨0, by simp [P1]⟩, ⟨0, by omega⟩), (⟨1, by simp [P1]⟩, ⟨1, by omega⟩)],
        isFrechetWalk_of_getElem (by simp) rfl rfl (fun i hi ↦ by
          have : i = 0 := by simp at hi; omega
          subst this; exact Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [P1, Q, listCurve, subcurve_apply]
    · rw [discreteFrechet_le_iff _ _ _ _ le_rfl]
      refine ⟨[(⟨0, by simp [P2]⟩, ⟨0, by omega⟩), (⟨1, by simp [P2]⟩, ⟨1, by omega⟩)],
        isFrechetWalk_of_getElem (by simp) rfl rfl (fun i hi ↦ by
          have : i = 0 := by simp at hi; omega
          subst this; exact Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [P2, Q, listCurve, subcurve_apply]
  · intro j ℓ ℓ' hℓ hℓ' hj hlt
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte]
      have hcases : (ℓ = 0 ∧ ℓ' = 1) ∨ (ℓ = 0 ∧ ℓ' = 2) ∨ (ℓ = 1 ∧ ℓ' = 2) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 := max_endpoints_le_discreteFrechet (listCurve P1)
          (subcurve Q 0 0 (Nat.zero_le _) hℓ) (by simp [P1]) (by omega)
        have h1' : dist p10 p0 ≤
            discreteFrechet (listCurve P1) (subcurve Q 0 0 (Nat.zero_le _) hℓ)
              (by simp [P1]) (by omega) := by
          simpa [P1, Q, listCurve, subcurve_apply] using (le_max_right _ _).trans h1
        rw [dist_comm] at h1'
        linarith [le_max_left (discreteFrechet (listCurve P1) (subcurve Q 0 0 (Nat.zero_le _) hℓ)
            (by simp [P1]) (by omega))
          (discreteFrechet (listCurve P2) (subcurve Q 1 2 (by omega) (by omega))
            (by simp [P2]) (by omega))]
      · have h1 := max_endpoints_le_discreteFrechet (listCurve P1)
          (subcurve Q 0 0 (Nat.zero_le _) hℓ) (by simp [P1]) (by omega)
        have h1' : dist p10 p0 ≤
            discreteFrechet (listCurve P1) (subcurve Q 0 0 (Nat.zero_le _) hℓ)
              (by simp [P1]) (by omega) := by
          simpa [P1, Q, listCurve, subcurve_apply] using (le_max_right _ _).trans h1
        rw [dist_comm] at h1'
        linarith [le_max_left (discreteFrechet (listCurve P1) (subcurve Q 0 0 (Nat.zero_le _) hℓ)
            (by simp [P1]) (by omega))
          (discreteFrechet (listCurve P2) (subcurve Q 2 2 (by omega) (by omega))
            (by simp [P2]) (by omega))]
      · have h2 := max_endpoints_le_discreteFrechet (listCurve P2)
          (subcurve Q 2 2 (by omega) (by omega)) (by simp [P2]) (by omega)
        have h2' : dist p10 p20 ≤
            discreteFrechet (listCurve P2) (subcurve Q 2 2 (by omega) (by omega))
              (by simp [P2]) (by omega) := by
          simpa [P2, Q, listCurve, subcurve_apply] using (le_max_left _ _).trans h2
        linarith [le_max_right (discreteFrechet (listCurve P1) (subcurve Q 0 1 (Nat.zero_le _) hℓ)
            (by simp [P1]) (by omega))
          (discreteFrechet (listCurve P2) (subcurve Q 2 2 (by omega) (by omega))
            (by simp [P2]) (by omega))]
    · simp only [hj0, ↓reduceIte]
      have h1 := max_endpoints_le_discreteFrechet (listCurve P1) ![Q ⟨0, by omega⟩]
        (by simp [P1]) Nat.zero_lt_one
      have h1' : dist p10 p0 ≤
          discreteFrechet (listCurve P1) ![Q ⟨0, by omega⟩] (by simp [P1]) Nat.zero_lt_one := by
        simpa [P1, Q, listCurve] using (le_max_right _ _).trans h1
      rw [dist_comm] at h1'
      linarith [le_max_left (discreteFrechet (listCurve P1) ![Q ⟨0, by omega⟩]
          (by simp [P1]) Nat.zero_lt_one)
        (discreteFrechet (listCurve P2) (subcurve Q 0 ℓ (Nat.zero_le _) hℓ)
          (by simp [P2]) (by omega))]

/-- Repaired bottom-up dynamic programming table over `m ≥ 1` subpaths and `k ≥ 1` query points:
given `segDist j l1 l2 h = d_dF(P_j, Q[l1..l2])`, `treeDP m k hm hk segDist j l1` computes the
exact distance `d_dF(P_j · ... · P_{m-1}, Q[l1..k-1])` together with its DP comparison count. -/
noncomputable def treeDP (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (segDist : (j : Fin m) → (l1 l2 : Fin k) → l1.val ≤ l2.val → ℝ) :
    (j : Fin m) → (l1 : Fin k) → ℝ
  | j, l1 =>
    if hlast : j.val + 1 < m then
      let next : Fin m := ⟨j.val + 1, hlast⟩
      let cands : Finset (Fin k × Fin k) :=
        (Finset.univ.product Finset.univ).filter fun p ↦
          l1.val ≤ p.1.val ∧ (p.2.val = p.1.val ∨ p.2.val = p.1.val + 1)
      have hne : cands.Nonempty := ⟨(l1, l1), by simp [cands]⟩
      cands.inf' hne fun p ↦
        if hle : l1.val ≤ p.1.val then
          max (segDist j l1 p.1 hle) (treeDP m k hm hk segDist next p.2)
        else 0
    else
      segDist j l1 ⟨k - 1, by omega⟩ (by dsimp; have := l1.isLt; omega)
termination_by j _ => m - 1 - j.val
decreasing_by omega

/-- Exactness of the repaired bottom-up DP `treeDP`: for every `j < m` and `l1 < k`,
`treeDP` equals `d_dF((Ps.drop j).flatten, Q[l1..k-1])`. -/
theorem treeDP_eq_discreteFrechet {X : Type*} [PseudoMetricSpace X]
    (Ps : List (List X)) (hPs : Ps ≠ []) (hne : ∀ L ∈ Ps, 0 < L.length)
    {k : ℕ} (hk : 1 ≤ k) (Q : Curve X k)
    (segDist : (j : Fin Ps.length) → (l1 l2 : Fin k) → l1.val ≤ l2.val → ℝ)
    (hseg : ∀ (j : Fin Ps.length) (l1 l2 : Fin k) (hle : l1.val ≤ l2.val),
      segDist j l1 l2 hle =
        discreteFrechet (listCurve Ps[j]) (subcurve Q l1.val l2.val hle l2.isLt)
          (hne Ps[j] (List.getElem_mem j.isLt)) (by omega))
    (j : Fin Ps.length) (l1 : Fin k) :
    treeDP Ps.length k (List.length_pos_of_ne_nil hPs) hk segDist j l1 =
      discreteFrechet (listCurve (Ps.drop j.val).flatten)
        (subcurve Q l1.val (k - 1) (by omega) (by omega))
        (flatten_length_pos (Ps.drop j.val)
          (by simp [List.drop_eq_nil_iff])
          (fun L hL ↦ hne L (List.mem_of_mem_drop hL))) (by omega) := by
  have hmain : ∀ d : ℕ, ∀ (j : Fin Ps.length) (l1 : Fin k), Ps.length - 1 - j.val = d →
      treeDP Ps.length k (List.length_pos_of_ne_nil hPs) hk segDist j l1 =
        discreteFrechet (listCurve (Ps.drop j.val).flatten)
          (subcurve Q l1.val (k - 1) (by omega) (by omega))
          (flatten_length_pos (Ps.drop j.val)
            (by simp [List.drop_eq_nil_iff])
            (fun L hL ↦ hne L (List.mem_of_mem_drop hL))) (by omega) := by
    intro d
    induction d with
    | zero =>
      intro j l1 hd
      have hlast : ¬ j.val + 1 < Ps.length := by omega
      conv_lhs => unfold treeDP
      simp only [hlast, ↓reduceDIte]
      rw [hseg j l1 ⟨k - 1, by omega⟩ (by dsimp; have := l1.isLt; omega)]
      have hdrop : Ps.drop j.val = [Ps[j]] := by
        rw [List.drop_eq_getElem_cons j.isLt, List.drop_eq_nil_of_le (by omega)]; rfl
      exact discreteFrechet_eq_of_eq (hne _ (List.getElem_mem j.isLt))
        (flatten_length_pos (Ps.drop j.val) (by simp [hdrop]) (fun L hL ↦ hne L
          (List.mem_of_mem_drop hL))) (by omega) _ _ _ (by simp [hdrop])
        (fun i h1' h2' ↦ by simp only [listCurve, hdrop, List.flatten_singleton]; rfl)
    | succ d ih =>
      intro j l1 hd
      have hlast : j.val + 1 < Ps.length := by omega
      conv_lhs => unfold treeDP
      simp only [hlast, ↓reduceDIte]
      have hdrop : (Ps.drop j.val).flatten = Ps[j] ++ (Ps.drop (j.val + 1)).flatten := by
        rw [List.drop_eq_getElem_cons j.isLt, List.flatten_cons]; rfl
      have hcur_eq := discreteFrechet_eq_of_eq
        (flatten_length_pos (Ps.drop j.val) (by simp [List.drop_eq_nil_iff])
          (fun L hL ↦ hne L (List.mem_of_mem_drop hL)))
        (by rw [List.length_append]; have := hne Ps[j] (List.getElem_mem j.isLt); omega) (by omega)
        (listCurve (Ps.drop j.val).flatten)
        (listCurve (Ps[j] ++ (Ps.drop (j.val + 1)).flatten))
        (subcurve Q l1.val (k - 1) (by omega) (by omega))
        (by rw [hdrop]) (fun i h1' h2' ↦ by simp only [listCurve, hdrop]; rfl)
      rw [hcur_eq]
      let next : Fin Ps.length := ⟨j.val + 1, hlast⟩
      let Qs := subcurve Q l1.val (k - 1) (by omega) (by omega)
      have hQs_pos : 0 < k - 1 - l1.val + 1 := by omega
      apply le_antisymm
      · -- `inf' ≤ dStar` via `discreteFrechet_append_le_iff`.
        have hle := (discreteFrechet_append_le_iff Ps[j] (Ps.drop (j.val + 1)).flatten
          (hne _ (List.getElem_mem j.isLt))
          (flatten_length_pos (Ps.drop (j.val + 1)) (by simp [List.drop_eq_nil_iff]; omega)
            (fun L hL ↦ hne L (List.mem_of_mem_drop hL)))
          hQs_pos Qs _).mp le_rfl
        obtain ⟨a, a', ha, ha', hstep, h1, h2⟩ := hle
        let p : Fin k × Fin k := (⟨l1.val + a, by omega⟩, ⟨l1.val + a', by omega⟩)
        have hp_mem : p ∈ (Finset.univ.product Finset.univ).filter fun p ↦
            l1.val ≤ p.1.val ∧ (p.2.val = p.1.val ∨ p.2.val = p.1.val + 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            by dsimp [p]; omega⟩
        refine (Finset.inf'_le _ hp_mem).trans ?_
        have hle1 : l1.val ≤ p.1.val := by dsimp [p]; omega
        simp only [hle1, ↓reduceDIte]
        rw [hseg j l1 p.1 hle1, ih next p.2 (by dsimp [next]; omega)]
        have heq1 : discreteFrechet (listCurve Ps[j]) (subcurve Q l1.val p.1.val hle1 p.1.isLt)
              (hne _ (List.getElem_mem j.isLt)) (by omega) =
            discreteFrechet (listCurve Ps[j]) (subcurve Qs 0 a (Nat.zero_le _) ha)
              (hne _ (List.getElem_mem j.isLt)) (by omega) :=
          discreteFrechet_right_eq_of_eq _ (by omega) (by omega) _ _ _ (by dsimp [p]; omega)
            (fun i h1' h2' ↦ by simp only [subcurve_apply, Qs, Nat.zero_add])
        have heq2 : discreteFrechet (listCurve (Ps.drop next.val).flatten)
              (subcurve Q p.2.val (k - 1) (by omega) (by omega))
              (flatten_length_pos (Ps.drop next.val) (by simp [List.drop_eq_nil_iff])
                (fun L hL ↦ hne L (List.mem_of_mem_drop hL))) (by omega) =
            discreteFrechet (listCurve (Ps.drop (j.val + 1)).flatten)
              (subcurve Qs a' (k - 1 - l1.val + 1 - 1) (by omega) (by omega))
              (flatten_length_pos (Ps.drop (j.val + 1)) (by simp [List.drop_eq_nil_iff]; omega)
                (fun L hL ↦ hne L (List.mem_of_mem_drop hL))) (by omega) :=
          discreteFrechet_right_eq_of_eq _ (by omega) (by omega) _ _ _ (by dsimp [p]; omega)
            (fun i h1' h2' ↦ by
              simp only [subcurve_apply, Qs, p]; congr 1; exact Fin.ext (by dsimp; omega))
        rw [heq1, heq2]; exact max_le h1 h2
      · -- `dStar ≤ inf'`: every candidate `(p.1, p.2)` yields a valid concatenated walk.
        apply Finset.le_inf'; intro p hp
        obtain ⟨_, hle1, hstep⟩ := Finset.mem_filter.mp hp
        simp only [hle1, ↓reduceDIte]
        rw [hseg j l1 p.1 hle1, ih next p.2 (by dsimp [next]; omega)]
        rw [discreteFrechet_append_le_iff Ps[j] (Ps.drop (j.val + 1)).flatten
          (hne _ (List.getElem_mem j.isLt))
          (flatten_length_pos (Ps.drop (j.val + 1)) (by simp [List.drop_eq_nil_iff]; omega)
            (fun L hL ↦ hne L (List.mem_of_mem_drop hL)))
          hQs_pos Qs]
        refine ⟨p.1.val - l1.val, p.2.val - l1.val, by omega, by omega, by omega, ?_, ?_⟩
        · have heq1 : discreteFrechet (listCurve Ps[j])
                (subcurve Qs 0 (p.1.val - l1.val) (Nat.zero_le _) (by omega))
                (hne _ (List.getElem_mem j.isLt)) (by omega) =
              discreteFrechet (listCurve Ps[j]) (subcurve Q l1.val p.1.val hle1 p.1.isLt)
                (hne _ (List.getElem_mem j.isLt)) (by omega) :=
            discreteFrechet_right_eq_of_eq _ (by omega) (by omega) _ _ _ (by omega)
              (fun i h1' h2' ↦ by simp only [subcurve_apply, Qs, Nat.zero_add])
          rw [heq1]; exact le_max_left _ _
        · have heq2 : discreteFrechet (listCurve (Ps.drop (j.val + 1)).flatten)
                (subcurve Qs (p.2.val - l1.val) (k - 1 - l1.val + 1 - 1) (by omega) (by omega))
                (flatten_length_pos (Ps.drop (j.val + 1)) (by simp [List.drop_eq_nil_iff]; omega)
                  (fun L hL ↦ hne L (List.mem_of_mem_drop hL))) (by omega) =
              discreteFrechet (listCurve (Ps.drop next.val).flatten)
                (subcurve Q p.2.val (k - 1) (by omega) (by omega))
                (flatten_length_pos (Ps.drop next.val) (by simp [List.drop_eq_nil_iff])
                  (fun L hL ↦ hne L (List.mem_of_mem_drop hL))) (by omega) :=
            discreteFrechet_right_eq_of_eq _ (by omega) (by omega) _ _ _ (by omega)
              (fun i h1' h2' ↦ by
                simp only [subcurve_apply, Qs]; congr 1; exact Fin.ext (by dsimp; omega))
          rw [heq2]; exact le_max_right _ _
  exact hmain (Ps.length - 1 - j.val) j l1 rfl


end Papers.arxiv_2404_04065
