module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v8),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_00422.Valadier

import Mathlib.Topology.MetricSpace.Basic

/-!
# Deterministic Valadier Recovery Sequences for Bounded and Binary Young Measures

This module constructs deterministic discrete step graph functions `stepGraphFunction (m n) (u n)`
converging narrowly to any prescribed bounded Young measure
`ν : BoundedYoungMeasure ℝ unitMeasure R` along any diverging mesh size `m n → ∞`.

## Main declarations

- `Papers.arxiv_2408_00422.exists_stepGraphFunction_tendstoNarrowly_of_bounded`: deterministic
  recovery sequence `u : ∀ n, Fin (m n) → ℝ` with `|u n i| ≤ R` whose Dirac Young measures
  converge narrowly to `ν`.
- `Papers.arxiv_2408_00422.exists_stepGraphFunction_tendsto_boundedYoungMeasure`: topological
  convergence statement in `BoundedYoungMeasure ℝ unitMeasure R`.

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v8`), Section 6.1.2, proof of Theorem `\label{thm: dirichlet gamma convergence}`
(invoking Valadier's narrow density theorem `\cite[Proposition 8]{valadier1990young}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2408_00422

section BinsAndMacroBlocks

private noncomputable def valBin (R : ℝ) (L : ℕ) (q : Fin L) : Set ℝ :=
  let a := -R + (q.val : ℝ) * (2 * R / (L : ℝ))
  let b := -R + ((q.val : ℝ) + 1) * (2 * R / (L : ℝ))
  if q.val + 1 = L then Set.Icc a R else Set.Ico a b

private noncomputable def valMid (R : ℝ) (L : ℕ) (q : Fin L) : ℝ :=
  -R + ((q.val : ℝ) + 1 / 2) * (2 * R / (L : ℝ))

private lemma measurableSet_valBin (R : ℝ) (L : ℕ) (q : Fin L) : MeasurableSet (valBin R L q) := by
  unfold valBin
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

private lemma valMid_mem_Icc {R : ℝ} (hR : 0 ≤ R) {L : ℕ} (hL : 0 < L) (q : Fin L) :
    valMid R L q ∈ Set.Icc (-R) R := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hq_hi : (q.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast q.isLt
  have h1 : 0 ≤ ((q.val : ℝ) + 1 / 2) * (2 * R / (L : ℝ)) := by positivity
  have h2 : ((q.val : ℝ) + 1 / 2) * (2 * R / (L : ℝ)) ≤ 2 * R := by
    calc ((q.val : ℝ) + 1 / 2) * (2 * R / (L : ℝ))
        ≤ (L : ℝ) * (2 * R / (L : ℝ)) := by gcongr; linarith
      _ = 2 * R := by field_simp [hL_pos.ne']
  unfold valMid
  exact ⟨by linarith, by linarith⟩

private lemma disjoint_valBin_of_lt {R : ℝ} (hR : 0 ≤ R) {L : ℕ} (hL : 0 < L) {q₁ q₂ : Fin L}
    (hlt : q₁.val < q₂.val) : Disjoint (valBin R L q₁) (valBin R L q₂) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hstep_nn : 0 ≤ 2 * R / (L : ℝ) := by positivity
  refine Set.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
  have hne_last : q₁.val + 1 ≠ L := by omega
  unfold valBin at hs₁ hs₂
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_last)] at hs₁
  have hq_le : (q₁.val : ℝ) + 1 ≤ (q₂.val : ℝ) := by exact_mod_cast hlt
  have hbound : -R + ((q₁.val : ℝ) + 1) * (2 * R / (L : ℝ)) ≤
      -R + (q₂.val : ℝ) * (2 * R / (L : ℝ)) := by gcongr
  split_ifs at hs₂
  · linarith [hs₁.2, hs₂.1]
  · linarith [hs₁.2, hs₂.1]

private lemma pairwise_disjoint_valBin {R : ℝ} (hR : 0 ≤ R) {L : ℕ} (hL : 0 < L) :
    Pairwise (Disjoint on valBin R L) := fun q₁ q₂ hne ↦ by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact disjoint_valBin_of_lt hR hL hlt
  · exact (disjoint_valBin_of_lt hR hL hlt).symm

private lemma iUnion_valBin_eq_Icc {R : ℝ} (hR : 0 ≤ R) {L : ℕ} (hL : 0 < L) :
    (⋃ q : Fin L, valBin R L q) = Set.Icc (-R) R := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun q s hs ↦ ?_
    have hq_hi : (q.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast q.isLt
    have hlo : -R ≤ -R + (q.val : ℝ) * (2 * R / (L : ℝ)) := by
      have : 0 ≤ (q.val : ℝ) * (2 * R / (L : ℝ)) := by positivity
      linarith
    have hhi : -R + ((q.val : ℝ) + 1) * (2 * R / (L : ℝ)) ≤ R := by
      have h1 : ((q.val : ℝ) + 1) * (2 * R / (L : ℝ)) ≤ (L : ℝ) * (2 * R / (L : ℝ)) := by
        gcongr
      have h2 : (L : ℝ) * (2 * R / (L : ℝ)) = 2 * R := by field_simp [hL_pos.ne']
      linarith
    unfold valBin at hs
    split_ifs at hs
    · exact ⟨hlo.trans hs.1, hs.2⟩
    · exact ⟨hlo.trans hs.1, hs.2.le.trans hhi⟩
  · intro s ⟨hs_lo, hs_hi⟩
    by_cases hR0 : R = 0
    · subst hR0
      have hs0 : s = 0 := by linarith
      subst hs0
      refine Set.mem_iUnion.mpr ⟨⟨L - 1, Nat.sub_lt hL zero_lt_one⟩, ?_⟩
      unfold valBin
      have hlast : L - 1 + 1 = L := Nat.sub_add_cancel hL
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlast h)]
      simp
    · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
      have hnum_nn : 0 ≤ ((s + R) / (2 * R)) * (L : ℝ) :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg _)
      set k : ℕ := min (L - 1) ⌊((s + R) / (2 * R)) * (L : ℝ)⌋₊
      have hk_lt : k < L := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hL zero_lt_one)
      refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
      unfold valBin
      have hfloor_le : (⌊((s + R) / (2 * R)) * (L : ℝ)⌋₊ : ℝ) ≤
          ((s + R) / (2 * R)) * (L : ℝ) := Nat.floor_le hnum_nn
      have hlo : -R + (k : ℝ) * (2 * R / (L : ℝ)) ≤ s := by
        have hk_le : (k : ℝ) ≤ (⌊((s + R) / (2 * R)) * (L : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast min_le_right _ _
        have h1 : (k : ℝ) * (2 * R / (L : ℝ)) ≤ (((s + R) / (2 * R)) * (L : ℝ)) *
            (2 * R / (L : ℝ)) := by
          gcongr; exact hk_le.trans hfloor_le
        have h2 : (((s + R) / (2 * R)) * (L : ℝ)) * (2 * R / (L : ℝ)) = s + R := by
          field_simp [hR_pos.ne', hL_pos.ne']
        linarith
      split_ifs with hlast
      · exact ⟨hlo, hs_hi⟩
      · have hmin_ne : k ≠ L - 1 := by
          intro hk_eq
          apply hlast
          change k + 1 = L
          rw [hk_eq]
          exact Nat.sub_add_cancel hL
        have hfloor_lt : ⌊((s + R) / (2 * R)) * (L : ℝ)⌋₊ < L - 1 := by
          by_contra! hge
          exact hmin_ne (min_eq_left hge)
        have hk_eq : k = ⌊((s + R) / (2 * R)) * (L : ℝ)⌋₊ := min_eq_right hfloor_lt.le
        have hlt_floor : ((s + R) / (2 * R)) * (L : ℝ) < (k : ℝ) + 1 := by
          rw [hk_eq]
          exact Nat.lt_floor_add_one _
        have h1 : (((s + R) / (2 * R)) * (L : ℝ)) * (2 * R / (L : ℝ)) <
            ((k : ℝ) + 1) * (2 * R / (L : ℝ)) :=
          mul_lt_mul_of_pos_right hlt_floor (div_pos (by positivity) hL_pos)
        have h2 : (((s + R) / (2 * R)) * (L : ℝ)) * (2 * R / (L : ℝ)) = s + R := by
          field_simp [hR_pos.ne', hL_pos.ne']
        exact ⟨hlo, by linarith⟩

private lemma abs_sub_valMid_le {R : ℝ} (_hR : 0 ≤ R) {L : ℕ} (hL : 0 < L) (q : Fin L) {s : ℝ}
    (hs : s ∈ valBin R L q) : |s - valMid R L q| ≤ R / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  unfold valBin at hs
  unfold valMid
  have hmid : ((q.val : ℝ) + 1 / 2) * (2 * R / (L : ℝ)) =
      (q.val : ℝ) * (2 * R / (L : ℝ)) + R / (L : ℝ) := by ring
  have hhi_eq : ((q.val : ℝ) + 1) * (2 * R / (L : ℝ)) =
      (q.val : ℝ) * (2 * R / (L : ℝ)) + 2 * (R / (L : ℝ)) := by ring
  split_ifs at hs with hlast
  · have hR_eq : R = -R + ((q.val : ℝ) + 1) * (2 * R / (L : ℝ)) := by
      have hq' : ((q.val : ℝ) + 1) = (L : ℝ) := by exact_mod_cast hlast
      rw [hq']
      field_simp [hL_pos.ne']
      ring
    rw [hmid, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · rw [hmid, abs_le]
    constructor <;> linarith [hs.1, hs.2, hhi_eq]

private def macroStart (M n p : ℕ) : ℕ := (p * n) / M

private def macroLen (M n : ℕ) (p : Fin M) : ℕ :=
  macroStart M n (p.val + 1) - macroStart M n p.val

private def macroBlock (M n : ℕ) (p : Fin M) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    macroStart M n p.val ≤ i.val ∧ i.val < macroStart M n (p.val + 1)

private lemma macroStart_mono {M n : ℕ} {a b : ℕ} (hab : a ≤ b) :
    macroStart M n a ≤ macroStart M n b :=
  Nat.div_le_div_right (Nat.mul_le_mul_right n hab)

private lemma card_macroBlock {M n : ℕ} (hM : 0 < M) (p : Fin M) :
    (macroBlock M n p).card = macroLen M n p := by
  have htop : macroStart M n (p.val + 1) ≤ n := by
    calc macroStart M n (p.val + 1) ≤ macroStart M n M := macroStart_mono p.isLt
      _ = n := by simp [macroStart, Nat.mul_div_right _ hM]
  have hbij : (macroBlock M n p).card =
      (Finset.Ico (macroStart M n p.val) (macroStart M n (p.val + 1))).card := by
    refine Finset.card_nbij (fun i ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ?_)
    · exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
    · obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      exact ⟨⟨j, hj2.trans_le htop⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩, rfl⟩
  rw [hbij, Nat.card_Ico, macroLen]

private lemma macroLen_sub_div_abs_le {M n : ℕ} (hM : 0 < M) (p : Fin M) :
    |(macroLen M n p : ℝ) - (n : ℝ) / (M : ℝ)| ≤ 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hle : macroStart M n p.val ≤ macroStart M n (p.val + 1) :=
    macroStart_mono (Nat.le_succ p.val)
  have hcast : (macroLen M n p : ℝ) =
      (macroStart M n (p.val + 1) : ℝ) - (macroStart M n p.val : ℝ) := by
    rw [macroLen, Nat.cast_sub hle]
  have hb : ∀ q : ℕ, (q * n : ℝ) / (M : ℝ) - 1 < (macroStart M n q : ℝ) ∧
      (macroStart M n q : ℝ) ≤ (q * n : ℝ) / (M : ℝ) := fun q ↦ by
    have h1 : macroStart M n q * M ≤ q * n := Nat.div_mul_le_self (q * n) M
    have h2 : q * n < (macroStart M n q + 1) * M := by
      have hdm := Nat.div_add_mod (q * n) M
      have hm := Nat.mod_lt (q * n) hM
      have hmq : macroStart M n q = q * n / M := rfl
      rw [hmq]
      nlinarith
    have h1r : (macroStart M n q : ℝ) * (M : ℝ) ≤ (q : ℝ) * (n : ℝ) := by exact_mod_cast h1
    have h2r : (q : ℝ) * (n : ℝ) < ((macroStart M n q : ℝ) + 1) * (M : ℝ) := by exact_mod_cast h2
    exact ⟨by rw [div_sub_one hM_pos.ne', div_lt_iff₀ hM_pos]; linarith,
      (le_div_iff₀ hM_pos).mpr h1r⟩
  obtain ⟨ha1, ha2⟩ := hb p.val
  obtain ⟨hb1, hb2⟩ := hb (p.val + 1)
  push_cast at hb1 hb2
  have heq : ((p.val : ℝ) + 1) * (n : ℝ) / (M : ℝ) - (p.val : ℝ) * (n : ℝ) / (M : ℝ) =
      (n : ℝ) / (M : ℝ) := by ring
  rw [hcast, abs_le]
  constructor <;> linarith

private lemma exists_unique_macroBlock {M n : ℕ} (hM : 0 < M) (i : Fin n) :
    ∃! p : Fin M, i ∈ macroBlock M n p := by
  have hrec : ∀ m : ℕ, m ≤ M → i.val < macroStart M n m →
      ∃ p : ℕ, p < m ∧ macroStart M n p ≤ i.val ∧ i.val < macroStart M n (p + 1) := by
    intro m
    induction m with
    | zero =>
      intro _ hi
      simp [macroStart] at hi
    | succ m ih =>
      intro hm hi
      by_cases hlt : i.val < macroStart M n m
      · obtain ⟨p, hpm, h1, h2⟩ := ih (Nat.le_of_succ_le hm) hlt
        exact ⟨p, Nat.lt_succ_of_lt hpm, h1, h2⟩
      · exact ⟨m, Nat.lt_succ_self m, not_lt.mp hlt, hi⟩
  have htop : i.val < macroStart M n M := by
    simp [macroStart, Nat.mul_div_right _ hM]
  obtain ⟨p, hpM, hp1, hp2⟩ := hrec M le_rfl htop
  refine ⟨⟨p, hpM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hp2⟩, ?_⟩
  intro q hq
  obtain ⟨hq1, hq2⟩ := (Finset.mem_filter.mp hq).2
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := macroStart_mono (M := M) (n := n) (Nat.succ_le_of_lt h)
    linarith
  · have := macroStart_mono (M := M) (n := n) (Nat.succ_le_of_lt h)
    linarith

private noncomputable def macroBlockOf {M n : ℕ} (hM : 0 < M) (i : Fin n) : Fin M :=
  Classical.choose (exists_unique_macroBlock hM i).exists

private lemma mem_macroBlockOf {M n : ℕ} (hM : 0 < M) (i : Fin n) :
    i ∈ macroBlock M n (macroBlockOf hM i) :=
  Classical.choose_spec (exists_unique_macroBlock hM i).exists

private lemma macroBlockOf_eq_iff {M n : ℕ} (hM : 0 < M) {i : Fin n} {p : Fin M} :
    macroBlockOf hM i = p ↔ i ∈ macroBlock M n p :=
  ⟨fun h ↦ h ▸ mem_macroBlockOf hM i,
    fun h ↦ (exists_unique_macroBlock hM i).unique (mem_macroBlockOf hM i) h⟩

private lemma unitMeasure_symmDiff_macroUnion_le {M n : ℕ} (hM : 0 < M) (hn : 0 < n)
    (p : Fin M) :
    unitMeasure (symmDiff (stepInterval M p) (⋃ i ∈ macroBlock M n p, stepInterval n i)) ≤
      ENNReal.ofReal (2 / (n : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let U : Set ℝ := ⋃ i ∈ macroBlock M n p, stepInterval n i
  have hstart_le : ∀ q : ℕ, (q : ℝ) / (M : ℝ) - 1 / (n : ℝ) <
      (macroStart M n q : ℝ) / (n : ℝ) ∧
      (macroStart M n q : ℝ) / (n : ℝ) ≤ (q : ℝ) / (M : ℝ) := fun q ↦ by
    have h1 : macroStart M n q * M ≤ q * n := Nat.div_mul_le_self (q * n) M
    have h2 : q * n < (macroStart M n q + 1) * M := by
      have hdm := Nat.div_add_mod (q * n) M
      have hm := Nat.mod_lt (q * n) hM
      have hmq : macroStart M n q = q * n / M := rfl
      rw [hmq]
      nlinarith
    have h1r : (macroStart M n q : ℝ) * (M : ℝ) ≤ (q : ℝ) * (n : ℝ) := by exact_mod_cast h1
    have h2r : (q : ℝ) * (n : ℝ) < ((macroStart M n q : ℝ) + 1) * (M : ℝ) := by exact_mod_cast h2
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hM_pos]
      have hlt : (q : ℝ) < (macroStart M n q : ℝ) * (M : ℝ) / (n : ℝ) + (M : ℝ) / (n : ℝ) := by
        rw [← add_div, lt_div_iff₀ hn_pos]
        linarith
      linarith [show ((macroStart M n q : ℝ) / (n : ℝ) + 1 / (n : ℝ)) * (M : ℝ) =
        (macroStart M n q : ℝ) * (M : ℝ) / (n : ℝ) + (M : ℝ) / (n : ℝ) by ring]
    · rw [div_le_div_iff₀ hn_pos hM_pos]
      exact h1r
  obtain ⟨hs0_lo, hs0_hi⟩ := hstart_le p.val
  obtain ⟨hs1_lo, hs1_hi⟩ := hstart_le (p.val + 1)
  push_cast at hs1_lo hs1_hi
  have hstep_bounds : ∀ {m : ℕ} (k : Fin m) {x : ℝ}, x ∈ stepInterval m k →
      (k.val : ℝ) / (m : ℝ) ≤ x ∧ x < ((k.val : ℝ) + 1) / (m : ℝ) := by
    intro m k x hx
    rw [stepInterval_def] at hx
    split_ifs at hx with hk0
    · rw [hk0, Nat.cast_zero, zero_div, zero_add, one_div]
      rw [one_div] at hx
      exact ⟨hx.1.le, hx.2⟩
    · exact hx
  have hsub : symmDiff (stepInterval M p) U ∩ unitOpenInterval ⊆
      Set.Icc ((p.val : ℝ) / (M : ℝ) - 1 / (n : ℝ)) ((p.val : ℝ) / (M : ℝ)) ∪
        Set.Icc (((p.val : ℝ) + 1) / (M : ℝ) - 1 / (n : ℝ))
          (((p.val : ℝ) + 1) / (M : ℝ)) := by
    intro x ⟨hsd, hx01⟩
    have hx_mem := hx01
    rw [← iUnion_stepInterval_eq_unitOpenInterval hn, Set.mem_iUnion] at hx_mem
    obtain ⟨i, hxi⟩ := hx_mem
    obtain ⟨hi_lo, hi_hi⟩ := hstep_bounds i hxi
    rcases hsd with ⟨hxM, hxU⟩ | ⟨hxU, hxM⟩
    · obtain ⟨hp_lo, hp_hi⟩ := hstep_bounds p hxM
      have hi_not : ¬(macroStart M n p.val ≤ i.val ∧ i.val < macroStart M n (p.val + 1)) := by
        intro hmem
        exact hxU (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩) hxi)
      rcases lt_or_ge i.val (macroStart M n p.val) with hilt | hige
      · have hilt1 : (i.val : ℝ) + 1 ≤ (macroStart M n p.val : ℝ) := by exact_mod_cast hilt
        have hxlt : x < (p.val : ℝ) / (M : ℝ) := by
          calc x < ((i.val : ℝ) + 1) / (n : ℝ) := hi_hi
            _ ≤ (macroStart M n p.val : ℝ) / (n : ℝ) :=
                div_le_div_of_nonneg_right hilt1 hn_pos.le
            _ ≤ (p.val : ℝ) / (M : ℝ) := hs0_hi
        exact False.elim (hxlt.not_ge hp_lo)
      · have hge' : macroStart M n (p.val + 1) ≤ i.val := by omega
        have hger : (macroStart M n (p.val + 1) : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hge'
        have hxge : ((p.val : ℝ) + 1) / (M : ℝ) - 1 / (n : ℝ) < x := by
          calc ((p.val : ℝ) + 1) / (M : ℝ) - 1 / (n : ℝ)
              < (macroStart M n (p.val + 1) : ℝ) / (n : ℝ) := hs1_lo
            _ ≤ (i.val : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hger hn_pos.le
            _ ≤ x := hi_lo
        exact Or.inr ⟨hxge.le, hp_hi.le⟩
    · rcases Set.mem_iUnion₂.mp hxU with ⟨j, hj, hxj⟩
      obtain ⟨hj_lo, hj_hi⟩ := hstep_bounds j hxj
      obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
      have hj1r : (macroStart M n p.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj1
      have hj2r : ((j.val : ℝ) + 1) ≤ (macroStart M n (p.val + 1) : ℝ) := by exact_mod_cast hj2
      have hx_lo : (p.val : ℝ) / (M : ℝ) - 1 / (n : ℝ) < x := by
        calc (p.val : ℝ) / (M : ℝ) - 1 / (n : ℝ)
            < (macroStart M n p.val : ℝ) / (n : ℝ) := hs0_lo
          _ ≤ (j.val : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hj1r hn_pos.le
          _ ≤ x := hj_lo
      have hx_hi : x < ((p.val : ℝ) + 1) / (M : ℝ) := by
        calc x < ((j.val : ℝ) + 1) / (n : ℝ) := hj_hi
          _ ≤ (macroStart M n (p.val + 1) : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right hj2r hn_pos.le
          _ ≤ ((p.val : ℝ) + 1) / (M : ℝ) := hs1_hi
      have hx_lt_p : x < (p.val : ℝ) / (M : ℝ) := by
        by_contra! hp_lo
        apply hxM
        rw [stepInterval_def]
        split_ifs with hp0
        · exact ⟨hx01.1, by simpa [hp0] using hx_hi⟩
        · exact ⟨hp_lo, hx_hi⟩
      exact Or.inl ⟨hx_lo.le, hx_lt_p.le⟩
  have h1 : unitMeasure (symmDiff (stepInterval M p) U) =
      volume (symmDiff (stepInterval M p) U ∩ unitOpenInterval) := by
    rw [unitMeasure_def, unitOpenInterval_def, Measure.restrict_apply' measurableSet_Ioo]
  rw [h1]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc]
  have heq1 : (p.val : ℝ) / (M : ℝ) - ((p.val : ℝ) / (M : ℝ) - 1 / (n : ℝ)) = 1 / (n : ℝ) := by
    ring
  have heq2 : ((p.val : ℝ) + 1) / (M : ℝ) - (((p.val : ℝ) + 1) / (M : ℝ) - 1 / (n : ℝ)) =
      1 / (n : ℝ) := by
    ring
  rw [heq1, heq2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : 1 / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) := by ring
  exact hsum.le

end BinsAndMacroBlocks

section QuantileAllocation

private noncomputable def cumCnt {L : ℕ} (r : Fin L → ℝ) (len : ℕ) (j : ℕ) : ℕ :=
  ⌊(∑ q : Fin L with q.val < j, r q) * (len : ℝ)⌋₊

private lemma cumCnt_zero {L : ℕ} (r : Fin L → ℝ) (len : ℕ) : cumCnt r len 0 = 0 := by
  simp [cumCnt]

private lemma cumCnt_top {L : ℕ} (r : Fin L → ℝ) (hr_sum : ∑ q : Fin L, r q = 1) (len : ℕ) :
    cumCnt r len L = len := by
  have hfilt : (Finset.univ.filter fun q : Fin L ↦ q.val < L) = Finset.univ := by
    ext q
    simp
  rw [cumCnt, hfilt, hr_sum, one_mul, Nat.floor_natCast]

private lemma cumCnt_mono {L : ℕ} {r : Fin L → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (len : ℕ)
    {a b : ℕ} (hab : a ≤ b) : cumCnt r len a ≤ cumCnt r len b := by
  refine Nat.floor_mono ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ ↦ hr_nn q)
  intro q hq
  rw [Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, hq.2.trans_le hab⟩

private lemma cumCnt_succ_sub_abs_le {L : ℕ} {r : Fin L → ℝ} (hr_nn : ∀ q, 0 ≤ r q)
    (len : ℕ) (q : Fin L) :
    |((cumCnt r len (q.val + 1) - cumCnt r len q.val : ℕ) : ℝ) - r q * (len : ℝ)| ≤ 1 := by
  have hmono : cumCnt r len q.val ≤ cumCnt r len (q.val + 1) :=
    cumCnt_mono hr_nn len (Nat.le_succ q.val)
  have hcast : ((cumCnt r len (q.val + 1) - cumCnt r len q.val : ℕ) : ℝ) =
      (cumCnt r len (q.val + 1) : ℝ) - (cumCnt r len q.val : ℝ) := Nat.cast_sub hmono
  have hS : ∀ j : ℕ, 0 ≤ (∑ a : Fin L with a.val < j, r a) * (len : ℝ) := fun j ↦
    mul_nonneg (Finset.sum_nonneg fun a _ ↦ hr_nn a) (Nat.cast_nonneg _)
  have hfloor : ∀ j : ℕ, (∑ a : Fin L with a.val < j, r a) * (len : ℝ) - 1 <
      (cumCnt r len j : ℝ) ∧ (cumCnt r len j : ℝ) ≤
      (∑ a : Fin L with a.val < j, r a) * (len : ℝ) := fun j ↦ by
    dsimp only [cumCnt]
    exact ⟨by linarith [Nat.lt_floor_add_one ((∑ a : Fin L with a.val < j, r a) * (len : ℝ))],
      Nat.floor_le (hS j)⟩
  have hdiff_S : (∑ a : Fin L with a.val < q.val + 1, r a) -
      (∑ a : Fin L with a.val < q.val, r a) = r q := by
    have hsplit : (Finset.univ.filter fun a : Fin L ↦ a.val < q.val + 1) =
        insert q (Finset.univ.filter fun a : Fin L ↦ a.val < q.val) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : q ∉ Finset.univ.filter (fun a : Fin L ↦ a.val < q.val) := by
      simp
    rw [hsplit, Finset.sum_insert hnot]
    ring
  obtain ⟨ha1, ha2⟩ := hfloor q.val
  obtain ⟨hb1, hb2⟩ := hfloor (q.val + 1)
  have hdiff_mul : (∑ a : Fin L with a.val < q.val + 1, r a) * (len : ℝ) -
      (∑ a : Fin L with a.val < q.val, r a) * (len : ℝ) = r q * (len : ℝ) := by
    rw [← sub_mul, hdiff_S]
  rw [hcast, abs_le]
  constructor <;> linarith

private lemma exists_unique_cumCnt_bin {L : ℕ} {r : Fin L → ℝ} (hr_nn : ∀ q, 0 ≤ r q)
    (hr_sum : ∑ q : Fin L, r q = 1) {len idx : ℕ} (hidx : idx < len) :
    ∃! q : Fin L, cumCnt r len q.val ≤ idx ∧ idx < cumCnt r len (q.val + 1) := by
  have hrec : ∀ m : ℕ, m ≤ L → idx < cumCnt r len m →
      ∃ q : ℕ, q < m ∧ cumCnt r len q ≤ idx ∧ idx < cumCnt r len (q + 1) := by
    intro m
    induction m with
    | zero =>
      intro _ hi
      rw [cumCnt_zero] at hi
      omega
    | succ m ih =>
      intro hm hi
      by_cases hlt : idx < cumCnt r len m
      · obtain ⟨q, hqm, h1, h2⟩ := ih (Nat.le_of_succ_le hm) hlt
        exact ⟨q, Nat.lt_succ_of_lt hqm, h1, h2⟩
      · exact ⟨m, Nat.lt_succ_self m, not_lt.mp hlt, hi⟩
  have htop : idx < cumCnt r len L := by rwa [cumCnt_top r hr_sum len]
  obtain ⟨q, hqL, hq1, hq2⟩ := hrec L le_rfl htop
  refine ⟨⟨q, hqL⟩, ⟨hq1, hq2⟩, ?_⟩
  intro q' ⟨hq'1, hq'2⟩
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : cumCnt r len (q'.val + 1) ≤ cumCnt r len q := cumCnt_mono hr_nn len h
    have : idx < cumCnt r len q := hq'2.trans_le hle
    exact (not_lt_of_ge hq1) this
  · have hle : cumCnt r len (q + 1) ≤ cumCnt r len q'.val := cumCnt_mono hr_nn len h
    have : idx < cumCnt r len q'.val := hq2.trans_le hle
    exact (not_lt_of_ge hq'1) this

private noncomputable def allocBin {L : ℕ} (r : Fin L → ℝ) (hr_nn : ∀ q, 0 ≤ r q)
    (hr_sum : ∑ q : Fin L, r q = 1) (len idx : ℕ) (hidx : idx < len) : Fin L :=
  Classical.choose (exists_unique_cumCnt_bin hr_nn hr_sum hidx).exists

private lemma allocBin_eq_iff {L : ℕ} {r : Fin L → ℝ} (hr_nn : ∀ q, 0 ≤ r q)
    (hr_sum : ∑ q : Fin L, r q = 1) {len idx : ℕ} (hidx : idx < len) (q : Fin L) :
    allocBin r hr_nn hr_sum len idx hidx = q ↔
      cumCnt r len q.val ≤ idx ∧ idx < cumCnt r len (q.val + 1) := by
  have hspec := Classical.choose_spec (exists_unique_cumCnt_bin hr_nn hr_sum hidx).exists
  constructor
  · intro h; rwa [← h]
  · intro hq
    exact (exists_unique_cumCnt_bin hr_nn hr_sum hidx).unique hspec hq

private lemma card_allocBin_eq {L : ℕ} {r : Fin L → ℝ} (hr_nn : ∀ q, 0 ≤ r q)
    (hr_sum : ∑ q : Fin L, r q = 1) (len : ℕ) (q : Fin L) :
    (Finset.univ.filter fun idx : Fin len ↦
      allocBin r hr_nn hr_sum len idx.val idx.isLt = q).card =
      cumCnt r len (q.val + 1) - cumCnt r len q.val := by
  have htop : cumCnt r len (q.val + 1) ≤ len := by
    calc cumCnt r len (q.val + 1) ≤ cumCnt r len L := cumCnt_mono hr_nn len q.isLt
      _ = len := cumCnt_top r hr_sum len
  have hbij : (Finset.univ.filter fun idx : Fin len ↦
      allocBin r hr_nn hr_sum len idx.val idx.isLt = q).card =
      (Finset.Ico (cumCnt r len q.val) (cumCnt r len (q.val + 1))).card := by
    refine Finset.card_nbij (fun idx ↦ idx.val) (fun idx hidx ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
    · exact Finset.mem_Ico.mpr
        ((allocBin_eq_iff hr_nn hr_sum idx.isLt q).mp (Finset.mem_filter.mp hidx).2)
    · obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      have hj_lt : j < len := hj2.trans_le htop
      refine ⟨⟨j, hj_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (allocBin_eq_iff hr_nn hr_sum hj_lt q).mpr ⟨hj1, hj2⟩
  rw [hbij, Nat.card_Ico]

end QuantileAllocation

section ValadierTheorems

private lemma log8_tendsto_atTop {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ Nat.log 8 (m n)) atTop atTop := by
  rw [tendsto_atTop_atTop] at hm_top ⊢
  intro K
  obtain ⟨N, hN⟩ := hm_top (8 ^ K)
  refine ⟨N, fun n hn ↦ ?_⟩
  exact Nat.le_log_of_pow_le (by decide) (hN n hn)

private noncomputable def blockWeight {R : ℝ} (ν : ℝ → Measure ℝ) (M L : ℕ)
    (p : Fin M) (q : Fin L) : ℝ :=
  ∫ x in stepInterval M p, (ν x (valBin R L q)).toReal ∂unitMeasure

private lemma blockWeight_nonneg {R : ℝ} (ν : ℝ → Measure ℝ) (M L : ℕ) (p : Fin M) (q : Fin L) :
    0 ≤ blockWeight (R := R) ν M L p q :=
  setIntegral_nonneg (measurableSet_stepInterval M p) fun _ _ ↦ ENNReal.toReal_nonneg

private lemma blockWeight_sum {R : ℝ} (hR : 0 ≤ R) {ν : ℝ → Measure ℝ}
    (hν : IsBoundedYoungMeasure unitMeasure ν R) {M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (p : Fin M) :
    ∑ q : Fin L, blockWeight (R := R) ν M L p q = 1 / (M : ℝ) := by
  have hint : ∀ q : Fin L, IntegrableOn (fun x ↦ (ν x (valBin R L q)).toReal)
      (stepInterval M p) unitMeasure := fun q ↦ by
    refine Integrable.integrableOn ?_
    refine Integrable.of_bound
      ((hν.isYoungMeasure.measurable_apply
        (measurableSet_valBin R L q)).ennreal_toReal.aestronglyMeasurable)
      1 (.of_forall fun x ↦ ?_)
    have := hν.isYoungMeasure.isProbabilityMeasure x
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ (valBin R L q))).trans_eq measure_univ)).trans_eq
      ENNReal.toReal_one
  simp only [blockWeight]
  have hsum_int : (∑ q : Fin L, ∫ x in stepInterval M p, (ν x (valBin R L q)).toReal ∂unitMeasure) =
      ∫ x in stepInterval M p, ∑ q : Fin L, (ν x (valBin R L q)).toReal ∂unitMeasure :=
    (integral_finsetSum Finset.univ fun q _ ↦ hint q).symm
  have hae : (fun x ↦ ∑ q : Fin L, (ν x (valBin R L q)).toReal) =ᵐ[
      unitMeasure.restrict (stepInterval M p)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_restrict_of_ae hν.ae_mem_Icc] with x hx
    have := hν.isYoungMeasure.isProbabilityMeasure x
    have hdisj : Pairwise (Disjoint on valBin R L) := pairwise_disjoint_valBin hR hL
    have hfin : ∀ q : Fin L, ν x (valBin R L q) ≠ ⊤ := fun q ↦ measure_ne_top _ _
    have hmeas_union : ν x (⋃ q : Fin L, valBin R L q) = ∑ q : Fin L, ν x (valBin R L q) := by
      simpa using measure_biUnion_finset (s := (Finset.univ : Finset (Fin L)))
        (fun a _ b _ hab ↦ hdisj hab) (fun q _ ↦ measurableSet_valBin R L q)
    have hIcc_one : ν x (Set.Icc (-R) R) = 1 := by
      have hcompl : ν x (Set.Icc (-R) R)ᶜ = 0 := ae_iff.mp hx
      have hadd := measure_add_measure_compl (μ := ν x)
        (measurableSet_Icc : MeasurableSet (Set.Icc (-R) R))
      rw [hcompl, add_zero, measure_univ] at hadd
      exact hadd
    rw [← ENNReal.toReal_sum (fun q _ ↦ hfin q), ← hmeas_union, iUnion_valBin_eq_Icc hR hL,
      hIcc_one, ENNReal.toReal_one]
  rw [hsum_int, integral_congr_ae hae,
    setIntegral_const, smul_eq_mul, mul_one, unitMeasure_real_stepInterval hM p]

private lemma integral_unitMeasure_eq_sum_stepInterval_local {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ}
    (hg : ∀ i : Fin n, IntegrableOn g (stepInterval n i) unitMeasure) :
    ∫ x, g x ∂unitMeasure = ∑ i : Fin n, ∫ x in stepInterval n i, g x ∂unitMeasure := by
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin n)), stepInterval n i) = unitOpenInterval := by
    simpa using iUnion_stepInterval_eq_unitOpenInterval hn
  have h1 : ∫ x, g x ∂unitMeasure = ∫ x in unitOpenInterval, g x ∂unitMeasure := by
    rw [unitMeasure_def, unitOpenInterval_def, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_self]
  rw [h1, ← hunion]
  exact integral_biUnion_finset Finset.univ (fun i _ ↦ measurableSet_stepInterval n i)
    (fun i _ j _ hij ↦ pairwise_disjoint_stepInterval n hij) (fun i _ ↦ hg i)

private lemma stepInterval_pow_two_sub_subset_local {k K : ℕ} (hk : k ≤ K) (p : Fin (2 ^ k))
    {q : Fin (2 ^ K)} (hq : q.val / 2 ^ (K - k) = p.val) :
    stepInterval (2 ^ K) q ⊆ stepInterval (2 ^ k) p := by
  have hk_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hK_pos : (0 : ℝ) < (2 ^ K : ℕ) := by positivity
  have hd_pos : 0 < 2 ^ (K - k) := Nat.pow_pos (by decide)
  have hpow : 2 ^ K = 2 ^ k * 2 ^ (K - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  have hq_lo : p.val * 2 ^ (K - k) ≤ q.val := by
    rw [← hq]; exact Nat.div_mul_le_self q.val _
  have hq_hi : q.val + 1 ≤ (p.val + 1) * 2 ^ (K - k) := by
    have hdm := Nat.div_add_mod q.val (2 ^ (K - k))
    have hmlt := Nat.mod_lt q.val hd_pos
    rw [hq] at hdm
    nlinarith
  have hlo_nat : p.val * 2 ^ K ≤ q.val * 2 ^ k := by
    calc p.val * 2 ^ K = (p.val * 2 ^ (K - k)) * 2 ^ k := by rw [hpow]; ring
      _ ≤ q.val * 2 ^ k := Nat.mul_le_mul_right _ hq_lo
  have hhi_nat : (q.val + 1) * 2 ^ k ≤ (p.val + 1) * 2 ^ K := by
    calc (q.val + 1) * 2 ^ k ≤ ((p.val + 1) * 2 ^ (K - k)) * 2 ^ k :=
          Nat.mul_le_mul_right _ hq_hi
      _ = (p.val + 1) * 2 ^ K := by rw [hpow]; ring
  have hlo_r : (p.val : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ (q.val : ℝ) / ((2 ^ K : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hk_pos hK_pos]
    exact_mod_cast hlo_nat
  have hhi_r : ((q.val : ℝ) + 1) / ((2 ^ K : ℕ) : ℝ) ≤
      ((p.val : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hK_pos hk_pos]
    exact_mod_cast hhi_nat
  intro x hxq
  by_cases hp0 : p.val = 0
  · rw [stepInterval_zero p hp0]
    have hhi0 : ((q.val : ℝ) + 1) / ((2 ^ K : ℕ) : ℝ) ≤ 1 / ((2 ^ k : ℕ) : ℝ) := by
      simpa [hp0] using hhi_r
    by_cases hq0 : q.val = 0
    · rw [stepInterval_zero q hq0] at hxq
      have hK_le_k : 1 / ((2 ^ K : ℕ) : ℝ) ≤ 1 / ((2 ^ k : ℕ) : ℝ) := by
        simpa [hq0] using hhi0
      exact ⟨hxq.1, hxq.2.trans_le hK_le_k⟩
    · rw [stepInterval_of_ne_zero q hq0] at hxq
      have hqpos : (0 : ℝ) < (q.val : ℝ) / ((2 ^ K : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)) hK_pos
      exact ⟨lt_of_lt_of_le hqpos hxq.1, hxq.2.trans_le hhi0⟩
  · rw [stepInterval_of_ne_zero p hp0]
    have hq0 : q.val ≠ 0 := by
      intro hz
      rw [hz, Nat.zero_div] at hq
      exact hp0 hq.symm
    rw [stepInterval_of_ne_zero q hq0] at hxq
    exact ⟨hlo_r.trans hxq.1, hxq.2.trans_le hhi_r⟩

private lemma abs_setIntegral_sub_setIntegral_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) {ψ : ℝ → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ μ) {K : ℝ} (_hK : 0 ≤ K) (hψ_bd : ∀ x, |ψ x| ≤ K) :
    |∫ x in A, ψ x ∂μ - ∫ x in B, ψ x ∂μ| ≤ K * μ.real (symmDiff A B) := by
  have hA_int : Integrable (A.indicator ψ) μ :=
    (integrable_indicator_iff hA).mpr <|
      Integrable.integrableOn (Integrable.of_bound hψ_meas K (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hψ_bd x))
  have hB_int : Integrable (B.indicator ψ) μ :=
    (integrable_indicator_iff hB).mpr <|
      Integrable.integrableOn (Integrable.of_bound hψ_meas K (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hψ_bd x))
  rw [← integral_indicator hA, ← integral_indicator hB, ← integral_sub hA_int hB_int]
  refine abs_integral_le_integral_abs.trans ?_
  have hrhs : Integrable ((symmDiff A B).indicator fun _ ↦ K) μ :=
    (integrable_indicator_iff (hA.symmDiff hB)).mpr (integrableOn_const (hs := measure_ne_top μ _))
  have hmono : ∫ x, |A.indicator ψ x - B.indicator ψ x| ∂μ ≤
      ∫ x, (symmDiff A B).indicator (fun _ ↦ K) x ∂μ := by
    refine integral_mono (hA_int.sub hB_int).abs hrhs fun x ↦ ?_
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
      simp [hxA, hxB, Set.mem_symmDiff, hψ_bd x]
  refine hmono.trans_eq ?_
  rw [integral_indicator (hA.symmDiff hB), setIntegral_const, smul_eq_mul, mul_comm]

private lemma setIntegral_macroUnion_stepGraphFunction {R : ℝ} {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (rFn : Fin M → Fin M → ℝ) (hr_nn : ∀ p q, 0 ≤ rFn p q)
    (hr_sum : ∀ p, ∑ q : Fin M, rFn p q = 1) (f : ℝ →ᵇ ℝ) (p : Fin M) :
    let u : Fin m → ℝ := fun i ↦
      let p' := macroBlockOf hM i
      let hmem := (Finset.mem_filter.mp (mem_macroBlockOf hM i)).2
      let idx := i.val - macroStart M m p'.val
      let hidx : idx < macroLen M m p' := by
        have h1 := hmem.1
        have h2 := hmem.2
        rw [macroLen]
        dsimp only [idx, p'] at h1 h2 ⊢
        omega
      valMid R M (allocBin (rFn p') (hr_nn p') (hr_sum p') (macroLen M m p') idx hidx)
    ∫ x in ⋃ i ∈ macroBlock M m p, stepInterval m i,
        f (stepGraphFunction m u x) ∂unitMeasure =
      (1 / (m : ℝ)) * ∑ q : Fin M,
        ((cumCnt (rFn p) (macroLen M m p) (q.val + 1) -
          cumCnt (rFn p) (macroLen M m p) q.val : ℕ) : ℝ) * f (valMid R M q) := by
  intro u
  have hint_m : ∀ i ∈ macroBlock M m p,
      IntegrableOn (fun x ↦ f (stepGraphFunction m u x)) (stepInterval m i) unitMeasure :=
    fun i _ ↦ Integrable.integrableOn <|
      Integrable.of_bound (f.continuous.measurable.comp (measurable_stepGraphFunction m u)
        |>.aestronglyMeasurable) ‖f‖ (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact f.norm_coe_le_norm _)
  rw [integral_biUnion_finset (macroBlock M m p) (fun i _ ↦ measurableSet_stepInterval m i)
    (fun i _ j _ hij ↦ pairwise_disjoint_stepInterval m hij) hint_m]
  have hterm : ∀ i ∈ macroBlock M m p,
      ∫ x in stepInterval m i, f (stepGraphFunction m u x) ∂unitMeasure =
        (1 / (m : ℝ)) * f (u i) := fun i _ ↦ by
    have hconst : (fun x ↦ f (stepGraphFunction m u x)) =ᵐ[unitMeasure.restrict (stepInterval m i)]
        fun _ ↦ f (u i) :=
      (ae_restrict_mem (measurableSet_stepInterval m i)).mono fun x hx ↦ by
        simp [stepGraphFunction_apply_of_mem u hx]
    rw [integral_congr_ae hconst, setIntegral_const, smul_eq_mul,
      unitMeasure_real_stepInterval hm i]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  let e : Fin (macroLen M m p) → Fin m := fun idx ↦
    ⟨macroStart M m p.val + idx.val, by
      have htop : macroStart M m (p.val + 1) ≤ m := by
        calc macroStart M m (p.val + 1) ≤ macroStart M m M := macroStart_mono p.isLt
          _ = m := by simp [macroStart, Nat.mul_div_right _ hM]
      have hlen : macroStart M m p.val + idx.val < macroStart M m (p.val + 1) := by
        have hlt : idx.val < macroStart M m (p.val + 1) - macroStart M m p.val := idx.isLt
        have hmono := macroStart_mono (M := M) (n := m) (Nat.le_succ p.val)
        omega
      exact hlen.trans_le htop⟩
  have he_mem : ∀ idx : Fin (macroLen M m p), e idx ∈ macroBlock M m p := fun idx ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, ?_⟩
    have hlt : idx.val < macroStart M m (p.val + 1) - macroStart M m p.val := idx.isLt
    have hmono := macroStart_mono (M := M) (n := m) (Nat.le_succ p.val)
    dsimp only [e]
    omega
  have he_inj : Function.Injective e := fun a b h ↦ by
    ext
    have hval := congrArg Fin.val h
    dsimp only [e] at hval
    omega
  have hreidx : ∑ i ∈ macroBlock M m p, f (u i) =
      ∑ idx : Fin (macroLen M m p),
        f (valMid R M
          (allocBin (rFn p) (hr_nn p) (hr_sum p) (macroLen M m p) idx.val idx.isLt)) := by
    refine (Finset.sum_bij (fun idx _ ↦ e idx) (fun idx _ ↦ he_mem idx)
      (fun a _ b _ h ↦ he_inj h) (fun i hi ↦ ?_) (fun idx _ ↦ ?_)).symm
    · obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
      have hidx : i.val - macroStart M m p.val < macroLen M m p := by
        rw [macroLen]; omega
      refine ⟨⟨i.val - macroStart M m p.val, hidx⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp only [e]
      omega
    · have hp_eq : macroBlockOf hM (e idx) = p := (macroBlockOf_eq_iff hM).mpr (he_mem idx)
      dsimp only [u]
      have hfun : ∀ (p₁ p₂ : Fin M) (h1 : p₁ = p₂) (idx₁ : ℕ) (hidx₁ : idx₁ < macroLen M m p₁)
          (idx₂ : ℕ) (hidx₂ : idx₂ < macroLen M m p₂), idx₁ = idx₂ →
          allocBin (rFn p₁) (hr_nn p₁) (hr_sum p₁) (macroLen M m p₁) idx₁ hidx₁ =
            allocBin (rFn p₂) (hr_nn p₂) (hr_sum p₂) (macroLen M m p₂) idx₂ hidx₂ := by
        rintro p₁ _ rfl idx₁ hidx₁ _ hidx₂ rfl
        rfl
      have hidx_eq : (e idx).val - macroStart M m (macroBlockOf hM (e idx)).val = idx.val := by
        rw [hp_eq]
        dsimp only [e]
        omega
      congr 2
      exact hfun (macroBlockOf hM (e idx)) p hp_eq _ _ idx.val idx.isLt hidx_eq |>.symm
  rw [hreidx]
  have hfib : (∑ idx : Fin (macroLen M m p),
        f (valMid R M (allocBin (rFn p) (hr_nn p) (hr_sum p) (macroLen M m p) idx.val idx.isLt))) =
      ∑ q : Fin M, ∑ _idx ∈ Finset.univ.filter (fun idx : Fin (macroLen M m p) ↦
          allocBin (rFn p) (hr_nn p) (hr_sum p) (macroLen M m p) idx.val idx.isLt = q),
        f (valMid R M q) := by
    rw [← Finset.sum_fiberwise Finset.univ
      (fun idx : Fin (macroLen M m p) ↦
        allocBin (rFn p) (hr_nn p) (hr_sum p) (macroLen M m p) idx.val idx.isLt)
      (fun idx ↦ f (valMid R M
        (allocBin (rFn p) (hr_nn p) (hr_sum p) (macroLen M m p) idx.val idx.isLt)))]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun idx hidx ↦ ?_
    rw [(Finset.mem_filter.mp hidx).2]
  rw [hfib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul,
    card_allocBin_eq (hr_nn p) (hr_sum p) (macroLen M m p) q]

private lemma abs_youngPairing_sub_bin_sum_le {R δ : ℝ} (hR : 0 ≤ R) (_hδ : 0 ≤ δ) {M : ℕ}
    (hM : 0 < M) (f : ℝ →ᵇ ℝ)
    (hf_bin : ∀ q : Fin M, ∀ s ∈ valBin R M q, |f s - f (valMid R M q)| ≤ δ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_supp : μ (Set.Icc (-R) R)ᶜ = 0) :
    |youngPairing μ f - ∑ q : Fin M, (μ (valBin R M q)).toReal * f (valMid R M q)| ≤ δ := by
  have hdisj : Pairwise (Disjoint on valBin R M) := pairwise_disjoint_valBin hR hM
  have hcompl_null : ∀ᵐ s ∂μ, s ∈ Set.Icc (-R) R := by rwa [ae_iff]
  have hIcc : (⋃ q : Fin M, valBin R M q) = Set.Icc (-R) R := iUnion_valBin_eq_Icc hR hM
  have hsplit_f : youngPairing μ f = ∑ q : Fin M, ∫ s in valBin R M q, f s ∂μ := by
    rw [youngPairing_apply]
    have h1' : ∫ s, f s ∂μ = ∫ s in Set.Icc (-R) R, f s ∂μ := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (hcompl_null.mono fun s hs ↦ ?_)
      simp [hs]
    have hunion_fin : (⋃ q ∈ (Finset.univ : Finset (Fin M)), valBin R M q) = Set.Icc (-R) R := by
      simpa using hIcc
    rw [h1', ← hunion_fin]
    exact integral_biUnion_finset Finset.univ (fun q _ ↦ measurableSet_valBin R M q)
      (fun a _ b _ hab ↦ hdisj hab) fun q _ ↦ (f.integrable μ).integrableOn
  have hsplit_c : ∑ q : Fin M, (μ (valBin R M q)).toReal * f (valMid R M q) =
      ∑ q : Fin M, ∫ _s in valBin R M q, f (valMid R M q) ∂μ := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  rw [hsplit_f, hsplit_c, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ q : Fin M,
      |∫ s in valBin R M q, f s ∂μ - ∫ _s in valBin R M q, f (valMid R M q) ∂μ| ≤
        δ * (μ (valBin R M q)).toReal := fun q ↦ by
    have hi1 : IntegrableOn (fun s ↦ f s) (valBin R M q) μ := (f.integrable _).integrableOn
    have hi2 : IntegrableOn (fun _ ↦ f (valMid R M q)) (valBin R M q) μ :=
      integrableOn_const (hs := measure_ne_top μ _)
    rw [← integral_sub hi1 hi2]
    refine abs_integral_le_integral_abs.trans ?_
    have hmono : ∫ s in valBin R M q, |f s - f (valMid R M q)| ∂μ ≤
        ∫ _s in valBin R M q, δ ∂μ := by
      refine setIntegral_mono_on (hi1.sub hi2).abs (integrableOn_const (hs := measure_ne_top μ _))
        (measurableSet_valBin R M q) fun s hs ↦ hf_bin q s hs
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
  refine (Finset.sum_le_sum fun q _ ↦ hterm q).trans_eq ?_
  rw [← Finset.mul_sum]
  have hsum_meas : ∑ q : Fin M, (μ (valBin R M q)).toReal = 1 := by
    have hfin : ∀ q : Fin M, μ (valBin R M q) ≠ ⊤ := fun q ↦ measure_ne_top _ _
    have hunion : μ (⋃ q : Fin M, valBin R M q) = ∑ q : Fin M, μ (valBin R M q) := by
      simpa using measure_biUnion_finset (s := (Finset.univ : Finset (Fin M)))
        (fun a _ b _ hab ↦ hdisj hab) (fun q _ ↦ measurableSet_valBin R M q)
    have hIcc_one : μ (Set.Icc (-R) R) = 1 := by
      have hadd := measure_add_measure_compl (μ := μ)
        (measurableSet_Icc : MeasurableSet (Set.Icc (-R) R))
      rw [hμ_supp, add_zero, measure_univ] at hadd
      exact hadd
    rw [← ENNReal.toReal_sum (fun q _ ↦ hfin q), ← hunion, hIcc, hIcc_one, ENNReal.toReal_one]
  rw [hsum_meas, mul_one]

/-- Deterministic Valadier recovery theorem for bounded Young measures: given any
`ν : BoundedYoungMeasure ℝ unitMeasure R` (`0 ≤ R`) and any diverging sequence of graph sizes
`m : ℕ → ℕ` (`∀ n, 0 < m n`, `m n → ∞`), there exist discrete step graph functions
`u : ∀ n, Fin (m n) → ℝ` with `|u n i| ≤ R` whose Dirac Young measures converge narrowly to `ν`. -/
theorem exists_stepGraphFunction_tendstoNarrowly_of_bounded {R : ℝ} (hR : 0 ≤ R)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) :
    ∃ u : ∀ n, Fin (m n) → ℝ,
      (∀ n i, |u n i| ≤ R) ∧
      TendstoNarrowly unitMeasure (fun n x ↦ Measure.dirac (stepGraphFunction (m n) (u n) x))
        ν.toFun := by
  classical
  let kFn : ℕ → ℕ := fun n ↦ Nat.log 8 (m n)
  let MFn : ℕ → ℕ := fun n ↦ 2 ^ kFn n
  have hM_pos : ∀ n, 0 < MFn n := fun n ↦ Nat.pow_pos (by decide)
  let wFn : ∀ n, Fin (MFn n) → Fin (MFn n) → ℝ := fun n p q ↦
    blockWeight (R := R) ν.toFun (MFn n) (MFn n) p q
  let rFn : ∀ n, Fin (MFn n) → Fin (MFn n) → ℝ := fun n p q ↦ (MFn n : ℝ) * wFn n p q
  have hr_nn : ∀ n p q, 0 ≤ rFn n p q := fun n p q ↦
    mul_nonneg (Nat.cast_nonneg _) (blockWeight_nonneg _ _ _ _ _)
  have hr_sum : ∀ n p, ∑ q : Fin (MFn n), rFn n p q = 1 := fun n p ↦ by
    dsimp only [rFn]
    rw [← Finset.mul_sum, blockWeight_sum hR ν.isBounded (hM_pos n) (hM_pos n) p]
    have hMp : (0 : ℝ) < (MFn n : ℝ) := Nat.cast_pos.mpr (hM_pos n)
    field_simp [hMp.ne']
  let u : ∀ n, Fin (m n) → ℝ := fun n i ↦
    let p := macroBlockOf (hM_pos n) i
    let hmem := (Finset.mem_filter.mp (mem_macroBlockOf (hM_pos n) i)).2
    let idx := i.val - macroStart (MFn n) (m n) p.val
    let hidx : idx < macroLen (MFn n) (m n) p := by
      have h1 := hmem.1
      have h2 := hmem.2
      rw [macroLen]
      dsimp only [idx, p] at h1 h2 ⊢
      omega
    valMid R (MFn n) (allocBin (rFn n p) (hr_nn n p) (hr_sum n p)
      (macroLen (MFn n) (m n) p) idx hidx)
  refine ⟨u, fun n i ↦ abs_le.mpr (valMid_mem_Icc hR (hM_pos n) _), fun f g hg ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Ff : ℝ := ‖f‖ + 1
  have hFf : 0 < Ff := by dsimp only [Ff]; positivity
  obtain ⟨k₀, v₀, hv₀⟩ :=
    dyadic_step_density_L1 hg (ε := ε / (3 * Ff)) (div_pos hε (mul_pos (by norm_num) hFf))
  let h₀ : ℝ → ℝ := stepGraphFunction (2 ^ k₀) v₀
  let C₀ : ℝ := (∑ i : Fin (2 ^ k₀), |v₀ i|) + 1
  have hC₀ : 0 < C₀ := by
    have hnn : 0 ≤ ∑ i : Fin (2 ^ k₀), |v₀ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [C₀]
    linarith
  have hh₀_le : ∀ x, |h₀ x| ≤ C₀ := fun x ↦
    (abs_stepGraphFunction_le_sum v₀ x).trans (by linarith)
  have hh₀_int : Integrable h₀ unitMeasure :=
    Integrable.of_bound (measurable_stepGraphFunction _ _).aestronglyMeasurable C₀
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hh₀_le x)
  have herr_g_un : ∀ n, |∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f *
        g x ∂unitMeasure -
      ∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f *
        h₀ x ∂unitMeasure| < ε / 3 := fun n ↦ by
    refine (integral_abs_mul_sub_mul_le (μ := unitMeasure)
      ((isYoungMeasure_dirac
        (measurable_stepGraphFunction (m n) (u n))).stronglyMeasurable_youngPairing
        f.continuous.stronglyMeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [youngPairing_dirac]
        exact f.norm_coe_le_norm _) hg hh₀_int).trans_lt ?_
    calc ‖f‖ * ∫ x, |g x - h₀ x| ∂unitMeasure
        ≤ ‖f‖ * (ε / (3 * Ff)) := mul_le_mul_of_nonneg_left hv₀.le (norm_nonneg f)
      _ < ε / 3 := by
          simp only [Ff]
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
          nlinarith [norm_nonneg f]
  have herr_g_ν : |∫ x, youngPairing (ν.toFun x) f * g x ∂unitMeasure -
      ∫ x, youngPairing (ν.toFun x) f * h₀ x ∂unitMeasure| < ε / 3 := by
    refine (integral_abs_mul_sub_mul_le (μ := unitMeasure)
      (ν.isBounded.isYoungMeasure.stronglyMeasurable_youngPairing
        f.continuous.stronglyMeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ by
        have := ν.isBounded.isYoungMeasure.isProbabilityMeasure x
        exact abs_youngPairing_boundedContinuousFunction_le _ f) hg hh₀_int).trans_lt ?_
    calc ‖f‖ * ∫ x, |g x - h₀ x| ∂unitMeasure
        ≤ ‖f‖ * (ε / (3 * Ff)) := mul_le_mul_of_nonneg_left hv₀.le (norm_nonneg f)
      _ < ε / 3 := by
          simp only [Ff]
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
          nlinarith [norm_nonneg f]
  have huc : UniformContinuousOn f (Set.Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (6 * C₀)) (by positivity)
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < η / (R + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hk₁_r : R / ((2 ^ k₁ : ℕ) : ℝ) < η := by
    have hpow : (1 / 2 : ℝ) ^ k₁ = 1 / ((2 ^ k₁ : ℕ) : ℝ) := by simp [one_div, inv_pow]
    rw [hpow] at hk₁
    calc R / ((2 ^ k₁ : ℕ) : ℝ) ≤ (R + 1) * (1 / ((2 ^ k₁ : ℕ) : ℝ)) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ < (R + 1) * (η / (R + 1)) := mul_lt_mul_of_pos_left hk₁ (by positivity)
      _ = η := mul_div_cancel₀ η (by linarith)
  obtain ⟨k₂, hk₂⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (48 * C₀ * Ff))
    (by norm_num : (1 / 2 : ℝ) < 1)
  let Kmin : ℕ := max k₀ (max k₁ k₂)
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (log8_tendsto_atTop hm_top)) Kmin
  refine ⟨N, fun n hn ↦ ?_⟩
  have hk_ge : Kmin ≤ kFn n := hN n hn
  have hk₀_le : k₀ ≤ kFn n := (le_max_left _ _).trans hk_ge
  have hk₁_le : k₁ ≤ kFn n := ((le_max_left _ _).trans (le_max_right _ _)).trans hk_ge
  have hk₂_le : k₂ ≤ kFn n := ((le_max_right _ _).trans (le_max_right _ _)).trans hk_ge
  let k := kFn n
  let M := MFn n
  have hM_pos_n : 0 < M := hM_pos n
  have hM_le_div : (2 ^ k : ℝ) ≤ (m n : ℝ) / ((4 ^ k : ℕ) : ℝ) := by
    have h8k : 8 ^ k ≤ m n := Nat.pow_log_le_self 8 (hm n).ne'
    have h8eq : 8 ^ k = 2 ^ k * 4 ^ k := by
      calc 8 ^ k = (2 * 4) ^ k := by norm_num
        _ = 2 ^ k * 4 ^ k := mul_pow 2 4 k
    have h8r : (2 ^ k : ℝ) * ((4 ^ k : ℕ) : ℝ) ≤ (m n : ℝ) := by
      exact_mod_cast (h8eq ▸ h8k)
    exact (le_div_iff₀ (by positivity)).mpr h8r
  have hM_inv_lt : (1 / (M : ℝ)) < ε / (48 * C₀ * Ff) := by
    have hpow : (1 / (M : ℝ)) ≤ (1 / 2 : ℝ) ^ k₂ := by
      have h2le : ((2 ^ k₂ : ℕ) : ℝ) ≤ (M : ℝ) := by
        change ((2 ^ k₂ : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)
        exact_mod_cast Nat.pow_le_pow_right (by decide) hk₂_le
      calc 1 / (M : ℝ) ≤ 1 / ((2 ^ k₂ : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (by positivity) h2le
        _ = (1 / 2 : ℝ) ^ k₂ := by simp [one_div, inv_pow]
    exact hpow.trans_lt hk₂
  have hM_sq_div : (M : ℝ) ^ 2 / (m n : ℝ) ≤ 1 / (M : ℝ) := by
    have hm_pos_r : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (hm n)
    have h4_eq : ((4 ^ k : ℕ) : ℝ) = (M : ℝ) ^ 2 := by
      change ((4 ^ k : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ 2
      have : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      push_cast
      exact this
    rw [← h4_eq]
    have h1 : (M : ℝ) * ((4 ^ k : ℕ) : ℝ) ≤ (m n : ℝ) := by
      have h8r := (le_div_iff₀ (by positivity : (0 : ℝ) < ((4 ^ k : ℕ) : ℝ))).mp hM_le_div
      have hM_eq : (M : ℝ) = (2 ^ k : ℝ) := by
        change ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k
        push_cast
        rfl
      rwa [hM_eq]
    rw [div_le_div_iff₀ hm_pos_r (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
  have hmid_err : |∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f *
        h₀ x ∂unitMeasure -
      ∫ x, youngPairing (ν.toFun x) f * h₀ x ∂unitMeasure| < ε / 3 := by
    have hlift_const : ∀ (p : Fin M), ∃ cp : ℝ, |cp| ≤ C₀ ∧
        ∀ x ∈ stepInterval M p, h₀ x = cp := fun p ↦ by
      have hpow : 2 ^ k = 2 ^ k₀ * 2 ^ (k - k₀) := by rw [← pow_add, Nat.add_sub_of_le hk₀_le]
      have hp0_lt : p.val / 2 ^ (k - k₀) < 2 ^ k₀ := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← hpow]
        exact p.isLt
      let p₀ : Fin (2 ^ k₀) := ⟨p.val / 2 ^ (k - k₀), hp0_lt⟩
      refine ⟨v₀ p₀, (Finset.single_le_sum (f := fun j ↦ |v₀ j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p₀)).trans (by dsimp only [C₀]; linarith),
        fun x hx ↦ ?_⟩
      have hsub : stepInterval M p ⊆ stepInterval (2 ^ k₀) p₀ :=
        stepInterval_pow_two_sub_subset_local hk₀_le p₀ rfl
      exact stepGraphFunction_apply_of_mem v₀ (hsub hx)
    choose cp hcp_bd hcp_eq using hlift_const
    have hf_un_int : Integrable (fun x ↦ f (stepGraphFunction (m n) (u n) x)) unitMeasure :=
      Integrable.of_bound
        ((f.continuous.measurable.comp
          (measurable_stepGraphFunction (m n) (u n))).aestronglyMeasurable)
        ‖f‖ (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact f.norm_coe_le_norm _)
    have hf_ν_int : Integrable (fun x ↦ youngPairing (ν.toFun x) f) unitMeasure :=
      Integrable.of_bound
        (ν.isBounded.isYoungMeasure.stronglyMeasurable_youngPairing
          f.continuous.stronglyMeasurable).aestronglyMeasurable
        ‖f‖ (.of_forall fun x ↦ by
          have := ν.isBounded.isYoungMeasure.isProbabilityMeasure x
          rw [Real.norm_eq_abs]; exact abs_youngPairing_boundedContinuousFunction_le _ f)
    have hsplit_n : ∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f *
          h₀ x ∂unitMeasure =
        ∑ p : Fin M, cp p * ∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x)
          ∂unitMeasure := by
      have heq : (fun x ↦ youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f *
          h₀ x) = fun x ↦ f (stepGraphFunction (m n) (u n) x) * h₀ x := funext fun x ↦ by
        rw [youngPairing_dirac]
      rw [heq, integral_unitMeasure_eq_sum_stepInterval_local hM_pos_n fun p ↦
        ((hf_un_int.bdd_mul (measurable_stepGraphFunction _ _).aestronglyMeasurable
          (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hh₀_le x)).congr
          (.of_forall fun x ↦ mul_comm _ _)).integrableOn]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hcongr : ∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) * h₀ x
          ∂unitMeasure =
          ∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) * cp p ∂unitMeasure := by
        refine setIntegral_congr_fun (measurableSet_stepInterval M p) fun x hx ↦ ?_
        rw [hcp_eq p x hx]
      rw [hcongr, integral_mul_const, mul_comm]
    have hsplit_ν : ∫ x, youngPairing (ν.toFun x) f * h₀ x ∂unitMeasure =
        ∑ p : Fin M, cp p * ∫ x in stepInterval M p, youngPairing (ν.toFun x) f ∂unitMeasure := by
      rw [integral_unitMeasure_eq_sum_stepInterval_local hM_pos_n fun p ↦
        ((hf_ν_int.bdd_mul (measurable_stepGraphFunction _ _).aestronglyMeasurable
          (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hh₀_le x)).congr
          (.of_forall fun x ↦ mul_comm _ _)).integrableOn]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hcongr : ∫ x in stepInterval M p, youngPairing (ν.toFun x) f * h₀ x ∂unitMeasure =
          ∫ x in stepInterval M p, youngPairing (ν.toFun x) f * cp p ∂unitMeasure := by
        refine setIntegral_congr_fun (measurableSet_stepInterval M p) fun x hx ↦ ?_
        rw [hcp_eq p x hx]
      rw [hcongr, integral_mul_const, mul_comm]
    have hR_M_lt : R / (M : ℝ) < η := by
      have h2le : ((2 ^ k₁ : ℕ) : ℝ) ≤ (M : ℝ) := by
        change ((2 ^ k₁ : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)
        exact_mod_cast Nat.pow_le_pow_right (by decide) hk₁_le
      calc R / (M : ℝ) ≤ R / ((2 ^ k₁ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hR (by positivity) h2le
        _ < η := hk₁_r
    have hf_bin : ∀ q : Fin M, ∀ s ∈ valBin R M q, |f s - f (valMid R M q)| ≤ ε / (6 * C₀) := by
      intro q s hs
      have hsub : |s - valMid R M q| < η :=
        (abs_sub_valMid_le hR hM_pos_n q hs).trans_lt hR_M_lt
      have hsIcc : s ∈ Set.Icc (-R) R := by
        rw [← iUnion_valBin_eq_Icc hR hM_pos_n]
        exact Set.mem_iUnion.mpr ⟨q, hs⟩
      have hmIcc : valMid R M q ∈ Set.Icc (-R) R := valMid_mem_Icc hR hM_pos_n q
      simpa only [Real.dist_eq] using (hη_uc s hsIcc (valMid R M q) hmIcc hsub).le
    have hstep_err : ∀ p : Fin M,
        |∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure -
          ∫ x in stepInterval M p, youngPairing (ν.toFun x) f ∂unitMeasure| ≤
          ‖f‖ * ((M : ℝ) + 3) / (m n : ℝ) + (1 / (M : ℝ)) * (ε / (6 * C₀)) := by
      intro p
      let Up : Set ℝ := ⋃ i ∈ macroBlock M (m n) p, stepInterval (m n) i
      have hUp_meas : MeasurableSet Up :=
        Finset.measurableSet_biUnion (macroBlock M (m n) p) fun i _ ↦
          measurableSet_stepInterval (m n) i
      have h1_err :
          |∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure -
            ∫ x in Up, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure| ≤
            ‖f‖ * (2 / (m n : ℝ)) := by
        have hsd := abs_setIntegral_sub_setIntegral_le (measurableSet_stepInterval M p) hUp_meas
          hf_un_int.aestronglyMeasurable (norm_nonneg f) fun x ↦ f.norm_coe_le_norm _
        have hmeas_le : unitMeasure.real (symmDiff (stepInterval M p) Up) ≤ 2 / (m n : ℝ) := by
          rw [measureReal_def]
          have hml := unitMeasure_symmDiff_macroUnion_le hM_pos_n (hm n) p
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hml).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        exact hsd.trans (mul_le_mul_of_nonneg_left hmeas_le (norm_nonneg f))
      have hUp_eq := setIntegral_macroUnion_stepGraphFunction (R := R) hM_pos_n (hm n)
        (rFn n) (hr_nn n) (hr_sum n) f p
      have h2_err :
          |∫ x in Up, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure -
            ∑ q : Fin M, wFn n p q * f (valMid R M q)| ≤
            ‖f‖ * ((M : ℝ) + 1) / (m n : ℝ) := by
        rw [hUp_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hm_pos_r : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (hm n)
        have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_n
        have hterm : ∀ q : Fin M,
            |(1 / (m n : ℝ)) * (((cumCnt (rFn n p) (macroLen M (m n) p) (q.val + 1) -
                cumCnt (rFn n p) (macroLen M (m n) p) q.val : ℕ) : ℝ) * f (valMid R M q)) -
              wFn n p q * f (valMid R M q)| ≤
              ‖f‖ * ((1 + rFn n p q) / (m n : ℝ)) := fun q ↦ by
          set cnt : ℝ := ((cumCnt (rFn n p) (macroLen M (m n) p) (q.val + 1) -
            cumCnt (rFn n p) (macroLen M (m n) p) q.val : ℕ) : ℝ)
          have heq : (1 / (m n : ℝ)) * (cnt * f (valMid R M q)) - wFn n p q * f (valMid R M q) =
              f (valMid R M q) * ((cnt / (m n : ℝ)) - wFn n p q) := by ring
          rw [heq, abs_mul]
          have hcoef : |cnt / (m n : ℝ) - wFn n p q| ≤ (1 + rFn n p q) / (m n : ℝ) := by
            have hw_eq : wFn n p q = rFn n p q / (M : ℝ) := by
              change wFn n p q = ((M : ℝ) * wFn n p q) / (M : ℝ)
              field_simp [hM_pos_r.ne']
            have hdiff : cnt / (m n : ℝ) - wFn n p q =
                ((cnt - rFn n p q * (macroLen M (m n) p : ℝ)) +
                  rFn n p q * ((macroLen M (m n) p : ℝ) - (m n : ℝ) / (M : ℝ))) / (m n : ℝ) := by
              rw [hw_eq]
              field_simp [hm_pos_r.ne', hM_pos_r.ne']
              ring
            rw [hdiff, abs_div, abs_of_pos hm_pos_r]
            refine div_le_div_of_nonneg_right ?_ hm_pos_r.le
            have h1 := cumCnt_succ_sub_abs_le (hr_nn n p) (macroLen M (m n) p) q
            have h2 := macroLen_sub_div_abs_le (M := M) (n := m n) hM_pos_n p
            have h3 : |rFn n p q * ((macroLen M (m n) p : ℝ) - (m n : ℝ) / (M : ℝ))| ≤
                rFn n p q := by
              rw [abs_mul, abs_of_nonneg (hr_nn n p q)]
              exact mul_le_of_le_one_right (hr_nn n p q) h2
            exact (abs_add_le _ _).trans (add_le_add h1 h3)
          exact mul_le_mul (f.norm_coe_le_norm _) hcoef (abs_nonneg _) (norm_nonneg f)
        refine (Finset.sum_le_sum fun q _ ↦ hterm q).trans ?_
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hr_sum n p, mul_div_assoc']
      have h3_err :
          |∑ q : Fin M, wFn n p q * f (valMid R M q) -
            ∫ x in stepInterval M p, youngPairing (ν.toFun x) f ∂unitMeasure| ≤
            (1 / (M : ℝ)) * (ε / (6 * C₀)) := by
        have hint_q : ∀ q : Fin M, IntegrableOn
            (fun x ↦ (ν.toFun x (valBin R M q)).toReal * f (valMid R M q))
            (stepInterval M p) unitMeasure := fun q ↦ by
          refine Integrable.integrableOn <|
            Integrable.of_bound
              (((ν.isBounded.isYoungMeasure.measurable_apply
                (measurableSet_valBin R M q)).ennreal_toReal.mul_const _).aestronglyMeasurable)
              ‖f‖ (.of_forall fun x ↦ ?_)
          have := ν.isBounded.isYoungMeasure.isProbabilityMeasure x
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          have hle1 : (ν.toFun x (valBin R M q)).toReal ≤ 1 :=
            (ENNReal.toReal_mono ENNReal.one_ne_top
              ((measure_mono (Set.subset_univ (valBin R M q))).trans_eq measure_univ)).trans_eq
              ENNReal.toReal_one
          calc (ν.toFun x (valBin R M q)).toReal * |f (valMid R M q)|
              ≤ 1 * ‖f‖ := mul_le_mul hle1 (f.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
            _ = ‖f‖ := one_mul _
        have hw_sum : ∑ q : Fin M, wFn n p q * f (valMid R M q) =
            ∫ x in stepInterval M p,
              ∑ q : Fin M, (ν.toFun x (valBin R M q)).toReal * f (valMid R M q) ∂unitMeasure := by
          rw [integral_finsetSum Finset.univ fun q _ ↦ hint_q q]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [integral_mul_const]
          rfl
        rw [hw_sum, abs_sub_comm,
          ← integral_sub hf_ν_int.integrableOn (integrable_finsetSum Finset.univ fun q _ ↦
            hint_q q)]
        refine abs_integral_le_integral_abs.trans ?_
        have hmono :
            ∫ x in stepInterval M p,
              |youngPairing (ν.toFun x) f -
                ∑ q : Fin M, (ν.toFun x (valBin R M q)).toReal * f (valMid R M q)|
              ∂unitMeasure ≤
            ∫ _x in stepInterval M p, (ε / (6 * C₀)) ∂unitMeasure := by
          refine setIntegral_mono_ae
            (hf_ν_int.integrableOn.sub (integrable_finsetSum Finset.univ fun q _ ↦
              hint_q q)).abs
            (integrable_const (ε / (6 * C₀))).integrableOn ?_
          filter_upwards [ν.isBounded.ae_measure_compl_Icc_eq_zero] with x hx
          have := ν.isBounded.isYoungMeasure.isProbabilityMeasure x
          exact abs_youngPairing_sub_bin_sum_le hR (by positivity) hM_pos_n f hf_bin hx
        refine hmono.trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, unitMeasure_real_stepInterval hM_pos_n p]
      have hcomb : ‖f‖ * (2 / (m n : ℝ)) + ‖f‖ * ((M : ℝ) + 1) / (m n : ℝ) =
          ‖f‖ * ((M : ℝ) + 3) / (m n : ℝ) := by ring
      rw [← hcomb]
      have htri := abs_sub_le (∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x)
          ∂unitMeasure) (∫ x in Up, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure)
        (∫ x in stepInterval M p, youngPairing (ν.toFun x) f ∂unitMeasure)
      have htri2 := abs_sub_le (∫ x in Up, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure)
        (∑ q : Fin M, wFn n p q * f (valMid R M q))
        (∫ x in stepInterval M p, youngPairing (ν.toFun x) f ∂unitMeasure)
      linarith
    rw [hsplit_n, hsplit_ν, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    have hsum_bd : ∑ p : Fin M,
        |cp p * (∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure) -
          cp p * (∫ x in stepInterval M p, youngPairing (ν.toFun x) f ∂unitMeasure)| ≤
        (M : ℝ) * (C₀ * (‖f‖ * ((M : ℝ) + 3) / (m n : ℝ) +
          (1 / (M : ℝ)) * (ε / (6 * C₀)))) := by
      have hterm : ∀ p : Fin M,
          |cp p * (∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure) -
            cp p * (∫ x in stepInterval M p, youngPairing (ν.toFun x) f ∂unitMeasure)| ≤
            C₀ * (‖f‖ * ((M : ℝ) + 3) / (m n : ℝ) + (1 / (M : ℝ)) * (ε / (6 * C₀))) := fun p ↦ by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (hcp_bd p) (hstep_err p) (abs_nonneg _) hC₀.le
      exact (Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq (by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos_n
    have hdisc : (M : ℝ) * (C₀ * (‖f‖ * ((M : ℝ) + 3) / (m n : ℝ))) < ε / 6 := by
      have h4M : (M : ℝ) + 3 ≤ 4 * (M : ℝ) := by linarith
      have hm_pos_r : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (hm n)
      calc (M : ℝ) * (C₀ * (‖f‖ * ((M : ℝ) + 3) / (m n : ℝ)))
          ≤ (M : ℝ) * (C₀ * (Ff * (4 * (M : ℝ)) / (m n : ℝ))) := by
            gcongr; exact (by simp [Ff] : ‖f‖ ≤ Ff)
        _ = 4 * C₀ * Ff * ((M : ℝ) ^ 2 / (m n : ℝ)) := by ring
        _ ≤ 4 * C₀ * Ff * (1 / (M : ℝ)) := by gcongr
        _ < 4 * C₀ * Ff * (ε / (48 * C₀ * Ff)) := by gcongr
        _ = ε / 12 := by field_simp [hC₀.ne', hFf.ne']; ring
        _ < ε / 6 := by linarith
    have hcont : (M : ℝ) * (C₀ * ((1 / (M : ℝ)) * (ε / (6 * C₀)))) = ε / 6 := by
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos_n.ne'
      field_simp [hM_ne, hC₀.ne']
    calc ∑ p : Fin M,
          |cp p * (∫ x in stepInterval M p, f (stepGraphFunction (m n) (u n) x) ∂unitMeasure) -
            cp p * (∫ x in stepInterval M p, youngPairing (ν.toFun x) f ∂unitMeasure)|
        ≤ (M : ℝ) * (C₀ * (‖f‖ * ((M : ℝ) + 3) / (m n : ℝ) +
            (1 / (M : ℝ)) * (ε / (6 * C₀)))) := hsum_bd
      _ = (M : ℝ) * (C₀ * (‖f‖ * ((M : ℝ) + 3) / (m n : ℝ))) +
            (M : ℝ) * (C₀ * ((1 / (M : ℝ)) * (ε / (6 * C₀)))) := by ring
      _ < ε / 6 + ε / 6 := add_lt_add_of_lt_of_le hdisc hcont.le
      _ = ε / 3 := by ring
  change dist (∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f * g x
      ∂unitMeasure) (∫ x, youngPairing (ν.toFun x) f * g x ∂unitMeasure) < ε
  rw [Real.dist_eq]
  rw [abs_sub_comm] at herr_g_ν
  linarith [herr_g_un n,
    abs_sub_le
      (∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f * g x ∂unitMeasure)
      (∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f * h₀ x ∂unitMeasure)
      (∫ x, youngPairing (ν.toFun x) f * g x ∂unitMeasure),
    abs_sub_le
      (∫ x, youngPairing (Measure.dirac (stepGraphFunction (m n) (u n) x)) f * h₀ x ∂unitMeasure)
      (∫ x, youngPairing (ν.toFun x) f * h₀ x ∂unitMeasure)
      (∫ x, youngPairing (ν.toFun x) f * g x ∂unitMeasure)]

/-- Topological convergence version of `exists_stepGraphFunction_tendstoNarrowly_of_bounded` in
`BoundedYoungMeasure ℝ unitMeasure R`. -/
theorem exists_stepGraphFunction_tendsto_boundedYoungMeasure {R : ℝ} (hR : 0 ≤ R)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) :
    ∃ u : ∀ n, Fin (m n) → ℝ,
      (∀ n i, |u n i| ≤ R) ∧
      ∃ hu_bdd : ∀ n, IsBoundedYoungMeasure unitMeasure
          (fun x ↦ Measure.dirac (stepGraphFunction (m n) (u n) x)) R,
        Tendsto (fun n ↦ (⟨fun x ↦ Measure.dirac (stepGraphFunction (m n) (u n) x), hu_bdd n⟩ :
            BoundedYoungMeasure ℝ unitMeasure R))
          atTop (𝓝 ν) := by
  obtain ⟨u, hu_bd, hlim⟩ := exists_stepGraphFunction_tendstoNarrowly_of_bounded hR ν hm hm_top
  refine ⟨u, hu_bd, fun n ↦ isBoundedYoungMeasure_dirac_stepGraphFunction hR (hu_bd n), ?_⟩
  exact BoundedYoungMeasure.tendsto_iff_tendstoNarrowly.mpr hlim

end ValadierTheorems

end Papers.arxiv_2408_00422
