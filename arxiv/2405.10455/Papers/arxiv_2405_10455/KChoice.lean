module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Calvillo, Luc Devroye, Gábor
   Lugosi, "Subtractive random forests with two choices", arXiv:2405.10455,
   https://arxiv.org/abs/2405.10455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10455.ModerateTails
public import Papers.arxiv_2405_10455.HeavyTails

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Generalization to `k` choices (`Surf2arXiv.tex`, Section 5)

Formalization of the Section 5 `k`-choice subtractive random forest (`Surf2arXiv.tex:1024-1088`),
including the greedy sequential colouring `C_n`, preference value `V_n`, configuration (i)-(iii)
preference bridges, and all five Section 5 theorems plus heavy-tail carry-over.

## Main declarations

* `kColour`, `kPrefVal`, `kPrefVal_eq_inf'`, `tendsto_kPrefVal_iff_kRightmostLeaf_zero`,
  `tendsto_kPrefVal_configTwo_iff`, `prob_kPrefVal_gt_configThree`,
  `isWeaklyConsistentConfigThree_iff_tendsto_prob_kPrefVal`,
  `ae_tendsto_kPrefVal_of_isStronglyConsistentConfigThree`: `k`-choice greedy colouring `C_n`
  and preference value `V_n` (`Surf2arXiv.tex:1026-1030`).
* `k_M_diverges_as`, `k_M_diverges_weak`, `prob_exists_kLeftmostLeaf_le_le`,
  `k_thm_M_bounded_as`, `k_as_thm_Emin_eq_infty`, `k_as_thm_Emin_lt_infty`,
  `k_weak_thm_Emin_eq_infty`, `ae_tendsto_kPrefVal_moderate_configThree`: Section 5 theorems.

## Source correspondence

* Section 5 (`Surf2arXiv.tex:1024-1088`): `k`-choice definitions, theorems, and carry-over claims.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_10455

/-! ### `k`-choice greedy colouring `C_n`, preference value `V_n`, and configuration bridges -/

private noncomputable def argminPair {c : ℕ} [NeZero c] (f : Fin c → ℤ × ℝ) : ℤ × ℝ :=
  f (Classical.choose (Finset.univ.exists_min_image (fun i => (f i).2) Finset.univ_nonempty))

private lemma argminPair_exists {c : ℕ} [NeZero c] (f : Fin c → ℤ × ℝ) :
    ∃ i : Fin c, argminPair f = f i ∧
      (argminPair f).2 = Finset.univ.inf' Finset.univ_nonempty (fun j => (f j).2) := by
  let h := Finset.univ.exists_min_image (fun i : Fin c => (f i).2) Finset.univ_nonempty
  let i₀ := Classical.choose h
  have hi₀ := Classical.choose_spec h
  refine ⟨i₀, rfl, le_antisymm ?_ (Finset.inf'_le (fun j => (f j).2) (Finset.mem_univ i₀))⟩
  exact Finset.le_inf' _ _ fun j hj => hi₀.2 j hj

/-- Sequential greedy `(C_n, V_n)` for the `c`-choice model (`Surf2arXiv.tex:1026-1029`):
for `n ≤ 0`, `(n, u n)`; for `n ≥ 1`, selects a minimizer among `V_{n - Z_n^(i)}`. -/
noncomputable def kColourAndPref {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (u : ℤ → ℝ) (n : ℤ) :
    ℤ × ℝ :=
  if h : n ≤ 0 then (n, u n)
  else
    argminPair fun i : Fin c =>
      have hlt : (n - (stepPos (z i) n : ℤ)).toNat < n.toNat := by
        have := stepPos_pos (z i) n
        omega
      kColourAndPref z u (n - (stepPos (z i) n : ℤ))
termination_by n.toNat

/-- Topic colour `C_n` recommended at vertex `n` in the `c`-choice model. -/
noncomputable def kColour {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (u : ℤ → ℝ) (n : ℤ) : ℤ :=
  (kColourAndPref z u n).1

/-- Preference value `V_n` of the topic recommended at vertex `n` in the `c`-choice model. -/
noncomputable def kPrefVal {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (u : ℤ → ℝ) (n : ℤ) : ℝ :=
  (kColourAndPref z u n).2

private lemma kColourAndPref_le_zero {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (u : ℤ → ℝ) {n : ℤ}
    (hn : n ≤ 0) : kColourAndPref z u n = (n, u n) := by
  rw [kColourAndPref]; simp [hn]

private lemma kColourAndPref_pos {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (u : ℤ → ℝ) {n : ℤ}
    (hn : 1 ≤ n) :
    kColourAndPref z u n =
      argminPair fun i : Fin c => kColourAndPref z u (n - (max 1 (z i n.toNat) : ℤ)) := by
  rw [kColourAndPref]
  have h : ¬n ≤ 0 := by omega
  simp [h, stepPos_def]

private lemma kStep_toNat_lt (s : ℕ → ℕ) {n : ℤ} (hn : ¬n ≤ 0) :
    (n - (max 1 (s n.toNat) : ℤ)).toNat < n.toNat := by
  have := le_max_left 1 (s n.toNat)
  omega

lemma kPrefVal_eq_u_kColour {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (u : ℤ → ℝ) (n : ℤ) :
    kPrefVal z u n = u (kColour z u n) := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · simp [kColour, kPrefVal, kColourAndPref_le_zero z u hle]
    · simp only [kColour, kPrefVal]
      rw [kColourAndPref_pos z u (by omega)]
      obtain ⟨i, hi, _⟩ :=
        argminPair_exists (fun i : Fin c => kColourAndPref z u (n - (max 1 (z i n.toNat) : ℤ)))
      rw [hi]
      exact ih _ (hn ▸ kStep_toNat_lt (z i) hle) _ rfl

lemma kColour_mem_kLeafSet {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (u : ℤ → ℝ) (n : ℤ) :
    kColour z u n ∈ kLeafSet z n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · simp [kColour, kColourAndPref_le_zero z u hle, hle]
    · simp only [kColour]
      rw [kColourAndPref_pos z u (by omega)]
      obtain ⟨i, hi, _⟩ :=
        argminPair_exists (fun i : Fin c => kColourAndPref z u (n - (max 1 (z i n.toNat) : ℤ)))
      rw [hi]
      have hsub : kLeafSet z (n - (max 1 (z i n.toNat) : ℤ)) ⊆ kLeafSet z n := by
        refine kLeafSet_subset_of_mem ?_
        rw [kReachSet_pos z (by omega)]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2
          ⟨i, Finset.mem_univ i, self_mem_kReachSet z _⟩)
      exact hsub (ih _ (hn ▸ kStep_toNat_lt (z i) hle) _ rfl)

lemma kPrefVal_le_of_mem_kLeafSet {c : ℕ} [NeZero c] {z : Fin c → ℕ → ℕ} {u : ℤ → ℝ} {n i : ℤ}
    (hi : i ∈ kLeafSet z n) :
    kPrefVal z u n ≤ u i := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · rw [mem_kLeafSet_iff, kReachSet_le_zero z hle, Finset.mem_singleton] at hi
      rw [hi.1]
      simp [kPrefVal, kColourAndPref_le_zero z u hle]
    · rw [mem_kLeafSet_iff, kReachSet_pos z (by omega), Finset.mem_insert] at hi
      rcases hi.1 with rfl | hi'
      · omega
      · rw [Finset.mem_biUnion] at hi'
        rcases hi' with ⟨j, -, hji⟩
        have hle_j := ih _ (hn ▸ kStep_toNat_lt (z j) hle) (mem_kLeafSet_iff.2 ⟨hji, hi.2⟩) rfl
        simp only [kPrefVal]
        rw [kColourAndPref_pos z u (by omega)]
        obtain ⟨_, _, hmin⟩ :=
          argminPair_exists (fun r : Fin c => kColourAndPref z u (n - (max 1 (z r n.toNat) : ℤ)))
        rw [hmin]
        exact (Finset.inf'_le (fun r : Fin c =>
          (kColourAndPref z u (n - (max 1 (z r n.toNat) : ℤ))).2) (Finset.mem_univ j)).trans
          hle_j

lemma kPrefVal_eq_inf' {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (u : ℤ → ℝ) (n : ℤ) :
    kPrefVal z u n = (kLeafSet z n).inf' (kLeafSet_nonempty z n) u := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' _ _ fun i hi => kPrefVal_le_of_mem_kLeafSet hi
  · rw [kPrefVal_eq_u_kColour]
    exact Finset.inf'_le _ (kColour_mem_kLeafSet z u n)

lemma kPrefVal_configOne {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) {u : ℤ → ℝ}
    (hu : IsConfigOne u) (n : ℤ) :
    kPrefVal z u n = u (kRightmostLeaf z n) := by
  refine le_antisymm (kPrefVal_le_of_mem_kLeafSet (kRightmostLeaf_mem z n)) ?_
  rw [kPrefVal_eq_u_kColour]
  have hc := kColour_mem_kLeafSet z u n
  rcases eq_or_lt_of_le (le_kRightmostLeaf_of_mem hc) with h_eq | h_lt
  · rw [h_eq]
  · exact ((isConfigOne_iff.1 hu) _ (mem_kLeafSet_iff.1 hc).2 _
      (kRightmostLeaf_le_zero z n) h_lt).le

lemma kPrefVal_configTwo {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) {u : ℤ → ℝ}
    (hu : IsConfigTwo u) (n : ℤ) :
    kPrefVal z u n = u (kLeftmostLeaf z n) := by
  refine le_antisymm (kPrefVal_le_of_mem_kLeafSet (kLeftmostLeaf_mem z n)) ?_
  rw [kPrefVal_eq_u_kColour]
  have hc := kColour_mem_kLeafSet z u n
  rcases eq_or_lt_of_le (kLeftmostLeaf_le_of_mem hc) with h_eq | h_lt
  · rw [← h_eq]
  · exact ((isConfigTwo_iff.1 hu) _ (kLeftmostLeaf_le_zero z n) _
      (mem_kLeafSet_iff.1 hc).2 h_lt).le

theorem tendsto_kPrefVal_iff_kRightmostLeaf_zero {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ)
    {u : ℤ → ℝ} (hu : IsConfigOne u) :
    Tendsto (fun n : ℕ => kPrefVal z u n) atTop (𝓝 (u 0)) ↔
      Tendsto (fun n : ℕ => kRightmostLeaf z n) atTop (𝓝 0) := by
  have hu' : StrictAntiOn u (Set.Iic 0) := fun i hi j hj hij => isConfigOne_iff.1 hu i hi j hj hij
  simp_rw [kPrefVal_configOne z hu]
  constructor
  · intro hlim
    have hlt : u 0 < u (-1) := hu' (by simp) (by simp) (by omega)
    have hev : ∀ᶠ n : ℕ in atTop, u (kRightmostLeaf z n) < u (-1) :=
      (tendsto_order.1 hlim).2 (u (-1)) hlt
    have hev0 : ∀ᶠ n : ℕ in atTop, kRightmostLeaf z n = 0 := by
      filter_upwards [hev] with n hn
      have hle0 := kRightmostLeaf_le_zero z n
      by_contra hne
      rcases eq_or_lt_of_le (by omega : kRightmostLeaf z n ≤ -1) with h1 | hlt1
      · rw [h1] at hn; exact lt_irrefl _ hn
      · exact absurd (hu' hle0 (by simp) hlt1).le (not_le.2 hn)
    exact tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm)
  · intro hlim
    rw [nhds_discrete, tendsto_pure] at hlim
    exact tendsto_const_nhds.congr' (hlim.mono fun n hn => by dsimp; rw [hn])

theorem tendsto_kPrefVal_configTwo_iff {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) {u : ℤ → ℝ}
    (hu : IsConfigTwo u) {a : ℝ} (hu_lim : Tendsto u atBot (𝓝 a)) :
    Tendsto (fun n : ℕ => kPrefVal z u n) atTop (𝓝 a) ↔
      Tendsto (fun n : ℕ => kLeftmostLeaf z n) atTop atBot := by
  have hu' : StrictMonoOn u (Set.Iic 0) := fun i hi j hj hij => isConfigTwo_iff.1 hu i hi j hj hij
  simp_rw [kPrefVal_configTwo z hu]
  constructor
  · intro hlim
    rw [tendsto_atTop_atBot]; intro M; let M' : ℤ := min M 0
    have ha_le : a ≤ u (M' - 1) := by
      refine le_of_tendsto hu_lim ?_
      filter_upwards [eventually_le_atBot (M' - 1)] with j hj
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_rfl
      · exact (hu' (by simp only [Set.mem_Iic]; omega)
          (by simp only [Set.mem_Iic]; omega) hlt).le
    have hlt_M' : a < u M' :=
      ha_le.trans_lt (hu' (by simp only [Set.mem_Iic]; omega) (min_le_right M 0) (by omega))
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (u M') hlt_M')
    refine ⟨N, fun n hn => ?_⟩
    by_contra hnot
    rcases eq_or_lt_of_le (by omega : M' ≤ kLeftmostLeaf z n) with heq | hlt
    · rw [heq] at hN; exact lt_irrefl _ (hN n hn)
    · exact absurd (hu' (min_le_right M 0) (kLeftmostLeaf_le_zero z n) hlt).le
        (not_le.2 (hN n hn))
  · exact fun hlim => hu_lim.comp hlim

/-! ### `k`-choice configuration (iii) measurability and preference bridges -/

private lemma image_subtype_kLeafSet {c : ℕ} (z : Fin c → ℕ → ℕ) (n : ℤ) :
    ((kLeafSet z n).subtype (· ≤ 0)).image Subtype.val = kLeafSet z n := by
  ext i
  simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, hi⟩ => hi, fun hi => ⟨(mem_kLeafSet_iff.1 hi).2, hi⟩⟩

private lemma measurableSet_kLeafSet_eq {Ω : Type*} [MeasurableSpace Ω] {c : ℕ}
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k)) (n : ℤ) (T : Finset ℤ) :
    MeasurableSet {ω | kLeafSet (fun i k => Z i k ω) n = T} := by
  have hm : Measurable (fun x : Fin c → ℕ → ℕ => decide (kLeafSet x n = T)) := by
    refine measurable_of_prefix_k (c := c) (N := n.toNat)
      (Z := fun i k (x : Fin c → ℕ → ℕ) => x i k)
      (f := fun x => decide (kLeafSet x n = T)) ?_ fun i k =>
        (measurable_pi_apply k).comp (measurable_pi_apply i)
    intro x y hxy
    have heq : kLeafSet x n = kLeafSet y n := by
      ext j
      simp only [mem_kLeafSet_iff, kReachSet_congr fun i k _ hk2 => hxy i k hk2]
    rw [heq]
  have hm' := hm.comp (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => hZ i k)
  convert hm' (measurableSet_singleton true) using 1
  ext ω; simp

private lemma inf'_image_subtype_k_eq {s : Finset ℤ} {S : Finset {i : ℤ // i ≤ 0}}
    (hs : s.Nonempty) (hS : S.Nonempty) (heq : s = S.image Subtype.val) (f : ℤ → ℝ) :
    s.inf' hs f = S.inf' hS (fun i => f i.1) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' _ _ fun i hi =>
      Finset.inf'_le f (heq ▸ Finset.mem_image_of_mem Subtype.val hi)
  · exact Finset.le_inf' _ _ fun j hj => by
      rw [heq, Finset.mem_image] at hj
      rcases hj with ⟨i, hi, rfl⟩
      exact Finset.inf'_le (fun i : {i : ℤ // i ≤ 0} => f i.1) hi

private lemma measurable_kPrefVal {Ω : Type*} [MeasurableSpace Ω] {c : ℕ} [NeZero c]
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k))
    {U : ℤ → Ω → ℝ} (hU : ∀ i ≤ 0, Measurable (U i)) (n : ℤ) :
    Measurable fun ω => kPrefVal (fun i k => Z i k ω) (fun i => U i ω) n := by
  intro s hs
  let part : Finset {i : ℤ // i ≤ 0} → Set Ω := fun S =>
    {ω | kLeafSet (fun i k => Z i k ω) n = S.image Subtype.val}
  have hpre : (fun ω => kPrefVal (fun i k => Z i k ω) (fun i => U i ω) n) ⁻¹' s =
      ⋃ S : {S : Finset {i : ℤ // i ≤ 0} // S.Nonempty},
        part S.1 ∩ (fun ω => S.1.inf' S.2 fun i => U i.1 ω) ⁻¹' s := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, part]
    constructor
    · intro hω
      let S₀ : Finset {i : ℤ // i ≤ 0} :=
        (kLeafSet (fun i k => Z i k ω) n).subtype (· ≤ 0)
      have hS₀_img := image_subtype_kLeafSet (fun i k => Z i k ω) n
      have hS₀_ne : S₀.Nonempty := by
        obtain ⟨i, hi⟩ := kLeafSet_nonempty (fun i k => Z i k ω) n
        exact ⟨⟨i, (mem_kLeafSet_iff.1 hi).2⟩, Finset.mem_subtype.2 hi⟩
      refine ⟨⟨S₀, hS₀_ne⟩, hS₀_img.symm, ?_⟩
      rwa [kPrefVal_eq_inf', inf'_image_subtype_k_eq (kLeafSet_nonempty _ _) hS₀_ne hS₀_img.symm]
        at hω
    · rintro ⟨⟨S, hS⟩, heq, hω⟩
      rwa [kPrefVal_eq_inf', inf'_image_subtype_k_eq (kLeafSet_nonempty _ _) hS heq]
  rw [hpre]
  refine MeasurableSet.iUnion fun S => (measurableSet_kLeafSet_eq hZ n _).inter ?_
  have hmeas_inf : Measurable fun ω => S.1.inf' S.2 fun i => U i.1 ω := by
    rcases S with ⟨S, hS⟩
    induction S using Finset.induction_on with
    | empty => exact absurd hS Finset.not_nonempty_empty
    | @insert a T ha ih =>
      by_cases hT : T.Nonempty
      · simp_rw [Finset.inf'_insert hT]; exact (hU a.1 a.2).min (ih hT)
      · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT; simpa using hU a.1 a.2
  exact hmeas_inf hs

private lemma integrable_one_sub_pow_k {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {T : Ω → ℕ}
    (hT : Measurable T) :
    Integrable (fun ω => (1 - ε) ^ T ω) P :=
  Integrable.of_bound
    ((measurable_of_countable fun m : ℕ => (1 - ε) ^ m).comp hT).aestronglyMeasurable 1
    (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.2 hε.2.le) _)]
      exact pow_le_one₀ (sub_nonneg.2 hε.2.le) (by linarith [hε.1]))

private lemma measure_prob_kPrefVal_gt_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    {U : ℤ → Ω → ℝ} (hU : ∀ i ≤ 0, Measurable (U i))
    (hU_law : ∀ i ≤ 0, P.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (hU_indep : iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P)
    (hZU_indep : IndepFun (fun ω i k => Z i k ω)
      (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P)
    {M : Ω → ℕ} {g : (Fin c → ℕ → ℕ) → ℕ}
    (hg : Measurable g) (hMg : ∀ ω, M ω = g (fun i k => Z i k ω))
    (t : ℕ) (n : ℕ → ℤ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    P ({ω | M ω = t} ∩ {ω | ε < kPrefVal (fun i k => Z i k ω)
        (fun i => U i ω) (n t)}) =
      ∫⁻ ω in {ω | M ω = t},
        ENNReal.ofReal ((1 - ε) ^ kNumLeaves (fun i k => Z i k ω) (n t)) ∂P := by
  let Φ : Ω → (Fin c → ℕ → ℕ) := fun ω i k => Z i k ω
  let Ψ : Ω → ({i : ℤ // i ≤ 0} → ℝ) := fun ω i => U i.1 ω
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => hZ i k
  let B : Finset {i : ℤ // i ≤ 0} → Set (Fin c → ℕ → ℕ) := fun S =>
    {x | g x = t ∧ kLeafSet x (n t) = S.image Subtype.val}
  have hB_meas : ∀ S, MeasurableSet (B S) := fun S =>
    (hg (measurableSet_singleton t)).inter
      (measurableSet_kLeafSet_eq (fun i k => (measurable_pi_apply k).comp (measurable_pi_apply i))
        (n t) _)
  let A : Finset {i : ℤ // i ≤ 0} → Set Ω := fun S => Φ ⁻¹' B S
  have hA_meas : ∀ S, MeasurableSet (A S) := fun S => hΦ (hB_meas S)
  have hA_disj : Pairwise fun S₁ S₂ => Disjoint (A S₁) (A S₂) := fun _ _ hne =>
    Set.disjoint_left.2 fun _ h1 h2 =>
      hne (Finset.image_injective Subtype.val_injective (h1.2.symm.trans h2.2))
  have hA_union : (⋃ S : Finset {i : ℤ // i ≤ 0}, A S) = {ω | M ω = t} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, B, A, Φ]
    exact ⟨fun ⟨_, ht, _⟩ => (hMg ω).symm ▸ ht, fun ht =>
      ⟨(kLeafSet (fun i k => Z i k ω) (n t)).subtype (· ≤ 0),
        hMg ω ▸ ht, (image_subtype_kLeafSet _ _).symm⟩⟩
  have hU_prob : ∀ i : {i : ℤ // i ≤ 0}, P (U i.1 ⁻¹' Set.Ioi ε) = ENNReal.ofReal (1 - ε) := by
    intro i; rw [← Measure.map_apply (hU i.1 i.2) measurableSet_Ioi, hU_law i.1 i.2,
      Measure.restrict_apply measurableSet_Ioi]
    have hinter : Set.Ioi ε ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc ε 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hε.1.le.trans h1.le, h2⟩⟩
    rw [hinter, Real.volume_Ioc]
  let E : Set Ω := {ω | ε < kPrefVal (fun i k => Z i k ω) (fun i => U i ω) (n t)}
  have hAE_eq : ∀ S : Finset {i : ℤ // i ≤ 0},
      P (A S ∩ E) = P (A S) * ENNReal.ofReal ((1 - ε) ^ S.card) := fun S => by
    let Uset : Set ({i : ℤ // i ≤ 0} → ℝ) := ⋂ i ∈ S, (fun u => u i) ⁻¹' Set.Ioi ε
    have hUset_meas : MeasurableSet Uset := MeasurableSet.biInter S.countable_toSet fun i _ =>
      (measurable_pi_apply i) measurableSet_Ioi
    have hinter_eq : A S ∩ E = Φ ⁻¹' B S ∩ Ψ ⁻¹' Uset := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq,
        A, E, Uset, B, Φ, Ψ, kPrefVal_eq_inf']
      refine ⟨fun ⟨⟨ht, hleaf⟩, hp⟩ => ⟨⟨ht, hleaf⟩, fun i hi =>
        (Finset.lt_inf'_iff _).1 hp i.1 (hleaf ▸ Finset.mem_image_of_mem _ hi)⟩,
        fun ⟨⟨ht, hleaf⟩, hall⟩ => ⟨⟨ht, hleaf⟩, (Finset.lt_inf'_iff _).2 fun j hj => by
          rw [hleaf, Finset.mem_image] at hj; rcases hj with ⟨i, hi, rfl⟩; exact hall i hi⟩⟩
    rw [hinter_eq, hZU_indep.measure_inter_preimage_eq_mul (B S) Uset (hB_meas S) hUset_meas]
    have hpre_U : Ψ ⁻¹' Uset = ⋂ i ∈ S, U i.1 ⁻¹' Set.Ioi ε := by ext ω; simp [Uset, Ψ]
    rw [hpre_U, hU_indep.meas_biInter (fun i _ => ⟨Set.Ioi ε, measurableSet_Ioi, rfl⟩)]
    simp only [hU_prob, Finset.prod_const]; rw [ENNReal.ofReal_pow (sub_nonneg.2 hε.2.le)]
  have hLHS : P ({ω | M ω = t} ∩ E) =
      ∑' S : Finset {i : ℤ // i ≤ 0}, P (A S) * ENNReal.ofReal ((1 - ε) ^ S.card) := by
    rw [← hA_union, Set.iUnion_inter, measure_iUnion]
    · exact tsum_congr hAE_eq
    · exact fun _ _ hne => (hA_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    · exact fun S => (hA_meas S).inter ((measurable_kPrefVal hZ hU (n t)) measurableSet_Ioi)
  have hM_meas : MeasurableSet {ω | M ω = t} := by
    rw [show {ω | M ω = t} = Φ ⁻¹' (g ⁻¹' {t}) by ext ω; simp [Φ, hMg]]
    exact hΦ (hg (measurableSet_singleton t))
  have hind_eq : (fun ω => {ω | M ω = t}.indicator (fun ω =>
      ENNReal.ofReal ((1 - ε) ^ kNumLeaves (fun i k => Z i k ω) (n t))) ω) =
      fun ω => ∑' S : Finset {i : ℤ // i ≤ 0},
        (A S).indicator (fun _ => ENNReal.ofReal ((1 - ε) ^ S.card)) ω := by
    ext ω
    by_cases hω : ω ∈ {ω | M ω = t}
    · rw [Set.indicator_of_mem hω]
      obtain ⟨S₀, hS₀⟩ := Set.mem_iUnion.1 (hA_union ▸ hω : ω ∈ ⋃ S, A S)
      rw [tsum_eq_single S₀]
      · rw [Set.indicator_of_mem hS₀, kNumLeaves_def, hS₀.2,
          Finset.card_image_of_injective S₀ Subtype.val_injective]
      · intro S hS; rw [Set.indicator_of_notMem]; intro hmem
        exact (Set.disjoint_left.1 (hA_disj hS) hmem hS₀).elim
    · have hzero : (fun S : Finset {i : ℤ // i ≤ 0} =>
          (A S).indicator (fun _ => ENNReal.ofReal ((1 - ε) ^ S.card)) ω) = fun _ => 0 :=
        funext fun S => Set.indicator_of_notMem
          (fun hmem => hω (hA_union ▸ Set.mem_iUnion.2 ⟨S, hmem⟩)) _
      rw [Set.indicator_of_notMem hω, hzero, tsum_zero]
  rw [hLHS, ← lintegral_indicator hM_meas, hind_eq, lintegral_tsum]
  · exact tsum_congr fun S => by
      rw [lintegral_indicator (hA_meas S), setLIntegral_const, mul_comm]
  · exact fun S => (measurable_const.indicator (hA_meas S)).aemeasurable

/-- In configuration (iii) for the `c`-choice model, `P(V_n > ε) = E[(1 - ε)^{Λ_n}]`
for all `ε ∈ (0, 1)`. -/
theorem prob_kPrefVal_gt_configThree {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    {U : ℤ → Ω → ℝ} (hU : ∀ i ≤ 0, Measurable (U i))
    (hU_law : ∀ i ≤ 0, P.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (hU_indep : iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P)
    (hZU_indep : IndepFun (fun ω i k => Z i k ω)
      (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P)
    (n : ℤ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | ε < kPrefVal (fun i k => Z i k ω) (fun i => U i ω) n} =
      ∫ ω, (1 - ε) ^ kNumLeaves (fun i k => Z i k ω) n ∂P := by
  have haux := measure_prob_kPrefVal_gt_aux hZ hU hU_law hU_indep hZU_indep
    (M := fun _ => (0 : ℕ)) (g := fun _ => (0 : ℕ)) measurable_const (fun _ => rfl) 0
    (fun _ => n) hε
  rw [show {ω : Ω | (0 : ℕ) = 0} = Set.univ by ext; simp, Set.univ_inter,
    Measure.restrict_univ] at haux
  have hmeas : Measurable fun ω => (1 - ε) ^ kNumLeaves (fun i k => Z i k ω) n :=
    (measurable_of_countable (fun m : ℕ => (1 - ε) ^ m)).comp (measurable_kNumLeaves hZ n)
  rw [measureReal_def, haux, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => pow_nonneg (sub_nonneg.2 hε.2.le) _) hmeas.aestronglyMeasurable]

/-- In configuration (iii) for the `c`-choice model, `Λ_n → ∞` in probability if and only if
`P(V_n > ε) → 0` for all `ε ∈ (0, 1)`. -/
theorem isWeaklyConsistentConfigThree_iff_tendsto_prob_kPrefVal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    {U : ℤ → Ω → ℝ} (hU : ∀ i ≤ 0, Measurable (U i))
    (hU_law : ∀ i ≤ 0, P.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (hU_indep : iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P)
    (hZU_indep : IndepFun (fun ω i k => Z i k ω)
      (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P) :
    IsWeaklyConsistentConfigThree P (fun n ω => kNumLeaves (fun i k => Z i k ω) n) ↔
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ => P.real
        {ω | ε < kPrefVal (fun i k => Z i k ω) (fun i => U i ω) n}) atTop (𝓝 0) := by
  let Λ : ℕ → Ω → ℕ := fun n ω => kNumLeaves (fun i k => Z i k ω) n
  have hΛ : ∀ n, Measurable (Λ n) := fun n => measurable_kNumLeaves hZ n
  constructor
  · intro hweak ε hε
    rw [isWeaklyConsistentConfigThree_def] at hweak
    simp_rw [prob_kPrefVal_gt_configThree hZ hU hU_law hU_indep hZU_indep _ hε]
    rw [Metric.tendsto_atTop]; intro δ hδ
    have hpow_lim : Tendsto (fun M : ℕ => (1 - ε) ^ (M + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hε.2.le) (by linarith [hε.1])).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 hpow_lim).2 (δ / 2) (by positivity))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hweak M) (δ / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    let A : Set Ω := {ω | Λ n ω ≤ M}
    have hA : MeasurableSet A := (hΛ n) measurableSet_Iic
    have hle_ind : ∀ ω, (1 - ε) ^ Λ n ω ≤
        A.indicator (fun _ => (1 : ℝ)) ω + (1 - ε) ^ (M + 1) := fun ω => by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        have h1 : (1 - ε) ^ Λ n ω ≤ 1 := pow_le_one₀ (sub_nonneg.2 hε.2.le) (by linarith [hε.1])
        linarith [pow_nonneg (sub_nonneg.2 hε.2.le) (M + 1)]
      · rw [Set.indicator_of_notMem hω, zero_add]
        have hgt : M + 1 ≤ Λ n ω := by simp only [A, Set.mem_ofPred_eq] at hω; omega
        exact pow_le_pow_of_le_one (sub_nonneg.2 hε.2.le) (by linarith [hε.1]) hgt
    have hint_le : ∫ ω, (1 - ε) ^ Λ n ω ∂P ≤ P.real A + (1 - ε) ^ (M + 1) :=
      (integral_mono (integrable_one_sub_pow_k hε (hΛ n))
        (((integrable_const 1).indicator hA).add (integrable_const _)) hle_ind).trans_eq (by
          dsimp only [Pi.add_apply]
          rw [integral_add ((integrable_const 1).indicator hA) (integrable_const _),
            integral_indicator hA, setIntegral_const, integral_const, smul_eq_mul, smul_eq_mul]
          simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, mul_one])
    have hdist_n := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist_n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
      pow_nonneg (sub_nonneg.2 hε.2.le) _)]
    linarith [hM M le_rfl]
  · intro hlim
    rw [isWeaklyConsistentConfigThree_def]
    intro M
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
    have hlim_half := hlim (1 / 2) hhalf
    simp_rw [prob_kPrefVal_gt_configThree hZ hU hU_law hU_indep hZU_indep _ hhalf] at hlim_half
    have hbound : ∀ n : ℕ, P.real {ω | Λ n ω ≤ M} ≤
        2 ^ M * ∫ ω, (1 - (1 / 2 : ℝ)) ^ Λ n ω ∂P := fun n => by
      let A : Set Ω := {ω | Λ n ω ≤ M}
      have hA : MeasurableSet A := (hΛ n) measurableSet_Iic
      have hle_ind : ∀ ω, A.indicator (fun _ => (1 / 2 : ℝ) ^ M) ω ≤
          (1 - (1 / 2 : ℝ)) ^ Λ n ω := fun ω => by
        by_cases hω : ω ∈ A
        · simp only [Set.indicator_of_mem hω, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hω
        · rw [Set.indicator_of_notMem hω]; exact pow_nonneg (by norm_num) _
      have hint_ge : (1 / 2 : ℝ) ^ M * P.real A ≤ ∫ ω, (1 - (1 / 2 : ℝ)) ^ Λ n ω ∂P := by
        calc (1 / 2 : ℝ) ^ M * P.real A
            = ∫ ω, A.indicator (fun _ => (1 / 2 : ℝ) ^ M) ω ∂P := by
              rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω, (1 - (1 / 2 : ℝ)) ^ Λ n ω ∂P :=
              integral_mono ((integrable_const _).indicator hA)
                (integrable_one_sub_pow_k hhalf (hΛ n)) hle_ind
      calc P.real A = (2 : ℝ) ^ M * ((1 / 2 : ℝ) ^ M * P.real A) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (2 : ℝ) ^ M * ∫ ω, (1 - (1 / 2 : ℝ)) ^ Λ n ω ∂P :=
            mul_le_mul_of_nonneg_left hint_ge (by positivity)
    exact squeeze_zero (fun _ => measureReal_nonneg) hbound
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ M)).mul hlim_half)

/-! ### Shared `k`-minimum independence and Borel–Cantelli helpers -/

private lemma measurable_kMin {Ω : Type*} [MeasurableSpace Ω] {c : ℕ} [NeZero c]
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k)) (k : ℕ) :
    Measurable fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω) :=
  (measurable_of_countable (f := fun x : Fin c → ℕ =>
    Finset.univ.inf' Finset.univ_nonempty x)).comp (measurable_pi_iff.2 fun i => hZ i k)

private lemma iIndepFun_kMin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P) :
    iIndepFun (fun k ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω)) P := by
  let F : Fin c × ℕ → Ω → ℕ := fun p => Z p.1 p.2
  have hF : ∀ p, Measurable (F p) := fun p => hZ p.1 p.2
  let B : ℕ → Set (Fin c × ℕ) := fun k => (Set.univ : Set (Fin c)) ×ˢ ({k} : Set ℕ)
  have hm : ∀ k, Measurable[blockSigma F (B k)]
      (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω)) := fun k => by
    classical
    let mask : (B k → ℕ) → Fin c → ℕ := fun u i => u ⟨(i, k), Set.mem_univ i, rfl⟩
    have hmask : Measurable mask :=
      measurable_pi_iff.2 fun i => measurable_pi_apply (X := fun _ : B k => ℕ) _
    rw [show (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω)) =
        ((fun x : Fin c → ℕ => Finset.univ.inf' Finset.univ_nonempty x) ∘ mask) ∘
          (fun ω (p : B k) => F p.1 ω) from rfl, blockSigma_eq_comap_restrict]
    exact ((measurable_of_countable _).comp hmask).comp (comap_measurable _)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  induction s using Finset.induction_on with
  | empty => simp [hindep.isProbabilityMeasure.measure_univ]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, MeasurableSet (sets i) := fun i hi => hsets i (Finset.mem_insert_of_mem hi)
    have h1 : MeasurableSet[blockSigma F (B a)]
        ((fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i a ω)) ⁻¹' sets a) :=
      (hm a) (hsets a (Finset.mem_insert_self a s))
    have h2 : MeasurableSet[blockSigma F (⋃ i ∈ s, B i)]
        (⋂ i ∈ s, (fun ω => Finset.univ.inf' Finset.univ_nonempty
          (fun j => Z j i ω)) ⁻¹' sets i) :=
      MeasurableSet.biInter s.countable_toSet fun i hi =>
        ((hm i).mono (blockSigma_mono (Set.subset_biUnion_of_mem hi)) le_rfl) (hs i hi)
    have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) := Set.disjoint_left.2 fun ⟨_, k⟩ hka hks => by
      simp only [B, Set.mem_iUnion, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and,
        exists_prop] at hka hks
      rcases hks with ⟨j, hjs, hj⟩
      exact ha (hka ▸ hj ▸ hjs)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      ((indep_blockSigma_of_disjoint hindep hF hdisj).indepSet_of_measurableSet h1 h2)
        |>.measure_inter_eq_mul, ih hs]

private lemma identDistrib_kMin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) (k : ℕ) :
    IdentDistrib (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω))
      (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω)) P P := by
  have hk := hindep.precomp (g := fun i : Fin c => (i, k)) fun _ _ h => (Prod.mk.inj h).1
  have h0 := hindep.precomp (g := fun i : Fin c => (i, 0)) fun _ _ h => (Prod.mk.inj h).1
  have hmap_k : P.map (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω)) =
      minLaw c (P.map (Z 0 0)) := by
    rw [minLaw_eq_map_of_iid (fun i => hZ i k) hk (fun i => (hid i k).trans (hid 0 k).symm),
      (hid 0 k).map_eq]
  have hmap_0 : P.map (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω)) =
      minLaw c (P.map (Z 0 0)) :=
    minLaw_eq_map_of_iid (fun i => hZ i 0) h0 (fun i => hid i 0)
  exact ⟨(measurable_kMin hZ k).aemeasurable, (measurable_kMin hZ 0).aemeasurable,
    hmap_k.trans hmap_0.symm⟩

private lemma k_zChain_max_one_eq (s : ℕ → ℕ) (n : ℤ) :
    zChain (fun k => max 1 (s k)) n = zChain s n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    by_cases hle : n ≤ 0
    · simp [hle]
    · rw [zChain_pos _ (by omega), zChain_pos s (by omega)]
      have hmax : max (1 : ℤ) ((max 1 (s n.toNat) : ℕ) : ℤ) = max (1 : ℤ) (s n.toNat : ℤ) := by
        omega
      rw [hmax]; congr 1
      have h1 : (1 : ℤ) ≤ max 1 (s n.toNat : ℤ) := le_max_left 1 _
      exact ih _ (by omega) _ rfl

private lemma mem_kReachSet_of_mem_zChain_max_one_min {c : ℕ} [NeZero c] {z : Fin c → ℕ → ℕ}
    {n j : ℤ}
    (hj : j ∈ zChain (fun k => max 1 (Finset.univ.inf' Finset.univ_nonempty (fun i => z i k))) n) :
    j ∈ kReachSet z n :=
  kSChain_subset_kReachSet z n (by rwa [kSChain_def, ← k_zChain_max_one_eq])

private lemma ae_frequently_of_iIndepSet_not_summable_k {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω}
    (hEm : ∀ n, MeasurableSet (E n)) (hind : iIndepSet E P)
    (hnsum : ¬Summable (fun n => P.real (E n))) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, ω ∈ E n := by
  have htsum : (∑' n : ℕ, P (E n)) = ∞ := by
    by_contra hne
    exact hnsum (by simpa only [measureReal_def] using ENNReal.summable_toReal hne)
  have h1 : P (limsup E atTop) = 1 := measure_limsup_eq_one hEm hind htsum
  have hm : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun _ => hEm n
  have hcompl : P (limsup E atTop)ᶜ = 0 := by
    rw [measure_compl hm (measure_ne_top _ _), h1, measure_univ, tsub_self]
  filter_upwards [mem_ae_iff.2 hcompl] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
  change ω ∈ ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), E n at hω
  simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop] at hω
  exact Filter.frequently_atTop.2 hω

private lemma k_integrable_max_one_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℕ} (hX : Measurable X) :
    Integrable (fun ω => ((max 1 (X ω) : ℕ) : ℝ)) P ↔ Integrable (fun ω => (X ω : ℝ)) P := by
  constructor
  · intro hint
    refine hint.mono' (measurable_from_top.comp hX).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.2 (le_max_right 1 _)
  · intro hint
    refine ((integrable_const (1 : ℝ)).add hint).mono'
      (measurable_from_top.comp (measurable_const.max hX)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    dsimp only [Pi.add_apply]
    exact_mod_cast (by omega : max 1 (X ω) ≤ 1 + X ω)

private lemma k_map_max_one_singleton_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (hX : Measurable X) :
    P.map (fun ω => max 1 (X ω)) {0} = 0 := by
  rw [Measure.map_apply (measurable_const.max hX) (measurableSet_singleton 0)]
  have hempty : (fun ω => max 1 (X ω)) ⁻¹' {0} = ∅ := by ext ω; simp
  rw [hempty, measure_empty]

private lemma k_measureReal_Ici_eq_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℕ} (hX : Measurable X) (hY : Measurable Y)
    (hid : IdentDistrib X Y P P) (c : ℕ) :
    P.real {ω | c ≤ X ω} = P.real {ω | c ≤ Y ω} := by
  change P.real (X ⁻¹' Set.Ici c) = P.real (Y ⁻¹' Set.Ici c)
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hX measurableSet_Ici,
    ← Measure.map_apply hY measurableSet_Ici, hid.map_eq]

private lemma k_pProb_map_eq_measureReal_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} (hX : Measurable X) (c : ℕ) :
    pProb (P.map X) c = P.real {ω | c ≤ X ω} := by
  rw [pProb_def, measureReal_def, measureReal_def, Measure.map_apply hX measurableSet_Ici]
  rfl

/-! ### Section 5 theorems: `k`-choice generalizations (`Surf2arXiv.tex:1035-1088`) -/

/-- Section 5 Theorem 1 (`Surf2arXiv.tex:1036-1040`): if `q_i > 0` for all `i ≥ 1` and `E Z = ∞`,
then `L_n → -∞` almost surely in the `c`-choice model (strong consistency in config (ii)). -/
theorem k_M_diverges_as {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    (hinf : ¬Integrable (fun ω => (Z 0 0 ω : ℝ)) P)
    (hq_pos : ∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0 0)) i) :
    IsStronglyConsistentConfigTwo P
      (fun n ω => kLeftmostLeaf (fun i r => Z i r ω) n) := by
  have hind0 : iIndepFun (Z 0) P :=
    hindep.precomp (g := fun k : ℕ => ((0 : Fin c), k)) fun _ _ h => (Prod.mk.inj h).2
  have htwo := M_diverges_as (Z := Z 0) (W := Z 0) (hZ 0) hind0 (hid 0) hinf hq_pos
  rw [isStronglyConsistentConfigTwo_def] at htwo ⊢
  filter_upwards [htwo] with ω hω
  exact tendsto_atBot_mono
    (fun n => kLeftmostLeaf_le_leftmostLeaf (fun i r => Z i r ω) 0 0 n) hω

/-- Weak consistency in configuration (ii) follows from `k_M_diverges_as`. -/
theorem k_M_diverges_weak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    (hinf : ¬Integrable (fun ω => (Z 0 0 ω : ℝ)) P)
    (hq_pos : ∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0 0)) i) :
    IsWeaklyConsistentConfigTwo P
      (fun n ω => kLeftmostLeaf (fun i r => Z i r ω) n) :=
  isStronglyConsistentConfigTwo.weak (fun n : ℕ => measurable_kLeftmostLeaf hZ n)
    (k_M_diverges_as hZ hindep hid hinf hq_pos)

/-- Union bound `P(L_∞ ≤ -x) ≤ c ∑_{n=1}^∞ p_{n+x}` for `x ≥ 1` in the `c`-choice model. -/
theorem prob_exists_kLeftmostLeaf_le_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    (hint : Integrable (fun ω => (Z 0 0 ω : ℝ)) P) {x : ℕ} (hx : 1 ≤ x) :
    P.real {ω | ∃ n : ℕ, kLeftmostLeaf (fun i r => Z i r ω) n ≤ -(x : ℤ)} ≤
      (c : ℝ) * ∑' n : ℕ, pProb (P.map (Z 0 0)) (n + 1 + x) := by
  let μ : Measure ℕ := P.map (Z 0 0)
  have hsum_all : Summable (fun k : ℕ => pProb μ (k + 1)) := by
    have heq : (fun k : ℕ => pProb μ (k + 1)) = fun k : ℕ => P.real {ω | k + 1 ≤ Z 0 0 ω} :=
      funext fun k => k_pProb_map_eq_measureReal_Ici (hZ 0 0) (k + 1)
    rw [heq]
    exact (integrable_natCast_iff_summable_tail (hZ 0 0)).1 hint
  have hsum_shift : Summable (fun n : ℕ => pProb μ (n + 1 + x)) := by
    simpa only [Nat.add_assoc, Nat.add_comm x 1] using (summable_nat_add_iff x).2 hsum_all
  have hsub : {ω | ∃ n : ℕ, kLeftmostLeaf (fun i r => Z i r ω) n ≤ -(x : ℤ)} ⊆
      ⋃ i : Fin c, ⋃ n : ℕ, {ω | n + 1 + x ≤ Z i (n + 1) ω} := by
    intro ω ⟨n, hn⟩
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hln := kLeftmostLeaf_gt_of_forall_sub_gt hx (z := fun i r => Z i r ω) (n := n)
      fun i m hm1 _ => by
        obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
        have hzi : Z i (r + 1) ω < r + 1 + x := hnot i r
        omega
    exact absurd hln (not_lt.2 hn)
  have hreal_i : ∀ i : Fin c,
      P.real (⋃ n : ℕ, {ω | n + 1 + x ≤ Z i (n + 1) ω}) ≤ ∑' n : ℕ, pProb μ (n + 1 + x) := by
    intro i
    have henn : P (⋃ n : ℕ, {ω | n + 1 + x ≤ Z i (n + 1) ω}) ≤
        ENNReal.ofReal (∑' n : ℕ, pProb μ (n + 1 + x)) := by
      have hle := measure_iUnion_le (μ := P) (fun n : ℕ => {ω | n + 1 + x ≤ Z i (n + 1) ω})
      have heq : ∀ n : ℕ, P {ω | n + 1 + x ≤ Z i (n + 1) ω} =
          ENNReal.ofReal (pProb μ (n + 1 + x)) := fun n => by
        change P (Z i (n + 1) ⁻¹' Set.Ici (n + 1 + x)) = _
        rw [← Measure.map_apply (hZ i (n + 1)) measurableSet_Ici, (hid i (n + 1)).map_eq,
          pProb_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp_rw [heq] at hle
      rwa [← ENNReal.ofReal_tsum_of_nonneg (fun _ => pProb_nonneg μ _) hsum_shift] at hle
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq
      (ENNReal.toReal_ofReal (tsum_nonneg fun _ => pProb_nonneg μ _))
  calc P.real {ω | ∃ n : ℕ, kLeftmostLeaf (fun i r => Z i r ω) n ≤ -(x : ℤ)}
      ≤ P.real (⋃ i : Fin c, ⋃ n : ℕ, {ω | n + 1 + x ≤ Z i (n + 1) ω}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i : Fin c, P.real (⋃ n : ℕ, {ω | n + 1 + x ≤ Z i (n + 1) ω}) :=
        measureReal_iUnion_fintype_le
          (fun i => ⋃ n : ℕ, {ω | n + 1 + x ≤ Z i (n + 1) ω})
    _ ≤ ∑ _i : Fin c, (∑' n : ℕ, pProb μ (n + 1 + x)) := Finset.sum_le_sum fun i _ => hreal_i i
    _ = (c : ℝ) * ∑' n : ℕ, pProb μ (n + 1 + x) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Section 5 Theorem 3 (`Surf2arXiv.tex:1068-1071`): if `E Z < ∞`, then in the `c`-choice model
`L_∞ > -∞` a.s., `(R_n)`, `(L_n)`, and `(Λ_n)` are a.s. bounded, configuration (i) is strongly
consistent, and configurations (ii) and (iii) fail both weakly and strongly. -/
theorem k_thm_M_bounded_as {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k))
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    (hint : Integrable (fun ω => (Z 0 0 ω : ℝ)) P) :
    (∀ᵐ ω ∂P, BddBelow
      (Set.range fun n : ℕ => kLeftmostLeaf (fun i r => Z i r ω) n)) ∧
    IsStronglyConsistentConfigOne P
      (fun n ω => kRightmostLeaf (fun i r => Z i r ω) n) ∧
    (∀ᵐ ω ∂P, BddAbove
      (Set.range fun n : ℕ => (kNumLeaves (fun i r => Z i r ω) n : ℝ))) ∧
    ¬IsWeaklyConsistentConfigTwo P
      (fun n ω => kLeftmostLeaf (fun i r => Z i r ω) n) ∧
    ¬IsStronglyConsistentConfigTwo P
      (fun n ω => kLeftmostLeaf (fun i r => Z i r ω) n) ∧
    ¬IsWeaklyConsistentConfigThree P
      (fun n ω => kNumLeaves (fun i r => Z i r ω) n) ∧
    ¬IsStronglyConsistentConfigThree P
      (fun n ω => kNumLeaves (fun i r => Z i r ω) n) := by
  let L : ℕ → Ω → ℤ := fun n ω => kLeftmostLeaf (fun i r => Z i r ω) n
  let R : ℕ → Ω → ℤ := fun n ω => kRightmostLeaf (fun i r => Z i r ω) n
  let Λ : ℕ → Ω → ℕ := fun n ω => kNumLeaves (fun i r => Z i r ω) n
  have hL_meas : ∀ n, Measurable (L n) := fun n => measurable_kLeftmostLeaf hZ n
  have hΛ_meas : ∀ n, Measurable (Λ n) := fun n => measurable_kNumLeaves hZ n
  let μ : Measure ℕ := P.map (Z 0 0)
  have hsum_all : Summable (fun k : ℕ => pProb μ (k + 1)) := by
    have heq : (fun k : ℕ => pProb μ (k + 1)) = fun k : ℕ => P.real {ω | k + 1 ≤ Z 0 0 ω} :=
      funext fun k => k_pProb_map_eq_measureReal_Ici (hZ 0 0) (k + 1)
    rw [heq]
    exact (integrable_natCast_iff_summable_tail (hZ 0 0)).1 hint
  let S := ∑' k : ℕ, pProb μ (k + 1)
  have htail_lim : Tendsto (fun x : ℕ => (c : ℝ) * ∑' n : ℕ, pProb μ (n + 1 + x)) atTop (𝓝 0) := by
    have heq : ∀ x : ℕ, ∑' n : ℕ, pProb μ (n + 1 + x) =
        S - ∑ k ∈ Finset.range x, pProb μ (k + 1) := fun x => by
      have hadd := hsum_all.sum_add_tsum_nat_add x
      simp_rw [show ∀ i : ℕ, i + x + 1 = i + 1 + x from fun _ => by omega] at hadd
      dsimp [S]; linarith
    simp_rw [heq]
    have hsub := (tendsto_const_nhds (x := S)).sub hsum_all.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub
    simpa only [mul_zero] using (tendsto_const_nhds (x := (c : ℝ))).mul hsub
  let E : ℕ → Set Ω := fun x => {ω | ∃ n : ℕ, L n ω ≤ -(x : ℤ)}
  have hE_meas : ∀ x, MeasurableSet (E x) := fun x => by
    rw [show E x = ⋃ n : ℕ, L n ⁻¹' Set.Iic (-(x : ℤ)) by ext; simp [E]]
    exact MeasurableSet.iUnion fun n => (hL_meas n) measurableSet_Iic
  have hE_anti : Antitone (fun x : ℕ => E (x + 1)) := fun _ _ hx _ ⟨n, hn⟩ => ⟨n, by omega⟩
  have hP_inter : P (⋂ x : ℕ, E (x + 1)) = 0 := by
    have hlim_real : Tendsto (fun x : ℕ => P.real (E (x + 1))) atTop
        (𝓝 (P.real (⋂ x : ℕ, E (x + 1)))) := by
      simpa only [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
          (tendsto_measure_iInter_atTop (fun x => (hE_meas (x + 1)).nullMeasurableSet)
            hE_anti ⟨0, measure_ne_top _ _⟩)
    have hzero : Tendsto (fun x : ℕ => P.real (E (x + 1))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => measureReal_nonneg)
        (fun x => prob_exists_kLeftmostLeaf_le_le hZ hid hint (by omega : 1 ≤ x + 1))
        (htail_lim.comp (tendsto_add_atTop_nat 1))
    have hreal_0 := tendsto_nhds_unique hlim_real hzero
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal_0
    exact hreal_0.resolve_right (measure_ne_top _ _)
  have hL_bdd : ∀ᵐ ω ∂P, BddBelow (Set.range fun n : ℕ => L n ω) := by
    have hae : ∀ᵐ ω ∂P, ω ∉ ⋂ x : ℕ, E (x + 1) :=
      ae_iff.2 (by convert hP_inter using 2; ext ω; simp)
    filter_upwards [hae] with ω hω
    simp only [Set.mem_iInter, not_forall, E] at hω
    obtain ⟨x, hx⟩ := hω
    refine ⟨-((x + 1 : ℕ) : ℤ), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_contra hlt; exact hx ⟨n, by dsimp [L] at *; omega⟩
  have hR_strong : IsStronglyConsistentConfigOne P R := by
    rw [isStronglyConsistentConfigOne_def]
    filter_upwards [hL_bdd] with ω ⟨b, hb⟩
    refine ⟨(b.natAbs : ℝ), fun n _ => ?_⟩
    have hbn : b ≤ L n ω := hb ⟨n, rfl⟩
    have hLR := kLeftmostLeaf_le_kRightmostLeaf (fun i r => Z i r ω) n
    have hR0 := kRightmostLeaf_le_zero (fun i r => Z i r ω) n
    dsimp [L, R] at hbn ⊢; rw [abs_le]
    exact ⟨by simpa using Int.cast_le (R := ℝ).2 (by omega : -(b.natAbs : ℤ) ≤
        kRightmostLeaf (fun i r => Z i r ω) n),
      by simpa using Int.cast_le (R := ℝ).2 (by omega :
        kRightmostLeaf (fun i r => Z i r ω) n ≤ (b.natAbs : ℤ))⟩
  have hΛ_bdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun n : ℕ => (Λ n ω : ℝ)) := by
    filter_upwards [hL_bdd] with ω ⟨b, hb⟩
    refine ⟨(b.natAbs + 1 : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hbn : b ≤ L n ω := hb ⟨n, rfl⟩
    have hL0 := kLeftmostLeaf_le_zero (fun i r => Z i r ω) n
    have hcard := kNumLeaves_le_natAbs_kLeftmostLeaf_add_one (fun i r => Z i r ω) n
    dsimp [L, Λ] at hbn ⊢
    exact_mod_cast hcard.trans (by omega : (kLeftmostLeaf (fun i r => Z i r ω) n).natAbs + 1 ≤
      b.natAbs + 1)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 ((tendsto_order.1 htail_lim).2 (1 / 2) (by norm_num))
  let x : ℕ := max 1 x₀
  have hEx_lt : P.real (E x) < 1 / 2 :=
    (prob_exists_kLeftmostLeaf_le_le hZ hid hint (le_max_left 1 x₀)).trans_lt
      (hx₀ x (le_max_right 1 x₀))
  have hEx_compl : ∀ ω ∈ (E x)ᶜ, ∀ n : ℕ, -(x : ℤ) < L n ω := fun ω hω n => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, E, not_exists, not_le] at hω; exact hω n
  have hcontra : ∀ {S : Set Ω}, (E x)ᶜ ⊆ S → ¬P.real S < 1 / 2 := fun hsub hlt => by
    have h1 := measureReal_mono (μ := P) hsub
    rw [measureReal_compl (hE_meas x), measureReal_def, measure_univ, ENNReal.toReal_one] at h1
    linarith
  have hweak2 : ¬IsWeaklyConsistentConfigTwo P L := fun hweak => by
    rw [isWeaklyConsistentConfigTwo_def] at hweak
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (hweak (-(x : ℤ) + 1)) (1 / 2) (by norm_num)
    have hdist := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hcontra (fun ω hω => by
      change -(x : ℤ) + 1 ≤ L n ω; have := hEx_compl ω hω n; omega) hdist
  have hweak3 : ¬IsWeaklyConsistentConfigThree P Λ := fun hweak => by
    rw [isWeaklyConsistentConfigThree_def] at hweak
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (hweak (x + 1)) (1 / 2) (by norm_num)
    have hdist := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hcontra (fun ω hω => by
      have hLn : -(x : ℤ) < kLeftmostLeaf (fun i r => Z i r ω) n := hEx_compl ω hω n
      have hL0 := kLeftmostLeaf_le_zero (fun i r => Z i r ω) n
      have hcard := kNumLeaves_le_natAbs_kLeftmostLeaf_add_one (fun i r => Z i r ω) n
      dsimp [Λ]; omega) hdist
  exact ⟨hL_bdd, hR_strong, hΛ_bdd, hweak2, fun hs => hweak2 (isStronglyConsistentConfigTwo.weak
    hL_meas hs), hweak3, fun hs => hweak3 (isStronglyConsistentConfigThree.weak hΛ_meas hs)⟩

/-- Section 5 Theorem 4 (`Surf2arXiv.tex:1073-1078`): if `E min_{1 ≤ i ≤ c} Z^(i) = ∞`,
then `liminf Λ_n ≤ c` almost surely, so configuration (iii) is not strongly consistent. -/
theorem k_as_thm_Emin_eq_infty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    (hinf : ¬Integrable (fun ω =>
      ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ)) P) :
    (∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, kNumLeaves (fun i r => Z i r ω) n ≤ c) ∧
      ¬IsStronglyConsistentConfigThree P
        (fun n ω => kNumLeaves (fun i r => Z i r ω) n) := by
  let M : ℕ → Ω → ℕ := fun k ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω)
  have hM_meas : ∀ k, Measurable (M k) := measurable_kMin hZ
  have hM_ind : iIndepFun M P := iIndepFun_kMin hZ hindep
  have hM_id : ∀ k, IdentDistrib (M k) (M 0) P P := identDistrib_kMin hZ hindep hid
  let E : ℕ → Set Ω := fun n => {ω | n + 1 ≤ M (n + 1) ω}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n => (hM_meas (n + 1)) measurableSet_Ici
  have hE_ind : iIndepSet E P := by
    have hshift : iIndepFun (fun n => M (n + 1)) P :=
      hM_ind.precomp (g := fun n : ℕ => n + 1) (fun _ _ h => Nat.succ.inj h)
    change iIndepSet (fun n => M (n + 1) ⁻¹' Set.Ici (n + 1)) P
    rw [iIndepSet_iff_meas_biInter fun n => (hM_meas (n + 1)) measurableSet_Ici]
    intro s
    exact hshift.meas_biInter fun i _ => ⟨Set.Ici (i + 1), measurableSet_Ici, rfl⟩
  have hnsum : ¬Summable (fun n : ℕ => P.real (E n)) := by
    have heq : (fun n : ℕ => P.real {ω | n + 1 ≤ M 0 ω}) = fun n : ℕ => P.real (E n) := by
      ext n
      exact k_measureReal_Ici_eq_of_identDistrib (hM_meas 0) (hM_meas (n + 1))
        (hM_id (n + 1)).symm (n + 1)
    rw [integrable_natCast_iff_summable_tail (hM_meas 0), heq] at hinf
    exact hinf
  have hae_freq : ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      kNumLeaves (fun i r => Z i r ω) n ≤ c := by
    filter_upwards [ae_frequently_of_iIndepSet_not_summable_k hE_meas hE_ind hnsum] with ω hω
    rw [Filter.frequently_atTop] at hω ⊢
    intro N; obtain ⟨n, hnN, hnM⟩ := hω N
    exact ⟨n + 1, by omega, kNumLeaves_le_of_min_ge (by omega : 1 ≤ n + 1) hnM⟩
  refine ⟨hae_freq, fun hstrong => ?_⟩
  rw [isStronglyConsistentConfigThree_def] at hstrong
  obtain ⟨ω, hfreq, hlim⟩ := (hae_freq.and hstrong).exists
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 hlim (c + 1)
  obtain ⟨n, hnN, hnc⟩ := Filter.frequently_atTop.1 hfreq N
  have := hN n hnN; omega

/-- Strong consistency in configuration (iii) implies `V_n → 0` a.s. in the `c`-choice model. -/
theorem ae_tendsto_kPrefVal_of_isStronglyConsistentConfigThree {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    {U : ℤ → Ω → ℝ} (hU : ∀ i ≤ 0, Measurable (U i))
    (hU_law : ∀ i ≤ 0, P.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (hU_indep : iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P)
    (hZU_indep : IndepFun (fun ω i k => Z i k ω)
      (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P)
    (hstrong : IsStronglyConsistentConfigThree P
      (fun n ω => kNumLeaves (fun i r => Z i r ω) n)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => kPrefVal (fun i r => Z i r ω) (fun i => U i ω) n) atTop (𝓝 0) := by
  let Λ : ℕ → Ω → ℕ := fun n ω => kNumLeaves (fun i r => Z i r ω) n
  let V : ℕ → Ω → ℝ := fun n ω => kPrefVal (fun i r => Z i r ω) (fun i => U i ω) n
  have hint_min : Integrable (fun ω =>
      ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ)) P := by
    by_contra hinf
    exact (k_as_thm_Emin_eq_infty hZ hindep hid hinf).2 hstrong
  let M' : ℕ → Ω → ℕ := fun k ω =>
    max 1 (Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω))
  have hM'_meas : ∀ k, Measurable (M' k) := fun k => measurable_const.max (measurable_kMin hZ k)
  obtain ⟨K, _, hbar⟩ := exists_windowBarrierTime_of_integrable hM'_meas
    ((iIndepFun_kMin hZ hindep).comp (fun _ => max 1) (fun _ => measurable_from_top))
    (fun k => (identDistrib_kMin hZ hindep hid k).comp measurable_from_top)
    (k_map_max_one_singleton_zero (measurable_kMin hZ 0))
    ((k_integrable_max_one_iff (measurable_kMin hZ 0)).2 hint_min)
  have hΛ_tm_meas : ∀ (T : Ω → ℕ) (m r : ℕ), Measurable T →
      Measurable fun ω => Λ (m + T ω + r) ω := fun T m r hT s hs => by
    have hpre : (fun ω => Λ (m + T ω + r) ω) ⁻¹' s =
        ⋃ t : ℕ, {ω | T ω = t} ∩ ((fun ω => Λ (m + t + r) ω) ⁻¹' s) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨T ω, rfl, h⟩, fun ⟨t, ht, h⟩ => ht ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun t =>
      (hT (measurableSet_singleton t)).inter (measurable_kNumLeaves hZ (m + t + r) hs)
  have hfreq_zero : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      P {ω | ∃ᶠ n in atTop, ε < V n ω} = 0 := fun ε hε => by
    have hle_m : ∀ m : ℕ, P {ω | ∃ᶠ n in atTop, ε < V n ω} ≤
        ∑ r ∈ Finset.range K, ENNReal.ofReal
          (∫ ω, (1 - ε) ^ Λ (m + windowBarrierTime K (fun k => M' (m + k) ω) + r) ω ∂P) := by
      intro m
      let t_m : Ω → ℕ := fun ω => windowBarrierTime K (fun k => M' (m + k) ω)
      let g_m : (Fin c → ℕ → ℕ) → ℕ := fun x => windowBarrierTime K
        (fun k => max 1 (Finset.univ.inf' Finset.univ_nonempty (fun i => x i (m + k))))
      have hg_m : Measurable g_m := (measurable_windowBarrierTime K).comp
        (measurable_pi_iff.2 fun k => measurable_const.max
          ((measurable_of_countable (f := fun v : Fin c → ℕ =>
            Finset.univ.inf' Finset.univ_nonempty v)).comp
            (measurable_pi_iff.2 fun i =>
              (measurable_pi_apply (m + k)).comp (measurable_pi_apply i))))
      have ht_m : Measurable t_m :=
        hg_m.comp (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => hZ i k)
      have hsub_ae : {ω | ∃ᶠ n in atTop, ε < V n ω} ≤ᵐ[P]
          ⋃ r ∈ Finset.range K, ⋃ t : ℕ, {ω | t_m ω = t} ∩ {ω | ε < V (m + t + r) ω} := by
        filter_upwards [hbar m] with ω hω hfreq
        obtain ⟨n, hn_ge, hn_V⟩ := Filter.frequently_atTop.1 hfreq (m + t_m ω + K)
        obtain ⟨j, hj_mem, hj_chain⟩ := hω n hn_ge
        rw [Finset.mem_Ico] at hj_mem
        have hj_reach : (j : ℤ) ∈ kReachSet (fun i k => Z i k ω) n :=
          mem_kReachSet_of_mem_zChain_max_one_min hj_chain
        have hV_le : V n ω ≤ V j ω := by
          simp only [V, kPrefVal_eq_inf']
          exact Finset.inf'_mono (fun i => U i ω) (kLeafSet_subset_of_mem hj_reach) _
        let t := t_m ω
        change m + t ≤ j ∧ j < m + t + K at hj_mem
        refine Set.mem_iUnion.2 ⟨j - (m + t), Set.mem_iUnion.2 ⟨Finset.mem_range.2 (by omega),
          Set.mem_iUnion.2 ⟨t, rfl, ?_⟩⟩⟩
        have hj_eq : ((m + t + (j - (m + t)) : ℕ) : ℤ) = (j : ℤ) := by omega
        change ε < kPrefVal (fun i r => Z i r ω) (U · ω) ((m + t + (j - (m + t)) : ℕ) : ℤ)
        rw [hj_eq]; exact hn_V.trans_le hV_le
      refine (measure_mono_ae hsub_ae).trans ((measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun r _ => ?_))
      have hdisj_t : Pairwise fun t₁ t₂ : ℕ => Disjoint
          ({ω | t_m ω = t₁} ∩ {ω | ε < V (m + t₁ + r) ω})
          ({ω | t_m ω = t₂} ∩ {ω | ε < V (m + t₂ + r) ω}) := fun _ _ hne =>
        Set.disjoint_left.2 fun _ h1 h2 => hne (h1.1.symm.trans h2.1)
      have hm_t : ∀ t : ℕ, MeasurableSet ({ω | t_m ω = t} ∩ {ω | ε < V (m + t + r) ω}) :=
        fun t => (ht_m (measurableSet_singleton t)).inter
          ((measurable_kPrefVal hZ hU (m + t + r)) measurableSet_Ioi)
      rw [measure_iUnion hdisj_t hm_t]
      have hterm_t : ∀ t : ℕ, P ({ω | t_m ω = t} ∩ {ω | ε < V (m + t + r) ω}) =
          ∫⁻ ω in {ω | t_m ω = t},
            ENNReal.ofReal ((1 - ε) ^ Λ (m + t_m ω + r) ω) ∂P := fun t => by
        change P ({ω | g_m (fun i k => Z i k ω) = t} ∩
          {ω | ε < kPrefVal (fun i k => Z i k ω) (fun i => U i ω)
            ((m + t + r : ℕ) : ℤ)}) = _
        rw [measure_prob_kPrefVal_gt_aux hZ hU hU_law hU_indep hZU_indep hg_m
          (fun _ => rfl) t (fun s => ((m + s + r : ℕ) : ℤ)) hε]
        exact setLIntegral_congr_fun (ht_m (measurableSet_singleton t)) fun ω hω => by
          rw [Set.mem_ofPred_eq] at hω; change t_m ω = t at hω; rw [hω]
      simp_rw [hterm_t]
      have hind_eq : (fun ω => ENNReal.ofReal ((1 - ε) ^ Λ (m + t_m ω + r) ω)) =
          fun ω => ∑' t : ℕ, ({ω | t_m ω = t}).indicator
            (fun ω => ENNReal.ofReal ((1 - ε) ^ Λ (m + t_m ω + r) ω)) ω := by
        ext ω
        rw [tsum_eq_single (t_m ω)]
        · rw [Set.indicator_of_mem rfl]
        · intro t ht; exact Set.indicator_of_notMem (fun h => ht (Set.mem_ofPred_eq.mp h).symm) _
      refine le_of_eq ?_
      have hpow_m : Measurable fun ω => (1 - ε) ^ Λ (m + t_m ω + r) ω :=
        (measurable_of_countable _).comp (hΛ_tm_meas t_m m r ht_m)
      rw [ofReal_integral_eq_lintegral_ofReal
        (integrable_one_sub_pow_k hε (hΛ_tm_meas t_m m r ht_m))
        (ae_of_all _ fun _ => pow_nonneg (sub_nonneg.2 hε.2.le) _)]
      conv_rhs => rw [hind_eq]
      have hltsum : ∫⁻ ω, ∑' t : ℕ, ({ω | t_m ω = t}).indicator
          (fun ω => ENNReal.ofReal ((1 - ε) ^ Λ (m + t_m ω + r) ω)) ω ∂P =
          ∑' t : ℕ, ∫⁻ ω, ({ω | t_m ω = t}).indicator
            (fun ω => ENNReal.ofReal ((1 - ε) ^ Λ (m + t_m ω + r) ω)) ω ∂P :=
        lintegral_tsum fun t =>
          (hpow_m.ennreal_ofReal.indicator (ht_m (measurableSet_singleton t))).aemeasurable
      rw [hltsum]
      exact tsum_congr fun t => (lintegral_indicator (ht_m (measurableSet_singleton t)) _).symm
    have hlim_r : ∀ r : ℕ, Tendsto (fun m : ℕ => ∫ ω, (1 - ε) ^ Λ
        (m + windowBarrierTime K (fun k => M' (m + k) ω) + r) ω ∂P) atTop (𝓝 0) := fun r => by
      rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun m => ?_)
        (integrable_const 1) (fun _ => ae_of_all _ fun _ => ?_) ?_
      · exact ((measurable_of_countable _).comp (hΛ_tm_meas _ m r
          ((measurable_windowBarrierTime K).comp
            (measurable_pi_iff.2 fun k => hM'_meas (m + k))))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.2 hε.2.le) _)]
        exact pow_le_one₀ (sub_nonneg.2 hε.2.le) (by linarith [hε.1])
      · rw [isStronglyConsistentConfigThree_def] at hstrong
        filter_upwards [hstrong] with ω hω
        have hidx : Tendsto (fun m : ℕ => m + windowBarrierTime K (fun k => M' (m + k) ω) + r)
            atTop atTop :=
          tendsto_atTop_mono (fun m => (Nat.le_add_right m _).trans (Nat.le_add_right _ r))
            tendsto_id
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hε.2.le)
          (by linarith [hε.1])).comp (hω.comp hidx)
    have hsum_lim : Tendsto (fun m : ℕ => ∑ r ∈ Finset.range K, ENNReal.ofReal
        (∫ ω, (1 - ε) ^ Λ (m + windowBarrierTime K (fun k => M' (m + k) ω) + r) ω ∂P))
        atTop (𝓝 0) := by
      have hlim_term : ∀ r : ℕ, Tendsto (fun m : ℕ => ENNReal.ofReal (∫ ω, (1 - ε) ^ Λ
          (m + windowBarrierTime K (fun k => M' (m + k) ω) + r) ω ∂P)) atTop (𝓝 0) :=
        fun r => by simpa using ENNReal.tendsto_ofReal (hlim_r r)
      induction Finset.range K using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; simpa only [zero_add] using (hlim_term a).add ih
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hsum_lim hle_m) bot_le
  have hae_nonneg : ∀ᵐ ω ∂P, ∀ i ≤ 0, 0 ≤ U i ω := by
    rw [ae_all_iff]; intro i; by_cases hi : i ≤ 0
    · have hzero : P {ω | ¬0 ≤ U i ω} = 0 := by
        change P (U i ⁻¹' (Set.Ici (0 : ℝ))ᶜ) = 0
        rw [← Measure.map_apply (hU i hi) measurableSet_Ici.compl, hU_law i hi,
          Measure.restrict_apply measurableSet_Ici.compl,
          show (Set.Ici (0 : ℝ))ᶜ ∩ Set.Icc 0 1 = ∅ by
            ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ici, Set.mem_Icc,
              Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, _⟩; exact h1 h2,
          measure_empty]
      filter_upwards [ae_iff.2 hzero] with ω hω _; exact hω
    · exact ae_of_all _ fun _ h => absurd h hi
  have hae_le : ∀ᵐ ω ∂P, ∀ k : ℕ, ¬∃ᶠ n in atTop, 1 / ((k : ℝ) + 2) < V n ω := by
    rw [ae_all_iff]; intro k
    have hε : (1 / ((k : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
    exact ae_iff.2 (by convert hfreq_zero _ hε using 2; ext ω; simp [Filter.frequently_atTop])
  filter_upwards [hae_nonneg, hae_le] with ω hU_nn hno_freq
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.not_frequently.1 (hno_freq k))
  refine ⟨N, fun n hn => ?_⟩
  have hV_nn : 0 ≤ V n ω := by
    dsimp [V]; rw [kPrefVal_eq_u_kColour]
    exact hU_nn _ (mem_kLeafSet_iff.1 (kColour_mem_kLeafSet _ _ n)).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hV_nn]
  exact lt_of_le_of_lt (not_lt.1 (hN n hn)) (lt_of_le_of_lt (by gcongr; linarith) hk)

/-- Moderate-tail strong consistency for preference values `V_n → 0` a.s. in configuration (iii)
in the `c`-choice (`c ≥ 2`) model (`Surf2arXiv.tex:1054-1064`). -/
theorem ae_tendsto_kPrefVal_moderate_configThree {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] (hc : 2 ≤ c) {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    (hpos : P.map (Z 0 0) {0} = 0) (haper : IsAperiodicDist (P.map (Z 0 0)))
    (hinf : ¬Integrable (fun ω => (Z 0 0 ω : ℝ)) P)
    (hint : Integrable (fun ω =>
      ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ)) P)
    {U : ℤ → Ω → ℝ} (hU : ∀ i ≤ 0, Measurable (U i))
    (hU_law : ∀ i ≤ 0, P.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (hU_indep : iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P)
    (hZU_indep : IndepFun (fun ω i k => Z i k ω)
      (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => kPrefVal (fun i r => Z i r ω) (fun i => U i ω) n) atTop (𝓝 0) :=
  ae_tendsto_kPrefVal_of_isStronglyConsistentConfigThree hZ hindep hid hU hU_law hU_indep hZU_indep
    (k_L_to_infinity_as hc hZ hindep hid hpos haper hinf hint)

/-- Section 5 Theorem 5, part (i) (`Surf2arXiv.tex:1083`): if `E min_{1 ≤ i ≤ c} Z^(i) < ∞`,
then `(R_n)_{n ≥ 1}` is almost surely bounded (without requiring `q_1 > 0`). -/
theorem k_as_thm_Emin_lt_infty_part1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    (hint : Integrable (fun ω =>
      ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ)) P) :
    IsStronglyConsistentConfigOne P
      (fun n ω => kRightmostLeaf (fun i r => Z i r ω) n) := by
  let M' : ℕ → Ω → ℕ := fun k ω =>
    max 1 (Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω))
  have hM'_meas : ∀ k, Measurable (M' k) := fun k => measurable_const.max (measurable_kMin hZ k)
  obtain ⟨K, M, _, _, hM1, hbar⟩ := exists_window_barrier_of_integrable hM'_meas
    ((iIndepFun_kMin hZ hindep).comp (fun _ => max 1) (fun _ => measurable_from_top))
    (fun k => (identDistrib_kMin hZ hindep hid k).comp measurable_from_top)
    (k_map_max_one_singleton_zero (measurable_kMin hZ 0))
    ((k_integrable_max_one_iff (measurable_kMin hZ 0)).2 hint)
  rw [isStronglyConsistentConfigOne_def]
  filter_upwards [hbar] with ω hω
  let I : Finset ℕ := Finset.Ico 1 (M ω + K)
  have hI_ne : I.Nonempty := ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by have := hM1 ω; omega⟩⟩
  let f : ℕ → ℝ := fun k => |(kRightmostLeaf (fun i r => Z i r ω) k : ℝ)|
  refine ⟨I.sup' hI_ne f, fun n hn1 => ?_⟩
  by_cases hlt : n < M ω + K
  · exact Finset.le_sup' f (Finset.mem_Ico.2 ⟨hn1, hlt⟩)
  · obtain ⟨j, hj_mem, hj_chain⟩ := hω n (by omega)
    rw [Finset.mem_Ico] at hj_mem
    have hj_reach : (j : ℤ) ∈ kReachSet (fun i r => Z i r ω) n :=
      mem_kReachSet_of_mem_zChain_max_one_min hj_chain
    have hR_le := kRightmostLeaf_mono_of_mem hj_reach
    have hRn0 := kRightmostLeaf_le_zero (fun i r => Z i r ω) n
    have hRj0 := kRightmostLeaf_le_zero (fun i r => Z i r ω) j
    have habs_le : f n ≤ f j := by
      dsimp [f]
      rw [abs_of_nonpos (by exact_mod_cast hRn0), abs_of_nonpos (by exact_mod_cast hRj0)]
      exact_mod_cast (by
        omega : -kRightmostLeaf (fun i r => Z i r ω) n ≤ -kRightmostLeaf (fun i r => Z i r ω) j)
    exact habs_le.trans (Finset.le_sup' f (Finset.mem_Ico.2 ⟨(hM1 ω).trans hj_mem.1, hj_mem.2⟩))

/-- Section 5 Theorem 5, part (ii) (`Surf2arXiv.tex:1084`): if `E min_{1 ≤ i ≤ c} Z^(i) = ∞`,
then `sup_{n ≥ 1} |R_n| = ∞` almost surely, so configuration (i) is not strongly consistent. -/
theorem k_as_thm_Emin_lt_infty_part2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    (hinf : ¬Integrable (fun ω =>
      ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ)) P) :
    (∀ᵐ ω ∂P, ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧
        C < |(kRightmostLeaf (fun i r => Z i r ω) n : ℝ)|) ∧
      ¬IsStronglyConsistentConfigOne P
        (fun n ω => kRightmostLeaf (fun i r => Z i r ω) n) := by
  let M : ℕ → Ω → ℕ := fun k ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω)
  have hM_meas : ∀ k, Measurable (M k) := measurable_kMin hZ
  have hM_ind : iIndepFun M P := iIndepFun_kMin hZ hindep
  have hM_id : ∀ k, IdentDistrib (M k) (M 0) P P := identDistrib_kMin hZ hindep hid
  let E : ℕ → Set Ω := fun n => {ω | 2 * (n + 1) ≤ M (n + 1) ω}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n => (hM_meas (n + 1)) measurableSet_Ici
  have hE_ind : iIndepSet E P := by
    have hshift : iIndepFun (fun n => M (n + 1)) P :=
      hM_ind.precomp (g := fun n : ℕ => n + 1) (fun _ _ h => Nat.succ.inj h)
    change iIndepSet (fun n => M (n + 1) ⁻¹' Set.Ici (2 * (n + 1))) P
    rw [iIndepSet_iff_meas_biInter fun n => (hM_meas (n + 1)) measurableSet_Ici]
    intro s
    exact hshift.meas_biInter fun i _ => ⟨Set.Ici (2 * (i + 1)), measurableSet_Ici, rfl⟩
  have hnsum : ¬Summable (fun n : ℕ => P.real (E n)) := by
    intro hsum
    let q : ℕ → ℝ := fun k => P.real {ω | k ≤ M 0 ω}
    have hq_anti : Antitone q := fun a b hab => measureReal_mono (fun ω hω => hab.trans hω)
    have hq_even : ∀ n : ℕ, q (2 * (n + 1)) = P.real (E n) := fun n =>
      k_measureReal_Ici_eq_of_identDistrib (hM_meas 0) (hM_meas (n + 1))
        (hM_id (n + 1)).symm (2 * (n + 1))
    have hsum_q2 : Summable (fun k : ℕ => q (k + 2)) := by
      refine summable_of_sum_range_le (c := 2 * ∑' n, P.real (E n))
        (fun _ => measureReal_nonneg) fun N => ?_
      have hpair : ∑ k ∈ Finset.range (2 * N), q (k + 2) =
          ∑ m ∈ Finset.range N, (q (2 * m + 2) + q (2 * m + 3)) := by
        induction N with
        | zero => simp
        | succ m ihm =>
          rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ← ihm]; ring_nf
      have hle_even : ∑ k ∈ Finset.range N, q (k + 2) ≤ ∑ k ∈ Finset.range (2 * N), q (k + 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ => measureReal_nonneg
      have hbound : ∑ m ∈ Finset.range N, (q (2 * m + 2) + q (2 * m + 3)) ≤
          2 * ∑ m ∈ Finset.range N, P.real (E m) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ => ?_
        have h1 : q (2 * m + 2) = P.real (E m) := by
          rw [show 2 * m + 2 = 2 * (m + 1) by ring, hq_even m]
        have h2 : q (2 * m + 3) ≤ P.real (E m) :=
          (hq_anti (by omega : 2 * (m + 1) ≤ 2 * m + 3)).trans_eq (hq_even m)
        linarith
      have htsum := hsum.sum_le_tsum (Finset.range N) (fun _ _ => measureReal_nonneg)
      linarith
    exact hinf ((integrable_natCast_iff_summable_tail (hM_meas 0)).2
      ((summable_nat_add_iff 1).1 (by simpa only [Nat.add_assoc] using hsum_q2)))
  have hae_unbdd : ∀ᵐ ω ∂P, ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧
      C < |(kRightmostLeaf (fun i r => Z i r ω) n : ℝ)| := by
    filter_upwards [ae_frequently_of_iIndepSet_not_summable_k hE_meas hE_ind hnsum] with ω hω C
    obtain ⟨N, hN⟩ := exists_nat_gt C
    obtain ⟨m, hmN, hm_min⟩ := Filter.frequently_atTop.1 hω N
    have hR_le := kRightmostLeaf_le_of_min_ge (z := fun i r => Z i r ω) (by omega : 1 ≤ m + 1)
      hm_min
    refine ⟨m + 1, by omega, ?_⟩
    have h1 : ((m + 1 : ℕ) : ℝ) ≤
        -(kRightmostLeaf (fun i r => Z i r ω) ((m + 1 : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : ((m + 1 : ℕ) : ℤ) ≤
        -kRightmostLeaf (fun i r => Z i r ω) ((m + 1 : ℕ) : ℤ))
    exact lt_of_lt_of_le hN
      ((Nat.cast_le.2 (by omega : N ≤ m + 1)).trans (h1.trans (neg_le_abs _)))
  refine ⟨hae_unbdd, fun hstrong => ?_⟩
  rw [isStronglyConsistentConfigOne_def] at hstrong
  obtain ⟨ω, hunbdd, C, hC⟩ := (hae_unbdd.and hstrong).exists
  obtain ⟨n, hn1, hnC⟩ := hunbdd C
  linarith [hC n hn1]

/-- Section 5 Theorem 5 (`Surf2arXiv.tex:1080-1086`): in the `c`-choice model, `(R_n)` is
almost surely bounded (and hence tight) if `E min_{1 ≤ i ≤ c} Z^(i) < ∞`, and unbounded almost
surely if `E min_{1 ≤ i ≤ c} Z^(i) = ∞`. -/
theorem k_as_thm_Emin_lt_infty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) :
    (Integrable (fun ω =>
      ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ)) P →
      IsStronglyConsistentConfigOne P
        (fun n ω => kRightmostLeaf (fun i r => Z i r ω) n) ∧
      IsWeaklyConsistentConfigOne P
        (fun n ω => kRightmostLeaf (fun i r => Z i r ω) n)) ∧
    (¬Integrable (fun ω =>
      ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ)) P →
      (∀ᵐ ω ∂P, ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧
        C < |(kRightmostLeaf (fun i r => Z i r ω) n : ℝ)|) ∧
      ¬IsStronglyConsistentConfigOne P
        (fun n ω => kRightmostLeaf (fun i r => Z i r ω) n)) :=
  ⟨fun hint =>
    let hs := k_as_thm_Emin_lt_infty_part1 hZ hindep hid hint
    ⟨hs, isStronglyConsistentConfigOne.weak (fun n : ℕ => measurable_kRightmostLeaf hZ n) hs⟩,
   k_as_thm_Emin_lt_infty_part2 hZ hindep hid⟩

/-- Carry-over of heavy-tail weak consistency in configuration (iii) to the `c`-choice (`c ≥ 2`)
model (`Surf2arXiv.tex:1035, 1088`): if `∑_{n ≥ 0} r_n^2 < ∞`, then `Λ_n → ∞` in probability. -/
theorem k_weak_thm_Emin_eq_infty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] (hc : 2 ≤ c) {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    (hpos : P.map (Z 0 0) {0} = 0)
    (hsum : Summable (fun n : ℕ => (rProb (P.map (Z 0 0)) n) ^ 2)) :
    IsWeaklyConsistentConfigThree P
      (fun n ω => kNumLeaves (fun i r => Z i r ω) n) := by
  let i₀ : Fin c := ⟨0, by omega⟩
  let i₁ : Fin c := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h => by
    have hv := congrArg Fin.val h
    dsimp [i₀, i₁] at hv
    omega
  have hind01 : iIndepFun (fun p : Bool × ℕ => if p.1 then Z i₀ p.2 else Z i₁ p.2) P := by
    let e : Bool × ℕ → Fin c × ℕ := fun p => (if p.1 then i₀ else i₁, p.2)
    have he : Function.Injective e := fun ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ h => by
      simp only [e, Prod.mk.injEq] at h
      cases b₁ <;> cases b₂
      · exact Prod.ext rfl h.2
      · exact False.elim (hi_ne h.1.symm)
      · exact False.elim (hi_ne h.1)
      · exact Prod.ext rfl h.2
    have heq : (fun p : Bool × ℕ => if p.1 then Z i₀ p.2 else Z i₁ p.2) =
        fun p : Bool × ℕ => Z (e p).1 (e p).2 := by
      ext ⟨b, k⟩ ω
      cases b <;> rfl
    rw [heq]
    exact hindep.precomp he
  have htwo := weak_thm_Emin_eq_infty (Z := Z i₀) (W := Z i₁) (hZ i₀) (hZ i₁) hind01
    (fun k => (hid i₀ k).trans (hid 0 0).symm)
    (fun k => (hid i₁ k).trans (hid 0 0).symm)
    (by rw [(hid i₀ 0).map_eq]; exact hpos)
    (by rw [(hid i₀ 0).map_eq]; exact hsum)
  rw [isWeaklyConsistentConfigThree_def] at htwo ⊢
  intro M
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono fun ω hω => ?_)
    (htwo M)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact (numLeaves_le_kNumLeaves (fun i r => Z i r ω) i₀ i₁ n).trans hω

end Papers.arxiv_2405_10455

end

end
