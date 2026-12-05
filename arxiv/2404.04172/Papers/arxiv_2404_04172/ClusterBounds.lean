module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04172.ClusterExpansion

/-!
# Connecting-Chain Extraction and Breadth-First Remainder Tree Bounds

This module proves minimal connecting-chain extraction from connected cluster tuples and the
exact breadth-first search (BFS) remainder-tree bound used in Supplementary Material Section III
(`sec3`) of Kim–Kuwahara–Saito (*Thermal Area Law in Long-Range Interacting Systems*,
`arXiv:2404.04172v3`, PRL 134, 020402 (2025)).

## Main declarations

- `Papers.«arxiv-2404.04172».chain_backtrack_aux`: extracts a non-repeating connecting chain
  from `X` to `Y` inside any connected cluster tuple.
- `Papers.«arxiv-2404.04172».connectedTuples_eq_empty_of_zero`,
  `connectedTuples_eq_empty_of_empty`, `connectedTuples_eq_empty_of_k_zero`: vanishing criteria
  for `connectedTuples`.
- `Papers.«arxiv-2404.04172».reachTuples`, `bfsLayerBound`, `bfsLayerBound_le`,
  `sum_reachTuples_prod_norm_le`: exact BFS layer recurrence `T(k, a, n)` and its factorial-free
  inductive bound on attached remainder tuples.

## Source correspondence

`Thermal_area_main.tex` (`v3`, SM Section `sec3`):
- Shortest-chain extraction (`rhocl1wclsr`): `chain_backtrack_aux`.
- BFS layered remainder-tree decomposition (`wclr` and `fig:layer`): `reachTuples`,
  `bfsLayerBound`, `bfsLayerBound_le`, `sum_reachTuples_prod_norm_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04172

open Matrix TauCeti.QuantumSpin
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Section 1: Reachability Helpers and Minimal Connecting Chain Extraction -/

section ChainExtraction

theorem reachableStep_fst_zero {D m : ℕ} (X : Finset (Site D)) (Z : Fin m → Finset (Site D)) :
    (reachableStep X Z 0).1 = ∅ := by rw [(reachableStep_def X Z).1]

theorem reachableStep_snd_zero {D m : ℕ} (X : Finset (Site D)) (Z : Fin m → Finset (Site D)) :
    (reachableStep X Z 0).2 = X := by rw [(reachableStep_def X Z).1]

theorem reachableStep_fst_succ {D m : ℕ} (X : Finset (Site D)) (Z : Fin m → Finset (Site D))
    (t : ℕ) :
    (reachableStep X Z (t + 1)).1 =
      Finset.univ.filter fun r : Fin m ↦ ¬Disjoint (Z r) (reachableStep X Z t).2 := by
  rw [(reachableStep_def X Z).2]

theorem reachableStep_snd_succ {D m : ℕ} (X : Finset (Site D)) (Z : Fin m → Finset (Site D))
    (t : ℕ) :
    (reachableStep X Z (t + 1)).2 = X ∪ (reachableStep X Z (t + 1)).1.biUnion Z := by
  conv_lhs => rw [(reachableStep_def X Z).2]
  conv_rhs => rw [(reachableStep_def X Z).2]

theorem reachableStep_mono {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) :
    ∀ t : ℕ,
      (reachableStep X Z t).1 ⊆ (reachableStep X Z (t + 1)).1 ∧
        (reachableStep X Z t).2 ⊆ (reachableStep X Z (t + 1)).2
  | 0 => by
    rw [reachableStep_fst_zero, reachableStep_snd_zero, reachableStep_snd_succ]
    exact ⟨Finset.empty_subset _, Finset.subset_union_left⟩
  | t + 1 => by
    have ih := (reachableStep_mono X Z t).2
    have hR : (reachableStep X Z (t + 1)).1 ⊆ (reachableStep X Z (t + 2)).1 := by
      intro r hr
      rw [reachableStep_fst_succ, Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_univ r, fun hd ↦ hr.2 (hd.mono_right ih)⟩
    refine ⟨hR, ?_⟩
    rw [reachableStep_snd_succ, reachableStep_snd_succ]
    exact Finset.union_subset Finset.subset_union_left
      ((Finset.biUnion_subset_biUnion_of_subset_left Z hR).trans Finset.subset_union_right)

theorem reachableStep_fst_mono_le {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (reachableStep X Z t₁).1 ⊆ (reachableStep X Z t₂).1 := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (reachableStep_mono X Z _).1

theorem subset_reachableStep_snd {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) : ∀ t : ℕ, X ⊆ (reachableStep X Z t).2
  | 0 => by rw [reachableStep_snd_zero]
  | _ + 1 => by rw [reachableStep_snd_succ]; exact Finset.subset_union_left

private lemma reachableStep_snd_eq_clusterSpan_of_eq_univ {D : ℕ} (X : Finset (Site D)) {s : ℕ}
    (Z : Fin s → Finset (Site D)) (h : (reachableStep X Z s).1 = Finset.univ) :
    (reachableStep X Z s).2 = clusterSpan X Z := by
  cases s with
  | zero =>
    rw [reachableStep_snd_zero, clusterSpan_def, Finset.univ_eq_empty, Finset.biUnion_empty,
      Finset.union_empty]
  | succ _ =>
    rw [reachableStep_snd_succ, clusterSpan_def]
    exact congrArg (fun I ↦ X ∪ I.biUnion Z) h

private lemma reachableStep_snd_eq_succ_of_fst_eq {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) {t : ℕ}
    (heq : (reachableStep X Z t).1 = (reachableStep X Z (t + 1)).1) :
    (reachableStep X Z t).2 = (reachableStep X Z (t + 1)).2 := by
  cases t with
  | zero =>
    rw [reachableStep_snd_zero, reachableStep_snd_succ, ← heq, reachableStep_fst_zero,
      Finset.biUnion_empty, Finset.union_empty]
  | succ _ =>
    rw [reachableStep_snd_succ, reachableStep_snd_succ]
    exact congrArg (fun I ↦ X ∪ I.biUnion Z) heq

private lemma reachableStep_fst_eq_succ_of_eq {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) {t : ℕ}
    (heq : (reachableStep X Z t).1 = (reachableStep X Z (t + 1)).1) :
    (reachableStep X Z (t + 1)).1 = (reachableStep X Z (t + 2)).1 ∧
      (reachableStep X Z (t + 1)).2 = (reachableStep X Z (t + 2)).2 := by
  have hS := reachableStep_snd_eq_succ_of_fst_eq X Z heq
  have hR : (reachableStep X Z (t + 1)).1 = (reachableStep X Z (t + 2)).1 := by
    rw [reachableStep_fst_succ, reachableStep_fst_succ, hS]
  refine ⟨hR, ?_⟩
  rw [reachableStep_snd_succ, reachableStep_snd_succ]
  exact congrArg (fun I ↦ X ∪ I.biUnion Z) hR

private lemma reachableStep_const_from {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) {t : ℕ}
    (heq : (reachableStep X Z t).1 = (reachableStep X Z (t + 1)).1) :
    ∀ d : ℕ,
      (reachableStep X Z (t + d)).1 = (reachableStep X Z t).1 ∧
        (reachableStep X Z (t + d)).2 = (reachableStep X Z t).2
  | 0 => ⟨rfl, rfl⟩
  | d + 1 => by
    have hstep : ∀ k : ℕ,
        (reachableStep X Z (t + k)).1 = (reachableStep X Z (t + k + 1)).1 ∧
          (reachableStep X Z (t + k)).2 = (reachableStep X Z (t + k + 1)).2 := by
      intro k; induction k with
      | zero => exact ⟨heq, reachableStep_snd_eq_succ_of_fst_eq X Z heq⟩
      | succ k ihk => exact reachableStep_fst_eq_succ_of_eq X Z ihk.1
    have ih := reachableStep_const_from X Z heq d
    exact ⟨(hstep d).1.symm.trans ih.1, (hstep d).2.symm.trans ih.2⟩

private lemma reachableStep_stabilize {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) :
    (reachableStep X Z m).1 = (reachableStep X Z (m + 1)).1 ∧
      (reachableStep X Z m).2 = (reachableStep X Z (m + 1)).2 := by
  by_cases hex : ∃ t < m, (reachableStep X Z t).1 = (reachableStep X Z (t + 1)).1
  · obtain ⟨t, htm, heq⟩ := hex
    have hc1 := reachableStep_const_from X Z heq (m - t)
    have hc2 := reachableStep_const_from X Z heq (m - t + 1)
    rw [Nat.add_sub_of_le htm.le] at hc1
    rw [show t + (m - t + 1) = m + 1 by omega] at hc2
    exact ⟨hc1.1.trans hc2.1.symm, hc1.2.trans hc2.2.symm⟩
  · push Not at hex
    have hcard : ∀ t ≤ m, t ≤ (reachableStep X Z t).1.card := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        have hlt := Finset.ssubset_iff_subset_ne.mpr ⟨(reachableStep_mono X Z t).1, hex t ht⟩
        have hc := Finset.card_lt_card hlt
        have := ih (Nat.le_of_succ_le ht)
        omega
    have hm : Fintype.card (Fin m) ≤ (reachableStep X Z m).1.card := by
      simpa [Fintype.card_fin] using hcard m le_rfl
    have huniv : (reachableStep X Z m).1 = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hm)
    have hsub := (reachableStep_mono X Z m).1
    rw [huniv] at hsub
    have huniv1 : (reachableStep X Z (m + 1)).1 = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun r ↦ hsub (Finset.mem_univ r)
    refine ⟨huniv.trans huniv1.symm, ?_⟩
    cases m with
    | zero =>
      rw [reachableStep_snd_zero, reachableStep_snd_succ]
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨r, _⟩ ↦ r.elim0⟩
    | succ _ =>
      rw [reachableStep_snd_succ, reachableStep_snd_succ]
      exact congrArg (fun I ↦ X ∪ I.biUnion Z) (huniv.trans huniv1.symm)

theorem reachableStep_eq_of_le {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) {t : ℕ} (ht : m ≤ t) :
    (reachableStep X Z t).1 = (reachableStep X Z m).1 ∧
      (reachableStep X Z t).2 = (reachableStep X Z m).2 := by
  have hc := reachableStep_const_from X Z (reachableStep_stabilize X Z).1 (t - m)
  rwa [Nat.add_sub_of_le ht] at hc

theorem connectedTuples_eq_empty_of_zero {D : ℕ} {S : Type*}
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ X Y : Finset (Site D)}
    (hXY : Disjoint X Y) (k : ℕ) :
    connectedTuples Φ Λ k X Y 0 = ∅ := by
  rw [connectedTuples_def, Finset.filter_eq_empty_iff]
  intro f _ ⟨_, hny⟩
  have hsp : clusterSpan X f = X := by
    rw [clusterSpan_def, Finset.univ_eq_empty, Finset.biUnion_empty, Finset.union_empty]
  rw [hsp] at hny
  exact hny hXY.symm

theorem connectedTuples_eq_empty_of_empty {D : ℕ} {S : Type*}
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ X Y : Finset (Site D)}
    (hXY : Disjoint X Y) (hEmpty : X = ∅ ∨ Y = ∅) (k s : ℕ) :
    connectedTuples Φ Λ k X Y s = ∅ := by
  rcases hEmpty with rfl | rfl
  · cases s with
    | zero => exact connectedTuples_eq_empty_of_zero hXY k
    | succ n =>
      rw [connectedTuples_def, Finset.filter_eq_empty_iff]
      intro f _ ⟨huniv, _⟩
      have hrempty : ∀ t : ℕ, (reachableStep (∅ : Finset (Site D)) f t).1 = ∅ ∧
          (reachableStep (∅ : Finset (Site D)) f t).2 = ∅ := by
        intro t; induction t with
        | zero =>
          rw [reachableStep_fst_zero, reachableStep_snd_zero]
          exact ⟨rfl, rfl⟩
        | succ t ih =>
          have h1 : (reachableStep (∅ : Finset (Site D)) f (t + 1)).1 = ∅ := by
            rw [reachableStep_fst_succ, ih.2]
            simp
          refine ⟨h1, ?_⟩
          rw [reachableStep_snd_succ, h1, Finset.biUnion_empty, Finset.union_empty]
      have h0 := Finset.mem_univ (0 : Fin (n + 1))
      rw [← huniv, (hrempty (n + 1)).1] at h0
      exact Finset.notMem_empty _ h0
  · rw [connectedTuples_def, Finset.filter_eq_empty_iff]
    intro f _ ⟨_, hny⟩
    exact hny (Finset.disjoint_empty_left _)

theorem connectedTuples_eq_empty_of_k_zero {D : ℕ} {S : Type*}
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ X Y : Finset (Site D)}
    (hXY : Disjoint X Y) (s : ℕ) :
    connectedTuples Φ Λ 0 X Y s = ∅ := by
  cases s with
  | zero => exact connectedTuples_eq_empty_of_zero hXY 0
  | succ n =>
    rw [connectedTuples_def, Finset.filter_eq_empty_iff]
    intro f hf _
    have hmem := Fintype.mem_piFinset.mp hf (0 : Fin (n + 1))
    rw [activeSubsets_def, Finset.mem_filter] at hmem
    obtain ⟨hne, hcard⟩ := hmem.2
    exact absurd (Nat.pos_of_ne_zero (Finset.card_ne_zero.mpr hne)) (by omega)

/-- Minimal connecting-chain extraction: any tuple `f₁` whose BFS reachability from `X` covers all
indices and hits `Y` contains a non-repeating connecting chain `σ : Fin s' ↪ Fin s` (`1 ≤ s' ≤ s`)
of sites linking `X` to `Y`. -/
theorem chain_backtrack_aux {D : ℕ} {X Y : Finset (Site D)} {s : ℕ}
    {f₁ : Fin s → Finset (Site D)} (hXY : Disjoint X Y)
    (hconn : (reachableStep X f₁ s).1 = Finset.univ ∧ ¬Disjoint Y (clusterSpan X f₁)) :
    ∃ s' ∈ Finset.Icc 1 s,
      ∃ (σ : Fin s' ↪ Fin s) (v : Fin (s' + 1) → Site D),
        v 0 ∈ X ∧ v (Fin.last s') ∈ Y ∧
          ∀ j : Fin s', v j.castSucc ∈ f₁ (σ j) ∧ v j.succ ∈ f₁ (σ j) := by
  have hs_ne : s ≠ 0 := by
    rintro rfl
    rw [clusterSpan_def, Finset.univ_eq_empty, Finset.biUnion_empty, Finset.union_empty] at hconn
    exact hconn.2 hXY.symm
  let H := (Finset.range (s + 1)).filter fun t ↦ ¬Disjoint Y (reachableStep X f₁ t).2
  have hsH : s ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self s), by
    rw [reachableStep_snd_eq_clusterSpan_of_eq_univ X f₁ hconn.1]; exact hconn.2⟩
  let s' := H.min' ⟨s, hsH⟩
  have hs'_mem : s' ∈ H := Finset.min'_mem H ⟨s, hsH⟩
  have hs'_le : s' ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs'_mem).1)
  have hs'_ndisj : ¬Disjoint Y (reachableStep X f₁ s').2 := (Finset.mem_filter.mp hs'_mem).2
  have hs'_min : ∀ t < s', Disjoint Y (reachableStep X f₁ t).2 := by
    intro t ht
    by_contra hnd
    have htH : t ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnd⟩
    exact absurd (H.min'_le t htH) (not_le_of_gt ht)
  have hs'_pos : 1 ≤ s' := by
    by_contra h0
    have hz : s' = 0 := by omega
    rw [hz, reachableStep_snd_zero] at hs'_ndisj
    exact hs'_ndisj hXY.symm
  have hback : ∀ d ≤ s',
      ∃ (σ : Fin d → Fin s) (v : Fin (d + 1) → Site D),
        v 0 ∈ Y ∧ v (Fin.last d) ∈ (reachableStep X f₁ (s' - d)).2 ∧
          (∀ j : Fin d, σ j ∈ (reachableStep X f₁ (s' - j.val)).1 \
            (reachableStep X f₁ (s' - j.val - 1)).1) ∧
          (∀ j : Fin d, v j.castSucc ∈ f₁ (σ j) ∧ v j.succ ∈ f₁ (σ j)) := by
    intro d hd
    induction d with
    | zero =>
      obtain ⟨y, hyY, hyS⟩ := Finset.not_disjoint_iff.mp hs'_ndisj
      exact ⟨Fin.elim0, fun _ ↦ y, hyY, hyS, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    | succ d ih =>
      obtain ⟨σ₀, v₀, hvY, hwS, hσR, hvmem⟩ := ih (Nat.le_of_succ_le hd)
      let m := s' - d
      have hm_pos : 1 ≤ m := by omega
      have hm_eq : m = (m - 1) + 1 := by omega
      let w := v₀ (Fin.last d)
      have hw_not_prev : w ∉ (reachableStep X f₁ (m - 1)).2 := by
        intro hw_mem
        cases d with
        | zero =>
          exact Finset.disjoint_left.mp (hs'_min (s' - 1) (by omega)) hvY hw_mem
        | succ b =>
          let j₀ := Fin.last b
          have hσj := hσR j₀
          have hj_eq1 : s' - j₀.val - 1 = m := by dsimp [j₀, m]; omega
          have hnot_R : σ₀ j₀ ∉ (reachableStep X f₁ m).1 := by
            rw [← hj_eq1]; exact (Finset.mem_sdiff.mp hσj).2
          have hvj := (hvmem j₀).2
          have hndisj : ¬Disjoint (f₁ (σ₀ j₀)) (reachableStep X f₁ (m - 1)).2 :=
            Finset.not_disjoint_iff.mpr ⟨w, hvj, hw_mem⟩
          have hinR : σ₀ j₀ ∈ (reachableStep X f₁ m).1 := by
            rw [show m = (m - 1) + 1 from hm_eq, reachableStep_fst_succ, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hndisj⟩
          exact hnot_R hinR
      have hw_notX : w ∉ X := fun hx ↦ hw_not_prev (subset_reachableStep_snd X f₁ (m - 1) hx)
      have hw_bi : w ∈ (reachableStep X f₁ m).1.biUnion f₁ := by
        have hw' : w ∈ (reachableStep X f₁ m).2 := hwS
        rw [show m = (m - 1) + 1 from hm_eq, reachableStep_snd_succ, ← hm_eq] at hw'
        exact (Finset.mem_union.mp hw').resolve_left hw_notX
      obtain ⟨r, hrRm, hwr⟩ := Finset.mem_biUnion.mp hw_bi
      have hr_not_prev : r ∉ (reachableStep X f₁ (m - 1)).1 := by
        intro hr_prev
        cases hmp : m - 1 with
        | zero =>
          rw [hmp, reachableStep_fst_zero] at hr_prev
          exact Finset.notMem_empty _ hr_prev
        | succ p =>
          rw [hmp] at hr_prev
          have hsub : f₁ r ⊆ (reachableStep X f₁ (p + 1)).2 := by
            rw [reachableStep_snd_succ]
            exact (Finset.subset_biUnion_of_mem f₁ hr_prev).trans Finset.subset_union_right
          rw [← hmp] at hsub
          exact hw_not_prev (hsub hwr)
      have hr_sdiff : r ∈ (reachableStep X f₁ m).1 \ (reachableStep X f₁ (m - 1)).1 :=
        Finset.mem_sdiff.mpr ⟨hrRm, hr_not_prev⟩
      have hr_ndisj : ¬Disjoint (f₁ r) (reachableStep X f₁ (m - 1)).2 := by
        rw [show m = (m - 1) + 1 from hm_eq, reachableStep_fst_succ, Finset.mem_filter] at hrRm
        exact hrRm.2
      obtain ⟨u, hur, huS⟩ := Finset.not_disjoint_iff.mp hr_ndisj
      refine ⟨Fin.snoc σ₀ r, Fin.snoc v₀ u, ?_, ?_, ?_, ?_⟩
      · simpa [Fin.snoc_castSucc] using hvY
      · simpa [show s' - (d + 1) = m - 1 by omega] using huS
      · intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa [m] using hr_sdiff
        · simpa using hσR i
      · intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa [Fin.snoc_castSucc, Fin.snoc_last] using ⟨hwr, hur⟩
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          exact hvmem i
  obtain ⟨σ₀, v₀, hvY, hvX, hσR, hvmem⟩ := hback s' le_rfl
  have hσ_inj_aux : ∀ a b : Fin s', σ₀ a = σ₀ b → a = b := by
    intro a b heq
    wlog hlt : a.val < b.val generalizing a b
    · have hle : b.val ≤ a.val := le_of_not_gt hlt
      rcases eq_or_lt_of_le hle with hval | hgt
      · exact Fin.ext hval.symm
      · exact (this b a heq.symm hgt).symm
    · have h1 := Finset.mem_sdiff.mp (hσR a)
      have h2 := Finset.mem_sdiff.mp (hσR b)
      have hsub : s' - b.val ≤ s' - a.val - 1 := by omega
      have hin := reachableStep_fst_mono_le X f₁ hsub h2.1
      rw [← heq] at hin
      exact absurd hin h1.2
  have hσ_inj : Function.Injective fun j : Fin s' ↦ σ₀ j.rev := fun j₁ j₂ heq ↦ by
    dsimp only at heq
    exact Fin.rev_injective (hσ_inj_aux j₁.rev j₂.rev heq)
  refine ⟨s', Finset.mem_Icc.mpr ⟨hs'_pos, hs'_le⟩,
    ⟨fun j ↦ σ₀ j.rev, hσ_inj⟩, fun j ↦ v₀ j.rev, ?_, ?_, fun j ↦ ?_⟩
  · dsimp only
    rw [Fin.rev_zero]
    rw [Nat.sub_self, reachableStep_snd_zero] at hvX
    exact hvX
  · simpa [Fin.rev_last] using hvY
  · change v₀ j.castSucc.rev ∈ f₁ (σ₀ j.rev) ∧ v₀ j.succ.rev ∈ f₁ (σ₀ j.rev)
    have h1 : j.castSucc.rev = (⟨s' - 1 - j.val, by omega⟩ : Fin s').succ := by
      ext; simp [Fin.val_rev]; omega
    have h2 : j.succ.rev = (⟨s' - 1 - j.val, by omega⟩ : Fin s').castSucc := by
      ext; simp [Fin.val_rev]; omega
    have hprev := hvmem ⟨s' - 1 - j.val, by omega⟩
    have hjeq : j.rev = ⟨s' - 1 - j.val, by omega⟩ := by ext; simp [Fin.val_rev]; omega
    rw [h1, h2, hjeq]
    exact ⟨hprev.2, hprev.1⟩

end ChainExtraction

/-! ### Section 2: BFS Remainder Decomposition and `bfsLayerBound` -/

section BFSLayer

/-- Active cluster tuples of length `n` whose entire tuple is reachable from `L`. -/
def reachTuples {D : ℕ} {S : Type*} (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S)
    (Λ : Finset (Site D)) (k : ℕ) (L : Finset (Site D)) (n : ℕ) :
    Finset (Fin n → Finset (Site D)) :=
  (Fintype.piFinset fun _ : Fin n ↦ activeSubsets Φ Λ k).filter fun g ↦
    (reachableStep L g n).1 = Finset.univ

theorem reachTuples_def {D : ℕ} {S : Type*}
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D)) (k : ℕ)
    (L : Finset (Site D)) (n : ℕ) :
    reachTuples Φ Λ k L n =
      (Fintype.piFinset fun _ : Fin n ↦ activeSubsets Φ Λ k).filter fun g ↦
        (reachableStep L g n).1 = Finset.univ := by rfl

/-- Exact breadth-first remainder tree recurrence `T(k, a, n)`. -/
def bfsLayerBound (k a : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ j : Fin (n + 1),
      ((a : ℝ) ^ (j.val + 1) / ((j.val + 1).factorial : ℝ)) *
        bfsLayerBound k (k * (j.val + 1)) (n - j.val)
decreasing_by omega

theorem bfsLayerBound_zero (k a : ℕ) : bfsLayerBound k a 0 = 1 := by rw [bfsLayerBound]

theorem bfsLayerBound_succ (k a n : ℕ) :
    bfsLayerBound k a (n + 1) =
      ∑ m₁ ∈ Finset.Icc 1 (n + 1),
        ((a : ℝ) ^ m₁ / (m₁.factorial : ℝ)) * bfsLayerBound k (k * m₁) (n + 1 - m₁) := by
  rw [bfsLayerBound]
  refine Finset.sum_bij (fun j _ ↦ j.val + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt j.isLt⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
    (fun m₁ hm₁ ↦ ⟨⟨m₁ - 1, by
      have := (Finset.mem_Icc.mp hm₁).1; have := (Finset.mem_Icc.mp hm₁).2; omega⟩,
      Finset.mem_univ _, by
        dsimp only; have := (Finset.mem_Icc.mp hm₁).1; omega⟩)
    (fun j _ ↦ by simp [show n + 1 - (j.val + 1) = n - j.val by omega])

theorem bfsLayerBound_nonneg (k : ℕ) : ∀ (n a : ℕ), 0 ≤ bfsLayerBound k a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => intro a; rw [bfsLayerBound_zero]; exact zero_le_one
    | succ m =>
      intro a
      rw [bfsLayerBound_succ]
      refine Finset.sum_nonneg fun m₁ hm₁ ↦ ?_
      have hm₁_mem := Finset.mem_Icc.mp hm₁
      exact mul_nonneg (by positivity) (ih (m + 1 - m₁) (by omega) _)

theorem bfsLayerBound_mono (k : ℕ) {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) :
    ∀ n : ℕ, bfsLayerBound k a₁ n ≤ bfsLayerBound k a₂ n
  | 0 => by rw [bfsLayerBound_zero, bfsLayerBound_zero]
  | n + 1 => by
    rw [bfsLayerBound_succ, bfsLayerBound_succ]
    refine Finset.sum_le_sum fun m₁ hm₁ ↦ ?_
    have hnn := bfsLayerBound_nonneg k (n + 1 - m₁) (k * m₁)
    gcongr

/-- Exact exponential bound on `bfsLayerBound`: for `1 ≤ k` and `0 < η`,
`bfsLayerBound k a n ≤ (k * exp η / η) ^ n * exp (η * a / k)`. -/
theorem bfsLayerBound_le {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∀ (n a : ℕ), bfsLayerBound k a n ≤
      ((k : ℝ) * Real.exp η / η) ^ n * Real.exp (η * (a : ℝ) / (k : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    cases n with
    | zero =>
      intro a
      rw [bfsLayerBound_zero, pow_zero, one_mul]
      exact Real.one_le_exp (by positivity)
    | succ m =>
      intro a
      rw [bfsLayerBound_succ]
      let B : ℝ := (k : ℝ) * Real.exp η / η
      have hB_pos : 0 < B := by positivity
      let x : ℝ := η * (a : ℝ) / (k : ℝ)
      have hx_nn : 0 ≤ x := by positivity
      calc ∑ m₁ ∈ Finset.Icc 1 (m + 1),
            ((a : ℝ) ^ m₁ / (m₁.factorial : ℝ)) * bfsLayerBound k (k * m₁) (m + 1 - m₁)
          ≤ ∑ m₁ ∈ Finset.Icc 1 (m + 1),
              ((a : ℝ) ^ m₁ / (m₁.factorial : ℝ)) *
                (B ^ (m + 1 - m₁) * Real.exp (η * ((k * m₁ : ℕ) : ℝ) / (k : ℝ))) := by
            refine Finset.sum_le_sum fun m₁ hm₁ ↦ ?_
            have hm1 := (Finset.mem_Icc.mp hm₁).1
            exact mul_le_mul_of_nonneg_left (ih (m + 1 - m₁) (by omega) _) (by positivity)
        _ = B ^ (m + 1) * ∑ m₁ ∈ Finset.Icc 1 (m + 1), x ^ m₁ / (m₁.factorial : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
            have hm_le := (Finset.mem_Icc.mp hm₁).2
            have hpow : B ^ (m + 1) = B ^ m₁ * B ^ (m + 1 - m₁) := by
              rw [← pow_add, Nat.add_sub_of_le hm_le]
            have hexp : Real.exp (η * ((k * m₁ : ℕ) : ℝ) / (k : ℝ)) = (Real.exp η) ^ m₁ := by
              rw [Nat.cast_mul, show η * ((k : ℝ) * (m₁ : ℝ)) / (k : ℝ) =
                (m₁ : ℝ) * η by field_simp [hk_pos.ne'], Real.exp_nat_mul]
            rw [hpow, hexp]
            have hB_eq : B ^ m₁ * (x ^ m₁ / (m₁.factorial : ℝ)) =
                ((a : ℝ) ^ m₁ / (m₁.factorial : ℝ)) * (Real.exp η) ^ m₁ := by
              dsimp [B, x]
              rw [← mul_div_assoc, ← mul_pow,
                show ((k : ℝ) * Real.exp η / η) * (η * (a : ℝ) / (k : ℝ)) =
                  (a : ℝ) * Real.exp η by field_simp [hk_pos.ne', hη.ne'],
                mul_pow, mul_div_right_comm]
            calc ((a : ℝ) ^ m₁ / (m₁.factorial : ℝ)) * (B ^ (m + 1 - m₁) * (Real.exp η) ^ m₁)
                = B ^ (m + 1 - m₁) * (((a : ℝ) ^ m₁ / (m₁.factorial : ℝ)) * (Real.exp η) ^ m₁) := by
                  ring
              _ = B ^ (m + 1 - m₁) * (B ^ m₁ * (x ^ m₁ / (m₁.factorial : ℝ))) := by rw [← hB_eq]
              _ = B ^ m₁ * B ^ (m + 1 - m₁) * (x ^ m₁ / (m₁.factorial : ℝ)) := by ring
        _ ≤ B ^ (m + 1) * Real.exp x := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB_pos.le _)
            calc ∑ m₁ ∈ Finset.Icc 1 (m + 1), x ^ m₁ / (m₁.factorial : ℝ)
                ≤ ∑ m₁ ∈ Finset.range (m + 2), x ^ m₁ / (m₁.factorial : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun t ht ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp ht).2; omega))
                    (fun _ _ _ ↦ by positivity)
              _ ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx_nn (m + 2)

private lemma reachTuples_split_step {D : ℕ} {S : Type*}
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ L : Finset (Site D)}
    {k n m₁ : ℕ} (hm₁ : m₁ ∈ Finset.Icc 1 (n + 1))
    {I₁ : Finset (Fin (n + 1))} (hI₁ : I₁.card = m₁)
    (hI₂ : (Finset.univ \ I₁).card = n + 1 - m₁)
    {g : Fin (n + 1) → Finset (Site D)}
    (hg : g ∈ reachTuples Φ Λ k L (n + 1))
    (hstep1 : (reachableStep L g 1).1 = I₁) :
    let e₁ := I₁.orderEmbOfFin hI₁
    let e₂ := (Finset.univ \ I₁).orderEmbOfFin hI₂
    let g₁ : Fin m₁ → Finset (Site D) := fun j ↦ g (e₁ j)
    let g₂ : Fin (n + 1 - m₁) → Finset (Site D) := fun j ↦ g (e₂ j)
    let L₁ : Finset (Site D) := Finset.univ.biUnion g₁
    (∀ j : Fin m₁, g₁ j ∈ activeSubsets Φ Λ k ∧ ¬Disjoint (g₁ j) L) ∧
      g₂ ∈ reachTuples Φ Λ k L₁ (n + 1 - m₁) := by
  intro e₁ e₂ g₁ g₂ L₁
  rw [reachTuples_def, Finset.mem_filter, Fintype.mem_piFinset] at hg
  obtain ⟨hgA, hguniv⟩ := hg
  have hg₁ : ∀ j : Fin m₁, g₁ j ∈ activeSubsets Φ Λ k ∧ ¬Disjoint (g₁ j) L := by
    intro j
    refine ⟨hgA _, ?_⟩
    have hjI : e₁ j ∈ (reachableStep L g 1).1 := hstep1.symm ▸ I₁.orderEmbOfFin_mem hI₁ j
    rw [reachableStep_fst_succ, Finset.mem_filter, reachableStep_snd_zero] at hjI
    exact hjI.2
  have hL₁_eq : L₁ = I₁.biUnion g := by
    ext x
    simp only [L₁, g₁, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨e₁ j, I₁.orderEmbOfFin_mem hI₁ j, hj⟩
    · rintro ⟨a, ha, hxa⟩
      obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin I₁ hI₁).symm.subset ha
      exact ⟨j, hxa⟩
  have hreach_ind : ∀ t : ℕ,
      (reachableStep L g (t + 1)).1 =
        I₁ ∪ (reachableStep L₁ g₂ t).1.map e₂.toEmbedding ∧
      (reachableStep L g (t + 1)).2 = L ∪ (reachableStep L₁ g₂ t).2 := by
    intro t; induction t with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [reachableStep_fst_zero, Finset.map_empty, Finset.union_empty]
        exact hstep1
      · rw [reachableStep_snd_succ, reachableStep_snd_zero, hstep1, ← hL₁_eq]
    | succ t ih =>
      have hdisj_e₂ (j : Fin (n + 1 - m₁)) : Disjoint (g₂ j) L := by
        have hj : e₂ j ∉ I₁ :=
          (Finset.mem_sdiff.mp ((Finset.univ \ I₁).orderEmbOfFin_mem hI₂ j)).2
        rw [← hstep1, reachableStep_fst_succ, Finset.mem_filter, reachableStep_snd_zero] at hj
        push Not at hj
        exact hj (Finset.mem_univ _)
      have hR : (reachableStep L g (t + 2)).1 =
          I₁ ∪ (reachableStep L₁ g₂ (t + 1)).1.map e₂.toEmbedding := by
        ext a
        rw [Finset.mem_union, Finset.mem_map]
        by_cases haI : a ∈ I₁
        · have ha_reach : a ∈ (reachableStep L g (t + 2)).1 :=
            reachableStep_fst_mono_le L g (by omega : 1 ≤ t + 2) (hstep1 ▸ haI)
          exact ⟨fun _ ↦ Or.inl haI, fun _ ↦ ha_reach⟩
        · have ha_sdiff : a ∈ Finset.univ \ I₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haI⟩
          obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin (Finset.univ \ I₁) hI₂).symm.subset
            ha_sdiff
          rw [reachableStep_fst_succ, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          rw [ih.2, Finset.disjoint_union_right, not_and_or]
          rw [eq_false (not_not.mpr (hdisj_e₂ j)), false_or]
          constructor
          · intro hnd
            refine Or.inr ⟨j, ?_, rfl⟩
            rw [reachableStep_fst_succ, Finset.mem_filter]
            exact ⟨Finset.mem_univ j, hnd⟩
          · rintro (hc | ⟨j', hj', heq⟩)
            · exact absurd hc haI
            · obtain rfl : j' = j := e₂.injective (show e₂ j' = e₂ j from heq)
              rw [reachableStep_fst_succ, Finset.mem_filter] at hj'
              exact hj'.2
      have hS : (reachableStep L g (t + 2)).2 = L ∪ (reachableStep L₁ g₂ (t + 1)).2 := by
        rw [reachableStep_snd_succ, reachableStep_snd_succ, hR]
        ext x
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_map,
          RelEmbedding.coe_toEmbedding]
        constructor
        · rintro (hxL | ⟨a, ha, hxa⟩)
          · exact Or.inl hxL
          · rcases ha with haI | ⟨j, hj, rfl⟩
            · exact Or.inr (Or.inl (hL₁_eq ▸ Finset.mem_biUnion.mpr ⟨a, haI, hxa⟩))
            · exact Or.inr (Or.inr ⟨j, hj, hxa⟩)
        · rintro (hxL | hxL₁ | ⟨j, hj, hxj⟩)
          · exact Or.inl hxL
          · rw [hL₁_eq, Finset.mem_biUnion] at hxL₁
            obtain ⟨a, haI, hxa⟩ := hxL₁
            exact Or.inr ⟨a, Or.inl haI, hxa⟩
          · exact Or.inr ⟨e₂ j, Or.inr ⟨j, hj, rfl⟩, hxj⟩
      exact ⟨hR, hS⟩
  refine ⟨hg₁, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ hgA _, ?_⟩⟩
  have hm₁_pos : 1 ≤ m₁ := (Finset.mem_Icc.mp hm₁).1
  have hn_le : n + 1 - m₁ ≤ n := by omega
  rw [← (reachableStep_eq_of_le L₁ g₂ hn_le).1]
  ext j
  simp only [Finset.mem_univ, iff_true]
  have hmem : e₂ j ∈ (reachableStep L g (n + 1)).1 := hguniv ▸ Finset.mem_univ (e₂ j)
  rw [(hreach_ind n).1, Finset.mem_union, Finset.mem_map] at hmem
  rcases hmem with hI | ⟨j', hj', heq⟩
  · exact absurd hI (Finset.mem_sdiff.mp ((Finset.univ \ I₁).orderEmbOfFin_mem hI₂ j)).2
  · obtain rfl : j' = j := e₂.injective (show e₂ j' = e₂ j from heq)
    exact hj'

private lemma sum_activeSubsets_not_disjoint_norm_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ L : Finset (Site D)} {k : ℕ}
    {g₀ α : ℝ} (hg : 0 ≤ g₀) (hDecay : HasPowerLawDecay Φ Λ g₀ α) :
    ∑ Z ∈ (activeSubsets Φ Λ k).filter (fun Z ↦ ¬Disjoint Z L), ‖Φ Z‖ ≤
      (L.card : ℝ) * g₀ := by
  calc ∑ Z ∈ (activeSubsets Φ Λ k).filter (fun Z ↦ ¬Disjoint Z L), ‖Φ Z‖
      ≤ ∑ Z ∈ (activeSubsets Φ Λ k).filter (fun Z ↦ ¬Disjoint Z L),
          ∑ i ∈ L, (if i ∈ Z then ‖Φ Z‖ else 0) := by
        refine Finset.sum_le_sum fun Z hZ ↦ ?_
        obtain ⟨i, hiZ, hiL⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hZ).2
        simpa [hiZ] using Finset.single_le_sum (f := fun j ↦ if j ∈ Z then ‖Φ Z‖ else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) hiL
    _ = ∑ i ∈ L, ∑ Z ∈ (activeSubsets Φ Λ k).filter (fun Z ↦ ¬Disjoint Z L),
          (if i ∈ Z then ‖Φ Z‖ else 0) := Finset.sum_comm
    _ ≤ ∑ i ∈ L, g₀ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hiΛ : i ∈ Λ
        · calc _ ≤ ∑ Z ∈ Λ.powerset.filter (fun Z ↦ i ∈ Z), ‖Φ Z‖ := by
                rw [← Finset.sum_filter]
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun Z hZ ↦ ?_)
                  (fun _ _ _ ↦ norm_nonneg _)
                have hZ' := Finset.mem_filter.mp hZ
                have hZ_act := (Finset.mem_filter.mp hZ'.1).1
                rw [activeSubsets_def, Finset.mem_filter] at hZ_act
                exact Finset.mem_filter.mpr ⟨hZ_act.1, hZ'.2⟩
            _ ≤ g₀ := hDecay.sum_norm_mem_le hiΛ
        · have hzero : ∀ Z ∈ (activeSubsets Φ Λ k).filter (fun Z ↦ ¬Disjoint Z L),
              (if i ∈ Z then ‖Φ Z‖ else 0) = 0 := fun Z hZ ↦ by
            have hZ_act := (Finset.mem_filter.mp hZ).1
            rw [activeSubsets_def, Finset.mem_filter, Finset.mem_powerset] at hZ_act
            have hnot : i ∉ Z := fun hiZ ↦ hiΛ (hZ_act.1 hiZ)
            simp [hnot]
          rw [Finset.sum_eq_zero hzero]
          exact hg
    _ = (L.card : ℝ) * g₀ := by simp

private lemma sum_piFinset_prod_eq_pow {ι : Type*} (T : Finset ι) (c : ι → ℝ) :
    ∀ n : ℕ, (∑ f ∈ Fintype.piFinset (fun _ : Fin n ↦ T), ∏ j : Fin n, c (f j)) =
      (∑ Z ∈ T, c Z) ^ n
  | 0 => by
    rw [pow_zero, Finset.sum_eq_single Fin.elim0]
    · simp
    · intro g _ hg; exact absurd (Subsingleton.elim g Fin.elim0) hg
    · intro h; exact absurd (Fintype.mem_piFinset.mpr fun r ↦ r.elim0) h
  | n + 1 => by
    rw [pow_succ', ← sum_piFinset_prod_eq_pow T c n, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine (Finset.sum_bij' (fun p _ ↦ Fin.cons p.1 p.2) (fun g _ ↦ (g 0, Fin.tail g))
      (fun p hp ↦ ?_) (fun g hg ↦ ?_) (fun p _ ↦ by simp)
      (fun g _ ↦ Fin.cons_self_tail g) (fun p _ ↦ ?_)).symm
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      exact Fintype.mem_piFinset.mpr (Fin.cases hp1 (Fintype.mem_piFinset.mp hp2))
    · have hg' := Fintype.mem_piFinset.mp hg
      exact Finset.mem_product.mpr ⟨hg' 0, Fintype.mem_piFinset.mpr fun j ↦ hg' j.succ⟩
    · simp [Fin.prod_univ_succ]

private lemma prod_fin_split {m m₁ : ℕ}
    (I₁ : Finset (Fin m)) (hI₁ : I₁.card = m₁)
    (hI₂ : (Finset.univ \ I₁).card = m - m₁) (w : Fin m → ℝ) :
    (∏ a : Fin m, w a) =
      (∏ j : Fin m₁, w (I₁.orderEmbOfFin hI₁ j)) *
        (∏ j : Fin (m - m₁), w ((Finset.univ \ I₁).orderEmbOfFin hI₂ j)) := by
  let e₁ := I₁.orderEmbOfFin hI₁
  let e₂ := (Finset.univ \ I₁).orderEmbOfFin hI₂
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a ↦ a ∈ I₁)]
  congr 1
  · refine (Finset.prod_bij (fun j _ ↦ e₁ j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, I₁.orderEmbOfFin_mem hI₁ j⟩)
      (fun _ _ _ _ h ↦ e₁.injective h) (fun a ha ↦ by
        obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin I₁ hI₁).symm.subset
          (Finset.mem_filter.mp ha).2
        exact ⟨j, Finset.mem_univ j, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  · refine (Finset.prod_bij (fun j _ ↦ e₂ j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_sdiff.mp ((Finset.univ \ I₁).orderEmbOfFin_mem hI₂ j)).2⟩)
      (fun _ _ _ _ h ↦ e₂.injective h) (fun a ha ↦ by
        have has : a ∈ Finset.univ \ I₁ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
        obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin (Finset.univ \ I₁) hI₂).symm.subset has
        exact ⟨j, Finset.mem_univ j, rfl⟩)
      (fun _ _ ↦ rfl)).symm

/-- Exact inductive bound on attached BFS remainder tuples:
`(n!)⁻¹ * ∑_{g ∈ reachTuples L n} ∏_a ‖Φ (g a)‖ ≤ g₀^n * bfsLayerBound k |L| n`. -/
theorem sum_reachTuples_prod_norm_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ : Finset (Site D)} {k : ℕ}
    {g₀ α : ℝ} (hg : 0 ≤ g₀) (hDecay : HasPowerLawDecay Φ Λ g₀ α) :
    ∀ (n : ℕ) (L : Finset (Site D)),
      (n.factorial : ℝ)⁻¹ * ∑ g ∈ reachTuples Φ Λ k L n, ∏ a : Fin n, ‖Φ (g a)‖ ≤
        g₀ ^ n * bfsLayerBound k L.card n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L
    cases n with
    | zero =>
      rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero, bfsLayerBound_zero,
        one_mul]
      have hsub : reachTuples Φ Λ k L 0 ⊆ {Fin.elim0} := fun g _ ↦
        Finset.mem_singleton.mpr (Subsingleton.elim g Fin.elim0)
      calc ∑ g ∈ reachTuples Φ Λ k L 0, ∏ a : Fin 0, ‖Φ (g a)‖
          ≤ ∑ g ∈ ({Fin.elim0} : Finset (Fin 0 → Finset (Site D))),
              ∏ a : Fin 0, ‖Φ (g a)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = 1 := by simp
    | succ n =>
      let R := reachTuples Φ Λ k L (n + 1)
      have hne : ∀ g ∈ R, 1 ≤ (reachableStep L g 1).1.card := by
        intro g hgR
        dsimp only [R] at hgR
        rw [reachTuples_def, Finset.mem_filter] at hgR
        by_contra hlt
        have hemp : (reachableStep L g 1).1 = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        have heq01 : (reachableStep L g 0).1 = (reachableStep L g 1).1 := by
          rw [reachableStep_fst_zero, hemp]
        have hconst := (reachableStep_const_from L g heq01 (n + 1)).1
        rw [reachableStep_fst_zero, zero_add, hgR.2] at hconst
        have h0 : (0 : Fin (n + 1)) ∈ (∅ : Finset (Fin (n + 1))) := by
          rw [← hconst]; exact Finset.mem_univ _
        exact Finset.notMem_empty _ h0
      have hfib : ∑ g ∈ R, ∏ a : Fin (n + 1), ‖Φ (g a)‖ =
          ∑ m₁ ∈ Finset.Icc 1 (n + 1),
            ∑ I₁ ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard m₁,
              ∑ g ∈ R.filter (fun g ↦ (reachableStep L g 1).1 = I₁),
                ∏ a : Fin (n + 1), ‖Φ (g a)‖ := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 (n + 1))
          (g := fun g ↦ (reachableStep L g 1).1.card) (fun g hgR ↦ Finset.mem_Icc.mpr
            ⟨hne g hgR, (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n + 1))⟩)]
        refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
        rw [← Finset.sum_fiberwise_of_maps_to
          (t := (Finset.univ : Finset (Fin (n + 1))).powersetCard m₁)
          (g := fun g ↦ (reachableStep L g 1).1) (fun g hgR ↦ Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by
              dsimp only [R] at hgR
              rw [reachTuples_def, Finset.mem_filter] at hgR
              exact hgR.2⟩)]
        refine Finset.sum_congr rfl fun I₁ hI₁ ↦ Finset.sum_congr (by
          ext g; simp only [Finset.mem_filter, and_assoc]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
            fun ⟨h1, h3⟩ ↦ ⟨h1, h3 ▸ (Finset.mem_powersetCard.mp hI₁).2, h3⟩⟩) fun _ _ ↦ rfl
      have hI₁_bound : ∀ m₁ ∈ Finset.Icc 1 (n + 1),
          ∀ I₁ ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard m₁,
            ∑ g ∈ R.filter (fun g ↦ (reachableStep L g 1).1 = I₁),
              ∏ a : Fin (n + 1), ‖Φ (g a)‖ ≤
                ((L.card : ℝ) * g₀) ^ m₁ *
                  (((n + 1 - m₁).factorial : ℝ) * g₀ ^ (n + 1 - m₁) *
                    bfsLayerBound k (k * m₁) (n + 1 - m₁)) := by
        intro m₁ hm₁ I₁ hI₁
        have hI₁_card : I₁.card = m₁ := (Finset.mem_powersetCard.mp hI₁).2
        have hI₂_card : (Finset.univ \ I₁).card = n + 1 - m₁ := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI₁_card]
        let e₁ := I₁.orderEmbOfFin hI₁_card
        let e₂ := (Finset.univ \ I₁).orderEmbOfFin hI₂_card
        let F₁ := Fintype.piFinset fun _ : Fin m₁ ↦
          (activeSubsets Φ Λ k).filter fun Z ↦ ¬Disjoint Z L
        let T := F₁.sigma fun g₁ ↦ reachTuples Φ Λ k (Finset.univ.biUnion g₁) (n + 1 - m₁)
        let splitMap : (Fin (n + 1) → Finset (Site D)) →
            (g₁ : Fin m₁ → Finset (Site D)) × (Fin (n + 1 - m₁) → Finset (Site D)) :=
          fun g ↦ ⟨fun j ↦ g (e₁ j), fun j ↦ g (e₂ j)⟩
        have hmaps : ∀ g ∈ R.filter (fun g ↦ (reachableStep L g 1).1 = I₁),
            splitMap g ∈ T := by
          intro g hg
          obtain ⟨hgR, hstep1⟩ := Finset.mem_filter.mp hg
          have hsp := reachTuples_split_step hm₁ hI₁_card hI₂_card hgR hstep1
          exact Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
            Finset.mem_filter.mpr (hsp.1 j), hsp.2⟩
        have hinj : Set.InjOn splitMap (R.filter (fun g ↦ (reachableStep L g 1).1 = I₁)) := by
          intro g _ g' _ heq
          funext a
          by_cases ha : a ∈ I₁
          · obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin I₁ hI₁_card).symm.subset ha
            exact congrFun (congrArg Sigma.fst heq) j
          · have has : a ∈ Finset.univ \ I₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
            obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin (Finset.univ \ I₁) hI₂_card).symm.subset
              has
            have hsnd := congrArg Sigma.snd heq
            simp only [splitMap] at hsnd
            exact congrFun hsnd j
        have hweight : ∀ g, ∏ a : Fin (n + 1), ‖Φ (g a)‖ =
            (∏ j : Fin m₁, ‖Φ ((splitMap g).1 j)‖) *
              (∏ j : Fin (n + 1 - m₁), ‖Φ ((splitMap g).2 j)‖) := fun g ↦
          prod_fin_split I₁ hI₁_card hI₂_card (fun a ↦ ‖Φ (g a)‖)
        calc ∑ g ∈ R.filter (fun g ↦ (reachableStep L g 1).1 = I₁), ∏ a : Fin (n + 1), ‖Φ (g a)‖
            ≤ ∑ p ∈ T, (∏ j : Fin m₁, ‖Φ (p.1 j)‖) *
                (∏ j : Fin (n + 1 - m₁), ‖Φ (p.2 j)‖) := by
              simp_rw [hweight]
              exact Finset.sum_le_sum_of_injOn splitMap hinj
                (Finset.image_subset_iff.mpr hmaps) (fun _ _ ↦ le_rfl) fun _ _ _ ↦ by positivity
          _ = ∑ g₁ ∈ F₁, (∏ j : Fin m₁, ‖Φ (g₁ j)‖) *
                ∑ g₂ ∈ reachTuples Φ Λ k (Finset.univ.biUnion g₁) (n + 1 - m₁),
                  ∏ j : Fin (n + 1 - m₁), ‖Φ (g₂ j)‖ := by
              rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
              rw [Finset.mul_sum]
          _ ≤ ∑ g₁ ∈ F₁, (∏ j : Fin m₁, ‖Φ (g₁ j)‖) *
                (((n + 1 - m₁).factorial : ℝ) * g₀ ^ (n + 1 - m₁) *
                  bfsLayerBound k (k * m₁) (n + 1 - m₁)) := by
              refine Finset.sum_le_sum fun g₁ hg₁ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hm₁_pos : 1 ≤ m₁ := (Finset.mem_Icc.mp hm₁).1
              have hfac_pos : (0 : ℝ) < (n + 1 - m₁).factorial :=
                Nat.cast_pos.mpr (Nat.factorial_pos _)
              have hih := ih (n + 1 - m₁) (by omega) (Finset.univ.biUnion g₁)
              have hsum : ∑ g₂ ∈ reachTuples Φ Λ k (Finset.univ.biUnion g₁) (n + 1 - m₁),
                    ∏ j : Fin (n + 1 - m₁), ‖Φ (g₂ j)‖ ≤
                  ((n + 1 - m₁).factorial : ℝ) * (g₀ ^ (n + 1 - m₁) *
                    bfsLayerBound k (Finset.univ.biUnion g₁).card (n + 1 - m₁)) :=
                (inv_mul_le_iff₀ hfac_pos).mp hih
              have hcard_L₁ : (Finset.univ.biUnion g₁).card ≤ k * m₁ := by
                calc (Finset.univ.biUnion g₁).card
                    ≤ ∑ j : Fin m₁, (g₁ j).card := Finset.card_biUnion_le
                  _ ≤ ∑ _ : Fin m₁, k := Finset.sum_le_sum fun j _ ↦ by
                      have hj := Fintype.mem_piFinset.mp hg₁ j
                      rw [Finset.mem_filter, activeSubsets_def, Finset.mem_filter] at hj
                      exact hj.1.2.2
                  _ = k * m₁ := by simp [mul_comm]
              have hmono := bfsLayerBound_mono k hcard_L₁ (n + 1 - m₁)
              have hg_nn : 0 ≤ g₀ ^ (n + 1 - m₁) := pow_nonneg hg _
              have hle1 : ((n + 1 - m₁).factorial : ℝ) * (g₀ ^ (n + 1 - m₁) *
                  bfsLayerBound k (Finset.univ.biUnion g₁).card (n + 1 - m₁)) ≤
                  ((n + 1 - m₁).factorial : ℝ) * (g₀ ^ (n + 1 - m₁) *
                    bfsLayerBound k (k * m₁) (n + 1 - m₁)) := by gcongr
              exact hsum.trans (hle1.trans_eq (by ring))
          _ = (∑ g₁ ∈ F₁, ∏ j : Fin m₁, ‖Φ (g₁ j)‖) *
                (((n + 1 - m₁).factorial : ℝ) * g₀ ^ (n + 1 - m₁) *
                  bfsLayerBound k (k * m₁) (n + 1 - m₁)) := (Finset.sum_mul _ _ _).symm
          _ ≤ ((L.card : ℝ) * g₀) ^ m₁ *
                (((n + 1 - m₁).factorial : ℝ) * g₀ ^ (n + 1 - m₁) *
                  bfsLayerBound k (k * m₁) (n + 1 - m₁)) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity)
                (bfsLayerBound_nonneg k (n + 1 - m₁) (k * m₁)))
              dsimp only [F₁]
              rw [sum_piFinset_prod_eq_pow _ (fun Z ↦ ‖Φ Z‖) m₁]
              exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                (sum_activeSubsets_not_disjoint_norm_le hg hDecay) m₁
      rw [hfib, Finset.mul_sum, bfsLayerBound_succ, Finset.mul_sum]
      refine Finset.sum_le_sum fun m₁ hm₁ ↦ ?_
      have hm₁_le : m₁ ≤ n + 1 := (Finset.mem_Icc.mp hm₁).2
      have hfac_n1 : ((n + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
      have hfac_m1 : (m₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m₁)
      have hfac_rem : ((n + 1 - m₁).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - m₁))
      have hch : ((n + 1).choose m₁ : ℝ) * (m₁.factorial : ℝ) * ((n + 1 - m₁).factorial : ℝ) =
          ((n + 1).factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm₁_le
      calc ((n + 1).factorial : ℝ)⁻¹ *
            ∑ I₁ ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard m₁,
              ∑ g ∈ R.filter (fun g ↦ (reachableStep L g 1).1 = I₁), ∏ a : Fin (n + 1), ‖Φ (g a)‖
          ≤ ((n + 1).factorial : ℝ)⁻¹ *
              ∑ _I₁ ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard m₁,
                ((L.card : ℝ) * g₀) ^ m₁ * (((n + 1 - m₁).factorial : ℝ) * g₀ ^ (n + 1 - m₁) *
                  bfsLayerBound k (k * m₁) (n + 1 - m₁)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hI₁_bound m₁ hm₁)) (by positivity)
        _ = ((n + 1).factorial : ℝ)⁻¹ * ((n + 1).choose m₁ : ℝ) * (((L.card : ℝ) * g₀) ^ m₁ *
              (((n + 1 - m₁).factorial : ℝ) * g₀ ^ (n + 1 - m₁) *
                bfsLayerBound k (k * m₁) (n + 1 - m₁))) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← mul_assoc]
        _ = (((n + 1).choose m₁ : ℝ) * (m₁.factorial : ℝ) * ((n + 1 - m₁).factorial : ℝ)) /
              ((n + 1).factorial : ℝ) * (g₀ ^ m₁ * g₀ ^ (n + 1 - m₁)) *
              (((L.card : ℝ) ^ m₁ / (m₁.factorial : ℝ)) *
                bfsLayerBound k (k * m₁) (n + 1 - m₁)) := by
            rw [mul_pow]; field_simp [hfac_n1, hfac_m1, hfac_rem]
        _ = g₀ ^ (n + 1) * (((L.card : ℝ) ^ m₁ / (m₁.factorial : ℝ)) *
              bfsLayerBound k (k * m₁) (n + 1 - m₁)) := by
            rw [hch, div_self hfac_n1, one_mul, ← pow_add, Nat.add_sub_of_le hm₁_le]

end BFSLayer

end Papers.arxiv_2404_04172
