module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean McGuinness, "Skew circuits and
   circumference in a binary matroid", arXiv:2406.13861, https://arxiv.org/abs/2406.13861.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13861.DisjointTriples
public import Papers.arxiv_2406_13861.MatrixTypes

/-!
# Section 7 Assembly, Main Circumference Theorem, and Intended-Domain Witnesses

This module completes Section 7 of Sean McGuinness, *Skew circuits and circumference in a binary
matroid* (`arXiv:2406.13861`), assembling the matrix-type reduction (`B_1' = T_q`, `B_2' = I_q`),
Ramsey signature uniformization, and pairwise disjoint $I$-triples to establish Scenario **S2**,
deduce **Theorem 1.3** for all `k : ℕ`, state the verified binary specialization of
**Conjecture 1.2**, and construct an explicit high-linkage binary vector-matroid witness for every
`k : ℕ`.

## Main declarations

- Section 7 assembly (`L1022–1045`): `section7_scenarioS2_of_lowerTri_id_and_disjoint_triples`
  and `scenarioS2_of_noncircuit_subsystem`.
- Linkage thresholds: `qTarget`, `pSigTarget`, `pMatrixTarget`, `alphaEven`, `alphaBound`.
- Main Theorem 1.3 (`\label{the-main}`, `L336–339`): `theorem_main_alphaBound`, `theorem_main`,
  `theorem_main_int_sub`, and `binary_skewCircuitCircumferenceConjecture`.
- Intended-domain non-vacuity (`k : ℕ` arbitrary): `exists_intended_binary_matroid_witness`.

## Source correspondence

In `CircuitIntersectSubmit4.tex`:

- `\label{the-main}` (Theorem 1.3, lines 336–339, 341): `theorem_main`, `theorem_main_alphaBound`,
  `theorem_main_int_sub`, `binary_skewCircuitCircumferenceConjecture`.
- Section 7 (lines 1022–1045): `section7_scenarioS2_of_lowerTri_id_and_disjoint_triples`,
  `scenarioS2_of_noncircuit_subsystem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_13861

open Set Matroid PaperLib.Matroid

/-! ### 1. Section 7: Constructing Disjoint Cycles for Scenario S2 -/

section Section7

private lemma fin_sum_getElem_eq_sum : ∀ (s : List ℕ), (∑ r : Fin s.length, s[r.1]) = s.sum
  | [] => by simp
  | a :: rest => by
    change (∑ r : Fin (rest.length + 1), (a :: rest)[r.1]) = (a :: rest).sum
    rw [Fin.sum_univ_succ, List.sum_cons]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [fin_sum_getElem_eq_sum rest]

/-- Four-subset set-theoretic lemma for Section 7 step (A) (line 1037): if four pairwise distinct
subsets `A 0, A 1, A 2, A 3` satisfy `StrictlyComparable (A i) (A j)` for all `i < j`, then their
linear inclusion order gives disjoint symmetric differences `A 0 ∆ A 1` and `A 2 ∆ A 3` after
sorting into strictly increasing order along an equivalence `σ : Fin 4 ≃ Fin 4`. -/
private lemma exists_perm_strict_chain_four {α : Type*} {A : Fin 4 → Set α}
    (hcomp : ∀ i j : Fin 4, i < j → StrictlyComparable (A i) (A j)) :
    ∃ σ : Fin 4 ≃ Fin 4, ∀ i j : Fin 4, i < j → A (σ i) ⊂ A (σ j) := by
  classical
  have hcomp_ne : ∀ i j : Fin 4, i ≠ j → StrictlyComparable (A i) (A j) := fun i j hij ↦
    (lt_or_gt_of_ne hij).elim (fun h ↦ hcomp i j h) (fun h ↦ (hcomp j i h).symm)
  let cnt : Fin 4 → Fin 4 := fun i ↦
    ⟨(Finset.univ.filter fun j : Fin 4 ↦ A j ⊂ A i).card, by
      have hsub : (Finset.univ.filter fun j : Fin 4 ↦ A j ⊂ A i) ⊆ Finset.univ.erase i :=
        fun j hj ↦ Finset.mem_erase.mpr
          ⟨fun hji ↦ by subst hji; exact (Finset.mem_filter.mp hj).2.false, Finset.mem_univ j⟩
      have hcard_er : (Finset.univ.erase i).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_card hsub).trans_lt (by omega)⟩
  have hlt_cnt : ∀ i j : Fin 4, A i ⊂ A j → cnt i < cnt j := by
    intro i j hij
    change (Finset.univ.filter fun x ↦ A x ⊂ A i).card <
      (Finset.univ.filter fun x ↦ A x ⊂ A j).card
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩,
        fun hi ↦ (Finset.mem_filter.mp hi).2.false⟩)
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.trans hij⟩
  have hcnt_lt_of_lt : ∀ i j : Fin 4, cnt i < cnt j → A i ⊂ A j := by
    intro i j hij
    have hne_ij : i ≠ j := fun h ↦ by subst h; exact hij.false
    rcases strictlyComparable_iff.mp (hcomp_ne i j hne_ij) with h1 | h2
    · exact h1
    · exact False.elim (lt_asymm hij (hlt_cnt j i h2))
  have hinj : Function.Injective cnt := by
    intro i j hij
    by_contra hne_ij
    rcases strictlyComparable_iff.mp (hcomp_ne i j hne_ij) with h1 | h2
    · exact absurd hij (ne_of_lt (hlt_cnt i j h1))
    · exact absurd hij.symm (ne_of_lt (hlt_cnt j i h2))
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective cnt ((Fintype.bijective_iff_injective_and_card cnt).mpr
    ⟨hinj, rfl⟩)
  refine ⟨e.symm, fun i j hij ↦ hcnt_lt_of_lt _ _ ?_⟩
  have he₁ : cnt (e.symm i) = i := e.apply_symm_apply i
  have he₂ : cnt (e.symm j) = j := e.apply_symm_apply j
  rwa [he₁, he₂]

private lemma disjoint_symmDiff_of_strict_chain_four {α : Type*} {B₀ B₁ B₂ B₃ : Set α}
    (h01 : B₀ ⊂ B₁) (h12 : B₁ ⊂ B₂) (h23 : B₂ ⊂ B₃) :
    Disjoint (symmDiff B₀ B₁) (symmDiff B₂ B₃) := by
  have h1 : symmDiff B₀ B₁ ⊆ B₁ := symmDiff_subset_union.trans (union_subset h01.subset Subset.rfl)
  have h2 : Disjoint B₁ (symmDiff B₂ B₃) := by
    rw [disjoint_left]
    intro x hxB₁ hx23
    have hxB₂ : x ∈ B₂ := h12.subset hxB₁
    have hxB₃ : x ∈ B₃ := h23.subset hxB₂
    rcases hx23 with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn hxB₃
    · exact hn hxB₂
  exact h2.mono_left h1

/-- Pure set-theoretic lemma for Section 7 step (B) (line 1042): if four nonempty proper subsets
`A 0, A 1, A 2, A 3` of `C` satisfy `DisjointOrCoDisjointOn C (A i) (A j)` for all `i ≠ j`, then
for any partition into two pairs `(p₁, p₂)` and `(p₃, p₄)` of distinct indices, `symmDiff (A p₁)
(A p₂)` and `symmDiff (A p₃) (A p₄)` are disjoint. -/
private lemma disjoint_symmDiff_of_pairwise_disjointOrCoDisjointOn {α : Type*} {C : Set α}
    {A : Fin 4 → Set α}
    (hne : ∀ i, (A i).Nonempty) (hssub : ∀ i, A i ⊂ C)
    (hdc : ∀ i j, i ≠ j → DisjointOrCoDisjointOn C (A i) (A j))
    {p₁ p₂ p₃ p₄ : Fin 4}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄) :
    Disjoint (symmDiff (A p₁) (A p₂)) (symmDiff (A p₃) (A p₄)) := by
  have core : ∀ a b c d : Fin 4,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ x, x ∈ A a \ A b → x ∈ A c \ A d → False := by
    intro a b c d hab hac had hbc hbd hcd x ⟨hxa, hnxB⟩ ⟨hxc, hnxD⟩
    have hxC : x ∈ C := (hssub a).subset hxa
    have hcodj_ac : CoDisjointOn C (A a) (A c) := by
      rcases disjointOrCoDisjointOn_iff.mp (hdc a c hac) with hdj | hc
      · exact False.elim (hdj.le_bot ⟨hxa, hxc⟩)
      · exact hc
    have hdj_bd : Disjoint (A b) (A d) := by
      rcases disjointOrCoDisjointOn_iff.mp (hdc b d hbd) with hdj | hc
      · exact hdj
      · exact False.elim ((coDisjointOn_iff.mp hc).le_bot ⟨⟨hxC, hnxB⟩, ⟨hxC, hnxD⟩⟩)
    rcases disjointOrCoDisjointOn_iff.mp (hdc b c hbc) with hdj_bc | hcodj_bc
    · rcases disjointOrCoDisjointOn_iff.mp (hdc a d had) with hdj_ad | hcodj_ad
      · rcases disjointOrCoDisjointOn_iff.mp (hdc c d hcd) with hdj_cd | hcodj_cd
        · obtain ⟨z, hzd⟩ := hne d
          have hzC : z ∈ C := (hssub d).subset hzd
          have hzna : z ∉ A a := hdj_ad.notMem_of_mem_right hzd
          have hzc : z ∈ A c := by_contra fun hznc ↦
            (coDisjointOn_iff.mp hcodj_ac).le_bot ⟨⟨hzC, hzna⟩, ⟨hzC, hznc⟩⟩
          exact hdj_cd.le_bot ⟨hzc, hzd⟩
        · have h_c_eq : C ⊆ A c := fun z hzC ↦ by
            by_cases hzc : z ∈ A c
            · exact hzc
            · have hza : z ∈ A a := by_contra fun hzna ↦
                (coDisjointOn_iff.mp hcodj_ac).le_bot ⟨⟨hzC, hzna⟩, ⟨hzC, hzc⟩⟩
              have hznd : z ∉ A d := hdj_ad.notMem_of_mem_left hza
              exact False.elim ((coDisjointOn_iff.mp hcodj_cd).le_bot ⟨⟨hzC, hzc⟩, ⟨hzC, hznd⟩⟩)
          exact (hssub c).not_subset h_c_eq
      · rcases disjointOrCoDisjointOn_iff.mp (hdc c d hcd) with hdj_cd | hcodj_cd
        · have h_a_eq : C ⊆ A a := fun z hzC ↦ by
            by_cases hzd : z ∈ A d
            · have hznc : z ∉ A c := hdj_cd.notMem_of_mem_right hzd
              exact by_contra fun hzna ↦
                (coDisjointOn_iff.mp hcodj_ac).le_bot ⟨⟨hzC, hzna⟩, ⟨hzC, hznc⟩⟩
            · exact by_contra fun hzna ↦
                (coDisjointOn_iff.mp hcodj_ad).le_bot ⟨⟨hzC, hzna⟩, ⟨hzC, hzd⟩⟩
          exact (hssub a).not_subset h_a_eq
        · obtain ⟨y, hyb⟩ := hne b
          have hyC : y ∈ C := (hssub b).subset hyb
          exact (coDisjointOn_iff.mp hcodj_cd).le_bot
            ⟨⟨hyC, hdj_bc.notMem_of_mem_left hyb⟩, ⟨hyC, hdj_bd.notMem_of_mem_left hyb⟩⟩
    · rcases disjointOrCoDisjointOn_iff.mp (hdc a b hab) with hdj_ab | hcodj_ab
      · rcases disjointOrCoDisjointOn_iff.mp (hdc a d had) with hdj_ad | hcodj_ad
        · have h_c_eq : C ⊆ A c := fun z hzC ↦ by_contra fun hznc ↦ by
            have hza : z ∈ A a := by_contra fun hzna ↦
              (coDisjointOn_iff.mp hcodj_ac).le_bot ⟨⟨hzC, hzna⟩, ⟨hzC, hznc⟩⟩
            have hzb : z ∈ A b := by_contra fun hznb ↦
              (coDisjointOn_iff.mp hcodj_bc).le_bot ⟨⟨hzC, hznb⟩, ⟨hzC, hznc⟩⟩
            exact hdj_ab.le_bot ⟨hza, hzb⟩
          exact (hssub c).not_subset h_c_eq
        · obtain ⟨y, hyb⟩ := hne b
          have hyC : y ∈ C := (hssub b).subset hyb
          have hyna : y ∉ A a := hdj_ab.notMem_of_mem_right hyb
          have hynd : y ∉ A d := hdj_bd.notMem_of_mem_left hyb
          exact (coDisjointOn_iff.mp hcodj_ad).le_bot ⟨⟨hyC, hyna⟩, ⟨hyC, hynd⟩⟩
      · rcases disjointOrCoDisjointOn_iff.mp (hdc c d hcd) with hdj_cd | hcodj_cd
        · obtain ⟨z, hzd⟩ := hne d
          have hzC : z ∈ C := (hssub d).subset hzd
          exact (coDisjointOn_iff.mp hcodj_bc).le_bot
            ⟨⟨hzC, hdj_bd.notMem_of_mem_right hzd⟩, ⟨hzC, hdj_cd.notMem_of_mem_right hzd⟩⟩
        · rcases disjointOrCoDisjointOn_iff.mp (hdc a d had) with hdj_ad | hcodj_ad
          · have h_c_eq : C ⊆ A c := fun z hzC ↦ by_contra fun hznc ↦ by
              have hza : z ∈ A a := by_contra fun hzna ↦
                (coDisjointOn_iff.mp hcodj_ac).le_bot ⟨⟨hzC, hzna⟩, ⟨hzC, hznc⟩⟩
              have hzd : z ∈ A d := by_contra fun hznd ↦
                (coDisjointOn_iff.mp hcodj_cd).le_bot ⟨⟨hzC, hznc⟩, ⟨hzC, hznd⟩⟩
              exact hdj_ad.le_bot ⟨hza, hzd⟩
            exact (hssub c).not_subset h_c_eq
          · have h_a_eq : C ⊆ A a := fun z hzC ↦ by_contra fun hzna ↦ by
              have hzb : z ∈ A b := by_contra fun hznb ↦
                (coDisjointOn_iff.mp hcodj_ab).le_bot ⟨⟨hzC, hzna⟩, ⟨hzC, hznb⟩⟩
              have hznd : z ∉ A d := hdj_bd.notMem_of_mem_left hzb
              exact (coDisjointOn_iff.mp hcodj_ad).le_bot ⟨⟨hzC, hzna⟩, ⟨hzC, hznd⟩⟩
            exact (hssub a).not_subset h_a_eq
  rw [disjoint_left]
  intro x hx12 hx34
  rcases hx12 with ⟨hx1, hnx2⟩ | ⟨hx2, hnx1⟩ <;> rcases hx34 with ⟨hx3, hnx4⟩ | ⟨hx4, hnx3⟩
  · exact core p₁ p₂ p₃ p₄ h12 h13 h14 h23 h24 h34 x ⟨hx1, hnx2⟩ ⟨hx3, hnx4⟩
  · exact core p₁ p₂ p₄ p₃ h12 h14 h13 h24 h23 h34.symm x ⟨hx1, hnx2⟩ ⟨hx4, hnx3⟩
  · exact core p₂ p₁ p₃ p₄ h12.symm h23 h24 h13 h14 h34 x ⟨hx2, hnx1⟩ ⟨hx3, hnx4⟩
  · exact core p₂ p₁ p₄ p₃ h12.symm h24 h23 h14 h13 h34.symm x ⟨hx2, hnx1⟩ ⟨hx4, hnx3⟩

/-- **Section 7 Assembly** (`L1022–1045`): given a `q`-chord reduced system `S` realizing `I_q` on
`C₂` (`HasSubmatrixType₂ S .id e₂'`) and a uniform block signature `(k, s, H)` with `Even k` and
`disjointTriplesBound k ≤ q`, Lemma 6.5 yields four disjoint triples `U 0, U 1, U 2, U 3` whose
re-ordered pairs `(V₁, V₂)` satisfy **Scenario S2** in `S.N` for `S.C₁` and `S.C₂`. -/
theorem section7_scenarioS2_of_lowerTri_id_and_disjoint_triples
    {α : Type*} {q k : ℕ} (S : ReducedChordSystem α q)
    {e₂' : Fin q ↪ α} (hB₂ : HasSubmatrixType₂ S .id e₂')
    {s : List ℕ} {H : Set α} (hk_even : Even k) (hq : disjointTriplesBound k ≤ q)
    (hubs : UniformBlockSignature S k s H) :
    ScenarioS2 S.N S.C₁ S.C₂ k := by
  obtain ⟨U, hUdj, hUtr, hUcard⟩ := lemma_disjoint_triples hk_even hq hubs
  have hrel : ∀ i j : Fin 4, i < j →
      StrictlyComparable (S.partD₁ (U i)) (S.partD₁ (U j)) ∧
        DisjointOrCoDisjointOn S.C₂ (S.partD₂ (U i)) (S.partD₂ (U j)) :=
    fun i j hij ↦ (hUtr i j hij).relations
  obtain ⟨σ, hσ⟩ := exists_perm_strict_chain_four fun i j hij ↦ (hrel i j hij).1
  let V₁ : Finset (Fin q) := U (σ 0) ∪ U (σ 1)
  let V₂ : Finset (Fin q) := U (σ 2) ∪ U (σ 3)
  have hdj_01 : Disjoint (U (σ 0)) (U (σ 1)) := hUdj _ _ (σ.injective.ne (by decide))
  have hdj_23 : Disjoint (U (σ 2)) (U (σ 3)) := hUdj _ _ (σ.injective.ne (by decide))
  have hVdj : Disjoint V₁ V₂ := by
    simp only [V₁, V₂, Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨hUdj _ _ (σ.injective.ne (by decide)), hUdj _ _ (σ.injective.ne (by decide))⟩,
      ⟨hUdj _ _ (σ.injective.ne (by decide)), hUdj _ _ (σ.injective.ne (by decide))⟩⟩
  have hk2 : 2 ≤ k := by
    obtain ⟨hslen, hspos, hsum, -⟩ := uniformBlockSignature_iff.mp hubs
    have : 2 ≤ s.sum := by
      calc 2 ≤ s.length := hslen
        _ = ∑ _ : Fin s.length, 1 := by simp
        _ ≤ ∑ r : Fin s.length, s[r.1] := Finset.sum_le_sum fun r _ ↦ hspos r
        _ = s.sum := fin_sum_getElem_eq_sum s
    omega
  have hk_pos : 0 < k := by omega
  have hV₁ne : V₁.Nonempty := by
    dsimp only [V₁]
    obtain h01_ord | h10_ord := lt_or_gt_of_ne (σ.injective.ne (show (0 : Fin 4) ≠ 1 by decide))
    · exact Finset.card_pos.mp (hk_pos.trans_le (hUcard (σ 0) (σ 1) h01_ord))
    · rw [Finset.union_comm]
      exact Finset.card_pos.mp (hk_pos.trans_le (hUcard (σ 1) (σ 0) h10_ord))
  have hV₂ne : V₂.Nonempty := by
    dsimp only [V₂]
    obtain h23_ord | h32_ord := lt_or_gt_of_ne (σ.injective.ne (show (2 : Fin 4) ≠ 3 by decide))
    · exact Finset.card_pos.mp (hk_pos.trans_le (hUcard (σ 2) (σ 3) h23_ord))
    · rw [Finset.union_comm]
      exact Finset.card_pos.mp (hk_pos.trans_le (hUcard (σ 3) (σ 2) h32_ord))
  have hUne : ∀ i : Fin 4, (U i).Nonempty := fun i ↦ by
    obtain ⟨j, hij⟩ : ∃ j : Fin 4, i ≠ j := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (S.isITriple_iff.mp (hUtr i j hlt)).2.2.1
    · exact (S.isITriple_iff.mp (hUtr j i hgt)).2.2.2.1
  have hD₁_dj : Disjoint (S.partD₁ V₁) (S.partD₁ V₂) := by
    rw [S.partD₁_union_disjoint hdj_01, S.partD₁_union_disjoint hdj_23]
    exact disjoint_symmDiff_of_strict_chain_four
      (hσ 0 1 (by decide)) (hσ 1 2 (by decide)) (hσ 2 3 (by decide))
  have hD₂_dj : Disjoint (S.partD₂ V₁) (S.partD₂ V₂) := by
    rw [S.partD₂_union_disjoint hdj_01, S.partD₂_union_disjoint hdj_23]
    refine disjoint_symmDiff_of_pairwise_disjointOrCoDisjointOn
      (fun i ↦ S.partD₂_nonempty (hUne i)) (fun i ↦ S.partD₂_ssubset (hUne i))
      (fun i j hij ↦ (lt_or_gt_of_ne hij).elim (fun h ↦ (hrel i j h).2)
        (fun h ↦ (hrel j i h).2.symm))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  have hcyc_dj : Disjoint (S.cycleD V₁) (S.cycleD V₂) := by
    rw [S.cycleD_eq_parts V₁, S.cycleD_eq_parts V₂]
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · refine Disjoint.union_right (Disjoint.union_right hD₁_dj ?_) ?_
      · exact S.disjoint_circuits.mono (S.partD₁_subset _) (S.partD₂_subset _)
      · exact (S.setX_def ▸ S.disjoint_C₁_setX).mono
          (S.partD₁_subset _) (image_subset_range _ _)
    · refine Disjoint.union_right (Disjoint.union_right ?_ hD₂_dj) ?_
      · exact S.disjoint_circuits.symm.mono (S.partD₂_subset _) (S.partD₁_subset _)
      · exact (S.setX_def ▸ S.disjoint_C₂_setX).mono
          (S.partD₂_subset _) (image_subset_range _ _)
    · refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · exact (S.setX_def ▸ S.disjoint_C₁_setX).symm.mono
          (image_subset_range _ _) (S.partD₁_subset _)
      · exact (S.setX_def ▸ S.disjoint_C₂_setX).symm.mono
          (image_subset_range _ _) (S.partD₂_subset _)
      · rw [Set.disjoint_left]
        rintro _ ⟨i, hi1, rfl⟩ ⟨j, hj2, heq⟩
        have hij := S.x.injective heq
        exact Finset.disjoint_left.mp hVdj hi1 (hij ▸ hj2)
  have hK₁ : S.N.IsCircuit (symmDiff (symmDiff S.C₁ S.C₂) (S.cycleD V₁)) := by
    have heq : symmDiff (symmDiff S.C₁ S.C₂) (S.cycleD V₁) =
        symmDiff (symmDiff (S.cycleD V₁) S.C₁) S.C₂ := by
      ext e; by_cases h1 : e ∈ S.C₁ <;> by_cases h2 : e ∈ S.C₂ <;>
        by_cases h3 : e ∈ S.cycleD V₁ <;> simp [mem_symmDiff, h1, h2, h3]
    rw [heq]
    exact isCircuit_symmDiff_C₁_C₂_of_hasSubmatrixType₂_id S hB₂ hV₁ne
  have hK₂ : S.N.IsCircuit (symmDiff (symmDiff S.C₁ S.C₂) (S.cycleD V₂)) := by
    have heq : symmDiff (symmDiff S.C₁ S.C₂) (S.cycleD V₂) =
        symmDiff (symmDiff (S.cycleD V₂) S.C₁) S.C₂ := by
      ext e; by_cases h1 : e ∈ S.C₁ <;> by_cases h2 : e ∈ S.C₂ <;>
        by_cases h3 : e ∈ S.cycleD V₂ <;> simp [mem_symmDiff, h1, h2, h3]
    rw [heq]
    exact isCircuit_symmDiff_C₁_C₂_of_hasSubmatrixType₂_id S hB₂ hV₂ne
  have hcard_ge : k ≤ (symmDiff (S.C₁ ∪ S.C₂) (S.cycleD V₁ ∪ S.cycleD V₂)).ncard := by
    have hXsub : S.x '' ((V₁ ∪ V₂ : Finset (Fin q)) : Set (Fin q)) ⊆
        symmDiff (S.C₁ ∪ S.C₂) (S.cycleD V₁ ∪ S.cycleD V₂) := by
      rintro _ ⟨i, hi, rfl⟩
      have hxX : S.x i ∈ S.setX := S.mem_setX_iff.mpr ⟨i, rfl⟩
      have hnotC : S.x i ∉ S.C₁ ∪ S.C₂ :=
        fun h ↦ (S.setX_def ▸ S.disjoint_X).le_bot ⟨h, S.setX_def ▸ hxX⟩
      refine Or.inr ⟨?_, hnotC⟩
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hi) with hi1 | hi2
      · left
        have hxD : S.x i ∈ S.cycleD V₁ ∩ S.setX := by
          rw [S.cycleD_inter_setX]; exact ⟨i, hi1, rfl⟩
        exact hxD.1
      · right
        have hxD : S.x i ∈ S.cycleD V₂ ∩ S.setX := by
          rw [S.cycleD_inter_setX]; exact ⟨i, hi2, rfl⟩
        exact hxD.1
    have hfinU : (symmDiff (S.C₁ ∪ S.C₂) (S.cycleD V₁ ∪ S.cycleD V₂)).Finite :=
      ((S.isFinite.ground_finite.subset (S.isCircuit_C₁.subset_ground)).union
        (S.isFinite.ground_finite.subset (S.isCircuit_C₂.subset_ground))).symmDiff
        ((S.cycleD_isCycle V₁).finite.union (S.cycleD_isCycle V₂).finite)
    have hnc_X : (V₁ ∪ V₂).card ≤ (symmDiff (S.C₁ ∪ S.C₂) (S.cycleD V₁ ∪ S.cycleD V₂)).ncard := by
      calc (V₁ ∪ V₂).card = (S.x '' ((V₁ ∪ V₂ : Finset (Fin q)) : Set (Fin q))).ncard := by
              rw [ncard_image_of_injective _ S.x.injective, ncard_coe_finset]
        _ ≤ _ := ncard_le_ncard hXsub hfinU
    have hk_le_V : k ≤ (V₁ ∪ V₂).card := by
      have hsubV : U (σ 0) ∪ U (σ 1) ⊆ V₁ ∪ V₂ := Finset.subset_union_left
      have hcard01 : k ≤ (U (σ 0) ∪ U (σ 1)).card := by
        obtain hlt | hgt := lt_or_gt_of_ne (σ.injective.ne (show (0 : Fin 4) ≠ 1 by decide))
        · exact hUcard (σ 0) (σ 1) hlt
        · rw [Finset.union_comm]; exact hUcard (σ 1) (σ 0) hgt
      exact hcard01.trans (Finset.card_le_card hsubV)
    exact hk_le_V.trans hnc_X
  exact scenarioS2_iff.mpr ⟨S.cycleD V₁, S.cycleD V₂, hcyc_dj,
    S.cycleD_isCycle V₁, S.cycleD_isCycle V₂, hK₁, hK₂, hcard_ge⟩

end Section7

/-! ### 2. Quantitative Linkage Thresholds and Full Section 4–7 Reduction -/

section ThresholdsAndReduction

/-- Target subsystem size `q(k) = max((k + 1)^2, disjointTriplesBound k)` supporting both
matrix-type forcing and the four-disjoint-triples construction. -/
noncomputable def qTarget (k : ℕ) : ℕ :=
  max ((k + 1) ^ 2) (disjointTriplesBound k)

/-- Unfolded definition of `qTarget`. -/
lemma qTarget_def (k : ℕ) : qTarget k = max ((k + 1) ^ 2) (disjointTriplesBound k) := by rfl

/-- Target subsystem size `p_sig(k) = max((k + 1)^2, sameSigBound k (qTarget k))` before
multicolor hypergraph Ramsey signature uniformization. -/
noncomputable def pSigTarget (k : ℕ) : ℕ :=
  max ((k + 1) ^ 2) (sameSigBound k (qTarget k))

/-- Unfolded definition of `pSigTarget`. -/
lemma pSigTarget_def (k : ℕ) :
    pSigTarget k = max ((k + 1) ^ 2) (sameSigBound k (qTarget k)) := by rfl

/-- Target subsystem size `p_mat(k) = β(β(p_sig(k)))` before two-stage Balogh–Bollobás
matrix extraction. -/
noncomputable def pMatrixTarget (k : ℕ) : ℕ :=
  baloghBollobasBeta (baloghBollobasBeta (pSigTarget k))

/-- Unfolded definition of `pMatrixTarget`. -/
lemma pMatrixTarget_def (k : ℕ) :
    pMatrixTarget k = baloghBollobasBeta (baloghBollobasBeta (pSigTarget k)) := by rfl

/-- Linkage threshold `α_even(k) = R^{(k)}(R^{(k)}(k, p_mat(k)), p_mat(k))` for even `k ≥ 2`
(`\label{the-main}`, line 341). -/
noncomputable def alphaEven (k : ℕ) : ℕ :=
  ramseyDichotomyBound k (pMatrixTarget k)

/-- Unfolded definition of `alphaEven`. -/
lemma alphaEven_def (k : ℕ) : alphaEven k = ramseyDichotomyBound k (pMatrixTarget k) := by rfl

private def evenGeTwo (k : ℕ) : ℕ :=
  if Even k ∧ 2 ≤ k then k else if Even k then 2 else k + 1

private lemma le_evenGeTwo (k : ℕ) : k ≤ evenGeTwo k := by
  dsimp only [evenGeTwo]
  split_ifs with h1 h2
  · exact le_rfl
  · have : ¬(2 ≤ k) := fun hk2 ↦ h1 ⟨h2, hk2⟩
    omega
  · exact Nat.le_succ k

private lemma even_evenGeTwo (k : ℕ) : Even (evenGeTwo k) := by
  dsimp only [evenGeTwo]
  split_ifs with h1 h2
  · exact h1.1
  · exact even_two
  · exact (Nat.not_even_iff_odd.mp h2).add_one

private lemma two_le_evenGeTwo (k : ℕ) : 2 ≤ evenGeTwo k := by
  dsimp only [evenGeTwo]
  split_ifs with h1 h2
  · exact h1.2
  · exact le_rfl
  · by_cases hk0 : k = 0
    · exact absurd (hk0 ▸ Even.zero) h2
    · omega

/-- Explicit linkage threshold `α(k)` for **Theorem 1.3**, evaluated at the
least even integer `≥ max(k, 2)`. -/
noncomputable def alphaBound (k : ℕ) : ℕ :=
  if Even k ∧ 2 ≤ k then alphaEven k else if Even k then alphaEven 2 else alphaEven (k + 1)

/-- Unfolded definition of `alphaBound`. -/
lemma alphaBound_def (k : ℕ) :
    alphaBound k =
      if Even k ∧ 2 ≤ k then alphaEven k
      else if Even k then alphaEven 2 else alphaEven (k + 1) := by
  rfl

private lemma alphaBound_eq_alphaEven (k : ℕ) : alphaBound k = alphaEven (evenGeTwo k) := by
  dsimp only [alphaBound, evenGeTwo]
  split_ifs <;> rfl

/-- Combined Sections 5–7 reduction: for even `k ≥ 2`, any `pMatrixTarget k`-chord reduced system
`S₀` with no `k`-chord sum forming a circuit with `C₁` satisfies **Scenario S2**. -/
theorem scenarioS2_of_noncircuit_subsystem {α : Type*} {k : ℕ}
    (hk_even : Even k) (hk2 : 2 ≤ k) (S₀ : ReducedChordSystem α (pMatrixTarget k))
    (hnc₀ : ∀ J : Finset (Fin (pMatrixTarget k)), J.card = k →
      ¬ S₀.N.IsCircuit (symmDiff (S₀.cycleD J) S₀.C₁)) :
    ScenarioS2 S₀.N S₀.C₁ S₀.C₂ k := by
  classical
  have hsq_p : (k + 1) ^ 2 ≤ pSigTarget k := le_max_left _ _
  obtain ⟨S₁, -, e₂', -, -, hlift₁, hnc₁, -, hB₂₁⟩ :=
    exists_lowerTri_id_subsystem S₀ hk_even hk2 hsq_p le_rfl hnc₀
  have hk1 : 1 ≤ k := by omega
  have hsig_p : sameSigBound k (qTarget k) ≤ pSigTarget k := le_max_right _ _
  obtain ⟨Q, τ, H, hQcard, -, -, hQuni⟩ := lemma_same_signature S₁ hk1 hsig_p hnc₁
  let fQ : Fin (qTarget k) ↪o Fin (pSigTarget k) := Q.orderEmbOfFin hQcard
  let S₂ : ReducedChordSystem α (qTarget k) := S₁.subminor fQ.toEmbedding
  have hB₂₂ : HasSubmatrixType₂ S₂ .id (fQ.toEmbedding.trans e₂') :=
    hB₂₁.subminor_id fQ.toEmbedding
  have hkq : k ≤ qTarget k := by
    have hsq : k ≤ (k + 1) ^ 2 := by nlinarith
    exact hsq.trans (le_max_left _ _)
  have huni₂ : ∀ (I : Finset (Fin (qTarget k))) (hI : I.card = k),
      ∃ I₁ I₂ : Finset (Fin (qTarget k)),
        S₂.IsITriple I I₁ I₂ H ∧
        I.min' (Finset.card_pos.mp (by omega)) ∈ I₁ ∧
        tauVec k I I₁ hI = τ := by
    intro I hI
    let J : Finset (Fin (pSigTarget k)) := I.map fQ.toEmbedding
    have hJ : J.card = k := (Finset.card_map fQ.toEmbedding).trans hI
    have hJQ : J ⊆ Q := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
      exact Q.orderEmbOfFin_mem hQcard u
    have hJpos : J.Nonempty := Finset.card_pos.mp (by omega)
    have hIpos : I.Nonempty := Finset.card_pos.mp (by omega)
    let T := S₁.assignedTriple hJpos (hnc₁ J hJ)
    obtain ⟨hτJ, _, hTJ⟩ := hQuni J hJ hJQ
    have hminJ : J.min' hJpos ∈ T.1 := S₁.min'_mem_assignedTriple_fst hJpos (hnc₁ J hJ)
    have hTu : T.1 ∪ T.2.1 = J := (S₁.isITriple_iff.mp hTJ).2.1
    let I₁ : Finset (Fin (qTarget k)) := I.filter fun u ↦ fQ u ∈ T.1
    let I₂ : Finset (Fin (qTarget k)) := I.filter fun u ↦ fQ u ∈ T.2.1
    have hI₁_map : I₁.map fQ.toEmbedding = T.1 := by
      ext x
      simp only [I₁, Finset.mem_map, Finset.mem_filter, RelEmbedding.coe_toEmbedding]
      refine ⟨fun ⟨u, ⟨_, huT⟩, hux⟩ ↦ hux ▸ huT, fun hxT ↦ ?_⟩
      have hxJ : x ∈ J := hTu ▸ Finset.mem_union_left T.2.1 hxT
      obtain ⟨u, huI, hux⟩ := Finset.mem_map.mp hxJ
      exact ⟨u, ⟨huI, hux ▸ hxT⟩, hux⟩
    have hI₂_map : I₂.map fQ.toEmbedding = T.2.1 := by
      ext x
      simp only [I₂, Finset.mem_map, Finset.mem_filter, RelEmbedding.coe_toEmbedding]
      refine ⟨fun ⟨u, ⟨_, huT⟩, hux⟩ ↦ hux ▸ huT, fun hxT ↦ ?_⟩
      have hxJ : x ∈ J := hTu ▸ Finset.mem_union_right T.1 hxT
      obtain ⟨u, huI, hux⟩ := Finset.mem_map.mp hxJ
      exact ⟨u, ⟨huI, hux ▸ hxT⟩, hux⟩
    have hTI : S₂.IsITriple I I₁ I₂ H := by
      rw [S₁.subminor_isITriple_iff fQ.toEmbedding, hI₁_map, hI₂_map]
      exact hTJ
    have hmin_eq : fQ (I.min' hIpos) = J.min' hJpos := by
      apply le_antisymm
      · refine Finset.le_min' J hJpos _ fun x hxJ ↦ ?_
        obtain ⟨u, huI, rfl⟩ := Finset.mem_map.mp hxJ
        exact fQ.monotone (Finset.min'_le I u huI)
      · exact Finset.min'_le J _
          (Finset.mem_map.mpr ⟨I.min' hIpos, Finset.min'_mem I hIpos, rfl⟩)
    have hminI : I.min' hIpos ∈ I₁ :=
      Finset.mem_filter.mpr ⟨Finset.min'_mem I hIpos, hmin_eq ▸ hminJ⟩
    have hτI : tauVec k I I₁ hI = τ := by
      calc tauVec k I I₁ hI
          = tauVec k (I.map fQ.toEmbedding) (I₁.map fQ.toEmbedding) (by simpa using hI) :=
            (tauVec_map_orderEmbedding fQ hI).symm
        _ = tauVec k J T.1 hJ := by simp only [J, hI₁_map]
        _ = τ := hτJ
    exact ⟨I₁, I₂, hTI, hminI, hτI⟩
  obtain ⟨I₀, -, hI₀⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (qTarget k)))) (by simpa using hkq)
  obtain ⟨I₀₁, I₀₂, hT₀, -, -⟩ := huni₂ I₀ hI₀
  obtain ⟨-, -, -, -, hHcyc₂, hHsub₂, -⟩ := S₂.isITriple_iff.mp hT₀
  have hubs : UniformBlockSignature S₂ k (varsigma τ) H :=
    uniformBlockSignature_of_uniform_tau S₂ hk1 hkq hHcyc₂ hHsub₂ huni₂
  have hS2₂ : ScenarioS2 S₂.N S₂.C₁ S₂.C₂ k :=
    section7_scenarioS2_of_lowerTri_id_and_disjoint_triples S₂ hB₂₂ hk_even (le_max_right _ _) hubs
  exact hlift₁ k (S₁.subminor_scenarioS2 fQ.toEmbedding hS2₂)

end ThresholdsAndReduction

/-! ### 3. Main Theorem 1.3 and Binary Conjecture 1.2 -/

section MainTheorem

/-- **Theorem 1.3** (`\label{the-main}`, explicit threshold `alphaBound`): for every finite binary
matroid `M`, every `k : ℕ`, and any pair of `alphaBound k`-linked skew circuits `C₁, C₂` of `M`,
`C₁.ncard + C₂.ncard + k ≤ 2 * M.circumference`. -/
theorem theorem_main_alphaBound {α : Type*} {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) {C₁ C₂ : Set α}
    (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂)
    (hskew : M.IsSkew C₁ C₂) {k : ℕ} (hlink : M.IsLinked (alphaBound k) C₁ C₂) :
    C₁.ncard + C₂.ncard + k ≤ 2 * M.circumference := by
  let k' := evenGeTwo k
  have hk_le : k ≤ k' := le_evenGeTwo k
  have hk_even : Even k' := even_evenGeTwo k
  have hk2 : 2 ≤ k' := two_le_evenGeTwo k
  have hlink_le : ramseyDichotomyBound k' (pMatrixTarget k') ≤ M.linkage C₁ C₂ := by
    have h := hlink.2.2.2
    rwa [alphaBound_eq_alphaEven k, alphaEven_def] at h
  obtain ⟨S, hSM, hSC₁, hSC₂⟩ :=
    exists_reducedChordSystem hbin hC₁ hC₂ hlink.2.2.1 hskew
  rcases exists_scenarioS1_or_noncircuit_subsystem S k' (pMatrixTarget k') hlink_le with
    hS1 | ⟨S₀, -, -, -, -, hlift, hnc₀⟩
  · have hbound := S.circumference_bound_of_scenarioS1 hSM
      (ScenarioS1.mono (by omega : k ≤ 2 * k') hS1)
    rwa [hSC₁, hSC₂] at hbound
  · have hS2₀ : ScenarioS2 S₀.N S₀.C₁ S₀.C₂ k' :=
      scenarioS2_of_noncircuit_subsystem hk_even hk2 S₀ hnc₀
    have hbound := S.circumference_bound_of_scenarioS2 hSM
      (ScenarioS2.mono hk_le (hlift k' hS2₀))
    rwa [hSC₁, hSC₂] at hbound

/-- **Theorem 1.3** (`\label{the-main}`, existential form): for every nonnegative integer `k`,
there exists `α : ℕ` (namely `alphaBound k`) depending only on `k` such that for any finite
binary matroid `M` on `V : Type u` and any `α`-linked skew circuits `C₁, C₂` of `M`,
`C₁.ncard + C₂.ncard + k ≤ 2 * M.circumference`. -/
theorem theorem_main.{u} (k : ℕ) :
    ∃ α : ℕ, ∀ (V : Type u) [Finite V] (M : Matroid V) {C₁ C₂ : Set V},
      M.IsBinary → M.IsCircuit C₁ → M.IsCircuit C₂ → M.IsSkew C₁ C₂ → M.IsLinked α C₁ C₂ →
        C₁.ncard + C₂.ncard + k ≤ 2 * M.circumference :=
  ⟨alphaBound k, fun _ _ _ _ _ hbin hC₁ hC₂ hskew hlink ↦
    theorem_main_alphaBound hbin hC₁ hC₂ hskew hlink⟩

/-- **Theorem 1.3** (`\label{the-main}`, integer-subtraction form `|C₁| + |C₂| ≤ 2 c(M) - k`). -/
theorem theorem_main_int_sub.{u} (k : ℕ) :
    ∃ α : ℕ, ∀ (V : Type u) [Finite V] (M : Matroid V) {C₁ C₂ : Set V},
      M.IsBinary → M.IsCircuit C₁ → M.IsCircuit C₂ → M.IsSkew C₁ C₂ → M.IsLinked α C₁ C₂ →
        (C₁.ncard + C₂.ncard : ℤ) ≤ 2 * (M.circumference : ℤ) - (k : ℤ) := by
  obtain ⟨α, hα⟩ := theorem_main.{u} k
  exact ⟨α, fun V _ M C₁ C₂ hbin hC₁ hC₂ hskew hlink ↦ by
    have h := hα V M hbin hC₁ hC₂ hskew hlink
    omega⟩

/-- Verification of **Conjecture 1.2** (`\label{con1}`,
`Matroid.SkewCircuitCircumferenceConjecture`) for all finite binary matroids (`L334`). -/
theorem binary_skewCircuitCircumferenceConjecture.{u} :
    ∀ k : ℕ, ∃ α : ℕ, ∀ (V : Type u) [Finite V] (M : Matroid V) {C₁ C₂ : Set V},
      M.IsBinary → M.IsCircuit C₁ → M.IsCircuit C₂ → M.IsSkew C₁ C₂ → M.IsLinked α C₁ C₂ →
        C₁.ncard + C₂.ncard + k ≤ 2 * M.circumference :=
  fun k ↦ theorem_main.{u} k

end MainTheorem

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private def witnessVecLeft (n : ℕ) (i : Fin (n + 1)) : Fin n → ZMod 2 :=
  if h : i.1 < n then Pi.single ⟨i.1, h⟩ 1 else fun _ ↦ 1

private lemma witnessVecLeft_castSucc (n : ℕ) (j : Fin n) :
    witnessVecLeft n (Fin.castSucc j) = Pi.single j 1 := by
  simp [witnessVecLeft]

private lemma witnessVecLeft_last (n : ℕ) :
    witnessVecLeft n (Fin.last n) = fun _ ↦ 1 := by
  simp [witnessVecLeft]

private lemma sum_witnessVecLeft (n : ℕ) :
    ∑ i : Fin (n + 1), witnessVecLeft n i = 0 := by
  rw [Fin.sum_univ_castSucc, witnessVecLeft_last]
  ext k
  simp only [Finset.sum_apply, witnessVecLeft_castSucc, Pi.add_apply, Pi.zero_apply]
  rw [Finset.sum_eq_single k (fun b _ hbk ↦ Pi.single_eq_of_ne hbk.symm 1)
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  simp only [Pi.single_eq_same]
  exact (by decide : (1 : ZMod 2) + 1 = 0)

private lemma linearIndepOn_witnessVecLeft_of_notMem (n : ℕ) {I : Set (Fin (n + 1))}
    {i₀ : Fin (n + 1)} (hi₀ : i₀ ∉ I) :
    LinearIndepOn (ZMod 2) (witnessVecLeft n) I := by
  rw [LinearIndepOn, linearIndependent_iff']
  intro s g hsum x hx
  by_cases hi₀_last : i₀ = Fin.last n
  · have hx_ne : x.1 ≠ Fin.last n := fun h ↦ hi₀ (hi₀_last ▸ h ▸ x.2)
    have hxlt : x.1.1 < n := by
      have := x.1.isLt
      have : x.1.1 ≠ n := fun h ↦ hx_ne (Fin.ext h)
      omega
    let k : Fin n := ⟨x.1.1, hxlt⟩
    have hk := congr_fun hsum k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    rw [Finset.sum_eq_single x] at hk
    · have hxk : witnessVecLeft n x.1 k = 1 := by
        simp [witnessVecLeft, hxlt, k]
      simpa [hxk] using hk
    · intro y _ hyx
      have hy_ne : y.1 ≠ Fin.last n := fun h ↦ hi₀ (hi₀_last ▸ h ▸ y.2)
      have hylt : y.1.1 < n := by
        have := y.1.isLt
        have : y.1.1 ≠ n := fun h ↦ hy_ne (Fin.ext h)
        omega
      have hne_k : (⟨y.1.1, hylt⟩ : Fin n) ≠ k := fun h ↦ by
        have hv : y.1.1 = x.1.1 := Fin.mk.inj h
        exact hyx (Subtype.ext (Fin.ext hv))
      simp [witnessVecLeft, hylt, Pi.single_eq_of_ne hne_k.symm]
    · intro hxs
      exact (hxs hx).elim
  · have hi₀lt : i₀.1 < n := by
      have := i₀.isLt
      have : i₀.1 ≠ n := fun h ↦ hi₀_last (Fin.ext h)
      omega
    let k₀ : Fin n := ⟨i₀.1, hi₀lt⟩
    have hg_last : ∀ z ∈ s, z.1 = Fin.last n → g z = 0 := by
      intro z hz hz_last
      have hk₀ := congr_fun hsum k₀
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk₀
      rw [Finset.sum_eq_single z] at hk₀
      · simpa [hz_last, witnessVecLeft_last] using hk₀
      · intro y _ hyz
        have hy_ne : y.1 ≠ Fin.last n := fun h ↦ hyz (Subtype.ext (h.trans hz_last.symm))
        have hylt : y.1.1 < n := by
          have := y.1.isLt
          have : y.1.1 ≠ n := fun h ↦ hy_ne (Fin.ext h)
          omega
        have hne_k₀ : (⟨y.1.1, hylt⟩ : Fin n) ≠ k₀ := fun h ↦ by
          have hv : i₀.1 = y.1.1 := (Fin.mk.inj h).symm
          exact hi₀ (Fin.ext hv ▸ y.2)
        simp [witnessVecLeft, hylt, Pi.single_eq_of_ne hne_k₀.symm]
      · intro hzs
        exact (hzs hz).elim
    by_cases hx_last : x.1 = Fin.last n
    · exact hg_last x hx hx_last
    · have hxlt : x.1.1 < n := by
        have := x.1.isLt
        have : x.1.1 ≠ n := fun h ↦ hx_last (Fin.ext h)
        omega
      let k : Fin n := ⟨x.1.1, hxlt⟩
      have hk := congr_fun hsum k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      rw [Finset.sum_eq_single x] at hk
      · have hxk : witnessVecLeft n x.1 k = 1 := by
          simp [witnessVecLeft, hxlt, k]
        simpa [hxk] using hk
      · intro y hys hyx
        by_cases hy_last : y.1 = Fin.last n
        · simp [hg_last y hys hy_last]
        · have hylt : y.1.1 < n := by
            have := y.1.isLt
            have : y.1.1 ≠ n := fun h ↦ hy_last (Fin.ext h)
            omega
          have hne_k : (⟨y.1.1, hylt⟩ : Fin n) ≠ k := fun h ↦ by
            have hv : y.1.1 = x.1.1 := Fin.mk.inj h
            exact hyx (Subtype.ext (Fin.ext hv))
          simp [witnessVecLeft, hylt, Pi.single_eq_of_ne hne_k.symm]
      · intro hxs
        exact (hxs hx).elim

private def witnessVec (n : ℕ) :
    Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n → (Fin n → ZMod 2) × (Fin n → ZMod 2)
  | Sum.inl i => (witnessVecLeft n i, 0)
  | Sum.inr (Sum.inl i) => (0, witnessVecLeft n i)
  | Sum.inr (Sum.inr j) => (Pi.single j 1, Pi.single j 1)

private abbrev WitnessV (n : ℕ) := Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n
private abbrev WitnessW (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

private def coordSubspace (n : ℕ) (S : Finset (Fin n)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun j : S ↦ (Pi.single j.1 1 : Fin n → ZMod 2))

private lemma mem_span_of_mem_coordSubspace {n : ℕ} {S : Finset (Fin n)}
    {f : Fin n → ZMod 2} (hf : f ∈ coordSubspace n S)
    {g : (Fin n → ZMod 2) →ₗ[ZMod 2] WitnessW n} {T : Set (WitnessW n)}
    (hgen : ∀ j ∈ S, g (Pi.single j 1) ∈ Submodule.span (ZMod 2) T) :
    g f ∈ Submodule.span (ZMod 2) T := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hgen j.1 j.2
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

private lemma finrank_coordSubspace (n : ℕ) (S : Finset (Fin n)) :
    Module.finrank (ZMod 2) ↥(coordSubspace n S) = S.card := by
  have hli : LinearIndependent (ZMod 2) (fun j : S ↦ (Pi.single j.1 1 : Fin n → ZMod 2)) := by
    rw [linearIndependent_iff']
    intro s g hsum j hj
    have hj_ev := congr_fun hsum j.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj_ev
    rw [Finset.sum_eq_single j] at hj_ev
    · simpa using hj_ev
    · intro y _ hyj
      have hne : y.1 ≠ j.1 := fun h ↦ hyj (Subtype.ext h)
      simp [Pi.single_eq_of_ne hne.symm]
    · intro hjs
      exact (hjs hj).elim
  let b : Module.Basis S (ZMod 2) ↥(coordSubspace n S) := Module.Basis.span hli
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe]

private lemma coordSubspace_univ (n : ℕ) :
    coordSubspace n Finset.univ = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [pi_eq_sum_univ' f]
  refine sum_mem fun j _ ↦ Submodule.smul_mem _ (f j) (Submodule.subset_span ?_)
  exact ⟨⟨j, Finset.mem_univ j⟩, rfl⟩

private def prodCoordSubspace (n : ℕ) (S₁ S₂ : Finset (Fin n)) :
    Submodule (ZMod 2) (WitnessW n) :=
  Submodule.map (LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)) (coordSubspace n S₁) ⊔
    Submodule.map (LinearMap.inr (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)) (coordSubspace n S₂)

private lemma mem_prodCoordSubspace_iff (n : ℕ) (S₁ S₂ : Finset (Fin n)) (w : WitnessW n) :
    w ∈ prodCoordSubspace n S₁ S₂ ↔ w.1 ∈ coordSubspace n S₁ ∧ w.2 ∈ coordSubspace n S₂ := by
  simp only [prodCoordSubspace, Submodule.mem_sup, Submodule.mem_map, LinearMap.inl_apply,
    LinearMap.inr_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    simpa using ⟨hx, hy⟩
  · rintro ⟨hw₁, hw₂⟩
    exact ⟨(w.1, 0), ⟨w.1, hw₁, rfl⟩, (0, w.2), ⟨w.2, hw₂, rfl⟩, Prod.ext (add_zero _) (zero_add _)⟩

private lemma prodCoordSubspace_sup (n : ℕ) (S₁ S₂ : Finset (Fin n)) :
    prodCoordSubspace n S₁ ∅ ⊔ prodCoordSubspace n ∅ S₂ = prodCoordSubspace n S₁ S₂ := by
  have hemp : coordSubspace n ∅ = ⊥ := by simp [coordSubspace]
  ext ⟨w1, w2⟩
  rw [Submodule.mem_sup]
  simp only [mem_prodCoordSubspace_iff, hemp, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨u1, u2⟩, ⟨hu1, rfl⟩, ⟨v1, v2⟩, ⟨rfl, hv2⟩, heq⟩
    simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨hu1, hv2⟩
  · rintro ⟨hw1, hw2⟩
    exact ⟨(w1, 0), ⟨hw1, rfl⟩, (0, w2), ⟨rfl, hw2⟩, Prod.ext (add_zero _) (zero_add _)⟩

private lemma finrank_prodCoordSubspace (n : ℕ) (S₁ S₂ : Finset (Fin n)) :
    Module.finrank (ZMod 2) ↥(prodCoordSubspace n S₁ S₂) = S₁.card + S₂.card := by
  let L₁ := Submodule.map (LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2))
    (coordSubspace n S₁)
  let L₂ := Submodule.map (LinearMap.inr (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2))
    (coordSubspace n S₂)
  have hdisj : Disjoint L₁ L₂ := by
    rw [Submodule.disjoint_def]
    rintro w ⟨x, -, rfl⟩ ⟨y, -, heq⟩
    have hx0 : x = 0 := congrArg Prod.fst heq.symm
    subst hx0
    simp
  have h1 : Module.finrank (ZMod 2) ↥L₁ = S₁.card := by
    rw [← (Submodule.equivMapOfInjective (LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2))
      LinearMap.inl_injective (coordSubspace n S₁)).finrank_eq, finrank_coordSubspace]
  have h2 : Module.finrank (ZMod 2) ↥L₂ = S₂.card := by
    rw [← (Submodule.equivMapOfInjective (LinearMap.inr (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2))
      LinearMap.inr_injective (coordSubspace n S₂)).finrank_eq, finrank_coordSubspace]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  rw [hdisj.eq_bot, finrank_bot, add_zero, h1, h2] at hsup
  exact hsup

private lemma witnessVecLeft_mem_coordSubspace_univ (n : ℕ) (i : Fin (n + 1)) :
    witnessVecLeft n i ∈ coordSubspace n Finset.univ := by
  rw [coordSubspace_univ]
  trivial

private lemma span_witnessVec_C₁ (n : ℕ) :
    Submodule.span (ZMod 2) (witnessVec n '' (Set.range Sum.inl : Set (WitnessV n))) =
      prodCoordSubspace n Finset.univ ∅ := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, mem_prodCoordSubspace_iff]
    exact ⟨witnessVecLeft_mem_coordSubspace_univ n i, Submodule.zero_mem _⟩
  · rintro ⟨w1, w2⟩ hw
    rw [mem_prodCoordSubspace_iff] at hw
    obtain ⟨hw1, hw2⟩ := hw
    have hemp : coordSubspace n ∅ = ⊥ := by simp [coordSubspace]
    rw [hemp, Submodule.mem_bot] at hw2
    subst hw2
    exact mem_span_of_mem_coordSubspace hw1
      (g := LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)) fun j _ ↦ by
        refine Submodule.subset_span ⟨Sum.inl (Fin.castSucc j), ⟨_, rfl⟩, ?_⟩
        simp [witnessVec, witnessVecLeft_castSucc]

private lemma span_witnessVec_C₂ (n : ℕ) :
    Submodule.span (ZMod 2)
        (witnessVec n '' (Set.range (Sum.inr ∘ Sum.inl) : Set (WitnessV n))) =
      prodCoordSubspace n ∅ Finset.univ := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, mem_prodCoordSubspace_iff]
    exact ⟨Submodule.zero_mem _, witnessVecLeft_mem_coordSubspace_univ n i⟩
  · rintro ⟨w1, w2⟩ hw
    rw [mem_prodCoordSubspace_iff] at hw
    obtain ⟨hw1, hw2⟩ := hw
    have hemp : coordSubspace n ∅ = ⊥ := by simp [coordSubspace]
    rw [hemp, Submodule.mem_bot] at hw1
    subst hw1
    exact mem_span_of_mem_coordSubspace hw2
      (g := LinearMap.inr (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)) fun j _ ↦ by
        refine Submodule.subset_span ⟨Sum.inr (Sum.inl (Fin.castSucc j)), ⟨_, rfl⟩, ?_⟩
        simp [witnessVec, witnessVecLeft_castSucc]

/-- Intended-domain non-vacuity witness for **Theorem 1.3**: for every
`α : ℕ`, there exists a finite binary matroid `M` on `Fin (α + 2) ⊕ Fin (α + 2) ⊕ Fin (α + 1)`
with disjoint skew circuits `C₁, C₂` that are `α`-linked in `M`. -/
theorem exists_intended_binary_matroid_witness (α : ℕ) :
    ∃ (V : Type) (_ : Finite V) (M : Matroid V) (C₁ C₂ : Set V),
      M.IsBinary ∧ M.IsCircuit C₁ ∧ M.IsCircuit C₂ ∧ M.IsSkew C₁ C₂ ∧ M.IsLinked α C₁ C₂ := by
  classical
  let n := α + 1
  let M : Matroid (WitnessV n) := vectorMatroid (ZMod 2) (witnessVec n) Set.univ
  let C₁ : Set (WitnessV n) := Set.range Sum.inl
  let C₂ : Set (WitnessV n) := Set.range (Sum.inr ∘ Sum.inl)
  refine ⟨WitnessV n, inferInstance, M, C₁, C₂,
    vectorMatroid_isRepresentableOver (ZMod 2) (witnessVec n) Set.univ, ?_, ?_, ?_, ?_⟩
  · -- `M.IsCircuit C₁`
    rw [Matroid.isCircuit_iff]
    refine ⟨M.dep_iff.mpr ⟨fun hind ↦ ?_, Set.subset_univ C₁⟩, fun D hD hDC ↦ ?_⟩
    · have hli : LinearIndepOn (ZMod 2) (witnessVec n) C₁ := hind.2
      let e : Fin (n + 1) ≃ C₁ := Equiv.ofBijective
        (fun i : Fin (n + 1) ↦ (⟨Sum.inl i, ⟨i, rfl⟩⟩ : C₁))
        ⟨fun _ _ h ↦ Sum.inl.inj (Subtype.mk.inj h), fun ⟨_, i, rfl⟩ ↦ ⟨i, rfl⟩⟩
      have hli' : LinearIndependent (ZMod 2) (fun i : Fin (n + 1) ↦ witnessVec n (Sum.inl i)) :=
        hli.comp e e.injective
      have hsum0 : ∑ i : Fin (n + 1), (1 : ZMod 2) • witnessVec n (Sum.inl i) = 0 := by
        simp only [one_smul, witnessVec]
        apply Prod.ext
        · rw [Prod.fst_sum, sum_witnessVecLeft]
          rfl
        · rw [Prod.snd_sum, Finset.sum_const_zero]
          rfl
      exact one_ne_zero (linearIndependent_iff'.mp hli' Finset.univ (fun _ ↦ 1) hsum0
        0 (Finset.mem_univ 0))
    · by_contra hne
      obtain ⟨x₀, hx₀C, hx₀D⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hDC hne)
      obtain ⟨i₀, rfl⟩ := hx₀C
      let I₀ : Set (Fin (n + 1)) := Sum.inl ⁻¹' D
      have hi₀ : i₀ ∉ I₀ := hx₀D
      have hli₀ := linearIndepOn_witnessVecLeft_of_notMem n hi₀
      have hli_inl :=
        (LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)).linearIndependent_iff
          (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective) |>.mpr hli₀
      let f : D → I₀ := fun x ↦ ⟨(hDC x.2).choose, by
        have hch : Sum.inl (hDC x.2).choose = x.1 := (hDC x.2).choose_spec
        change Sum.inl _ ∈ D
        exact hch.symm ▸ x.2⟩
      have hf_inj : Function.Injective f := fun x y hxy ↦ by
        apply Subtype.ext
        rw [← (hDC x.2).choose_spec, ← (hDC y.2).choose_spec]
        exact congrArg (Sum.inl ∘ Subtype.val) hxy
      have hcomp : (fun x : D ↦ witnessVec n x.1) =
          (fun i : I₀ ↦ LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)
            (witnessVecLeft n i.1)) ∘ f := by
        funext x
        exact congrArg (witnessVec n) (hDC x.2).choose_spec.symm
      exact hD.not_indep ⟨Set.subset_univ D,
        by rw [LinearIndepOn, hcomp]; exact hli_inl.comp f hf_inj⟩
  · -- `M.IsCircuit C₂`
    rw [Matroid.isCircuit_iff]
    refine ⟨M.dep_iff.mpr ⟨fun hind ↦ ?_, Set.subset_univ C₂⟩, fun D hD hDC ↦ ?_⟩
    · have hli : LinearIndepOn (ZMod 2) (witnessVec n) C₂ := hind.2
      let e : Fin (n + 1) ≃ C₂ := Equiv.ofBijective
        (fun i : Fin (n + 1) ↦ (⟨Sum.inr (Sum.inl i), ⟨i, rfl⟩⟩ : C₂))
        ⟨fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Subtype.mk.inj h)), fun ⟨_, i, rfl⟩ ↦ ⟨i, rfl⟩⟩
      have hli' : LinearIndependent (ZMod 2)
          (fun i : Fin (n + 1) ↦ witnessVec n (Sum.inr (Sum.inl i))) :=
        hli.comp e e.injective
      have hsum0 : ∑ i : Fin (n + 1), (1 : ZMod 2) • witnessVec n (Sum.inr (Sum.inl i)) = 0 := by
        simp only [one_smul, witnessVec]
        apply Prod.ext
        · rw [Prod.fst_sum, Finset.sum_const_zero]
          rfl
        · rw [Prod.snd_sum, sum_witnessVecLeft]
          rfl
      exact one_ne_zero (linearIndependent_iff'.mp hli' Finset.univ (fun _ ↦ 1) hsum0
        0 (Finset.mem_univ 0))
    · by_contra hne
      obtain ⟨x₀, hx₀C, hx₀D⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hDC hne)
      obtain ⟨i₀, rfl⟩ := hx₀C
      let I₀ : Set (Fin (n + 1)) := (Sum.inr ∘ Sum.inl) ⁻¹' D
      have hi₀ : i₀ ∉ I₀ := hx₀D
      have hli₀ := linearIndepOn_witnessVecLeft_of_notMem n hi₀
      have hli_inr :=
        (LinearMap.inr (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)).linearIndependent_iff
          (LinearMap.ker_eq_bot.mpr LinearMap.inr_injective) |>.mpr hli₀
      let f : D → I₀ := fun x ↦ ⟨(hDC x.2).choose, by
        have hch : Sum.inr (Sum.inl (hDC x.2).choose) = x.1 := (hDC x.2).choose_spec
        change Sum.inr (Sum.inl _) ∈ D
        exact hch.symm ▸ x.2⟩
      have hf_inj : Function.Injective f := fun x y hxy ↦ by
        apply Subtype.ext
        rw [← (hDC x.2).choose_spec, ← (hDC y.2).choose_spec]
        exact congrArg (Sum.inr ∘ Sum.inl ∘ Subtype.val) hxy
      have hcomp : (fun x : D ↦ witnessVec n x.1) =
          (fun i : I₀ ↦ LinearMap.inr (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)
            (witnessVecLeft n i.1)) ∘ f := by
        funext x
        exact congrArg (witnessVec n) (hDC x.2).choose_spec.symm
      exact hD.not_indep ⟨Set.subset_univ D,
        by rw [LinearIndepOn, hcomp]; exact hli_inr.comp f hf_inj⟩
  · -- `M.IsSkew C₁ C₂`
    have hspan₁₂ : Submodule.span (ZMod 2) (witnessVec n '' (C₁ ∪ C₂)) =
        prodCoordSubspace n Finset.univ Finset.univ := by
      rw [Set.image_union, Submodule.span_union, span_witnessVec_C₁ n, span_witnessVec_C₂ n,
        prodCoordSubspace_sup]
    have hrk₁ : M.rk C₁ = n := by
      have h := vectorMatroid_rk_eq_finrank (ZMod 2) (witnessVec n) Set.univ C₁
      rw [Set.inter_univ, span_witnessVec_C₁ n, finrank_prodCoordSubspace] at h
      simpa using h
    have hrk₂ : M.rk C₂ = n := by
      have h := vectorMatroid_rk_eq_finrank (ZMod 2) (witnessVec n) Set.univ C₂
      rw [Set.inter_univ, span_witnessVec_C₂ n, finrank_prodCoordSubspace] at h
      simpa using h
    have hrk₁₂ : M.rk (C₁ ∪ C₂) = n + n := by
      have h := vectorMatroid_rk_eq_finrank (ZMod 2) (witnessVec n) Set.univ (C₁ ∪ C₂)
      rw [Set.inter_univ, hspan₁₂, finrank_prodCoordSubspace] at h
      simpa using h
    rw [isSkew_iff_rk, hrk₁, hrk₂, hrk₁₂]
  · -- `M.IsLinked α C₁ C₂`
    have hdj : Disjoint C₁ C₂ := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, h⟩
      exact Sum.inl_ne_inr h.symm
    refine isLinked_iff.mpr ⟨Set.subset_univ C₁, Set.subset_univ C₂, hdj, ?_⟩
    rw [le_linkage_iff (Set.subset_univ C₁) hdj]
    intro A hC₁A hAC₂
    have hspan_univ : Submodule.span (ZMod 2) (witnessVec n '' Set.univ) =
        prodCoordSubspace n Finset.univ Finset.univ := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, -, rfl⟩
        rw [SetLike.mem_coe, mem_prodCoordSubspace_iff]
        rcases x with i | i | j
        · exact ⟨witnessVecLeft_mem_coordSubspace_univ n i, Submodule.zero_mem _⟩
        · exact ⟨Submodule.zero_mem _, witnessVecLeft_mem_coordSubspace_univ n i⟩
        · simp only [witnessVec]
          rw [← witnessVecLeft_castSucc]
          exact ⟨witnessVecLeft_mem_coordSubspace_univ n (Fin.castSucc j),
            witnessVecLeft_mem_coordSubspace_univ n (Fin.castSucc j)⟩
      · have h12 : Submodule.span (ZMod 2) (witnessVec n '' (C₁ ∪ C₂)) =
            prodCoordSubspace n Finset.univ Finset.univ := by
          rw [Set.image_union, Submodule.span_union, span_witnessVec_C₁ n, span_witnessVec_C₂ n,
            prodCoordSubspace_sup]
        rw [← h12]
        exact Submodule.span_mono (Set.image_mono (Set.subset_univ _))
    let S_A : Finset (Fin n) := Finset.univ.filter fun j ↦ Sum.inr (Sum.inr j) ∈ A
    have hspanA : Submodule.span (ZMod 2) (witnessVec n '' A) =
        prodCoordSubspace n Finset.univ S_A := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hxA, rfl⟩
        rw [SetLike.mem_coe, mem_prodCoordSubspace_iff]
        rcases x with i | i | j
        · exact ⟨witnessVecLeft_mem_coordSubspace_univ n i, Submodule.zero_mem _⟩
        · exact False.elim ((hAC₂ hxA).2 ⟨i, rfl⟩)
        · have hjS : j ∈ S_A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxA⟩
          refine ⟨?_, Submodule.subset_span ⟨⟨j, hjS⟩, rfl⟩⟩
          change (Pi.single j 1 : Fin n → ZMod 2) ∈ coordSubspace n Finset.univ
          rw [← witnessVecLeft_castSucc]
          exact witnessVecLeft_mem_coordSubspace_univ n (Fin.castSucc j)
      · rintro ⟨w1, w2⟩ hw
        rw [mem_prodCoordSubspace_iff] at hw
        obtain ⟨hw1, hw2⟩ := hw
        have h1 : (w1, (0 : Fin n → ZMod 2)) ∈ Submodule.span (ZMod 2) (witnessVec n '' A) :=
          mem_span_of_mem_coordSubspace hw1
            (g := LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)) fun j _ ↦ by
              refine Submodule.subset_span ⟨Sum.inl (Fin.castSucc j), hC₁A ⟨_, rfl⟩, ?_⟩
              simp [witnessVec, witnessVecLeft_castSucc]
        have h2 : ((0 : Fin n → ZMod 2), w2) ∈ Submodule.span (ZMod 2) (witnessVec n '' A) :=
          mem_span_of_mem_coordSubspace hw2
            (g := LinearMap.inr (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)) fun j hj ↦ by
              have hjA : Sum.inr (Sum.inr j) ∈ A := (Finset.mem_filter.mp hj).2
              have he1 : witnessVec n (Sum.inr (Sum.inr j)) ∈
                  Submodule.span (ZMod 2) (witnessVec n '' A) :=
                Submodule.subset_span ⟨Sum.inr (Sum.inr j), hjA, rfl⟩
              have he2 : witnessVec n (Sum.inl (Fin.castSucc j)) ∈
                  Submodule.span (ZMod 2) (witnessVec n '' A) :=
                Submodule.subset_span ⟨Sum.inl (Fin.castSucc j), hC₁A ⟨_, rfl⟩, rfl⟩
              have hsub_eq : witnessVec n (Sum.inr (Sum.inr j)) -
                  witnessVec n (Sum.inl (Fin.castSucc j)) = (0, Pi.single j 1) := by
                simp [witnessVec, witnessVecLeft_castSucc]
              rw [LinearMap.inr_apply, ← hsub_eq]
              exact Submodule.sub_mem _ he1 he2
        have hsum_w : (w1, (0 : Fin n → ZMod 2)) + ((0 : Fin n → ZMod 2), w2) = (w1, w2) :=
          Prod.ext (add_zero _) (zero_add _)
        rw [← hsum_w]
        exact Submodule.add_mem _ h1 h2
    have hspanB : Submodule.span (ZMod 2) (witnessVec n '' (M.E \ A)) =
        prodCoordSubspace n (Finset.univ \ S_A) Finset.univ := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hxB, rfl⟩
        rw [SetLike.mem_coe, mem_prodCoordSubspace_iff]
        rcases x with i | i | j
        · exact False.elim (hxB.2 (hC₁A ⟨i, rfl⟩))
        · exact ⟨Submodule.zero_mem _, witnessVecLeft_mem_coordSubspace_univ n i⟩
        · have hjS : j ∈ Finset.univ \ S_A :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun h ↦ hxB.2 (Finset.mem_filter.mp h).2⟩
          refine ⟨Submodule.subset_span ⟨⟨j, hjS⟩, rfl⟩, ?_⟩
          change (Pi.single j 1 : Fin n → ZMod 2) ∈ coordSubspace n Finset.univ
          rw [← witnessVecLeft_castSucc]
          exact witnessVecLeft_mem_coordSubspace_univ n (Fin.castSucc j)
      · rintro ⟨w1, w2⟩ hw
        rw [mem_prodCoordSubspace_iff] at hw
        obtain ⟨hw1, hw2⟩ := hw
        have hC₂B : C₂ ⊆ M.E \ A := by
          rintro _ ⟨i, rfl⟩
          exact ⟨Set.mem_univ _, fun hA ↦ (hAC₂ hA).2 ⟨i, rfl⟩⟩
        have h1 : (w1, (0 : Fin n → ZMod 2)) ∈
            Submodule.span (ZMod 2) (witnessVec n '' (M.E \ A)) :=
          mem_span_of_mem_coordSubspace hw1
            (g := LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)) fun j hj ↦ by
              have hjnotA : Sum.inr (Sum.inr j) ∉ A := fun hA ↦
                (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hA⟩)
              have hjB : Sum.inr (Sum.inr j) ∈ M.E \ A := ⟨Set.mem_univ _, hjnotA⟩
              have he1 : witnessVec n (Sum.inr (Sum.inr j)) ∈
                  Submodule.span (ZMod 2) (witnessVec n '' (M.E \ A)) :=
                Submodule.subset_span ⟨Sum.inr (Sum.inr j), hjB, rfl⟩
              have he2 : witnessVec n (Sum.inr (Sum.inl (Fin.castSucc j))) ∈
                  Submodule.span (ZMod 2) (witnessVec n '' (M.E \ A)) :=
                Submodule.subset_span ⟨Sum.inr (Sum.inl (Fin.castSucc j)), hC₂B ⟨_, rfl⟩, rfl⟩
              have hsub_eq : witnessVec n (Sum.inr (Sum.inr j)) -
                  witnessVec n (Sum.inr (Sum.inl (Fin.castSucc j))) = (Pi.single j 1, 0) := by
                simp [witnessVec, witnessVecLeft_castSucc]
              rw [LinearMap.inl_apply, ← hsub_eq]
              exact Submodule.sub_mem _ he1 he2
        have h2 : ((0 : Fin n → ZMod 2), w2) ∈
            Submodule.span (ZMod 2) (witnessVec n '' (M.E \ A)) :=
          mem_span_of_mem_coordSubspace hw2
            (g := LinearMap.inr (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)) fun j _ ↦ by
              refine Submodule.subset_span ⟨Sum.inr (Sum.inl (Fin.castSucc j)), hC₂B ⟨_, rfl⟩, ?_⟩
              simp [witnessVec, witnessVecLeft_castSucc]
        have hsum_w : (w1, (0 : Fin n → ZMod 2)) + ((0 : Fin n → ZMod 2), w2) = (w1, w2) :=
          Prod.ext (add_zero _) (zero_add _)
        rw [← hsum_w]
        exact Submodule.add_mem _ h1 h2
    have hrk_univ : M.rank = n + n := by
      have h := vectorMatroid_rank_eq_finrank (ZMod 2) (witnessVec n) Set.univ
      rw [hspan_univ, finrank_prodCoordSubspace] at h
      simpa using h
    have hrk_A : M.rk A = n + S_A.card := by
      have h := vectorMatroid_rk_eq_finrank (ZMod 2) (witnessVec n) Set.univ A
      rw [Set.inter_univ, hspanA, finrank_prodCoordSubspace] at h
      simpa using h
    have hrk_B : M.rk (M.E \ A) = (Finset.univ \ S_A).card + n := by
      have h := vectorMatroid_rk_eq_finrank (ZMod 2) (witnessVec n) Set.univ (M.E \ A)
      rw [Set.inter_univ, hspanB, finrank_prodCoordSubspace] at h
      simpa using h
    have hcard_sdiff : (Finset.univ \ S_A).card + S_A.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S_A)
      simpa using this
    have htc := M.tutteConn_add_rank A
    omega

end NonVacuity

end Papers.arxiv_2406_13861
