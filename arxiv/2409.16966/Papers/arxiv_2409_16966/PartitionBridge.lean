module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Brindle, "Combinatorial
   interpretation of the Schlesinger–Zudilin stuffle product", arXiv:2409.16966,
   https://arxiv.org/abs/2409.16966, DOI: https://doi.org/10.1016/j.jcta.2025.106103. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_16966/README.md.
-/

public import PaperLib.NumberTheory.SchlesingerZudilin.Series
public import Papers.arxiv_2409_16966.MarkedPartitionPhi
import Mathlib.Tactic.Ring

/-!
# Generating Series Bridge, Canonical Type Representatives, and Minimal-Block Lemmas

This module proves the generating-function interpretation of Fourier coefficients $\psi_N(W)$
as counts of marked partitions of type $W$ and size $N$ (Proposition 1.4), constructs canonical
marked partitions witnessing $\mathcal{MP}_W \neq \emptyset$ for every admissible word
$W \in \mathcal{U}^{\ast,\circ}$, and develops the combinatorial counting and minimal-block
peeling/gluing lemmas used in the proof of the main stuffle theorem, in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2409_16966.szPsi_eq_card_markedPartitionsOfType_size`:
  Proposition 1.4 identifying $\psi_N(W)$ with the count of marked partitions of type $W$ and
  size $N$.
- `Papers.arxiv_2409_16966.canonicalMarkedPartition`,
  `Papers.arxiv_2409_16966.mpType_canonicalMarkedPartition`,
  `Papers.arxiv_2409_16966.nonempty_markedPartitionsOfType`:
  constructive representative in $\mathcal{MP}_W$ proving nonemptiness of every admissible type
  fiber.
- `Papers.arxiv_2409_16966.card_powersetCard_union_eq`:
  combinatorial count of pairs $(A, B)$ with $|A| = a$, $|B| = b$, and $A \cup B = C$.
- `Papers.arxiv_2409_16966.smPart_phi_eq_min`,
  `Papers.arxiv_2409_16966.dropMinBlock_phi_of_lt`,
  `Papers.arxiv_2409_16966.dropMinBlock_phi_of_gt`,
  `Papers.arxiv_2409_16966.dropMinBlock_phi_of_eq`,
  `Papers.arxiv_2409_16966.glueEqualWidthBlocks_inj_of_card`,
  `Papers.arxiv_2409_16966.exists_glueEqualWidthBlocks_of_card`,
  `Papers.arxiv_2409_16966.appendBlockToMP`,
  `Papers.arxiv_2409_16966.addMinColMarks`:
  minimal-block peeling, column-erasure, block-gluing, and inverse extension operations for the
  bijective proof of Theorem 1.9.

## Source correspondence

Corresponds to `Brindle_Rev2_Paper.tex` (`arXiv:2409.16966v2`):
- Section 1: Proposition 1.4 (`szPsi_eq_card_markedPartitionsOfType_size`)
- Section 3: minimal-block peeling, column erasure, and block-gluing
  lemmas supporting Theorem 1.9

## Formalization Notes

None in Proposition 1.4 or the Section 3 structural lemmas.
-/

public section

namespace Papers.arxiv_2409_16966

open SchlesingerZudilin

/-! ### Section 1: Partition Generating Series Formula (Proposition 1.4) & Type Witnesses -/

private lemma coeff_prod_fin_eq_sum_pi :
    ∀ (d : ℕ) (g : Fin d → PowerSeries ℚ) (N : ℕ),
      PowerSeries.coeff N (∏ j : Fin d, g j) =
        ∑ a ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1)),
          if (∑ j : Fin d, a j) = N then ∏ j : Fin d, PowerSeries.coeff (a j) (g j) else 0
  | 0, _, N => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one, Finset.sum_empty]
    have huniq : Fintype.piFinset (fun _ : Fin 0 ↦ Finset.range (N + 1)) = {Fin.elim0} := by
      ext a; rw [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩
    rw [huniq, Finset.sum_singleton]
    rcases eq_or_ne N 0 with rfl | h0
    · simp
    · simp [h0, Ne.symm h0]
  | d + 1, g, N => by
    rw [Fin.prod_univ_castSucc, PowerSeries.coeff_mul]
    have hstep1 : ∑ p ∈ Finset.antidiagonal N,
          PowerSeries.coeff p.1 (∏ i : Fin d, g i.castSucc) *
            PowerSeries.coeff p.2 (g (Fin.last d)) =
        ∑ p ∈ Finset.antidiagonal N,
          ∑ a₀ ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1)),
            if (∑ i : Fin d, a₀ i) = p.1 then
              (∏ i : Fin d, PowerSeries.coeff (a₀ i) (g i.castSucc)) *
                PowerSeries.coeff p.2 (g (Fin.last d)) else 0 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [coeff_prod_fin_eq_sum_pi d (fun i ↦ g i.castSucc) p.1, Finset.sum_mul]
      have hp1 : p.1 ≤ N := by rw [Finset.mem_antidiagonal] at hp; omega
      simp_rw [show ∀ a₀ : Fin d → ℕ,
        (if (∑ i : Fin d, a₀ i) = p.1 then
          ∏ i : Fin d, PowerSeries.coeff (a₀ i) (g i.castSucc) else 0) *
          PowerSeries.coeff p.2 (g (Fin.last d)) =
        if (∑ i : Fin d, a₀ i) = p.1 then
          (∏ i : Fin d, PowerSeries.coeff (a₀ i) (g i.castSucc)) *
            PowerSeries.coeff p.2 (g (Fin.last d)) else 0 from fun _ ↦ by split_ifs <;> ring]
      refine Finset.sum_subset (fun a₀ ha₀ ↦ Fintype.mem_piFinset.mpr fun i ↦
        Finset.range_mono (Nat.add_le_add_right hp1 1) (Fintype.mem_piFinset.mp ha₀ i)) ?_
      intro a₀ _ ha₀not; split_ifs with hsum
      · exact False.elim (ha₀not (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)))))
      · rfl
    rw [hstep1, Finset.sum_comm]
    have hsplit : ∑ a ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ Finset.range (N + 1)),
        (if (∑ j : Fin (d + 1), a j) = N then
          ∏ j : Fin (d + 1), PowerSeries.coeff (a j) (g j) else 0) =
        ∑ a₀ ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1)),
          ∑ last ∈ Finset.range (N + 1),
            if (∑ i : Fin d, a₀ i) + last = N then
              (∏ i : Fin d, PowerSeries.coeff (a₀ i) (g i.castSucc)) *
                PowerSeries.coeff last (g (Fin.last d)) else 0 := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij' (fun a _ ↦ (fun i ↦ a i.castSucc, a (Fin.last d)))
        (fun q _ ↦ Fin.snoc q.1 q.2) ?_ ?_
        (fun _ _ ↦ funext fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j)
        (fun _ _ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp))
        (fun _ _ ↦ by rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc])
      · intro a ha; rw [Fintype.mem_piFinset] at ha
        rw [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨fun i ↦ ha i.castSucc, ha (Fin.last d)⟩
      · intro q hq; rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        rw [Fintype.mem_piFinset] at hq1 ⊢
        exact fun j ↦ Fin.lastCases (by simpa using hq2) (fun i ↦ by simpa using hq1 i) j
    rw [hsplit]; refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    by_cases hle : (∑ i : Fin d, a₀ i) ≤ N
    · rw [Finset.sum_eq_single (∑ i : Fin d, a₀ i, N - ∑ i : Fin d, a₀ i),
        Finset.sum_eq_single (N - ∑ i : Fin d, a₀ i)]
      · simp [show (∑ i : Fin d, a₀ i) + (N - ∑ i : Fin d, a₀ i) = N by omega]
      · intro b _ hbne; simp [show (∑ i : Fin d, a₀ i) + b ≠ N by omega]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
      · intro p hp hpne; rw [Finset.mem_antidiagonal] at hp
        simp [show (∑ i : Fin d, a₀ i) ≠ p.1 from fun heq ↦ hpne (by ext <;> omega)]
      · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) h
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro b _; simp [show (∑ i : Fin d, a₀ i) + b ≠ N by omega]
      · intro p hp; rw [Finset.mem_antidiagonal] at hp
        simp [show (∑ i : Fin d, a₀ i) ≠ p.1 by omega]

/-- **Proposition 1.4** (`Brindle_Rev2_Paper.tex`): For every $N \in \mathbb{N}$ and every
admissible word $W \in \mathcal{U}^{\ast,\circ}$, the $N$-th Fourier coefficient $\psi_N(W)$ of
$\zeta_q^{\mathrm{SZ}}(W)$ equals the number of marked partitions of type $W$ partitioning $N$. -/
theorem szPsi_eq_card_markedPartitionsOfType_size
    (w : {w : SZWord // IsAdmissibleSZWord w}) (N : ℕ) :
    szPsi N (admissibleWordAlg w) =
      ((finite_markedPartitionsOfType_size w.1 N).toFinset.card : ℚ) := by
  rw [← szBlockEquiv.apply_symm_apply w]
  generalize szBlockEquiv.symm w = bs
  by_cases hbs : bs = []
  · subst hbs
    rw [szPsi_def, szZetaLinear_admissibleWordAlg, szZetaWord_szBlockEquiv, szSeriesBlocks_nil,
      PowerSeries.coeff_one, szBlockEquiv_apply, szWordOfBlocks_nil]
    by_cases hN : N = 0
    · subst hN
      have hsing : (finite_markedPartitionsOfType_size 1 0).toFinset = {∅} := by
        ext p
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mpType_eq_one_iff,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, size_empty⟩⟩
      rw [ite_eq_left rfl, hsing, Finset.card_singleton, Nat.cast_one]
    · have hemp : (finite_markedPartitionsOfType_size 1 N).toFinset = ∅ := by
        ext p
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mpType_eq_one_iff,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hsz⟩
        exact hN (hsz.symm.trans size_empty)
      rw [ite_eq_right hN, hemp, Finset.card_empty, Nat.cast_zero]
  · rw [szPsi_def, szZetaLinear_admissibleWordAlg, szZetaWord_szBlockEquiv,
      coeff_szSeriesBlocks_eq_sum hbs N, card_markedPartitionsOfType_size bs N, Nat.cast_sum]
    let d := bs.length
    have hlhs :
        (∑ m ∈ boundedChainFinset d N, PowerSeries.coeff N (szBlockTerm bs m)) =
          ∑ p ∈ (boundedChainFinset d N ×ˢ
              Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1))).filter
              (fun p ↦ (∑ j : Fin d, p.2 j) = N ∧ ∀ j : Fin d, 1 ≤ p.2 j ∧ p.1.1 j ∣ p.2 j),
            ∏ j : Fin d,
              ((Nat.choose (p.1.1 j - chainNext p.1 j - 1) (bs[j.1].2) : ℚ) *
                PowerSeries.coeff (p.2 j) (qGeomFactor (p.1.1 j) ^ bs[j.1].1.val)) := by
      have hfilt_eq :
          (boundedChainFinset d N ×ˢ
              Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1))).filter
              (fun p ↦ (∑ j : Fin d, p.2 j) = N ∧ ∀ j : Fin d, 1 ≤ p.2 j ∧ p.1.1 j ∣ p.2 j) =
            (boundedChainFinset d N).biUnion fun m ↦
              ((Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1))).filter
                (fun a ↦ (∑ j : Fin d, a j) = N ∧ ∀ j : Fin d, 1 ≤ a j ∧ m.1 j ∣ a j)).image
                  (m, ·) := by
        ext ⟨m, a⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
          Prod.mk.injEq]
        refine ⟨fun ⟨⟨hm, ha⟩, hsum, hall⟩ ↦ ⟨m, hm, a, ⟨ha, hsum, hall⟩, rfl, rfl⟩, ?_⟩
        rintro ⟨m', hm', a', ⟨ha', hsum, hall⟩, rfl, rfl⟩
        exact ⟨⟨hm', ha'⟩, hsum, hall⟩
      rw [hfilt_eq, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_image (f := fun x : StrictDecChain d × (Fin d → ℕ) ↦ ∏ j : Fin d,
          (Nat.choose (x.1.1 j - chainNext x.1 j - 1) (bs[j.1].2) : ℚ) *
            PowerSeries.coeff (x.2 j) (qGeomFactor (x.1.1 j) ^ bs[j.1].1.val))
          (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
        rw [szBlockTerm_def, coeff_prod_fin_eq_sum_pi, ← Finset.sum_filter]
        simp_rw [PowerSeries.coeff_natCast_mul]; symm
        refine Finset.sum_subset (fun a ha ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩) ?_
        intro a ha hanot; rcases Finset.mem_filter.mp ha with ⟨ha1, hsum⟩
        have hnot : ¬ ∀ j : Fin d, 1 ≤ a j ∧ m.1 j ∣ a j := fun hall ↦
          hanot (Finset.mem_filter.mpr ⟨ha1, hsum, hall⟩)
        push Not at hnot; rcases hnot with ⟨j, hjnot⟩
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [coeff_qGeomFactor_pow (m.2.1 j) bs[j.1].1.pos (a j)]
        suffices hz : (∑ b ∈ Finset.Icc 1 (a j),
            if m.1 j * b = a j then (Nat.choose (b - 1) (bs[j.1].1.val - 1) : ℚ) else 0) = 0 by
          rw [hz, mul_zero]
        refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun hmb ↦ ?_
        exact absurd ⟨b, hmb.symm⟩ (hjnot (hmb ▸ Nat.mul_pos (m.2.1 j) (Finset.mem_Icc.mp hb).1))
      · intro m₁ _ m₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_image] at hx₁ hx₂
        rcases hx₁ with ⟨_, _, rfl⟩
        rcases hx₂ with ⟨_, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    rw [hlhs]
    refine Finset.sum_bij'
      (fun ma _ ↦ (ma.1.1, fun j ↦ ma.2 j / ma.1.1 j))
      (fun mn hmn ↦
        (⟨mn.1, (mem_partitionBlockTuples.mp hmn).2.1, (mem_partitionBlockTuples.mp hmn).1⟩,
          fun j ↦ mn.1 j * mn.2 j))
      ?_ ?_ ?_ ?_ ?_
    · intro ma hma
      rcases Finset.mem_filter.mp hma with ⟨_, hsum, hall⟩
      rw [mem_partitionBlockTuples]
      refine ⟨ma.1.2.2, ma.1.2.1, fun j ↦ ?_, ?_⟩
      · dsimp only
        rcases hall j with ⟨ha1, q, hq⟩
        rw [hq, Nat.mul_div_cancel_left _ (ma.1.2.1 j)]
        cases q with | zero => simp [hq] at ha1 | succ k => exact Nat.succ_pos k
      · refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
        dsimp only
        rcases hall j with ⟨_, q, hq⟩
        rw [hq, Nat.mul_div_cancel_left _ (ma.1.2.1 j)]
    · intro mn hmn
      rcases mem_partitionBlockTuples.mp hmn with ⟨hsa, hm_pos, hn_pos, hsum⟩
      rw [Finset.mem_filter, Finset.mem_product, mem_boundedChainFinset_iff, Fintype.mem_piFinset]
      refine ⟨⟨fun j ↦ ?_, fun j ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩, hsum,
          fun j ↦ ⟨Nat.mul_pos (hm_pos j) (hn_pos j), dvd_mul_right _ _⟩⟩
      · have hle : mn.1 j * mn.2 j ≤ N :=
          hsum ▸ Finset.single_le_sum (f := fun i : Fin d ↦ mn.1 i * mn.2 i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        exact le_trans (Nat.le_mul_of_pos_right _ (hn_pos j)) hle
      · exact hsum ▸ Finset.single_le_sum (f := fun i : Fin d ↦ mn.1 i * mn.2 i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    · intro ma hma
      rcases Finset.mem_filter.mp hma with ⟨_, _, hall⟩
      refine Prod.ext (Subtype.ext rfl) (funext fun j ↦ ?_)
      rcases hall j with ⟨_, q, hq⟩
      dsimp only
      rw [hq, Nat.mul_div_cancel_left _ (ma.1.2.1 j)]
    · intro mn hmn
      rcases mem_partitionBlockTuples.mp hmn with ⟨_, hm_pos, _, _⟩
      refine Prod.ext rfl (funext fun j ↦ ?_)
      exact Nat.mul_div_cancel_left _ (hm_pos j)
    · intro ma hma
      rcases Finset.mem_filter.mp hma with ⟨_, _, hall⟩
      simp only [Nat.cast_prod, Nat.cast_mul]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hnext : nextBlockWidth ma.1.1 j = chainNext ma.1 j := rfl
      rcases hall j with ⟨ha1, q, hq⟩
      have hq_pos : 1 ≤ q := by
        cases q with | zero => simp [hq] at ha1 | succ k => exact Nat.le_add_left 1 k
      have hdiv : ma.2 j / ma.1.1 j = q := by
        rw [hq, Nat.mul_div_cancel_left _ (ma.1.2.1 j)]
      rw [hnext, hdiv, hq, coeff_qGeomFactor_pow_mul (ma.1.2.1 j) bs[j.1].1.pos hq_pos]
      rfl

/-! ### Constructive Representative in `MP_w` (Non-Vacuity of `Theorem 1.9`) -/

private def canonicalBlocks : List (ℕ+ × ℕ) → List HorizontalBlock × ℕ
  | [] => ([], 0)
  | (k, z) :: bs =>
      let r := canonicalBlocks bs
      let m := r.2 + z + 1
      let b : HorizontalBlock :=
        { len := m
          height := k.val
          rowMarks := Finset.range k.val
          len_pos := Nat.succ_pos _
          height_pos := k.pos
          rowMarks_lt := fun _ hr ↦ Finset.mem_range.mp hr
          bottom_mem := Finset.mem_range.mpr (Nat.sub_lt k.pos Nat.one_pos) }
      (b :: r.1, m)

private lemma canonicalBlocks_spec :
    ∀ bs : List (ℕ+ × ℕ),
      (canonicalBlocks bs).1.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len) ∧
        blocksTopWidth (canonicalBlocks bs).1 = (canonicalBlocks bs).2 ∧
        (∀ b ∈ (canonicalBlocks bs).1, b.len ≤ (canonicalBlocks bs).2)
  | [] => ⟨List.isChain_nil, rfl, fun _ h ↦ by cases h⟩
  | (k, z) :: bs => by
    obtain ⟨hch, htop, hle⟩ := canonicalBlocks_spec bs
    refine ⟨?_, rfl, ?_⟩
    · rw [isChain_len_iff_pairwise]
      change List.Pairwise (fun b₁ b₂ ↦ b₂.len < b₁.len) (_ :: (canonicalBlocks bs).1)
      rw [List.pairwise_cons]
      refine ⟨fun b hb ↦ ?_, (isChain_len_iff_pairwise _).mp hch⟩
      have hbl := hle b hb
      change b.len < (canonicalBlocks bs).2 + z + 1
      omega
    · intro b hb
      change b ∈ _ :: (canonicalBlocks bs).1 at hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact le_rfl
      · have hbl := hle b hb'
        change b.len ≤ (canonicalBlocks bs).2 + z + 1
        omega

private lemma mpWordBlocksAux_range_canonicalBlocks :
    ∀ (bs : List (ℕ+ × ℕ)) (M : ℕ),
      (canonicalBlocks bs).2 ≤ M →
      mpWordBlocksAux (Finset.range M) (canonicalBlocks bs).1 = bs
  | [], _, _ => rfl
  | (k, z) :: bs, M, hM => by
    have hM_bs : (canonicalBlocks bs).2 ≤ M := by
      change (canonicalBlocks bs).2 + z + 1 ≤ M at hM
      omega
    have hih := mpWordBlocksAux_range_canonicalBlocks bs M hM_bs
    let b0 : HorizontalBlock :=
      { len := (canonicalBlocks bs).2 + z + 1
        height := k.val
        rowMarks := Finset.range k.val
        len_pos := Nat.succ_pos _
        height_pos := k.pos
        rowMarks_lt := fun _ hr ↦ Finset.mem_range.mp hr
        bottom_mem := Finset.mem_range.mpr (Nat.sub_lt k.pos Nat.one_pos) }
    change mpWordBlocksAux (Finset.range M) (b0 :: (canonicalBlocks bs).1) = (k, z) :: bs
    rw [mpWordBlocksAux_cons, hih]
    refine List.cons_eq_cons.mpr ⟨Prod.ext (Subtype.ext (Finset.card_range k.val)) ?_, rfl⟩
    have htop := (canonicalBlocks_spec bs).2.1
    change (canonicalBlocks bs).2 + z + 1 ≤ M at hM
    have hfilt : (Finset.range M).filter (fun j ↦
        blocksTopWidth (canonicalBlocks bs).1 ≤ j ∧ j < b0.len) =
        Finset.Ico (canonicalBlocks bs).2 ((canonicalBlocks bs).2 + z + 1) := by
      ext j
      rw [htop]
      simp only [b0, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hfilt, Nat.card_Ico]; omega

/-- Constructive canonical marked partition in $\mathcal{MP}_w$ for every admissible word
$w \in \mathcal{U}^{\ast,\circ}$, witnessing that every type fiber $\mathcal{MP}_w$ is
nonempty. -/
def canonicalMarkedPartition (w : {w : SZWord // IsAdmissibleSZWord w}) : MarkedPartition :=
  let bs := szBlockEquiv.symm w
  let res := canonicalBlocks bs
  let hspec := canonicalBlocks_spec bs
  markedPartitionOfBlocks
    { blocks := res.1
      colMarks := Finset.range res.2
      chain_len := hspec.1
      colMarks_lt := fun _ hj ↦ by
        rw [hspec.2.1]; exact Finset.mem_range.mp hj
      colMarks_corner := fun b hb ↦ by
        rw [Finset.mem_range]
        exact lt_of_lt_of_le (Nat.sub_lt b.len_pos Nat.one_pos) (hspec.2.2 b hb) }

@[simp]
theorem mpType_canonicalMarkedPartition (w : {w : SZWord // IsAdmissibleSZWord w}) :
    mpType (canonicalMarkedPartition w) = w.1 := by
  have h1 : mpWordBlocks (canonicalMarkedPartition w) = szBlockEquiv.symm w := by
    change mpWordBlocksAux (Finset.range (canonicalBlocks (szBlockEquiv.symm w)).2)
        (toHorizontalBlocks (canonicalMarkedPartition w)) = _
    have hbl : toHorizontalBlocks (canonicalMarkedPartition w) =
        (canonicalBlocks (szBlockEquiv.symm w)).1 :=
      toHorizontalBlocks_markedPartitionOfBlocks _
    rw [hbl, mpWordBlocksAux_range_canonicalBlocks _ _ le_rfl]
  have hsub : (⟨mpType (canonicalMarkedPartition w),
      isAdmissibleSZWord_mpType (canonicalMarkedPartition w)⟩ :
      {u : SZWord // IsAdmissibleSZWord u}) =
      szBlockEquiv (mpWordBlocks (canonicalMarkedPartition w)) := rfl
  have hsub' := congrArg Subtype.val (hsub.trans (congrArg szBlockEquiv h1))
  rwa [Equiv.apply_symm_apply] at hsub'

/-- Every admissible word $W \in \mathcal{U}^{\ast,\circ}$ has a nonempty marked-partition fiber
$\mathcal{MP}_W \neq \emptyset$. -/
theorem nonempty_markedPartitionsOfType (w : SZWord) (hw : IsAdmissibleSZWord w) :
    (markedPartitionsOfType w).Nonempty :=
  ⟨canonicalMarkedPartition ⟨w, hw⟩,
    mem_markedPartitionsOfType.mpr (mpType_canonicalMarkedPartition ⟨w, hw⟩)⟩

/-! ### Section 2: Combinatorial Counting & Minimal-Block Structural Helpers -/

lemma card_powersetCard_union_eq (C : Finset ℕ) (a b : ℕ) :
    ((C.powersetCard a ×ˢ C.powersetCard b).filter fun AB ↦ AB.1 ∪ AB.2 = C).card =
      Nat.choose C.card a * intBinom a ((b : ℤ) - ((C.card : ℤ) - (a : ℤ))) := by
  let S := (C.powersetCard a ×ˢ C.powersetCard b).filter fun AB ↦ AB.1 ∪ AB.2 = C
  let F : Finset ℕ → Finset (Finset ℕ × Finset ℕ) :=
    fun A ↦ ((C.powersetCard b).filter fun B ↦ A ∪ B = C).image (A, ·)
  have hS : S = (C.powersetCard a).biUnion F := by
    ext ⟨A, B⟩
    simp only [S, F, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
      Prod.mk.injEq]
    refine ⟨fun ⟨⟨hA, hB⟩, hU⟩ ↦ ⟨A, hA, B, ⟨hB, hU⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨A', hA', B', ⟨hB', hU⟩, rfl, rfl⟩
    exact ⟨⟨hA', hB'⟩, hU⟩
  have hdisj : Set.PairwiseDisjoint (C.powersetCard a : Set (Finset ℕ)) F := by
    intro A₁ _ A₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [F, Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm
  have hcard_S : S.card = ∑ A ∈ C.powersetCard a,
      ((C.powersetCard b).filter fun B ↦ A ∪ B = C).card := by
    rw [hS, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
  rw [hcard_S, choose_mul_intBinom_sub_eq_ite]
  by_cases ha : a ≤ C.card
  · have hfiber : ∀ A ∈ C.powersetCard a,
        ((C.powersetCard b).filter fun B ↦ A ∪ B = C).card =
          if C.card ≤ a + b then Nat.choose a (b + a - C.card) else 0 := by
      intro A hA
      rcases Finset.mem_powersetCard.mp hA with ⟨hAC, hAcard⟩
      have hsdiff_card : (C \ A).card = C.card - a := by
        rw [Finset.card_sdiff_of_subset hAC, hAcard]
      by_cases hsum : C.card ≤ a + b
      · rw [ite_eq_left hsum]
        have hbij : ((C.powersetCard b).filter fun B ↦ A ∪ B = C).card =
            (A.powersetCard (b + a - C.card)).card := by
          refine Finset.card_bij' (fun B _ ↦ B ∩ A) (fun D _ ↦ (C \ A) ∪ D)
            ?_ ?_ ?_ ?_
          · intro B hB
            rcases Finset.mem_filter.mp hB with ⟨hBC, hU⟩
            rcases Finset.mem_powersetCard.mp hBC with ⟨hB_sub, hB_card⟩
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.inter_subset_right, ?_⟩
            have hsdiff_sub : C \ A ⊆ B := by
              intro x hx
              rcases Finset.mem_sdiff.mp hx with ⟨hxC, hxnA⟩
              have hxU : x ∈ A ∪ B := hU ▸ hxC
              rcases Finset.mem_union.mp hxU with hxA | hxB
              · exact absurd hxA hxnA
              · exact hxB
            have hpart : (B \ A) ∪ (B ∩ A) = B := by
              ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
            have hBsdiff : B \ A = C \ A := by
              ext x; simp only [Finset.mem_sdiff]
              exact ⟨fun ⟨hxB, hxnA⟩ ↦ ⟨hB_sub hxB, hxnA⟩,
                fun ⟨hxC, hxnA⟩ ↦ ⟨hsdiff_sub (Finset.mem_sdiff.mpr ⟨hxC, hxnA⟩), hxnA⟩⟩
            have hdisj_ba : Disjoint (B \ A) (B ∩ A) :=
              Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
                (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_inter.mp hx₂).2
            have hsum_card := Finset.card_union_of_disjoint hdisj_ba
            rw [hpart, hBsdiff, hsdiff_card, hB_card] at hsum_card
            omega
          · intro D hD
            rcases Finset.mem_powersetCard.mp hD with ⟨hDA, hDcard⟩
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            have hdisj_ad : Disjoint (C \ A) D :=
              Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ (Finset.mem_sdiff.mp hx₁).2 (hDA hx₂)
            refine ⟨⟨Finset.union_subset Finset.sdiff_subset (hDA.trans hAC), ?_⟩, ?_⟩
            · rw [Finset.card_union_of_disjoint hdisj_ad, hsdiff_card, hDcard]
              omega
            · ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
              exact ⟨by rintro (hxA | ⟨hxC, _⟩ | hxD); exacts [hAC hxA, hxC, hAC (hDA hxD)],
                fun hxC ↦ by
                  by_cases hxA : x ∈ A
                  · exact Or.inl hxA
                  · exact Or.inr (Or.inl ⟨hxC, hxA⟩)⟩
          · intro B hB
            rcases Finset.mem_filter.mp hB with ⟨hBC, hU⟩
            have hB_sub := (Finset.mem_powersetCard.mp hBC).1
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            refine ⟨?_, ?_⟩
            · rintro (⟨hxC, hxnA⟩ | ⟨hxB, _⟩)
              · have hxU : x ∈ A ∪ B := hU ▸ hxC
                rcases Finset.mem_union.mp hxU with hxA | hxB
                · exact absurd hxA hxnA
                · exact hxB
              · exact hxB
            · intro hxB
              by_cases hxA : x ∈ A
              · exact Or.inr ⟨hxB, hxA⟩
              · exact Or.inl ⟨hB_sub hxB, hxA⟩
          · intro D hD
            have hDA := (Finset.mem_powersetCard.mp hD).1
            ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            exact ⟨fun ⟨hx, hxA⟩ ↦ by rcases hx with ⟨_, hxnA⟩ | hxD; exacts [absurd hxA hxnA, hxD],
              fun hxD ↦ ⟨Or.inr hxD, hDA hxD⟩⟩
        rw [hbij, Finset.card_powersetCard, hAcard]
      · rw [ite_eq_right hsum, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B hB hU
        have hBcard := (Finset.mem_powersetCard.mp hB).2
        have hC_le : C.card ≤ A.card + B.card := by
          rw [← hU]; exact Finset.card_union_le A B
        rw [hAcard, hBcard] at hC_le
        exact hsum hC_le
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    by_cases hsum : C.card ≤ a + b
    · rw [ite_eq_left hsum, ite_eq_left (⟨ha, hsum⟩ : a ≤ C.card ∧ C.card ≤ a + b)]
    · rw [ite_eq_right hsum, mul_zero,
        ite_eq_right (fun h : a ≤ C.card ∧ C.card ≤ a + b ↦ hsum h.2)]
  · rw [Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty,
      ite_eq_right (fun h : a ≤ C.card ∧ C.card ≤ a + b ↦ ha h.1)]

lemma mem_mergeHorizontalBlocks_len_left :
    ∀ (bs₁ bs₂ : List HorizontalBlock) {b : HorizontalBlock},
      b ∈ bs₁ → ∃ b' ∈ mergeHorizontalBlocks bs₁ bs₂, b'.len = b.len
  | [], _, _, hb => by simp at hb
  | b₁ :: bs₁, [], b, hb => by
    rw [mergeHorizontalBlocks_nil_right]; exact ⟨b, hb, rfl⟩
  | b₁ :: bs₁, b₂ :: bs₂, b, hb => by
    rw [mergeHorizontalBlocks_cons_cons]
    split_ifs with h₁ h₂
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨b, List.mem_cons_self, rfl⟩
      · obtain ⟨x, hx, hlen⟩ := mem_mergeHorizontalBlocks_len_left bs₁ (b₂ :: bs₂) hb'
        exact ⟨x, List.mem_cons_of_mem _ hx, hlen⟩
    · obtain ⟨x, hx, hlen⟩ := mem_mergeHorizontalBlocks_len_left (b₁ :: bs₁) bs₂ hb
      exact ⟨x, List.mem_cons_of_mem _ hx, hlen⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨glueEqualWidthBlocks b b₂, List.mem_cons_self, rfl⟩
      · obtain ⟨x, hx, hlen⟩ := mem_mergeHorizontalBlocks_len_left bs₁ bs₂ hb'
        exact ⟨x, List.mem_cons_of_mem _ hx, hlen⟩
termination_by bs₁ bs₂ => bs₁.length + bs₂.length

lemma mem_mergeHorizontalBlocks_len_right :
    ∀ (bs₁ bs₂ : List HorizontalBlock) {b : HorizontalBlock},
      b ∈ bs₂ → ∃ b' ∈ mergeHorizontalBlocks bs₁ bs₂, b'.len = b.len
  | _, [], _, hb => by simp at hb
  | [], b₂ :: bs₂, b, hb => by
    rw [mergeHorizontalBlocks_nil_left]; exact ⟨b, hb, rfl⟩
  | b₁ :: bs₁, b₂ :: bs₂, b, hb => by
    rw [mergeHorizontalBlocks_cons_cons]
    split_ifs with h₁ h₂
    · obtain ⟨x, hx, hlen⟩ := mem_mergeHorizontalBlocks_len_right bs₁ (b₂ :: bs₂) hb
      exact ⟨x, List.mem_cons_of_mem _ hx, hlen⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨b, List.mem_cons_self, rfl⟩
      · obtain ⟨x, hx, hlen⟩ := mem_mergeHorizontalBlocks_len_right (b₁ :: bs₁) bs₂ hb'
        exact ⟨x, List.mem_cons_of_mem _ hx, hlen⟩
    · have heq : b₁.len = b₂.len := by omega
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨glueEqualWidthBlocks b₁ b, List.mem_cons_self, heq⟩
      · obtain ⟨x, hx, hlen⟩ := mem_mergeHorizontalBlocks_len_right bs₁ bs₂ hb'
        exact ⟨x, List.mem_cons_of_mem _ hx, hlen⟩
termination_by bs₁ bs₂ => bs₁.length + bs₂.length

lemma mergeHorizontalBlocks_append_singleton_left :
    ∀ (bs₁ bs₂ : List HorizontalBlock) (lastB : HorizontalBlock),
      (∀ b ∈ bs₁, lastB.len < b.len) →
      (∀ b ∈ bs₂, lastB.len < b.len) →
      mergeHorizontalBlocks (bs₁ ++ [lastB]) bs₂ =
        mergeHorizontalBlocks bs₁ bs₂ ++ [lastB]
  | [], [], lastB, _, _ => by simp
  | [], b₂ :: bs₂, lastB, h₁, h₂ => by
    have hlt : lastB.len < b₂.len := h₂ b₂ List.mem_cons_self
    rw [List.nil_append, mergeHorizontalBlocks_cons_cons, ite_eq_right (by omega), ite_eq_left hlt,
      mergeHorizontalBlocks_nil_left]
    have hrec := mergeHorizontalBlocks_append_singleton_left [] bs₂ lastB h₁
      (fun b hb ↦ h₂ b (List.mem_cons_of_mem b₂ hb))
    simpa using hrec
  | b₁ :: bs₁, [], lastB, _, _ => by simp
  | b₁ :: bs₁, b₂ :: bs₂, lastB, h₁, h₂ => by
    rw [List.cons_append, mergeHorizontalBlocks_cons_cons, mergeHorizontalBlocks_cons_cons]
    split_ifs with hlt₁ hlt₂
    · rw [List.cons_append, mergeHorizontalBlocks_append_singleton_left bs₁ (b₂ :: bs₂) lastB
        (fun b hb ↦ h₁ b (List.mem_cons_of_mem b₁ hb)) h₂]
    · rw [List.cons_append]
      have hrec := mergeHorizontalBlocks_append_singleton_left (b₁ :: bs₁) bs₂ lastB h₁
        (fun b hb ↦ h₂ b (List.mem_cons_of_mem b₂ hb))
      simpa using hrec
    · rw [List.cons_append, mergeHorizontalBlocks_append_singleton_left bs₁ bs₂ lastB
        (fun b hb ↦ h₁ b (List.mem_cons_of_mem b₁ hb))
        (fun b hb ↦ h₂ b (List.mem_cons_of_mem b₂ hb))]
termination_by bs₁ bs₂ => bs₁.length + bs₂.length

lemma mergeHorizontalBlocks_append_singleton_right :
    ∀ (bs₁ bs₂ : List HorizontalBlock) (lastB : HorizontalBlock),
      (∀ b ∈ bs₁, lastB.len < b.len) →
      (∀ b ∈ bs₂, lastB.len < b.len) →
      mergeHorizontalBlocks bs₁ (bs₂ ++ [lastB]) =
        mergeHorizontalBlocks bs₁ bs₂ ++ [lastB]
  | [], [], lastB, _, _ => by simp
  | [], b₂ :: bs₂, lastB, _, _ => by simp
  | b₁ :: bs₁, [], lastB, h₁, h₂ => by
    have hlt : lastB.len < b₁.len := h₁ b₁ List.mem_cons_self
    rw [List.nil_append, mergeHorizontalBlocks_cons_cons, ite_eq_left hlt,
      mergeHorizontalBlocks_nil_right]
    have hrec := mergeHorizontalBlocks_append_singleton_right bs₁ [] lastB
      (fun b hb ↦ h₁ b (List.mem_cons_of_mem b₁ hb)) h₂
    simpa using hrec
  | b₁ :: bs₁, b₂ :: bs₂, lastB, h₁, h₂ => by
    rw [List.cons_append, mergeHorizontalBlocks_cons_cons, mergeHorizontalBlocks_cons_cons]
    split_ifs with hlt₁ hlt₂
    · rw [List.cons_append]
      have hrec := mergeHorizontalBlocks_append_singleton_right bs₁ (b₂ :: bs₂) lastB
        (fun b hb ↦ h₁ b (List.mem_cons_of_mem b₁ hb)) h₂
      simpa using hrec
    · rw [List.cons_append, mergeHorizontalBlocks_append_singleton_right (b₁ :: bs₁) bs₂ lastB h₁
        (fun b hb ↦ h₂ b (List.mem_cons_of_mem b₂ hb))]
    · rw [List.cons_append, mergeHorizontalBlocks_append_singleton_right bs₁ bs₂ lastB
        (fun b hb ↦ h₁ b (List.mem_cons_of_mem b₁ hb))
        (fun b hb ↦ h₂ b (List.mem_cons_of_mem b₂ hb))]
termination_by bs₁ bs₂ => bs₁.length + bs₂.length

lemma mergeHorizontalBlocks_append_singleton_both :
    ∀ (bs₁ bs₂ : List HorizontalBlock) (last₁ last₂ : HorizontalBlock),
      (∀ b ∈ bs₁, last₁.len < b.len) →
      (∀ b ∈ bs₂, last₂.len < b.len) →
      last₁.len = last₂.len →
      mergeHorizontalBlocks (bs₁ ++ [last₁]) (bs₂ ++ [last₂]) =
        mergeHorizontalBlocks bs₁ bs₂ ++ [glueEqualWidthBlocks last₁ last₂]
  | [], [], last₁, last₂, _, _, heq => by
    rw [List.nil_append, List.nil_append, mergeHorizontalBlocks_nil_left,
      mergeHorizontalBlocks_cons_cons, ite_eq_right (by omega), ite_eq_right (by omega),
      mergeHorizontalBlocks_nil_left, List.nil_append]
  | [], b₂ :: bs₂, last₁, last₂, h₁, h₂, heq => by
    have hlt : last₁.len < b₂.len := heq ▸ h₂ b₂ List.mem_cons_self
    rw [List.nil_append, List.cons_append, mergeHorizontalBlocks_cons_cons,
      ite_eq_right (by omega), ite_eq_left hlt, mergeHorizontalBlocks_nil_left, List.cons_append]
    have hrec := mergeHorizontalBlocks_append_singleton_both [] bs₂ last₁ last₂ h₁
      (fun b hb ↦ h₂ b (List.mem_cons_of_mem b₂ hb)) heq
    simpa using hrec
  | b₁ :: bs₁, [], last₁, last₂, h₁, h₂, heq => by
    have hlt : last₂.len < b₁.len := heq ▸ h₁ b₁ List.mem_cons_self
    rw [List.cons_append, List.nil_append, mergeHorizontalBlocks_cons_cons, ite_eq_left hlt,
      mergeHorizontalBlocks_nil_right, List.cons_append]
    have hrec := mergeHorizontalBlocks_append_singleton_both bs₁ [] last₁ last₂
      (fun b hb ↦ h₁ b (List.mem_cons_of_mem b₁ hb)) h₂ heq
    simpa using hrec
  | b₁ :: bs₁, b₂ :: bs₂, last₁, last₂, h₁, h₂, heq => by
    rw [List.cons_append, List.cons_append, mergeHorizontalBlocks_cons_cons,
      mergeHorizontalBlocks_cons_cons]
    split_ifs with hlt₁ hlt₂
    · rw [List.cons_append]
      have hrec := mergeHorizontalBlocks_append_singleton_both bs₁ (b₂ :: bs₂) last₁ last₂
        (fun b hb ↦ h₁ b (List.mem_cons_of_mem b₁ hb)) h₂ heq
      simpa using hrec
    · rw [List.cons_append]
      have hrec := mergeHorizontalBlocks_append_singleton_both (b₁ :: bs₁) bs₂ last₁ last₂ h₁
        (fun b hb ↦ h₂ b (List.mem_cons_of_mem b₂ hb)) heq
      simpa using hrec
    · rw [List.cons_append, mergeHorizontalBlocks_append_singleton_both bs₁ bs₂ last₁ last₂
        (fun b hb ↦ h₁ b (List.mem_cons_of_mem b₁ hb))
        (fun b hb ↦ h₂ b (List.mem_cons_of_mem b₂ hb)) heq]
termination_by bs₁ bs₂ => bs₁.length + bs₂.length

lemma blocks_mem_gt_smPart {p : MarkedPartition} {b : HorizontalBlock}
    (hb : b ∈ (toHorizontalBlocks p).dropLast) : smPart p < b.len := by
  have hne : toHorizontalBlocks p ≠ [] := fun h0 ↦ by
    rw [h0, List.dropLast_nil] at hb; cases hb
  have happ : (toHorizontalBlocks p).dropLast ++ [(toHorizontalBlocks p).getLast hne] =
      toHorizontalBlocks p := List.dropLast_append_getLast hne
  have hpw := (isChain_len_iff_pairwise _).mp (chain_len_toHorizontalBlocks p)
  rw [← happ, List.pairwise_append] at hpw
  have hlt := hpw.2.2 b hb ((toHorizontalBlocks p).getLast hne) List.mem_cons_self
  rw [smPart_def, List.getLast?_eq_some_getLast hne]
  exact hlt

lemma lastBlock_len_eq_smPart {p : MarkedPartition} (hp : p ≠ ∅) :
    let hne := mt toHorizontalBlocks_eq_nil_iff.mp hp
    ((toHorizontalBlocks p).getLast hne).len = smPart p := by
  intro hne
  rw [smPart_def, List.getLast?_eq_some_getLast hne]

lemma smPart_le_of_mem_toHorizontalBlocks {q : MarkedPartition} {b : HorizontalBlock}
    (hq : q ≠ ∅) (hb : b ∈ toHorizontalBlocks q) : smPart q ≤ b.len := by
  have hne : toHorizontalBlocks q ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hq
  have happ : (toHorizontalBlocks q).dropLast ++ [(toHorizontalBlocks q).getLast hne] =
      toHorizontalBlocks q := List.dropLast_append_getLast hne
  rw [← happ, List.mem_append, List.mem_singleton] at hb
  rcases hb with hb' | rfl
  · exact le_of_lt (blocks_mem_gt_smPart hb')
  · exact le_of_eq (lastBlock_len_eq_smPart hq).symm

lemma smPart_phi_eq_min {p₁ p₂ : MarkedPartition} (hp₁ : p₁ ≠ ∅) (hp₂ : p₂ ≠ ∅) :
    smPart (phi p₁ p₂) = min (smPart p₁) (smPart p₂) := by
  have hne₁ : toHorizontalBlocks p₁ ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hp₁
  have hne₂ : toHorizontalBlocks p₂ ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hp₂
  let b₁ := (toHorizontalBlocks p₁).getLast hne₁
  let b₂ := (toHorizontalBlocks p₂).getLast hne₂
  have hb₁_len : b₁.len = smPart p₁ := lastBlock_len_eq_smPart hp₁
  have hb₂_len : b₂.len = smPart p₂ := lastBlock_len_eq_smPart hp₂
  have happ₁ : (toHorizontalBlocks p₁).dropLast ++ [b₁] = toHorizontalBlocks p₁ :=
    List.dropLast_append_getLast hne₁
  have happ₂ : (toHorizontalBlocks p₂).dropLast ++ [b₂] = toHorizontalBlocks p₂ :=
    List.dropLast_append_getLast hne₂
  have hgt₁ : ∀ b ∈ (toHorizontalBlocks p₁).dropLast, b₁.len < b.len := fun b hb ↦ by
    rw [hb₁_len]; exact blocks_mem_gt_smPart hb
  have hgt₂ : ∀ b ∈ (toHorizontalBlocks p₂).dropLast, b₂.len < b.len := fun b hb ↦ by
    rw [hb₂_len]; exact blocks_mem_gt_smPart hb
  rw [smPart_def, toHorizontalBlocks_phi]
  rcases lt_trichotomy (smPart p₁) (smPart p₂) with hlt | heq | hgt
  · have hlt' : b₁.len < b₂.len := by rw [hb₁_len, hb₂_len]; exact hlt
    have hgt₂' : ∀ b ∈ toHorizontalBlocks p₂, b₁.len < b.len := by
      intro b hb
      rw [← happ₂] at hb
      rcases List.mem_append.mp hb with hb' | hb'
      · exact lt_trans hlt' (hgt₂ b hb')
      · rw [List.mem_singleton] at hb'; subst hb'; exact hlt'
    rw [← happ₁, mergeHorizontalBlocks_append_singleton_left _ _ b₁ hgt₁ hgt₂',
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    change b₁.len = min (smPart p₁) (smPart p₂)
    rw [hb₁_len, min_eq_left hlt.le]
  · have heq' : b₁.len = b₂.len := by rw [hb₁_len, hb₂_len]; exact heq
    rw [← happ₁, ← happ₂,
      mergeHorizontalBlocks_append_singleton_both _ _ b₁ b₂ hgt₁ hgt₂ heq',
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    change b₁.len = min (smPart p₁) (smPart p₂)
    rw [hb₁_len, heq, min_self]
  · have hgt' : b₂.len < b₁.len := by rw [hb₁_len, hb₂_len]; exact hgt
    have hgt₁' : ∀ b ∈ toHorizontalBlocks p₁, b₂.len < b.len := by
      intro b hb
      rw [← happ₁] at hb
      rcases List.mem_append.mp hb with hb' | hb'
      · exact lt_trans hgt' (hgt₁ b hb')
      · rw [List.mem_singleton] at hb'; subst hb'; exact hgt'
    rw [← happ₂, mergeHorizontalBlocks_append_singleton_right _ _ b₂ hgt₁' hgt₂,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    change b₂.len = min (smPart p₁) (smPart p₂)
    rw [hb₂_len, min_eq_right hgt.le]

lemma smPart_gt_of_phi_eq_dropMinBlock {q₁ q₂ p : MarkedPartition}
    (hq₂ : q₂ ≠ ∅) (hphi : phi q₁ q₂ = dropMinBlock p) :
    smPart p < smPart q₂ := by
  have hne₂ : toHorizontalBlocks q₂ ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hq₂
  let b₂ := (toHorizontalBlocks q₂).getLast hne₂
  have hb₂_mem : b₂ ∈ toHorizontalBlocks q₂ := List.getLast_mem hne₂
  have hbl := toHorizontalBlocks_phi q₁ q₂ ▸ congrArg toHorizontalBlocks hphi
  obtain ⟨b', hb', hlen⟩ := mem_mergeHorizontalBlocks_len_right _ _ hb₂_mem
  rw [hbl, toHorizontalBlocks_dropMinBlock] at hb'
  have hgt := blocks_mem_gt_smPart hb'
  rw [hlen, lastBlock_len_eq_smPart hq₂] at hgt
  exact hgt

lemma smPart_gt_of_phi_eq_dropMinBlock_left {q₁ q₂ p : MarkedPartition}
    (hq₁ : q₁ ≠ ∅) (hphi : phi q₁ q₂ = dropMinBlock p) :
    smPart p < smPart q₁ := by
  have hne₁ : toHorizontalBlocks q₁ ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hq₁
  let b₁ := (toHorizontalBlocks q₁).getLast hne₁
  have hb₁_mem : b₁ ∈ toHorizontalBlocks q₁ := List.getLast_mem hne₁
  have hbl := toHorizontalBlocks_phi q₁ q₂ ▸ congrArg toHorizontalBlocks hphi
  obtain ⟨b', hb', hlen⟩ := mem_mergeHorizontalBlocks_len_left _ _ hb₁_mem
  rw [hbl, toHorizontalBlocks_dropMinBlock] at hb'
  have hgt := blocks_mem_gt_smPart hb'
  rw [hlen, lastBlock_len_eq_smPart hq₁] at hgt
  exact hgt

lemma minColMarks_card_of_mpType {p : MarkedPartition} (hp : p ≠ ∅) :
    (minColMarks p).card = admissibleTrailingZeros (mpType p) + 1 := by
  have h1 := mpType_dropMinBlock_minBlock hp
  have hmin_wb : (mpWordBlocks (minBlock p)).length = 1 := by
    rw [mpWordBlocks_def, length_mpWordBlocksAux, toHorizontalBlocks_minBlock]
    have hne : toHorizontalBlocks p ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hp
    rw [List.getLast?_eq_some_getLast hne]; rfl
  obtain ⟨kz, hkz⟩ := List.length_eq_one_iff.mp hmin_wb
  have hhead : (mpWordBlocks (minBlock p)).head! = kz := by rw [hkz]; rfl
  rw [hhead] at h1
  have hne_w : mpType p ≠ 1 := fun h0 ↦ hp (mpType_eq_one_iff.mp h0)
  have h2 := eq_szSnoc_admissibleInit (isAdmissibleSZWord_mpType p) hne_w
  have hsz := szSnoc_inj kz.1.pos (admissibleLastPos_pos (isAdmissibleSZWord_mpType p) hne_w)
    (h1.symm.trans h2)
  have hcol_card : kz.2 = (minColMarks p).card - 1 := by
    have hne : toHorizontalBlocks p ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hp
    let lastB := (toHorizontalBlocks p).getLast hne
    have hgl : (toHorizontalBlocks p).getLast? = some lastB := List.getLast?_eq_some_getLast hne
    have hmwb : mpWordBlocks (minBlock p) =
        [(⟨lastB.rowMarks.card, lastB.card_rowMarks_pos⟩,
          ((minColMarks p).filter fun j ↦ j < lastB.len).card - 1)] := by
      rw [mpWordBlocks_def, toHorizontalBlocks_minBlock, hgl, colMarks_minBlock,
        mpWordBlocksAux_cons, mpWordBlocksAux_nil, blocksTopWidth_nil]
      refine List.cons_eq_cons.mpr ⟨Prod.ext rfl ?_, rfl⟩
      exact congrArg (fun S : Finset ℕ ↦ S.card - 1) (by ext j; simp)
    rw [hkz] at hmwb
    have hkz2 := congrArg (fun l : List (ℕ+ × ℕ) ↦ l.head!.2) hmwb
    dsimp only [List.head!_cons] at hkz2
    have hfilt : (minColMarks p).filter (fun j ↦ j < lastB.len) = minColMarks p :=
      Finset.filter_true_of_mem fun j hj ↦ by
        rw [minColMarks_def] at hj
        have hlt := (Finset.mem_filter.mp hj).2
        rw [lastBlock_len_eq_smPart hp]; exact hlt
    rwa [hfilt] at hkz2
  have hcor : smPart p - 1 ∈ minColMarks p := by
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have hne : toHorizontalBlocks p ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hp
      rw [← lastBlock_len_eq_smPart hp]
      exact (markedPartitionBlocksEquiv p).colMarks_corner _ (List.getLast_mem hne)
    · exact Nat.sub_lt (smPart_pos_iff.mpr hp) Nat.one_pos
  have hpos : 0 < (minColMarks p).card := Finset.card_pos.mpr ⟨smPart p - 1, hcor⟩
  rw [← hsz.2.2, hcol_card, Nat.sub_add_cancel hpos]

lemma minBlock_rowMarks_card_of_mpType {p : MarkedPartition} (hp : p ≠ ∅) :
    let hne := mt toHorizontalBlocks_eq_nil_iff.mp hp
    ((toHorizontalBlocks p).getLast hne).rowMarks.card = admissibleLastPos (mpType p) := by
  intro hne
  have h1 := mpType_dropMinBlock_minBlock hp
  have hmin_wb : (mpWordBlocks (minBlock p)).length = 1 := by
    rw [mpWordBlocks_def, length_mpWordBlocksAux, toHorizontalBlocks_minBlock,
      List.getLast?_eq_some_getLast hne]; rfl
  obtain ⟨kz, hkz⟩ := List.length_eq_one_iff.mp hmin_wb
  have hhead : (mpWordBlocks (minBlock p)).head! = kz := by rw [hkz]; rfl
  rw [hhead] at h1
  have hne_w : mpType p ≠ 1 := fun h0 ↦ hp (mpType_eq_one_iff.mp h0)
  have h2 := eq_szSnoc_admissibleInit (isAdmissibleSZWord_mpType p) hne_w
  have hsz := szSnoc_inj kz.1.pos (admissibleLastPos_pos (isAdmissibleSZWord_mpType p) hne_w)
    (h1.symm.trans h2)
  have hmwb : mpWordBlocks (minBlock p) =
      [(⟨((toHorizontalBlocks p).getLast hne).rowMarks.card,
          ((toHorizontalBlocks p).getLast hne).card_rowMarks_pos⟩,
        ((minColMarks p).filter fun j ↦
          j < ((toHorizontalBlocks p).getLast hne).len).card - 1)] := by
    rw [mpWordBlocks_def, toHorizontalBlocks_minBlock, List.getLast?_eq_some_getLast hne,
      colMarks_minBlock, mpWordBlocksAux_cons, mpWordBlocksAux_nil, blocksTopWidth_nil]
    refine List.cons_eq_cons.mpr ⟨Prod.ext rfl ?_, rfl⟩
    exact congrArg (fun S : Finset ℕ ↦ S.card - 1) (by ext j; simp)
  rw [hkz] at hmwb
  have hkz1 := congrArg (fun l : List (ℕ+ × ℕ) ↦ l.head!.1.val) hmwb
  dsimp only [List.head!_cons] at hkz1
  exact hkz1.symm.trans hsz.2.1

lemma sm_sub_one_mem_minColMarks {p : MarkedPartition} (hp : p ≠ ∅) :
    smPart p - 1 ∈ minColMarks p := by
  have hne : toHorizontalBlocks p ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hp
  refine Finset.mem_filter.mpr ⟨?_, Nat.sub_lt (smPart_pos_iff.mpr hp) Nat.one_pos⟩
  rw [← lastBlock_len_eq_smPart hp]
  exact (markedPartitionBlocksEquiv p).colMarks_corner _ (List.getLast_mem hne)

lemma minColMarks_lt_smPart {p : MarkedPartition} {c : ℕ} (hc : c ∈ minColMarks p) :
    c < smPart p :=
  (Finset.mem_filter.mp hc).2

lemma minColMarks_phi_eq_of_lt {p₁ p₂ : MarkedPartition}
    (hp₁ : p₁ ≠ ∅) (hp₂ : p₂ ≠ ∅) (hlt : smPart p₁ < smPart p₂) :
    minColMarks (phi p₁ p₂) = minColMarks p₁ ∪ p₂.colMarks.filter (· < smPart p₁) := by
  rw [minColMarks_def, smPart_phi_eq_min hp₁ hp₂, min_eq_left hlt.le, colMarks_phi]
  ext c
  simp only [Finset.mem_filter, Finset.mem_union, minColMarks_def]
  tauto

lemma corners_lt_sdiff_erase {q : MarkedPartition} {m : ℕ} {S : Finset ℕ}
    (hq : q ≠ ∅) (hm : m < smPart q) (hS : ∀ c ∈ S, c < m) :
    ∀ b ∈ toHorizontalBlocks q, b.len - 1 ∈ q.colMarks \ S := by
  intro b hb
  have hsm_le := smPart_le_of_mem_toHorizontalBlocks hq hb
  have hcor : b.len - 1 ∈ q.colMarks := (markedPartitionBlocksEquiv q).colMarks_corner b hb
  have hnot : m ≤ b.len - 1 := by omega
  exact Finset.mem_sdiff.mpr ⟨hcor, fun hs ↦ absurd (hS _ hs) (not_lt_of_ge hnot)⟩

lemma mpType_eraseColMarks_of_lt {q : MarkedPartition} {S : Finset ℕ}
    (hq : q ≠ ∅) (hS : ∀ c ∈ S, c < smPart q)
    (hcor : ∀ b ∈ toHorizontalBlocks q, b.len - 1 ∈ q.colMarks \ S) :
    mpType (eraseColMarks q S hcor) =
      szSnoc (admissibleInit (mpType q)) (admissibleLastPos (mpType q))
        (admissibleTrailingZeros (mpType q) - (q.colMarks ∩ S).card) := by
  have hq' : eraseColMarks q S hcor ≠ ∅ := by
    intro h0
    have := congrArg toHorizontalBlocks h0
    rw [toHorizontalBlocks_eraseColMarks, toHorizontalBlocks_empty, toHorizontalBlocks_eq_nil_iff]
      at this
    exact hq this
  have hdrop : dropMinBlock (eraseColMarks q S hcor) = dropMinBlock q :=
    dropMinBlock_eraseColMarks q S hcor hS
  have hinit : admissibleInit (mpType (eraseColMarks q S hcor)) = admissibleInit (mpType q) := by
    rw [← mpType_dropMinBlock hq', hdrop, mpType_dropMinBlock hq]
  have hlast : admissibleLastPos (mpType (eraseColMarks q S hcor)) =
      admissibleLastPos (mpType q) := by
    have hne : toHorizontalBlocks q ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hq
    have hne' : toHorizontalBlocks (eraseColMarks q S hcor) ≠ [] :=
      mt toHorizontalBlocks_eq_nil_iff.mp hq'
    rw [← minBlock_rowMarks_card_of_mpType hq', ← minBlock_rowMarks_card_of_mpType hq]
    have hbl : (toHorizontalBlocks (eraseColMarks q S hcor)).getLast hne' =
        (toHorizontalBlocks q).getLast hne := by
      congr 1; exact toHorizontalBlocks_eraseColMarks q S hcor
    rw [hbl]
  have hmincol : minColMarks (eraseColMarks q S hcor) = minColMarks q \ S := by
    rw [minColMarks_def, minColMarks_def, smPart_eraseColMarks, colMarks_eraseColMarks]
    ext c; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hS_sub : q.colMarks ∩ S ⊆ minColMarks q := fun c hc ↦ by
    rcases Finset.mem_inter.mp hc with ⟨hcq, hcS⟩
    exact Finset.mem_filter.mpr ⟨hcq, hS c hcS⟩
  have hmin_inter : minColMarks q ∩ S = q.colMarks ∩ S := by
    ext c; simp only [Finset.mem_inter, minColMarks_def, Finset.mem_filter]
    exact ⟨fun ⟨⟨hcq, _⟩, hcS⟩ ↦ ⟨hcq, hcS⟩, fun ⟨hcq, hcS⟩ ↦ ⟨⟨hcq, hS c hcS⟩, hcS⟩⟩
  have hcard_eq : (minColMarks (eraseColMarks q S hcor)).card =
      (minColMarks q).card - (q.colMarks ∩ S).card := by
    have hcs := Finset.card_sdiff_add_card_inter (minColMarks q) S
    rw [hmin_inter] at hcs
    rw [hmincol]
    omega
  have htz : admissibleTrailingZeros (mpType (eraseColMarks q S hcor)) =
      admissibleTrailingZeros (mpType q) - (q.colMarks ∩ S).card := by
    have hc1 := minColMarks_card_of_mpType hq'
    have hc2 := minColMarks_card_of_mpType hq
    have hle : (q.colMarks ∩ S).card + 1 ≤ (minColMarks q).card := by
      have hcor_sm : smPart q - 1 ∈ minColMarks q := sm_sub_one_mem_minColMarks hq
      have hnot_sm : smPart q - 1 ∉ q.colMarks ∩ S := fun hmem ↦ by
        have hb : (toHorizontalBlocks q).getLast (mt toHorizontalBlocks_eq_nil_iff.mp hq) ∈
            toHorizontalBlocks q := List.getLast_mem _
        have hc := hcor _ hb
        rw [lastBlock_len_eq_smPart hq] at hc
        exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_inter.mp hmem).2
      have hsub_er : q.colMarks ∩ S ⊆ (minColMarks q).erase (smPart q - 1) :=
        Finset.subset_erase.mpr ⟨hS_sub, hnot_sm⟩
      have hcard_er := Finset.card_le_card hsub_er
      rw [Finset.card_erase_of_mem hcor_sm] at hcard_er
      omega
    omega
  rw [eq_szSnoc_admissibleInit (isAdmissibleSZWord_mpType _)
    (fun h0 ↦ hq' (mpType_eq_one_iff.mp h0)), hinit, hlast, htz]

lemma dropMinBlock_phi_of_lt {p₁ p₂ : MarkedPartition}
    (hp₁ : p₁ ≠ ∅) (hp₂ : p₂ ≠ ∅) (hlt : smPart p₁ < smPart p₂) :
    let S := p₂.colMarks.filter (· < smPart p₁)
    let hcor : ∀ b ∈ toHorizontalBlocks p₂, b.len - 1 ∈ p₂.colMarks \ S :=
      corners_lt_sdiff_erase hp₂ hlt fun _ h ↦ (Finset.mem_filter.mp h).2
    dropMinBlock (phi p₁ p₂) = phi (dropMinBlock p₁) (eraseColMarks p₂ S hcor) := by
  intro S hcor
  have hne₁ : toHorizontalBlocks p₁ ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hp₁
  let b₁ := (toHorizontalBlocks p₁).getLast hne₁
  have hb₁_len : b₁.len = smPart p₁ := lastBlock_len_eq_smPart hp₁
  have happ₁ : (toHorizontalBlocks p₁).dropLast ++ [b₁] = toHorizontalBlocks p₁ :=
    List.dropLast_append_getLast hne₁
  have hgt₁ : ∀ b ∈ (toHorizontalBlocks p₁).dropLast, b₁.len < b.len := fun b hb ↦ by
    rw [hb₁_len]; exact blocks_mem_gt_smPart hb
  have hgt₂ : ∀ b ∈ toHorizontalBlocks p₂, b₁.len < b.len := fun b hb ↦ by
    have hsm_le := smPart_le_of_mem_toHorizontalBlocks hp₂ hb
    omega
  apply markedPartitionBlocksEquiv.injective
  refine MarkedPartitionBlockData.ext ?_ ?_
  · change toHorizontalBlocks (dropMinBlock (phi p₁ p₂)) =
      toHorizontalBlocks (phi (dropMinBlock p₁) (eraseColMarks p₂ S hcor))
    rw [toHorizontalBlocks_dropMinBlock, toHorizontalBlocks_phi, toHorizontalBlocks_phi,
      toHorizontalBlocks_dropMinBlock, toHorizontalBlocks_eraseColMarks]
    conv_lhs =>
      rw [← happ₁, mergeHorizontalBlocks_append_singleton_left _ _ b₁ hgt₁ hgt₂,
        List.dropLast_concat]
  · change (dropMinBlock (phi p₁ p₂)).colMarks =
      (phi (dropMinBlock p₁) (eraseColMarks p₂ S hcor)).colMarks
    rw [colMarks_dropMinBlock, colMarks_phi, colMarks_phi, colMarks_dropMinBlock,
      colMarks_eraseColMarks, smPart_phi_eq_min hp₁ hp₂, min_eq_left hlt.le]
    ext c
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, S]
    by_cases h1 : c ∈ p₁.colMarks <;> by_cases h2 : c ∈ p₂.colMarks <;>
      by_cases hc : c < smPart p₁ <;> simp [h1, h2, hc] <;> omega

lemma dropMinBlock_phi_of_gt {p₁ p₂ : MarkedPartition}
    (hp₁ : p₁ ≠ ∅) (hp₂ : p₂ ≠ ∅) (hlt : smPart p₂ < smPart p₁) :
    let S := p₁.colMarks.filter (· < smPart p₂)
    let hcor : ∀ b ∈ toHorizontalBlocks p₁, b.len - 1 ∈ p₁.colMarks \ S :=
      corners_lt_sdiff_erase hp₁ hlt fun _ h ↦ (Finset.mem_filter.mp h).2
    dropMinBlock (phi p₁ p₂) = phi (eraseColMarks p₁ S hcor) (dropMinBlock p₂) := by
  intro S hcor
  have hne₂ : toHorizontalBlocks p₂ ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hp₂
  let b₂ := (toHorizontalBlocks p₂).getLast hne₂
  have hb₂_len : b₂.len = smPart p₂ := lastBlock_len_eq_smPart hp₂
  have happ₂ : (toHorizontalBlocks p₂).dropLast ++ [b₂] = toHorizontalBlocks p₂ :=
    List.dropLast_append_getLast hne₂
  have hgt₂ : ∀ b ∈ (toHorizontalBlocks p₂).dropLast, b₂.len < b.len := fun b hb ↦ by
    rw [hb₂_len]; exact blocks_mem_gt_smPart hb
  have hgt₁ : ∀ b ∈ toHorizontalBlocks p₁, b₂.len < b.len := fun b hb ↦ by
    have hsm_le := smPart_le_of_mem_toHorizontalBlocks hp₁ hb
    omega
  apply markedPartitionBlocksEquiv.injective
  refine MarkedPartitionBlockData.ext ?_ ?_
  · change toHorizontalBlocks (dropMinBlock (phi p₁ p₂)) =
      toHorizontalBlocks (phi (eraseColMarks p₁ S hcor) (dropMinBlock p₂))
    rw [toHorizontalBlocks_dropMinBlock, toHorizontalBlocks_phi, toHorizontalBlocks_phi,
      toHorizontalBlocks_dropMinBlock, toHorizontalBlocks_eraseColMarks]
    conv_lhs =>
      rw [← happ₂, mergeHorizontalBlocks_append_singleton_right _ _ b₂ hgt₁ hgt₂,
        List.dropLast_concat]
  · change (dropMinBlock (phi p₁ p₂)).colMarks =
      (phi (eraseColMarks p₁ S hcor) (dropMinBlock p₂)).colMarks
    rw [colMarks_dropMinBlock, colMarks_phi, colMarks_phi, colMarks_dropMinBlock,
      colMarks_eraseColMarks, smPart_phi_eq_min hp₁ hp₂, min_eq_right hlt.le]
    ext c
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, S]
    by_cases h1 : c ∈ p₁.colMarks <;> by_cases h2 : c ∈ p₂.colMarks <;>
      by_cases hc : c < smPart p₂ <;> simp [h1, h2, hc] <;> omega

lemma dropMinBlock_phi_of_eq {p₁ p₂ : MarkedPartition}
    (hp₁ : p₁ ≠ ∅) (hp₂ : p₂ ≠ ∅) (heq : smPart p₁ = smPart p₂) :
    dropMinBlock (phi p₁ p₂) = phi (dropMinBlock p₁) (dropMinBlock p₂) := by
  have hne₁ : toHorizontalBlocks p₁ ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hp₁
  have hne₂ : toHorizontalBlocks p₂ ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hp₂
  let b₁ := (toHorizontalBlocks p₁).getLast hne₁
  let b₂ := (toHorizontalBlocks p₂).getLast hne₂
  have hb₁_len : b₁.len = smPart p₁ := lastBlock_len_eq_smPart hp₁
  have hb₂_len : b₂.len = smPart p₂ := lastBlock_len_eq_smPart hp₂
  have happ₁ : (toHorizontalBlocks p₁).dropLast ++ [b₁] = toHorizontalBlocks p₁ :=
    List.dropLast_append_getLast hne₁
  have happ₂ : (toHorizontalBlocks p₂).dropLast ++ [b₂] = toHorizontalBlocks p₂ :=
    List.dropLast_append_getLast hne₂
  have hgt₁ : ∀ b ∈ (toHorizontalBlocks p₁).dropLast, b₁.len < b.len := fun b hb ↦ by
    rw [hb₁_len]; exact blocks_mem_gt_smPart hb
  have hgt₂ : ∀ b ∈ (toHorizontalBlocks p₂).dropLast, b₂.len < b.len := fun b hb ↦ by
    rw [hb₂_len]; exact blocks_mem_gt_smPart hb
  apply markedPartitionBlocksEquiv.injective
  refine MarkedPartitionBlockData.ext ?_ ?_
  · change toHorizontalBlocks (dropMinBlock (phi p₁ p₂)) =
      toHorizontalBlocks (phi (dropMinBlock p₁) (dropMinBlock p₂))
    rw [toHorizontalBlocks_dropMinBlock, toHorizontalBlocks_phi, toHorizontalBlocks_phi,
      toHorizontalBlocks_dropMinBlock, toHorizontalBlocks_dropMinBlock]
    conv_lhs =>
      rw [← happ₁, ← happ₂,
        mergeHorizontalBlocks_append_singleton_both _ _ b₁ b₂ hgt₁ hgt₂
          (by rw [hb₁_len, hb₂_len, heq]),
        List.dropLast_concat]
  · change (dropMinBlock (phi p₁ p₂)).colMarks =
      (phi (dropMinBlock p₁) (dropMinBlock p₂)).colMarks
    rw [colMarks_dropMinBlock, colMarks_phi, colMarks_phi, colMarks_dropMinBlock,
      colMarks_dropMinBlock, smPart_phi_eq_min hp₁ hp₂, heq, min_self]
    ext c
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto

lemma glueEqualWidthBlocks_inj_of_card (b₃ : HorizontalBlock) {j₁ j₂ : ℕ}
    (hj₁ : 0 < j₁) (b₁ b₂ : HorizontalBlock)
    (hl₁ : b₁.len = b₃.len) (hl₂ : b₂.len = b₃.len)
    (hc₁ : b₁.rowMarks.card = j₁) (hc₂ : b₂.rowMarks.card = j₂)
    (hglue : glueEqualWidthBlocks b₁ b₂ = b₃) :
    ∃ (h₁ : 0 < b₁.height) (hlt : b₁.height < b₃.height),
      b₁.height = (b₃.rowMarks.sort (· ≤ ·))[j₁ - 1]'(by
        have hcards : b₃.rowMarks.card = j₁ + j₂ := by
          rw [← hglue, glueEqualWidthBlocks_rowMarks, Finset.card_union_of_disjoint, hc₁,
            card_shiftFinset, hc₂]
          rw [Finset.disjoint_left]
          intro r hr₁ hr₂
          rcases mem_shiftFinset.mp hr₂ with ⟨_, _, rfl⟩
          exact absurd (b₁.rowMarks_lt _ hr₁) (by omega)
        rw [Finset.length_sort]; omega) + 1 ∧
      b₁ = { len := b₃.len
             height := b₁.height
             rowMarks := b₃.rowMarks.filter (· < b₁.height)
             len_pos := b₃.len_pos
             height_pos := h₁
             rowMarks_lt := fun _ h ↦ (Finset.mem_filter.mp h).2
             bottom_mem := Finset.mem_filter.mpr ⟨by
               rw [← hglue]
               exact Finset.mem_union_left _ b₁.bottom_mem, Nat.sub_lt h₁ Nat.one_pos⟩ } ∧
      b₂ = { len := b₃.len
             height := b₃.height - b₁.height
             rowMarks := unshiftFinset b₁.height b₃.rowMarks
             len_pos := b₃.len_pos
             height_pos := Nat.sub_pos_of_lt hlt
             rowMarks_lt := fun _ h ↦ by
               have := b₃.rowMarks_lt _ (mem_unshiftFinset.mp h); omega
             bottom_mem := mem_unshiftFinset.mpr (by
               have hsub : b₁.height + (b₃.height - b₁.height - 1) = b₃.height - 1 := by omega
               rw [hsub]; exact b₃.bottom_mem) } := by
  have hht : b₁.height + b₂.height = b₃.height := by
    have := congrArg HorizontalBlock.height hglue
    rwa [glueEqualWidthBlocks_height] at this
  have hrm : b₁.rowMarks ∪ shiftFinset b₁.height b₂.rowMarks = b₃.rowMarks := by
    have := congrArg HorizontalBlock.rowMarks hglue
    rwa [glueEqualWidthBlocks_rowMarks] at this
  have hlt : b₁.height < b₃.height := by have := b₂.height_pos; omega
  have hfilt : b₃.rowMarks.filter (· < b₁.height) = b₁.rowMarks := by
    rw [← hrm]; ext r
    simp only [Finset.mem_filter, Finset.mem_union, mem_shiftFinset]
    refine ⟨?_, fun hr ↦ ⟨Or.inl hr, b₁.rowMarks_lt r hr⟩⟩
    rintro ⟨hr | ⟨y, _, rfl⟩, hlt_r⟩
    · exact hr
    · omega
  have hunshift : unshiftFinset b₁.height b₃.rowMarks = b₂.rowMarks := by
    rw [← hrm]; ext r
    simp only [mem_unshiftFinset, Finset.mem_union, mem_shiftFinset]
    refine ⟨?_, fun hr ↦ Or.inr ⟨r, hr, rfl⟩⟩
    rintro (hr | ⟨y, hy, heq⟩)
    · exact absurd (b₁.rowMarks_lt _ hr) (by omega)
    · exact Nat.add_left_cancel heq ▸ hy
  have hsort_eq : b₃.rowMarks.sort (· ≤ ·) =
      b₁.rowMarks.sort (· ≤ ·) ++ (shiftFinset b₁.height b₂.rowMarks).sort (· ≤ ·) := by
    have hdisj : Disjoint b₁.rowMarks (shiftFinset b₁.height b₂.rowMarks) := by
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      rcases mem_shiftFinset.mp hr₂ with ⟨_, _, rfl⟩
      exact absurd (b₁.rowMarks_lt _ hr₁) (by omega)
    have hpw1 : (b₃.rowMarks.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hpw2 : (b₁.rowMarks.sort (· ≤ ·) ++
        (shiftFinset b₁.height b₂.rowMarks).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
      List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _,
        fun x hx y hy ↦ by
          rw [Finset.mem_sort] at hx hy
          rcases mem_shiftFinset.mp hy with ⟨z, _, rfl⟩
          exact le_of_lt (lt_of_lt_of_le (b₁.rowMarks_lt _ hx) (Nat.le_add_right _ _))⟩
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2) hpw1 hpw2 ?_
    rw [List.perm_iff_count]
    intro a
    by_cases ha : a ∈ b₃.rowMarks
    · rw [List.count_eq_one_of_mem (Finset.sort_nodup _ _) ((Finset.mem_sort _).mpr ha),
        List.count_append]
      rw [← hrm, Finset.mem_union] at ha
      rcases ha with ha₁ | ha₂
      · have hn₂ : a ∉ shiftFinset b₁.height b₂.rowMarks := Finset.disjoint_left.mp hdisj ha₁
        rw [List.count_eq_one_of_mem (Finset.sort_nodup _ _) ((Finset.mem_sort _).mpr ha₁),
          List.count_eq_zero.mpr (by rwa [Finset.mem_sort])]
      · have hn₁ : a ∉ b₁.rowMarks := Finset.disjoint_right.mp hdisj ha₂
        rw [List.count_eq_zero.mpr (by rwa [Finset.mem_sort]),
          List.count_eq_one_of_mem (Finset.sort_nodup _ _) ((Finset.mem_sort _).mpr ha₂)]
    · have hn₁ : a ∉ b₁.rowMarks := fun h ↦ ha (hrm ▸ Finset.mem_union_left _ h)
      have hn₂ : a ∉ shiftFinset b₁.height b₂.rowMarks :=
        fun h ↦ ha (hrm ▸ Finset.mem_union_right _ h)
      rw [List.count_eq_zero.mpr (by rwa [Finset.mem_sort]), List.count_append,
        List.count_eq_zero.mpr (by rwa [Finset.mem_sort]),
        List.count_eq_zero.mpr (by rwa [Finset.mem_sort])]
  have hlen_s₁ : (b₁.rowMarks.sort (· ≤ ·)).length = j₁ := by
    rw [Finset.length_sort, hc₁]
  have hlast_eq : (b₁.rowMarks.sort (· ≤ ·))[j₁ - 1]'(by rw [hlen_s₁]; omega) = b₁.height - 1 := by
    have hlast_mem : (b₁.rowMarks.sort (· ≤ ·))[j₁ - 1]'(by rw [hlen_s₁]; omega) ∈ b₁.rowMarks := by
      rw [← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
    have hle1 : (b₁.rowMarks.sort (· ≤ ·))[j₁ - 1]'(by rw [hlen_s₁]; omega) ≤ b₁.height - 1 := by
      have := b₁.rowMarks_lt _ hlast_mem; omega
    have hle2 : b₁.height - 1 ≤ (b₁.rowMarks.sort (· ≤ ·))[j₁ - 1]'(by rw [hlen_s₁]; omega) := by
      have hmem : b₁.height - 1 ∈ b₁.rowMarks.sort (· ≤ ·) :=
        (Finset.mem_sort _).mpr b₁.bottom_mem
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hmem
      rw [← hieq]
      rcases eq_or_lt_of_le (show i ≤ j₁ - 1 by rw [hlen_s₁] at hi; omega) with rfl | hlt_i
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp (Finset.pairwise_sort _ _)) i (j₁ - 1) hi
          (by rw [hlen_s₁]; omega) hlt_i
    omega
  have hcards_b3 : b₃.rowMarks.card = j₁ + j₂ := by
    rw [← hglue, glueEqualWidthBlocks_rowMarks, Finset.card_union_of_disjoint, hc₁,
      card_shiftFinset, hc₂]
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rcases mem_shiftFinset.mp hr₂ with ⟨_, _, rfl⟩
    exact absurd (b₁.rowMarks_lt _ hr₁) (by omega)
  have hh₁_eq : b₁.height = (b₃.rowMarks.sort (· ≤ ·))[j₁ - 1]'(by
      rw [Finset.length_sort, hcards_b3]; omega) + 1 := by
    have hget : (b₃.rowMarks.sort (· ≤ ·))[j₁ - 1]'(by
        rw [Finset.length_sort, hcards_b3]; omega) =
        (b₁.rowMarks.sort (· ≤ ·))[j₁ - 1]'(by rw [hlen_s₁]; omega) := by
      simp_rw [hsort_eq]
      exact List.getElem_append_left (by rw [hlen_s₁]; omega)
    rw [hget, hlast_eq]
    exact (Nat.sub_add_cancel b₁.height_pos).symm
  refine ⟨b₁.height_pos, hlt, hh₁_eq, ?_, ?_⟩
  · exact HorizontalBlock.ext hl₁ rfl hfilt.symm
  · have hht₂ : b₂.height = b₃.height - b₁.height := by omega
    exact HorizontalBlock.ext hl₂ hht₂ hunshift.symm

lemma exists_glueEqualWidthBlocks_of_card {b₃ : HorizontalBlock} {j₁ j₂ : ℕ}
    (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) (hcard : b₃.rowMarks.card = j₁ + j₂) :
    ∃ b₁ b₂ : HorizontalBlock,
      b₁.len = b₃.len ∧ b₂.len = b₃.len ∧
      b₁.rowMarks.card = j₁ ∧ b₂.rowMarks.card = j₂ ∧
      glueEqualWidthBlocks b₁ b₂ = b₃ := by
  have hlen_sort : (b₃.rowMarks.sort (· ≤ ·)).length = j₁ + j₂ := by
    rw [Finset.length_sort, hcard]
  let h₁ : ℕ := (b₃.rowMarks.sort (· ≤ ·))[j₁ - 1]'(by omega) + 1
  have h1_mem : h₁ - 1 ∈ b₃.rowMarks := by
    rw [show h₁ - 1 = (b₃.rowMarks.sort (· ≤ ·))[j₁ - 1]'(by omega) by omega,
      ← Finset.mem_sort (· ≤ ·)]
    exact List.getElem_mem _
  have hh₁_lt : h₁ < b₃.height := by
    have hpw : (b₃.rowMarks.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
    have h_last_lt : (b₃.rowMarks.sort (· ≤ ·))[j₁ - 1]'(by omega) <
        (b₃.rowMarks.sort (· ≤ ·))[j₁]'(by omega) :=
      (List.pairwise_iff_getElem.mp hpw) (j₁ - 1) j₁ (by omega) (by omega) (by omega)
    have hj₁_mem : (b₃.rowMarks.sort (· ≤ ·))[j₁]'(by omega) ∈ b₃.rowMarks := by
      rw [← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
    have hlt_h := b₃.rowMarks_lt _ hj₁_mem
    omega
  have hh₁_pos : 0 < h₁ := Nat.succ_pos _
  have hh₂_pos : 0 < b₃.height - h₁ := Nat.sub_pos_of_lt hh₁_lt
  let b₁ : HorizontalBlock :=
    { len := b₃.len
      height := h₁
      rowMarks := b₃.rowMarks.filter (· < h₁)
      len_pos := b₃.len_pos
      height_pos := hh₁_pos
      rowMarks_lt := fun _ h ↦ (Finset.mem_filter.mp h).2
      bottom_mem := Finset.mem_filter.mpr ⟨h1_mem, Nat.sub_lt hh₁_pos Nat.one_pos⟩ }
  let b₂ : HorizontalBlock :=
    { len := b₃.len
      height := b₃.height - h₁
      rowMarks := unshiftFinset h₁ b₃.rowMarks
      len_pos := b₃.len_pos
      height_pos := hh₂_pos
      rowMarks_lt := fun _ h ↦ by have := b₃.rowMarks_lt _ (mem_unshiftFinset.mp h); omega
      bottom_mem := mem_unshiftFinset.mpr (by
        have hsub : h₁ + (b₃.height - h₁ - 1) = b₃.height - 1 := by omega
        rw [hsub]; exact b₃.bottom_mem) }
  have hc₁ : b₁.rowMarks.card = j₁ := by
    have hsub_eq : b₃.rowMarks.filter (· < h₁) =
        ((b₃.rowMarks.sort (· ≤ ·)).take j₁).toFinset := by
      ext r
      simp only [Finset.mem_filter, List.mem_toFinset]
      have hpw : (b₃.rowMarks.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
      refine ⟨?_, ?_⟩
      · rintro ⟨hr, hrlt⟩
        have hr_mem : r ∈ b₃.rowMarks.sort (· ≤ ·) := (Finset.mem_sort _).mpr hr
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr_mem
        have hilt : i < j₁ := by
          by_contra hge
          have hj1_le : j₁ - 1 ≤ i := by omega
          rcases eq_or_lt_of_le hj1_le with heq | hlt_i
          · have helem : (b₃.rowMarks.sort (· ≤ ·))[j₁ - 1]'(by omega) =
                (b₃.rowMarks.sort (· ≤ ·))[i]'hi := by simp_rw [heq]
            omega
          · have hlt' := (List.pairwise_iff_getElem.mp hpw) (j₁ - 1) i (by omega) hi hlt_i
            omega
        exact List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩
      · intro hr
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
        have hi' : i < (b₃.rowMarks.sort (· ≤ ·)).length := by
          rw [List.length_take] at hi; omega
        have hi_j : i < j₁ := by rw [List.length_take] at hi; omega
        rw [List.getElem_take]
        have hr_in : (b₃.rowMarks.sort (· ≤ ·))[i]'hi' ∈ b₃.rowMarks := by
          rw [← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
        refine ⟨hr_in, ?_⟩
        rcases eq_or_lt_of_le (show i ≤ j₁ - 1 by omega) with rfl | hlt_i
        · omega
        · have hlt' := (List.pairwise_iff_getElem.mp hpw) i (j₁ - 1) hi' (by omega) hlt_i
          omega
    change (b₃.rowMarks.filter (· < h₁)).card = j₁
    have hnodup_take : ((b₃.rowMarks.sort (· ≤ ·)).take j₁).Nodup :=
      (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)
    rw [hsub_eq, List.toFinset_card_of_nodup hnodup_take, List.length_take]
    omega
  have hc₂ : b₂.rowMarks.card = j₂ := by
    have hdisj : Disjoint (b₃.rowMarks.filter (· < h₁)) (shiftFinset h₁ b₂.rowMarks) := by
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      rcases mem_shiftFinset.mp hr₂ with ⟨_, _, rfl⟩
      exact absurd (Finset.mem_filter.mp hr₁).2 (by omega)
    have hU := filter_lt_union_shift_unshift h₁ b₃.rowMarks
    have hcard_u := congrArg Finset.card hU
    rw [Finset.card_union_of_disjoint hdisj, card_shiftFinset] at hcard_u
    change b₁.rowMarks.card + b₂.rowMarks.card = b₃.rowMarks.card at hcard_u
    omega
  refine ⟨b₁, b₂, rfl, rfl, hc₁, hc₂, ?_⟩
  have hht_eq : b₁.height + b₂.height = b₃.height := by
    change h₁ + (b₃.height - h₁) = b₃.height; omega
  refine HorizontalBlock.ext rfl (by rw [glueEqualWidthBlocks_height, hht_eq]) ?_
  exact filter_lt_union_shift_unshift h₁ b₃.rowMarks

/-- Constructively append a minimal horizontal block `b'` of width `smPart p` and minimal-block
column markings `C_min` to a prefix partition `p'`. -/
def appendBlockToMP (p' : MarkedPartition) (b' : HorizontalBlock) {m : ℕ}
    (hb'_len : b'.len = m) (hgt : ∀ b ∈ toHorizontalBlocks p', m < b.len)
    (C_min : Finset ℕ) (hC_lt : ∀ c ∈ C_min, c < m) (hsm_in : m - 1 ∈ C_min) :
    MarkedPartition :=
  markedPartitionOfBlocks
    { blocks := toHorizontalBlocks p' ++ [b']
      colMarks := p'.colMarks ∪ C_min
      chain_len := by
        rw [isChain_len_iff_pairwise, List.pairwise_append]
        refine ⟨(isChain_len_iff_pairwise _).mp (chain_len_toHorizontalBlocks p'),
          List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
        rw [List.mem_singleton] at hb; subst hb; rw [hb'_len]; exact hgt a ha
      colMarks_lt := fun c hc ↦ by
        have htop_ge : m ≤ blocksTopWidth (toHorizontalBlocks p' ++ [b']) := by
          cases hbl : toHorizontalBlocks p' with
          | nil => simp [blocksTopWidth_cons, hb'_len]
          | cons a as =>
            rw [List.cons_append, blocksTopWidth_cons]
            exact le_of_lt (hgt a (by rw [hbl]; exact List.mem_cons_self))
        rcases Finset.mem_union.mp hc with hc' | hc'
        · have hlt := (markedPartitionBlocksEquiv p').colMarks_lt c hc'
          change c < blocksTopWidth (toHorizontalBlocks p') at hlt
          cases hbl : toHorizontalBlocks p' with
          | nil => rw [hbl, blocksTopWidth_nil] at hlt; omega
          | cons a as => rw [hbl, blocksTopWidth_cons] at hlt; simpa [hbl] using hlt
        · exact lt_of_lt_of_le (hC_lt c hc') htop_ge
      colMarks_corner := fun b hb ↦ by
        rcases List.mem_append.mp hb with hb1 | hb2
        · exact Finset.mem_union_left _ ((markedPartitionBlocksEquiv p').colMarks_corner b hb1)
        · rw [List.mem_singleton] at hb2; subst hb2; rw [hb'_len]
          exact Finset.mem_union_right _ hsm_in }

lemma appendBlockToMP_spec (p' : MarkedPartition) (b' : HorizontalBlock) {m : ℕ}
    (hb'_len : b'.len = m) (hgt : ∀ b ∈ toHorizontalBlocks p', m < b.len)
    (hcol_ge : ∀ c ∈ p'.colMarks, m ≤ c)
    (C_min : Finset ℕ) (hC_lt : ∀ c ∈ C_min, c < m) (hsm_in : m - 1 ∈ C_min) :
    let res := appendBlockToMP p' b' hb'_len hgt C_min hC_lt hsm_in
    toHorizontalBlocks res = toHorizontalBlocks p' ++ [b'] ∧
    res.colMarks = p'.colMarks ∪ C_min ∧
    res ≠ ∅ ∧
    smPart res = m ∧
    dropMinBlock res = p' ∧
    minColMarks res = C_min := by
  intro res
  have hbl : toHorizontalBlocks res = toHorizontalBlocks p' ++ [b'] :=
    toHorizontalBlocks_markedPartitionOfBlocks _
  have hcol : res.colMarks = p'.colMarks ∪ C_min := rfl
  have hne : res ≠ ∅ := fun h0 ↦
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      (hbl ▸ toHorizontalBlocks_empty ▸ congrArg toHorizontalBlocks h0)
  have hsm : smPart res = m := by
    rw [smPart_def, hbl, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hb'_len
  have hdrop : dropMinBlock res = p' := by
    apply markedPartitionBlocksEquiv.injective
    refine MarkedPartitionBlockData.ext ?_ ?_
    · change toHorizontalBlocks (dropMinBlock res) = toHorizontalBlocks p'
      rw [toHorizontalBlocks_dropMinBlock, hbl, List.dropLast_concat]
    · change (dropMinBlock res).colMarks = p'.colMarks
      rw [colMarks_dropMinBlock, hsm, hcol]
      ext c; simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hc, hge⟩ ↦ hc.elim id (fun hc' ↦ absurd (hC_lt c hc') (not_lt_of_ge hge)),
        fun hc ↦ ⟨Or.inl hc, hcol_ge c hc⟩⟩
  have hmin : minColMarks res = C_min := by
    rw [minColMarks_def, hsm, hcol]
    ext c; simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hc, hlt⟩ ↦ hc.elim (fun hc' ↦ absurd hlt (not_lt_of_ge (hcol_ge c hc'))) id,
      fun hc ↦ ⟨Or.inr hc, hC_lt c hc⟩⟩
  exact ⟨hbl, hcol, hne, hsm, hdrop, hmin⟩

lemma mpType_appendBlockToMP (p' : MarkedPartition) (b' : HorizontalBlock) {m : ℕ}
    (hb'_len : b'.len = m) (hgt : ∀ b ∈ toHorizontalBlocks p', m < b.len)
    (hcol_ge : ∀ c ∈ p'.colMarks, m ≤ c)
    (C_min : Finset ℕ) (hC_lt : ∀ c ∈ C_min, c < m) (hsm_in : m - 1 ∈ C_min) :
    mpType (appendBlockToMP p' b' hb'_len hgt C_min hC_lt hsm_in) =
      szSnoc (mpType p') b'.rowMarks.card (C_min.card - 1) := by
  have hs := appendBlockToMP_spec p' b' hb'_len hgt hcol_ge C_min hC_lt hsm_in
  set res := appendBlockToMP p' b' hb'_len hgt C_min hC_lt hsm_in
  have h1 := mpType_dropMinBlock_minBlock hs.2.2.1
  have hgl : (toHorizontalBlocks res).getLast? = some b' := by
    rw [hs.1, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  have hmwb : mpWordBlocks (minBlock res) =
      [(⟨b'.rowMarks.card, b'.card_rowMarks_pos⟩, C_min.card - 1)] := by
    rw [mpWordBlocks_def, toHorizontalBlocks_minBlock, hgl, colMarks_minBlock,
      mpWordBlocksAux_cons, mpWordBlocksAux_nil, blocksTopWidth_nil, hs.2.2.2.2.2]
    refine List.cons_eq_cons.mpr ⟨Prod.ext rfl ?_, rfl⟩
    have hfilt : C_min.filter (fun j ↦ j < b'.len) = C_min :=
      Finset.filter_true_of_mem fun c hc ↦ hb'_len ▸ hC_lt c hc
    exact congrArg (fun S : Finset ℕ ↦ S.card - 1) (by simpa using hfilt)
  rw [hs.2.2.2.2.1, hmwb] at h1
  exact h1

/-- Constructively extend `q` with extra column markings `C_add` strictly below `smPart q`. -/
def addMinColMarks (q : MarkedPartition) (hq : q ≠ ∅) {m : ℕ} (hm_lt : m < smPart q)
    (C_add : Finset ℕ) (hC_add_lt : ∀ c ∈ C_add, c < m) : MarkedPartition :=
  markedPartitionOfBlocks
    { blocks := toHorizontalBlocks q
      colMarks := q.colMarks ∪ C_add
      chain_len := chain_len_toHorizontalBlocks q
      colMarks_lt := fun c hc ↦ by
        have hne_q : toHorizontalBlocks q ≠ [] := mt toHorizontalBlocks_eq_nil_iff.mp hq
        have htop_ge : smPart q ≤ blocksTopWidth (toHorizontalBlocks q) := by
          cases hbl : toHorizontalBlocks q with
          | nil => exact absurd hbl hne_q
          | cons a as =>
            exact smPart_le_of_mem_toHorizontalBlocks hq (by rw [hbl]; exact List.mem_cons_self)
        rcases Finset.mem_union.mp hc with hcq | hca
        · exact (markedPartitionBlocksEquiv q).colMarks_lt c hcq
        · exact lt_of_lt_of_le (lt_trans (hC_add_lt c hca) hm_lt) htop_ge
      colMarks_corner := fun b hb ↦
        Finset.mem_union_left _ ((markedPartitionBlocksEquiv q).colMarks_corner b hb) }

lemma addMinColMarks_spec (q : MarkedPartition) (hq : q ≠ ∅) {m : ℕ} (hm_lt : m < smPart q)
    (C_add : Finset ℕ) (hC_add_lt : ∀ c ∈ C_add, c < m) :
    let q_ext := addMinColMarks q hq hm_lt C_add hC_add_lt
    toHorizontalBlocks q_ext = toHorizontalBlocks q ∧
    q_ext.colMarks = q.colMarks ∪ C_add ∧
    q_ext ≠ ∅ ∧
    smPart q_ext = smPart q ∧
    dropMinBlock q_ext = dropMinBlock q := by
  intro q_ext
  have hbl : toHorizontalBlocks q_ext = toHorizontalBlocks q :=
    toHorizontalBlocks_markedPartitionOfBlocks _
  have hne : q_ext ≠ ∅ := fun h0 ↦ by
    have h1 := hbl.symm.trans (congrArg toHorizontalBlocks h0)
    rw [toHorizontalBlocks_empty, toHorizontalBlocks_eq_nil_iff] at h1
    exact hq h1
  have hsm : smPart q_ext = smPart q := by simp [smPart_def, hbl]
  have hdrop : dropMinBlock q_ext = dropMinBlock q := by
    apply markedPartitionBlocksEquiv.injective
    refine MarkedPartitionBlockData.ext ?_ ?_
    · change toHorizontalBlocks (dropMinBlock q_ext) = toHorizontalBlocks (dropMinBlock q)
      rw [toHorizontalBlocks_dropMinBlock, toHorizontalBlocks_dropMinBlock, hbl]
    · change (dropMinBlock q_ext).colMarks = (dropMinBlock q).colMarks
      rw [colMarks_dropMinBlock, colMarks_dropMinBlock, hsm]
      change (q.colMarks ∪ C_add).filter (smPart q ≤ ·) = q.colMarks.filter (smPart q ≤ ·)
      ext c
      simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨?_, fun ⟨hcq, hge⟩ ↦ ⟨Or.inl hcq, hge⟩⟩
      rintro ⟨hcq | hca, hge⟩
      · exact ⟨hcq, hge⟩
      · exact absurd (lt_trans (hC_add_lt c hca) hm_lt) (not_lt_of_ge hge)
  exact ⟨hbl, rfl, hne, hsm, hdrop⟩

lemma mpType_addMinColMarks_disjoint (q : MarkedPartition) (hq : q ≠ ∅) {m : ℕ}
    (hm_lt : m < smPart q) (C_add : Finset ℕ) (hC_add_lt : ∀ c ∈ C_add, c < m)
    (hdisj : Disjoint q.colMarks C_add) :
    mpType (addMinColMarks q hq hm_lt C_add hC_add_lt) =
      szSnoc (admissibleInit (mpType q)) (admissibleLastPos (mpType q))
        (admissibleTrailingZeros (mpType q) + C_add.card) := by
  have hs := addMinColMarks_spec q hq hm_lt C_add hC_add_lt
  set q_ext := addMinColMarks q hq hm_lt C_add hC_add_lt
  have hS_lt : ∀ c ∈ C_add, c < smPart q_ext := fun c hc ↦ by
    rw [hs.2.2.2.1]; exact lt_trans (hC_add_lt c hc) hm_lt
  have hcor : ∀ b ∈ toHorizontalBlocks q_ext, b.len - 1 ∈ q_ext.colMarks \ C_add := by
    intro b hb
    rw [hs.1] at hb
    rw [hs.2.1]
    have hmem := (markedPartitionBlocksEquiv q).colMarks_corner b hb
    have hnot : b.len - 1 ∉ C_add := Finset.disjoint_left.mp hdisj hmem
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hmem, hnot⟩
  have heq : eraseColMarks q_ext C_add hcor = q := by
    apply markedPartitionBlocksEquiv.injective
    refine MarkedPartitionBlockData.ext ?_ ?_
    · change toHorizontalBlocks (eraseColMarks q_ext C_add hcor) = toHorizontalBlocks q
      rw [toHorizontalBlocks_eraseColMarks, hs.1]
    · change (eraseColMarks q_ext C_add hcor).colMarks = q.colMarks
      rw [colMarks_eraseColMarks, hs.2.1, Finset.union_sdiff_cancel_right hdisj]
  have h1 := mpType_eraseColMarks_of_lt hs.2.2.1 hS_lt hcor
  rw [heq] at h1
  have hinter : q_ext.colMarks ∩ C_add = C_add := by
    rw [hs.2.1]; exact Finset.inter_eq_right.mpr Finset.subset_union_right
  rw [hinter] at h1
  have hne_ext : mpType q_ext ≠ 1 := fun h0 ↦ hs.2.2.1 (mpType_eq_one_iff.mp h0)
  have h2 := eq_szSnoc_admissibleInit (isAdmissibleSZWord_mpType q_ext) hne_ext
  have hne_q : mpType q ≠ 1 := fun h0 ↦ hq (mpType_eq_one_iff.mp h0)
  have h2_q := eq_szSnoc_admissibleInit (isAdmissibleSZWord_mpType q) hne_q
  have hsz := szSnoc_inj (admissibleLastPos_pos (isAdmissibleSZWord_mpType q_ext) hne_ext)
    (admissibleLastPos_pos (isAdmissibleSZWord_mpType q) hne_q)
    (h1.symm.trans h2_q)
  have htz_le : C_add.card ≤ admissibleTrailingZeros (mpType q_ext) := by
    have hmin_eq : minColMarks q_ext = minColMarks q ∪ C_add := by
      rw [minColMarks_def, minColMarks_def, hs.2.2.2.1, hs.2.1]
      ext c; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hc, hlt⟩ ↦ hc.elim (fun h ↦ Or.inl ⟨h, hlt⟩) Or.inr,
        fun hc ↦ hc.elim (fun h ↦ ⟨Or.inl h.1, h.2⟩)
          (fun h ↦ ⟨Or.inr h, lt_trans (hC_add_lt c h) hm_lt⟩)⟩
    have hdisj_min : Disjoint (minColMarks q) C_add :=
      Finset.disjoint_left.mpr fun c hc hc' ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hc).1 hc'
    have hc1 := minColMarks_card_of_mpType hs.2.2.1
    have hc2 := minColMarks_card_of_mpType hq
    rw [hmin_eq, Finset.card_union_of_disjoint hdisj_min] at hc1
    have hpos_q : 0 < (minColMarks q).card := Finset.card_pos.mpr ⟨_, sm_sub_one_mem_minColMarks hq⟩
    omega
  rw [h2, hsz.1, hsz.2.1, show admissibleTrailingZeros (mpType q_ext) =
    admissibleTrailingZeros (mpType q) + C_add.card by omega]

end Papers.arxiv_2409_16966
