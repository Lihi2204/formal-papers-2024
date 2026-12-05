module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kang, Michael Missethan, Dominik
   Schmid, "Bootstrap Percolation on the High-Dimensional Hamming Graph", arXiv:2406.13341,
   https://arxiv.org/abs/2406.13341v1, DOI: https://doi.org/10.1137/24m1670937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13341.Deterministic

/-!
# Sequential Spanning Sequence Enumeration and Last-Index Overlap Bounds

Formalizes the sequence-counting and initial-overlap bounds in Sections 4 and 5 of Kang,
Missethan, and Schmid (*Bootstrap percolation on the high-dimensional Hamming graph*,
`arXiv:2406.13341v1`):

- `seqSpanConst`, `card_seqSpan_extensions`, `card_seqSpanSet_succ`,
  `card_seqSpanSet_eq_mul_prod`, and `card_seqSpanSet` (`\label{lem:seqspancount}`, `eq:Sell`,
  `eq:SellCell0`, `eq:SellCell`)
- `expec_seqSpanNum` and `expec_seqSpan_pair_inter` (`eq:expec(seqspannum)`,
  `eq:secondmoment:prob`)
- `seqSpanWithEnd`, `card_seqSpanWithEnd_eq`, and `card_seqSpanWithEnd` (`eq:univeraleq`)
- `seqOverlapLastIndexSet`, `lem_bound_seqoverlaplastindex_a`, and
  `lem_bound_seqoverlaplastindex_b` (`eq:def:seqoverlaplastindex`)
-/

public section

namespace Papers.arxiv_2406_13341

open Finset Function MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators

section SeqSpanCounting

/-- Number of one-step extensions `C_ℓ = binom(n - 2ℓ + 2, 2) * (k - 1)^2 * k^(2ℓ - 2)` of a
sequentially spanning sequence of length `ℓ - 1` to length `ℓ` (`1 ≤ ℓ ≤ ⌊n / 2⌋`). -/
def seqSpanConst (n k l : ℕ) : ℕ :=
  Nat.choose (n + 2 - 2 * l) 2 * (k - 1) ^ 2 * k ^ (2 * l - 2)

theorem seqSpanConst_def (n k l : ℕ) :
    seqSpanConst n k l = Nat.choose (n + 2 - 2 * l) 2 * (k - 1) ^ 2 * k ^ (2 * l - 2) := by
  unfold seqSpanConst
  rfl

theorem seqSpanConst_eq_of_le_lCrit {n k l : ℕ} (hl : l ≤ lCrit n) :
    seqSpanConst n k l = Nat.choose (n - 2 * l + 2) 2 * (k - 1) ^ 2 * k ^ (2 * l - 2) := by
  rw [seqSpanConst_def]
  have h2l : 2 * l ≤ n := by
    rw [lCrit_def] at hl
    omega
  rw [show n + 2 - 2 * l = n - 2 * l + 2 by omega]

theorem seqSpanConst_pos {n k l : ℕ} (hk : 2 ≤ k) (hl2 : l ≤ lCrit n) :
    0 < seqSpanConst n k l := by
  rw [seqSpanConst_def]
  have h2l : 2 * l ≤ n := by
    rw [lCrit_def] at hl2
    omega
  have hch : 0 < Nat.choose (n + 2 - 2 * l) 2 := Nat.choose_pos (by omega)
  have hk1 : 0 < (k - 1) ^ 2 := pow_pos (by omega) 2
  have hk2 : 0 < k ^ (2 * l - 2) := pow_pos (by omega) _
  exact Nat.mul_pos (Nat.mul_pos hch hk1) hk2

theorem seqPrefix_castSucc {V : Type*} [DecidableEq V] {m : ℕ}
    (v : Fin (m + 2) → V) {r : ℕ} (hr : r ≤ m + 1) :
    seqPrefix (fun i : Fin (m + 1) ↦ v i.castSucc) r = seqPrefix v r := by
  ext x
  simp only [mem_seqPrefix]
  refine ⟨fun ⟨j, hjr, hjx⟩ ↦ ⟨j.castSucc, hjr, hjx⟩, ?_⟩
  rintro ⟨j, hjr, hjx⟩
  exact ⟨⟨j.1, lt_of_lt_of_le hjr hr⟩, hjr, hjx⟩

theorem seqVertices_castSucc {V : Type*} [DecidableEq V] {m : ℕ} (v : Fin (m + 2) → V) :
    seqVertices (fun i : Fin (m + 1) ↦ v i.castSucc) = seqPrefix v (m + 1) := by
  ext x
  simp only [mem_seqVertices, mem_seqPrefix]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j.castSucc, j.isLt, hj⟩, ?_⟩
  rintro ⟨j, hjm, hj⟩
  exact ⟨⟨j.1, hjm⟩, hj⟩

theorem seqVertices_eq_seqPrefix_union_last {V : Type*} [DecidableEq V] {m : ℕ}
    (v : Fin (m + 1) → V) :
    seqVertices v = seqPrefix v m ∪ {v (Fin.last m)} := by
  ext x
  simp only [mem_seqVertices, mem_union, mem_seqPrefix, mem_singleton]
  constructor
  · rintro ⟨j, hj⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hlt | heq
    · exact Or.inl ⟨j, hlt, hj⟩
    · exact Or.inr ((congrArg v (Fin.ext heq)).symm.trans hj).symm
  · rintro (⟨j, _, hj⟩ | rfl)
    · exact ⟨j, hj⟩
    · exact ⟨Fin.last m, rfl⟩

theorem seqPrefix_snoc_eq_seqVertices {V : Type*} [DecidableEq V] {m : ℕ}
    (v : Fin (m + 1) → V) (w : V) :
    seqPrefix (Fin.snoc v w) (m + 1) = seqVertices v := by
  rw [← seqVertices_castSucc (Fin.snoc v w)]
  ext x
  simp only [mem_seqVertices, Fin.snoc_castSucc]

theorem seqVertices_snoc {V : Type*} [DecidableEq V] {m : ℕ}
    (v : Fin (m + 1) → V) (w : V) :
    seqVertices (Fin.snoc v w) = seqVertices v ∪ {w} := by
  rw [seqVertices_eq_seqPrefix_union_last, seqPrefix_snoc_eq_seqVertices, Fin.snoc_last]

theorem IsSeqSpanningSeq.castSucc {n k m : ℕ} {v : Fin (m + 2) → (Fin n → Fin k)}
    (hv : IsSeqSpanningSeq v) :
    IsSeqSpanningSeq (fun i : Fin (m + 1) ↦ v i.castSucc) := by
  rw [isSeqSpanningSeq_iff] at hv ⊢
  intro i hi
  rw [seqPrefix_castSucc v i.isLt.le]
  exact hv i.castSucc hi

theorem IsSeqSpanningSeq.trunc {n k m l : ℕ} (hml : m ≤ l)
    {v : Fin (l + 1) → (Fin n → Fin k)} (hv : IsSeqSpanningSeq v) :
    IsSeqSpanningSeq (fun i : Fin (m + 1) ↦
      v ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hml)⟩) := by
  rw [isSeqSpanningSeq_iff] at hv ⊢
  intro i hi
  have hpref : seqPrefix (fun t : Fin (m + 1) ↦
      v ⟨t.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp t.isLt) hml)⟩) i.1 =
      seqPrefix v i.1 := by
    ext x
    simp only [mem_seqPrefix]
    constructor
    · rintro ⟨t, ht, htx⟩
      exact ⟨⟨t.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp t.isLt) hml)⟩, ht, htx⟩
    · rintro ⟨t, ht, htx⟩
      exact ⟨⟨t.1, lt_trans ht i.isLt⟩, ht, htx⟩
  rw [hpref]
  exact hv ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hml)⟩ hi

theorem IsSeqSpanningSeq.snoc_iff {n k m : ℕ} {v : Fin (m + 1) → (Fin n → Fin k)}
    {w : Fin n → Fin k} :
    IsSeqSpanningSeq (Fin.snoc v w) ↔
      IsSeqSpanningSeq v ∧
        vertexSetDist (uniformHammingGraph n k)
          (bpClosure (uniformHammingGraph n k) 2 (seqVertices v)) {w} = 2 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hcast := h.castSucc
      simpa only [Fin.snoc_castSucc] using hcast
    · have hlast := (isSeqSpanningSeq_iff.mp h) (Fin.last (m + 1)) (Nat.succ_pos m)
      simpa only [Fin.val_last, seqPrefix_snoc_eq_seqVertices, Fin.snoc_last] using hlast
  · rintro ⟨hv, hw⟩
    rw [isSeqSpanningSeq_iff]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · intro _
      simpa only [Fin.val_last, seqPrefix_snoc_eq_seqVertices, Fin.snoc_last] using hw
    · intro j hj
      have hj' : 0 < j.1 := by simpa using hj
      have hpref : seqPrefix (Fin.snoc v w) j.1 = seqPrefix v j.1 := by
        have h1 := (seqPrefix_castSucc (Fin.snoc v w) j.isLt.le).symm
        simpa only [Fin.snoc_castSucc] using h1
      rw [Fin.val_castSucc, hpref, Fin.snoc_castSucc]
      exact (isSeqSpanningSeq_iff.mp hv) j hj'

/-- Every sequentially spanning sequence is injective (`eq:Sell`). -/
theorem IsSeqSpanningSeq.injective {n k l : ℕ} {v : Fin (l + 1) → (Fin n → Fin k)}
    (hv : IsSeqSpanningSeq v) : Function.Injective v := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hv_mem : v j ∈ bpClosure (uniformHammingGraph n k) 2 (seqPrefix v j.1) := by
      rw [← hij]
      exact subset_bpClosure _ 2 _ (mem_seqPrefix.mpr ⟨i, hlt, rfl⟩)
    have h0 : vertexSetDist (uniformHammingGraph n k)
        (bpClosure (uniformHammingGraph n k) 2 (seqPrefix v j.1)) {v j} = 0 :=
      vertexSetDist_eq_zero_of_inter _ hv_mem (Finset.mem_singleton_self (v j))
    have h2 := (isSeqSpanningSeq_iff.mp hv) j (Nat.lt_of_le_of_lt (Nat.zero_le i.1) hlt)
    omega
  · rfl
  · have hv_mem : v i ∈ bpClosure (uniformHammingGraph n k) 2 (seqPrefix v i.1) := by
      rw [hij]
      exact subset_bpClosure _ 2 _ (mem_seqPrefix.mpr ⟨j, hgt, rfl⟩)
    have h0 : vertexSetDist (uniformHammingGraph n k)
        (bpClosure (uniformHammingGraph n k) 2 (seqPrefix v i.1)) {v i} = 0 :=
      vertexSetDist_eq_zero_of_inter _ hv_mem (Finset.mem_singleton_self (v i))
    have h2 := (isSeqSpanningSeq_iff.mp hv) i (Nat.lt_of_le_of_lt (Nat.zero_le j.1) hgt)
    omega

theorem card_seqVertices_of_isSeqSpanningSeq {n k l : ℕ}
    {v : Fin (l + 1) → (Fin n → Fin k)} (hv : IsSeqSpanningSeq v) :
    (seqVertices v).card = l + 1 := by
  symm
  calc
    l + 1 = (Finset.univ : Finset (Fin (l + 1))).card := (Finset.card_fin (l + 1)).symm
    _ = (seqVertices v).card := by
          refine Finset.card_bij (fun j _ ↦ v j) ?_ ?_ ?_
          · intro j _
            exact mem_seqVertices.mpr ⟨j, rfl⟩
          · intro j₁ _ j₂ _ h
            exact hv.injective h
          · intro x hx
            obtain ⟨j, hj⟩ := mem_seqVertices.mp hx
            exact ⟨j, Finset.mem_univ j, hj⟩

theorem card_seqPrefix_of_isSeqSpanningSeq {n k l : ℕ}
    {v : Fin (l + 1) → (Fin n → Fin k)} (hv : IsSeqSpanningSeq v) {r : ℕ} (hr : r ≤ l + 1) :
    (seqPrefix v r).card = r := by
  symm
  calc
    r = (Finset.univ : Finset (Fin r)).card := (Finset.card_fin r).symm
    _ = (seqPrefix v r).card := by
          refine Finset.card_bij (fun t _ ↦ v ⟨t.1, lt_of_lt_of_le t.isLt hr⟩) ?_ ?_ ?_
          · intro t _
            exact mem_seqPrefix.mpr ⟨⟨t.1, lt_of_lt_of_le t.isLt hr⟩, t.isLt, rfl⟩
          · intro t₁ _ t₂ _ h
            exact Fin.ext (congrArg (Fin.val : Fin (l + 1) → ℕ) (hv.injective h))
          · intro x hx
            obtain ⟨j, hjr, hjx⟩ := mem_seqPrefix.mp hx
            exact ⟨⟨j.1, hjr⟩, Finset.mem_univ _, hjx⟩

/-- A sequentially spanning sequence of length `l` has `2 * l ≤ n`. -/
theorem IsSeqSpanningSeq.two_mul_length_le {n k l : ℕ} (hk : 2 ≤ k)
    {v : Fin (l + 1) → (Fin n → Fin k)} (hv : IsSeqSpanningSeq v) : 2 * l ≤ n := by
  obtain ⟨H, _, hdim, _⟩ := hv.bpClosure_isProjection hk
  rw [← hdim, projDim_def]
  exact (Finset.card_le_univ (projFreeCoords H)).trans_eq (Fintype.card_fin n)

theorem seqSpanSet_eq_empty_of_gt_lCrit {n k l : ℕ} (hk : 2 ≤ k) (hl : lCrit n < l) :
    seqSpanSet n k l = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have h2l := (mem_seqSpanSet.mp hv).two_mul_length_le hk
  rw [lCrit_def] at hl
  omega

/-- First part of `\label{lem:seqspancount}`: every `v ∈ seqSpanSet n k m` (`m + 1 ≤ ℓ*`)
has `seqSpanConst n k (m + 1)` extensions `w` with `Fin.snoc v w ∈ seqSpanSet n k (m + 1)`. -/
theorem card_seqSpan_extensions {n k m : ℕ} (hk : 2 ≤ k) (hm : m + 1 ≤ lCrit n)
    {v : Fin (m + 1) → (Fin n → Fin k)} (hv : v ∈ seqSpanSet n k m) :
    (Finset.univ.filter fun w : Fin n → Fin k ↦
      Fin.snoc v w ∈ seqSpanSet n k (m + 1)).card = seqSpanConst n k (m + 1) := by
  classical
  have hv_seq : IsSeqSpanningSeq v := mem_seqSpanSet.mp hv
  obtain ⟨H, hH_proj, hH_dim, hH_cl⟩ := hv_seq.bpClosure_isProjection hk
  rw [isProjection_iff] at hH_proj
  obtain ⟨free, base, rfl⟩ := hH_proj
  have hfree_card : free.card = 2 * m := by
    rw [projDim_projSubcube hk free base] at hH_dim
    exact hH_dim
  have h2m : 2 * (m + 1) ≤ n := by
    rw [lCrit_def] at hm
    omega
  have hmem_ext : ∀ w : Fin n → Fin k,
      Fin.snoc v w ∈ seqSpanSet n k (m + 1) ↔
        (Finset.univ.filter fun i : Fin n ↦ i ∉ free ∧ w i ≠ base i).card = 2 := by
    intro w
    rw [mem_seqSpanSet, IsSeqSpanningSeq.snoc_iff, hH_cl, vertexSetDist_comm,
      vertexSetDist_singleton_projSubcube]
    exact and_iff_right hv_seq
  let e := Equiv.piEquivPiSubtypeProd (· ∈ free) (fun _ : Fin n ↦ Fin k)
  let base₂ : {i : Fin n // ¬ i ∈ free} → Fin k := fun i ↦ base i.1
  have hdiff_eq : ∀ w : Fin n → Fin k,
      (Finset.univ.filter fun i : Fin n ↦ i ∉ free ∧ w i ≠ base i).card =
        hammingDist base₂ (e w).2 := by
    intro w
    change _ = (Finset.univ.filter fun i : {i : Fin n // ¬ i ∈ free} ↦ base₂ i ≠ (e w).2 i).card
    refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.2.symm
    · intro i₁ _ i₂ _ h
      exact congrArg Subtype.val h
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, hj.symm⟩, Subtype.ext rfl⟩
  have hcard_prod :
      (Finset.univ.filter fun w : Fin n → Fin k ↦
        Fin.snoc v w ∈ seqSpanSet n k (m + 1)).card =
      ((Finset.univ : Finset ({i : Fin n // i ∈ free} → Fin k)) ×ˢ
        TauCeti.hammingSphere base₂ 2).card := by
    refine Finset.card_bij (fun w _ ↦ e w) ?_ ?_ ?_
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      rw [hmem_ext, hdiff_eq] at hw
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, TauCeti.mem_hammingSphere.mpr hw⟩
    · intro w₁ _ w₂ _ h
      exact e.injective h
    · intro p hp
      rw [Finset.mem_product] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [hmem_ext, hdiff_eq, e.apply_symm_apply]
      exact TauCeti.mem_hammingSphere.mp hp.2
  rw [hcard_prod, Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, hfree_card, Fintype.card_fin,
    TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def, Fintype.card_fin]
  have hcard_not_free : Fintype.card {i : Fin n // ¬ i ∈ free} = n + 2 - 2 * (m + 1) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hfree_card]
    omega
  rw [hcard_not_free, seqSpanConst_def]
  have hpow : 2 * (m + 1) - 2 = 2 * m := by omega
  rw [hpow, mul_comm (k ^ (2 * m)) _]

theorem card_seqSpanSet_zero (n k : ℕ) : (seqSpanSet n k 0).card = k ^ n := by
  have huniv : seqSpanSet n k 0 = Finset.univ := by
    ext v
    simp only [mem_seqSpanSet, isSeqSpanningSeq_iff, Finset.mem_univ, iff_true]
    intro i hi
    have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.isLt
    omega
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, pow_one]

/-- Recurrence `|S_ℓ| = |S_{ℓ-1}| * C_ℓ` (`2 ≤ k`, `1 ≤ ℓ ≤ ℓ*`, `eq:SellCell0`, `eq:SellCell`). -/
theorem card_seqSpanSet_succ {n k l : ℕ} (hk : 2 ≤ k) (hl1 : 1 ≤ l) (hl2 : l ≤ lCrit n) :
    (seqSpanSet n k l).card = (seqSpanSet n k (l - 1)).card * seqSpanConst n k l := by
  cases l with
  | zero => omega
  | succ m =>
    have hbij : (seqSpanSet n k (m + 1)).card =
        ((seqSpanSet n k m).sigma fun v ↦
          Finset.univ.filter fun w : Fin n → Fin k ↦
            Fin.snoc v w ∈ seqSpanSet n k (m + 1)).card := by
      refine Finset.card_bij
        (fun u _ ↦ ⟨fun i : Fin (m + 1) ↦ u i.castSucc, u (Fin.last (m + 1))⟩)
        ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_sigma, mem_filter, mem_univ, true_and]
        have hu_seq : IsSeqSpanningSeq u := mem_seqSpanSet.mp hu
        refine ⟨mem_seqSpanSet.mpr hu_seq.castSucc, ?_⟩
        have hinit : (fun i : Fin (m + 1) ↦ u i.castSucc) = Fin.init u := rfl
        rwa [hinit, Fin.snoc_init_self]
      · intro u₁ _ u₂ _ h
        have h1 : (fun i : Fin (m + 1) ↦ u₁ i.castSucc) =
            (fun i : Fin (m + 1) ↦ u₂ i.castSucc) := congrArg Sigma.fst h
        have h2 : u₁ (Fin.last (m + 1)) = u₂ (Fin.last (m + 1)) := by
          simpa using congrArg Sigma.snd h
        have hi₁ : Fin.init u₁ = fun i : Fin (m + 1) ↦ u₁ i.castSucc := rfl
        have hi₂ : Fin.init u₂ = fun i : Fin (m + 1) ↦ u₂ i.castSucc := rfl
        rw [← Fin.snoc_init_self u₁, ← Fin.snoc_init_self u₂, hi₁, hi₂, h1, h2]
      · rintro ⟨v, w⟩ hp
        simp only [Finset.mem_sigma, mem_filter, mem_univ, true_and] at hp
        refine ⟨Fin.snoc v w, hp.2, ?_⟩
        ext i
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
    rw [hbij, Finset.card_sigma, Nat.succ_sub_one]
    calc
      ∑ v ∈ seqSpanSet n k m,
          (Finset.univ.filter fun w : Fin n → Fin k ↦
            Fin.snoc v w ∈ seqSpanSet n k (m + 1)).card
        = ∑ _v ∈ seqSpanSet n k m, seqSpanConst n k (m + 1) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            exact card_seqSpan_extensions hk hl2 hv
      _ = (seqSpanSet n k m).card * seqSpanConst n k (m + 1) := by
            rw [Finset.sum_const, smul_eq_mul]

/-- Product formula `|S_ℓ| = k^n * ∏_{j=1}^ℓ C_j` (`eq:Sell`). -/
theorem card_seqSpanSet_eq_mul_prod {n k l : ℕ} (hk : 2 ≤ k) (hl : l ≤ lCrit n) :
    (seqSpanSet n k l).card = k ^ n * ∏ j ∈ Finset.Icc 1 l, seqSpanConst n k j := by
  induction l with
  | zero =>
    rw [card_seqSpanSet_zero, Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one]
  | succ m ih =>
    have hm : m ≤ lCrit n := Nat.le_trans (Nat.le_succ m) hl
    rw [card_seqSpanSet_succ hk (Nat.succ_pos m) hl, Nat.succ_sub_one, ih hm,
      Finset.prod_Icc_succ_top (Nat.succ_pos m), mul_assoc]

/-- Natural-number form of `|S_ℓ|` (`eq:Sell`). -/
theorem card_seqSpanSet_nat {n k l : ℕ} (hk : 2 ≤ k) (hl : l ≤ lCrit n) :
    (seqSpanSet n k l).card * 2 ^ l * Nat.factorial (n - 2 * l) =
      Nat.factorial n * (k - 1) ^ (2 * l) * k ^ (n + l ^ 2 - l) := by
  induction l with
  | zero =>
    simp only [card_seqSpanSet_zero, pow_zero, mul_one, mul_zero, Nat.sub_zero]
    ring
  | succ m ih =>
    have hm : m ≤ lCrit n := Nat.le_trans (Nat.le_succ m) hl
    have h2m : 2 * m + 2 ≤ n := by
      rw [lCrit_def] at hl
      omega
    have hsucc := card_seqSpanSet_succ hk (Nat.succ_pos m) hl
    rw [Nat.succ_sub_one, seqSpanConst_def] at hsucc
    have hchoose_mul : Nat.choose (n + 2 - 2 * (m + 1)) 2 * 2 =
        (n - 2 * m) * (n - 2 * m - 1) := by
      have heq : n + 2 - 2 * (m + 1) = n - 2 * m := by omega
      rw [heq, Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n - 2 * m)).two_dvd
    have hfac : (n - 2 * m) * (n - 2 * m - 1) * Nat.factorial (n - 2 * (m + 1)) =
        Nat.factorial (n - 2 * m) := by
      rw [show n - 2 * m - 1 = (n - 2 * (m + 1)) + 1 by omega,
        show n - 2 * m = (n - 2 * (m + 1)) + 2 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hexp_k : n + m ^ 2 - m + (2 * (m + 1) - 2) = n + (m + 1) ^ 2 - (m + 1) := by
      have hm0 : 2 ≤ 2 * (m + 1) := by omega
      have hm1 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
      have hm2 : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by omega) (m + 1)
      zify [hm0, hm1, hm2, show m ≤ n + m ^ 2 by omega, show m + 1 ≤ n + (m + 1) ^ 2 by omega]
      ring
    have hexp_k1 : 2 * m + 2 = 2 * (m + 1) := by ring
    calc
      (seqSpanSet n k (m + 1)).card * 2 ^ (m + 1) * Nat.factorial (n - 2 * (m + 1))
        = (seqSpanSet n k m).card * (Nat.choose (n + 2 - 2 * (m + 1)) 2 * 2) *
            Nat.factorial (n - 2 * (m + 1)) * 2 ^ m * (k - 1) ^ 2 * k ^ (2 * (m + 1) - 2) := by
            rw [hsucc, pow_succ]
            ring
      _ = (seqSpanSet n k m).card * 2 ^ m * Nat.factorial (n - 2 * m) *
            (k - 1) ^ 2 * k ^ (2 * (m + 1) - 2) := by
            rw [hchoose_mul, mul_assoc ((seqSpanSet n k m).card) _ (Nat.factorial _), hfac]
            ring
      _ = Nat.factorial n * (k - 1) ^ (2 * m) * k ^ (n + m ^ 2 - m) *
            (k - 1) ^ 2 * k ^ (2 * (m + 1) - 2) := by
            rw [ih hm]
      _ = Nat.factorial n * (k - 1) ^ (2 * (m + 1)) * k ^ (n + (m + 1) ^ 2 - (m + 1)) := by
            rw [← hexp_k, ← hexp_k1, pow_add, pow_add]
            ring

/-- Explicit closed form for `|S_ℓ|` (`\label{lem:seqspancount}`, `eq:Sell`). -/
theorem card_seqSpanSet {n k l : ℕ} (hk : 2 ≤ k) (hl : l ≤ lCrit n) :
    ((seqSpanSet n k l).card : ℝ) =
      (Nat.factorial n / Nat.factorial (n - 2 * l) : ℝ) * ((k : ℝ) - 1) ^ (2 * l) *
        (2 : ℝ) ^ (-(l : ℤ)) * (k : ℝ) ^ (n + l ^ 2 - l) := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (card_seqSpanSet_nat hk hl)
  have hk1 : (1 : ℕ) ≤ k := by omega
  push_cast [hk1] at hnat
  have h2pos : (2 : ℝ) ^ l ≠ 0 := pow_ne_zero l two_ne_zero
  have hfacpos : (Nat.factorial (n - 2 * l) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [zpow_neg, zpow_natCast]
  field_simp [h2pos, hfacpos]
  linarith [hnat]

/-- Prefix-extension count: for `m ≤ l ≤ ℓ*` and `v ∈ S_m`, the number of `v' ∈ S_l`
extending `v` on indices `≤ m` equals `∏_{j=m+1}^l C_j`. -/
theorem card_seqSpan_prefix_extensions {n k m l : ℕ} (hk : 2 ≤ k)
    (hml : m ≤ l) (hl : l ≤ lCrit n) {v : Fin (m + 1) → (Fin n → Fin k)}
    (hv : v ∈ seqSpanSet n k m) :
    ((seqSpanSet n k l).filter fun v' ↦
      ∀ (j : ℕ) (hjm : j < m + 1) (hjl : j < l + 1), v' ⟨j, hjl⟩ = v ⟨j, hjm⟩).card =
      ∏ j ∈ Finset.Icc (m + 1) l, seqSpanConst n k j := by
  induction l with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hml
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
    have hsingleton : (seqSpanSet n k 0).filter (fun v' ↦
        ∀ (j : ℕ) (hjm : j < 1) (hjl : j < 1), v' ⟨j, hjl⟩ = v ⟨j, hjm⟩) = {v} := by
      ext v'
      simp only [mem_filter, mem_singleton]
      refine ⟨fun ⟨_, h⟩ ↦ funext fun i ↦ h i.1 i.isLt i.isLt, fun h ↦ ?_⟩
      subst h
      exact ⟨hv, fun _ _ _ ↦ rfl⟩
    rw [hsingleton, Finset.card_singleton]
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hml with rfl | hmlt
    · rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
      have hsingleton : (seqSpanSet n k (r + 1)).filter (fun v' ↦
          ∀ (j : ℕ) (hjm : j < r + 2) (hjl : j < r + 2), v' ⟨j, hjl⟩ = v ⟨j, hjm⟩) = {v} := by
        ext v'
        simp only [mem_filter, mem_singleton]
        refine ⟨fun ⟨_, h⟩ ↦ funext fun i ↦ h i.1 i.isLt i.isLt, fun h ↦ ?_⟩
        subst h
        exact ⟨hv, fun _ _ _ ↦ rfl⟩
      rw [hsingleton, Finset.card_singleton]
    · have hmr : m ≤ r := Nat.le_of_lt_succ hmlt
      have hr : r ≤ lCrit n := Nat.le_trans (Nat.le_succ r) hl
      let prev := (seqSpanSet n k r).filter fun u ↦
        ∀ (j : ℕ) (hjm : j < m + 1) (hjr : j < r + 1), u ⟨j, hjr⟩ = v ⟨j, hjm⟩
      have hbij : ((seqSpanSet n k (r + 1)).filter fun v' ↦
          ∀ (j : ℕ) (hjm : j < m + 1) (hjl : j < r + 2), v' ⟨j, hjl⟩ = v ⟨j, hjm⟩).card =
          (prev.sigma fun u ↦
            Finset.univ.filter fun w : Fin n → Fin k ↦
              Fin.snoc u w ∈ seqSpanSet n k (r + 1)).card := by
        refine Finset.card_bij
          (fun v' _ ↦ ⟨fun i : Fin (r + 1) ↦ v' i.castSucc, v' (Fin.last (r + 1))⟩)
          ?_ ?_ ?_
        · intro v' hv'
          simp only [mem_filter] at hv'
          simp only [Finset.mem_sigma, mem_filter, mem_univ, true_and, prev]
          refine ⟨⟨mem_seqSpanSet.mpr (mem_seqSpanSet.mp hv'.1).castSucc,
            fun j hjm hjr ↦ hv'.2 j hjm (Nat.lt_succ_of_lt hjr)⟩, ?_⟩
          have hinit : (fun i : Fin (r + 1) ↦ v' i.castSucc) = Fin.init v' := rfl
          rw [hinit, Fin.snoc_init_self]
          exact hv'.1
        · intro v₁ _ v₂ _ h
          have h1 : (fun i : Fin (r + 1) ↦ v₁ i.castSucc) =
              (fun i : Fin (r + 1) ↦ v₂ i.castSucc) := congrArg Sigma.fst h
          have h2 : v₁ (Fin.last (r + 1)) = v₂ (Fin.last (r + 1)) := by
            simpa using congrArg Sigma.snd h
          have hi₁ : Fin.init v₁ = fun i : Fin (r + 1) ↦ v₁ i.castSucc := rfl
          have hi₂ : Fin.init v₂ = fun i : Fin (r + 1) ↦ v₂ i.castSucc := rfl
          rw [← Fin.snoc_init_self v₁, ← Fin.snoc_init_self v₂, hi₁, hi₂, h1, h2]
        · rintro ⟨u, w⟩ hp
          simp only [Finset.mem_sigma, mem_filter, mem_univ, true_and, prev] at hp
          refine ⟨Fin.snoc u w, mem_filter.mpr ⟨hp.2, fun j hjm hjl ↦ ?_⟩, ?_⟩
          · have hjr : j < r + 1 := Nat.lt_of_lt_of_le hjm (Nat.succ_le_succ hmr)
            have hcast : (⟨j, hjl⟩ : Fin (r + 2)) = (⟨j, hjr⟩ : Fin (r + 1)).castSucc := rfl
            rw [hcast, Fin.snoc_castSucc]
            exact hp.1.2 j hjm hjr
          · ext i
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
      rw [hbij, Finset.card_sigma]
      have hsum : ∑ u ∈ prev, (Finset.univ.filter fun w : Fin n → Fin k ↦
            Fin.snoc u w ∈ seqSpanSet n k (r + 1)).card =
          ∑ _u ∈ prev, seqSpanConst n k (r + 1) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        exact card_seqSpan_extensions hk hl (Finset.mem_filter.mp hu).1
      rw [hsum, Finset.sum_const, smul_eq_mul, ih hmr hr,
        Finset.prod_Icc_succ_top (by omega)]

end SeqSpanCounting

section Expectations

/-- Probability that a fixed vertex subset `A` is initially infected under `bernoulliHomMeasure`. -/
theorem bernoulliHomMeasure_real_subset_infectedSet {ι : Type*} [Fintype ι]
    (p : unitInterval) (A : Finset ι) :
    (bernoulliHomMeasure ι p).real {ω | A ⊆ infectedSet ω} = (p : ℝ) ^ A.card := by
  classical
  let S : Set ι := (A : Set ι)
  have hpre : {ω : ι → Bool | A ⊆ infectedSet ω} =
      S.domRestrict ⁻¹' ({fun _ : S ↦ true} : Set (S → Bool)) := by
    ext ω
    rw [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    simp only [Set.domRestrict_apply, Subtype.forall, Finset.mem_coe, S]
    simp only [Set.mem_ofPred_eq, Finset.subset_iff, mem_infectedSet]
  have hm_dom : Measurable (S.domRestrict : (ι → Bool) → (S → Bool)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmeas_sing : MeasurableSet ({fun _ : S ↦ true} : Set (S → Bool)) :=
    MeasurableSet.singleton _
  have hmap_real : (bernoulliHomMeasure ι p).real
      (S.domRestrict ⁻¹' ({fun _ : S ↦ true} : Set (S → Bool))) =
      ((bernoulliHomMeasure ι p).map S.domRestrict).real ({fun _ : S ↦ true} : Set (S → Bool)) := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.map_apply hm_dom hmeas_sing]
  rw [hpre, hmap_real, bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure,
    bernoulliProdMeasure_real_singleton]
  simp only [↓reduceIte, Finset.prod_const, Finset.card_univ]
  dsimp only [S]
  congr 1
  simp

private theorem integral_finset_sum_finite {ι X : Type*} [Finite X]
    {mX : MeasurableSpace X} [MeasurableSingletonClass X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] (s : Finset ι) (f : ι → X → ℝ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [MeasureTheory.integral_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (Integrable.of_finite) (Integrable.of_finite), ih]

/-- Expected number of infected sequentially spanning sequences (`eq:expec(seqspannum)`). -/
theorem expec_seqSpanNum (n k l : ℕ) (p : unitInterval) :
    ∫ ω, (seqSpanNum n k l ω : ℝ) ∂(bernoulliHomMeasure (Fin n → Fin k) p) =
      (p : ℝ) ^ (l + 1) * (seqSpanSet n k l).card := by
  let μ := bernoulliHomMeasure (Fin n → Fin k) p
  have hfn : (fun ω ↦ (seqSpanNum n k l ω : ℝ)) =
      fun ω ↦ ∑ v ∈ seqSpanSet n k l,
        Set.indicator {ω' | seqVertices v ⊆ infectedSet ω'} 1 ω := by
    ext ω
    rw [seqSpanNum_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : seqVertices v ⊆ infectedSet ω <;> simp [h]
  rw [hfn, integral_finset_sum_finite μ (seqSpanSet n k l)]
  calc
    ∑ v ∈ seqSpanSet n k l,
        ∫ ω, Set.indicator {ω' | seqVertices v ⊆ infectedSet ω'} 1 ω ∂μ
      = ∑ v ∈ seqSpanSet n k l,
          μ.real {ω' | seqVertices v ⊆ infectedSet ω'} := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hm : MeasurableSet {ω' : (Fin n → Fin k) → Bool |
              seqVertices v ⊆ infectedSet ω'} := by
            rw [measurableSpace_pi_bool_eq_top]
            trivial
          rw [MeasureTheory.integral_indicator_one hm]
    _ = ∑ _v ∈ seqSpanSet n k l, (p : ℝ) ^ (l + 1) := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [bernoulliHomMeasure_real_subset_infectedSet,
            card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hv)]
    _ = (p : ℝ) ^ (l + 1) * (seqSpanSet n k l).card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Joint infection probability for a pair of sequentially spanning sequences
(`eq:secondmoment:prob`). -/
theorem expec_seqSpan_pair_inter {n k l : ℕ} (p : unitInterval)
    {v w : Fin (l + 1) → (Fin n → Fin k)}
    (hv : v ∈ seqSpanSet n k l) (hw : w ∈ seqSpanSet n k l) :
    (bernoulliHomMeasure (Fin n → Fin k) p).real
        {ω | seqVertices v ⊆ infectedSet ω ∧ seqVertices w ⊆ infectedSet ω} =
      (p : ℝ) ^ (2 * (l + 1) - (seqVertices v ∩ seqVertices w).card) := by
  have hev : {ω : (Fin n → Fin k) → Bool |
      seqVertices v ⊆ infectedSet ω ∧ seqVertices w ⊆ infectedSet ω} =
      {ω | seqVertices v ∪ seqVertices w ⊆ infectedSet ω} := by
    ext ω
    simp [Finset.union_subset_iff]
  rw [hev, bernoulliHomMeasure_real_subset_infectedSet]
  have hcard : (seqVertices v ∪ seqVertices w).card + (seqVertices v ∩ seqVertices w).card =
      2 * (l + 1) := by
    rw [Finset.card_union_add_card_inter,
      card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hv),
      card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hw)]
    ring
  have hsub : (seqVertices v ∪ seqVertices w).card =
      2 * (l + 1) - (seqVertices v ∩ seqVertices w).card := by
    omega
  rw [hsub]

end Expectations

section VertexTransitivityAndLastOverlap

/-- Sequentially spanning sequences of length `m` ending at vertex `x` (`eq:univeraleq`). -/
noncomputable def seqSpanWithEnd (n k m : ℕ) (x : Fin n → Fin k) :
    Finset (Fin (m + 1) → (Fin n → Fin k)) :=
  (seqSpanSet n k m).filter fun v ↦ v (Fin.last m) = x

theorem seqSpanWithEnd_def (n k m : ℕ) (x : Fin n → Fin k) :
    seqSpanWithEnd n k m x = (seqSpanSet n k m).filter fun v ↦ v (Fin.last m) = x := by
  unfold seqSpanWithEnd
  rfl

@[simp]
theorem mem_seqSpanWithEnd {n k m : ℕ} {x : Fin n → Fin k}
    {v : Fin (m + 1) → (Fin n → Fin k)} :
    v ∈ seqSpanWithEnd n k m x ↔ v ∈ seqSpanSet n k m ∧ v (Fin.last m) = x := by
  simp [seqSpanWithEnd_def]

private theorem isSeqSpanningSeq_comp_iso {n k m : ℕ}
    (φ : uniformHammingGraph n k ≃g uniformHammingGraph n k)
    (v : Fin (m + 1) → (Fin n → Fin k)) :
    IsSeqSpanningSeq (fun i ↦ φ (v i)) ↔ IsSeqSpanningSeq v := by
  have hmap_bp : ∀ A : Finset (Fin n → Fin k),
      (bpClosure (uniformHammingGraph n k) 2 A).map φ.toEquiv.toEmbedding =
        bpClosure (uniformHammingGraph n k) 2 (A.map φ.toEquiv.toEmbedding) := by
    intro A
    rw [bpClosure_def, bpClosure_def, SimpleGraph.Iso.map_neighborBootstrapSet]
  have hmap_pref : ∀ r : ℕ,
      (seqPrefix v r).map φ.toEquiv.toEmbedding = seqPrefix (fun i ↦ φ (v i)) r := by
    intro r
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, mem_seqPrefix]
    exact ⟨fun ⟨x, ⟨j, hj, hjx⟩, hxy⟩ ↦ ⟨j, hj, hxy ▸ hjx ▸ rfl⟩,
      fun ⟨j, hj, hjy⟩ ↦ ⟨v j, ⟨j, hj, rfl⟩, hjy⟩⟩
  have hdist_iso : ∀ U W : Finset (Fin n → Fin k),
      vertexSetDist (uniformHammingGraph n k)
        (U.map φ.toEquiv.toEmbedding) (W.map φ.toEquiv.toEmbedding) =
        vertexSetDist (uniformHammingGraph n k) U W := by
    intro U W
    simp only [vertexSetDist_def]
    congr 1
    ext d
    simp only [Set.mem_ofPred_eq, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, hd⟩
      exact ⟨u, hu, w, hw, (φ.dist_eq u w).symm.trans hd⟩
    · rintro ⟨u, hu, w, hw, hd⟩
      exact ⟨φ u, ⟨u, hu, rfl⟩, φ w, ⟨w, hw, rfl⟩, (φ.dist_eq u w).trans hd⟩
  simp only [isSeqSpanningSeq_iff]
  refine forall₂_congr fun i _ ↦ ?_
  have hs : ({φ (v i)} : Finset (Fin n → Fin k)) =
      ({v i} : Finset (Fin n → Fin k)).map φ.toEquiv.toEmbedding := by
    simp
  rw [← hmap_pref i.1, ← hmap_bp, hs, hdist_iso]

/-- Vertex transitivity: `|(seqSpanWithEnd n k m x)|` is independent of `x`. -/
theorem card_seqSpanWithEnd_eq (n k m : ℕ) (x y : Fin n → Fin k) :
    (seqSpanWithEnd n k m x).card = (seqSpanWithEnd n k m y).card := by
  let φ : uniformHammingGraph n k ≃g uniformHammingGraph n k :=
    { toFun := fun z c ↦ Equiv.swap (x c) (y c) (z c)
      invFun := fun z c ↦ Equiv.swap (x c) (y c) (z c)
      left_inv := fun z ↦ funext fun c ↦ Equiv.swap_apply_self (x c) (y c) (z c)
      right_inv := fun z ↦ funext fun c ↦ Equiv.swap_apply_self (x c) (y c) (z c)
      map_rel_iff' := by
        intro u v
        simp only [Equiv.coe_fn_mk, uniformHammingGraph_adj, ne_eq, Equiv.apply_eq_iff_eq] }
  have hφ_x : φ x = y := funext fun c ↦ Equiv.swap_apply_left (x c) (y c)
  have hφ_inv : ∀ z : Fin n → Fin k, φ (φ z) = z :=
    fun z ↦ funext fun c ↦ Equiv.swap_apply_self (x c) (y c) (z c)
  refine Finset.card_bij (fun v _ ↦ fun i ↦ φ (v i)) ?_ ?_ ?_
  · intro v hv
    rw [mem_seqSpanWithEnd, mem_seqSpanSet] at hv ⊢
    refine ⟨(isSeqSpanningSeq_comp_iso φ v).mpr hv.1, ?_⟩
    rw [hv.2, hφ_x]
  · intro v₁ _ v₂ _ h
    funext i
    exact φ.injective (congrFun h i)
  · intro w hw
    rw [mem_seqSpanWithEnd, mem_seqSpanSet] at hw
    refine ⟨fun i ↦ φ (w i), ?_, ?_⟩
    · rw [mem_seqSpanWithEnd, mem_seqSpanSet]
      refine ⟨(isSeqSpanningSeq_comp_iso φ w).mpr hw.1, ?_⟩
      rw [hw.2, ← hφ_x, hφ_inv]
    · funext i
      exact hφ_inv (w i)

/-- Exact count of sequences ending at `x`: `k^n * |S_m(x)| = |S_m|` (`eq:univeraleq`). -/
theorem card_seqSpanWithEnd (n k m : ℕ) (x : Fin n → Fin k) :
    k ^ n * (seqSpanWithEnd n k m x).card = (seqSpanSet n k m).card := by
  have hunion : seqSpanSet n k m =
      (Finset.univ : Finset (Fin n → Fin k)).biUnion (seqSpanWithEnd n k m) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_seqSpanWithEnd]
    exact ⟨fun hv ↦ ⟨v (Fin.last m), hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n → Fin k))
      (seqSpanWithEnd n k m) := by
    intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [mem_seqSpanWithEnd] at hv1 hv2
    exact hne (hv1.2.symm.trans hv2.2)
  rw [hunion, Finset.card_biUnion hdisj]
  have hsum : ∑ y : Fin n → Fin k, (seqSpanWithEnd n k m y).card =
      ∑ _y : Fin n → Fin k, (seqSpanWithEnd n k m x).card :=
    Finset.sum_congr rfl fun y _ ↦ card_seqSpanWithEnd_eq n k m y x
  rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- Unordered pairs `Y_m^{(j)}` of sequentially spanning sequences of length `m` whose full vertex
sets intersect in `j` vertices and whose length-`(m - 1)` prefixes are disjoint
(`eq:def:seqoverlaplastindex`). -/
noncomputable def seqOverlapLastIndexSet (n k m j : ℕ) :
    Finset (Sym2 (Fin (m + 1) → (Fin n → Fin k))) := by
  classical
  exact (seqOverlapSet n k m j).filter
    (Sym2.lift ⟨fun v w ↦ Disjoint (seqPrefix v m) (seqPrefix w m),
      fun _ _ ↦ propext disjoint_comm⟩)

theorem seqOverlapLastIndexSet_def (n k m j : ℕ) :
    seqOverlapLastIndexSet n k m j =
      @Finset.filter _ (Sym2.lift ⟨fun v w ↦ Disjoint (seqPrefix v m) (seqPrefix w m),
        fun _ _ ↦ propext disjoint_comm⟩) (Classical.decPred _) (seqOverlapSet n k m j) := by
  unfold seqOverlapLastIndexSet
  congr 1

@[simp]
theorem mem_seqOverlapLastIndexSet {n k m j : ℕ} {v w : Fin (m + 1) → (Fin n → Fin k)} :
    s(v, w) ∈ seqOverlapLastIndexSet n k m j ↔
      v ∈ seqSpanSet n k m ∧ w ∈ seqSpanSet n k m ∧
        (seqVertices v ∩ seqVertices w).card = j ∧
        Disjoint (seqPrefix v m) (seqPrefix w m) := by
  classical
  rw [seqOverlapLastIndexSet_def]
  simp [mem_seqOverlapSet, and_assoc]

theorem seqOverlapLastIndexSet_zero_two (n k : ℕ) :
    seqOverlapLastIndexSet n k 0 2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  induction q using Sym2.ind with
  | _ v w =>
    rw [mem_seqOverlapLastIndexSet] at hq
    have hcard : (seqVertices v ∩ seqVertices w).card ≤ 1 := by
      calc
        (seqVertices v ∩ seqVertices w).card ≤ (seqVertices v).card :=
          Finset.card_le_card Finset.inter_subset_left
        _ = 1 := card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hq.1)
    omega

/-- **Lemma (`\label{lem:bound:seqoverlaplastindex}` (a))**: upper bound on `|Y_m^{(1)}|`. -/
theorem lem_bound_seqoverlaplastindex_a {n k m : ℕ} (hk : 2 ≤ k) :
    ((seqOverlapLastIndexSet n k m 1).card : ℝ) ≤
      (2 * (m + 1) : ℝ) / (k : ℝ) ^ n * ((seqSpanSet n k m).card : ℝ) ^ 2 := by
  classical
  let A := ((seqSpanSet n k m) ×ˢ (seqSpanSet n k m)).filter
    fun p ↦ p.2 (Fin.last m) ∈ seqVertices p.1
  have hsub : seqOverlapLastIndexSet n k m 1 ⊆ A.image (fun p ↦ s(p.1, p.2)) := by
    intro q hq
    induction q using Sym2.ind with
    | _ v w =>
      rw [mem_seqOverlapLastIndexSet] at hq
      obtain ⟨hv, hw, hcard1, hdisj⟩ := hq
      have hne : (seqVertices v ∩ seqVertices w).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := hne
      rw [Finset.mem_inter, seqVertices_eq_seqPrefix_union_last,
        seqVertices_eq_seqPrefix_union_last, Finset.mem_union, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_singleton] at hz
      rcases hz with ⟨hzv | hzv_last, hzw | hzw_last⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj hzv hzw)
      · refine Finset.mem_image.mpr ⟨(v, w), ?_, rfl⟩
        dsimp only [A]
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hv, hw⟩, ?_⟩
        dsimp only
        rw [← hzw_last, seqVertices_eq_seqPrefix_union_last, Finset.mem_union]
        exact Or.inl hzv
      · refine Finset.mem_image.mpr ⟨(w, v), ?_, Sym2.eq_swap⟩
        dsimp only [A]
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hw, hv⟩, ?_⟩
        dsimp only
        rw [← hzv_last, seqVertices_eq_seqPrefix_union_last, Finset.mem_union]
        exact Or.inl hzw
      · refine Finset.mem_image.mpr ⟨(v, w), ?_, rfl⟩
        dsimp only [A]
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hv, hw⟩, ?_⟩
        dsimp only
        rw [← hzw_last, hzv_last]
        exact mem_seqVertices.mpr ⟨Fin.last m, rfl⟩
  let P := (seqSpanSet n k m).sigma fun v ↦
    (seqVertices v).sigma fun x ↦ seqSpanWithEnd n k m x
  have hcard_bij : A.card = P.card := by
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2 (Fin.last m), p.2⟩) ?_ ?_ ?_
    · rintro ⟨v, w⟩ hp
      dsimp only [A] at hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      dsimp only [P]
      rw [Finset.mem_sigma]
      refine ⟨hp.1.1, Finset.mem_sigma.mpr ⟨hp.2, mem_seqSpanWithEnd.mpr ⟨hp.1.2, rfl⟩⟩⟩
    · rintro ⟨v₁, w₁⟩ _ ⟨v₂, w₂⟩ _ h
      have hv : v₁ = v₂ := congrArg Sigma.fst h
      have hsnd := (Sigma.ext_iff.mp h).2
      subst hv
      simp only [heq_eq_eq] at hsnd
      have hx : w₁ (Fin.last m) = w₂ (Fin.last m) := congrArg Sigma.fst hsnd
      have hsnd2 := (Sigma.ext_iff.mp hsnd).2
      rw [hx, heq_eq_eq] at hsnd2
      exact Prod.ext rfl hsnd2
    · rintro ⟨v, x, w⟩ hp
      simp only [P, Finset.mem_sigma, mem_seqSpanWithEnd] at hp
      refine ⟨(v, w), ?_, ?_⟩
      · dsimp only [A]
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hp.1, hp.2.2.1⟩, ?_⟩
        dsimp only
        rw [hp.2.2.2]
        exact hp.2.1
      · simp [hp.2.2.2]
  have hP_mul : k ^ n * P.card = (m + 1) * (seqSpanSet n k m).card ^ 2 := by
    rw [Finset.card_sigma, Finset.mul_sum]
    calc
      ∑ v ∈ seqSpanSet n k m,
          k ^ n * ((seqVertices v).sigma fun x ↦ seqSpanWithEnd n k m x).card
        = ∑ v ∈ seqSpanSet n k m,
            ∑ x ∈ seqVertices v, k ^ n * (seqSpanWithEnd n k m x).card := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.card_sigma, Finset.mul_sum]
      _ = ∑ v ∈ seqSpanSet n k m, ∑ _x ∈ seqVertices v, (seqSpanSet n k m).card := by
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            exact card_seqSpanWithEnd n k m x
      _ = ∑ v ∈ seqSpanSet n k m, (m + 1) * (seqSpanSet n k m).card := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [Finset.sum_const, smul_eq_mul,
              card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hv)]
      _ = (m + 1) * (seqSpanSet n k m).card ^ 2 := by
            rw [Finset.sum_const, smul_eq_mul]
            ring
  have hcard_le : (seqOverlapLastIndexSet n k m 1).card ≤ P.card :=
    ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq hcard_bij
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by positivity) n
  have hreal : ((seqOverlapLastIndexSet n k m 1).card : ℝ) * (k : ℝ) ^ n ≤
      ((m + 1 : ℕ) : ℝ) * ((seqSpanSet n k m).card : ℝ) ^ 2 := by
    have hnat : k ^ n * (seqOverlapLastIndexSet n k m 1).card ≤
        (m + 1) * (seqSpanSet n k m).card ^ 2 :=
      (Nat.mul_le_mul_left (k ^ n) hcard_le).trans_eq hP_mul
    exact_mod_cast (show (seqOverlapLastIndexSet n k m 1).card * k ^ n ≤
        (m + 1) * (seqSpanSet n k m).card ^ 2 by nlinarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
  calc
    ((seqOverlapLastIndexSet n k m 1).card : ℝ) * (k : ℝ) ^ n
      ≤ ((m + 1 : ℕ) : ℝ) * ((seqSpanSet n k m).card : ℝ) ^ 2 := hreal
    _ = ((m : ℝ) + 1) * ((seqSpanSet n k m).card : ℝ) ^ 2 := by push_cast; rfl
    _ ≤ (2 * ((m : ℝ) + 1)) * ((seqSpanSet n k m).card : ℝ) ^ 2 := by
          have hm0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * ((seqSpanSet n k m).card : ℝ) ^ 2 := by positivity
          linarith

/-- **Lemma (`\label{lem:bound:seqoverlaplastindex}` (b))**: upper bound on `|Y_m^{(2)}|`. -/
theorem lem_bound_seqoverlaplastindex_b {n k m : ℕ} (hk : 2 ≤ k) :
    ((seqOverlapLastIndexSet n k m 2).card : ℝ) ≤
      if 1 ≤ m then
        ((m * (m + 1) : ℝ) / ((seqSpanConst n k m : ℝ) * (k : ℝ) ^ n)) *
          ((seqSpanSet n k m).card : ℝ) ^ 2
      else 0 := by
  classical
  cases m with
  | zero =>
    simp [seqOverlapLastIndexSet_zero_two]
  | succ r =>
    have h1 : 1 ≤ r + 1 := Nat.succ_pos r
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    by_cases hcrit : lCrit n < r + 1
    · have hempty : seqSpanSet n k (r + 1) = ∅ := seqSpanSet_eq_empty_of_gt_lCrit hk hcrit
      have hY : seqOverlapLastIndexSet n k (r + 1) 2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        induction q using Sym2.ind with
        | _ v w =>
          rw [mem_seqOverlapLastIndexSet, hempty] at hq
          exact Finset.notMem_empty v hq.1
      rw [hY, Finset.card_empty, hempty, Finset.card_empty]
      simp
    · have hle : r + 1 ≤ lCrit n := Nat.le_of_not_lt hcrit
      let T := (seqSpanSet n k r).sigma fun v' ↦
        (seqVertices v').sigma fun x ↦
          (seqSpanWithEnd n k (r + 1) x).sigma fun w ↦ seqVertices w
      let f : Sigma (fun _v' : Fin (r + 1) → (Fin n → Fin k) ↦
          Sigma fun _x : Fin n → Fin k ↦
            Sigma fun _w : Fin (r + 2) → (Fin n → Fin k) ↦ Fin n → Fin k) →
          Sym2 (Fin (r + 2) → (Fin n → Fin k)) :=
        fun t ↦ s(Fin.snoc t.1 t.2.2.2, t.2.2.1)
      have hsub : seqOverlapLastIndexSet n k (r + 1) 2 ⊆ T.image f := by
        intro q hq
        induction q using Sym2.ind with
        | _ v w =>
          rw [mem_seqOverlapLastIndexSet] at hq
          obtain ⟨hv, hw, hcard2, hdisj⟩ := hq
          let v' : Fin (r + 1) → (Fin n → Fin k) := fun i ↦ v i.castSucc
          let w' : Fin (r + 1) → (Fin n → Fin k) := fun i ↦ w i.castSucc
          have hv' : v' ∈ seqSpanSet n k r :=
            mem_seqSpanSet.mpr (mem_seqSpanSet.mp hv).castSucc
          have hpref_v : seqVertices v' = seqPrefix v (r + 1) := seqVertices_castSucc v
          have hpref_w : seqVertices w' = seqPrefix w (r + 1) := seqVertices_castSucc w
          have hinter_sub : seqVertices v ∩ seqVertices w ⊆
              ({v (Fin.last (r + 1)), w (Fin.last (r + 1))} : Finset (Fin n → Fin k)) := by
            intro z hz
            rw [Finset.mem_inter, seqVertices_eq_seqPrefix_union_last,
              seqVertices_eq_seqPrefix_union_last, Finset.mem_union, Finset.mem_union,
              Finset.mem_singleton, Finset.mem_singleton] at hz
            rw [Finset.mem_insert, Finset.mem_singleton]
            rcases hz with ⟨hzv | hzv_last, hzw | hzw_last⟩
            · exact False.elim (Finset.disjoint_left.mp hdisj hzv hzw)
            · exact Or.inr hzw_last
            · exact Or.inl hzv_last
            · exact Or.inl hzv_last
          have hinter_eq : seqVertices v ∩ seqVertices w =
              ({v (Fin.last (r + 1)), w (Fin.last (r + 1))} : Finset (Fin n → Fin k)) :=
            Finset.eq_of_subset_of_card_le hinter_sub
              (hcard2.symm ▸ Finset.card_le_two)
          have hne_last : v (Fin.last (r + 1)) ≠ w (Fin.last (r + 1)) := by
            intro heq
            rw [heq] at hinter_eq
            simp only [Finset.mem_singleton, Finset.insert_eq_of_mem] at hinter_eq
            rw [hinter_eq, Finset.card_singleton] at hcard2
            omega
          have hw_in_inter : w (Fin.last (r + 1)) ∈ seqVertices v ∩ seqVertices w := by
            rw [hinter_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hv_in_inter : v (Fin.last (r + 1)) ∈ seqVertices v ∩ seqVertices w := by
            rw [hinter_eq]
            exact Finset.mem_insert_self _ _
          have hx_mem : w (Fin.last (r + 1)) ∈ seqVertices v' := by
            have hmem := (Finset.mem_inter.mp hw_in_inter).1
            rw [seqVertices_eq_seqPrefix_union_last, ← hpref_v, Finset.mem_union,
              Finset.mem_singleton] at hmem
            exact hmem.resolve_right hne_last.symm
          have hy_mem : v (Fin.last (r + 1)) ∈ seqVertices w :=
            (Finset.mem_inter.mp hv_in_inter).2
          refine Finset.mem_image.mpr ⟨⟨v', w (Fin.last (r + 1)), w, v (Fin.last (r + 1))⟩, ?_, ?_⟩
          · dsimp only [T]
            rw [Finset.mem_sigma]
            refine ⟨hv', Finset.mem_sigma.mpr ⟨hx_mem, Finset.mem_sigma.mpr
              ⟨mem_seqSpanWithEnd.mpr ⟨hw, rfl⟩, hy_mem⟩⟩⟩
          · dsimp only [f]
            have hinit : v' = Fin.init v := rfl
            rw [hinit, Fin.snoc_init_self]
      have hT_mul : k ^ n * T.card =
          (seqSpanSet n k r).card * (r + 1) * (seqSpanSet n k (r + 1)).card * (r + 2) := by
        rw [Finset.card_sigma, Finset.mul_sum]
        calc
          ∑ v' ∈ seqSpanSet n k r,
              k ^ n * ((seqVertices v').sigma fun x ↦
                (seqSpanWithEnd n k (r + 1) x).sigma fun w ↦ seqVertices w).card
            = ∑ v' ∈ seqSpanSet n k r, ∑ x ∈ seqVertices v',
                k ^ n * ((seqSpanWithEnd n k (r + 1) x).sigma fun w ↦ seqVertices w).card := by
                refine Finset.sum_congr rfl fun v' _ ↦ ?_
                rw [Finset.card_sigma, Finset.mul_sum]
          _ = ∑ v' ∈ seqSpanSet n k r, ∑ x ∈ seqVertices v',
                k ^ n * ∑ w ∈ seqSpanWithEnd n k (r + 1) x, (seqVertices w).card := by
                refine Finset.sum_congr rfl fun v' _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.card_sigma]
          _ = ∑ v' ∈ seqSpanSet n k r, ∑ x ∈ seqVertices v',
                (k ^ n * (seqSpanWithEnd n k (r + 1) x).card) * (r + 2) := by
                refine Finset.sum_congr rfl fun v' _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
                have hsum : ∑ w ∈ seqSpanWithEnd n k (r + 1) x, (seqVertices w).card =
                    (seqSpanWithEnd n k (r + 1) x).card * (r + 2) := by
                  calc
                    ∑ w ∈ seqSpanWithEnd n k (r + 1) x, (seqVertices w).card
                      = ∑ _w ∈ seqSpanWithEnd n k (r + 1) x, (r + 2) := by
                          refine Finset.sum_congr rfl fun w hw ↦ ?_
                          rw [mem_seqSpanWithEnd] at hw
                          exact card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hw.1)
                    _ = (seqSpanWithEnd n k (r + 1) x).card * (r + 2) := by
                          rw [Finset.sum_const, smul_eq_mul]
                rw [hsum, mul_assoc]
          _ = ∑ v' ∈ seqSpanSet n k r, ∑ _x ∈ seqVertices v',
                (seqSpanSet n k (r + 1)).card * (r + 2) := by
                refine Finset.sum_congr rfl fun v' _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
                rw [card_seqSpanWithEnd]
          _ = ∑ v' ∈ seqSpanSet n k r,
                (r + 1) * ((seqSpanSet n k (r + 1)).card * (r + 2)) := by
                refine Finset.sum_congr rfl fun v' hv' ↦ ?_
                rw [Finset.sum_const, smul_eq_mul,
                  card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hv')]
          _ = (seqSpanSet n k r).card * (r + 1) * (seqSpanSet n k (r + 1)).card * (r + 2) := by
                rw [Finset.sum_const, smul_eq_mul]
                ring
      have hcard_le : (seqOverlapLastIndexSet n k (r + 1) 2).card ≤ T.card :=
        (Finset.card_le_card hsub).trans Finset.card_image_le
      have hsucc := card_seqSpanSet_succ hk h1 hle
      rw [Nat.succ_sub_one] at hsucc
      have hnat : (seqOverlapLastIndexSet n k (r + 1) 2).card *
          (seqSpanConst n k (r + 1) * k ^ n) ≤
          (r + 1) * (r + 2) * (seqSpanSet n k (r + 1)).card ^ 2 := by
        calc
          (seqOverlapLastIndexSet n k (r + 1) 2).card * (seqSpanConst n k (r + 1) * k ^ n)
            ≤ T.card * (seqSpanConst n k (r + 1) * k ^ n) :=
                Nat.mul_le_mul_right _ hcard_le
          _ = seqSpanConst n k (r + 1) * (k ^ n * T.card) := by ring
          _ = seqSpanConst n k (r + 1) *
                ((seqSpanSet n k r).card * (r + 1) * (seqSpanSet n k (r + 1)).card * (r + 2)) := by
                rw [hT_mul]
          _ = (r + 1) * (r + 2) *
                ((seqSpanSet n k r).card * seqSpanConst n k (r + 1)) *
                (seqSpanSet n k (r + 1)).card := by ring
          _ = (r + 1) * (r + 2) * (seqSpanSet n k (r + 1)).card ^ 2 := by
                rw [← hsucc]
                ring
      have hc_pos : (0 : ℝ) < (seqSpanConst n k (r + 1) : ℝ) * (k : ℝ) ^ n := by
        have hcp := seqSpanConst_pos hk hle
        have hkp : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by positivity) n
        positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
      have hreal : ((seqOverlapLastIndexSet n k (r + 1) 2).card : ℝ) *
          ((seqSpanConst n k (r + 1) : ℝ) * (k : ℝ) ^ n) ≤
          (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) * ((seqSpanSet n k (r + 1)).card : ℝ) ^ 2 := by
        exact_mod_cast hnat
      convert hreal using 2
      push_cast
      ring

end VertexTransitivityAndLastOverlap

end Papers.arxiv_2406_13341
