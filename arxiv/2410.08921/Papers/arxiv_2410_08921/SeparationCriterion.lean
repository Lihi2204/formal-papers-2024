module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Bjarne Schülke, Shuaichao Wang,
   Haotian Yang, Yixiao Zhang, "Separating hypergraph Turán densities", arXiv:2410.08921,
   https://arxiv.org/abs/2410.08921, DOI: https://doi.org/10.1112/blms.70195. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08921.QuickProposition

/-!
# General Criterion for Separating Hypergraph Turán Densities

This module proves the general density separation criterion of Liu, Schülke, Wang, Yang, and
Zhang (*Separating hypergraph Turán densities*, `arXiv:2410.08921`), under standard Lean axioms:
the balanced integer product bound (`prod_le_balanced_prod`,
`card_crossing_subsets_le_balanced_prod`), the complete hypergraph Turán density upper bound
(`singleTuranDensity_complete_le_one_sub_inv_choose`,
`singleTuranDensity_le_one_sub_inv_choose_of_embeds`), the sub-sampling pigeonhole lemma
(`exists_subsampled_crossing_partition`), and the general separation criterion at `2 ≤ k`
(`singleTuranDensity_lt_of_separation_of_two_le`) and `3 ≤ k`
(`singleTuranDensity_lt_of_separation`).

## Main declarations

- `Papers.arxiv_2410_08921.prod_le_balanced_prod`, `card_crossing_subsets_le_balanced_prod`
- `Papers.arxiv_2410_08921.singleTuranDensity_complete_le_one_sub_inv_choose`,
  `singleTuranDensity_le_one_sub_inv_choose_of_embeds`
- `Papers.arxiv_2410_08921.exists_subsampled_crossing_partition`
- `Papers.arxiv_2410_08921.singleTuranDensity_lt_of_separation_of_two_le`,
  `singleTuranDensity_lt_of_separation`
- `Papers.arxiv_2410_08921.not_separation_criterion_cond2_of_empty_edges`,
  `counterexample_singleTuranDensity_lt_of_separation`,
  `not_singleTuranDensity_lt_of_separation_as_stated`

## Source correspondence

- `main.tex` (`arXiv:2410.08921`), Theorem 1.4 and Section 2 proof (lines 573–581, 674–717).

## Formalization Notes

- Under Condition (2) of Theorem 1.4 (`main.tex`, lines 573–581), if `F'` has zero edges
  (`F'.edges = ∅`), then the statement fails: for instance `F' = empty 3 (Fin 1)` and the
  `1`-edge `3`-graph `F = daisyHypergraph 3 1` on `Fin 4` satisfy `F'.Embeds F` and Condition (2)
  for every `3`-partition `P`, yet `singleTuranDensity F' = 0 = singleTuranDensity F`
  (`not_separation_criterion_cond2_of_empty_edges`). Requiring `F'.edges.Nonempty` inside
  Condition (2) gives the minimal sharp repair, while Condition (1) holds unconditionally even for
  edgeless `F'`.
-/

public section

open Finset Filter Topology TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2410_08921

/-! ### Balanced integer product bound -/

section BalancedProduct

private def balancedProd (k m : ℕ) : ℕ := ∏ i ∈ range k, (m + i) / k

private lemma balancedProd_telescoping {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    balancedProd k M * (M / k + 1) = balancedProd k (M + 1) * (M / k) := by
  have h1 : (∏ i ∈ range (k + 1), (M + i) / k) = balancedProd k M * (M / k + 1) := by
    rw [prod_range_succ, Nat.add_div_right M hk]; rfl
  have h2 : (∏ i ∈ range (k + 1), (M + i) / k) = balancedProd k (M + 1) * (M / k) := by
    rw [prod_range_succ', add_zero]
    exact congrArg (· * (M / k)) (prod_congr rfl fun i _ ↦ congrArg (· / k) (by omega))
  exact h1.symm.trans h2

private lemma mul_balancedProd_succ_le {k M x : ℕ} (hk : 1 ≤ k) (hx : x ≤ M / k) :
    x * balancedProd k (M + 1) ≤ (x + 1) * balancedProd k M := by
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · simp
  · refine Nat.le_of_mul_le_mul_right ?_ (lt_of_lt_of_le hxpos hx)
    calc (x * balancedProd k (M + 1)) * (M / k)
        = x * (balancedProd k M * (M / k + 1)) := by
          rw [mul_assoc, ← balancedProd_telescoping hk M]
      _ = balancedProd k M * (x * (M / k) + x) := by ring
      _ ≤ balancedProd k M * (x * (M / k) + M / k) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hx _)
      _ = ((x + 1) * balancedProd k M) * (M / k) := by ring

private lemma balancedProd_eq_pow_mul_pow {k q r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k) :
    balancedProd k (k * q + r) = q ^ (k - r) * (q + 1) ^ r := by
  unfold balancedProd; rw [congrArg range (Nat.sub_add_cancel hr).symm, prod_range_add]
  congr 1
  · have hleft : ∀ i ∈ range (k - r), (k * q + r + i) / k = q := fun i hi ↦ by
      have hi_lt := mem_range.mp hi; have hEq : k * q + r + i = (r + i) + q * k := by ring
      rw [hEq, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega), zero_add]
    rw [prod_congr rfl hleft, prod_const, card_range]
  · have hright : ∀ j ∈ range r, (k * q + r + (k - r + j)) / k = q + 1 := fun j hj ↦ by
      have hj_lt := mem_range.mp hj
      have hEq : k * q + r + (k - r + j) = j + (q + 1) * k := by
        have := Nat.add_sub_of_le hr; linarith
      rw [hEq, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (lt_of_lt_of_le hj_lt hr), zero_add]
    rw [prod_congr rfl hright, prod_const, card_range]

private lemma div_mul_balancedProd_sub_eq {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (m / (k + 1)) * balancedProd k (m - m / (k + 1)) = balancedProd (k + 1) m := by
  let q : ℕ := m / (k + 1); let r : ℕ := m % (k + 1)
  have hr : r ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt m (by omega))
  have hm : (k + 1) * q + r = m := Nat.div_add_mod m (k + 1)
  have hmul : (k + 1) * q = k * q + q := Nat.add_one_mul k q
  have hmq : m - q = k * q + r := by omega
  change q * balancedProd k (m - q) = balancedProd (k + 1) m
  rw [hmq, ← hm, balancedProd_eq_pow_mul_pow hk hr,
    balancedProd_eq_pow_mul_pow (by omega) (Nat.le_succ_of_le hr)]
  have hexp : k + 1 - r = (k - r) + 1 := by omega
  rw [hexp, pow_succ']; ring

private lemma mul_balancedProd_sub_le {k m x : ℕ} (hk : 1 ≤ k) (hx : x ≤ m / (k + 1)) :
    x * balancedProd k (m - x) ≤ balancedProd (k + 1) m := by
  let q : ℕ := m / (k + 1)
  suffices ∀ d ≤ q, (q - d) * balancedProd k (m - (q - d)) ≤ balancedProd (k + 1) m by
    have hd := this (q - x) (Nat.sub_le q x); rwa [Nat.sub_sub_self hx] at hd
  intro d; induction d with
  | zero => intro _; simpa using (div_mul_balancedProd_sub_eq hk m).le
  | succ d ih =>
      intro hd; let y : ℕ := q - (d + 1); have hy_succ : y + 1 = q - d := by omega
      have hy1_mul : (k + 1) * (y + 1) ≤ m :=
        (Nat.mul_le_mul_left (k + 1) (by omega : y + 1 ≤ q)).trans (Nat.mul_div_le m (k + 1))
      have hring : (k + 1) * (y + 1) = y * k + k + y + 1 := by ring
      let M : ℕ := m - (y + 1); have hmy : m - y = M + 1 := by omega
      have hy_div : y ≤ M / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
      calc (q - (d + 1)) * balancedProd k (m - (q - (d + 1)))
          = y * balancedProd k (M + 1) := by rw [← hmy]
        _ ≤ (y + 1) * balancedProd k M := mul_balancedProd_succ_le hk hy_div
        _ = (q - d) * balancedProd k (m - (q - d)) := by dsimp only [M]; rw [hy_succ]
        _ ≤ balancedProd (k + 1) m := ih (Nat.le_of_succ_le hd)

/-- Balanced integer product inequality: for `1 ≤ k` and `a : Fin k → ℕ` with `∑ i, a i ≤ m`,
`∏ i : Fin k, a i ≤ ∏ i ∈ range k, (m + i) / k`. -/
theorem prod_le_balanced_prod {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (a : Fin k → ℕ)
    (hsum : ∑ i : Fin k, a i ≤ m) :
    ∏ i : Fin k, a i ≤ ∏ i ∈ range k, (m + i) / k := by
  change ∏ i : Fin k, a i ≤ balancedProd k m
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk; revert m a; induction d with
  | zero =>
      intro m a hsum; unfold balancedProd
      rw [Fin.prod_univ_one]; rw [Fin.sum_univ_one] at hsum; simpa [Nat.zero_add] using hsum
  | succ d ih =>
      intro m a hsum; let k' : ℕ := d + 1; have hk' : 1 ≤ k' := Nat.succ_pos d
      have hsum_mul : ∑ i : Fin (k' + 1), (k' + 1) * a i ≤ ∑ _i : Fin (k' + 1), m := by
        rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_le_mul_left (k' + 1) hsum
      rcases exists_le_of_sum_le (s := (univ : Finset (Fin (k' + 1)))) univ_nonempty hsum_mul with
        ⟨i₀, _, hi₀_mul⟩
      have hi₀_div : a i₀ ≤ m / (k' + 1) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hi₀_mul)
      let a' : Fin k' → ℕ := fun j ↦ a (i₀.succAbove j)
      have hsum' : ∑ j : Fin k', a' j ≤ m - a i₀ :=
        Nat.le_sub_of_add_le' ((Fin.sum_univ_succAbove a i₀).symm.trans_le hsum)
      rw [Fin.prod_univ_succAbove a i₀]
      exact (Nat.mul_le_mul_left (a i₀) (ih (m - a i₀) a' hsum')).trans
        (mul_balancedProd_sub_le hk' hi₀_div)

private lemma subtype_injOn_of_subset {V : Type*} [DecidableEq V] {S : Finset V}
    {A : Finset (Finset V)} (hsub : ∀ e ∈ A, e ⊆ S) :
    Set.InjOn (fun e : Finset V ↦ e.subtype (· ∈ S)) A := by
  intro e₁ he₁ e₂ he₂ hEq; dsimp only at hEq
  have hs₁ := hsub e₁ he₁; have hs₂ := hsub e₂ he₂; ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hm : (⟨x, hs₁ hx⟩ : ↥S) ∈ e₁.subtype (· ∈ S) := mem_subtype.mpr hx
    rw [hEq] at hm; exact mem_subtype.mp hm
  · have hm : (⟨x, hs₂ hx⟩ : ↥S) ∈ e₂.subtype (· ∈ S) := mem_subtype.mpr hx
    rw [← hEq] at hm; exact mem_subtype.mp hm

private lemma card_subtype_of_subset {V : Type*} [DecidableEq V] {S t : Finset V} (ht : t ⊆ S) :
    #(t.subtype (· ∈ S)) = #t := by
  rw [← card_image_of_injective _ Subtype.val_injective]
  congr 1; ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨ht hx, hx⟩⟩

/-- For `1 ≤ k`, pairwise disjoint `U : Fin k → Finset V`, and `S : Finset V` of size `m`, at most
`∏ i ∈ range k, (m + i) / k` subsets `e ∈ S.powersetCard k` intersect every `U i` in one vertex. -/
theorem card_crossing_subsets_le_balanced_prod {k m : ℕ} {V : Type*}
    [DecidableEq V] (hk : 1 ≤ k) {U : Fin k → Finset V}
    (hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint U)
    {S : Finset V} (hS : #S = m) :
    #((S.powersetCard k).filter fun e ↦ ∀ i : Fin k, #(e ∩ U i) = 1) ≤
      ∏ i ∈ range k, (m + i) / k := by
  let U' : Fin k → Finset ↥S := fun i ↦ (U i).subtype (· ∈ S)
  have hU'_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint U' := fun i hi j hj hne ↦
    disjoint_left.mpr fun _ hxi hxj ↦
      disjoint_left.mp (hdisj hi hj hne) (mem_subtype.mp hxi) (mem_subtype.mp hxj)
  have hinj := subtype_injOn_of_subset (S := S)
    (A := (S.powersetCard k).filter fun e ↦ ∀ i : Fin k, #(e ∩ U i) = 1)
    fun e he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).1
  have hbij : #((S.powersetCard k).filter fun e ↦ ∀ i : Fin k, #(e ∩ U i) = 1) ≤
      #(crossingEdges (complete k ↥S) U') := by
    rw [← card_image_of_injOn hinj]
    refine card_le_card fun e' he' ↦ ?_
    rcases mem_image.mp he' with ⟨e, he, rfl⟩
    rcases mem_filter.mp he with ⟨heS, hcross⟩
    rcases mem_powersetCard.mp heS with ⟨he_sub, he_card⟩
    refine mem_crossingEdges_iff.mpr ⟨mem_edges_complete.mpr
      (by rw [card_subtype_of_subset he_sub, he_card]), fun i ↦ ?_⟩
    have hinter : e.subtype (· ∈ S) ∩ U' i = (e ∩ U i).subtype (· ∈ S) := by ext y; simp [U']
    rw [hinter, card_subtype_of_subset (inter_subset_left.trans he_sub), hcross i]
  have hsum_le : ∑ i : Fin k, #(U' i) ≤ m := by
    rw [← card_biUnion fun i _ j _ hne ↦ hU'_disj (Set.mem_univ i) (Set.mem_univ j) hne, ← hS]
    exact (card_le_card (subset_univ _)).trans (by simp)
  exact hbij.trans ((card_crossingEdges_complete hU'_disj).le.trans
    (prod_le_balanced_prod hk m (fun i ↦ #(U' i)) hsum_le))

end BalancedProduct

/-! ### Complete hypergraph Turán density upper bound -/

section CompleteUpperBound

/-- On `m ≥ k` vertices, any `K_m^{(k)}`-free `k`-uniform hypergraph misses at least one
`k`-subset, so `ex(m, K_m^{(k)}) ≤ m.choose k - 1`. -/
theorem singleTuranNumber_complete_self_le {k m : ℕ} (hkm : k ≤ m) :
    singleTuranNumber (complete k (Fin m)) m ≤ m.choose k - 1 := by
  rw [singleTuranNumber_def, turanNumber_def]
  refine Finset.sup_le fun H hH ↦ ?_
  have hnot : ¬ (complete k (Fin m)).Embeds H :=
    isFree_singletonFamily_iff.mp (mem_freeHypergraphs_iff.mp hH)
  have hle : #H.edges ≤ m.choose k := by simpa using card_edges_le H
  have hne : #H.edges ≠ m.choose k := fun hEq ↦ by
    have hfull : H.edges = (univ : Finset (Fin m)).powersetCard k :=
      eq_of_subset_of_card_le (edges_subset_powersetCard H)
        (by rw [card_powersetCard, card_univ, Fintype.card_fin, hEq])
    refine hnot (embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id,
      isHom_iff.mpr fun e he ↦ ?_⟩⟩)
    rw [Finset.image_id, hfull, mem_powersetCard]; exact ⟨subset_univ e, mem_edges_complete.mp he⟩
  exact Nat.le_of_lt_succ
    ((Nat.lt_of_le_of_ne hle hne).trans_eq (Nat.sub_add_cancel (Nat.choose_pos hkm)).symm)

/-- For `k ≤ m`, the Turán density of `K_m^{(k)}` satisfies
`π(K_m^{(k)}) ≤ 1 - 1 / m.choose k`. -/
theorem singleTuranDensity_complete_le_one_sub_inv_choose {k m : ℕ} (hkm : k ≤ m) :
    singleTuranDensity (complete k (Fin m)) ≤ 1 - 1 / (m.choose k : ℝ) := by
  have hc_pos_nat : 1 ≤ m.choose k := Nat.choose_pos hkm
  have hc_pos : (0 : ℝ) < (m.choose k : ℝ) := by exact_mod_cast hc_pos_nat
  have hex_le : (singleTuranNumber (complete k (Fin m)) m : ℝ) ≤ (m.choose k : ℝ) - 1 := by
    have hcast : (singleTuranNumber (complete k (Fin m)) m : ℝ) ≤ ((m.choose k - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (singleTuranNumber_complete_self_le hkm)
    rwa [Nat.cast_sub hc_pos_nat, Nat.cast_one] at hcast
  calc singleTuranDensity (complete k (Fin m))
      ≤ (singleTuranNumber (complete k (Fin m)) m : ℝ) / (m.choose k : ℝ) :=
        singleTuranDensity_le_singleTuranNumber_div_choose (complete k (Fin m)) hkm
    _ ≤ ((m.choose k : ℝ) - 1) / (m.choose k : ℝ) :=
        div_le_div_of_nonneg_right hex_le hc_pos.le
    _ = 1 - 1 / (m.choose k : ℝ) := by rw [sub_div, div_self hc_pos.ne']

/-- If `F'` embeds into a `k`-uniform hypergraph `F` on `m` vertices (`k ≤ m`), then
`π(F') ≤ 1 - 1 / m.choose k`. -/
theorem singleTuranDensity_le_one_sub_inv_choose_of_embeds {k m : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq V] (hkm : k ≤ m)
    {F : UniformHypergraph k V} (hV : Fintype.card V = m)
    {F' : UniformHypergraph k U} (hsub : F'.Embeds F) :
    singleTuranDensity F' ≤ 1 - 1 / (m.choose k : ℝ) := by
  rcases embeds_iff.mp hsub with ⟨f, hf⟩
  let e : V ≃ Fin m := Fintype.equivFinOfCardEq hV
  have hginj : Function.Injective (e ∘ f) := e.injective.comp (isEmbed_iff.mp hf).1
  have hemb_K : F'.Embeds (complete k (Fin m)) :=
    embeds_iff.mpr ⟨e ∘ f, isEmbed_iff.mpr ⟨hginj, isHom_complete_right_of_injective hginj⟩⟩
  exact (singleTuranDensity_mono_of_embeds hemb_K).trans
    (singleTuranDensity_complete_le_one_sub_inv_choose hkm)

end CompleteUpperBound

/-! ### Sub-sampling pigeonhole lemma -/

section Subsampling

private lemma exists_update_crossingEdges_le {k n s w : ℕ}
    (hw1 : 1 ≤ w) (hws : w ≤ s) (H : UniformHypergraph k (Fin n))
    {A : Fin k → Finset (Fin n)} (hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint A)
    (j : Fin k) (hAj : #(A j) = s) :
    ∃ S_j : Finset (Fin n), S_j ⊆ A j ∧ #S_j = w ∧
      #(crossingEdges H (Function.update A j S_j)) * s ≤ #(crossingEdges H A) * w := by
  classical
  have hs1 : 1 ≤ s := le_trans hw1 hws
  have hfilter_eq : ∀ S_j ∈ (A j).powersetCard w,
      crossingEdges H (Function.update A j S_j) =
        (crossingEdges H A).filter fun e ↦ e ∩ A j ⊆ S_j := by
    intro S_j hS_j
    have hS_sub : S_j ⊆ A j := (mem_powersetCard.mp hS_j).1
    ext e; simp only [mem_crossingEdges_iff, mem_filter]
    refine ⟨fun ⟨heH, hcross⟩ ↦ ?_, fun ⟨⟨heH, hcross⟩, hsub_e⟩ ↦ ⟨heH, fun i ↦ ?_⟩⟩
    · have hother : ∀ i : Fin k, i ≠ j → #(e ∩ A i) = 1 := fun i hij ↦ by
        have hc := hcross i; rwa [Function.update_of_ne hij] at hc
      have hcard_Sj : #(e ∩ S_j) = 1 := by have hc := hcross j; rwa [Function.update_self] at hc
      have hsum_le : ∑ i : Fin k, #(e ∩ A i) ≤ k := by
        rw [← card_biUnion fun i₁ _ i₂ _ hne ↦ Disjoint.mono inter_subset_right inter_subset_right
          (hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne)]
        refine (card_le_card fun x hx ↦ ?_).trans (H.edge_card e heH).le
        rcases mem_biUnion.mp hx with ⟨_, _, hxi⟩; exact (mem_inter.mp hxi).1
      have hsum_erase : ∑ i ∈ univ.erase j, #(e ∩ A i) = k - 1 := by
        rw [sum_congr rfl fun i hi ↦ hother i (mem_erase.mp hi).1, sum_const,
          card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hsplit := add_sum_erase univ (fun i ↦ #(e ∩ A i)) (mem_univ j)
      have hge1 : 1 ≤ #(e ∩ A j) :=
        hcard_Sj.symm.le.trans (card_le_card (inter_subset_inter_left hS_sub))
      have hk1 : 1 ≤ k := Fin.pos j
      have hAj1 : #(e ∩ A j) = 1 := by omega
      refine ⟨⟨heH, fun i ↦ if hij : i = j then hij ▸ hAj1 else hother i hij⟩, ?_⟩
      have heq_inter : e ∩ S_j = e ∩ A j :=
        eq_of_subset_of_card_le (inter_subset_inter_left hS_sub) (by rw [hcard_Sj, hAj1])
      exact heq_inter ▸ inter_subset_right
    · by_cases hij : i = j
      · subst hij; rw [Function.update_self, Subset.antisymm (inter_subset_inter_left hS_sub)
          (subset_inter inter_subset_left hsub_e)]
        exact hcross i
      · rw [Function.update_of_ne hij]; exact hcross i
  have hcount_sup : ∀ x ∈ A j,
      #(((A j).powersetCard w).filter (x ∈ ·)) = (s - 1).choose (w - 1) := fun x hx ↦ by
    have hbij : (((A j).powersetCard w).filter (x ∈ ·)).card =
        (((A j).erase x).powersetCard (w - 1)).card := by
      refine card_bij (fun S _ ↦ S.erase x) ?_ ?_ ?_
      · intro S hS
        rcases mem_filter.mp hS with ⟨hSw, hxS⟩
        rcases mem_powersetCard.mp hSw with ⟨hSsub, hScard⟩
        refine mem_powersetCard.mpr ⟨fun y hy ↦ mem_erase.mpr ⟨(mem_erase.mp hy).1,
          hSsub (mem_erase.mp hy).2⟩, by rw [card_erase_of_mem hxS, hScard]⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        rw [← insert_erase (mem_filter.mp hS₁).2, ← insert_erase (mem_filter.mp hS₂).2, hEq]
      · intro T hT
        rcases mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
        have hxT : x ∉ T := fun hmem ↦ (mem_erase.mp (hTsub hmem)).1 rfl
        refine ⟨insert x T, mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset_iff.mpr ⟨hx, hTsub.trans (erase_subset x (A j))⟩, ?_⟩,
          mem_insert_self x T⟩, erase_insert hxT⟩
        rw [card_insert_of_notMem hxT, hTcard, Nat.sub_add_cancel hw1]
    rw [hbij, card_powersetCard, card_erase_of_mem hx, hAj]
  have hsum_eq : ∑ S_j ∈ (A j).powersetCard w,
      (#(crossingEdges H (Function.update A j S_j)) * s) =
      ∑ _S_j ∈ (A j).powersetCard w, (#(crossingEdges H A) * w) := by
    rw [← sum_mul, sum_congr rfl fun S_j hS_j ↦ congrArg card (hfilter_eq S_j hS_j)]
    simp only [card_filter]; rw [sum_comm]
    have hper_e : ∀ e ∈ crossingEdges H A,
        (∑ x ∈ (A j).powersetCard w, if e ∩ A j ⊆ x then 1 else 0) =
          (s - 1).choose (w - 1) := fun e he ↦ by
      rcases card_eq_one.mp ((mem_crossingEdges_iff.mp he).2 j) with ⟨v, hv⟩
      rw [hv]; simp only [singleton_subset_iff, ← card_filter]
      exact hcount_sup v (mem_inter.mp (hv ▸ mem_singleton_self v)).2
    rw [sum_congr rfl hper_e, sum_const, smul_eq_mul, sum_const, card_powersetCard, hAj,
      smul_eq_mul]
    have hident : s * (s - 1).choose (w - 1) = s.choose w * w := by
      have h := Nat.add_one_mul_choose_eq (s - 1) (w - 1)
      rwa [Nat.sub_add_cancel hs1, Nat.sub_add_cancel hw1] at h
    nlinarith
  have hne_pow : ((A j).powersetCard w).Nonempty :=
    card_pos.mp (by rw [card_powersetCard, hAj]; exact Nat.choose_pos hws)
  rcases exists_le_of_sum_le hne_pow (le_of_eq hsum_eq) with ⟨S_j, hS_j, hle⟩
  exact ⟨S_j, (mem_powersetCard.mp hS_j).1, (mem_powersetCard.mp hS_j).2, hle⟩

/-- Sub-sampling pigeonhole lemma: given `k ≥ 1`, `1 ≤ w ≤ s`, and `k` pairwise disjoint vertex
sets `U i` of size `s` in `Fin n`, there exist subsets `W j ⊆ U j` (`j ≠ 0`) of size `w` with
`W 0 = U 0` satisfying `#(crossingEdges H W) * s ^ (k - 1) ≤ #(crossingEdges H U) * w ^ (k - 1)`. -/
theorem exists_subsampled_crossing_partition {k n s w : ℕ}
    (hk : 1 ≤ k) (hw1 : 1 ≤ w) (hws : w ≤ s) (H : UniformHypergraph k (Fin n))
    {U : Fin k → Finset (Fin n)} (hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint U)
    (hcard : ∀ i : Fin k, #(U i) = s) :
    ∃ W : Fin k → Finset (Fin n),
      W ⟨0, hk⟩ = U ⟨0, hk⟩ ∧ (∀ j : Fin k, j ≠ ⟨0, hk⟩ → W j ⊆ U j ∧ #(W j) = w) ∧
      #(crossingEdges H W) * s ^ (k - 1) ≤ #(crossingEdges H U) * w ^ (k - 1) := by
  suffices ∀ r ≤ k - 1, ∃ W : Fin k → Finset (Fin n),
      (Set.univ : Set (Fin k)).PairwiseDisjoint W ∧ W ⟨0, hk⟩ = U ⟨0, hk⟩ ∧
      (∀ j : Fin k, 1 ≤ j.val → j.val ≤ r → W j ⊆ U j ∧ #(W j) = w) ∧
      (∀ j : Fin k, r < j.val → W j = U j) ∧
      #(crossingEdges H W) * s ^ r ≤ #(crossingEdges H U) * w ^ r by
    rcases this (k - 1) (le_refl _) with ⟨W, _, hW0, hWle, _, hWbound⟩
    refine ⟨W, hW0, fun j hj ↦ hWle j ?_ (by omega), hWbound⟩
    have : j.val ≠ 0 := fun hEq ↦ hj (Fin.ext hEq); omega
  intro r; induction r with
  | zero => intro _; exact ⟨U, hdisj, rfl, fun _ hj1 hj0 ↦ by omega, fun _ _ ↦ rfl, by simp⟩
  | succ r ih =>
      intro hr; rcases ih (Nat.le_of_succ_le hr) with ⟨A, hAdisj, hA0, hAle, hAgt, hAbound⟩
      let j₀ : Fin k := ⟨r + 1, by omega⟩
      have hAj₀ : #(A j₀) = s := by rw [hAgt j₀ (Nat.lt_succ_self r), hcard j₀]
      rcases exists_update_crossingEdges_le hw1 hws H hAdisj j₀ hAj₀ with
        ⟨S_j, hS_sub, hS_card, hS_bound⟩
      let W : Fin k → Finset (Fin n) := Function.update A j₀ S_j
      have hsub_A : ∀ i : Fin k, W i ⊆ A i := fun i ↦
        if hij : i = j₀ then by subst hij; simpa [W] using hS_sub else by simp [W, hij]
      have hWdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint W :=
        fun i₁ hi₁ i₂ hi₂ hne ↦ Disjoint.mono (hsub_A i₁) (hsub_A i₂) (hAdisj hi₁ hi₂ hne)
      have h0_ne : (⟨0, hk⟩ : Fin k) ≠ j₀ := fun hEq ↦ by
        have := congrArg Fin.val hEq; simp [j₀] at this
      refine ⟨W, hWdisj, by simp [W, h0_ne, hA0], ?_, ?_, ?_⟩
      · intro j hj1 hj_le; by_cases hjj₀ : j = j₀
        · subst hjj₀; simp only [W, Function.update_self]
          rw [hAgt j₀ (Nat.lt_succ_self r)] at hS_sub; exact ⟨hS_sub, hS_card⟩
        · have : j.val ≠ r + 1 := fun hEq ↦ hjj₀ (Fin.ext hEq)
          simpa [W, hjj₀] using hAle j hj1 (by omega)
      · intro j hj_gt
        have hjj₀ : j ≠ j₀ := fun hEq ↦ by have := congrArg Fin.val hEq; simp [j₀] at this; omega
        simp only [W, Function.update_of_ne hjj₀]; exact hAgt j (Nat.lt_of_succ_lt hj_gt)
      · calc #(crossingEdges H W) * s ^ (r + 1)
            = (#(crossingEdges H W) * s) * s ^ r := by ring
          _ ≤ (#(crossingEdges H A) * w) * s ^ r := Nat.mul_le_mul_right (s ^ r) hS_bound
          _ = (#(crossingEdges H A) * s ^ r) * w := by ring
          _ ≤ (#(crossingEdges H U) * w ^ r) * w := Nat.mul_le_mul_right w hAbound
          _ = #(crossingEdges H U) * w ^ (r + 1) := by ring

end Subsampling

/-! ### General separation criterion -/

section MainCriterion

private lemma singleTuranDensity_lt_of_eventually_add_pow_le {k : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] {F' : UniformHypergraph k U} {F : UniformHypergraph k V}
    {γ : ℝ} (hγ : 0 < γ) {N₀ : ℕ}
    (hbound : ∀ n ≥ N₀,
      (singleTuranNumber F' n : ℝ) + γ * (n : ℝ) ^ k ≤ (singleTuranNumber F n : ℝ)) :
    singleTuranDensity F' < singleTuranDensity F := by
  have hk_fac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have ht₁ : Tendsto
      (fun n : ℕ ↦ (k.factorial : ℝ) * (singleTuranNumber F' n : ℝ) / (n : ℝ) ^ k +
        (k.factorial : ℝ) * γ)
      atTop (nhds (singleTuranDensity F' + (k.factorial : ℝ) * γ)) :=
    (tendsto_factorial_mul_singleTuranNumber_div_pow F').add tendsto_const_nhds
  have hev : (fun n : ℕ ↦ (k.factorial : ℝ) * (singleTuranNumber F' n : ℝ) / (n : ℝ) ^ k +
      (k.factorial : ℝ) * γ) ≤ᶠ[atTop]
      (fun n : ℕ ↦ (k.factorial : ℝ) * (singleTuranNumber F n : ℝ) / (n : ℝ) ^ k) := by
    refine eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound n (le_trans (le_max_left _ _) hn)) hk_fac_pos.le)
      hpow_pos.le
    have hlhs : (k.factorial : ℝ) * ((singleTuranNumber F' n : ℝ) + γ * (n : ℝ) ^ k) /
        (n : ℝ) ^ k = (k.factorial : ℝ) * (singleTuranNumber F' n : ℝ) / (n : ℝ) ^ k +
          (k.factorial : ℝ) * γ := by
      have hne : (n : ℝ) ^ k ≠ 0 := hpow_pos.ne'; field_simp [hne]
    rwa [hlhs] at hdiv
  have hlim := le_of_tendsto_of_tendsto ht₁ (tendsto_factorial_mul_singleTuranNumber_div_pow F) hev
  have hpos : 0 < (k.factorial : ℝ) * γ := mul_pos hk_fac_pos hγ
  linarith

private lemma choose_le_pow_nat (a k : ℕ) : a.choose k ≤ a ^ k :=
  (Nat.choose_eq_descFactorial_div_factorial a k).le.trans
    ((Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow a k))

private lemma pow_pred_mul_real (x : ℝ) {k : ℕ} (hk1 : 1 ≤ k) : x ^ k = x * x ^ (k - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']

private lemma le_two_mul_div {n t T : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) (h2Tn : 2 * T ≤ n) :
    n ≤ 2 * T * (n / t) := by
  have hs2 : 2 ≤ n / t :=
    (Nat.le_div_iff_mul_le ht1).mpr ((Nat.mul_le_mul_left 2 htT).trans h2Tn)
  calc n = t * (n / t) + n % t := (Nat.div_add_mod n t).symm
    _ ≤ t * (n / t) + t := Nat.add_le_add_left (Nat.mod_lt n ht1).le _
    _ ≤ t * (2 * (n / t)) := by nlinarith
    _ ≤ (2 * T) * (n / t) := by nlinarith

private lemma singleTuranNumber_eq_zero_of_edges_empty {k : ℕ} {U : Type*} [Fintype U]
    {F' : UniformHypergraph k U} (hF'empty : F'.edges = ∅) {n : ℕ} (hun : Fintype.card U ≤ n) :
    singleTuranNumber F' n = 0 := by
  have hemb_all : ∀ H : UniformHypergraph k (Fin n), F'.Embeds H := fun H ↦ by
    let g : U → Fin n := fun u ↦ Fin.castLE hun (Fintype.equivFin U u)
    have hginj : Function.Injective g :=
      (Fin.castLE_injective hun).comp (Fintype.equivFin U).injective
    refine embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rw [hF'empty] at he; exact absurd he (notMem_empty e)
  rw [singleTuranNumber_def, turanNumber_def]
  have hbot : freeHypergraphs k (singletonFamily F') n = ∅ := by
    ext H; simp only [notMem_empty, iff_false]
    intro hH
    exact (isFree_singletonFamily_iff.mp (mem_freeHypergraphs_iff.mp hH)) (hemb_all H)
  rw [hbot, Finset.sup_empty, bot_eq_zero]

private lemma singleTuranDensity_lt_of_cond1_edges_empty {k m : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) (hkm : k < m)
    {F : UniformHypergraph k V} (hV : Fintype.card V = m)
    {F' : UniformHypergraph k U} (hF'empty : F'.edges = ∅) (hsub : F'.Embeds F)
    (hcond1 : singleTuranNumber F' m + (∏ i ∈ range k, (m + i) / k) < #F.edges) :
    singleTuranDensity F' < singleTuranDensity F := by
  have hk1 : 1 ≤ k := by omega
  have hUm : Fintype.card U ≤ m := by
    rcases embeds_iff.mp hsub with ⟨g, hg⟩
    rw [← hV]; exact Fintype.card_le_of_injective g (isEmbed_iff.mp hg).1
  let γ : ℝ := 1 / (2 * (k : ℝ)) ^ k
  refine singleTuranDensity_lt_of_eventually_add_pow_le (by positivity : 0 < γ)
    (N₀ := max m (2 * k)) fun n hn ↦ ?_
  have hmn : m ≤ n := le_trans (le_max_left _ _) hn
  have h2kn : 2 * k ≤ n := le_trans (le_max_right _ _) hn
  have hF'0 : singleTuranNumber F' n = 0 :=
    singleTuranNumber_eq_zero_of_edges_empty hF'empty (hUm.trans hmn)
  let s : ℕ := n / k
  have hk_pos : 0 < k := by omega
  have hks : k * s ≤ n := Nat.mul_div_le n k
  let U_bal : Fin k → Finset (Fin n) := fun i ↦
    (univ : Finset (Fin s)).image fun j ↦ ⟨i.val * s + j.val, by nlinarith [i.isLt, j.isLt]⟩
  have hUcard : ∀ i : Fin k, #(U_bal i) = s := fun i ↦ by
    have hinj : Function.Injective (fun j : Fin s ↦
        (⟨i.val * s + j.val, by nlinarith [i.isLt, j.isLt]⟩ : Fin n)) :=
      fun j₁ j₂ hEq ↦ Fin.ext (by have := Fin.mk.inj hEq; omega)
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hUdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint U_bal := by
    intro i₁ _ i₂ _ hne
    refine disjoint_left.mpr ?_
    intro x hx₁ hx₂
    rcases mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
    rcases mem_image.mp hx₂ with ⟨j₂, _, hj₂⟩
    have hv : i₁.val * s + j₁.val = i₂.val * s + j₂.val := congrArg Fin.val hj₂.symm
    have hi_eq : i₁.val = i₂.val := by
      have h1 : (i₁.val * s + j₁.val) / s = i₁.val := by
        have hs_pos : 0 < s := Nat.div_pos (by omega) hk_pos
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt j₁.isLt, zero_add]
      have h2 : (i₂.val * s + j₂.val) / s = i₂.val := by
        have hs_pos : 0 < s := Nat.div_pos (by omega) hk_pos
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt j₂.isLt, zero_add]
      rw [hv] at h1; exact h1.symm.trans h2
    exact hne (Fin.ext hi_eq)
  let H₁ : UniformHypergraph k (Fin n) :=
    { edges := crossingEdges (complete k (Fin n)) U_bal
      edge_card := fun e he ↦ mem_edges_complete.mp (mem_crossingEdges_iff.mp he).1 }
  have hH₁_card : #H₁.edges = s ^ k := by
    change #(crossingEdges (complete k (Fin n)) U_bal) = s ^ k
    rw [card_crossingEdges_complete hUdisj]; simp [hUcard]
  have hH₁_free : ¬ F.Embeds H₁ := by
    intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    let S : Finset (Fin n) := univ.image f
    have hScard : #S = m := by rw [card_image_of_injective _ hfinj, card_univ, hV]
    let E_F : Finset (Finset (Fin n)) := F.edges.image fun e ↦ e.image f
    have hE_F_card : #E_F = #F.edges := card_image_of_injective _ (Finset.image_injective hfinj)
    have hE_F_sub : E_F ⊆ (S.powersetCard k).filter fun e ↦ ∀ i : Fin k, #(e ∩ U_bal i) = 1 := by
      intro e' he'; rcases mem_image.mp he' with ⟨e, he, rfl⟩
      rcases mem_crossingEdges_iff.mp ((isHom_iff.mp hfhom) e he) with ⟨hek, hcross⟩
      exact mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨image_subset_image (subset_univ e), mem_edges_complete.mp hek⟩,
          hcross⟩
    have htot : #F.edges ≤ ∏ i ∈ range k, (m + i) / k := by
      rw [← hE_F_card]
      exact (card_le_card hE_F_sub).trans
        (card_crossing_subsets_le_balanced_prod hk1 hUdisj hScard)
    omega
  have hle_ex : (s : ℝ) ^ k ≤ (singleTuranNumber F n : ℝ) := by
    have hnat : s ^ k ≤ singleTuranNumber F n := by
      rw [← hH₁_card]; exact card_edges_le_singleTuranNumber hH₁_free
    exact_mod_cast hnat
  have hn_le_s : n ≤ 2 * k * s := le_two_mul_div hk1 (le_refl k) h2kn
  have hs_ge : (n : ℝ) / (2 * (k : ℝ)) ≤ (s : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hcast : (n : ℝ) ≤ 2 * (k : ℝ) * (s : ℝ) := by exact_mod_cast hn_le_s
    linarith
  have hpow : γ * (n : ℝ) ^ k ≤ (s : ℝ) ^ k := by
    calc γ * (n : ℝ) ^ k = ((n : ℝ) / (2 * (k : ℝ))) ^ k := by
          dsimp [γ]; rw [div_pow, one_div, inv_mul_eq_div]
      _ ≤ (s : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hs_ge k
  rw [hF'0, Nat.cast_zero, zero_add]
  exact hpow.trans hle_ex

/-- General Turán density separation criterion (`2 ≤ k`): if `m > k ≥ 2`, `F` is a `k`-uniform
hypergraph on `m` vertices, and `F'` embeds into `F`, then `singleTuranDensity F' <
singleTuranDensity F` whenever either `ex(m, F') + ∏_{i=0}^{k-1} ⌊(m + i) / k⌋ < #F.edges`, or
`F'.edges.Nonempty` and every `k`-partition `P` of `V` whose part `P 0` intersects every edge of
`F` admits `j ≠ 0` such that `F'` embeds into `deleteVertices F (P j)`. -/
theorem singleTuranDensity_lt_of_separation_of_two_le {k m : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) (hkm : k < m)
    (F : UniformHypergraph k V) (hV : Fintype.card V = m)
    (F' : UniformHypergraph k U) (hsub : F'.Embeds F)
    (hcond :
      singleTuranNumber F' m + (∏ i ∈ range k, (m + i) / k) < #F.edges ∨
      (F'.edges.Nonempty ∧
        ∀ P : Fin k → Finset V,
          (Set.univ : Set (Fin k)).PairwiseDisjoint P →
          univ.biUnion P = univ →
          (∀ e ∈ F.edges, (e ∩ P ⟨0, Nat.zero_lt_of_lt hk⟩).Nonempty) →
          ∃ j : Fin k, j ≠ ⟨0, Nat.zero_lt_of_lt hk⟩ ∧ F'.Embeds (deleteVertices F (P j)))) :
    singleTuranDensity F' < singleTuranDensity F := by
  classical
  by_cases hF'ne : F'.edges.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hF'ne
    rcases hcond with hcond1 | ⟨hbad, _⟩
    · exact singleTuranDensity_lt_of_cond1_edges_empty hk hkm hV hF'ne hsub hcond1
    · exact absurd hbad (by simp [hF'ne])
  have hk1 : 1 ≤ k := by omega
  have hm_choose_pos : (0 : ℝ) < (m.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkm.le)
  let c₀ : ℝ := 1 / (2 * (m.choose k : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  have hπ_upper : singleTuranDensity F' + c₀ ≤ 1 - c₀ := by
    have h1 := singleTuranDensity_le_one_sub_inv_choose_of_embeds hkm.le hV hsub
    have h2 : 1 / (m.choose k : ℝ) = 2 * c₀ := by dsimp [c₀]; field_simp
    linarith
  have hF'_not_empty : ∀ n : ℕ, ¬ F'.Embeds (empty k (Fin n)) := fun n hemb ↦ by
    rcases hF'ne with ⟨e₀, he₀⟩; rcases embeds_iff.mp hemb with ⟨g, hg⟩
    have hmem := (isHom_iff.mp (isEmbed_iff.mp hg).2) e₀ he₀
    rw [edges_empty] at hmem; exact notMem_empty _ hmem
  rcases exists_crossing_partition_of_two_le hc₀_pos hk F' with ⟨T₀, N₁, hPart⟩
  have hT₀_pos : 1 ≤ T₀ := by
    rcases hPart (max N₁ 1) (le_max_left _ _) (empty k (Fin (max N₁ 1)))
      (hF'_not_empty (max N₁ 1)) with ⟨t₀, _, ⟨ht₀1, ht₀T⟩, _⟩
    exact le_trans ht₀1 ht₀T
  rcases hcond with hcond1 | ⟨_, hcond2⟩
  · let γ₁ : ℝ := c₀ / (2 * (T₀ : ℝ)) ^ k
    refine singleTuranDensity_lt_of_eventually_add_pow_le (by positivity : 0 < γ₁)
      (N₀ := max N₁ (2 * T₀)) fun n hn ↦ ?_
    rcases exists_not_embeds_card_edges_eq_singleTuranNumber (hF'_not_empty n) with
      ⟨H, hHfree, hHcard⟩
    rcases hPart n (le_trans (le_max_left _ _) hn) H hHfree with
      ⟨t₀, U_p, ⟨ht₀1, ht₀T⟩, hs1, hUdisj, hUcard, hcross_le, _⟩
    let s : ℕ := n / t₀
    have hn_le_s : n ≤ 2 * T₀ * s := le_two_mul_div ht₀1 ht₀T (le_trans (le_max_right _ _) hn)
    let C_all : Finset (Finset (Fin n)) := crossingEdges (complete k (Fin n)) U_p
    have hC_all_card : #C_all = s ^ k := by
      rw [card_crossingEdges_complete hUdisj]; simp [hUcard, s]
    have hinter_eq : H.edges ∩ C_all = crossingEdges H U_p := by
      ext e; simp only [C_all, mem_inter, mem_crossingEdges_iff, mem_edges_complete]
      exact ⟨fun ⟨heH, _, hc⟩ ↦ ⟨heH, hc⟩, fun ⟨heH, hc⟩ ↦ ⟨heH, H.edge_card e heH, hc⟩⟩
    let H₁ : UniformHypergraph k (Fin n) :=
      { edges := H.edges ∪ C_all
        edge_card := fun e he ↦ (mem_union.mp he).elim (H.edge_card e)
          fun heC ↦ mem_edges_complete.mp (mem_crossingEdges_iff.mp heC).1 }
    have hH₁_card_nat : #H₁.edges + #(crossingEdges H U_p) = #H.edges + s ^ k := by
      change #(H.edges ∪ C_all) + _ = _
      rw [← hinter_eq, card_union_add_card_inter, hC_all_card]
    have hH₁_free : ¬ F.Embeds H₁ := by
      intro hemb
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
      let S : Finset (Fin n) := univ.image f
      have hScard : #S = m := by rw [card_image_of_injective _ hfinj, card_univ, hV]
      have hsub_ind_free : ¬ F'.Embeds (inducedSubgraph H S) := fun hemb' ↦
        hHfree (embeds_iff.mpr ⟨(embeds_inducedSubgraph_iff.mp hemb').choose,
          (embeds_inducedSubgraph_iff.mp hemb').choose_spec.1⟩)
      have hind_le : #(H.edges.filter (· ⊆ S)) ≤ singleTuranNumber F' m := by
        have hcard_eq : #(inducedSubgraph H S).edges = #(H.edges.filter (· ⊆ S)) := by
          rw [edges_inducedSubgraph]
          exact card_image_of_injOn (subtype_injOn_of_subset fun _ he ↦ (mem_filter.mp he).2)
        have hle := card_edges_le_singleTuranNumber_of_fintype hsub_ind_free
        rwa [Fintype.card_coe, hScard, hcard_eq] at hle
      let E_F : Finset (Finset (Fin n)) := F.edges.image fun e ↦ e.image f
      have hE_F_card : #E_F = #F.edges :=
        card_image_of_injective _ (Finset.image_injective hfinj)
      have hE_F_sub : E_F ⊆ (H.edges.filter (· ⊆ S)) ∪
          ((S.powersetCard k).filter fun e ↦ ∀ i : Fin k, #(e ∩ U_p i) = 1) := by
        intro e' he'; rcases mem_image.mp he' with ⟨e, he, rfl⟩
        have he'S : e.image f ⊆ S := image_subset_image (subset_univ e)
        rcases mem_union.mp ((isHom_iff.mp hfhom) e he) with he'H | he'C
        · exact mem_union_left _ (mem_filter.mpr ⟨he'H, he'S⟩)
        · rcases mem_crossingEdges_iff.mp he'C with ⟨hek, hcross⟩
          exact mem_union_right _ (mem_filter.mpr
            ⟨mem_powersetCard.mpr ⟨he'S, mem_edges_complete.mp hek⟩, hcross⟩)
      have htot : #F.edges ≤ singleTuranNumber F' m + ∏ i ∈ range k, (m + i) / k := by
        rw [← hE_F_card]
        exact ((card_le_card hE_F_sub).trans (card_union_le _ _)).trans
          (Nat.add_le_add hind_le (card_crossing_subsets_le_balanced_prod hk1 hUdisj hScard))
      omega
    have hH₁_le_ex : (#H₁.edges : ℝ) ≤ (singleTuranNumber F n : ℝ) :=
      Nat.cast_le.mpr (card_edges_le_singleTuranNumber hH₁_free)
    have hcross_le' : (#(crossingEdges H U_p) : ℝ) ≤ (1 - c₀) * (s : ℝ) ^ k :=
      hcross_le.trans (mul_le_mul_of_nonneg_right hπ_upper (by positivity))
    have hH₁_real : (#H.edges : ℝ) + c₀ * (s : ℝ) ^ k ≤ (#H₁.edges : ℝ) := by
      have hcast : (#H₁.edges : ℝ) + (#(crossingEdges H U_p) : ℝ) =
          (#H.edges : ℝ) + (s : ℝ) ^ k := by exact_mod_cast hH₁_card_nat
      linarith
    have hs_div : (n : ℝ) / (2 * (T₀ : ℝ)) ≤ (s : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hcast : (n : ℝ) ≤ 2 * (T₀ : ℝ) * (s : ℝ) := by exact_mod_cast hn_le_s
      linarith
    have hpow_ge : γ₁ * (n : ℝ) ^ k ≤ c₀ * (s : ℝ) ^ k := by
      calc γ₁ * (n : ℝ) ^ k = c₀ * ((n : ℝ) / (2 * (T₀ : ℝ))) ^ k := by
            dsimp [γ₁]; rw [div_pow]; ring
        _ ≤ c₀ * (s : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs_div k) hc₀_pos.le
    rw [← hHcard]; linarith
  · rcases exists_nat_gt (max 1 ((2 * (k - 1 : ℝ) ^ k) / c₀)) with ⟨M, hM_gt⟩
    have hM1_real : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
    have hM1 : 1 ≤ M := by exact_mod_cast hM1_real.le
    have hk_div_M : (k - 1 : ℝ) ^ k / (M : ℝ) ≤ c₀ / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ hc₀_pos).mp ((le_max_right _ _).trans hM_gt.le)
      linarith
    let γ₂ : ℝ := (c₀ / 2) / (4 * (M : ℝ) * (T₀ : ℝ)) ^ k
    refine singleTuranDensity_lt_of_eventually_add_pow_le (by positivity : 0 < γ₂)
      (N₀ := max N₁ (2 * M * T₀)) fun n hn ↦ ?_
    have h2MT₀n : 2 * M * T₀ ≤ n := le_trans (le_max_right _ _) hn
    rcases exists_not_embeds_card_edges_eq_singleTuranNumber (hF'_not_empty n) with
      ⟨H, hHfree, hHcard⟩
    rcases hPart n (le_trans (le_max_left _ _) hn) H hHfree with
      ⟨t₀, U_p, ⟨ht₀1, ht₀T⟩, hs1, hUdisj, hUcard, hcross_le, _⟩
    let s : ℕ := n / t₀
    have hs_ge_2M : 2 * M ≤ s :=
      (Nat.le_div_iff_mul_le ht₀1).mpr ((Nat.mul_le_mul_left (2 * M) ht₀T).trans h2MT₀n)
    let w : ℕ := s / M
    have hw1 : 1 ≤ w := (Nat.le_div_iff_mul_le hM1).mpr (by omega)
    have hws : w ≤ s := Nat.div_le_self s M
    have hn_le_w : n ≤ 4 * M * T₀ * w := by
      have hs_le_w : s ≤ 2 * M * w := le_two_mul_div hM1 (le_refl M) hs_ge_2M
      have hn_le_s : n ≤ 2 * T₀ * s := le_two_mul_div ht₀1 ht₀T (by nlinarith)
      nlinarith
    let i₀ : Fin k := ⟨0, Nat.zero_lt_of_lt hk⟩
    rcases exists_subsampled_crossing_partition hk1 hw1 hws H hUdisj hUcard with
      ⟨W, hW0, hWrest, hW_sub_bound⟩
    have hsub_U : ∀ j : Fin k, W j ⊆ U_p j := fun j ↦
      if hj0 : j = i₀ then hj0 ▸ hW0.le else (hWrest j hj0).1
    have hWdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint W :=
      fun i₁ hi₁ i₂ hi₂ hne ↦ Disjoint.mono (hsub_U i₁) (hsub_U i₂) (hUdisj hi₁ hi₂ hne)
    let W_rest : Finset (Fin n) := (univ.erase i₀).biUnion W
    have hW_rest_card : #W_rest ≤ (k - 1) * w := card_biUnion_le.trans (by
      rw [sum_congr rfl fun j hj ↦ (hWrest j (mem_erase.mp hj).1).2, sum_const,
        card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, smul_eq_mul])
    have hU0_disj_Wrest : Disjoint (U_p i₀) W_rest := disjoint_left.mpr fun _ hx0 hxW ↦ by
      rcases mem_biUnion.mp hxW with ⟨j, hj, hxj⟩
      exact disjoint_left.mp
        (hUdisj (Set.mem_univ i₀) (Set.mem_univ j) (mem_erase.mp hj).1.symm)
        hx0 ((hWrest j (mem_erase.mp hj).1).1 hxj)
    let C_W : Finset (Finset (Fin n)) := crossingEdges (complete k (Fin n)) W
    have hC_W_card : #C_W = s * w ^ (k - 1) := by
      rw [card_crossingEdges_complete hWdisj, ← mul_prod_erase univ (fun j ↦ #(W j)) (mem_univ i₀),
        hW0, hUcard i₀, prod_congr rfl fun j hj ↦ (hWrest j (mem_erase.mp hj).1).2, prod_const,
        card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    have hC_W_not_sub : ∀ e ∈ C_W, ¬ (e ⊆ W_rest) := fun e he hsub_e ↦ by
      rcases card_pos.mp (by rw [(mem_crossingEdges_iff.mp he).2 i₀]; omega) with ⟨x, hx⟩
      exact disjoint_left.mp hU0_disj_Wrest (hW0 ▸ (mem_inter.mp hx).2)
        (hsub_e (mem_inter.mp hx).1)
    let H_del : Finset (Finset (Fin n)) := H.edges.filter fun e ↦ ¬ (e ⊆ W_rest)
    have hH_del_split : #H_del + #(H.edges.filter (· ⊆ W_rest)) = #H.edges := by
      have hEq : H_del = H.edges \ H.edges.filter (· ⊆ W_rest) := by
        ext e; simp only [H_del, Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hEq]; exact card_sdiff_add_card_eq_card (filter_subset (· ⊆ W_rest) H.edges)
    have hdel_le : #(H.edges.filter (· ⊆ W_rest)) ≤ ((k - 1) * w) ^ k :=
      ((card_le_card fun e he ↦ mem_powersetCard.mpr
        ⟨(mem_filter.mp he).2, H.edge_card e (mem_filter.mp he).1⟩).trans_eq
        (card_powersetCard k W_rest)).trans
        ((Nat.choose_le_choose k hW_rest_card).trans (choose_le_pow_nat _ _))
    have hinter_CW : H_del ∩ C_W = crossingEdges H W := by
      ext e; simp only [H_del, C_W, mem_inter, mem_filter, mem_crossingEdges_iff,
        mem_edges_complete]
      refine ⟨fun ⟨⟨heH, _⟩, _, hc⟩ ↦ ⟨heH, hc⟩, fun ⟨heH, hc⟩ ↦ ?_⟩
      exact ⟨⟨heH, hC_W_not_sub e (mem_crossingEdges_iff.mpr
        ⟨mem_edges_complete.mpr (H.edge_card e heH), hc⟩)⟩, H.edge_card e heH, hc⟩
    let H₂ : UniformHypergraph k (Fin n) :=
      { edges := H_del ∪ C_W
        edge_card := fun e he ↦ (mem_union.mp he).elim
          (fun heD ↦ H.edge_card e (mem_filter.mp heD).1)
          fun heC ↦ mem_edges_complete.mp (mem_crossingEdges_iff.mp heC).1 }
    have hH₂_card_nat : #H₂.edges + #(crossingEdges H W) = #H_del + s * w ^ (k - 1) := by
      change #(H_del ∪ C_W) + _ = _; rw [← hinter_CW, card_union_add_card_inter, hC_W_card]
    have hH₂_free : ¬ F.Embeds H₂ := by
      intro hemb; rcases embeds_iff.mp hemb with ⟨f, hf⟩
      rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
      let Q : Fin k → Finset (Fin n) := fun j ↦ if j = i₀ then univ \ W_rest else W j
      let P : Fin k → Finset V := fun j ↦ univ.filter fun v ↦ f v ∈ Q j
      have hP_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint P := by
        intro j₁ _ j₂ _ hne; refine disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
        have hfv₁ : f v ∈ Q j₁ := (mem_filter.mp hv₁).2
        have hfv₂ : f v ∈ Q j₂ := (mem_filter.mp hv₂).2
        by_cases h₁ : j₁ = i₀
        · subst h₁; have h₂ : j₂ ≠ i₀ := hne.symm
          have hnot : f v ∉ W_rest := by simpa [Q, Finset.mem_sdiff] using hfv₁
          have hmem : f v ∈ W j₂ := by simpa [Q, h₂] using hfv₂
          exact hnot (mem_biUnion.mpr ⟨j₂, mem_erase.mpr ⟨h₂, mem_univ j₂⟩, hmem⟩)
        · by_cases h₂ : j₂ = i₀
          · subst h₂; have hnot : f v ∉ W_rest := by simpa [Q, Finset.mem_sdiff] using hfv₂
            have hmem : f v ∈ W j₁ := by simpa [Q, h₁] using hfv₁
            exact hnot (mem_biUnion.mpr ⟨j₁, mem_erase.mpr ⟨h₁, mem_univ j₁⟩, hmem⟩)
          · exact disjoint_left.mp (hWdisj (Set.mem_univ j₁) (Set.mem_univ j₂) hne)
              (by simpa [Q, h₁] using hfv₁) (by simpa [Q, h₂] using hfv₂)
      have hP_union : univ.biUnion P = univ := by
        ext v; simp only [mem_biUnion, mem_univ, true_and, iff_true]
        by_cases hfv : f v ∈ W_rest
        · rcases mem_biUnion.mp hfv with ⟨j, hj, hfvj⟩
          exact ⟨j, by simp [P, Q, (mem_erase.mp hj).1, hfvj]⟩
        · exact ⟨i₀, by simp [P, Q, Finset.mem_sdiff, hfv]⟩
      have hP_hit : ∀ e ∈ F.edges, (e ∩ P i₀).Nonempty := fun e he ↦ by
        have hnot_sub : ¬ (e.image f ⊆ W_rest) := (mem_union.mp ((isHom_iff.mp hfhom) e he)).elim
          (fun heD ↦ (mem_filter.mp heD).2) (hC_W_not_sub _)
        rcases not_subset.mp hnot_sub with ⟨_, hy_img, hy_not⟩
        rcases mem_image.mp hy_img with ⟨v, hve, rfl⟩
        exact ⟨v, mem_inter.mpr ⟨hve, by simp [P, Q, Finset.mem_sdiff, hy_not]⟩⟩
      rcases hcond2 P hP_disj hP_union hP_hit with ⟨j, hj0, hemb_del⟩
      rcases embeds_deleteVertices_iff.mp hemb_del with ⟨g, hg, hg_avoid⟩
      rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
      refine hHfree (embeds_iff.mpr ⟨f ∘ g, isEmbed_iff.mpr ⟨hfinj.comp hginj,
        isHom_iff.mpr fun e₀ he₀ ↦ ?_⟩⟩)
      have he₂ := (isHom_iff.mp hfhom) _ ((isHom_iff.mp hghom) e₀ he₀)
      rw [Finset.image_image] at he₂
      rcases mem_union.mp he₂ with heD | heC
      · exact (mem_filter.mp heD).1
      · rcases card_pos.mp (by rw [(mem_crossingEdges_iff.mp heC).2 j]; omega) with ⟨_, hy⟩
        rcases mem_image.mp (mem_inter.mp hy).1 with ⟨u, _, rfl⟩
        have hj0' : j ≠ i₀ := hj0; have hfg : f (g u) ∈ W j := (mem_inter.mp hy).2
        exact False.elim (hg_avoid u (by simp [P, Q, hj0', hfg]))
    have hH₂_le_ex : (#H₂.edges : ℝ) ≤ (singleTuranNumber F n : ℝ) :=
      Nat.cast_le.mpr (card_edges_le_singleTuranNumber hH₂_free)
    have hcross_W_real : (#(crossingEdges H W) : ℝ) ≤
        (1 - c₀) * (s : ℝ) * (w : ℝ) ^ (k - 1) := by
      have hs_pow_pos : (0 : ℝ) < (s : ℝ) ^ (k - 1) := by positivity
      have hsub_cast : (#(crossingEdges H W) : ℝ) * (s : ℝ) ^ (k - 1) ≤
          (#(crossingEdges H U_p) : ℝ) * (w : ℝ) ^ (k - 1) := by exact_mod_cast hW_sub_bound
      have hcross_U := hcross_le.trans (mul_le_mul_of_nonneg_right hπ_upper (by positivity))
      rw [← mul_le_mul_iff_left₀ hs_pow_pos]
      refine (hsub_cast.trans (mul_le_mul_of_nonneg_right hcross_U (by positivity))).trans_eq ?_
      rw [pow_pred_mul_real (s : ℝ) hk1]; ring
    have hdel_real : (#(H.edges.filter (· ⊆ W_rest)) : ℝ) ≤
        (c₀ / 2) * (s : ℝ) * (w : ℝ) ^ (k - 1) := by
      have hd1 : (#(H.edges.filter (· ⊆ W_rest)) : ℝ) ≤ (((k - 1) * w : ℕ) : ℝ) ^ k := by
        exact_mod_cast hdel_le
      have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
      have hd2 : (((k - 1) * w : ℕ) : ℝ) ^ k =
          ((k - 1 : ℝ) ^ k * (w : ℝ)) * (w : ℝ) ^ (k - 1) := by
        rw [Nat.cast_mul, hk1_cast, mul_pow, pow_pred_mul_real (w : ℝ) hk1]; ring
      have hnonneg : (0 : ℝ) ≤ (k - 1 : ℝ) ^ k := by rw [← hk1_cast]; positivity
      have hd3 : (k - 1 : ℝ) ^ k * (w : ℝ) ≤ (c₀ / 2) * (s : ℝ) :=
        (mul_le_mul_of_nonneg_left Nat.cast_div_le hnonneg).trans
          ((by ring : (k - 1 : ℝ) ^ k * ((s : ℝ) / (M : ℝ)) =
            ((k - 1 : ℝ) ^ k / (M : ℝ)) * (s : ℝ)).le.trans
            (mul_le_mul_of_nonneg_right hk_div_M (by positivity)))
      exact (hd2 ▸ hd1).trans (mul_le_mul_of_nonneg_right hd3 (by positivity))
    have hH₂_real :
        (#H.edges : ℝ) + (c₀ / 2) * (s : ℝ) * (w : ℝ) ^ (k - 1) ≤ (#H₂.edges : ℝ) := by
      have hc1 : (#H₂.edges : ℝ) + (#(crossingEdges H W) : ℝ) =
          (#H_del : ℝ) + (s : ℝ) * (w : ℝ) ^ (k - 1) := by exact_mod_cast hH₂_card_nat
      have hc2 : (#H_del : ℝ) + (#(H.edges.filter (· ⊆ W_rest)) : ℝ) = (#H.edges : ℝ) := by
        exact_mod_cast hH_del_split
      linarith
    have hw_ge_div : (n : ℝ) / (4 * (M : ℝ) * (T₀ : ℝ)) ≤ (w : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hcast : (n : ℝ) ≤ 4 * (M : ℝ) * (T₀ : ℝ) * (w : ℝ) := by exact_mod_cast hn_le_w
      linarith
    have hgain : γ₂ * (n : ℝ) ^ k ≤ (c₀ / 2) * (s : ℝ) * (w : ℝ) ^ (k - 1) := by
      have hwk : (w : ℝ) ^ k ≤ (s : ℝ) * (w : ℝ) ^ (k - 1) := by
        rw [pow_pred_mul_real (w : ℝ) hk1]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hws) (by positivity)
      have h1 := (pow_le_pow_left₀ (by positivity) hw_ge_div k).trans hwk
      have h2 : γ₂ * (n : ℝ) ^ k = (c₀ / 2) * ((n : ℝ) / (4 * (M : ℝ) * (T₀ : ℝ))) ^ k := by
        dsimp [γ₂]; rw [div_pow]; ring
      rw [h2]; simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c₀ / 2)
    rw [← hHcard]; linarith

/-- General hypergraph Turán density separation criterion (, `3 ≤ k`):
if `m > k ≥ 3`, `F` is a `k`-uniform hypergraph on `m` vertices, and `F'` embeds into `F`, then
`singleTuranDensity F' < singleTuranDensity F` whenever either
`ex(m, F') + ∏_{i=0}^{k-1} ⌊(m + i) / k⌋ < #F.edges`, or `F'.edges.Nonempty` and every
`k`-partition `P` of `V` whose part `P 0` intersects every edge of `F` admits `j ≠ 0` such that
`F'` embeds into `deleteVertices F (P j)`. -/
theorem singleTuranDensity_lt_of_separation {k m : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq V]
    (hk : 3 ≤ k) (hkm : k < m)
    (F : UniformHypergraph k V) (hV : Fintype.card V = m)
    (F' : UniformHypergraph k U) (hsub : F'.Embeds F)
    (hcond :
      singleTuranNumber F' m + (∏ i ∈ range k, (m + i) / k) < #F.edges ∨
      (F'.edges.Nonempty ∧
        ∀ P : Fin k → Finset V,
          (Set.univ : Set (Fin k)).PairwiseDisjoint P →
          univ.biUnion P = univ →
          (∀ e ∈ F.edges, (e ∩ P ⟨0, Nat.zero_lt_of_lt hk⟩).Nonempty) →
          ∃ j : Fin k, j ≠ ⟨0, Nat.zero_lt_of_lt hk⟩ ∧ F'.Embeds (deleteVertices F (P j)))) :
    singleTuranDensity F' < singleTuranDensity F :=
  singleTuranDensity_lt_of_separation_of_two_le (by omega) hkm F hV F' hsub hcond

/-- Counterexample showing Condition (2) of the general separation criterion fails without
`F'.edges.Nonempty`: with `F = daisyHypergraph 3 1` (a `1`-edge `3`-graph on `Fin 4`) and
`F' = empty 3 (Fin 1)`, `F'.Embeds F` and every `3`-partition of `Fin 4` satisfies the
partition-deletion hypothesis, yet `singleTuranDensity F' = singleTuranDensity F = 0`. -/
theorem not_separation_criterion_cond2_of_empty_edges :
    let F : UniformHypergraph 3 (Fin 4) := daisyHypergraph 3 1
    let F' : UniformHypergraph 3 (Fin 1) := empty 3 (Fin 1)
    F.edges.Nonempty ∧
    F'.Embeds F ∧
    (∀ P : Fin 3 → Finset (Fin 4),
      (Set.univ : Set (Fin 3)).PairwiseDisjoint P →
      univ.biUnion P = univ →
      (∀ e ∈ F.edges, (e ∩ P 0).Nonempty) →
      ∃ j : Fin 3, j ≠ 0 ∧ F'.Embeds (deleteVertices F (P j))) ∧
    ¬ (singleTuranDensity F' < singleTuranDensity F) := by
  intro F F'
  have hFne : F.edges.Nonempty := card_pos.mp (by rw [card_edges_daisyHypergraph (by omega)]; omega)
  have hsub : F'.Embeds F :=
    embeds_iff.mpr ⟨fun _ ↦ 0, isEmbed_iff.mpr ⟨fun a b _ ↦ Subsingleton.elim a b,
      isHom_iff.mpr fun e he ↦ by rw [edges_empty] at he; exact absurd he (notMem_empty e)⟩⟩
  have hcond2 : ∀ P : Fin 3 → Finset (Fin 4),
      (Set.univ : Set (Fin 3)).PairwiseDisjoint P →
      univ.biUnion P = univ →
      (∀ e ∈ F.edges, (e ∩ P 0).Nonempty) →
      ∃ j : Fin 3, j ≠ 0 ∧ F'.Embeds (deleteVertices F (P j)) := by
    intro P hdisj _ _
    have hex_ne : ∃ j : Fin 3, j ≠ 0 ∧ (univ \ P j).Nonempty := by
      by_cases h1 : (univ \ P 1).Nonempty
      · exact ⟨1, by decide, h1⟩
      · rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h1
        refine ⟨2, by decide, ⟨0, mem_sdiff.mpr ⟨mem_univ 0, fun h02 ↦ ?_⟩⟩⟩
        exact disjoint_left.mp (hdisj (Set.mem_univ 1) (Set.mem_univ 2) (by decide))
          (h1 (mem_univ 0)) h02
    rcases hex_ne with ⟨j, hj0, v, hv⟩
    refine ⟨j, hj0, embeds_deleteVertices_iff.mpr ⟨fun _ ↦ v,
      isEmbed_iff.mpr ⟨fun a b _ ↦ Subsingleton.elim a b, isHom_iff.mpr fun e he ↦ ?_⟩,
      fun _ ↦ (mem_sdiff.mp hv).2⟩⟩
    rw [edges_empty] at he; exact absurd he (notMem_empty e)
  have hF0 : ∀ n ≥ 4, singleTuranNumber F n = 0 := fun n hn ↦ by
    have hfree_empty : ∀ H : UniformHypergraph 3 (Fin n), ¬ F.Embeds H → H.edges = ∅ := by
      intro H hHfree
      by_contra hne
      rcases nonempty_iff_ne_empty.mpr hne with ⟨e, he⟩
      have he3 : e.card = 3 := H.edge_card e he
      have hcomp : (univ \ e : Finset (Fin n)).Nonempty := by
        have hc : 1 ≤ #(univ \ e) := by
          rw [card_sdiff_of_subset (subset_univ e), card_univ, Fintype.card_fin, he3]; omega
        exact card_pos.mp hc
      rcases hcomp with ⟨v₀, hv₀⟩
      have hv₀_not : v₀ ∉ e := (mem_sdiff.mp hv₀).2
      let φ : Fin 3 ≃ ↥e := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, he3])).symm
      let g : Fin 4 → Fin n := fun i ↦ if hi : i = 0 then v₀ else (φ ⟨i.val - 1, by omega⟩).1
      have hginj : Function.Injective g := by
        intro a b hEq
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · exact ha.trans hb.symm
        · simp only [g, ha, hb, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ (φ ⟨b.val - 1, by omega⟩).2) hv₀_not
        · simp only [g, ha, hb, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ (φ ⟨a.val - 1, by omega⟩).2) hv₀_not
        · simp only [g, ha, hb, ↓reduceDIte] at hEq
          have hsub_eq := Fin.mk.inj (φ.injective (Subtype.ext hEq))
          exact Fin.ext (by omega)
      refine hHfree (embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e' he' ↦ ?_⟩⟩)
      rcases mem_edges_daisyHypergraph_iff.mp he' with ⟨i, hi, rfl⟩
      have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
      subst hi0
      have himg : ((univ : Finset (Fin 4)).erase 0).image g = e := by
        ext x; simp only [mem_image, mem_erase, mem_univ, and_true]
        refine ⟨fun ⟨j, hj, hEq⟩ ↦ ?_, fun hx ↦ ?_⟩
        · have hj' : g j = (φ ⟨j.val - 1, by omega⟩).1 := by simp [g, hj]
          exact hEq ▸ hj' ▸ (φ ⟨j.val - 1, by omega⟩).2
        · let k : Fin 3 := φ.symm ⟨x, hx⟩
          have hk0 : (⟨k.val + 1, by omega⟩ : Fin 4) ≠ 0 := Fin.ext_iff.not.mpr (by simp)
          refine ⟨⟨k.val + 1, by omega⟩, hk0, ?_⟩
          have hgk : g ⟨k.val + 1, by omega⟩ = (φ k).1 := by simp [g, hk0]
          rw [hgk, show φ k = ⟨x, hx⟩ from φ.apply_symm_apply ⟨x, hx⟩]
      rwa [himg]
    rw [singleTuranNumber_def, turanNumber_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
    have hnot : ¬ F.Embeds H := isFree_singletonFamily_iff.mp (mem_freeHypergraphs_iff.mp hH)
    rw [hfree_empty H hnot, card_empty]
  have hπF : singleTuranDensity F = 0 := by
    refine tendsto_nhds_unique (tendsto_singleTuranNumber_div_choose F) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    simp [hF0 n hn]
  have hπF' : singleTuranDensity F' = 0 :=
    le_antisymm (hπF ▸ singleTuranDensity_mono_of_embeds hsub) (singleTuranDensity_nonneg F')
  refine ⟨hFne, hsub, hcond2, ?_⟩
  rw [hπF, hπF']
  exact lt_irrefl 0

/-- Concrete shared-carrier counterexample (`k = 3`, `m = 4`) to Condition (2) of
 (`main.tex:573–581`) when `F'` has no edges: on `Fin 3` and `Fin 4`,
`F' = empty 3 (Fin 3)` and `F = daisyHypergraph 3 1` satisfy `F'.Embeds F` and Condition (2) for
every `3`-partition of `Fin 4`, yet `singleTuranDensity F' = singleTuranDensity F = 0`. -/
theorem counterexample_singleTuranDensity_lt_of_separation :
    let F : UniformHypergraph 3 (Fin 4) := daisyHypergraph 3 1
    let F' : UniformHypergraph 3 (Fin 3) := empty 3 (Fin 3)
    F.edges.Nonempty ∧
    F'.Embeds F ∧
    (∀ P : Fin 3 → Finset (Fin 4),
      (Set.univ : Set (Fin 3)).PairwiseDisjoint P →
      univ.biUnion P = univ →
      (∀ e ∈ F.edges, (e ∩ P 0).Nonempty) →
      ∃ j : Fin 3, j ≠ 0 ∧ F'.Embeds (deleteVertices F (P j))) ∧
    ¬ (singleTuranDensity F' < singleTuranDensity F) := by
  intro F F'
  rcases not_separation_criterion_cond2_of_empty_edges with ⟨hFne, _, _, hnot1⟩
  have hπF : singleTuranDensity F = 0 :=
    le_antisymm
      ((not_lt.mp hnot1).trans
        (by
          have hπ1 : singleTuranDensity (empty 3 (Fin 1)) = 0 := by
            refine tendsto_nhds_unique (tendsto_singleTuranNumber_div_choose (empty 3 (Fin 1))) ?_
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn0 : singleTuranNumber (empty 3 (Fin 1)) n = 0 :=
              singleTuranNumber_eq_zero_of_edges_empty
                (edges_empty (r := 3) (V := Fin 1)) (by simpa using hn)
            simp [hn0]
          exact hπ1.le))
      (singleTuranDensity_nonneg F)
  have hsub : F'.Embeds F :=
    embeds_iff.mpr ⟨Fin.castSucc, isEmbed_iff.mpr ⟨Fin.castSucc_injective 3,
      isHom_iff.mpr fun e he ↦ by rw [edges_empty] at he; exact absurd he (notMem_empty e)⟩⟩
  have hπF' : singleTuranDensity F' = 0 :=
    le_antisymm (hπF ▸ singleTuranDensity_mono_of_embeds hsub) (singleTuranDensity_nonneg F')
  refine ⟨hFne, hsub, ?_, by rw [hπF, hπF']; exact lt_irrefl 0⟩
  intro P hdisj hunion hhit
  rcases hFne with ⟨e₀, he₀⟩
  have hP0_pos : 1 ≤ #(P 0) := card_pos.mpr ((hhit e₀ he₀).mono inter_subset_right)
  have hsum : #(P 0) + #(P 1) + #(P 2) = 4 := by
    have hbi : #(univ.biUnion P) = ∑ i : Fin 3, #(P i) :=
      card_biUnion fun i _ j _ hne ↦ hdisj (Set.mem_univ i) (Set.mem_univ j) hne
    rw [hunion, card_univ, Fintype.card_fin, Fin.sum_univ_three] at hbi
    exact hbi.symm
  have hex_j : ∃ j : Fin 3, j ≠ 0 ∧ #(P j) ≤ 1 := by
    by_cases h1 : #(P 1) ≤ 1
    · exact ⟨1, by decide, h1⟩
    · exact ⟨2, by decide, by omega⟩
  rcases hex_j with ⟨j, hj0, hPj⟩
  have hrem : 3 ≤ Fintype.card ↥(univ \ P j) := by
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  let φ := (Fintype.equivFin ↥(univ \ P j)).symm
  let g : Fin 3 → Fin 4 := fun u ↦ (φ (Fin.castLE hrem u)).1
  have hginj : Function.Injective g :=
    Subtype.val_injective.comp (φ.injective.comp (Fin.castLE_injective hrem))
  refine ⟨j, hj0, embeds_deleteVertices_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj,
    isHom_iff.mpr fun e he ↦ by rw [edges_empty] at he; exact absurd he (notMem_empty e)⟩,
    fun u ↦ (mem_sdiff.mp (φ (Fin.castLE hrem u)).2).2⟩⟩

/-- Universal negation of the literal statement of  (`main.tex:573–581`)
when `F'.edges.Nonempty` is omitted from Condition (2): the unrepaired statement is false as
stated. -/
theorem not_singleTuranDensity_lt_of_separation_as_stated :
    ¬ (∀ (k m : ℕ) (hk : 3 ≤ k), k < m →
      ∀ (U V : Type) [Fintype U] [Fintype V] [DecidableEq V]
        (F : UniformHypergraph k V), Fintype.card V = m →
        ∀ (F' : UniformHypergraph k U), F'.Embeds F →
          (singleTuranNumber F' m + (∏ i ∈ range k, (m + i) / k) < #F.edges ∨
            ∀ P : Fin k → Finset V,
              (Set.univ : Set (Fin k)).PairwiseDisjoint P →
              univ.biUnion P = univ →
              (∀ e ∈ F.edges, (e ∩ P ⟨0, Nat.zero_lt_of_lt hk⟩).Nonempty) →
              ∃ j : Fin k, j ≠ ⟨0, Nat.zero_lt_of_lt hk⟩ ∧
                F'.Embeds (deleteVertices F (P j))) →
          singleTuranDensity F' < singleTuranDensity F) := by
  intro hall
  rcases counterexample_singleTuranDensity_lt_of_separation with ⟨_, hsub, hcond2, hnot⟩
  exact hnot (hall 3 4 (le_refl 3) (by omega) (Fin 3) (Fin 4)
    (daisyHypergraph 3 1) (Fintype.card_fin 4) (empty 3 (Fin 3)) hsub (Or.inr hcond2))

end MainCriterion

end Papers.arxiv_2410_08921
