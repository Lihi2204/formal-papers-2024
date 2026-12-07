module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ExcludedGrid.GridStarChain

import Mathlib.Data.Finset.Sort

/-!
# Excluded Grid Theorem Helper: `GridComb`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

namespace GridComb

open scoped Finset

variable {V : Type*}

/-! ### Section 3: Iterated Erdős–Szekeres Chain Alignment -/

section ChainAlignment

/-- Iterated Erdős–Szekeres length: `esIter m r` guarantees that `m` successive applications of
the injective Erdős–Szekeres theorem align `m` permutations onto an `r`-element subset. -/
@[expose] def esIter : ℕ → ℕ → ℕ
  | 0, r => r
  | m + 1, r => (esIter m r - 1) * (esIter m r - 1) + 1

@[simp] lemma esIter_zero (r : ℕ) : esIter 0 r = r := rfl

@[simp] lemma esIter_succ (m r : ℕ) :
    esIter (m + 1) r = (esIter m r - 1) * (esIter m r - 1) + 1 := rfl

lemma one_le_esIter {r : ℕ} (hr : 1 ≤ r) (m : ℕ) : 1 ≤ esIter m r := by
  induction m with
  | zero => exact hr
  | succ m _ => simp only [esIter]; omega

private lemma exists_common_aligned_subseq {R r : ℕ} (hr : 1 ≤ r) :
    ∀ (m : ℕ) (T : Finset (Fin R)), #T = esIter m r →
      ∀ (b : Fin m → Fin (esIter m r) → Fin R),
        (∀ j, Function.Injective (b j)) →
        (∀ j, Finset.univ.image (b j) = T) →
        ∃ (f : Fin r → Fin R) (dir : Fin m → Bool) (pos : Fin m → Fin r → Fin (esIter m r)),
          StrictMono f ∧
          (∀ i, f i ∈ T) ∧
          (∀ j, StrictMono (pos j)) ∧
          (∀ j i, b j (pos j i) = if dir j then f i else f i.rev) := by
  intro m
  induction m with
  | zero =>
      intro T hT _ _ _
      let e := T.orderEmbOfFin hT
      refine ⟨fun i ↦ e i, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        e.strictMono, fun i ↦ T.orderEmbOfFin_mem hT i,
        fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
      intro T hT b hb_inj hb_img
      let M := esIter m r
      have hM : 1 ≤ M := one_le_esIter hr m
      let N := esIter (m + 1) r
      have hN_eq : N = (M - 1) * (M - 1) + 1 := rfl
      have hM_eq : (M - 1) + 1 = M := by omega
      let bLast : Fin ((M - 1) * (M - 1) + 1) → Fin R := b (Fin.last m)
      have hbLast_inj : Function.Injective bLast := hb_inj (Fin.last m)
      -- Apply injective Erdős–Szekeres to the last permutation.
      have hes : ∃ (gLast : Fin M → Fin N) (dLast : Bool),
          StrictMono gLast ∧
          (if dLast then StrictMono (bLast ∘ gLast) else StrictAnti (bLast ∘ gLast)) := by
        rcases exists_strictMono_or_strictAnti_subseq_of_injective hbLast_inj with
            ⟨g, hg_sm, hinc⟩ | ⟨g, hg_sm, hdec⟩
        · let g' : Fin M → Fin N := fun x ↦ g ⟨x.1, by omega⟩
          refine ⟨g', true, fun x y hxy ↦ hg_sm hxy, ?_⟩
          simp only [↓reduceIte]
          exact fun x y hxy ↦
            hinc (show (⟨x.1, by omega⟩ : Fin (M - 1 + 1)) < ⟨y.1, by omega⟩ from hxy)
        · let g' : Fin M → Fin N := fun x ↦ g ⟨x.1, by omega⟩
          refine ⟨g', false, fun x y hxy ↦ hg_sm hxy, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact fun x y hxy ↦
            hdec (show (⟨x.1, by omega⟩ : Fin (M - 1 + 1)) < ⟨y.1, by omega⟩ from hxy)
      obtain ⟨gLast, dLast, hgLast_sm, hgLast_mono⟩ := hes
      have hcomp_inj : Function.Injective (bLast ∘ gLast) := hbLast_inj.comp hgLast_sm.injective
      let T' : Finset (Fin R) := Finset.univ.image (bLast ∘ gLast)
      have hT'_card : #T' = M := by
        rw [Finset.card_image_of_injective _ hcomp_inj, Finset.card_univ, Fintype.card_fin]
      have hT'_sub : T' ⊆ T := by
        intro x hx
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
        rw [← hb_img (Fin.last m)]
        exact Finset.mem_image.mpr ⟨gLast q, Finset.mem_univ _, rfl⟩
      -- Restrict the first `m` permutations to their preimages of `T'`.
      have hpre_card : ∀ j : Fin m,
          #(Finset.univ.filter fun x : Fin N ↦ b j.castSucc x ∈ T') = M := by
        intro j
        have himg_eq : (Finset.univ.filter fun x : Fin N ↦ b j.castSucc x ∈ T').image
            (b j.castSucc) = T' := by
          ext y
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy
            have hyT : y ∈ Finset.univ.image (b j.castSucc) :=
              (hb_img j.castSucc).symm ▸ hT'_sub hy
            obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hyT
            exact ⟨x, hy, rfl⟩
        calc #(Finset.univ.filter fun x : Fin N ↦ b j.castSucc x ∈ T')
            = #((Finset.univ.filter fun x : Fin N ↦ b j.castSucc x ∈ T').image (b j.castSucc)) :=
              (Finset.card_image_of_injective _ (hb_inj j.castSucc)).symm
          _ = #T' := congrArg Finset.card himg_eq
          _ = M := hT'_card
      let eSub : ∀ j : Fin m, Fin M ↪o Fin N := fun j ↦
        (Finset.univ.filter fun x : Fin N ↦ b j.castSucc x ∈ T').orderEmbOfFin (hpre_card j)
      let b' : Fin m → Fin M → Fin R := fun j q ↦ b j.castSucc (eSub j q)
      have hb'_inj : ∀ j, Function.Injective (b' j) :=
        fun j ↦ (hb_inj j.castSucc).comp (eSub j).injective
      have hb'_img : ∀ j, Finset.univ.image (b' j) = T' := by
        intro j
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, b']
        constructor
        · rintro ⟨q, rfl⟩
          exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hpre_card j) q)).2
        · intro hy
          have hyT : y ∈ Finset.univ.image (b j.castSucc) :=
            (hb_img j.castSucc).symm ▸ hT'_sub hy
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hyT
          have hx_filt : x ∈ Finset.univ.filter fun x : Fin N ↦ b j.castSucc x ∈ T' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
          have hx_rng : x ∈ Set.range (eSub j) := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_coe.mpr hx_filt
          obtain ⟨q, hq⟩ := hx_rng
          exact ⟨q, hq ▸ rfl⟩
      obtain ⟨f, dir', pos', hf_sm, hf_mem, hpos'_sm, hb'_eq⟩ := ih T' hT'_card b' hb'_inj hb'_img
      -- Find positions for `Fin.last m`.
      have hq_ex : ∀ i : Fin r, ∃ q : Fin M,
          bLast (gLast q) = if dLast then f i else f i.rev := by
        intro i
        have hmem : (if dLast then f i else f i.rev) ∈ T' := by
          split_ifs
          · exact hf_mem i
          · exact hf_mem i.rev
        obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hmem
        exact ⟨q, hq⟩
      choose qLast hqLast using hq_ex
      have hqLast_sm : StrictMono qLast := by
        intro i₁ i₂ hlt
        cases hd : dLast
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hgLast_mono hqLast
          have hrev_lt : i₂.rev < i₁.rev := Fin.rev_lt_rev.mpr hlt
          have hf_lt : f i₂.rev < f i₁.rev := hf_sm hrev_lt
          rw [← hqLast i₁, ← hqLast i₂] at hf_lt
          by_contra hnot
          have hge : qLast i₂ ≤ qLast i₁ := not_lt.mp hnot
          rcases eq_or_lt_of_le hge with heq | hlt'
          · rw [heq] at hf_lt; exact lt_irrefl _ hf_lt
          · have hgt := hgLast_mono hlt'
            exact lt_asymm hf_lt hgt
        · simp only [hd, ↓reduceIte] at hgLast_mono hqLast
          have hf_lt : f i₁ < f i₂ := hf_sm hlt
          rw [← hqLast i₁, ← hqLast i₂] at hf_lt
          by_contra hnot
          have hge : qLast i₂ ≤ qLast i₁ := not_lt.mp hnot
          rcases eq_or_lt_of_le hge with heq | hlt'
          · rw [heq] at hf_lt; exact lt_irrefl _ hf_lt
          · have hgt := hgLast_mono hlt'
            exact lt_asymm hf_lt hgt
      let dir : Fin (m + 1) → Bool := fun j ↦
        if hj : j.1 < m then dir' ⟨j.1, hj⟩ else dLast
      let pos : Fin (m + 1) → Fin r → Fin N := fun j i ↦
        if hj : j.1 < m then eSub ⟨j.1, hj⟩ (pos' ⟨j.1, hj⟩ i) else gLast (qLast i)
      refine ⟨f, dir, pos, hf_sm, fun i ↦ hT'_sub (hf_mem i), ?_, ?_⟩
      · intro j i₁ i₂ hlt
        dsimp only [pos]
        split_ifs with hj
        · exact (eSub ⟨j.1, hj⟩).strictMono (hpos'_sm ⟨j.1, hj⟩ hlt)
        · exact hgLast_sm (hqLast_sm hlt)
      · intro j i
        dsimp only [dir, pos]
        by_cases hj : j.1 < m
        · simp only [hj, ↓reduceDIte]
          have hj_eq : (⟨j.1, hj⟩ : Fin m).castSucc = j := Fin.ext rfl
          simpa only [b', hj_eq] using hb'_eq ⟨j.1, hj⟩ i
        · simp only [hj, ↓reduceDIte]
          have hlast : j = Fin.last m := Fin.ext (by dsimp only [Fin.val_last]; omega)
          rw [hlast]
          exact hqLast i

end ChainAlignment

/-! ### Section 4: Aligned `r`-Chains to `r × r` Square-Grid Minor -/

section AlignedChainsGrid

private theorem isMinor_rectGridGraph_of_alignedChains
    {H : SimpleGraph V} {r : ℕ}
    {s tEnd : Fin r → V} (P : ∀ i : Fin r, H.Walk (s i) (tEnd i))
    (a b : Fin r → Fin r → ℕ)
    (C : Fin r → Finset V)
    (VBlock : Fin r → Fin r → Finset V)
    (hP_path : ∀ i, (P i).IsPath)
    (hP_disj : Pairwise fun i₁ i₂ ↦ (P i₁).support.Disjoint (P i₂).support)
    (hab : ∀ i j, a i j ≤ b i j ∧ b i j ≤ (P i).length)
    (hord : ∀ (i j : Fin r) (hj : j.1 + 1 < r), b i j < a i ⟨j.1 + 1, hj⟩)
    (hmem : ∀ (i j : Fin r) (idx : ℕ), idx ≤ (P i).length →
      ((P i).getVert idx ∈ C j ↔ a i j ≤ idx ∧ idx ≤ b i j))
    (hC_disj : Pairwise fun j₁ j₂ ↦ Disjoint (C j₁) (C j₂))
    (hVB_sub : ∀ i j, VBlock i j ⊆ C j)
    (hVB_disj : ∀ j, Pairwise fun i₁ i₂ ↦ Disjoint (VBlock i₁ j) (VBlock i₂ j))
    (hVB_conn : ∀ i j, (H.induce (VBlock i j : Set V)).Connected)
    (hVB_cov : ∀ (i j : Fin r) (idx : ℕ), a i j ≤ idx → idx ≤ b i j →
      (P i).getVert idx ∈ VBlock i j)
    (hVB_adj : ∀ (i j : Fin r) (hi : i.1 + 1 < r),
      ∃ u ∈ VBlock i j, ∃ v ∈ VBlock ⟨i.1 + 1, hi⟩ j, H.Adj u v) :
    IsMinor (squareGridGraph r) H := by
  have ha_lt : ∀ (i : Fin r) {j₁ j₂ : Fin r}, j₁ < j₂ → b i j₁ < a i j₂ := by
    intro i j₁ j₂ hlt
    have hstep : ∀ d : ℕ, ∀ (k : Fin r) (hk : k.1 + d + 1 < r),
        b i k < a i ⟨k.1 + d + 1, hk⟩ := by
      intro d
      induction d with
      | zero => intro k hk; exact hord i k hk
      | succ d ih =>
          intro k hk
          have h1 := ih k (by omega)
          have h2 := hab i ⟨k.1 + d + 1, by omega⟩
          have h3 := hord i ⟨k.1 + d + 1, by omega⟩ (by dsimp only; omega)
          have hfeq : (⟨(⟨k.1 + d + 1, by omega⟩ : Fin r).1 + 1, by dsimp only; omega⟩ : Fin r) =
              ⟨k.1 + (d + 1) + 1, hk⟩ := Fin.ext (by dsimp only; omega)
          rw [hfeq] at h3
          omega
    have hlt_val : j₁.1 < j₂.1 := hlt
    have h := hstep (j₂.1 - j₁.1 - 1) j₁ (by omega)
    have hfin : (⟨j₁.1 + (j₂.1 - j₁.1 - 1) + 1, by omega⟩ : Fin r) = j₂ :=
      Fin.ext (by dsimp only; omega)
    rwa [hfin] at h
  let hEnd : Fin r → Fin r → ℕ := fun i j ↦
    if hj : j.1 + 1 < r then a i ⟨j.1 + 1, hj⟩ - 1 else b i j
  have ha_le_hEnd : ∀ i j, a i j ≤ hEnd i j := by
    intro i j; dsimp only [hEnd]
    split_ifs with hj
    · have := hab i j; have := hord i j hj; omega
    · exact (hab i j).1
  have hb_le_hEnd : ∀ i j, b i j ≤ hEnd i j := by
    intro i j; dsimp only [hEnd]
    split_ifs with hj
    · have := hord i j hj; omega
    · exact le_rfl
  have hEnd_le_len : ∀ i j, hEnd i j ≤ (P i).length := by
    intro i j; dsimp only [hEnd]
    split_ifs with hj
    · have := hab i ⟨j.1 + 1, hj⟩; omega
    · exact (hab i j).2
  have hEnd_lt_a : ∀ (i : Fin r) {j₁ j₂ : Fin r}, j₁ < j₂ → hEnd i j₁ < a i j₂ := by
    intro i j₁ j₂ hlt
    have hj1 : j₁.1 + 1 < r := lt_of_le_of_lt hlt j₂.isLt
    have h1 : hEnd i j₁ = a i ⟨j₁.1 + 1, hj1⟩ - 1 := by simp [hEnd, hj1]
    have hpos : b i j₁ < a i ⟨j₁.1 + 1, hj1⟩ := hord i j₁ hj1
    have h2 : a i ⟨j₁.1 + 1, hj1⟩ ≤ a i j₂ := by
      rcases eq_or_lt_of_le (show (⟨j₁.1 + 1, hj1⟩ : Fin r) ≤ j₂ from hlt) with heq | hlt'
      · subst heq; exact le_rfl
      · have := hab i ⟨j₁.1 + 1, hj1⟩
        have := ha_lt i hlt'
        omega
    omega
  let HSeg : Fin r → Fin r → Set V := fun i j ↦
    {v : V | ∃ idx, a i j ≤ idx ∧ idx ≤ hEnd i j ∧ (P i).getVert idx = v}
  let Branch : Fin r × Fin r → Set V := fun p ↦ HSeg p.1 p.2 ∪ (VBlock p.1 p.2 : Set V)
  refine (isMinor_iff _ _).mpr ⟨Branch, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨i, j⟩
    exact ⟨(P i).getVert (a i j), Or.inl ⟨a i j, le_rfl, ha_le_hEnd i j, rfl⟩⟩
  · rintro ⟨i, j⟩
    refine connected_induce_union_of_inter_nonempty
      (connected_induce_segment (P i) (ha_le_hEnd i j) (hEnd_le_len i j))
      (hVB_conn i j) ?_
    exact ⟨(P i).getVert (a i j), ⟨a i j, le_rfl, ha_le_hEnd i j, rfl⟩,
      Finset.mem_coe.mpr (hVB_cov i j (a i j) le_rfl (hab i j).1)⟩
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    dsimp only [Branch, HSeg] at hv₁ hv₂
    rcases hv₁ with hvH₁ | hvV₁ <;> rcases hv₂ with hvH₂ | hvV₂
    · obtain ⟨t₁, ht₁a, ht₁b, rfl⟩ := hvH₁
      obtain ⟨t₂, ht₂a, ht₂b, ht₂eq⟩ := hvH₂
      by_cases hi : i₁ = i₂
      · subst hi
        have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext rfl h)
        have ht_eq := getVert_inj_of_isPath (hP_path i₁)
          (ht₁b.trans (hEnd_le_len i₁ j₁)) (ht₂b.trans (hEnd_le_len i₁ j₂)) ht₂eq.symm
        subst ht_eq
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have := hEnd_lt_a i₁ hlt; omega
        · have := hEnd_lt_a i₁ hgt; omega
      · exact List.disjoint_left.mp (hP_disj hi)
          (Walk.getVert_mem_support (P i₁) t₁)
          (ht₂eq ▸ Walk.getVert_mem_support (P i₂) t₂)
    · obtain ⟨t₁, ht₁a, ht₁b, rfl⟩ := hvH₁
      have hvC : (P i₁).getVert t₁ ∈ C j₂ := hVB_sub i₂ j₂ (Finset.mem_coe.mp hvV₂)
      obtain ⟨ht2a, ht2b⟩ := (hmem i₁ j₂ t₁ (ht₁b.trans (hEnd_le_len i₁ j₁))).mp hvC
      have hj : j₁ = j₂ := by
        by_contra hne_j
        rcases lt_or_gt_of_ne hne_j with hlt | hgt
        · have := hEnd_lt_a i₁ hlt; omega
        · have := hEnd_lt_a i₁ hgt; have := hb_le_hEnd i₁ j₂; omega
      subst hj
      have hvB1 : (P i₁).getVert t₁ ∈ VBlock i₁ j₁ := hVB_cov i₁ j₁ t₁ ht2a ht2b
      have hi : i₁ = i₂ := by
        by_contra hne_i
        exact Finset.disjoint_left.mp (hVB_disj j₁ hne_i) hvB1 (Finset.mem_coe.mp hvV₂)
      exact hne (Prod.ext hi rfl)
    · obtain ⟨t₂, ht₂a, ht₂b, rfl⟩ := hvH₂
      have hvC : (P i₂).getVert t₂ ∈ C j₁ := hVB_sub i₁ j₁ (Finset.mem_coe.mp hvV₁)
      obtain ⟨ht1a, ht1b⟩ := (hmem i₂ j₁ t₂ (ht₂b.trans (hEnd_le_len i₂ j₂))).mp hvC
      have hj : j₁ = j₂ := by
        by_contra hne_j
        rcases lt_or_gt_of_ne hne_j with hlt | hgt
        · have := hEnd_lt_a i₂ hlt; have := hb_le_hEnd i₂ j₁; omega
        · have := hEnd_lt_a i₂ hgt; omega
      subst hj
      have hvB2 : (P i₂).getVert t₂ ∈ VBlock i₂ j₁ := hVB_cov i₂ j₁ t₂ ht1a ht1b
      have hi : i₁ = i₂ := by
        by_contra hne_i
        exact Finset.disjoint_left.mp (hVB_disj j₁ hne_i) (Finset.mem_coe.mp hvV₁) hvB2
      exact hne (Prod.ext hi rfl)
    · have hvC1 : v ∈ C j₁ := hVB_sub i₁ j₁ (Finset.mem_coe.mp hvV₁)
      have hvC2 : v ∈ C j₂ := hVB_sub i₂ j₂ (Finset.mem_coe.mp hvV₂)
      have hj : j₁ = j₂ := by
        by_contra hne_j
        exact Finset.disjoint_left.mp (hC_disj hne_j) hvC1 hvC2
      subst hj
      have hi : i₁ = i₂ := by
        by_contra hne_i
        exact Finset.disjoint_left.mp (hVB_disj j₁ hne_i)
          (Finset.mem_coe.mp hvV₁) (Finset.mem_coe.mp hvV₂)
      exact hne (Prod.ext hi rfl)
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hadj
    have hcases :
        (i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)) ∨
        (j₁ = j₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)) :=
      (squareGridGraph_adj_iff (i₁, j₁) (i₂, j₂)).mp hadj
    have hedge_right (i j₁ j₂ : Fin r) (hsucc : j₁.1 + 1 = j₂.1) :
        ∃ x ∈ Branch (i, j₁), ∃ y ∈ Branch (i, j₂), H.Adj x y := by
      have hj1 : j₁.1 + 1 < r := hsucc ▸ j₂.isLt
      have hj2_eq : (⟨j₁.1 + 1, hj1⟩ : Fin r) = j₂ := Fin.ext hsucc
      have hEnd_eq : hEnd i j₁ = a i j₂ - 1 := by simp [hEnd, hj1, hj2_eq]
      have hpos : b i j₁ < a i j₂ := hj2_eq ▸ hord i j₁ hj1
      have hlt_len : hEnd i j₁ < (P i).length := by
        have := hab i j₂; omega
      have hnext : hEnd i j₁ + 1 = a i j₂ := by omega
      refine ⟨(P i).getVert (hEnd i j₁), Or.inl ⟨hEnd i j₁, ha_le_hEnd i j₁, le_rfl, rfl⟩,
        (P i).getVert (a i j₂), Or.inl ⟨a i j₂, le_rfl, ha_le_hEnd i j₂, rfl⟩, ?_⟩
      simpa only [hnext] using (P i).adj_getVert_succ hlt_len
    have hedge_down (j i₁ i₂ : Fin r) (hsucc : i₁.1 + 1 = i₂.1) :
        ∃ x ∈ Branch (i₁, j), ∃ y ∈ Branch (i₂, j), H.Adj x y := by
      have hi1 : i₁.1 + 1 < r := hsucc ▸ i₂.isLt
      have hi2_eq : (⟨i₁.1 + 1, hi1⟩ : Fin r) = i₂ := Fin.ext hsucc
      obtain ⟨u, hu, v, hv, huv⟩ := hVB_adj i₁ j hi1
      exact ⟨u, Or.inr (Finset.mem_coe.mpr hu), v, Or.inr (Finset.mem_coe.mpr (hi2_eq ▸ hv)), huv⟩
    rcases hcases with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
    · exact hedge_right i₁ j₁ j₂ h
    · obtain ⟨x, hx, y, hy, hxy⟩ := hedge_right i₁ j₂ j₁ h
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · exact hedge_down j₁ i₁ i₂ h
    · obtain ⟨x, hx, y, hy, hxy⟩ := hedge_down j₁ i₂ i₁ h
      exact ⟨y, hy, x, hx, hxy.symm⟩

end AlignedChainsGrid

/-! ### Section 5: Stage 5 Main Assembly -/

section MainStage5

/-- Number of ordered horizontal paths required by Stage 5 to force `rectGridGraph r r`. -/
@[expose] def combPathsNeeded (r : ℕ) : ℕ :=
  (max 2 (r * r)) ^ (esIter r r) + 1

/-- Number of disjoint connected clusters required by Stage 5 to force `rectGridGraph r r`. -/
@[expose] def combClustersNeeded (r : ℕ) : ℕ :=
  let R := combPathsNeeded r
  let t := max 2 (r * r)
  let R₁ := esIter r r
  Nat.choose R t * (t * t) + Nat.choose R R₁ * r + 1

lemma one_le_combClustersNeeded (r : ℕ) : 1 ≤ combClustersNeeded r := by
  dsimp only [combClustersNeeded]
  omega

/-- **Stage 5 Main Theorem**: given `R = combPathsNeeded r` pairwise vertex-disjoint simple paths
visiting `L = combClustersNeeded r` pairwise disjoint connected clusters `C j` in strict order with
contiguous intersections, `H` contains `squareGridGraph r` as a graph minor. -/
theorem isMinor_rectGridGraph_of_orderedHorizontalPaths
    {H : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    {C : Fin (combClustersNeeded r) → Finset V}
    {s tEnd : Fin (combPathsNeeded r) → V}
    (P : ∀ i : Fin (combPathsNeeded r), H.Walk (s i) (tEnd i))
    (a b : Fin (combPathsNeeded r) → Fin (combClustersNeeded r) → ℕ)
    (hC_disj : Pairwise fun j₁ j₂ ↦ Disjoint (C j₁) (C j₂))
    (hC_conn : ∀ j, (H.induce (C j : Set V)).Connected)
    (hP_path : ∀ i, (P i).IsPath)
    (hP_disj : Pairwise fun i₁ i₂ ↦ (P i₁).support.Disjoint (P i₂).support)
    (hab : ∀ i j, a i j ≤ b i j ∧ b i j ≤ (P i).length)
    (hord : ∀ (i : Fin (combPathsNeeded r)) (j : Fin (combClustersNeeded r))
      (hj : j.1 + 1 < combClustersNeeded r), b i j < a i ⟨j.1 + 1, hj⟩)
    (hmem : ∀ (i : Fin (combPathsNeeded r)) (j : Fin (combClustersNeeded r)) (idx : ℕ),
      idx ≤ (P i).length → ((P i).getVert idx ∈ C j ↔ a i j ≤ idx ∧ idx ≤ b i j)) :
    IsMinor (squareGridGraph r) H := by
  classical
  let R := combPathsNeeded r
  let L := combClustersNeeded r
  let t := max 2 (r * r)
  let R₁ := esIter r r
  have ht2 : 2 ≤ t := le_max_left _ _
  have htr : r * r ≤ t := le_max_right _ _
  have hR₁ : 1 ≤ R₁ := one_le_esIter hr r
  have hpow : t ^ R₁ < R := Nat.lt_succ_self _
  -- Helper to map an induced-connected subset of `C j` out to `H`.
  have hconn_out : ∀ (j : Fin L) (S : Finset (C j)),
      ((H.induce (C j : Set V)).induce (S : Set (C j))).Connected →
      (H.induce ((S.image Subtype.val : Finset V) : Set V)).Connected := by
    intro j S hS
    let iso : (H.induce (C j : Set V)).induce (S : Set (C j)) →g
        H.induce ((S.image Subtype.val : Finset V) : Set V) :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩)⟩
        map_rel' := fun h ↦ h }
    obtain ⟨x₀⟩ := hS.nonempty
    refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨iso x₀⟩⟩
    obtain ⟨xu, hxuS, hxu_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp u.2)
    obtain ⟨xv, hxvS, hxv_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp v.2)
    have hreach := (hS.preconnected ⟨xu, hxuS⟩ ⟨xv, hxvS⟩).map iso
    have hu_eq : iso ⟨xu, hxuS⟩ = u := Subtype.ext hxu_eq
    have hv_eq : iso ⟨xv, hxvS⟩ = v := Subtype.ext hxv_eq
    rwa [hu_eq, hv_eq] at hreach
  -- For each cluster `C j`, extract either a `t`-star or an `R₁`-chain inside `C j`.
  have hcluster : ∀ j : Fin L,
      (∃ (S : Finset (Fin R)) (K : Finset V),
        #S = t ∧ K ⊆ C j ∧ K.Nonempty ∧ (H.induce (K : Set V)).Connected ∧
        (∀ i ∈ S, ∀ v ∈ K, v ∉ (P i).support) ∧
        (∀ i ∈ S, ∃ u ∈ K, ∃ v ∈ (P i).support, H.Adj u v)) ∨
      (∃ (b_c : Fin R₁ → Fin R) (B_c : Fin R₁ → Finset V),
        Function.Injective b_c ∧
        (∀ m, B_c m ⊆ C j) ∧
        (Pairwise fun m₁ m₂ : Fin R₁ ↦ Disjoint (B_c m₁) (B_c m₂)) ∧
        (∀ m, (H.induce (B_c m : Set V)).Connected) ∧
        (∀ m idx, a (b_c m) j ≤ idx → idx ≤ b (b_c m) j → (P (b_c m)).getVert idx ∈ B_c m) ∧
        (∀ (m : Fin R₁) (hm : m.1 + 1 < R₁),
          ∃ u ∈ B_c m, ∃ v ∈ B_c ⟨m.1 + 1, hm⟩, H.Adj u v)) := by
    intro j
    let Gj := H.induce (C j : Set V)
    let Ij : Fin R → Finset (C j) := fun i ↦ Finset.univ.filter fun x : C j ↦ x.1 ∈ (P i).support
    have hIj_mem : ∀ (i : Fin R) (x : C j), x ∈ Ij i ↔
        ∃ idx, a i j ≤ idx ∧ idx ≤ b i j ∧ (P i).getVert idx = x.1 := by
      intro i x
      simp only [Ij, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        obtain ⟨idx, hget, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
        have hC : (P i).getVert idx ∈ C j := hget.symm ▸ x.2
        obtain ⟨h1, h2⟩ := (hmem i j idx hle).mp hC
        exact ⟨idx, h1, h2, hget⟩
      · rintro ⟨idx, _, h2, hget⟩
        exact hget ▸ Walk.getVert_mem_support (P i) idx
    have hIj_ne : ∀ i : Fin R, (Ij i).Nonempty := by
      intro i
      have haC : (P i).getVert (a i j) ∈ C j :=
        (hmem i j (a i j) ((hab i j).1.trans (hab i j).2)).mpr ⟨le_rfl, (hab i j).1⟩
      exact ⟨⟨(P i).getVert (a i j), haC⟩,
        (hIj_mem i _).mpr ⟨a i j, le_rfl, (hab i j).1, rfl⟩⟩
    have hIj_conn : ∀ i : Fin R, (Gj.induce (Ij i : Set (C j))).Connected := by
      intro i
      have hseg := connected_induce_segment (P i) (hab i j).1 (hab i j).2
      let lift : H.induce {x : V | ∃ idx, a i j ≤ idx ∧ idx ≤ b i j ∧ (P i).getVert idx = x} →g
          Gj.induce (Ij i : Set (C j)) :=
        { toFun := fun z ↦
            ⟨⟨z.1, by
              obtain ⟨idx, h1, h2, hget⟩ := z.2
              exact hget ▸ (hmem i j idx (h2.trans (hab i j).2)).mpr ⟨h1, h2⟩⟩,
              Finset.mem_coe.mpr ((hIj_mem i _).mpr z.2)⟩
          map_rel' := fun h ↦ h }
      obtain ⟨z₀⟩ := hseg.nonempty
      refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨lift z₀⟩⟩
      have hx2 := (hIj_mem i x.1).mp (Finset.mem_coe.mp x.2)
      have hy2 := (hIj_mem i y.1).mp (Finset.mem_coe.mp y.2)
      have hreach := (hseg.preconnected ⟨x.1.1, hx2⟩ ⟨y.1.1, hy2⟩).map lift
      have hxeq : lift ⟨x.1.1, hx2⟩ = x := Subtype.ext (Subtype.ext rfl)
      have hyeq : lift ⟨y.1.1, hy2⟩ = y := Subtype.ext (Subtype.ext rfl)
      rwa [hxeq, hyeq] at hreach
    have hIj_disj : Pairwise fun i₁ i₂ : Fin R ↦ Disjoint (Ij i₁) (Ij i₂) := by
      intro i₁ i₂ hne
      refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        List.disjoint_left.mp (hP_disj hne)
          (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    rcases exists_star_or_chain_in_connected_graph (hC_conn j) Ij hIj_ne hIj_conn hIj_disj
        ht2 hR₁ hpow with
        ⟨a_s, K_s, ha_inj, hKs_ne, hKs_conn, hKs_disj, hKs_adj⟩ |
        ⟨b_c, B_s, hb_inj, hBs_disj, hBs_conn, hBs_cov, -, hBs_adj⟩
    · left
      let S : Finset (Fin R) := Finset.univ.image a_s
      let K : Finset V := K_s.image Subtype.val
      refine ⟨S, K, ?_, ?_, hKs_ne.image _, hconn_out j K_s hKs_conn, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
      · intro v hv
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
        exact x.2
      · intro i hi v hvK hvP
        obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hvK
        exact Finset.disjoint_left.mp (hKs_disj s') hxK
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvP⟩)
      · intro i hi
        obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨u, huK, v, hvI, huv⟩ := hKs_adj s'
        exact ⟨u.1, Finset.mem_image.mpr ⟨u, huK, rfl⟩,
          v.1, (Finset.mem_filter.mp hvI).2, huv⟩
    · right
      refine ⟨b_c, fun m ↦ (B_s m).image Subtype.val, hb_inj,
        fun m v hv ↦ by obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv; exact x.2,
        fun m₁ m₂ hne ↦ Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
          obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hv1
          obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hv2
          have hx_eq : x₁ = x₂ := Subtype.ext heq.symm
          exact Finset.disjoint_left.mp (hBs_disj hne) hx₁ (hx_eq ▸ hx₂),
        fun m ↦ hconn_out j (B_s m) (hBs_conn m),
        fun m idx h1 h2 ↦ ?_,
        fun m hm ↦ ?_⟩
      · have hvC : (P (b_c m)).getVert idx ∈ C j :=
          (hmem (b_c m) j idx (h2.trans (hab (b_c m) j).2)).mpr ⟨h1, h2⟩
        let x : C j := ⟨(P (b_c m)).getVert idx, hvC⟩
        have hxI : x ∈ Ij (b_c m) := (hIj_mem (b_c m) x).mpr ⟨idx, h1, h2, rfl⟩
        exact Finset.mem_image.mpr ⟨x, hBs_cov m hxI, rfl⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hBs_adj m hm
        exact ⟨u.1, Finset.mem_image.mpr ⟨u, hu, rfl⟩,
          v.1, Finset.mem_image.mpr ⟨v, hv, rfl⟩, huv⟩
  -- Partition `Fin L` into star clusters and chain clusters.
  let isStar : Fin L → Prop := fun j ↦
    ∃ (S : Finset (Fin R)) (K : Finset V),
      #S = t ∧ K ⊆ C j ∧ K.Nonempty ∧ (H.induce (K : Set V)).Connected ∧
      (∀ i ∈ S, ∀ v ∈ K, v ∉ (P i).support) ∧
      (∀ i ∈ S, ∃ u ∈ K, ∃ v ∈ (P i).support, H.Adj u v)
  let J_star : Finset (Fin L) := Finset.univ.filter isStar
  let J_chain : Finset (Fin L) := Finset.univ.filter fun j ↦ ¬ isStar j
  have hcard_split : #J_star + #J_chain = L := by
    have hdisj : Disjoint J_star J_chain := by
      refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
    have hunion : J_star ∪ J_chain = Finset.univ := by
      ext j
      simp only [J_star, J_chain, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em (isStar j)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpig : Nat.choose R t * (t * t) < #J_star ∨ Nat.choose R R₁ * r < #J_chain := by
    have hL : L = Nat.choose R t * (t * t) + Nat.choose R R₁ * r + 1 := rfl
    omega
  rcases hpig with hStar_many | hChain_many
  · -- Case 1: `> choose R t * t²` star clusters → `t²` stars on the same `t`-subset → `K_t` minor.
    have hch : ∀ j : Fin L, ∃ (S : Finset (Fin R)) (K : Finset V),
        isStar j → #S = t ∧ K ⊆ C j ∧ K.Nonempty ∧ (H.induce (K : Set V)).Connected ∧
          (∀ i ∈ S, ∀ v ∈ K, v ∉ (P i).support) ∧
          (∀ i ∈ S, ∃ u ∈ K, ∃ v ∈ (P i).support, H.Adj u v) := fun j ↦ by
      by_cases h : isStar j
      · obtain ⟨S, K, hspec⟩ := h
        exact ⟨S, K, fun _ ↦ hspec⟩
      · exact ⟨∅, ∅, fun h' ↦ (h h').elim⟩
    choose S_of K_of hSK using hch
    let targets : Finset (Finset (Fin R)) := Finset.powersetCard t (Finset.univ : Finset (Fin R))
    have htargets_card : #targets = Nat.choose R t := by
      simp [targets]
    have hmaps : ∀ j ∈ J_star, S_of j ∈ targets := by
      intro j hj
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (hSK j (Finset.mem_filter.mp hj).2).1⟩
    obtain ⟨S, hStarg, hfib_gt⟩ := exists_fiber_card_gt hmaps (htargets_card.symm ▸ hStar_many)
    have hScard : #S = t := (Finset.mem_powersetCard.mp hStarg).2
    let fS : Fin t ↪o Fin R := S.orderEmbOfFin hScard
    obtain ⟨F_sub, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq (le_of_lt hfib_gt)
    let gStar : Fin (t * t) ↪o Fin L := F_sub.orderEmbOfFin hF_card
    have hgStar_mem : ∀ m : Fin (t * t), isStar (gStar m) ∧ S_of (gStar m) = S := by
      intro m
      have hmemF := hF_sub (F_sub.orderEmbOfFin_mem hF_card m)
      have h1 := (Finset.mem_filter.mp hmemF).1
      have h2 := (Finset.mem_filter.mp hmemF).2
      exact ⟨(Finset.mem_filter.mp h1).2, h2⟩
    have hK_minor : IsMinor (completeGraph (Fin t)) H := by
      refine isMinor_completeGraph_of_disjointStars (fun i ↦ P (fS i)) (fun m ↦ K_of (gStar m))
        (fun i₁ i₂ hne ↦ hP_disj (fS.injective.ne hne))
        (fun m₁ m₂ hne ↦ (hC_disj (gStar.injective.ne hne)).mono
          (hSK _ (hgStar_mem m₁).1).2.1 (hSK _ (hgStar_mem m₂).1).2.1)
        (fun m ↦ (hSK _ (hgStar_mem m).1).2.2.2.1)
        (fun m i v hvK hvP ↦ ?_)
        (fun m i ↦ ?_)
      · have hiS : fS i ∈ S_of (gStar m) :=
          (hgStar_mem m).2.symm ▸ S.orderEmbOfFin_mem hScard i
        exact (hSK _ (hgStar_mem m).1).2.2.2.2.1 (fS i) hiS v hvK hvP
      · have hiS : fS i ∈ S_of (gStar m) :=
          (hgStar_mem m).2.symm ▸ S.orderEmbOfFin_mem hScard i
        exact (hSK _ (hgStar_mem m).1).2.2.2.2.2 (fS i) hiS
    exact (isMinor_rectGridGraph_completeGraph htr).trans hK_minor
  · -- Case 2: `> choose R R₁ * r` chain clusters → `r` chains on the same `R₁`-subset → grid.
    have hch : ∀ j : Fin L, ∃ (b_c : Fin R₁ → Fin R) (B_c : Fin R₁ → Finset V),
        ¬ isStar j →
          Function.Injective b_c ∧
          (∀ m, B_c m ⊆ C j) ∧
          (Pairwise fun m₁ m₂ : Fin R₁ ↦ Disjoint (B_c m₁) (B_c m₂)) ∧
          (∀ m, (H.induce (B_c m : Set V)).Connected) ∧
          (∀ m idx, a (b_c m) j ≤ idx → idx ≤ b (b_c m) j → (P (b_c m)).getVert idx ∈ B_c m) ∧
          (∀ (m : Fin R₁) (hm : m.1 + 1 < R₁),
            ∃ u ∈ B_c m, ∃ v ∈ B_c ⟨m.1 + 1, hm⟩, H.Adj u v) := fun j ↦ by
      by_cases h : isStar j
      · exact ⟨fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ∅, fun hn ↦ (hn h).elim⟩
      · rcases hcluster j with hst | ⟨bc, Bc, hspec⟩
        · exact (h hst).elim
        · exact ⟨bc, Bc, fun _ ↦ hspec⟩
    choose bc_of Bc_of hBc using hch
    let targets : Finset (Finset (Fin R)) := Finset.powersetCard R₁ (Finset.univ : Finset (Fin R))
    have htargets_card : #targets = Nat.choose R R₁ := by
      simp [targets]
    have hmaps : ∀ j ∈ J_chain, Finset.univ.image (bc_of j) ∈ targets := by
      intro j hj
      have hinj := (hBc j (Finset.mem_filter.mp hj).2).1
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    obtain ⟨T, hTtarg, hfib_gt⟩ := exists_fiber_card_gt hmaps (htargets_card.symm ▸ hChain_many)
    have hTcard : #T = R₁ := (Finset.mem_powersetCard.mp hTtarg).2
    obtain ⟨F_sub, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq (le_of_lt hfib_gt)
    let gCh : Fin r ↪o Fin L := F_sub.orderEmbOfFin hF_card
    have hgCh_mem : ∀ j : Fin r,
        ¬ isStar (gCh j) ∧ Finset.univ.image (bc_of (gCh j)) = T := by
      intro j
      have hmemF := hF_sub (F_sub.orderEmbOfFin_mem hF_card j)
      exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hmemF).1).2,
        (Finset.mem_filter.mp hmemF).2⟩
    -- Align the `r` permutations via iterated Erdős–Szekeres.
    obtain ⟨f, dir, pos, hf_sm, -, hpos_sm, hbc_eq⟩ :=
      exists_common_aligned_subseq hr r T hTcard (fun j ↦ bc_of (gCh j))
        (fun j ↦ (hBc _ (hgCh_mem j).1).1) (fun j ↦ (hgCh_mem j).2)
    -- Re-orient each chain so all `r` chains visit `f 0, ..., f (r - 1)` in forward order.
    let Bdir : Fin r → Fin R₁ → Finset V := fun j m ↦
      if dir j then Bc_of (gCh j) m else Bc_of (gCh j) m.rev
    let bdir : Fin r → Fin R₁ → Fin R := fun j m ↦
      if dir j then bc_of (gCh j) m else bc_of (gCh j) m.rev
    let pdir : Fin r → Fin r → Fin R₁ := fun j i ↦
      if dir j then pos j i else (pos j i.rev).rev
    have hpdir_sm : ∀ j : Fin r, StrictMono (pdir j) := by
      intro j i₁ i₂ hlt
      dsimp only [pdir]
      split_ifs
      · exact hpos_sm j hlt
      · exact Fin.rev_lt_rev.mpr (hpos_sm j (Fin.rev_lt_rev.mpr hlt))
    have hbdir_eq : ∀ j i, bdir j (pdir j i) = f i := by
      intro j i
      dsimp only [bdir, pdir]
      cases hd : dir j
      · simp only [Bool.false_eq_true, ↓reduceIte, Fin.rev_rev]
        simpa only [hd, Bool.false_eq_true, ↓reduceIte, Fin.rev_rev] using hbc_eq j i.rev
      · simp only [↓reduceIte]
        simpa only [hd, ↓reduceIte] using hbc_eq j i
    have hBdir_sub : ∀ j m, Bdir j m ⊆ C (gCh j) := by
      intro j m; dsimp only [Bdir]; split_ifs
      · exact (hBc _ (hgCh_mem j).1).2.1 m
      · exact (hBc _ (hgCh_mem j).1).2.1 m.rev
    have hBdir_disj : ∀ j, Pairwise fun m₁ m₂ : Fin R₁ ↦ Disjoint (Bdir j m₁) (Bdir j m₂) := by
      intro j m₁ m₂ hne; dsimp only [Bdir]; split_ifs
      · exact (hBc _ (hgCh_mem j).1).2.2.1 hne
      · exact (hBc _ (hgCh_mem j).1).2.2.1 (Fin.rev_injective.ne hne)
    have hBdir_conn : ∀ j m, (H.induce (Bdir j m : Set V)).Connected := by
      intro j m
      by_cases hd : dir j = true
      · have heq : Bdir j m = Bc_of (gCh j) m := by simp [Bdir, hd]
        rw [heq]; exact (hBc _ (hgCh_mem j).1).2.2.2.1 m
      · have heq : Bdir j m = Bc_of (gCh j) m.rev := by simp [Bdir, hd]
        rw [heq]; exact (hBc _ (hgCh_mem j).1).2.2.2.1 m.rev
    have hBdir_cov : ∀ j m idx, a (bdir j m) (gCh j) ≤ idx → idx ≤ b (bdir j m) (gCh j) →
        (P (bdir j m)).getVert idx ∈ Bdir j m := by
      intro j m idx h1 h2
      dsimp only [bdir, Bdir] at h1 h2 ⊢
      cases hd : dir j
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
        exact (hBc _ (hgCh_mem j).1).2.2.2.2.1 m.rev idx h1 h2
      · simp only [hd, ↓reduceIte] at h1 h2 ⊢
        exact (hBc _ (hgCh_mem j).1).2.2.2.2.1 m idx h1 h2
    have hBdir_adj : ∀ (j : Fin r) (m : Fin R₁) (hm : m.1 + 1 < R₁),
        ∃ u ∈ Bdir j m, ∃ v ∈ Bdir j ⟨m.1 + 1, hm⟩, H.Adj u v := by
      intro j m hm
      dsimp only [Bdir]
      split_ifs
      · exact (hBc _ (hgCh_mem j).1).2.2.2.2.2 m hm
      · let m' : Fin R₁ := (⟨m.1 + 1, hm⟩ : Fin R₁).rev
        have hm' : m'.1 + 1 < R₁ := by
          dsimp only [m', Fin.val_rev]; omega
        have heq : (⟨m'.1 + 1, hm'⟩ : Fin R₁) = m.rev := by
          apply Fin.ext; dsimp only [m', Fin.val_rev]; omega
        obtain ⟨u, hu, v, hv, huv⟩ := (hBc _ (hgCh_mem j).1).2.2.2.2.2 m' hm'
        exact ⟨v, heq ▸ hv, u, hu, huv.symm⟩
    -- Coarsen each re-oriented `R₁`-chain into `r` vertical blocks along `pdir j`.
    let lo : Fin r → Fin r → ℕ := fun i j ↦ (pdir j i).1
    let hi : Fin r → Fin r → ℕ := fun i j ↦
      if hi' : i.1 + 1 < r then (pdir j ⟨i.1 + 1, hi'⟩).1 - 1 else (pdir j i).1
    have hlo_le_hi : ∀ i j, lo i j ≤ hi i j := by
      intro i j; dsimp only [lo, hi]
      split_ifs with hi'
      · have hlt : (pdir j i).1 < (pdir j ⟨i.1 + 1, hi'⟩).1 :=
          hpdir_sm j (show i < ⟨i.1 + 1, hi'⟩ from Nat.lt_succ_self i.1)
        omega
      · exact le_rfl
    have hhi_lt_R1 : ∀ i j, hi i j < R₁ := by
      intro i j; dsimp only [hi]
      split_ifs with hi'
      · have := (pdir j ⟨i.1 + 1, hi'⟩).isLt; omega
      · exact (pdir j i).isLt
    have hhi_lt_lo : ∀ {i₁ i₂ : Fin r} (j : Fin r), i₁ < i₂ → hi i₁ j < lo i₂ j := by
      intro i₁ i₂ j hlt
      have hi1 : i₁.1 + 1 < r := lt_of_le_of_lt hlt i₂.isLt
      have h1 : hi i₁ j = (pdir j ⟨i₁.1 + 1, hi1⟩).1 - 1 := by simp [hi, hi1]
      have hpos : (pdir j i₁).1 < (pdir j ⟨i₁.1 + 1, hi1⟩).1 :=
        hpdir_sm j (show i₁ < ⟨i₁.1 + 1, hi1⟩ from Nat.lt_succ_self i₁.1)
      have h2 : (pdir j ⟨i₁.1 + 1, hi1⟩).1 ≤ (pdir j i₂).1 :=
        (hpdir_sm j).monotone hlt
      dsimp only [lo]
      omega
    let VBlock : Fin r → Fin r → Finset V := fun i j ↦
      (Finset.univ.filter fun m : Fin R₁ ↦ lo i j ≤ m.1 ∧ m.1 ≤ hi i j).biUnion (Bdir j)
    -- Apply Section 4 to the aligned `r` paths and `r` clusters.
    refine isMinor_rectGridGraph_of_alignedChains
      (fun i ↦ P (f i)) (fun i j ↦ a (f i) (gCh j)) (fun i j ↦ b (f i) (gCh j))
      (fun j ↦ C (gCh j)) VBlock
      (fun i ↦ hP_path (f i))
      (fun i₁ i₂ hne ↦ hP_disj (hf_sm.injective.ne hne))
      (fun i j ↦ hab (f i) (gCh j))
      (fun i j hj ↦ ?_)
      (fun i j idx hidx ↦ hmem (f i) (gCh j) idx hidx)
      (fun j₁ j₂ hne ↦ hC_disj (gCh.injective.ne hne))
      (fun i j v hv ↦ ?_)
      (fun j i₁ i₂ hne ↦ ?_)
      (fun i j ↦ ?_)
      (fun i j idx h1 h2 ↦ ?_)
      (fun i j hi' ↦ ?_)
    · -- Strict ordering of `C (gCh j)` along `P (f i)`.
      have hlt_g : gCh j < gCh ⟨j.1 + 1, hj⟩ :=
        gCh.strictMono (show j < ⟨j.1 + 1, hj⟩ from Nat.lt_succ_self j.1)
      have hstep : ∀ d : ℕ, ∀ (k : Fin L) (hk : k.1 + d + 1 < L),
          b (f i) k < a (f i) ⟨k.1 + d + 1, hk⟩ := by
        intro d
        induction d with
        | zero => intro k hk; exact hord (f i) k hk
        | succ d ih =>
            intro k hk
            have h1 := ih k (by omega)
            have h2 := hab (f i) ⟨k.1 + d + 1, by omega⟩
            have h3 := hord (f i) ⟨k.1 + d + 1, by omega⟩ (by dsimp only; omega)
            have hfeq : (⟨(⟨k.1 + d + 1, by omega⟩ : Fin L).1 + 1, by dsimp only; omega⟩ : Fin L) =
                ⟨k.1 + (d + 1) + 1, hk⟩ := Fin.ext (by dsimp only; omega)
            rw [hfeq] at h3
            omega
      have hlt_v : (gCh j).1 < (gCh ⟨j.1 + 1, hj⟩).1 := hlt_g
      have h := hstep ((gCh ⟨j.1 + 1, hj⟩).1 - (gCh j).1 - 1) (gCh j) (by omega)
      have hfin : (⟨(gCh j).1 + ((gCh ⟨j.1 + 1, hj⟩).1 - (gCh j).1 - 1) + 1, by omega⟩ : Fin L) =
          gCh ⟨j.1 + 1, hj⟩ := Fin.ext (by dsimp only; omega)
      rwa [hfin] at h
    · obtain ⟨m, -, hvm⟩ := Finset.mem_biUnion.mp hv
      exact hBdir_sub j m hvm
    · refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      obtain ⟨m₁, hm₁, hvB1⟩ := Finset.mem_biUnion.mp hv1
      obtain ⟨m₂, hm₂, hvB2⟩ := Finset.mem_biUnion.mp hv2
      have h1 := (Finset.mem_filter.mp hm₁).2
      have h2 := (Finset.mem_filter.mp hm₂).2
      have hm_ne : m₁ ≠ m₂ := by
        intro heq; subst heq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hhi_lt_lo j hlt; omega
        · have := hhi_lt_lo j hgt; omega
      exact Finset.disjoint_left.mp (hBdir_disj j hm_ne) hvB1 hvB2
    · let len := hi i j - lo i j
      have hle := hlo_le_hi i j
      have hltR := hhi_lt_R1 i j
      let Bseg : Fin (len + 1) → Set V := fun d ↦ (Bdir j ⟨lo i j + d.1, by omega⟩ : Set V)
      have heq : (VBlock i j : Set V) = ⋃ d : Fin (len + 1), Bseg d := by
        ext v
        simp only [VBlock, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Set.mem_iUnion, Bseg]
        constructor
        · rintro ⟨m, ⟨h1, h2⟩, hvm⟩
          refine ⟨⟨m.1 - lo i j, by omega⟩, ?_⟩
          have hmeq : (⟨lo i j + (m.1 - lo i j), by omega⟩ : Fin R₁) = m :=
            Fin.ext (by dsimp only; omega)
          rwa [hmeq]
        · rintro ⟨d, hvd⟩
          exact ⟨⟨lo i j + d.1, by omega⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, hvd⟩
      rw [heq]
      refine connected_induce_biUnion_chain Bseg (fun d ↦ hBdir_conn j _) (fun d hd ↦ ?_)
      obtain ⟨u, hu, v, hv, huv⟩ := hBdir_adj j ⟨lo i j + d.1, by omega⟩ (by dsimp only; omega)
      have hnext : (⟨lo i j + d.1 + 1, by omega⟩ : Fin R₁) =
          ⟨lo i j + (d.1 + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      exact ⟨u, hu, v, show v ∈ (Bdir j ⟨lo i j + (d.1 + 1), by omega⟩ : Set V) from
        Finset.mem_coe.mpr (hnext ▸ hv), huv⟩
    · refine Finset.mem_biUnion.mpr ⟨pdir j i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_rfl, hlo_le_hi i j⟩, ?_⟩
      have hcov := hBdir_cov j (pdir j i) idx
      rw [hbdir_eq j i] at hcov
      exact hcov h1 h2
    · have hhi_eq : hi i j = (pdir j ⟨i.1 + 1, hi'⟩).1 - 1 := by simp [hi, hi']
      have hlt_p : (pdir j i).1 < (pdir j ⟨i.1 + 1, hi'⟩).1 :=
        hpdir_sm j (show i < ⟨i.1 + 1, hi'⟩ from Nat.lt_succ_self i.1)
      have hhi_lt := hhi_lt_R1 i j
      have hsucc : hi i j + 1 = lo ⟨i.1 + 1, hi'⟩ j := by dsimp only [lo]; omega
      obtain ⟨u, hu, v, hv, huv⟩ := hBdir_adj j ⟨hi i j, hhi_lt⟩ (by
        dsimp only; have := (pdir j ⟨i.1 + 1, hi'⟩).isLt; omega)
      refine ⟨u, Finset.mem_biUnion.mpr ⟨⟨hi i j, hhi_lt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_le_hi i j, le_rfl⟩, hu⟩,
        v, Finset.mem_biUnion.mpr ⟨⟨hi i j + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by
            dsimp only; have := hlo_le_hi ⟨i.1 + 1, hi'⟩ j; omega⟩, hv⟩, huv⟩

end MainStage5

end GridComb

end Papers.arxiv_2407_07051.ExcludedGrid
