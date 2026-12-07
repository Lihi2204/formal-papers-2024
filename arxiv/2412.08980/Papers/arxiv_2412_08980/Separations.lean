module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Márton Marits, "Cover numbers by certain graph families", arXiv:2412.08980v2 (2024-12-12),
   https://arxiv.org/abs/2412.08980v2. Original paper copyright (c) 2024 Márton Marits, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.Comparability

/-!
# Hierarchy Separations Among Perfect, GSP, Co-Unipolar, and Bipartite Covers (`arXiv:2412.08980v2`)

Formalization of Theorems `thm:far2`, `thm:far3`, and `thm:far4` from Márton Marits, *Cover numbers
by certain graph families* (`arXiv:2412.08980v2`, `main.tex`),
together with formal counterexamples documenting the omitted ceiling rounding in `thm:far3` and
`thm:far4`:

1. **Separation of `c_{PERF}` and `c_{GSP}` (`thm:far2`)**:
   `Papers.arxiv_2412_08980.exists_isPerfect_edgeCoveringNumber_isComparability_eq` constructs for
   every `k` a finite perfect graph `H` with `cov_COMP(H) = k` by a vertex-addition discrete
   intermediate-value argument on `closedIntervalPairGraph N`, and
   `Papers.arxiv_2412_08980.exists_isPerfect_half_le_edgeCoveringNumber_isGeneralizedSplit`
   deduces for every `k ≥ 1` a finite perfect graph `H` with `cov_PERF(H) = 1` and
   `k / 2 ≤ cov_GSP(H)`.
2. **Separation of `c_{GSP}` and `c_{coUNIP}` (`thm:far3`)**:
   `Papers.arxiv_2412_08980.disjCliques_isGeneralizedSplit_and_edgeCoveringNumber_isCoUnipolar`
   and `Papers.arxiv_2412_08980.exists_isGeneralizedSplit_edgeCoveringNumber_isCoUnipolar` prove
   the sharp repaired identity `cov_coUNIP(k K_l) = min k ⌈log₂ l⌉₊` for `0 < k ≤ l`.
   `Papers.arxiv_2412_08980.erratum_thm_far3_unrounded_counterexample` shows that `3 K_3` has
   `cov_coUNIP(3 K_3) = 2` while no natural number equals `min 3 (Real.logb 2 3)`.
3. **Separation of `c_{coUNIP}` and `c_{BIP}` (`thm:far4`)**:
   `Papers.arxiv_2412_08980.top_isCoUnipolar_and_edgeCoveringNumber_isBipartite` and
   `Papers.arxiv_2412_08980.exists_isCoUnipolar_edgeCoveringNumber_isBipartite` prove the sharp
   repaired identity `cov_BIP(K_k) = ⌈log₂ k⌉₊` for `k ≥ 1`.
   `Papers.arxiv_2412_08980.erratum_thm_far4_unrounded_counterexample` shows `cov_BIP(K_3) = 2`
   while no natural number equals `Real.logb 2 3`.

## Main declarations

- `Papers.arxiv_2412_08980.exists_isPerfect_edgeCoveringNumber_isComparability_eq`
- `Papers.arxiv_2412_08980.exists_isPerfect_half_le_edgeCoveringNumber_isGeneralizedSplit`
- `Papers.arxiv_2412_08980.disjCliques_isGeneralizedSplit_and_edgeCoveringNumber_isCoUnipolar`
- `Papers.arxiv_2412_08980.exists_isGeneralizedSplit_edgeCoveringNumber_isCoUnipolar`
- `Papers.arxiv_2412_08980.erratum_thm_far3_unrounded_counterexample`
- `Papers.arxiv_2412_08980.top_isCoUnipolar_and_edgeCoveringNumber_isBipartite`
- `Papers.arxiv_2412_08980.exists_isCoUnipolar_edgeCoveringNumber_isBipartite`
- `Papers.arxiv_2412_08980.erratum_thm_far4_unrounded_counterexample`

## Source correspondence

- `thm:far2` (`ll. 156–158`, proof `ll. 207–213`):
  `Papers.arxiv_2412_08980.exists_isPerfect_edgeCoveringNumber_isComparability_eq`,
  `Papers.arxiv_2412_08980.exists_isPerfect_half_le_edgeCoveringNumber_isGeneralizedSplit`.
- `thm:far3` (`ll. 160–162`, proof `ll. 215–225`):
  `Papers.arxiv_2412_08980.disjCliques_isGeneralizedSplit_and_edgeCoveringNumber_isCoUnipolar`,
  `Papers.arxiv_2412_08980.exists_isGeneralizedSplit_edgeCoveringNumber_isCoUnipolar`,
  `Papers.arxiv_2412_08980.erratum_thm_far3_unrounded_counterexample`.
- `thm:far4` (`ll. 164–166`, proof `ll. 227–229`):
  `Papers.arxiv_2412_08980.top_isCoUnipolar_and_edgeCoveringNumber_isBipartite`,
  `Papers.arxiv_2412_08980.exists_isCoUnipolar_edgeCoveringNumber_isBipartite`,
  `Papers.arxiv_2412_08980.erratum_thm_far4_unrounded_counterexample`.
-/

public section

namespace Papers.arxiv_2412_08980

open SimpleGraph Finset

/-! ### Private Helpers -/

private lemma edgeCoveringNumber_isComparability_iso_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (iso : G ≃g H) :
    G.edgeCoveringNumber SimpleGraph.IsComparability =
      H.edgeCoveringNumber SimpleGraph.IsComparability := by
  refine iso.edgeCoveringNumber_eq ?_ ?_
  · intro K _ hK
    let emb : K.comap iso.symm ↪g K :=
      { toEmbedding := iso.symm.toEmbedding.toEmbedding
        map_rel_iff' := Iff.rfl }
    exact emb.isComparability hK
  · intro K _ hK
    let emb : K.comap iso ↪g K :=
      { toEmbedding := iso.toEmbedding.toEmbedding
        map_rel_iff' := Iff.rfl }
    exact emb.isComparability hK

private lemma edgeCoveringNumber_isComparability_ne_top {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.edgeCoveringNumber SimpleGraph.IsComparability ≠ ⊤ := by
  have hle : G.edgeCoveringNumber SimpleGraph.IsComparability ≤
      G.edgeCoveringNumber SimpleGraph.IsBipartite :=
    edgeCoveringNumber_mono_pred (fun _ _ h ↦ h.isComparability) G
  rw [edgeCoveringNumber_isBipartite_eq_clog] at hle
  exact (hle.trans_lt (ENat.natCast_lt_top _)).ne

private lemma disjCliques_reachable_fst {k l : ℕ} {x y : Fin k × Fin l}
    (hr : (disjCliques k l).Reachable x y) : x.1 = y.1 := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih => exact ((disjCliques_adj k l a b).mp hab).1.trans ih

private lemma one_lt_logb_two_three : 1 < Real.logb 2 3 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  norm_num

private lemma logb_two_three_lt_two : Real.logb 2 3 < 2 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

private lemma natCast_ne_logb_two_three (m : ℕ) : (m : ℝ) ≠ Real.logb 2 3 := by
  intro h
  rcases le_or_gt m 1 with hm | hm
  · have h1 : (m : ℝ) ≤ 1 := by exact_mod_cast hm
    linarith [one_lt_logb_two_three]
  · have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith [logb_two_three_lt_two]

private lemma discrete_ivt {φ : ℕ → ℕ} {M k : ℕ}
    (h0 : φ 0 = 0) (hkM : k ≤ φ M) (hstep : ∀ t < M, φ (t + 1) ≤ φ t + 1) :
    ∃ t ≤ M, φ t = k := by
  induction M with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ m ih =>
    rcases le_or_gt k (φ m) with hm | hm
    · obtain ⟨t, htm, ht⟩ := ih hm fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht)
      exact ⟨t, htm.trans (Nat.le_succ m), ht⟩
    · have := hstep m (Nat.lt_succ_self m)
      exact ⟨m + 1, le_rfl, by omega⟩

/-! ### 1. Separation of `c_{PERF}` and `c_{GSP}` (`thm:far2`) -/

/-- **Intermediate step in `thm:far2` (`main.tex`, line 212)**: for every `k : ℕ`, there exists
a finite perfect simple graph `H` on `Fin n` whose comparability edge-covering number equals `k`. -/
theorem exists_isPerfect_edgeCoveringNumber_isComparability_eq (k : ℕ) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      H.IsPerfect ∧ H.edgeCoveringNumber SimpleGraph.IsComparability = k := by
  classical
  obtain ⟨N, hlt⟩ := lt_edgeCoveringNumber_isComparability_closedIntervalPairGraph k
  let G := closedIntervalPairGraph N
  let M : ℕ := Fintype.card (ClosedIntervalPair N)
  let e : ClosedIntervalPair N ≃ Fin M := Fintype.equivFin (ClosedIntervalPair N)
  let S : ℕ → Set (ClosedIntervalPair N) := fun t ↦ {p | (e p).1 < t}
  let φ : ℕ → ℕ := fun t ↦ ((G.induce (S t)).edgeCoveringNumber SimpleGraph.IsComparability).toNat
  have hφ_eq : ∀ t : ℕ,
      (G.induce (S t)).edgeCoveringNumber SimpleGraph.IsComparability = (φ t : ℕ∞) := fun t ↦
    (ENat.natCast_toNat (edgeCoveringNumber_isComparability_ne_top (G.induce (S t)))).symm
  have hφ0 : φ 0 = 0 := by
    have hbot : G.induce (S 0) = ⊥ := by
      ext ⟨p, hp⟩ ⟨q, _⟩
      exact absurd hp (Nat.not_lt_zero _)
    have hzero : (φ 0 : ℕ∞) = 0 := by
      rw [← hφ_eq 0, hbot, edgeCoveringNumber_bot]
    exact Nat.cast_eq_zero.mp hzero
  have hkM : k ≤ φ M := by
    let emb : G.induce (S M) ≃g G :=
      { toFun := Subtype.val
        invFun := fun p ↦ ⟨p, (e p).isLt⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hcov_eq := edgeCoveringNumber_isComparability_iso_eq emb
    rw [hφ_eq M] at hcov_eq
    exact Nat.cast_le.mp (hlt.le.trans hcov_eq.symm.le)
  have hstep : ∀ t < M, φ (t + 1) ≤ φ t + 1 := by
    intro t ht
    let G₀ := G.induce (S t)
    let G₁ := G.induce (S (t + 1))
    let c : ℕ := φ t
    have hc_cov : G₀.IsEdgeCovering SimpleGraph.IsComparability c := by
      by_cases hbot : G₀ = ⊥
      · have hc0 : c = 0 := by
          have h0 : (G.induce (S t)).edgeCoveringNumber SimpleGraph.IsComparability = 0 := by
            change G₀.edgeCoveringNumber SimpleGraph.IsComparability = 0
            rw [hbot, edgeCoveringNumber_bot]
          have h1 : (c : ℕ∞) = 0 := by
            dsimp [c]
            rw [← hφ_eq t]
            exact h0
          exact Nat.cast_eq_zero.mp h1
        rw [hc0, isEdgeCovering_zero_iff]
        exact hbot
      · exact (edgeCoveringNumber_le_coe_iff_of_ne_bot hbot).mp (hφ_eq t).le
    obtain ⟨H, hH_comp, hH_sup⟩ := (isEdgeCovering_iff _ _ _).mp hc_cov
    let H' : Fin c → SimpleGraph (S (t + 1)) := fun i ↦
      { Adj := fun x y ↦ ∃ (hx : x.1 ∈ S t) (hy : y.1 ∈ S t), (H i).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩
        symm := ⟨fun _ _ ⟨hx, hy, hadj⟩ ↦ ⟨hy, hx, hadj.symm⟩⟩
        loopless := ⟨fun _ ⟨hx, _, hadj⟩ ↦ (H i).loopless.irrefl _ hadj⟩ }
    have hH'_comp : ∀ i : Fin c, (H' i).IsComparability := by
      intro i
      obtain ⟨r, hr⟩ := isComparability_iff.mp (hH_comp i)
      let r' : PartialOrder (S (t + 1)) :=
        { le := fun x y ↦ x = y ∨ ∃ (hx : x.1 ∈ S t) (hy : y.1 ∈ S t), r.lt ⟨x.1, hx⟩ ⟨y.1, hy⟩
          lt := fun x y ↦ ∃ (hx : x.1 ∈ S t) (hy : y.1 ∈ S t), r.lt ⟨x.1, hx⟩ ⟨y.1, hy⟩
          le_refl := fun _ ↦ Or.inl rfl
          le_trans := fun x y z hxy hyz ↦ by
            rcases hxy with rfl | ⟨hx, hy, hxy⟩
            · exact hyz
            · rcases hyz with rfl | ⟨_, hz, hyz⟩
              · exact Or.inr ⟨hx, hy, hxy⟩
              · exact Or.inr ⟨hx, hz, @lt_trans _ r.toPreorder _ _ _ hxy hyz⟩
          le_antisymm := fun x y hxy hyx ↦ by
            rcases hxy with rfl | ⟨hx, hy, hxy⟩
            · rfl
            · rcases hyx with rfl | ⟨_, _, hyx⟩
              · rfl
              · exact (@lt_asymm _ r.toPreorder _ _ hxy hyx).elim
          lt_iff_le_not_ge := fun x y ↦ by
            refine ⟨fun ⟨hx, hy, hlt⟩ ↦ ⟨Or.inr ⟨hx, hy, hlt⟩, ?_⟩, fun ⟨hle, hnge⟩ ↦ ?_⟩
            · rintro (rfl | ⟨_, _, hyx⟩)
              · exact @lt_irrefl _ r.toPreorder _ hlt
              · exact @lt_asymm _ r.toPreorder _ _ hlt hyx
            · exact hle.resolve_left fun heq ↦ hnge (Or.inl heq.symm) }
      refine isComparability_iff.mpr ⟨r', fun x y ↦ ?_⟩
      refine ⟨fun ⟨hx, hy, hadj⟩ ↦ ?_, fun hlt ↦ ?_⟩
      · exact ((hr _ _).mp hadj).imp (fun h ↦ ⟨hx, hy, h⟩) (fun h ↦ ⟨hy, hx, h⟩)
      · rcases hlt with ⟨hx, hy, hxy⟩ | ⟨hy, hx, hyx⟩
        · exact ⟨hx, hy, (hr _ _).mpr (Or.inl hxy)⟩
        · exact ⟨hx, hy, (hr _ _).mpr (Or.inr hyx)⟩
    let v₀ : ClosedIntervalPair N := e.symm ⟨t, ht⟩
    let Star : SimpleGraph (S (t + 1)) :=
      { Adj := fun x y ↦ G₁.Adj x y ∧ (x.1 = v₀ ∨ y.1 = v₀)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ G₁.loopless.irrefl _ h.1⟩ }
    have hStar_bip :
        Star.IsBipartiteWith {x : S (t + 1) | x.1 = v₀} {x : S (t + 1) | x.1 ≠ v₀} := by
      refine IsBipartiteWith.mk (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1) ?_
      intro x y ⟨hadj, hxy⟩
      have hne : x.1 ≠ y.1 := fun heq ↦ G₁.ne_of_adj hadj (Subtype.ext heq)
      rcases hxy with hx | hy
      · exact Or.inl ⟨hx, fun hy ↦ hne (hx.trans hy.symm)⟩
      · exact Or.inr ⟨fun hx ↦ hne (hx.trans hy.symm), hy⟩
    have hStar_comp : Star.IsComparability := hStar_bip.isComparability
    have hsup : (⨆ i, H' i) ⊔ Star = G₁ := by
      ext x y
      simp only [sup_adj, iSup_adj]
      refine ⟨?_, ?_⟩
      · rintro (⟨i, hx, hy, hadj⟩ | hadj)
        · have hadj₀ : G₀.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
            rw [← hH_sup, iSup_adj]
            exact ⟨i, hadj⟩
          exact hadj₀
        · exact hadj.1
      · intro hadj
        by_cases hv : x.1 = v₀ ∨ y.1 = v₀
        · exact Or.inr ⟨hadj, hv⟩
        · push Not at hv
          have hx : x.1 ∈ S t := by
            have hx1 : (e x.1).1 < t + 1 := x.2
            have hxne : (e x.1).1 ≠ t := fun heq ↦
              hv.1 (e.eq_symm_apply.mpr (Fin.ext heq))
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx1) hxne
          have hy : y.1 ∈ S t := by
            have hy1 : (e y.1).1 < t + 1 := y.2
            have hyne : (e y.1).1 ≠ t := fun heq ↦
              hv.2 (e.eq_symm_apply.mpr (Fin.ext heq))
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy1) hyne
          have hadj₀ : G₀.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := hadj
          rw [← hH_sup, iSup_adj] at hadj₀
          obtain ⟨i, hi⟩ := hadj₀
          exact Or.inl ⟨i, hx, hy, hi⟩
    have hcov₁ : G₁.IsEdgeCovering SimpleGraph.IsComparability (c + 1) := by
      have hcov_H' : (⨆ i, H' i).IsEdgeCovering SimpleGraph.IsComparability c :=
        (isEdgeCovering_iff _ _ _).mpr ⟨H', hH'_comp, rfl⟩
      have hcov_Star : Star.IsEdgeCovering SimpleGraph.IsComparability 1 :=
        (isEdgeCovering_one_iff _ _).mpr hStar_comp
      rw [← hsup]
      exact hcov_H'.sup hcov_Star
    have hle := hcov₁.edgeCoveringNumber_le
    change G₁.edgeCoveringNumber SimpleGraph.IsComparability ≤ ((c + 1 : ℕ) : ℕ∞) at hle
    rw [hφ_eq (t + 1), Nat.cast_le] at hle
    exact hle
  obtain ⟨t₀, _, hφt₀⟩ := discrete_ivt hφ0 hkM hstep
  let n : ℕ := Fintype.card (S t₀)
  let e₀ : S t₀ ≃ Fin n := Fintype.equivFin (S t₀)
  let H : SimpleGraph (Fin n) := (G.induce (S t₀)).comap e₀.symm
  let iso : G.induce (S t₀) ≃g H :=
    { toEquiv := e₀
      map_rel_iff' := by simp [H] }
  have hG_perf : (G.induce (S t₀)).IsPerfect :=
    (Embedding.induce (S t₀)).isPerfect (isPerfect_closedIntervalPairGraph N)
  have hH_perf : H.IsPerfect := (iso.isPerfect_iff).mp hG_perf
  refine ⟨n, H, hH_perf, ?_⟩
  rw [← edgeCoveringNumber_isComparability_iso_eq iso, hφ_eq t₀, hφt₀]

/-- **Theorem (`thm:far2`)**: for every `k ≥ 1`, there exists a finite perfect simple graph `H` on
`Fin n` with `cov_PERF(H) = 1` and integer generalized-split edge-covering number `c` satisfying
`(k : ℝ) / 2 ≤ c`. -/
theorem exists_isPerfect_half_le_edgeCoveringNumber_isGeneralizedSplit {k : ℕ} (hk : 1 ≤ k) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      H.IsPerfect ∧ H.edgeCoveringNumber SimpleGraph.IsPerfect = 1 ∧
        ∃ c : ℕ, H.edgeCoveringNumber SimpleGraph.IsGeneralizedSplit = c ∧
          (k : ℝ) / 2 ≤ (c : ℝ) := by
  obtain ⟨n, H, hH_perf, hH_comp⟩ := exists_isPerfect_edgeCoveringNumber_isComparability_eq k
  have hH_ne : H ≠ ⊥ := by
    intro hbot
    subst hbot
    rw [edgeCoveringNumber_bot] at hH_comp
    have hk0 : k = 0 := Nat.cast_eq_zero.mp hH_comp.symm
    omega
  have hH_perf_cov : H.edgeCoveringNumber SimpleGraph.IsPerfect = 1 :=
    edgeCoveringNumber_eq_one_of_ne_bot hH_ne hH_perf
  have hGSP_le_bip : H.edgeCoveringNumber SimpleGraph.IsGeneralizedSplit ≤
      H.edgeCoveringNumber SimpleGraph.IsBipartite :=
    edgeCoveringNumber_mono_pred (fun _ _ hbip ↦ hbip.isGeneralizedSplit) H
  have hGSP_ne_top : H.edgeCoveringNumber SimpleGraph.IsGeneralizedSplit ≠ ⊤ := by
    rw [edgeCoveringNumber_isBipartite_eq_clog] at hGSP_le_bip
    exact (hGSP_le_bip.trans_lt (ENat.natCast_lt_top _)).ne
  let c : ℕ := (H.edgeCoveringNumber SimpleGraph.IsGeneralizedSplit).toNat
  have hc_eq : H.edgeCoveringNumber SimpleGraph.IsGeneralizedSplit = (c : ℕ∞) :=
    (ENat.natCast_toNat hGSP_ne_top).symm
  have hcov_gsp : H.IsEdgeCovering SimpleGraph.IsGeneralizedSplit c :=
    (edgeCoveringNumber_le_coe_iff_of_ne_bot hH_ne).mp hc_eq.le
  obtain ⟨G, hG_gsp, hG_sup⟩ := (isEdgeCovering_iff _ _ _).mp hcov_gsp
  have hG_comp : ∀ i : Fin c, ∃ K : Fin 2 → SimpleGraph (Fin n),
      (∀ j, (K j).IsComparability) ∧ (⨆ j, K j) = G i := fun i ↦
    (isEdgeCovering_iff _ _ _).mp (hG_gsp i).isEdgeCovering_isComparability_two
  choose K hK_comp hK_sup using hG_comp
  let e : Fin c × Fin 2 ≃ Fin (c * 2) := finProdFinEquiv
  let L : Fin (c * 2) → SimpleGraph (Fin n) := fun m ↦ K (e.symm m).1 (e.symm m).2
  have hL_comp : ∀ m : Fin (c * 2), (L m).IsComparability := fun m ↦
    hK_comp (e.symm m).1 (e.symm m).2
  have hL_sup : (⨆ m : Fin (c * 2), L m) = H := by
    rw [← hG_sup]
    ext u v
    simp only [iSup_adj, L]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, hm⟩
      exact ⟨(e.symm m).1, by rw [← hK_sup (e.symm m).1, iSup_adj]; exact ⟨(e.symm m).2, hm⟩⟩
    · rintro ⟨i, hi⟩
      rw [← hK_sup i, iSup_adj] at hi
      obtain ⟨j, hj⟩ := hi
      exact ⟨e (i, j), by simpa [e] using hj⟩
  have hcov_comp : H.IsEdgeCovering SimpleGraph.IsComparability (c * 2) :=
    (isEdgeCovering_iff _ _ _).mpr ⟨L, hL_comp, hL_sup⟩
  have hk_le : k ≤ c * 2 := by
    have hle : (k : ℕ∞) ≤ ((c * 2 : ℕ) : ℕ∞) := hH_comp ▸ hcov_comp.edgeCoveringNumber_le
    exact Nat.cast_le.mp hle
  refine ⟨n, H, hH_perf, hH_perf_cov, c, hc_eq, ?_⟩
  have hk_real : (k : ℝ) ≤ (c : ℝ) * 2 := by exact_mod_cast hk_le
  linarith

/-! ### 2. Separation of `c_{GSP}` and `c_{coUNIP}` (`thm:far3`) -/

/-- **Theorem (`thm:far3`, sharp repaired form)**: for all `0 < k ≤ l`, `disjCliques k l` (`k K_l`)
is a generalized split graph with co-unipolar edge-covering number equal to
`min k ⌈Real.logb 2 l⌉₊`. -/
theorem disjCliques_isGeneralizedSplit_and_edgeCoveringNumber_isCoUnipolar {k l : ℕ}
    (hk : 0 < k) (hkl : k ≤ l) :
    (disjCliques k l).IsGeneralizedSplit ∧
      (disjCliques k l).edgeCoveringNumber SimpleGraph.IsCoUnipolar =
        (min k (Nat.ceil (Real.logb 2 l)) : ℕ∞) := by
  refine ⟨isGeneralizedSplit_disjCliques k l, ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (hk.trans_le hkl)) with rfl | hl2
  · have hbot : disjCliques k 1 = ⊥ := by
      ext a b
      simp [Subsingleton.elim a.2 b.2]
    rw [hbot, edgeCoveringNumber_bot]
    simp [Real.logb_one]
  · have _ : Nonempty (Fin k × Fin l) := ⟨(⟨0, hk⟩, ⟨0, by omega⟩)⟩
    apply le_antisymm
    · refine le_min ?_ ?_
      · let H : Fin k → SimpleGraph (Fin k × Fin l) := fun i ↦
          { Adj := fun x y ↦ x.1 = i ∧ y.1 = i ∧ x.2 ≠ y.2
            symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
            loopless := ⟨fun _ h ↦ h.2.2 rfl⟩ }
        have hcov : (disjCliques k l).IsEdgeCovering SimpleGraph.IsCoUnipolar k := by
          refine (isEdgeCovering_iff _ _ _).mpr ⟨H, fun i ↦ ?_, ?_⟩
          · rw [isCoUnipolar_iff, isUnipolar_iff_exists_isClique_isClusterGraph_compl]
            refine ⟨{p : Fin k × Fin l | p.1 ≠ i}, ?_, ?_⟩
            · intro x hx y hy hxy
              rw [compl_adj]
              refine ⟨hxy, ?_⟩
              intro hadj
              exact hx hadj.1
            · rw [isClusterGraph_iff_adj_trans]
              intro x y z hxy _
              exfalso
              have hx1 : x.1.1 = i := by
                by_contra hne_i
                exact x.2 hne_i
              have hy1 : y.1.1 = i := by
                by_contra hne_i
                exact y.2 hne_i
              have hne_xy : x.1 ≠ y.1 := hxy.ne.imp Subtype.ext
              have hne_snd : x.1.2 ≠ y.1.2 := fun hsnd ↦
                hne_xy (Prod.ext (hx1.trans hy1.symm) hsnd)
              exact hxy.2 ⟨hx1, hy1, hne_snd⟩
          · ext x y
            simp only [iSup_adj, disjCliques_adj, H]
            exact ⟨fun ⟨_, hx, hy, hxy⟩ ↦ ⟨hx.trans hy.symm, hxy⟩,
              fun ⟨hxy, hsnd⟩ ↦ ⟨x.1, rfl, hxy.symm, hsnd⟩⟩
        exact hcov.edgeCoveringNumber_le
      · have hmono : (disjCliques k l).edgeCoveringNumber SimpleGraph.IsCoUnipolar ≤
            (disjCliques k l).edgeCoveringNumber SimpleGraph.IsBipartite :=
          edgeCoveringNumber_mono_pred (fun _ _ h ↦ h.isCoUnipolar) (disjCliques k l)
        have hchr : (disjCliques k l).chromaticNumber = l := by
          apply le_antisymm
          · refine chromaticNumber_le_iff_colorable.mpr ⟨Coloring.mk Prod.snd ?_⟩
            intro x y hadj
            exact ((disjCliques_adj k l x y).mp hadj).2
          · let emb : (⊤ : SimpleGraph (Fin l)) ↪g disjCliques k l :=
              { toFun := fun j ↦ (⟨0, hk⟩, j)
                inj' := fun _ _ h ↦ (Prod.mk.inj h).2
                map_rel_iff' := fun {a b} ↦ by
                  change ((⟨0, hk⟩, a) : Fin k × Fin l).1 = (⟨0, hk⟩, b).1 ∧
                    a ≠ b ↔ a ≠ b
                  simp }
            simpa [chromaticNumber_top] using chromaticNumber_mono_of_hom emb.toHom
        rw [edgeCoveringNumber_isBipartite, hchr, ENat.toNat_natCast, Real.log_div_log] at hmono
        exact hmono
    · rw [edgeCoveringNumber_def]
      refine le_iInf₂ fun m hm ↦ Nat.cast_le.mpr ?_
      obtain ⟨H, hH_counip, hH_sup⟩ := (isEdgeCovering_iff _ _ _).mp hm
      by_cases hall : ∀ i : Fin k,
          ∃ j : Fin m, ¬ (H j).IsBipartite ∧ ∃ u v : Fin k × Fin l, (H j).Adj u v ∧ u.1 = i
      · choose f hf using hall
        have hf_inj : Function.Injective f := by
          intro i₁ i₂ heq
          obtain ⟨hnb, u₁, v₁, hadj₁, hu₁⟩ := hf i₁
          obtain ⟨_, u₂, v₂, hadj₂, hu₂⟩ := hf i₂
          rw [← heq] at hadj₂
          have hreach_H : (H (f i₁)).Reachable u₁ u₂ :=
            ((hH_counip (f i₁)).isBipartite_or_forall_adj_reachable.resolve_left hnb)
              hadj₁ hadj₂
          have hreach_G : (disjCliques k l).Reachable u₁ u₂ :=
            hreach_H.mono (hH_sup ▸ le_iSup H (f i₁))
          exact hu₁.symm.trans ((disjCliques_reachable_fst hreach_G).trans hu₂)
        have hkm : k ≤ m := by
          simpa using Fintype.card_le_of_injective f hf_inj
        exact (min_le_left _ _).trans hkm
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        let emb : (⊤ : SimpleGraph (Fin l)) ↪g disjCliques k l :=
          { toFun := fun x ↦ (i₀, x)
            inj' := fun _ _ h ↦ (Prod.mk.inj h).2
            map_rel_iff' := fun {a b} ↦ by
              change (i₀, a).1 = (i₀, b).1 ∧ a ≠ b ↔ a ≠ b
              simp }
        have hcov_top : (⊤ : SimpleGraph (Fin l)).IsEdgeCovering SimpleGraph.IsBipartite m := by
          refine (isEdgeCovering_iff _ _ _).mpr ⟨fun j ↦ (H j).comap emb, fun j ↦ ?_, ?_⟩
          · dsimp only
            by_cases hbip : (H j).IsBipartite
            · let hom : (H j).comap emb →g H j :=
                { toFun := emb
                  map_rel' := fun hadj ↦ hadj }
              exact hbip.of_hom hom
            · have hbot : (H j).comap emb = ⊥ := by
                ext x y
                simp only [comap_adj, bot_adj, iff_false]
                intro hadj
                exact hi₀ j hbip (i₀, x) (i₀, y) hadj rfl
              rw [hbot]
              exact IsBipartite.bot (Fin l)
          · ext x y
            simp only [iSup_adj, comap_adj]
            have hadj_iff : ∀ u v : Fin l, (⨆ j, H j).Adj (emb u) (emb v) ↔
                (⊤ : SimpleGraph (Fin l)).Adj u v := fun u v ↦ by
              rw [hH_sup, emb.map_adj_iff]
            simpa [iSup_adj] using hadj_iff x y
        have hle_top := hcov_top.edgeCoveringNumber_le
        rw [edgeCoveringNumber_isBipartite_top_eq_ceil (hk.trans_le hkl), Real.log_div_log,
          Nat.cast_le] at hle_top
        exact (min_le_right _ _).trans hle_top

/-- **Theorem (`thm:far3`, existential `Fin n` form)**: for all natural numbers `0 < k ≤ l`,
there exists a finite generalized split graph `A` on `Fin n` with co-unipolar edge-covering number
equal to `min k ⌈Real.logb 2 l⌉₊`. -/
theorem exists_isGeneralizedSplit_edgeCoveringNumber_isCoUnipolar {k l : ℕ}
    (hk : 0 < k) (hkl : k ≤ l) :
    ∃ (n : ℕ) (A : SimpleGraph (Fin n)),
      A.IsGeneralizedSplit ∧
        A.edgeCoveringNumber SimpleGraph.IsCoUnipolar =
          (min k (Nat.ceil (Real.logb 2 l)) : ℕ∞) := by
  obtain ⟨hgsp, hcov⟩ := disjCliques_isGeneralizedSplit_and_edgeCoveringNumber_isCoUnipolar hk hkl
  let e : Fin k × Fin l ≃ Fin (k * l) := finProdFinEquiv
  let A : SimpleGraph (Fin (k * l)) := (disjCliques k l).comap e.symm
  let iso : disjCliques k l ≃g A :=
    { toEquiv := e
      map_rel_iff' := by simp [A] }
  have hcov_eq : (disjCliques k l).edgeCoveringNumber SimpleGraph.IsCoUnipolar =
      A.edgeCoveringNumber SimpleGraph.IsCoUnipolar :=
    iso.edgeCoveringNumber_eq
      (fun K _ hK ↦
        Embedding.isCoUnipolar ⟨⟨iso.symm, iso.symm.injective⟩, fun {_ _} ↦ Iff.rfl⟩ hK)
      (fun K _ hK ↦
        Embedding.isCoUnipolar ⟨⟨iso, iso.injective⟩, fun {_ _} ↦ Iff.rfl⟩ hK)
  exact ⟨k * l, A, (iso.isGeneralizedSplit_iff).mp hgsp, hcov_eq.symm.trans hcov⟩

/-- For `k ≥ 1` and `l ≥ 2`, `disjCliques k l` has generalized-split covering number `1`. -/
theorem disjCliques_edgeCoveringNumber_isGeneralizedSplit_eq_one {k l : ℕ}
    (hk : 0 < k) (hl : 2 ≤ l) :
    (disjCliques k l).edgeCoveringNumber SimpleGraph.IsGeneralizedSplit = 1 := by
  have hne : disjCliques k l ≠ ⊥ := by
    intro hbot
    have hadj : (disjCliques k l).Adj (⟨0, hk⟩, ⟨0, by omega⟩) (⟨0, hk⟩, ⟨1, hl⟩) := by
      simp [Fin.ext_iff]
    rw [hbot] at hadj
    exact hadj
  exact edgeCoveringNumber_eq_one_of_ne_bot hne (isGeneralizedSplit_disjCliques k l)

/-- **Unrounded-formula counterexample (`thm:far3`)**: at `k = 3, l = 3`, `disjCliques 3 3` has
co-unipolar edge-covering number `2`, whereas `min 3 (Real.logb 2 3)` is non-integral and strictly
less than `2` (so no natural number—in particular no graph's covering number—can equal it). -/
theorem erratum_thm_far3_unrounded_counterexample :
    (disjCliques 3 3).edgeCoveringNumber SimpleGraph.IsCoUnipolar = 2 ∧
      (∀ m : ℕ, (m : ℝ) ≠ min (3 : ℝ) (Real.logb 2 3)) ∧
      (((disjCliques 3 3).edgeCoveringNumber SimpleGraph.IsCoUnipolar).toNat : ℝ) ≠
        min (3 : ℝ) (Real.logb 2 3) := by
  have hcov :=
    (disjCliques_isGeneralizedSplit_and_edgeCoveringNumber_isCoUnipolar
      (k := 3) (l := 3) (by decide) (by decide)).2
  have hceil : Nat.ceil (Real.logb 2 ((3 : ℕ) : ℝ)) = 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.natCeil_logb_natCast]
    decide
  rw [hceil] at hcov
  have hcov2 : (disjCliques 3 3).edgeCoveringNumber SimpleGraph.IsCoUnipolar = 2 := by
    calc
      (disjCliques 3 3).edgeCoveringNumber SimpleGraph.IsCoUnipolar = min (3 : ℕ∞) 2 := hcov
      _ = 2 := min_eq_right (by norm_num)
  have hmin : min (3 : ℝ) (Real.logb 2 3) = Real.logb 2 3 :=
    min_eq_right (logb_two_three_lt_two.le.trans (by norm_num))
  refine ⟨hcov2, fun m ↦ ?_, ?_⟩
  · rw [hmin]
    exact natCast_ne_logb_two_three m
  · rw [hcov2]
    simp only [ENat.toNat_ofNat, Nat.cast_ofNat]
    rw [hmin]
    exact logb_two_three_lt_two.ne'

/-! ### 3. Separation of `c_{coUNIP}` and `c_{BIP}` (`thm:far4`) -/

/-- **Theorem (`thm:far4`, sharp repaired form)**: for every `k ≥ 1`, the complete graph
`⊤ : SimpleGraph (Fin k)` is co-unipolar and has bipartite edge-covering number equal to
`⌈Real.logb 2 k⌉₊`. -/
theorem top_isCoUnipolar_and_edgeCoveringNumber_isBipartite {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (Fin k)).IsCoUnipolar ∧
      (⊤ : SimpleGraph (Fin k)).edgeCoveringNumber SimpleGraph.IsBipartite =
        (Nat.ceil (Real.logb 2 k) : ℕ∞) := by
  refine ⟨isCoUnipolar_top, ?_⟩
  rw [edgeCoveringNumber_isBipartite_top_eq_ceil hk, Real.log_div_log]

/-- **Theorem (`thm:far4`, existential `Fin n` form)**: for every `k ≥ 1`, there exists a finite
co-unipolar graph `B` on `Fin n` with bipartite edge-covering number equal to
`⌈Real.logb 2 k⌉₊`. -/
theorem exists_isCoUnipolar_edgeCoveringNumber_isBipartite {k : ℕ} (hk : 1 ≤ k) :
    ∃ (n : ℕ) (B : SimpleGraph (Fin n)),
      B.IsCoUnipolar ∧
        B.edgeCoveringNumber SimpleGraph.IsBipartite = (Nat.ceil (Real.logb 2 k) : ℕ∞) :=
  ⟨k, ⊤, top_isCoUnipolar_and_edgeCoveringNumber_isBipartite hk⟩

/-- **Unrounded-formula counterexample (`thm:far4`)**: at `k = 3`, `⊤ : SimpleGraph (Fin 3)` has
bipartite edge-covering number `2`, whereas `Real.logb 2 3` is non-integral and strictly between
`1` and `2` (so no natural number can equal it). -/
theorem erratum_thm_far4_unrounded_counterexample :
    (⊤ : SimpleGraph (Fin 3)).edgeCoveringNumber SimpleGraph.IsBipartite = 2 ∧
      (∀ m : ℕ, (m : ℝ) ≠ Real.logb 2 3) ∧
      (((⊤ : SimpleGraph (Fin 3)).edgeCoveringNumber SimpleGraph.IsBipartite).toNat : ℝ) ≠
        Real.logb 2 3 := by
  refine ⟨edgeCoveringNumber_isBipartite_top_fin3, natCast_ne_logb_two_three, ?_⟩
  rw [edgeCoveringNumber_isBipartite_top_fin3]
  simp only [ENat.toNat_ofNat, Nat.cast_ofNat]
  exact logb_two_three_lt_two.ne'

end Papers.arxiv_2412_08980
