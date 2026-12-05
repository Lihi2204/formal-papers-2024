module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Márton Marits, "Cover numbers by certain graph families", arXiv:2412.08980v1 (2024-12-12),
   https://arxiv.org/abs/2412.08980v1. Original paper copyright (c) 2024 Márton Marits, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.Comparability
import PaperLib.Combinatorics.SimpleGraph.Mycielski.Coloring
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Separation of `{χ = ω}` and Perfect Edge Covering Numbers (`arXiv:2412.08980v1`)

Formalization of Theorem `thm:far` (`ll. 152–154`, proof `ll. 201–205`) from Márton Marits,
*Cover numbers by certain graph families* (`arXiv:2412.08980v1`,
`main.tex`), separating `c_{χ = ω}` from `c_{PERF}`:

- `Papers.arxiv_2412_08980.exists_edgeCoveringNumber_chiEqOmega_eq_and_le_perfect`: for all
  `0 < k ≤ l`, constructs a finite simple graph `G` on `Fin n` (isomorphic to `K_{2 ^ l} ⊕g Z`
  with `Z` finite triangle-free and `χ(Z) = (2 ^ l) ^ k`) satisfying `cov_{χ = ω}(G) = k` and
  `l ≤ cov_PERF(G)`.
- `Papers.arxiv_2412_08980.erratum_thm_far_proof_counterexample`: compiled counterexample using
  finite Mycielskians `Z` (`ω = 2, χ = 8`) and `R` (`ω = 2, χ = 4`), refuting both the `k = 2`
  branch (`Z ⊕g K_8`, `(Z ⊕g K_8) ⊕g R` have `{χ = ω}`-cover number `1 ≠ 2`) and the `k = 3`
  "Otherwise" branch (`(Z ⊕g K_8) ⊕g Z` has `{χ = ω}`-cover number `1 ≠ 3` even though `Z` has
  `χ(Z) = ω(Z)^3` and `cov_{χ = ω}(Z) = 3`) in `main.tex`, line 204.

## Source correspondence

- `thm:far` (`ll. 152–154`, proof `ll. 201–205`):
  `Papers.arxiv_2412_08980.exists_edgeCoveringNumber_chiEqOmega_eq_and_le_perfect`,
  `Papers.arxiv_2412_08980.erratum_thm_far_proof_counterexample`.
-/

public section

namespace Papers.arxiv_2412_08980

open SimpleGraph Finset

/-! ### Private Helpers -/

private lemma cliqueNum_le_of_le {V : Type*} [Finite V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    H.cliqueNum ≤ G.cliqueNum := by
  obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
  exact hs.card_eq ▸ (hs.isClique.mono hHG).card_le_cliqueNum

private lemma cliqueNum_eq_two_of_cliqueFree_three_of_ne_bot {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 3) (hne : G ≠ ⊥) : G.cliqueNum = 2 := by
  classical
  apply le_antisymm
  · by_contra! hgt
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (hs.card_eq.symm ▸ hgt)
    exact hcf t ⟨hs.isClique.subset hts, ht⟩
  · obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.mp hne
    have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
      rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
      intro _
      exact huv
    simpa [Finset.card_pair huv.ne] using hcl.card_le_cliqueNum

private lemma chromaticNumber_eq_cliqueNum_of_colorable_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcol : G.Colorable 2) :
    G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  classical
  by_cases hV : IsEmpty V
  · simp [chromaticNumber_eq_zero_of_isEmpty, cliqueNum_of_isEmpty]
  · have hneV : Nonempty V := not_isEmpty_iff.mp hV
    by_cases hbot : G = ⊥
    · subst hbot
      simp [chromaticNumber_bot, cliqueNum_bot]
    · have hle : G.chromaticNumber ≤ (2 : ℕ) := chromaticNumber_le_iff_colorable.mpr hcol
      have hge : (2 : ℕ∞) ≤ G.chromaticNumber := two_le_chromaticNumber_iff_ne_bot.mpr hbot
      have hchr2 : G.chromaticNumber = 2 := le_antisymm hle hge
      obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.mp hbot
      have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
        rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
        intro _
        exact huv
      have hω_ge : 2 ≤ G.cliqueNum := by
        simpa [Finset.card_pair huv.ne] using hcl.card_le_cliqueNum
      have hω_le : G.cliqueNum ≤ 2 := by
        have hle_enat : (G.cliqueNum : ℕ∞) ≤ 2 := by
          calc
            (G.cliqueNum : ℕ∞) ≤ G.chromaticNumber := G.cliqueNum_le_chromaticNumber
            _ = 2 := hchr2
        exact_mod_cast hle_enat
      have hω2 : G.cliqueNum = 2 := le_antisymm hω_le hω_ge
      rw [hchr2, hω2]
      rfl

private lemma chromaticNumber_eq_cliqueNum_of_isPerfect {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsPerfect) :
    G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  rw [← chromaticNumber_congr (induceUnivIso G), ← cliqueNum_congr (induceUnivIso G)]
  exact hG (Set.toFinite Set.univ)

private lemma edgeCoveringNumber_chiEqOmega_sum_top_eq {nZ b k : ℕ}
    (hb : 2 ≤ b) (hk : 0 < k) {Z : SimpleGraph (Fin nZ)}
    (hZ_tf : Z.CliqueFree 3) (hZ_chr : Z.chromaticNumber = ((b ^ k : ℕ) : ℕ∞)) :
    ((⊤ : SimpleGraph (Fin b)) ⊕g Z).edgeCoveringNumber
        (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = k := by
  classical
  let K : SimpleGraph (Fin b) := ⊤
  let G : SimpleGraph (Fin b ⊕ Fin nZ) := K ⊕g Z
  have hm2 : 2 ≤ b ^ k := by
    calc
      2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk
  have hZ_ne : Z ≠ ⊥ := by
    rw [← two_le_chromaticNumber_iff_ne_bot, hZ_chr]
    exact_mod_cast hm2
  have hZ_ω : Z.cliqueNum = 2 := cliqueNum_eq_two_of_cliqueFree_three_of_ne_bot hZ_tf hZ_ne
  have hG_ω : G.cliqueNum = b := by
    change (K ⊕g Z).cliqueNum = b
    rw [cliqueNum_sum, cliqueNum_top, Nat.card_fin, hZ_ω]
    exact max_eq_left hb
  have hG_chr : G.chromaticNumber = ((b ^ k : ℕ) : ℕ∞) := by
    change (K ⊕g Z).chromaticNumber = ((b ^ k : ℕ) : ℕ∞)
    rw [chromaticNumber_sum, chromaticNumber_top, Fintype.card_fin, hZ_chr]
    have hle : b ≤ b ^ k := by
      calc
        b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk
    exact max_eq_right (Nat.cast_le.mpr hle)
  apply le_antisymm
  · have hZ_col : Z.Colorable (b ^ k) := chromaticNumber_le_iff_colorable.mp hZ_chr.le
    obtain ⟨cZ₀⟩ := hZ_col
    let e : Fin (b ^ k) ≃ (Fin k → Fin b) := Fintype.equivFinOfCardEq (by simp) |>.symm
    let cZ : Z.Coloring (Fin k → Fin b) := Z.recolorOfEquiv e cZ₀
    let col : (Fin b ⊕ Fin nZ) → (Fin k → Fin b) :=
      Sum.elim (fun j _ ↦ j) cZ
    have hcol_valid : ∀ {x y : Fin b ⊕ Fin nZ}, G.Adj x y → col x ≠ col y := by
      rintro (j₁ | v₁) (j₂ | v₂) hadj
      · have hj : j₁ ≠ j₂ := (sum_adj_inl.mp hadj).ne
        intro hfun
        exact hj (congrFun hfun ⟨0, hk⟩)
      · exact (not_adj_sum_inl_inr j₁ v₂ hadj).elim
      · exact (not_adj_sum_inl_inr j₂ v₁ hadj.symm).elim
      · exact cZ.valid (sum_adj_inr.mp hadj)
    let H : Fin k → SimpleGraph (Fin b ⊕ Fin nZ) := fun i ↦
      { Adj := fun x y ↦ G.Adj x y ∧ col x i ≠ col y i
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
    have hcov : G.IsEdgeCovering (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) k := by
      refine (isEdgeCovering_iff _ _ _).mpr ⟨H, fun i ↦ ?_, ?_⟩
      · have hHi_col : (H i).Colorable b :=
          ⟨Coloring.mk (fun x ↦ col x i) (fun hadj ↦ hadj.2)⟩
        have hHi_chr_le : (H i).chromaticNumber ≤ (b : ℕ∞) :=
          chromaticNumber_le_iff_colorable.mpr hHi_col
        let S : Finset (Fin b ⊕ Fin nZ) := Finset.univ.image Sum.inl
        have hS_cl : (H i).IsClique (S : Set (Fin b ⊕ Fin nZ)) := by
          intro x hx y hy hxy
          simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ,
            Set.mem_range] at hx hy
          obtain ⟨j₁, rfl⟩ := hx
          obtain ⟨j₂, rfl⟩ := hy
          have hne : j₁ ≠ j₂ := fun h ↦ hxy (congrArg Sum.inl h)
          refine ⟨sum_adj_inl.mpr hne, ?_⟩
          simpa [col] using hne
        have hS_card : S.card = b := by
          rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
            Fintype.card_fin]
        have hHi_ω_ge : b ≤ (H i).cliqueNum := by
          calc
            b = S.card := hS_card.symm
            _ ≤ (H i).cliqueNum := hS_cl.card_le_cliqueNum
        have hHi_ω_le : (H i).cliqueNum ≤ b := by
          have hle : ((H i).cliqueNum : ℕ∞) ≤ (b : ℕ∞) :=
            (H i).cliqueNum_le_chromaticNumber.trans hHi_chr_le
          exact Nat.cast_le.mp hle
        have hHi_ω : (H i).cliqueNum = b := le_antisymm hHi_ω_le hHi_ω_ge
        have hHi_chr_ge : (b : ℕ∞) ≤ (H i).chromaticNumber := by
          calc
            (b : ℕ∞) = ((H i).cliqueNum : ℕ∞) := by rw [hHi_ω]
            _ ≤ (H i).chromaticNumber := (H i).cliqueNum_le_chromaticNumber
        exact (le_antisymm hHi_chr_le hHi_chr_ge).trans (by rw [hHi_ω])
      · ext x y
        simp only [iSup_adj, H]
        refine ⟨fun ⟨_, hadj, _⟩ ↦ hadj, fun hadj ↦ ?_⟩
        obtain ⟨i, hi⟩ := Function.ne_iff.mp (hcol_valid hadj)
        exact ⟨i, hadj, hi⟩
    exact hcov.edgeCoveringNumber_le
  · rw [edgeCoveringNumber_def]
    refine le_iInf₂ fun c hc ↦ Nat.cast_le.mpr ?_
    obtain ⟨H, hH_eq, hH_sup⟩ := (isEdgeCovering_iff _ _ _).mp hc
    have hH_le : ∀ i : Fin c, H i ≤ G := fun i ↦ (le_iSup H i).trans hH_sup.le
    have hH_col : ∀ i : Fin c, (H i).Colorable b := fun i ↦ by
      rw [← chromaticNumber_le_iff_colorable, hH_eq i, Nat.cast_le]
      calc
        (H i).cliqueNum ≤ G.cliqueNum := cliqueNum_le_of_le (hH_le i)
        _ = b := hG_ω
    have hG_col : G.Colorable (b ^ c) :=
      (isEdgeCovering_colorable_iff_colorable_pow G b c).mp
        ((isEdgeCovering_iff _ _ _).mpr ⟨H, hH_col, hH_sup⟩)
    have hpow : b ^ k ≤ b ^ c := by
      have hle := chromaticNumber_le_iff_colorable.mpr hG_col
      rw [hG_chr, Nat.cast_le] at hle
      exact hle
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < b)).mp hpow

private lemma edgeCoveringNumber_chiEqOmega_cliqueFree_three_eq {n m : ℕ} {Z : SimpleGraph (Fin n)}
    (hZ_ω : Z.cliqueNum = 2) (hZ_chr : Z.chromaticNumber = ((2 ^ m : ℕ) : ℕ∞)) :
    Z.edgeCoveringNumber (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = m := by
  apply le_antisymm
  · have hZ_col : Z.Colorable (2 ^ m) := chromaticNumber_le_iff_colorable.mp hZ_chr.le
    obtain ⟨H, hH_col, hH_sup⟩ :=
      (isEdgeCovering_iff _ _ _).mp
        ((isEdgeCovering_colorable_iff_colorable_pow Z 2 m).mpr hZ_col)
    have hcov : Z.IsEdgeCovering (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) m :=
      (isEdgeCovering_iff _ _ _).mpr
        ⟨H, fun i ↦ chromaticNumber_eq_cliqueNum_of_colorable_two (hH_col i), hH_sup⟩
    exact hcov.edgeCoveringNumber_le
  · rw [edgeCoveringNumber_def]
    refine le_iInf₂ fun c hc ↦ Nat.cast_le.mpr ?_
    obtain ⟨H, hH_eq, hH_sup⟩ := (isEdgeCovering_iff _ _ _).mp hc
    have hH_col : ∀ i : Fin c, (H i).Colorable 2 := fun i ↦ by
      rw [← chromaticNumber_le_iff_colorable, hH_eq i, Nat.cast_le, ← hZ_ω]
      exact cliqueNum_le_of_le (hH_sup ▸ le_iSup H i)
    have hZ_col : Z.Colorable (2 ^ c) :=
      (isEdgeCovering_colorable_iff_colorable_pow Z 2 c).mp
        ((isEdgeCovering_iff _ _ _).mpr ⟨H, hH_col, hH_sup⟩)
    have hpow : 2 ^ m ≤ 2 ^ c := by
      have hle := chromaticNumber_le_iff_colorable.mpr hZ_col
      rw [hZ_chr] at hle
      exact Nat.cast_le.mp hle
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

private lemma edgeCoveringNumber_chiEqOmega_iso_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (iso : G ≃g H) :
    G.edgeCoveringNumber (fun K ↦ K.chromaticNumber = (K.cliqueNum : ℕ∞)) =
      H.edgeCoveringNumber (fun K ↦ K.chromaticNumber = (K.cliqueNum : ℕ∞)) := by
  refine iso.edgeCoveringNumber_eq ?_ ?_
  · intro K _ hK
    let isoK : K.comap iso.symm ≃g K :=
      { toEquiv := iso.symm.toEquiv
        map_rel_iff' := Iff.rfl }
    rw [chromaticNumber_congr isoK, cliqueNum_congr isoK]
    exact hK
  · intro K _ hK
    let isoK : K.comap iso ≃g K :=
      { toEquiv := iso.toEquiv
        map_rel_iff' := Iff.rfl }
    rw [chromaticNumber_congr isoK, cliqueNum_congr isoK]
    exact hK

private lemma edgeCoveringNumber_isPerfect_iso_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (iso : G ≃g H) :
    G.edgeCoveringNumber SimpleGraph.IsPerfect = H.edgeCoveringNumber SimpleGraph.IsPerfect := by
  refine iso.edgeCoveringNumber_eq ?_ ?_
  · intro K _ hK
    let emb : K.comap iso.symm ↪g K :=
      { toEmbedding := iso.symm.toEmbedding.toEmbedding
        map_rel_iff' := Iff.rfl }
    exact emb.isPerfect hK
  · intro K _ hK
    let emb : K.comap iso ↪g K :=
      { toEmbedding := iso.toEmbedding.toEmbedding
        map_rel_iff' := Iff.rfl }
    exact emb.isPerfect hK

/-! ### Separation of `c_{χ = ω}` and `c_{PERF}` (`thm:far`) -/

/-- **Theorem (`thm:far`)**: for all natural numbers `0 < k ≤ l`, there exists a finite simple
graph `G` on `Fin n` with `{χ = ω}`-edge-covering number equal to `k` and perfect edge-covering
number at least `l`. -/
theorem exists_edgeCoveringNumber_chiEqOmega_eq_and_le_perfect {k l : ℕ}
    (hk : 0 < k) (hkl : k ≤ l) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.edgeCoveringNumber (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = k ∧
        (l : ℕ∞) ≤ G.edgeCoveringNumber SimpleGraph.IsPerfect := by
  let b : ℕ := 2 ^ l
  have hb : 2 ≤ b := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) (hk.trans_le hkl)
  let m : ℕ := b ^ k
  have hm1 : 1 ≤ m := Nat.one_le_pow k b (by omega)
  obtain ⟨nZ, Z, _, hZ_tf, hZ_chr⟩ :=
    PaperLib.SimpleGraph.exists_connected_cliqueFree_three_chromaticNumber_eq (k := m) hm1
  have hm2 : 2 ≤ m := by
    calc
      2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk
  have hZ_ne : Z ≠ ⊥ := by
    rw [← two_le_chromaticNumber_iff_ne_bot, hZ_chr]
    exact_mod_cast hm2
  have hZ_ω : Z.cliqueNum = 2 := cliqueNum_eq_two_of_cliqueFree_three_of_ne_bot hZ_tf hZ_ne
  let G₀ : SimpleGraph (Fin b ⊕ Fin nZ) := (⊤ : SimpleGraph (Fin b)) ⊕g Z
  have hG₀_cov :
      G₀.edgeCoveringNumber (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = k :=
    edgeCoveringNumber_chiEqOmega_sum_top_eq hb hk hZ_tf hZ_chr
  have hZ_perf_le : (l : ℕ∞) ≤ Z.edgeCoveringNumber SimpleGraph.IsPerfect := by
    rw [edgeCoveringNumber_def]
    refine le_iInf₂ fun c hc ↦ Nat.cast_le.mpr ?_
    obtain ⟨H, hH_perf, hH_sup⟩ := (isEdgeCovering_iff _ _ _).mp hc
    have hH_col : ∀ i : Fin c, (H i).Colorable 2 := fun i ↦ by
      rw [← chromaticNumber_le_iff_colorable, chromaticNumber_eq_cliqueNum_of_isPerfect (hH_perf i),
        Nat.cast_le, ← hZ_ω]
      exact cliqueNum_le_of_le (hH_sup ▸ le_iSup H i)
    have hZ_col : Z.Colorable (2 ^ c) :=
      (isEdgeCovering_colorable_iff_colorable_pow Z 2 c).mp
        ((isEdgeCovering_iff _ _ _).mpr ⟨H, hH_col, hH_sup⟩)
    have hpow : 2 ^ (l * k) ≤ 2 ^ c := by
      have hle := chromaticNumber_le_iff_colorable.mpr hZ_col
      rw [hZ_chr] at hle
      have hnat : m ≤ 2 ^ c := Nat.cast_le.mp hle
      simpa [m, b, pow_mul] using hnat
    have hlk : l * k ≤ c := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
    calc
      l = l * 1 := (mul_one l).symm
      _ ≤ l * k := Nat.mul_le_mul_left l hk
      _ ≤ c := hlk
  have hZG₀_perf : Z.edgeCoveringNumber SimpleGraph.IsPerfect ≤
      G₀.edgeCoveringNumber SimpleGraph.IsPerfect := by
    refine edgeCoveringNumber_le_of_embedding (Embedding.sumInr : Z ↪g G₀) fun H _ hH ↦ ?_
    let emb : H.comap Sum.inr ↪g H :=
      { toEmbedding := Function.Embedding.inr
        map_rel_iff' := Iff.rfl }
    exact emb.isPerfect hH
  have hG₀_perf : (l : ℕ∞) ≤ G₀.edgeCoveringNumber SimpleGraph.IsPerfect :=
    hZ_perf_le.trans hZG₀_perf
  let e : Fin b ⊕ Fin nZ ≃ Fin (b + nZ) := finSumFinEquiv
  let G : SimpleGraph (Fin (b + nZ)) := G₀.comap e.symm
  let iso : G₀ ≃g G :=
    { toEquiv := e
      map_rel_iff' := by simp [G] }
  refine ⟨b + nZ, G, ?_, ?_⟩
  · rw [← edgeCoveringNumber_chiEqOmega_iso_eq iso]
    exact hG₀_cov
  · rw [← edgeCoveringNumber_isPerfect_iso_eq iso]
    exact hG₀_perf

/-- **Proof-erratum witness (`thm:far`, proof line 204)**: at `l = 3`, taking triangle-free
Mycielskian graphs `Z` (`χ(Z) = 8`, `ω(Z) = 2`) and `R` (`χ(R) = 4`, `ω(R) = 2`), `Z ⊕g K_8` and
`(Z ⊕g K_8) ⊕g R` have `{χ = ω}`-cover number `1 ≠ 2` (refuting the `k = 2` branch even after
adding `R` with `cov_{χ = ω}(R) = 2`), and `(Z ⊕g K_8) ⊕g Z` has `{χ = ω}`-cover number `1 ≠ 3`
even though `Z` satisfies `χ(Z) = ω(Z)^3` and `cov_{χ = ω}(Z) = 3` (refuting the `k = 3`
"Otherwise" branch). -/
theorem erratum_thm_far_proof_counterexample :
    ∃ (nZ nR : ℕ) (Z : SimpleGraph (Fin nZ)) (R : SimpleGraph (Fin nR)),
      Z.CliqueFree 3 ∧ Z.cliqueNum = 2 ∧ Z.chromaticNumber = 8 ∧
      R.CliqueFree 3 ∧ R.cliqueNum = 2 ∧ R.chromaticNumber = 4 ∧
      (Z ⊕g (⊤ : SimpleGraph (Fin 8))).edgeCoveringNumber
        (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = 1 ∧
      R.edgeCoveringNumber (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = 2 ∧
      ((Z ⊕g (⊤ : SimpleGraph (Fin 8))) ⊕g R).edgeCoveringNumber
        (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = 1 ∧
      Z.edgeCoveringNumber (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = 3 ∧
      ((Z ⊕g (⊤ : SimpleGraph (Fin 8))) ⊕g Z).edgeCoveringNumber
        (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = 1 := by
  obtain ⟨nZ, Z, _, hZ_tf, hZ_chr⟩ :=
    PaperLib.SimpleGraph.exists_connected_cliqueFree_three_chromaticNumber_eq (k := 8) (by decide)
  obtain ⟨nR, R, _, hR_tf, hR_chr⟩ :=
    PaperLib.SimpleGraph.exists_connected_cliqueFree_three_chromaticNumber_eq (k := 4) (by decide)
  have hZ_ne : Z ≠ ⊥ := by
    rw [← two_le_chromaticNumber_iff_ne_bot, hZ_chr]
    decide
  have hR_ne : R ≠ ⊥ := by
    rw [← two_le_chromaticNumber_iff_ne_bot, hR_chr]
    decide
  have hZ_ω : Z.cliqueNum = 2 := cliqueNum_eq_two_of_cliqueFree_three_of_ne_bot hZ_tf hZ_ne
  have hR_ω : R.cliqueNum = 2 := cliqueNum_eq_two_of_cliqueFree_three_of_ne_bot hR_tf hR_ne
  have hZK_ne : Z ⊕g (⊤ : SimpleGraph (Fin 8)) ≠ ⊥ := by
    intro hbot
    have hadj : (Z ⊕g (⊤ : SimpleGraph (Fin 8))).Adj (Sum.inr 0) (Sum.inr 1) := by simp
    rw [hbot] at hadj
    exact hadj
  have hZK_chr : (Z ⊕g (⊤ : SimpleGraph (Fin 8))).chromaticNumber = 8 := by
    rw [chromaticNumber_sum, hZ_chr, chromaticNumber_top, Fintype.card_fin]
    norm_num
  have hZK_ω : (Z ⊕g (⊤ : SimpleGraph (Fin 8))).cliqueNum = 8 := by
    rw [cliqueNum_sum, hZ_ω, cliqueNum_top, Nat.card_fin]
    norm_num
  have hZK_cov :
      (Z ⊕g (⊤ : SimpleGraph (Fin 8))).edgeCoveringNumber
        (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = 1 :=
    edgeCoveringNumber_eq_one_of_ne_bot hZK_ne (by rw [hZK_chr, hZK_ω]; rfl)
  have hR_cov :
      R.edgeCoveringNumber (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = 2 :=
    edgeCoveringNumber_chiEqOmega_cliqueFree_three_eq hR_ω
      (by simpa [show 2 ^ 2 = 4 by decide] using hR_chr)
  have hZ_cov :
      Z.edgeCoveringNumber (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = 3 :=
    edgeCoveringNumber_chiEqOmega_cliqueFree_three_eq hZ_ω
      (by simpa [show 2 ^ 3 = 8 by decide] using hZ_chr)
  have hZKR_ne : (Z ⊕g (⊤ : SimpleGraph (Fin 8))) ⊕g R ≠ ⊥ := by
    intro hbot
    have hadj : ((Z ⊕g (⊤ : SimpleGraph (Fin 8))) ⊕g R).Adj
        (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 1)) := by simp
    rw [hbot] at hadj
    exact hadj
  have hZKR_chr : ((Z ⊕g (⊤ : SimpleGraph (Fin 8))) ⊕g R).chromaticNumber = 8 := by
    rw [chromaticNumber_sum, hZK_chr, hR_chr]
    norm_num
  have hZKR_ω : ((Z ⊕g (⊤ : SimpleGraph (Fin 8))) ⊕g R).cliqueNum = 8 := by
    rw [cliqueNum_sum, hZK_ω, hR_ω]
    norm_num
  have hZKR_cov :
      ((Z ⊕g (⊤ : SimpleGraph (Fin 8))) ⊕g R).edgeCoveringNumber
        (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = 1 :=
    edgeCoveringNumber_eq_one_of_ne_bot hZKR_ne (by rw [hZKR_chr, hZKR_ω]; rfl)
  have hZKZ_ne : (Z ⊕g (⊤ : SimpleGraph (Fin 8))) ⊕g Z ≠ ⊥ := by
    intro hbot
    have hadj : ((Z ⊕g (⊤ : SimpleGraph (Fin 8))) ⊕g Z).Adj
        (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 1)) := by simp
    rw [hbot] at hadj
    exact hadj
  have hZKZ_chr : ((Z ⊕g (⊤ : SimpleGraph (Fin 8))) ⊕g Z).chromaticNumber = 8 := by
    rw [chromaticNumber_sum, hZK_chr, hZ_chr]
    norm_num
  have hZKZ_ω : ((Z ⊕g (⊤ : SimpleGraph (Fin 8))) ⊕g Z).cliqueNum = 8 := by
    rw [cliqueNum_sum, hZK_ω, hZ_ω]
    norm_num
  have hZKZ_cov :
      ((Z ⊕g (⊤ : SimpleGraph (Fin 8))) ⊕g Z).edgeCoveringNumber
        (fun H ↦ H.chromaticNumber = (H.cliqueNum : ℕ∞)) = 1 :=
    edgeCoveringNumber_eq_one_of_ne_bot hZKZ_ne (by rw [hZKZ_chr, hZKZ_ω]; rfl)
  exact ⟨nZ, nR, Z, R, hZ_tf, hZ_ω, hZ_chr, hR_tf, hR_ω, hR_chr, hZK_cov, hR_cov, hZKR_cov,
    hZ_cov, hZKZ_cov⟩

end Papers.arxiv_2412_08980
