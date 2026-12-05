module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Hong Liu, Zixiang Xu, Qiang
   Zhou, "Piercing Independent Sets in Graphs without Large Induced Matching", arXiv:2403.19737,
   https://arxiv.org/abs/2403.19737, DOI: https://doi.org/10.37236/13469. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Papers.arxiv_2403_19737.Defs

import PaperLib.Combinatorics.GraphImmersion.Clique
import PaperLib.Combinatorics.HereditaryGraph.WagonMatching
import PaperLib.Combinatorics.SetFamily.EpsilonNet
import Mathlib.Tactic.Positivity

/-!
# Fractional Transversal and VC-Dimension Bounds for Maximum Independent Sets

This module formalizes the fractional transversal bounds, Vapnik–Chervonenkis dimension bound, and
intermediate Haussler–Welzl piercing bound for the family `maxIndepFinsets G` of maximum
independent sets in graphs without an induced matching of size `t`:

1. **Fractional transversal chain**: establishes
   `1 ≤ (maxIndepFinsets G).fracTransversalNum ≤ |V| / α(G) ≤ χ(G) ≤ ω(G) ^ (2 * t - 2)` for
   nonempty finite simple graphs `G` without an induced matching of size `t ≥ 1`, combining
   uniform vertex weighting with Wagon's polynomial $\chi$-boundedness theorem.
2. **VC-dimension bound via off-diagonal Ramsey numbers**: proves that every set `S` shattered by
   `maxIndepFinsets G` is an independent set of `G` admitting an injective private-neighbor
   matching partner map `u : S → V` disjoint from `S` with no cross-edges from `S`, and deduces
   `(maxIndepFinsets G).vcDim < cliqueRamsey (G.cliqueNum + 1) t` and
   `(maxIndepFinsets G).vcDim ≤ (G.cliqueNum + t - 1).choose (t - 1)`.
3. **Intermediate Haussler–Welzl piercing bound**: combines the fractional transversal and
   VC-dimension bounds with
   `Finset.transversalNatNum_le_two_mul_vcDim_mul_fracTransversalNum_log` to bound
   `maxIndepPiercingNum G` on any finite graph `G` with `1 ≤ G.cliqueNum` and no induced
   matching of size `t ≥ 1`.

## Main declarations

- `Papers.arxiv_2403_19737.one_le_fracTransversalNum_maxIndepFinsets`,
  `Papers.arxiv_2403_19737.fracTransversalNum_maxIndepFinsets_le_card_div_indepNum`,
  `Papers.arxiv_2403_19737.fracTransversalNum_maxIndepFinsets_le_toNat_chromaticNumber`,
  `Papers.arxiv_2403_19737.fracTransversalNum_maxIndepFinsets_le_pow`.
- `Papers.arxiv_2403_19737.isIndepSet_of_shatters_maxIndepFinsets`,
  `Papers.arxiv_2403_19737.exists_private_neighbor_map_of_shatters_maxIndepFinsets`,
  `Papers.arxiv_2403_19737.vcDim_maxIndepFinsets_lt_cliqueRamsey`,
  `Papers.arxiv_2403_19737.vcDim_maxIndepFinsets_le_choose`.
- `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_two_mul_choose_mul_pow_log`.

## Source correspondence

Corresponds to `main.tex` (Section 2, "The proof", lines 142–156):
- Fractional transversal chain
  $\tau^*(\mathcal{F}) \le n / \alpha(G) \le \chi(G) \le \omega(G)^{2t - 2}$ (lines 150–151):
  `Papers.arxiv_2403_19737.one_le_fracTransversalNum_maxIndepFinsets`,
  `Papers.arxiv_2403_19737.fracTransversalNum_maxIndepFinsets_le_card_div_indepNum`,
  `Papers.arxiv_2403_19737.fracTransversalNum_maxIndepFinsets_le_toNat_chromaticNumber`,
  `Papers.arxiv_2403_19737.fracTransversalNum_maxIndepFinsets_le_pow`.
- Shattered-set independence, private-neighbor matching extraction, and off-diagonal Ramsey
  VC-dimension bound $d < R(\omega(G) + 1, t) \le \binom{\omega(G) + t - 1}{t - 1}$ (line 154):
  `Papers.arxiv_2403_19737.isIndepSet_of_shatters_maxIndepFinsets`,
  `Papers.arxiv_2403_19737.exists_private_neighbor_map_of_shatters_maxIndepFinsets`,
  `Papers.arxiv_2403_19737.vcDim_maxIndepFinsets_lt_cliqueRamsey`,
  `Papers.arxiv_2403_19737.vcDim_maxIndepFinsets_le_choose`.
- Intermediate Haussler–Welzl transversal bound
  $h(G) \le 2 \binom{\omega(G) + t - 1}{t - 1} \omega(G)^{2t - 2} \log(11 \omega(G)^{2t - 2})$
  (line 155):
  `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_two_mul_choose_mul_pow_log`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_19737

open SimpleGraph

/-! ### 1. Fractional Transversal Bounds -/

section FracTransversalBounds

variable {V : Type*} [Fintype V] [Nonempty V]

/-- On a nonempty finite vertex type, the family `maxIndepFinsets G` of maximum independent sets
has fractional transversal number at least `1`. -/
theorem one_le_fracTransversalNum_maxIndepFinsets (G : SimpleGraph V) :
    1 ≤ (maxIndepFinsets G).fracTransversalNum := by
  exact Finset.one_le_fracTransversalNum (maxIndepFinsets_nonempty G)
    fun _I hI ↦ nonempty_of_mem_maxIndepFinsets hI

/-- On a nonempty finite vertex type, assigning uniform weight `1 / G.indepNum` to every vertex
bounds `(maxIndepFinsets G).fracTransversalNum` above by `Fintype.card V / G.indepNum`. -/
theorem fracTransversalNum_maxIndepFinsets_le_card_div_indepNum (G : SimpleGraph V) :
    (maxIndepFinsets G).fracTransversalNum ≤ (Fintype.card V : ℝ) / (G.indepNum : ℝ) := by
  obtain ⟨I, hI⟩ := maxIndepFinsets_nonempty G
  have hpos : 1 ≤ G.indepNum :=
    card_eq_indepNum_of_mem_maxIndepFinsets hI ▸ (nonempty_of_mem_maxIndepFinsets hI).card_pos
  exact Finset.fracTransversalNum_le_card_div_of_forall_le_card hpos fun _F hF ↦
    (card_eq_indepNum_of_mem_maxIndepFinsets hF).ge

/-- On a nonempty finite vertex type, `(maxIndepFinsets G).fracTransversalNum` is at most the
natural chromatic number `(G.chromaticNumber.toNat : ℝ)`. -/
theorem fracTransversalNum_maxIndepFinsets_le_toNat_chromaticNumber (G : SimpleGraph V) :
    (maxIndepFinsets G).fracTransversalNum ≤ (G.chromaticNumber.toNat : ℝ) := by
  obtain ⟨I, hI⟩ := maxIndepFinsets_nonempty G
  have hα : (0 : ℝ) < (G.indepNum : ℝ) := by
    exact_mod_cast (card_eq_indepNum_of_mem_maxIndepFinsets hI ▸
      (nonempty_of_mem_maxIndepFinsets hI).card_pos : 0 < G.indepNum)
  refine (fracTransversalNum_maxIndepFinsets_le_card_div_indepNum G).trans ?_
  rw [div_le_iff₀ hα, mul_comm]
  exact_mod_cast G.card_le_indepNum_mul_toNat_chromaticNumber

/-- **Wagon fractional transversal bound.** On a nonempty finite vertex type, if `1 ≤ t` and `G`
has no induced matching of `ncard` equal to `t`, then
`(maxIndepFinsets G).fracTransversalNum ≤ (G.cliqueNum : ℝ) ^ (2 * t - 2)`. -/
theorem fracTransversalNum_maxIndepFinsets_le_pow {G : SimpleGraph V}
    {t : ℕ} (ht : 1 ≤ t) (hM : ¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M) :
    (maxIndepFinsets G).fracTransversalNum ≤ (G.cliqueNum : ℝ) ^ (2 * t - 2) := by
  have hchi : G.chromaticNumber.toNat ≤ G.cliqueNum ^ (2 * t - 2) :=
    ENat.toNat_le_of_le_natCast (chromaticNumber_le_pow_of_not_exists_isInducedMatching_of_nonempty
      ht hM)
  refine (fracTransversalNum_maxIndepFinsets_le_toNat_chromaticNumber G).trans ?_
  exact_mod_cast hchi

end FracTransversalBounds

/-! ### 2. VC-Dimension Bounds via Off-Diagonal Clique Ramsey Numbers -/

section InducedMatchingFromPrivateNeighbors

/-- Given an independent set `S`, a private-neighbor map `u : S → V`, and a `t`-subset of `S` whose
`u`-images are pairwise non-adjacent, the matching edges `{s(v, u v)}` form an induced matching of
`G` of `ncard` equal to `t`. -/
private lemma exists_isInducedMatching_of_private_neighbors {V : Type*} {G : SimpleGraph V}
    {S : Finset V} (hS_indep : G.IsIndepSet (S : Set V)) {u : S → V}
    (hu_adj : ∀ v : S, G.Adj v.1 (u v))
    (hu_nadj : ∀ (v : S) (w : V), w ∈ S → w ≠ v.1 → ¬ G.Adj w (u v))
    (hu_notMem : ∀ v : S, u v ∉ S) (hu_inj : Function.Injective u)
    {t : ℕ} (g : Fin t ↪ S) (hg_nadj : ∀ i j : Fin t, i ≠ j → ¬ G.Adj (u (g i)) (u (g j))) :
    ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M := by
  classical
  have ha_inj : Function.Injective (fun i : Fin t ↦ (g i).1) :=
    Subtype.val_injective.comp g.injective
  have hb_inj : Function.Injective (fun i : Fin t ↦ u (g i)) :=
    hu_inj.comp g.injective
  have hab_ne : ∀ i j : Fin t, (g i).1 ≠ u (g j) := fun i j heq ↦
    hu_notMem (g j) (heq ▸ (g i).2)
  let edgeOf : Fin t → Sym2 V := fun i ↦ s((g i).1, u (g i))
  have hedgeOf_inj : Function.Injective edgeOf := fun i j heq ↦ by
    have hmem : (g i).1 ∈ s((g j).1, u (g j)) := by
      change (g i).1 ∈ edgeOf j
      rw [← heq]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with h | h
    · exact ha_inj h
    · exact absurd h (hab_ne i j)
  let Mfin : Finset (Sym2 V) := Finset.univ.image edgeOf
  refine ⟨(Mfin : Set (Sym2 V)), ?_, ?_⟩
  · rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hedgeOf_inj, Finset.card_fin]
  · rw [isInducedMatching_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      exact hu_adj (g i)
    · intro e₁ he₁ e₂ he₂ hne x hx y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
      have hij : i ≠ j := fun h ↦ hne (congrArg edgeOf h)
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact ⟨ha_inj.ne hij, hS_indep (g i).2 (g j).2 (ha_inj.ne hij)⟩
      · exact ⟨hab_ne i j, hu_nadj (g j) (g i).1 (g i).2 (ha_inj.ne hij)⟩
      · exact ⟨(hab_ne j i).symm,
          fun h ↦ hu_nadj (g i) (g j).1 (g j).2 (ha_inj.ne hij.symm) h.symm⟩
      · exact ⟨hb_inj.ne hij, hg_nadj i j hij⟩

end InducedMatchingFromPrivateNeighbors

section VCDimBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite vertex subset `S` shattered by `maxIndepFinsets G` is an independent set of
`G`. -/
theorem isIndepSet_of_shatters_maxIndepFinsets {G : SimpleGraph V}
    {S : Finset V} (hS : (maxIndepFinsets G).Shatters S) : G.IsIndepSet (S : Set V) := by
  obtain ⟨I, hI_mem, hSI⟩ := hS Finset.Subset.rfl
  have hI_indep : G.IsIndepSet (I : Set V) := (mem_maxIndepFinsets_iff.mp hI_mem).isIndepSet
  have hsub : S ⊆ I := fun x hx ↦ (Finset.mem_inter.mp (hSI.symm ▸ hx)).2
  exact hI_indep.mono (Finset.coe_subset.mpr hsub)

/-- For every finite vertex subset `S` shattered by `maxIndepFinsets G`, shattering `S.erase v`
for each `v ∈ S` yields an injective private-neighbor map `u : S → V` disjoint from `S` such that
`G.Adj v (u v)` and `¬ G.Adj w (u v)` for every `w ∈ S` distinct from `v`. -/
theorem exists_private_neighbor_map_of_shatters_maxIndepFinsets {G : SimpleGraph V}
    {S : Finset V} (hS : (maxIndepFinsets G).Shatters S) :
    ∃ u : S → V, (∀ v : S, G.Adj v.1 (u v)) ∧
      (∀ (v : S) (w : V), w ∈ S → w ≠ v.1 → ¬ G.Adj w (u v)) ∧
      (∀ v : S, u v ∉ S) ∧
      Function.Injective u := by
  have hS_indep : G.IsIndepSet (S : Set V) := isIndepSet_of_shatters_maxIndepFinsets hS
  have hex : ∀ v : S, ∃ u : V, G.Adj v.1 u ∧ ∀ w ∈ S, w ≠ v.1 → ¬ G.Adj w u := fun v ↦ by
    obtain ⟨I, hI_mem, hSI⟩ := hS (Finset.erase_subset v.1 S)
    have hI_max : G.IsMaximumIndepSet I := mem_maxIndepFinsets_iff.mp hI_mem
    have hv_notMem : v.1 ∉ I := fun hvI ↦
      Finset.notMem_erase v.1 S (hSI ▸ Finset.mem_inter.mpr ⟨v.2, hvI⟩)
    have hex_adj : ∃ u ∈ I, G.Adj v.1 u := by
      by_contra hno
      push Not at hno
      have hins : G.IsIndepSet ((insert v.1 I : Finset V) : Set V) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact hno b hb
        · exact fun h ↦ hno a ha h.symm
        · exact hI_max.isIndepSet ha hb hab
      have hcard := hI_max.maximum (insert v.1 I) hins
      rw [Finset.card_insert_of_notMem hv_notMem] at hcard
      omega
    obtain ⟨u, huI, huv⟩ := hex_adj
    refine ⟨u, huv, fun w hwS hwv hadj ↦ ?_⟩
    have hw_er : w ∈ S.erase v.1 := Finset.mem_erase.mpr ⟨hwv, hwS⟩
    have hwI : w ∈ I := (Finset.mem_inter.mp (hSI.symm ▸ hw_er)).2
    exact hI_max.isIndepSet hwI huI hadj.ne hadj
  let u : S → V := fun v ↦ (hex v).choose
  have hu_adj : ∀ v : S, G.Adj v.1 (u v) := fun v ↦ (hex v).choose_spec.1
  have hu_nadj : ∀ (v : S) (w : V), w ∈ S → w ≠ v.1 → ¬ G.Adj w (u v) :=
    fun v ↦ (hex v).choose_spec.2
  have hu_notMem : ∀ v : S, u v ∉ S := fun v huS ↦
    hS_indep v.2 huS (hu_adj v).ne (hu_adj v)
  have hu_inj : Function.Injective u := fun v₁ v₂ heq ↦ by
    by_contra hne
    exact hu_nadj v₂ v₁.1 v₁.2 (Subtype.coe_ne_coe.mpr hne) (heq ▸ hu_adj v₁)
  exact ⟨u, hu_adj, hu_nadj, hu_notMem, hu_inj⟩

/-- **Off-diagonal Ramsey bound on the VC-dimension of maximum independent sets.** For any finite
simple graph `G` without an induced matching of `ncard` equal to `t`, the VC-dimension of
`maxIndepFinsets G` is strictly smaller than `cliqueRamsey (G.cliqueNum + 1) t`. -/
theorem vcDim_maxIndepFinsets_lt_cliqueRamsey {G : SimpleGraph V} {t : ℕ}
    (hM : ¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M) :
    (maxIndepFinsets G).vcDim < cliqueRamsey (G.cliqueNum + 1) t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact absurd ⟨∅, Set.ncard_empty _, G.isInducedMatching_empty⟩ hM
  · obtain ⟨S, hScard, hS⟩ := Finset.exists_shatters_card_eq_vcDim (maxIndepFinsets_nonempty G)
    rw [← hScard]
    rcases Nat.eq_zero_or_pos S.card with hd0 | hd
    · rw [hd0]
      calc 0 < 1 := Nat.zero_lt_one
        _ = cliqueRamsey 1 t := (cliqueRamsey_one_left ht).symm
        _ ≤ cliqueRamsey (G.cliqueNum + 1) t := cliqueRamsey_mono (Nat.succ_pos _) le_rfl
    · have hS_indep : G.IsIndepSet (S : Set V) := isIndepSet_of_shatters_maxIndepFinsets hS
      obtain ⟨u, hu_adj, hu_nadj, hu_notMem, hu_inj⟩ :=
        exists_private_neighbor_map_of_shatters_maxIndepFinsets hS
      by_contra! hge
      classical
      obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (Fintype.card_coe S)
      let C : TopEdgeLabeling (Fin S.card) (Fin 2) :=
        EdgeLabeling.mk (fun x y _ ↦ if G.Adj (u (e.symm x)) (u (e.symm y)) then 0 else 1)
          (fun x y _ ↦ if_congr (G.adj_comm _ _) rfl rfl)
      rcases isEdgeRamsey₂_iff.mp (cliqueRamsey_le_iff.mp hge) C with h0 | h1
      · obtain ⟨f⟩ := h0
        let k : Fin (G.cliqueNum + 1) → V := fun i ↦ u (e.symm (f i))
        have hk_inj : Function.Injective k := hu_inj.comp (e.symm.injective.comp f.injective)
        have hk_cl : G.IsClique ((Finset.univ.image k : Finset V) : Set V) := by
          intro a ha b hb hab
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
          have hij : i ≠ j := fun h ↦ hab (congrArg k h)
          obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f i) (f j)).mp
            (f.toHom.map_adj hij)
          change (if G.Adj (k i) (k j) then (0 : Fin 2) else 1) = 0 at hget
          split_ifs at hget with hadj
          · exact hadj
          · exact (one_ne_zero hget).elim
        have hle := hk_cl.card_le_cliqueNum
        rw [Finset.card_image_of_injective _ hk_inj, Finset.card_fin] at hle
        omega
      · obtain ⟨f⟩ := h1
        let gEmb : Fin t ↪ S := ⟨fun i ↦ e.symm (f i), e.symm.injective.comp f.injective⟩
        refine hM (exists_isInducedMatching_of_private_neighbors hS_indep hu_adj hu_nadj
          hu_notMem hu_inj gEmb fun i j hij hadj ↦ ?_)
        obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f i) (f j)).mp
          (f.toHom.map_adj hij)
        change (if G.Adj (u (gEmb i)) (u (gEmb j)) then (0 : Fin 2) else 1) = 1 at hget
        split_ifs at hget
        exact zero_ne_one hget

/-- **Binomial upper bound on the VC-dimension of maximum independent sets.** For any finite simple
graph `G` without an induced matching of `ncard` equal to `t ≥ 1`,
`(maxIndepFinsets G).vcDim ≤ (G.cliqueNum + t - 1).choose (t - 1)`. -/
theorem vcDim_maxIndepFinsets_le_choose {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) (hM : ¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M) :
    (maxIndepFinsets G).vcDim ≤ (G.cliqueNum + t - 1).choose (t - 1) := by
  have hlt := vcDim_maxIndepFinsets_lt_cliqueRamsey hM
  rw [cliqueRamsey_comm] at hlt
  have hch := cliqueRamsey_le_choose ht (Nat.succ_pos G.cliqueNum)
  have hsub : t + (G.cliqueNum + 1) - 2 = G.cliqueNum + t - 1 := by omega
  exact (hlt.trans_le (hsub ▸ hch)).le

end VCDimBounds

/-! ### 3. Intermediate Haussler–Welzl Piercing Number Bound -/

section PiercingBound

/-- **Intermediate Haussler–Welzl piercing bound.** For any finite simple graph `G` with
`1 ≤ G.cliqueNum` and no induced matching of `ncard` equal to `t ≥ 1`,
`(maxIndepPiercingNum G : ℝ) ≤ 2 * ((G.cliqueNum + t - 1).choose (t - 1)) *
  G.cliqueNum ^ (2 * t - 2) * Real.log (11 * G.cliqueNum ^ (2 * t - 2))`. -/
theorem maxIndepPiercingNum_le_two_mul_choose_mul_pow_log {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) (hω : 1 ≤ G.cliqueNum)
    (hM : ¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M) :
    (maxIndepPiercingNum G : ℝ) ≤
      2 * (((G.cliqueNum + t - 1).choose (t - 1) : ℕ) : ℝ) *
        (G.cliqueNum : ℝ) ^ (2 * t - 2) *
        Real.log (11 * (G.cliqueNum : ℝ) ^ (2 * t - 2)) := by
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
  have : Nonempty V := ⟨hKne.choose⟩
  classical
  let : Fintype V := Fintype.ofFinite V
  set d : ℕ := (G.cliqueNum + t - 1).choose (t - 1)
  have hd : 1 ≤ d := Nat.choose_pos (by omega : t - 1 ≤ G.cliqueNum + t - 1)
  have hvc : (maxIndepFinsets G).vcDim ≤ d := vcDim_maxIndepFinsets_le_choose ht hM
  have hne : ∀ F ∈ maxIndepFinsets G, F.Nonempty :=
    fun _F hF ↦ nonempty_of_mem_maxIndepFinsets hF
  have hhw := Finset.transversalNatNum_le_two_mul_vcDim_mul_fracTransversalNum_log hne hd hvc
  rw [transversalNatNum_maxIndepFinsets G] at hhw
  have htau1 : 1 ≤ (maxIndepFinsets G).fracTransversalNum :=
    one_le_fracTransversalNum_maxIndepFinsets G
  have htau_pow : (maxIndepFinsets G).fracTransversalNum ≤ (G.cliqueNum : ℝ) ^ (2 * t - 2) :=
    fracTransversalNum_maxIndepFinsets_le_pow ht hM
  have hlog_nn : 0 ≤ Real.log (11 * (maxIndepFinsets G).fracTransversalNum) :=
    Real.log_nonneg (by linarith)
  have hlog_le : Real.log (11 * (maxIndepFinsets G).fracTransversalNum) ≤
      Real.log (11 * (G.cliqueNum : ℝ) ^ (2 * t - 2)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hmul1 : 2 * (d : ℝ) * (maxIndepFinsets G).fracTransversalNum ≤
      2 * (d : ℝ) * (G.cliqueNum : ℝ) ^ (2 * t - 2) :=
    mul_le_mul_of_nonneg_left htau_pow (by positivity)
  exact hhw.trans (mul_le_mul hmul1 hlog_le hlog_nn (by positivity))

end PiercingBound

end Papers.arxiv_2403_19737
