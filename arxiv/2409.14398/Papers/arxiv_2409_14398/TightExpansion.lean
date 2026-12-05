module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Anna Geisler, "Minimum degree
   k and k-connectedness usually arrive together", arXiv:2409.14398,
   https://arxiv.org/abs/2409.14398, DOI: https://doi.org/10.1016/j.disc.2025.114453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.Isoperimetry
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2409_14398.TightHostGraph

/-!
# Global and Local Edge Expansion and Connectivity of the Tight Host Graph

This module proves the global edge-expansion (`tightGraph_global_expansion`, Claim 4.1), local
edge-expansion (`tightGraph_local_expansion`, Claim 4.2), and host connectivity
(`connected_tightGraph`) of the tight $d$-regular $n$-vertex host graph `tightGraph` constructed
in `Papers.arxiv_2409_14398.TightHostGraph` (`arXiv:2409.14398`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2409_14398.tightGraph_global_expansion`: Claim 4.1 ($|U| / 10$ edge-boundary
  expansion for all $U \subseteq \mathrm{Fin}\,n$ with $2 |U| \le n$).
- `Papers.arxiv_2409_14398.tightGraph_local_expansion`: Claim 4.2 ($(1 - \varepsilon) d |U|$
  edge-boundary expansion for all $U \subseteq \mathrm{Fin}\,n$ with $|U| \le \varepsilon d / 3$).
- `Papers.arxiv_2409_14398.connected_tightGraph`: host connectivity of `tightGraph`.

## Source correspondence

- `main.tex` (`arXiv:2409.14398`):
  - Claim 4.1 (`l.329–334`): `Papers.arxiv_2409_14398.tightGraph_global_expansion`.
  - Claim 4.2 (`l.337–361`): `Papers.arxiv_2409_14398.tightGraph_local_expansion`.
  - Host connectivity (`l.99`, `l.329`): `Papers.arxiv_2409_14398.connected_tightGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14398

open Finset SimpleGraph ProbabilityTheory.ConfigurationModel
open scoped BigOperators

/-! ### 1. Edge-Boundary Decomposition on `tightRawGraph` and `tightGraph` -/

section ExpansionHelpers

private lemma isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (d : ℕ) :
    @IsRegularOfDegree V G l₁ d ↔ @IsRegularOfDegree V G l₂ d := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _; subst hl; rfl

private lemma ncard_edgeBoundarySet_ge_of_locallyFinite {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {d₁ : ℕ} (hreg : G.IsRegularOfDegree d₁)
    (U : Finset V) :
    (#U : ℝ) * ((d₁ : ℝ) + 1 - (#U : ℝ)) ≤ ((G.edgeBoundarySet (U : Set V)).ncard : ℝ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let instDec : DecidableRel G.Adj := Classical.decRel G.Adj
  exact @PaperLib.SimpleGraph.ncard_edgeBoundarySet_ge_of_isRegularOfDegree V _ G instDec d₁
    ((isRegularOfDegree_congr _ _ d₁).mp hreg) U

private lemma ncard_edgeBoundarySet_iso {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂) (S : Set V) :
    (G₂.edgeBoundarySet (φ '' S)).ncard = (G₁.edgeBoundarySet S).ncard := by
  have himg : Sym2.map φ '' G₁.edgeBoundarySet S = G₂.edgeBoundarySet (φ '' S) := by
    ext e
    refine Sym2.ind (fun x y ↦ ?_) e
    simp only [Set.mem_image, mem_edgeBoundarySet_mk]
    constructor
    · rintro ⟨e', he', heq⟩
      refine Sym2.ind (fun u v huv hmap ↦ ?_) e' he' heq
      rw [mem_edgeBoundarySet_mk] at huv
      rw [Sym2.map_mk] at hmap
      have hcr : (φ u ∈ φ '' S ∧ φ v ∉ φ '' S) ∨ (φ v ∈ φ '' S ∧ φ u ∉ φ '' S) :=
        huv.2.imp
          (fun ⟨hu, hv⟩ ↦ ⟨⟨u, hu, rfl⟩, fun ⟨w, hw, hweq⟩ ↦ hv (φ.injective hweq ▸ hw)⟩)
          (fun ⟨hv, hu⟩ ↦ ⟨⟨v, hv, rfl⟩, fun ⟨w, hw, hweq⟩ ↦ hu (φ.injective hweq ▸ hw)⟩)
      rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨φ.map_rel_iff.mpr huv.1, hcr⟩
      · exact ⟨φ.map_rel_iff.mpr huv.1.symm, hcr.symm⟩
    · rintro ⟨hadj, hcr⟩
      let u := φ.symm x
      let v := φ.symm y
      have hux : φ u = x := φ.apply_symm_apply x
      have hvy : φ v = y := φ.apply_symm_apply y
      have hcr1 : (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
        rcases hcr with ⟨⟨w, hw, hwx⟩, hy⟩ | ⟨⟨w, hw, hwy⟩, hx⟩
        · exact Or.inl ⟨by rw [← hwx] at hux; exact φ.injective hux ▸ hw, fun hv ↦ hy ⟨v, hv, hvy⟩⟩
        · exact Or.inr ⟨by rw [← hwy] at hvy; exact φ.injective hvy ▸ hw, fun hu ↦ hx ⟨u, hu, hux⟩⟩
      refine ⟨s(u, v), (mem_edgeBoundarySet_mk G₁ S u v).mpr ⟨φ.symm.map_rel_iff.mpr hadj, hcr1⟩,
        by rw [Sym2.map_mk, hux, hvy]⟩
  rw [← himg, (Sym2.map.injective φ.injective).injOn.ncard_image]

private lemma card_fin_filter_lt (m k : ℕ) (hk : k ≤ m) :
    #(Finset.univ.filter fun j : Fin m ↦ j.1 < k) = k := by
  have heq : Fintype.card {j : Fin m // j.1 < k} = k :=
    (Fintype.card_congr (α := {j : Fin m // j.1 < k}) (β := Fin k)
      { toFun := fun j ↦ ⟨j.1.1, j.2⟩
        invFun := fun i ↦ ⟨⟨i.1, i.2.trans_le hk⟩, i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin k)
  simpa only [Fintype.card_subtype] using heq

private def rawUH {N d : ℕ} (U : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))) : Finset (Fin N) :=
  Finset.univ.filter fun v ↦ Sum.inl v ∈ U

private def rawUv {N d : ℕ} (U : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))) (v : Fin N) :
    Finset (Fin (d + 1)) :=
  Finset.univ.filter fun j ↦ Sum.inr (v, j) ∈ U

private lemma card_raw_eq_sum {N d : ℕ} (U : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))) :
    #U = #(rawUH U) + ∑ v : Fin N, #(rawUv U v) := by
  classical
  have hU : #U = ∑ x : Fin N ⊕ (Fin N × Fin (d + 1)), if x ∈ U then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext x; simp
  rw [hU, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [rawUH, rawUv, Finset.card_filter]

private def blockCrossCut {N : ℕ} (d d₁ : ℕ)
    (U : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))) (v : Fin N) : ℕ :=
  if v ∈ rawUH U then
    #((Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < d - d₁) \ rawUv U v)
  else
    #((Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < d - d₁) ∩ rawUv U v)

private def blockCliqueCut {N : ℕ} (d d₁ : ℕ)
    (U : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))) (v : Fin N) : ℕ :=
  #((rawUv U v ×ˢ (rawUv U v)ᶜ).filter fun p : Fin (d + 1) × Fin (d + 1) ↦
    p.1 ≠ p.2 ∧ ¬ (p.1.1 < d - d₁ ∧ p.2.1 < d - d₁ ∧ p.1.1 / 2 = p.2.1 / 2))

private lemma simpleCutCount_eq_sum_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    simpleCutCount G S =
      ∑ x : V, ∑ y : V, if x ∈ S ∧ y ∉ S ∧ G.Adj x y then 1 else 0 := by
  rw [simpleCutCount_def]
  have heq : (S ×ˢ Sᶜ).filter (fun p : V × V ↦ G.Adj p.1 p.2) =
      Finset.univ.filter fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 := by
    ext ⟨x, y⟩; simp [and_assoc]
  rw [heq, Finset.card_filter, ← Fintype.sum_prod_type']

private lemma blockCliqueCut_eq_sum_ite {N : ℕ} (d d₁ : ℕ)
    (U : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))) (v : Fin N) :
    blockCliqueCut d d₁ U v =
      ∑ j₁ : Fin (d + 1), ∑ j₂ : Fin (d + 1),
        if Sum.inr (v, j₁) ∈ U ∧ Sum.inr (v, j₂) ∉ U ∧ j₁ ≠ j₂ ∧
          ¬ (j₁.1 < d - d₁ ∧ j₂.1 < d - d₁ ∧ j₁.1 / 2 = j₂.1 / 2) then 1 else 0 := by
  classical
  rw [blockCliqueCut]
  have heq : ((rawUv U v ×ˢ (rawUv U v)ᶜ).filter fun p : Fin (d + 1) × Fin (d + 1) ↦
        p.1 ≠ p.2 ∧ ¬ (p.1.1 < d - d₁ ∧ p.2.1 < d - d₁ ∧ p.1.1 / 2 = p.2.1 / 2)) =
      Finset.univ.filter fun p : Fin (d + 1) × Fin (d + 1) ↦
        Sum.inr (v, p.1) ∈ U ∧ Sum.inr (v, p.2) ∉ U ∧ p.1 ≠ p.2 ∧
          ¬ (p.1.1 < d - d₁ ∧ p.2.1 < d - d₁ ∧ p.1.1 / 2 = p.2.1 / 2) := by
    ext ⟨j₁, j₂⟩; simp [rawUv, and_assoc]
  rw [heq, Finset.card_filter, ← Fintype.sum_prod_type']

private lemma ncard_edgeBoundarySet_tightRawGraph_eq {N : ℕ} (H : SimpleGraph (Fin N))
    (d d₁ : ℕ) (U : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))) :
    ((tightRawGraph H d d₁).edgeBoundarySet (U : Set _)).ncard =
      (H.edgeBoundarySet (rawUH U : Set (Fin N))).ncard +
        ∑ v : Fin N, (blockCrossCut d d₁ U v + blockCliqueCut d d₁ U v) := by
  classical
  rw [PaperLib.SimpleGraph.ncard_edgeBoundarySet_eq_simpleCutCount,
    PaperLib.SimpleGraph.ncard_edgeBoundarySet_eq_simpleCutCount,
    simpleCutCount_eq_sum_ite, simpleCutCount_eq_sum_ite]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib, tightRawGraph_adj]
  have hSll : (∑ u : Fin N, ∑ w : Fin N,
        if Sum.inl u ∈ U ∧ Sum.inl w ∉ U ∧ H.Adj u w then 1 else 0) =
      ∑ u : Fin N, ∑ w : Fin N,
        if u ∈ rawUH U ∧ w ∉ rawUH U ∧ H.Adj u w then 1 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    simp [rawUH]
  have hSlr : (∑ v : Fin N, ∑ p : Fin N × Fin (d + 1),
        if Sum.inl v ∈ U ∧ Sum.inr p ∉ U ∧ v = p.1 ∧ p.2.1 < d - d₁ then 1 else 0) =
      ∑ v : Fin N, if v ∈ rawUH U then
        #((Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < d - d₁) \ rawUv U v) else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
    · by_cases hv : v ∈ rawUH U
      · have hvU : Sum.inl v ∈ U := (Finset.mem_filter.mp hv).2
        have heq : (Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < d - d₁) \ rawUv U v =
            Finset.univ.filter fun j : Fin (d + 1) ↦ Sum.inr (v, j) ∉ U ∧ j.1 < d - d₁ := by
          ext j; simp [rawUv, and_comm]
        simp only [hv, ↓reduceIte, hvU, true_and, heq, Finset.card_filter]
      · have hvU : Sum.inl v ∉ U := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hv, hvU]
    · intro w _ hne
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ v) h
  have hSrl : (∑ p : Fin N × Fin (d + 1), ∑ w : Fin N,
        if Sum.inr p ∈ U ∧ Sum.inl w ∉ U ∧ w = p.1 ∧ p.2.1 < d - d₁ then 1 else 0) =
      ∑ v : Fin N, if v ∈ rawUH U then 0 else
        #((Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < d - d₁) ∩ rawUv U v) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hswap : (∑ j : Fin (d + 1), ∑ w : Fin N,
          if Sum.inr (v, j) ∈ U ∧ Sum.inl w ∉ U ∧ w = v ∧ j.1 < d - d₁ then 1 else 0) =
        ∑ j : Fin (d + 1),
          if Sum.inr (v, j) ∈ U ∧ Sum.inl v ∉ U ∧ j.1 < d - d₁ then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [hswap]
    by_cases hv : v ∈ rawUH U
    · have hvU : Sum.inl v ∈ U := (Finset.mem_filter.mp hv).2
      simp [hv, hvU]
    · have hvU : Sum.inl v ∉ U := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have heq : (Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < d - d₁) ∩ rawUv U v =
          Finset.univ.filter fun j : Fin (d + 1) ↦ Sum.inr (v, j) ∈ U ∧ j.1 < d - d₁ := by
        ext j; simp [rawUv, and_comm]
      simp only [hv, ↓reduceIte, hvU, not_false_eq_true, true_and, heq, Finset.card_filter]
  have hSrr : (∑ p₁ : Fin N × Fin (d + 1), ∑ p₂ : Fin N × Fin (d + 1),
        if Sum.inr p₁ ∈ U ∧ Sum.inr p₂ ∉ U ∧ p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2 ∧
          ¬ (p₁.2.1 < d - d₁ ∧ p₂.2.1 < d - d₁ ∧ p₁.2.1 / 2 = p₂.2.1 / 2) then 1 else 0) =
      ∑ v : Fin N, blockCliqueCut d d₁ U v := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single v]
    · rw [blockCliqueCut_eq_sum_ite]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by simp
    · intro w _ hne
      exact Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ v) h
  have hcross : (∑ v : Fin N, if v ∈ rawUH U then
        #((Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < d - d₁) \ rawUv U v) else 0) +
      (∑ v : Fin N, if v ∈ rawUH U then 0 else
        #((Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < d - d₁) ∩ rawUv U v)) =
      ∑ v : Fin N, blockCrossCut d d₁ U v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [blockCrossCut]
    split_ifs <;> omega
  have hassoc : ∀ a b c e : ℕ, (a + b) + (c + e) = a + ((b + c) + e) := fun _ _ _ _ ↦ by ring
  rw [hSll, hSlr, hSrl, hSrr, hassoc, hcross]

private lemma card_filter_div_two_eq_le_one {m : ℕ} (j : Fin m) :
    #(Finset.univ.filter fun j' : Fin m ↦ j' ≠ j ∧ j'.1 / 2 = j.1 / 2) ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have ha_ne : a.1 ≠ j.1 := fun h ↦ ha'.1 (Fin.ext h)
  have hb_ne : b.1 ≠ j.1 := fun h ↦ hb'.1 (Fin.ext h)
  exact Fin.ext (by omega)

private lemma blockCliqueCut_ge_mul_sub {N : ℕ} (d d₁ : ℕ)
    (U : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))) (v : Fin N) :
    #(rawUv U v) * (d - #(rawUv U v)) ≤ blockCliqueCut d d₁ U v := by
  let Uv := rawUv U v
  have hrow : ∀ j₁ ∈ Uv, d - #Uv ≤ #((Uvᶜ).filter fun j₂ : Fin (d + 1) ↦
      j₁ ≠ j₂ ∧ ¬ (j₁.1 < d - d₁ ∧ j₂.1 < d - d₁ ∧ j₁.1 / 2 = j₂.1 / 2)) := by
    intro j₁ hj₁
    let bad : Finset (Fin (d + 1)) :=
      Finset.univ.filter fun j₂ : Fin (d + 1) ↦ j₂ ≠ j₁ ∧ j₂.1 / 2 = j₁.1 / 2
    have hsub : Uvᶜ \ bad ⊆ (Uvᶜ).filter fun j₂ : Fin (d + 1) ↦
        j₁ ≠ j₂ ∧ ¬ (j₁.1 < d - d₁ ∧ j₂.1 < d - d₁ ∧ j₁.1 / 2 = j₂.1 / 2) := by
      intro j₂ hj₂
      obtain ⟨hj₂U, hj₂b⟩ := Finset.mem_sdiff.mp hj₂
      refine Finset.mem_filter.mpr ⟨hj₂U, fun heq ↦ Finset.mem_compl.mp hj₂U (heq ▸ hj₁), ?_⟩
      rintro ⟨_, _, hdiv⟩
      exact hj₂b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦
        Finset.mem_compl.mp hj₂U (heq ▸ hj₁), hdiv.symm⟩)
    have hbad_le : #bad ≤ 1 := card_filter_div_two_eq_le_one j₁
    have hc_compl : #Uvᶜ = d + 1 - #Uv := by rw [Finset.card_compl, Fintype.card_fin]
    have hsdiff : #Uvᶜ ≤ #(Uvᶜ \ bad) + #bad := Finset.card_le_card_sdiff_add_card
    have hle := Finset.card_le_card hsub
    omega
  rw [blockCliqueCut, Finset.card_filter, Finset.sum_product]
  calc #Uv * (d - #Uv) = ∑ _j₁ ∈ Uv, (d - #Uv) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ j₁ ∈ Uv, #((Uvᶜ).filter fun j₂ : Fin (d + 1) ↦
          j₁ ≠ j₂ ∧ ¬ (j₁.1 < d - d₁ ∧ j₂.1 < d - d₁ ∧ j₁.1 / 2 = j₂.1 / 2)) :=
        Finset.sum_le_sum hrow
    _ = ∑ j₁ ∈ Uv, ∑ j₂ ∈ Uvᶜ,
          (if j₁ ≠ j₂ ∧ ¬ (j₁.1 < d - d₁ ∧ j₂.1 < d - d₁ ∧ j₁.1 / 2 = j₂.1 / 2) then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _

private lemma blockCliqueCut_ge_compl_mul_sub {N : ℕ} (d d₁ : ℕ)
    (U : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))) (v : Fin N) :
    (d + 1 - #(rawUv U v)) * (#(rawUv U v) - 1) ≤ blockCliqueCut d d₁ U v := by
  let Uv := rawUv U v
  have hcol : ∀ j₂ ∈ Uvᶜ, #Uv - 1 ≤ #(Uv.filter fun j₁ : Fin (d + 1) ↦
      j₁ ≠ j₂ ∧ ¬ (j₁.1 < d - d₁ ∧ j₂.1 < d - d₁ ∧ j₁.1 / 2 = j₂.1 / 2)) := by
    intro j₂ hj₂
    let bad : Finset (Fin (d + 1)) :=
      Finset.univ.filter fun j₁ : Fin (d + 1) ↦ j₁ ≠ j₂ ∧ j₁.1 / 2 = j₂.1 / 2
    have hsub : Uv \ bad ⊆ Uv.filter fun j₁ : Fin (d + 1) ↦
        j₁ ≠ j₂ ∧ ¬ (j₁.1 < d - d₁ ∧ j₂.1 < d - d₁ ∧ j₁.1 / 2 = j₂.1 / 2) := by
      intro j₁ hj₁
      obtain ⟨hj₁U, hj₁b⟩ := Finset.mem_sdiff.mp hj₁
      refine Finset.mem_filter.mpr ⟨hj₁U, fun heq ↦ Finset.mem_compl.mp hj₂ (heq ▸ hj₁U), ?_⟩
      rintro ⟨_, _, hdiv⟩
      exact hj₁b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦
        Finset.mem_compl.mp hj₂ (heq ▸ hj₁U), hdiv⟩)
    have hbad_le : #bad ≤ 1 := card_filter_div_two_eq_le_one j₂
    have hsdiff : #Uv ≤ #(Uv \ bad) + #bad := Finset.card_le_card_sdiff_add_card
    have hle := Finset.card_le_card hsub
    omega
  rw [blockCliqueCut, Finset.card_filter, Finset.sum_product_right]
  have hc_compl : #Uvᶜ = d + 1 - #Uv := by rw [Finset.card_compl, Fintype.card_fin]
  calc (d + 1 - #Uv) * (#Uv - 1) = #Uvᶜ * (#Uv - 1) := by rw [hc_compl]
    _ = ∑ _j₂ ∈ Uvᶜ, (#Uv - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ j₂ ∈ Uvᶜ, #(Uv.filter fun j₁ : Fin (d + 1) ↦
          j₁ ≠ j₂ ∧ ¬ (j₁.1 < d - d₁ ∧ j₂.1 < d - d₁ ∧ j₁.1 / 2 = j₂.1 / 2)) :=
        Finset.sum_le_sum hcol
    _ = ∑ j₂ ∈ Uvᶜ, ∑ j₁ ∈ Uv,
          (if j₁ ≠ j₂ ∧ ¬ (j₁.1 < d - d₁ ∧ j₂.1 < d - d₁ ∧ j₁.1 / 2 = j₂.1 / 2) then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _

private lemma blockCrossCut_of_mem {N : ℕ} {d d₁ : ℕ} (hle : d₁ ≤ d)
    (U : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))) {v : Fin N} (hv : v ∈ rawUH U) :
    d - d₁ - #(rawUv U v) ≤ blockCrossCut d d₁ U v := by
  simp only [blockCrossCut, hv, ↓reduceIte]
  have hcard : #(Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < d - d₁) = d - d₁ :=
    card_fin_filter_lt (d + 1) (d - d₁) (by omega)
  have hs : #(Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < d - d₁) ≤
      #((Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < d - d₁) \ rawUv U v) + #(rawUv U v) :=
    Finset.card_le_card_sdiff_add_card
  omega

private lemma blockCrossCut_of_full {N : ℕ} {d d₁ : ℕ} (hle : d₁ ≤ d)
    (U : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))) {v : Fin N} (hv : v ∉ rawUH U)
    (hfull : #(rawUv U v) = d + 1) :
    blockCrossCut d d₁ U v = d - d₁ := by
  simp only [blockCrossCut, hv, ↓reduceIte]
  have huniv : rawUv U v = Finset.univ :=
    Finset.eq_univ_of_card (rawUv U v) (by simpa [Fintype.card_fin] using hfull)
  rw [huniv, Finset.inter_univ]
  exact card_fin_filter_lt (d + 1) (d - d₁) (by omega)

private lemma block_cut_not_mem_rawUH {N : ℕ} {d d₁ : ℕ} (hle38 : 38 ≤ d) (hd₁ : d₁ = 10 * d / 19)
    (U : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))) {v : Fin N} (hv : v ∉ rawUH U) :
    (#(rawUv U v) : ℝ) / 10 ≤ (blockCrossCut d d₁ U v + blockCliqueCut d d₁ U v : ℝ) := by
  let u := #(rawUv U v)
  have hu_le : u ≤ d + 1 := by
    simpa [u, Fintype.card_fin] using Finset.card_le_univ (rawUv U v)
  have hle : d₁ ≤ d := by omega
  rcases Nat.eq_or_lt_of_le hu_le with hfull | hlt
  · have hcross_r : (d - d₁ : ℝ) ≤ (blockCrossCut d d₁ U v : ℝ) := by
      have : d - d₁ ≤ blockCrossCut d d₁ U v := (blockCrossCut_of_full hle U hv hfull).ge
      exact_mod_cast this
    have hd_r : (38 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle38
    have hd₁_r : (d₁ : ℝ) ≤ (10 / 19 : ℝ) * (d : ℝ) := by
      have : (19 : ℝ) * (d₁ : ℝ) ≤ 10 * (d : ℝ) := by exact_mod_cast (by omega : 19 * d₁ ≤ 10 * d)
      linarith
    have hu_r : (#(rawUv U v) : ℝ) = (d : ℝ) + 1 := by exact_mod_cast hfull
    rw [hu_r]; linarith [show (0 : ℝ) ≤ (blockCliqueCut d d₁ U v : ℝ) by positivity]
  · rcases Nat.eq_or_lt_of_le (by omega : u ≤ d) with h_eq_d | hlt_d'
    · have hclique : d - 1 ≤ blockCliqueCut d d₁ U v := by
        have h := blockCliqueCut_ge_compl_mul_sub d d₁ U v
        change (d + 1 - u) * (u - 1) ≤ _ at h
        rw [h_eq_d, show d + 1 - d = 1 by omega, one_mul] at h
        exact h
      have hsub_r : (d : ℝ) - 1 ≤ (blockCliqueCut d d₁ U v : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]; exact_mod_cast hclique
      have hd_r : (38 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle38
      have hu_r : (#(rawUv U v) : ℝ) = (d : ℝ) := by exact_mod_cast h_eq_d
      rw [hu_r]; linarith [show (0 : ℝ) ≤ (blockCrossCut d d₁ U v : ℝ) by positivity]
    · have hclique := blockCliqueCut_ge_mul_sub d d₁ U v
      have hge1 : u ≤ blockCliqueCut d d₁ U v := by
        calc u = u * 1 := (mul_one u).symm
          _ ≤ u * (d - u) := Nat.mul_le_mul_left u (by omega)
          _ ≤ blockCliqueCut d d₁ U v := hclique
      have hge1_r : (#(rawUv U v) : ℝ) ≤ (blockCliqueCut d d₁ U v : ℝ) := by exact_mod_cast hge1
      linarith [show (0 : ℝ) ≤ (#(rawUv U v) : ℝ) by positivity,
        show (0 : ℝ) ≤ (blockCrossCut d d₁ U v : ℝ) by positivity]

private lemma block_cut_mem_rawUH_of_le_d {N : ℕ} {d d₁ : ℕ} (hd38 : 38 ∣ d)
    (hd₁ : d₁ = 10 * d / 19) (U : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))) {v : Fin N}
    (hv : v ∈ rawUH U) (huv : #(rawUv U v) ≤ d) :
    (d₁ : ℝ) / 3 ≤ (blockCrossCut d d₁ U v + blockCliqueCut d d₁ U v : ℝ) := by
  let u := #(rawUv U v)
  have h19 : 19 * d₁ = 10 * d := by obtain ⟨k, rfl⟩ := hd38; omega
  have hle : d₁ ≤ d := by omega
  have hmin : (d₁ : ℝ) / 3 ≤ (d - d₁ : ℝ) := by
    have : (19 : ℝ) * (d₁ : ℝ) = 10 * (d : ℝ) := by exact_mod_cast h19
    linarith
  have hge_diff : d - d₁ ≤ blockCrossCut d d₁ U v + blockCliqueCut d d₁ U v := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu_pos
    · have hc := blockCrossCut_of_mem hle U hv
      change d - d₁ - u ≤ blockCrossCut d d₁ U v at hc; omega
    · rcases Nat.eq_or_lt_of_le huv with h_eq_d | h_lt_d
      · have hcl := blockCliqueCut_ge_compl_mul_sub d d₁ U v
        change (d + 1 - u) * (u - 1) ≤ blockCliqueCut d d₁ U v at hcl
        change u = d at h_eq_d
        rw [h_eq_d, show d + 1 - d = 1 by omega, one_mul] at hcl; omega
      · have hcl := blockCliqueCut_ge_mul_sub d d₁ U v
        change u * (d - u) ≤ blockCliqueCut d d₁ U v at hcl
        have hquad_z : (d : ℤ) - 1 ≤ (u : ℤ) * ((d : ℤ) - (u : ℤ)) := by
          nlinarith [show (1 : ℤ) ≤ (u : ℤ) by omega, show (u : ℤ) ≤ (d : ℤ) - 1 by omega]
        have hquad : d - 1 ≤ u * (d - u) := by
          zify [show 1 ≤ d by omega, show u ≤ d by omega]; exact hquad_z
        omega
  have hge_r : ((d - d₁ : ℕ) : ℝ) ≤ (blockCrossCut d d₁ U v + blockCliqueCut d d₁ U v : ℝ) := by
    exact_mod_cast hge_diff
  rw [Nat.cast_sub hle] at hge_r
  exact hmin.trans hge_r

private lemma tightGraph_ncard_edgeBoundarySet_eq {N : ℕ} (H : SimpleGraph (Fin N))
    {d d₁ n : ℕ} (hn : n = N * (d + 2)) (U : Finset (Fin n)) :
    let Uraw := U.map (tightVertexEquiv N d n hn).symm.toEmbedding
    ((tightGraph H d d₁ n hn).edgeBoundarySet (U : Set (Fin n))).ncard =
      (H.edgeBoundarySet (rawUH Uraw : Set (Fin N))).ncard +
        ∑ v : Fin N, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v) := by
  intro Uraw
  have hcoe :
      (Uraw : Set _) = (tightGraphIsoTightRawGraph H d d₁ n hn) '' (U : Set (Fin n)) := by
    ext x
    simp only [Uraw, Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe,
      tightGraphIsoTightRawGraph_apply]
  have hiso : ((tightGraph H d d₁ n hn).edgeBoundarySet (U : Set (Fin n))).ncard =
      ((tightRawGraph H d d₁).edgeBoundarySet (Uraw : Set _)).ncard := by
    rw [hcoe, ncard_edgeBoundarySet_iso]
  rw [hiso, ncard_edgeBoundarySet_tightRawGraph_eq]

private lemma blockCliqueCut_ge_real_of_le {N n d d₁ : ℕ}
    {Uraw : Finset (Fin N ⊕ (Fin N × Fin (d + 1)))} {U : Finset (Fin n)}
    {ε : ℝ} (hU_card : #Uraw = #U) (hU : (#U : ℝ) ≤ ε * (d : ℝ) / 3) (hε1 : ε < 1)
    (v : Fin N) :
    (#(rawUv Uraw v) : ℝ) ≤ (#U : ℝ) ∧
      (#(rawUv Uraw v) : ℝ) * ((d : ℝ) - (#(rawUv Uraw v) : ℝ)) ≤
        (blockCliqueCut d d₁ Uraw v : ℝ) := by
  have huv_le_U : (#(rawUv Uraw v) : ℝ) ≤ (#U : ℝ) := by
    have h1 : #(rawUv Uraw v) ≤ #Uraw := by
      have := Finset.single_le_sum (f := fun w ↦ #(rawUv Uraw w)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ v)
      have hsum := card_raw_eq_sum Uraw
      omega
    exact_mod_cast hU_card ▸ h1
  have huv_le_d : #(rawUv Uraw v) ≤ d := by
    have huv_r : (3 : ℝ) * (#(rawUv Uraw v) : ℝ) ≤ (d : ℝ) := by
      nlinarith [hU, hε1, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have : 3 * #(rawUv Uraw v) ≤ d := by exact_mod_cast huv_r
    omega
  refine ⟨huv_le_U, ?_⟩
  have h1 : ((#(rawUv Uraw v) * (d - #(rawUv Uraw v)) : ℕ) : ℝ) ≤
      (blockCliqueCut d d₁ Uraw v : ℝ) := by
    exact_mod_cast blockCliqueCut_ge_mul_sub d d₁ Uraw v
  rwa [Nat.cast_mul, Nat.cast_sub huv_le_d] at h1

end ExpansionHelpers

/-! ### 2. Global and Local Edge-Expansion Theorems (Claims 1 and 2) -/

section GlobalAndLocalExpansion

/-- **Global edge-expansion of `tightGraph`**: whenever `38 ∣ d`, `38 ≤ d`, `d₁ = 10 * d / 19`,
and `H` is a `d₁`-regular `(d₁ / 3)`-edge-expander on `Fin N`, every subset `U : Finset (Fin n)`
with `2 * #U ≤ n` satisfies
`(#U : ℝ) / 10 ≤ (((tightGraph H d d₁ n hn).edgeBoundarySet (U : Set (Fin n))).ncard : ℝ)`. -/
theorem tightGraph_global_expansion {N : ℕ} {H : SimpleGraph (Fin N)} [H.LocallyFinite]
    {d d₁ n : ℕ} (hn : n = N * (d + 2)) (hd38 : 38 ∣ d) (hle38 : 38 ≤ d)
    (hd₁ : d₁ = 10 * d / 19) (hreg : H.IsRegularOfDegree d₁)
    (hexp : ∀ U : Finset (Fin N), #U ≤ N / 2 →
      (d₁ : ℝ) / 3 * (#U : ℝ) ≤ ((H.edgeBoundarySet (U : Set (Fin N))).ncard : ℝ))
    (U : Finset (Fin n)) (hU : 2 * #U ≤ n) :
    (#U : ℝ) / 10 ≤
      (((tightGraph H d d₁ n hn).edgeBoundarySet (U : Set (Fin n))).ncard : ℝ) := by
  classical
  let Uraw : Finset (Fin N ⊕ (Fin N × Fin (d + 1))) :=
    U.map (tightVertexEquiv N d n hn).symm.toEmbedding
  have hU_card : #Uraw = #U := Finset.card_map _
  rw [tightGraph_ncard_edgeBoundarySet_eq H hn U]
  let UH := rawUH Uraw
  have h19 : 19 * d₁ = 10 * d := by obtain ⟨k, rfl⟩ := hd38; omega
  have h19r : (19 : ℝ) * (d₁ : ℝ) = 10 * (d : ℝ) := by exact_mod_cast h19
  have hdr : (38 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle38
  have hratio : ((d : ℝ) + 2) / 10 ≤ (d₁ : ℝ) / 3 := by linarith
  have hsplit_sum : #Uraw = #UH + ∑ v : Fin N, #(rawUv Uraw v) := card_raw_eq_sum Uraw
  by_cases hUH : #UH ≤ N / 2
  · have heH : (d₁ : ℝ) / 3 * (#UH : ℝ) ≤ (H.edgeBoundarySet (UH : Set (Fin N))).ncard := by
      by_cases hsmall : #UH ≤ d₁ / 2
      · have hdet := ncard_edgeBoundarySet_ge_of_locallyFinite hreg UH
        have hcoeff : (d₁ : ℝ) / 3 ≤ (d₁ : ℝ) + 1 - (#UH : ℝ) := by
          have : (2 : ℝ) * (#UH : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast (by omega : 2 * #UH ≤ d₁)
          linarith
        exact (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)).trans_eq (by ring) |>.trans
          hdet
      · exact hexp UH hUH
    have hUH_bound : (∑ v ∈ UH, ((#(rawUv Uraw v) : ℝ) + 1) / 10) ≤
        (H.edgeBoundarySet (UH : Set (Fin N))).ncard := by
      have h1 : ∑ v ∈ UH, ((#(rawUv Uraw v) : ℝ) + 1) / 10 ≤ ∑ _v ∈ UH, ((d : ℝ) + 2) / 10 :=
        Finset.sum_le_sum fun v _ ↦ by
          have hv : (#(rawUv Uraw v) : ℝ) ≤ (d : ℝ) + 1 := by
            exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ (rawUv Uraw v))
          linarith
      have h2 : ∑ _v ∈ UH, ((d : ℝ) + 2) / 10 = (((d : ℝ) + 2) / 10) * (#UH : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h3 : (((d : ℝ) + 2) / 10) * (#UH : ℝ) ≤ ((d₁ : ℝ) / 3) * (#UH : ℝ) :=
        mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
      exact h1.trans (h2.trans_le (h3.trans heH))
    have hcompl_bound : (∑ v ∈ UHᶜ, (#(rawUv Uraw v) : ℝ) / 10) ≤
        ∑ v ∈ UHᶜ, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) :=
      Finset.sum_le_sum fun v hv ↦
        block_cut_not_mem_rawUH hle38 hd₁ Uraw (Finset.mem_compl.mp hv)
    have hsum_U : (#U : ℝ) / 10 =
        (∑ v ∈ UH, ((#(rawUv Uraw v) : ℝ) + 1) / 10) +
          ∑ v ∈ UHᶜ, (#(rawUv Uraw v) : ℝ) / 10 := by
      have hsplit_uv : ∑ v : Fin N, (#(rawUv Uraw v) : ℝ) =
          (∑ v ∈ UH, (#(rawUv Uraw v) : ℝ)) + ∑ v ∈ UHᶜ, (#(rawUv Uraw v) : ℝ) :=
        (Finset.sum_add_sum_compl UH _).symm
      have hU_r : (#U : ℝ) = (#UH : ℝ) + ∑ v : Fin N, (#(rawUv Uraw v) : ℝ) := by
        rw [← hU_card, hsplit_sum]; push_cast; rfl
      rw [hU_r, hsplit_uv]
      simp only [add_div]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
        ← Finset.sum_div]
      ring
    have hnonneg : (0 : ℝ) ≤
        ∑ v ∈ UH, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum_cuts : ∑ v : Fin N, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) =
        (∑ v ∈ UH, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ)) +
          ∑ v ∈ UHᶜ, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) :=
      (Finset.sum_add_sum_compl UH _).symm
    push_cast; linarith
  · have hcompl_card : #UHᶜ ≤ N / 2 := by
      have hc : #UH + #UHᶜ = N := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    have heH : (d₁ : ℝ) / 3 * (#UHᶜ : ℝ) ≤ (H.edgeBoundarySet (UH : Set (Fin N))).ncard := by
      have hce : (UH : Set (Fin N))ᶜ = ((UHᶜ : Finset (Fin N)) : Set (Fin N)) :=
        (Finset.coe_compl UH).symm
      rw [← edgeBoundarySet_compl, hce]
      exact hexp UHᶜ hcompl_card
    let UH1 := UH.filter fun v ↦ #(rawUv Uraw v) = d + 1
    let UH2 := UH.filter fun v ↦ #(rawUv Uraw v) ≤ d
    have hUH_disj : Disjoint UH1 UH2 := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      have h1 := (Finset.mem_filter.mp hv1).2; have h2 := (Finset.mem_filter.mp hv2).2; omega
    have hUH_eq : UH = UH1 ∪ UH2 := by
      ext v; simp only [UH1, UH2, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hv ↦ by
        have hle' : #(rawUv Uraw v) ≤ d + 1 := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (rawUv Uraw v)
        rcases Nat.eq_or_lt_of_le hle' with h1 | h2
        · exact Or.inl ⟨hv, h1⟩
        · exact Or.inr ⟨hv, by omega⟩, fun h ↦ h.elim And.left And.left⟩
    have hUH_card : #UH = #UH1 + #UH2 := by rw [hUH_eq, Finset.card_union_of_disjoint hUH_disj]
    have hN_eq : N = #UH1 + #UH2 + #UHᶜ := by
      have hc : #UH + #UHᶜ = N := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    have hm1_le : #UH1 * (d + 2) ≤ #U := by
      have hsum_uh1 : ∑ v ∈ UH1, (1 + #(rawUv Uraw v)) = #UH1 * (d + 2) := by
        calc ∑ v ∈ UH1, (1 + #(rawUv Uraw v))
            = ∑ _v ∈ UH1, (d + 2) := Finset.sum_congr rfl fun v hv ↦ by
                have h := (Finset.mem_filter.mp hv).2; omega
          _ = #UH1 * (d + 2) := by rw [Finset.sum_const, smul_eq_mul]
      have h1 : ∑ v ∈ UH1, (1 + #(rawUv Uraw v)) ≤ #UH + ∑ v : Fin N, #(rawUv Uraw v) := by
        have hs1 : #UH1 ≤ #UH := Finset.card_le_card (Finset.filter_subset _ _)
        have hs2 : ∑ v ∈ UH1, #(rawUv Uraw v) ≤ ∑ v : Fin N, #(rawUv Uraw v) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]; omega
      omega
    have hNm1 : #U ≤ (N - #UH1) * (d + 2) := by
      have h2U : 2 * #U ≤ N * (d + 2) := hn ▸ hU
      have h1 : #UH1 ≤ N := by omega
      calc #U ≤ N * (d + 2) - #U := by omega
        _ ≤ N * (d + 2) - #UH1 * (d + 2) := Nat.sub_le_sub_left hm1_le _
        _ = (N - #UH1) * (d + 2) := (Nat.sub_mul N #UH1 (d + 2)).symm
    have hUH2_cut : (d₁ : ℝ) / 3 * (#UH2 : ℝ) ≤
        ∑ v ∈ UH2, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) := by
      calc (d₁ : ℝ) / 3 * (#UH2 : ℝ)
          = ∑ _v ∈ UH2, (d₁ : ℝ) / 3 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ v ∈ UH2, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) :=
            Finset.sum_le_sum fun v hv ↦
              block_cut_mem_rawUH_of_le_d hd38 hd₁ Uraw (Finset.mem_filter.mp hv).1
                (Finset.mem_filter.mp hv).2
    have hsum_split : ∑ v : Fin N, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) ≥
        ∑ v ∈ UH2, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
    have hNm1_eq : N - #UH1 = #UH2 + #UHᶜ := by omega
    have hNm1_nat : #U ≤ (#UH2 + #UHᶜ) * (d + 2) := hNm1_eq ▸ hNm1
    have hNm1_r : (#U : ℝ) ≤ ((#UH2 : ℝ) + (#UHᶜ : ℝ)) * ((d : ℝ) + 2) := by
      exact_mod_cast hNm1_nat
    have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
    have hstep1 : ((#U : ℝ) / ((d : ℝ) + 2)) ≤ (#UH2 : ℝ) + (#UHᶜ : ℝ) :=
      (div_le_iff₀ hd2_pos).mpr hNm1_r
    have hstep2 : (#U : ℝ) / 10 ≤ (d₁ : ℝ) / 3 * ((#U : ℝ) / ((d : ℝ) + 2)) := by
      have hid : (d₁ : ℝ) / 3 * ((#U : ℝ) / ((d : ℝ) + 2)) =
          ((d₁ : ℝ) / (3 * ((d : ℝ) + 2))) * (#U : ℝ) := by
        rw [div_mul_div_comm, div_mul_eq_mul_div]
      rw [hid, show (#U : ℝ) / 10 = (1 / 10 : ℝ) * (#U : ℝ) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hstep3 : (d₁ : ℝ) / 3 * ((#U : ℝ) / ((d : ℝ) + 2)) ≤
        (d₁ : ℝ) / 3 * ((#UH2 : ℝ) + (#UHᶜ : ℝ)) :=
      mul_le_mul_of_nonneg_left hstep1 (by positivity)
    push_cast; linarith

/-- **Local edge-expansion of `tightGraph`**: under the same structural assumptions on `H, d, d₁`,
for any `ε > 0` with `3 ≤ 2 * ε * d` and any `U : Finset (Fin n)` with `(#U : ℝ) ≤ ε * d / 3`,
`(1 - ε) * (d : ℝ) * (#U : ℝ) ≤`
`(((tightGraph H d d₁ n hn).edgeBoundarySet (U : Set (Fin n))).ncard : ℝ)`. -/
theorem tightGraph_local_expansion {N : ℕ} {H : SimpleGraph (Fin N)} [H.LocallyFinite]
    {d d₁ n : ℕ} (hn : n = N * (d + 2)) (hd38 : 38 ∣ d) (hle38 : 38 ≤ d)
    (hd₁ : d₁ = 10 * d / 19) (hreg : H.IsRegularOfDegree d₁)
    (hexp : ∀ U : Finset (Fin N), #U ≤ N / 2 →
      (d₁ : ℝ) / 3 * (#U : ℝ) ≤ ((H.edgeBoundarySet (U : Set (Fin N))).ncard : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hεd : (3 : ℝ) ≤ 2 * ε * (d : ℝ))
    (U : Finset (Fin n)) (hU : (#U : ℝ) ≤ ε * (d : ℝ) / 3) :
    (1 - ε) * (d : ℝ) * (#U : ℝ) ≤
      (((tightGraph H d d₁ n hn).edgeBoundarySet (U : Set (Fin n))).ncard : ℝ) := by
  classical
  by_cases hε1 : 1 ≤ ε
  · have hnonpos : (1 - ε) * (d : ℝ) * (#U : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    exact hnonpos.trans (Nat.cast_nonneg _)
  · push Not at hε1
    let Uraw : Finset (Fin N ⊕ (Fin N × Fin (d + 1))) :=
      U.map (tightVertexEquiv N d n hn).symm.toEmbedding
    have hU_card : #Uraw = #U := Finset.card_map _
    rw [tightGraph_ncard_edgeBoundarySet_eq H hn U]
    let UH := rawUH Uraw
    have h19 : 19 * d₁ = 10 * d := by obtain ⟨k, rfl⟩ := hd38; omega
    have h19r : (19 : ℝ) * (d₁ : ℝ) = 10 * (d : ℝ) := by exact_mod_cast h19
    have hle : d₁ ≤ d := by omega
    have hsplit_sum : #Uraw = #UH + ∑ v : Fin N, #(rawUv Uraw v) := card_raw_eq_sum Uraw
    have hUH_le : (#UH : ℝ) ≤ ε * (d : ℝ) / 3 := by
      have : #UH ≤ #U := by omega
      exact (Nat.cast_le.mpr this).trans hU
    have heH : (1 - ε) * (d₁ : ℝ) * (#UH : ℝ) ≤
        ((H.edgeBoundarySet (UH : Set (Fin N))).ncard : ℝ) := by
      by_cases hhexp : 2 / 3 ≤ ε ∧ #UH ≤ N / 2
      · have h1 := hexp UH hhexp.2
        have hcoeff : (1 - ε) * (d₁ : ℝ) ≤ (d₁ : ℝ) / 3 := by
          have : 0 ≤ (d₁ : ℝ) := Nat.cast_nonneg _; nlinarith [hhexp.1]
        exact (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)).trans h1
      · have hdet := ncard_edgeBoundarySet_ge_of_locallyFinite hreg UH
        have hd_pos : (0 : ℝ) < (d : ℝ) :=
          Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 38) hle38)
        have hcoeff : (1 - ε) * (d₁ : ℝ) ≤ (d₁ : ℝ) + 1 - (#UH : ℝ) := by
          nlinarith [h19r, hUH_le, mul_nonneg hε0.le hd_pos.le]
        exact (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)).trans_eq (by ring) |>.trans
          hdet
    have hterm_mem : ∀ v ∈ UH,
        (1 - ε) * ((d : ℝ) - (d₁ : ℝ)) + (1 - ε) * (d : ℝ) * (#(rawUv Uraw v) : ℝ) ≤
          (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) := by
      intro v hv
      obtain ⟨huv_le_U, hclique_r⟩ := blockCliqueCut_ge_real_of_le hU_card hU hε1 v
      have hcross_r :
          (d : ℝ) - (d₁ : ℝ) - (#(rawUv Uraw v) : ℝ) ≤ (blockCrossCut d d₁ Uraw v : ℝ) := by
        have hcross := blockCrossCut_of_mem hle Uraw hv
        by_cases hsub : #(rawUv Uraw v) ≤ d - d₁
        · have h1 : ((d - d₁ - #(rawUv Uraw v) : ℕ) : ℝ) ≤ (blockCrossCut d d₁ Uraw v : ℝ) := by
            exact_mod_cast hcross
          rwa [Nat.cast_sub hsub, Nat.cast_sub hle] at h1
        · have : ((d - d₁ : ℕ) : ℝ) < (#(rawUv Uraw v) : ℝ) := by
            exact_mod_cast (by omega : d - d₁ < #(rawUv Uraw v))
          rw [Nat.cast_sub hle] at this
          linarith [show (0 : ℝ) ≤ (blockCrossCut d d₁ Uraw v : ℝ) by positivity]
      have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - (d₁ : ℝ) := by rw [← Nat.cast_sub hle]; positivity
      have hdiff_le : (1 - ε) * ((d : ℝ) - (d₁ : ℝ)) ≤ (d : ℝ) - (d₁ : ℝ) := by nlinarith [hε0]
      have hquad : (1 - ε) * (d : ℝ) * (#(rawUv Uraw v) : ℝ) ≤
          (#(rawUv Uraw v) : ℝ) * ((d : ℝ) - (#(rawUv Uraw v) : ℝ)) - (#(rawUv Uraw v) : ℝ) := by
        have hfac : (d : ℝ) - 1 - (#(rawUv Uraw v) : ℝ) ≥ (1 - ε) * (d : ℝ) := by
          nlinarith [huv_le_U, hU, hεd]
        nlinarith [show (0 : ℝ) ≤ (#(rawUv Uraw v) : ℝ) by positivity]
      linarith
    have hterm_not_mem : ∀ v ∈ UHᶜ,
        (1 - ε) * (d : ℝ) * (#(rawUv Uraw v) : ℝ) ≤
          (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) := by
      intro v _
      obtain ⟨huv_le_U, hclique_r⟩ := blockCliqueCut_ge_real_of_le hU_card hU hε1 v
      have hquad : (1 - ε) * (d : ℝ) * (#(rawUv Uraw v) : ℝ) ≤
          (#(rawUv Uraw v) : ℝ) * ((d : ℝ) - (#(rawUv Uraw v) : ℝ)) := by
        have hfac : (d : ℝ) - (#(rawUv Uraw v) : ℝ) ≥ (1 - ε) * (d : ℝ) := by
          nlinarith [huv_le_U, hU, hεd]
        nlinarith [show (0 : ℝ) ≤ (#(rawUv Uraw v) : ℝ) by positivity]
      linarith [show (0 : ℝ) ≤ (blockCrossCut d d₁ Uraw v : ℝ) by positivity]
    have hsum_mem : (1 - ε) * ((d : ℝ) - (d₁ : ℝ)) * (#UH : ℝ) +
        ∑ v ∈ UH, (1 - ε) * (d : ℝ) * (#(rawUv Uraw v) : ℝ) ≤
        ∑ v ∈ UH, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) := by
      have h1 := Finset.sum_le_sum hterm_mem
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1; linarith
    have hsum_not_mem : ∑ v ∈ UHᶜ, (1 - ε) * (d : ℝ) * (#(rawUv Uraw v) : ℝ) ≤
        ∑ v ∈ UHᶜ, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) :=
      Finset.sum_le_sum hterm_not_mem
    have hsum_uv : ∑ v : Fin N, (1 - ε) * (d : ℝ) * (#(rawUv Uraw v) : ℝ) =
        (∑ v ∈ UH, (1 - ε) * (d : ℝ) * (#(rawUv Uraw v) : ℝ)) +
          ∑ v ∈ UHᶜ, (1 - ε) * (d : ℝ) * (#(rawUv Uraw v) : ℝ) :=
      (Finset.sum_add_sum_compl UH _).symm
    have hsum_cuts : ∑ v : Fin N, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) =
        (∑ v ∈ UH, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ)) +
          ∑ v ∈ UHᶜ, (blockCrossCut d d₁ Uraw v + blockCliqueCut d d₁ Uraw v : ℝ) :=
      (Finset.sum_add_sum_compl UH _).symm
    have hU_r : (#U : ℝ) = (#UH : ℝ) + ∑ v : Fin N, (#(rawUv Uraw v) : ℝ) := by
      rw [← hU_card, hsplit_sum]; push_cast; rfl
    have hid : (1 - ε) * (d : ℝ) * (#U : ℝ) =
        (1 - ε) * (d₁ : ℝ) * (#UH : ℝ) + (1 - ε) * ((d : ℝ) - (d₁ : ℝ)) * (#UH : ℝ) +
          ∑ v : Fin N, (1 - ε) * (d : ℝ) * (#(rawUv Uraw v) : ℝ) := by
      rw [← Finset.mul_sum, hU_r]; ring
    push_cast; linarith

end GlobalAndLocalExpansion

/-! ### 3. Connectivity of `tightGraph` -/

section Connectivity

private lemma edgeBoundarySet_empty_of_reachable {V : Type*} (G : SimpleGraph V) (x : V) :
    G.edgeBoundarySet {u : V | G.Reachable x u} = ∅ := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  rw [mem_edgeBoundarySet_mk]
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hadj (⟨hu, hv⟩ | ⟨hv, hu⟩)
  · exact hv (hu.trans hadj.reachable)
  · exact hu (hv.trans hadj.symm.reachable)

/-- Connectivity of `tightGraph` under `1 ≤ N`, `38 ∣ d`, `38 ≤ d`, `d₁ = 10 * d / 19`,
`H.IsRegularOfDegree d₁`, and `(d₁ / 3)`-edge-expansion of `H`. -/
theorem connected_tightGraph {N : ℕ} {H : SimpleGraph (Fin N)} [H.LocallyFinite]
    {d d₁ n : ℕ} (hn : n = N * (d + 2)) (hN : 1 ≤ N) (hd38 : 38 ∣ d) (hle38 : 38 ≤ d)
    (hd₁ : d₁ = 10 * d / 19) (hreg : H.IsRegularOfDegree d₁)
    (hexp : ∀ U : Finset (Fin N), #U ≤ N / 2 →
      (d₁ : ℝ) / 3 * (#U : ℝ) ≤ ((H.edgeBoundarySet (U : Set (Fin N))).ncard : ℝ)) :
    (tightGraph H d d₁ n hn).Connected := by
  classical
  have hn_pos : 0 < n := by rw [hn]; exact Nat.mul_pos hN (by omega)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  refine Connected.mk fun x y ↦ ?_
  by_contra hnot
  let G := tightGraph H d d₁ n hn
  let C : Finset (Fin n) := Finset.univ.filter fun u ↦ G.Reachable x u
  have hxC : x ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl x⟩
  have hyC : y ∉ C := fun hy ↦ hnot (Finset.mem_filter.mp hy).2
  have hC_coe : (C : Set (Fin n)) = {u : Fin n | G.Reachable x u} := by ext u; simp [C]
  have hbd_empty : G.edgeBoundarySet (C : Set (Fin n)) = ∅ := by
    rw [hC_coe]; exact edgeBoundarySet_empty_of_reachable G x
  let U : Finset (Fin n) := if 2 * #C ≤ n then C else Cᶜ
  have hU_le : 2 * #U ≤ n := by
    dsimp only [U]; split_ifs with h
    · exact h
    · rw [Finset.card_compl, Fintype.card_fin]; omega
  have hU_pos : 1 ≤ #U := by
    dsimp only [U]; split_ifs
    · exact Finset.card_pos.mpr ⟨x, hxC⟩
    · exact Finset.card_pos.mpr ⟨y, Finset.mem_compl.mpr hyC⟩
  have hbd_U : (G.edgeBoundarySet (U : Set (Fin n))).ncard = 0 := by
    dsimp only [U]; split_ifs
    · simp [hbd_empty]
    · rw [Finset.coe_compl, edgeBoundarySet_compl]; simp [hbd_empty]
  have hex := tightGraph_global_expansion hn hd38 hle38 hd₁ hreg hexp U hU_le
  rw [hbd_U, Nat.cast_zero] at hex
  have hU_r : (1 : ℝ) ≤ (#U : ℝ) := by exact_mod_cast hU_pos
  linarith

end Connectivity

end Papers.arxiv_2409_14398
