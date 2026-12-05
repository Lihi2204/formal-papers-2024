module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Benjamin Gunby,
   Xiaoyu He, Dhruv Mubayi, Andrew Suk, Jacques Verstraëte, "On Off-Diagonal Hypergraph Ramsey
   Numbers", arXiv:2404.02021, https://arxiv.org/abs/2404.02021, DOI:
   https://doi.org/10.1093/imrn/rnaf122. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02021.SteppingUpBase
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Avoiding Red Copies of a Pseudorandom Linear Triple System

This module formalizes Section 3.2 of the stepping-up argument (`main.tex:703-810`) for
`Papers.arxiv_2404_02021.SteppingUp`, using only standard Lean axioms:

- `SteppingPartition` and `steppingPartition_extend`: iterative maximal partition
  $\mathcal{P}_t : V' = A_1 \cup \dots \cup A_r \cup S_t \cup B_s \cup \dots \cup B_1$ satisfying
  Properties (1)–(6) of `main.tex:707-730`.
- `not_embeds_red_steppingUpColoring`: for `k` sufficiently large, `F` satisfying
  `IsPseudorandomLinearTripleSystem k F`, and `G` satisfying the sparsity condition of Lemma 3.2,
  `steppingUpColoring G` contains no red copy of `F`.
-/

namespace Papers.arxiv_2404_02021

open Finset TauCeti.UniformHypergraph

public section

private lemma isPseudorandomLinearTripleSystem_mapEquiv {k : ℕ}
    {F : TauCeti.UniformHypergraph 3 (Fin k)} (hF : IsPseudorandomLinearTripleSystem k F)
    (σ : Fin k ≃ Fin k) : IsPseudorandomLinearTripleSystem k (F.mapEquiv σ) := by
  rw [isPseudorandomLinearTripleSystem_iff] at hF ⊢
  rcases hF with ⟨hlin, h1, h2, h3⟩
  have map_inter : ∀ (e S : Finset (Fin k)),
      #((e.map σ.toEmbedding) ∩ S) = #(e ∩ (S.map σ.symm.toEmbedding)) := by
    intro e S
    conv_rhs => rw [← Finset.card_map σ.toEmbedding]
    congr 1; ext x
    simp only [Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ⟨ha, σ a, hx, by simp⟩, rfl⟩
    · rintro ⟨a, ⟨ha, b, hb, hba⟩, rfl⟩
      have hσ : σ a = b := by rw [← hba, σ.apply_symm_apply]
      exact ⟨⟨a, ha, rfl⟩, hσ ▸ hb⟩
  refine ⟨hlin.mapEquiv σ, ?_, ?_, ?_⟩
  · intro S hS
    let S₀ := S.map σ.symm.toEmbedding
    have hS₀ : #S₀ = #S := Finset.card_map _
    obtain ⟨e, heF, heS⟩ := h1 S₀ (hS₀ ▸ hS)
    refine ⟨e.map σ.toEmbedding, (map_mem_mapEquiv_edges_iff).mpr heF, fun x hx ↦ ?_⟩
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp (heS ha) with ⟨b, hb, hba⟩
    simpa [← hba] using hb
  · intro S T hST hunion hS hT
    let S₀ := S.map σ.symm.toEmbedding; let T₀ := T.map σ.symm.toEmbedding
    have hST₀ : Disjoint S₀ T₀ := Finset.disjoint_left.mpr fun a ha hb ↦ by
      rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨y, hy, hyx⟩
      exact Finset.disjoint_left.mp hST hx ((σ.symm.injective hyx) ▸ hy)
    have hu₀ : #(S₀ ∪ T₀) = #(S ∪ T) := by
      rw [Finset.card_union_of_disjoint hST₀, Finset.card_union_of_disjoint hST,
        Finset.card_map, Finset.card_map]
    obtain ⟨e, heF, heS, heT⟩ := h2 S₀ T₀ hST₀ (hu₀ ▸ hunion)
      (by rwa [Finset.card_map]) (by rwa [Finset.card_map])
    exact ⟨e.map σ.toEmbedding, (map_mem_mapEquiv_edges_iff).mpr heF,
      by rwa [map_inter], by rwa [map_inter]⟩
  · intro t A S hAS hAdisj hS hA hT
    let A₀ : Fin t → Finset (Fin k) := fun i ↦ (A i).map σ.symm.toEmbedding
    let S₀ := S.map σ.symm.toEmbedding
    have hAS₀ : ∀ i, Disjoint (A₀ i) S₀ := fun i ↦ Finset.disjoint_left.mpr fun a ha hb ↦ by
      rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨y, hy, hyx⟩
      exact Finset.disjoint_left.mp (hAS i) hx ((σ.symm.injective hyx) ▸ hy)
    have hAdisj₀ : ∀ i j, i ≠ j → Disjoint (A₀ i) (A₀ j) := fun i j hij ↦
      Finset.disjoint_left.mpr fun a ha hb ↦ by
        rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_map.mp hb with ⟨y, hy, hyx⟩
        exact Finset.disjoint_left.mp (hAdisj i j hij) hx ((σ.symm.injective hyx) ▸ hy)
    have hbiU : #((Finset.univ : Finset (Fin t)).biUnion A₀) =
        #((Finset.univ : Finset (Fin t)).biUnion A) := by
      rw [Finset.card_biUnion fun i _ j _ hij ↦ hAdisj₀ i j hij,
        Finset.card_biUnion fun i _ j _ hij ↦ hAdisj i j hij]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.card_map _
    have h3₀ := h3 t A₀ S₀ hAS₀ hAdisj₀ (by rwa [Finset.card_map])
      (fun i ↦ by simpa [A₀, Finset.card_map] using hA i) (hbiU ▸ hT)
    have hsum_eq : ∑ i : Fin t, ∑ j : Fin t, (#(A₀ i) : ℝ) * (#(A₀ j) : ℝ) =
        ∑ i : Fin t, ∑ j : Fin t, (#(A i) : ℝ) * (#(A j) : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [A₀, Finset.card_map]
    rw [Finset.card_map, hsum_eq] at h3₀
    refine h3₀.trans ?_
    exact_mod_cast Finset.card_le_card_of_injOn (fun (e : Finset (Fin k)) ↦ e.map σ.toEmbedding)
      (fun e he ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
        rcases he with ⟨heF, heS, i, j, hij, hei, hej⟩
        exact ⟨(map_mem_mapEquiv_edges_iff).mpr heF, by rwa [map_inter], i, j, hij,
          by rwa [map_inter], by rwa [map_inter]⟩)
      (fun e₁ _ e₂ _ h ↦ Finset.map_injective σ.toEmbedding h)

private lemma card_fin_filter_lt {k w : ℕ} (hw : w ≤ k) :
    #(Finset.univ.filter fun x : Fin k ↦ x.1 < w) = w := by
  have hbij : #(Finset.univ.filter fun x : Fin k ↦ x.1 < w) = #(Finset.range w) :=
    Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      (fun x _ y _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hw⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
  rw [hbij, Finset.card_range]

private lemma card_fin_filter_gt {k w' : ℕ} (hw' : w' < k) :
    #(Finset.univ.filter fun x : Fin k ↦ w' < x.1) = k - 1 - w' := by
  have hbij : #(Finset.univ.filter fun x : Fin k ↦ w' < x.1) = #(Finset.Ioc w' (k - 1)) :=
    Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hx).2, by have := x.2; omega⟩)
      (fun x _ y _ h ↦ Fin.ext h)
      (fun n hn ↦ let h := Finset.mem_Ioc.mp hn
        ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, rfl⟩)
  rw [hbij, Nat.card_Ioc]

private lemma card_fin_filter_Icc {k a b : ℕ} (_hab : a ≤ b) (hb : b < k) :
    #(Finset.univ.filter fun x : Fin k ↦ a ≤ x.1 ∧ x.1 ≤ b) = b + 1 - a := by
  have hbij : #(Finset.univ.filter fun x : Fin k ↦ a ≤ x.1 ∧ x.1 ≤ b) = #(Finset.Icc a b) :=
    Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hx).2)
      (fun x _ y _ h ↦ Fin.ext h)
      (fun n hn ↦ let h := Finset.mem_Icc.mp hn
        ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
  rw [hbij, Nat.card_Icc]

private structure SteppingPartition (k m : ℕ) (v : Fin k → Fin (2 ^ m)) where
  r : ℕ
  s : ℕ
  w : ℕ
  w' : ℕ
  hw : w ≤ w'
  hw' : w' < k
  A : Fin r → Finset (Fin k)
  B : Fin s → Finset (Fin k)
  δA : Fin r → ℕ
  δB : Fin s → ℕ
  hAne : ∀ i, (A i).Nonempty
  hBne : ∀ j, (B j).Nonempty
  hA_le : ∀ i, (#(A i) : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ)
  hB_le : ∀ j, (#(B j) : ℝ) ≤ (Real.log (k : ℝ)) ^ 2
  hS_gt : (k : ℝ) / 4 < (w' + 1 - w : ℝ)
  hA_union_lt : (w : ℝ) < (k : ℝ) / 4
  hB_union_lt : (k - 1 - w' : ℝ) < (k : ℝ) ^ ((3 : ℝ) / 4)
  hAcov : Finset.univ.biUnion A = Finset.univ.filter fun x : Fin k ↦ x.1 < w
  hBcov : Finset.univ.biUnion B = Finset.univ.filter fun x : Fin k ↦ w' < x.1
  hAdisj : ∀ i₁ i₂, i₁ < i₂ → ∀ x ∈ A i₁, ∀ y ∈ A i₂, x < y
  hBdisj : ∀ j₁ j₂, j₁ < j₂ → ∀ x ∈ B j₂, ∀ y ∈ B j₁, x < y
  hδA_anti : StrictAnti δA
  hδB_anti : StrictAnti δB
  hδA_cross : ∀ i₁ i₂, i₁ < i₂ → ∀ x ∈ A i₁, ∀ y ∈ A i₂, stepDelta (v x) (v y) = δA i₁
  hδA_S : ∀ i, ∀ x ∈ A i, ∀ y : Fin k, w ≤ y.1 → y.1 ≤ w' → stepDelta (v x) (v y) = δA i
  hδB_cross : ∀ j₁ j₂, j₁ < j₂ → ∀ x ∈ B j₂, ∀ y ∈ B j₁, stepDelta (v x) (v y) = δB j₁
  hδB_S : ∀ j, ∀ x : Fin k, w ≤ x.1 → x.1 ≤ w' → ∀ y ∈ B j, stepDelta (v x) (v y) = δB j

private lemma steppingPartition_r_add_s_le {k m : ℕ} {v : Fin k → Fin (2 ^ m)}
    (st : SteppingPartition k m v) : st.r + st.s ≤ 2 * k := by
  let fA : Fin st.r → Fin k := fun i ↦ (st.hAne i).choose
  have hfA : StrictMono fA := fun i₁ i₂ hij ↦
    st.hAdisj i₁ i₂ hij _ (st.hAne i₁).choose_spec _ (st.hAne i₂).choose_spec
  let fB : Fin st.s → Fin k := fun j ↦ (st.hBne j).choose
  have hfB : StrictAnti fB := fun j₁ j₂ hij ↦
    st.hBdisj j₁ j₂ hij _ (st.hBne j₂).choose_spec _ (st.hBne j₁).choose_spec
  have hr := Fintype.card_le_of_injective fA hfA.injective
  have hs := Fintype.card_le_of_injective fB hfB.injective
  simp only [Fintype.card_fin] at hr hs; omega

private lemma steppingPartition_extend {k m : ℕ} {v : Fin k → Fin (2 ^ m)} (hv : StrictMono v)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {F' : TauCeti.UniformHypergraph 3 (Fin k)} (hF' : IsPseudorandomLinearTripleSystem k F')
    (hF'_red : F'.IsHom ((Kn3 (2 ^ m)).colorClass (steppingUpColoring G) false) v)
    (hk100 : 100 ≤ k) (hrem : (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) / 2)
    (st : SteppingPartition k m v)
    (hA_room : (st.w : ℝ) < (k : ℝ) / 4 - (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ))
    (hB_room : (k - 1 - st.w' : ℝ) < (k : ℝ) ^ ((3 : ℝ) / 4) - (Real.log (k : ℝ)) ^ 2) :
    ∃ st' : SteppingPartition k m v, st'.r + st'.s = st.r + st.s + 1 := by
  obtain ⟨_, _, hF2, _⟩ := (isPseudorandomLinearTripleSystem_iff k F').mp hF'
  have hS_ge2 : 2 ≤ st.w' + 1 - st.w := by
    have h4 : (2 : ℝ) ≤ (k : ℝ) / 4 := by
      have : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
      linarith
    have h1 : st.w ≤ st.w' + 1 := by have := st.hw; omega
    have hgt : (2 : ℝ) < ((st.w' + 1 - st.w : ℕ) : ℝ) := by
      push_cast [h1]; linarith [st.hS_gt]
    have hnat : 2 < st.w' + 1 - st.w := by exact_mod_cast hgt
    exact hnat.le
  have hw_lt : st.w < st.w' := by omega
  let IcoS := Finset.Ico st.w st.w'
  have hIco_ne : IcoS.Nonempty := ⟨st.w, Finset.mem_Ico.mpr ⟨le_rfl, hw_lt⟩⟩
  obtain ⟨z, hz_mem, hz_max⟩ := Finset.exists_max_image IcoS
    (fun l ↦ if hl : l + 1 < k then stepDelta (v ⟨l, by omega⟩) (v ⟨l + 1, hl⟩) else 0)
    hIco_ne
  obtain ⟨hwz, hzw'⟩ := Finset.mem_Ico.mp hz_mem
  have hz1 : z + 1 < k := by have := st.hw'; omega
  let δz := stepDelta (v ⟨z, by omega⟩) (v ⟨z + 1, hz1⟩)
  have hz_max' : ∀ l, st.w ≤ l → l < st.w' →
      ∀ (hl1 : l < k) (hl2 : l + 1 < k), stepDelta (v ⟨l, hl1⟩) (v ⟨l + 1, hl2⟩) ≤ δz :=
    fun l hl1 hl2 _ hl2' ↦ by
      have hle := hz_max l (Finset.mem_Ico.mpr ⟨hl1, hl2⟩)
      simpa [δz, hz1, hl2'] using hle
  let T : Finset (Fin k) := Finset.univ.filter fun x ↦ st.w ≤ x.1 ∧ x.1 ≤ z
  let S : Finset (Fin k) := Finset.univ.filter fun x ↦ z + 1 ≤ x.1 ∧ x.1 ≤ st.w'
  have hTne : T.Nonempty :=
    ⟨⟨st.w, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hwz⟩⟩
  have hSne : S.Nonempty :=
    ⟨⟨st.w', st.hw'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw', le_rfl⟩⟩
  have hTcard : #T = z + 1 - st.w := card_fin_filter_Icc hwz (by omega)
  have hScard : #S = st.w' - z :=
    (card_fin_filter_Icc hzw' st.hw').trans (by omega)
  have hST_disj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦ by
    have h1 := (Finset.mem_filter.mp hxS).2.1
    have h2 := (Finset.mem_filter.mp hxT).2.2
    omega
  have hST_union : S ∪ T = Finset.univ.filter fun x : Fin k ↦ st.w ≤ x.1 ∧ x.1 ≤ st.w' := by
    ext x; simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hST_card : #(S ∪ T) = st.w' + 1 - st.w := by
    rw [hST_union]; exact card_fin_filter_Icc st.hw st.hw'
  have h_either : (#T : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ) ∨
      (#S : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by
    by_contra hboth; push Not at hboth
    have hunion_gt : (k : ℝ) / 4 < (#(S ∪ T) : ℝ) := by
      have : (#(S ∪ T) : ℝ) = (st.w' + 1 - st.w : ℝ) := by
        rw [hST_card]
        have h1 : st.w ≤ st.w' + 1 := by omega
        push_cast [h1]; ring
      linarith [st.hS_gt]
    obtain ⟨e, heF, heS, heT⟩ := hF2 S T hST_disj hunion_gt hboth.2 hboth.1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp heS
    obtain ⟨y₁, y₂, hyne, hy⟩ := Finset.card_eq_two.mp heT
    wlog hy12 : y₁ < y₂ generalizing y₁ y₂
    · exact this y₂ y₁ hyne.symm (by rwa [Finset.pair_comm])
        (lt_of_le_of_ne (not_lt.mp hy12) hyne.symm)
    have hxmem : x ∈ e ∩ S := by rw [hx]; exact Finset.mem_singleton_self _
    have hy1mem : y₁ ∈ e ∩ T := by rw [hy]; simp
    have hy2mem : y₂ ∈ e ∩ T := by rw [hy]; simp
    have hxS := (Finset.mem_inter.mp hxmem).2
    have hy1T := (Finset.mem_inter.mp hy1mem).2
    have hy2T := (Finset.mem_inter.mp hy2mem).2
    have hy12_lt : y₁ < y₂ := hy12
    have hy2x_lt : y₂ < x := Fin.lt_def.mpr (by
      have h1 := (Finset.mem_filter.mp hy2T).2.2
      have h2 := (Finset.mem_filter.mp hxS).2.1; omega)
    have he_eq : e = {y₁, y₂, x} := by
      have hsub : {y₁, y₂, x} ⊆ e := fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact (Finset.mem_inter.mp hy1mem).1
        · exact (Finset.mem_inter.mp hy2mem).1
        · exact (Finset.mem_inter.mp hxmem).1
      have hcard3 : ({y₁, y₂, x} : Finset (Fin k)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hy2x_lt.ne]
        simp [hy12_lt.ne, (hy12_lt.trans hy2x_lt).ne]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [F'.edge_card e heF, hcard3])).symm
    have hd1_le : stepDelta (v y₁) (v y₂) ≤ δz := by
      rw [show v y₁ = v ⟨y₁.1, y₁.2⟩ from rfl, show v y₂ = v ⟨y₂.1, y₂.2⟩ from rfl,
        stepDelta_fin_eq_sup v hv hy12_lt y₂.2, Finset.sup_le_iff]
      intro l hl; have hl' := (Finset.mem_filter.mp hl).2
      have := (Finset.mem_filter.mp hy1T).2.1
      have := (Finset.mem_filter.mp hy2T).2.2
      exact hz_max' l.1 (by omega) (by omega) _ _
    have hd2_eq : stepDelta (v y₂) (v x) = δz := by
      rw [show v y₂ = v ⟨y₂.1, y₂.2⟩ from rfl, show v x = v ⟨x.1, x.2⟩ from rfl,
        stepDelta_fin_eq_sup v hv hy2x_lt x.2]
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro l hl; have hl' := (Finset.mem_filter.mp hl).2
        have := (Finset.mem_filter.mp hy2T).2.1
        have := (Finset.mem_filter.mp hxS).2.2
        exact hz_max' l.1 (by omega) (by omega) _ _
      · have h1 := (Finset.mem_filter.mp hy2T).2.2
        have h2 := (Finset.mem_filter.mp hxS).2.1
        let z' : Fin (k - 1) := ⟨z, by have := st.hw'; omega⟩
        exact Finset.le_sup
          (s := Finset.univ.filter fun l : Fin (k - 1) ↦ y₂.1 ≤ l.1 ∧ l.1 < x.1)
          (f := fun l : Fin (k - 1) ↦
            stepDelta (v ⟨l.1, by omega⟩) (v ⟨l.1 + 1, by omega⟩))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ z', h1,
            Nat.lt_of_lt_of_le (Nat.lt_succ_self z) h2⟩)
    have hd_ne := stepDelta_ne_of_lt (hv hy12_lt) (hv hy2x_lt)
    have hblue := steppingUpColoring_triple_eq_true_of_lt G (hv hy12_lt) (hv hy2x_lt)
      (lt_of_le_of_ne (hd2_eq ▸ hd1_le) hd_ne)
    have hred := (mem_edges_colorClass_iff.mp ((isHom_iff.mp hF'_red) e heF)).2
    have himg : e.image v = {v y₁, v y₂, v x} := by
      rw [he_eq]; simp [Finset.image_insert, Finset.image_singleton]
    rw [himg] at hred; rw [hred] at hblue; contradiction
  have hS_new_gt : ∀ w₁ w₂ : ℕ, (w₁ : ℝ) < (k : ℝ) / 4 →
      (k - 1 - w₂ : ℝ) < (k : ℝ) ^ ((3 : ℝ) / 4) →
      w₁ ≤ w₂ → w₂ < k → (k : ℝ) / 4 < (w₂ + 1 - w₁ : ℝ) := by
    intro w₁ w₂ hw₁ hw₂ _hw12 _hw2k
    have hsum_cast : (w₂ + 1 - w₁ : ℝ) = (k : ℝ) - (w₁ : ℝ) - (k - 1 - w₂ : ℝ) := by ring
    linarith [hrem]
  have hA_lt_w : ∀ (i : Fin st.r) (y : Fin k), y ∈ st.A i → y.1 < st.w := fun i y hy ↦ by
    have hcov : y ∈ Finset.univ.filter (fun x : Fin k ↦ x.1 < st.w) :=
      st.hAcov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hy⟩
    exact (Finset.mem_filter.mp hcov).2
  have hB_gt_w' : ∀ (j : Fin st.s) (y : Fin k), y ∈ st.B j → st.w' < y.1 := fun j y hy ↦ by
    have hcov : y ∈ Finset.univ.filter (fun x : Fin k ↦ st.w' < x.1) :=
      st.hBcov ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩
    exact (Finset.mem_filter.mp hcov).2
  rcases h_either with hT_le | hS_le
  · have hA_new : ((z + 1 : ℕ) : ℝ) < (k : ℝ) / 4 := by
      have hcast : ((z + 1 : ℕ) : ℝ) = (st.w : ℝ) + (#T : ℝ) := by
        rw [hTcard]; have : st.w ≤ z + 1 := by omega
        push_cast [this]; ring
      linarith
    have hB_new : (k - 1 - st.w' : ℝ) < (k : ℝ) ^ ((3 : ℝ) / 4) := st.hB_union_lt
    have hS_new := hS_new_gt (z + 1) st.w' hA_new hB_new hzw' st.hw'
    have h_step_T : ∀ y : Fin k, st.w ≤ y.1 → y.1 ≤ z → ∀ x : Fin k, z + 1 ≤ x.1 → x.1 ≤ st.w' →
        stepDelta (v y) (v x) = δz := by
      intro y hy1 hy2 x hx1 hx2
      have hyx : y < x := Fin.mk_lt_mk.mpr (by omega)
      rw [show v y = v ⟨y.1, y.2⟩ from rfl, show v x = v ⟨x.1, x.2⟩ from rfl,
        stepDelta_fin_eq_sup v hv hyx x.2]
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro l hl; have hl' := (Finset.mem_filter.mp hl).2
        exact hz_max' l.1 (by omega) (by omega) _ _
      · let z' : Fin (k - 1) := ⟨z, by have := st.hw'; omega⟩
        exact Finset.le_sup
          (s := Finset.univ.filter fun l : Fin (k - 1) ↦ y.1 ≤ l.1 ∧ l.1 < x.1)
          (f := fun l : Fin (k - 1) ↦
            stepDelta (v ⟨l.1, by omega⟩) (v ⟨l.1 + 1, by omega⟩))
          (Finset.mem_filter.mpr
            ⟨Finset.mem_univ z', hy2, Nat.lt_of_lt_of_le (Nat.lt_succ_self z) hx1⟩)
    let A' : Fin (st.r + 1) → Finset (Fin k) :=
      fun i ↦ if hi : i.1 < st.r then st.A ⟨i.1, hi⟩ else T
    let δA' : Fin (st.r + 1) → ℕ := fun i ↦ if hi : i.1 < st.r then st.δA ⟨i.1, hi⟩ else δz
    have hδA_gt : ∀ i : Fin st.r, δz < st.δA i := fun i ↦ by
      obtain ⟨x, hx⟩ := st.hAne i
      have hzk : z < k := by have := st.hw'; omega
      have h1 := st.hδA_S i x hx ⟨z, hzk⟩ hwz hzw'.le
      have h2 := st.hδA_S i x hx ⟨z + 1, hz1⟩ (hwz.trans (Nat.le_succ z)) hzw'
      have hx_lt_z : x < ⟨z, hzk⟩ := Fin.mk_lt_mk.mpr (by have := hA_lt_w i x hx; omega)
      have hz_lt_z1 : (⟨z, hzk⟩ : Fin k) < ⟨z + 1, hz1⟩ := Fin.mk_lt_mk.mpr (by omega)
      have hmax := stepDelta_eq_max_of_lt (hv hx_lt_z) (hv hz_lt_z1)
      have hne := stepDelta_ne_of_lt (hv hx_lt_z) (hv hz_lt_z1)
      rw [h1, h2] at hmax; rw [h1] at hne
      change st.δA i ≠ δz at hne
      exact lt_of_le_of_ne (hmax ▸ le_max_right _ _) hne.symm
    refine ⟨{
      r := st.r + 1, s := st.s, w := z + 1, w' := st.w', hw := hzw', hw' := st.hw'
      A := A', B := st.B, δA := δA', δB := st.δB
      hAne := fun i ↦ by dsimp [A']; split_ifs <;> [exact st.hAne _; exact hTne]
      hBne := st.hBne
      hA_le := fun i ↦ by dsimp [A']; split_ifs <;> [exact st.hA_le _; exact hT_le]
      hB_le := st.hB_le, hS_gt := hS_new, hA_union_lt := hA_new, hB_union_lt := hB_new
      hAcov := by
        ext x; simp only [A', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, T]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hir : i.1 < st.r
          · simp only [hir, ↓reduceDIte] at hi
            have := hA_lt_w ⟨i.1, hir⟩ x hi; omega
          · simp only [hir, ↓reduceDIte] at hi
            exact (Finset.mem_filter.mp hi).2.2.trans_lt (Nat.lt_succ_self z)
        · intro hx
          by_cases hxw : x.1 < st.w
          · have hx_cov : x ∈ Finset.univ.biUnion st.A :=
              st.hAcov.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx_cov
            refine ⟨⟨i.1, by omega⟩, ?_⟩
            simp only [i.2, ↓reduceDIte]; exact hi
          · refine ⟨⟨st.r, by omega⟩, ?_⟩
            simp only [lt_irrefl, ↓reduceDIte]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      hBcov := st.hBcov
      hAdisj := fun i₁ i₂ hij x hx y hy ↦ by
        dsimp [A'] at hx hy
        by_cases h1 : i₁.1 < st.r <;> by_cases h2 : i₂.1 < st.r
        · simp only [h1, ↓reduceDIte] at hx; simp only [h2, ↓reduceDIte] at hy
          exact st.hAdisj ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ hij x hx y hy
        · simp only [h1, ↓reduceDIte] at hx; simp only [h2, ↓reduceDIte] at hy
          have hxw := hA_lt_w ⟨i₁.1, h1⟩ x hx
          exact Fin.mk_lt_mk.mpr (by have := (Finset.mem_filter.mp hy).2.1; omega)
        · omega
        · omega
      hBdisj := st.hBdisj
      hδA_anti := fun a b hab ↦ by
        dsimp [δA']
        by_cases ha : a.1 < st.r <;> by_cases hb : b.1 < st.r
        · simp only [ha, hb, ↓reduceDIte]; exact st.hδA_anti hab
        · simp only [ha, hb, ↓reduceDIte]; exact hδA_gt ⟨a.1, ha⟩
        · omega
        · omega
      hδB_anti := st.hδB_anti
      hδA_cross := fun i₁ i₂ hij x hx y hy ↦ by
        dsimp [A', δA'] at hx hy ⊢
        by_cases h1 : i₁.1 < st.r <;> by_cases h2 : i₂.1 < st.r
        · simp only [h1, ↓reduceDIte] at hx ⊢; simp only [h2, ↓reduceDIte] at hy
          exact st.hδA_cross ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ hij x hx y hy
        · simp only [h1, ↓reduceDIte] at hx ⊢; simp only [h2, ↓reduceDIte] at hy
          exact st.hδA_S ⟨i₁.1, h1⟩ x hx y (Finset.mem_filter.mp hy).2.1
            ((Finset.mem_filter.mp hy).2.2.trans hzw'.le)
        · omega
        · omega
      hδA_S := fun i x hx y hy1 hy2 ↦ by
        dsimp [A', δA'] at hx ⊢
        by_cases hi : i.1 < st.r
        · simp only [hi, ↓reduceDIte] at hx ⊢
          exact st.hδA_S ⟨i.1, hi⟩ x hx y (by omega) hy2
        · simp only [hi, ↓reduceDIte] at hx ⊢
          exact h_step_T x (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2 y hy1 hy2
      hδB_cross := st.hδB_cross
      hδB_S := fun j x hx1 hx2 y hy ↦ st.hδB_S j x (by omega) hx2 y hy
    }, by dsimp; omega⟩
  · have hA_new : (st.w : ℝ) < (k : ℝ) / 4 := st.hA_union_lt
    have hB_new : (k - 1 - z : ℝ) < (k : ℝ) ^ ((3 : ℝ) / 4) := by
      have hcast : (k - 1 - z : ℝ) = (k - 1 - st.w' : ℝ) + (#S : ℝ) := by
        rw [hScard]; have : st.w' ≤ k - 1 := by have := st.hw'; omega
        have : z ≤ st.w' := hzw'.le
        push_cast [this, ‹st.w' ≤ k - 1›]; ring
      linarith
    have hS_new := hS_new_gt st.w z hA_new hB_new hwz (by have := st.hw'; omega)
    have h_step_S : ∀ x : Fin k, st.w ≤ x.1 → x.1 ≤ z → ∀ y : Fin k, z + 1 ≤ y.1 → y.1 ≤ st.w' →
        stepDelta (v x) (v y) = δz := fun x hx1 hx2 y hy1 hy2 ↦ by
      have hxy : x < y := Fin.mk_lt_mk.mpr (by omega)
      rw [show v x = v ⟨x.1, x.2⟩ from rfl, show v y = v ⟨y.1, y.2⟩ from rfl,
        stepDelta_fin_eq_sup v hv hxy y.2]
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro l hl; have hl' := (Finset.mem_filter.mp hl).2
        exact hz_max' l.1 (by omega) (by omega) _ _
      · let z' : Fin (k - 1) := ⟨z, by have := st.hw'; omega⟩
        exact Finset.le_sup
          (s := Finset.univ.filter fun l : Fin (k - 1) ↦ x.1 ≤ l.1 ∧ l.1 < y.1)
          (f := fun l : Fin (k - 1) ↦
            stepDelta (v ⟨l.1, by omega⟩) (v ⟨l.1 + 1, by omega⟩))
          (Finset.mem_filter.mpr
            ⟨Finset.mem_univ z', hx2, Nat.lt_of_lt_of_le (Nat.lt_succ_self z) hy1⟩)
    let B' : Fin (st.s + 1) → Finset (Fin k) :=
      fun j ↦ if hj : j.1 < st.s then st.B ⟨j.1, hj⟩ else S
    let δB' : Fin (st.s + 1) → ℕ := fun j ↦ if hj : j.1 < st.s then st.δB ⟨j.1, hj⟩ else δz
    have hδB_gt : ∀ j : Fin st.s, δz < st.δB j := fun j ↦ by
      obtain ⟨y, hy⟩ := st.hBne j
      have hzk : z < k := by have := st.hw'; omega
      have h1 := st.hδB_S j ⟨z, hzk⟩ hwz hzw'.le y hy
      have h2 := st.hδB_S j ⟨z + 1, hz1⟩ (hwz.trans (Nat.le_succ z)) hzw' y hy
      have hz1_lt_y : (⟨z + 1, hz1⟩ : Fin k) < y :=
        Fin.mk_lt_mk.mpr (by have := hB_gt_w' j y hy; omega)
      have hz_lt_z1 : (⟨z, hzk⟩ : Fin k) < ⟨z + 1, hz1⟩ := Fin.mk_lt_mk.mpr (by omega)
      have hmax := stepDelta_eq_max_of_lt (hv hz_lt_z1) (hv hz1_lt_y)
      have hne := stepDelta_ne_of_lt (hv hz_lt_z1) (hv hz1_lt_y)
      rw [h1, h2] at hmax; rw [h2] at hne
      change δz ≠ st.δB j at hne
      exact lt_of_le_of_ne (hmax ▸ le_max_left _ _) hne
    refine ⟨{
      r := st.r, s := st.s + 1, w := st.w, w' := z, hw := hwz, hw' := by have := st.hw'; omega
      A := st.A, B := B', δA := st.δA, δB := δB'
      hAne := st.hAne
      hBne := fun j ↦ by dsimp [B']; split_ifs <;> [exact st.hBne _; exact hSne]
      hA_le := st.hA_le
      hB_le := fun j ↦ by dsimp [B']; split_ifs <;> [exact st.hB_le _; exact hS_le]
      hS_gt := hS_new, hA_union_lt := hA_new, hB_union_lt := hB_new
      hAcov := st.hAcov
      hBcov := by
        ext x; simp only [B', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, S]
        constructor
        · rintro ⟨j, hj⟩
          by_cases hjs : j.1 < st.s
          · simp only [hjs, ↓reduceDIte] at hj
            have := hB_gt_w' ⟨j.1, hjs⟩ x hj; omega
          · simp only [hjs, ↓reduceDIte] at hj
            exact Nat.lt_of_lt_of_le (Nat.lt_succ_self z) (Finset.mem_filter.mp hj).2.1
        · intro hx
          by_cases hxw' : st.w' < x.1
          · have hx_cov : x ∈ Finset.univ.biUnion st.B :=
              st.hBcov.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw'⟩
            obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx_cov
            refine ⟨⟨j.1, by omega⟩, ?_⟩
            simp only [j.2, ↓reduceDIte]; exact hj
          · refine ⟨⟨st.s, by omega⟩, ?_⟩
            simp only [lt_irrefl, ↓reduceDIte]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      hAdisj := st.hAdisj
      hBdisj := fun j₁ j₂ hij x hx y hy ↦ by
        dsimp [B'] at hx hy
        by_cases h1 : j₁.1 < st.s <;> by_cases h2 : j₂.1 < st.s
        · simp only [h2, ↓reduceDIte] at hx; simp only [h1, ↓reduceDIte] at hy
          exact st.hBdisj ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩ hij x hx y hy
        · simp only [h2, ↓reduceDIte] at hx; simp only [h1, ↓reduceDIte] at hy
          have hyw' := hB_gt_w' ⟨j₁.1, h1⟩ y hy
          exact Fin.mk_lt_mk.mpr (by have := (Finset.mem_filter.mp hx).2.2; omega)
        · omega
        · omega
      hδA_anti := st.hδA_anti
      hδB_anti := fun a b hab ↦ by
        dsimp [δB']
        by_cases ha : a.1 < st.s <;> by_cases hb : b.1 < st.s
        · simp only [ha, hb, ↓reduceDIte]; exact st.hδB_anti hab
        · simp only [ha, hb, ↓reduceDIte]; exact hδB_gt ⟨a.1, ha⟩
        · omega
        · omega
      hδA_cross := st.hδA_cross
      hδA_S := fun i x hx y hy1 hy2 ↦ st.hδA_S i x hx y hy1 (hy2.trans hzw'.le)
      hδB_cross := fun j₁ j₂ hij x hx y hy ↦ by
        dsimp [B', δB'] at hx hy ⊢
        by_cases h1 : j₁.1 < st.s <;> by_cases h2 : j₂.1 < st.s
        · simp only [h2, ↓reduceDIte] at hx; simp only [h1, ↓reduceDIte] at hy ⊢
          exact st.hδB_cross ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩ hij x hx y hy
        · simp only [h2, ↓reduceDIte] at hx; simp only [h1, ↓reduceDIte] at hy ⊢
          exact st.hδB_S ⟨j₁.1, h1⟩ x (by have := (Finset.mem_filter.mp hx).2.1; omega)
            (Finset.mem_filter.mp hx).2.2 y hy
        · omega
        · omega
      hδB_S := fun j x hx1 hx2 y hy ↦ by
        dsimp [B', δB'] at hy ⊢
        by_cases hj : j.1 < st.s
        · simp only [hj, ↓reduceDIte] at hy ⊢
          exact st.hδB_S ⟨j.1, hj⟩ x hx1 (hx2.trans hzw'.le) y hy
        · simp only [hj, ↓reduceDIte] at hy ⊢
          exact h_step_S x hx1 hx2 y (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hy).2.2
    }, by dsimp; omega⟩

private lemma case1_edge_bound {k r' m : ℕ} (hk0 : 0 < k)
    {F' : TauCeti.UniformHypergraph 3 (Fin k)} (hFlin : F'.IsLinear)
    {A' : Fin r' → Finset (Fin k)} (hA'_disj : ∀ l₁ l₂ : Fin r', l₁ ≠ l₂ → Disjoint (A' l₁) (A' l₂))
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (δmap : Fin r' → Fin m)
    (hδmap_anti : StrictAnti δmap) {Ecross : Finset (Finset (Fin k))}
    (hEcross_sub : Ecross ⊆ F'.edges)
    (he_pairs : ∀ e ∈ Ecross, ∃ l₁ l₂ : Fin r', l₁ < l₂ ∧
      #(e ∩ A' l₁) = 1 ∧ #(e ∩ A' l₂) = 1 ∧ G.Adj (δmap l₁) (δmap l₂))
    {B : ℕ} (hAB : ∀ l : Fin r', #(A' l) ≤ B) :
    #Ecross ≤
      B * B * #(G.induce ((Finset.univ.image δmap : Finset (Fin m)) : Set (Fin m))).edgeFinset := by
  classical
  let R : Finset (Fin m) := Finset.univ.image δmap
  let GoodPairs : Finset (Fin r' × Fin r') :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ G.Adj (δmap p.1) (δmap p.2)
  have hGood_le : #GoodPairs ≤ #(G.induce (R : Set (Fin m))).edgeFinset := by
    let φ : Fin r' × Fin r' → Sym2 (R : Set (Fin m)) := fun p ↦
      s(⟨δmap p.1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
        ⟨δmap p.2, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    refine Finset.card_le_card_of_injOn φ (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hfeq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hp
      simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.induce_adj, φ]
      exact hp.2.2
    · rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      simp only [φ, Sym2.eq_iff, Subtype.mk.injEq] at hfeq
      rcases hfeq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (hδmap_anti.injective ha) (hδmap_anti.injective hb)
      · exfalso
        have hlt1 : δmap p₁.2 < δmap p₁.1 := hδmap_anti hp₁.2.1
        have hlt2 : δmap p₂.2 < δmap p₂.1 := hδmap_anti hp₂.2.1
        rw [ha, hb] at hlt1; exact absurd (hlt1.trans hlt2) (lt_irrefl _)
  let fiber : Fin r' × Fin r' → Finset (Finset (Fin k)) := fun p ↦
    Ecross.filter fun e ↦ #(e ∩ A' p.1) = 1 ∧ #(e ∩ A' p.2) = 1
  have hcov : Ecross ⊆ GoodPairs.biUnion fiber := fun e he ↦ by
    obtain ⟨l₁, l₂, hl12, h1, h2, hadj⟩ := he_pairs e he
    exact Finset.mem_biUnion.mpr ⟨(l₁, l₂),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl12, hadj⟩,
      Finset.mem_filter.mpr ⟨he, h1, h2⟩⟩
  have hfiber_le : ∀ p ∈ GoodPairs, #(fiber p) ≤ B * B := fun p hp ↦ by
    have hlt := (Finset.mem_filter.mp hp).2.1
    let pick : Finset (Fin k) → Fin k × Fin k := fun e ↦
      if h : #(e ∩ A' p.1) = 1 ∧ #(e ∩ A' p.2) = 1 then
        ((Finset.card_eq_one.mp h.1).choose, (Finset.card_eq_one.mp h.2).choose)
      else (⟨0, hk0⟩, ⟨0, hk0⟩)
    have hmaps : ∀ e ∈ fiber p, pick e ∈ A' p.1 ×ˢ A' p.2 := fun e he ↦ by
      have h := (Finset.mem_filter.mp he).2
      have hx := (Finset.mem_inter.mp ((Finset.card_eq_one.mp h.1).choose_spec.symm ▸
        Finset.mem_singleton_self _)).2
      have hy := (Finset.mem_inter.mp ((Finset.card_eq_one.mp h.2).choose_spec.symm ▸
        Finset.mem_singleton_self _)).2
      simp only [pick, h, and_self, ↓reduceDIte, Finset.mem_product]
      exact ⟨hx, hy⟩
    have hinj : Set.InjOn pick (fiber p) := fun e₁ he₁ e₂ he₂ hpeq ↦ by
      rw [Finset.mem_coe] at he₁ he₂
      rcases Finset.mem_filter.mp he₁ with ⟨he₁E, h₁⟩
      rcases Finset.mem_filter.mp he₂ with ⟨he₂E, h₂⟩
      simp only [pick, h₁, h₂, and_self, ↓reduceDIte, Prod.mk.injEq] at hpeq
      have hx₁m := Finset.mem_inter.mp ((Finset.card_eq_one.mp h₁.1).choose_spec.symm ▸
        Finset.mem_singleton_self _)
      have hy₁m := Finset.mem_inter.mp ((Finset.card_eq_one.mp h₁.2).choose_spec.symm ▸
        Finset.mem_singleton_self _)
      have hx₂m := Finset.mem_inter.mp ((Finset.card_eq_one.mp h₂.1).choose_spec.symm ▸
        Finset.mem_singleton_self _)
      have hy₂m := Finset.mem_inter.mp ((Finset.card_eq_one.mp h₂.2).choose_spec.symm ▸
        Finset.mem_singleton_self _)
      have hne_xy : (Finset.card_eq_one.mp h₁.1).choose ≠
          (Finset.card_eq_one.mp h₁.2).choose := fun heq ↦
        Finset.disjoint_left.mp (hA'_disj p.1 p.2 hlt.ne) hx₁m.2 (heq ▸ hy₁m.2)
      exact hFlin.eq_of_pair_subset (hEcross_sub he₁E) (hEcross_sub he₂E) hne_xy
        hx₁m.1 hy₁m.1 (hpeq.1 ▸ hx₂m.1) (hpeq.2 ▸ hy₂m.1)
    exact (Finset.card_le_card_of_injOn pick hmaps hinj).trans <|
      by rw [Finset.card_product]; exact Nat.mul_le_mul (hAB p.1) (hAB p.2)
  calc #Ecross ≤ #(GoodPairs.biUnion fiber) := Finset.card_le_card hcov
    _ ≤ ∑ p ∈ GoodPairs, #(fiber p) := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ GoodPairs, B * B := Finset.sum_le_sum hfiber_le
    _ = #GoodPairs * (B * B) := by rw [Finset.sum_const, smul_eq_mul]
    _ = B * B * #GoodPairs := Nat.mul_comm _ _
    _ ≤ B * B * #(G.induce (R : Set (Fin m))).edgeFinset :=
        Nat.mul_le_mul_left _ hGood_le

private lemma not_embeds_red_case1 {k m : ℕ} (v : Fin k → Fin (2 ^ m)) (hv : StrictMono v)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {F' : TauCeti.UniformHypergraph 3 (Fin k)} (hF' : IsPseudorandomLinearTripleSystem k F')
    (hF'_red : F'.IsHom ((Kn3 (2 ^ m)).colorClass (steppingUpColoring G) false) v)
    (hG_sparse : ∀ R : Finset (Fin m),
      (k : ℝ) ^ ((1 : ℝ) / 2) / (16 * (Real.log (k : ℝ)) ^ 2) ≤ (#R : ℝ) → #R ≤ k →
      (#(G.induce (R : Set (Fin m))).edgeFinset : ℝ) < (#R : ℝ) ^ 2 / (Real.log (k : ℝ)) ^ 3)
    (hk100 : 100 ≤ k) (hlog_big : (2048000 : ℝ) < Real.log (k : ℝ))
    (st : SteppingPartition k m v) (hcase1 : (k : ℝ) / 8 < (st.w : ℝ)) : False := by
  obtain ⟨hFlin, _, _, hF3⟩ := (isPseudorandomLinearTripleSystem_iff k F').mp hF'
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have h2_log2 : (2 : ℝ) / 3 < Real.log 2 := by
    have h8 : (Real.exp 1) ^ 2 < 2 ^ 3 := by
      have := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos 1]
    have hlog := Real.log_lt_log (by positivity) h8
    rw [Real.log_pow, Real.log_pow, Real.log_exp] at hlog
    norm_num at hlog; linarith
  have hlog2_k : (Nat.log 2 k : ℝ) + 1 ≤ 2 * Real.log (k : ℝ) := by
    have hpow : ((2 ^ Nat.log 2 k : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_le : (Nat.log 2 k : ℝ) * Real.log 2 ≤ Real.log (k : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
    nlinarith
  let Kmax := Nat.log 2 k
  let bucket : ℕ → Finset (Fin st.r) := fun K ↦
    Finset.univ.filter fun i : Fin st.r ↦ Nat.log 2 #(st.A i) = K
  have hdisjA : ∀ i₁ i₂ : Fin st.r, i₁ ≠ i₂ → Disjoint (st.A i₁) (st.A i₂) := fun i₁ i₂ hij ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases lt_or_gt_of_ne hij with h | h
      · exact (st.hAdisj i₁ i₂ h x hx₁ x hx₂).false
      · exact (st.hAdisj i₂ i₁ h x hx₂ x hx₁).false
  have hsumA_eq : ∑ i : Fin st.r, #(st.A i) = st.w := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hdisjA i j hij), st.hAcov,
      card_fin_filter_lt (by have := st.hw; have := st.hw'; omega)]
  have hsum_buckets : ∑ K ∈ Finset.range (Kmax + 1), ∑ i ∈ bucket K, #(st.A i) = st.w := by
    rw [← Finset.sum_biUnion (fun K₁ _ K₂ _ hne ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    have huniv : (Finset.range (Kmax + 1)).biUnion bucket = Finset.univ := by
      ext i; simp only [bucket, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      have hpos : 0 < #(st.A i) := (st.hAne i).card_pos
      have hlt : #(st.A i) < 2 ^ (Kmax + 1) :=
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k)).trans_lt
          (Nat.lt_pow_succ_log_self (by norm_num) k)
      exact ⟨Nat.log 2 #(st.A i), Nat.log_lt_of_lt_pow hpos.ne' hlt, rfl⟩
    rw [huniv, hsumA_eq]
  obtain ⟨K, _, hK_ge⟩ : ∃ K ∈ Finset.range (Kmax + 1),
      (st.w : ℝ) ≤ ((Kmax + 1 : ℕ) : ℝ) * ∑ i ∈ bucket K, (#(st.A i) : ℝ) := by
    by_contra hno; push Not at hno
    have hsum_lt : ∑ K ∈ Finset.range (Kmax + 1), ∑ i ∈ bucket K, (#(st.A i) : ℝ) <
        ∑ _K ∈ Finset.range (Kmax + 1), (st.w : ℝ) / ((Kmax + 1 : ℕ) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun K hK ↦ by
        rw [lt_div_iff₀ (by positivity)]; linarith [hno K hK]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity)] at hsum_lt
    have : (∑ K ∈ Finset.range (Kmax + 1), ∑ i ∈ bucket K, (#(st.A i) : ℝ)) = (st.w : ℝ) := by
      exact_mod_cast hsum_buckets
    linarith
  let J := bucket K
  let r' := #J
  let j : Fin r' → Fin st.r := J.orderEmbOfFin rfl
  have hj_mono : StrictMono j := (J.orderEmbOfFin rfl).strictMono
  have hj_mem : ∀ l, j l ∈ J := fun l ↦ Finset.orderEmbOfFin_mem J rfl l
  let A' : Fin r' → Finset (Fin k) := fun l ↦ st.A (j l)
  let S_t : Finset (Fin k) := Finset.univ.filter fun x ↦ st.w ≤ x.1 ∧ x.1 ≤ st.w'
  have hS_t_card : (#S_t : ℝ) = (st.w' + 1 - st.w : ℝ) := by
    rw [card_fin_filter_Icc st.hw st.hw']
    have : st.w ≤ st.w' + 1 := by have := st.hw; omega
    push_cast [this]; rfl
  have hJ_sum : ∑ l : Fin r', (#(A' l) : ℝ) = ∑ i ∈ J, (#(st.A i) : ℝ) :=
    Finset.sum_bij (fun l _ ↦ j l) (fun l _ ↦ hj_mem l)
      (fun _ _ _ _ h ↦ hj_mono.injective h)
      (fun i hi ↦ ⟨(J.orderIsoOfFin rfl).symm ⟨i, hi⟩, Finset.mem_univ _,
        congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)⟩)
      fun _ _ ↦ rfl
  have hT_lb : (k : ℝ) / (16 * Real.log (k : ℝ)) ≤
      (#((Finset.univ : Finset (Fin r')).biUnion A') : ℝ) := by
    have hdisj' : ∀ l₁ l₂ : Fin r', l₁ ≠ l₂ → Disjoint (A' l₁) (A' l₂) := fun l₁ l₂ hne ↦
      hdisjA (j l₁) (j l₂) (fun h ↦ hne (hj_mono.injective h))
    rw [Finset.card_biUnion fun l₁ _ l₂ _ h ↦ hdisj' l₁ l₂ h, Nat.cast_sum, hJ_sum]
    have h1 : (st.w : ℝ) / ((Kmax + 1 : ℕ) : ℝ) ≤ ∑ i ∈ J, (#(st.A i) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : (k : ℝ) / (16 * Real.log (k : ℝ)) ≤ (st.w : ℝ) / ((Kmax + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : ((Kmax + 1 : ℕ) : ℝ) ≤ 2 * Real.log (k : ℝ) := by exact_mod_cast hlog2_k
      nlinarith
    exact h2.trans h1
  have hA'_S : ∀ l, Disjoint (A' l) S_t := fun l ↦ Finset.disjoint_left.mpr fun x hxA hxS ↦ by
    have h1 := (Finset.mem_filter.mp (st.hAcov ▸ Finset.mem_biUnion.mpr
      ⟨j l, Finset.mem_univ _, hxA⟩)).2
    have h2 := (Finset.mem_filter.mp hxS).2.1; omega
  have hA'_disj : ∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (A' l₁) (A' l₂) := fun l₁ l₂ hne ↦
    hdisjA (j l₁) (j l₂) (fun h ↦ hne (hj_mono.injective h))
  have hprop3 := hF3 r' A' S_t hA'_S hA'_disj (hS_t_card ▸ st.hS_gt)
    (fun l ↦ st.hA_le (j l)) hT_lb
  let Ecross := F'.edges.filter fun e ↦ #(e ∩ S_t) = 1 ∧
    ∃ l₁ l₂ : Fin r', l₁ ≠ l₂ ∧ #(e ∩ A' l₁) = 1 ∧ #(e ∩ A' l₂) = 1
  have hsum_sq : ∑ l₁ : Fin r', ∑ l₂ : Fin r', (#(A' l₁) : ℝ) * (#(A' l₂) : ℝ) =
      (#((Finset.univ : Finset (Fin r')).biUnion A') : ℝ) ^ 2 := by
    rw [Finset.card_biUnion fun l₁ _ l₂ _ h ↦ hA'_disj l₁ l₂ h, Nat.cast_sum, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l₁ _ ↦ (Finset.mul_sum _ _ _).symm
  have hEcross_lb : (k : ℝ) ^ 2 / (512000 * (Real.log (k : ℝ)) ^ 2) ≤ (#Ecross : ℝ) := by
    rw [hsum_sq, hS_t_card] at hprop3
    have hT2 : (k : ℝ) ^ 2 / (256 * (Real.log (k : ℝ)) ^ 2) ≤
        (#((Finset.univ : Finset (Fin r')).biUnion A') : ℝ) ^ 2 :=
      (by ring : (k : ℝ) ^ 2 / (256 * (Real.log (k : ℝ)) ^ 2) =
        ((k : ℝ) / (16 * Real.log (k : ℝ))) ^ 2) ▸ pow_le_pow_left₀ (by positivity) hT_lb 2
    have hS4 : (k : ℝ) / (2000 * (k : ℝ)) ≤ (st.w' + 1 - st.w : ℝ) / (500 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [st.hS_gt]
    calc (k : ℝ) ^ 2 / (512000 * (Real.log (k : ℝ)) ^ 2)
        = ((k : ℝ) / (2000 * (k : ℝ))) * ((k : ℝ) ^ 2 / (256 * (Real.log (k : ℝ)) ^ 2)) := by
          field_simp [hkpos.ne']; norm_num
      _ ≤ ((st.w' + 1 - st.w : ℝ) / (500 * (k : ℝ))) *
            (#((Finset.univ : Finset (Fin r')).biUnion A') : ℝ) ^ 2 :=
          mul_le_mul hS4 hT2 (by positivity) (div_nonneg (by linarith [st.hS_gt]) (by positivity))
      _ ≤ (#Ecross : ℝ) := hprop3
  have hr'_lb : (k : ℝ) ^ ((1 : ℝ) / 2) / (16 * (Real.log (k : ℝ)) ^ 2) ≤ (r' : ℝ) := by
    have hsum_le : (#((Finset.univ : Finset (Fin r')).biUnion A') : ℝ) ≤
        (r' : ℝ) * ((k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ)) := by
      rw [Finset.card_biUnion fun l₁ _ l₂ _ h ↦ hA'_disj l₁ l₂ h, Nat.cast_sum]
      exact (Finset.sum_le_sum fun l _ ↦ st.hA_le (j l)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hk_sq : (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) = (k : ℝ) := by
      rw [← Real.rpow_add hkpos]; norm_num
    rw [div_le_iff₀ (by positivity)]
    have h1 := hT_lb.trans hsum_le
    rw [div_le_iff₀ (by positivity)] at h1
    have hmul : (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) ≤
        (k : ℝ) ^ ((1 : ℝ) / 2) * ((r' : ℝ) * (16 * (Real.log (k : ℝ)) ^ 2)) := by
      rw [hk_sq]; linarith
    exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hkpos _)
  have hr'_le : r' ≤ k := by
    have : r' ≤ ∑ l : Fin r', #(A' l) := by
      calc r' = ∑ _l : Fin r', 1 := by simp
        _ ≤ ∑ l : Fin r', #(A' l) := Finset.sum_le_sum fun l _ ↦ (st.hAne (j l)).card_pos
    rw [← Finset.card_biUnion fun l₁ _ l₂ _ h ↦ hA'_disj l₁ l₂ h] at this
    exact this.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := lt_of_lt_of_le (by positivity) hr'_lb
  have hδ_lt : ∀ l : Fin r', st.δA (j l) < m := fun l ↦ by
    obtain ⟨x, hx⟩ := st.hAne (j l)
    have hx_cov : x ∈ Finset.univ.filter (fun y : Fin k ↦ y.1 < st.w) :=
      st.hAcov ▸ Finset.mem_biUnion.mpr ⟨j l, Finset.mem_univ _, hx⟩
    have hxy : x < ⟨st.w, by have := st.hw; have := st.hw'; omega⟩ :=
      Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hx_cov).2
    have hS : st.δA (j l) = stepDelta (v x) (v ⟨st.w, by have := st.hw; have := st.hw'; omega⟩) :=
      (st.hδA_S (j l) x hx ⟨st.w, by have := st.hw; have := st.hw'; omega⟩ le_rfl st.hw).symm
    rw [hS]; exact stepDelta_lt (hv hxy).ne
  let δmap : Fin r' → Fin m := fun l ↦ ⟨st.δA (j l), hδ_lt l⟩
  have hδmap_anti : StrictAnti δmap := fun a b hab ↦ st.hδA_anti (hj_mono hab)
  let R : Finset (Fin m) := Finset.univ.image δmap
  have hRcard : #R = r' := by
    rw [Finset.card_image_of_injective _ hδmap_anti.injective, Finset.card_univ, Fintype.card_fin]
  have hG_R := hG_sparse R (hRcard ▸ hr'_lb) (hRcard ▸ hr'_le)
  rw [hRcard] at hG_R
  have he_pairs : ∀ e ∈ Ecross, ∃ l₁ l₂ : Fin r', l₁ < l₂ ∧
      #(e ∩ A' l₁) = 1 ∧ #(e ∩ A' l₂) = 1 ∧ G.Adj (δmap l₁) (δmap l₂) := fun e he ↦ by
    rcases Finset.mem_filter.mp he with ⟨heF, heS, a, b, hab, hea, heb⟩
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm heb hea (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp hea
    obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp heb
    obtain ⟨x₃, hx₃⟩ := Finset.card_eq_one.mp heS
    have hx₁m := Finset.mem_inter.mp (hx₁ ▸ Finset.mem_singleton_self x₁)
    have hx₂m := Finset.mem_inter.mp (hx₂ ▸ Finset.mem_singleton_self x₂)
    have hx₃m := Finset.mem_inter.mp (hx₃ ▸ Finset.mem_singleton_self x₃)
    have h12 : x₁ < x₂ := st.hAdisj (j a) (j b) (hj_mono hlt) x₁ hx₁m.2 x₂ hx₂m.2
    have h23 : x₂ < x₃ := Fin.mk_lt_mk.mpr (by
      have hA := (Finset.mem_filter.mp (st.hAcov ▸ Finset.mem_biUnion.mpr
        ⟨j b, Finset.mem_univ _, hx₂m.2⟩)).2
      have hS := (Finset.mem_filter.mp hx₃m.2).2.1; omega)
    have he_eq : e = {x₁, x₂, x₃} := by
      have hsub : {x₁, x₂, x₃} ⊆ e := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> [exact hx₁m.1; exact hx₂m.1; exact hx₃m.1]
      have hcard3 : ({x₁, x₂, x₃} : Finset (Fin k)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23.ne]
        simp [h12.ne, (h12.trans h23).ne]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [F'.edge_card e heF, hcard3])).symm
    have hred := (mem_edges_colorClass_iff.mp ((isHom_iff.mp hF'_red) e heF)).2
    have himg : e.image v = {v x₁, v x₂, v x₃} := by
      rw [he_eq]; simp [Finset.image_insert, Finset.image_singleton]
    rw [himg] at hred
    have hadj := ((steppingUpColoring_triple_eq_false_iff G (hv h12) (hv h23)).mp hred).2
    have hδ₁ : stepDelta (v x₁) (v x₂) = st.δA (j a) :=
      st.hδA_cross (j a) (j b) (hj_mono hlt) x₁ hx₁m.2 x₂ hx₂m.2
    have hδ₂ : stepDelta (v x₂) (v x₃) = st.δA (j b) :=
      st.hδA_S (j b) x₂ hx₂m.2 x₃ (Finset.mem_filter.mp hx₃m.2).2.1
        (Finset.mem_filter.mp hx₃m.2).2.2
    refine ⟨a, b, hlt, hea, heb, ?_⟩
    convert hadj using 1 <;> exact Fin.ext (by simp [δmap, hδ₁, hδ₂])
  have hEcross_ub : #Ecross ≤
      2 ^ (K + 1) * 2 ^ (K + 1) * #(G.induce (R : Set (Fin m))).edgeFinset :=
    case1_edge_bound (by omega : 0 < k) hFlin hA'_disj G δmap hδmap_anti
      (Finset.filter_subset _ _) he_pairs fun l ↦
      ((Finset.mem_filter.mp (hj_mem l)).2 ▸ Nat.lt_pow_succ_log_self (by norm_num) _).le
  have h2K_bound : (r' : ℝ) * (2 ^ K : ℝ) ≤ (k : ℝ) := by
    have hnat : r' * 2 ^ K ≤ ∑ l : Fin r', #(A' l) := by
      calc r' * 2 ^ K = ∑ _l : Fin r', 2 ^ K := by simp
        _ ≤ ∑ l : Fin r', #(A' l) := Finset.sum_le_sum fun l _ ↦ by
          have := (Finset.mem_filter.mp (hj_mem l)).2
          have hpos : 0 < #(A' l) := (st.hAne (j l)).card_pos
          exact this ▸ Nat.pow_log_le_self 2 hpos.ne'
    have hle_k : ∑ l : Fin r', #(A' l) ≤ k := by
      rw [← Finset.card_biUnion fun l₁ _ l₂ _ h ↦ hA'_disj l₁ l₂ h]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    exact_mod_cast hnat.trans hle_k
  have hprod_4k : ((2 ^ (K + 1) * 2 ^ (K + 1) : ℕ) : ℝ) ≤ 4 * (k : ℝ) ^ 2 / (r' : ℝ) ^ 2 := by
    have h2K1 : ((2 ^ (K + 1) * 2 ^ (K + 1) : ℕ) : ℝ) = 4 * ((2 ^ K : ℝ) ^ 2) := by
      push_cast; ring
    rw [h2K1, le_div_iff₀ (pow_pos hr'_pos 2)]
    have hsq := pow_le_pow_left₀ (by positivity) h2K_bound 2
    calc 4 * (2 ^ K : ℝ) ^ 2 * (r' : ℝ) ^ 2
        = 4 * ((r' : ℝ) * (2 ^ K : ℝ)) ^ 2 := by ring
      _ ≤ 4 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
  have hEcross_real : (#Ecross : ℝ) ≤
      4 * (k : ℝ) ^ 2 / (r' : ℝ) ^ 2 * (#(G.induce (R : Set (Fin m))).edgeFinset : ℝ) :=
    (by exact_mod_cast hEcross_ub : (#Ecross : ℝ) ≤ _).trans
      (mul_le_mul_of_nonneg_right hprod_4k (Nat.cast_nonneg _))
  have hcomb : (#Ecross : ℝ) <
      (4 * (k : ℝ) ^ 2 / (r' : ℝ) ^ 2) * ((r' : ℝ) ^ 2 / (Real.log (k : ℝ)) ^ 3) :=
    lt_of_le_of_lt hEcross_real (mul_lt_mul_of_pos_left hG_R (by positivity))
  have hr'_ne : (r' : ℝ) ≠ 0 := hr'_pos.ne'
  have hlt_k : (k : ℝ) ^ 2 / (512000 * (Real.log (k : ℝ)) ^ 2) <
      4 * (k : ℝ) ^ 2 / (Real.log (k : ℝ)) ^ 3 := by
    refine hEcross_lb.trans_lt (hcomb.trans_eq ?_)
    field_simp [hr'_ne]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt_k
  have hge : 4 * (k : ℝ) ^ 2 * (512000 * (Real.log (k : ℝ)) ^ 2) ≤
      (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 3 := by
    have hmul : 2048000 * ((k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2) ≤
        Real.log (k : ℝ) * ((k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right hlog_big.le (by positivity)
    linarith
  exact hlt_k.not_ge hge

private lemma not_embeds_red_case2 {k m : ℕ} (v : Fin k → Fin (2 ^ m)) (hv : StrictMono v)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {F' : TauCeti.UniformHypergraph 3 (Fin k)} (hF' : IsPseudorandomLinearTripleSystem k F')
    (hF'_red : F'.IsHom ((Kn3 (2 ^ m)).colorClass (steppingUpColoring G) false) v)
    (h_B_pow : 2 * (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) ^ ((3 : ℝ) / 20))
    (st : SteppingPartition k m v)
    (hcase2 : (k : ℝ) ^ ((3 : ℝ) / 4) / 2 < (k - 1 - st.w' : ℝ)) : False := by
  obtain ⟨_, hF1, _, _⟩ := (isPseudorandomLinearTripleSystem_iff k F').mp hF'
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    by_contra hle; push Not at hle
    have hk0 : k = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg k)
    have := st.hw'; omega
  have hdisjB : ∀ j₁ j₂ : Fin st.s, j₁ ≠ j₂ → Disjoint (st.B j₁) (st.B j₂) := fun j₁ j₂ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases lt_or_gt_of_ne hne with h | h
      · exact (st.hBdisj j₁ j₂ h x hx₂ x hx₁).false
      · exact (st.hBdisj j₂ j₁ h x hx₁ x hx₂).false
  have hsumB : ∑ j : Fin st.s, #(st.B j) = k - 1 - st.w' := by
    rw [← Finset.card_biUnion (fun j₁ _ j₂ _ h ↦ hdisjB j₁ j₂ h), st.hBcov,
      card_fin_filter_gt st.hw']
  have hs_mul : (k : ℝ) ^ ((3 : ℝ) / 4) / 2 < (st.s : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
    have hsum_real : (k - 1 - st.w' : ℝ) = ∑ j : Fin st.s, (#(st.B j) : ℝ) := by
      have : ((k - 1 - st.w' : ℕ) : ℝ) = ∑ j : Fin st.s, (#(st.B j) : ℝ) := by
        exact_mod_cast hsumB.symm
      have hw'1 : st.w' ≤ k - 1 := by have := st.hw'; omega
      have hk1 : 1 ≤ k := by have := st.hw'; omega
      push_cast [hw'1, hk1] at this; exact this
    have hle := (Finset.sum_le_sum fun j _ ↦ st.hB_le j).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    linarith
  have hs_ge : (k : ℝ) ^ ((3 : ℝ) / 5) ≤ (st.s : ℝ) := by
    have h35 : (k : ℝ) ^ ((3 : ℝ) / 5) * (k : ℝ) ^ ((3 : ℝ) / 20) = (k : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hkpos]; norm_num
    have h2 : (k : ℝ) ^ ((3 : ℝ) / 5) * (2 * (Real.log (k : ℝ)) ^ 2) ≤ (k : ℝ) ^ ((3 : ℝ) / 4) :=
      (mul_le_mul_of_nonneg_left h_B_pow (Real.rpow_nonneg hkpos.le _)).trans_eq h35
    have hlog_pos : 0 < (Real.log (k : ℝ)) ^ 2 := by
      by_contra h0; push Not at h0
      have hzero : (Real.log (k : ℝ)) ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
      rw [hzero, mul_zero] at hs_mul
      have : (0 : ℝ) < (k : ℝ) ^ ((3 : ℝ) / 4) / 2 := by positivity
      linarith
    nlinarith
  let u : Fin st.s → Fin k := fun j ↦ (st.hBne j).choose
  have hu_mem : ∀ j, u j ∈ st.B j := fun j ↦ (st.hBne j).choose_spec
  have hu_anti : StrictAnti u := fun j₁ j₂ hij ↦
    st.hBdisj j₁ j₂ hij _ (hu_mem j₂) _ (hu_mem j₁)
  let U : Finset (Fin k) := Finset.univ.image u
  have hUcard : #U = st.s := by
    rw [Finset.card_image_of_injective _ hu_anti.injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨e, heF, heU⟩ := hF1 U (hUcard ▸ hs_ge)
  have he3 := F'.edge_card e heF
  let p := e.orderEmbOfFin he3
  have hp01 : p 0 < p 1 := p.strictMono (by decide)
  have hp12 : p 1 < p 2 := p.strictMono (by decide)
  have he_eq : e = {p 0, p 1, p 2} := by
    have him : ({p 0, p 1, p 2} : Finset _) ⊆ e := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem e he3 _
    have hcard : ({p 0, p 1, p 2} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hp12.ne]
      simp [hp01.ne, (hp01.trans hp12).ne]
    exact (Finset.eq_of_subset_of_card_le him (by rw [he3, hcard])).symm
  obtain ⟨j₃, _, hj₃⟩ := Finset.mem_image.mp (heU (Finset.orderEmbOfFin_mem e he3 0))
  obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp (heU (Finset.orderEmbOfFin_mem e he3 1))
  obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp (heU (Finset.orderEmbOfFin_mem e he3 2))
  have hj12 : j₁ < j₂ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact hp12.ne (hj₂.symm.trans hj₁)
    · exact hp12.not_gt (hj₁ ▸ hj₂ ▸ hu_anti hgt)
  have hj23 : j₂ < j₃ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact hp01.ne (hj₃.symm.trans hj₂)
    · exact hp01.not_gt (hj₂ ▸ hj₃ ▸ hu_anti hgt)
  have hδ1 : stepDelta (v (p 0)) (v (p 1)) = st.δB j₂ := by
    rw [← hj₃, ← hj₂]
    exact st.hδB_cross j₂ j₃ hj23 (u j₃) (hu_mem j₃) (u j₂) (hu_mem j₂)
  have hδ2 : stepDelta (v (p 1)) (v (p 2)) = st.δB j₁ := by
    rw [← hj₂, ← hj₁]
    exact st.hδB_cross j₁ j₂ hj12 (u j₂) (hu_mem j₂) (u j₁) (hu_mem j₁)
  have hblue := steppingUpColoring_triple_eq_true_of_lt G (hv hp01) (hv hp12)
    (by rw [hδ1, hδ2]; exact st.hδB_anti hj12)
  have hred := (mem_edges_colorClass_iff.mp ((isHom_iff.mp hF'_red) e heF)).2
  have himg : e.image v = {v (p 0), v (p 1), v (p 2)} := by
    rw [he_eq]; simp [Finset.image_insert, Finset.image_singleton]
  rw [himg] at hred; rw [hred] at hblue; contradiction

/-- For all sufficiently large `k`, if `F` satisfies `IsPseudorandomLinearTripleSystem k F` and
`G` satisfies the sparsity condition of Lemma 3.2, `steppingUpColoring G` contains no red copy of
`F`. -/
theorem not_embeds_red_steppingUpColoring :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (m : ℕ) (F : TauCeti.UniformHypergraph 3 (Fin k))
      (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      IsPseudorandomLinearTripleSystem k F →
      (∀ R : Finset (Fin m),
        (k : ℝ) ^ ((1 : ℝ) / 2) / (16 * (Real.log (k : ℝ)) ^ 2) ≤ (#R : ℝ) → #R ≤ k →
        (#(G.induce (R : Set (Fin m))).edgeFinset : ℝ) < (#R : ℝ) ^ 2 / (Real.log (k : ℝ)) ^ 3) →
      ¬ F.Embeds ((Kn3 (2 ^ m)).colorClass (steppingUpColoring G) false) := by
  classical
  have h1 : ∀ᶠ k : ℕ in Filter.atTop, 100 ≤ k := Filter.eventually_ge_atTop 100
  have h2 : ∀ᶠ k : ℕ in Filter.atTop, (2048000 : ℝ) < Real.log (k : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop (2048000 : ℝ))
  have h3 : ∀ᶠ k : ℕ in Filter.atTop, Real.log (k : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 20) / 16 := by
    have hr := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).bound
      (by positivity : 0 < (1 / 16 : ℝ))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hr, h1] with k hk h100
    rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)] at hk
    linarith
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨k₀, fun k hk m F G _ hF hG_sparse hEmb ↦ ?_⟩
  obtain ⟨hk100, hlog_big, hlog_ub⟩ := hk₀ k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hA_bound : (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ) < (k : ℝ) / 8 := by
    have hpow : (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 20) ≤ (k : ℝ) := by
      rw [← Real.rpow_add hkpos]
      exact (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)).trans_eq (Real.rpow_one _)
    have := mul_le_mul_of_nonneg_left hlog_ub (Real.rpow_nonneg hkpos.le ((1 : ℝ) / 2))
    linarith
  have h_B_pow : 2 * (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) ^ ((3 : ℝ) / 20) := by
    have hsq : ((k : ℝ) ^ ((1 : ℝ) / 20) / 16) ^ 2 ≤ (k : ℝ) ^ ((3 : ℝ) / 20) / 256 := by
      have hadd : ((k : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 = (k : ℝ) ^ ((2 : ℝ) / 20) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
      rw [div_pow, hadd, show (16 : ℝ) ^ 2 = 256 by norm_num]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num))
        (by norm_num)
    have hle := (pow_le_pow_left₀ hlog_pos.le hlog_ub 2).trans hsq
    have : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 20) := Real.rpow_nonneg hkpos.le _
    linarith
  have h_B_bound : (Real.log (k : ℝ)) ^ 2 < (k : ℝ) ^ ((3 : ℝ) / 4) / 2 := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hk_gt1 (by norm_num : (3 : ℝ) / 20 < 3 / 4)
    linarith
  have h_S_rem : (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) / 2 := by
    have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 16 ≤ k)
    have hpow4 : ((k : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (k : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
    have hle4 : ((k : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ ((k : ℝ) / 2) ^ (4 : ℕ) := by
      have hk3 : 0 ≤ (k : ℝ) ^ (3 : ℕ) := by positivity
      rw [hpow4, div_pow, le_div_iff₀ (by norm_num)]; nlinarith
    exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hkpos.le _) (by positivity)
      (by norm_num)).mp hle4
  rcases embeds_iff.mp hEmb with ⟨φ, hφ⟩
  rcases isEmbed_iff.mp hφ with ⟨hφ_inj, hφ_hom⟩
  let V' : Finset (Fin (2 ^ m)) := Finset.univ.image φ
  have hV'card : #V' = k := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
  let vEmb := V'.orderEmbOfFin hV'card
  let v : Fin k → Fin (2 ^ m) := vEmb
  have hv : StrictMono v := vEmb.strictMono
  have hφ_mem : ∀ j, ∃ i, v i = φ j := fun j ↦
    (Finset.range_orderEmbOfFin V' hV'card ▸ Finset.mem_image_of_mem φ (Finset.mem_univ j) :
      φ j ∈ Set.range vEmb)
  let σfun : Fin k → Fin k := fun j ↦ (hφ_mem j).choose
  have hσ_spec : ∀ j, v (σfun j) = φ j := fun j ↦ (hφ_mem j).choose_spec
  have hσ_inj : Function.Injective σfun := fun a b hab ↦
    hφ_inj (by rw [← hσ_spec a, ← hσ_spec b, hab])
  let σ : Fin k ≃ Fin k :=
    Equiv.ofBijective σfun ((Fintype.bijective_iff_injective_and_card σfun).mpr ⟨hσ_inj, rfl⟩)
  let F' := F.mapEquiv σ
  have hF' : IsPseudorandomLinearTripleSystem k F' := isPseudorandomLinearTripleSystem_mapEquiv hF σ
  have hF'_red : F'.IsHom ((Kn3 (2 ^ m)).colorClass (steppingUpColoring G) false) v := by
    rw [isHom_iff]; intro e he
    rw [mem_mapEquiv_edges_iff] at he
    have him : (e.map σ.symm.toEmbedding).image φ = e.image v := by
      ext y; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        have hsb : σfun (σ.symm b) = b := σ.apply_symm_apply b
        exact ⟨b, hb, calc
          v b = v (σfun (σ.symm b)) := congrArg v hsb.symm
          _ = φ (σ.symm b) := hσ_spec _⟩
      · rintro ⟨b, hb, rfl⟩
        have hsb : σfun (σ.symm b) = b := σ.apply_symm_apply b
        exact ⟨σ.symm b, ⟨b, hb, rfl⟩, calc
          φ (σ.symm b) = v (σfun (σ.symm b)) := (hσ_spec _).symm
          _ = v b := congrArg v hsb⟩
    rw [← him]; exact (isHom_iff.mp hφ_hom) _ he
  let st₀ : SteppingPartition k m v := {
    r := 0, s := 0, w := 0, w' := k - 1, hw := by omega, hw' := by omega
    A := fun i ↦ i.elim0, B := fun i ↦ i.elim0
    δA := fun i ↦ i.elim0, δB := fun i ↦ i.elim0
    hAne := fun i ↦ i.elim0, hBne := fun i ↦ i.elim0
    hA_le := fun i ↦ i.elim0, hB_le := fun i ↦ i.elim0
    hS_gt := by
      have hk0 : 1 ≤ k := by omega
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 - ((0 : ℕ) : ℝ) = (k : ℝ) := by
        push_cast [hk0]; ring
      rw [hcast]; linarith
    hA_union_lt := by simp; linarith
    hB_union_lt := by
      have hk0 : 1 ≤ k := by omega
      have h0 : (k - 1 - (k - 1 : ℕ) : ℝ) = 0 := by push_cast [hk0]; ring
      rw [h0]; exact Real.rpow_pos_of_pos hkpos _
    hAcov := by ext x; simp
    hBcov := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
        Fin.exists_fin_zero, Finset.mem_filter, false_iff, not_lt]
      omega
    hAdisj := fun i ↦ i.elim0, hBdisj := fun i ↦ i.elim0
    hδA_anti := fun i ↦ i.elim0, hδB_anti := fun i ↦ i.elim0
    hδA_cross := fun i ↦ i.elim0, hδA_S := fun i ↦ i.elim0
    hδB_cross := fun i ↦ i.elim0, hδB_S := fun i ↦ i.elim0
  }
  let validN : Finset ℕ := (Finset.range (2 * k + 1)).filter fun n ↦
    ∃ st : SteppingPartition k m v, st.r + st.s = n
  have h0_mem : 0 ∈ validN := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), st₀, rfl⟩
  obtain ⟨_, hn_max, hn_ge⟩ := Finset.exists_max_image validN id ⟨0, h0_mem⟩
  obtain ⟨st, _⟩ := (Finset.mem_filter.mp hn_max).2
  have hmax_stop : ¬ ((st.w : ℝ) < (k : ℝ) / 4 - (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ) ∧
      (k - 1 - st.w' : ℝ) < (k : ℝ) ^ ((3 : ℝ) / 4) - (Real.log (k : ℝ)) ^ 2) := by
    rintro ⟨hA_room, hB_room⟩
    obtain ⟨st', hst'⟩ := steppingPartition_extend hv G hF' hF'_red hk100 h_S_rem st hA_room hB_room
    have hmem' : st'.r + st'.s ∈ validN := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := steppingPartition_r_add_s_le st'; omega), st', rfl⟩
    have hle := hn_ge _ hmem'; dsimp at hle; omega
  rw [not_and_or, not_lt, not_lt] at hmax_stop
  rcases hmax_stop with hA_big | hB_big
  · exact not_embeds_red_case1 v hv G hF' hF'_red hG_sparse hk100 hlog_big st (by linarith)
  · exact not_embeds_red_case2 v hv G hF' hF'_red h_B_pow st (by linarith)

end

end Papers.arxiv_2404_02021
