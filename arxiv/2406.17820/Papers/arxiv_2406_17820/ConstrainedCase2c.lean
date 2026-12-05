module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ConstrainedCase2cClaim

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 4 Case 2(c) and Complete Case 2 (`X₀* ≠ ∅`, `|X₀*| + |Y₀| ≤ 4`)

Formalizes Claim 4.10 (`\label{xempty}`, `claim4_10_partX1_partX2_empty`) and the complete
Case 2 theorem (`case2_partX0Star_nonempty`) of Theorem 1.2 in Xu and Zhou
(`arXiv:2406.17820`, lines 826–892) under standard Lean axioms.

## Main declarations

* `claim4_10_partX1_partX2_empty`: **Claim 4.10** showing
  `partX1 G X = ∅ ∧ partX2 G X = ∅` when `|X₀*| = 1` and `Y₀ = ∅`.
* `case2_partX0Star_nonempty`: **Section 4, Case 2**, proving `Fintype.card V = 5` and
  `Nonempty (G ≃g graphF1)` whenever `|X₀*| + |Y₀| ≤ 4` and `(partX0Star G X Y).Nonempty`.

## Source correspondence

* Section 4, Case 2(c) and Claim 4.10 (`main.tex` lines 844–892) of `arXiv:2406.17820`.

## Formalization Notes

* At `main.tex` line 854, the proof of Claim 4.10 states that when `X₀' = ∅` and `Y₁ ≠ ∅`,
  adding an edge between `x₀ ∈ X₀*` and `w ∈ Y₁` keeps `G` `DCC₁`-free. When `|Y₁| = 2` and
  `e(X₁, Y₁) = 4` (`graphH2c`), adding `x₀ w₁` produces a 6-cycle
  `u - x₀ - w₁ - v₂ - w₂ - v₁ - u` with two chords at `v₁` (`v₁ w₁, v₁ v₂`). The `|Y₁| = 2`
  subcase is instead eliminated via `\eqref{eqqq}` (`neighborhood_bound_parts`) and comparison with
  `graphK11 6` (`adjSpectralRadius_graphH2c_lt_graphK11` and
  `adjSpectralRadius_coalesce_graphH2c_lt_graphK11`).
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph
open scoped Matrix

/-! ### 1. Claim 4.10: Remaining Subcases (`|Y₁| = 2`, `Y₂ ≠ ∅`) -/

section Claim410Rest

private lemma crossEdgeCount_le_mul_local {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossEdgeCount G A B ≤ A.card * B.card := by
  rw [crossEdgeCount_def, ← Finset.card_product]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private lemma partX0Prime_partY0Prime_eq_empty_of_partY1_partY2Prime {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hY1_e : partY1 G X Y = ∅) (hY2p_e : partY2Prime G X Y = ∅) :
    partX0Prime G X Y = ∅ ∧ partY0Prime G X Y = ∅ := by
  have hX0p_e : partX0Prime G X Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    obtain ⟨_, w, hw, _⟩ := mem_partX0Prime_iff_adj_partY1_union_partY2Prime.mp hz
    rw [hY1_e, hY2p_e, Finset.empty_union] at hw; exact Finset.notMem_empty w hw
  have hY0p_e : partY0Prime G X Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
    obtain ⟨_, z, hz, _⟩ := mem_partY0Prime_iff_adj_partX0Prime.mp hw
    exact Finset.notMem_empty z (hX0p_e ▸ hz)
  exact ⟨hX0p_e, hY0p_e⟩

private lemma nodup_six_local {V : Type*} {a b c d e f : V}
    (h : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) ∧
      (c ≠ d ∧ c ≠ e ∧ c ≠ f) ∧ (d ≠ e ∧ d ≠ f) ∧ e ≠ f) : [a, b, c, d, e, f].Nodup := by
  simpa [List.nodup_cons, not_or] using h

private lemma ne_of_mem_X0_X2_local {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {a b : V}
    (ha : a ∈ partX0 G X) (hb : b ∈ partX2 G X) : a ≠ b := fun h ↦ by
  subst h; exact (mem_partX2_iff.mp hb).2.1 ha

private lemma ne_u_of_mem_Y {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u w : V} (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u)) :
    w ≠ u := fun h ↦ (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self _ _)

private lemma ne_of_mem_X_mem_Y {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v w : V} (hv : v ∈ G.neighborFinset u)
    (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u)) : v ≠ w :=
  fun h ↦ (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem (h ▸ hv))

private lemma claim410_Y1_eq_two_false {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {u x₀ v₁ v₂ : V}
    {x : V → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s_eq : partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = {x₀})
    (hX0p_e : partX0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hX1_eq : partX1 G (G.neighborFinset u) = {v₁, v₂})
    (hv12 : v₁ ≠ v₂)
    (hX2_e : partX2 G (G.neighborFinset u) = ∅)
    (hY0_e : partY0 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hY0p_e : partY0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hY1_c : (partY1 G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).card = 2)
    (hY2p_e : partY2Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hY2_e : partY2 G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅) : False := by
  classical
  let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
  have hx₀ : x₀ ∈ partX0Star G X Y := hX0s_eq ▸ Finset.mem_singleton_self x₀
  have hv₁ : v₁ ∈ partX1 G X := hX1_eq ▸ Finset.mem_insert_self _ _
  have hv₂ : v₂ ∈ partX1 G X := hX1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hY_eq_Y1 : Y = partY1 G X Y := by
    have hU := partY_union_eq G X Y
    dsimp only [Y] at hU ⊢
    rw [hY0_e, hY0p_e, hY2p_e, hY2_e] at hU
    simpa [Finset.empty_union, Finset.union_empty] using hU.symm
  have hX0s_c : (partX0Star G X Y).card = 1 := by rw [hX0s_eq, Finset.card_singleton]
  have hX0p_c : (partX0Prime G X Y).card = 0 := by rw [hX0p_e, Finset.card_empty]
  have hX1_c : (partX1 G X).card = 2 := by rw [hX1_eq, Finset.card_pair hv12]
  have hX2c_c : (partX2Center G X).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun c hc ↦ Finset.notMem_empty c (hX2_e ▸ (mem_partX2Center_iff.mp hc).1)
  have hYc : Y.card = 2 := by rw [hY_eq_Y1, hY1_c]
  have heq_nb := neighborhood_bound_parts h5 hDCC1 hspec hx_pos hx_eig hx_max
  have heXY_eq : crossEdgeCount G X Y = crossEdgeCount G (partX1 G X) (partY1 G X Y) := by
    have hX_split : X = partX0Star G X Y ∪ partX1 G X ∪ partX3 G X := by
      ext z; simp only [Finset.mem_union]
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hm := partX_union_eq G X ▸ hz; simp only [Finset.mem_union] at hm
        rcases hm with ((hz0 | hz1) | hz2) | hz3
        · rw [← partX0Star_union_partX0Prime G X Y, hX0p_e, Finset.union_empty] at hz0
          exact .inl (.inl hz0)
        · exact .inl (.inr hz1)
        · exact absurd hz2 (hX2_e ▸ Finset.notMem_empty z)
        · exact .inr hz3
      · rcases hz with (hz0 | hz1) | hz3
        exacts [(mem_partX0_iff.mp (mem_partX0Star_iff.mp hz0).1).1,
          (mem_partX1_iff.mp hz1).1, (mem_partX3_iff.mp hz3).1]
    obtain ⟨d01, d03, d13, _⟩ := disjoint_partX G X
    have hd01 : Disjoint (partX0Star G X Y) (partX1 G X) :=
      Finset.disjoint_left.mpr fun a ha0 ha1 ↦
        Finset.disjoint_left.mp d01 (mem_partX0Star_iff.mp ha0).1 ha1
    have hd01_3 : Disjoint (partX0Star G X Y ∪ partX1 G X) (partX3 G X) :=
      Finset.disjoint_left.mpr fun a h01 ha3 ↦ (Finset.mem_union.mp h01).elim
        (fun h0 ↦ Finset.disjoint_left.mp d03 (mem_partX0Star_iff.mp h0).1 ha3)
        (fun h1 ↦ Finset.disjoint_left.mp d13 h1 ha3)
    have hx3 := crossEdgeCount_partX3_eq_zero hDCC1 hconn hcut
    have h0s : crossEdgeCount G (partX0Star G X Y) Y = 0 := by
      rw [crossEdgeCount_partX0Star_eq hDCC1 u, hY0_e, crossEdgeCount_comm,
        crossEdgeCount_eq_sum_degIn_left]; simp
    conv_lhs => rw [hX_split]
    rw [crossEdgeCount_union_left G hd01_3, crossEdgeCount_union_left G hd01,
      hx3, add_zero, h0s, zero_add, ← hY_eq_Y1]
  have hcross4 : crossEdgeCount G (partX1 G X) (partY1 G X Y) =
      (partX1 G X).card * (partY1 G X Y).card := by
    have hle := crossEdgeCount_le_mul_local G (partX1 G X) (partY1 G X Y)
    rw [hX1_c, hY1_c] at hle ⊢
    dsimp only [X, Y] at *; omega
  obtain ⟨w₁, w₂, hw12, hY1_eq⟩ := Finset.card_eq_two.mp hY1_c
  have hw₁Y : w₁ ∈ Y := hY_eq_Y1 ▸ hY1_eq ▸ Finset.mem_insert_self _ _
  have hw₂Y : w₂ ∈ Y := hY_eq_Y1 ▸ hY1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hw₁1 : w₁ ∈ partY1 G X Y := hY_eq_Y1 ▸ hw₁Y
  have hw₂1 : w₂ ∈ partY1 G X Y := hY_eq_Y1 ▸ hw₂Y
  have hv₁w₁ : G.Adj v₁ w₁ := adj_of_crossEdgeCount_eq_mul hcross4 hv₁ hw₁1
  have hv₁w₂ : G.Adj v₁ w₂ := adj_of_crossEdgeCount_eq_mul hcross4 hv₁ hw₂1
  have hv₂w₁ : G.Adj v₂ w₁ := adj_of_crossEdgeCount_eq_mul hcross4 hv₂ hw₁1
  have hv₂w₂ : G.Adj v₂ w₂ := adj_of_crossEdgeCount_eq_mul hcross4 hv₂ hw₂1
  have hv₁X := (mem_partX1_iff.mp hv₁).1
  have hv₂X := (mem_partX1_iff.mp hv₂).1
  have hx₀X := (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₀).1).1
  have huv₁ : G.Adj u v₁ := (G.mem_neighborFinset u v₁).mp hv₁X
  have huv₂ : G.Adj u v₂ := (G.mem_neighborFinset u v₂).mp hv₂X
  have hux₀ : G.Adj u x₀ := (G.mem_neighborFinset u x₀).mp hx₀X
  have hv₁v₂ : G.Adj v₁ v₂ := by
    obtain ⟨v', ⟨hv'X, hvv'⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv₁
    obtain ⟨hv'1, _, _⟩ := mem_partX1_of_mem_partX1_adj hv₁ hv'X hvv'
    have hmem : v' ∈ ({v₁, v₂} : Finset V) := hX1_eq ▸ hv'1
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · rw [h1] at hvv'; exact absurd hvv' (G.loopless.irrefl v₁)
    · exact (Finset.mem_singleton.mp h2) ▸ hvv'
  have hx₀_adj : ∀ {z : V}, G.Adj x₀ z → z = u :=
    fun h ↦ adj_eq_u_of_mem_partX0Star_of_partY0_empty hDCC1 hY0_e hx₀ h
  have hnuw₁ : ¬ G.Adj u w₁ := fun h ↦
    (Finset.mem_sdiff.mp hw₁Y).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w₁).mpr h))
  have hnuw₂ : ¬ G.Adj u w₂ := fun h ↦
    (Finset.mem_sdiff.mp hw₂Y).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w₂).mpr h))
  have hne_uw₁ : u ≠ w₁ := fun h ↦
    (Finset.mem_sdiff.mp hw₁Y).2 (h ▸ Finset.mem_insert_self u X)
  have hne_uw₂ : u ≠ w₂ := fun h ↦
    (Finset.mem_sdiff.mp hw₂Y).2 (h ▸ Finset.mem_insert_self u X)
  have hx₀v₁ : x₀ ≠ v₁ := fun h ↦
    Finset.disjoint_left.mp (disjoint_partX G X).1 (h ▸ (mem_partX0Star_iff.mp hx₀).1) hv₁
  have hx₀v₂ : x₀ ≠ v₂ := fun h ↦
    Finset.disjoint_left.mp (disjoint_partX G X).1 (h ▸ (mem_partX0Star_iff.mp hx₀).1) hv₂
  have hx₀w₁ : x₀ ≠ w₁ := fun h ↦
    (Finset.mem_sdiff.mp hw₁Y).2 (Finset.mem_insert_of_mem (h ▸ hx₀X))
  have hx₀w₂ : x₀ ≠ w₂ := fun h ↦
    (Finset.mem_sdiff.mp hw₂Y).2 (Finset.mem_insert_of_mem (h ▸ hx₀X))
  have hnw₁w₂ : ¬ G.Adj w₁ w₂ := fun hww ↦ by
    have hnd5 : [v₁, u, v₂, w₂, w₁].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨huv₁.ne.symm, hv12, hv₁w₂.ne, hv₁w₁.ne⟩,
        ⟨huv₂.ne, hne_uw₂, hne_uw₁⟩, ⟨hv₂w₂.ne, hv₂w₁.ne⟩, hw12.symm⟩
    exact hDCC1 (hasDCC1_cycle5 hnd5 huv₁.symm huv₂ hv₂w₂ hww.symm hv₁w₁.symm hv₁v₂ hv₁w₂)
  have hmem_z : ∀ z : V, z ∉ partX3 G X ↔
      z = u ∨ z = x₀ ∨ z = v₁ ∨ z = v₂ ∨ z = w₁ ∨ z = w₂ := fun z ↦ by
    refine ⟨fun hz3 ↦ ?_, fun hz h3 ↦ ?_⟩
    · by_cases hzu : z = u
      · exact .inl hzu
      · by_cases hzX : z ∈ X
        · have hm := partX_union_eq G X ▸ hzX; simp only [Finset.mem_union] at hm
          rcases hm with ((hz0 | hz1) | hz2) | hz3'
          · rw [← partX0Star_union_partX0Prime G X Y, hX0p_e, Finset.union_empty, hX0s_eq,
              Finset.mem_singleton] at hz0
            exact .inr (.inl hz0)
          · rw [hX1_eq, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl <;> tauto
          · exact absurd hz2 (hX2_e ▸ Finset.notMem_empty z)
          · exact absurd hz3' hz3
        · have hzY : z ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzu, hzX]⟩
          rw [hY_eq_Y1, hY1_eq, Finset.mem_insert, Finset.mem_singleton] at hzY
          rcases hzY with rfl | rfl <;> tauto
    · obtain ⟨hzX, _⟩ := mem_partX3_iff.mp h3
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact G.notMem_neighborFinset_self z hzX
      · exact Finset.disjoint_left.mp (disjoint_partX G X).2.1 (mem_partX0Star_iff.mp hx₀).1 h3
      · exact Finset.disjoint_left.mp (disjoint_partX G X).2.2.1 hv₁ h3
      · exact Finset.disjoint_left.mp (disjoint_partX G X).2.2.1 hv₂ h3
      · exact (Finset.mem_sdiff.mp hw₁Y).2 (Finset.mem_insert_of_mem hzX)
      · exact (Finset.mem_sdiff.mp hw₂Y).2 (Finset.mem_insert_of_mem hzX)
  let f : Fin 6 → V | 0 => u | 1 => x₀ | 2 => v₁ | 3 => v₂ | 4 => w₁ | 5 => w₂
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab <;>
      (first
        | rfl | exact absurd hab hux₀.ne | exact absurd hab.symm hux₀.ne
        | exact absurd hab huv₁.ne | exact absurd hab.symm huv₁.ne
        | exact absurd hab huv₂.ne | exact absurd hab.symm huv₂.ne
        | exact absurd hab hne_uw₁ | exact absurd hab.symm hne_uw₁
        | exact absurd hab hne_uw₂ | exact absurd hab.symm hne_uw₂
        | exact absurd hab hx₀v₁ | exact absurd hab.symm hx₀v₁
        | exact absurd hab hx₀v₂ | exact absurd hab.symm hx₀v₂
        | exact absurd hab hx₀w₁ | exact absurd hab.symm hx₀w₁
        | exact absurd hab hx₀w₂ | exact absurd hab.symm hx₀w₂
        | exact absurd hab hv12 | exact absurd hab.symm hv12
        | exact absurd hab hv₁w₁.ne | exact absurd hab.symm hv₁w₁.ne
        | exact absurd hab hv₁w₂.ne | exact absurd hab.symm hv₁w₂.ne
        | exact absurd hab hv₂w₁.ne | exact absurd hab.symm hv₂w₁.ne
        | exact absurd hab hv₂w₂.ne | exact absurd hab.symm hv₂w₂.ne
        | exact absurd hab hw12 | exact absurd hab.symm hw12)
  let toF : Fin 6 → {z : V | z ∉ partX3 G X} := fun i ↦ ⟨f i, (hmem_z (f i)).mpr <| by
    fin_cases i <;> simp [f]⟩
  have hbij : Function.Bijective toF :=
    ⟨fun a b h ↦ hf_inj (Subtype.ext_iff.mp h), fun ⟨z, hz⟩ ↦ by
      rcases (hmem_z z).mp hz with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]⟩
  have hnx₀ : ∀ y, y ≠ u → ¬ G.Adj x₀ y := fun y hyu h ↦ hyu (hx₀_adj h)
  have hadj_lt : ∀ a b : Fin 6, a.1 < b.1 → (G.Adj (f a) (f b) ↔ graphH2c.Adj a b) := by
    intro a b hlt
    fin_cases a <;> fin_cases b <;> try exact absurd hlt (by decide)
    all_goals dsimp [f]
    · exact iff_of_true hux₀ (by decide)
    · exact iff_of_true huv₁ (by decide)
    · exact iff_of_true huv₂ (by decide)
    · exact iff_of_false hnuw₁ (by decide)
    · exact iff_of_false hnuw₂ (by decide)
    · exact iff_of_false (hnx₀ v₁ huv₁.ne.symm) (by decide)
    · exact iff_of_false (hnx₀ v₂ huv₂.ne.symm) (by decide)
    · exact iff_of_false (hnx₀ w₁ hne_uw₁.symm) (by decide)
    · exact iff_of_false (hnx₀ w₂ hne_uw₂.symm) (by decide)
    · exact iff_of_true hv₁v₂ (by decide)
    · exact iff_of_true hv₁w₁ (by decide)
    · exact iff_of_true hv₁w₂ (by decide)
    · exact iff_of_true hv₂w₁ (by decide)
    · exact iff_of_true hv₂w₂ (by decide)
    · exact iff_of_false hnw₁w₂ (by decide)
  have hadj : ∀ a b : Fin 6, G.Adj (toF a).1 (toF b).1 ↔ graphH2c.Adj a b := fun a b ↦ by
    change G.Adj (f a) (f b) ↔ graphH2c.Adj a b
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact hadj_lt a b hlt
    · have hab : a = b := Fin.ext heq
      subst hab; exact iff_of_false (G.loopless.irrefl _) (graphH2c.loopless.irrefl _)
    · rw [G.adj_comm, graphH2c.adj_comm]; exact hadj_lt b a hgt
  let eH : G.induce {z : V | z ∉ partX3 G X} ≃g graphH2c := isoInduceBijSymm toF hbij hadj
  have heH : eH ⟨u, fun h ↦ G.notMem_neighborFinset_self u (mem_partX3_iff.mp h).1⟩ = 0 :=
    isoInduceBijSymm_anchor toF hbij hadj 0
  exact false_of_induce_not_mem_partX3_iso_lt_graphK11 hDCC1 hconn hmax hcut eH heH
    (by decide : 2 ≤ 6) (Fintype.card_fin 6) adjSpectralRadius_graphH2c_lt_graphK11
    fun r hr ↦ adjSpectralRadius_coalesce_graphH2c_lt_graphK11
      (connected_windmillGraph r) (one_le_degree_windmill_apex hr)

private lemma claim410_Y2_nonempty_false {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u x₀ : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s_eq : partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = {x₀})
    (hY0_e : partY0 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hY2p_e : partY2Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hY1_e : partY1 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hY2_ne : (partY2 G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).Nonempty) : False := by
  classical
  let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
  have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  have hx₀ : x₀ ∈ partX0Star G X Y := hX0s_eq ▸ Finset.mem_singleton_self x₀
  obtain ⟨hX0p_e, hY0p_e⟩ := partX0Prime_partY0Prime_eq_empty_of_partY1_partY2Prime hY1_e hY2p_e
  have hY_eq_Y2 : Y = partY2 G X Y := by
    have hU := partY_union_eq G X Y
    dsimp only [Y] at hU ⊢
    rw [hY0_e, hY0p_e, hY1_e, hY2p_e] at hU
    simpa [Finset.empty_union] using hU.symm
  obtain ⟨heq1, _⟩ :=
    case2_crossEdgeCount_eq1_and_mul hDCC1 hconn h5 hspec hx_eig (hx_pos u) hx_max hcut
  have hcross0 : crossEdgeCount G (partX0Star G X Y) (partY0 G X Y) = 0 := by
    rw [hY0_e, crossEdgeCount_comm, crossEdgeCount_eq_sum_degIn_left]; simp
  obtain ⟨w₀, hw₀⟩ := hY2_ne
  obtain ⟨hw₀Y, p₀, hp₀P2, hp₀w₀⟩ := mem_partY2_iff.mp hw₀
  obtain ⟨c, hcC, p₁, hp₁P2, hp₀₁, hdc2, hfc, hfp₀, _⟩ :=
    exists_other_pendant_of_mem_partX2PendantTwo hP4 hp₀P2
  have hX0s_c : (partX0Star G X Y).card = 1 := by rw [hX0s_eq, Finset.card_singleton]
  have hX0p_c : (partX0Prime G X Y).card = 0 := by rw [hX0p_e, Finset.card_empty]
  have hY0_c : (partY0 G X Y).card = 0 := by rw [hY0_e, Finset.card_empty]
  have hY0p_c : (partY0Prime G X Y).card = 0 := by rw [hY0p_e, Finset.card_empty]
  have hY1_c : (partY1 G X Y).card = 0 := by rw [hY1_e, Finset.card_empty]
  have hY2p_c : (partY2Prime G X Y).card = 0 := by rw [hY2p_e, Finset.card_empty]
  have h1leX2c : 1 ≤ (partX2Center G X).card := Finset.card_pos.mpr ⟨c, hcC⟩
  have h1leY2 : 1 ≤ (partY2 G X Y).card := Finset.card_pos.mpr ⟨w₀, hw₀⟩
  obtain ⟨m, hm⟩ := two_dvd_card_partX1 G X
  have hX1_c : (partX1 G X).card = 0 := by dsimp only [X, Y] at *; omega
  have hX1_e : partX1 G X = ∅ := Finset.card_eq_zero.mp hX1_c
  have hX2c_c : (partX2Center G X).card = 1 := by dsimp only [X, Y] at *; omega
  have hY2_c_lo : 1 ≤ (partY2 G X Y).card := h1leY2
  have hY2_c_hi : (partY2 G X Y).card ≤ 2 := by dsimp only [X, Y] at *; omega
  have hX2c_eq : partX2Center G X = {c} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr hcC) (by rw [Finset.card_singleton, hX2c_c])).symm
  have hX2_card : (partX2 G X).card = 3 := by
    have hsum := sum_degIn_partX2Center hP4
    change ∑ c' ∈ partX2Center G X, degIn G X c' =
      (partX2 G X).card - (partX2Center G X).card at hsum
    rw [hX2c_eq, Finset.sum_singleton, hdc2, Finset.card_singleton] at hsum
    have h32 := three_mul_card_partX2Center_le_card_partX2 hP4
    change 3 * (partX2Center G X).card ≤ (partX2 G X).card at h32
    rw [hX2c_eq, Finset.card_singleton] at h32; omega
  have hc_notP2_0 : c ≠ p₀ := fun h ↦ (mem_partX2PendantTwo_iff.mp hp₀P2).2.1 (h ▸ hcC)
  have hc_notP2_1 : c ≠ p₁ := fun h ↦ (mem_partX2PendantTwo_iff.mp hp₁P2).2.1 (h ▸ hcC)
  have hX2_eq : partX2 G X = {c, p₀, p₁} := (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [(mem_partX2Center_iff.mp hcC).1, (mem_partX2PendantTwo_iff.mp hp₀P2).1,
      (mem_partX2PendantTwo_iff.mp hp₁P2).1]) (by
    rw [Finset.card_insert_of_notMem (by simp [hc_notP2_0, hc_notP2_1]),
      Finset.card_pair hp₀₁.symm, hX2_card])).symm
  have hP2_eq : partX2PendantTwo G X = {p₀, p₁} := Finset.eq_of_subset_of_card_le
    (fun z hz ↦ by
      have hz' : z ∈ partX2 G X := (mem_partX2PendantTwo_iff.mp hz).1
      rw [hX2_eq, Finset.mem_insert] at hz'
      exact hz'.resolve_left fun h ↦ (mem_partX2PendantTwo_iff.mp hz).2.1 (h ▸ hcC))
    (by
      rw [Finset.card_pair hp₀₁.symm]
      exact (Finset.card_pair hp₀₁.symm).symm.trans_le (Finset.card_le_card fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption))
  have hx₀_adj : ∀ {z : V}, G.Adj x₀ z → z = u :=
    fun h ↦ adj_eq_u_of_mem_partX0Star_of_partY0_empty hDCC1 hY0_e hx₀ h
  have hadj_Y2 : ∀ w ∈ partY2 G X Y, G.Adj p₀ w ∧ G.Adj p₁ w := by
    have hadj_only_p01 : ∀ {w z : V}, w ∈ partY2 G X Y → z ∈ X → G.Adj w z → z = p₀ ∨ z = p₁ :=
      fun {w z} hw2 hzX hwz ↦ by
        have hwY : w ∈ Y := hY_eq_Y2 ▸ hw2
        have hm := partX_union_eq G X ▸ hzX; simp only [Finset.mem_union] at hm
        rcases hm with ((hz0 | hz1) | hz2) | hz3
        · rw [← partX0Star_union_partX0Prime G X Y, hX0p_e, Finset.union_empty, hX0s_eq,
            Finset.mem_singleton] at hz0
          exact absurd (hx₀_adj (hz0 ▸ hwz.symm)) (ne_u_of_mem_Y hwY)
        · exact absurd hz1 (hX1_e ▸ Finset.notMem_empty z)
        · rw [hX2_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz2
          rcases hz2 with rfl | rfl | rfl
          · have hm2p := mem_partY2Prime_iff.mpr ⟨hwY, z, hcC, hwz.symm⟩
            dsimp only [X, Y] at hm2p; rw [hY2p_e] at hm2p
            exact absurd hm2p (Finset.notMem_empty w)
          · exact .inl rfl
          · exact .inr rfl
        · exact absurd hwz.symm (degIn_eq_zero_iff.mp (degIn_partY_eq_zero_of_mem_partX3
            hDCC1 hconn hcut hz3) w hwY)
    rcases eq_or_lt_of_le hY2_c_lo with h1 | _
    · obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp h1.symm
      have hw₁2 : w₁ ∈ partY2 G X Y := hw₁_eq ▸ Finset.mem_singleton_self w₁
      have hw₁Y : w₁ ∈ Y := hY_eq_Y2 ▸ hw₁2
      obtain ⟨_, p, hpP2, hpw₁⟩ := mem_partY2_iff.mp hw₁2
      have hother_adj : ∃ p' ∈ partX2PendantTwo G X, p' ≠ p ∧ G.Adj p' w₁ := by
        by_contra! hno
        have hpu : p ≠ u := ((G.mem_neighborFinset u p).mp
          (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hpP2).1).1).ne.symm
        have hw₁p : w₁ ≠ p := (ne_of_mem_X_mem_Y
          (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hpP2).1).1 hw₁Y).symm
        refine false_of_unique_neighbor_ne hconn hcut hpu (ne_u_of_mem_Y hw₁Y) hw₁p fun z hwz ↦ ?_
        by_cases hzY : z ∈ Y
        · rw [hY_eq_Y2, hw₁_eq, Finset.mem_singleton] at hzY
          exact absurd (hzY ▸ hwz) (G.loopless.irrefl w₁)
        · by_cases hzu : z = u
          · exact absurd (hzu ▸ hwz.symm) fun h ↦
              (Finset.mem_sdiff.mp hw₁Y).2 (Finset.mem_insert_of_mem
                ((G.mem_neighborFinset u w₁).mpr h))
          · have hzX : z ∈ X := by
              by_contra hn; exact hzY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzu, hn]⟩)
            rcases hadj_only_p01 hw₁2 hzX hwz with rfl | rfl
            · by_contra hne; exact hno z (hP2_eq ▸ Finset.mem_insert_self _ _) hne hwz.symm
            · by_contra hne
              exact hno z (hP2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne
                hwz.symm
      obtain ⟨p', hp'P2, hpp', hp'w₁⟩ := hother_adj
      intro w hw
      have hww₁ : w = w₁ := Finset.mem_singleton.mp (hw₁_eq ▸ hw)
      subst hww₁
      have hp_mem : p ∈ ({p₀, p₁} : Finset V) := hP2_eq ▸ hpP2
      have hp'_mem : p' ∈ ({p₀, p₁} : Finset V) := hP2_eq ▸ hp'P2
      rcases Finset.mem_insert.mp hp_mem with rfl | hp_eq <;>
        rcases Finset.mem_insert.mp hp'_mem with rfl | hp'_eq
      · exact absurd rfl hpp'
      · exact ⟨hpw₁, (Finset.mem_singleton.mp hp'_eq) ▸ hp'w₁⟩
      · exact ⟨hp'w₁, (Finset.mem_singleton.mp hp_eq) ▸ hpw₁⟩
      · rw [Finset.mem_singleton.mp hp_eq, Finset.mem_singleton.mp hp'_eq] at hpp'
        exact absurd rfl hpp'
    · have hY2_c : (partY2 G X Y).card = 2 := by omega
      have hYc : Y.card = 2 := by rw [hY_eq_Y2, hY2_c]
      have heq_nb := neighborhood_bound_parts h5 hDCC1 hspec hx_pos hx_eig hx_max
      have heXY_eq : crossEdgeCount G X Y =
          crossEdgeCount G (partX2PendantTwo G X) (partY2 G X Y) := by
        have hx0 := crossEdgeCount_partX0Star_eq hDCC1 u
        have h0s : crossEdgeCount G (partX0Star G X Y) Y = 0 := by rw [hx0, hcross0]
        have hx3 := crossEdgeCount_partX3_eq_zero hDCC1 hconn hcut
        have hx2c := crossEdgeCount_partX2Center_eq hDCC1 hconn hcut
        have hx2p := crossEdgeCount_partX2_sdiff_center_eq hDCC1 hconn hcut
        have hX_split : X = partX0Star G X Y ∪ partX2Center G X ∪
            (partX2 G X \ partX2Center G X) ∪ partX3 G X := by
          ext z; simp only [Finset.mem_union, Finset.mem_sdiff]
          refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
          · have hm := partX_union_eq G X ▸ hz; simp only [Finset.mem_union] at hm
            rcases hm with ((hz0 | hz1) | hz2) | hz3
            · rw [← partX0Star_union_partX0Prime G X Y, hX0p_e, Finset.union_empty] at hz0
              exact .inl (.inl (.inl hz0))
            · exact absurd hz1 (hX1_e ▸ Finset.notMem_empty z)
            · exact if h2c : z ∈ partX2Center G X then .inl (.inl (.inr h2c))
                else .inl (.inr ⟨hz2, h2c⟩)
            · exact .inr hz3
          · rcases hz with ((hz0 | hz2c) | ⟨hz2, _⟩) | hz3
            exacts [(mem_partX0_iff.mp (mem_partX0Star_iff.mp hz0).1).1,
              (mem_partX2_iff.mp (mem_partX2Center_iff.mp hz2c).1).1,
              (mem_partX2_iff.mp hz2).1, (mem_partX3_iff.mp hz3).1]
        obtain ⟨_, d03, _, d2⟩ := disjoint_partX G X
        have d0_2c : Disjoint (partX0Star G X Y) (partX2Center G X) :=
          Finset.disjoint_left.mpr fun a ha0 ha2c ↦ Finset.disjoint_left.mp d2
            (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_partX0Star_iff.mp ha0).1))
            (mem_partX2Center_iff.mp ha2c).1
        have d02c_sd : Disjoint (partX0Star G X Y ∪ partX2Center G X)
            (partX2 G X \ partX2Center G X) := Finset.disjoint_left.mpr fun a h02 hsd ↦
          (Finset.mem_union.mp h02).elim (fun ha0 ↦ Finset.disjoint_left.mp d2
            (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_partX0Star_iff.mp ha0).1))
            (Finset.mem_sdiff.mp hsd).1) (Finset.mem_sdiff.mp hsd).2
        have d02_3 : Disjoint (partX0Star G X Y ∪ partX2Center G X ∪
            (partX2 G X \ partX2Center G X)) (partX3 G X) :=
          Finset.disjoint_left.mpr fun a h02 ha3 ↦
          (Finset.mem_union.mp h02).elim (fun h02c ↦ (Finset.mem_union.mp h02c).elim
            (fun ha0 ↦ Finset.disjoint_left.mp d03 (mem_partX0Star_iff.mp ha0).1 ha3)
            (fun h2c ↦ Finset.disjoint_left.mp d2 (Finset.mem_union_right _ ha3)
              (mem_partX2Center_iff.mp h2c).1))
            (fun hsd ↦ Finset.disjoint_left.mp d2 (Finset.mem_union_right _ ha3)
              (Finset.mem_sdiff.mp hsd).1)
        conv_lhs => rw [hX_split]
        rw [crossEdgeCount_union_left G d02_3, crossEdgeCount_union_left G d02c_sd,
          crossEdgeCount_union_left G d0_2c, hx3, add_zero, h0s, zero_add, hx2c.1, hx2c.2,
          hY2p_e, Finset.card_empty, zero_add, hx2p.1]
      have hP2_c : (partX2PendantTwo G X).card = 2 := by rw [hP2_eq, Finset.card_pair hp₀₁.symm]
      have hcross_eq : crossEdgeCount G (partX2PendantTwo G X) (partY2 G X Y) =
          (partX2PendantTwo G X).card * (partY2 G X Y).card := by
        have hle := crossEdgeCount_le_mul_local G (partX2PendantTwo G X) (partY2 G X Y)
        rw [hP2_c, hY2_c] at hle ⊢
        dsimp only [X, Y] at *; omega
      intro w hw
      exact ⟨adj_of_crossEdgeCount_eq_mul hcross_eq (hP2_eq ▸ Finset.mem_insert_self _ _) hw,
        adj_of_crossEdgeCount_eq_mul hcross_eq
          (hP2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hw⟩
  have hindep_Y2 : ∀ w₁ ∈ partY2 G X Y, ∀ w₂ ∈ partY2 G X Y, ¬ G.Adj w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂ hww
    have hc_mem_0 : G.Adj c p₀ := (Finset.mem_filter.mp (hfc ▸ Finset.mem_insert_self _ _)).2
    have hp₀X := (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hp₀P2).1).1
    have hp₁X := (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hp₁P2).1).1
    have hcX := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hcC).1).1
    have hup₀ : G.Adj u p₀ := (G.mem_neighborFinset u p₀).mp hp₀X
    have hup₁ : G.Adj u p₁ := (G.mem_neighborFinset u p₁).mp hp₁X
    have huc : G.Adj u c := (G.mem_neighborFinset u c).mp hcX
    have hw₁Y : w₁ ∈ Y := hY_eq_Y2 ▸ hw₁
    have hw₂Y : w₂ ∈ Y := hY_eq_Y2 ▸ hw₂
    have hnd6 : [p₀, c, u, p₁, w₂, w₁].Nodup := nodup_six_local
      ⟨⟨hc_notP2_0.symm, hup₀.ne.symm, hp₀₁.symm, (hadj_Y2 w₂ hw₂).1.ne, (hadj_Y2 w₁ hw₁).1.ne⟩,
        ⟨huc.ne.symm, hc_notP2_1, ne_of_mem_X_mem_Y hcX hw₂Y, ne_of_mem_X_mem_Y hcX hw₁Y⟩,
        ⟨hup₁.ne, (ne_u_of_mem_Y hw₂Y).symm, (ne_u_of_mem_Y hw₁Y).symm⟩,
        ⟨(hadj_Y2 w₂ hw₂).2.ne, (hadj_Y2 w₁ hw₁).2.ne⟩, hww.ne.symm⟩
    exact hDCC1 (hasDCC1_cycle6_case2 hnd6 hc_mem_0.symm huc.symm hup₁ (hadj_Y2 w₂ hw₂).2 hww.symm
      (hadj_Y2 w₁ hw₁).1.symm (ne_u_of_mem_Y hw₂Y).symm (.inl rfl) (.inr (.inr rfl))
      hup₀.symm (hadj_Y2 w₂ hw₂).1)
  have hmem_z : ∀ z : V, z ∉ partX3 G X ↔
      z = u ∨ z = x₀ ∨ z = c ∨ z = p₀ ∨ z = p₁ ∨ z ∈ partY2 G X Y := fun z ↦ by
    refine ⟨fun hz3 ↦ ?_, fun hz h3 ↦ ?_⟩
    · by_cases hzu : z = u
      · exact .inl hzu
      · by_cases hzX : z ∈ X
        · have hm := partX_union_eq G X ▸ hzX; simp only [Finset.mem_union] at hm
          rcases hm with ((hz0 | hz1) | hz2) | hz3'
          · rw [← partX0Star_union_partX0Prime G X Y, hX0p_e, Finset.union_empty, hX0s_eq,
              Finset.mem_singleton] at hz0
            exact .inr (.inl hz0)
          · exact absurd hz1 (hX1_e ▸ Finset.notMem_empty z)
          · rw [hX2_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases hz2 with rfl | rfl | rfl <;> tauto
          · exact absurd hz3' hz3
        · have hzY : z ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzu, hzX]⟩
          rw [hY_eq_Y2] at hzY; exact .inr (.inr (.inr (.inr (.inr hzY))))
    · obtain ⟨hzX, _⟩ := mem_partX3_iff.mp h3
      rcases hz with rfl | rfl | rfl | rfl | rfl | hzY
      · exact G.notMem_neighborFinset_self z hzX
      · exact Finset.disjoint_left.mp (disjoint_partX G X).2.1 (mem_partX0Star_iff.mp hx₀).1 h3
      · exact (mem_partX2_iff.mp (mem_partX2Center_iff.mp hcC).1).2.2.2 h3
      · exact (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hp₀P2).1).2.2.2 h3
      · exact (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hp₁P2).1).2.2.2 h3
      · have hzY' : z ∈ Y := hY_eq_Y2 ▸ hzY
        exact (Finset.mem_sdiff.mp hzY').2 (Finset.mem_insert_of_mem hzX)
  let eY2 : Fin (partY2 G X Y).card ≃ partY2 G X Y :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let f : Fin (5 + (partY2 G X Y).card) → V := fun i ↦
    if i.1 = 0 then u
    else if i.1 = 1 then x₀
    else if i.1 = 2 then c
    else if i.1 = 3 then p₀
    else if i.1 = 4 then p₁
    else (eY2 ⟨i.1 - 5, by have := i.isLt; omega⟩).1
  have hf_mem : ∀ i, f i ∉ partX3 G X := fun i ↦ (hmem_z (f i)).mpr <| by
    dsimp [f]
    split_ifs
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
    · exact .inr (.inr (.inr (.inr (.inr (eY2 _).2))))
  let toF : Fin (5 + (partY2 G X Y).card) → {z : V | z ∉ partX3 G X} := fun i ↦ ⟨f i, hf_mem i⟩
  have hx₀X := (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₀).1).1
  have hcX := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hcC).1).1
  have hp₀X := (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hp₀P2).1).1
  have hp₁X := (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hp₁P2).1).1
  have hux₀ := (G.mem_neighborFinset u x₀).mp hx₀X
  have huc := (G.mem_neighborFinset u c).mp hcX
  have hup₀ := (G.mem_neighborFinset u p₀).mp hp₀X
  have hup₁ := (G.mem_neighborFinset u p₁).mp hp₁X
  have hx₀c : x₀ ≠ c := ne_of_mem_X0_X2_local (mem_partX0Star_iff.mp hx₀).1
    (mem_partX2Center_iff.mp hcC).1
  have hx₀p₀ : x₀ ≠ p₀ := ne_of_mem_X0_X2_local (mem_partX0Star_iff.mp hx₀).1
    (mem_partX2PendantTwo_iff.mp hp₀P2).1
  have hx₀p₁ : x₀ ≠ p₁ := ne_of_mem_X0_X2_local (mem_partX0Star_iff.mp hx₀).1
    (mem_partX2PendantTwo_iff.mp hp₁P2).1
  have hc_mem_0 : G.Adj c p₀ := (Finset.mem_filter.mp (hfc ▸ Finset.mem_insert_self _ _)).2
  have hc_mem_1 : G.Adj c p₁ :=
    (Finset.mem_filter.mp (hfc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  have hnp₀₁ : ¬ G.Adj p₀ p₁ := fun h ↦ hc_notP2_1
    (Finset.mem_singleton.mp (hfp₀ ▸ Finset.mem_filter.mpr ⟨hp₁X, h⟩)).symm
  have hkind : ∀ i : Fin (5 + (partY2 G X Y).card),
      (i.1 = 0 ∧ f i = u) ∨ (i.1 = 1 ∧ f i = x₀) ∨ (i.1 = 2 ∧ f i = c) ∨
      (i.1 = 3 ∧ f i = p₀) ∨ (i.1 = 4 ∧ f i = p₁) ∨
      (5 ≤ i.1 ∧ ∃ w ∈ partY2 G X Y, f i = w) := fun i ↦ by
    dsimp [f]
    split_ifs with h0 h1 h2 h3 h4
    · exact .inl ⟨h0, rfl⟩
    · exact .inr (.inl ⟨h1, rfl⟩)
    · exact .inr (.inr (.inl ⟨h2, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨h3, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨h4, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨by omega, _, (eY2 _).2, rfl⟩))))
  have hbij : Function.Bijective toF := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · have hf_eq : f a = f b := Subtype.mk.inj hab
      have hne_Y2 : ∀ w ∈ partY2 G X Y,
          w ≠ u ∧ w ≠ x₀ ∧ w ≠ c ∧ w ≠ p₀ ∧ w ≠ p₁ := fun w hw ↦
        let hwY : w ∈ Y := (mem_partY2_iff.mp hw).1
        ⟨ne_u_of_mem_Y hwY, (ne_of_mem_X_mem_Y hx₀X hwY).symm,
          (ne_of_mem_X_mem_Y hcX hwY).symm, (ne_of_mem_X_mem_Y hp₀X hwY).symm,
          (ne_of_mem_X_mem_Y hp₁X hwY).symm⟩
      have f_ge5 : ∀ i : Fin (5 + (partY2 G X Y).card), 5 ≤ i.1 →
          f i = (eY2 ⟨i.1 - 5, by have := i.isLt; omega⟩).1 := fun i hi ↦ by
        dsimp [f]; split_ifs <;> first | rfl | omega
      rcases hkind a with ⟨ha, hfa⟩ | ⟨ha, hfa⟩ | ⟨ha, hfa⟩ | ⟨ha, hfa⟩ | ⟨ha, hfa⟩ |
          ⟨ha, wa, hwa, hfa⟩ <;>
        rcases hkind b with ⟨hb, hfb⟩ | ⟨hb, hfb⟩ | ⟨hb, hfb⟩ | ⟨hb, hfb⟩ | ⟨hb, hfb⟩ |
          ⟨hb, wb, hwb, hfb⟩
      · exact Fin.ext (by omega)
      · exact absurd (hfa ▸ hfb ▸ hf_eq) hux₀.ne
      · exact absurd (hfa ▸ hfb ▸ hf_eq) huc.ne
      · exact absurd (hfa ▸ hfb ▸ hf_eq) hup₀.ne
      · exact absurd (hfa ▸ hfb ▸ hf_eq) hup₁.ne
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm (hne_Y2 wb hwb).1
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm hux₀.ne
      · exact Fin.ext (by omega)
      · exact absurd (hfa ▸ hfb ▸ hf_eq) hx₀c
      · exact absurd (hfa ▸ hfb ▸ hf_eq) hx₀p₀
      · exact absurd (hfa ▸ hfb ▸ hf_eq) hx₀p₁
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm (hne_Y2 wb hwb).2.1
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm huc.ne
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm hx₀c
      · exact Fin.ext (by omega)
      · exact absurd (hfa ▸ hfb ▸ hf_eq) hc_notP2_0
      · exact absurd (hfa ▸ hfb ▸ hf_eq) hc_notP2_1
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm (hne_Y2 wb hwb).2.2.1
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm hup₀.ne
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm hx₀p₀
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm hc_notP2_0
      · exact Fin.ext (by omega)
      · exact absurd (hfa ▸ hfb ▸ hf_eq) hp₀₁.symm
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm (hne_Y2 wb hwb).2.2.2.1
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm hup₁.ne
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm hx₀p₁
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm hc_notP2_1
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm hp₀₁.symm
      · exact Fin.ext (by omega)
      · exact absurd (hfa ▸ hfb ▸ hf_eq).symm (hne_Y2 wb hwb).2.2.2.2
      · exact absurd (hfa ▸ hfb ▸ hf_eq) (hne_Y2 wa hwa).1
      · exact absurd (hfa ▸ hfb ▸ hf_eq) (hne_Y2 wa hwa).2.1
      · exact absurd (hfa ▸ hfb ▸ hf_eq) (hne_Y2 wa hwa).2.2.1
      · exact absurd (hfa ▸ hfb ▸ hf_eq) (hne_Y2 wa hwa).2.2.2.1
      · exact absurd (hfa ▸ hfb ▸ hf_eq) (hne_Y2 wa hwa).2.2.2.2
      · rw [f_ge5 a ha, f_ge5 b hb] at hf_eq
        have hidx := congrArg Fin.val (eY2.injective (Subtype.ext hf_eq))
        dsimp at hidx
        exact Fin.ext (by omega)
    · rcases (hmem_z z).mp hz with rfl | rfl | rfl | rfl | rfl | hzY
      · refine ⟨0, Subtype.ext ?_⟩; dsimp [toF, f]
      · refine ⟨⟨1, by omega⟩, Subtype.ext ?_⟩; dsimp [toF, f]
      · refine ⟨⟨2, by omega⟩, Subtype.ext ?_⟩; dsimp [toF, f]
      · refine ⟨⟨3, by omega⟩, Subtype.ext ?_⟩; dsimp [toF, f]
      · refine ⟨⟨4, by omega⟩, Subtype.ext ?_⟩; dsimp [toF, f]
      · refine ⟨⟨5 + (eY2.symm ⟨z, hzY⟩).1, by have := (eY2.symm ⟨z, hzY⟩).isLt; omega⟩,
          Subtype.ext ?_⟩
        dsimp [toF, f]
        split_ifs <;> try omega
        have hfin : (⟨5 + (eY2.symm ⟨z, hzY⟩).1 - 5, by
            have := (eY2.symm ⟨z, hzY⟩).isLt; omega⟩ : Fin (partY2 G X Y).card) =
            eY2.symm ⟨z, hzY⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
        exact congrArg Subtype.val (eY2.apply_symm_apply ⟨z, hzY⟩)
  have hadj : ∀ a b : Fin (5 + (partY2 G X Y).card),
      G.Adj (toF a).1 (toF b).1 ↔ (graphF0 (partY2 G X Y).card).Adj a b := fun a b ↦ by
    change G.Adj (f a) (f b) ↔ (graphF0 (partY2 G X Y).card).Adj a b
    have hY_non_u : ∀ w ∈ partY2 G X Y, ¬ G.Adj u w := fun w hw h ↦
      (Finset.mem_sdiff.mp (mem_partY2_iff.mp hw).1).2
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w).mpr h))
    have hY_non_c : ∀ w ∈ partY2 G X Y, ¬ G.Adj c w := fun w hw h ↦ by
      have hm2p := mem_partY2Prime_iff.mpr ⟨(mem_partY2_iff.mp hw).1, c, hcC, h⟩
      dsimp only [X, Y] at hm2p; rw [hY2p_e] at hm2p; exact Finset.notMem_empty w hm2p
    have hnx₀_ne : ∀ {z : V}, z ≠ u → ¬ G.Adj x₀ z := fun hzu h ↦ hzu (hx₀_adj h)
    rw [graphF0_adj]
    rcases hkind a with ⟨ha, hfa⟩ | ⟨ha, hfa⟩ | ⟨ha, hfa⟩ | ⟨ha, hfa⟩ | ⟨ha, hfa⟩ |
        ⟨ha, wa, hwa, hfa⟩ <;>
      rcases hkind b with ⟨hb, hfb⟩ | ⟨hb, hfb⟩ | ⟨hb, hfb⟩ | ⟨hb, hfb⟩ | ⟨hb, hfb⟩ |
        ⟨hb, wb, hwb, hfb⟩ <;> rw [hfa, hfb]
    · exact iff_of_false (G.loopless.irrefl _) (by omega)
    · exact iff_of_true hux₀ (by omega)
    · exact iff_of_true huc (by omega)
    · exact iff_of_true hup₀ (by omega)
    · exact iff_of_true hup₁ (by omega)
    · exact iff_of_false (hY_non_u wb hwb) (by omega)
    · exact iff_of_true hux₀.symm (by omega)
    · exact iff_of_false (G.loopless.irrefl _) (by omega)
    · exact iff_of_false (hnx₀_ne huc.ne.symm) (by omega)
    · exact iff_of_false (hnx₀_ne hup₀.ne.symm) (by omega)
    · exact iff_of_false (hnx₀_ne hup₁.ne.symm) (by omega)
    · exact iff_of_false (hnx₀_ne (ne_u_of_mem_Y (mem_partY2_iff.mp hwb).1)) (by omega)
    · exact iff_of_true huc.symm (by omega)
    · exact iff_of_false (fun h ↦ hnx₀_ne huc.ne.symm h.symm) (by omega)
    · exact iff_of_false (G.loopless.irrefl _) (by omega)
    · exact iff_of_true hc_mem_0 (by omega)
    · exact iff_of_true hc_mem_1 (by omega)
    · exact iff_of_false (hY_non_c wb hwb) (by omega)
    · exact iff_of_true hup₀.symm (by omega)
    · exact iff_of_false (fun h ↦ hnx₀_ne hup₀.ne.symm h.symm) (by omega)
    · exact iff_of_true hc_mem_0.symm (by omega)
    · exact iff_of_false (G.loopless.irrefl _) (by omega)
    · exact iff_of_false hnp₀₁ (by omega)
    · exact iff_of_true (hadj_Y2 wb hwb).1 (by omega)
    · exact iff_of_true hup₁.symm (by omega)
    · exact iff_of_false (fun h ↦ hnx₀_ne hup₁.ne.symm h.symm) (by omega)
    · exact iff_of_true hc_mem_1.symm (by omega)
    · exact iff_of_false (fun h ↦ hnp₀₁ h.symm) (by omega)
    · exact iff_of_false (G.loopless.irrefl _) (by omega)
    · exact iff_of_true (hadj_Y2 wb hwb).2 (by omega)
    · exact iff_of_false (fun h ↦ hY_non_u wa hwa h.symm) (by omega)
    · exact iff_of_false (fun h ↦ hnx₀_ne (ne_u_of_mem_Y (mem_partY2_iff.mp hwa).1) h.symm)
        (by omega)
    · exact iff_of_false (fun h ↦ hY_non_c wa hwa h.symm) (by omega)
    · exact iff_of_true (hadj_Y2 wa hwa).1.symm (by omega)
    · exact iff_of_true (hadj_Y2 wa hwa).2.symm (by omega)
    · exact iff_of_false (hindep_Y2 wa hwa wb hwb) (by omega)
  let eH : G.induce {z : V | z ∉ partX3 G X} ≃g graphF0 (partY2 G X Y).card :=
    isoInduceBijSymm toF hbij hadj
  have heH : eH ⟨u, fun h ↦ G.notMem_neighborFinset_self u (mem_partX3_iff.mp h).1⟩ = 0 :=
    isoInduceBijSymm_anchor toF hbij hadj 0
  exact false_of_induce_not_mem_partX3_iso_lt_graphK11 hDCC1 hconn hmax hcut eH heH
    (by omega : 2 ≤ 5 + (partY2 G X Y).card) (Fintype.card_fin _)
    (adjSpectralRadius_graphF0_lt_graphK11 hY2_c_lo hY2_c_hi)
    fun r hr ↦ adjSpectralRadius_coalesce_graphF0_lt_graphK11
      (connected_windmillGraph r) (one_le_degree_windmill_apex hr) hY2_c_lo hY2_c_hi

/-- **Claim 4.10**: when `|X₀*| = 1` and `Y₀ = ∅`,
`partX1 G X = ∅ ∧ partX2 G X = ∅`. -/
theorem claim4_10_partX1_partX2_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s : (partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).card = 1)
    (hY0 : partY0 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅) :
    partX1 G (G.neighborFinset u) = ∅ ∧ partX2 G (G.neighborFinset u) = ∅ := by
  classical
  let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
  by_contra hnot
  have h12 : (partX1 G X).Nonempty ∨ (partX2 G X).Nonempty := by
    rw [not_and_or] at hnot
    exact hnot.imp Finset.nonempty_iff_ne_empty.mpr Finset.nonempty_iff_ne_empty.mpr
  obtain ⟨x₀, hX0s_eq⟩ := Finset.card_eq_one.mp hX0s
  have hx₀ : x₀ ∈ partX0Star G X Y := hX0s_eq ▸ Finset.mem_singleton_self x₀
  by_cases hY_e : Y = ∅
  · exact claim410_Y_empty_false hDCC1 hconn hmax hx₀ hY0 hY_e h12
  by_cases hY2p_ne : (partY2Prime G X Y).Nonempty
  · exact claim410_Y2Prime_nonempty_false h5 hDCC1 hconn hspec hx_pos hx_eig hx_max hcut
      hX0s hY0 hY2p_ne
  have hY2p_e : partY2Prime G X Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY2p_ne
  by_cases hY1_ne : (partY1 G X Y).Nonempty
  · obtain ⟨heq1, _⟩ :=
      case2_crossEdgeCount_eq1_and_mul hDCC1 hconn h5 hspec hx_eig (hx_pos u) hx_max hcut
    have hcross0 : crossEdgeCount G (partX0Star G X Y) (partY0 G X Y) = 0 := by
      rw [hY0, crossEdgeCount_comm, crossEdgeCount_eq_sum_degIn_left]; simp
    have hY0_c : (partY0 G X Y).card = 0 := by rw [hY0, Finset.card_empty]
    have hY2p_c : (partY2Prime G X Y).card = 0 := by rw [hY2p_e, Finset.card_empty]
    obtain ⟨w, hw1⟩ := hY1_ne
    obtain ⟨_, v₁, hv₁, _⟩ := mem_partY1_iff.mp hw1
    obtain ⟨v₂, ⟨hv₂X, hv12_adj⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv₁
    obtain ⟨hv₂1, _, _⟩ := mem_partX1_of_mem_partX1_adj hv₁ hv₂X hv12_adj
    have h2leX1 : 2 ≤ (partX1 G X).card :=
      (Finset.card_pair hv12_adj.ne).symm.trans_le (Finset.card_le_card fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hv₁
        · exact (Finset.mem_singleton.mp hz') ▸ hv₂1)
    have h1leY1 : 1 ≤ (partY1 G X Y).card := Finset.card_pos.mpr ⟨w, hw1⟩
    have hX2c_e : partX2Center G X = ∅ :=
      Finset.card_eq_zero.mp (by dsimp only [X, Y] at *; omega)
    have hX2_e : partX2 G X = ∅ := by
      have hsum := sum_degIn_partX2Center (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u)
      change ∑ c ∈ partX2Center G X, degIn G X c =
        (partX2 G X).card - (partX2Center G X).card at hsum
      rw [hX2c_e, Finset.sum_empty, Finset.card_empty, Nat.sub_zero] at hsum
      exact Finset.card_eq_zero.mp hsum.symm
    have hY0p_c : (partY0Prime G X Y).card = 0 := by dsimp only [X, Y] at *; omega
    have hY2_e : partY2 G X Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      obtain ⟨_, p, hp, _⟩ := mem_partY2_iff.mp hz
      exact Finset.notMem_empty p (hX2_e ▸ (mem_partX2PendantTwo_iff.mp hp).1)
    have hY2_c : (partY2 G X Y).card = 0 := by rw [hY2_e, Finset.card_empty]
    have hY0p_e : partY0Prime G X Y = ∅ := Finset.card_eq_zero.mp hY0p_c
    obtain ⟨m, hm⟩ := two_dvd_card_partX1 G X
    have hX1_c : (partX1 G X).card = 2 := by dsimp only [X, Y] at *; omega
    have hX1_eq : partX1 G X = {v₁, v₂} := (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption) (by rw [Finset.card_pair hv12_adj.ne, hX1_c])).symm
    have hY_eq_Y1 : Y = partY1 G X Y := by
      have hU := partY_union_eq G X Y
      dsimp only [Y] at hU ⊢
      rw [hY0, hY0p_e, hY2p_e, hY2_e] at hU
      simpa [Finset.empty_union, Finset.union_empty] using hU.symm
    rcases eq_or_lt_of_le h1leY1 with hY1_1 | hY1_gt1
    · obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hY1_1.symm
      exact claim410_Y1_eq_one_false hDCC1 hconn hmax hcut hX0s_eq hY0 hX1_eq hX2_e
        (by dsimp only [X, Y] at *; omega : (partX0Prime G X Y).card ≤ 1)
        (hY_eq_Y1.trans hw₀_eq)
    · have hX0p_e : partX0Prime G X Y = ∅ :=
        Finset.card_eq_zero.mp (by dsimp only [X, Y] at *; omega)
      exact claim410_Y1_eq_two_false h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max hcut
        hX0s_eq hX0p_e hX1_eq hv12_adj.ne hX2_e hY0 hY0p_e
        (by dsimp only [X, Y] at *; omega) hY2p_e hY2_e
  have hY1_e : partY1 G X Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY1_ne
  have hY2_ne : (partY2 G X Y).Nonempty := by
    by_contra! hY2_e
    obtain ⟨hX0p_e, hY0p_e⟩ := partX0Prime_partY0Prime_eq_empty_of_partY1_partY2Prime hY1_e hY2p_e
    have hU := partY_union_eq G X Y
    dsimp only [Y] at hU hY_e ⊢
    rw [hY0, hY0p_e, hY1_e, hY2p_e, hY2_e] at hU
    simp only [Finset.empty_union] at hU
    exact hY_e hU.symm
  exact claim410_Y2_nonempty_false h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max hcut
    hX0s_eq hY0 hY2p_e hY1_e hY2_ne

end Claim410Rest

/-! ### 2. Complete Case 2 Theorem (`X₀* ≠ ∅`, `|X₀*| + |Y₀| ≤ 4`) -/

section Case2Complete

/-- **Section 4, Case 2 (`\label{double2}`, `main.tex` lines 826–892)**: when `|X₀*| + |Y₀| ≤ 4`
and `(partX0Star G X Y).Nonempty` in a `DCC₁`-free spectral-radius maximizer on `5 ≤ |V|` vertices,
`Fintype.card V = 5` and `G ≃g graphF1`. -/
theorem case2_partX0Star_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hle : (partX0Star G (G.neighborFinset u)
        (Finset.univ \ insert u (G.neighborFinset u))).card +
      (partY0 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u))).card ≤ 4)
    (hne : (partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).Nonempty) :
    Fintype.card V = 5 ∧ Nonempty (G ≃g graphF1) := by
  classical
  let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
  have h1leX0s : 1 ≤ (partX0Star G X Y).card := Finset.card_pos.mpr hne
  have hex0y0 := two_mul_partX0Star_add_three_mul_partY0_le hDCC1 hconn h5 hspec hx_eig
    (hx_pos u) hx_max hcut
  have hmul := crossEdgeCount_le_mul_local G (partX0Star G X Y) (partY0 G X Y)
  dsimp only [X, Y] at hle h1leX0s hex0y0 hmul
  have hX0s_le3 : (partX0Star G X Y).card ≤ 3 := by
    by_contra! h4
    have hY0_0 : (partY0 G X Y).card = 0 := by dsimp only [X, Y] at *; omega
    rw [hY0_0, mul_zero] at hmul
    dsimp only [X, Y] at *; omega
  have hY0_le2 : (partY0 G X Y).card ≤ 2 := by
    by_contra! h3
    have hX0s_1 : (partX0Star G X Y).card = 1 := by dsimp only [X, Y] at *; omega
    exact case2_card_X0Star_one_Y0_pos_false h5 hDCC1 hconn hspec hx_pos hx_eig hx_max hcut
      hX0s_1 (by dsimp only [X, Y] at *; omega)
  by_cases hY0_pos : 1 ≤ (partY0 G X Y).card
  · by_cases hX0s_1 : (partX0Star G X Y).card = 1
    · exact absurd (case2_card_X0Star_one_Y0_pos_false h5 hDCC1 hconn hspec hx_pos hx_eig hx_max
        hcut hX0s_1 hY0_pos) False.elim
    · have h2leX0s : 2 ≤ (partX0Star G X Y).card := by dsimp only [X, Y] at *; omega
      rcases eq_or_lt_of_le hY0_pos with hY0_1 | hY0_gt1
      · exact absurd (case2b_two_or_three_one_false h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max
          hcut h2leX0s hY0_1.symm) False.elim
      · have hY0_eq2 : (partY0 G X Y).card = 2 := by dsimp only [X, Y] at *; omega
        have hX0s_eq2 : (partX0Star G X Y).card = 2 := by dsimp only [X, Y] at *; omega
        exact absurd (case2a_two_two_false h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max hcut
          hX0s_eq2 hY0_eq2) False.elim
  have hY0_c : (partY0 G X Y).card = 0 := by dsimp only [X, Y] at *; omega
  have hY0_e : partY0 G X Y = ∅ := Finset.card_eq_zero.mp hY0_c
  by_cases hX0s_2 : 2 ≤ (partX0Star G X Y).card
  · exact absurd (case2c_partX0Star_two_or_three_false hDCC1 hconn hmax hX0s_2 hY0_e) False.elim
  have hX0s_1 : (partX0Star G X Y).card = 1 := by dsimp only [X, Y] at *; omega
  obtain ⟨hX1_e, hX2_e⟩ := claim4_10_partX1_partX2_empty h5 hDCC1 hconn hmax hspec hx_pos
    hx_eig hx_max hcut hX0s_1 hY0_e
  have hX2c_e : partX2Center G X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
    Finset.notMem_empty c (hX2_e ▸ (mem_partX2Center_iff.mp hc).1)
  have hY1_e : partY1 G X Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
    obtain ⟨_, v, hv, _⟩ := mem_partY1_iff.mp hw
    exact Finset.notMem_empty v (hX1_e ▸ hv)
  have hY2p_e : partY2Prime G X Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
    obtain ⟨_, c, hc, _⟩ := mem_partY2Prime_iff.mp hw
    exact Finset.notMem_empty c (hX2c_e ▸ hc)
  have hY2_e : partY2 G X Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
    obtain ⟨_, v, hv, _⟩ := mem_partY2_iff.mp hw
    exact Finset.notMem_empty v (hX2_e ▸ (mem_partX2PendantTwo_iff.mp hv).1)
  obtain ⟨hX0p_e, hY0p_e⟩ := partX0Prime_partY0Prime_eq_empty_of_partY1_partY2Prime hY1_e hY2p_e
  have hY_e : Y = ∅ := by
    have hU := partY_union_eq G X Y
    dsimp only [Y] at hU ⊢
    rw [hY0_e, hY0p_e, hY1_e, hY2p_e, hY2_e] at hU
    simpa [Finset.empty_union] using hU.symm
  obtain ⟨x₀, hX0s_eq⟩ := Finset.card_eq_one.mp hX0s_1
  have hx₀ : x₀ ∈ partX0Star G X Y := hX0s_eq ▸ Finset.mem_singleton_self x₀
  have hx₀X : x₀ ∈ X := (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₀).1).1
  have hx₀_not3 : x₀ ∉ partX3 G X :=
    Finset.disjoint_left.mp (disjoint_partX G X).2.1 (mem_partX0Star_iff.mp hx₀).1
  have hX_split : ∀ v ∈ X, v = x₀ ∨ v ∈ partX3 G X := fun v hvX ↦ by
    have hm := partX_union_eq G X ▸ hvX; simp only [Finset.mem_union] at hm
    rcases hm with ((hv0 | hv1) | hv2) | hv3
    · rw [← partX0Star_union_partX0Prime G X Y, hX0p_e, Finset.union_empty, hX0s_eq,
        Finset.mem_singleton] at hv0
      exact .inl hv0
    · exact absurd hv1 (hX1_e ▸ Finset.notMem_empty v)
    · exact absurd hv2 (hX2_e ▸ Finset.notMem_empty v)
    · exact .inr hv3
  obtain ⟨iso⟩ := nonempty_iso_windmillPlusK1Graph_of_parts hDCC1 hx₀X hx₀_not3 hX_split hY_e
  set r := (partX3 G X).card / 3
  have hcardV : Fintype.card V = 3 * r + 2 := by
    have hc := Fintype.card_congr iso.toEquiv
    rw [card_windmillPlusK1Graph_vertex] at hc; omega
  have hr1 : 1 ≤ r := by omega
  rcases eq_or_lt_of_le hr1 with hr1_eq | hr2
  · have h5eq : Fintype.card V = 5 := by omega
    have hiso1 : G ≃g windmillPlusK1Graph 1 := hr1_eq ▸ iso
    obtain ⟨isoF1⟩ := windmillPlusK1Graph_one_iso_graphF1
    exact ⟨h5eq, ⟨hiso1.trans isoF1⟩⟩
  · have hlt := adjSpectralRadius_windmillPlusK1Graph_lt_graphK3 hr2
    rw [← iso.adjSpectralRadius_eq] at hlt
    exact absurd (false_of_lt_adjSpectralRadius_of_card_eq hmax
      (by rw [card_graphK3_vertex (by omega)]; exact hcardV.symm)
      (not_hasDCC1_graphK3 (3 * r + 2)) hlt) False.elim

end Case2Complete

end Papers.arxiv_2406_17820

end
