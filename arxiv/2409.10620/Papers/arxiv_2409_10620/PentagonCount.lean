module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reimbay Reimbayev, "The Lower Bound for
   Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$",
   arXiv:2409.10620 (v1), https://arxiv.org/abs/2409.10620. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10620.Pentagons

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Walk Decomposition and Pentagon Count Formula (Theorem 1)

This module completes the proof of Theorem 1 of Reimbay Reimbayev, *"The Lower Bound for Number
of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$"*
(`arXiv:2409.10620v1`), partitioning all $2nk(k-2)^2$ closed walks coded `0 1 2 2 1 0` by their
induced subgraph ($C_5$, $T_1$, or $T_2$) to deduce $p_5 = \frac{1}{5} n k (k - 2)(k - 4)$.

## Main declarations

- `IsUniqueTriangleQuad.walks012210_decomp`: $2nk(k-2)^2 = 10 p_5 + 6 t_1 + 2 t_2$ (Figure 2).
- `IsUniqueTriangleQuad.ten_mul_polyCount_five`,
  `IsUniqueTriangleQuad.polyCount_five_real`: Theorem 1 ($p_5 = \frac{1}{5} n k (k - 2)(k - 4)$).

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Theorem 1 & Figure 2 (`\label{fig2}`, lines 142--173):
    `IsUniqueTriangleQuad.walks012210_decomp`, `IsUniqueTriangleQuad.ten_mul_polyCount_five`,
    `IsUniqueTriangleQuad.polyCount_five_real`.
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph

/-! ### 1. Walk Fiber Decomposition over $C_5$, $T_1$, and $T_2$ -/

section PentagonCountSection

variable {V : Type*}

private noncomputable def pawIso [DecidableEq V] {G : SimpleGraph V}
    {u r a b : V} (hur : G.Adj u r) (hra : G.Adj r a) (hrb : G.Adj r b) (hab : G.Adj a b)
    (hna_ua : ¬ G.Adj u a) (hna_ub : ¬ G.Adj u b) :
    pawGraph ≃g G.induce (({u, r, a, b} : Finset V) : Set V) := by
  let S₀ : Finset V := {u, r, a, b}
  have hne_ur : u ≠ r := hur.ne
  have hne_ua : u ≠ a := fun h ↦ hna_ub (h ▸ hab)
  have hne_ub : u ≠ b := fun h ↦ hna_ua (h ▸ hab.symm)
  have hne_ra : r ≠ a := hra.ne
  have hne_rb : r ≠ b := hrb.ne
  have hne_ab : a ≠ b := hab.ne
  let f : Fin 4 ≃ (S₀ : Set V) :=
    { toFun := ![⟨u, by simp [S₀]⟩, ⟨r, by simp [S₀]⟩, ⟨a, by simp [S₀]⟩, ⟨b, by simp [S₀]⟩]
      invFun := fun x ↦
        if x.1 = u then 0 else if x.1 = r then 1 else if x.1 = a then 2 else 3
      left_inv := fun i ↦ by
        fin_cases i <;>
          simp [hne_ur.symm, hne_ua.symm, hne_ub.symm, hne_ra.symm, hne_rb.symm, hne_ab.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [S₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [hne_ur.symm, hne_ua.symm, hne_ub.symm, hne_ra.symm, hne_rb.symm, hne_ab.symm] }
  change pawGraph ≃g G.induce (S₀ : Set V)
  refine ⟨f, fun {i j} ↦ ?_⟩
  have hna_au : ¬ G.Adj a u := fun h ↦ hna_ua h.symm
  have hna_bu : ¬ G.Adj b u := fun h ↦ hna_ub h.symm
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    first
    | exact iff_of_true (by
        simp [f, comap_adj, hur, hur.symm, hra, hra.symm, hrb, hrb.symm, hab, hab.symm])
        (by decide)
    | exact iff_of_false (by simp [f, comap_adj, hna_ua, hna_ub, hna_au, hna_bu]) (by decide)

private noncomputable def houseIso [DecidableEq V] {G : SimpleGraph V}
    {a b c d z : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hzb : G.Adj z b) (hzc : G.Adj z c)
    (hna_ac : ¬ G.Adj a c) (hna_bd : ¬ G.Adj b d) (hna_za : ¬ G.Adj z a) (hna_zd : ¬ G.Adj z d)
    (hne_ac : a ≠ c) (hne_bd : b ≠ d) (hne_za : z ≠ a) (hne_zd : z ≠ d) :
    houseGraph ≃g G.induce (({a, b, c, d, z} : Finset V) : Set V) := by
  let S₀ : Finset V := {a, b, c, d, z}
  have hne_ab : a ≠ b := hab.ne
  have hne_ad : a ≠ d := hda.ne.symm
  have hne_bc : b ≠ c := hbc.ne
  have hne_bz : b ≠ z := hzb.ne.symm
  have hne_cd : c ≠ d := hcd.ne
  have hne_cz : c ≠ z := hzc.ne.symm
  let f : Fin 5 ≃ (S₀ : Set V) :=
    { toFun := ![⟨a, by simp [S₀]⟩, ⟨b, by simp [S₀]⟩, ⟨c, by simp [S₀]⟩,
        ⟨d, by simp [S₀]⟩, ⟨z, by simp [S₀]⟩]
      invFun := fun x ↦
        if x.1 = a then 0 else if x.1 = b then 1 else if x.1 = c then 2 else
        if x.1 = d then 3 else 4
      left_inv := fun i ↦ by
        fin_cases i <;>
          simp [hne_ab.symm, hne_ac.symm, hne_ad.symm, hne_za,
            hne_bc.symm, hne_bd.symm, hne_bz.symm, hne_cd.symm, hne_cz.symm, hne_zd]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [S₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          simp [hne_ab.symm, hne_ac.symm, hne_ad.symm, hne_za,
            hne_bc.symm, hne_bd.symm, hne_bz.symm, hne_cd.symm, hne_cz.symm, hne_zd] }
  change houseGraph ≃g G.induce (S₀ : Set V)
  refine ⟨f, fun {i j} ↦ ?_⟩
  have hna_ca : ¬ G.Adj c a := fun h ↦ hna_ac h.symm
  have hna_db : ¬ G.Adj d b := fun h ↦ hna_bd h.symm
  have hna_az : ¬ G.Adj a z := fun h ↦ hna_za h.symm
  have hna_dz : ¬ G.Adj d z := fun h ↦ hna_zd h.symm
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    first
    | exact iff_of_true (by
        simp [f, comap_adj, hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm, hda, hda.symm,
          hzb, hzb.symm, hzc, hzc.symm]) (by decide)
    | exact iff_of_false (by
        simp [f, comap_adj, hna_ac, hna_ca, hna_bd, hna_db, hna_za, hna_az, hna_zd, hna_dz])
        (by decide)

private noncomputable def cycleFiveIso [DecidableEq V] {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hna02 : ¬ G.Adj v₀ v₂) (hna03 : ¬ G.Adj v₀ v₃)
    (hna13 : ¬ G.Adj v₁ v₃) (hna14 : ¬ G.Adj v₁ v₄) (hna24 : ¬ G.Adj v₂ v₄)
    (hne02 : v₀ ≠ v₂) (hne03 : v₀ ≠ v₃) (hne13 : v₁ ≠ v₃) (hne14 : v₁ ≠ v₄) (hne24 : v₂ ≠ v₄) :
    cycleGraph 5 ≃g G.induce (({v₀, v₁, v₂, v₃, v₄} : Finset V) : Set V) := by
  let S₀ : Finset V := {v₀, v₁, v₂, v₃, v₄}
  have hne01 : v₀ ≠ v₁ := h01.ne
  have hne04 : v₀ ≠ v₄ := h40.ne.symm
  have hne12 : v₁ ≠ v₂ := h12.ne
  have hne23 : v₂ ≠ v₃ := h23.ne
  have hne34 : v₃ ≠ v₄ := h34.ne
  let f : Fin 5 ≃ (S₀ : Set V) :=
    { toFun := ![⟨v₀, by simp [S₀]⟩, ⟨v₁, by simp [S₀]⟩, ⟨v₂, by simp [S₀]⟩,
        ⟨v₃, by simp [S₀]⟩, ⟨v₄, by simp [S₀]⟩]
      invFun := fun x ↦
        if x.1 = v₀ then 0 else if x.1 = v₁ then 1 else if x.1 = v₂ then 2 else
        if x.1 = v₃ then 3 else 4
      left_inv := fun i ↦ by
        fin_cases i <;>
          simp [hne01.symm, hne02.symm, hne03.symm, hne04.symm,
            hne12.symm, hne13.symm, hne14.symm, hne23.symm, hne24.symm, hne34.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [S₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          simp [hne01.symm, hne02.symm, hne03.symm, hne04.symm,
            hne12.symm, hne13.symm, hne14.symm, hne23.symm, hne24.symm, hne34.symm] }
  change cycleGraph 5 ≃g G.induce (S₀ : Set V)
  refine ⟨f, fun {i j} ↦ ?_⟩
  have hna20 : ¬ G.Adj v₂ v₀ := fun h ↦ hna02 h.symm
  have hna30 : ¬ G.Adj v₃ v₀ := fun h ↦ hna03 h.symm
  have hna31 : ¬ G.Adj v₃ v₁ := fun h ↦ hna13 h.symm
  have hna41 : ¬ G.Adj v₄ v₁ := fun h ↦ hna14 h.symm
  have hna42 : ¬ G.Adj v₄ v₂ := fun h ↦ hna24 h.symm
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    first
    | exact iff_of_true (by
        simp [f, comap_adj, h01, h01.symm, h12, h12.symm, h23, h23.symm,
          h34, h34.symm, h40, h40.symm]) (by decide)
    | exact iff_of_false (by
        simp [f, comap_adj, hna02, hna20, hna03, hna30, hna13, hna31,
          hna14, hna41, hna24, hna42]) (by decide)

private lemma not_iso_house_cycleFive : ¬ Nonempty (houseGraph ≃g cycleGraph 5) := by
  rintro ⟨φ⟩
  let E1 := (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p ↦ houseGraph.Adj p.1 p.2
  let E2 := (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p ↦ (cycleGraph 5).Adj p.1 p.2
  have hcard : E1.card = E2.card := by
    refine Finset.card_bij (fun (p : Fin 5 × Fin 5) _ ↦ (φ p.1, φ p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [E1, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact φ.map_adj_iff.mpr hp
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (φ.injective (Prod.mk.inj hEq).1) (φ.injective (Prod.mk.inj hEq).2)
    · intro q hq
      simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(φ.symm q.1, φ.symm q.2), ?_, ?_⟩
      · simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact φ.symm.map_adj_iff.mpr hq
      · ext <;> simp
  have h1 : E1.card = 12 := by decide
  have h2 : E2.card = 10 := by decide
  omega

private lemma induce_congr_eq {G : SimpleGraph V} {H : SimpleGraph (Fin 5)}
    {S₁ S₂ : Finset V} (hEq : S₁ = S₂) (hiso : Nonempty (H ≃g G.induce (S₂ : Set V))) :
    Nonempty (H ≃g G.induce (S₁ : Set V)) := by
  subst hEq; exact hiso

private lemma walk_five_vertex_iso [DecidableEq V] {G : SimpleGraph V}
    (hG : IsUniqueTriangleQuad G) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hne02 : v₀ ≠ v₂) (hna02 : ¬ G.Adj v₀ v₂)
    (hne03 : v₀ ≠ v₃) (hna03 : ¬ G.Adj v₀ v₃)
    (hv4_not : v₄ ∉ ({v₀, v₁, v₂, v₃} : Finset V)) :
    let S : Finset V := {v₀, v₁, v₂, v₃, v₄}
    S.card = 5 ∧
      (Nonempty (cycleGraph 5 ≃g G.induce (S : Set V)) ∨
        Nonempty (houseGraph ≃g G.induce (S : Set V))) := by
  intro S
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv4_not
  push Not at hv4_not
  obtain ⟨hne40, hne41, hne42, hne43⟩ := hv4_not
  have hne13 : v₁ ≠ v₃ := fun h ↦ hna03 (h ▸ h01)
  have hne14 : v₁ ≠ v₄ := hne41.symm
  have hne24 : v₂ ≠ v₄ := hne42.symm
  have hcardS : S.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [h01.ne, hne02, hne03, hne40.symm]),
      Finset.card_insert_of_notMem (by simp [h12.ne, hne13, hne14]),
      Finset.card_insert_of_notMem (by simp [h23.ne, hne24]),
      Finset.card_pair h34.ne]
  refine ⟨hcardS, ?_⟩
  have h_not_13_14 : ¬ (G.Adj v₁ v₃ ∧ G.Adj v₁ v₄) := by
    rintro ⟨h13, h14⟩
    have t1 : v₀ = hG.uniqueTrianglePartner h14 := hG.uniqueTrianglePartner_eq h14 h01.symm h40
    have t2 : v₃ = hG.uniqueTrianglePartner h14 := hG.uniqueTrianglePartner_eq h14 h13 h34.symm
    exact hne03 (t1.trans t2.symm)
  have h_not_13_24 : ¬ (G.Adj v₁ v₃ ∧ G.Adj v₂ v₄) := by
    rintro ⟨h13, h24⟩
    have t1 : v₁ = hG.uniqueTrianglePartner h23 :=
      hG.uniqueTrianglePartner_eq h23 h12.symm h13.symm
    have t2 : v₄ = hG.uniqueTrianglePartner h23 :=
      hG.uniqueTrianglePartner_eq h23 h24 h34
    exact hne14 (t1.trans t2.symm)
  have h_not_14_24 : ¬ (G.Adj v₁ v₄ ∧ G.Adj v₂ v₄) := by
    rintro ⟨h14, h24⟩
    have t1 : v₀ = hG.uniqueTrianglePartner h14 := hG.uniqueTrianglePartner_eq h14 h01.symm h40
    have t2 : v₂ = hG.uniqueTrianglePartner h14 := hG.uniqueTrianglePartner_eq h14 h12 h24.symm
    exact hne02 (t1.trans t2.symm)
  by_cases h13 : G.Adj v₁ v₃
  · have hna14 : ¬ G.Adj v₁ v₄ := fun h ↦ h_not_13_14 ⟨h13, h⟩
    have hna24 : ¬ G.Adj v₂ v₄ := fun h ↦ h_not_13_24 ⟨h13, h⟩
    have hS_eq : S = {v₄, v₃, v₁, v₀, v₂} := by
      ext x; simp only [S, Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    refine Or.inr (induce_congr_eq hS_eq ⟨?_⟩)
    exact houseIso h34.symm h13.symm h01.symm h40.symm h23 h12.symm
      (fun h ↦ hna14 h.symm) (fun h ↦ hna03 h.symm)
      hna24 (fun h ↦ hna02 h.symm)
      hne14.symm hne03.symm hne24 hne02.symm
  · by_cases h14 : G.Adj v₁ v₄
    · have hna24 : ¬ G.Adj v₂ v₄ := fun h ↦ h_not_14_24 ⟨h14, h⟩
      have hS_eq : S = {v₂, v₁, v₄, v₃, v₀} := by
        ext x; simp only [S, Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
      refine Or.inr (induce_congr_eq hS_eq ⟨?_⟩)
      exact houseIso h12.symm h14 h34.symm h23.symm h01 h40.symm
        hna24 h13 (fun h ↦ hna02 h) hna03
        hne24 hne13 hne02 hne03
    · by_cases h24 : G.Adj v₂ v₄
      · have hS_eq : S = {v₁, v₂, v₄, v₀, v₃} := by
          ext x; simp only [S, Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
        refine Or.inr (induce_congr_eq hS_eq ⟨?_⟩)
        exact houseIso h12 h24 h40 h01 h23.symm h34
          h14 (fun h ↦ hna02 h.symm) (fun h ↦ h13 h.symm) (fun h ↦ hna03 h.symm)
          hne14 hne02.symm hne13.symm hne03.symm
      · exact Or.inl ⟨cycleFiveIso h01 h12 h23 h34 h40 hna02 hna03 h13 h14 h24
          hne02 hne03 hne13 hne14 hne24⟩

private def walkSupp [DecidableEq V] (w : V × V × V × V × V) : Finset V :=
  {w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2}

private lemma exists_indices_of_walkSupp_eq [DecidableEq V] {S : Finset V} {m : ℕ}
    {f : Fin m → S} (hS_eq : S = Finset.univ.image fun i ↦ (f i).1)
    {v₀ v₁ v₂ v₃ v₄ : V} (hsupp : walkSupp (v₀, v₁, v₂, v₃, v₄) = S) :
    ∃ i0 i1 i2 i3 i4 : Fin m,
      (f i0).1 = v₀ ∧ (f i1).1 = v₁ ∧ (f i2).1 = v₂ ∧ (f i3).1 = v₃ ∧ (f i4).1 = v₄ := by
  have hm : ∀ x ∈ ({v₀, v₁, v₂, v₃, v₄} : Finset V), ∃ i : Fin m, (f i).1 = x := by
    intro x hx
    change x ∈ walkSupp (v₀, v₁, v₂, v₃, v₄) at hx
    rw [hsupp, hS_eq, Finset.mem_image] at hx
    obtain ⟨i, _, hi⟩ := hx
    exact ⟨i, hi⟩
  obtain ⟨i0, h0⟩ := hm v₀ (by simp)
  obtain ⟨i1, h1⟩ := hm v₁ (by simp)
  obtain ⟨i2, h2⟩ := hm v₂ (by simp)
  obtain ⟨i3, h3⟩ := hm v₃ (by simp)
  obtain ⟨i4, h4⟩ := hm v₄ (by simp)
  exact ⟨i0, i1, i2, i3, i4, h0, h1, h2, h3, h4⟩

private lemma card_walks012210_fiber_c5 [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hcardS : S.card = 5)
    (φ : cycleGraph 5 ≃g G.induce (S : Set V)) :
    ((walks012210 G).filter fun w ↦ walkSupp w = S).card = 10 := by
  have hinj : Function.Injective (fun i : Fin 5 ↦ (φ i).1) :=
    Subtype.val_injective.comp φ.injective
  have hadj : ∀ i j : Fin 5, G.Adj (φ i).1 (φ j).1 ↔ (cycleGraph 5).Adj i j := fun i j ↦
    φ.map_adj_iff (v := i) (w := j)
  have hS_eq : S = Finset.univ.image (fun i : Fin 5 ↦ (φ i).1) := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact (φ i).2
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcardS]
  let g : Fin 5 × Bool → V × V × V × V × V := fun p ↦
    if p.2 then ((φ p.1).1, (φ (p.1 + 1)).1, (φ (p.1 + 2)).1, (φ (p.1 + 3)).1, (φ (p.1 + 4)).1)
    else ((φ p.1).1, (φ (p.1 + 4)).1, (φ (p.1 + 3)).1, (φ (p.1 + 2)).1, (φ (p.1 + 1)).1)
  have h10 : (Finset.univ : Finset (Fin 5 × Bool)).card = 10 := by decide
  rw [← h10]
  refine (Finset.card_bij (fun (p : Fin 5 × Bool) _ ↦ g p) ?_ ?_ ?_).symm
  · intro ⟨a, b⟩ _
    cases b
    · simp only [Finset.mem_filter, mem_walks012210_iff, g, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨(hadj _ _).mpr (by fin_cases a <;> decide),
        (hadj _ _).mpr (by fin_cases a <;> decide),
        (hadj _ _).mpr (by fin_cases a <;> decide),
        (hadj _ _).mpr (by fin_cases a <;> decide),
        (hadj _ _).mpr (by fin_cases a <;> decide),
        hinj.ne (by fin_cases a <;> decide),
        fun h ↦ (by fin_cases a <;> decide : ¬ (cycleGraph 5).Adj a (a + 3)) ((hadj _ _).mp h),
        hinj.ne (by fin_cases a <;> decide),
        fun h ↦ (by fin_cases a <;> decide : ¬ (cycleGraph 5).Adj a (a + 2)) ((hadj _ _).mp h)⟩,
        ?_⟩
      refine Eq.trans ?_ hS_eq.symm
      ext x
      simp only [walkSupp, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
      · rintro ⟨k, rfl⟩
        have hcov : k = a ∨ k = a + 4 ∨ k = a + 3 ∨ k = a + 2 ∨ k = a + 1 := by
          fin_cases a <;> fin_cases k <;> decide
        rcases hcov with rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [Finset.mem_filter, mem_walks012210_iff, g, ↓reduceIte]
      refine ⟨⟨(hadj _ _).mpr (by fin_cases a <;> decide),
        (hadj _ _).mpr (by fin_cases a <;> decide),
        (hadj _ _).mpr (by fin_cases a <;> decide),
        (hadj _ _).mpr (by fin_cases a <;> decide),
        (hadj _ _).mpr (by fin_cases a <;> decide),
        hinj.ne (by fin_cases a <;> decide),
        fun h ↦ (by fin_cases a <;> decide : ¬ (cycleGraph 5).Adj a (a + 2)) ((hadj _ _).mp h),
        hinj.ne (by fin_cases a <;> decide),
        fun h ↦ (by fin_cases a <;> decide : ¬ (cycleGraph 5).Adj a (a + 3)) ((hadj _ _).mp h)⟩,
        ?_⟩
      refine Eq.trans ?_ hS_eq.symm
      ext x
      simp only [walkSupp, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
      · rintro ⟨k, rfl⟩
        have hcov : k = a ∨ k = a + 1 ∨ k = a + 2 ∨ k = a + 3 ∨ k = a + 4 := by
          fin_cases a <;> fin_cases k <;> decide
        rcases hcov with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
    cases b₁ <;> cases b₂ <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at hEq
    · have ha : a₁ = a₂ := hinj (congrArg Prod.fst hEq)
      subst ha; rfl
    · have ha : a₁ = a₂ := hinj (congrArg Prod.fst hEq)
      subst ha
      have h1' : a₁ + 4 = a₁ + 1 := hinj (congrArg (fun x ↦ x.2.1) hEq)
      exact absurd h1' (by fin_cases a₁ <;> decide)
    · have ha : a₁ = a₂ := hinj (congrArg Prod.fst hEq)
      subst ha
      have h1' : a₁ + 1 = a₁ + 4 := hinj (congrArg (fun x ↦ x.2.1) hEq)
      exact absurd h1' (by fin_cases a₁ <;> decide)
    · have ha : a₁ = a₂ := hinj (congrArg Prod.fst hEq)
      subst ha; rfl
  · intro ⟨v₀, v₁, v₂, v₃, v₄⟩ hw
    simp only [Finset.mem_filter, mem_walks012210_iff] at hw
    obtain ⟨⟨h01, h12, h23, h34, h40, hne02, hna02, hne03, hna03⟩, hsupp⟩ := hw
    obtain ⟨i0, i1, i2, i3, i4, rfl, rfl, rfl, rfl, rfl⟩ :=
      exists_indices_of_walkSupp_eq hS_eq hsupp
    have hc := (cycleGraph_five_walks_iff i0 i1 i2 i3 i4).mp
      ⟨(hadj _ _).mp h01, (hadj _ _).mp h12, (hadj _ _).mp h23,
        (hadj _ _).mp h34, (hadj _ _).mp h40,
        fun h ↦ hna02 ((hadj _ _).mpr h), fun h ↦ hna03 ((hadj _ _).mpr h)⟩
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨(i0, true), Finset.mem_univ _, rfl⟩
    · exact ⟨(i0, false), Finset.mem_univ _, rfl⟩

private lemma card_walks012210_fiber_house [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hcardS : S.card = 5)
    (φ : houseGraph ≃g G.induce (S : Set V)) :
    ((walks012210 G).filter fun w ↦ walkSupp w = S).card = 6 := by
  have hinj : Function.Injective (fun i : Fin 5 ↦ (φ i).1) :=
    Subtype.val_injective.comp φ.injective
  have hadj : ∀ i j : Fin 5, G.Adj (φ i).1 (φ j).1 ↔ houseGraph.Adj i j := fun i j ↦
    φ.map_adj_iff (v := i) (w := j)
  have hS_eq : S = Finset.univ.image (fun i : Fin 5 ↦ (φ i).1) := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact (φ i).2
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcardS]
  let tuples : Fin 6 → Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
    ![(0, 1, 4, 2, 3), (0, 3, 2, 4, 1), (3, 2, 4, 1, 0),
      (3, 0, 1, 4, 2), (4, 1, 0, 3, 2), (4, 2, 3, 0, 1)]
  let g : Fin 6 → V × V × V × V × V := fun k ↦
    let t := tuples k
    ((φ t.1).1, (φ t.2.1).1, (φ t.2.2.1).1, (φ t.2.2.2.1).1, (φ t.2.2.2.2).1)
  have h6 : (Finset.univ : Finset (Fin 6)).card = 6 := by decide
  rw [← h6]
  refine (Finset.card_bij (fun (k : Fin 6) _ ↦ g k) ?_ ?_ ?_).symm
  · intro k _
    simp only [Finset.mem_filter, mem_walks012210_iff, g]
    fin_cases k <;>
      · refine ⟨⟨(hadj _ _).mpr (by decide), (hadj _ _).mpr (by decide),
          (hadj _ _).mpr (by decide), (hadj _ _).mpr (by decide),
          (hadj _ _).mpr (by decide), hinj.ne (by decide),
          fun h ↦ (by decide : ¬ houseGraph.Adj _ _) ((hadj _ _).mp h),
          hinj.ne (by decide),
          fun h ↦ (by decide : ¬ houseGraph.Adj _ _) ((hadj _ _).mp h)⟩, ?_⟩
        refine Eq.trans ?_ hS_eq.symm
        ext x
        simp only [walkSupp, tuples, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · intro k₁ _ k₂ _ hEq
    simp only [g] at hEq
    have hi0 := hinj (congrArg Prod.fst hEq)
    have hi1 := hinj (congrArg (fun x ↦ x.2.1) hEq)
    fin_cases k₁ <;> fin_cases k₂ <;>
      first | rfl | exact absurd hi0 (by decide) | exact absurd hi1 (by decide)
  · intro ⟨v₀, v₁, v₂, v₃, v₄⟩ hw
    simp only [Finset.mem_filter, mem_walks012210_iff] at hw
    obtain ⟨⟨h01, h12, h23, h34, h40, hne02, hna02, hne03, hna03⟩, hsupp⟩ := hw
    have hv14 : v₁ ≠ v₄ := by
      intro hEq
      have hle : ({v₀, v₁, v₂, v₃, v₄} : Finset V).card ≤ 4 := by
        have heq4 : ({v₀, v₁, v₂, v₃, v₄} : Finset V) = {v₀, v₁, v₂, v₃} := by
          rw [hEq]; ext x; simp [or_comm, or_left_comm]
        rw [heq4]
        exact (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
              (by simp)) 1)) 1)
      change (walkSupp (v₀, v₁, v₂, v₃, v₄)).card ≤ 4 at hle
      rw [hsupp, hcardS] at hle
      omega
    obtain ⟨i0, i1, i2, i3, i4, rfl, rfl, rfl, rfl, rfl⟩ :=
      exists_indices_of_walkSupp_eq hS_eq hsupp
    have hc := (houseGraph_walks_iff i0 i1 i2 i3 i4).mp
      ⟨(hadj _ _).mp h01, (hadj _ _).mp h12, (hadj _ _).mp h23,
        (hadj _ _).mp h34, (hadj _ _).mp h40,
        fun h ↦ hne02 (congrArg (fun k : Fin 5 ↦ (φ k).1) h),
        fun h ↦ hna02 ((hadj _ _).mpr h),
        fun h ↦ hne03 (congrArg (fun k : Fin 5 ↦ (φ k).1) h),
        fun h ↦ hna03 ((hadj _ _).mpr h),
        fun h ↦ hv14 (congrArg (fun k : Fin 5 ↦ (φ k).1) h)⟩
    rcases hc with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨0, Finset.mem_univ _, rfl⟩
    · exact ⟨1, Finset.mem_univ _, rfl⟩
    · exact ⟨2, Finset.mem_univ _, rfl⟩
    · exact ⟨3, Finset.mem_univ _, rfl⟩
    · exact ⟨4, Finset.mem_univ _, rfl⟩
    · exact ⟨5, Finset.mem_univ _, rfl⟩

private lemma card_walks012210_fiber_paw [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hcardS : S.card = 4)
    (φ : pawGraph ≃g G.induce (S : Set V)) :
    ((walks012210 G).filter fun w ↦ walkSupp w = S).card = 2 := by
  have hinj : Function.Injective (fun i : Fin 4 ↦ (φ i).1) :=
    Subtype.val_injective.comp φ.injective
  have hadj : ∀ i j : Fin 4, G.Adj (φ i).1 (φ j).1 ↔ pawGraph.Adj i j := fun i j ↦
    φ.map_adj_iff (v := i) (w := j)
  have hS_eq : S = Finset.univ.image (fun i : Fin 4 ↦ (φ i).1) := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact (φ i).2
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcardS]
  let g : Bool → V × V × V × V × V := fun b ↦
    if b then ((φ 0).1, (φ 1).1, (φ 2).1, (φ 3).1, (φ 1).1)
    else ((φ 0).1, (φ 1).1, (φ 3).1, (φ 2).1, (φ 1).1)
  have h2 : (Finset.univ : Finset Bool).card = 2 := by decide
  rw [← h2]
  refine (Finset.card_bij (fun (b : Bool) _ ↦ g b) ?_ ?_ ?_).symm
  · intro b _
    cases b <;>
      simp only [Finset.mem_filter, mem_walks012210_iff, g, Bool.false_eq_true, ↓reduceIte] <;>
      · refine ⟨⟨(hadj _ _).mpr (by decide), (hadj _ _).mpr (by decide),
          (hadj _ _).mpr (by decide), (hadj _ _).mpr (by decide),
          (hadj _ _).mpr (by decide), hinj.ne (by decide),
          fun h ↦ (by decide : ¬ pawGraph.Adj _ _) ((hadj _ _).mp h),
          hinj.ne (by decide),
          fun h ↦ (by decide : ¬ pawGraph.Adj _ _) ((hadj _ _).mp h)⟩, ?_⟩
        refine Eq.trans ?_ hS_eq.symm
        ext x
        simp only [walkSupp, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · intro b₁ _ b₂ _ hEq
    cases b₁ <;> cases b₂ <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at hEq
    · rfl
    · exact absurd (hinj (congrArg (fun x ↦ x.2.2.1) hEq)) (by decide)
    · exact absurd (hinj (congrArg (fun x ↦ x.2.2.1) hEq)) (by decide)
    · rfl
  · intro ⟨v₀, v₁, v₂, v₃, v₄⟩ hw
    simp only [Finset.mem_filter, mem_walks012210_iff] at hw
    obtain ⟨⟨h01, h12, h23, h34, h40, hne02, hna02, hne03, hna03⟩, hsupp⟩ := hw
    obtain ⟨i0, i1, i2, i3, i4, rfl, rfl, rfl, rfl, rfl⟩ :=
      exists_indices_of_walkSupp_eq hS_eq hsupp
    have hc := (pawGraph_walks_iff i0 i1 i2 i3 i4).mp
      ⟨(hadj _ _).mp h01, (hadj _ _).mp h12, (hadj _ _).mp h23,
        (hadj _ _).mp h34, (hadj _ _).mp h40,
        fun h ↦ hne02 (congrArg (fun k : Fin 4 ↦ (φ k).1) h),
        fun h ↦ hna02 ((hadj _ _).mpr h),
        fun h ↦ hne03 (congrArg (fun k : Fin 4 ↦ (φ k).1) h),
        fun h ↦ hna03 ((hadj _ _).mpr h)⟩
    rcases hc with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨true, Finset.mem_univ _, rfl⟩
    · exact ⟨false, Finset.mem_univ _, rfl⟩

/-- Exact walk decomposition of `walks012210` over induced `C_5`, `T_1`, and `T_2` subgraphs:
`(walks012210 G).card = 10 * p_5 + 6 * t_1 + 2 * t_2` (Figure 2). -/
theorem IsUniqueTriangleQuad.walks012210_decomp [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) :
    (walks012210 G).card = 10 * polyCount G 5 + 6 * t1Count G + 2 * t2Count G := by
  classical
  let P5_c5 := ((Finset.univ : Finset V).powersetCard 5).filter
    fun S : Finset V ↦ Nonempty (cycleGraph 5 ≃g G.induce (S : Set V))
  let P5_house := ((Finset.univ : Finset V).powersetCard 5).filter
    fun S : Finset V ↦ Nonempty (houseGraph ≃g G.induce (S : Set V))
  let P4_paw := ((Finset.univ : Finset V).powersetCard 4).filter
    fun S : Finset V ↦ Nonempty (pawGraph ≃g G.induce (S : Set V))
  let W_c5 := (walks012210 G).filter fun w ↦ walkSupp w ∈ P5_c5
  let W_house := (walks012210 G).filter fun w ↦ walkSupp w ∈ P5_house
  let W_paw := (walks012210 G).filter fun w ↦ walkSupp w ∈ P4_paw
  have hdisj_c5_house : Disjoint P5_c5 P5_house := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [P5_c5, P5_house, Finset.mem_filter] at h1 h2
    obtain ⟨φ1⟩ := h1.2
    obtain ⟨φ2⟩ := h2.2
    exact not_iso_house_cycleFive ⟨φ2.trans φ1.symm⟩
  have hdisj_c5_paw : Disjoint P5_c5 P4_paw := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [P5_c5, P4_paw, Finset.mem_filter, Finset.mem_powersetCard] at h1 h2
    omega
  have hdisj_house_paw : Disjoint P5_house P4_paw := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [P5_house, P4_paw, Finset.mem_filter, Finset.mem_powersetCard] at h1 h2
    omega
  have hcover :
      ∀ w ∈ walks012210 G, walkSupp w ∈ P5_c5 ∨ walkSupp w ∈ P5_house ∨ walkSupp w ∈ P4_paw := by
    intro ⟨v₀, v₁, v₂, v₃, v₄⟩ hw
    rw [mem_walks012210_iff] at hw
    obtain ⟨h01, h12, h23, h34, h40, hne02, hna02, hne03, hna03⟩ := hw
    by_cases hv4 : v₄ ∈ ({v₀, v₁, v₂, v₃} : Finset V)
    · have hv4_eq : v₄ = v₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv4
        rcases hv4 with rfl | rfl | rfl | rfl
        · exact absurd h40 G.irrefl
        · rfl
        · exact absurd h40.symm hna02
        · exact absurd h34 G.irrefl
      subst v₄
      have hsupp : walkSupp (v₀, v₁, v₂, v₃, v₁) = {v₀, v₁, v₂, v₃} := by
        ext x; simp [walkSupp, or_comm, or_left_comm]
      have hne13 : v₁ ≠ v₃ := fun h ↦ hna03 (h ▸ h01)
      have hcard4 : ({v₀, v₁, v₂, v₃} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h01.ne, hne02.symm, hne03.symm]),
          Finset.card_insert_of_notMem (by simp [h12.ne, hne13]),
          Finset.card_pair h23.ne]
      refine Or.inr (Or.inr ?_)
      rw [hsupp]
      simp only [P4_paw, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨hcard4, ⟨pawIso h01 h12 h34.symm h23 hna02 hna03⟩⟩
    · obtain ⟨hcard5, hiso⟩ :=
        walk_five_vertex_iso hG h01 h12 h23 h34 h40 hne02.symm hna02 hne03.symm hna03 hv4
      rcases hiso with hc5 | hhouse
      · refine Or.inl ?_
        simp only [P5_c5, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨hcard5, hc5⟩
      · refine Or.inr (Or.inl ?_)
        simp only [P5_house, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and]
        exact ⟨hcard5, hhouse⟩
  have hpart : (walks012210 G).card = W_c5.card + W_house.card + W_paw.card := by
    have h1 : W_c5 ∪ W_house ∪ W_paw = walks012210 G := by
      ext w
      simp only [W_c5, W_house, W_paw, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
      · intro hw
        rcases hcover w hw with h | h | h
        · exact Or.inl (Or.inl ⟨hw, h⟩)
        · exact Or.inl (Or.inr ⟨hw, h⟩)
        · exact Or.inr ⟨hw, h⟩
    have hd12 : Disjoint W_c5 W_house := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [W_c5, W_house, Finset.mem_filter] at h1 h2
      exact Finset.disjoint_left.mp hdisj_c5_house h1.2 h2.2
    have hd123 : Disjoint (W_c5 ∪ W_house) W_paw := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [W_c5, W_house, W_paw, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact Finset.disjoint_left.mp hdisj_c5_paw h h2.2
      · exact Finset.disjoint_left.mp hdisj_house_paw h h2.2
    rw [← h1, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hW_c5_card : W_c5.card = 10 * polyCount G 5 := by
    have hfib : W_c5 = P5_c5.biUnion fun S ↦ (walks012210 G).filter fun w ↦ walkSupp w = S := by
      ext w
      simp only [W_c5, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨hw, hs⟩ ↦ ⟨walkSupp w, hs, hw, rfl⟩, fun ⟨S, hs, hw, hEq⟩ ↦ ⟨hw, hEq ▸ hs⟩⟩
    rw [hfib, Finset.card_biUnion (fun S₁ _ S₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2))]
    have heach : ∀ S ∈ P5_c5, ((walks012210 G).filter fun w ↦ walkSupp w = S).card = 10 := by
      intro S hS
      simp only [P5_c5, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hS
      obtain ⟨hcardS, ⟨φ⟩⟩ := hS
      exact card_walks012210_fiber_c5 G hcardS φ
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm,
      polyCount_def, inducedSubgraphCount_def, Fintype.card_fin]
  have hW_house_card : W_house.card = 6 * t1Count G := by
    have hfib : W_house = P5_house.biUnion fun S ↦
        (walks012210 G).filter fun w ↦ walkSupp w = S := by
      ext w
      simp only [W_house, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨hw, hs⟩ ↦ ⟨walkSupp w, hs, hw, rfl⟩, fun ⟨S, hs, hw, hEq⟩ ↦ ⟨hw, hEq ▸ hs⟩⟩
    rw [hfib, Finset.card_biUnion (fun S₁ _ S₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2))]
    have heach : ∀ S ∈ P5_house, ((walks012210 G).filter fun w ↦ walkSupp w = S).card = 6 := by
      intro S hS
      simp only [P5_house, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hS
      obtain ⟨hcardS, ⟨φ⟩⟩ := hS
      exact card_walks012210_fiber_house G hcardS φ
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm,
      t1Count_def, inducedSubgraphCount_def, Fintype.card_fin]
  have hW_paw_card : W_paw.card = 2 * t2Count G := by
    have hfib : W_paw = P4_paw.biUnion fun S ↦ (walks012210 G).filter fun w ↦ walkSupp w = S := by
      ext w
      simp only [W_paw, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨hw, hs⟩ ↦ ⟨walkSupp w, hs, hw, rfl⟩, fun ⟨S, hs, hw, hEq⟩ ↦ ⟨hw, hEq ▸ hs⟩⟩
    rw [hfib, Finset.card_biUnion (fun S₁ _ S₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2))]
    have heach : ∀ S ∈ P4_paw, ((walks012210 G).filter fun w ↦ walkSupp w = S).card = 2 := by
      intro S hS
      simp only [P4_paw, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hS
      obtain ⟨hcardS, ⟨φ⟩⟩ := hS
      exact card_walks012210_fiber_paw G hcardS φ
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm,
      t2Count_def, inducedSubgraphCount_def, Fintype.card_fin]
  rw [hpart, hW_c5_card, hW_house_card, hW_paw_card]

/-! ### 2. Theorem 1: Exact Pentagon Count $p_5$ -/

/-- **Theorem 1** (cleared-denominator natural-number form): for any nonempty finite graph `G`
satisfying Conditions I--II and regular of degree `k`,
`10 * p_5 = 2 * n * k * (k - 2) * (k - 4)`. -/
theorem IsUniqueTriangleQuad.ten_mul_polyCount_five [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    10 * polyCount G 5 = 2 * Fintype.card V * k * (k - 2) * (k - 4) := by
  classical
  have hprop2 := hG.two_mul_card_eq_sq_add_two hreg
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hc1 : Fintype.card V = 1 := by
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      have := Fintype.card_pos (α := V)
      omega
    rw [hc1] at hprop2
    have hk0 : k = 0 := by
      rcases k with _ | k
      · rfl
      · nlinarith
    have hp5 : polyCount G 5 = 0 := by
      rw [polyCount_def]
      exact inducedSubgraphCount_eq_zero_of_lt _ _ (by rw [hc1, Fintype.card_fin]; omega)
    rw [hc1, hk0, hp5]
  have hk2 : 2 ≤ k := hG.two_le_degree_of_nontrivial hreg
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have heven : Even k := hreg v₀ ▸ hG.even_degree v₀
  have hwalks := hG.card_walks012210 hreg
  have hdecomp := hG.walks012210_decomp
  have ht1 := hG.t1Count_eq
  have ht2 := hG.t2Count_eq hreg
  have hp3 := hG.six_mul_polyCount_three hreg
  have hp4 := hG.eight_mul_polyCount_four hreg
  set n := Fintype.card V
  set p3 := polyCount G 3
  set p4 := polyCount G 4
  set p5 := polyCount G 5
  have h6t1 : 6 * t1Count G = 3 * n * k * (k - 2) := by
    calc 6 * t1Count G = 3 * (8 * p4) := by rw [ht1]; ring
      _ = 3 * (n * k * (k - 2)) := by rw [hp4]
      _ = 3 * n * k * (k - 2) := by ring
  have h2t2 : 2 * t2Count G = n * k * (k - 2) := by
    calc 2 * t2Count G = (k - 2) * (6 * p3) := by rw [ht2]; ring
      _ = (k - 2) * (n * k) := by rw [hp3]
      _ = n * k * (k - 2) := by ring
  have hsum : 10 * p5 + 6 * t1Count G + 2 * t2Count G = 2 * n * k * (k - 2) ^ 2 :=
    hdecomp.symm.trans hwalks
  rw [h6t1, h2t2] at hsum
  rcases lt_or_ge k 4 with hk4 | hk4
  · obtain ⟨m, rfl⟩ := heven
    have hm1 : m = 1 := by omega
    subst hm1
    norm_num at hsum ⊢
    omega
  · have hdiff : 2 * n * k * (k - 2) ^ 2 =
        2 * n * k * (k - 2) * (k - 4) + 3 * n * k * (k - 2) + n * k * (k - 2) := by
      zify [hk2, hk4]
      ring
    omega

/-- **Theorem 1** (`arXiv:2409.10620v1`, line 142): for any nonempty finite graph `G` satisfying
Conditions I--II and regular of degree `k`, the number of induced pentagons is
`p_5 = (1 / 5) * n * k * (k - 2) * (k - 4)`. -/
theorem IsUniqueTriangleQuad.polyCount_five_real [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (polyCount G 5 : ℝ) =
      (1 / 5 : ℝ) * Fintype.card V * k * ((k : ℝ) - 2) * ((k : ℝ) - 4) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have heven : Even k := hreg v₀ ▸ hG.even_degree v₀
  have hten : ((10 * polyCount G 5 : ℕ) : ℝ) =
      ((2 * Fintype.card V * k * (k - 2) * (k - 4) : ℕ) : ℝ) :=
    congrArg Nat.cast (hG.ten_mul_polyCount_five hreg)
  rcases lt_or_ge k 4 with hk4 | hk4
  · obtain ⟨m, rfl⟩ := heven
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl <;> norm_num at hten ⊢ <;> linarith
  · have hk2 : 2 ≤ k := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hk2, Nat.cast_sub hk4] at hten
    push_cast at hten
    linarith

end PentagonCountSection

end Papers.arxiv_2409_10620
