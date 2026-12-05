module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v1), https://arxiv.org/abs/2407.01451v1, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.VertexCriteriaBasic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Torus Derivation of Selected Configurations 1–4

This module derives the exact $b$-shifted vertex stabilizer equations for Selected
Configurations 1–4 (Appendix B, Equations (39)–(44), Figures 11–14) directly from
`IsToricGroundState` on periodic tori in Penghua Chen, Bowen Yan, and Shawn X. Cui,
*Representing arbitrary ground states of the toric code by a restricted Boltzmann machine*
(`arXiv:2407.01451v1`), under standard Lean axioms.

## Main declarations

- `selectedConfig1_of_isToricGroundState`: single-vertex flip equation (Figure 11, Equation (39)).
- `selectedConfig2_pow_of_isToricGroundState`: diagonal flip $L$-th power equation (Figure 12,
  Equation (40)).
- `selectedConfig3_pow_of_isToricGroundState`: anti-diagonal flip $L$-th power equation (Figure 13,
  Equation (41)).
- `selectedConfig4_pow_of_isToricGroundState`: column flip $L_y$-th power equation (Figure 14,
  Equations (42)–(44)).
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

/-- **Selected Configuration 1 ($b$-shifted, Figure 11 / Equation (39))**: for any torus with
$L_x, L_y \ge 3$, flipping vertex $(0, 0)$ yields
$A_+ \cos(b+w_0-w_1-w_2-w_3)\cos(b-w_0+w_1-w_2-w_3)\cos(b-w_0-w_1+w_2-w_3)
\cos(b-w_0-w_1-w_2+w_3) = A_-^5$. -/
theorem selectedConfig1_of_isToricGroundState {b : ℂ} {w : Fin 4 → ℂ} {Lx Ly : ℕ}
    [NeZero Lx] [NeZero Ly] (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (hGS : IsToricGroundState Lx Ly (frrbmState (rescaledVertexParams b w) Lx Ly))
    (hAm : vertexPhaseANeg b w ≠ 0) :
    vertexPhaseAPos b w *
      Complex.cos (b + w 0 - w 1 - w 2 - w 3) * Complex.cos (b - w 0 + w 1 - w 2 - w 3) *
      Complex.cos (b - w 0 - w 1 + w 2 - w 3) * Complex.cos (b - w 0 - w 1 - w 2 + w 3) =
      (vertexPhaseANeg b w) ^ 5 := by
  have hx1 := rescaled_fin_one_ne_zero (by omega : 2 ≤ Lx)
  have hx1n := rescaled_fin_neg_one_ne_zero (by omega : 2 ≤ Lx)
  have hx1p := rescaled_fin_one_ne_neg_one hLx
  have hy1 := rescaled_fin_one_ne_zero (by omega : 2 ≤ Ly)
  have hy1n := rescaled_fin_neg_one_ne_zero (by omega : 2 ≤ Ly)
  have hy1p := rescaled_fin_one_ne_neg_one hLy
  let v0 : Fin Lx × Fin Ly := (0, 0)
  let R : Finset (Fin Lx × Fin Ly) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}
  have hout := activeRegion_out_of_nbr {v0} R fun u hu v hv ↦ by
    rw [Finset.mem_singleton] at hu; subst hu
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [R, v0]
  have hprod := activeVertexProd_eq_of_isToricGroundState (by omega) (by omega) hGS hAm {v0} R hout
  have hnodup : ((0 : Fin Lx), (0 : Fin Ly)) ∉ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset _) ∧
      ((1 : Fin Lx), (0 : Fin Ly)) ∉ ({(-1, 0), (0, 1), (0, -1)} : Finset _) ∧
      ((-1 : Fin Lx), (0 : Fin Ly)) ∉ ({(0, 1), (0, -1)} : Finset _) ∧
      ((0 : Fin Lx), (1 : Fin Ly)) ≠ (0, -1) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      hx1, hx1.symm, hx1n, hx1n.symm, hx1p, hy1.symm, hy1n.symm, hy1p]
  rw [show R.card = 5 by simp only [R, Finset.card_insert_of_notMem hnodup.1,
    Finset.card_insert_of_notMem hnodup.2.1, Finset.card_insert_of_notMem hnodup.2.2.1,
    Finset.card_pair hnodup.2.2.2],
    Finset.prod_insert hnodup.1, Finset.prod_insert hnodup.2.1,
    Finset.prod_insert hnodup.2.2.1, Finset.prod_pair hnodup.2.2.2] at hprod
  have hL : 2 ≤ Lx ∧ 2 ≤ Ly := ⟨by omega, by omega⟩
  have h11x : (1 : Fin Lx) + 1 ≠ 0 := fun h ↦ hx1p (eq_neg_of_add_eq_zero_left h)
  have h11y : (1 : Fin Ly) + 1 ≠ 0 := fun h ↦ hy1p (eq_neg_of_add_eq_zero_left h)
  have hm11x : (-1 : Fin Lx) - 1 ≠ 0 := fun h ↦ h11x (by
    rw [← neg_eq_zero]; convert h using 1; abel)
  have hm11y : (-1 : Fin Ly) - 1 ≠ 0 := fun h ↦ h11y (by
    rw [← neg_eq_zero]; convert h using 1; abel)
  have hc_e (e : TorusEdge Lx Ly) (he : e ∈ vertexEdges v0) :
      spinAtC (flipVertices Lx Ly {v0} (configS1 Lx Ly)) e = 1 := by
    have hne := torusEdgeEnd_ne hL.1 hL.2 e
    rw [mem_vertexEdges_iff_torusEdgeEnd] at he
    rcases he with h1 | h2
    · exact spinAtC_flip_pos1 hL.1 hL.2 (by simp [h1])
        (by rw [Finset.mem_singleton, h1]; exact hne.symm)
    · exact spinAtC_flip_pos2 hL.1 hL.2
        (by rw [Finset.mem_singleton, h2]; exact hne) (by simp [h2])
  have s_v1 : spinAtC (flipVertices Lx Ly {v0} (configS1 Lx Ly)) (vertexEdge1 v0) = 1 :=
    hc_e _ (by rw [mem_vertexEdges_iff]; exact Or.inl rfl)
  have s_v2 : spinAtC (flipVertices Lx Ly {v0} (configS1 Lx Ly)) (vertexEdge2 v0) = 1 :=
    hc_e _ (by rw [mem_vertexEdges_iff]; exact Or.inr (Or.inl rfl))
  have s_v3 : spinAtC (flipVertices Lx Ly {v0} (configS1 Lx Ly)) (vertexEdge3 v0) = 1 :=
    hc_e _ (by rw [mem_vertexEdges_iff]; exact Or.inr (Or.inr (Or.inl rfl)))
  have s_v4 : spinAtC (flipVertices Lx Ly {v0} (configS1 Lx Ly)) (vertexEdge4 v0) = 1 :=
    hc_e _ (by rw [mem_vertexEdges_iff]; exact Or.inr (Or.inr (Or.inr rfl)))
  have sn : ∀ e : TorusEdge Lx Ly, torusEdgeEnd1 e ≠ v0 → torusEdgeEnd2 e ≠ v0 →
      spinAtC (flipVertices Lx Ly {v0} (configS1 Lx Ly)) e = -1 :=
    fun e h1 h2 ↦ spinAtC_flip_neg0 hL.1 hL.2 (by simp [h1]) (by simp [h2])
  have c0 := cos_vertexTerm_eq s_v1 s_v2 s_v3 s_v4
    (by ring : b + w 0 * 1 + w 1 * 1 + w 2 * 1 + w 3 * 1 = b + w 0 + w 1 + w 2 + w 3)
  have c1 := cos_vertexTerm_eq
    (sn (vertexEdge1 (1, 0)) (by simp [v0, hx1]) (by simp [v0, h11x]))
    (sn (vertexEdge2 (1, 0)) (by simp [v0, hx1]) (by simp [v0, hx1]))
    (by simpa [v0, vertexEdge3_def, vertexEdge1_def] using s_v1)
    (sn (vertexEdge4 (1, 0)) (by simp [v0, hx1]) (by simp [v0, hx1]))
    (by ring : b + w 0 * -1 + w 1 * -1 + w 2 * 1 + w 3 * -1 = b - w 0 - w 1 + w 2 - w 3)
  have c2 := cos_vertexTerm_eq
    (by simpa [v0, vertexEdge1_def, vertexEdge3_def] using s_v3)
    (sn (vertexEdge2 (-1, 0)) (by simp [v0, hx1n]) (by simp [v0, hx1n]))
    (sn (vertexEdge3 (-1, 0)) (by simp [v0, hm11x]) (by simp [v0, hx1n]))
    (sn (vertexEdge4 (-1, 0)) (by simp [v0, hx1n]) (by simp [v0, hx1n]))
    (by ring : b + w 0 * 1 + w 1 * -1 + w 2 * -1 + w 3 * -1 = b + w 0 - w 1 - w 2 - w 3)
  have c3 := cos_vertexTerm_eq
    (sn (vertexEdge1 (0, 1)) (by simp [v0, hy1]) (by simp [v0, hy1]))
    (by simpa [v0, vertexEdge2_def, vertexEdge4_def] using s_v4)
    (sn (vertexEdge3 (0, 1)) (by simp [v0, hy1]) (by simp [v0, hy1]))
    (sn (vertexEdge4 (0, 1)) (by simp [v0, hy1]) (by simp [v0, h11y]))
    (by ring : b + w 0 * -1 + w 1 * 1 + w 2 * -1 + w 3 * -1 = b - w 0 + w 1 - w 2 - w 3)
  have c4 := cos_vertexTerm_eq
    (sn (vertexEdge1 (0, -1)) (by simp [v0, hy1n]) (by simp [v0, hy1n]))
    (sn (vertexEdge2 (0, -1)) (by simp [v0, hm11y]) (by simp [v0, hy1n]))
    (sn (vertexEdge3 (0, -1)) (by simp [v0, hy1n]) (by simp [v0, hy1n]))
    (by simpa [v0, vertexEdge4_def, vertexEdge2_def] using s_v2)
    (by ring : b + w 0 * -1 + w 1 * -1 + w 2 * -1 + w 3 * 1 = b - w 0 - w 1 - w 2 + w 3)
  rw [c0, c1, c2, c3, c4, ← vertexPhaseAPos_def] at hprod
  linear_combination hprod

/-- **Selected Configuration 2 ($b$-shifted power, Figure 12 / Equation (40))**: on any $L \times L$
torus ($L \ge 3$), flipping the diagonal vertices $\{(k, k)\}$ yields
$(A_+ \cos(b - w_0 - w_1 + w_2 + w_3) \cos(b + w_0 + w_1 - w_2 - w_3))^L = A_-^{3L}$. -/
theorem selectedConfig2_pow_of_isToricGroundState {b : ℂ} {w : Fin 4 → ℂ} {L : ℕ}
    [NeZero L] (hL : 3 ≤ L)
    (hGS : IsToricGroundState L L (frrbmState (rescaledVertexParams b w) L L))
    (hAm : vertexPhaseANeg b w ≠ 0) :
    (vertexPhaseAPos b w *
      Complex.cos (b - w 0 - w 1 + w 2 + w 3) *
      Complex.cos (b + w 0 + w 1 - w 2 - w 3)) ^ L =
      (vertexPhaseANeg b w) ^ (3 * L) := by
  have hL2 : 2 ≤ L := by omega
  have h1 := rescaled_fin_one_ne_zero hL2
  have h1n := rescaled_fin_one_ne_neg_one hL
  let U : Finset (Fin L × Fin L) := Finset.univ.image (fun k : Fin L ↦ (k, k))
  let R1 : Finset (Fin L × Fin L) := Finset.univ.image (fun k : Fin L ↦ (k + 1, k))
  let R2 : Finset (Fin L × Fin L) := Finset.univ.image (fun k : Fin L ↦ (k, k + 1))
  have memU : ∀ p : Fin L × Fin L, p ∈ U ↔ p.1 = p.2 := fun p ↦ by
    simp only [U, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ rfl, fun h ↦ ⟨p.1, Prod.ext rfl h⟩⟩
  have hd01 : Disjoint U R1 := Finset.disjoint_left.mpr fun p hp0 hp1 ↦ by
    rw [memU] at hp0; rw [Finset.mem_image] at hp1; rcases hp1 with ⟨k, _, rfl⟩
    exact h1 (add_left_cancel (hp0.trans (add_zero k).symm))
  have hd02 : Disjoint U R2 := Finset.disjoint_left.mpr fun p hp0 hp2 ↦ by
    rw [memU] at hp0; rw [Finset.mem_image] at hp2; rcases hp2 with ⟨k, _, rfl⟩
    exact h1 (add_left_cancel (hp0.symm.trans (add_zero k).symm))
  have hd12 : Disjoint R1 R2 := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    rw [Finset.mem_image] at hp1 hp2; rcases hp1 with ⟨a, _, rfl⟩; rcases hp2 with ⟨c, _, hc⟩
    have hx : c = a + 1 := congr_arg Prod.fst hc
    have hy : c + 1 = a := congr_arg Prod.snd hc
    exact h1n <| calc
      (1 : Fin L) = (a + 1) - a := (add_sub_cancel_left a 1).symm
      _ = c - a := by rw [hx]
      _ = c - (c + 1) := by rw [← hy]
      _ = -1 := by abel
  have hout := activeRegion_out_of_nbr U (U ∪ R1 ∪ R2) fun u hu v hv ↦ by
    rw [memU] at hu
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((memU _).mpr hu))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, by ext <;> simp [hu]⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u.1 - 1, Finset.mem_univ _, by ext <;> simp [hu]⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, by ext <;> simp [hu]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u.1 - 1, Finset.mem_univ _, by ext <;> simp [hu]⟩))
  have hc0 : U.card = L := by
    rw [Finset.card_image_of_injective _ (fun a c h ↦ congr_arg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  have hc1 : R1.card = L := by
    rw [Finset.card_image_of_injective _ (fun a c h ↦ congr_arg Prod.snd h), Finset.card_univ,
      Fintype.card_fin]
  have hc2 : R2.card = L := by
    rw [Finset.card_image_of_injective _ (fun a c h ↦ congr_arg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  have hmain := activeThreeBandProd_eq_of_isToricGroundState hL2 hL2 hGS hAm U U R1 R2
    hd01 hd02 hd12 hout
    (c0 := vertexPhaseAPos b w)
    (c1 := Complex.cos (b - w 0 - w 1 + w 2 + w 3))
    (c2 := Complex.cos (b + w 0 + w 1 - w 2 - w 3))
    (fun v hv ↦ by
      rw [memU] at hv
      have n1 : (v.1 + 1, v.2) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1 (add_left_cancel ((hm.trans hv.symm).trans (add_zero v.1).symm))
      have n2 : (v.1, v.2 - 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1 (sub_eq_self.mp (hm.symm.trans hv))
      have n3 : (v.1 - 1, v.2) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1 (sub_eq_self.mp (hm.trans hv.symm))
      have n4 : (v.1, v.2 + 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1 (add_left_cancel ((hm.symm.trans hv).trans (add_zero v.2).symm))
      rw [vertexPhaseAPos_def]
      exact cos_vertexTerm_eq
        (spinAtC_flip_pos1_of hL2 hL2 ((memU _).mpr hv) n1)
        (spinAtC_flip_pos2_of hL2 hL2 n2 ((memU _).mpr hv))
        (spinAtC_flip_pos2_of hL2 hL2 n3 ((memU _).mpr hv))
        (spinAtC_flip_pos1_of hL2 hL2 ((memU _).mpr hv) n4)
        (by ring))
    (fun v hv ↦ by
      rw [Finset.mem_image] at hv; rcases hv with ⟨k, _, rfl⟩
      have nv : (k + 1, k) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1 (add_left_cancel (hm.trans (add_zero k).symm))
      have n1 : ((k + 1) + 1, k) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1n (by calc (1 : Fin L) = ((k + 1) + 1 - (k + 1)) := by abel
          _ = k - (k + 1) := by rw [hm]
          _ = -1 := by abel)
      have n2 : (k + 1, k - 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1n (by calc (1 : Fin L) = (k + 1) - k := by abel
          _ = (k - 1) - k := by rw [hm]
          _ = -1 := by abel)
      have m3 : ((k + 1) - 1, k) ∈ U := (memU _).mpr (by simp [add_sub_cancel_right])
      have m4 : (k + 1, k + 1) ∈ U := (memU _).mpr rfl
      exact cos_vertexTerm_eq
        (spinAtC_flip_neg0_of hL2 hL2 nv n1) (spinAtC_flip_neg0_of hL2 hL2 n2 nv)
        (spinAtC_flip_pos1_of hL2 hL2 m3 nv) (spinAtC_flip_pos2_of hL2 hL2 nv m4) (by ring))
    (fun v hv ↦ by
      rw [Finset.mem_image] at hv; rcases hv with ⟨k, _, rfl⟩
      have nv : (k, k + 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1 (add_left_cancel (hm.symm.trans (add_zero k).symm))
      have m1 : (k + 1, k + 1) ∈ U := (memU _).mpr rfl
      have m2 : (k, (k + 1) - 1) ∈ U := (memU _).mpr (by simp [add_sub_cancel_right])
      have n3 : (k - 1, k + 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1n (by calc (1 : Fin L) = (k + 1) - k := by abel
          _ = (k - 1) - k := by rw [← hm]
          _ = -1 := by abel)
      have n4 : (k, (k + 1) + 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1n (by calc (1 : Fin L) = ((k + 1) + 1) - (k + 1) := by abel
          _ = k - (k + 1) := by rw [← hm]
          _ = -1 := by abel)
      exact cos_vertexTerm_eq
        (spinAtC_flip_pos2_of hL2 hL2 nv m1) (spinAtC_flip_pos1_of hL2 hL2 m2 nv)
        (spinAtC_flip_neg0_of hL2 hL2 n3 nv) (spinAtC_flip_neg0_of hL2 hL2 nv n4) (by ring))
  rw [hc0, hc1, hc2, show L + L + L = 3 * L by omega, ← mul_pow, ← mul_pow] at hmain
  exact hmain

/-- **Selected Configuration 3 ($b$-shifted power, Figure 13 / Equation (41))**: on any $L \times L$
torus ($L \ge 3$), flipping the anti-diagonal vertices $\{(k, -k)\}$ yields
$(A_+ \cos(b - w_0 + w_1 + w_2 - w_3) \cos(b + w_0 - w_1 - w_2 + w_3))^L = A_-^{3L}$. -/
theorem selectedConfig3_pow_of_isToricGroundState {b : ℂ} {w : Fin 4 → ℂ} {L : ℕ}
    [NeZero L] (hL : 3 ≤ L)
    (hGS : IsToricGroundState L L (frrbmState (rescaledVertexParams b w) L L))
    (hAm : vertexPhaseANeg b w ≠ 0) :
    (vertexPhaseAPos b w *
      Complex.cos (b - w 0 + w 1 + w 2 - w 3) *
      Complex.cos (b + w 0 - w 1 - w 2 + w 3)) ^ L =
      (vertexPhaseANeg b w) ^ (3 * L) := by
  have hL2 : 2 ≤ L := by omega
  have h1 := rescaled_fin_one_ne_zero hL2
  have h1n := rescaled_fin_one_ne_neg_one hL
  let U : Finset (Fin L × Fin L) := Finset.univ.image (fun k : Fin L ↦ (k, -k))
  let R1 : Finset (Fin L × Fin L) := Finset.univ.image (fun k : Fin L ↦ (k + 1, -k))
  let R2 : Finset (Fin L × Fin L) := Finset.univ.image (fun k : Fin L ↦ (k, -k - 1))
  have memU : ∀ p : Fin L × Fin L, p ∈ U ↔ p.1 + p.2 = 0 := fun p ↦ by
    simp only [U, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ by rw [← hk]; exact add_neg_cancel k,
      fun h ↦ ⟨p.1, Prod.ext rfl (eq_neg_of_add_eq_zero_right h).symm⟩⟩
  have hd01 : Disjoint U R1 := Finset.disjoint_left.mpr fun p hp0 hp1 ↦ by
    rw [memU] at hp0; rw [Finset.mem_image] at hp1; rcases hp1 with ⟨k, _, rfl⟩
    exact h1 (by simpa [show (k + 1) + -k = 1 by abel] using hp0)
  have hd02 : Disjoint U R2 := Finset.disjoint_left.mpr fun p hp0 hp2 ↦ by
    rw [memU] at hp0; rw [Finset.mem_image] at hp2; rcases hp2 with ⟨k, _, rfl⟩
    exact h1 (by rw [← neg_eq_zero]; simpa [show k + (-k - 1) = -1 by abel] using hp0)
  have hd12 : Disjoint R1 R2 := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    rw [Finset.mem_image] at hp1 hp2; rcases hp1 with ⟨a, _, rfl⟩; rcases hp2 with ⟨c, _, hc⟩
    have hx : c = a + 1 := congr_arg Prod.fst hc
    have hy : -c - 1 = -a := congr_arg Prod.snd hc
    exact h1n (by calc
      (1 : Fin L) = (a + 1) + -a := by abel
      _ = c + (-c - 1) := by rw [← hx, ← hy]
      _ = -1 := by abel)
  have hout := activeRegion_out_of_nbr U (U ∪ R1 ∪ R2) fun u hu v hv ↦ by
    rw [memU] at hu
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((memU _).mpr hu))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _,
          Prod.ext rfl (eq_neg_of_add_eq_zero_right hu).symm⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u.1 - 1, Finset.mem_univ _,
          Prod.ext rfl (by
            dsimp only
            rw [neg_sub, sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-u.1) (-1),
              ← add_assoc, add_neg_cancel, zero_add, (eq_neg_of_add_eq_zero_right hu).symm])⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u.1 - 1, Finset.mem_univ _,
          Prod.ext (sub_add_cancel u.1 1)
            (by
              dsimp only
              rw [neg_sub, sub_eq_add_neg, (eq_neg_of_add_eq_zero_right hu).symm, add_comm])⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _,
          Prod.ext rfl (by rw [(eq_neg_of_add_eq_zero_right hu).symm])⟩)
  have hc0 : U.card = L := by
    rw [Finset.card_image_of_injective _ (fun a c h ↦ congr_arg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  have hc1 : R1.card = L := by
    rw [Finset.card_image_of_injective _ (fun a c h ↦ neg_inj.mp (congr_arg Prod.snd h)),
      Finset.card_univ, Fintype.card_fin]
  have hc2 : R2.card = L := by
    rw [Finset.card_image_of_injective _ (fun a c h ↦ congr_arg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  have hmain := activeThreeBandProd_eq_of_isToricGroundState hL2 hL2 hGS hAm U U R1 R2
    hd01 hd02 hd12 hout
    (c0 := vertexPhaseAPos b w)
    (c1 := Complex.cos (b - w 0 + w 1 + w 2 - w 3))
    (c2 := Complex.cos (b + w 0 - w 1 - w 2 + w 3))
    (fun v hv ↦ by
      rw [memU] at hv
      have n1 : (v.1 + 1, v.2) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1 (by calc (1 : Fin L) = (v.1 + 1) + v.2 - (v.1 + v.2) := by abel
          _ = 0 := by rw [hm, hv, sub_self])
      have n2 : (v.1, v.2 - 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1 (by calc (1 : Fin L) = (v.1 + v.2) - (v.1 + (v.2 - 1)) := by abel
          _ = 0 := by rw [hm, hv, sub_self])
      have n3 : (v.1 - 1, v.2) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1 (by calc (1 : Fin L) = (v.1 + v.2) - ((v.1 - 1) + v.2) := by abel
          _ = 0 := by rw [hm, hv, sub_self])
      have n4 : (v.1, v.2 + 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1 (by calc (1 : Fin L) = v.1 + (v.2 + 1) - (v.1 + v.2) := by abel
          _ = 0 := by rw [hm, hv, sub_self])
      rw [vertexPhaseAPos_def]
      exact cos_vertexTerm_eq
        (spinAtC_flip_pos1_of hL2 hL2 ((memU _).mpr hv) n1)
        (spinAtC_flip_pos2_of hL2 hL2 n2 ((memU _).mpr hv))
        (spinAtC_flip_pos2_of hL2 hL2 n3 ((memU _).mpr hv))
        (spinAtC_flip_pos1_of hL2 hL2 ((memU _).mpr hv) n4)
        (by ring))
    (fun v hv ↦ by
      rw [Finset.mem_image] at hv; rcases hv with ⟨k, _, rfl⟩
      have nv : (k + 1, -k) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1 (by simpa [show (k + 1) + -k = 1 by abel] using hm)
      have n1 : ((k + 1) + 1, -k) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1n (by calc (1 : Fin L) = ((k + 1) + 1 + -k) - 1 := by abel
          _ = -1 := by rw [hm]; abel)
      have m2 : (k + 1, -k - 1) ∈ U := (memU (k + 1, -k - 1)).mpr (by
        rw [sub_eq_add_neg, add_assoc, add_left_comm 1 (-k), add_neg_cancel, add_zero,
          add_neg_cancel])
      have m3 : ((k + 1) - 1, -k) ∈ U := (memU ((k + 1) - 1, -k)).mpr (by
        rw [add_sub_cancel_right, add_neg_cancel])
      have n4 : (k + 1, -k + 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1n (by calc (1 : Fin L) = ((k + 1) + (-k + 1)) - 1 := by abel
          _ = -1 := by rw [hm]; abel)
      exact cos_vertexTerm_eq
        (spinAtC_flip_neg0_of hL2 hL2 nv n1) (spinAtC_flip_pos1_of hL2 hL2 m2 nv)
        (spinAtC_flip_pos1_of hL2 hL2 m3 nv) (spinAtC_flip_neg0_of hL2 hL2 nv n4) (by ring))
    (fun v hv ↦ by
      rw [Finset.mem_image] at hv; rcases hv with ⟨k, _, rfl⟩
      have nv : (k, -k - 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1 (by rw [← neg_eq_zero]; simpa [show k + (-k - 1) = -1 by abel] using hm)
      have m1 : (k + 1, -k - 1) ∈ U := (memU (k + 1, -k - 1)).mpr (by
        rw [sub_eq_add_neg, add_assoc, add_left_comm 1 (-k), add_neg_cancel, add_zero,
          add_neg_cancel])
      have n2 : (k, (-k - 1) - 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1n (by calc (1 : Fin L) = -(k + (-k - 1 - 1)) - 1 := by abel
          _ = -1 := by rw [hm]; abel)
      have n3 : (k - 1, -k - 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact h1n (by calc (1 : Fin L) = -((k - 1) + (-k - 1)) - 1 := by abel
          _ = -1 := by rw [hm]; abel)
      have m4 : (k, (-k - 1) + 1) ∈ U := (memU (k, (-k - 1) + 1)).mpr (by
        rw [sub_add_cancel, add_neg_cancel])
      exact cos_vertexTerm_eq
        (spinAtC_flip_pos2_of hL2 hL2 nv m1) (spinAtC_flip_neg0_of hL2 hL2 n2 nv)
        (spinAtC_flip_neg0_of hL2 hL2 n3 nv) (spinAtC_flip_pos2_of hL2 hL2 nv m4) (by ring))
  rw [hc0, hc1, hc2, show L + L + L = 3 * L by omega, ← mul_pow, ← mul_pow] at hmain
  exact hmain

/-- **Selected Configuration 4 ($b$-shifted power, Figure 14 / Equations (42)–(44))**: on any
torus with $L_x \ge 3, L_y \ge 2$, flipping column $\{(0, y)\}$ yields
$(\cos(b + w_0 - w_1 + w_2 - w_3) \cos(b - w_0 - w_1 + w_2 - w_3)
\cos(b + w_0 - w_1 - w_2 - w_3))^{L_y} = A_-^{3L_y}$. -/
theorem selectedConfig4_pow_of_isToricGroundState {b : ℂ} {w : Fin 4 → ℂ} {Lx Ly : ℕ}
    [NeZero Lx] [NeZero Ly] (hLx : 3 ≤ Lx) (hLy : 2 ≤ Ly)
    (hGS : IsToricGroundState Lx Ly (frrbmState (rescaledVertexParams b w) Lx Ly))
    (hAm : vertexPhaseANeg b w ≠ 0) :
    (Complex.cos (b + w 0 - w 1 + w 2 - w 3) *
      Complex.cos (b - w 0 - w 1 + w 2 - w 3) *
      Complex.cos (b + w 0 - w 1 - w 2 - w 3)) ^ Ly =
      (vertexPhaseANeg b w) ^ (3 * Ly) := by
  have hLx2 : 2 ≤ Lx := by omega
  have hx1 := rescaled_fin_one_ne_zero hLx2
  have hx1n := rescaled_fin_neg_one_ne_zero hLx2
  have hx1p := rescaled_fin_one_ne_neg_one hLx
  let U : Finset (Fin Lx × Fin Ly) := Finset.univ.image (fun y : Fin Ly ↦ ((0 : Fin Lx), y))
  let R1 : Finset (Fin Lx × Fin Ly) := Finset.univ.image (fun y : Fin Ly ↦ ((1 : Fin Lx), y))
  let R2 : Finset (Fin Lx × Fin Ly) := Finset.univ.image (fun y : Fin Ly ↦ ((-1 : Fin Lx), y))
  have memU : ∀ p : Fin Lx × Fin Ly, p ∈ U ↔ p.1 = 0 := fun p ↦ by
    simp only [U, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ rfl, fun h ↦ ⟨p.2, Prod.ext h.symm rfl⟩⟩
  have hd01 : Disjoint U R1 := Finset.disjoint_left.mpr fun p hp0 hp1 ↦ by
    rw [memU] at hp0; rw [Finset.mem_image] at hp1; rcases hp1 with ⟨y, _, rfl⟩; exact hx1 hp0
  have hd02 : Disjoint U R2 := Finset.disjoint_left.mpr fun p hp0 hp2 ↦ by
    rw [memU] at hp0; rw [Finset.mem_image] at hp2; rcases hp2 with ⟨y, _, rfl⟩; exact hx1n hp0
  have hd12 : Disjoint R1 R2 := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    rw [Finset.mem_image] at hp1 hp2; rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, hc⟩
    exact hx1p (congr_arg Prod.fst hc).symm
  have hout := activeRegion_out_of_nbr U (U ∪ R1 ∪ R2) fun u hu v hv ↦ by
    rw [memU] at hu
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((memU _).mpr hu))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u.2, Finset.mem_univ _, by ext <;> simp [hu]⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u.2, Finset.mem_univ _, by ext <;> simp [hu]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((memU _).mpr hu))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((memU _).mpr hu))
  have hc0 : U.card = Ly := by
    rw [Finset.card_image_of_injective _ (fun a c h ↦ congr_arg Prod.snd h), Finset.card_univ,
      Fintype.card_fin]
  have hc1 : R1.card = Ly := by
    rw [Finset.card_image_of_injective _ (fun a c h ↦ congr_arg Prod.snd h), Finset.card_univ,
      Fintype.card_fin]
  have hc2 : R2.card = Ly := by
    rw [Finset.card_image_of_injective _ (fun a c h ↦ congr_arg Prod.snd h), Finset.card_univ,
      Fintype.card_fin]
  have hmain := activeThreeBandProd_eq_of_isToricGroundState hLx2 hLy hGS hAm U U R1 R2
    hd01 hd02 hd12 hout
    (c0 := Complex.cos (b + w 0 - w 1 + w 2 - w 3))
    (c1 := Complex.cos (b - w 0 - w 1 + w 2 - w 3))
    (c2 := Complex.cos (b + w 0 - w 1 - w 2 - w 3))
    (fun v hv ↦ by
      rw [memU] at hv
      have mv : v ∈ U := (memU _).mpr hv
      have n1 : (v.1 + 1, v.2) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm; exact hx1 (by rw [hv, zero_add] at hm; exact hm)
      have m2 : (v.1, v.2 - 1) ∈ U := (memU _).mpr hv
      have n3 : (v.1 - 1, v.2) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm; exact hx1n (by rw [hv, zero_sub] at hm; exact hm)
      have m4 : (v.1, v.2 + 1) ∈ U := (memU _).mpr hv
      exact cos_vertexTerm_eq
        (spinAtC_flip_pos1_of hLx2 hLy mv n1) (spinAtC_flip_neg1_of hLx2 hLy m2 mv)
        (spinAtC_flip_pos2_of hLx2 hLy n3 mv) (spinAtC_flip_neg1_of hLx2 hLy mv m4) (by ring))
    (fun v hv ↦ by
      rw [Finset.mem_image] at hv; rcases hv with ⟨y, _, rfl⟩
      have nv : ((1 : Fin Lx), y) ∉ U := fun h ↦ hx1 ((memU _).mp h)
      have n1 : ((1 : Fin Lx) + 1, y) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact hx1p (by calc (1 : Fin Lx) = (1 + 1) - 1 := by abel
          _ = -1 := by rw [hm, zero_sub])
      have n2 : ((1 : Fin Lx), y - 1) ∉ U := fun h ↦ hx1 ((memU _).mp h)
      have m3 : ((1 : Fin Lx) - 1, y) ∈ U := (memU _).mpr (sub_self 1)
      have n4 : ((1 : Fin Lx), y + 1) ∉ U := fun h ↦ hx1 ((memU _).mp h)
      exact cos_vertexTerm_eq
        (spinAtC_flip_neg0_of hLx2 hLy nv n1) (spinAtC_flip_neg0_of hLx2 hLy n2 nv)
        (spinAtC_flip_pos1_of hLx2 hLy m3 nv) (spinAtC_flip_neg0_of hLx2 hLy nv n4) (by ring))
    (fun v hv ↦ by
      rw [Finset.mem_image] at hv; rcases hv with ⟨y, _, rfl⟩
      have nv : ((-1 : Fin Lx), y) ∉ U := fun h ↦ hx1n ((memU _).mp h)
      have m1 : ((-1 : Fin Lx) + 1, y) ∈ U := (memU _).mpr (neg_add_cancel 1)
      have n2 : ((-1 : Fin Lx), y - 1) ∉ U := fun h ↦ hx1n ((memU _).mp h)
      have n3 : ((-1 : Fin Lx) - 1, y) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact hx1p (by calc (1 : Fin Lx) = -((-1 - 1) + 1) := by abel
          _ = -1 := by rw [hm]; abel)
      have n4 : ((-1 : Fin Lx), y + 1) ∉ U := fun h ↦ hx1n ((memU _).mp h)
      exact cos_vertexTerm_eq
        (spinAtC_flip_pos2_of hLx2 hLy nv m1) (spinAtC_flip_neg0_of hLx2 hLy n2 nv)
        (spinAtC_flip_neg0_of hLx2 hLy n3 nv) (spinAtC_flip_neg0_of hLx2 hLy nv n4) (by ring))
  rw [hc0, hc1, hc2, show Ly + Ly + Ly = 3 * Ly by omega, ← mul_pow, ← mul_pow] at hmain
  exact hmain

end

end Papers.arxiv_2407_01451
