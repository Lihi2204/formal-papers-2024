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

public import Papers.arxiv_2407_01451.VertexSelectedConfigs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Torus Derivation of `VertexCriteriaSystem` and $b_v$-Restriction

This module completes the direct torus derivation of the vertex cosine system
`VertexCriteriaSystem` (Equations (38)–(44), Figure 15) and the $b_v$-restriction
$\cos^4(b - \sum_j w_j) = \cos^4(b + \sum_j w_j)$ (Equations (49)–(50), Figure 16) from
`IsToricGroundState` in Section 5 and Appendix B of Penghua Chen, Bowen Yan, and Shawn X. Cui,
*Representing arbitrary ground states of the toric code by a restricted Boltzmann machine*
(`arXiv:2407.01451v1`), under standard Lean axioms.

## Main declarations

- `selectedConfig5_pow_of_isToricGroundState`: row-flip $L_x$-th power equation (Figure 15,
  Equations (42)–(44)).
- `extraConfig_of_isToricGroundState`: $2 \times 2$ block-flip 12-vertex equation (Figure 16,
  Equation (49)).
- `vertexCriteriaSystem_of_isToricGroundState`: derivation of all seven equations of
  `VertexCriteriaSystem w` from `IsToricGroundState` on $3 \times 3$, $3 \times 4$, $4 \times 3$,
  and $4 \times 4$ tori.
- `vertexBiasTenthPower_of_bShiftedSystem`, `vertexBiasRestriction_of_bShiftedSystem`,
  `vertexBiasRestriction_of_isToricGroundState`: derivation of the $b_v$-restriction Equation (50)
  directly from `IsToricGroundState` on $3 \times 3$ and $4 \times 4$ tori.
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

private lemma fin_one_add_one_eq_two {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) + 1 = 2 :=
  Fin.ext <| by
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 2 < n)]

private lemma fin_two_sub_one_eq_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n) - 1 = 1 := by
  rw [← fin_one_add_one_eq_two hn, add_sub_cancel_right]

/-- **Selected Configuration 5 ($b$-shifted power, Figure 15 / Equations (42)–(44))**: on any
torus with $L_x \ge 2, L_y \ge 3$, flipping row $\{(x, 0)\}$ yields
$(\cos(b - w_0 + w_1 - w_2 + w_3) \cos(b - w_0 + w_1 - w_2 - w_3)
\cos(b - w_0 - w_1 - w_2 + w_3))^{L_x} = A_-^{3L_x}$. -/
theorem selectedConfig5_pow_of_isToricGroundState {b : ℂ} {w : Fin 4 → ℂ} {Lx Ly : ℕ}
    [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 3 ≤ Ly)
    (hGS : IsToricGroundState Lx Ly (frrbmState (rescaledVertexParams b w) Lx Ly))
    (hAm : vertexPhaseANeg b w ≠ 0) :
    (Complex.cos (b - w 0 + w 1 - w 2 + w 3) *
      Complex.cos (b - w 0 + w 1 - w 2 - w 3) *
      Complex.cos (b - w 0 - w 1 - w 2 + w 3)) ^ Lx =
      (vertexPhaseANeg b w) ^ (3 * Lx) := by
  have hLy2 : 2 ≤ Ly := by omega
  have hy1 := rescaled_fin_one_ne_zero hLy2
  have hy1n := rescaled_fin_neg_one_ne_zero hLy2
  have hy1p := rescaled_fin_one_ne_neg_one hLy
  let U : Finset (Fin Lx × Fin Ly) := Finset.univ.image (fun x : Fin Lx ↦ (x, (0 : Fin Ly)))
  let R1 : Finset (Fin Lx × Fin Ly) := Finset.univ.image (fun x : Fin Lx ↦ (x, (1 : Fin Ly)))
  let R2 : Finset (Fin Lx × Fin Ly) := Finset.univ.image (fun x : Fin Lx ↦ (x, (-1 : Fin Ly)))
  have memU : ∀ p : Fin Lx × Fin Ly, p ∈ U ↔ p.2 = 0 := fun p ↦ by
    simp only [U, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ rfl, fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩⟩
  have hd01 : Disjoint U R1 := Finset.disjoint_left.mpr fun p hp0 hp1 ↦ by
    rw [memU] at hp0; rw [Finset.mem_image] at hp1; rcases hp1 with ⟨x, _, rfl⟩; exact hy1 hp0
  have hd02 : Disjoint U R2 := Finset.disjoint_left.mpr fun p hp0 hp2 ↦ by
    rw [memU] at hp0; rw [Finset.mem_image] at hp2; rcases hp2 with ⟨x, _, rfl⟩; exact hy1n hp0
  have hd12 : Disjoint R1 R2 := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    rw [Finset.mem_image] at hp1 hp2; rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, hc⟩
    exact hy1p (congr_arg Prod.snd hc).symm
  have hout := activeRegion_out_of_nbr U (U ∪ R1 ∪ R2) fun u hu v hv ↦ by
    rw [memU] at hu
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((memU _).mpr hu))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((memU _).mpr hu))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((memU _).mpr hu))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, by ext <;> simp [hu]⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, by ext <;> simp [hu]⟩)
  have hc0 : U.card = Lx := by
    rw [Finset.card_image_of_injective _ (fun a c h ↦ congr_arg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  have hc1 : R1.card = Lx := by
    rw [Finset.card_image_of_injective _ (fun a c h ↦ congr_arg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  have hc2 : R2.card = Lx := by
    rw [Finset.card_image_of_injective _ (fun a c h ↦ congr_arg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  have hmain := activeThreeBandProd_eq_of_isToricGroundState hLx hLy2 hGS hAm U U R1 R2
    hd01 hd02 hd12 hout
    (c0 := Complex.cos (b - w 0 + w 1 - w 2 + w 3))
    (c1 := Complex.cos (b - w 0 + w 1 - w 2 - w 3))
    (c2 := Complex.cos (b - w 0 - w 1 - w 2 + w 3))
    (fun v hv ↦ by
      rw [memU] at hv
      have mv : v ∈ U := (memU _).mpr hv
      have m1 : (v.1 + 1, v.2) ∈ U := (memU _).mpr hv
      have n2 : (v.1, v.2 - 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm; exact hy1n (by rw [hv, zero_sub] at hm; exact hm)
      have m3 : (v.1 - 1, v.2) ∈ U := (memU _).mpr hv
      have n4 : (v.1, v.2 + 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm; exact hy1 (by rw [hv, zero_add] at hm; exact hm)
      exact cos_vertexTerm_eq
        (spinAtC_flip_neg1_of hLx hLy2 mv m1) (spinAtC_flip_pos2_of hLx hLy2 n2 mv)
        (spinAtC_flip_neg1_of hLx hLy2 m3 mv) (spinAtC_flip_pos1_of hLx hLy2 mv n4) (by ring))
    (fun v hv ↦ by
      rw [Finset.mem_image] at hv; rcases hv with ⟨x, _, rfl⟩
      have nv : (x, (1 : Fin Ly)) ∉ U := fun h ↦ hy1 ((memU _).mp h)
      have n1 : (x + 1, (1 : Fin Ly)) ∉ U := fun h ↦ hy1 ((memU _).mp h)
      have m2 : (x, (1 : Fin Ly) - 1) ∈ U := (memU _).mpr (sub_self 1)
      have n3 : (x - 1, (1 : Fin Ly)) ∉ U := fun h ↦ hy1 ((memU _).mp h)
      have n4 : (x, (1 : Fin Ly) + 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact hy1p (by calc (1 : Fin Ly) = (1 + 1) - 1 := by abel
          _ = -1 := by rw [hm, zero_sub])
      exact cos_vertexTerm_eq
        (spinAtC_flip_neg0_of hLx hLy2 nv n1) (spinAtC_flip_pos1_of hLx hLy2 m2 nv)
        (spinAtC_flip_neg0_of hLx hLy2 n3 nv) (spinAtC_flip_neg0_of hLx hLy2 nv n4) (by ring))
    (fun v hv ↦ by
      rw [Finset.mem_image] at hv; rcases hv with ⟨x, _, rfl⟩
      have nv : (x, (-1 : Fin Ly)) ∉ U := fun h ↦ hy1n ((memU _).mp h)
      have n1 : (x + 1, (-1 : Fin Ly)) ∉ U := fun h ↦ hy1n ((memU _).mp h)
      have n2 : (x, (-1 : Fin Ly) - 1) ∉ U := fun h ↦ by
        have hm := (memU _).mp h; simp only at hm
        exact hy1p (by calc (1 : Fin Ly) = -((-1 - 1) + 1) := by abel
          _ = -1 := by rw [hm]; abel)
      have n3 : (x - 1, (-1 : Fin Ly)) ∉ U := fun h ↦ hy1n ((memU _).mp h)
      have m4 : (x, (-1 : Fin Ly) + 1) ∈ U := (memU _).mpr (neg_add_cancel 1)
      exact cos_vertexTerm_eq
        (spinAtC_flip_neg0_of hLx hLy2 nv n1) (spinAtC_flip_neg0_of hLx hLy2 n2 nv)
        (spinAtC_flip_neg0_of hLx hLy2 n3 nv) (spinAtC_flip_pos2_of hLx hLy2 nv m4) (by ring))
  rw [hc0, hc1, hc2, show Lx + Lx + Lx = 3 * Lx by omega, ← mul_pow, ← mul_pow] at hmain
  exact hmain

private def extraU (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : Finset (Fin Lx × Fin Ly) :=
  {(0, 0), (1, 0), (0, 1), (1, 1)}

private def extraRList (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : List (Fin Lx × Fin Ly) :=
  [(0, 1), (1, 1), (0, 0), (1, 0), (2, 1), (2, 0), (-1, 1), (-1, 0),
   (0, 2), (1, 2), (0, -1), (1, -1)]

private lemma extra_hmemU {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (x : Fin Lx) (y : Fin Ly) :
    (x, y) ∈ extraU Lx Ly ↔ (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) := by
  simp only [extraU, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> simp

private lemma extraRList_nodup {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 4 ≤ Lx) (hLy : 4 ≤ Ly) : (extraRList Lx Ly).Nodup := by
  have hx1 := rescaled_fin_one_ne_zero (by omega : 2 ≤ Lx)
  have hx1n := rescaled_fin_neg_one_ne_zero (by omega : 2 ≤ Lx)
  have hx2 := rescaled_fin_two_ne_zero (by omega : 3 ≤ Lx)
  have hx1p := rescaled_fin_one_ne_neg_one (by omega : 3 ≤ Lx)
  have hx2n := rescaled_fin_two_ne_neg_one hLx
  have hx12 : (1 : Fin Lx) ≠ 2 := fun h ↦ hx1 <| by
    calc (1 : Fin Lx) = 2 - 1 := (fin_two_sub_one_eq_one (by omega : 3 ≤ Lx)).symm
      _ = 0 := by rw [h, sub_self]
  have hy1 := rescaled_fin_one_ne_zero (by omega : 2 ≤ Ly)
  have hy1n := rescaled_fin_neg_one_ne_zero (by omega : 2 ≤ Ly)
  have hy2 := rescaled_fin_two_ne_zero (by omega : 3 ≤ Ly)
  have hy1p := rescaled_fin_one_ne_neg_one (by omega : 3 ≤ Ly)
  have hy2n := rescaled_fin_two_ne_neg_one hLy
  have hy12 : (1 : Fin Ly) ≠ 2 := fun h ↦ hy1 <| by
    calc (1 : Fin Ly) = 2 - 1 := (fin_two_sub_one_eq_one (by omega : 3 ≤ Ly)).symm
      _ = 0 := by rw [h, sub_self]
  simp only [extraRList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, Prod.mk.injEq, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [true_and, hx1, hx1.symm, hx1n, hx1n.symm, hx2, hx2.symm,
      hx12, hx12.symm, hx1p, hx1p.symm, hx2n, hy1, hy1.symm, hy1n.symm, hy2.symm,
      hy12, hy1p, hy2n, not_false_eq_true, and_self]

private lemma extra_hout {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    ∀ v ∉ (extraRList Lx Ly).toFinset, ∀ e ∈ vertexEdges v,
      ¬ (torusEdgeEnd1 e ∈ extraU Lx Ly ↔ torusEdgeEnd2 e ∉ extraU Lx Ly) := by
  have hx2 := fin_one_add_one_eq_two hLx
  have hy2 := fin_one_add_one_eq_two hLy
  refine activeRegion_out_of_nbr (extraU Lx Ly) (extraRList Lx Ly).toFinset fun u hu v hv ↦ ?_
  rw [List.mem_toFinset]
  simp only [extraU, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    simp [extraRList, hx2, hy2]

private lemma extra_not_in_U_x {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (h0 : x ≠ 0) (h1 : x ≠ 1) (y : Fin Ly) : (x, y) ∉ extraU Lx Ly :=
  fun h ↦ by rcases ((extra_hmemU x y).mp h).1 with rfl | rfl <;> contradiction

private lemma extra_not_in_U_y {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) (h0 : y ≠ 0) (h1 : y ≠ 1) : (x, y) ∉ extraU Lx Ly :=
  fun h ↦ by rcases ((extra_hmemU x y).mp h).2 with rfl | rfl <;> contradiction

private noncomputable abbrev extraTerm (b : ℂ) (w : Fin 4 → ℂ) {Lx Ly : ℕ}
    [NeZero Lx] [NeZero Ly] (v : Fin Lx × Fin Ly) : ℂ :=
  Complex.cos
    (b + w 0 * spinAtC (flipVertices Lx Ly (extraU Lx Ly) (configS1 Lx Ly)) (vertexEdge1 v) +
      w 1 * spinAtC (flipVertices Lx Ly (extraU Lx Ly) (configS1 Lx Ly)) (vertexEdge2 v) +
      w 2 * spinAtC (flipVertices Lx Ly (extraU Lx Ly) (configS1 Lx Ly)) (vertexEdge3 v) +
      w 3 * spinAtC (flipVertices Lx Ly (extraU Lx Ly) (configS1 Lx Ly)) (vertexEdge4 v))

private lemma extra_mem_U_corners {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] :
    ((0 : Fin Lx), (0 : Fin Ly)) ∈ extraU Lx Ly ∧
    ((1 : Fin Lx), (0 : Fin Ly)) ∈ extraU Lx Ly ∧
    ((0 : Fin Lx), (1 : Fin Ly)) ∈ extraU Lx Ly ∧
    ((1 : Fin Lx), (1 : Fin Ly)) ∈ extraU Lx Ly :=
  ⟨(extra_hmemU 0 0).mpr ⟨Or.inl rfl, Or.inl rfl⟩,
   (extra_hmemU 1 0).mpr ⟨Or.inr rfl, Or.inl rfl⟩,
   (extra_hmemU 0 1).mpr ⟨Or.inl rfl, Or.inr rfl⟩,
   (extra_hmemU 1 1).mpr ⟨Or.inr rfl, Or.inr rfl⟩⟩

private lemma extra_inner_terms (b : ℂ) (w : Fin 4 → ℂ) {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    extraTerm b w ((0 : Fin Lx), (1 : Fin Ly)) = Complex.cos (b - w 0 - w 1 + w 2 + w 3) ∧
    extraTerm b w ((1 : Fin Lx), (1 : Fin Ly)) = Complex.cos (b + w 0 - w 1 - w 2 + w 3) ∧
    extraTerm b w ((0 : Fin Lx), (0 : Fin Ly)) = Complex.cos (b - w 0 + w 1 + w 2 - w 3) ∧
    extraTerm b w ((1 : Fin Lx), (0 : Fin Ly)) = Complex.cos (b + w 0 + w 1 - w 2 - w 3) := by
  have hLx2 : 2 ≤ Lx := by omega
  have hLy2 : 2 ≤ Ly := by omega
  have hx1 := rescaled_fin_one_ne_zero hLx2
  have hx1n := rescaled_fin_neg_one_ne_zero hLx2
  have hx2 := rescaled_fin_two_ne_zero hLx
  have hx1p := rescaled_fin_one_ne_neg_one hLx
  have hx12 : (1 : Fin Lx) ≠ 2 := fun h ↦ hx1 <| by
    calc (1 : Fin Lx) = 2 - 1 := (fin_two_sub_one_eq_one hLx).symm
      _ = 0 := by rw [h, sub_self]
  have hy1 := rescaled_fin_one_ne_zero hLy2
  have hy1n := rescaled_fin_neg_one_ne_zero hLy2
  have hy2 := rescaled_fin_two_ne_zero hLy
  have hy1p := rescaled_fin_one_ne_neg_one hLy
  have hy12 : (1 : Fin Ly) ≠ 2 := fun h ↦ hy1 <| by
    calc (1 : Fin Ly) = 2 - 1 := (fin_two_sub_one_eq_one hLy).symm
      _ = 0 := by rw [h, sub_self]
  have hx0_1 : (0 : Fin Lx) - 1 ≠ 0 ∧ (0 : Fin Lx) - 1 ≠ 1 :=
    ⟨by simpa only [zero_sub] using hx1n, by simpa only [zero_sub] using hx1p.symm⟩
  have hy0_1 : (0 : Fin Ly) - 1 ≠ 0 ∧ (0 : Fin Ly) - 1 ≠ 1 :=
    ⟨by simpa only [zero_sub] using hy1n, by simpa only [zero_sub] using hy1p.symm⟩
  obtain ⟨m00, m10, m01, m11⟩ := extra_mem_U_corners (Lx := Lx) (Ly := Ly)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact cos_vertexTerm_eq (spinAtC_flip_neg1_of hLx2 hLy2 m01 m11)
      (spinAtC_flip_neg1_of hLx2 hLy2 m00 m01)
      (spinAtC_flip_pos2_of hLx2 hLy2 (extra_not_in_U_x ((0 : Fin Lx) - 1) hx0_1.1 hx0_1.2 1) m01)
      (spinAtC_flip_pos1_of hLx2 hLy2 m01 (extra_not_in_U_y 0 2 hy2 hy12.symm)
        (hu₂ := by simp [fin_one_add_one_eq_two hLy]))
      (by ring)
  · exact cos_vertexTerm_eq
      (spinAtC_flip_pos1_of hLx2 hLy2 m11 (extra_not_in_U_x 2 hx2 hx12.symm 1)
        (hu₂ := by simp [fin_one_add_one_eq_two hLx]))
      (spinAtC_flip_neg1_of hLx2 hLy2 m10 m11)
      (spinAtC_flip_neg1_of hLx2 hLy2 m01 m11)
      (spinAtC_flip_pos1_of hLx2 hLy2 m11 (extra_not_in_U_y 1 2 hy2 hy12.symm)
        (hu₂ := by simp [fin_one_add_one_eq_two hLy]))
      (by ring)
  · exact cos_vertexTerm_eq (spinAtC_flip_neg1_of hLx2 hLy2 m00 m10)
      (spinAtC_flip_pos2_of hLx2 hLy2 (extra_not_in_U_y 0 ((0 : Fin Ly) - 1) hy0_1.1 hy0_1.2) m00)
      (spinAtC_flip_pos2_of hLx2 hLy2 (extra_not_in_U_x ((0 : Fin Lx) - 1) hx0_1.1 hx0_1.2 0) m00)
      (spinAtC_flip_neg1_of hLx2 hLy2 m00 m01)
      (by ring)
  · exact cos_vertexTerm_eq
      (spinAtC_flip_pos1_of hLx2 hLy2 m10 (extra_not_in_U_x 2 hx2 hx12.symm 0)
        (hu₂ := by simp [fin_one_add_one_eq_two hLx]))
      (spinAtC_flip_pos2_of hLx2 hLy2 (extra_not_in_U_y 1 ((0 : Fin Ly) - 1) hy0_1.1 hy0_1.2) m10)
      (spinAtC_flip_neg1_of hLx2 hLy2 m00 m10)
      (spinAtC_flip_neg1_of hLx2 hLy2 m10 m11)
      (by ring)

private lemma extra_horiz_terms (b : ℂ) (w : Fin 4 → ℂ) {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 4 ≤ Lx) (hLy : 2 ≤ Ly) :
    extraTerm b w ((2 : Fin Lx), (1 : Fin Ly)) = Complex.cos (b - w 0 - w 1 + w 2 - w 3) ∧
    extraTerm b w ((2 : Fin Lx), (0 : Fin Ly)) = Complex.cos (b - w 0 - w 1 + w 2 - w 3) ∧
    extraTerm b w ((-1 : Fin Lx), (1 : Fin Ly)) = Complex.cos (b + w 0 - w 1 - w 2 - w 3) ∧
    extraTerm b w ((-1 : Fin Lx), (0 : Fin Ly)) = Complex.cos (b + w 0 - w 1 - w 2 - w 3) := by
  have hLx2 : 2 ≤ Lx := by omega
  have hLx3 : 3 ≤ Lx := by omega
  have hx1 := rescaled_fin_one_ne_zero hLx2
  have hx1n := rescaled_fin_neg_one_ne_zero hLx2
  have hx2 := rescaled_fin_two_ne_zero hLx3
  have hx1p := rescaled_fin_one_ne_neg_one hLx3
  have hx2n := rescaled_fin_two_ne_neg_one hLx
  have hx12 : (1 : Fin Lx) ≠ 2 := fun h ↦ hx1 <| by
    calc (1 : Fin Lx) = 2 - 1 := (fin_two_sub_one_eq_one hLx3).symm
      _ = 0 := by rw [h, sub_self]
  have hx2_ : (2 : Fin Lx) ≠ 0 ∧ (2 : Fin Lx) ≠ 1 := ⟨hx2, hx12.symm⟩
  have hx1n_ : (-1 : Fin Lx) ≠ 0 ∧ (-1 : Fin Lx) ≠ 1 := ⟨hx1n, hx1p.symm⟩
  have hx2p1 : (2 : Fin Lx) + 1 ≠ 0 ∧ (2 : Fin Lx) + 1 ≠ 1 :=
    ⟨fun h ↦ hx2n (eq_neg_of_add_eq_zero_left h), fun h ↦ hx2 (by simpa using h)⟩
  have hxm2 : (-1 : Fin Lx) - 1 ≠ 0 ∧ (-1 : Fin Lx) - 1 ≠ 1 :=
    ⟨fun h ↦ hx2 <| by rw [← neg_eq_zero, ← fin_one_add_one_eq_two hLx3]; convert h using 1; abel,
     fun h ↦ hx2n <| by
      rw [← fin_one_add_one_eq_two hLx3]
      calc (1 : Fin Lx) + 1 = (-1 - 1) + 1 := by rw [h]
        _ = -1 := by abel⟩
  obtain ⟨m00, m10, m01, m11⟩ := extra_mem_U_corners (Lx := Lx) (Ly := Ly)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact cos_vertexTerm_eq
      (spinAtC_flip_neg0_of hLx2 hLy (extra_not_in_U_x 2 hx2_.1 hx2_.2 1)
        (extra_not_in_U_x ((2 : Fin Lx) + 1) hx2p1.1 hx2p1.2 1))
      (spinAtC_flip_neg0_of hLx2 hLy (extra_not_in_U_x 2 hx2_.1 hx2_.2 0)
        (extra_not_in_U_x 2 hx2_.1 hx2_.2 1))
      (spinAtC_flip_pos1_of hLx2 hLy m11 (extra_not_in_U_x 2 hx2_.1 hx2_.2 1)
        (hu₁ := by simp [fin_two_sub_one_eq_one hLx3]))
      (spinAtC_flip_neg0_of hLx2 hLy (extra_not_in_U_x 2 hx2_.1 hx2_.2 1)
        (extra_not_in_U_x 2 hx2_.1 hx2_.2 ((1 : Fin Ly) + 1)))
      (by ring)
  · exact cos_vertexTerm_eq
      (spinAtC_flip_neg0_of hLx2 hLy (extra_not_in_U_x 2 hx2_.1 hx2_.2 0)
        (extra_not_in_U_x ((2 : Fin Lx) + 1) hx2p1.1 hx2p1.2 0))
      (spinAtC_flip_neg0_of hLx2 hLy (extra_not_in_U_x 2 hx2_.1 hx2_.2 ((0 : Fin Ly) - 1))
        (extra_not_in_U_x 2 hx2_.1 hx2_.2 0))
      (spinAtC_flip_pos1_of hLx2 hLy m10 (extra_not_in_U_x 2 hx2_.1 hx2_.2 0)
        (hu₁ := by simp [fin_two_sub_one_eq_one hLx3]))
      (spinAtC_flip_neg0_of hLx2 hLy (extra_not_in_U_x 2 hx2_.1 hx2_.2 0)
        (extra_not_in_U_x 2 hx2_.1 hx2_.2 1))
      (by ring)
  · exact cos_vertexTerm_eq
      (spinAtC_flip_pos2_of hLx2 hLy (extra_not_in_U_x (-1) hx1n_.1 hx1n_.2 1) m01
        (hu₂ := by simp [neg_add_cancel]))
      (spinAtC_flip_neg0_of hLx2 hLy (extra_not_in_U_x (-1) hx1n_.1 hx1n_.2 0)
        (extra_not_in_U_x (-1) hx1n_.1 hx1n_.2 1))
      (spinAtC_flip_neg0_of hLx2 hLy (extra_not_in_U_x ((-1 : Fin Lx) - 1) hxm2.1 hxm2.2 1)
        (extra_not_in_U_x (-1) hx1n_.1 hx1n_.2 1))
      (spinAtC_flip_neg0_of hLx2 hLy (extra_not_in_U_x (-1) hx1n_.1 hx1n_.2 1)
        (extra_not_in_U_x (-1) hx1n_.1 hx1n_.2 ((1 : Fin Ly) + 1)))
      (by ring)
  · exact cos_vertexTerm_eq
      (spinAtC_flip_pos2_of hLx2 hLy (extra_not_in_U_x (-1) hx1n_.1 hx1n_.2 0) m00
        (hu₂ := by simp [neg_add_cancel]))
      (spinAtC_flip_neg0_of hLx2 hLy
        (extra_not_in_U_x (-1) hx1n_.1 hx1n_.2 ((0 : Fin Ly) - 1))
        (extra_not_in_U_x (-1) hx1n_.1 hx1n_.2 0))
      (spinAtC_flip_neg0_of hLx2 hLy (extra_not_in_U_x ((-1 : Fin Lx) - 1) hxm2.1 hxm2.2 0)
        (extra_not_in_U_x (-1) hx1n_.1 hx1n_.2 0))
      (spinAtC_flip_neg0_of hLx2 hLy (extra_not_in_U_x (-1) hx1n_.1 hx1n_.2 0)
        (extra_not_in_U_x (-1) hx1n_.1 hx1n_.2 1))
      (by ring)

private lemma extra_vert_terms (b : ℂ) (w : Fin 4 → ℂ) {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 4 ≤ Ly) :
    extraTerm b w ((0 : Fin Lx), (2 : Fin Ly)) = Complex.cos (b - w 0 + w 1 - w 2 - w 3) ∧
    extraTerm b w ((1 : Fin Lx), (2 : Fin Ly)) = Complex.cos (b - w 0 + w 1 - w 2 - w 3) ∧
    extraTerm b w ((0 : Fin Lx), (-1 : Fin Ly)) = Complex.cos (b - w 0 - w 1 - w 2 + w 3) ∧
    extraTerm b w ((1 : Fin Lx), (-1 : Fin Ly)) = Complex.cos (b - w 0 - w 1 - w 2 + w 3) := by
  have hLy2 : 2 ≤ Ly := by omega
  have hLy3 : 3 ≤ Ly := by omega
  have hy1 := rescaled_fin_one_ne_zero hLy2
  have hy1n := rescaled_fin_neg_one_ne_zero hLy2
  have hy2 := rescaled_fin_two_ne_zero hLy3
  have hy1p := rescaled_fin_one_ne_neg_one hLy3
  have hy2n := rescaled_fin_two_ne_neg_one hLy
  have hy12 : (1 : Fin Ly) ≠ 2 := fun h ↦ hy1 <| by
    calc (1 : Fin Ly) = 2 - 1 := (fin_two_sub_one_eq_one hLy3).symm
      _ = 0 := by rw [h, sub_self]
  have hy2_ : (2 : Fin Ly) ≠ 0 ∧ (2 : Fin Ly) ≠ 1 := ⟨hy2, hy12.symm⟩
  have hy1n_ : (-1 : Fin Ly) ≠ 0 ∧ (-1 : Fin Ly) ≠ 1 := ⟨hy1n, hy1p.symm⟩
  have hy2p1 : (2 : Fin Ly) + 1 ≠ 0 ∧ (2 : Fin Ly) + 1 ≠ 1 :=
    ⟨fun h ↦ hy2n (eq_neg_of_add_eq_zero_left h), fun h ↦ hy2 (by simpa using h)⟩
  have hym2 : (-1 : Fin Ly) - 1 ≠ 0 ∧ (-1 : Fin Ly) - 1 ≠ 1 :=
    ⟨fun h ↦ hy2 <| by rw [← neg_eq_zero, ← fin_one_add_one_eq_two hLy3]; convert h using 1; abel,
     fun h ↦ hy2n <| by
      rw [← fin_one_add_one_eq_two hLy3]
      calc (1 : Fin Ly) + 1 = (-1 - 1) + 1 := by rw [h]
        _ = -1 := by abel⟩
  obtain ⟨m00, m10, m01, m11⟩ := extra_mem_U_corners (Lx := Lx) (Ly := Ly)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact cos_vertexTerm_eq
      (spinAtC_flip_neg0_of hLx hLy2 (extra_not_in_U_y 0 2 hy2_.1 hy2_.2)
        (extra_not_in_U_y 1 2 hy2_.1 hy2_.2))
      (spinAtC_flip_pos1_of hLx hLy2 m01 (extra_not_in_U_y 0 2 hy2_.1 hy2_.2)
        (hu₁ := by simp [fin_two_sub_one_eq_one hLy3]))
      (spinAtC_flip_neg0_of hLx hLy2 (extra_not_in_U_y ((0 : Fin Lx) - 1) 2 hy2_.1 hy2_.2)
        (extra_not_in_U_y 0 2 hy2_.1 hy2_.2))
      (spinAtC_flip_neg0_of hLx hLy2 (extra_not_in_U_y 0 2 hy2_.1 hy2_.2)
        (extra_not_in_U_y 0 ((2 : Fin Ly) + 1) hy2p1.1 hy2p1.2))
      (by ring)
  · exact cos_vertexTerm_eq
      (spinAtC_flip_neg0_of hLx hLy2 (extra_not_in_U_y 1 2 hy2_.1 hy2_.2)
        (extra_not_in_U_y ((1 : Fin Lx) + 1) 2 hy2_.1 hy2_.2))
      (spinAtC_flip_pos1_of hLx hLy2 m11 (extra_not_in_U_y 1 2 hy2_.1 hy2_.2)
        (hu₁ := by simp [fin_two_sub_one_eq_one hLy3]))
      (spinAtC_flip_neg0_of hLx hLy2 (extra_not_in_U_y 0 2 hy2_.1 hy2_.2)
        (extra_not_in_U_y 1 2 hy2_.1 hy2_.2))
      (spinAtC_flip_neg0_of hLx hLy2 (extra_not_in_U_y 1 2 hy2_.1 hy2_.2)
        (extra_not_in_U_y 1 ((2 : Fin Ly) + 1) hy2p1.1 hy2p1.2))
      (by ring)
  · exact cos_vertexTerm_eq
      (spinAtC_flip_neg0_of hLx hLy2 (extra_not_in_U_y 0 (-1) hy1n_.1 hy1n_.2)
        (extra_not_in_U_y 1 (-1) hy1n_.1 hy1n_.2))
      (spinAtC_flip_neg0_of hLx hLy2 (extra_not_in_U_y 0 ((-1 : Fin Ly) - 1) hym2.1 hym2.2)
        (extra_not_in_U_y 0 (-1) hy1n_.1 hy1n_.2))
      (spinAtC_flip_neg0_of hLx hLy2 (extra_not_in_U_y ((0 : Fin Lx) - 1) (-1) hy1n_.1 hy1n_.2)
        (extra_not_in_U_y 0 (-1) hy1n_.1 hy1n_.2))
      (spinAtC_flip_pos2_of hLx hLy2 (extra_not_in_U_y 0 (-1) hy1n_.1 hy1n_.2) m00
        (hu₂ := by simp [neg_add_cancel]))
      (by ring)
  · exact cos_vertexTerm_eq
      (spinAtC_flip_neg0_of hLx hLy2 (extra_not_in_U_y 1 (-1) hy1n_.1 hy1n_.2)
        (extra_not_in_U_y ((1 : Fin Lx) + 1) (-1) hy1n_.1 hy1n_.2))
      (spinAtC_flip_neg0_of hLx hLy2 (extra_not_in_U_y 1 ((-1 : Fin Ly) - 1) hym2.1 hym2.2)
        (extra_not_in_U_y 1 (-1) hy1n_.1 hy1n_.2))
      (spinAtC_flip_neg0_of hLx hLy2 (extra_not_in_U_y 0 (-1) hy1n_.1 hy1n_.2)
        (extra_not_in_U_y 1 (-1) hy1n_.1 hy1n_.2))
      (spinAtC_flip_pos2_of hLx hLy2 (extra_not_in_U_y 1 (-1) hy1n_.1 hy1n_.2) m10
        (hu₂ := by simp [neg_add_cancel]))
      (by ring)

/-- **Extra Configuration ($b$-shifted, Figure 16 / Equation (49))**: on any torus with
$L_x, L_y \ge 4$, flipping the $2 \times 2$ block $\{(0,0),(1,0),(0,1),(1,1)\}$ starting from
$S_1$ yields the exact 12-vertex equation $P_{21} P_{22} P_8 = A_-^{12}$. -/
theorem extraConfig_of_isToricGroundState {b : ℂ} {w : Fin 4 → ℂ} {Lx Ly : ℕ}
    [NeZero Lx] [NeZero Ly] (hLx : 4 ≤ Lx) (hLy : 4 ≤ Ly)
    (hGS : IsToricGroundState Lx Ly (frrbmState (rescaledVertexParams b w) Lx Ly))
    (hAm : vertexPhaseANeg b w ≠ 0) :
    Complex.cos (b - w 0 - w 1 + w 2 + w 3) * Complex.cos (b + w 0 - w 1 - w 2 + w 3) *
      Complex.cos (b + w 0 + w 1 - w 2 - w 3) * Complex.cos (b - w 0 + w 1 + w 2 - w 3) *
      Complex.cos (b + w 0 - w 1 - w 2 - w 3) ^ 2 * Complex.cos (b - w 0 + w 1 - w 2 - w 3) ^ 2 *
      Complex.cos (b - w 0 - w 1 + w 2 - w 3) ^ 2 * Complex.cos (b - w 0 - w 1 - w 2 + w 3) ^ 2 =
      (vertexPhaseANeg b w) ^ 12 := by
  have hLx2 : 2 ≤ Lx := by omega
  have hLy2 : 2 ≤ Ly := by omega
  have hLx3 : 3 ≤ Lx := by omega
  have hLy3 : 3 ≤ Ly := by omega
  have hnodup := extraRList_nodup hLx hLy
  have hprod := activeVertexProd_eq_of_isToricGroundState hLx2 hLy2 hGS hAm
    (extraU Lx Ly) (extraRList Lx Ly).toFinset (extra_hout hLx3 hLy3)
  have hcard : (extraRList Lx Ly).toFinset.card = 12 := by
    rw [List.toFinset_card_of_nodup hnodup]; rfl
  rw [hcard, List.prod_toFinset _ hnodup] at hprod
  obtain ⟨c01, c11, c00, c10⟩ := extra_inner_terms b w hLx3 hLy3
  obtain ⟨c21, c20, cm11, cm10⟩ := extra_horiz_terms b w hLx hLy2
  obtain ⟨c02, c12, c0m1, c1m1⟩ := extra_vert_terms b w hLx2 hLy
  change ((extraRList Lx Ly).map (extraTerm b w)).prod = (vertexPhaseANeg b w) ^ 12 at hprod
  simp only [extraRList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one] at hprod
  rw [c01, c11, c00, c10, c21, c20, cm11, cm10, c02, c12, c0m1, c1m1] at hprod
  rw [← hprod]; ring

/-- **Torus Derivation of `VertexCriteriaSystem` (Section 5 & Appendix B, Equations (38)–(44))**:
whenever `frrbmState (rescaledVertexParams 0 w) Lx Ly` is a toric code ground state on the
$3 \times 3$, $3 \times 4$, $4 \times 3$, and $4 \times 4$ tori with $A = \cos(\sum w_j) \neq 0$
(equivalently non-zero $S_1$ wave-function amplitude), all seven equations of
`VertexCriteriaSystem w` hold. -/
theorem vertexCriteriaSystem_of_isToricGroundState {w : Fin 4 → ℂ}
    (hGS33 : IsToricGroundState 3 3 (frrbmState (rescaledVertexParams 0 w) 3 3))
    (hGS34 : IsToricGroundState 3 4 (frrbmState (rescaledVertexParams 0 w) 3 4))
    (hGS43 : IsToricGroundState 4 3 (frrbmState (rescaledVertexParams 0 w) 4 3))
    (hGS44 : IsToricGroundState 4 4 (frrbmState (rescaledVertexParams 0 w) 4 4))
    (hA : vertexPhaseA w ≠ 0) :
    VertexCriteriaSystem w := by
  have hAm : vertexPhaseANeg 0 w ≠ 0 := by
    rw [vertexPhaseANeg_zero]
    exact hA
  have hc1 := selectedConfig1_of_isToricGroundState (by norm_num : 3 ≤ 3) (by norm_num : 3 ≤ 3)
    hGS33 hAm
  simp only [vertexPhaseAPos_zero, vertexPhaseANeg_zero, zero_add, zero_sub] at hc1
  have he20 : Complex.cos (-w 0 + w 1 + w 2 + w 3) * Complex.cos (w 0 - w 1 + w 2 + w 3) *
      Complex.cos (w 0 + w 1 - w 2 + w 3) * Complex.cos (w 0 + w 1 + w 2 - w 3) =
      (vertexPhaseA w) ^ 4 := by
    have c0 : Complex.cos (w 0 - w 1 - w 2 - w 3) = Complex.cos (-w 0 + w 1 + w 2 + w 3) := by
      rw [show w 0 - w 1 - w 2 - w 3 = -(-w 0 + w 1 + w 2 + w 3) by ring, Complex.cos_neg]
    have c1 : Complex.cos (-w 0 + w 1 - w 2 - w 3) = Complex.cos (w 0 - w 1 + w 2 + w 3) := by
      rw [show -w 0 + w 1 - w 2 - w 3 = -(w 0 - w 1 + w 2 + w 3) by ring, Complex.cos_neg]
    have c2 : Complex.cos (-w 0 - w 1 + w 2 - w 3) = Complex.cos (w 0 + w 1 - w 2 + w 3) := by
      rw [show -w 0 - w 1 + w 2 - w 3 = -(w 0 + w 1 - w 2 + w 3) by ring, Complex.cos_neg]
    have c3 : Complex.cos (-w 0 - w 1 - w 2 + w 3) = Complex.cos (w 0 + w 1 + w 2 - w 3) := by
      rw [show -w 0 - w 1 - w 2 + w 3 = -(w 0 + w 1 + w 2 - w 3) by ring, Complex.cos_neg]
    rw [c0, c1, c2, c3] at hc1
    exact mul_left_cancel₀ hA (by linear_combination hc1 :
      vertexPhaseA w * (Complex.cos (-w 0 + w 1 + w 2 + w 3) * Complex.cos (w 0 - w 1 + w 2 + w 3) *
        Complex.cos (w 0 + w 1 - w 2 + w 3) * Complex.cos (w 0 + w 1 + w 2 - w 3)) =
      vertexPhaseA w * (vertexPhaseA w) ^ 4)
  have hc2_3 := selectedConfig2_pow_of_isToricGroundState (by norm_num : 3 ≤ 3) hGS33 hAm
  have hc2_4 := selectedConfig2_pow_of_isToricGroundState (by norm_num : 3 ≤ 4) hGS44 hAm
  rw [vertexPhaseAPos_zero, vertexPhaseANeg_zero, pow_mul] at hc2_3 hc2_4
  have hc2 := cancel_three_four_pow (pow_ne_zero 3 hA) hc2_3 hc2_4
  have he21 : Complex.cos (-w 0 - w 1 + w 2 + w 3) ^ 2 = (vertexPhaseA w) ^ 2 := by
    have hcos : Complex.cos (0 + w 0 + w 1 - w 2 - w 3) =
        Complex.cos (-w 0 - w 1 + w 2 + w 3) := by
      rw [show 0 + w 0 + w 1 - w 2 - w 3 = -(-w 0 - w 1 + w 2 + w 3) by ring, Complex.cos_neg]
    have hcos' : Complex.cos (0 - w 0 - w 1 + w 2 + w 3) =
        Complex.cos (-w 0 - w 1 + w 2 + w 3) := by
      rw [show (0 : ℂ) - w 0 - w 1 + w 2 + w 3 = -w 0 - w 1 + w 2 + w 3 by ring]
    rw [hcos, hcos'] at hc2
    exact mul_left_cancel₀ hA (by linear_combination hc2 :
      vertexPhaseA w * Complex.cos (-w 0 - w 1 + w 2 + w 3) ^ 2 =
      vertexPhaseA w * (vertexPhaseA w) ^ 2)
  have hc3_3 := selectedConfig3_pow_of_isToricGroundState (by norm_num : 3 ≤ 3) hGS33 hAm
  have hc3_4 := selectedConfig3_pow_of_isToricGroundState (by norm_num : 3 ≤ 4) hGS44 hAm
  rw [vertexPhaseAPos_zero, vertexPhaseANeg_zero, pow_mul] at hc3_3 hc3_4
  have hc3 := cancel_three_four_pow (pow_ne_zero 3 hA) hc3_3 hc3_4
  have he22 : Complex.cos (w 0 - w 1 - w 2 + w 3) ^ 2 = (vertexPhaseA w) ^ 2 := by
    have c1 : Complex.cos (0 - w 0 + w 1 + w 2 - w 3) =
        Complex.cos (w 0 - w 1 - w 2 + w 3) := by
      rw [show 0 - w 0 + w 1 + w 2 - w 3 = -(w 0 - w 1 - w 2 + w 3) by ring, Complex.cos_neg]
    have c2 : Complex.cos (0 + w 0 - w 1 - w 2 + w 3) =
        Complex.cos (w 0 - w 1 - w 2 + w 3) := by
      rw [show (0 : ℂ) + w 0 - w 1 - w 2 + w 3 = w 0 - w 1 - w 2 + w 3 by ring]
    rw [c1, c2] at hc3
    exact mul_left_cancel₀ hA (by linear_combination hc3 :
      vertexPhaseA w * Complex.cos (w 0 - w 1 - w 2 + w 3) ^ 2 =
      vertexPhaseA w * (vertexPhaseA w) ^ 2)
  have hc4_3 := selectedConfig4_pow_of_isToricGroundState
    (by norm_num : 3 ≤ 3) (by norm_num : 2 ≤ 3) hGS33 hAm
  have hc4_4 := selectedConfig4_pow_of_isToricGroundState
    (by norm_num : 3 ≤ 3) (by norm_num : 2 ≤ 4) hGS34 hAm
  rw [vertexPhaseANeg_zero, pow_mul] at hc4_3 hc4_4
  have hc4 := cancel_three_four_pow (pow_ne_zero 3 hA) hc4_3 hc4_4
  have h4 : Complex.cos (-w 0 + w 1 - w 2 + w 3) * Complex.cos (-w 0 + w 1 + w 2 + w 3) *
      Complex.cos (w 0 + w 1 - w 2 + w 3) = (vertexPhaseA w) ^ 3 := by
    have c1 : Complex.cos (0 + w 0 - w 1 + w 2 - w 3) =
        Complex.cos (-w 0 + w 1 - w 2 + w 3) := by
      rw [show 0 + w 0 - w 1 + w 2 - w 3 = -(-w 0 + w 1 - w 2 + w 3) by ring, Complex.cos_neg]
    have c2 : Complex.cos (0 - w 0 - w 1 + w 2 - w 3) =
        Complex.cos (w 0 + w 1 - w 2 + w 3) := by
      rw [show 0 - w 0 - w 1 + w 2 - w 3 = -(w 0 + w 1 - w 2 + w 3) by ring, Complex.cos_neg]
    have c3 : Complex.cos (0 + w 0 - w 1 - w 2 - w 3) =
        Complex.cos (-w 0 + w 1 + w 2 + w 3) := by
      rw [show 0 + w 0 - w 1 - w 2 - w 3 = -(-w 0 + w 1 + w 2 + w 3) by ring, Complex.cos_neg]
    rw [c1, c2, c3] at hc4; linear_combination hc4
  have hc5_3 := selectedConfig5_pow_of_isToricGroundState
    (by norm_num : 2 ≤ 3) (by norm_num : 3 ≤ 3) hGS33 hAm
  have hc5_4 := selectedConfig5_pow_of_isToricGroundState
    (by norm_num : 2 ≤ 4) (by norm_num : 3 ≤ 3) hGS43 hAm
  rw [vertexPhaseANeg_zero, pow_mul] at hc5_3 hc5_4
  have hc5 := cancel_three_four_pow (pow_ne_zero 3 hA) hc5_3 hc5_4
  have h5 : Complex.cos (w 0 - w 1 + w 2 - w 3) * Complex.cos (w 0 - w 1 + w 2 + w 3) *
      Complex.cos (w 0 + w 1 + w 2 - w 3) = (vertexPhaseA w) ^ 3 := by
    have c1 : Complex.cos (0 - w 0 + w 1 - w 2 + w 3) =
        Complex.cos (w 0 - w 1 + w 2 - w 3) := by
      rw [show 0 - w 0 + w 1 - w 2 + w 3 = -(w 0 - w 1 + w 2 - w 3) by ring, Complex.cos_neg]
    have c2 : Complex.cos (0 - w 0 + w 1 - w 2 - w 3) =
        Complex.cos (w 0 - w 1 + w 2 + w 3) := by
      rw [show 0 - w 0 + w 1 - w 2 - w 3 = -(w 0 - w 1 + w 2 + w 3) by ring, Complex.cos_neg]
    have c3 : Complex.cos (0 - w 0 - w 1 - w 2 + w 3) =
        Complex.cos (w 0 + w 1 + w 2 - w 3) := by
      rw [show 0 - w 0 - w 1 - w 2 + w 3 = -(w 0 + w 1 + w 2 - w 3) by ring, Complex.cos_neg]
    rw [c1, c2, c3] at hc5; linear_combination hc5
  obtain ⟨he23, he24, he25⟩ := selectedConfig45_implies_criteria23_24_25 hA he20 h4 h5
  exact (vertexCriteriaSystem_def w).mpr ⟨hA, he20, he21, he22, he23, he24, he25⟩

/-! ### Restriction on $b_v$ from the Extra Configuration (Equations (49)–(50)) -/

/-- Exact 10th-power consequence of the Extra Configuration equation (Equation (49):
$P_{21} P_{22} P_8 = A_-^{12}$) combined with the exact $b$-shifted Selected Configuration 1–3
equations ($A_+ P_{21} = A_-^3$, $A_+ P_{22} = A_-^3$, and $A_+ \prod c_j = A_-^5$),
showing $A_+^4 A_-^6 = A_-^{10}$ whenever $A_- \neq 0$. -/
theorem vertexBiasTenthPower_of_bShiftedSystem (b : ℂ) (w : Fin 4 → ℂ)
    (hAm : vertexPhaseANeg b w ≠ 0)
    (h1 : vertexPhaseAPos b w *
      Complex.cos (b + w 0 - w 1 - w 2 - w 3) * Complex.cos (b - w 0 + w 1 - w 2 - w 3) *
      Complex.cos (b - w 0 - w 1 + w 2 - w 3) * Complex.cos (b - w 0 - w 1 - w 2 + w 3) =
      (vertexPhaseANeg b w) ^ 5)
    (h21 : vertexPhaseAPos b w *
      (Complex.cos (b - w 0 - w 1 + w 2 + w 3) * Complex.cos (b + w 0 + w 1 - w 2 - w 3)) =
      (vertexPhaseANeg b w) ^ 3)
    (h22 : vertexPhaseAPos b w *
      (Complex.cos (b - w 0 + w 1 + w 2 - w 3) * Complex.cos (b + w 0 - w 1 - w 2 + w 3)) =
      (vertexPhaseANeg b w) ^ 3)
    (h49 :
      Complex.cos (b - w 0 - w 1 + w 2 + w 3) * Complex.cos (b + w 0 - w 1 - w 2 + w 3) *
        Complex.cos (b + w 0 + w 1 - w 2 - w 3) * Complex.cos (b - w 0 + w 1 + w 2 - w 3) *
        Complex.cos (b + w 0 - w 1 - w 2 - w 3) ^ 2 * Complex.cos (b - w 0 + w 1 - w 2 - w 3) ^ 2 *
        Complex.cos (b - w 0 - w 1 + w 2 - w 3) ^ 2 * Complex.cos (b - w 0 - w 1 - w 2 + w 3) ^ 2 =
      (vertexPhaseANeg b w) ^ 12) :
    (vertexPhaseAPos b w) ^ 4 * (vertexPhaseANeg b w) ^ 6 = (vertexPhaseANeg b w) ^ 10 := by
  set Ap : ℂ := vertexPhaseAPos b w
  set Am : ℂ := vertexPhaseANeg b w
  set P8 : ℂ :=
    Complex.cos (b + w 0 - w 1 - w 2 - w 3) ^ 2 * Complex.cos (b - w 0 + w 1 - w 2 - w 3) ^ 2 *
      Complex.cos (b - w 0 - w 1 + w 2 - w 3) ^ 2 * Complex.cos (b - w 0 - w 1 - w 2 + w 3) ^ 2
  have hP8_eq : Am ^ 6 * P8 = Am ^ 6 * (Ap ^ 2 * Am ^ 6) := by
    calc
      Am ^ 6 * P8
        = (Ap * (Complex.cos (b - w 0 - w 1 + w 2 + w 3) *
            Complex.cos (b + w 0 + w 1 - w 2 - w 3))) *
          (Ap * (Complex.cos (b - w 0 + w 1 + w 2 - w 3) *
            Complex.cos (b + w 0 - w 1 - w 2 + w 3))) * P8 := by rw [h21, h22]; ring
      _ = Ap ^ 2 * (Complex.cos (b - w 0 - w 1 + w 2 + w 3) *
            Complex.cos (b + w 0 - w 1 - w 2 + w 3) *
            Complex.cos (b + w 0 + w 1 - w 2 - w 3) * Complex.cos (b - w 0 + w 1 + w 2 - w 3) *
            Complex.cos (b + w 0 - w 1 - w 2 - w 3) ^ 2 *
            Complex.cos (b - w 0 + w 1 - w 2 - w 3) ^ 2 *
            Complex.cos (b - w 0 - w 1 + w 2 - w 3) ^ 2 *
            Complex.cos (b - w 0 - w 1 - w 2 + w 3) ^ 2) := by
            simp only [P8]; ring
      _ = Ap ^ 2 * Am ^ 12 := by rw [h49]
      _ = Am ^ 6 * (Ap ^ 2 * Am ^ 6) := by ring
  have hP8 : P8 = Ap ^ 2 * Am ^ 6 := mul_left_cancel₀ (pow_ne_zero 6 hAm) hP8_eq
  have hsq : Ap ^ 2 * P8 = Am ^ 10 := by
    have hs := congr_arg (fun z : ℂ ↦ z ^ 2) h1
    calc
      Ap ^ 2 * P8
        = (Ap * Complex.cos (b + w 0 - w 1 - w 2 - w 3) *
            Complex.cos (b - w 0 + w 1 - w 2 - w 3) *
            Complex.cos (b - w 0 - w 1 + w 2 - w 3) *
            Complex.cos (b - w 0 - w 1 - w 2 + w 3)) ^ 2 := by simp only [P8]; ring
      _ = (Am ^ 5) ^ 2 := hs
      _ = Am ^ 10 := by ring
  rw [← hsq, hP8]; ring

/-- **Restriction on $b_v$ (Equation (50) / `\label{equ:restriction on b}`)**:
from the exact $b$-shifted Selected Configuration 1–3 equations and Extra Configuration
(Equation (49)) with $A_- \neq 0$, it follows directly that
$\cos^4(b - w_1 - w_2 - w_3 - w_4) = \cos^4(b + w_1 + w_2 + w_3 + w_4)$. -/
theorem vertexBiasRestriction_of_bShiftedSystem (b : ℂ) (w : Fin 4 → ℂ)
    (hAm : vertexPhaseANeg b w ≠ 0)
    (h1 : vertexPhaseAPos b w *
      Complex.cos (b + w 0 - w 1 - w 2 - w 3) * Complex.cos (b - w 0 + w 1 - w 2 - w 3) *
      Complex.cos (b - w 0 - w 1 + w 2 - w 3) * Complex.cos (b - w 0 - w 1 - w 2 + w 3) =
      (vertexPhaseANeg b w) ^ 5)
    (h21 : vertexPhaseAPos b w *
      (Complex.cos (b - w 0 - w 1 + w 2 + w 3) * Complex.cos (b + w 0 + w 1 - w 2 - w 3)) =
      (vertexPhaseANeg b w) ^ 3)
    (h22 : vertexPhaseAPos b w *
      (Complex.cos (b - w 0 + w 1 + w 2 - w 3) * Complex.cos (b + w 0 - w 1 - w 2 + w 3)) =
      (vertexPhaseANeg b w) ^ 3)
    (h49 :
      Complex.cos (b - w 0 - w 1 + w 2 + w 3) * Complex.cos (b + w 0 - w 1 - w 2 + w 3) *
        Complex.cos (b + w 0 + w 1 - w 2 - w 3) * Complex.cos (b - w 0 + w 1 + w 2 - w 3) *
        Complex.cos (b + w 0 - w 1 - w 2 - w 3) ^ 2 * Complex.cos (b - w 0 + w 1 - w 2 - w 3) ^ 2 *
        Complex.cos (b - w 0 - w 1 + w 2 - w 3) ^ 2 * Complex.cos (b - w 0 - w 1 - w 2 + w 3) ^ 2 =
      (vertexPhaseANeg b w) ^ 12) :
    Complex.cos (b - w 0 - w 1 - w 2 - w 3) ^ 4 =
      Complex.cos (b + w 0 + w 1 + w 2 + w 3) ^ 4 := by
  have h10 := vertexBiasTenthPower_of_bShiftedSystem b w hAm h1 h21 h22 h49
  have h4 : (vertexPhaseAPos b w) ^ 4 * (vertexPhaseANeg b w) ^ 6 =
      (vertexPhaseANeg b w) ^ 4 * (vertexPhaseANeg b w) ^ 6 := by
    calc
      (vertexPhaseAPos b w) ^ 4 * (vertexPhaseANeg b w) ^ 6
        = (vertexPhaseANeg b w) ^ 10 := h10
      _ = (vertexPhaseANeg b w) ^ 4 * (vertexPhaseANeg b w) ^ 6 := by ring
  rw [← vertexPhaseANeg_def, ← vertexPhaseAPos_def]
  exact (mul_right_cancel₀ (pow_ne_zero 6 hAm) h4).symm

/-- **Direct Torus Derivation of the $b_v$-Restriction (Equation (50))**:
for any $b \in \mathbb{C}$ and $w : \mathrm{Fin}\,4 \to \mathbb{C}$, whenever
`frrbmState (rescaledVertexParams b w)` is a toric code ground state on the $3 \times 3$ and
$4 \times 4$ tori with non-zero $S_1$ amplitude ($A_- \neq 0$), it satisfies
$\cos^4(b - w_1 - w_2 - w_3 - w_4) = \cos^4(b + w_1 + w_2 + w_3 + w_4)$. -/
theorem vertexBiasRestriction_of_isToricGroundState {b : ℂ} {w : Fin 4 → ℂ}
    (hGS33 : IsToricGroundState 3 3 (frrbmState (rescaledVertexParams b w) 3 3))
    (hGS44 : IsToricGroundState 4 4 (frrbmState (rescaledVertexParams b w) 4 4))
    (hS1 : frrbmWave (rescaledVertexParams b w) 4 4 (configS1 4 4) ≠ 0) :
    Complex.cos (b - w 0 - w 1 - w 2 - w 3) ^ 4 =
      Complex.cos (b + w 0 + w 1 + w 2 + w 3) ^ 4 := by
  have hAm : vertexPhaseANeg b w ≠ 0 :=
    (frrbmWave_rescaled_configS1_ne_zero_iff b w 4 4).mp hS1
  have h1 := selectedConfig1_of_isToricGroundState (by norm_num : 3 ≤ 4) (by norm_num : 3 ≤ 4)
    hGS44 hAm
  have h21_3 := selectedConfig2_pow_of_isToricGroundState (by norm_num : 3 ≤ 3) hGS33 hAm
  have h21_4 := selectedConfig2_pow_of_isToricGroundState (by norm_num : 3 ≤ 4) hGS44 hAm
  rw [pow_mul] at h21_3 h21_4
  have h21 := cancel_three_four_pow (pow_ne_zero 3 hAm) h21_3 h21_4
  have h22_3 := selectedConfig3_pow_of_isToricGroundState (by norm_num : 3 ≤ 3) hGS33 hAm
  have h22_4 := selectedConfig3_pow_of_isToricGroundState (by norm_num : 3 ≤ 4) hGS44 hAm
  rw [pow_mul] at h22_3 h22_4
  have h22 := cancel_three_four_pow (pow_ne_zero 3 hAm) h22_3 h22_4
  have h49 := extraConfig_of_isToricGroundState (by norm_num : 4 ≤ 4) (by norm_num : 4 ≤ 4)
    hGS44 hAm
  exact vertexBiasRestriction_of_bShiftedSystem b w hAm h1
    (by linear_combination h21) (by linear_combination h22) h49

end

end Papers.arxiv_2407_01451
