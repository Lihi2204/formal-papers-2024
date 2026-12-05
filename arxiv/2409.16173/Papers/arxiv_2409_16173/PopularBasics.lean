module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pairing Properties, Remarks 1–2, and Example 1

Formalizes the pairing theory and preliminary results of Section 2.2–2.3 of Gergely Csáji,
*Extending Stable and Popular Matching Algorithms from Bipartite to Arbitrary Instances*
(`arXiv:2409.16173`, `main.tex:230-301`):

- Diagonal vanishing of feasible pairings (`main.tex:240`) and existence of feasible pairings
  between any two fractional-matchings (`exists_isFeasiblePairing`).
- Embedding of feasible pairings and the mixed-matching product pairing into sensible pairings
  (`feasibleToSensible`, `mixedPairing`, `main.tex:288-290`), plus transposition duality between
  `IsSensiblePairingNoSens4` and `IsSensiblePairingNoSens3`.
- **Remark 1** (`main.tex:292-294`): extra-popular fractional-matchings are both popular
  fractional-matchings and popular mixed-matchings.
- **Remark 2** (`main.tex:298-300`): both popular mixed-matchings and popular fractional-matchings
  are barely-defendable.
- **Example 1** (`main.tex:270-274`): concrete 5-agent bipartite instance and half-matching `M`
  that is a popular mixed-matching yet not a popular fractional-matching.
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics

universe u v

/-! ### Feasible and Sensible Pairing API -/

section PairingAPI

variable {V : Type u} {E : Type v} [Fintype E]

/-- In any feasible pairing `φ`, all diagonal entries vanish (`main.tex:240`). -/
theorem IsFeasiblePairing.diag_eq_zero {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (hφ : IsFeasiblePairing G M N φ)
    (w : V) {x : Option E} (hx : x ∈ optIncEdges G w) :
    φ w x x = 0 := by
  have hnn : 0 ≤ φ w x x := hφ.nonneg w x hx x hx
  have hrow_le : φ w x x ≤ ∑ y ∈ optIncEdges G w, φ w x y :=
    Finset.single_le_sum (fun y hy => hφ.nonneg w x hx y hy) hx
  have hcol_le : φ w x x ≤ ∑ y ∈ optIncEdges G w, φ w y x :=
    Finset.single_le_sum (fun y hy => hφ.nonneg w y hy x hx) hx
  cases x with
  | none =>
    rw [hφ.row_empty w] at hrow_le
    rw [hφ.col_empty w] at hcol_le
    have hneg : ∑ e ∈ incEdges G w, (N e - M e) = - ∑ e ∈ incEdges G w, (M e - N e) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_; ring
    rw [hneg] at hrow_le
    rcases le_total 0 (∑ e ∈ incEdges G w, (M e - N e)) with h | h
    · rw [posPart_eq_zero_of_nonpos (by linarith)] at hrow_le; linarith
    · rw [posPart_eq_zero_of_nonpos h] at hcol_le; linarith
  | some e =>
    have he : e ∈ incEdges G w := (mem_incEdges G).mpr ((some_mem_optIncEdges G).mp hx)
    rw [hφ.row_edge w e he] at hrow_le
    rw [hφ.col_edge w e he] at hcol_le
    rcases le_total (M e) (N e) with h | h
    · rw [posPart_eq_zero_of_nonpos (by linarith)] at hrow_le; linarith
    · rw [posPart_eq_zero_of_nonpos (by linarith)] at hcol_le; linarith

/-- Every pair of fractional-matchings `M, N` admits at least one feasible pairing
(`main.tex:230-247`). -/
theorem exists_isFeasiblePairing (G : Multigraph V E) (M N : E → ℝ) :
    ∃ φ, IsFeasiblePairing G M N φ := by
  classical
  let a : V → Option E → ℝ := fun w x =>
    match x with
    | some e => posPart (M e - N e)
    | none => posPart (∑ e ∈ incEdges G w, (N e - M e))
  let b : V → Option E → ℝ := fun w y =>
    match y with
    | some e => posPart (N e - M e)
    | none => posPart (∑ e ∈ incEdges G w, (M e - N e))
  let T : V → ℝ := fun w => ∑ x ∈ optIncEdges G w, a w x
  have ha_nn : ∀ w x, 0 ≤ a w x := fun w x => by cases x <;> exact posPart_nonneg _
  have hb_nn : ∀ w y, 0 ≤ b w y := fun w y => by cases y <;> exact posPart_nonneg _
  have hT_eq : ∀ w, ∑ y ∈ optIncEdges G w, b w y = T w := by
    intro w
    dsimp only [T]
    rw [sum_optIncEdges, sum_optIncEdges]
    dsimp only [a, b]
    have hdiff : ∑ e ∈ incEdges G w, (M e - N e) =
        (∑ e ∈ incEdges G w, posPart (M e - N e)) -
        (∑ e ∈ incEdges G w, posPart (N e - M e)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h := posPart_sub_posPart_neg (M e - N e)
      have hneg : -(M e - N e) = N e - M e := by ring
      rw [hneg] at h
      exact h.symm
    have hdiff' : ∑ e ∈ incEdges G w, (N e - M e) = -(∑ e ∈ incEdges G w, (M e - N e)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_; ring
    rw [hdiff', hdiff]
    set S1 := ∑ e ∈ incEdges G w, posPart (M e - N e)
    set S2 := ∑ e ∈ incEdges G w, posPart (N e - M e)
    rcases le_total S1 S2 with h | h
    · rw [posPart_eq_zero_of_nonpos (by linarith), posPart_eq_of_nonneg (by linarith)]; ring
    · rw [posPart_eq_of_nonneg (by linarith), posPart_eq_zero_of_nonpos (by linarith)]; ring
  let φ : V → Option E → Option E → ℝ := fun w x y =>
    if T w = 0 then 0 else a w x * b w y / T w
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro w x _ y _
    dsimp only [φ]
    split_ifs with h0
    · exact le_refl 0
    · have hTpos : 0 < T w := lt_of_le_of_ne
        (Finset.sum_nonneg fun z _ => ha_nn w z) (Ne.symm h0)
      exact div_nonneg (mul_nonneg (ha_nn w x) (hb_nn w y)) (le_of_lt hTpos)
  · intro w e he
    dsimp only [φ]
    split_ifs with h0
    · simp only [Finset.sum_const_zero]
      have hmem : (some e : Option E) ∈ optIncEdges G w :=
        (some_mem_optIncEdges G).mpr ((mem_incEdges G).mp he)
      have hle : a w (some e) ≤ T w := Finset.single_le_sum (fun z _ => ha_nn w z) hmem
      have hge := ha_nn w (some e)
      exact (le_antisymm (by linarith) hge).symm
    · rw [← Finset.sum_div, ← Finset.mul_sum, hT_eq w, mul_div_cancel_right₀ _ h0]
  · intro w e he
    dsimp only [φ]
    split_ifs with h0
    · simp only [Finset.sum_const_zero]
      have hmem : (some e : Option E) ∈ optIncEdges G w :=
        (some_mem_optIncEdges G).mpr ((mem_incEdges G).mp he)
      have hle : b w (some e) ≤ ∑ y ∈ optIncEdges G w, b w y :=
        Finset.single_le_sum (fun z _ => hb_nn w z) hmem
      rw [hT_eq w] at hle
      have hge := hb_nn w (some e)
      exact (le_antisymm (by linarith) hge).symm
    · rw [← Finset.sum_div, ← Finset.sum_mul, mul_div_cancel_left₀ _ h0]
  · intro w
    dsimp only [φ]
    split_ifs with h0
    · simp only [Finset.sum_const_zero]
      have hle : b w none ≤ ∑ y ∈ optIncEdges G w, b w y :=
        Finset.single_le_sum (fun z _ => hb_nn w z) (none_mem_optIncEdges G w)
      rw [hT_eq w] at hle
      have hge := hb_nn w none
      exact (le_antisymm (by linarith) hge).symm
    · rw [← Finset.sum_div, ← Finset.sum_mul, mul_div_cancel_left₀ _ h0]
  · intro w
    dsimp only [φ]
    split_ifs with h0
    · simp only [Finset.sum_const_zero]
      have hle : a w none ≤ T w :=
        Finset.single_le_sum (fun z _ => ha_nn w z) (none_mem_optIncEdges G w)
      have hge := ha_nn w none
      exact (le_antisymm (by linarith) hge).symm
    · rw [← Finset.sum_div, ← Finset.mul_sum, hT_eq w, mul_div_cancel_right₀ _ h0]

/-- Canonical lift of a feasible pairing `ψ` between `M` and `N` to a sensible pairing by setting
`φ_w(e, e) = min(M(e), N(e))` on diagonal edge entries (`main.tex:288-289`). -/
noncomputable def feasibleToSensible (M N : E → ℝ) (ψ : V → Option E → Option E → ℝ) :
    V → Option E → Option E → ℝ := by
  classical
  exact fun w x y =>
    match x, y with
    | some e, some f => if e = f then min (M e) (N e) else ψ w (some e) (some f)
    | x, y => ψ w x y

theorem isSensiblePairing_feasibleToSensible {G : Multigraph V E} {M N : E → ℝ}
    (hM : IsFractionalMatching G M) (hN : IsFractionalMatching G N)
    {ψ : V → Option E → Option E → ℝ} (hψ : IsFeasiblePairing G M N ψ) :
    IsSensiblePairing G M N (feasibleToSensible M N ψ) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w x hx y hy
    cases x with
    | none => exact hψ.nonneg w none hx y hy
    | some e =>
      cases y with
      | none => exact hψ.nonneg w (some e) hx none hy
      | some f =>
        simp only [feasibleToSensible]
        split_ifs with h
        · exact le_min (hM.nonneg e) (hN.nonneg e)
        · exact hψ.nonneg w (some e) hx (some f) hy
  · intro w e he
    have hx : (some e : Option E) ∈ optIncEdges G w :=
      (some_mem_optIncEdges G).mpr ((mem_incEdges G).mp he)
    have hdiag : ψ w (some e) (some e) = 0 := hψ.diag_eq_zero w hx
    have hsum :
        ∑ y ∈ optIncEdges G w, feasibleToSensible M N ψ w (some e) y =
          min (M e) (N e) + ∑ y ∈ optIncEdges G w, ψ w (some e) y := by
      have hterm : ∀ y ∈ optIncEdges G w,
          feasibleToSensible M N ψ w (some e) y =
            ψ w (some e) y + if y = some e then min (M e) (N e) else 0 := by
        intro y _
        cases y with
        | none => simp [feasibleToSensible]
        | some f =>
          simp only [feasibleToSensible, Option.some.injEq]
          by_cases h : e = f
          · subst h; simp [hdiag]
          · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ _]
      simp [hx, add_comm]
    rw [hsum, hψ.row_edge w e he, posPart_add_min]
  · intro w e he
    have hy : (some e : Option E) ∈ optIncEdges G w :=
      (some_mem_optIncEdges G).mpr ((mem_incEdges G).mp he)
    have hdiag : ψ w (some e) (some e) = 0 := hψ.diag_eq_zero w hy
    have hsum :
        ∑ x ∈ optIncEdges G w, feasibleToSensible M N ψ w x (some e) =
          min (N e) (M e) + ∑ x ∈ optIncEdges G w, ψ w x (some e) := by
      have hterm : ∀ x ∈ optIncEdges G w,
          feasibleToSensible M N ψ w x (some e) =
            ψ w x (some e) + if x = some e then min (N e) (M e) else 0 := by
        intro x _
        cases x with
        | none => simp [feasibleToSensible]
        | some f =>
          simp only [feasibleToSensible, Option.some.injEq]
          by_cases h : f = e
          · subst h; simp [hdiag, min_comm]
          · simp [h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ _]
      simp [hy, add_comm]
    rw [hsum, hψ.col_edge w e he, posPart_add_min]
  · intro w hpos
    have heq : ∑ y ∈ optIncEdges G w, feasibleToSensible M N ψ w none y =
        ∑ y ∈ optIncEdges G w, ψ w none y :=
      Finset.sum_congr rfl fun y _ => by cases y <;> rfl
    rw [heq, hψ.row_empty w] at hpos
    have hlt : 0 < ∑ e ∈ incEdges G w, (N e - M e) := by
      by_contra hle
      rw [posPart_eq_zero_of_nonpos (not_lt.mp hle)] at hpos
      exact lt_irrefl 0 hpos
    rw [Finset.sum_sub_distrib, ← vertexLoad_eq, ← vertexLoad_eq] at hlt
    linarith [hN.vertexLoad_le_one w]
  · intro w hpos
    have heq : ∑ x ∈ optIncEdges G w, feasibleToSensible M N ψ w x none =
        ∑ x ∈ optIncEdges G w, ψ w x none :=
      Finset.sum_congr rfl fun x _ => by cases x <;> rfl
    rw [heq, hψ.col_empty w] at hpos
    have hlt : 0 < ∑ e ∈ incEdges G w, (M e - N e) := by
      by_contra hle
      rw [posPart_eq_zero_of_nonpos (not_lt.mp hle)] at hpos
      exact lt_irrefl 0 hpos
    rw [Finset.sum_sub_distrib, ← vertexLoad_eq, ← vertexLoad_eq] at hlt
    linarith [hM.vertexLoad_le_one w]
  · intro e u w _
    simp [feasibleToSensible]

theorem deltaPairing_feasibleToSensible [Fintype V] (I : StrictRoommatesInstance V E)
    (M N : E → ℝ) (ψ : V → Option E → Option E → ℝ) :
    I.deltaPairing (feasibleToSensible M N ψ) = I.deltaPairing ψ := by
  classical
  rw [I.deltaPairing_eq, I.deltaPairing_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [I.voteOfPairing_eq, I.voteOfPairing_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  cases x with
  | none => cases y <;> rfl
  | some e =>
    cases y with
    | none => rfl
    | some f =>
      simp only [feasibleToSensible]
      split_ifs with h
      · subst h; simp
      · rfl

/-- The product sensible pairing arising from popular mixed-matchings (`main.tex:289`). -/
noncomputable def mixedPairing (G : Multigraph V E) (M N : E → ℝ) :
    V → Option E → Option E → ℝ := fun w x y =>
  match x, y with
  | some e, some f => M e * N f
  | some e, none => M e * (1 - vertexLoad G N w)
  | none, some f => (1 - vertexLoad G M w) * N f
  | none, none => 0

theorem isSensiblePairing_mixedPairing {G : Multigraph V E} {M N : E → ℝ}
    (hM : IsFractionalMatching G M) (hN : IsFractionalMatching G N) :
    IsSensiblePairing G M N (mixedPairing G M N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w x _ y _
    cases x <;> cases y <;> dsimp only [mixedPairing]
    · exact le_refl 0
    · exact mul_nonneg (sub_nonneg.mpr (hM.vertexLoad_le_one w)) (hN.nonneg _)
    · exact mul_nonneg (hM.nonneg _) (sub_nonneg.mpr (hN.vertexLoad_le_one w))
    · exact mul_nonneg (hM.nonneg _) (hN.nonneg _)
  · intro w e _
    rw [sum_optIncEdges]
    dsimp only [mixedPairing]
    rw [← Finset.mul_sum, ← vertexLoad_eq]
    ring
  · intro w e _
    rw [sum_optIncEdges]
    dsimp only [mixedPairing]
    rw [← Finset.sum_mul, ← vertexLoad_eq]
    ring
  · intro w hpos
    rw [sum_optIncEdges] at hpos
    dsimp only [mixedPairing] at hpos
    rw [zero_add, ← Finset.mul_sum, ← vertexLoad_eq] at hpos
    have hNnn : 0 ≤ vertexLoad G N w := hN.vertexLoad_nonneg w
    have h1 : 0 < 1 - vertexLoad G M w := by
      by_contra hle
      have hprod : (1 - vertexLoad G M w) * vertexLoad G N w ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hNnn
      linarith
    linarith
  · intro w hpos
    rw [sum_optIncEdges] at hpos
    dsimp only [mixedPairing] at hpos
    rw [zero_add, ← Finset.sum_mul, ← vertexLoad_eq] at hpos
    have hMnn : 0 ≤ vertexLoad G M w := hM.vertexLoad_nonneg w
    have h1 : 0 < 1 - vertexLoad G N w := by
      by_contra hle
      have hprod : vertexLoad G M w * (1 - vertexLoad G N w) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hMnn (not_lt.mp hle)
      linarith
    linarith
  · intro e u w _
    rfl

theorem deltaPairing_mixedPairing [Fintype V] (I : StrictRoommatesInstance V E) (M N : E → ℝ) :
    I.deltaPairing (mixedPairing I.graph M N) = I.mixedMargin M N := by
  rw [I.deltaPairing_eq, I.mixedMargin_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [I.voteOfPairing_eq, sum_optIncEdges]
  simp_rw [sum_optIncEdges]
  simp only [mixedPairing, zero_mul, zero_add, Finset.sum_add_distrib]
  have hcomm :
      ∑ f ∈ incEdges I.graph w, (1 - vertexLoad I.graph M w) * N f * I.vote w none (some f) =
        ∑ f ∈ incEdges I.graph w, N f * (1 - vertexLoad I.graph M w) * I.vote w none (some f) :=
    Finset.sum_congr rfl fun f _ => by ring
  rw [hcomm]
  ring

/-- Transposed pairing `φᵀ_w(x, y) := φ_w(y, x)` reversing the roles of `M` and `N`. -/
def transposePairing (φ : V → Option E → Option E → ℝ) : V → Option E → Option E → ℝ :=
  fun w x y => φ w y x

theorem IsSensiblePairing.transpose {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (h : IsSensiblePairing G M N φ) :
    IsSensiblePairing G N M (transposePairing φ) :=
  ⟨fun w x hx y hy => h.nonneg w y hy x hx,
   h.col_edge, h.row_edge, h.sens4, h.sens3, h.sens5⟩

theorem IsSensiblePairingNoSens3.transpose {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (h : IsSensiblePairingNoSens3 G M N φ) :
    IsSensiblePairingNoSens4 G N M (transposePairing φ) :=
  ⟨fun w x hx y hy => h.nonneg w y hy x hx,
   h.col_edge, h.row_edge, h.sens4, h.sens5⟩

theorem IsSensiblePairingNoSens4.transpose {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (h : IsSensiblePairingNoSens4 G M N φ) :
    IsSensiblePairingNoSens3 G N M (transposePairing φ) :=
  ⟨fun w x hx y hy => h.nonneg w y hy x hx,
   h.col_edge, h.row_edge, h.sens3, h.sens5⟩

theorem deltaPairing_transpose [Fintype V] (I : StrictRoommatesInstance V E)
    (φ : V → Option E → Option E → ℝ) :
    I.deltaPairing (transposePairing φ) = - I.deltaPairing φ := by
  rw [I.deltaPairing_eq, I.deltaPairing_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [I.voteOfPairing_eq, I.voteOfPairing_eq, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [transposePairing]
  rw [I.vote_skew w y x]
  ring

end PairingAPI

/-! ### Remarks 1 and 2 (`main.tex:292-300`) -/

section Remarks12

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

/-- **Remark 1 (part 1, `main.tex:292-294`)**: Every extra-popular fractional-matching is a
popular fractional-matching. -/
theorem StrictRoommatesInstance.IsExtraPopular.isPopularFractionalMatching
    {I : StrictRoommatesInstance V E} {M : E → ℝ} (h : I.IsExtraPopular M) :
    I.IsPopularFractionalMatching M := by
  refine ⟨h.toFractional, fun N hN ψ hψ => ?_⟩
  rw [← deltaPairing_feasibleToSensible I M N ψ]
  exact h.margin_nonneg N hN _ (isSensiblePairing_feasibleToSensible h.toFractional hN hψ)

/-- **Remark 1 (part 2, `main.tex:292-294`)**: Every extra-popular fractional-matching is a
popular mixed-matching. -/
theorem StrictRoommatesInstance.IsExtraPopular.isPopularMixedMatching
    {I : StrictRoommatesInstance V E} {M : E → ℝ} (h : I.IsExtraPopular M) :
    I.IsPopularMixedMatching M := by
  refine ⟨h.toFractional, fun N hN => ?_⟩
  rw [← deltaPairing_mixedPairing I M N]
  exact h.margin_nonneg N hN _ (isSensiblePairing_mixedPairing h.toFractional hN)

/-- **Remark 2 (part 1, `main.tex:298-300`)**: Every popular mixed-matching is barely-defendable. -/
theorem StrictRoommatesInstance.IsPopularMixedMatching.isBarelyDefendable
    {I : StrictRoommatesInstance V E} {M : E → ℝ} (h : I.IsPopularMixedMatching M) :
    I.IsBarelyDefendable M := by
  refine ⟨h.toFractional, fun N hN =>
    ⟨mixedPairing I.graph M N, isSensiblePairing_mixedPairing h.toFractional hN, ?_⟩⟩
  rw [deltaPairing_mixedPairing]
  exact h.margin_nonneg N hN

/-- **Remark 2 (part 2, `main.tex:298-300`)**: Every popular fractional-matching is
barely-defendable. -/
theorem StrictRoommatesInstance.IsPopularFractionalMatching.isBarelyDefendable
    {I : StrictRoommatesInstance V E} {M : E → ℝ} (h : I.IsPopularFractionalMatching M) :
    I.IsBarelyDefendable M := by
  refine ⟨h.toFractional, fun N hN => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_isFeasiblePairing I.graph M N
  refine ⟨feasibleToSensible M N ψ,
    isSensiblePairing_feasibleToSensible h.toFractional hN hψ, ?_⟩
  rw [deltaPairing_feasibleToSensible]
  exact h.margin_nonneg N hN ψ hψ

/-- Every extra-popular critical fractional-matching is a popular critical fractional-matching. -/
theorem StrictRoommatesInstance.IsExtraPopularCritical.isPopularCritical
    {I : StrictRoommatesInstance V E} {C : Finset V} {M : E → ℝ}
    (h : I.IsExtraPopularCritical C M) : I.IsPopularCritical C M := by
  refine ⟨h.toCritical, fun N hN ψ hψ => ?_⟩
  rw [← deltaPairing_feasibleToSensible I M N ψ]
  exact h.margin_nonneg N hN _
    (isSensiblePairing_feasibleToSensible h.toCritical.toFractional hN.toFractional hψ)

/-- Every extra-popular maximum-weight fractional-matching is a popular maximum-weight
fractional-matching. -/
theorem StrictRoommatesInstance.IsExtraPopularMaxWeight.isPopularMaxWeight
    {I : StrictRoommatesInstance V E} {ω : E → ℝ} {M : E → ℝ}
    (h : I.IsExtraPopularMaxWeight ω M) : I.IsPopularMaxWeight ω M := by
  refine ⟨h.toMaxWeight, fun N hN ψ hψ => ?_⟩
  rw [← deltaPairing_feasibleToSensible I M N ψ]
  exact h.margin_nonneg N hN _
    (isSensiblePairing_feasibleToSensible h.toMaxWeight.toFractional hN.toFractional hψ)

end Remarks12

/-! ### Example 1 (`main.tex:270-274`): Popular Mixed-Matching Not Popular Fractional-Matching -/

section Example1

/-- Bipartite graph of Example 1 (`main.tex:270-274`): vertices `0=u₁, 1=u₂, 2=u₃, 3=w₁, 4=w₂`
and edges `0=(u₁,w₁), 1=(u₁,w₂), 2=(u₂,w₁), 3=(u₂,w₂), 4=(u₃,w₂)`. -/
def example1Graph : Multigraph (Fin 5) (Fin 5) where
  ends
    | 0 => s(0, 3)
    | 1 => s(0, 4)
    | 2 => s(1, 3)
    | 3 => s(1, 4)
    | 4 => s(2, 4)

/-- Strict preference valuations for Example 1 (`main.tex:271`):
`w₁ ≻ w₂` for `u₁, u₂`; only `w₂` for `u₃`; `u₁ ≻ u₂` for `w₁`; `u₁ ≻ u₂ ≻ u₃` for `w₂`. -/
def example1Pref : Fin 5 → Fin 5 → ℝ
  | 0, 0 => 2
  | 0, 1 => 1
  | 1, 2 => 2
  | 1, 3 => 1
  | 2, 4 => 1
  | 3, 0 => 2
  | 3, 2 => 1
  | 4, 1 => 3
  | 4, 3 => 2
  | 4, 4 => 1
  | _, _ => 0

/-- Strict roommates instance of Example 1 (`main.tex:270-274`). -/
def example1Instance : StrictRoommatesInstance (Fin 5) (Fin 5) where
  graph := example1Graph
  loopless := by
    rw [Multigraph.isLoopless_iff]
    intro e
    fin_cases e <;> simp [example1Graph]
  pref := example1Pref
  pref_nonneg := by
    intro w e _
    fin_cases w <;> fin_cases e <;> norm_num [example1Pref]
  prefEmpty := fun _ => 0
  prefEmpty_nonpos := fun _ => le_refl 0
  pref_strict := by
    intro w e₁ e₂ h1 h2 hne
    rw [Multigraph.inc_iff] at h1 h2
    fin_cases w <;> fin_cases e₁ <;> fin_cases e₂ <;>
      simp_all [example1Graph, example1Pref]
  prefEmpty_lt_pref := by
    intro w e he
    rw [Multigraph.inc_iff] at he
    fin_cases w <;> fin_cases e <;>
      simp_all [example1Graph, example1Pref]

/-- The half-matching `M` of Example 1: `1/2` on `(u₁,w₁), (u₁,w₂), (u₂,w₁), (u₂,w₂)` and `0` on
`(u₃,w₂)` (`main.tex:271`). -/
noncomputable def example1M : Fin 5 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | 2 => 1 / 2
  | 3 => 1 / 2
  | 4 => 0

/-- The competing half-matching `N` of Example 1: `N(u₁,w₁) = 1`, `N(u₂,w₂) = N(u₃,w₂) = 1/2`
(`main.tex:273`). -/
noncomputable def example1N : Fin 5 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 1 / 2
  | 4 => 1 / 2

private lemma example1Instance_graph : example1Instance.graph = example1Graph := rfl

private lemma example1_incEdges_0 : incEdges example1Graph 0 = {0, 1} := by
  ext e; rw [mem_incEdges, Multigraph.inc_iff]; fin_cases e <;> simp [example1Graph]

private lemma example1_incEdges_1 : incEdges example1Graph 1 = {2, 3} := by
  ext e; rw [mem_incEdges, Multigraph.inc_iff]; fin_cases e <;> simp [example1Graph]

private lemma example1_incEdges_2 : incEdges example1Graph 2 = {4} := by
  ext e; rw [mem_incEdges, Multigraph.inc_iff]; fin_cases e <;> simp [example1Graph]

private lemma example1_incEdges_3 : incEdges example1Graph 3 = {0, 2} := by
  ext e; rw [mem_incEdges, Multigraph.inc_iff]; fin_cases e <;> simp [example1Graph]

private lemma example1_incEdges_4 : incEdges example1Graph 4 = {1, 3, 4} := by
  ext e; rw [mem_incEdges, Multigraph.inc_iff]; fin_cases e <;> simp [example1Graph]

theorem example1M_isHalfMatching : IsHalfMatching example1Instance.graph example1M := by
  refine ⟨⟨fun e => ?_, fun w => ?_⟩, fun e => ?_⟩
  · fin_cases e <;> norm_num [example1M]
  · rw [vertexLoad_eq, example1Instance_graph]
    match w with
    | 0 => rw [example1_incEdges_0]; simp [example1M]; norm_num
    | 1 => rw [example1_incEdges_1]; simp [example1M]; norm_num
    | 2 => rw [example1_incEdges_2]; simp [example1M]
    | 3 => rw [example1_incEdges_3]; simp [example1M]; norm_num
    | 4 => rw [example1_incEdges_4]; simp [example1M]; norm_num
  · fin_cases e <;> norm_num [example1M]

theorem example1N_isHalfMatching : IsHalfMatching example1Instance.graph example1N := by
  refine ⟨⟨fun e => ?_, fun w => ?_⟩, fun e => ?_⟩
  · fin_cases e <;> norm_num [example1N]
  · rw [vertexLoad_eq, example1Instance_graph]
    match w with
    | 0 => rw [example1_incEdges_0]; simp [example1N]
    | 1 => rw [example1_incEdges_1]; simp [example1N]; norm_num
    | 2 => rw [example1_incEdges_2]; norm_num [example1N]
    | 3 => rw [example1_incEdges_3]; simp [example1N]
    | 4 => rw [example1_incEdges_4]; simp [example1N]; norm_num
  · fin_cases e <;> norm_num [example1N]

private lemma ex1_vote_0_0_1 : example1Instance.vote 0 (some 0) (some 1) = 1 :=
  example1Instance.vote_eq_one_of_lt (by norm_num [example1Instance, example1Pref])

private lemma ex1_vote_0_1_0 : example1Instance.vote 0 (some 1) (some 0) = -1 :=
  example1Instance.vote_eq_neg_one_of_lt (by norm_num [example1Instance, example1Pref])

private lemma ex1_vote_1_2_3 : example1Instance.vote 1 (some 2) (some 3) = 1 :=
  example1Instance.vote_eq_one_of_lt (by norm_num [example1Instance, example1Pref])

private lemma ex1_vote_1_3_2 : example1Instance.vote 1 (some 3) (some 2) = -1 :=
  example1Instance.vote_eq_neg_one_of_lt (by norm_num [example1Instance, example1Pref])

private lemma ex1_vote_3_0_2 : example1Instance.vote 3 (some 0) (some 2) = 1 :=
  example1Instance.vote_eq_one_of_lt (by norm_num [example1Instance, example1Pref])

private lemma ex1_vote_3_2_0 : example1Instance.vote 3 (some 2) (some 0) = -1 :=
  example1Instance.vote_eq_neg_one_of_lt (by norm_num [example1Instance, example1Pref])

private lemma ex1_vote_4_1_3 : example1Instance.vote 4 (some 1) (some 3) = 1 :=
  example1Instance.vote_eq_one_of_lt (by norm_num [example1Instance, example1Pref])

private lemma ex1_vote_4_3_1 : example1Instance.vote 4 (some 3) (some 1) = -1 :=
  example1Instance.vote_eq_neg_one_of_lt (by norm_num [example1Instance, example1Pref])

private lemma ex1_vote_4_1_4 : example1Instance.vote 4 (some 1) (some 4) = 1 :=
  example1Instance.vote_eq_one_of_lt (by norm_num [example1Instance, example1Pref])

private lemma ex1_vote_4_4_1 : example1Instance.vote 4 (some 4) (some 1) = -1 :=
  example1Instance.vote_eq_neg_one_of_lt (by norm_num [example1Instance, example1Pref])

private lemma ex1_vote_4_3_4 : example1Instance.vote 4 (some 3) (some 4) = 1 :=
  example1Instance.vote_eq_one_of_lt (by norm_num [example1Instance, example1Pref])

private lemma ex1_vote_4_4_3 : example1Instance.vote 4 (some 4) (some 3) = -1 :=
  example1Instance.vote_eq_neg_one_of_lt (by norm_num [example1Instance, example1Pref])

/-- **Example 1 (`main.tex:270-274`)**: `example1M` is a popular mixed-matching, yet it is not a
popular fractional-matching (witnessed by `example1N` with `Δ(M, N, φ) = -1/2 < 0`). -/
theorem example1_popularMixed_not_popularFractional :
    example1Instance.IsPopularMixedMatching example1M ∧
    ¬ example1Instance.IsPopularFractionalMatching example1M := by
  constructor
  · refine ⟨example1M_isHalfMatching.toFractional, fun N hN => ?_⟩
    have h0 : N 0 + N 1 ≤ 1 := by
      have := hN.vertexLoad_le_one 0
      rw [vertexLoad_eq] at this
      simpa [example1Instance, example1_incEdges_0] using this
    have h3 : N 0 + N 2 ≤ 1 := by
      have := hN.vertexLoad_le_one 3
      rw [vertexLoad_eq] at this
      simpa [example1Instance, example1_incEdges_3] using this
    have h4 : N 1 + N 3 + N 4 ≤ 1 := by
      have := hN.vertexLoad_le_one 4
      rw [vertexLoad_eq] at this
      simp [example1Instance, example1_incEdges_4] at this
      linarith
    have hmarg : example1Instance.mixedMargin example1M N =
        4 - 3 * N 0 - 2 * N 1 - 2 * N 2 - N 3 - N 4 := by
      rw [example1Instance.mixedMargin_eq, Fin.sum_univ_five]
      simp only [vertexLoad_eq, example1Instance_graph, example1_incEdges_0, example1_incEdges_1,
        example1_incEdges_2, example1_incEdges_3, example1_incEdges_4,
        Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, example1M,
        StrictRoommatesInstance.vote_self, StrictRoommatesInstance.vote_some_none,
        StrictRoommatesInstance.vote_none_some,
        ex1_vote_0_0_1, ex1_vote_0_1_0, ex1_vote_1_2_3, ex1_vote_1_3_2,
        ex1_vote_3_0_2, ex1_vote_3_2_0, ex1_vote_4_1_3, ex1_vote_4_3_1,
        ex1_vote_4_1_4, ex1_vote_4_4_1, ex1_vote_4_3_4, ex1_vote_4_4_3]
      ring
    rw [hmarg]
    linarith
  · intro hpop
    let φ : Fin 5 → Option (Fin 5) → Option (Fin 5) → ℝ := fun w x y =>
      match w, x, y with
      | 0, some 1, some 0 => 1 / 2
      | 1, some 2, none => 1 / 2
      | 2, none, some 4 => 1 / 2
      | 3, some 2, some 0 => 1 / 2
      | 4, some 1, some 4 => 1 / 2
      | _, _, _ => 0
    have hφ : IsFeasiblePairing example1Instance.graph example1M example1N φ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro w x _ y _
        dsimp only [φ]
        split <;> norm_num
      · intro w e he
        rw [example1Instance_graph] at he ⊢
        rw [sum_optIncEdges]
        match w with
        | 0 =>
          rw [example1_incEdges_0] at he ⊢
          rcases Finset.mem_insert.mp he with rfl | h
          · simp [φ, example1M, example1N, posPart_eq_max]; norm_num
          · rcases Finset.mem_singleton.mp h with rfl
            simp [φ, example1M, example1N, posPart_eq_max]
        | 1 =>
          rw [example1_incEdges_1] at he ⊢
          rcases Finset.mem_insert.mp he with rfl | h
          · simp [φ, example1M, example1N, posPart_eq_max]
          · rcases Finset.mem_singleton.mp h with rfl
            simp [φ, example1M, example1N, posPart_eq_max]
        | 2 =>
          rw [example1_incEdges_2] at he ⊢
          rcases Finset.mem_singleton.mp he with rfl
          simp [φ, example1M, example1N, posPart_eq_max]
        | 3 =>
          rw [example1_incEdges_3] at he ⊢
          rcases Finset.mem_insert.mp he with rfl | h
          · simp [φ, example1M, example1N, posPart_eq_max]; norm_num
          · rcases Finset.mem_singleton.mp h with rfl
            simp [φ, example1M, example1N, posPart_eq_max]
        | 4 =>
          rw [example1_incEdges_4] at he ⊢
          rcases Finset.mem_insert.mp he with rfl | h
          · simp [φ, example1M, example1N, posPart_eq_max]
          · rcases Finset.mem_insert.mp h with rfl | h2
            · simp [φ, example1M, example1N, posPart_eq_max]
            · rcases Finset.mem_singleton.mp h2 with rfl
              simp [φ, example1M, example1N, posPart_eq_max]
      · intro w e he
        rw [example1Instance_graph] at he ⊢
        rw [sum_optIncEdges]
        match w with
        | 0 =>
          rw [example1_incEdges_0] at he ⊢
          rcases Finset.mem_insert.mp he with rfl | h
          · simp [φ, example1M, example1N, posPart_eq_max]; norm_num
          · rcases Finset.mem_singleton.mp h with rfl
            simp [φ, example1M, example1N, posPart_eq_max]
        | 1 =>
          rw [example1_incEdges_1] at he ⊢
          rcases Finset.mem_insert.mp he with rfl | h
          · simp [φ, example1M, example1N, posPart_eq_max]
          · rcases Finset.mem_singleton.mp h with rfl
            simp [φ, example1M, example1N, posPart_eq_max]
        | 2 =>
          rw [example1_incEdges_2] at he ⊢
          rcases Finset.mem_singleton.mp he with rfl
          simp [φ, example1M, example1N, posPart_eq_max]
        | 3 =>
          rw [example1_incEdges_3] at he ⊢
          rcases Finset.mem_insert.mp he with rfl | h
          · simp [φ, example1M, example1N, posPart_eq_max]; norm_num
          · rcases Finset.mem_singleton.mp h with rfl
            simp [φ, example1M, example1N, posPart_eq_max]
        | 4 =>
          rw [example1_incEdges_4] at he ⊢
          rcases Finset.mem_insert.mp he with rfl | h
          · simp [φ, example1M, example1N, posPart_eq_max]
          · rcases Finset.mem_insert.mp h with rfl | h2
            · simp [φ, example1M, example1N, posPart_eq_max]
            · rcases Finset.mem_singleton.mp h2 with rfl
              simp [φ, example1M, example1N, posPart_eq_max]
      · intro w
        rw [example1Instance_graph, sum_optIncEdges]
        match w with
        | 0 =>
          rw [example1_incEdges_0]; simp [φ, example1M, example1N, posPart_eq_max]
          norm_num
        | 1 => rw [example1_incEdges_1]; simp [φ, example1M, example1N, posPart_eq_max]
        | 2 => rw [example1_incEdges_2]; simp [φ, example1M, example1N, posPart_eq_max]
        | 3 =>
          rw [example1_incEdges_3]; simp [φ, example1M, example1N, posPart_eq_max]
          norm_num
        | 4 => rw [example1_incEdges_4]; simp [φ, example1M, example1N, posPart_eq_max]
      · intro w
        rw [example1Instance_graph, sum_optIncEdges]
        match w with
        | 0 =>
          rw [example1_incEdges_0]; simp [φ, example1M, example1N, posPart_eq_max]
          norm_num
        | 1 => rw [example1_incEdges_1]; simp [φ, example1M, example1N, posPart_eq_max]
        | 2 => rw [example1_incEdges_2]; simp [φ, example1M, example1N, posPart_eq_max]
        | 3 =>
          rw [example1_incEdges_3]; simp [φ, example1M, example1N, posPart_eq_max]
          norm_num
        | 4 =>
          rw [example1_incEdges_4]; simp [φ, example1M, example1N, posPart_eq_max]
    have hge := hpop.margin_nonneg example1N example1N_isHalfMatching.toFractional φ hφ
    have hval : example1Instance.deltaPairing φ = - (1 / 2) := by
      rw [example1Instance.deltaPairing_eq, Fin.sum_univ_five]
      simp only [StrictRoommatesInstance.voteOfPairing_eq, sum_optIncEdges,
        example1Instance_graph, example1_incEdges_0, example1_incEdges_1,
        example1_incEdges_2, example1_incEdges_3, example1_incEdges_4,
        Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, φ,
        StrictRoommatesInstance.vote_self, StrictRoommatesInstance.vote_some_none,
        StrictRoommatesInstance.vote_none_some,
        ex1_vote_0_1_0, ex1_vote_3_2_0, ex1_vote_4_1_4]
      norm_num
    linarith

end Example1

end Papers.arxiv_2409_16173
