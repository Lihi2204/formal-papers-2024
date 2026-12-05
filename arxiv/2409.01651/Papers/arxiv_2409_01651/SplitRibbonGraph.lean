module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.HalfDessin

/-!
# Ribbon-Graph Vertex Splitting Surgery (`splitRG`)

This module implements the Type (I) vertex-splitting surgery on `TauCeti.RibbonGraph.{0}`
underlying Lemma 3.3 of `arXiv:2409.01651v1`:

* `splitRG M d₁ s`: splits the vertex `M.vertexOf d₁` into two vertices connected by a new edge
  `{Sum.inr true, Sum.inr false}`, with exact vertex equivalence (`splitVertEquiv`), face and
  planarity preservation (`splitRG_isPlanar`), and boundary/interior `IsBoundaryVertex` and
  `NextBoundaryRG` characterizations for Type (I) surgeries (Type (II) contraction lives in
  `ContractRibbonGraph`).

All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset PaperLib TauCeti

/-! ### 1. Cyclic Orbit Distinctness and `splitRG` Definition -/

theorem pow_rot_ne_of_lt_deg (M : RibbonGraph.{0}) (d : M.D) {i j : ℕ}
    (hi : i < M.vertexDegree (M.vertexOf d)) (hj : j < M.vertexDegree (M.vertexOf d))
    (hij : i ≠ j) : (M.rot ^ i) d ≠ (M.rot ^ j) d := fun heq ↦ by
  have hmp := M.vertexDegree_vertexOf_eq_minimalPeriod d
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact absurd (Function.iterate_injOn_Iio_minimalPeriod (hmp ▸ hj) (hmp ▸ hi)
      (by simpa [Perm.coe_pow] using heq.symm)) (by omega)
  · exact absurd (Function.iterate_injOn_Iio_minimalPeriod (hmp ▸ hi) (hmp ▸ hj)
      (by simpa [Perm.coe_pow] using heq)) (by omega)

/-- Split vertex `M.vertexOf d₁` of `M` by detaching the `s` consecutive darts
`d₁, M.rot d₁, ..., (M.rot ^ (s - 1)) d₁` onto a new vertex `inr true` connected to the remaining
vertex `inr false` by the bridge edge `{inr true, inr false}`. -/
@[expose] def splitRG (M : RibbonGraph.{0}) (d₁ : M.D) (s : ℕ) : RibbonGraph.{0} where
  D := M.D ⊕ Bool
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := swap (Sum.inl d₁) (Sum.inr false) * swap (Sum.inl ((M.rot ^ s) d₁)) (Sum.inr true) *
    Perm.sumCongr M.rot (swap false true)
  edgeRev := Perm.sumCongr M.edgeRev (swap false true)
  isPerfectMatching_edgeRev := isPerfectMatching_iff.mpr
    ⟨fun x ↦ by rcases x with d | b <;> [simp; cases b <;> rfl],
     fun x h ↦ by rcases x with d | b <;> [exact M.edgeRev_ne d (Sum.inl.inj h); cases b <;>
       simp at h]⟩

/-- Inclusion of original darts into `splitRG M d₁ s`. -/
abbrev splitInl (M : RibbonGraph.{0}) (d₁ : M.D) (s : ℕ) (x : M.D) :
    (splitRG M d₁ s).D := Sum.inl x

/-- The two new darts of the split bridge edge in `splitRG M d₁ s`. -/
abbrev splitInr (M : RibbonGraph.{0}) (d₁ : M.D) (s : ℕ) (b : Bool) :
    (splitRG M d₁ s).D := Sum.inr b

@[simp] theorem splitRG_edgeRev_inl (M : RibbonGraph.{0}) (d₁ : M.D) (s : ℕ) (x : M.D) :
    (splitRG M d₁ s).edgeRev (splitInl M d₁ s x) = splitInl M d₁ s (M.edgeRev x) := rfl

@[simp] theorem splitRG_edgeRev_inr (M : RibbonGraph.{0}) (d₁ : M.D) (s : ℕ) (b : Bool) :
    (splitRG M d₁ s).edgeRev (splitInr M d₁ s b) = splitInr M d₁ s (!b) := by cases b <;> rfl

theorem splitRG_rot_inl_of_ne (M : RibbonGraph.{0}) (d₁ : M.D) (s : ℕ) {x : M.D}
    (h1 : M.rot x ≠ d₁) (h2 : M.rot x ≠ (M.rot ^ s) d₁) :
    (splitRG M d₁ s).rot (splitInl M d₁ s x) = splitInl M d₁ s (M.rot x) := by
  change (swap (Sum.inl d₁) (Sum.inr false) * swap (Sum.inl ((M.rot ^ s) d₁)) (Sum.inr true) *
    Perm.sumCongr M.rot (swap false true)) (Sum.inl x) = Sum.inl (M.rot x)
  rw [Perm.mul_apply, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl,
    swap_apply_of_ne_of_ne (Sum.inl_injective.ne h2) Sum.inl_ne_inr,
    swap_apply_of_ne_of_ne (Sum.inl_injective.ne h1) Sum.inl_ne_inr]

theorem splitRG_rot_pred_d1 (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) :
    (splitRG M d₁ s).rot (splitInl M d₁ s (M.rot⁻¹ d₁)) = splitInr M d₁ s false := by
  have hd2_ne : d₁ ≠ (M.rot ^ s) d₁ := pow_rot_ne_of_lt_deg M d₁ (i := 0) (by omega) hs (by omega)
  change (swap (Sum.inl d₁) (Sum.inr false) * swap (Sum.inl ((M.rot ^ s) d₁)) (Sum.inr true) *
    Perm.sumCongr M.rot (swap false true)) (Sum.inl (M.rot⁻¹ d₁)) = Sum.inr false
  rw [Perm.mul_apply, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl, Perm.inv_def,
    M.rot.apply_symm_apply, swap_apply_of_ne_of_ne (Sum.inl_injective.ne hd2_ne) Sum.inl_ne_inr,
    swap_apply_left]

theorem splitRG_rot_pred_d2 (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ} (hs0 : 0 < s) :
    (splitRG M d₁ s).rot (splitInl M d₁ s ((M.rot ^ (s - 1)) d₁)) = splitInr M d₁ s true := by
  have hstep : M.rot ((M.rot ^ (s - 1)) d₁) = (M.rot ^ s) d₁ := by
    rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hs0]
  change (swap (Sum.inl d₁) (Sum.inr false) * swap (Sum.inl ((M.rot ^ s) d₁)) (Sum.inr true) *
    Perm.sumCongr M.rot (swap false true)) (Sum.inl ((M.rot ^ (s - 1)) d₁)) = Sum.inr true
  rw [Perm.mul_apply, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl, hstep, swap_apply_left,
    swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))]

theorem splitRG_rot_inr_false (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) :
    (splitRG M d₁ s).rot (splitInr M d₁ s false) = splitInl M d₁ s ((M.rot ^ s) d₁) := by
  have hd2_ne : (M.rot ^ s) d₁ ≠ d₁ := pow_rot_ne_of_lt_deg M d₁ hs (j := 0) (by omega) (by omega)
  change (swap (Sum.inl d₁) (Sum.inr false) * swap (Sum.inl ((M.rot ^ s) d₁)) (Sum.inr true) *
    Perm.sumCongr M.rot (swap false true)) (Sum.inr false) = Sum.inl ((M.rot ^ s) d₁)
  rw [Perm.mul_apply, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr,
    show swap false true false = true from swap_apply_left false true, swap_apply_right,
    swap_apply_of_ne_of_ne (Sum.inl_injective.ne hd2_ne) Sum.inl_ne_inr]

theorem splitRG_rot_inr_true (M : RibbonGraph.{0}) (d₁ : M.D) (s : ℕ) :
    (splitRG M d₁ s).rot (splitInr M d₁ s true) = splitInl M d₁ s d₁ := by
  change (swap (Sum.inl d₁) (Sum.inr false) * swap (Sum.inl ((M.rot ^ s) d₁)) (Sum.inr true) *
    Perm.sumCongr M.rot (swap false true)) (Sum.inr true) = Sum.inl d₁
  rw [Perm.mul_apply, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr, swap_apply_right,
    swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)), swap_apply_right]

theorem splitRG_facePerm_inl_of_ne (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) {x : M.D}
    (h1 : M.facePerm x ≠ M.rot⁻¹ d₁) (h2 : M.facePerm x ≠ (M.rot ^ (s - 1)) d₁) :
    (splitRG M d₁ s).facePerm (splitInl M d₁ s x) = splitInl M d₁ s (M.facePerm x) := by
  have hn1 : M.rot (M.facePerm x) ≠ d₁ := fun hc ↦
    h1 (by rw [← hc, Perm.inv_def, M.rot.symm_apply_apply])
  have hn2 : M.rot (M.facePerm x) ≠ (M.rot ^ s) d₁ := fun hc ↦ h2 <| M.rot.injective <| by
    rw [hc, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hs0]
  rw [(splitRG M d₁ s).facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, Perm.inv_def,
    Equiv.symm_apply_eq, splitRG_rot_inl_of_ne M d₁ s hn1 hn2, splitRG_edgeRev_inl,
    M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, Perm.inv_def, M.rot.apply_symm_apply]

theorem splitRG_facePerm_special (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) :
    (splitRG M d₁ s).facePerm (splitInr M d₁ s true) = splitInl M d₁ s (M.rot⁻¹ d₁) ∧
    (splitRG M d₁ s).facePerm (splitInr M d₁ s false) = splitInl M d₁ s ((M.rot ^ (s - 1)) d₁) ∧
    (splitRG M d₁ s).facePerm (splitInl M d₁ s (M.edgeRev d₁)) = splitInr M d₁ s true ∧
    (splitRG M d₁ s).facePerm (splitInl M d₁ s (M.edgeRev ((M.rot ^ s) d₁))) =
      splitInr M d₁ s false := by
  have hf (a b : (splitRG M d₁ s).D) (h : (splitRG M d₁ s).rot b = (splitRG M d₁ s).edgeRev a) :
      (splitRG M d₁ s).facePerm a = b := by
    rw [(splitRG M d₁ s).facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, Perm.inv_def,
      Equiv.symm_apply_eq, h]
  refine ⟨hf _ _ (splitRG_rot_pred_d1 M d₁ hs0 hs), hf _ _ (splitRG_rot_pred_d2 M d₁ hs0),
    hf _ _ (by rw [splitRG_rot_inr_true, splitRG_edgeRev_inl, M.edgeRev_apply_apply]),
    hf _ _ (by rw [splitRG_rot_inr_false M d₁ hs0 hs, splitRG_edgeRev_inl, M.edgeRev_apply_apply])⟩

theorem splitRG_faceOf_inr (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) :
    (splitRG M d₁ s).faceOf (splitInr M d₁ s true) =
      (splitRG M d₁ s).faceOf (splitInl M d₁ s (M.rot⁻¹ d₁)) ∧
    (splitRG M d₁ s).faceOf (splitInr M d₁ s false) =
      (splitRG M d₁ s).faceOf (splitInl M d₁ s ((M.rot ^ (s - 1)) d₁)) := by
  obtain ⟨h1, h2, _, _⟩ := splitRG_facePerm_special M d₁ hs0 hs
  exact ⟨by rw [← h1, (splitRG M d₁ s).faceOf_facePerm],
         by rw [← h2, (splitRG M d₁ s).faceOf_facePerm]⟩

private noncomputable def splitRG_dual_deleteEdge_iso (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) :
    ((splitRG M d₁ s).dual.deleteEdge (splitInr M d₁ s false)).Iso M.dual := by
  obtain ⟨hft, hff, hpt, hpf⟩ := splitRG_facePerm_special M d₁ hs0 hs
  have hrev_f : (splitRG M d₁ s).dual.edgeRev (splitInr M d₁ s false) = splitInr M d₁ s true := rfl
  let dartEquiv : ((splitRG M d₁ s).dual.deleteEdge (splitInr M d₁ s false)).D ≃ M.D :=
    { toFun := fun x ↦ match h : (x.1 : M.D ⊕ Bool) with
        | Sum.inl d => d
        | Sum.inr false => (x.2.1 h).elim
        | Sum.inr true => (x.2.2 (h.trans hrev_f.symm)).elim
      invFun := fun d ↦ ⟨Sum.inl d, Sum.inl_ne_inr, Sum.inl_ne_inr⟩
      left_inv := fun ⟨x, hx1, hx2⟩ ↦ Subtype.ext <| by
        rcases x with d | b <;> [rfl; (cases b <;> [exact (hx1 rfl).elim; exact (hx2 rfl).elim])]
      right_inv := fun _ ↦ rfl }
  refine { dart := dartEquiv, map_rot := fun x ↦ ?_, map_edgeRev := fun x ↦ ?_ }
  · obtain ⟨d, rfl⟩ : ∃ d, x = ⟨Sum.inl d, Sum.inl_ne_inr, Sum.inl_ne_inr⟩ :=
      ⟨dartEquiv x, (dartEquiv.symm_apply_apply x).symm⟩
    have hval : ∀ (z : (splitRG M d₁ s).D)
        (hz : z ≠ splitInr M d₁ s false ∧ z ≠ splitInr M d₁ s true) (y : M.D),
        z = Sum.inl y → dartEquiv ⟨z, hz⟩ = y := fun _ _ _ hy ↦ by subst hy; rfl
    apply hval
    change skipStep (splitRG M d₁ s).facePerm (splitInr M d₁ s false) (splitInr M d₁ s true)
      (splitInl M d₁ s d) = splitInl M d₁ s (M.facePerm d)
    rw [skipStep_def]
    by_cases h1 : M.facePerm d = M.rot⁻¹ d₁
    · have hd : d = M.edgeRev d₁ := M.edgeRev.injective <| by
        have h := congrArg M.rot h1
        rw [Perm.inv_def, M.rot.apply_symm_apply, M.facePerm_eq_rot_inv_mul_edgeRev,
          Perm.mul_apply, Perm.inv_def, M.rot.apply_symm_apply] at h
        exact h.trans (M.edgeRev_apply_apply d₁).symm
      rw [hd, hpt, hft, ← h1, hd]; simp
    · by_cases h2 : M.facePerm d = (M.rot ^ (s - 1)) d₁
      · have hd : d = M.edgeRev ((M.rot ^ s) d₁) := M.edgeRev.injective <| by
          have h := congrArg M.rot h2
          have hs' : M.rot ((M.rot ^ (s - 1)) d₁) = (M.rot ^ s) d₁ := by
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hs0]
          rw [hs', M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, Perm.inv_def,
            M.rot.apply_symm_apply] at h
          exact h.trans (M.edgeRev_apply_apply _).symm
        rw [hd, hpf, hff, ← h2, hd]; simp
      · rw [splitRG_facePerm_inl_of_ne M d₁ hs0 h1 h2]; simp
  · obtain ⟨d, rfl⟩ : ∃ d, x = ⟨Sum.inl d, Sum.inl_ne_inr, Sum.inl_ne_inr⟩ :=
      ⟨dartEquiv x, (dartEquiv.symm_apply_apply x).symm⟩
    rfl

theorem splitRG_faceOf_inl_eq_iff (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) (x y : M.D) :
    (splitRG M d₁ s).faceOf (splitInl M d₁ s x) = (splitRG M d₁ s).faceOf (splitInl M d₁ s y) ↔
      M.faceOf x = M.faceOf y := by
  let hiso := splitRG_dual_deleteEdge_iso M d₁ hs0 hs
  let x' : ((splitRG M d₁ s).dual.deleteEdge (splitInr M d₁ s false)).D :=
    ⟨Sum.inl x, Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  let y' : ((splitRG M d₁ s).dual.deleteEdge (splitInr M d₁ s false)).D :=
    ⟨Sum.inl y, Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  have h1 : M.faceOf x = M.faceOf y ↔ M.dual.vertexOf (hiso.dart x') =
      M.dual.vertexOf (hiso.dart y') := by
    rw [M.faceOf_eq_faceOf_iff, M.dual.vertexOf_eq_vertexOf_iff]; rfl
  have h2 : M.dual.vertexOf (hiso.dart x') = M.dual.vertexOf (hiso.dart y') ↔
      ((splitRG M d₁ s).dual.deleteEdge (splitInr M d₁ s false)).vertexOf x' =
        ((splitRG M d₁ s).dual.deleteEdge (splitInr M d₁ s false)).vertexOf y' := by
    rw [← hiso.vertexEquiv_vertexOf x', ← hiso.vertexEquiv_vertexOf y',
      hiso.vertexEquiv.injective.eq_iff]
  rw [h1, h2,
    ((splitRG M d₁ s).dual.deleteEdge (splitInr M d₁ s false)).vertexOf_eq_vertexOf_iff,
    (splitRG M d₁ s).faceOf_eq_faceOf_iff]
  exact (sameCycle_skipPerm_iff (splitRG M d₁ s).facePerm
    (splitInr M d₁ s false) (splitInr M d₁ s true) x' y').symm

private theorem finRotate_val_of_lt {k : ℕ} {i : Fin (k + 1)} (hi : i.1 < k) :
    (finRotate (k + 1) i).1 = i.1 + 1 := by
  rw [finRotate_apply]; exact Fin.val_add_one_of_lt' (by omega)

private theorem splitRG_cycle_step (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) (b : Bool) :
    let len := match b with | true => s | false => M.vertexDegree (M.vertexOf d₁) - s
    let off := match b with | true => 0 | false => s
    let f : Fin (len + 1) → (splitRG M d₁ s).D := fun i ↦
      if i.1 < len then splitInl M d₁ s ((M.rot ^ (off + i.1)) d₁) else splitInr M d₁ s b
    Function.Injective f ∧
      ∀ i : Fin (len + 1), (splitRG M d₁ s).rot (f i) = f (finRotate (len + 1) i) := by
  intro len off f
  have hlen_pos : 0 < len := by cases b <;> dsimp [len] <;> omega
  have hoff_len : off + len ≤ M.vertexDegree (M.vertexOf d₁) := by
    cases b <;> dsimp [off, len] <;> omega
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [f] at hij
    by_cases hi : i.1 < len <;> by_cases hj : j.1 < len <;> simp only [hi, hj, ↓reduceIte] at hij
    · by_cases hv : i.1 = j.1
      · exact Fin.ext hv
      · exact absurd (Sum.inl.inj hij) (pow_rot_ne_of_lt_deg M d₁ (by omega) (by omega) (by omega))
    · exact absurd hij Sum.inl_ne_inr
    · exact absurd hij Sum.inr_ne_inl
    · exact Fin.ext (by omega)
  · by_cases hi : i.1 < len
    · have hrot_val := finRotate_val_of_lt hi
      by_cases hi1 : i.1 + 1 < len
      · simp only [f, hi, ↓reduceIte, hrot_val, hi1]
        have hn1 : M.rot ((M.rot ^ (off + i.1)) d₁) ≠ d₁ := by
          rw [← Perm.mul_apply, ← pow_succ']
          exact pow_rot_ne_of_lt_deg M d₁ (by omega) (j := 0) (by omega) (by omega)
        have hn2 : M.rot ((M.rot ^ (off + i.1)) d₁) ≠ (M.rot ^ s) d₁ := by
          rw [← Perm.mul_apply, ← pow_succ']
          exact pow_rot_ne_of_lt_deg M d₁ (by omega) hs
            (by cases b <;> dsimp [off, len] at * <;> omega)
        rw [splitRG_rot_inl_of_ne M d₁ s hn1 hn2, ← Perm.mul_apply, ← pow_succ',
          show off + i.1 + 1 = off + (i.1 + 1) by omega]
      · have hnlt : ¬ (finRotate (len + 1) i).1 < len := by rw [hrot_val]; omega
        simp only [f, hi, ↓reduceIte, hnlt]
        cases b
        · dsimp [off, len] at hi hi1 ⊢
          have hpred : (M.rot ^ (s + i.1)) d₁ = M.rot⁻¹ d₁ := by
            rw [show s + i.1 = M.vertexDegree (M.vertexOf d₁) - 1 by omega, Perm.inv_def,
              Equiv.eq_symm_apply, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
            exact M.rot_pow_vertexDegree d₁
          rw [hpred]; exact splitRG_rot_pred_d1 M d₁ hs0 hs
        · dsimp [off, len] at hi hi1 ⊢; rw [zero_add, show i.1 = s - 1 by omega]
          exact splitRG_rot_pred_d2 M d₁ hs0
    · rw [show i = Fin.last len from Fin.ext (by simp; omega)]
      simp only [f, Fin.val_last, lt_irrefl, ↓reduceIte, finRotate_last, Fin.val_zero, hlen_pos,
        add_zero]
      cases b
      · exact splitRG_rot_inr_false M d₁ hs0 hs
      · simpa [off] using splitRG_rot_inr_true M d₁ s

private theorem cycle_card_and_orbit {X : Type} [Fintype X] [DecidableEq X] (ρ : Perm X)
    {n : ℕ} (f : Fin (n + 1) → X) (hf_inj : Function.Injective f)
    (hf_step : ∀ i : Fin (n + 1), ρ (f i) = f (finRotate (n + 1) i)) (i₀ : Fin (n + 1)) :
    (∀ x : X, ρ.SameCycle x (f i₀) ↔ x ∈ Set.range f) ∧
      (univ.filter fun x : X ↦ ρ.SameCycle x (f i₀)).card = n + 1 := by
  have hpow (k : ℕ) (i : Fin (n + 1)) : (ρ ^ k) (f i) = f ((finRotate (n + 1) ^ k) i) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hf_step, ← Perm.mul_apply, ← pow_succ']
  have hfin_pow : ∀ m : ℕ, ∀ hm : m < n + 1, (finRotate (n + 1) ^ m) 0 = ⟨m, hm⟩ := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; rw [pow_succ', Perm.mul_apply, ih (by omega)]
      exact Fin.ext (finRotate_val_of_lt (i := ⟨m, by omega⟩) (by dsimp; omega))
  have hiff (x : X) : ρ.SameCycle x (f i₀) ↔ x ∈ Set.range f := by
    refine ⟨fun hsc ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · obtain ⟨k, _, hk⟩ := hsc.symm.exists_pos_pow_eq_of_mem_periodicPts
        (ρ.injective.mem_periodicPts _)
      exact ⟨(finRotate (n + 1) ^ k) i₀, (hpow k i₀).symm.trans hk⟩
    · subst hi
      have h1 : ρ.SameCycle (f 0) (f i) :=
        ⟨(i.1 : ℤ), by rw [zpow_natCast, hpow, hfin_pow i.1 i.2]⟩
      exact h1.symm.trans ⟨(i₀.1 : ℤ), by rw [zpow_natCast, hpow, hfin_pow i₀.1 i₀.2]⟩
  refine ⟨hiff, ?_⟩
  rw [show (univ.filter fun x : X ↦ ρ.SameCycle x (f i₀)) = univ.map ⟨f, hf_inj⟩ from
    ext fun x ↦ by simp [hiff, Set.mem_range], card_map, card_fin]

theorem splitRG_other_cycle (M : RibbonGraph.{0}) (d₁ : M.D) (s : ℕ) {z : M.D}
    (hz : M.vertexOf z ≠ M.vertexOf d₁) :
    (∀ y : (splitRG M d₁ s).D, (splitRG M d₁ s).rot.SameCycle y (splitInl M d₁ s z) ↔
      ∃ w : M.D, y = splitInl M d₁ s w ∧ M.rot.SameCycle w z) ∧
    (splitRG M d₁ s).vertexDegree ((splitRG M d₁ s).vertexOf (splitInl M d₁ s z)) =
      M.vertexDegree (M.vertexOf z) := by
  have hstep {w : M.D} (hw : M.rot.SameCycle w z) :
      (splitRG M d₁ s).rot (splitInl M d₁ s w) = splitInl M d₁ s (M.rot w) := by
    have hn1 : M.rot w ≠ d₁ := fun hc ↦ hz <| M.vertexOf_eq_vertexOf_iff.mpr <|
      hw.symm.trans ((SameCycle.apply_right (SameCycle.refl M.rot w)).trans
        (hc ▸ SameCycle.refl _ _))
    have hn2 : M.rot w ≠ (M.rot ^ s) d₁ := fun hc ↦ hz <| M.vertexOf_eq_vertexOf_iff.mpr <| by
      have hsc1 : M.rot.SameCycle (M.rot w) d₁ := by
        rw [hc]; exact ⟨-(s : ℤ), by rw [zpow_neg, zpow_natCast, Perm.inv_def, Equiv.symm_apply_eq]⟩
      exact hw.symm.trans ((SameCycle.apply_right (SameCycle.refl M.rot w)).trans hsc1)
    exact splitRG_rot_inl_of_ne M d₁ s hn1 hn2
  have hpow : ∀ k : ℕ, ∀ {w : M.D}, M.rot.SameCycle w z →
      ((splitRG M d₁ s).rot ^ k) (splitInl M d₁ s w) = splitInl M d₁ s ((M.rot ^ k) w) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro w hw
      have h1 : M.rot.SameCycle ((M.rot ^ k) w) w :=
        ⟨-(k : ℤ), by rw [zpow_neg, zpow_natCast, Perm.inv_def, Equiv.symm_apply_eq]⟩
      rw [pow_succ', Perm.mul_apply, ih hw, hstep (h1.trans hw), ← Perm.mul_apply, ← pow_succ']
  have hiff (y : (splitRG M d₁ s).D) :
      (splitRG M d₁ s).rot.SameCycle y (splitInl M d₁ s z) ↔
        ∃ w : M.D, y = splitInl M d₁ s w ∧ M.rot.SameCycle w z := by
    refine ⟨fun hsc ↦ ?_, fun ⟨w, hw_eq, hw⟩ ↦ ?_⟩
    · obtain ⟨k, _, hk⟩ := hsc.symm.exists_pos_pow_eq_of_mem_periodicPts
        ((splitRG M d₁ s).rot.injective.mem_periodicPts _)
      rw [hpow k (SameCycle.refl M.rot z)] at hk
      exact ⟨(M.rot ^ k) z, hk.symm, ⟨-(k : ℤ), by
        rw [zpow_neg, zpow_natCast, Perm.inv_def, Equiv.symm_apply_eq]⟩⟩
    · subst hw_eq
      obtain ⟨k, _, hk⟩ := hw.symm.exists_pos_pow_eq_of_mem_periodicPts
        (M.rot.injective.mem_periodicPts _)
      exact ⟨-(k : ℤ), by
        rw [zpow_neg, zpow_natCast, Perm.inv_def, Equiv.symm_apply_eq,
          hpow k (SameCycle.refl M.rot z), hk]⟩
  refine ⟨hiff, ?_⟩
  have hmap : (univ.filter fun y ↦
      (splitRG M d₁ s).vertexOf y = (splitRG M d₁ s).vertexOf (splitInl M d₁ s z)) =
      (univ.filter fun w ↦ M.vertexOf w = M.vertexOf z).map
        ⟨splitInl M d₁ s, Sum.inl_injective⟩ := by
    ext y; rw [mem_filter, mem_map]; simp only [mem_univ, true_and, mem_filter,
      (splitRG M d₁ s).vertexOf_eq_vertexOf_iff, M.vertexOf_eq_vertexOf_iff, hiff]
    exact ⟨fun ⟨w, h1, h2⟩ ↦ ⟨w, h2, h1.symm⟩, fun ⟨w, h2, h1⟩ ↦ ⟨w, h1.symm, h2⟩⟩
  rw [(splitRG M d₁ s).vertexDegree_def, M.vertexDegree_def, hmap, card_map]

theorem splitRG_degrees_and_ne (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) :
    (splitRG M d₁ s).vertexDegree ((splitRG M d₁ s).vertexOf (splitInr M d₁ s true)) = s + 1 ∧
    (splitRG M d₁ s).vertexDegree ((splitRG M d₁ s).vertexOf (splitInr M d₁ s false)) =
      M.vertexDegree (M.vertexOf d₁) - s + 1 ∧
    (splitRG M d₁ s).vertexOf (splitInr M d₁ s true) ≠
      (splitRG M d₁ s).vertexOf (splitInr M d₁ s false) ∧
    (∀ y, (splitRG M d₁ s).vertexOf y = (splitRG M d₁ s).vertexOf (splitInr M d₁ s true) ↔
      y = splitInr M d₁ s true ∨ ∃ i < s, y = splitInl M d₁ s ((M.rot ^ i) d₁)) ∧
    (∀ y, (splitRG M d₁ s).vertexOf y = (splitRG M d₁ s).vertexOf (splitInr M d₁ s false) ↔
      y = splitInr M d₁ s false ∨
        ∃ i < M.vertexDegree (M.vertexOf d₁) - s, y = splitInl M d₁ s ((M.rot ^ (s + i)) d₁)) := by
  obtain ⟨hf₁_inj, hf₁_step⟩ := splitRG_cycle_step M d₁ hs0 hs true
  obtain ⟨horb₁, hcard₁⟩ := cycle_card_and_orbit (splitRG M d₁ s).rot _ hf₁_inj hf₁_step
    (Fin.last s)
  obtain ⟨hf₂_inj, hf₂_step⟩ := splitRG_cycle_step M d₁ hs0 hs false
  obtain ⟨horb₂, hcard₂⟩ := cycle_card_and_orbit (splitRG M d₁ s).rot _ hf₂_inj hf₂_step
    (Fin.last (M.vertexDegree (M.vertexOf d₁) - s))
  simp only [Fin.val_last, lt_irrefl, ↓reduceIte, zero_add] at horb₁ hcard₁ horb₂ hcard₂
  have horb₁' (y) : (splitRG M d₁ s).vertexOf y =
      (splitRG M d₁ s).vertexOf (splitInr M d₁ s true) ↔
      y = splitInr M d₁ s true ∨ ∃ i < s, y = splitInl M d₁ s ((M.rot ^ i) d₁) := by
    rw [(splitRG M d₁ s).vertexOf_eq_vertexOf_iff, horb₁]; constructor
    · rintro ⟨i, hi⟩; by_cases hlt : i.1 < s <;> simp only [hlt, ↓reduceIte] at hi
      · exact Or.inr ⟨i.1, hlt, hi.symm⟩
      · exact Or.inl hi.symm
    · rintro (rfl | ⟨i, hlt, rfl⟩)
      · exact ⟨Fin.last s, by simp⟩
      · exact ⟨⟨i, by omega⟩, by simp [hlt]⟩
  have horb₂' (y) : (splitRG M d₁ s).vertexOf y =
      (splitRG M d₁ s).vertexOf (splitInr M d₁ s false) ↔
      y = splitInr M d₁ s false ∨
        ∃ i < M.vertexDegree (M.vertexOf d₁) - s, y = splitInl M d₁ s ((M.rot ^ (s + i)) d₁) := by
    rw [(splitRG M d₁ s).vertexOf_eq_vertexOf_iff, horb₂]; constructor
    · rintro ⟨i, hi⟩; by_cases hlt : i.1 < M.vertexDegree (M.vertexOf d₁) - s <;>
        simp only [hlt, ↓reduceIte] at hi
      · exact Or.inr ⟨i.1, hlt, hi.symm⟩
      · exact Or.inl hi.symm
    · rintro (rfl | ⟨i, hlt, rfl⟩)
      · exact ⟨Fin.last (M.vertexDegree (M.vertexOf d₁) - s), by simp⟩
      · exact ⟨⟨i, by omega⟩, by simp [hlt]⟩
  refine ⟨?_, ?_, fun heq ↦ ?_, horb₁', horb₂'⟩
  · rw [(splitRG M d₁ s).vertexDegree_def, ← hcard₁]
    exact congrArg card (ext fun x ↦ by simp [(splitRG M d₁ s).vertexOf_eq_vertexOf_iff])
  · rw [(splitRG M d₁ s).vertexDegree_def, ← hcard₂]
    exact congrArg card (ext fun x ↦ by simp [(splitRG M d₁ s).vertexOf_eq_vertexOf_iff])
  · rcases (horb₁' _).mp heq.symm with hi | ⟨_, _, hi⟩
    · exact Bool.noConfusion (Sum.inr.inj hi)
    · exact Sum.inr_ne_inl hi

theorem splitRG_isPlanar (M : RibbonGraph.{0}) (hM : M.IsPlanar) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) :
    (splitRG M d₁ s).IsPlanar := by
  let M' := splitRG M d₁ s; let hiso := splitRG_dual_deleteEdge_iso M d₁ hs0 hs
  have hdel_pl : (M'.dual.deleteEdge (splitInr M d₁ s false)).IsPlanar :=
    hiso.isPlanar_iff.mpr (M.isPlanar_dual_iff.mpr hM)
  obtain ⟨hdel_conn, _⟩ :=
    (M'.dual.deleteEdge (splitInr M d₁ s false)).isPlanar_iff_eulerChar_eq_two.mp hdel_pl
  obtain ⟨_, _, hv_ne, _, _⟩ := splitRG_degrees_and_ne M d₁ hs0 hs
  have hface_ne : M'.dual.faceOf (splitInr M d₁ s false) ≠
      M'.dual.faceOf (M'.dual.edgeRev (splitInr M d₁ s false)) := fun hfeq ↦ hv_ne <| by
    have heq := congrArg M'.dualFaceEquivVertex hfeq
    rw [M'.dualFaceEquivVertex_faceOf (splitInr M d₁ s false),
      M'.dualFaceEquivVertex_faceOf (M'.dual.edgeRev (splitInr M d₁ s false))] at heq
    change M'.vertexOf (M'.edgeRev _) = M'.vertexOf (M'.edgeRev (M'.edgeRev _)) at heq
    rwa [M'.edgeRev_apply_apply, splitRG_edgeRev_inr] at heq
  have hM'_conn : M'.IsConnected := by
    obtain ⟨hM_conn, _⟩ := M.isPlanar_iff_eulerChar_eq_two.mp hM
    obtain ⟨⟨d₀⟩, _⟩ := M.isConnected_iff.mp hM_conn
    rw [M'.isConnected_iff_componentCount_eq_one, M'.componentCount_def,
      ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨M'.componentOf (splitInl M d₁ s d₀)⟩⟩
    have hcomp_t : M'.componentOf (splitInr M d₁ s true) =
        M'.componentOf (splitInl M d₁ s d₁) := by
      have h1 := M'.componentOf_rot (splitInr M d₁ s true)
      rwa [splitRG_rot_inr_true, eq_comm] at h1
    have hcomp_f : M'.componentOf (splitInr M d₁ s false) =
        M'.componentOf (splitInl M d₁ s d₁) :=
      ((splitRG_edgeRev_inr M d₁ s true ▸ M'.componentOf_edgeRev (splitInr M d₁ s true)).trans
        hcomp_t)
    have hcomp_inl (d : M.D) : M'.componentOf (splitInl M d₁ s d) =
        M'.componentOf (splitInl M d₁ s d₁) := by
      let y : (M'.dual.deleteEdge (splitInr M d₁ s false)).D :=
        ⟨Sum.inl d, Sum.inl_ne_inr, Sum.inl_ne_inr⟩
      let y₁ : (M'.dual.deleteEdge (splitInr M d₁ s false)).D :=
        ⟨Sum.inl d₁, Sum.inl_ne_inr, Sum.inl_ne_inr⟩
      obtain ⟨g, hg⟩ := ((M'.dual.deleteEdge (splitInr M d₁ s false)).isConnected_iff.mp
        hdel_conn).2.exists_smul_eq y₁ y
      have hinv : ∀ τ ∈ (M'.dual.deleteEdge (splitInr M d₁ s false)).monodromyGroup,
          ∀ z : (M'.dual.deleteEdge (splitInr M d₁ s false)).D,
          M'.componentOf (τ z).1 = M'.componentOf z.1 := by
        intro τ hτ; rw [(M'.dual.deleteEdge (splitInr M d₁ s false)).monodromyGroup_def] at hτ
        induction hτ using Subgroup.closure_induction with
        | mem ρ hρ =>
          intro z; rcases hρ with rfl | rfl
          · obtain ⟨k, hk⟩ := skipPerm_sameCycle M'.facePerm
              (splitInr M d₁ s false) (splitInr M d₁ s true) z
            exact M'.componentOf_eq_componentOf_iff.mpr
              ⟨⟨M'.facePerm ^ k, zpow_mem M'.facePerm_mem_monodromyGroup k⟩, hk⟩
          · exact M'.componentOf_edgeRev z.1
        | one => intro _; rfl
        | mul _ _ _ _ ih₁ ih₂ => intro z; exact (ih₁ _).trans (ih₂ z)
        | inv ρ _ ih =>
          intro z; have h := (ih (ρ⁻¹ z)).symm; rwa [Perm.inv_def, ρ.apply_symm_apply] at h
      have hg' : (g : Perm _) y₁ = y := hg
      rw [← show y.1 = splitInl M d₁ s d from rfl, ← hg']; exact hinv g.1 g.2 y₁
    have hall (x : M'.D) : M'.componentOf x = M'.componentOf (splitInl M d₁ s d₁) := by
      rcases x with d | b <;> [exact hcomp_inl d; (cases b <;> [exact hcomp_f; exact hcomp_t])]
    obtain ⟨x₁, rfl⟩ := M'.componentOf_surjective c₁
    obtain ⟨x₂, rfl⟩ := M'.componentOf_surjective c₂
    exact (hall x₁).trans (hall x₂).symm
  have hE2 : 2 ≤ M'.dual.edgeCount := by
    rw [M'.edgeCount_dual]; have := M'.two_mul_edgeCount
    have : Fintype.card M'.D = Fintype.card M.D + 2 := Fintype.card_sum
    obtain ⟨hMc, _⟩ := M.isPlanar_iff_eulerChar_eq_two.mp hM
    obtain ⟨⟨d₀⟩, _⟩ := M.isConnected_iff.mp hMc
    have := M.two_mul_edgeCount; have := Fintype.card_pos_iff.mpr ⟨d₀⟩; omega
  exact M'.isPlanar_dual_iff.mp
    (((M'.isConnected_dual_iff.mpr hM'_conn).isPlanar_deleteEdge_iff_of_faceOf_ne
      hE2 hface_ne).mp hdel_pl)

/-! ### 2. Vertex and Boundary Characterizations of `splitRG` -/

/-- Canonical vertex decomposition of `splitRG M d₁ s`: every vertex other than `M.vertexOf d₁`
survives identically on the left, while `M.vertexOf d₁` splits into `inr true` (degree `s + 1`)
and `inr false` (degree `M.vertexDegree (M.vertexOf d₁) - s + 1`). -/
noncomputable def splitVertEquiv (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) :
    (splitRG M d₁ s).Vertex ≃ {v : M.Vertex // v ≠ M.vertexOf d₁} ⊕ Bool :=
  let f : ({v : M.Vertex // v ≠ M.vertexOf d₁} ⊕ Bool) → (splitRG M d₁ s).Vertex
    | Sum.inl v => (splitRG M d₁ s).vertexOf (splitInl M d₁ s (M.vertexOf_surjective v.1).choose)
    | Sum.inr b => (splitRG M d₁ s).vertexOf (splitInr M d₁ s b)
  (Equiv.ofBijective f ⟨by
    obtain ⟨_, _, hne, horb₁, horb₂⟩ := splitRG_degrees_and_ne M d₁ hs0 hs
    rintro (⟨v₁, hv₁⟩ | b₁) (⟨v₂, hv₂⟩ | b₂) h
    · have hz₁ := (M.vertexOf_surjective v₁).choose_spec
      have hz₂ := (M.vertexOf_surjective v₂).choose_spec
      obtain ⟨hiff, _⟩ := splitRG_other_cycle M d₁ s (hz₁.symm ▸ hv₁)
      have hsc := (hiff _).mp ((splitRG M d₁ s).vertexOf_eq_vertexOf_iff.mp h.symm)
      rcases hsc with ⟨w, hw_eq, hw⟩
      have hweq := Sum.inl.inj hw_eq
      have hveq : v₁ = v₂ :=
        hz₁.symm.trans ((M.vertexOf_eq_vertexOf_iff.mpr (hweq ▸ hw).symm).trans hz₂)
      subst hveq; rfl
    · cases b₂
      · rcases (horb₂ _).mp h with hc | ⟨i, _, hc⟩
        · exact absurd hc Sum.inl_ne_inr
        · have hz₁ := (M.vertexOf_surjective v₁).choose_spec
          exact absurd (hz₁.symm.trans ((congrArg M.vertexOf (Sum.inl.inj hc)).trans
            (M.vertexOf_eq_vertexOf_iff.mpr
              (SameCycle.symm ⟨((s + i : ℕ) : ℤ), by rw [zpow_natCast]⟩)))) hv₁
      · rcases (horb₁ _).mp h with hc | ⟨i, _, hc⟩
        · exact absurd hc Sum.inl_ne_inr
        · have hz₁ := (M.vertexOf_surjective v₁).choose_spec
          exact absurd (hz₁.symm.trans ((congrArg M.vertexOf (Sum.inl.inj hc)).trans
            (M.vertexOf_eq_vertexOf_iff.mpr
              (SameCycle.symm ⟨(i : ℤ), by rw [zpow_natCast]⟩)))) hv₁
    · cases b₁
      · rcases (horb₂ _).mp h.symm with hc | ⟨i, _, hc⟩
        · exact absurd hc Sum.inl_ne_inr
        · have hz₂ := (M.vertexOf_surjective v₂).choose_spec
          exact absurd (hz₂.symm.trans ((congrArg M.vertexOf (Sum.inl.inj hc)).trans
            (M.vertexOf_eq_vertexOf_iff.mpr
              (SameCycle.symm ⟨((s + i : ℕ) : ℤ), by rw [zpow_natCast]⟩)))) hv₂
      · rcases (horb₁ _).mp h.symm with hc | ⟨i, _, hc⟩
        · exact absurd hc Sum.inl_ne_inr
        · have hz₂ := (M.vertexOf_surjective v₂).choose_spec
          exact absurd (hz₂.symm.trans ((congrArg M.vertexOf (Sum.inl.inj hc)).trans
            (M.vertexOf_eq_vertexOf_iff.mpr
              (SameCycle.symm ⟨(i : ℤ), by rw [zpow_natCast]⟩)))) hv₂
    · cases b₁ <;> cases b₂
      · rfl
      · exact absurd h.symm hne
      · exact absurd h hne
      · rfl, fun u ↦ by
    obtain ⟨_, _, _, horb₁, horb₂⟩ := splitRG_degrees_and_ne M d₁ hs0 hs
    obtain ⟨y, rfl⟩ := (splitRG M d₁ s).vertexOf_surjective u
    rcases y with d | b
    · by_cases hv : M.vertexOf d = M.vertexOf d₁
      · obtain ⟨i, hi⟩ := (M.vertexCycleEquiv d₁).surjective ⟨d, hv⟩
        have hd_eq : d = (M.rot ^ i.1) d₁ :=
          (congrArg Subtype.val hi).symm.trans (M.vertexCycleEquiv_apply_val d₁ i)
        by_cases his : i.1 < s
        · exact ⟨Sum.inr true, ((horb₁ _).mpr (Or.inr ⟨i.1, his, by rw [hd_eq]⟩)).symm⟩
        · refine ⟨Sum.inr false, ((horb₂ _).mpr (Or.inr ⟨i.1 - s, by have := i.2; omega, ?_⟩)).symm⟩
          rw [hd_eq, show s + (i.1 - s) = i.1 by omega]
      · refine ⟨Sum.inl ⟨M.vertexOf d, hv⟩, ?_⟩
        obtain ⟨hiff, _⟩ := splitRG_other_cycle M d₁ s hv
        exact (splitRG M d₁ s).vertexOf_eq_vertexOf_iff.mpr
          ((hiff _).mpr ⟨(M.vertexOf_surjective (M.vertexOf d)).choose, rfl,
            M.vertexOf_eq_vertexOf_iff.mp (M.vertexOf_surjective (M.vertexOf d)).choose_spec⟩)
    · exact ⟨Sum.inr b, rfl⟩⟩).symm

theorem splitVertEquiv_symm_inr (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) (b : Bool) :
    (splitVertEquiv M d₁ hs0 hs).symm (Sum.inr b) =
      (splitRG M d₁ s).vertexOf (splitInr M d₁ s b) := by
  dsimp only [splitVertEquiv]; rfl

theorem splitVertEquiv_symm_inl (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁))
    {v : M.Vertex} (hv : v ≠ M.vertexOf d₁) {z : M.D} (hz : M.vertexOf z = v) :
    (splitVertEquiv M d₁ hs0 hs).symm (Sum.inl ⟨v, hv⟩) =
      (splitRG M d₁ s).vertexOf (splitInl M d₁ s z) := by
  have hz' : M.vertexOf z ≠ M.vertexOf d₁ := hz.symm ▸ hv
  obtain ⟨hiff, _⟩ := splitRG_other_cycle M d₁ s hz'
  exact (splitRG M d₁ s).vertexOf_eq_vertexOf_iff.mpr
    ((hiff _).mpr ⟨(M.vertexOf_surjective v).choose, rfl,
      M.vertexOf_eq_vertexOf_iff.mp ((M.vertexOf_surjective v).choose_spec.trans hz.symm)⟩)

theorem splitVertEquiv_vertexOf_inl_of_ne (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) {z : M.D}
    (hz : M.vertexOf z ≠ M.vertexOf d₁) :
    splitVertEquiv M d₁ hs0 hs ((splitRG M d₁ s).vertexOf (splitInl M d₁ s z)) =
      Sum.inl ⟨M.vertexOf z, hz⟩ :=
  ((splitVertEquiv M d₁ hs0 hs).eq_symm_apply).mp
    (splitVertEquiv_symm_inl M d₁ hs0 hs hz rfl).symm

theorem splitVertEquiv_vertexOf_inr (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) (b : Bool) :
    splitVertEquiv M d₁ hs0 hs ((splitRG M d₁ s).vertexOf (splitInr M d₁ s b)) = Sum.inr b :=
  ((splitVertEquiv M d₁ hs0 hs).eq_symm_apply).mp (splitVertEquiv_symm_inr M d₁ hs0 hs b).symm

theorem splitVertEquiv_deg_inl (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁))
    (v : {v : M.Vertex // v ≠ M.vertexOf d₁}) :
    (splitRG M d₁ s).vertexDegree ((splitVertEquiv M d₁ hs0 hs).symm (Sum.inl v)) =
      M.vertexDegree v.1 := by
  obtain ⟨z, hz⟩ := M.vertexOf_surjective v.1
  rw [splitVertEquiv_symm_inl M d₁ hs0 hs v.2 hz]
  rw [(splitRG_other_cycle M d₁ s (hz.symm ▸ v.2)).2, hz]

theorem splitVertEquiv_deg_inr_true (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) :
    (splitRG M d₁ s).vertexDegree ((splitVertEquiv M d₁ hs0 hs).symm (Sum.inr true)) = s + 1 :=
  (splitRG_degrees_and_ne M d₁ hs0 hs).1

theorem splitVertEquiv_deg_inr_false (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) :
    (splitRG M d₁ s).vertexDegree ((splitVertEquiv M d₁ hs0 hs).symm (Sum.inr false)) =
      M.vertexDegree (M.vertexOf d₁) - s + 1 :=
  (splitRG_degrees_and_ne M d₁ hs0 hs).2.1

/-- Directed boundary adjacency along `outerFace` in a ribbon graph. -/
@[expose] def NextBoundaryRG (M : RibbonGraph.{0}) (outerFace : M.Face)
    (u v : M.Vertex) : Prop :=
  ∃ w : M.D, M.faceOf w = outerFace ∧ M.vertexOf (M.edgeRev w) = u ∧ M.vertexOf w = v

theorem NextBoundaryRG_def (M : RibbonGraph.{0}) (outerFace : M.Face) (u v : M.Vertex) :
    NextBoundaryRG M outerFace u v ↔
      ∃ w : M.D, M.faceOf w = outerFace ∧ M.vertexOf (M.edgeRev w) = u ∧ M.vertexOf w = v :=
  Iff.rfl

private theorem pow_rot_ne_of_bdry {M : RibbonGraph.{0}} {outerFace : M.Face}
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace)
    {k : ℕ} (hk0 : 0 < k) (hk : k < M.vertexDegree (M.vertexOf w₀)) :
    M.faceOf ((M.rot ^ k) w₀) ≠ outerFace := fun hf ↦
  pow_rot_ne_of_lt_deg M w₀ hk (j := 0) (M.vertexDegree_pos _) (by omega)
    (hsimple _ w₀ hf hw₀ (M.vertexOf_eq_vertexOf_iff.mpr (SameCycle.symm ⟨(k : ℤ), rfl⟩)))

section BoundarySplit

theorem splitRG_bdry_faceOf_inl_iff (M : RibbonGraph.{0}) (outerFace : M.Face)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf (M.rot w₀))) (x : M.D) :
    (splitRG M (M.rot w₀) s).faceOf (splitInl M (M.rot w₀) s x) =
      (splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true) ↔
      M.faceOf x = outerFace := by
  have h1 := (splitRG_faceOf_inr M (M.rot w₀) hs0 hs).1
  rw [Perm.inv_def, M.rot.symm_apply_apply] at h1
  rw [h1, splitRG_faceOf_inl_eq_iff M (M.rot w₀) hs0 hs, hw₀]

theorem splitRG_bdry_faceOf_inr_false_ne (M : RibbonGraph.{0}) (outerFace : M.Face)
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf (M.rot w₀))) :
    (splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s false) ≠
      (splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true) := by
  intro hf
  have h2 := (splitRG_faceOf_inr M (M.rot w₀) hs0 hs).2
  rw [h2, splitRG_bdry_faceOf_inl_iff M outerFace hw₀ hs0 hs] at hf
  have heq : (M.rot ^ (s - 1)) (M.rot w₀) = (M.rot ^ s) w₀ := by
    rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hs0]
  rw [heq] at hf
  exact pow_rot_ne_of_bdry hsimple hw₀ hs0 (by rwa [M.vertexOf_rot] at hs) hf

theorem splitRG_bdry_outerFace_edgeRev_ne (M : RibbonGraph.{0}) (outerFace : M.Face)
    (hrev : ∀ d : M.D, M.faceOf d = outerFace → M.faceOf (M.edgeRev d) ≠ outerFace)
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf (M.rot w₀)))
    (y : (splitRG M (M.rot w₀) s).D)
    (hy : (splitRG M (M.rot w₀) s).faceOf y =
      (splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true)) :
    (splitRG M (M.rot w₀) s).faceOf ((splitRG M (M.rot w₀) s).edgeRev y) ≠
      (splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true) := by
  rcases y with x | b
  · intro hf
    rw [splitRG_edgeRev_inl, splitRG_bdry_faceOf_inl_iff M outerFace hw₀ hs0 hs] at hf
    exact hrev x ((splitRG_bdry_faceOf_inl_iff M outerFace hw₀ hs0 hs x).mp hy) hf
  · cases b
    · exact absurd hy (splitRG_bdry_faceOf_inr_false_ne M outerFace hsimple hw₀ hs0 hs)
    · rw [splitRG_edgeRev_inr]
      exact splitRG_bdry_faceOf_inr_false_ne M outerFace hsimple hw₀ hs0 hs

theorem splitRG_bdry_outerFace_simple (M : RibbonGraph.{0}) (outerFace : M.Face)
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf (M.rot w₀)))
    (y₁ y₂ : (splitRG M (M.rot w₀) s).D)
    (h1 : (splitRG M (M.rot w₀) s).faceOf y₁ =
      (splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true))
    (h2 : (splitRG M (M.rot w₀) s).faceOf y₂ =
      (splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true))
    (hv : (splitRG M (M.rot w₀) s).vertexOf y₁ = (splitRG M (M.rot w₀) s).vertexOf y₂) :
    y₁ = y₂ := by
  have no_other (x : M.D)
      (hx : (splitRG M (M.rot w₀) s).faceOf (splitInl M (M.rot w₀) s x) =
        (splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true))
      (hxv : (splitRG M (M.rot w₀) s).vertexOf (splitInl M (M.rot w₀) s x) =
        (splitRG M (M.rot w₀) s).vertexOf (splitInr M (M.rot w₀) s true)) : False := by
    rw [splitRG_bdry_faceOf_inl_iff M outerFace hw₀ hs0 hs] at hx
    rcases (splitRG_degrees_and_ne M (M.rot w₀) hs0 hs).2.2.2.1 _ |>.mp hxv with h | ⟨i, hi, heq⟩
    · exact Sum.inl_ne_inr h
    · have hx' : x = (M.rot ^ (i + 1)) w₀ := by
        have := Sum.inl.inj heq
        rwa [← Perm.mul_apply, ← pow_succ] at this
      rw [hx'] at hx
      exact pow_rot_ne_of_bdry hsimple hw₀ (by omega)
        (by rw [← M.vertexOf_rot w₀]; omega) hx
  have w₀_eq_false : (splitRG M (M.rot w₀) s).vertexOf (splitInl M (M.rot w₀) s w₀) =
      (splitRG M (M.rot w₀) s).vertexOf (splitInr M (M.rot w₀) s false) := by
    refine (splitRG_degrees_and_ne M (M.rot w₀) hs0 hs).2.2.2.2 _ |>.mpr
      (Or.inr ⟨M.vertexDegree (M.vertexOf (M.rot w₀)) - s - 1, by omega, ?_⟩)
    rw [show s + (M.vertexDegree (M.vertexOf (M.rot w₀)) - s - 1) =
        M.vertexDegree (M.vertexOf (M.rot w₀)) - 1 by omega]
    apply congrArg Sum.inl; apply M.rot.injective
    rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), M.rot_pow_vertexDegree]
  rcases y₁ with x₁ | b₁ <;> rcases y₂ with x₂ | b₂
  · rw [splitRG_bdry_faceOf_inl_iff M outerFace hw₀ hs0 hs] at h1 h2
    have heq := hsimple x₁ x₂ h1 h2
    by_cases h1v : M.vertexOf x₁ = M.vertexOf (M.rot w₀)
    · have hx1 : x₁ = w₀ := hsimple x₁ w₀ h1 hw₀ (h1v.trans (M.vertexOf_rot w₀))
      by_cases h2v : M.vertexOf x₂ = M.vertexOf (M.rot w₀)
      · exact congrArg Sum.inl
          (hx1.trans (hsimple x₂ w₀ h2 hw₀ (h2v.trans (M.vertexOf_rot w₀))).symm)
      · exfalso
        have he2 := splitVertEquiv_vertexOf_inl_of_ne M (M.rot w₀) hs0 hs h2v
        have hw1 : (splitRG M (M.rot w₀) s).vertexOf (splitInl M (M.rot w₀) s x₁) =
            (splitRG M (M.rot w₀) s).vertexOf (splitInr M (M.rot w₀) s false) := by
          rw [hx1]; exact w₀_eq_false
        have hveq := congrArg (splitVertEquiv M (M.rot w₀) hs0 hs) (hv.symm.trans hw1)
        rw [he2, splitVertEquiv_vertexOf_inr] at hveq
        exact Sum.inl_ne_inr hveq
    · have he1 := splitVertEquiv_vertexOf_inl_of_ne M (M.rot w₀) hs0 hs h1v
      by_cases h2v : M.vertexOf x₂ = M.vertexOf (M.rot w₀)
      · exfalso
        have hx2 : x₂ = w₀ := hsimple x₂ w₀ h2 hw₀ (h2v.trans (M.vertexOf_rot w₀))
        have hw2 : (splitRG M (M.rot w₀) s).vertexOf (splitInl M (M.rot w₀) s x₂) =
            (splitRG M (M.rot w₀) s).vertexOf (splitInr M (M.rot w₀) s false) := by
          rw [hx2]; exact w₀_eq_false
        have hveq := congrArg (splitVertEquiv M (M.rot w₀) hs0 hs) (hv.trans hw2)
        rw [he1, splitVertEquiv_vertexOf_inr] at hveq
        exact Sum.inl_ne_inr hveq
      · have he2 := splitVertEquiv_vertexOf_inl_of_ne M (M.rot w₀) hs0 hs h2v
        have hveq := congrArg (splitVertEquiv M (M.rot w₀) hs0 hs) hv
        rw [he1, he2] at hveq
        exact congrArg Sum.inl (heq (congrArg Subtype.val (Sum.inl.inj hveq)))
  · cases b₂
    · exact absurd h2 (splitRG_bdry_faceOf_inr_false_ne M outerFace hsimple hw₀ hs0 hs)
    · exact (no_other x₁ h1 hv).elim
  · cases b₁
    · exact absurd h1 (splitRG_bdry_faceOf_inr_false_ne M outerFace hsimple hw₀ hs0 hs)
    · exact (no_other x₂ h2 hv.symm).elim
  · cases b₁ <;> cases b₂
    · exact absurd h1 (splitRG_bdry_faceOf_inr_false_ne M outerFace hsimple hw₀ hs0 hs)
    · exact absurd h1 (splitRG_bdry_faceOf_inr_false_ne M outerFace hsimple hw₀ hs0 hs)
    · exact absurd h2 (splitRG_bdry_faceOf_inr_false_ne M outerFace hsimple hw₀ hs0 hs)
    · rfl

theorem splitRG_bdry_isBoundaryVertex_inr (M : RibbonGraph.{0}) (outerFace : M.Face)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf (M.rot w₀))) (b : Bool) :
    IsBoundaryVertex (splitRG M (M.rot w₀) s)
      ((splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true))
      ((splitVertEquiv M (M.rot w₀) hs0 hs).symm (Sum.inr b)) := by
  cases b
  · refine ⟨splitInl M (M.rot w₀) s w₀,
      (splitRG_bdry_faceOf_inl_iff M outerFace hw₀ hs0 hs w₀).mpr hw₀, ?_⟩
    apply (splitVertEquiv M (M.rot w₀) hs0 hs).injective
    rw [(splitVertEquiv M (M.rot w₀) hs0 hs).apply_symm_apply]
    have hfalse := (splitRG_degrees_and_ne M (M.rot w₀) hs0 hs).2.2.2.2
    have hm : (splitRG M (M.rot w₀) s).vertexOf (splitInl M (M.rot w₀) s w₀) =
        (splitRG M (M.rot w₀) s).vertexOf (splitInr M (M.rot w₀) s false) := by
      refine (hfalse _).mpr (Or.inr ⟨M.vertexDegree (M.vertexOf (M.rot w₀)) - s - 1,
        by omega, ?_⟩)
      rw [show s + (M.vertexDegree (M.rot w₀ |> M.vertexOf) - s - 1) =
          M.vertexDegree (M.vertexOf (M.rot w₀)) - 1 by omega]
      apply congrArg Sum.inl; apply M.rot.injective
      rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), M.rot_pow_vertexDegree]
    rw [hm, splitVertEquiv_vertexOf_inr]
  · exact ⟨splitInr M (M.rot w₀) s true, rfl, rfl⟩

theorem splitRG_bdry_isBoundaryVertex_inl_iff (M : RibbonGraph.{0}) (outerFace : M.Face)
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf (M.rot w₀)))
    (v : {v : M.Vertex // v ≠ M.vertexOf (M.rot w₀)}) :
    IsBoundaryVertex (splitRG M (M.rot w₀) s)
      ((splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true))
      ((splitVertEquiv M (M.rot w₀) hs0 hs).symm (Sum.inl v)) ↔
      IsBoundaryVertex M outerFace v.1 := by
  constructor
  · rintro ⟨y, hyf, hyv⟩
    rcases y with x | b
    · have hfx := (splitRG_bdry_faceOf_inl_iff M outerFace hw₀ hs0 hs x).mp hyf
      have hxv : M.vertexOf x = v.1 := by
        by_cases hx : M.vertexOf x = M.vertexOf (M.rot w₀)
        · have hx' : x = w₀ := hsimple x w₀ hfx hw₀ (hx.trans (M.vertexOf_rot w₀))
          exfalso
          have heq : (splitRG M (M.rot w₀) s).vertexOf (splitInl M (M.rot w₀) s x) =
              (splitRG M (M.rot w₀) s).vertexOf (splitInr M (M.rot w₀) s false) := by
            have hfalse := (splitRG_degrees_and_ne M (M.rot w₀) hs0 hs).2.2.2.2
            refine (hfalse _).mpr (Or.inr ⟨M.vertexDegree (M.vertexOf (M.rot w₀)) - s - 1,
              by omega, ?_⟩)
            rw [show s + (M.vertexDegree (M.vertexOf (M.rot w₀)) - s - 1) =
                M.vertexDegree (M.vertexOf (M.rot w₀)) - 1 by omega, hx']
            apply congrArg Sum.inl; apply M.rot.injective
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega),
              M.rot_pow_vertexDegree]
          have h3 := congrArg (splitVertEquiv M (M.rot w₀) hs0 hs) (hyv.symm.trans heq)
          rw [(splitVertEquiv M (M.rot w₀) hs0 hs).apply_symm_apply,
            splitVertEquiv_vertexOf_inr] at h3
          exact Sum.inl_ne_inr h3
        · have h3 := congrArg (splitVertEquiv M (M.rot w₀) hs0 hs) hyv
          rw [(splitVertEquiv M (M.rot w₀) hs0 hs).apply_symm_apply,
            splitVertEquiv_vertexOf_inl_of_ne M (M.rot w₀) hs0 hs hx] at h3
          exact congrArg Subtype.val (Sum.inl.inj h3)
      exact ⟨x, hfx, hxv⟩
    · have h3 := congrArg (splitVertEquiv M (M.rot w₀) hs0 hs) hyv
      rw [(splitVertEquiv M (M.rot w₀) hs0 hs).apply_symm_apply,
        splitVertEquiv_vertexOf_inr] at h3
      exact absurd h3 Sum.inr_ne_inl
  · rintro ⟨w, hwf, hwv⟩
    exact ⟨splitInl M (M.rot w₀) s w,
      (splitRG_bdry_faceOf_inl_iff M outerFace hw₀ hs0 hs w).mpr hwf,
      (splitVertEquiv_symm_inl M (M.rot w₀) hs0 hs v.2 hwv).symm⟩

theorem splitRG_bdry_nextBoundary_false_true (M : RibbonGraph.{0}) (w₀ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf (M.rot w₀))) :
    NextBoundaryRG (splitRG M (M.rot w₀) s)
      ((splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true))
      ((splitVertEquiv M (M.rot w₀) hs0 hs).symm (Sum.inr false))
      ((splitVertEquiv M (M.rot w₀) hs0 hs).symm (Sum.inr true)) :=
  ⟨splitInr M (M.rot w₀) s true, rfl, rfl, rfl⟩

theorem splitRG_bdry_nextBoundary_left (M : RibbonGraph.{0}) (outerFace : M.Face)
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf (M.rot w₀)))
    {u : M.Vertex} (hu : u ≠ M.vertexOf (M.rot w₀))
    (hnb : NextBoundaryRG M outerFace u (M.vertexOf (M.rot w₀))) :
    NextBoundaryRG (splitRG M (M.rot w₀) s)
      ((splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true))
      ((splitVertEquiv M (M.rot w₀) hs0 hs).symm (Sum.inl ⟨u, hu⟩))
      ((splitVertEquiv M (M.rot w₀) hs0 hs).symm (Sum.inr false)) := by
  rcases hnb with ⟨w, hwf, hwu, hwv⟩
  have hweq : w = w₀ := hsimple w w₀ hwf hw₀ (hwv.trans (M.vertexOf_rot w₀))
  refine ⟨splitInl M (M.rot w₀) s w,
    (splitRG_bdry_faceOf_inl_iff M outerFace hw₀ hs0 hs w).mpr hwf, ?_, ?_⟩
  · rw [splitRG_edgeRev_inl]
    exact (splitVertEquiv_symm_inl M (M.rot w₀) hs0 hs hu hwu).symm
  · have hbv := (splitRG_degrees_and_ne M (M.rot w₀) hs0 hs).2.2.2.2
    rw [hweq]
    refine (hbv _).mpr (Or.inr ⟨M.vertexDegree (M.vertexOf (M.rot w₀)) - s - 1,
      by omega, ?_⟩)
    rw [show s + (M.vertexDegree (M.vertexOf (M.rot w₀)) - s - 1) =
        M.vertexDegree (M.vertexOf (M.rot w₀)) - 1 by omega]
    apply congrArg Sum.inl; apply M.rot.injective
    rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), M.rot_pow_vertexDegree]

theorem splitRG_bdry_nextBoundary_right (M : RibbonGraph.{0}) (outerFace : M.Face)
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf (M.rot w₀)))
    {z : M.Vertex} (hz : z ≠ M.vertexOf (M.rot w₀))
    (hnb : NextBoundaryRG M outerFace (M.vertexOf (M.rot w₀)) z) :
    NextBoundaryRG (splitRG M (M.rot w₀) s)
      ((splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true))
      ((splitVertEquiv M (M.rot w₀) hs0 hs).symm (Sum.inr true))
      ((splitVertEquiv M (M.rot w₀) hs0 hs).symm (Sum.inl ⟨z, hz⟩)) := by
  rcases hnb with ⟨w, hwf, hwu, hwv⟩
  have hfp : M.facePerm w = w₀ := hsimple (M.facePerm w) w₀
    ((M.faceOf_facePerm w).trans hwf) hw₀ (by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
      have hr := M.vertexOf_rot (M.rot⁻¹ (M.edgeRev w))
      rw [Perm.inv_def, M.rot.apply_symm_apply] at hr
      exact hr.symm.trans (hwu.trans (M.vertexOf_rot w₀)))
  have hrew : M.edgeRev w = M.rot w₀ := by
    have h1 : M.facePerm⁻¹ w₀ = w := by
      have h2 := congrArg M.facePerm.symm hfp
      rw [M.facePerm.symm_apply_apply] at h2
      exact h2.symm
    rw [M.facePerm_def, inv_inv, Perm.mul_apply] at h1
    rw [← h1, M.edgeRev_apply_apply]
  refine ⟨splitInl M (M.rot w₀) s w,
    (splitRG_bdry_faceOf_inl_iff M outerFace hw₀ hs0 hs w).mpr hwf, ?_, ?_⟩
  · rw [splitRG_edgeRev_inl, hrew]
    exact ((splitRG_degrees_and_ne M (M.rot w₀) hs0 hs).2.2.2.1 _).mpr
      (Or.inr ⟨0, hs0, by simp⟩)
  · exact (splitVertEquiv_symm_inl M (M.rot w₀) hs0 hs hz hwv).symm

theorem splitRG_bdry_nextBoundary_other (M : RibbonGraph.{0}) (outerFace : M.Face)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf (M.rot w₀)))
    {u z : M.Vertex} (hu : u ≠ M.vertexOf (M.rot w₀)) (hz : z ≠ M.vertexOf (M.rot w₀))
    (hnb : NextBoundaryRG M outerFace u z) :
    NextBoundaryRG (splitRG M (M.rot w₀) s)
      ((splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true))
      ((splitVertEquiv M (M.rot w₀) hs0 hs).symm (Sum.inl ⟨u, hu⟩))
      ((splitVertEquiv M (M.rot w₀) hs0 hs).symm (Sum.inl ⟨z, hz⟩)) := by
  rcases hnb with ⟨w, hwf, hwu, hwv⟩
  exact ⟨splitInl M (M.rot w₀) s w,
    (splitRG_bdry_faceOf_inl_iff M outerFace hw₀ hs0 hs w).mpr hwf,
    by rw [splitRG_edgeRev_inl]; exact (splitVertEquiv_symm_inl M _ hs0 hs hu hwu).symm,
    (splitVertEquiv_symm_inl M _ hs0 hs hz hwv).symm⟩

end BoundarySplit

section InteriorSplit

theorem splitRG_int_faceOf_inl_iff (M : RibbonGraph.{0}) (outerFace : M.Face) (d₁ : M.D)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) (x : M.D) :
    (splitRG M d₁ s).faceOf (splitInl M d₁ s x) =
      (splitRG M d₁ s).faceOf (splitInl M d₁ s w₀) ↔ M.faceOf x = outerFace := by
  rw [splitRG_faceOf_inl_eq_iff M d₁ hs0 hs, hw₀]

theorem splitRG_int_faceOf_inr_ne (M : RibbonGraph.{0}) (outerFace : M.Face) (d₁ : M.D)
    (hnb : ¬ IsBoundaryVertex M outerFace (M.vertexOf d₁))
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) (b : Bool) :
    (splitRG M d₁ s).faceOf (splitInr M d₁ s b) ≠
      (splitRG M d₁ s).faceOf (splitInl M d₁ s w₀) := by
  intro hf
  cases b
  · rw [(splitRG_faceOf_inr M d₁ hs0 hs).2,
      splitRG_int_faceOf_inl_iff M outerFace d₁ hw₀ hs0 hs] at hf
    exact hnb ⟨_, hf, M.vertexOf_eq_vertexOf_iff.mpr
      (SameCycle.symm ⟨((s - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩)⟩
  · rw [(splitRG_faceOf_inr M d₁ hs0 hs).1,
      splitRG_int_faceOf_inl_iff M outerFace d₁ hw₀ hs0 hs] at hf
    exact hnb ⟨_, hf, (M.vertexOf_rot (M.rot⁻¹ d₁)).symm.trans
      (by rw [Perm.inv_def, M.rot.apply_symm_apply])⟩

theorem splitRG_int_outerFace_edgeRev_ne (M : RibbonGraph.{0}) (outerFace : M.Face)
    (hrev : ∀ d : M.D, M.faceOf d = outerFace → M.faceOf (M.edgeRev d) ≠ outerFace)
    (d₁ : M.D) (hnb : ¬ IsBoundaryVertex M outerFace (M.vertexOf d₁))
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) (y : (splitRG M d₁ s).D)
    (hy : (splitRG M d₁ s).faceOf y = (splitRG M d₁ s).faceOf (splitInl M d₁ s w₀)) :
    (splitRG M d₁ s).faceOf ((splitRG M d₁ s).edgeRev y) ≠
      (splitRG M d₁ s).faceOf (splitInl M d₁ s w₀) := by
  rcases y with x | b
  · intro hf
    rw [splitRG_edgeRev_inl, splitRG_int_faceOf_inl_iff M outerFace d₁ hw₀ hs0 hs] at hf
    exact hrev x ((splitRG_int_faceOf_inl_iff M outerFace d₁ hw₀ hs0 hs x).mp hy) hf
  · exact absurd hy (splitRG_int_faceOf_inr_ne M outerFace d₁ hnb hw₀ hs0 hs b)

theorem splitRG_int_outerFace_simple (M : RibbonGraph.{0}) (outerFace : M.Face)
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂)
    (d₁ : M.D) (hnb : ¬ IsBoundaryVertex M outerFace (M.vertexOf d₁))
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) (y₁ y₂ : (splitRG M d₁ s).D)
    (h1 : (splitRG M d₁ s).faceOf y₁ = (splitRG M d₁ s).faceOf (splitInl M d₁ s w₀))
    (h2 : (splitRG M d₁ s).faceOf y₂ = (splitRG M d₁ s).faceOf (splitInl M d₁ s w₀))
    (hv : (splitRG M d₁ s).vertexOf y₁ = (splitRG M d₁ s).vertexOf y₂) : y₁ = y₂ := by
  rcases y₁ with x₁ | b₁ <;> rcases y₂ with x₂ | b₂
  · rw [splitRG_int_faceOf_inl_iff M outerFace d₁ hw₀ hs0 hs] at h1 h2
    have h1v : M.vertexOf x₁ ≠ M.vertexOf d₁ := fun heq ↦ hnb ⟨x₁, h1, heq⟩
    have h2v : M.vertexOf x₂ ≠ M.vertexOf d₁ := fun heq ↦ hnb ⟨x₂, h2, heq⟩
    have hveq := congrArg (splitVertEquiv M d₁ hs0 hs) hv
    rw [splitVertEquiv_vertexOf_inl_of_ne M d₁ hs0 hs h1v,
      splitVertEquiv_vertexOf_inl_of_ne M d₁ hs0 hs h2v] at hveq
    exact congrArg Sum.inl (hsimple x₁ x₂ h1 h2 (congrArg Subtype.val (Sum.inl.inj hveq)))
  · exact absurd h2 (splitRG_int_faceOf_inr_ne M outerFace d₁ hnb hw₀ hs0 hs b₂)
  · exact absurd h1 (splitRG_int_faceOf_inr_ne M outerFace d₁ hnb hw₀ hs0 hs b₁)
  · exact absurd h1 (splitRG_int_faceOf_inr_ne M outerFace d₁ hnb hw₀ hs0 hs b₁)

theorem splitRG_int_not_isBoundaryVertex_inr (M : RibbonGraph.{0}) (outerFace : M.Face)
    (d₁ : M.D) (hnb : ¬ IsBoundaryVertex M outerFace (M.vertexOf d₁))
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) (b : Bool) :
    ¬ IsBoundaryVertex (splitRG M d₁ s)
      ((splitRG M d₁ s).faceOf (splitInl M d₁ s w₀))
      ((splitVertEquiv M d₁ hs0 hs).symm (Sum.inr b)) := by
  rintro ⟨y, hyf, hyv⟩
  rcases y with x | b'
  · rw [splitRG_int_faceOf_inl_iff M outerFace d₁ hw₀ hs0 hs] at hyf
    have hxv : M.vertexOf x ≠ M.vertexOf d₁ := fun h ↦ hnb ⟨x, hyf, h⟩
    have h3 := congrArg (splitVertEquiv M d₁ hs0 hs) hyv
    rw [(splitVertEquiv M d₁ hs0 hs).apply_symm_apply,
      splitVertEquiv_vertexOf_inl_of_ne M d₁ hs0 hs hxv] at h3
    exact Sum.inl_ne_inr h3
  · exact splitRG_int_faceOf_inr_ne M outerFace d₁ hnb hw₀ hs0 hs b' hyf

theorem splitRG_int_isBoundaryVertex_inl_iff (M : RibbonGraph.{0}) (outerFace : M.Face)
    (d₁ : M.D) (hnb : ¬ IsBoundaryVertex M outerFace (M.vertexOf d₁))
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁))
    (v : {v : M.Vertex // v ≠ M.vertexOf d₁}) :
    IsBoundaryVertex (splitRG M d₁ s)
      ((splitRG M d₁ s).faceOf (splitInl M d₁ s w₀))
      ((splitVertEquiv M d₁ hs0 hs).symm (Sum.inl v)) ↔
      IsBoundaryVertex M outerFace v.1 := by
  constructor
  · rintro ⟨y, hyf, hyv⟩
    rcases y with x | b
    · rw [splitRG_int_faceOf_inl_iff M outerFace d₁ hw₀ hs0 hs] at hyf
      have hxv : M.vertexOf x ≠ M.vertexOf d₁ := fun h ↦ hnb ⟨x, hyf, h⟩
      have h3 := congrArg (splitVertEquiv M d₁ hs0 hs) hyv
      rw [(splitVertEquiv M d₁ hs0 hs).apply_symm_apply,
        splitVertEquiv_vertexOf_inl_of_ne M d₁ hs0 hs hxv] at h3
      exact ⟨x, hyf, congrArg Subtype.val (Sum.inl.inj h3)⟩
    · exact absurd hyf (splitRG_int_faceOf_inr_ne M outerFace d₁ hnb hw₀ hs0 hs b)
  · rintro ⟨w, hwf, hwv⟩
    exact ⟨splitInl M d₁ s w,
      (splitRG_int_faceOf_inl_iff M outerFace d₁ hw₀ hs0 hs w).mpr hwf,
      (splitVertEquiv_symm_inl M d₁ hs0 hs v.2 hwv).symm⟩

theorem splitRG_int_nextBoundary (M : RibbonGraph.{0}) (outerFace : M.Face) (d₁ : M.D)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) {u z : M.Vertex}
    (hu : u ≠ M.vertexOf d₁) (hz : z ≠ M.vertexOf d₁)
    (hnb_uv : NextBoundaryRG M outerFace u z) :
    NextBoundaryRG (splitRG M d₁ s)
      ((splitRG M d₁ s).faceOf (splitInl M d₁ s w₀))
      ((splitVertEquiv M d₁ hs0 hs).symm (Sum.inl ⟨u, hu⟩))
      ((splitVertEquiv M d₁ hs0 hs).symm (Sum.inl ⟨z, hz⟩)) := by
  rcases hnb_uv with ⟨w, hwf, hwu, hwv⟩
  exact ⟨splitInl M d₁ s w,
    (splitRG_int_faceOf_inl_iff M outerFace d₁ hw₀ hs0 hs w).mpr hwf,
    by rw [splitRG_edgeRev_inl]; exact (splitVertEquiv_symm_inl M d₁ hs0 hs hu hwu).symm,
    (splitVertEquiv_symm_inl M d₁ hs0 hs hz hwv).symm⟩

end InteriorSplit

end Papers.arxiv_2409_01651

