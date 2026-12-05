module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidetada Wachi, "Decision problem on
   interactions", arXiv:2410.11292, https://arxiv.org/abs/2410.11292v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11292.Interaction
public import Mathlib.Data.Rat.Cast.Defs
public import TauCeti.LinearAlgebra.Matrix.Echelon.KernelBasis

import Mathlib.Data.Rat.Cast.Order

/-!
# Integer-Valued Basis of Conserved Quantities (`rem:basis`)

Uses verified rational Gauss-Jordan elimination (`TauCeti.rowReduce`, `TauCeti.kernelBasis`) to
construct an explicit integer-valued basis of `Map^φ(S, ℝ)` (`rem:basis`, `main.tex:267-275`).

## Main declarations

- `Papers.arxiv_2410_11292.validArcRowsRat`, `Papers.arxiv_2410_11292.validArcMatrixRat`:
  rational linear system defining `Map^φ(Fin n, ℝ)` for `ofArcList n L`.
- `Papers.arxiv_2410_11292.ratCast_kernelBasis_mem_mapPhi`,
  `Papers.arxiv_2410_11292.mapPhi_eq_sum_kernelBasis`: soundness and completeness of
  `TauCeti.kernelBasis`.
- `Papers.arxiv_2410_11292.Interaction.exists_int_basis_mapPhi`: integer-valued basis of
  `I.mapPhi` (`rem:basis`).
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

open Finset

private noncomputable def conservedMatrixRat (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    Matrix (Fin L.length) (Fin n) ℚ :=
  Matrix.of fun k j ↦
    let e := L.get k
    let c1 : ℚ := if e.1.1 = j.1 then 1 else 0
    let c2 : ℚ := if e.1.2 = j.1 then 1 else 0
    let c3 : ℚ := if e.2.1 = j.1 then 1 else 0
    let c4 : ℚ := if e.2.2 = j.1 then 1 else 0
    c1 + c2 - c3 - c4

private lemma mem_mapPhi_ofArcList_iff {n : ℕ} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (ξ : Fin n → ℝ) :
    ξ ∈ (ofArcList n L).mapPhi ↔
      ∀ k : Fin L.length,
        let e := L.get k
        (e.1.1 < n ∧ e.1.2 < n ∧ e.2.1 < n ∧ e.2.2 < n) →
          ∑ j : Fin n, ((conservedMatrixRat n L k j : ℝ) * ξ j) = 0 := by
  have hcast_ite (P : Prop) [Decidable P] :
      ((if P then (1 : ℚ) else 0 : ℚ) : ℝ) = if P then 1 else 0 := by
    split_ifs <;> simp
  have hsum : ∀ (a b c d : Fin n) (f : Fin n → ℝ),
      ∑ j : Fin n, (((if a.1 = j.1 then (1 : ℚ) else 0) +
          (if b.1 = j.1 then (1 : ℚ) else 0) -
          (if c.1 = j.1 then (1 : ℚ) else 0) -
          (if d.1 = j.1 then (1 : ℚ) else 0) : ℚ) : ℝ) * f j =
        f a + f b - f c - f d := by
    intro a b c d f
    simp only [Rat.cast_sub, Rat.cast_add, hcast_ite, sub_mul, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs (u : Fin n) : ∑ j : Fin n, (if u.1 = j.1 then f j else 0) = f u := by
      rw [Finset.sum_eq_single u (fun j _ hj ↦ ite_eq_right (fun h ↦ hj (Fin.ext h.symm)))
        (fun h ↦ absurd (Finset.mem_univ u) h), ite_eq_left rfl]
    rw [hs a, hs b, hs c, hs d]
  simp only [Interaction.mem_mapPhi_iff, Interaction.isConserved_iff, ofArcList_adj]
  constructor
  · intro h k ⟨h1, h2, h3, h4⟩
    let a : Fin n := ⟨(L.get k).1.1, h1⟩
    let b : Fin n := ⟨(L.get k).1.2, h2⟩
    let c : Fin n := ⟨(L.get k).2.1, h3⟩
    let d : Fin n := ⟨(L.get k).2.2, h4⟩
    have heq : (conservedMatrixRat n L k : Fin n → ℚ) = fun j ↦
        (if a.1 = j.1 then (1 : ℚ) else 0) + (if b.1 = j.1 then 1 else 0) -
          (if c.1 = j.1 then 1 else 0) - (if d.1 = j.1 then 1 else 0) := rfl
    simp_rw [heq, hsum a b c d]
    by_cases habcd : (a, b) = (c, d)
    · rcases Prod.mk.inj habcd with ⟨ha, hb⟩; rw [ha, hb]; ring
    · have hmem : ((L.get k).1, (L.get k).2) ∈ L := List.get_mem _ _
      have he := h a b c d ⟨habcd, Or.inl hmem⟩
      linarith
  · intro h s t s' t' ⟨_, hmem⟩
    rcases hmem with hmem | hmem
    · obtain ⟨k, hk⟩ := List.get_of_mem hmem
      have hres := h k (hk ▸ ⟨s.2, t.2, s'.2, t'.2⟩)
      have heq : (conservedMatrixRat n L k : Fin n → ℚ) = fun j ↦
          (if s.1 = j.1 then (1 : ℚ) else 0) + (if t.1 = j.1 then 1 else 0) -
            (if s'.1 = j.1 then 1 else 0) - (if t'.1 = j.1 then 1 else 0) := by
        ext j
        rw [conservedMatrixRat, Matrix.of_apply]
        dsimp only
        rw [hk]
      simp_rw [heq, hsum s t s' t'] at hres
      linarith
    · obtain ⟨k, hk⟩ := List.get_of_mem hmem
      have hres := h k (hk ▸ ⟨s'.2, t'.2, s.2, t.2⟩)
      have heq : (conservedMatrixRat n L k : Fin n → ℚ) = fun j ↦
          (if s'.1 = j.1 then (1 : ℚ) else 0) + (if t'.1 = j.1 then 1 else 0) -
            (if s.1 = j.1 then 1 else 0) - (if t.1 = j.1 then 1 else 0) := by
        ext j
        rw [conservedMatrixRat, Matrix.of_apply]
        dsimp only
        rw [hk]
      simp_rw [heq, hsum s' t' s t] at hres
      linarith

/-- List of rational conserved-quantity constraint rows associated to `ofArcList n L`. -/
noncomputable def validArcRowsRat (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    List (Fin n → ℚ) :=
  let L' := L.filter fun e ↦ e.1.1 < n && e.1.2 < n && e.2.1 < n && e.2.2 < n
  L'.map fun e j ↦
    (if e.1.1 = j.1 then (1 : ℚ) else 0) + (if e.1.2 = j.1 then 1 else 0) -
      (if e.2.1 = j.1 then 1 else 0) - (if e.2.2 = j.1 then 1 else 0)

/-- Rational matrix whose kernel is the `ℚ`-subspace of conserved quantities of `ofArcList n L`. -/
noncomputable def validArcMatrixRat (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    Matrix (Fin (validArcRowsRat n L).length) (Fin n) ℚ :=
  Matrix.of fun k ↦ (validArcRowsRat n L).get k

/-- Unfolding lemma for `validArcRowsRat`. -/
lemma validArcRowsRat_def (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    validArcRowsRat n L =
      (L.filter fun e ↦ e.1.1 < n && e.1.2 < n && e.2.1 < n && e.2.2 < n).map fun e j ↦
        (if e.1.1 = j.1 then (1 : ℚ) else 0) + (if e.1.2 = j.1 then 1 else 0) -
          (if e.2.1 = j.1 then 1 else 0) - (if e.2.2 = j.1 then 1 else 0) :=
  rfl

/-- Entry characterization of `validArcMatrixRat`. -/
lemma validArcMatrixRat_apply (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (k : Fin (validArcRowsRat n L).length) :
    validArcMatrixRat n L k = (validArcRowsRat n L).get k :=
  rfl

/-- Characterization of `(ofArcList n L).mapPhi` via dot products with `validArcMatrixRat n L`. -/
theorem mem_mapPhi_ofArcList_iff_dot {n : ℕ} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (ξ : Fin n → ℝ) :
    ξ ∈ (ofArcList n L).mapPhi ↔
      ∀ k : Fin (validArcRowsRat n L).length,
        (fun j ↦ ((validArcMatrixRat n L k j : ℚ) : ℝ)) ⬝ᵥ ξ = 0 := by
  rw [mem_mapPhi_ofArcList_iff]
  constructor
  · intro h k
    have hkmem : (validArcRowsRat n L).get k ∈ validArcRowsRat n L := List.get_mem _ _
    simp only [validArcRowsRat, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      at hkmem
    obtain ⟨e, ⟨heL, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩, hrow⟩ := hkmem
    obtain ⟨idx, hidx⟩ := List.get_of_mem heL
    have h0 := h idx (hidx ▸ ⟨h1, h2, h3, h4⟩)
    rw [dotProduct, ← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hcell : (validArcRowsRat n L).get k j = conservedMatrixRat n L idx j := by
      have h1 := congrFun hrow j
      change _ = (validArcRowsRat n L).get k j at h1
      rw [← h1, conservedMatrixRat, Matrix.of_apply]
      dsimp only
      rw [hidx]
    rw [validArcMatrixRat_apply]
    change ((validArcRowsRat n L).get k j : ℝ) = (conservedMatrixRat n L idx j : ℝ)
    rw [hcell]
  · intro h idx e he
    obtain ⟨h1, h2, h3, h4⟩ := he
    have heL : L.get idx ∈ L.filter fun e ↦ e.1.1 < n && e.1.2 < n && e.2.1 < n && e.2.2 < n := by
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨List.get_mem _ _, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
    have hrow : (fun j : Fin n ↦
        (if (L.get idx).1.1 = j.1 then (1 : ℚ) else 0) +
        (if (L.get idx).1.2 = j.1 then 1 else 0) -
        (if (L.get idx).2.1 = j.1 then 1 else 0) -
        (if (L.get idx).2.2 = j.1 then 1 else 0)) ∈ validArcRowsRat n L :=
      List.mem_map.mpr ⟨L.get idx, heL, rfl⟩
    obtain ⟨k, hk⟩ := List.get_of_mem hrow
    have h0 := h k
    rw [dotProduct] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hk' := congrFun hk j
    rw [validArcMatrixRat_apply]
    change _ = ((validArcRowsRat n L).get k j : ℝ)
    rw [hk']
    rfl

/-- Every vector in `TauCeti.kernelBasis (validArcMatrixRat n L)` gives a conserved quantity. -/
theorem ratCast_kernelBasis_mem_mapPhi {n : ℕ} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {v : Fin n → ℚ} (hv : v ∈ TauCeti.kernelBasis (validArcMatrixRat n L)) :
    (fun j ↦ (v j : ℝ)) ∈ (ofArcList n L).mapPhi := by
  rw [mem_mapPhi_ofArcList_iff_dot]
  intro k
  have hmul := TauCeti.mulVec_eq_zero_of_mem_kernelBasis (validArcMatrixRat n L) hv
  have hk : (validArcMatrixRat n L k) ⬝ᵥ v = 0 := congrFun hmul k
  have hcast : ((validArcMatrixRat n L k ⬝ᵥ v : ℚ) : ℝ) = 0 := by simp [hk]
  simpa [dotProduct, Rat.cast_sum, Rat.cast_mul] using hcast

/-- Every conserved quantity of `ofArcList n L` expands in the rational `TauCeti.kernelVector`
basis. -/
theorem mapPhi_eq_sum_kernelBasis {n : ℕ} (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (ξ : Fin n → ℝ) (hξ : ξ ∈ (ofArcList n L).mapPhi) :
    ξ = ∑ j : {j : Fin n // TauCeti.IsFreeColumn (List.ofFn (validArcMatrixRat n L)) j},
      ξ j.1 •
        (fun c ↦ ((TauCeti.kernelVector (List.ofFn (validArcMatrixRat n L)) j.1 c : ℚ) : ℝ)) := by
  classical
  let A : Matrix (Fin (validArcRowsRat n L).length) (Fin n) ℚ := validArcMatrixRat n L
  let Lq : List (Fin n → ℚ) := List.ofFn A
  have hrow_real : ∀ i : Fin (TauCeti.rowReduce Lq).length,
      (fun c ↦ (TauCeti.rowReduceMatrix Lq i c : ℝ)) ⬝ᵥ ξ = 0 := by
    have hdot_orig : ∀ r ∈ Lq, (fun c ↦ (r c : ℝ)) ⬝ᵥ ξ = 0 := by
      intro r hr
      obtain ⟨k, rfl⟩ := (List.mem_ofFn' A r).mp hr
      exact (mem_mapPhi_ofArcList_iff_dot ξ).mp hξ k
    intro i
    have hmem_span : TauCeti.rowReduceMatrix Lq i ∈ Submodule.span ℚ {w | w ∈ Lq} := by
      rw [← TauCeti.span_rowReduce]
      exact Submodule.subset_span (List.mem_map.mpr
        ⟨(TauCeti.rowReduce Lq).get i, List.get_mem _ _, (TauCeti.rowReduceMatrix_apply Lq i).symm⟩)
    generalize hrow_def : TauCeti.rowReduceMatrix Lq i = row at hmem_span ⊢
    clear hrow_def
    induction hmem_span using Submodule.span_induction with
    | mem w hw => exact hdot_orig w hw
    | zero => simp [dotProduct]
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib, dotProduct] at hx hy ⊢
      linarith
    | smul a x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum, dotProduct]
        at hx ⊢
      rw [hx, mul_zero]
  funext c
  rw [Finset.sum_apply]
  by_cases hc : TauCeti.IsFreeColumn Lq c
  · rw [Finset.sum_eq_single (⟨c, hc⟩ : {j : Fin n // TauCeti.IsFreeColumn Lq j})
      (fun j _ hne ↦ by
        rw [Pi.smul_apply, TauCeti.kernelVector_apply_of_isFreeColumn hc,
          ite_eq_right fun h ↦ hne (Subtype.ext h.symm), Rat.cast_zero, smul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Pi.smul_apply, TauCeti.kernelVector_apply_of_isFreeColumn hc]
    simp
  · obtain ⟨i, rfl⟩ := (TauCeti.not_isFreeColumn_iff Lq).mp hc
    have hfree : ∑ d ∈ Finset.univ.filter (TauCeti.IsFreeColumn Lq),
        (TauCeti.rowReduceMatrix Lq i d : ℝ) * ξ d =
        ∑ j : {j : Fin n // TauCeti.IsFreeColumn Lq j},
          (TauCeti.rowReduceMatrix Lq i j.1 : ℝ) * ξ j.1 :=
      Finset.sum_subtype _ (fun _ ↦ by simp) _
    have himg : Finset.univ.filter (fun d ↦ ¬ TauCeti.IsFreeColumn Lq d) =
        Finset.image (TauCeti.pivotColumn Lq) Finset.univ := by
      ext d; simp [TauCeti.not_isFreeColumn_iff]
    have hpivot : ∑ d ∈ Finset.univ.filter (fun d ↦ ¬ TauCeti.IsFreeColumn Lq d),
        (TauCeti.rowReduceMatrix Lq i d : ℝ) * ξ d = ξ (TauCeti.pivotColumn Lq i) := by
      rw [himg, Finset.sum_image fun x _ y _ h ↦ TauCeti.pivotColumn_injective Lq h,
        Finset.sum_eq_single i
          (fun x _ hx ↦ by simp [TauCeti.rowReduceMatrix_pivotColumn Lq i x, hx])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [TauCeti.rowReduceMatrix_pivotColumn]
    have hzero : ∑ j : {j : Fin n // TauCeti.IsFreeColumn Lq j},
        (TauCeti.rowReduceMatrix Lq i j.1 : ℝ) * ξ j.1 + ξ (TauCeti.pivotColumn Lq i) = 0 := by
      rw [← hfree, ← hpivot, Finset.sum_filter_add_sum_filter_not]
      simpa only [dotProduct] using hrow_real i
    have hrhs : ∑ j : {j : Fin n // TauCeti.IsFreeColumn Lq j},
        (ξ j.1 • fun d ↦ ((TauCeti.kernelVector Lq j.1 d : ℚ) : ℝ)) (TauCeti.pivotColumn Lq i) =
        -∑ j : {j : Fin n // TauCeti.IsFreeColumn Lq j},
          (TauCeti.rowReduceMatrix Lq i j.1 : ℝ) * ξ j.1 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.smul_apply, TauCeti.kernelVector_pivotColumn j.2 i, Rat.cast_neg, smul_eq_mul]
      ring
    rw [hrhs, eq_neg_iff_add_eq_zero, add_comm]
    exact hzero

private noncomputable def clearDenomVec {n : ℕ} (v : Fin n → ℚ) : Fin n → ℤ :=
  let D : ℕ := ∏ j : Fin n, (v j).den
  fun j ↦ (v j).num * ((D / (v j).den : ℕ) : ℤ)

private lemma clearDenomVec_ratCast {n : ℕ} (v : Fin n → ℚ) :
    let D : ℚ := (∏ j : Fin n, (v j).den : ℕ)
    (fun j : Fin n ↦ ((clearDenomVec v j : ℤ) : ℝ)) = (D : ℝ) • (fun j : Fin n ↦ (v j : ℝ)) := by
  intro D
  ext j
  simp only [clearDenomVec, Pi.smul_apply, smul_eq_mul, D]
  have hdvd : (v j).den ∣ ∏ k : Fin n, (v k).den :=
    Finset.dvd_prod_of_mem (fun k ↦ (v k).den) (Finset.mem_univ j)
  have hden_ne : ((v j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v j).den_ne_zero
  have hmul_q : ((v j).num : ℚ) * (((∏ k : Fin n, (v k).den) / (v j).den : ℕ) : ℚ) =
      ((∏ k : Fin n, (v k).den : ℕ) : ℚ) * v j := by
    rw [Nat.cast_div hdvd hden_ne]
    calc ((v j).num : ℚ) * (((∏ k : Fin n, (v k).den : ℕ) : ℚ) / (v j).den)
        = (((v j).num : ℚ) / (v j).den) * ((∏ k : Fin n, (v k).den : ℕ) : ℚ) := by ring
      _ = v j * ((∏ k : Fin n, (v k).den : ℕ) : ℚ) := by rw [Rat.num_div_den]
      _ = ((∏ k : Fin n, (v k).den : ℕ) : ℚ) * v j := mul_comm _ _
  have hmul_r := congrArg (Rat.cast : ℚ → ℝ) hmul_q
  rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast] at hmul_r
  rw [Int.cast_mul, Int.cast_natCast]
  exact hmul_r

/-- Integer-valued basis of `Map^φ(S, ℝ)` for any finite state space `S`
(`rem:basis`, `main.tex:267-273`). -/
theorem Interaction.exists_int_basis_mapPhi {S : Type*} [Finite S] (I : Interaction S) :
    ∃ (k : ℕ) (b : Fin k → S → ℤ),
      LinearIndependent ℝ (fun i (s : S) ↦ (b i s : ℝ)) ∧
      Submodule.span ℝ (Set.range fun i (s : S) ↦ (b i s : ℝ)) =
        (I.mapPhi : Submodule ℝ (S → ℝ)) := by
  classical
  cases nonempty_fintype S
  let n := Fintype.card S
  let e : S ≃ Fin n := Fintype.equivFin S
  obtain ⟨L, hL⟩ := exists_ofArcList_eq (I.congr e)
  let A : Matrix (Fin (validArcRowsRat n L).length) (Fin n) ℚ := validArcMatrixRat n L
  let Lq : List (Fin n → ℚ) := List.ofFn A
  let k := Fintype.card {j : Fin n // TauCeti.IsFreeColumn Lq j}
  let eIdx : Fin k ≃ {j : Fin n // TauCeti.IsFreeColumn Lq j} := (Fintype.equivFin _).symm
  let kv (i : Fin k) : Fin n → ℚ := TauCeti.kernelVector Lq (eIdx i).1
  let b (i : Fin k) (s : S) : ℤ := clearDenomVec (kv i) (e s)
  let bR (i : Fin k) (s : S) : ℝ := (b i s : ℝ)
  have hD_pos : ∀ i : Fin k, (0 : ℝ) < ((∏ j : Fin n, (kv i j).den : ℕ) : ℝ) := fun i ↦ by
    exact_mod_cast Finset.prod_pos fun j _ ↦ (kv i j).den_pos
  have hbR_eq : ∀ i : Fin k, ∀ s : S,
      bR i s = ((∏ j : Fin n, (kv i j).den : ℕ) : ℝ) * (kv i (e s) : ℝ) := by
    intro i s
    have hq := congrFun (clearDenomVec_ratCast (kv i)) (e s)
    simpa [bR, b] using hq
  refine ⟨k, b, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg0 : ∀ s : S, ∑ m : Fin k, g m * bR m s = 0 := fun s ↦ by
      simpa [bR, smul_eq_mul] using congrFun hg s
    have hfree_eq := hg0 (e.symm (eIdx i).1)
    have hsum_single : ∑ m : Fin k, g m * bR m (e.symm (eIdx i).1) =
        g i * ((∏ j : Fin n, (kv i j).den : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single i]
      · simp [hbR_eq i, kv, TauCeti.kernelVector_apply_of_isFreeColumn (eIdx i).2]
      · intro m _ hm
        have hne : (eIdx i).1 ≠ (eIdx m).1 := fun heq ↦ hm (eIdx.injective (Subtype.ext heq)).symm
        simp [hbR_eq m, kv, TauCeti.kernelVector_apply_of_isFreeColumn (eIdx i).2, hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum_single, mul_eq_zero] at hfree_eq
    exact hfree_eq.resolve_right (hD_pos i).ne'
  · have hIconv : (I.congr e).mapPhi = (ofArcList n L).mapPhi := by rw [hL]
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      have hkv_mem : kv i ∈ TauCeti.kernelBasis A :=
        (TauCeti.mem_kernelBasis A).mpr ⟨(eIdx i).1, (eIdx i).2, rfl⟩
      have hmem_of : (fun j ↦ (kv i j : ℝ)) ∈ (ofArcList n L).mapPhi :=
        ratCast_kernelBasis_mem_mapPhi hkv_mem
      rw [← hIconv] at hmem_of
      intro s t s' t' hadj
      have hadj' : (I.congr e).phi.Adj (e s, e t) (e s', e t') := by
        simpa [Interaction.congr_adj] using hadj
      have heq := hmem_of (e s) (e t) (e s') (e t') hadj'
      change bR i s + bR i t = bR i s' + bR i t'
      simp only [hbR_eq, ← mul_add]
      exact congrArg (_ * ·) heq
    · intro ξ hξ
      have hξ' : (fun j : Fin n ↦ ξ (e.symm j)) ∈ (ofArcList n L).mapPhi := by
        rw [← hIconv]
        intro a b c d hadj
        exact hξ _ _ _ _ hadj
      have hexp := mapPhi_eq_sum_kernelBasis L (fun j ↦ ξ (e.symm j)) hξ'
      have hexp_k : ξ = ∑ i : Fin k,
          (ξ (e.symm (eIdx i).1) / ((∏ j : Fin n, (kv i j).den : ℕ) : ℝ)) • bR i := by
        ext s
        have h1 := congrFun hexp (e s)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e.symm_apply_apply] at h1 ⊢
        rw [h1, ← eIdx.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hbR_eq i s]
        have hne := (hD_pos i).ne'
        dsimp only [kv, Lq, A] at hne ⊢
        field_simp [hne]
      rw [hexp_k]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Papers.arxiv_2410_11292
