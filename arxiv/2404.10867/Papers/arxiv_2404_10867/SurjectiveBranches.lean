module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Calderón, E. Villar-Sepúlveda,
   "Unifying topological entropy notions for piecewise continuous maps on the interval",
   arXiv:2404.10867, https://arxiv.org/abs/2404.10867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10867.MisiurewiczSzlenk

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Surjective-Branch Entropy and the Case-1 `main3` Erratum

Formalization of Section 7.3 (`main.tex:1202-1252`: `Lemma \ref{TECH}`, `Lemma \ref{LEQ.UNO}`, and
`Theorem \ref{FINAL.THEOREM}`) together with the Case-1 disproof (`main3_disproof`) of literal
`Theorem \ref{main3}` (`main.tex:203-205`) of *Unifying topological entropy notions for piecewise
continuous maps on the interval* (`arXiv:2404.10867`).

## Main declarations

- `Papers.arxiv_2404_10867.IsPiecewiseStrictMono.ncard_iterBoundarySet_eq_pow_sub_one`:
  `Lemma \ref{TECH}` (`main.tex:1207-1209`): `#(Δ_f^n) = N^n - 1` for piecewise strictly monotone
  surjective-branch maps without connections between boundary points.
- `IsPiecewiseStrictMono.abs_subcoverMincard_sub_ncard_iterBoundarySet_le_one`:
  `Lemma \ref{LEQ.UNO}` (`main.tex:1230-1235`): `|ℵ_{X̃}(𝒟^n) - #(Δ_f^n)| ≤ 1`.
- `Papers.arxiv_2404_10867.IsPiecewiseStrictMono.pcEntropy_eq_log_numPieces`:
  `Theorem \ref{FINAL.THEOREM}` (`main.tex:1239-1241`): sharp repaired `main3` proving
  `pcEntropy f Set.univ = log N` when `f` is piecewise strictly monotone and each branch has
  dense image.
- `Papers.arxiv_2404_10867.main3Counterexample`,
  `Papers.arxiv_2404_10867.main3_disproof`:
  Case-1 counterexample (`N = 1`, continuous 3-lap map on `[0, 1]` with `f([0, 1]) = [0, 1]`,
  `c_1 = 3`, `pcEntropy f Set.univ = 0 ≠ log 3`) refuting literal `Theorem \ref{main3}` without
  piecewise strict monotonicity (`main.tex:203-205`).
- `Papers.arxiv_2404_10867.main3_repair_nonvacuity`:
  non-vacuity witness for `IsPiecewiseStrictMono.pcEntropy_eq_log_numPieces` with `numPieces = 2`.

## Source correspondence

- `main.tex:1207-1228`: `ncard_preimage_iterate_boundarySet`,
  `IsPiecewiseStrictMono.ncard_iterBoundarySet_eq_pow_sub_one`.
- `main.tex:1230-1235`:
  `IsPiecewiseStrictMono.abs_subcoverMincard_sub_ncard_iterBoundarySet_le_one`.
- `main.tex:1239-1251`:
  `IsPiecewiseStrictMono.pcEntropy_eq_log_numPieces`.
- `main.tex:203-205`: `main3Counterexample`, `main3_disproof`.

## Formalization Notes

- **Case 1 (`main.tex:203-205`)**: `Theorem \ref{main3}` omits the hypothesis that `f` is
  strictly monotonic on each continuity piece `X_i` (`IsPiecewiseStrictMono f`). `main3_disproof`
  exhibits a continuous single-piece pc-map (`numPieces = 1`) on `[0, 1]` satisfying
  `f([0, 1]) = [0, 1]` and `monotonePieceCount (zero_lt_one' ℝ) f = 3`, yet
  `pcEntropy f Set.univ = 0 ≠ Real.log 3`. Section 7 (`Theorem \ref{FINAL.THEOREM}`,
  `main.tex:1239-1241`) assumes `IsPiecewiseStrictMono f`, under which `h_top(f) = log N = log c_1`
  holds (`pcEntropy_eq_log_numPieces`).
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped Topology

section TechCounting

private lemma isPreconnected_Icc_Icc {a b : ℝ} (x y : Set.Icc a b) :
    IsPreconnected (Set.Icc x y) := by
  have hab : a ≤ b := x.2.1.trans x.2.2
  let φ : ℝ → Set.Icc a b := fun t ↦ ⟨min b (max a t),
    ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩⟩
  have hφcont : Continuous φ :=
    (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _
  have himg : φ '' Set.Icc (x : ℝ) y = Set.Icc x y := by
    ext z
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ⟨hxt, hty⟩, rfl⟩
      have hmin : min b (max a t) = t := by
        rw [max_eq_right (x.2.1.trans hxt), min_eq_right (hty.trans y.2.2)]
      exact ⟨Subtype.coe_le_coe.mp (by dsimp [φ]; rw [hmin]; exact hxt),
        Subtype.coe_le_coe.mp (by dsimp [φ]; rw [hmin]; exact hty)⟩
    · rintro ⟨hxz, hzy⟩
      refine ⟨(z : ℝ), ⟨Subtype.coe_le_coe.mpr hxz, Subtype.coe_le_coe.mpr hzy⟩, Subtype.ext ?_⟩
      dsimp [φ]
      rw [max_eq_right z.2.1, min_eq_right z.2.2]
  rw [← himg]
  exact isPreconnected_Icc.image φ hφcont.continuousOn

private lemma exists_unique_preimage_piece {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : IsPiecewiseStrictMono f)
    (hsurj : ∀ i : Fin f.numPieces, closure (f '' f.pieces i) = Set.univ)
    (i : Fin f.numPieces) {y : Set.Icc a b}
    (hy1 : PcMap.leftEnd (hab := hab) < y) (hy2 : y < PcMap.rightEnd (hab := hab)) :
    ∃! x : Set.Icc a b, x ∈ f.pieces i ∧ f x = y := by
  have hleft_clo : PcMap.leftEnd (hab := hab) ∈ closure (f '' f.pieces i) :=
    (hsurj i).symm ▸ Set.mem_univ _
  have hright_clo : PcMap.rightEnd (hab := hab) ∈ closure (f '' f.pieces i) :=
    (hsurj i).symm ▸ Set.mem_univ _
  have hε1 : (0 : ℝ) < (y : ℝ) - a := by
    have hy1' : a < (y : ℝ) := by
      simpa [PcMap.coe_leftEnd (hab := hab)] using Subtype.coe_lt_coe.mpr hy1
    linarith
  obtain ⟨z₁, ⟨x₁, hx1_mem, rfl⟩, hz1_dist⟩ := Metric.mem_closure_iff.mp hleft_clo _ hε1
  have hx1_lt : f x₁ < y := Subtype.coe_lt_coe.mp (by
    rw [Subtype.dist_eq, Real.dist_eq, PcMap.coe_leftEnd (hab := hab)] at hz1_dist
    linarith [(abs_lt.mp hz1_dist).1])
  have hε2 : (0 : ℝ) < b - (y : ℝ) := by
    have hy2' : (y : ℝ) < b := by
      simpa [PcMap.coe_rightEnd (hab := hab)] using Subtype.coe_lt_coe.mpr hy2
    linarith
  obtain ⟨z₂, ⟨x₂, hx2_mem, rfl⟩, hz2_dist⟩ := Metric.mem_closure_iff.mp hright_clo _ hε2
  have hy_lt : y < f x₂ := Subtype.coe_lt_coe.mp (by
    rw [Subtype.dist_eq, Real.dist_eq, PcMap.coe_rightEnd (hab := hab)] at hz2_dist
    linarith [(abs_lt.mp hz2_dist).2])
  obtain ⟨x, hx_Icc, hfx⟩ : ∃ x ∈ f.pieces i, f x = y := by
    rcases le_total x₁ x₂ with h12 | h21
    · have hsub : Set.Icc x₁ x₂ ⊆ f.pieces i := (f.ordConnected_piece i).out hx1_mem hx2_mem
      obtain ⟨x, hxIcc, hfx⟩ := (isPreconnected_Icc_Icc x₁ x₂).intermediate_value
        (Set.left_mem_Icc.mpr h12) (Set.right_mem_Icc.mpr h12)
        ((f.continuousOn_piece i).mono hsub) ⟨hx1_lt.le, hy_lt.le⟩
      exact ⟨x, hsub hxIcc, hfx⟩
    · have hsub : Set.Icc x₂ x₁ ⊆ f.pieces i := (f.ordConnected_piece i).out hx2_mem hx1_mem
      obtain ⟨x, hxIcc, hfx⟩ := (isPreconnected_Icc_Icc x₂ x₁).intermediate_value
        (Set.right_mem_Icc.mpr h21) (Set.left_mem_Icc.mpr h21)
        ((f.continuousOn_piece i).mono hsub) ⟨hx1_lt.le, hy_lt.le⟩
      exact ⟨x, hsub hxIcc, hfx⟩
  refine ⟨x, ⟨hx_Icc, hfx⟩, fun z ⟨hz_mem, hfz⟩ ↦ ?_⟩
  exact hf.injOn_piece i hz_mem hx_Icc (hfz.trans hfx.symm)

private lemma ends_mapsTo_ends {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : IsPiecewiseStrictMono f)
    (hsurj : ∀ i : Fin f.numPieces, closure (f '' f.pieces i) = Set.univ) :
    f (PcMap.leftEnd (hab := hab)) ∈
        ({PcMap.leftEnd (hab := hab), PcMap.rightEnd (hab := hab)} : Set (Set.Icc a b)) ∧
      f (PcMap.rightEnd (hab := hab)) ∈
        ({PcMap.leftEnd (hab := hab), PcMap.rightEnd (hab := hab)} : Set (Set.Icc a b)) := by
  let i0 : Fin f.numPieces := ⟨0, f.one_le_numPieces⟩
  let iL : Fin f.numPieces := ⟨f.numPieces - 1, Nat.sub_lt f.one_le_numPieces zero_lt_one⟩
  constructor
  · rcases isPiecewiseStrictMono_iff.mp hf i0 with hm | ha
    · left
      refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (PcMap.leftEnd_le _)
      have hε : (0 : ℝ) < (f (PcMap.leftEnd (hab := hab)) : ℝ) - a := by
        have hlt' : a < (f (PcMap.leftEnd (hab := hab)) : ℝ) := by
          simpa [PcMap.coe_leftEnd (hab := hab)] using Subtype.coe_lt_coe.mpr hlt
        linarith
      have hclo : PcMap.leftEnd (hab := hab) ∈ closure (f '' f.pieces i0) :=
        (hsurj i0).symm ▸ Set.mem_univ _
      obtain ⟨z, ⟨x, hx, rfl⟩, hz_dist⟩ := Metric.mem_closure_iff.mp hclo _ hε
      rw [Subtype.dist_eq, Real.dist_eq, PcMap.coe_leftEnd (hab := hab)] at hz_dist
      have hfx_lt : f x < f (PcMap.leftEnd (hab := hab)) :=
        Subtype.coe_lt_coe.mp (by linarith [(abs_lt.mp hz_dist).1])
      exact hfx_lt.not_ge (hm.monotoneOn f.leftEnd_mem_piece_zero hx (PcMap.leftEnd_le x))
    · right
      refine le_antisymm (PcMap.le_rightEnd _) (le_of_not_gt fun hlt ↦ ?_)
      have hε : (0 : ℝ) < b - (f (PcMap.leftEnd (hab := hab)) : ℝ) := by
        have hlt' : (f (PcMap.leftEnd (hab := hab)) : ℝ) < b := by
          simpa [PcMap.coe_rightEnd (hab := hab)] using Subtype.coe_lt_coe.mpr hlt
        linarith
      have hclo : PcMap.rightEnd (hab := hab) ∈ closure (f '' f.pieces i0) :=
        (hsurj i0).symm ▸ Set.mem_univ _
      obtain ⟨z, ⟨x, hx, rfl⟩, hz_dist⟩ := Metric.mem_closure_iff.mp hclo _ hε
      rw [Subtype.dist_eq, Real.dist_eq, PcMap.coe_rightEnd (hab := hab)] at hz_dist
      have hlt_fx : f (PcMap.leftEnd (hab := hab)) < f x :=
        Subtype.coe_lt_coe.mp (by linarith [(abs_lt.mp hz_dist).2])
      exact hlt_fx.not_ge (ha.antitoneOn f.leftEnd_mem_piece_zero hx (PcMap.leftEnd_le x))
  · rcases isPiecewiseStrictMono_iff.mp hf iL with hm | ha
    · right
      refine le_antisymm (PcMap.le_rightEnd _) (le_of_not_gt fun hlt ↦ ?_)
      have hε : (0 : ℝ) < b - (f (PcMap.rightEnd (hab := hab)) : ℝ) := by
        have hlt' : (f (PcMap.rightEnd (hab := hab)) : ℝ) < b := by
          simpa [PcMap.coe_rightEnd (hab := hab)] using Subtype.coe_lt_coe.mpr hlt
        linarith
      have hclo : PcMap.rightEnd (hab := hab) ∈ closure (f '' f.pieces iL) :=
        (hsurj iL).symm ▸ Set.mem_univ _
      obtain ⟨z, ⟨x, hx, rfl⟩, hz_dist⟩ := Metric.mem_closure_iff.mp hclo _ hε
      rw [Subtype.dist_eq, Real.dist_eq, PcMap.coe_rightEnd (hab := hab)] at hz_dist
      have hlt_fx : f (PcMap.rightEnd (hab := hab)) < f x :=
        Subtype.coe_lt_coe.mp (by linarith [(abs_lt.mp hz_dist).2])
      exact hlt_fx.not_ge (hm.monotoneOn hx f.rightEnd_mem_piece_last (PcMap.le_rightEnd x))
    · left
      refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (PcMap.leftEnd_le _)
      have hε : (0 : ℝ) < (f (PcMap.rightEnd (hab := hab)) : ℝ) - a := by
        have hlt' : a < (f (PcMap.rightEnd (hab := hab)) : ℝ) := by
          simpa [PcMap.coe_leftEnd (hab := hab)] using Subtype.coe_lt_coe.mpr hlt
        linarith
      have hclo : PcMap.leftEnd (hab := hab) ∈ closure (f '' f.pieces iL) :=
        (hsurj iL).symm ▸ Set.mem_univ _
      obtain ⟨z, ⟨x, hx, rfl⟩, hz_dist⟩ := Metric.mem_closure_iff.mp hclo _ hε
      rw [Subtype.dist_eq, Real.dist_eq, PcMap.coe_leftEnd (hab := hab)] at hz_dist
      have hfx_lt : f x < f (PcMap.rightEnd (hab := hab)) :=
        Subtype.coe_lt_coe.mp (by linarith [(abs_lt.mp hz_dist).1])
      exact hfx_lt.not_ge (ha.antitoneOn hx f.rightEnd_mem_piece_last (PcMap.le_rightEnd x))

private lemma ends_mem_Ioo_of_preimage_boundary {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : IsPiecewiseStrictMono f)
    (hsurj : ∀ i : Fin f.numPieces, closure (f '' f.pieces i) = Set.univ) (k : ℕ)
    {y : Set.Icc a b} (hy : y ∈ (f^[k]) ⁻¹' f.boundarySet) :
    PcMap.leftEnd (hab := hab) < y ∧ y < PcMap.rightEnd (hab := hab) := by
  obtain ⟨hL, hR⟩ := ends_mapsTo_ends hf hsurj
  have hinv : ∀ r : ℕ,
      f^[r] (PcMap.leftEnd (hab := hab)) ∈
          ({PcMap.leftEnd (hab := hab), PcMap.rightEnd (hab := hab)} : Set (Set.Icc a b)) ∧
        f^[r] (PcMap.rightEnd (hab := hab)) ∈
          ({PcMap.leftEnd (hab := hab), PcMap.rightEnd (hab := hab)} : Set (Set.Icc a b)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      constructor
      · rcases ih.1 with h1 | h1
        · rw [h1]; exact hL
        · rw [h1]; exact hR
      · rcases ih.2 with h2 | h2
        · rw [h2]; exact hL
        · rw [h2]; exact hR
  have hneL : y ≠ PcMap.leftEnd (hab := hab) := fun h ↦ by
    subst h
    rcases (hinv k).1 with h1 | h1
    · exact f.leftEnd_notMem_boundarySet (h1 ▸ hy)
    · exact f.rightEnd_notMem_boundarySet (h1 ▸ hy)
  have hneR : y ≠ PcMap.rightEnd (hab := hab) := fun h ↦ by
    subst h
    rcases (hinv k).2 with h2 | h2
    · exact f.leftEnd_notMem_boundarySet (h2 ▸ hy)
    · exact f.rightEnd_notMem_boundarySet (h2 ▸ hy)
  exact ⟨lt_of_le_of_ne (PcMap.leftEnd_le y) hneL.symm,
    lt_of_le_of_ne (PcMap.le_rightEnd y) hneR⟩

/-- Exact count `#((f^[k])⁻¹' Δ_f) = N^k * (N - 1)` for surjective-branch piecewise strictly
monotone maps without connections between boundary points (`\eqref{PREIMAGEk}`, `main.tex:1221`). -/
theorem ncard_preimage_iterate_boundarySet {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : IsPiecewiseStrictMono f)
    (hsurj : ∀ i : Fin f.numPieces, closure (f '' f.pieces i) = Set.univ)
    (hno : ∀ j : ℕ, 1 ≤ j → Disjoint ((f^[j]) ⁻¹' f.boundarySet) f.boundarySet) (k : ℕ) :
    ((f^[k]) ⁻¹' f.boundarySet).ncard = f.numPieces ^ k * (f.numPieces - 1) := by
  classical
  induction k with
  | zero =>
    change f.boundarySet.ncard = 1 * (f.numPieces - 1)
    rw [one_mul, f.ncard_boundarySet]
  | succ k ih =>
    let S : Set (Set.Icc a b) := (f^[k]) ⁻¹' f.boundarySet
    let S' : Set (Set.Icc a b) := (f^[k + 1]) ⁻¹' f.boundarySet
    have hS_fin : S.Finite := f.finite_preimage_iterate_set f.finite_boundarySet k
    have hS'_fin : S'.Finite := f.finite_preimage_iterate_set f.finite_boundarySet (k + 1)
    have : Finite S := hS_fin
    have : Finite S' := hS'_fin
    have hx_mem : ∀ x : S', ∃ i : Fin f.numPieces, x.1 ∈ f.pieces i := fun x ↦ by
      have hnot : x.1 ∉ f.boundarySet :=
        Set.disjoint_left.mp (hno (k + 1) (Nat.succ_pos k)) x.2
      exact Set.mem_iUnion.mp (f.mem_iUnion_pieces_iff.mpr hnot)
    let pieceOf : S' → Fin f.numPieces := fun x ↦ Classical.choose (hx_mem x)
    let φ : S' → Fin f.numPieces × S := fun x ↦ ⟨pieceOf x, ⟨f x.1, by
      change f^[k] (f x.1) ∈ f.boundarySet
      rw [← Function.iterate_succ_apply]
      exact x.2⟩⟩
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
      have hi : pieceOf x = pieceOf y := congrArg Prod.fst hxy
      have hfy : f x.1 = f y.1 := congrArg (fun p : S ↦ p.1) (congrArg Prod.snd hxy)
      have hx_p : x.1 ∈ f.pieces (pieceOf x) := Classical.choose_spec (hx_mem x)
      have hy_p : y.1 ∈ f.pieces (pieceOf x) := hi ▸ Classical.choose_spec (hx_mem y)
      exact Subtype.ext (hf.injOn_piece (pieceOf x) hx_p hy_p hfy)
    have hφ_surj : Function.Surjective φ := fun ⟨i, y⟩ ↦ by
      obtain ⟨hy1, hy2⟩ := ends_mem_Ioo_of_preimage_boundary hf hsurj k y.2
      obtain ⟨x, ⟨hx_p, hfx⟩, _⟩ := exists_unique_preimage_piece hf hsurj i hy1 hy2
      have hxS' : x ∈ S' := by
        change f^[k + 1] x ∈ f.boundarySet
        rw [Function.iterate_succ_apply, hfx]
        exact y.2
      refine ⟨⟨x, hxS'⟩, Prod.ext ?_ (Subtype.ext hfx)⟩
      by_contra hne
      exact Set.disjoint_left.mp (f.pairwise_disjoint hne)
        (Classical.choose_spec (hx_mem ⟨x, hxS'⟩)) hx_p
    have hcard : Nat.card S' = Nat.card (Fin f.numPieces × S) :=
      Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
    change S'.ncard = f.numPieces ^ (k + 1) * (f.numPieces - 1)
    rw [← Nat.card_coe_set_eq, hcard, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_coe_set_eq, ih, pow_succ']
    ring

/-- `Lemma \ref{TECH}` (`main.tex:1207-1209`): if `f` is piecewise strictly monotone with dense
branch images and `Disjoint ((f^[j]) ⁻¹' f.boundarySet) f.boundarySet` for all `j ≥ 1`, then
`(f.iterBoundarySet n).ncard = f.numPieces ^ n - 1` for every `n : ℕ`. -/
theorem IsPiecewiseStrictMono.ncard_iterBoundarySet_eq_pow_sub_one {a b : ℝ} {hab : a < b}
    {f : PcMap hab} (hf : IsPiecewiseStrictMono f)
    (hsurj : ∀ i : Fin f.numPieces, closure (f '' f.pieces i) = Set.univ)
    (hno : ∀ j : ℕ, 1 ≤ j → Disjoint ((f^[j]) ⁻¹' f.boundarySet) f.boundarySet) (n : ℕ) :
    (f.iterBoundarySet n).ncard = f.numPieces ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [f.iterBoundarySet_succ]
    have hdisj : Disjoint (f.iterBoundarySet k) ((f^[k]) ⁻¹' f.boundarySet) := by
      refine Set.disjoint_left.mpr fun x hxk hxpre ↦ ?_
      rcases f.mem_iterBoundarySet_iff.mp hxk with ⟨j, hj, hjbd⟩
      have hge : 1 ≤ k - j := by omega
      have hfk : (f^[k - j]) (f^[j] x) ∈ f.boundarySet := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj.le]
        exact hxpre
      exact Set.disjoint_left.mp (hno (k - j) hge) hfk hjbd
    rw [Set.ncard_union_eq hdisj (f.finite_iterBoundarySet k)
        (f.finite_preimage_iterate_set f.finite_boundarySet k),
      ih, ncard_preimage_iterate_boundarySet hf hsurj hno k]
    have hN : 1 ≤ f.numPieces := f.one_le_numPieces
    have hpow : 1 ≤ f.numPieces ^ k := Nat.one_le_pow k _ hN
    have hmul : f.numPieces ^ k * (f.numPieces - 1) + f.numPieces ^ k = f.numPieces ^ (k + 1) := by
      calc
        f.numPieces ^ k * (f.numPieces - 1) + f.numPieces ^ k
            = f.numPieces ^ k * ((f.numPieces - 1) + 1) := by ring
        _ = f.numPieces ^ k * f.numPieces := by rw [Nat.sub_add_cancel hN]
        _ = f.numPieces ^ (k + 1) := (pow_succ _ _).symm
    omega

end TechCounting

section LeqUnoAndFinalTheorem

private noncomputable def midIcc' {a b : ℝ} (x y : Set.Icc a b) : Set.Icc a b :=
  ⟨((x : ℝ) + y) / 2, ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩⟩

private lemma lt_midIcc' {a b : ℝ} {x y : Set.Icc a b} (hxy : x < y) : x < midIcc' x y :=
  Subtype.coe_lt_coe.mp (by dsimp [midIcc']; linarith [Subtype.coe_lt_coe.mpr hxy])

private lemma midIcc'_lt {a b : ℝ} {x y : Set.Icc a b} (hxy : x < y) : midIcc' x y < y :=
  Subtype.coe_lt_coe.mp (by dsimp [midIcc']; linarith [Subtype.coe_lt_coe.mpr hxy])

/-- `Lemma \ref{LEQ.UNO}` (`main.tex:1230-1235`): for every piecewise strictly monotone `PcMap`
`f` and `n ≥ 1`, `|ℵ_{X̃}(𝒟^n) - #(Δ_f^n)| ≤ 1`. -/
theorem IsPiecewiseStrictMono.abs_subcoverMincard_sub_ncard_iterBoundarySet_le_one
    {a b : ℝ} {hab : a < b} {f : PcMap hab} (hf : IsPiecewiseStrictMono f)
    {n : ℕ} (hn : 1 ≤ n) :
    |((Dynamics.subcoverMincard (Set.univ ∩ f.regularPoints)
        (pcDynCover f f.boundarySet f.naturalCover n)).toNat : ℤ) -
        ((f.iterBoundarySet n).ncard : ℤ)| ≤ 1 := by
  classical
  let 𝒟n := pcDynCover f f.boundarySet f.naturalCover n
  have hfin : 𝒟n.Finite := finite_pcDynCover_naturalCover f n
  let 𝒰 : Finset (Set (Set.Icc a b)) := hfin.toFinset
  have h𝒰ne : 𝒰.Nonempty := by
    obtain ⟨x, hxreg⟩ := f.nonempty_regularPoints
    have hx_compl : x ∈ (f.iterBoundarySet n)ᶜ := fun hbd ↦ by
      rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨j, _, h⟩
      exact f.mem_regularPoints_iff.mp hxreg j h
    rw [← sUnion_pcDynCover_naturalCover f hn] at hx_compl
    obtain ⟨E, hE, _⟩ := Set.mem_sUnion.mp hx_compl
    exact ⟨E, hfin.mem_toFinset.mpr hE⟩
  have h𝒰open : ∀ U ∈ 𝒰, IsOpen U := fun U hU ↦
    isOpen_mem_pcDynCover_naturalCover f hn (hfin.mem_toFinset.mp hU)
  have h𝒰nonempty : ∀ U ∈ 𝒰, U.Nonempty := fun U hU ↦
    ((mem_pcDynCover_naturalCover_iff f hn).mp (hfin.mem_toFinset.mp hU)).1
  have h𝒰ord : ∀ U ∈ 𝒰, U.OrdConnected := fun U hU ↦
    hf.ordConnected_mem_pcDynCover_naturalCover hn (hfin.mem_toFinset.mp hU)
  have h𝒰disj : (𝒰 : Set (Set (Set.Icc a b))).PairwiseDisjoint _root_.id := fun U hU V hV hUV ↦
    pairwiseDisjoint_pcDynCover_naturalCover f hn
      (hfin.mem_toFinset.mp (Finset.mem_coe.mp hU))
      (hfin.mem_toFinset.mp (Finset.mem_coe.mp hV)) hUV
  have h𝒰cov : (⋃ U ∈ 𝒰, closure U) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hsub : f.regularPoints ⊆ ⋃ U ∈ 𝒰, U := fun y hy ↦ by
      have hy_compl : y ∈ (f.iterBoundarySet n)ᶜ := fun hbd ↦ by
        rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨j, _, h⟩
        exact f.mem_regularPoints_iff.mp hy j h
      rw [← sUnion_pcDynCover_naturalCover f hn] at hy_compl
      obtain ⟨U, hU, hyU⟩ := Set.mem_sUnion.mp hy_compl
      exact Set.mem_iUnion₂.mpr ⟨U, hfin.mem_toFinset.mpr hU, hyU⟩
    have hclosed : IsClosed (⋃ U ∈ 𝒰, closure U) :=
      𝒰.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hcl_sub : f.regularPoints ⊆ ⋃ U ∈ 𝒰, closure U := fun y hy ↦ by
      obtain ⟨U, hU, hyU⟩ := Set.mem_iUnion₂.mp (hsub hy)
      exact Set.mem_iUnion₂.mpr ⟨U, hU, subset_closure hyU⟩
    exact hclosed.closure_subset_iff.mpr hcl_sub
      (f.dense_regularPoints.closure_eq.symm ▸ Set.mem_univ x)
  obtain ⟨M, s, e, hMeq, hM, hs, hesub⟩ :=
    exists_subdiv_of_pairwiseDisjoint_isOpen_ordConnected h𝒰ne h𝒰open h𝒰nonempty h𝒰ord h𝒰disj h𝒰cov
  have hbd_sub : f.iterBoundarySet n ⊆ Set.range s := fun x hx ↦ by
    by_contra hnot
    have hx_univ : x ∈ ⋃ i : Fin M, Set.Icc (s i.castSucc) (s i.succ) := by
      rw [hs.isIntervalSubdivision.iUnion_Icc_castSucc_succ hM]
      exact ⟨PcMap.leftEnd_le (hab := hab) x, PcMap.le_rightEnd (hab := hab) x⟩
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_univ
    have hxIoo : x ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
      ⟨lt_of_le_of_ne hxi.1 (fun h ↦ hnot ⟨i.castSucc, h⟩),
       lt_of_le_of_ne hxi.2 (fun h ↦ hnot ⟨i.succ, h.symm⟩)⟩
    have hxU : x ∈ (e i).1 := hesub i hxIoo
    have hxcompl : x ∈ (f.iterBoundarySet n)ᶜ := by
      rw [← sUnion_pcDynCover_naturalCover f hn]
      exact Set.mem_sUnion.mpr ⟨(e i).1, hfin.mem_toFinset.mp (e i).2, hxU⟩
    exact hxcompl hx
  have hrange_sub : Set.range s \
      ({PcMap.leftEnd (hab := hab), PcMap.rightEnd (hab := hab)} : Set (Set.Icc a b)) ⊆
      f.iterBoundarySet n := by
    rintro x ⟨⟨k, rfl⟩, hx_ends⟩
    have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦
      hx_ends (Or.inl ((Fin.ext h : k = 0) ▸ hs.isIntervalSubdivision.apply_zero))
    have hkM : k.1 < M := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) fun h ↦
      hx_ends (Or.inr ((Fin.ext h : k = Fin.last M) ▸ hs.isIntervalSubdivision.apply_last))
    by_contra hxnot
    have hx_sU : s k ∈ ⋃₀ 𝒟n := (sUnion_pcDynCover_naturalCover f hn).symm ▸ hxnot
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp hx_sU
    rcases Metric.isOpen_iff.mp (isOpen_mem_pcDynCover_naturalCover f hn hU) (s k) hxU with
      ⟨ε, hε, hball⟩
    let iL : Fin M := ⟨k.1 - 1, by omega⟩
    let iR : Fin M := ⟨k.1, hkM⟩
    have hiL_succ : iL.succ = k := Fin.ext (by dsimp [iL]; omega)
    have hltL : s iL.castSucc < s k := hiL_succ ▸ hs.apply_castSucc_lt_succ iL
    have hltR : s k < s iR.succ := hs.apply_castSucc_lt_succ iR
    let lo1 : Set.Icc a b := ⟨max (s iL.castSucc : ℝ) ((s k : ℝ) - ε / 2),
      ⟨le_max_of_le_left (s iL.castSucc).2.1, max_le (s iL.castSucc).2.2 (by linarith [(s k).2.2])⟩⟩
    have hlo1_lt : lo1 < s k :=
      Subtype.coe_lt_coe.mp (max_lt (Subtype.coe_lt_coe.mpr hltL) (by linarith))
    let y1 := midIcc' lo1 (s k)
    have hy1_Ioo : y1 ∈ Set.Ioo (s iL.castSucc) (s iL.succ) := by
      have h1 : s iL.castSucc ≤ lo1 := Subtype.coe_le_coe.mp (le_max_left _ _)
      exact ⟨h1.trans_lt (lt_midIcc' hlo1_lt), hiL_succ ▸ midIcc'_lt hlo1_lt⟩
    have hy1_ball : y1 ∈ Metric.ball (s k) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (s k : ℝ) - ε / 2 ≤ lo1 := le_max_right _ _
      have h2 : (lo1 : ℝ) < y1 := Subtype.coe_lt_coe.mpr (lt_midIcc' hlo1_lt)
      have h3 : (y1 : ℝ) < s k := Subtype.coe_lt_coe.mpr (midIcc'_lt hlo1_lt)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    let hi2 : Set.Icc a b := ⟨min (s iR.succ : ℝ) ((s k : ℝ) + ε / 2),
      ⟨le_min (s iR.succ).2.1 (by linarith [(s k).2.1]), min_le_of_left_le (s iR.succ).2.2⟩⟩
    have hlt_hi2 : s k < hi2 :=
      Subtype.coe_lt_coe.mp (lt_min (Subtype.coe_lt_coe.mpr hltR) (by linarith))
    let y2 := midIcc' (s k) hi2
    have hy2_Ioo : y2 ∈ Set.Ioo (s iR.castSucc) (s iR.succ) := by
      have h2 : hi2 ≤ s iR.succ := Subtype.coe_le_coe.mp (min_le_left _ _)
      exact ⟨lt_midIcc' hlt_hi2, (midIcc'_lt hlt_hi2).trans_le h2⟩
    have hy2_ball : y2 ∈ Metric.ball (s k) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (y2 : ℝ) < hi2 := Subtype.coe_lt_coe.mpr (midIcc'_lt hlt_hi2)
      have h2 : (hi2 : ℝ) ≤ (s k : ℝ) + ε / 2 := min_le_right _ _
      have h3 : (s k : ℝ) < y2 := Subtype.coe_lt_coe.mpr (lt_midIcc' hlt_hi2)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have heL_eq : (e iL).1 = U := by
      by_contra hne
      exact Set.disjoint_left.mp (h𝒰disj (e iL).2 (hfin.mem_toFinset.mpr hU) hne)
        (hesub iL hy1_Ioo) (hball hy1_ball)
    have heR_eq : (e iR).1 = U := by
      by_contra hne
      exact Set.disjoint_left.mp (h𝒰disj (e iR).2 (hfin.mem_toFinset.mpr hU) hne)
        (hesub iR hy2_Ioo) (hball hy2_ball)
    have hiLR : iL = iR := e.injective (Subtype.ext (heL_eq.trans heR_eq.symm))
    have hval : iL.1 = iR.1 := congrArg Fin.val hiLR
    dsimp [iL, iR] at hval
    omega
  have hcard_range : (Set.range s).ncard = M + 1 := by
    rw [Set.ncard_range_of_injective hs.strictMono.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hle1 : (f.iterBoundarySet n).ncard ≤ M + 1 :=
    (Set.ncard_le_ncard hbd_sub (Set.finite_range s)).trans_eq hcard_range
  have hle2 : M ≤ (f.iterBoundarySet n).ncard + 1 := by
    have h1 : M + 1 ≤
        (Set.range s \ ({PcMap.leftEnd (hab := hab), PcMap.rightEnd (hab := hab)} :
          Set (Set.Icc a b))).ncard +
        ({PcMap.leftEnd (hab := hab), PcMap.rightEnd (hab := hab)} : Set (Set.Icc a b)).ncard :=
      calc
        M + 1 = (Set.range s).ncard := hcard_range.symm
        _ ≤ ((Set.range s \ ({PcMap.leftEnd (hab := hab),
                  PcMap.rightEnd (hab := hab)} : Set (Set.Icc a b))) ∪
                {PcMap.leftEnd (hab := hab), PcMap.rightEnd (hab := hab)}).ncard :=
          Set.ncard_le_ncard (Set.subset_sdiff_union _ _)
            (((Set.finite_range s).sdiff).union (Set.toFinite _))
        _ ≤ (Set.range s \ ({PcMap.leftEnd (hab := hab),
                PcMap.rightEnd (hab := hab)} : Set (Set.Icc a b))).ncard +
              ({PcMap.leftEnd (hab := hab), PcMap.rightEnd (hab := hab)} :
                Set (Set.Icc a b)).ncard :=
          Set.ncard_union_le _ _
    have h2 : (Set.range s \ ({PcMap.leftEnd (hab := hab),
        PcMap.rightEnd (hab := hab)} : Set (Set.Icc a b))).ncard ≤
        (f.iterBoundarySet n).ncard :=
      Set.ncard_le_ncard hrange_sub (f.finite_iterBoundarySet n)
    have h3 : ({PcMap.leftEnd (hab := hab),
        PcMap.rightEnd (hab := hab)} : Set (Set.Icc a b)).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by simp)
    omega
  have hsub_eq : (Dynamics.subcoverMincard (Set.univ ∩ f.regularPoints) 𝒟n).toNat = M := by
    rw [(subcoverMincard_pcDynCover_naturalCover f hn).1, ENat.toNat_natCast, hMeq,
      ← Set.ncard_eq_toFinset_card 𝒟n hfin]
  rw [hsub_eq]
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- `Theorem \ref{FINAL.THEOREM}` (`main.tex:1239-1241`): if `f` is piecewise strictly monotone
and every continuity piece has dense image (`closure (f '' f.pieces i) = Set.univ`), then
`pcEntropy f Set.univ = ((Real.log (f.numPieces : ℝ) : ℝ) : EReal)`. -/
theorem IsPiecewiseStrictMono.pcEntropy_eq_log_numPieces {a b : ℝ} {hab : a < b}
    {f : PcMap hab} (hf : IsPiecewiseStrictMono f)
    (hsurj : ∀ i : Fin f.numPieces, closure (f '' f.pieces i) = Set.univ) :
    pcEntropy f Set.univ = ((Real.log (f.numPieces : ℝ) : ℝ) : EReal) := by
  by_cases hN1 : f.numPieces = 1
  · have hcov0 : pcCoverEntropy f Set.univ f.naturalCover = 0 := by
      have hne_f : (Set.univ ∩ regularPointsOf f f.boundarySet).Nonempty := by
        simpa [f.regularPoints_eq] using f.nonempty_regularPoints
      have hmap_f : MapsTo f (Set.univ ∩ regularPointsOf f f.boundarySet)
          (Set.univ ∩ regularPointsOf f f.boundarySet) := by
        simpa using mapsTo_regularPointsOf f f.boundarySet
      have hnat_one := (subcoverMincard_pcDynCover_naturalCover f le_rfl).1
      rw [pcDynCover_one, f.pcSdiff_naturalCover_boundarySet, f.regularPoints_eq] at hnat_one
      have hnat_fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
          f.naturalCover < ⊤ := hnat_one ▸ WithTop.coe_lt_top _
      rw [pcCoverEntropy_def]
      refine tendsto_nhds_unique (tendsto_coverEntropyOf hne_f hmap_f hnat_fin) ?_
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hcard_n := (subcoverMincard_pcDynCover_naturalCover f hn).1
      rw [f.regularPoints_eq] at hcard_n
      let 𝒟n := pcDynCover f f.boundarySet f.naturalCover n
      have hncard_le : 𝒟n.ncard ≤ 1 := by
        let φ : (Fin n → Fin f.numPieces) → Set (Set.Icc a b) :=
          fun p ↦ ⋂ j : Fin n, (f^[j.1]) ⁻¹' f.pieces (p j)
        have hsub : 𝒟n ⊆ Set.range φ := fun E hE ↦ by
          obtain ⟨_, p, rfl⟩ := (mem_pcDynCover_naturalCover_iff f hn).mp hE
          exact ⟨p, rfl⟩
        calc
          𝒟n.ncard ≤ (Set.range φ).ncard := Set.ncard_le_ncard hsub (Set.finite_range φ)
          _ = (φ '' Set.univ).ncard := by rw [Set.image_univ]
          _ ≤ (Set.univ : Set (Fin n → Fin f.numPieces)).ncard :=
            Set.ncard_image_le (Set.toFinite _)
          _ = Fintype.card (Fin n → Fin f.numPieces) := by
            rw [Set.ncard_univ, Nat.card_eq_fintype_card]
          _ = 1 := by simp [hN1]
      have hncard_eq : 𝒟n.ncard = 1 :=
        le_antisymm hncard_le (subcoverMincard_pcDynCover_naturalCover f hn).2
      dsimp only
      rw [hcard_n, ENat.toNat_natCast, hncard_eq]
      simp
    rw [hf.pcEntropy_eq_pcCoverEntropy_naturalCover, hcov0, hN1, Nat.cast_one, Real.log_one]
  · classical
    have hN2 : 2 ≤ f.numPieces := by have := f.one_le_numPieces; omega
    obtain ⟨x₀, hx₀⟩ := f.nonempty_regularPoints
    let gFun : Set.Icc a b → Set.Icc a b := fun x ↦ if x ∈ f.boundarySet then x₀ else f x
    have hg_off : ∀ x ∉ f.boundarySet, gFun x = f x := fun x hx ↦ by
      simp only [gFun, hx, ↓reduceIte]
    have hpieces_disj : ∀ i : Fin f.numPieces, Disjoint (f.pieces i) f.boundarySet := fun i ↦
      Set.disjoint_left.mpr fun x hxi hbd ↦
        (f.mem_iUnion_pieces_iff.mp (Set.mem_iUnion.mpr ⟨i, hxi⟩)) hbd
    have hg_eq_piece : ∀ i : Fin f.numPieces, ∀ x ∈ f.pieces i, gFun x = f x := fun i x hx ↦
      hg_off x ((hpieces_disj i).notMem_of_mem_left hx)
    let g : PcMap hab := {
      toFun := gFun
      numPieces := f.numPieces
      one_le_numPieces := f.one_le_numPieces
      pieces := f.pieces
      isOpen_piece := f.isOpen_piece
      nonempty_piece := f.nonempty_piece
      ordConnected_piece := f.ordConnected_piece
      pairwise_disjoint := f.pairwise_disjoint
      iUnion_closure_eq_univ := f.iUnion_closure_eq_univ
      continuousOn_piece := fun i ↦ (f.continuousOn_piece i).congr (hg_eq_piece i)
      finite_crit := fun i ↦ by
        refine (f.finite_crit i).subset fun x hx ↦ ?_
        rcases isCriticalPoint_iff.mp hx with ⟨hxi, hnot⟩
        refine isCriticalPoint_iff.mpr ⟨hxi, fun ⟨hc, V, hV, hinj⟩ ↦ hnot ⟨?_, ?_⟩⟩
        · exact hc.congr (Filter.eventually_of_mem ((f.isOpen_piece i).mem_nhds hxi)
            fun y hy ↦ (hg_eq_piece i y hy).symm)
        · refine ⟨V ∩ f.pieces i, Filter.inter_mem hV ((f.isOpen_piece i).mem_nhds hxi), ?_⟩
          intro u hu v hv huv
          rw [hg_eq_piece i u hu.2, hg_eq_piece i v hv.2] at huv
          exact hinj ⟨hu.1.1, hu.2⟩ ⟨hv.1.1, hv.2⟩ huv
      sorted := f.sorted
      continuousAt_bot := by
        let i0 : Fin f.numPieces := ⟨0, f.one_le_numPieces⟩
        exact f.continuousAt_bot.congr (Filter.eventually_of_mem
          ((f.isOpen_piece i0).mem_nhds f.bot_mem_piece_zero) fun y hy ↦
          (hg_eq_piece i0 y hy).symm)
      continuousAt_top := by
        let iL : Fin f.numPieces := ⟨f.numPieces - 1, Nat.sub_lt f.one_le_numPieces zero_lt_one⟩
        exact f.continuousAt_top.congr (Filter.eventually_of_mem
          ((f.isOpen_piece iL).mem_nhds f.top_mem_piece_last) fun y hy ↦
          (hg_eq_piece iL y hy).symm)
      bot_mem_piece_zero := f.bot_mem_piece_zero
      top_mem_piece_last := f.top_mem_piece_last }
    have hbd_eq : g.boundarySet = f.boundarySet := by
      ext x; simp [PcMap.mem_boundarySet_iff, g]
    have hg_strict : IsPiecewiseStrictMono g := isPiecewiseStrictMono_iff.mpr fun i ↦ by
      rcases isPiecewiseStrictMono_iff.mp hf i with hm | ha
      · exact Or.inl fun x hx y hy hxy ↦ by
          change gFun x < gFun y
          rw [hg_eq_piece i x hx, hg_eq_piece i y hy]
          exact hm hx hy hxy
      · exact Or.inr fun x hx y hy hxy ↦ by
          change gFun y < gFun x
          rw [hg_eq_piece i x hx, hg_eq_piece i y hy]
          exact ha hx hy hxy
    have hg_surj : ∀ i : Fin g.numPieces, closure (g '' g.pieces i) = Set.univ := fun i ↦ by
      have himg : g '' g.pieces i = f '' f.pieces i :=
        Set.image_congr fun x hx ↦ hg_eq_piece i x hx
      rw [himg]
      exact hsurj i
    have hg_iter_x0 : ∀ m : ℕ, g^[m] x₀ = f^[m] x₀ := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact hg_off _ (f.mem_regularPoints_iff.mp hx₀ m)
    have hg_no : ∀ j : ℕ, 1 ≤ j → Disjoint ((g^[j]) ⁻¹' g.boundarySet) g.boundarySet := by
      intro j hj
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
      refine Set.disjoint_right.mpr fun d hd hpre ↦ ?_
      rw [Set.mem_preimage, hbd_eq, Function.iterate_succ_apply] at hpre
      have hgd : g d = x₀ := by
        change gFun d = x₀
        simp only [gFun, hbd_eq ▸ hd, ↓reduceIte]
      rw [hgd, hg_iter_x0 m] at hpre
      exact f.mem_regularPoints_iff.mp hx₀ m hpre
    have hcov_g : pcCoverEntropy g Set.univ g.naturalCover = Real.log (f.numPieces : ℝ) := by
      have hne_g : (Set.univ ∩ regularPointsOf g g.boundarySet).Nonempty := by
        simpa [g.regularPoints_eq] using g.nonempty_regularPoints
      have hmap_g : MapsTo g (Set.univ ∩ regularPointsOf g g.boundarySet)
          (Set.univ ∩ regularPointsOf g g.boundarySet) := by
        simpa using mapsTo_regularPointsOf g g.boundarySet
      have hnat_one := (subcoverMincard_pcDynCover_naturalCover g le_rfl).1
      rw [pcDynCover_one, g.pcSdiff_naturalCover_boundarySet, g.regularPoints_eq] at hnat_one
      have hnat_fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
          g.naturalCover < ⊤ := hnat_one ▸ WithTop.coe_lt_top _
      rw [pcCoverEntropy_def]
      have htend_g := tendsto_coverEntropyOf hne_g hmap_g hnat_fin
      have hlow_lim : Tendsto (fun n : ℕ ↦
          Real.log (f.numPieces : ℝ) - Real.log 2 / (n : ℝ)) atTop
          (𝓝 (Real.log (f.numPieces : ℝ))) := by
        have h0 : Tendsto (fun n : ℕ ↦
            Real.log (f.numPieces : ℝ) - Real.log 2 / (n : ℝ)) atTop
            (𝓝 (Real.log (f.numPieces : ℝ) - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa only [sub_zero] using h0
      have hlow : Real.log (f.numPieces : ℝ) ≤
          coverEntropyOf g g.boundarySet Set.univ g.naturalCover := by
        refine le_of_tendsto_of_tendsto hlow_lim htend_g (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
        have hn1 : 1 ≤ n := by omega
        have hbd_n := hg_strict.ncard_iterBoundarySet_eq_pow_sub_one hg_surj hg_no n
        have huno := hg_strict.abs_subcoverMincard_sub_ncard_iterBoundarySet_le_one hn1
        rw [g.regularPoints_eq] at huno
        let m_n := (Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
          (pcDynCover g g.boundarySet g.naturalCover n)).toNat
        have h4 : 4 ≤ f.numPieces ^ n := calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
          _ ≤ f.numPieces ^ n := Nat.pow_le_pow_left hN2 n
        have hm_ge : f.numPieces ^ n - 2 ≤ m_n := by
          have h1 : -1 ≤ (m_n : ℤ) - ((g.iterBoundarySet n).ncard : ℤ) := (abs_le.mp huno).1
          have hNg : g.numPieces = f.numPieces := rfl
          rw [hbd_n, hNg] at h1
          omega
        have hm_real : (f.numPieces : ℝ) ^ n / 2 ≤ (m_n : ℝ) := by
          have hsub_le : (f.numPieces : ℝ) ^ n / 2 ≤ ((f.numPieces ^ n - 2 : ℕ) : ℝ) := by
            have h4R : (4 : ℝ) ≤ (f.numPieces : ℝ) ^ n := by exact_mod_cast h4
            rw [Nat.cast_sub (by omega : 2 ≤ f.numPieces ^ n)]
            push_cast
            linarith
          have hmR : ((f.numPieces ^ n - 2 : ℕ) : ℝ) ≤ (m_n : ℝ) := by exact_mod_cast hm_ge
          exact hsub_le.trans hmR
        have hNpos : (0 : ℝ) < (f.numPieces : ℝ) := Nat.cast_pos.mpr f.one_le_numPieces
        have hdiv_pos : (0 : ℝ) < (f.numPieces : ℝ) ^ n / 2 := by positivity
        have hlog : (n : ℝ) * Real.log (f.numPieces : ℝ) - Real.log 2 ≤ Real.log (m_n : ℝ) := by
          have h1 := Real.log_le_log hdiv_pos hm_real
          rw [Real.log_div (pow_ne_zero n hNpos.ne') two_ne_zero, Real.log_pow] at h1
          exact h1
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hdiv := div_le_div_of_nonneg_right hlog hnpos.le
        refine le_trans ?_ hdiv
        rw [sub_div]
        have heq : (n : ℝ) * Real.log (f.numPieces : ℝ) / (n : ℝ) = Real.log (f.numPieces : ℝ) := by
          field_simp [hnpos.ne']
        rw [heq]
      have hhigh : coverEntropyOf g g.boundarySet Set.univ g.naturalCover ≤
          Real.log (f.numPieces : ℝ) := by
        refine le_of_tendsto htend_g (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
        have hn1 : 1 ≤ n := by omega
        have hbd_n := hg_strict.ncard_iterBoundarySet_eq_pow_sub_one hg_surj hg_no n
        have huno := hg_strict.abs_subcoverMincard_sub_ncard_iterBoundarySet_le_one hn1
        rw [g.regularPoints_eq] at huno
        let m_n := (Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
          (pcDynCover g g.boundarySet g.naturalCover n)).toNat
        have hm_pos : (0 : ℝ) < (m_n : ℝ) := by
          have hcard_n := (subcoverMincard_pcDynCover_naturalCover g hn1).1
          rw [g.regularPoints_eq] at hcard_n
          change 0 < ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
            (pcDynCover g g.boundarySet g.naturalCover n)).toNat : ℝ)
          rw [hcard_n, ENat.toNat_natCast]
          exact Nat.cast_pos.mpr (subcoverMincard_pcDynCover_naturalCover g hn1).2
        have hm_le : m_n ≤ f.numPieces ^ n := by
          have h2 : (m_n : ℤ) - ((g.iterBoundarySet n).ncard : ℤ) ≤ 1 := (abs_le.mp huno).2
          have hNg : g.numPieces = f.numPieces := rfl
          rw [hbd_n, hNg] at h2
          have hpow1 : 1 ≤ f.numPieces ^ n := Nat.one_le_pow n _ f.one_le_numPieces
          omega
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hlog : Real.log (m_n : ℝ) ≤ (n : ℝ) * Real.log (f.numPieces : ℝ) := by
          have h1 := Real.log_le_log hm_pos (Nat.cast_le.mpr hm_le)
          push_cast at h1
          rwa [Real.log_pow] at h1
        exact (div_le_iff₀ hnpos).mpr (by rw [mul_comm]; exact hlog)
      exact le_antisymm hhigh hlow
    have hfg_off : ∀ x ∉ f.boundarySet, f x = g x := fun x hx ↦ (hg_off x hx).symm
    rw [pcEntropy_congr_sdiff_boundarySet (f := f) (g := g) hbd_eq.symm hfg_off Set.univ,
      hg_strict.pcEntropy_eq_pcCoverEntropy_naturalCover, hcov_g]

end LeqUnoAndFinalTheorem

section Main3Case1Erratum

private noncomputable def main3CounterexampleFun (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then (3 / 4) * x
  else if x ≤ 2 / 3 then 3 / 8 - (3 / 8) * x
  else (21 / 8) * x - 13 / 8

private lemma continuous_main3CounterexampleFun : Continuous main3CounterexampleFun := by
  have h1 : Continuous (fun x : ℝ ↦
      if x ≤ 2 / 3 then 3 / 8 - (3 / 8) * x else (21 / 8) * x - 13 / 8) :=
    continuous_if_le continuous_id continuous_const
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      fun x hx ↦ by rw [hx]; norm_num
  exact continuous_if_le continuous_id continuous_const
    (continuous_const.mul continuous_id).continuousOn h1.continuousOn
    fun x hx ↦ by rw [hx]; norm_num

private lemma main3CounterexampleFun_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    main3CounterexampleFun x ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [main3CounterexampleFun]
  split_ifs with h1 h2
  · exact ⟨by linarith [hx.1], by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith [hx.2]⟩

/-- Explicit Case-1 counterexample (`main.tex:203-205`): a continuous single-piece pc-map
(`numPieces = 1`) on `[0, 1]` satisfying `f([0, 1]) = [0, 1]` and `monotonePieceCount = 3`
whose topological entropy is `0 ≠ Real.log 3`. -/
noncomputable def main3Counterexample : PcMap (zero_lt_one' ℝ) where
  toFun x := ⟨main3CounterexampleFun x.1, main3CounterexampleFun_mem_Icc x.2⟩
  numPieces := 1
  one_le_numPieces := le_rfl
  pieces _ := Set.univ
  isOpen_piece _ := isOpen_univ
  nonempty_piece _ := ⟨⟨0, by norm_num⟩, Set.mem_univ _⟩
  ordConnected_piece _ := Set.ordConnected_univ
  pairwise_disjoint i j hij := absurd (Subsingleton.elim i j) hij
  iUnion_closure_eq_univ := by ext; simp
  continuousOn_piece _ :=
    ((continuous_main3CounterexampleFun.comp continuous_subtype_val).subtype_mk _).continuousOn
  finite_crit _ := by
    let S : Set (Set.Icc (0 : ℝ) 1) := {⟨1 / 3, by norm_num⟩, ⟨2 / 3, by norm_num⟩}
    refine (Set.toFinite S).subset fun x hx ↦ ?_
    rcases isCriticalPoint_iff.mp hx with ⟨_, hnot⟩
    by_contra hxS
    have hx1 : (x : ℝ) ≠ 1 / 3 := fun h ↦ hxS (Or.inl (Subtype.ext h))
    have hx2 : (x : ℝ) ≠ 2 / 3 := fun h ↦ hxS (Or.inr (Subtype.ext h))
    have hcont : Continuous (fun y : Set.Icc (0 : ℝ) 1 ↦
        (⟨main3CounterexampleFun y.1, main3CounterexampleFun_mem_Icc y.2⟩ : Set.Icc (0 : ℝ) 1)) :=
      (continuous_main3CounterexampleFun.comp continuous_subtype_val).subtype_mk _
    rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
    · let V : Set (Set.Icc (0 : ℝ) 1) := {y | (y : ℝ) < 1 / 3}
      have hVo : IsOpen V := isOpen_lt continuous_subtype_val continuous_const
      refine hnot ⟨hcont.continuousAt, V, hVo.mem_nhds hlt1, fun u hu v hv huv ↦ ?_⟩
      have hu1 : (u : ℝ) ≤ 1 / 3 := (show (u : ℝ) < 1 / 3 from hu.1).le
      have hv1 : (v : ℝ) ≤ 1 / 3 := (show (v : ℝ) < 1 / 3 from hv.1).le
      have hval := congrArg Subtype.val huv
      dsimp only [main3CounterexampleFun] at hval
      simp only [hu1, hv1, ↓reduceIte] at hval
      exact Subtype.ext (by linarith)
    · rcases lt_or_gt_of_ne hx2 with hlt2 | hgt2
      · let V : Set (Set.Icc (0 : ℝ) 1) := {y | 1 / 3 < (y : ℝ) ∧ (y : ℝ) < 2 / 3}
        have hVo : IsOpen V :=
          (isOpen_lt continuous_const continuous_subtype_val).inter
            (isOpen_lt continuous_subtype_val continuous_const)
        refine hnot ⟨hcont.continuousAt, V, hVo.mem_nhds ⟨hgt1, hlt2⟩, fun u hu v hv huv ↦ ?_⟩
        have hu1 : ¬ (u : ℝ) ≤ 1 / 3 := not_le.mpr hu.1.1
        have hu2 : (u : ℝ) ≤ 2 / 3 := hu.1.2.le
        have hv1 : ¬ (v : ℝ) ≤ 1 / 3 := not_le.mpr hv.1.1
        have hv2 : (v : ℝ) ≤ 2 / 3 := hv.1.2.le
        have hval := congrArg Subtype.val huv
        dsimp only [main3CounterexampleFun] at hval
        simp only [hu1, hu2, hv1, hv2, ↓reduceIte] at hval
        exact Subtype.ext (by linarith)
      · let V : Set (Set.Icc (0 : ℝ) 1) := {y | 2 / 3 < (y : ℝ)}
        have hVo : IsOpen V := isOpen_lt continuous_const continuous_subtype_val
        refine hnot ⟨hcont.continuousAt, V, hVo.mem_nhds hgt2, fun u hu v hv huv ↦ ?_⟩
        have hu0 : (2 / 3 : ℝ) < (u : ℝ) := hu.1
        have hv0 : (2 / 3 : ℝ) < (v : ℝ) := hv.1
        have hu1 : ¬ (u : ℝ) ≤ 1 / 3 := not_le.mpr (by linarith)
        have hu2 : ¬ (u : ℝ) ≤ 2 / 3 := not_le.mpr hu0
        have hv1 : ¬ (v : ℝ) ≤ 1 / 3 := not_le.mpr (by linarith)
        have hv2 : ¬ (v : ℝ) ≤ 2 / 3 := not_le.mpr hv0
        have hval := congrArg Subtype.val huv
        dsimp only [main3CounterexampleFun] at hval
        simp only [hu1, hu2, hv1, hv2, ↓reduceIte] at hval
        exact Subtype.ext (by linarith)
  sorted := fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij.ne
  continuousAt_bot :=
    ((continuous_main3CounterexampleFun.comp continuous_subtype_val).subtype_mk _).continuousAt
  continuousAt_top :=
    ((continuous_main3CounterexampleFun.comp continuous_subtype_val).subtype_mk _).continuousAt
  bot_mem_piece_zero := Set.mem_univ _
  top_mem_piece_last := Set.mem_univ _

private lemma continuous_main3Counterexample : Continuous main3Counterexample :=
  (continuous_main3CounterexampleFun.comp continuous_subtype_val).subtype_mk _

private lemma boundarySet_main3Counterexample : main3Counterexample.boundarySet = ∅ := by
  have hcard := main3Counterexample.ncard_boundarySet
  change main3Counterexample.boundarySet.ncard = 1 - 1 at hcard
  rw [Nat.sub_self] at hcard
  exact (Set.ncard_eq_zero main3Counterexample.finite_boundarySet).mp hcard

private lemma critSet_main3Counterexample_subset :
    main3Counterexample.critSet ⊆
      ({⟨1 / 3, by norm_num⟩, ⟨2 / 3, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1)) := by
  intro x hx
  rcases main3Counterexample.mem_critSet_iff.mp hx with ⟨_, hcrit⟩
  rcases isCriticalPoint_iff.mp hcrit with ⟨_, hnot⟩
  by_contra hxS
  have hx1 : (x : ℝ) ≠ 1 / 3 := fun h ↦ hxS (Or.inl (Subtype.ext h))
  have hx2 : (x : ℝ) ≠ 2 / 3 := fun h ↦ hxS (Or.inr (Subtype.ext h))
  have hcont := continuous_main3Counterexample.continuousAt (x := x)
  rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
  · refine hnot ⟨hcont, {y | (y : ℝ) < 1 / 3},
        (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hlt1,
        fun u hu v hv huv ↦ ?_⟩
    have hu1 : (u : ℝ) ≤ 1 / 3 := (show (u : ℝ) < 1 / 3 from hu.1).le
    have hv1 : (v : ℝ) ≤ 1 / 3 := (show (v : ℝ) < 1 / 3 from hv.1).le
    have hval := congrArg Subtype.val huv
    change main3CounterexampleFun u.1 = main3CounterexampleFun v.1 at hval
    dsimp only [main3CounterexampleFun] at hval
    simp only [hu1, hv1, ↓reduceIte] at hval
    exact Subtype.ext (by linarith)
  · rcases lt_or_gt_of_ne hx2 with hlt2 | hgt2
    · refine hnot ⟨hcont, {y | 1 / 3 < (y : ℝ) ∧ (y : ℝ) < 2 / 3},
          ((isOpen_lt continuous_const continuous_subtype_val).inter
            (isOpen_lt continuous_subtype_val continuous_const)).mem_nhds ⟨hgt1, hlt2⟩,
          fun u hu v hv huv ↦ ?_⟩
      have hu1 : ¬ (u : ℝ) ≤ 1 / 3 := not_le.mpr hu.1.1
      have hu2 : (u : ℝ) ≤ 2 / 3 := hu.1.2.le
      have hv1 : ¬ (v : ℝ) ≤ 1 / 3 := not_le.mpr hv.1.1
      have hv2 : (v : ℝ) ≤ 2 / 3 := hv.1.2.le
      have hval := congrArg Subtype.val huv
      change main3CounterexampleFun u.1 = main3CounterexampleFun v.1 at hval
      dsimp only [main3CounterexampleFun] at hval
      simp only [hu1, hu2, hv1, hv2, ↓reduceIte] at hval
      exact Subtype.ext (by linarith)
    · refine hnot ⟨hcont, {y | 2 / 3 < (y : ℝ)},
          (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hgt2,
          fun u hu v hv huv ↦ ?_⟩
      have hu0 : (2 / 3 : ℝ) < (u : ℝ) := hu.1
      have hv0 : (2 / 3 : ℝ) < (v : ℝ) := hv.1
      have hu1 : ¬ (u : ℝ) ≤ 1 / 3 := not_le.mpr (by linarith)
      have hu2 : ¬ (u : ℝ) ≤ 2 / 3 := not_le.mpr hu0
      have hv1 : ¬ (v : ℝ) ≤ 1 / 3 := not_le.mpr (by linarith)
      have hv2 : ¬ (v : ℝ) ≤ 2 / 3 := not_le.mpr hv0
      have hval := congrArg Subtype.val huv
      change main3CounterexampleFun u.1 = main3CounterexampleFun v.1 at hval
      dsimp only [main3CounterexampleFun] at hval
      simp only [hu1, hu2, hv1, hv2, ↓reduceIte] at hval
      exact Subtype.ext (by linarith)

private lemma main3Counterexample_surjective :
    ∀ i : Fin main3Counterexample.numPieces,
      closure (main3Counterexample '' main3Counterexample.pieces i) = Set.univ := fun i ↦ by
  have himg : main3Counterexample '' main3Counterexample.pieces i = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
    change y ∈ main3Counterexample '' Set.univ
    rcases le_or_gt (y : ℝ) (1 / 4) with hy1 | hy2
    · let x : Set.Icc (0 : ℝ) 1 := ⟨(4 / 3) * (y : ℝ), ⟨by linarith [y.2.1], by linarith⟩⟩
      refine ⟨x, Set.mem_univ x, Subtype.ext ?_⟩
      change main3CounterexampleFun x.1 = y.1
      dsimp only [main3CounterexampleFun, x]
      simp only [show (4 / 3) * (y : ℝ) ≤ 1 / 3 by linarith, ↓reduceIte]
      ring
    · let x : Set.Icc (0 : ℝ) 1 :=
        ⟨(8 * (y : ℝ) + 13) / 21, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
      refine ⟨x, Set.mem_univ x, Subtype.ext ?_⟩
      change main3CounterexampleFun x.1 = y.1
      dsimp only [main3CounterexampleFun, x]
      have h1 : ¬ (8 * (y : ℝ) + 13) / 21 ≤ 1 / 3 := by linarith
      have h2 : ¬ (8 * (y : ℝ) + 13) / 21 ≤ 2 / 3 := by linarith
      simp only [h1, h2, ↓reduceIte]
      ring
  rw [himg, closure_univ]

private lemma nhdsNE_neBot_Icc01 (x : Set.Icc (0 : ℝ) 1) : (𝓝[≠] x).NeBot := by
  rw [nhdsWithin_neBot]
  intro U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hsub⟩
  by_cases hx : (x : ℝ) < 1
  · let δ := min (ε / 2) ((1 - (x : ℝ)) / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
    let y : Set.Icc (0 : ℝ) 1 := ⟨(x : ℝ) + δ,
      ⟨by linarith [x.2.1], by linarith [min_le_right (ε / 2) ((1 - (x : ℝ)) / 2)]⟩⟩
    refine ⟨y, hsub ?_, fun h ↦ by linarith [congrArg Subtype.val h]⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith [min_le_left (ε / 2) ((1 - (x : ℝ)) / 2)]⟩
  · have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx)
    let δ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let y : Set.Icc (0 : ℝ) 1 := ⟨(x : ℝ) - δ,
      ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith⟩⟩
    refine ⟨y, hsub ?_, fun h ↦ by linarith [congrArg Subtype.val h]⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [min_le_left (ε / 2) (1 / 2)], by linarith⟩

private lemma monotonePieceCount_main3Counterexample :
    monotonePieceCount (zero_lt_one' ℝ) main3Counterexample = 3 := by
  refine le_antisymm ?_ ?_
  · let s : Fin 4 → Set.Icc (0 : ℝ) 1 :=
      ![⟨0, by norm_num⟩, ⟨1 / 3, by norm_num⟩, ⟨2 / 3, by norm_num⟩, ⟨1, by norm_num⟩]
    have hsMono : StrictMono s := fun i j hij ↦ by
      rw [← Subtype.coe_lt_coe]
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [s] <;> norm_num
    have hsSub : Order.IsStrictIntervalSubdivision s (PcMap.leftEnd (hab := zero_lt_one' ℝ))
        (PcMap.rightEnd (hab := zero_lt_one' ℝ)) :=
      Order.isStrictIntervalSubdivision_iff.mpr ⟨hsMono,
        Subtype.ext (by simp [s]),
        Subtype.ext (by simp [s])⟩
    obtain ⟨part, hpart, hcard⟩ := isMonotonePartition_subdiv_of_Ioo main3Counterexample
      ⟨∅, Set.finite_empty, fun _ _ ↦ continuous_main3Counterexample.continuousAt⟩
      (by norm_num : 1 ≤ 3) hsSub fun i ↦ by
      refine isMonoContExtOn_iff.mpr ⟨main3Counterexample,
        continuous_main3Counterexample.continuousOn, ?_,
        fun x _ ↦ continuous_main3Counterexample.continuousAt.continuousWithinAt⟩
      fin_cases i
      · refine Or.inl fun u hu v hv huv ↦ ?_
        have hu1 : (u : ℝ) ≤ 1 / 3 := (Subtype.coe_lt_coe.mpr hu.2).le
        have hv1 : (v : ℝ) ≤ 1 / 3 := (Subtype.coe_lt_coe.mpr hv.2).le
        change (main3CounterexampleFun u.1 : ℝ) ≤ main3CounterexampleFun v.1
        dsimp only [main3CounterexampleFun]
        simp only [hu1, hv1, ↓reduceIte]
        linarith [Subtype.coe_le_coe.mpr huv]
      · refine Or.inr fun u hu v hv huv ↦ ?_
        have hu1 : ¬ (u : ℝ) ≤ 1 / 3 := not_le.mpr (Subtype.coe_lt_coe.mpr hu.1)
        have hu2 : (u : ℝ) ≤ 2 / 3 := (Subtype.coe_lt_coe.mpr hu.2).le
        have hv1 : ¬ (v : ℝ) ≤ 1 / 3 := not_le.mpr (Subtype.coe_lt_coe.mpr hv.1)
        have hv2 : (v : ℝ) ≤ 2 / 3 := (Subtype.coe_lt_coe.mpr hv.2).le
        change (main3CounterexampleFun v.1 : ℝ) ≤ main3CounterexampleFun u.1
        dsimp only [main3CounterexampleFun]
        simp only [hu1, hu2, hv1, hv2, ↓reduceIte]
        linarith [Subtype.coe_le_coe.mpr huv]
      · refine Or.inl fun u hu v hv huv ↦ ?_
        have hu0 : (2 / 3 : ℝ) < u := Subtype.coe_lt_coe.mpr hu.1
        have hv0 : (2 / 3 : ℝ) < v := Subtype.coe_lt_coe.mpr hv.1
        have hu1 : ¬ (u : ℝ) ≤ 1 / 3 := by linarith
        have hu2 : ¬ (u : ℝ) ≤ 2 / 3 := not_le.mpr hu0
        have hv1 : ¬ (v : ℝ) ≤ 1 / 3 := by linarith
        have hv2 : ¬ (v : ℝ) ≤ 2 / 3 := not_le.mpr hv0
        change (main3CounterexampleFun u.1 : ℝ) ≤ main3CounterexampleFun v.1
        dsimp only [main3CounterexampleFun]
        simp only [hu1, hu2, hv1, hv2, ↓reduceIte]
        linarith [Subtype.coe_le_coe.mpr huv]
    exact (monotonePieceCount_le_of_isMonotonePartition
      (mem_monotonePartitions_iff.mp hpart)).trans_eq hcard
  · obtain ⟨_, part, hpart, hcard⟩ :=
      exists_isMonotonePartition_card_eq (zero_lt_one' ℝ)
        (monotonePartitions_iterate_nonempty main3Counterexample 1)
    rw [mem_monotonePartitions_iff, isMonotonePartition_iff] at hpart
    rw [Function.iterate_one] at hpart hcard
    let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1 / 6, by norm_num⟩
    let p₂ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    let p₃ : Set.Icc (0 : ℝ) 1 := ⟨5 / 6, by norm_num⟩
    obtain ⟨P₁, hP₁, hp1⟩ := Set.mem_iUnion₂.mp (hpart.2.1.symm ▸ Set.mem_univ p₁)
    obtain ⟨P₂, hP₂, hp2⟩ := Set.mem_iUnion₂.mp (hpart.2.1.symm ▸ Set.mem_univ p₂)
    obtain ⟨P₃, hP₃, hp3⟩ := Set.mem_iUnion₂.mp (hpart.2.1.symm ▸ Set.mem_univ p₃)
    have hnot_oneThird : ∀ P ∈ part,
        ¬ (p₁ ∈ P ∧ p₂ ∈ P) ∧ ¬ (p₁ ∈ P ∧ p₃ ∈ P) := by
      have helper : ∀ P ∈ part, ∀ hi : Set.Icc (0 : ℝ) 1, p₂ ≤ hi →
          ¬ (p₁ ∈ P ∧ hi ∈ P) := fun P hP hi hhi ⟨h1, h2⟩ ↦ by
        have hint : Set.Ioo p₁ hi ⊆ interior P :=
          isOpen_Ioo.subset_interior_iff.mpr fun w hw ↦
            (hpart.2.2 P hP).1.out h1 h2 ⟨hw.1.le, hw.2.le⟩
        let q₁ : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num⟩
        let q₂ : Set.Icc (0 : ℝ) 1 := ⟨1 / 3, by norm_num⟩
        let q₃ : Set.Icc (0 : ℝ) 1 := ⟨5 / 12, by norm_num⟩
        have hq1 : q₁ ∈ interior P := hint ⟨Subtype.coe_lt_coe.mp (by norm_num),
          lt_of_lt_of_le (Subtype.coe_lt_coe.mp (by norm_num)) hhi⟩
        have hq2 : q₂ ∈ interior P := hint ⟨Subtype.coe_lt_coe.mp (by norm_num),
          lt_of_lt_of_le (Subtype.coe_lt_coe.mp (by norm_num)) hhi⟩
        have hq3 : q₃ ∈ interior P := hint ⟨Subtype.coe_lt_coe.mp (by norm_num),
          lt_of_lt_of_le (Subtype.coe_lt_coe.mp (by norm_num)) hhi⟩
        obtain ⟨F, _, hFmono, hFlim⟩ := isMonoContExtOn_iff.mp (hpart.2.2 P hP).2.2
        have hFeq : ∀ x ∈ interior P, F x = main3Counterexample x := fun x hx ↦ by
          have := nhdsNE_neBot_Icc01 x
          exact tendsto_nhds_unique (hFlim x hx)
            continuous_main3Counterexample.continuousAt.continuousWithinAt
        have hv1 : (main3Counterexample q₁ : ℝ) = 3 / 16 := by
          change main3CounterexampleFun (1 / 4) = 3 / 16
          norm_num [main3CounterexampleFun]
        have hv2 : (main3Counterexample q₂ : ℝ) = 1 / 4 := by
          change main3CounterexampleFun (1 / 3) = 1 / 4
          norm_num [main3CounterexampleFun]
        have hv3 : (main3Counterexample q₃ : ℝ) = 7 / 32 := by
          change main3CounterexampleFun (5 / 12) = 7 / 32
          norm_num [main3CounterexampleFun]
        rcases hFmono with hm | ha
        · have hle := hm hq2 hq3 (Subtype.coe_le_coe.mp (by norm_num) : q₂ ≤ q₃)
          rw [hFeq q₂ hq2, hFeq q₃ hq3] at hle
          have hle' := Subtype.coe_le_coe.mpr hle
          linarith
        · have hle := ha hq1 hq2 (Subtype.coe_le_coe.mp (by norm_num) : q₁ ≤ q₂)
          rw [hFeq q₁ hq1, hFeq q₂ hq2] at hle
          have hle' := Subtype.coe_le_coe.mpr hle
          linarith
      intro P hP
      exact ⟨helper P hP p₂ le_rfl, helper P hP p₃ (Subtype.coe_le_coe.mp (by norm_num))⟩
    have hnot_twoThird : ∀ P ∈ part, ¬ (p₂ ∈ P ∧ p₃ ∈ P) := fun P hP ⟨h2, h3⟩ ↦ by
      have hint : Set.Ioo p₂ p₃ ⊆ interior P :=
        isOpen_Ioo.subset_interior_iff.mpr fun w hw ↦
          (hpart.2.2 P hP).1.out h2 h3 ⟨hw.1.le, hw.2.le⟩
      let r₁ : Set.Icc (0 : ℝ) 1 := ⟨7 / 12, by norm_num⟩
      let r₂ : Set.Icc (0 : ℝ) 1 := ⟨2 / 3, by norm_num⟩
      let r₃ : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num⟩
      have hr1 : r₁ ∈ interior P :=
        hint ⟨Subtype.coe_lt_coe.mp (by norm_num), Subtype.coe_lt_coe.mp (by norm_num)⟩
      have hr2 : r₂ ∈ interior P :=
        hint ⟨Subtype.coe_lt_coe.mp (by norm_num), Subtype.coe_lt_coe.mp (by norm_num)⟩
      have hr3 : r₃ ∈ interior P :=
        hint ⟨Subtype.coe_lt_coe.mp (by norm_num), Subtype.coe_lt_coe.mp (by norm_num)⟩
      obtain ⟨F, _, hFmono, hFlim⟩ := isMonoContExtOn_iff.mp (hpart.2.2 P hP).2.2
      have hFeq : ∀ x ∈ interior P, F x = main3Counterexample x := fun x hx ↦ by
        have := nhdsNE_neBot_Icc01 x
        exact tendsto_nhds_unique (hFlim x hx)
          continuous_main3Counterexample.continuousAt.continuousWithinAt
      have hv1 : (main3Counterexample r₁ : ℝ) = 5 / 32 := by
        change main3CounterexampleFun (7 / 12) = 5 / 32
        norm_num [main3CounterexampleFun]
      have hv2 : (main3Counterexample r₂ : ℝ) = 1 / 8 := by
        change main3CounterexampleFun (2 / 3) = 1 / 8
        norm_num [main3CounterexampleFun]
      have hv3 : (main3Counterexample r₃ : ℝ) = 11 / 32 := by
        change main3CounterexampleFun (3 / 4) = 11 / 32
        norm_num [main3CounterexampleFun]
      rcases hFmono with hm | ha
      · have hle := hm hr1 hr2 (Subtype.coe_le_coe.mp (by norm_num) : r₁ ≤ r₂)
        rw [hFeq r₁ hr1, hFeq r₂ hr2] at hle
        have hle' := Subtype.coe_le_coe.mpr hle
        linarith
      · have hle := ha hr2 hr3 (Subtype.coe_le_coe.mp (by norm_num) : r₂ ≤ r₃)
        rw [hFeq r₂ hr2, hFeq r₃ hr3] at hle
        have hle' := Subtype.coe_le_coe.mpr hle
        linarith
    have h12 : P₁ ≠ P₂ := fun h ↦ (hnot_oneThird P₁ hP₁).1 ⟨hp1, h ▸ hp2⟩
    have h13 : P₁ ≠ P₃ := fun h ↦ (hnot_oneThird P₁ hP₁).2 ⟨hp1, h ▸ hp3⟩
    have h23 : P₂ ≠ P₃ := fun h ↦ hnot_twoThird P₂ hP₂ ⟨hp2, h ▸ hp3⟩
    have hsub : ({P₁, P₂, P₃} : Finset (Set (Set.Icc (0 : ℝ) 1))) ⊆ part := by
      intro P hP
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl <;> assumption
    have hcard3 : ({P₁, P₂, P₃} : Finset (Set (Set.Icc (0 : ℝ) 1))).card = 3 := by
      simp [h12, h13, h23]
    rw [← hcard]
    exact hcard3 ▸ Finset.card_le_card hsub

private lemma main3Counterexample_le_quarter {x : Set.Icc (0 : ℝ) 1} (hx : (x : ℝ) ≤ 2 / 3) :
    (main3Counterexample x : ℝ) ≤ 1 / 4 := by
  change main3CounterexampleFun x.1 ≤ 1 / 4
  dsimp only [main3CounterexampleFun]
  split_ifs with h1
  · linarith
  · linarith [not_le.mp h1]

private lemma preimage_iterate_subsingleton_ge_oneThird {k : ℕ} {y : Set.Icc (0 : ℝ) 1}
    (hy : (1 / 3 : ℝ) ≤ (y : ℝ)) :
    ((main3Counterexample^[k]) ⁻¹' {y}).Subsingleton := by
  have hgt : ∀ {x : Set.Icc (0 : ℝ) 1}, (1 / 3 : ℝ) ≤ (main3Counterexample^[k] x : ℝ) →
      ∀ j < k, (2 / 3 : ℝ) < (main3Counterexample^[j] x : ℝ) := by
    intro x hx j hj
    by_contra hle
    push Not at hle
    have hinv : ∀ r : ℕ, (main3Counterexample^[j + (r + 1)] x : ℝ) ≤ 1 / 4 := fun r ↦ by
      induction r with
      | zero =>
        rw [zero_add, Function.iterate_succ_apply']
        exact main3Counterexample_le_quarter hle
      | succ r ih =>
        rw [← add_assoc, Function.iterate_succ_apply']
        exact main3Counterexample_le_quarter (ih.trans (by norm_num))
    have hk_eq : k = j + ((k - j - 1) + 1) := by omega
    rw [hk_eq] at hx
    linarith [hinv (k - j - 1)]
  intro x₁ hx₁ x₂ hx₂
  have heq : main3Counterexample^[k] x₁ = main3Counterexample^[k] x₂ :=
    (Set.mem_preimage.mp hx₁).trans (Set.mem_preimage.mp hx₂).symm
  have hback : ∀ m ≤ k, main3Counterexample^[k - m] x₁ = main3Counterexample^[k - m] x₂ :=
    fun m hm ↦ by
      induction m with
      | zero => simpa using heq
      | succ m ih =>
        have hr : k - (m + 1) < k := by omega
        have hstep := ih (by omega : m ≤ k)
        rw [show k - m = k - (m + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply'] at hstep
        have hgt1 := hgt (hy.trans_eq (congrArg Subtype.val
          (Set.mem_singleton_iff.mp hx₁)).symm) _ hr
        have hgt2 := hgt (hy.trans_eq (congrArg Subtype.val
          (Set.mem_singleton_iff.mp hx₂)).symm) _ hr
        have hval := congrArg Subtype.val hstep
        change main3CounterexampleFun _ = main3CounterexampleFun _ at hval
        dsimp only [main3CounterexampleFun] at hval
        have h1a : ¬ ((main3Counterexample^[k - (m + 1)] x₁ : Set.Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 3 := by
          linarith
        have h1b : ¬ ((main3Counterexample^[k - (m + 1)] x₁ : Set.Icc (0 : ℝ) 1) : ℝ) ≤ 2 / 3 :=
          not_le.mpr hgt1
        have h2a : ¬ ((main3Counterexample^[k - (m + 1)] x₂ : Set.Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 3 := by
          linarith
        have h2b : ¬ ((main3Counterexample^[k - (m + 1)] x₂ : Set.Icc (0 : ℝ) 1) : ℝ) ≤ 2 / 3 :=
          not_le.mpr hgt2
        simp only [h1a, h1b, h2a, h2b, ↓reduceIte] at hval
        exact Subtype.ext (by linarith)
  simpa using hback k le_rfl

private lemma ncard_le_one_of_subsingleton {α : Type*} {s : Set α} (hs : s.Subsingleton) :
    s.ncard ≤ 1 := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp

private lemma ncard_iterBoundarySet_main3_critRefinement_le (n : ℕ) :
    (main3Counterexample.critRefinement.iterBoundarySet n).ncard ≤ 2 * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [main3Counterexample.critRefinement.iterBoundarySet_succ]
    have hpre_sub : (main3Counterexample.critRefinement^[k]) ⁻¹'
        main3Counterexample.critRefinement.boundarySet ⊆
        (main3Counterexample^[k]) ⁻¹' {⟨1 / 3, by norm_num⟩} ∪
          (main3Counterexample^[k]) ⁻¹' {⟨2 / 3, by norm_num⟩} := by
      intro x hx
      rw [Set.mem_preimage, funext main3Counterexample.critRefinement_apply,
        main3Counterexample.boundarySet_critRefinement, boundarySet_main3Counterexample,
        Set.empty_union] at hx
      rcases critSet_main3Counterexample_subset hx with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    have hss1 : ((main3Counterexample^[k]) ⁻¹'
        ({⟨1 / 3, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1))).Subsingleton :=
      preimage_iterate_subsingleton_ge_oneThird (y := ⟨1 / 3, by norm_num⟩) (by norm_num)
    have hss2 : ((main3Counterexample^[k]) ⁻¹'
        ({⟨2 / 3, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1))).Subsingleton :=
      preimage_iterate_subsingleton_ge_oneThird (y := ⟨2 / 3, by norm_num⟩) (by norm_num)
    have h1 : ((main3Counterexample^[k]) ⁻¹'
        ({⟨1 / 3, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1))).ncard ≤ 1 :=
      ncard_le_one_of_subsingleton hss1
    have h2 : ((main3Counterexample^[k]) ⁻¹'
        ({⟨2 / 3, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1))).ncard ≤ 1 :=
      ncard_le_one_of_subsingleton hss2
    have hfin_u : ((main3Counterexample^[k]) ⁻¹'
        ({⟨1 / 3, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1)) ∪
        (main3Counterexample^[k]) ⁻¹'
        ({⟨2 / 3, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1))).Finite :=
      hss1.finite.union hss2.finite
    have hpre_le : ((main3Counterexample.critRefinement^[k]) ⁻¹'
        main3Counterexample.critRefinement.boundarySet).ncard ≤ 2 :=
      (Set.ncard_le_ncard hpre_sub hfin_u).trans
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add h1 h2))
    calc
      (main3Counterexample.critRefinement.iterBoundarySet k ∪
          (main3Counterexample.critRefinement^[k]) ⁻¹'
            main3Counterexample.critRefinement.boundarySet).ncard
          ≤ (main3Counterexample.critRefinement.iterBoundarySet k).ncard +
              ((main3Counterexample.critRefinement^[k]) ⁻¹'
                main3Counterexample.critRefinement.boundarySet).ncard := Set.ncard_union_le _ _
      _ ≤ 2 * k + 2 := Nat.add_le_add ih hpre_le
      _ = 2 * (k + 1) := by ring

private lemma pcEntropy_main3Counterexample_eq_zero :
    pcEntropy main3Counterexample Set.univ = 0 := by
  have hlap0 : lapEntropy (zero_lt_one' ℝ) main3Counterexample = 0 := by
    refine le_antisymm ?_ (lapEntropy_nonneg _ _)
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ ↦ Real.log 3 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h3 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) + Real.log 3 / (n : ℝ))
          atTop (𝓝 0) := by simpa only [add_zero] using h1.add h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
        (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hge : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith
        exact div_nonneg (Real.log_nonneg hge) hnpos.le
      · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hle : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by
          linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
        have hlog : Real.log (2 * (n : ℝ) + 1) ≤ Real.log (n : ℝ) + Real.log 3 := by
          have h1' := Real.log_le_log (by positivity : 0 < 2 * (n : ℝ) + 1) hle
          rwa [Real.log_mul (by norm_num) hnpos.ne', add_comm (Real.log 3)] at h1'
        rw [← add_div]
        exact div_le_div_of_nonneg_right hlog hnpos.le
    refine le_of_tendsto_of_tendsto (tendsto_log_monotonePieceCount_div (zero_lt_one' ℝ)
        main3Counterexample) hlog_div (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    obtain ⟨M, s, hM, hs, hrange, hdisj, _, _⟩ :=
      main3Counterexample.critRefinement.exists_strictIntervalSubdivision_iterBoundarySet n
    obtain ⟨part, hpart, hcard⟩ :=
      isMonotonePartition_subdiv_of_disjoint_iterBoundarySet main3Counterexample hM hs hdisj
    have hcard_bd := ncard_iterBoundarySet_main3_critRefinement_le n
    have hM_le : M + 1 ≤ 2 + (main3Counterexample.critRefinement.iterBoundarySet n).ncard := by
      have hcard_s : (Set.range s).ncard = M + 1 := by
        rw [Set.ncard_range_of_injective hs.strictMono.injective, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      rw [← hcard_s, hrange]
      calc
        (insert (PcMap.leftEnd (hab := zero_lt_one' ℝ)) (insert (PcMap.rightEnd
            (hab := zero_lt_one' ℝ)) (main3Counterexample.critRefinement.iterBoundarySet n))).ncard
            ≤ (insert (PcMap.rightEnd (hab := zero_lt_one' ℝ))
                (main3Counterexample.critRefinement.iterBoundarySet n)).ncard + 1 :=
          Set.ncard_insert_le _ _
        _ ≤ ((main3Counterexample.critRefinement.iterBoundarySet n).ncard + 1) + 1 :=
          Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
        _ = 2 + (main3Counterexample.critRefinement.iterBoundarySet n).ncard := by ring
    have hc_le : monotonePieceCount (zero_lt_one' ℝ) (main3Counterexample^[n]) ≤ 2 * n + 1 :=
      (monotonePieceCount_le_of_isMonotonePartition (mem_monotonePartitions_iff.mp hpart)).trans
        (by omega)
    have hpos : (0 : ℝ) < (monotonePieceCount (zero_lt_one' ℝ) (main3Counterexample^[n]) : ℝ) :=
      Nat.cast_pos.mpr (one_le_monotonePieceCount_iterate main3Counterexample n)
    have hlog := Real.log_le_log hpos (by exact_mod_cast hc_le :
      (monotonePieceCount (zero_lt_one' ℝ) (main3Counterexample^[n]) : ℝ) ≤ 2 * (n : ℝ) + 1)
    exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
  rw [pcEntropy_eq_lapEntropy main3Counterexample, hlap0, EReal.coe_zero]

/-- Case-1 erratum disproof of literal `Theorem \ref{main3}` (`main.tex:203-205`):
without `IsPiecewiseStrictMono f`, dense image on every continuity piece does not imply
`pcEntropy f Set.univ = Real.log c_1` (`main3Counterexample` has `numPieces = 1`,
`c_1 = 3`, and `pcEntropy = 0 ≠ Real.log 3`). -/
theorem main3_disproof :
    ∃ f : PcMap (zero_lt_one' ℝ),
      (∀ i : Fin f.numPieces, closure (f '' f.pieces i) = Set.univ) ∧
      monotonePieceCount (zero_lt_one' ℝ) f = 3 ∧
      pcEntropy f Set.univ ≠
        ((Real.log (monotonePieceCount (zero_lt_one' ℝ) f : ℝ) : ℝ) : EReal) := by
  refine ⟨main3Counterexample, main3Counterexample_surjective,
    monotonePieceCount_main3Counterexample, ?_⟩
  rw [pcEntropy_main3Counterexample_eq_zero, monotonePieceCount_main3Counterexample]
  have hpos : (0 : ℝ) < Real.log ((3 : ℕ) : ℝ) := by
    apply Real.log_pos
    norm_num
  intro h
  have hR : (0 : ℝ) = Real.log ((3 : ℕ) : ℝ) := EReal.coe_eq_coe_iff.mp (by simpa using h)
  linarith

private noncomputable def mod2Fun (x : ℝ) : ℝ :=
  if x < 1 / 2 then 2 * x else 2 * x - 1

private lemma mod2Fun_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    mod2Fun x ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [mod2Fun]
  split_ifs with h
  · exact ⟨by linarith [hx.1], by linarith⟩
  · exact ⟨by linarith [not_lt.mp h], by linarith [hx.2]⟩

private lemma continuousOn_mod2_left :
    ContinuousOn (fun x : Set.Icc (0 : ℝ) 1 ↦
      (⟨mod2Fun x.1, mod2Fun_mem_Icc x.2⟩ : Set.Icc (0 : ℝ) 1)) {x | (x : ℝ) < 1 / 2} := by
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  refine Continuous.subtype_mk ?_ _
  have hlin : Continuous (fun x : {y : Set.Icc (0 : ℝ) 1 // (y : ℝ) < 1 / 2} ↦
      (2 : ℝ) * (x.1 : ℝ)) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)
  refine hlin.congr fun x ↦ ?_
  dsimp only [Set.domRestrict_apply, mod2Fun]
  simp only [x.2, ↓reduceIte]

private lemma continuousOn_mod2_right :
    ContinuousOn (fun x : Set.Icc (0 : ℝ) 1 ↦
      (⟨mod2Fun x.1, mod2Fun_mem_Icc x.2⟩ : Set.Icc (0 : ℝ) 1)) {x | 1 / 2 < (x : ℝ)} := by
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  refine Continuous.subtype_mk ?_ _
  have hlin : Continuous (fun x : {y : Set.Icc (0 : ℝ) 1 // 1 / 2 < (y : ℝ)} ↦
      (2 : ℝ) * (x.1 : ℝ) - 1) :=
    (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const
  refine hlin.congr fun x ↦ ?_
  dsimp only [Set.domRestrict_apply, mod2Fun]
  simp only [not_lt.mpr x.2.le, ↓reduceIte]

private noncomputable def mod2Witness : PcMap (zero_lt_one' ℝ) where
  toFun x := ⟨mod2Fun x.1, mod2Fun_mem_Icc x.2⟩
  numPieces := 2
  one_le_numPieces := by norm_num
  pieces i := if i = 0 then {x | (x : ℝ) < 1 / 2} else {x | 1 / 2 < (x : ℝ)}
  isOpen_piece i := by
    by_cases hi : i = 0
    · simp [hi, isOpen_lt continuous_subtype_val continuous_const]
    · simp [hi, isOpen_lt continuous_const continuous_subtype_val]
  nonempty_piece i := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact ⟨⟨0, by norm_num⟩, by norm_num⟩
    · simp only [hi, ↓reduceIte]; exact ⟨⟨1, by norm_num⟩, by norm_num⟩
  ordConnected_piece i := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact ⟨fun _ _ _ hy _ hz ↦ lt_of_le_of_lt (Subtype.coe_le_coe.mp hz.2) hy⟩
    · simp only [hi, ↓reduceIte]
      exact ⟨fun _ hx _ _ _ hz ↦ lt_of_lt_of_le hx (Subtype.coe_le_coe.mp hz.1)⟩
  pairwise_disjoint i j hij := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte]
    · exact absurd (hi.trans hj.symm) hij
    · exact Set.disjoint_left.mpr fun _ (h1 : (_ : ℝ) < 1 / 2) (h2 : 1 / 2 < _) ↦ lt_asymm h1 h2
    · exact Set.disjoint_left.mpr fun _ (h1 : 1 / 2 < _) (h2 : (_ : ℝ) < 1 / 2) ↦ lt_asymm h2 h1
    · exact absurd (Fin.ext (by
        have := Fin.val_ne_of_ne hi; have := Fin.val_ne_of_ne hj; omega)) hij
  iUnion_closure_eq_univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : (x : ℝ) ≤ 1 / 2
    · refine ⟨0, mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
      rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hsub⟩
      rcases eq_or_lt_of_le hx with hhalf | hlt
      · let yVal : ℝ := max 0 (1 / 2 - ε / 2)
        have hyle : yVal ≤ 1 / 2 := max_le (by norm_num) (by linarith)
        refine ⟨⟨yVal, ⟨le_max_left _ _, by linarith⟩⟩, hsub ?_, ?_⟩
        · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hhalf]
          exact abs_lt.mpr ⟨by linarith [le_max_right 0 (1 / 2 - ε / 2)], by linarith⟩
        · simp only [Fin.isValue, ↓reduceIte, Set.mem_ofPred_eq, yVal]
          exact max_lt (by norm_num) (by linarith)
      · exact ⟨x, mem_of_mem_nhds hU, by simpa using hlt⟩
    · exact ⟨1, mem_closure_iff_nhds.mpr fun U hU ↦
        ⟨x, mem_of_mem_nhds hU, by simpa using lt_of_not_ge hx⟩⟩
  continuousOn_piece i := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact continuousOn_mod2_left
    · simp only [hi, ↓reduceIte]; exact continuousOn_mod2_right
  finite_crit i := by
    refine Set.Finite.subset Set.finite_empty fun x hx ↦ ?_
    rcases isCriticalPoint_iff.mp hx with ⟨hxi, hnot⟩
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte] at hxi
      have hopen : IsOpen {y : Set.Icc (0 : ℝ) 1 | (y : ℝ) < 1 / 2} :=
        isOpen_lt continuous_subtype_val continuous_const
      have hcont := continuousOn_mod2_left.continuousAt (hopen.mem_nhds hxi)
      exact hnot ⟨hcont, Set.univ, Filter.univ_mem, fun u hu v hv huv ↦ by
        have hu' : (u : ℝ) < 1 / 2 := by simpa [hi] using hu.2
        have hv' : (v : ℝ) < 1 / 2 := by simpa [hi] using hv.2
        have hval := congrArg Subtype.val huv
        dsimp only [mod2Fun] at hval
        simp only [hu', hv', ↓reduceIte] at hval
        exact Subtype.ext (by linarith)⟩
    · simp only [hi, ↓reduceIte] at hxi
      have hopen : IsOpen {y : Set.Icc (0 : ℝ) 1 | 1 / 2 < (y : ℝ)} :=
        isOpen_lt continuous_const continuous_subtype_val
      have hcont := continuousOn_mod2_right.continuousAt (hopen.mem_nhds hxi)
      exact hnot ⟨hcont, Set.univ, Filter.univ_mem, fun u hu v hv huv ↦ by
        have hu' : 1 / 2 < (u : ℝ) := by simpa [hi] using hu.2
        have hv' : 1 / 2 < (v : ℝ) := by simpa [hi] using hv.2
        have hval := congrArg Subtype.val huv
        dsimp only [mod2Fun] at hval
        simp only [not_lt.mpr hu'.le, not_lt.mpr hv'.le, ↓reduceIte] at hval
        exact Subtype.ext (by linarith)⟩
  sorted := fun {i j} hij x hx y hy ↦ by
    have hi : i = 0 := Fin.ext (by have := j.isLt; rw [Fin.lt_def] at hij; omega)
    have hj : j ≠ 0 := fun h ↦ by rw [hi, h] at hij; exact lt_irrefl 0 hij
    simp only [hi, hj, ↓reduceIte, Set.mem_ofPred_eq] at hx hy
    exact Subtype.coe_lt_coe.mp (lt_trans hx hy)
  continuousAt_bot := continuousOn_mod2_left.continuousAt
    ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by norm_num))
  continuousAt_top := continuousOn_mod2_right.continuousAt
    ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds (by norm_num))
  bot_mem_piece_zero := by norm_num
  top_mem_piece_last := by norm_num

private lemma mem_mod2Witness_pieces_iff (i : Fin mod2Witness.numPieces) (x : Set.Icc (0 : ℝ) 1) :
    x ∈ mod2Witness.pieces i ↔ if i.1 = 0 then (x : ℝ) < 1 / 2 else 1 / 2 < (x : ℝ) := by
  let i' : Fin 2 := i
  change (x ∈ if i' = 0 then {z : Set.Icc (0 : ℝ) 1 | (z : ℝ) < 1 / 2}
    else {z : Set.Icc (0 : ℝ) 1 | 1 / 2 < (z : ℝ)}) ↔
    if i'.1 = 0 then (x : ℝ) < 1 / 2 else 1 / 2 < (x : ℝ)
  by_cases h : i'.1 = 0
  · have h0 : i' = 0 := Fin.ext h
    simp [h0]
  · have h0 : i' ≠ 0 := fun heq ↦ h (congrArg Fin.val heq)
    simp [h, h0]

/-- Joint non-vacuity witness for the sharp repaired `Theorem \ref{FINAL.THEOREM}`
(`IsPiecewiseStrictMono.pcEntropy_eq_log_numPieces`) on a non-trivial 2-piece discontinuous
surjective-branch map (`mod2Witness`). -/
theorem main3_repair_nonvacuity :
    ∃ (hab : (0 : ℝ) < 1) (f : PcMap hab),
      f.numPieces = 2 ∧ IsPiecewiseStrictMono f ∧
      (∀ i : Fin f.numPieces, closure (f '' f.pieces i) = Set.univ) ∧
      pcEntropy f Set.univ = ((Real.log 2 : ℝ) : EReal) := by
  have hstrict : IsPiecewiseStrictMono mod2Witness := isPiecewiseStrictMono_iff.mpr fun i ↦ by
    refine Or.inl fun u hu v hv huv ↦ ?_
    rw [mem_mod2Witness_pieces_iff] at hu hv
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceIte] at hu hv
      change mod2Fun u.1 < mod2Fun v.1
      dsimp only [mod2Fun]
      simp only [hu, hv, ↓reduceIte]
      linarith [Subtype.coe_lt_coe.mpr huv]
    · simp only [hi, ↓reduceIte] at hu hv
      change mod2Fun u.1 < mod2Fun v.1
      dsimp only [mod2Fun]
      simp only [not_lt.mpr hu.le, not_lt.mpr hv.le, ↓reduceIte]
      linarith [Subtype.coe_lt_coe.mpr huv]
  have hsurj : ∀ i : Fin mod2Witness.numPieces,
      closure (mod2Witness '' mod2Witness.pieces i) = Set.univ := fun i ↦ by
    refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hi : i.1 = 0
    · by_cases hy1 : (y : ℝ) = 1
      · have hmin_pos : 0 < min (ε / 4) (1 / 4) := lt_min (by positivity) (by norm_num)
        have hmin_le : min (ε / 4) (1 / 4) ≤ 1 / 4 := min_le_right _ _
        let x : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 - min (ε / 4) (1 / 4), ⟨by linarith, by linarith⟩⟩
        have hx0 : x ∈ mod2Witness.pieces i :=
          (mem_mod2Witness_pieces_iff i x).mpr (by simp only [hi, ↓reduceIte, x]; linarith)
        refine ⟨mod2Witness x, ⟨x, hx0, rfl⟩, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, hy1]
        change |1 - mod2Fun x.1| < ε
        dsimp only [mod2Fun, x]
        simp only [show (1 / 2 : ℝ) - min (ε / 4) (1 / 4) < 1 / 2 by linarith, ↓reduceIte]
        have h2 : min (ε / 4) (1 / 4) ≤ ε / 4 := min_le_left _ _
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · have hylt : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 hy1
        let x : Set.Icc (0 : ℝ) 1 := ⟨(y : ℝ) / 2, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
        have hx0 : x ∈ mod2Witness.pieces i :=
          (mem_mod2Witness_pieces_iff i x).mpr (by simp only [hi, ↓reduceIte, x]; linarith)
        refine ⟨mod2Witness x, ⟨x, hx0, rfl⟩, ?_⟩
        have hfx : mod2Witness x = y := Subtype.ext (by
          change mod2Fun x.1 = y.1
          dsimp only [mod2Fun, x]
          simp only [show (y : ℝ) / 2 < 1 / 2 by linarith, ↓reduceIte]
          ring)
        simpa [hfx] using hε
    · by_cases hy0 : (y : ℝ) = 0
      · have hmin_pos : 0 < min (ε / 4) (1 / 4) := lt_min (by positivity) (by norm_num)
        have hmin_le : min (ε / 4) (1 / 4) ≤ 1 / 4 := min_le_right _ _
        let x : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 + min (ε / 4) (1 / 4), ⟨by linarith, by linarith⟩⟩
        have hx1 : x ∈ mod2Witness.pieces i :=
          (mem_mod2Witness_pieces_iff i x).mpr (by simp only [hi, ↓reduceIte, x]; linarith)
        refine ⟨mod2Witness x, ⟨x, hx1, rfl⟩, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, hy0]
        change |0 - mod2Fun x.1| < ε
        dsimp only [mod2Fun, x]
        simp only [show ¬ (1 / 2 : ℝ) + min (ε / 4) (1 / 4) < 1 / 2 by linarith, ↓reduceIte]
        have h2 : min (ε / 4) (1 / 4) ≤ ε / 4 := min_le_left _ _
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · have hygt : (0 : ℝ) < y := lt_of_le_of_ne y.2.1 (Ne.symm hy0)
        let x : Set.Icc (0 : ℝ) 1 := ⟨((y : ℝ) + 1) / 2, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
        have hx1 : x ∈ mod2Witness.pieces i :=
          (mem_mod2Witness_pieces_iff i x).mpr (by simp only [hi, ↓reduceIte, x]; linarith)
        refine ⟨mod2Witness x, ⟨x, hx1, rfl⟩, ?_⟩
        have hfx : mod2Witness x = y := Subtype.ext (by
          change mod2Fun x.1 = y.1
          dsimp only [mod2Fun, x]
          simp only [show ¬ ((y : ℝ) + 1) / 2 < 1 / 2 by linarith, ↓reduceIte]
          ring)
        simpa [hfx] using hε
  refine ⟨zero_lt_one' ℝ, mod2Witness, rfl, hstrict, hsurj, ?_⟩
  have h := hstrict.pcEntropy_eq_log_numPieces hsurj
  change pcEntropy mod2Witness Set.univ = ((Real.log ((2 : ℕ) : ℝ) : ℝ) : EReal) at h
  simpa using h

end Main3Case1Erratum

end Papers.arxiv_2404_10867
