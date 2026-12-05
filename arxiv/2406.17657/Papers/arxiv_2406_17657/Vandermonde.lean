module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Robertson, "A Multidimensional Rado
   Theorem", arXiv:2406.17657, https://arxiv.org/abs/2406.17657v1, DOI:
   https://doi.org/10.1016/j.aam.2026.103050. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17657.Defs

import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balaji--Lott--Rice Theorem and Vandermonde-Based Linear Vector Equations

This module formalizes Section 1's Balaji--Lott--Rice theorem and Section 2's
extension on monochromatic linearly independent and disjoint solutions to sums
`∑ i, p i = ∑ j, q j` in `(ℕ+)^d` via `SimpleGraph.multicolorCliqueRamsey` and Vandermonde
determinants, inside `namespace Papers.arxiv_2406_17657`.

## Main declarations

- `exists_mono_sum_eq_sum_linearIndependent_disjoint`: for `2 ≤ d`, `1 ≤ k`, `1 ≤ l`, and `r : ℕ`,
  every `r`-coloring of `(ℕ+)^d` admits monochromatic `p : Fin k → Fin d → ℕ+` and
  `q : Fin l → Fin d → ℕ+` satisfying `∑ i, p i = ∑ j, q j` (coordinatewise), linear
  independence over `ℚ` of `p 0, ..., p (d - 1)` when `d ≤ k - 1`, linear independence over `ℚ`
  of `q 0, ..., q (d - 1)` when `d ≤ l - 1`, and disjointness of `{p 0, ..., p (k - 2)}` and
  `{q 0, ..., q (l - 2)}`.
- `exists_mono_sum_eq_last_linearIndependent`: Balaji--Lott--Rice theorem for `1 ≤ d`, `1 ≤ k`,
  `r : ℕ`, and `d ≤ k - 1`, guaranteeing a monochromatic solution to
  `∑ i : Fin (k - 1), p i = p_last` in `(ℕ+)^d` with `p 0, ..., p (d - 1)` linearly independent
  over `ℚ`.

## Source correspondence

Corresponds to `MultidimRadoAIC.tex`:
- `\label{BLRThm}`: `exists_mono_sum_eq_last_linearIndependent`.
- `\label{Obs}`: `exists_mono_sum_eq_sum_linearIndependent_disjoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17657

open Finset SimpleGraph Combinatorics
open scoped BigOperators

section VandermondeRamsey

private def momentDiff {d : ℕ} (a b : ℕ+) (h : a < b) : Fin d → ℕ+ :=
  fun r ↦ ⟨(b : ℕ) ^ (r.1 + 1) - (a : ℕ) ^ (r.1 + 1),
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h (Nat.succ_ne_zero r.1))⟩

private lemma momentDiff_nat {d : ℕ} (a b : ℕ+) (h : a < b) (r : Fin d) :
    (momentDiff (d := d) a b h r : ℕ) = (b : ℕ) ^ (r.1 + 1) - (a : ℕ) ^ (r.1 + 1) := rfl

private lemma momentDiff_coe {d : ℕ} (a b : ℕ+) (h : a < b) (r : Fin d) :
    ((momentDiff (d := d) a b h r : ℕ+) : ℚ) =
      ((b : ℕ) : ℚ) ^ (r.1 + 1) - ((a : ℕ) : ℚ) ^ (r.1 + 1) := by
  have hlt : (a : ℕ) ^ (r.1 + 1) ≤ (b : ℕ) ^ (r.1 + 1) :=
    (Nat.pow_lt_pow_left h (Nat.succ_ne_zero r.1)).le
  rw [momentDiff_nat, Nat.cast_sub hlt]; push_cast; rfl

private lemma sum_momentDiff_telescope {d m : ℕ} (idx : Fin m → ℕ+) (hidx : StrictMono idx)
    (a b : ℕ) (hab : a ≤ b) (hb : b < m) (r : Fin d) :
    ∑ t ∈ Finset.Ico a b,
      (if ht : t + 1 < m then
        (momentDiff (d := d) (idx ⟨t, Nat.lt_of_succ_lt ht⟩) (idx ⟨t + 1, ht⟩)
          (hidx (Fin.lt_def.mpr (by simp))) r : ℕ)
      else 0) =
      (idx ⟨b, hb⟩ : ℕ) ^ (r.1 + 1) - (idx ⟨a, by omega⟩ : ℕ) ^ (r.1 + 1) := by
  have hrec : ∀ (n : ℕ), a ≤ n → ∀ (hnm : n < m),
      ∑ t ∈ Finset.Ico a n,
        (if ht : t + 1 < m then
          (momentDiff (d := d) (idx ⟨t, Nat.lt_of_succ_lt ht⟩) (idx ⟨t + 1, ht⟩)
            (hidx (Fin.lt_def.mpr (by simp))) r : ℕ)
        else 0) =
        (idx ⟨n, hnm⟩ : ℕ) ^ (r.1 + 1) - (idx ⟨a, by omega⟩ : ℕ) ^ (r.1 + 1) := by
    intro n
    induction n with
    | zero =>
      intro han _
      obtain rfl : a = 0 := by omega
      simp
    | succ n ih =>
      intro han hnm
      rcases eq_or_lt_of_le han with rfl | hlt
      · simp
      · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega) (by omega)]
        simp only [hnm, ↓reduceDIte, momentDiff_nat]
        have h1 : (idx ⟨a, by omega⟩ : ℕ) ^ (r.1 + 1) ≤ (idx ⟨n, by omega⟩ : ℕ) ^ (r.1 + 1) :=
          Nat.pow_le_pow_left (hidx.monotone (Fin.le_def.mpr (by simp; omega))) _
        have h2 : (idx ⟨n, by omega⟩ : ℕ) ^ (r.1 + 1) ≤ (idx ⟨n + 1, hnm⟩ : ℕ) ^ (r.1 + 1) :=
          Nat.pow_le_pow_left (hidx.monotone (Fin.le_def.mpr (by simp))) _
        omega
  exact hrec b hab hb

private lemma momentDiff_linearIndependent {d : ℕ} (idx : Fin (d + 1) → ℕ+)
    (hidx : StrictMono idx) :
    LinearIndependent ℚ
      (fun (s : Fin d) (r : Fin d) ↦
        (momentDiff (d := d) (idx s.castSucc) (idx s.succ) (hidx s.castSucc_lt_succ) r : ℚ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let f : Fin (d + 1) → ℚ := fun u ↦ ((idx u : ℕ) : ℚ)
  have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ by
    have hnat : (idx u₁ : ℕ) = (idx u₂ : ℕ) := Nat.cast_inj.mp h
    exact hidx.injective (PNat.coe_injective hnat)
  let w : Fin (d + 1) → ℚ := fun u ↦
    (if h : u.1 < d then -(c ⟨u.1, h⟩) else 0) +
    (if h : 0 < u.1 then c ⟨u.1 - 1, by have := u.2; omega⟩ else 0)
  have hw_sum0 : ∑ u : Fin (d + 1), w u = 0 := by
    have hsplit : ∑ u : Fin (d + 1), w u =
        (∑ u : Fin (d + 1), if h : u.1 < d then -(c ⟨u.1, h⟩) else 0) +
        (∑ u : Fin (d + 1), if h : 0 < u.1 then c ⟨u.1 - 1, by have := u.2; omega⟩ else 0) :=
      Finset.sum_add_distrib
    have h1 : (∑ u : Fin (d + 1), if h : u.1 < d then -(c ⟨u.1, h⟩) else 0) =
        - ∑ s : Fin d, c s := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta, Fin.val_last,
        lt_self_iff_false, add_zero, Finset.sum_neg_distrib]
    have h2 : (∑ u : Fin (d + 1),
        if h : 0 < u.1 then c ⟨u.1 - 1, by have := u.2; omega⟩ else 0) = ∑ s : Fin d, c s := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
        Nat.zero_lt_succ, Nat.add_sub_cancel, Fin.eta]
    rw [hsplit, h1, h2, neg_add_cancel]
  have hw_pow : ∀ i : Fin (d + 1), ∑ u : Fin (d + 1), w u * f u ^ i.1 = 0 := fun i ↦ by
    cases i using Fin.cases with
    | zero => simpa using hw_sum0
    | succ r =>
      have hterm : ∑ u : Fin (d + 1), w u * f u ^ (r.1 + 1) =
          ∑ s : Fin d, c s * (f s.succ ^ (r.1 + 1) - f s.castSucc ^ (r.1 + 1)) := by
        simp_rw [w, add_mul, Finset.sum_add_distrib]
        have ha : (∑ u : Fin (d + 1),
            (if h : u.1 < d then -(c ⟨u.1, h⟩) else 0) * f u ^ (r.1 + 1)) =
            - ∑ s : Fin d, c s * f s.castSucc ^ (r.1 + 1) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta, Fin.val_last,
            lt_self_iff_false, zero_mul, add_zero, neg_mul, Finset.sum_neg_distrib]
        have hb : (∑ u : Fin (d + 1),
            (if h : 0 < u.1 then c ⟨u.1 - 1, by have := u.2; omega⟩ else 0) * f u ^ (r.1 + 1)) =
            ∑ s : Fin d, c s * f s.succ ^ (r.1 + 1) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add,
            Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel, Fin.eta]
        rw [ha, hb, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      have hcr : ∑ s : Fin d, c s * (f s.succ ^ (r.1 + 1) - f s.castSucc ^ (r.1 + 1)) = 0 := by
        have hcr' := congrFun hc r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcr'
        refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans hcr'
        have hm := momentDiff_coe (d := d) (idx s.castSucc) (idx s.succ) (hidx s.castSucc_lt_succ) r
        rw [hm]
      simpa using hterm.trans hcr
  have hw_zero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hw_pow
  have hc_nat : ∀ n (hn : n < d), c ⟨n, hn⟩ = 0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 := congrFun hw_zero ⟨0, Nat.succ_pos d⟩
      simpa [w, hn] using h0
    | succ n ih =>
      intro hn
      have hs := congrFun hw_zero ⟨n + 1, by omega⟩
      have ihn : c ⟨n, by omega⟩ = 0 := ih (by omega)
      simp only [w, hn, ↓reduceDIte, Nat.zero_lt_succ, Nat.add_sub_cancel, ihn, add_zero,
        Pi.zero_apply, neg_eq_zero] at hs
      exact hs
  intro s; exact hc_nat s.1 s.2

private lemma exists_mono_momentDiff_clique {d m r : ℕ} (χ : (Fin d → ℕ+) → Fin r) :
    ∃ (c₀ : Fin r) (idx : Fin m → ℕ+) (hidx : StrictMono idx),
      ∀ (s t : Fin m) (hst : s < t), χ (momentDiff (idx s) (idx t) (hidx hst)) = c₀ := by
  classical
  let N : ℕ := SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ m)
  let edgeFun (x y : Fin N) (hxy : x ≠ y) : Fin r :=
    have hne : min x.1 y.1 < max x.1 y.1 := by
      have hne_val : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
      omega
    χ (momentDiff ⟨min x.1 y.1 + 1, Nat.succ_pos _⟩ ⟨max x.1 y.1 + 1, Nat.succ_pos _⟩
      (Subtype.mk_lt_mk.mpr (Nat.add_lt_add_right hne 1)))
  have hedge_symm : ∀ (x y : Fin N) (hxy : (⊤ : SimpleGraph (Fin N)).Adj x y),
      edgeFun y x hxy.symm = edgeFun x y hxy := fun x y hxy ↦ by
    dsimp only [edgeFun]
    congr 1; ext j
    exact PNat.coe_injective (by simp only [momentDiff, min_comm, max_comm])
  let C : SimpleGraph.TopEdgeLabeling (Fin N) (Fin r) :=
    SimpleGraph.EdgeLabeling.mk (fun x y h ↦ edgeFun x y h) hedge_symm
  obtain ⟨c₀, ⟨f⟩⟩ := SimpleGraph.isEdgeRamsey_iff.mp
    (SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Fin r ↦ m)) C
  let S : Finset ℕ := Finset.univ.image fun u : Fin m ↦ (f u).1 + 1
  have hS_card : S.card = m := by
    have hinj : Function.Injective (fun u : Fin m ↦ (f u).1 + 1) :=
      fun u₁ u₂ h ↦ f.injective (Fin.ext (Nat.succ.inj h))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let e : Fin m ↪o ℕ := S.orderEmbOfFin hS_card
  have he_pos : ∀ s : Fin m, 0 < e s := fun s ↦ by
    have hmem : e s ∈ S := S.orderEmbOfFin_mem hS_card s
    rcases Finset.mem_image.mp hmem with ⟨u, -, hu⟩
    omega
  let idx : Fin m → ℕ+ := fun s ↦ ⟨e s, he_pos s⟩
  have hidx : StrictMono idx := fun s t hst ↦ Subtype.mk_lt_mk.mpr (e.strictMono hst)
  refine ⟨c₀, idx, hidx, fun s t hst ↦ ?_⟩
  have hs_mem : e s ∈ S := S.orderEmbOfFin_mem hS_card s
  have ht_mem : e t ∈ S := S.orderEmbOfFin_mem hS_card t
  rcases Finset.mem_image.mp hs_mem with ⟨u, -, hu⟩
  rcases Finset.mem_image.mp ht_mem with ⟨v, -, hv⟩
  have huv_lt : (f u).1 < (f v).1 := by
    have hest : e s < e t := e.strictMono hst
    omega
  have huv_ne : u ≠ v := fun h ↦ by subst h; omega
  have hadj : (C.labelGraph c₀).Adj (f u) (f v) := f.toHom.map_adj huv_ne
  obtain ⟨hne, hget⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f u) (f v)).mp hadj
  have hc_eq : C.get (f u) (f v) hne = edgeFun (f u) (f v) hne :=
    SimpleGraph.EdgeLabeling.get_mk _ hedge_symm _ _ hne
  have he_eq : momentDiff (d := d) (idx s) (idx t) (hidx hst) =
      momentDiff (d := d) ⟨min (f u).1 (f v).1 + 1, Nat.succ_pos _⟩
        ⟨max (f u).1 (f v).1 + 1, Nat.succ_pos _⟩
        (Subtype.mk_lt_mk.mpr (Nat.add_lt_add_right (by omega) 1)) := by
    ext j
    have hmin : min (f u).1 (f v).1 + 1 = e s := by omega
    have hmax : max (f u).1 (f v).1 + 1 = e t := by omega
    exact PNat.coe_injective (by simp only [momentDiff, idx, hmin, hmax])
  rw [he_eq]
  exact hc_eq.symm.trans hget

/-- **Observation (Multidimensional Linear Equation Extension)**: for `2 ≤ d`, `1 ≤ k`, `1 ≤ l`,
and `r : ℕ`, every `r`-coloring of `(ℕ+)^d` admits monochromatic `p : Fin k → Fin d → ℕ+` and
`q : Fin l → Fin d → ℕ+` satisfying `∑ i, p i = ∑ j, q j` coordinatewise, linear independence
over `ℚ` of `p 0, ..., p (d - 1)` when `d ≤ k - 1`, linear independence over `ℚ` of
`q 0, ..., q (d - 1)` when `d ≤ l - 1`, and disjointness of `{p 0, ..., p (k - 2)}` and
`{q 0, ..., q (l - 2)}`. -/
theorem exists_mono_sum_eq_sum_linearIndependent_disjoint
    {d k l r : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (χ : (Fin d → ℕ+) → Fin r) :
    ∃ (c₀ : Fin r) (p : Fin k → Fin d → ℕ+) (q : Fin l → Fin d → ℕ+),
      (∀ i, χ (p i) = c₀) ∧
      (∀ j, χ (q j) = c₀) ∧
      (∀ coord : Fin d, ∑ i : Fin k, (p i coord : ℕ) = ∑ j : Fin l, (q j coord : ℕ)) ∧
      (∀ hdk : d ≤ k - 1, LinearIndependent ℚ
        (fun (s : Fin d) (coord : Fin d) ↦ (p ⟨s.1, by omega⟩ coord : ℚ))) ∧
      (∀ hdl : d ≤ l - 1, LinearIndependent ℚ
        (fun (s : Fin d) (coord : Fin d) ↦ (q ⟨s.1, by omega⟩ coord : ℚ))) ∧
      Disjoint (Set.range (fun i : Fin (k - 1) ↦ p ⟨i.1, by omega⟩))
        (Set.range (fun j : Fin (l - 1) ↦ q ⟨j.1, by omega⟩)) := by
  obtain ⟨c₀, idx, hidx, hmono⟩ := exists_mono_momentDiff_clique (d := d) (m := k + l) χ
  let p : Fin k → Fin d → ℕ+ := fun i ↦
    if hi : i.1 + 1 < k then
      momentDiff (idx ⟨i.1, by omega⟩) (idx ⟨i.1 + 1, by omega⟩) (hidx (Fin.lt_def.mpr (by simp)))
    else
      momentDiff (idx ⟨k - 1, by omega⟩) (idx ⟨k + l - 1, by omega⟩)
        (hidx (Fin.lt_def.mpr (by simp; omega)))
  let q : Fin l → Fin d → ℕ+ := fun j ↦
    if hj : j.1 + 1 < l then
      momentDiff (idx ⟨k + j.1, by omega⟩) (idx ⟨k + j.1 + 1, by omega⟩)
        (hidx (Fin.lt_def.mpr (by simp)))
    else
      momentDiff (idx ⟨0, by omega⟩) (idx ⟨k, by omega⟩) (hidx (Fin.lt_def.mpr (by simp; omega)))
  refine ⟨c₀, p, q, fun i ↦ ?_, fun j ↦ ?_, fun coord ↦ ?_, fun hdk ↦ ?_, fun hdl ↦ ?_, ?_⟩
  · dsimp only [p]; split_ifs with hi
    · exact hmono _ _ (Fin.lt_def.mpr (by simp))
    · exact hmono _ _ (Fin.lt_def.mpr (by simp; omega))
  · dsimp only [q]; split_ifs with hj
    · exact hmono _ _ (Fin.lt_def.mpr (by simp))
    · exact hmono _ _ (Fin.lt_def.mpr (by simp; omega))
  · have hp_sum : ∑ i : Fin k, (p i coord : ℕ) =
        (idx ⟨k + l - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) -
          (idx ⟨0, by omega⟩ : ℕ) ^ (coord.1 + 1) := by
      have hrw : (∑ i : Fin k, (p i coord : ℕ)) =
          ∑ t ∈ Finset.range k, if ht : t < k then (p ⟨t, ht⟩ coord : ℕ) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun t ↦ if ht : t < k then (p ⟨t, ht⟩ coord : ℕ) else 0)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
      rw [hrw]
      nth_rw 1 [← Nat.sub_add_cancel hk]
      rw [Finset.sum_range_succ]
      have hp_pref : ∑ t ∈ Finset.range (k - 1),
          (if ht : t < k then (p ⟨t, ht⟩ coord : ℕ) else 0) =
            (idx ⟨k - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) -
              (idx ⟨0, by omega⟩ : ℕ) ^ (coord.1 + 1) := by
        rw [← Nat.Ico_zero_eq_range]
        calc ∑ t ∈ Finset.Ico 0 (k - 1),
              (if ht : t < k then (p ⟨t, ht⟩ coord : ℕ) else 0)
            = ∑ t ∈ Finset.Ico 0 (k - 1),
                (if ht : t + 1 < k + l then
                  (momentDiff (d := d) (idx ⟨t, by omega⟩) (idx ⟨t + 1, ht⟩)
                    (hidx (Fin.lt_def.mpr (by simp))) coord : ℕ)
                else 0) :=
              Finset.sum_congr rfl fun t ht ↦ by
                have ht1 : t < k - 1 := (Finset.mem_Ico.mp ht).2
                have ht2 : t < k := by omega
                have hlt : t + 1 < k := by omega
                have hlt' : t + 1 < k + l := by omega
                simp [p, ht2, hlt, hlt']
          _ = (idx ⟨k - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) -
                (idx ⟨0, by omega⟩ : ℕ) ^ (coord.1 + 1) :=
              sum_momentDiff_telescope idx hidx 0 (k - 1) (Nat.zero_le _) (by omega) coord
      have hp_last : (if ht : k - 1 < k then (p ⟨k - 1, ht⟩ coord : ℕ) else 0) =
          (idx ⟨k + l - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) -
            (idx ⟨k - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) := by
        have hlt : k - 1 < k := by omega
        have hnot : ¬ (k - 1) + 1 < k := by omega
        simp [p, hlt, hnot, momentDiff_nat]
      rw [hp_pref, hp_last]
      have h1 : (idx ⟨0, by omega⟩ : ℕ) ^ (coord.1 + 1) ≤
          (idx ⟨k - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) :=
        Nat.pow_le_pow_left (hidx.monotone (Fin.le_def.mpr (by simp))) _
      have h2 : (idx ⟨k - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) ≤
          (idx ⟨k + l - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) :=
        Nat.pow_le_pow_left (hidx.monotone (Fin.le_def.mpr (by simp; omega))) _
      omega
    have hq_sum : ∑ j : Fin l, (q j coord : ℕ) =
        (idx ⟨k + l - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) -
          (idx ⟨0, by omega⟩ : ℕ) ^ (coord.1 + 1) := by
      have hrw : (∑ j : Fin l, (q j coord : ℕ)) =
          ∑ t ∈ Finset.range l, if ht : t < l then (q ⟨t, ht⟩ coord : ℕ) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun t ↦ if ht : t < l then (q ⟨t, ht⟩ coord : ℕ) else 0)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
      rw [hrw]
      nth_rw 1 [← Nat.sub_add_cancel hl]
      rw [Finset.sum_range_succ]
      have hq_pref : ∑ t ∈ Finset.range (l - 1),
          (if ht : t < l then (q ⟨t, ht⟩ coord : ℕ) else 0) =
            (idx ⟨k + l - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) -
              (idx ⟨k, by omega⟩ : ℕ) ^ (coord.1 + 1) := by
        calc ∑ t ∈ Finset.range (l - 1),
              (if ht : t < l then (q ⟨t, ht⟩ coord : ℕ) else 0)
            = ∑ t ∈ Finset.range (l - 1),
                (if ht : (k + t) + 1 < k + l then
                  (momentDiff (d := d) (idx ⟨k + t, by omega⟩) (idx ⟨(k + t) + 1, ht⟩)
                    (hidx (Fin.lt_def.mpr (by simp))) coord : ℕ)
                else 0) :=
              Finset.sum_congr rfl fun t ht ↦ by
                have ht1 : t < l - 1 := Finset.mem_range.mp ht
                have ht2 : t < l := by omega
                have hlt : t + 1 < l := by omega
                have hlt' : (k + t) + 1 < k + l := by omega
                simp [q, ht2, hlt, hlt']
          _ = ∑ u ∈ Finset.Ico k (k + (l - 1)),
                (if hu : u + 1 < k + l then
                  (momentDiff (d := d) (idx ⟨u, by omega⟩) (idx ⟨u + 1, hu⟩)
                    (hidx (Fin.lt_def.mpr (by simp))) coord : ℕ)
                else 0) := by
              refine Finset.sum_nbij' (fun t ↦ k + t) (fun u ↦ u - k) ?_ ?_ ?_ ?_ ?_
              · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega
              · intro u hu; rw [Finset.mem_Ico] at hu; rw [Finset.mem_range]; omega
              · intro t _; omega
              · intro u hu; rw [Finset.mem_Ico] at hu; omega
              · intro t _; rfl
          _ = (idx ⟨k + l - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) -
                (idx ⟨k, by omega⟩ : ℕ) ^ (coord.1 + 1) := by
              have htel := sum_momentDiff_telescope idx hidx k (k + (l - 1)) (by omega)
                (by omega) coord
              have hidx_eq : idx ⟨k + (l - 1), by omega⟩ = idx ⟨k + l - 1, by omega⟩ :=
                congrArg idx (Fin.ext (show k + (l - 1) = k + l - 1 by omega))
              rw [hidx_eq] at htel
              exact htel
      have hq_last : (if ht : l - 1 < l then (q ⟨l - 1, ht⟩ coord : ℕ) else 0) =
          (idx ⟨k, by omega⟩ : ℕ) ^ (coord.1 + 1) -
            (idx ⟨0, by omega⟩ : ℕ) ^ (coord.1 + 1) := by
        have hlt : l - 1 < l := by omega
        have hnot : ¬ (l - 1) + 1 < l := by omega
        simp [q, hlt, hnot, momentDiff_nat]
      rw [hq_pref, hq_last]
      have h1 : (idx ⟨0, by omega⟩ : ℕ) ^ (coord.1 + 1) ≤
          (idx ⟨k, by omega⟩ : ℕ) ^ (coord.1 + 1) :=
        Nat.pow_le_pow_left (hidx.monotone (Fin.le_def.mpr (by simp))) _
      have h2 : (idx ⟨k, by omega⟩ : ℕ) ^ (coord.1 + 1) ≤
          (idx ⟨k + l - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) :=
        Nat.pow_le_pow_left (hidx.monotone (Fin.le_def.mpr (by simp; omega))) _
      omega
    exact hp_sum.trans hq_sum.symm
  · let idxP : Fin (d + 1) → ℕ+ := fun u ↦ idx ⟨u.1, by omega⟩
    have hidxP : StrictMono idxP := fun u₁ u₂ h ↦ hidx (Fin.lt_def.mpr (Fin.lt_def.mp h))
    have hli := momentDiff_linearIndependent idxP hidxP
    have hfun : (fun (s : Fin d) (coord : Fin d) ↦ (p ⟨s.1, by omega⟩ coord : ℚ)) =
        (fun (s : Fin d) (coord : Fin d) ↦
          (momentDiff (d := d) (idxP s.castSucc) (idxP s.succ) (hidxP s.castSucc_lt_succ)
            coord : ℚ)) := by
      ext s coord
      have hs : s.1 + 1 < k := by omega
      simp [p, hs, idxP]
    rw [hfun]
    exact hli
  · let idxQ : Fin (d + 1) → ℕ+ := fun u ↦ idx ⟨k + u.1, by omega⟩
    have hidxQ : StrictMono idxQ := fun u₁ u₂ h ↦
      hidx (Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp h) k))
    have hli := momentDiff_linearIndependent idxQ hidxQ
    have hfun : (fun (s : Fin d) (coord : Fin d) ↦ (q ⟨s.1, by omega⟩ coord : ℚ)) =
        (fun (s : Fin d) (coord : Fin d) ↦
          (momentDiff (d := d) (idxQ s.castSucc) (idxQ s.succ) (hidxQ s.castSucc_lt_succ)
            coord : ℚ)) := by
      ext s coord
      have hs : s.1 + 1 < l := by omega
      simp only [q, hs, ↓reduceDIte, momentDiff_nat, idxQ, Fin.val_castSucc, Fin.val_succ]
      congr 2
    rw [hfun]
    exact hli
  · rw [Set.disjoint_left]
    rintro v ⟨i, rfl⟩ ⟨j, hj⟩
    have hi : i.1 + 1 < k := by omega
    have hj' : j.1 + 1 < l := by omega
    have h0 := congrArg (fun f : Fin d → ℕ+ ↦ (f ⟨0, by omega⟩ : ℕ)) hj
    have h1 := congrArg (fun f : Fin d → ℕ+ ↦ (f ⟨1, by omega⟩ : ℕ)) hj
    simp only [p, q, hi, hj', ↓reduceDIte, momentDiff_nat] at h0 h1
    let a₁ : ℕ := (idx ⟨i.1, by omega⟩ : ℕ)
    let a₂ : ℕ := (idx ⟨i.1 + 1, by omega⟩ : ℕ)
    let b₁ : ℕ := (idx ⟨k + j.1, by omega⟩ : ℕ)
    let b₂ : ℕ := (idx ⟨k + j.1 + 1, by omega⟩ : ℕ)
    have ha12 : a₁ < a₂ := hidx (Fin.lt_def.mpr (by simp))
    have ha2b1 : a₂ < b₁ := hidx (Fin.lt_def.mpr (by simp; omega))
    have hb12 : b₁ < b₂ := hidx (Fin.lt_def.mpr (by simp))
    have hsub0 : b₂ - b₁ = a₂ - a₁ := by simpa [a₁, a₂, b₁, b₂] using h0
    have hsub1 : b₂ ^ 2 - b₁ ^ 2 = a₂ ^ 2 - a₁ ^ 2 := by simpa [a₁, a₂, b₁, b₂] using h1
    rw [Nat.sq_sub_sq b₂ b₁, Nat.sq_sub_sq a₂ a₁, hsub0] at hsub1
    have hpos : 0 < a₂ - a₁ := Nat.sub_pos_of_lt ha12
    have heq_sum : b₂ + b₁ = a₂ + a₁ := mul_right_cancel₀ hpos.ne' hsub1
    omega

/-- **Balaji--Lott--Rice Theorem**: for `1 ≤ d`, `1 ≤ k`, `r : ℕ`, and `d ≤ k - 1`, every
`r`-coloring of `(ℕ+)^d` admits a monochromatic solution `p : Fin k → Fin d → ℕ+` to
`∑ i : Fin (k - 1), p i = p (k - 1)` with `p 0, ..., p (d - 1)` linearly independent over `ℚ`. -/
theorem exists_mono_sum_eq_last_linearIndependent
    {d k r : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hdk : d ≤ k - 1)
    (χ : (Fin d → ℕ+) → Fin r) :
    ∃ (c₀ : Fin r) (p : Fin k → Fin d → ℕ+),
      (∀ i, χ (p i) = c₀) ∧
      (∀ coord : Fin d,
        ∑ i : Fin (k - 1), (p ⟨i.1, by omega⟩ coord : ℕ) = (p ⟨k - 1, by omega⟩ coord : ℕ)) ∧
      LinearIndependent ℚ
        (fun (s : Fin d) (coord : Fin d) ↦ (p ⟨s.1, by omega⟩ coord : ℚ)) := by
  obtain ⟨c₀, idx, hidx, hmono⟩ := exists_mono_momentDiff_clique (d := d) (m := k) χ
  let p : Fin k → Fin d → ℕ+ := fun i ↦
    if hi : i.1 + 1 < k then
      momentDiff (idx ⟨i.1, by omega⟩) (idx ⟨i.1 + 1, by omega⟩) (hidx (Fin.lt_def.mpr (by simp)))
    else
      momentDiff (idx ⟨0, by omega⟩) (idx ⟨k - 1, by omega⟩)
        (hidx (Fin.lt_def.mpr (by simp; omega)))
  refine ⟨c₀, p, fun i ↦ ?_, fun coord ↦ ?_, ?_⟩
  · dsimp only [p]; split_ifs with hi
    · exact hmono _ _ (Fin.lt_def.mpr (by simp))
    · exact hmono _ _ (Fin.lt_def.mpr (by simp; omega))
  · have hrw : (∑ i : Fin (k - 1), (p ⟨i.1, by omega⟩ coord : ℕ)) =
        ∑ t ∈ Finset.range (k - 1),
          if ht : t < k - 1 then (p ⟨t, by omega⟩ coord : ℕ) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun t ↦
        if ht : t < k - 1 then (p ⟨t, by omega⟩ coord : ℕ) else 0)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    rw [hrw, ← Nat.Ico_zero_eq_range]
    have hp_pref : ∑ t ∈ Finset.Ico 0 (k - 1),
          (if ht : t < k - 1 then (p ⟨t, by omega⟩ coord : ℕ) else 0) =
        (idx ⟨k - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) -
          (idx ⟨0, by omega⟩ : ℕ) ^ (coord.1 + 1) := by
      calc ∑ t ∈ Finset.Ico 0 (k - 1),
            (if ht : t < k - 1 then (p ⟨t, by omega⟩ coord : ℕ) else 0)
          = ∑ t ∈ Finset.Ico 0 (k - 1),
              (if ht : t + 1 < k then
                (momentDiff (d := d) (idx ⟨t, by omega⟩) (idx ⟨t + 1, ht⟩)
                  (hidx (Fin.lt_def.mpr (by simp))) coord : ℕ)
              else 0) :=
            Finset.sum_congr rfl fun t ht ↦ by
              have ht1 : t < k - 1 := (Finset.mem_Ico.mp ht).2
              have hlt : t + 1 < k := by omega
              simp [p, ht1, hlt]
        _ = (idx ⟨k - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) -
              (idx ⟨0, by omega⟩ : ℕ) ^ (coord.1 + 1) :=
            sum_momentDiff_telescope idx hidx 0 (k - 1) (Nat.zero_le _) (by omega) coord
    have hnot : ¬ (k - 1) + 1 < k := by omega
    have hp_last : (p ⟨k - 1, by omega⟩ coord : ℕ) =
        (idx ⟨k - 1, by omega⟩ : ℕ) ^ (coord.1 + 1) -
          (idx ⟨0, by omega⟩ : ℕ) ^ (coord.1 + 1) := by
      simp [p, hnot, momentDiff_nat]
    exact hp_pref.trans hp_last.symm
  · let idxP : Fin (d + 1) → ℕ+ := fun u ↦ idx ⟨u.1, by omega⟩
    have hidxP : StrictMono idxP := fun u₁ u₂ h ↦ hidx (Fin.lt_def.mpr (Fin.lt_def.mp h))
    have hli := momentDiff_linearIndependent idxP hidxP
    have hfun : (fun (s : Fin d) (coord : Fin d) ↦ (p ⟨s.1, by omega⟩ coord : ℚ)) =
        (fun (s : Fin d) (coord : Fin d) ↦
          (momentDiff (d := d) (idxP s.castSucc) (idxP s.succ) (hidxP s.castSucc_lt_succ)
            coord : ℚ)) := by
      ext s coord
      have hs : s.1 + 1 < k := by omega
      simp [p, hs, idxP]
    rw [hfun]
    exact hli

end VandermondeRamsey

end Papers.arxiv_2406_17657
