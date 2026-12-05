module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Stefanie Gerke, Gregory Gutin,
   Hui Lei, Heis Parker-Cox, Yacong Zhou, "On the $k$-anti-traceability Conjecture",
   arXiv:2403.19312, https://arxiv.org/abs/2403.19312v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19312.OrderFourLemmas
public import PaperLib.Combinatorics.Digraph.AntiTraceable

import PaperLib.Combinatorics.Digraph.Grunbaum

/-!
# Case 1 Elimination for $f(4) = 8$ (`v₁ → vₛ`)

This module formalizes Case 1 of the proof that `f(4) = 8` in Subsection 2.2 of Bin Chen,
Stefanie Gerke, Gregory Gutin, Hui Lei, Heis Parker-Cox, and Yacong Zhou,
*On the $k$-anti-traceability Conjecture* (`arXiv:2403.19312v1`). Specifically, in a
`4`-anti-traceable oriented graph on `s + 1` vertices (`s ≥ 8` even), a non-spanning longest
anti-directed path `P = v₁ → v₂ ← ... → vₛ` cannot satisfy `v₁ → vₛ`.

All proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_19312.case1_contradiction`

## Source correspondence

- `main.tex:243–249` (Case 1 of Theorem `main4`): `case1_contradiction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_19312

open Finset Digraph

/-! ### Section 1: Private Path Extension and Cyclic Index Helpers -/

private lemma isAlternatingDirs_cons_getElem {V : Type*} {D : Digraph V} {b : Bool}
    {x : V} {L : List V} (hL : L ≠ []) (hL_alt : D.IsAlternatingDirs (!b) L)
    (hx : if b then D.Adj x (L[0]'(List.length_pos_iff.mpr hL))
      else D.Adj (L[0]'(List.length_pos_iff.mpr hL)) x) :
    D.IsAlternatingDirs b (x :: L) := by
  rcases L with _ | ⟨y, ys⟩
  · exact (hL rfl).elim
  · rw [isAlternatingDirs_cons_cons]; exact ⟨hx, hL_alt⟩

private lemma extend_at_path_end {V : Type*} {D : Digraph V} {b : Bool} {M : List V} {z : V}
    (hM : D.IsAntiDirectedPath M) (hM_dir : D.IsAlternatingDirs b M) (hM_len : 1 ≤ M.length)
    (hz_not : z ∉ M)
    (hz : if (b ^^ decide ((M.length - 1) % 2 = 1)) then D.Adj (M[M.length - 1]'(by omega)) z
      else D.Adj z (M[M.length - 1]'(by omega))) :
    D.IsAntiDirectedPath (M ++ [z]) ∧ D.IsAlternatingDirs b (M ++ [z]) ∧
      (M ++ [z]).length = M.length + 1 := by
  have hnd : (M ++ [z]).Nodup := List.nodup_append.mpr
    ⟨hM.nodup, List.nodup_singleton z, fun x hx y hy heq ↦ by
      simp only [List.mem_singleton] at hy; subst hy; subst heq; exact hz_not hx⟩
  have halt : D.IsAlternatingDirs b (M ++ [z]) := by
    rw [isAlternatingDirs_iff_forall_getElem] at hM_dir ⊢
    intro i hi; rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge (i + 1) M.length with hil | hig
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
      exact hM_dir i hil
    · have hieq : i = M.length - 1 := by omega
      subst hieq
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h0 : M.length - 1 + 1 - M.length = 0 := by omega
      simpa [h0] using hz
  exact ⟨⟨by simp, hnd, b, halt⟩, halt, by simp⟩

private lemma isAntiDirectedPath_ofFn {V : Type*} {D : Digraph V} {m : ℕ} (hm : 0 < m)
    (b : Bool) (f : Fin m → V) (hinj : Function.Injective f)
    (halt : ∀ (i : ℕ) (hi : i + 1 < m),
      if (b ^^ decide (i % 2 = 1)) then D.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)
      else D.Adj (f ⟨i + 1, hi⟩) (f ⟨i, by omega⟩)) :
    D.IsAntiDirectedPath (List.ofFn f) ∧ D.IsAlternatingDirs b (List.ofFn f) ∧
      (List.ofFn f).length = m := by
  have hne : List.ofFn f ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_ofFn, List.length_nil] at this; omega
  have hdir : D.IsAlternatingDirs b (List.ofFn f) := by
    rw [isAlternatingDirs_iff_forall_getElem]
    intro i hi; rw [List.length_ofFn] at hi
    simpa [List.getElem_ofFn] using halt i hi
  exact ⟨⟨hne, List.nodup_ofFn.mpr hinj, b, hdir⟩, hdir, List.length_ofFn⟩

private lemma zmod_add_nat_val_mod_two {s : ℕ} (hs : 0 < s) (heven : Even s) (i : ZMod s)
    (k : ℕ) : (i + (k : ZMod s)).val % 2 = (i.val + k) % 2 := by
  have : NeZero s := ⟨by omega⟩
  have h2s : 2 ∣ s := even_iff_two_dvd.mp heven
  have heq : i + (k : ZMod s) = ((i.val + k : ℕ) : ZMod s) := by simp
  rw [heq, ZMod.val_natCast]; exact Nat.mod_mod_of_dvd _ h2s

private lemma zmod_add_one_val_mod_two {s : ℕ} (hs : 0 < s) (heven : Even s) (i : ZMod s) :
    (i + 1).val % 2 = (i.val + 1) % 2 := by
  simpa using zmod_add_nat_val_mod_two hs heven i 1

private lemma zmod_add_two_val_mod_two {s : ℕ} (hs : 0 < s) (heven : Even s) (i : ZMod s) :
    (i + 2).val % 2 = i.val % 2 := by
  have h := zmod_add_nat_val_mod_two hs heven i 2
  simpa [Nat.cast_ofNat, Nat.add_mod] using h

private lemma zmod_natCast_val_mod_two {s : ℕ} (hs : 0 < s) (heven : Even s) (k : ℕ) :
    ((k : ZMod s)).val % 2 = k % 2 := by
  simpa using zmod_add_nat_val_mod_two hs heven (0 : ZMod s) k

private lemma zmod_two_sub_succ_val_mod_two {s : ℕ} (hs : 0 < s) (heven : Even s) (j : ZMod s) :
    (2 - (j + 1)).val % 2 = 1 - j.val % 2 := by
  have : NeZero s := ⟨by omega⟩
  have hsum : (2 - (j + 1)) + ((j + 1).val : ZMod s) = ((2 : ℕ) : ZMod s) := by
    rw [ZMod.natCast_zmod_val, sub_add_cancel, Nat.cast_ofNat]
  have h1 := zmod_add_nat_val_mod_two hs heven (2 - (j + 1)) (j + 1).val
  rw [hsum, zmod_natCast_val_mod_two hs heven 2] at h1
  have hj1 := zmod_add_one_val_mod_two hs heven j
  omega

private lemma zmod_sub_add_cancel_self {s k : ℕ} (hk : k ≤ s) :
    ((s - k : ℕ) : ZMod s) + (k : ZMod s) = 0 := by
  rw [← Nat.cast_add, Nat.sub_add_cancel hk, ZMod.natCast_self]

private def zmodDescSeg {V : Type*} {s : ℕ} (v : ZMod s → V) (a c : ℕ) : List V :=
  List.ofFn fun r : Fin (c - a + 1) ↦ v ((c - r.val : ℕ) : ZMod s)

private lemma zmodDescSeg_length {V : Type*} {s : ℕ} (v : ZMod s → V) (a c : ℕ) :
    (zmodDescSeg v a c).length = c - a + 1 := List.length_ofFn

private lemma zmodDescSeg_ne_nil {V : Type*} {s : ℕ} (v : ZMod s → V) (a c : ℕ) :
    zmodDescSeg v a c ≠ [] := by
  rw [← List.length_pos_iff, zmodDescSeg_length]; omega

private lemma zmodDescSeg_getElem_zero {V : Type*} {s : ℕ} (v : ZMod s → V) (a c : ℕ) :
    (zmodDescSeg v a c)[0]'(by rw [zmodDescSeg_length]; omega) = v (c : ZMod s) := by
  simp [zmodDescSeg]

private lemma zmodDescSeg_getElem_last {V : Type*} {s : ℕ} (v : ZMod s → V) {a c : ℕ}
    (hac : a ≤ c) :
    (zmodDescSeg v a c)[(zmodDescSeg v a c).length - 1]'(by rw [zmodDescSeg_length]; omega) =
      v (a : ZMod s) := by
  simp only [zmodDescSeg, List.getElem_ofFn, List.length_ofFn]
  congr 1; congr 1; omega

private lemma zmodDescSeg_nodup {V : Type*} {s : ℕ} {v : ZMod s → V}
    (hinj : Function.Injective v) {a c : ℕ} (hcs : c < s) : (zmodDescSeg v a c).Nodup := by
  have : NeZero s := ⟨by omega⟩
  refine List.nodup_ofFn.mpr fun r₁ r₂ heq ↦ ?_
  have h1 := congrArg ZMod.val (hinj heq)
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
  exact Fin.ext (by omega)

private lemma zmodDescSeg_mem {V : Type*} {s : ℕ} {v : ZMod s → V}
    (hinj : Function.Injective v) {a c j : ℕ} (hac : a ≤ c) (hcs : c < s) (hjs : j < s) :
    v (j : ZMod s) ∈ zmodDescSeg v a c → a ≤ j ∧ j ≤ c := by
  have : NeZero s := ⟨by omega⟩
  simp only [zmodDescSeg, List.mem_ofFn]
  rintro ⟨r, hr⟩
  have hrlt := r.isLt
  have h1 := congrArg ZMod.val (hinj hr)
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hjs] at h1
  omega

private lemma zmodDescSeg_alt {V : Type*} {D : Digraph V} {s : ℕ} (hs : 0 < s) (heven : Even s)
    {v : ZMod s → V}
    (hcyc : ∀ i : ZMod s,
      if i.val % 2 = 0 then D.Adj (v i) (v (i + 1)) else D.Adj (v (i + 1)) (v i))
    {a c : ℕ} (hac : a ≤ c) :
    D.IsAlternatingDirs (decide (c % 2 = 0)) (zmodDescSeg v a c) := by
  rw [isAlternatingDirs_iff_forall_getElem]
  intro r hr; rw [zmodDescSeg_length] at hr
  simp only [zmodDescSeg, List.getElem_ofFn]
  have hwrap : ((c - (r + 1) : ℕ) : ZMod s) + 1 = ((c - r : ℕ) : ZMod s) := by
    rw [← Nat.cast_one (R := ZMod s), ← Nat.cast_add]; congr 1; omega
  have hstep := hcyc ((c - (r + 1) : ℕ) : ZMod s)
  have hpar := zmod_natCast_val_mod_two hs heven (c - (r + 1))
  rw [hwrap] at hstep
  rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1 <;>
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
  · have hk : ((c - (r + 1) : ℕ) : ZMod s).val % 2 = 1 := by rw [hpar]; omega
    simp only [hk, Nat.one_ne_zero, ↓reduceIte] at hstep
    simpa [hc0, hr0] using hstep
  · have hk : ((c - (r + 1) : ℕ) : ZMod s).val % 2 = 0 := by rw [hpar]; omega
    simp only [hk, ↓reduceIte] at hstep
    simpa [hc0, hr1] using hstep
  · have hk : ((c - (r + 1) : ℕ) : ZMod s).val % 2 = 0 := by rw [hpar]; omega
    simp only [hk, ↓reduceIte] at hstep
    simpa [hc1, hr0] using hstep
  · have hk : ((c - (r + 1) : ℕ) : ZMod s).val % 2 = 1 := by rw [hpar]; omega
    simp only [hk, Nat.one_ne_zero, ↓reduceIte] at hstep
    simpa [hc1, hr1] using hstep

/-! ### Section 2: Case 1 (`v₁ → vₛ`) Elimination -/

private lemma case1_w_forbidden {V : Type*} {D : Digraph V} (hO : D.IsOriented)
    {s : ℕ} (hs8 : 8 ≤ s) (heven : Even s) {v : ZMod s → V} (hinj : Function.Injective v)
    (hcyc : ∀ i : ZMod s,
      if i.val % 2 = 0 then D.Adj (v i) (v (i + 1)) else D.Adj (v (i + 1)) (v i))
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ s) {w : V}
    (hw : ∀ i : ZMod s, v i ≠ w) (i : ZMod s) :
    (i.val % 2 = 0 → ¬ D.Adj (v i) w) ∧ (i.val % 2 = 1 → ¬ D.Adj w (v i)) := by
  have : NeZero s := ⟨by omega⟩
  let f : Fin s → V := fun r ↦ v (i + (r.val : ZMod s))
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ by
    have h1 := add_left_cancel (hinj h)
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
    exact Fin.ext h2
  have hf_alt : ∀ (r : ℕ) (hr : r + 1 < s),
      if (decide (i.val % 2 = 0) ^^ decide (r % 2 = 1)) then
        D.Adj (f ⟨r, by omega⟩) (f ⟨r + 1, hr⟩)
      else D.Adj (f ⟨r + 1, hr⟩) (f ⟨r, by omega⟩) := fun r hr ↦ by
    have hp := zmod_add_nat_val_mod_two (by omega) heven i r
    have hstep := hcyc (i + (r : ZMod s))
    have hpar : (decide (i.val % 2 = 0) ^^ decide (r % 2 = 1)) =
        decide ((i + (r : ZMod s)).val % 2 = 0) := by
      rw [hp]
      rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;>
        rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
        simp [hi, hr, Nat.add_mod]
    simp only [f, hpar]; simpa [Nat.cast_succ, add_assoc] using hstep
  obtain ⟨hQ, _, hQ_len⟩ :=
    isAntiDirectedPath_ofFn (by omega) (decide (i.val % 2 = 0)) f hf_inj hf_alt
  have hQ_max : ∀ R : List V, D.IsAntiDirectedPath R → R.length ≤ (List.ofFn f).length := by
    rw [hQ_len]; exact hmax
  have hwQ : w ∉ List.ofFn f := by rw [List.mem_ofFn]; rintro ⟨r, hr⟩; exact hw _ hr
  have hobs := obser2_endpoints_not_same_dir hO hQ hQ_max (by omega) hwQ
  have hQ0 : (List.ofFn f)[0]'(by omega) = v i := by simp [f]
  have hQ1 : (List.ofFn f)[1]'(by omega) = v (i + 1) := by simp [f]
  rw [hQ0, hQ1] at hobs
  refine ⟨fun hi0 h ↦ ?_, fun hi1 h ↦ ?_⟩
  · have h01 := hcyc i; simp only [hi0, ↓reduceIte] at h01; exact hobs.1 ⟨h, h01⟩
  · have h10 := hcyc i; simp only [hi1, Nat.one_ne_zero, ↓reduceIte] at h10; exact hobs.2.1 ⟨h, h10⟩

private lemma case1_shift1_rev {V : Type*} {D : Digraph V} {s : ℕ} (hs : 0 < s) (heven : Even s)
    {v : ZMod s → V}
    (hcyc : ∀ i : ZMod s,
      if i.val % 2 = 0 then D.Adj (v i) (v (i + 1)) else D.Adj (v (i + 1)) (v i))
    (j : ZMod s) :
    if j.val % 2 = 0 then D.reverse.Adj (v (j + 1)) (v (j + 1 + 1))
    else D.reverse.Adj (v (j + 1 + 1)) (v (j + 1)) := by
  have hj1 := zmod_add_one_val_mod_two hs heven j
  have h := hcyc (j + 1)
  split_ifs with hj0
  · have hpar : (j + 1).val % 2 = 1 := by omega
    simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at h; exact h
  · have hpar : (j + 1).val % 2 = 0 := by omega
    simp only [hpar, ↓reduceIte] at h; exact h

private lemma case1_skip2_even {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {s : ℕ} (hs8 : 8 ≤ s) (heven : Even s) {v : ZMod s → V}
    (hinj : Function.Injective v)
    (hcyc : ∀ i : ZMod s,
      if i.val % 2 = 0 then D.Adj (v i) (v (i + 1)) else D.Adj (v (i + 1)) (v i))
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ s) {w : V}
    (hw : ∀ i : ZMod s, v i ≠ w) {i : ZMod s} (hi0 : i.val % 2 = 0) :
    D.Adj (v i) (v (i + 2)) ∨ D.Adj (v (i + 2)) (v i) := by
  have : NeZero s := ⟨by omega⟩
  have hval : ∀ {a b : ℕ}, a < s → b < s → a ≠ b →
      v (i + (a : ZMod s)) ≠ v (i + (b : ZMod s)) := by
    intro a b ha hb hab heq
    have h1 := congrArg ZMod.val (add_left_cancel (hinj heq))
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1; exact hab h1
  have hp1 : (i + 1).val % 2 = 1 := by
    rw [zmod_add_one_val_mod_two (by omega) heven i, Nat.add_mod, hi0]
  have hp2 : (i + 2).val % 2 = 0 := by rw [zmod_add_two_val_mod_two (by omega) heven i, hi0]
  have h01 : D.Adj (v i) (v (i + 1)) := by simpa [hi0] using hcyc i
  have h21 : D.Adj (v (i + 2)) (v (i + 1)) := by
    have := hcyc (i + 1); simp only [hp1, Nat.one_ne_zero, ↓reduceIte] at this
    rwa [add_assoc, one_add_one_eq_two] at this
  have hn0w := (case1_w_forbidden hO hs8 heven hinj hcyc hmax hw i).1 hi0
  have hnw1 := (case1_w_forbidden hO hs8 heven hinj hcyc hmax hw (i + 1)).2 hp1
  have hn2w := (case1_w_forbidden hO hs8 heven hinj hcyc hmax hw (i + 2)).1 hp2
  have h01_ne : v i ≠ v (i + 1) := by simpa using hval (by omega) (by omega) (by omega : 0 ≠ 1)
  have h02_ne : v i ≠ v (i + 2) := by simpa using hval (by omega) (by omega) (by omega : 0 ≠ 2)
  have h12_ne : v (i + 1) ≠ v (i + 2) := by
    simpa using hval (by omega) (by omega) (by omega : 1 ≠ 2)
  refine obser_one hO h4 h01_ne (hw i) h02_ne (hw (i + 1)) h12_ne (hw (i + 2)).symm
    fun x y hx hy hxy ↦ ?_
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first | (simp only [and_self, or_true, true_or]; done) |
      exact (hO.isLoopless.not_adj_self _ hxy).elim |
      exact (hO h01 hxy).elim | exact (hO h21 hxy).elim |
      exact (hn0w hxy).elim | exact (hnw1 hxy).elim | exact (hn2w hxy).elim

private lemma case1_skip2_adj {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {s : ℕ} (hs8 : 8 ≤ s) (heven : Even s) {v : ZMod s → V}
    (hinj : Function.Injective v)
    (hcyc : ∀ i : ZMod s,
      if i.val % 2 = 0 then D.Adj (v i) (v (i + 1)) else D.Adj (v (i + 1)) (v i))
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ s) {w : V}
    (hw : ∀ i : ZMod s, v i ≠ w) (i : ZMod s) :
    D.Adj (v i) (v (i + 2)) ∨ D.Adj (v (i + 2)) (v i) := by
  rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
  · exact case1_skip2_even hO h4 hs8 heven hinj hcyc hmax hw hi0
  · have : NeZero s := ⟨by omega⟩
    have hm1 : (i - 1).val % 2 = 0 := by
      have := zmod_add_one_val_mod_two (by omega) heven (i - 1)
      rw [sub_add_cancel, hi1] at this; omega
    have hrev := case1_skip2_even (isOriented_reverse_iff.mpr hO)
      ((isKAntiTraceable_reverse_iff D 4).mpr h4) hs8 heven (v := fun j ↦ v (j + 1))
      (fun a b hab ↦ add_right_cancel (hinj hab)) (case1_shift1_rev (by omega) heven hcyc)
      (fun Q hQ ↦ hmax Q ((isAntiDirectedPath_reverse_digraph_iff D Q).mp hQ))
      (fun j ↦ hw (j + 1)) hm1
    have h1 : i - 1 + 1 = i := sub_add_cancel i 1
    have h2 : i - 1 + 2 + 1 = i + 2 := by ring
    simpa [reverse_adj, h1, h2, or_comm] using hrev

private lemma case1_step0_half {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {s : ℕ} (hs8 : 8 ≤ s) (heven : Even s) {v : ZMod s → V}
    (hinj : Function.Injective v)
    (hcyc : ∀ i : ZMod s,
      if i.val % 2 = 0 then D.Adj (v i) (v (i + 1)) else D.Adj (v (i + 1)) (v i))
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ s) {w : V}
    (hw : ∀ i : ZMod s, v i ≠ w) (h02 : D.Adj (v 0) (v 2)) :
    D.Adj w (v 2) ∧ D.Adj (v 3) (v 1) := by
  have : NeZero s := ⟨by omega⟩
  have h2s := Nat.even_iff.mp heven
  have hval : ∀ {a b : ℕ}, a < s → b < s → a ≠ b → v (a : ZMod s) ≠ v (b : ZMod s) := by
    intro a b ha hb hab heq
    have h1 := congrArg ZMod.val (hinj heq)
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1; exact hab h1
  have hp0 : (0 : ZMod s).val % 2 = 0 := by simp
  have hp1 : (1 : ZMod s).val % 2 = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
  have hp2 : (2 : ZMod s).val % 2 = 0 := by
    rw [← Nat.cast_ofNat]; exact zmod_natCast_val_mod_two (by omega) heven 2
  have h01 : D.Adj (v 0) (v 1) := by simpa [hp0] using hcyc 0
  have h21 : D.Adj (v 2) (v 1) := by
    have := hcyc 1; simp only [hp1, Nat.one_ne_zero, ↓reduceIte] at this
    rwa [one_add_one_eq_two] at this
  have hn0w := (case1_w_forbidden hO hs8 heven hinj hcyc hmax hw 0).1 hp0
  have hnw1 := (case1_w_forbidden hO hs8 heven hinj hcyc hmax hw 1).2 hp1
  have hn2w := (case1_w_forbidden hO hs8 heven hinj hcyc hmax hw 2).1 hp2
  have hne02 : v 0 ≠ v 2 := by simpa using hval (by omega) (by omega) (by omega : 0 ≠ 2)
  have hne01 : v 0 ≠ v 1 := by simpa using hval (by omega) (by omega) (by omega : 0 ≠ 1)
  have hne12 : v 1 ≠ v 2 := by simpa using hval (by omega) (by omega) (by omega : 1 ≠ 2)
  have hw2 : D.Adj w (v 2) := by
    have hobs := obser_three hO h4 hne02 hne01 (hw 0) hne12.symm (hw 2) (hw 1)
      (.inl fun x y hx hy hxy ↦ by
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first | (simp only [and_self, or_true, true_or]; done) |
            exact (hO.isLoopless.not_adj_self _ hxy).elim |
            exact (hO h02 hxy).elim | exact (hO h21 hxy).elim |
            exact (hnw1 hxy).elim | exact (hn0w hxy).elim)
    exact hobs.2.resolve_left hn2w
  have h31 : D.Adj (v 3) (v 1) := by
    have h123 : (1 + 2 : ZMod s) = 3 := by ring
    rcases case1_skip2_adj hO h4 hs8 heven hinj hcyc hmax hw 1 with h13 | h31
    · exfalso; rw [h123] at h13
      have h0s1 : D.Adj (v 0) (v ((s - 1 : ℕ) : ZMod s)) := by
        have hps1 : ((s - 1 : ℕ) : ZMod s).val % 2 = 1 := by
          rw [zmod_natCast_val_mod_two (by omega) heven (s - 1)]; omega
        have hc := hcyc ((s - 1 : ℕ) : ZMod s)
        simp only [hps1, Nat.one_ne_zero, ↓reduceIte] at hc
        have hwrap : ((s - 1 : ℕ) : ZMod s) + 1 = 0 := by
          simpa using zmod_sub_add_cancel_self (s := s) (k := 1) (by omega)
        rwa [hwrap] at hc
      let S := zmodDescSeg v 3 (s - 1)
      have hS_dir : D.IsAlternatingDirs false S := by
        simpa [show (s - 1) % 2 ≠ 0 by omega] using
          zmodDescSeg_alt (by omega) heven hcyc (a := 3) (c := s - 1) (by omega)
      have hS_nd := zmodDescSeg_nodup hinj (a := 3) (c := s - 1) (by omega)
      have hS_mem := fun j hj ↦
        zmodDescSeg_mem hinj (a := 3) (c := s - 1) (j := j) (by omega) (by omega) hj
      have hS_ext := extend_at_path_end (z := v 1)
        ⟨zmodDescSeg_ne_nil v _ _, hS_nd, false, hS_dir⟩ hS_dir
        (by rw [zmodDescSeg_length]; omega)
        (fun hm ↦ by have := (hS_mem 1 (by omega) (by simpa using hm)).1; omega)
        (by
          have hp : (false ^^ decide ((S.length - 1) % 2 = 1)) = false := by
            rw [zmodDescSeg_length]
            have hpar : (s - 1 - 3) % 2 = 0 := by omega
            simp [hpar]
          rw [hp, zmodDescSeg_getElem_last v (by omega)]
          simpa [Nat.cast_ofNat] using h13)
      have hQ_alt : D.IsAlternatingDirs true (w :: v 2 :: v 0 :: (S ++ [v 1])) := by
        refine isAlternatingDirs_cons_getElem (by simp)
          (isAlternatingDirs_cons_getElem (by simp)
            (isAlternatingDirs_cons_getElem (by simp) (by simpa using hS_ext.2.1) ?_)
            (by simpa using h02)) (by simpa using hw2)
        · rw [List.getElem_append_left (by rw [zmodDescSeg_length]; omega),
            zmodDescSeg_getElem_zero]; exact h0s1
      have hQ_nd : (w :: v 2 :: v 0 :: (S ++ [v 1])).Nodup := by
        refine List.nodup_cons.mpr ⟨fun h ↦ ?_, List.nodup_cons.mpr ⟨fun h ↦ ?_,
          List.nodup_cons.mpr ⟨fun h ↦ ?_, hS_ext.1.nodup⟩⟩⟩
        · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
            S, zmodDescSeg, List.mem_ofFn] at h
          rcases h with rfl | rfl | ⟨⟨r, hr⟩ | rfl⟩
          · exact hw 2 rfl
          · exact hw 0 rfl
          · exact hw _ hr
          · exact hw 1 rfl
        · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
          rcases h with h20 | hm | h21
          · exact hne02 h20.symm
          · have := (hS_mem 2 (by omega) (by simpa using hm)).1; omega
          · exact hne12 h21.symm
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with hm | h01'
          · have := (hS_mem 0 (by omega) (by simpa using hm)).1; omega
          · exact hne01 h01'
      have hle := hmax _ ⟨by simp, hQ_nd, true, hQ_alt⟩
      simp only [List.length_cons, List.length_append, S, zmodDescSeg_length] at hle
      omega
    · rwa [h123] at h31
  exact ⟨hw2, h31⟩

private lemma case1_step0_full {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {s : ℕ} (hs8 : 8 ≤ s) (heven : Even s) {v : ZMod s → V}
    (hinj : Function.Injective v)
    (hcyc : ∀ i : ZMod s,
      if i.val % 2 = 0 then D.Adj (v i) (v (i + 1)) else D.Adj (v (i + 1)) (v i))
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ s) {w : V}
    (hw : ∀ i : ZMod s, v i ≠ w) (h02 : D.Adj (v 0) (v 2)) :
    D.Adj w (v 2) ∧ D.Adj (v 3) (v 1) ∧ D.Adj (v 3) w ∧ D.Adj (v 2) (v 4) := by
  obtain ⟨hw2, h31⟩ := case1_step0_half hO h4 hs8 heven hinj hcyc hmax hw h02
  have h1 : (0 : ZMod s) + 1 = 1 := zero_add 1
  have h2 : (2 : ZMod s) + 1 = 3 := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_one, ← Nat.cast_add]; rfl
  have h3 : (3 : ZMod s) + 1 = 4 := by
    rw [← Nat.cast_ofNat (n := 3), ← Nat.cast_one, ← Nat.cast_add]; rfl
  have h4' : (1 : ZMod s) + 1 = 2 := one_add_one_eq_two
  obtain ⟨h3w, h24⟩ := case1_step0_half (isOriented_reverse_iff.mpr hO)
    ((isKAntiTraceable_reverse_iff D 4).mpr h4) hs8 heven (v := fun j ↦ v (j + 1))
    (fun a b hab ↦ add_right_cancel (hinj hab)) (case1_shift1_rev (by omega) heven hcyc)
    (fun Q hQ ↦ hmax Q ((isAntiDirectedPath_reverse_digraph_iff D Q).mp hQ))
    (fun j ↦ hw (j + 1)) (by simpa [reverse_adj, h1, h2] using h31)
  rw [reverse_adj, h2] at h3w
  rw [reverse_adj, h3, h4'] at h24
  exact ⟨hw2, h31, h3w, h24⟩

private lemma case1_all_w_and_skip2 {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {s : ℕ} (hs8 : 8 ≤ s) (heven : Even s) {v : ZMod s → V}
    (hinj : Function.Injective v)
    (hcyc : ∀ i : ZMod s,
      if i.val % 2 = 0 then D.Adj (v i) (v (i + 1)) else D.Adj (v (i + 1)) (v i))
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ s) {w : V}
    (hw : ∀ i : ZMod s, v i ≠ w) (h02 : D.Adj (v 0) (v 2)) (i : ZMod s) :
    (i.val % 2 = 0 → D.Adj w (v i) ∧ D.Adj (v i) (v (i + 2))) ∧
    (i.val % 2 = 1 → D.Adj (v i) w ∧ D.Adj (v (i + 2)) (v i)) := by
  have hind : ∀ t : ℕ,
      D.Adj (v ((2 * t : ℕ) : ZMod s)) (v ((2 * t + 2 : ℕ) : ZMod s)) ∧
      D.Adj w (v ((2 * t + 2 : ℕ) : ZMod s)) ∧
      D.Adj (v ((2 * t + 3 : ℕ) : ZMod s)) (v ((2 * t + 1 : ℕ) : ZMod s)) ∧
      D.Adj (v ((2 * t + 3 : ℕ) : ZMod s)) w ∧
      D.Adj (v ((2 * t + 2 : ℕ) : ZMod s)) (v ((2 * t + 4 : ℕ) : ZMod s)) := by
    intro t
    induction t with
    | zero =>
      have hsf := case1_step0_full hO h4 hs8 heven hinj hcyc hmax hw h02
      simpa using ⟨h02, hsf.1, hsf.2.1, hsf.2.2.1, hsf.2.2.2⟩
    | succ t ih =>
      have hshift_cyc : ∀ j : ZMod s,
          if j.val % 2 = 0 then
            D.Adj (v (j + ((2 * (t + 1) : ℕ) : ZMod s)))
              (v (j + 1 + ((2 * (t + 1) : ℕ) : ZMod s)))
          else
            D.Adj (v (j + 1 + ((2 * (t + 1) : ℕ) : ZMod s)))
              (v (j + ((2 * (t + 1) : ℕ) : ZMod s))) := fun j ↦ by
        have hp := zmod_add_nat_val_mod_two (by omega) heven j (2 * (t + 1))
        have hp' : (j + ((2 * (t + 1) : ℕ) : ZMod s)).val % 2 = j.val % 2 := by rw [hp]; omega
        have hstep := hcyc (j + ((2 * (t + 1) : ℕ) : ZMod s))
        rw [hp'] at hstep
        simpa [add_assoc, add_comm (1 : ZMod s)] using hstep
      have h02' : D.Adj (v ((0 : ZMod s) + ((2 * (t + 1) : ℕ) : ZMod s)))
          (v ((2 : ZMod s) + ((2 * (t + 1) : ℕ) : ZMod s))) := by
        have h2a : (0 : ZMod s) + ((2 * (t + 1) : ℕ) : ZMod s) =
            ((2 * t + 2 : ℕ) : ZMod s) := by push_cast; ring
        have h2b : (2 : ZMod s) + ((2 * (t + 1) : ℕ) : ZMod s) =
            ((2 * t + 4 : ℕ) : ZMod s) := by push_cast; ring
        rw [h2a, h2b]; exact ih.2.2.2.2
      have hsf := case1_step0_full hO h4 hs8 heven
        (v := fun j ↦ v (j + ((2 * (t + 1) : ℕ) : ZMod s)))
        (fun a b hab ↦ add_right_cancel (hinj hab)) hshift_cyc hmax (fun j ↦ hw _) h02'
      have ha : ((2 * (t + 1) : ℕ) : ZMod s) = (0 : ZMod s) + ((2 * (t + 1) : ℕ) : ZMod s) :=
        (zero_add _).symm
      have hb : ((2 * (t + 1) + 2 : ℕ) : ZMod s) =
          (2 : ZMod s) + ((2 * (t + 1) : ℕ) : ZMod s) := by
        rw [Nat.cast_add, Nat.cast_ofNat, add_comm]
      have hc : ((2 * (t + 1) + 3 : ℕ) : ZMod s) =
          (3 : ZMod s) + ((2 * (t + 1) : ℕ) : ZMod s) := by
        rw [Nat.cast_add, Nat.cast_ofNat, add_comm]
      have hd : ((2 * (t + 1) + 1 : ℕ) : ZMod s) =
          (1 : ZMod s) + ((2 * (t + 1) : ℕ) : ZMod s) := by
        rw [Nat.cast_add, Nat.cast_one, add_comm]
      have he : ((2 * (t + 1) + 4 : ℕ) : ZMod s) =
          (4 : ZMod s) + ((2 * (t + 1) : ℕ) : ZMod s) := by
        rw [Nat.cast_add, Nat.cast_ofNat, add_comm]
      rw [ha, hb, hc, hd, he]
      exact ⟨h02', hsf.1, hsf.2.1, hsf.2.2.1, hsf.2.2.2⟩
  have : NeZero s := ⟨by omega⟩
  have h2s := Nat.even_iff.mp heven
  refine ⟨fun hi0 ↦ ⟨?_, ?_⟩, fun hi1 ↦ ⟨?_, ?_⟩⟩
  · have h := (hind ((i.val + s - 2) / 2)).2.1
    have hcast : ((2 * ((i.val + s - 2) / 2) + 2 : ℕ) : ZMod s) = i := by
      have hm : 2 * ((i.val + s - 2) / 2) + 2 = i.val + s := by omega
      rw [hm, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
    rwa [hcast] at h
  · have h := (hind (i.val / 2)).1
    have hcast1 : ((2 * (i.val / 2) : ℕ) : ZMod s) = i := by
      have hm : 2 * (i.val / 2) = i.val := by omega
      rw [hm, ZMod.natCast_zmod_val]
    have hcast2 : ((2 * (i.val / 2) + 2 : ℕ) : ZMod s) = i + 2 := by
      have hm : 2 * (i.val / 2) + 2 = i.val + 2 := by omega
      rw [hm, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_ofNat]
    rwa [hcast1, hcast2] at h
  · have h := (hind ((i.val + s - 3) / 2)).2.2.2.1
    have hcast : ((2 * ((i.val + s - 3) / 2) + 3 : ℕ) : ZMod s) = i := by
      have := i.val_lt
      have hm : 2 * ((i.val + s - 3) / 2) + 3 = i.val + s := by omega
      rw [hm, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
    rwa [hcast] at h
  · have h := (hind ((i.val - 1) / 2)).2.2.1
    have hcast1 : ((2 * ((i.val - 1) / 2) + 1 : ℕ) : ZMod s) = i := by
      have hm : 2 * ((i.val - 1) / 2) + 1 = i.val := by omega
      rw [hm, ZMod.natCast_zmod_val]
    have hcast2 : ((2 * ((i.val - 1) / 2) + 3 : ℕ) : ZMod s) = i + 2 := by
      have hm : 2 * ((i.val - 1) / 2) + 3 = i.val + 2 := by omega
      rw [hm, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_ofNat]
    rwa [hcast1, hcast2] at h

private lemma case1_nonadj_zero_contradiction {V : Type*} [Fintype V] {D : Digraph V}
    (hO : D.IsOriented) (h4 : D.IsKAntiTraceable 4) {s : ℕ} (hs8 : 8 ≤ s) (heven : Even s)
    {u : ZMod s → V} (hinj : Function.Injective u)
    (hcyc : ∀ i : ZMod s,
      if i.val % 2 = 0 then D.Adj (u i) (u (i + 1)) else D.Adj (u (i + 1)) (u i))
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ s) {w : V}
    (hw : ∀ i : ZMod s, u i ≠ w) (h02 : D.Adj (u 0) (u 2))
    (k : ZMod s) (hk0 : k ≠ 0) (hnuk : ¬ D.Adj (u 0) (u k) ∧ ¬ D.Adj (u k) (u 0)) : False := by
  have : NeZero s := ⟨by omega⟩
  have h2s := Nat.even_iff.mp heven
  have hall := case1_all_w_and_skip2 hO h4 hs8 heven hinj hcyc hmax hw h02
  have hk_lt : k.val < s := k.val_lt
  have hk_ne0 : k.val ≠ 0 := fun h ↦ hk0 (by rw [← ZMod.natCast_zmod_val k, h, Nat.cast_zero])
  have h01 : D.Adj (u 0) (u 1) := by simpa using hcyc 0
  have h0s1 : D.Adj (u 0) (u ((s - 1 : ℕ) : ZMod s)) := by
    have hp : ((s - 1 : ℕ) : ZMod s).val % 2 = 1 := by
      rw [zmod_natCast_val_mod_two (by omega) heven (s - 1)]; omega
    have hc := hcyc ((s - 1 : ℕ) : ZMod s)
    simp only [hp, Nat.one_ne_zero, ↓reduceIte] at hc
    have hwrap : ((s - 1 : ℕ) : ZMod s) + 1 = 0 := by
      simpa using zmod_sub_add_cancel_self (s := s) (k := 1) (by omega)
    rwa [hwrap] at hc
  have hs20 : D.Adj (u ((s - 2 : ℕ) : ZMod s)) (u 0) := by
    have hp : ((s - 2 : ℕ) : ZMod s).val % 2 = 0 := by
      rw [zmod_natCast_val_mod_two (by omega) heven (s - 2)]; omega
    have h := ((hall ((s - 2 : ℕ) : ZMod s)).1 hp).2
    have hwrap : ((s - 2 : ℕ) : ZMod s) + 2 = 0 := by
      simpa using zmod_sub_add_cancel_self (s := s) (k := 2) (by omega)
    rwa [hwrap] at h
  have hk_ne1 : k.val ≠ 1 := fun h ↦
    hnuk.1 (by rw [← ZMod.natCast_zmod_val k, h, Nat.cast_one]; exact h01)
  have hk_ne2 : k.val ≠ 2 := fun h ↦
    hnuk.1 (by rw [← ZMod.natCast_zmod_val k, h, Nat.cast_ofNat]; exact h02)
  have hk_nes1 : k.val ≠ s - 1 := fun h ↦
    hnuk.1 (by rw [← ZMod.natCast_zmod_val k, h]; exact h0s1)
  have hk_nes2 : k.val ≠ s - 2 := fun h ↦
    hnuk.2 (by rw [← ZMod.natCast_zmod_val k, h]; exact hs20)
  have hk_lo : 3 ≤ k.val := by omega
  have hk_hi : k.val ≤ s - 3 := by omega
  have hval : ∀ {a b : ℕ}, a < s → b < s → a ≠ b → u (a : ZMod s) ≠ u (b : ZMod s) := by
    intro a b ha hb hab heq
    have h1 := congrArg ZMod.val (hinj heq)
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1; exact hab h1
  have hk1_cast : k - 1 = ((k.val - 1 : ℕ) : ZMod s) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k.val), ZMod.natCast_zmod_val, Nat.cast_one]
  have hne_01 : u 0 ≠ u 1 := by simpa using hval (by omega) (by omega) (by omega : 0 ≠ 1)
  have hne_0k : u 0 ≠ u k := by
    simpa [ZMod.natCast_zmod_val] using hval (by omega) hk_lt (by omega : 0 ≠ k.val)
  have hne_1k : u 1 ≠ u k := by
    simpa [ZMod.natCast_zmod_val] using hval (by omega) hk_lt (by omega : 1 ≠ k.val)
  have hne_0km1 : u 0 ≠ u (k - 1) := by
    rw [hk1_cast]; simpa using hval (by omega) (by omega) (by omega : 0 ≠ k.val - 1)
  have hne_km1k : u (k - 1) ≠ u k := by
    have h := hval (by omega : k.val - 1 < s) hk_lt (by omega)
    simpa [hk1_cast, ZMod.natCast_zmod_val] using h
  have hne_1km1 : u 1 ≠ u (k - 1) := by
    rw [hk1_cast]; simpa using hval (by omega) (by omega) (by omega : 1 ≠ k.val - 1)
  have hne_0s1 : u 0 ≠ u ((s - 1 : ℕ) : ZMod s) := by
    simpa using hval (by omega) (by omega) (by omega : 0 ≠ s - 1)
  have hne_ks1 : u k ≠ u ((s - 1 : ℕ) : ZMod s) := by
    have h := hval hk_lt (by omega : s - 1 < s) (by omega)
    simpa [ZMod.natCast_zmod_val] using h
  have hw0 : D.Adj w (u 0) := ((hall 0).1 (by simp)).1
  have h1w : D.Adj (u 1) w :=
    ((hall 1).2 (by rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)])).1
  have hs1w : D.Adj (u ((s - 1 : ℕ) : ZMod s)) w :=
    ((hall ((s - 1 : ℕ) : ZMod s)).2
      (by rw [zmod_natCast_val_mod_two (by omega) heven (s - 1)]; omega)).1
  have hkm1_val : (k - 1).val = k.val - 1 := by
    rw [hk1_cast, ZMod.val_natCast_of_lt (by omega)]
  have htri_km1 :
      (∀ x y, x ∈ ({u k, u (k - 1), w} : Set V) → y ∈ ({u k, u (k - 1), w} : Set V) →
        D.Adj x y →
        (x = u k ∧ y = u (k - 1)) ∨ (x = u (k - 1) ∧ y = w) ∨ (x = w ∧ y = u k)) ∨
      (∀ x y, x ∈ ({u k, u (k - 1), w} : Set V) → y ∈ ({u k, u (k - 1), w} : Set V) →
        D.Adj x y →
        (x = u (k - 1) ∧ y = u k) ∨ (x = w ∧ y = u (k - 1)) ∨ (x = u k ∧ y = w)) := by
    rcases Nat.mod_two_eq_zero_or_one k.val with hk_ev | hk_od
    · left
      have hkm1_p : (k - 1).val % 2 = 1 := by omega
      have ha1 : D.Adj (u k) (u (k - 1)) := by
        have hc := hcyc (k - 1); simp only [hkm1_p, Nat.one_ne_zero, ↓reduceIte] at hc
        rwa [sub_add_cancel] at hc
      have ha2 : D.Adj (u (k - 1)) w := ((hall (k - 1)).2 hkm1_p).1
      have ha3 : D.Adj w (u k) := ((hall k).1 hk_ev).1
      intro x y hx hy hxy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | (simp; done) | exact (hO.isLoopless.not_adj_self _ hxy).elim |
          exact (hO ha1 hxy).elim | exact (hO ha2 hxy).elim | exact (hO ha3 hxy).elim
    · right
      have hkm1_p : (k - 1).val % 2 = 0 := by omega
      have ha1 : D.Adj (u (k - 1)) (u k) := by
        have hc := hcyc (k - 1); simp only [hkm1_p, ↓reduceIte] at hc
        rwa [sub_add_cancel] at hc
      have ha2 : D.Adj w (u (k - 1)) := ((hall (k - 1)).1 hkm1_p).1
      have ha3 : D.Adj (u k) w := ((hall k).2 hk_od).1
      intro x y hx hy hxy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | (simp; done) | exact (hO.isLoopless.not_adj_self _ hxy).elim |
          exact (hO ha1 hxy).elim | exact (hO ha2 hxy).elim | exact (hO ha3 hxy).elim
  have hkm1_0 : D.Adj (u (k - 1)) (u 0) := by
    rcases obser_two hO h4 hne_km1k.symm (hw k) hne_0k.symm (hw (k - 1)) hne_0km1.symm
        (hw 0).symm htri_km1 ⟨hnuk.2, hnuk.1⟩ with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · exact (hO hw0 h).elim
  have hobs_s1 :
      (D.Adj (u ((s - 1 : ℕ) : ZMod s)) (u k) ∧ D.Adj w (u k)) ∨
      (D.Adj (u k) (u ((s - 1 : ℕ) : ZMod s)) ∧ D.Adj (u k) w) :=
    obser_two hO h4 hne_0s1 (hw 0) hne_0k (hw ((s - 1 : ℕ) : ZMod s))
      hne_ks1.symm (hw k).symm
      (.inl fun x y hx hy hxy ↦ by
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | (simp; done) | exact (hO.isLoopless.not_adj_self _ hxy).elim |
            exact (hO h0s1 hxy).elim | exact (hO hs1w hxy).elim | exact (hO hw0 hxy).elim)
      hnuk
  have hobs_1 :
      (D.Adj (u 1) (u k) ∧ D.Adj w (u k)) ∨ (D.Adj (u k) (u 1) ∧ D.Adj (u k) w) :=
    obser_two hO h4 hne_01 (hw 0) hne_0k (hw 1) hne_1k (hw k).symm
      (.inl fun x y hx hy hxy ↦ by
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | (simp; done) | exact (hO.isLoopless.not_adj_self _ hxy).elim |
            exact (hO h01 hxy).elim | exact (hO h1w hxy).elim | exact (hO hw0 hxy).elim)
      hnuk
  rcases Nat.mod_two_eq_zero_or_one k.val with hk_ev | hk_od
  · have hwk : D.Adj w (u k) := ((hall k).1 hk_ev).1
    have h1k : D.Adj (u 1) (u k) := by
      rcases hobs_1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact (hO hwk h).elim
    have hkm1_p : (k - 1).val % 2 = 1 := by omega
    have hkk1 : D.Adj (u k) (u (k - 1)) := by
      have hc := hcyc (k - 1); simp only [hkm1_p, Nat.one_ne_zero, ↓reduceIte] at hc
      rwa [sub_add_cancel] at hc
    have hobs3 := obser_three hO h4 hne_01 hne_0k hne_0km1 hne_1k hne_1km1 hne_km1k.symm
      (.inl fun x y hx hy hxy ↦ by
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first | (simp; done) | exact (hO.isLoopless.not_adj_self _ hxy).elim |
            exact (hO h01 hxy).elim | exact (hO h1k hxy).elim |
            exact (hO hkk1 hxy).elim | exact (hO hkm1_0 hxy).elim)
    rcases hobs3.1 with h | h
    · exact hnuk.1 h
    · exact hnuk.2 h
  · have hkw : D.Adj (u k) w := ((hall k).2 hk_od).1
    have hks1 : D.Adj (u k) (u ((s - 1 : ℕ) : ZMod s)) := by
      rcases hobs_s1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact (hO hkw h).elim
      · exact h
    have hk1 : D.Adj (u k) (u 1) := by
      rcases hobs_1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact (hO hkw h).elim
      · exact h
    let S₁ := zmodDescSeg u 1 (k.val - 1)
    let S₂ := zmodDescSeg u (k.val + 1) (s - 1)
    have hS₁_dir : D.IsAlternatingDirs true S₁ := by
      simpa [show (k.val - 1) % 2 = 0 by omega] using
        zmodDescSeg_alt (by omega) heven hcyc (a := 1) (c := k.val - 1) (by omega)
    have hS₂_dir : D.IsAlternatingDirs false S₂ := by
      simpa [show (s - 1) % 2 ≠ 0 by omega] using
        zmodDescSeg_alt (by omega) heven hcyc (a := k.val + 1) (c := s - 1) (by omega)
    have hS₁_nd := zmodDescSeg_nodup hinj (a := 1) (c := k.val - 1) (by omega)
    have hS₂_nd := zmodDescSeg_nodup hinj (a := k.val + 1) (c := s - 1) (by omega)
    have hS₁_mem := fun j hj ↦ zmodDescSeg_mem hinj (a := 1) (c := k.val - 1) (j := j)
      (by omega) (by omega) hj
    have hS₂_mem := fun j hj ↦ zmodDescSeg_mem hinj (a := k.val + 1) (c := s - 1) (j := j)
      (by omega) (by omega) hj
    have hS₁_ext : D.IsAlternatingDirs true (S₁ ++ [u k]) := by
      refine (extend_at_path_end ⟨zmodDescSeg_ne_nil u _ _, hS₁_nd, true, hS₁_dir⟩ hS₁_dir
        (by rw [zmodDescSeg_length]; omega) (fun hm ↦ ?_) ?_).2.1
      · have := (hS₁_mem k.val (by omega) (by simpa [ZMod.natCast_zmod_val] using hm)).2; omega
      · have hp : (true ^^ decide ((S₁.length - 1) % 2 = 1)) = false := by
          rw [zmodDescSeg_length]; simp; omega
        rw [hp, zmodDescSeg_getElem_last u (by omega)]; simpa using hk1
    have hS₂_cons_dir : D.IsAlternatingDirs true (u k :: S₂) := by
      refine isAlternatingDirs_cons_getElem (zmodDescSeg_ne_nil u _ _) (by simpa using hS₂_dir) ?_
      rw [zmodDescSeg_getElem_zero]; exact hks1
    have hS₁₂_dir : D.IsAlternatingDirs true (S₁ ++ u k :: S₂) := by
      refine IsAlternatingDirs.append (zmodDescSeg_ne_nil u _ _) hS₁_ext hS₂_cons_dir ?_
      rw [zmodDescSeg_length]; simp; omega
    have hQ_alt : D.IsAlternatingDirs true (w :: u 0 :: (S₁ ++ u k :: S₂)) := by
      refine isAlternatingDirs_cons_getElem (by simp)
        (isAlternatingDirs_cons_getElem (by simp) (by simpa using hS₁₂_dir) ?_)
        (by simpa using hw0)
      · rw [List.getElem_append_left (by rw [zmodDescSeg_length]; omega), zmodDescSeg_getElem_zero]
        simpa [hk1_cast] using hkm1_0
    have hS₁₂_nd : (S₁ ++ u k :: S₂).Nodup := by
      refine List.nodup_append.mpr ⟨hS₁_nd, List.nodup_cons.mpr ⟨fun hm ↦ ?_, hS₂_nd⟩, ?_⟩
      · have := (hS₂_mem k.val (by omega) (by simpa [ZMod.natCast_zmod_val] using hm)).1; omega
      · intro x hx y hy heq; subst heq
        simp only [S₁, zmodDescSeg, List.mem_ofFn] at hx
        rcases hx with ⟨r, rfl⟩
        have hlt : k.val - 1 - r.val < s := by omega
        simp only [List.mem_cons] at hy
        rcases hy with hyk | hyS₂
        · have hval_eq := congrArg ZMod.val (hinj hyk)
          rw [ZMod.val_natCast_of_lt hlt] at hval_eq
          omega
        · have hb := hS₂_mem (k.val - 1 - r.val) hlt hyS₂
          omega
    have hQ_nd : (w :: u 0 :: (S₁ ++ u k :: S₂)).Nodup := by
      refine List.nodup_cons.mpr ⟨fun h ↦ ?_, List.nodup_cons.mpr ⟨fun h ↦ ?_, hS₁₂_nd⟩⟩
      · simp only [List.mem_cons, List.mem_append, S₁, S₂, zmodDescSeg, List.mem_ofFn] at h
        rcases h with rfl | ⟨⟨r, hr⟩ | rfl | ⟨r, hr⟩⟩
        · exact hw 0 rfl
        · exact hw _ hr
        · exact hw k rfl
        · exact hw _ hr
      · simp only [List.mem_append, List.mem_cons] at h
        rcases h with hm | heq | hm
        · have := (hS₁_mem 0 (by omega) (by simpa using hm)).1; omega
        · exact hne_0k heq
        · have := (hS₂_mem 0 (by omega) (by simpa using hm)).1; omega
    have hle := hmax _ ⟨by simp, hQ_nd, true, hQ_alt⟩
    simp only [List.length_cons, List.length_append, S₁, S₂, zmodDescSeg_length] at hle
    omega

private lemma case1_contradiction_dir02 {V : Type*} [Fintype V] {D : Digraph V}
    (hO : D.IsOriented) (h4 : D.IsKAntiTraceable 4) {s : ℕ} (hs8 : 8 ≤ s) (heven : Even s)
    (hcard : Fintype.card V = s + 1) {v : ZMod s → V} (hinj : Function.Injective v)
    (hcyc : ∀ i : ZMod s,
      if i.val % 2 = 0 then D.Adj (v i) (v (i + 1)) else D.Adj (v (i + 1)) (v i))
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ s) {w : V}
    (hw : ∀ i : ZMod s, v i ≠ w) (h02 : D.Adj (v 0) (v 2)) : False := by
  classical
  have : NeZero s := ⟨by omega⟩
  have hnotT : ¬ D.IsTournament := by
    intro hT
    obtain ⟨Q, hQ, hQlen⟩ := hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath.mp
      (hT.isAntiTraceable_of_eight_le (by omega))
    have hle := hmax Q hQ; omega
  rw [isTournament_iff_isLoopless_and_forall_ne] at hnotT
  push Not at hnotT
  obtain ⟨x, y, hxy, hnot_xy⟩ := hnotT hO.isLoopless
  have hnxy : ¬ D.Adj x y ∧ ¬ D.Adj y x := by
    rcases hnot_xy with ⟨h1, h2⟩ | h
    · exact absurd h2 (hO h1)
    · exact h
  have hcover : ∀ z : V, z = w ∨ ∃ i : ZMod s, v i = z := by
    let S : Finset V := insert w (Finset.univ.image v)
    have hScard : #S = Fintype.card V := by
      have hw_img : w ∉ Finset.univ.image v := by
        simp only [mem_image, mem_univ, true_and]; rintro ⟨i, hi⟩; exact hw i hi
      rw [card_insert_of_notMem hw_img, card_image_of_injective _ hinj, card_univ, ZMod.card, hcard]
    have hSuniv := eq_univ_of_card S hScard
    intro z; have hz : z ∈ S := hSuniv ▸ mem_univ z; simpa [S] using hz
  have hall := case1_all_w_and_skip2 hO h4 hs8 heven hinj hcyc hmax hw h02
  have hxw : x ≠ w := by
    rintro rfl
    rcases hcover y with rfl | ⟨j, rfl⟩
    · exact hxy rfl
    · rcases Nat.mod_two_eq_zero_or_one j.val with hj0 | hj1
      · exact hnxy.1 ((hall j).1 hj0).1
      · exact hnxy.2 ((hall j).2 hj1).1
  have hyw : y ≠ w := by
    rintro rfl
    rcases hcover x with rfl | ⟨i, rfl⟩
    · exact hxy rfl
    · rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
      · exact hnxy.2 ((hall i).1 hi0).1
      · exact hnxy.1 ((hall i).2 hi1).1
  obtain ⟨i, rfl⟩ := (hcover x).resolve_left hxw
  obtain ⟨j, rfl⟩ := (hcover y).resolve_left hyw
  have hij : i ≠ j := fun h ↦ hxy (congrArg v h)
  have hk0 : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
  rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
  · let u : ZMod s → V := fun r ↦ v (i + r)
    have hu_cyc : ∀ r : ZMod s,
        if r.val % 2 = 0 then D.Adj (u r) (u (r + 1)) else D.Adj (u (r + 1)) (u r) := fun r ↦ by
      have hp := zmod_add_nat_val_mod_two (by omega) heven i r.val
      rw [ZMod.natCast_zmod_val] at hp
      have hp' : (i + r).val % 2 = r.val % 2 := by rw [hp, Nat.add_mod, hi0, zero_add, Nat.mod_mod]
      simpa [u, add_assoc, hp'] using hcyc (i + r)
    have hu02 : D.Adj (u 0) (u 2) := by simpa [u] using ((hall i).1 hi0).2
    exact case1_nonadj_zero_contradiction hO h4 hs8 heven
      (fun a b hab ↦ add_left_cancel (hinj hab)) hu_cyc hmax (fun r ↦ hw (i + r)) hu02
      (j - i) hk0 (by simpa [u, add_sub_cancel] using hnxy)
  · let u : ZMod s → V := fun r ↦ v (i + r)
    have hu_cyc : ∀ r : ZMod s,
        if r.val % 2 = 0 then D.reverse.Adj (u r) (u (r + 1))
        else D.reverse.Adj (u (r + 1)) (u r) := fun r ↦ by
      have hp := zmod_add_nat_val_mod_two (by omega) heven i r.val
      rw [ZMod.natCast_zmod_val] at hp
      have hstep := hcyc (i + r)
      rcases Nat.mod_two_eq_zero_or_one r.val with hr0 | hr1
      · have hp' : (i + r).val % 2 = 1 := by rw [hp]; omega
        simp only [hp', Nat.one_ne_zero, ↓reduceIte] at hstep
        simpa [u, add_assoc, hr0, reverse_adj] using hstep
      · have hp' : (i + r).val % 2 = 0 := by rw [hp]; omega
        simp only [hp', ↓reduceIte] at hstep
        simpa [u, add_assoc, hr1, reverse_adj] using hstep
    have hu02 : D.reverse.Adj (u 0) (u 2) := by
      simpa [u, reverse_adj] using ((hall i).2 hi1).2
    exact case1_nonadj_zero_contradiction (isOriented_reverse_iff.mpr hO)
      ((isKAntiTraceable_reverse_iff D 4).mpr h4) hs8 heven
      (fun a b hab ↦ add_left_cancel (hinj hab)) hu_cyc
      (fun Q hQ ↦ hmax Q ((isAntiDirectedPath_reverse_digraph_iff D Q).mp hQ))
      (fun r ↦ hw (i + r)) hu02 (j - i) hk0
      (by simpa [u, add_sub_cancel, reverse_adj] using And.intro hnxy.2 hnxy.1)

/-- In a `4`-AT oriented graph `D` of order `s + 1`, a non-spanning longest anti-directed path `P`
of even length `s ≥ 8` with `P[0] → P[1]` cannot satisfy `P[0] → P[s - 1]`. -/
theorem case1_contradiction {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {P : List V} (hs8 : 8 ≤ P.length) (heven : Even P.length)
    (hcard : Fintype.card V = P.length + 1) (hP : D.IsAntiDirectedPath P)
    (hdir : D.IsAlternatingDirs true P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length) {w : V} (hw : w ∉ P)
    (h0s : D.Adj P[0] P[P.length - 1]) : False := by
  let s := P.length
  have : NeZero s := ⟨by omega⟩
  have h2s := Nat.even_iff.mp heven
  let v : ZMod s → V := fun i ↦ P[i.val]'(by have := i.val_lt; omega)
  have hinj : Function.Injective v := fun i j heq ↦ by
    have hval := (List.Nodup.getElem_inj_iff hP.nodup).mp heq
    rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, hval]
  have hwv : ∀ i : ZMod s, v i ≠ w := fun i h ↦ hw (h ▸ List.getElem_mem _)
  have hcyc : ∀ i : ZMod s,
      if i.val % 2 = 0 then D.Adj (v i) (v (i + 1)) else D.Adj (v (i + 1)) (v i) := by
    intro i
    rcases Nat.lt_or_ge i.val (s - 1) with hi_lt | hi_ge
    · have hi1 : (i + 1).val = i.val + 1 := by
        have h : i + 1 = ((i.val + 1 : ℕ) : ZMod s) := by simp
        rw [h, ZMod.val_natCast_of_lt (by omega)]
      have hstep := (isAlternatingDirs_iff_forall_getElem.mp hdir) i.val (by omega)
      rcases Nat.mod_two_eq_zero_or_one i.val with hp | hp <;> simpa [v, hi1, hp] using hstep
    · have hi_eq : i.val = s - 1 := by have := i.val_lt; omega
      have hp : i.val % 2 = 1 := by omega
      have hwrap : i + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val i, hi_eq]
        simpa using zmod_sub_add_cancel_self (s := s) (k := 1) (by omega)
      have hi0 : (0 : ZMod s).val = 0 := ZMod.val_zero
      simp only [hp, Nat.one_ne_zero, ↓reduceIte]
      rw [hwrap]; simp only [v, hi0, hi_eq]; exact h0s
  rcases case1_skip2_adj hO h4 hs8 heven hinj hcyc hmax hwv 0 with h02 | h20
  · exact case1_contradiction_dir02 hO h4 hs8 heven hcard hinj hcyc hmax hwv (by simpa using h02)
  · let v' : ZMod s → V := fun j ↦ v (2 - j)
    have hv'_inj : Function.Injective v' := fun a b hab ↦ sub_right_injective (hinj hab)
    have hv'_cyc : ∀ j : ZMod s,
        if j.val % 2 = 0 then D.Adj (v' j) (v' (j + 1)) else D.Adj (v' (j + 1)) (v' j) := by
      intro j
      have hp := zmod_two_sub_succ_val_mod_two (by omega) heven j
      have hc := hcyc (2 - (j + 1))
      have hwrap : (2 - (j + 1)) + 1 = 2 - j := by
        calc (2 - (j + 1)) + 1 = (2 - j - 1) + 1 := by rw [sub_add_eq_sub_sub]
          _ = 2 - j := sub_add_cancel _ _
      rw [hwrap] at hc
      rcases Nat.mod_two_eq_zero_or_one j.val with hj0 | hj1
      · have hpar : (2 - (j + 1)).val % 2 = 1 := by omega
        simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at hc; simpa [v', hj0] using hc
      · have hpar : (2 - (j + 1)).val % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte] at hc; simpa [v', hj1] using hc
    have hv'02 : D.Adj (v' 0) (v' 2) := by simpa [v'] using h20
    exact case1_contradiction_dir02 hO h4 hs8 heven hcard hv'_inj hv'_cyc hmax
      (fun j ↦ hwv (2 - j)) hv'02

end Papers.arxiv_2403_19312
