module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted
   run-lengths", arXiv:2410.18458 (v1), https://arxiv.org/abs/2410.18458v1, DOI:
   https://doi.org/10.1007/s40314-024-03055-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2410_18458.FimmelPartition

import PaperLib.Combinatorics.Words.Period
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Balanced Non-Overlapping Codes

Formalizes Section 3 (`\label{section:balanced}`, L170–L356) of Lidija Stanovnik, Miha Moškon, and
Miha Mraz, *"On maximal almost balanced non-overlapping codes and non-overlapping codes with
restricted run-lengths"* (`arXiv:2410.18458v1`), under standard Lean axioms. (See
`MaximalBalanced.lean` for `\label{proposition:maximal_epsilon_balanced}`.)

## Main declarations

- `Papers.arxiv_2410_18458.epsBalancedPrimitiveWords`,
  `Papers.arxiv_2410_18458.card_epsBalancedPrimitiveWords_repaired`:
  Möbius enumeration of `ε`-balanced primitive words of length `n` with Möbius factor `μ(n / d)`
  and scaled positive-count filter `(n / d) * m`.
- `Papers.arxiv_2410_18458.card_le_epsBalanced_upperBound_repaired`,
  `Papers.arxiv_2410_18458.card_le_epsBalanced_moebius_upperBound_repaired`,
  `Papers.arxiv_2410_18458.card_le_epsBalanced_moebius_real_upperBound_repaired`:
  cyclic-shift and Möbius-inversion upper bounds for Proposition 5.
- `Papers.arxiv_2410_18458.maxBalancedNonOverlappingCard`,
  `Papers.arxiv_2410_18458.max_polarityBalanced_length_two`:
  exact maximum cardinality `S_B(p, q_neg, 2) = p * q_neg` of polarity-balanced non-overlapping
  codes of block length `2`.
- `Papers.arxiv_2410_18458.FimmelPartition.leftBal`,
  `Papers.arxiv_2410_18458.FimmelPartition.rightBal`,
  `Papers.arxiv_2410_18458.FimmelPartition.leftBal_union_rightBal_eq_empty_of_gt`,
  `Papers.arxiv_2410_18458.FimmelPartition.leftBal_union_rightBal_inter_eq_empty_of_ne`,
  `Papers.arxiv_2410_18458.FimmelPartition.leftBal_union_rightBal_eq_biUnion`:
  positive-count refinement `(L_i^j, R_i^j)` and its structural properties.
- `Papers.arxiv_2410_18458.FimmelPartition.code_eq_biUnion_bal`:
  positive-count decomposition of `P.code`.
- `Papers.arxiv_2410_18458.FimmelPartition.epsBalancedCode`,
  `Papers.arxiv_2410_18458.FimmelPartition.epsBalancedCode_eq_filter`,
  `Papers.arxiv_2410_18458.FimmelPartition.epsBalancedCode_isNonOverlapping`,
  `Papers.arxiv_2410_18458.FimmelPartition.epsBalancedCode_isEpsBalanced`:
  extraction of the largest `ε`-balanced code inside `P.code`.
- `Papers.arxiv_2410_18458.FimmelPartition.card_epsBalancedCode_repaired`:
  exact cardinality of `P.epsBalancedCode posSet ε` with lower summation index `⟨k + i - n⟩`.

## Source correspondence

Corresponds to `main.tex` (`\label{section:balanced}`, L170–L356):
- Section 3 first proposition (L173–L178) — `epsBalancedPrimitiveWords`,
  `card_epsBalancedPrimitiveWords_repaired`.
- `\label{balanced:upper_bound}` (L203–L208) — `card_le_epsBalanced_upperBound_repaired`,
  `card_le_epsBalanced_moebius_upperBound_repaired`,
  `card_le_epsBalanced_moebius_real_upperBound_repaired`.
- `\label{proposition:balanced_size_two}` (L214–L246) — `maxBalancedNonOverlappingCard`,
  `max_polarityBalanced_length_two`.
- `\label{proposition:lijrijproperties}` (L250–L267) — `FimmelPartition.leftBal`,
  `FimmelPartition.rightBal`, `FimmelPartition.leftBal_union_rightBal_eq_empty_of_gt`,
  `FimmelPartition.leftBal_union_rightBal_inter_eq_empty_of_ne`,
  `FimmelPartition.leftBal_union_rightBal_eq_biUnion`.
- `\label{proposition:mqntolijrij}` (L271–L295) — `FimmelPartition.code_eq_biUnion_bal`.
- `\label{proposition:mqntobqn}` (L297–L319) — `FimmelPartition.epsBalancedCode`,
  `FimmelPartition.epsBalancedCode_eq_filter`,
  `FimmelPartition.epsBalancedCode_isNonOverlapping`,
  `FimmelPartition.epsBalancedCode_isEpsBalanced`, `FimmelPartition.subset_epsBalancedCode`.
- `\label{proposition:size}` (L321–L336) — `FimmelPartition.card_epsBalancedCode_repaired`.

## Formalization Notes

- Section 3 first proposition (L176) and `\label{balanced:upper_bound}` (L206): the printed sum
  writes `μ(d)` and `(0.5 - ε) d ≤ m ≤ (0.5 + ε) d` instead of `μ(n / d)` and
  `⌈(0.5 - ε) n⌉ ≤ (n / d) m ≤ ⌊(0.5 + ε) n⌋`; see `ErrataCounterexamples.lean` and
  `README.md#formalization-notes`.
- `\label{proposition:size}` (L326): the printed lower limit `j = ⟨i - k⟩` is repaired to
  `j = ⟨k + i - n⟩` matching `\label{proposition:mqntobqn}`; see `ErrataCounterexamples.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

noncomputable instance instDecidableIsEpsBalanced {α : Type*} [DecidableEq α]
    (posSet : Finset α) (ε : ℝ) (w : List α) : Decidable (IsEpsBalanced posSet ε w) := by
  rw [isEpsBalanced_def]
  exact inferInstance

/-! ### Primitive root decomposition and Möbius count of `ε`-balanced primitive words -/

/-- Finite set of `ε`-balanced primitive words of length `n` over finite alphabet `α` with positive
alphabet `posSet`. -/
noncomputable def epsBalancedPrimitiveWords (α : Type*) [Fintype α] [DecidableEq α]
    (posSet : Finset α) (n : ℕ) (ε : ℝ) : Finset (List α) := by
  classical
  exact (List.wordsOfLength α n).filter fun w ↦ IsEpsBalanced posSet ε w ∧ List.IsPrimitive w

lemma epsBalancedPrimitiveWords_def (α : Type*) [Fintype α] [DecidableEq α]
    (posSet : Finset α) (n : ℕ) (ε : ℝ) :
    epsBalancedPrimitiveWords α posSet n ε = by
      classical
      exact (List.wordsOfLength α n).filter
        fun w ↦ IsEpsBalanced posSet ε w ∧ List.IsPrimitive w := by
  rfl

@[simp, grind =] lemma mem_epsBalancedPrimitiveWords_iff {α : Type*} [Fintype α] [DecidableEq α]
    {posSet : Finset α} {n : ℕ} {ε : ℝ} {w : List α} :
    w ∈ epsBalancedPrimitiveWords α posSet n ε ↔
      w.length = n ∧ IsEpsBalanced posSet ε w ∧ List.IsPrimitive w := by
  classical
  change w ∈ (List.wordsOfLength α n).filter
      (fun w ↦ IsEpsBalanced posSet ε w ∧ List.IsPrimitive w) ↔
    w.length = n ∧ IsEpsBalanced posSet ε w ∧ List.IsPrimitive w
  rw [Finset.mem_filter, List.mem_wordsOfLength]

private lemma length_flatten_replicate {α : Type*} (k : ℕ) (u : List α) :
    (List.replicate k u).flatten.length = k * u.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    ring

private lemma posCount_flatten_replicate {α : Type*} [DecidableEq α] (posSet : Finset α)
    (k : ℕ) (u : List α) :
    posCount posSet (List.replicate k u).flatten = k * posCount posSet u := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, posCount_append, ih]
    ring

private lemma getElem_flatten_replicate {α : Type*} {k : ℕ} {u : List α} (hu : 0 < u.length)
    {i : ℕ} (hi : i < (List.replicate k u).flatten.length) :
    (List.replicate k u).flatten[i] = u[i % u.length]'(Nat.mod_lt _ hu) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons] at hi ⊢
    rcases lt_or_ge i u.length with hlt | hge
    · rw [List.getElem_append_left hlt]
      simp [Nat.mod_eq_of_lt hlt]
    · rw [List.getElem_append_right hge]
      have hi' : i - u.length < (List.replicate k u).flatten.length := by
        rw [List.length_append] at hi; omega
      rw [ih hi']
      have hmod : (i - u.length) % u.length = i % u.length := by
        conv_rhs => rw [← Nat.sub_add_cancel hge, Nat.add_mod_right]
      simp [hmod]

private lemma rotate_flatten_replicate {α : Type*} (k : ℕ) (v : List α) :
    (List.replicate k v).flatten.rotate v.length = (List.replicate k v).flatten := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  rcases eq_or_ne v [] with rfl | hv0
  · simp
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv0
  have hflen : (List.replicate k v).flatten.length = k * v.length := length_flatten_replicate k v
  have hdvd : v.length ∣ (List.replicate k v).flatten.length := by
    rw [hflen]; exact dvd_mul_left _ _
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_rotate, getElem_flatten_replicate hv_pos, getElem_flatten_replicate hv_pos hi₂]
  have hmod :
      ((i + v.length) % (List.replicate k v).flatten.length) % v.length = i % v.length := by
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]
  simp only [hmod]

private lemma take_flatten_replicate {α : Type*} {k : ℕ} (hk : 1 ≤ k) (v : List α) :
    (List.replicate k v).flatten.take v.length = v := by
  rcases k with _ | k'
  · omega
  simp [List.replicate_succ]

private lemma rotate_eq_self_iff_forall_mod {α : Type*} {w : List α} {p : ℕ} :
    w.rotate p = w ↔ ∀ (i : ℕ) (hi : i < w.length),
      w[(i + p) % w.length]'(Nat.mod_lt _ (by omega)) = w[i] := by
  constructor
  · intro hrot i hi
    have h1 := congrArg (fun l : List α ↦ l[i]?) hrot
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem hi,
      Option.some.injEq, List.getElem_rotate] at h1
    exact h1
  · intro h
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_rotate]
    exact h i hi₂

private lemma rotate_gcd_eq_self {α : Type*} {w : List α} {a b : ℕ}
    (ha : w.rotate a = w) (hb : w.rotate b = w) : w.rotate (Nat.gcd a b) = w := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  have hlen_z_pos : (0 : ℤ) < (w.length : ℤ) := Nat.cast_pos.mpr hlen
  have hlen_z_ne : (w.length : ℤ) ≠ 0 := ne_of_gt hlen_z_pos
  rw [rotate_eq_self_iff_forall_mod] at ha hb ⊢
  have hshift_nat : ∀ {s : ℕ}, (∀ i (hi : i < w.length),
      w[(i + s) % w.length]'(Nat.mod_lt _ hlen) = w[i]) →
      ∀ (k i : ℕ) (hi : i < w.length),
      w[(i + k * s) % w.length]'(Nat.mod_lt _ hlen) = w[i] := by
    intro s hs k
    induction k with
    | zero => intro i hi; simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      intro i hi
      have hstep : (i + (k + 1) * s) % w.length = ((i + k * s) % w.length + s) % w.length := by
        conv_lhs => rw [Nat.succ_mul, ← add_assoc, Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      have hi' : (i + k * s) % w.length < w.length := Nat.mod_lt _ hlen
      have h1 := hs ((i + k * s) % w.length) hi'
      simp only [← hstep] at h1
      exact h1.trans (ih i hi)
  have hshift_int : ∀ {s : ℕ}, (∀ i (hi : i < w.length),
      w[(i + s) % w.length]'(Nat.mod_lt _ hlen) = w[i]) →
      ∀ (z : ℤ) (x : ℤ),
      w[((x + z * s) % (w.length : ℤ)).toNat]'(by
        have hlt := Int.emod_lt_of_pos (x + z * s) hlen_z_pos
        have hnn := Int.emod_nonneg (x + z * s) hlen_z_ne
        omega) =
      w[(x % (w.length : ℤ)).toNat]'(by
        have hlt := Int.emod_lt_of_pos x hlen_z_pos
        have hnn := Int.emod_nonneg x hlen_z_ne
        omega) := by
    intro s hs z x
    have hnn_x := Int.emod_nonneg x hlen_z_ne
    have hlt_x := Int.emod_lt_of_pos x hlen_z_pos
    rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
    · let i0 : ℕ := (x % (w.length : ℤ)).toNat
      have hi0 : i0 < w.length := by omega
      have hmod_eq : ((x + (k : ℤ) * s) % (w.length : ℤ)).toNat = (i0 + k * s) % w.length := by
        have h1 : (x + (k : ℤ) * s) % (w.length : ℤ) =
            ((i0 + k * s : ℕ) : ℤ) % (w.length : ℤ) := by
          have hi0_cast : (i0 : ℤ) = x % (w.length : ℤ) := Int.toNat_of_nonneg hnn_x
          conv_lhs => rw [Int.add_emod]
          conv_rhs => rw [Nat.cast_add, Nat.cast_mul, hi0_cast, Int.add_emod, Int.emod_emod]
        rw [h1, ← Int.natCast_emod, Int.toNat_natCast]
      simp only [hmod_eq]
      exact hshift_nat hs k i0 hi0
    · let y : ℤ := x + -(k : ℤ) * s
      have hnn_y := Int.emod_nonneg y hlen_z_ne
      have hlt_y := Int.emod_lt_of_pos y hlen_z_pos
      let j0 : ℕ := (y % (w.length : ℤ)).toNat
      have hj0 : j0 < w.length := by omega
      have hx_eq : x = y + (k : ℤ) * s := by simp [y]
      have hmod_eq : (x % (w.length : ℤ)).toNat = (j0 + k * s) % w.length := by
        have h1 : x % (w.length : ℤ) = ((j0 + k * s : ℕ) : ℤ) % (w.length : ℤ) := by
          have hj0_cast : (j0 : ℤ) = y % (w.length : ℤ) := Int.toNat_of_nonneg hnn_y
          conv_lhs => rw [hx_eq, Int.add_emod]
          conv_rhs => rw [Nat.cast_add, Nat.cast_mul, hj0_cast, Int.add_emod, Int.emod_emod]
        rw [h1, ← Int.natCast_emod, Int.toNat_natCast]
      simp only [hmod_eq]
      exact (hshift_nat hs k j0 hj0).symm
  intro i hi
  have hbez := Nat.gcd_eq_gcd_ab a b
  let u_int := Nat.gcdA a b
  let v_int := Nat.gcdB a b
  have h1 := hshift_int ha u_int (i : ℤ)
  have h2 := hshift_int hb v_int ((i : ℤ) + u_int * a)
  have hcomb : (i : ℤ) + u_int * a + v_int * b = (i + Nat.gcd a b : ℕ) := by
    push_cast
    linarith [hbez]
  have hlhs : (((i : ℤ) + u_int * a + v_int * b) % (w.length : ℤ)).toNat =
      (i + Nat.gcd a b) % w.length := by
    rw [hcomb, ← Int.natCast_emod, Int.toNat_natCast]
  have hrhs : ((i : ℤ) % (w.length : ℤ)).toNat = i := by
    rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hi]
  simpa [hlhs, hrhs] using h2.trans h1

private lemma exists_unique_primitive_root {α : Type*} {d : ℕ} (hd : 1 ≤ d) {w : List α}
    (hw : w.length = d) :
    ∃! eu : ℕ × List α,
      eu.1 ∈ d.divisors ∧ eu.2.length = eu.1 ∧ List.IsPrimitive eu.2 ∧
        (List.replicate (d / eu.1) eu.2).flatten = w := by
  classical
  have hex : ∃ e : ℕ, 1 ≤ e ∧ w.rotate e = w := ⟨d, hd, by rw [← hw, List.rotate_length]⟩
  let g := Nat.find hex
  have hg_spec : 1 ≤ g ∧ w.rotate g = w := Nat.find_spec hex
  have hg_min : ∀ m : ℕ, m < g → ¬ (1 ≤ m ∧ w.rotate m = w) := fun m hm ↦ Nat.find_min hex hm
  have hg_dvd : g ∣ d := by
    have hrot_d : w.rotate d = w := by rw [← hw, List.rotate_length]
    have hrot_gcd : w.rotate (Nat.gcd g d) = w := rotate_gcd_eq_self hg_spec.2 hrot_d
    have hgcd_pos : 1 ≤ Nat.gcd g d := Nat.gcd_pos_of_pos_left d hg_spec.1
    have hgcd_le : Nat.gcd g d ≤ g := Nat.gcd_le_left d hg_spec.1
    have hge : g ≤ Nat.gcd g d := by
      by_contra hlt
      exact hg_min (Nat.gcd g d) (Nat.lt_of_not_ge hlt) ⟨hgcd_pos, hrot_gcd⟩
    have heq : Nat.gcd g d = g := le_antisymm hgcd_le hge
    exact heq ▸ Nat.gcd_dvd_right g d
  have hg_le : g ≤ d := Nat.le_of_dvd hd hg_dvd
  let u := w.take g
  have hu_len : u.length = g := List.length_take_of_le (by omega)
  have hw_mod : ∀ i (hi : i < d), w[i]'(by omega) = w[i % g]'(by
      have := Nat.mod_lt i hg_spec.1; omega) := by
    intro i hi
    have hrot_mod := (rotate_eq_self_iff_forall_mod.mp hg_spec.2)
    have hmul : ∀ q (r m : ℕ) (hm : m < d) (hmr : m = r + q * g),
        w[m]'(by omega) = w[r]'(by omega) := by
      intro q
      induction q with
      | zero =>
        intro r m hm hmr
        simp only [zero_mul, add_zero] at hmr
        subst hmr
        rfl
      | succ q ih =>
        intro r m hm hmr
        have hstep_idx : r + (q + 1) * g = (r + q * g) + g := by ring
        have hlt_prev : r + q * g < w.length := by rw [hw]; omega
        have h1 := hrot_mod (r + q * g) hlt_prev
        have hmod : (r + q * g + g) % w.length = m := by
          rw [← hstep_idx, ← hmr, hw, Nat.mod_eq_of_lt hm]
        simp only [hmod] at h1
        exact h1.trans (ih r (r + q * g) (by omega) rfl)
    exact hmul (i / g) (i % g) i hi (by rw [mul_comm]; exact (Nat.mod_add_div i g).symm)
  have hflat : (List.replicate (d / g) u).flatten = w := by
    have hflen : (List.replicate (d / g) u).flatten.length = d := by
      rw [length_flatten_replicate, hu_len, Nat.div_mul_cancel hg_dvd]
    refine List.ext_getElem (by rw [hflen, hw]) fun i hi₁ hi₂ ↦ ?_
    rw [getElem_flatten_replicate (by omega) hi₁]
    simp only [u, hu_len, List.getElem_take]
    exact (hw_mod i (hw ▸ hi₂)).symm
  have hu_prim : List.IsPrimitive u := by
    rw [List.isPrimitive_iff]
    refine ⟨List.ne_nil_of_length_pos (by omega), fun r hr0 hrl hurot ↦ ?_⟩
    rw [hu_len] at hrl
    have hw_rot_r : w.rotate r = w := by
      rw [rotate_eq_self_iff_forall_mod]
      intro i hi
      rw [hw] at hi
      have hurot_mod := rotate_eq_self_iff_forall_mod.mp hurot
      have h1 := hw_mod ((i + r) % d) (Nat.mod_lt _ hd)
      have h2 := hw_mod i hi
      have hmod_g : ((i + r) % d) % g = (i % g + r) % g := by
        rw [Nat.mod_mod_of_dvd _ hg_dvd]
        conv_lhs => rw [Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      have hu1 := hurot_mod (i % g) (by rw [hu_len]; exact Nat.mod_lt _ hg_spec.1)
      simp only [u, hu_len, List.getElem_take] at hu1
      simp only [hw, h1, h2, hmod_g]
      exact hu1
    exact hg_min r hrl ⟨hr0, hw_rot_r⟩
  refine ⟨(g, u), ⟨Nat.mem_divisors.mpr ⟨hg_dvd, by omega⟩, hu_len, hu_prim, hflat⟩, ?_⟩
  rintro ⟨e, v⟩ ⟨he_div, hv_len, hv_prim, hv_flat⟩
  dsimp only at he_div hv_len hv_prim hv_flat
  have he_dvd : e ∣ d := (Nat.mem_divisors.mp he_div).1
  have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd hd
  have he_le : e ≤ d := Nat.le_of_dvd hd he_dvd
  have hde_pos : 1 ≤ d / e := Nat.div_pos he_le he_pos
  have hw_rot_e : w.rotate e = w := by
    have h := rotate_flatten_replicate (d / e) v
    rwa [hv_len, hv_flat] at h
  have hg_dvd_e : g ∣ e := by
    have hrot_gcd : w.rotate (Nat.gcd g e) = w := rotate_gcd_eq_self hg_spec.2 hw_rot_e
    have hgcd_pos : 1 ≤ Nat.gcd g e := Nat.gcd_pos_of_pos_left e hg_spec.1
    have hge : g ≤ Nat.gcd g e := by
      by_contra hlt
      exact hg_min (Nat.gcd g e) (Nat.lt_of_not_ge hlt) ⟨hgcd_pos, hrot_gcd⟩
    have heq : Nat.gcd g e = g := le_antisymm (Nat.gcd_le_left e hg_spec.1) hge
    exact heq ▸ Nat.gcd_dvd_right g e
  have hv_eq_take : v = w.take e := by
    have h := take_flatten_replicate hde_pos v
    rw [hv_len, hv_flat] at h
    exact h.symm
  have he_eq_g : e = g := by
    have hg_le_e : g ≤ e := Nat.le_of_dvd he_pos hg_dvd_e
    rcases eq_or_lt_of_le hg_le_e with rfl | hlt
    · rfl
    · exfalso
      have hv_rot_g : v.rotate g = v := by
        rw [rotate_eq_self_iff_forall_mod]
        intro i hi
        have hi_e : i < e := hv_len ▸ hi
        have hmin_e : min e w.length = e := min_eq_left (hw ▸ he_le)
        have h1 : v[(i + g) % v.length]'(Nat.mod_lt _ (by omega)) =
            w[(i + g) % e]'(by have := Nat.mod_lt (i + g) he_pos; omega) := by
          simp [hv_eq_take, hmin_e]
        have h2 : v[i] = w[i]'(by omega) := by simp [hv_eq_take]
        rw [h1, h2, hw_mod ((i + g) % e) (by have := Nat.mod_lt (i + g) he_pos; omega),
          hw_mod i (by omega)]
        simp [Nat.mod_mod_of_dvd _ hg_dvd_e, Nat.add_mod_right]
      exact (List.isPrimitive_iff.mp hv_prim).2 g hg_spec.1 (hv_len ▸ hlt) hv_rot_g
  subst he_eq_g
  exact Prod.ext rfl hv_eq_take

private lemma card_wordsOfLength_posCount {α : Type*} [Fintype α] [DecidableEq α]
    {posSet negSet : Finset α} (hdisj : Disjoint posSet negSet)
    (hunion : posSet ∪ negSet = Finset.univ) :
    ∀ d m : ℕ,
      ((List.wordsOfLength α d).filter fun w ↦ posCount posSet w = m).card =
        d.choose m * posSet.card ^ m * negSet.card ^ (d - m)
  | 0, 0 => by
    have h0 : List.wordsOfLength α 0 = {[]} := by
      ext w; simp [List.mem_wordsOfLength]
    rw [h0, Finset.filter_singleton]
    simp
  | 0, m + 1 => by
    have h0 : List.wordsOfLength α 0 = {[]} := by
      ext w; simp [List.mem_wordsOfLength]
    rw [h0, Finset.filter_singleton]
    simp
  | d + 1, m => by
    -- Split `wordsOfLength α (d + 1)` by head letter `a ∈ posSet` vs `a ∈ negSet`.
    have hbij : List.wordsOfLength α (d + 1) =
        ((posSet ∪ negSet) ×ˢ List.wordsOfLength α d).image fun p ↦ p.1 :: p.2 := by
      ext w
      simp only [List.mem_wordsOfLength, Finset.mem_image, Finset.mem_product, hunion,
        Finset.mem_univ, true_and, Prod.exists]
      constructor
      · intro hlen
        cases w with
        | nil => simp at hlen
        | cons a xs => exact ⟨a, xs, by simpa using hlen, rfl⟩
      · rintro ⟨a, xs, rfl, rfl⟩; simp
    have hinj : Set.InjOn (fun p : α × List α ↦ p.1 :: p.2)
        ↑((posSet ∪ negSet) ×ˢ List.wordsOfLength α d) := by
      rintro ⟨a₁, l₁⟩ _ ⟨a₂, l₂⟩ _ h
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2
    rw [hbij, Finset.filter_image, Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    rw [Finset.union_product, Finset.filter_union,
      Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) (Finset.disjoint_product.mpr (Or.inl hdisj)))]
    have hpos_part : ((posSet ×ˢ List.wordsOfLength α d).filter
        fun p ↦ posCount posSet (p.1 :: p.2) = m).card =
        if m = 0 then 0
        else posSet.card * (d.choose (m - 1) * posSet.card ^ (m - 1) *
          negSet.card ^ (d - (m - 1))) := by
      have hfilt : (posSet ×ˢ List.wordsOfLength α d).filter
          (fun p ↦ posCount posSet (p.1 :: p.2) = m) =
          posSet ×ˢ ((List.wordsOfLength α d).filter fun xs ↦ posCount posSet xs + 1 = m) := by
        ext ⟨a, xs⟩
        simp only [Finset.mem_filter, Finset.mem_product, posCount_cons]
        constructor
        · rintro ⟨⟨ha, hxs⟩, hm⟩
          simp only [ha, ↓reduceIte] at hm
          exact ⟨ha, hxs, hm⟩
        · rintro ⟨ha, hxs, hm⟩
          exact ⟨⟨ha, hxs⟩, by simp [ha, hm]⟩
      rw [hfilt, Finset.card_product]
      rcases m with _ | m'
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_right_cancel_iff]
        rw [card_wordsOfLength_posCount hdisj hunion d m']
    have hneg_part : ((negSet ×ˢ List.wordsOfLength α d).filter
        fun p ↦ posCount posSet (p.1 :: p.2) = m).card =
        negSet.card * (d.choose m * posSet.card ^ m * negSet.card ^ (d - m)) := by
      have hfilt : (negSet ×ˢ List.wordsOfLength α d).filter
          (fun p ↦ posCount posSet (p.1 :: p.2) = m) =
          negSet ×ˢ ((List.wordsOfLength α d).filter fun xs ↦ posCount posSet xs = m) := by
        ext ⟨a, xs⟩
        simp only [Finset.mem_filter, Finset.mem_product, posCount_cons]
        constructor
        · rintro ⟨⟨ha, hxs⟩, hm⟩
          have hnot : a ∉ posSet := Finset.disjoint_right.mp hdisj ha
          simp only [hnot, ↓reduceIte, add_zero] at hm
          exact ⟨ha, hxs, hm⟩
        · rintro ⟨ha, hxs, hm⟩
          have hnot : a ∉ posSet := Finset.disjoint_right.mp hdisj ha
          exact ⟨⟨ha, hxs⟩, by simp [hnot, hm]⟩
      rw [hfilt, Finset.card_product, card_wordsOfLength_posCount hdisj hunion d m]
    rw [hpos_part, hneg_part]
    rcases m with _ | m'
    · simp only [↓reduceIte, zero_add, Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero,
        pow_succ]
      ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ]
      rcases le_or_gt (m' + 1) d with hle | hgt
      · have hsub1 : d - m' = d - (m' + 1) + 1 := by omega
        have hsub2 : d + 1 - (m' + 1) = d - m' := by omega
        rw [hsub2, hsub1, pow_succ, pow_succ]
        ring
      · have hm_eq_or : m' = d ∨ d < m' := by omega
        rcases hm_eq_or with rfl | hgt'
        · simp [pow_succ]; ring
        · have hc1 : d.choose m' = 0 := Nat.choose_eq_zero_of_lt hgt'
          have hc2 : d.choose (m' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hc1, hc2]

/-- Exact Möbius inversion count of `ε`-balanced primitive words of length `n ≥ 1` over an
alphabet partitioned into `(posSet, negSet)`. -/
theorem card_epsBalancedPrimitiveWords_repaired {α : Type*} [Fintype α] [DecidableEq α]
    {posSet negSet : Finset α} {n : ℕ} (hn : 1 ≤ n) (hdisj : Disjoint posSet negSet)
    (hunion : posSet ∪ negSet = Finset.univ) (ε : ℝ) :
    (#(epsBalancedPrimitiveWords α posSet n ε) : ℤ) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) *
        ((Finset.Icc 0 d).filter fun m ↦
          epsMinPos n ε ≤ (n / d) * m ∧ (n / d) * m ≤ epsMaxPos n ε).sum
          fun m ↦ (d.choose m : ℤ) * (posSet.card : ℤ) ^ m * (negSet.card : ℤ) ^ (d - m) := by
  classical
  let F : ℕ → Finset (List α) := fun d ↦
    (List.wordsOfLength α d).filter fun u ↦
      List.IsPrimitive u ∧
        epsMinPos n ε ≤ (n / d) * posCount posSet u ∧
        (n / d) * posCount posSet u ≤ epsMaxPos n ε
  let G : ℕ → Finset (List α) := fun d ↦
    (List.wordsOfLength α d).filter fun v ↦
      epsMinPos n ε ≤ (n / d) * posCount posSet v ∧
      (n / d) * posCount posSet v ≤ epsMaxPos n ε
  have hFn : F n = epsBalancedPrimitiveWords α posSet n ε := by
    ext w
    simp only [F, Finset.mem_filter, List.mem_wordsOfLength, mem_epsBalancedPrimitiveWords_iff,
      isEpsBalanced_def, Nat.div_self hn, one_mul]
    constructor
    · rintro ⟨rfl, hp, hmin, hmax⟩
      exact ⟨rfl, ⟨hmin, hmax⟩, hp⟩
    · rintro ⟨rfl, ⟨hmin, hmax⟩, hp⟩
      exact ⟨rfl, hp, hmin, hmax⟩
  have hG_sum : ∀ {d : ℕ}, d ∣ n → (#(G d) : ℤ) = ∑ e ∈ d.divisors, (#(F e) : ℤ) := by
    intro d hdn
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn
    norm_cast
    let S := d.divisors.sigma F
    have hS_card : S.card = ∑ e ∈ d.divisors, #(F e) := Finset.card_sigma _ _
    rw [← hS_card]
    symm
    refine Finset.card_bij (fun eu _ ↦ (List.replicate (d / eu.1) eu.2).flatten) ?_ ?_ ?_
    · rintro ⟨e, u⟩ heu
      rcases Finset.mem_sigma.mp heu with ⟨he_div, hu_F⟩
      have he_dvd : e ∣ d := (Nat.mem_divisors.mp he_div).1
      rcases Finset.mem_filter.mp hu_F with ⟨hu_len_mem, _, hmin, hmax⟩
      have hu_len : u.length = e := List.mem_wordsOfLength.mp hu_len_mem
      have hflen : (List.replicate (d / e) u).flatten.length = d := by
        rw [length_flatten_replicate, hu_len, Nat.div_mul_cancel he_dvd]
      have hfpos : posCount posSet (List.replicate (d / e) u).flatten =
          (d / e) * posCount posSet u := posCount_flatten_replicate posSet (d / e) u
      have hmul_div : (n / d) * ((d / e) * posCount posSet u) = (n / e) * posCount posSet u := by
        rw [← mul_assoc]
        congr 1
        have h1 : n / d * d = n := Nat.div_mul_cancel hdn
        have h2 : d / e * e = d := Nat.div_mul_cancel he_dvd
        have h3 : (n / d * (d / e)) * e = n := by
          calc (n / d * (d / e)) * e = n / d * (d / e * e) := by ring
            _ = n / d * d := by rw [h2]
            _ = n := h1
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hd_pos
        exact Nat.eq_div_of_mul_eq_left (by omega) h3
      exact Finset.mem_filter.mpr ⟨List.mem_wordsOfLength.mpr hflen,
        by rwa [hfpos, hmul_div], by rwa [hfpos, hmul_div]⟩
    · rintro ⟨e₁, u₁⟩ h₁ ⟨e₂, u₂⟩ h₂ heq
      rcases Finset.mem_sigma.mp h₁ with ⟨he₁, hu₁⟩
      rcases Finset.mem_sigma.mp h₂ with ⟨he₂, hu₂⟩
      rcases Finset.mem_filter.mp hu₁ with ⟨hu₁_l, hu₁_p, _, _⟩
      rcases Finset.mem_filter.mp hu₂ with ⟨hu₂_l, hu₂_p, _, _⟩
      have he₁_dvd : e₁ ∣ d := (Nat.mem_divisors.mp he₁).1
      have hw_len : (List.replicate (d / e₁) u₁).flatten.length = d := by
        rw [length_flatten_replicate, List.mem_wordsOfLength.mp hu₁_l, Nat.div_mul_cancel he₁_dvd]
      obtain ⟨_, _, huniq⟩ := exists_unique_primitive_root hd_pos hw_len
      have h1 := huniq (e₁, u₁) ⟨he₁, List.mem_wordsOfLength.mp hu₁_l, hu₁_p, rfl⟩
      have h2 := huniq (e₂, u₂) ⟨he₂, List.mem_wordsOfLength.mp hu₂_l, hu₂_p, heq.symm⟩
      have hp := h1.trans h2.symm
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      rfl
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw_l, hmin, hmax⟩
      have hw_len : w.length = d := List.mem_wordsOfLength.mp hw_l
      obtain ⟨⟨e, u⟩, ⟨he_div, hu_len, hu_prim, hflat⟩, _⟩ :=
        exists_unique_primitive_root hd_pos hw_len
      have he_dvd : e ∣ d := (Nat.mem_divisors.mp he_div).1
      have hmul_div : (n / d) * posCount posSet w = (n / e) * posCount posSet u := by
        rw [← hflat, posCount_flatten_replicate, ← mul_assoc]
        congr 1
        have h1 : n / d * d = n := Nat.div_mul_cancel hdn
        have h2 : d / e * e = d := Nat.div_mul_cancel he_dvd
        have h3 : (n / d * (d / e)) * e = n := by
          calc (n / d * (d / e)) * e = n / d * (d / e * e) := by ring
            _ = n / d * d := by rw [h2]
            _ = n := h1
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hd_pos
        exact Nat.eq_div_of_mul_eq_left (by omega) h3
      refine ⟨⟨e, u⟩, Finset.mem_sigma.mpr ⟨he_div, Finset.mem_filter.mpr
        ⟨List.mem_wordsOfLength.mpr hu_len, hu_prim, by rwa [← hmul_div],
          by rwa [← hmul_div]⟩⟩, hflat⟩
  have hmoeb := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on'
    (f := fun e ↦ (#(F e) : ℤ)) (g := fun d ↦ (#(G d) : ℤ))
    {d : ℕ | d ∣ n}
    (fun m d hmd hdn ↦ dvd_trans hmd hdn)
    (fun h0n ↦ by have := zero_dvd_iff.mp h0n; omega)).mp
    (fun d hdn ↦ (hG_sum hdn).symm) n dvd_rfl
  rw [← hFn, ← hmoeb]
  have hanti : ∑ x ∈ n.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 • (#(G x.2) : ℤ) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (#(G d) : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal' (f := fun a b ↦
      ArithmeticFunction.moebius a • (#(G b) : ℤ))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp
  rw [hanti]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  -- Evaluate `#(G d)` by partitioning over `m = posCount posSet v ∈ Icc 0 d`.
  let M := (Finset.Icc 0 d).filter fun m ↦
    epsMinPos n ε ≤ (n / d) * m ∧ (n / d) * m ≤ epsMaxPos n ε
  have hGd_eq : G d = M.biUnion fun m ↦
      (List.wordsOfLength α d).filter fun v ↦ posCount posSet v = m := by
    ext v
    simp only [G, M, Finset.mem_filter, List.mem_wordsOfLength, Finset.mem_biUnion,
      Finset.mem_Icc, zero_le, true_and]
    constructor
    · rintro ⟨hlen, hmin, hmax⟩
      refine ⟨posCount posSet v, ⟨?_, hmin, hmax⟩, hlen, rfl⟩
      exact hlen ▸ posCount_le_length posSet v
    · rintro ⟨m, ⟨_, hmin, hmax⟩, hlen, rfl⟩
      exact ⟨hlen, hmin, hmax⟩
  rw [hGd_eq, Finset.card_biUnion]
  · push_cast
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [card_wordsOfLength_posCount hdisj hunion d m]
    push_cast
    rfl
  · intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)

/-! ### Proposition 5: Upper bound on `ε`-balanced non-overlapping codes -/

private lemma isPrimitive_rotate {α : Type*} {w : List α} (hw : List.IsPrimitive w) (k : ℕ) :
    List.IsPrimitive (w.rotate k) := by
  rw [List.isPrimitive_iff] at hw ⊢
  refine ⟨by simpa using hw.1, fun d hd0 hdl hrot ↦ ?_⟩
  rw [List.length_rotate] at hdl
  have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hw.1
  let r := w.length - k % w.length
  have hkr : k + r = w.length * (k / w.length + 1) := by
    have hdiv := Nat.mod_add_div k w.length
    have hlt := Nat.mod_lt k hlen_pos
    have hmul : w.length * (k / w.length + 1) = w.length * (k / w.length) + w.length :=
      Nat.mul_succ _ _
    omega
  have h1 := congrArg (fun l : List α ↦ l.rotate r) hrot
  simp only [List.rotate_rotate] at h1
  have hmod1 : (k + d + r) % w.length = d := by
    rw [show k + d + r = d + (k + r) by ring, hkr, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hdl]
  have hmod2 : (k + r) % w.length = 0 := by
    rw [hkr, Nat.mul_mod_right]
  rw [← List.rotate_mod w (k + d + r), hmod1, ← List.rotate_mod w (k + r), hmod2,
    List.rotate_zero] at h1
  exact hw.2 d hd0 hdl h1

/-- Every `ε`-balanced non-overlapping code `C` of block length `n ≥ 2` satisfies
`n * C.card ≤ #(epsBalancedPrimitiveWords α posSet n ε)`. -/
theorem card_le_epsBalanced_upperBound_repaired {α : Type*} [Fintype α] [DecidableEq α]
    {posSet : Finset α} {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} {C : Finset (List α)}
    (hC : IsNonOverlapping n C) (hbal : ∀ w ∈ C, IsEpsBalanced posSet ε w) :
    n * C.card ≤ #(epsBalancedPrimitiveWords α posSet n ε) := by
  have hC_len : ∀ w ∈ C, w.length = n := hC.forall_length
  have hsub : ((Finset.range n ×ˢ C).image fun kw ↦ kw.2.rotate kw.1) ⊆
      epsBalancedPrimitiveWords α posSet n ε := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨⟨k, w⟩, hkw, rfl⟩
    rcases Finset.mem_product.mp hkw with ⟨_, hwC⟩
    have hw_len : w.length = n := hC_len w hwC
    have hw_bal := hbal w hwC
    rw [mem_epsBalancedPrimitiveWords_iff]
    refine ⟨by simp [hw_len], ?_, isPrimitive_rotate (hC.isPrimitive hn hwC) k⟩
    rw [isEpsBalanced_def] at hw_bal ⊢
    simpa [posCount_rotate] using hw_bal
  have hinj : Set.InjOn (fun kw : ℕ × List α ↦ kw.2.rotate kw.1)
      ↑(Finset.range n ×ˢ C) := by
    rintro ⟨k₁, w₁⟩ h₁ ⟨k₂, w₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
    rcases h₁ with ⟨hk₁, hw₁⟩
    rcases h₂ with ⟨hk₂, hw₂⟩
    have hlen₁ : w₁.length = n := hC_len w₁ hw₁
    have hlen₂ : w₂.length = n := hC_len w₂ hw₂
    dsimp only at heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exfalso
      have hrot := congrArg (fun l : List α ↦ l.rotate (n - k₁)) heq
      rw [List.rotate_rotate, List.rotate_rotate] at hrot
      have hm1 : (k₁ + (n - k₁)) % w₁.length = 0 := by
        rw [hlen₁, show k₁ + (n - k₁) = n by omega, Nat.mod_self]
      have hm2 : (k₂ + (n - k₁)) % w₂.length = k₂ - k₁ := by
        rw [hlen₂, show k₂ + (n - k₁) = (k₂ - k₁) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [← List.rotate_mod w₁, hm1, List.rotate_zero, ← List.rotate_mod w₂, hm2] at hrot
      exact hC.rotate_notMem hw₂ (by omega) (by omega) (hrot ▸ hw₁)
    · have hrot := congrArg (fun l : List α ↦ l.rotate (n - k₁)) heq
      rw [List.rotate_rotate, List.rotate_rotate] at hrot
      have hm1 : (k₁ + (n - k₁)) % w₁.length = 0 := by
        rw [hlen₁, show k₁ + (n - k₁) = n by omega, Nat.mod_self]
      have hm2 : (k₁ + (n - k₁)) % w₂.length = 0 := by
        rw [hlen₂, show k₁ + (n - k₁) = n by omega, Nat.mod_self]
      rw [← List.rotate_mod w₁, hm1, List.rotate_zero, ← List.rotate_mod w₂, hm2,
        List.rotate_zero] at hrot
      exact Prod.ext rfl hrot
    · exfalso
      have hrot := congrArg (fun l : List α ↦ l.rotate (n - k₂)) heq
      rw [List.rotate_rotate, List.rotate_rotate] at hrot
      have hm2 : (k₂ + (n - k₂)) % w₂.length = 0 := by
        rw [hlen₂, show k₂ + (n - k₂) = n by omega, Nat.mod_self]
      have hm1 : (k₁ + (n - k₂)) % w₁.length = k₁ - k₂ := by
        rw [hlen₁, show k₁ + (n - k₂) = (k₁ - k₂) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [← List.rotate_mod w₁, hm1, ← List.rotate_mod w₂, hm2, List.rotate_zero] at hrot
      exact hC.rotate_notMem hw₁ (by omega) (by omega) (hrot.symm ▸ hw₂)
  calc n * C.card
      = (Finset.range n ×ˢ C).card := by rw [Finset.card_product, Finset.card_range]
    _ = ((Finset.range n ×ˢ C).image fun kw ↦ kw.2.rotate kw.1).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(epsBalancedPrimitiveWords α posSet n ε) := Finset.card_le_card hsub

/-- Repaired Proposition 5, cleared-denominator integer form:
for any `ε`-balanced non-overlapping code `C` of block length `n ≥ 2` over `posSet ⊔ negSet`,
`n * |C|` is bounded above by the repaired Möbius-inversion sum. -/
theorem card_le_epsBalanced_moebius_upperBound_repaired {α : Type*} [Fintype α] [DecidableEq α]
    {posSet negSet : Finset α} (hdisj : Disjoint posSet negSet)
    (hunion : posSet ∪ negSet = Finset.univ) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    {C : Finset (List α)} (hC : IsNonOverlapping n C) (hbal : ∀ w ∈ C, IsEpsBalanced posSet ε w) :
    (n : ℤ) * (C.card : ℤ) ≤
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) *
        ((Finset.Icc 0 d).filter fun m ↦
          epsMinPos n ε ≤ (n / d) * m ∧ (n / d) * m ≤ epsMaxPos n ε).sum
          fun m ↦ (d.choose m : ℤ) * (posSet.card : ℤ) ^ m * (negSet.card : ℤ) ^ (d - m) := by
  rw [← card_epsBalancedPrimitiveWords_repaired (by omega) hdisj hunion ε]
  exact_mod_cast card_le_epsBalanced_upperBound_repaired hn hC hbal

/-- Repaired Proposition 5, real-valued divided form:
`|C| ≤ ∑ d ∣ n, (μ(n / d) / n) * ∑ m, choose d m * |posSet|^m * |negSet|^(d - m)`. -/
theorem card_le_epsBalanced_moebius_real_upperBound_repaired {α : Type*} [Fintype α]
    [DecidableEq α] {posSet negSet : Finset α} (hdisj : Disjoint posSet negSet)
    (hunion : posSet ∪ negSet = Finset.univ) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    {C : Finset (List α)} (hC : IsNonOverlapping n C) (hbal : ∀ w ∈ C, IsEpsBalanced posSet ε w) :
    (C.card : ℝ) ≤
      ∑ d ∈ n.divisors,
        ((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ) / (n : ℝ) *
          ((Finset.Icc 0 d).filter fun m ↦
            epsMinPos n ε ≤ (n / d) * m ∧ (n / d) * m ≤ epsMaxPos n ε).sum
            fun m ↦ (d.choose m : ℝ) * (posSet.card : ℝ) ^ m * (negSet.card : ℝ) ^ (d - m) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hZ := card_le_epsBalanced_moebius_upperBound_repaired hdisj hunion hn hC hbal
  have hR : ((n : ℝ) * (C.card : ℝ)) ≤
      ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ) *
        ((Finset.Icc 0 d).filter fun m ↦
          epsMinPos n ε ≤ (n / d) * m ∧ (n / d) * m ≤ epsMaxPos n ε).sum
          fun m ↦ (d.choose m : ℝ) * (posSet.card : ℝ) ^ m * (negSet.card : ℝ) ^ (d - m) := by
    exact_mod_cast hZ
  calc (C.card : ℝ)
      = ((n : ℝ) * (C.card : ℝ)) / (n : ℝ) := by field_simp [hn_ne]
    _ ≤ (∑ d ∈ n.divisors, ((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ) *
          ((Finset.Icc 0 d).filter fun m ↦
            epsMinPos n ε ≤ (n / d) * m ∧ (n / d) * m ≤ epsMaxPos n ε).sum
            fun m ↦ (d.choose m : ℝ) * (posSet.card : ℝ) ^ m * (negSet.card : ℝ) ^ (d - m)) /
          (n : ℝ) :=
        div_le_div_of_nonneg_right hR hn_pos.le
    _ = ∑ d ∈ n.divisors,
          ((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ) / (n : ℝ) *
            ((Finset.Icc 0 d).filter fun m ↦
              epsMinPos n ε ≤ (n / d) * m ∧ (n / d) * m ≤ epsMaxPos n ε).sum
              fun m ↦
                (d.choose m : ℝ) * (posSet.card : ℝ) ^ m * (negSet.card : ℝ) ^ (d - m) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [div_eq_mul_inv]; ring

/-! ### Proposition 6: Exact maximum size of length-2 polarity-balanced non-overlapping codes -/

/-- Maximum cardinality `S_B(p, q_neg, n)` (generalized to `ε`-balance) of an `ε`-balanced
non-overlapping code of block length `n` over an alphabet with `p` positive symbols and `q_neg`
negative symbols, modeled canonically on `Fin p ⊕ Fin q_neg`. -/
noncomputable def maxBalancedNonOverlappingCard (p q_neg n : ℕ) (ε : ℝ) : ℕ :=
  let posSet : Finset (Fin p ⊕ Fin q_neg) := Finset.univ.image Sum.inl
  ((nonOverlappingCodes (Fin p ⊕ Fin q_neg) n).filter
    fun C ↦ ∀ w ∈ C, IsEpsBalanced posSet ε w).sup Finset.card

lemma maxBalancedNonOverlappingCard_def (p q_neg n : ℕ) (ε : ℝ) :
    maxBalancedNonOverlappingCard p q_neg n ε =
      let posSet : Finset (Fin p ⊕ Fin q_neg) := Finset.univ.image Sum.inl
      ((nonOverlappingCodes (Fin p ⊕ Fin q_neg) n).filter
        fun C ↦ ∀ w ∈ C, IsEpsBalanced posSet ε w).sup Finset.card := by
  rfl

/-- Upper bound `|C| ≤ |Σ_P| |Σ_N|` for any polarity-balanced non-overlapping code of length `2`
over an arbitrary partitioned finite alphabet. -/
theorem card_polarityBalanced_length_two_le {α : Type*} [Fintype α] [DecidableEq α]
    {posSet negSet : Finset α} (hdisj : Disjoint posSet negSet)
    (hunion : posSet ∪ negSet = Finset.univ) {C : Finset (List α)}
    (hC : IsNonOverlapping 2 C) (hbal : ∀ w ∈ C, IsPolarityBalanced posSet w) :
    C.card ≤ posSet.card * negSet.card := by
  rw [isNonOverlapping_iff] at hC
  let L_P := posSet.filter fun a ↦ ∃ b, [a, b] ∈ C
  let R_P := posSet \ L_P
  let L_N := negSet.filter fun a ↦ ∃ b, [a, b] ∈ C
  let R_N := negSet \ L_N
  have hsub : C ⊆ ((L_P ×ˢ R_N).image fun ab ↦ [ab.1, ab.2]) ∪
      ((L_N ×ˢ R_P).image fun ab ↦ [ab.1, ab.2]) := by
    intro w hw
    have hw_len : w.length = 2 := hC.1 w hw
    have hw_pos : posCount posSet w = 1 := by
      have hb := hbal w hw
      rw [isPolarityBalanced_iff_even (by rw [hw_len]; decide), hw_len] at hb
      exact hb
    rcases w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp at hw_len
    · simp at hw_len
    · have hb_not_LP : ∀ x, [x, b] ∈ C → b ∉ L_P ∧ b ∉ L_N := by
        intro x hxb
        refine ⟨fun hbL ↦ ?_, fun hbN ↦ ?_⟩
        · rcases (Finset.mem_filter.mp hbL).2 with ⟨c, hbc⟩
          exact hC.2 [b, c] hbc [x, b] hxb [b] (by simp) (by simp) ⟨[c], rfl⟩ ⟨[x], rfl⟩
        · rcases (Finset.mem_filter.mp hbN).2 with ⟨c, hbc⟩
          exact hC.2 [b, c] hbc [x, b] hxb [b] (by simp) (by simp) ⟨[c], rfl⟩ ⟨[x], rfl⟩
      have ha_univ : a ∈ posSet ∪ negSet := hunion ▸ Finset.mem_univ a
      have hb_univ : b ∈ posSet ∪ negSet := hunion ▸ Finset.mem_univ b
      simp only [posCount_cons, posCount_nil, zero_add] at hw_pos
      rcases Finset.mem_union.mp ha_univ with haP | haN
      · have hbN : b ∈ negSet := by
          rcases Finset.mem_union.mp hb_univ with hbP | hbN
          · simp [haP, hbP] at hw_pos
          · exact hbN
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨haP, b, hw⟩,
            Finset.mem_sdiff.mpr ⟨hbN, (hb_not_LP a hw).2⟩⟩, rfl⟩)
      · have ha_notP : a ∉ posSet := Finset.disjoint_right.mp hdisj haN
        have hbP : b ∈ posSet := by
          rcases Finset.mem_union.mp hb_univ with hbP | hbN
          · exact hbP
          · have hb_notP : b ∉ posSet := Finset.disjoint_right.mp hdisj hbN
            simp [ha_notP, hb_notP] at hw_pos
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨haN, b, hw⟩,
            Finset.mem_sdiff.mpr ⟨hbP, (hb_not_LP a hw).1⟩⟩, rfl⟩)
    · simp at hw_len
  have hLP_le : L_P.card ≤ posSet.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hLN_le : L_N.card ≤ negSet.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hRP : R_P.card = posSet.card - L_P.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hRN : R_N.card = negSet.card - L_N.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hcard_le : C.card ≤ L_P.card * R_N.card + L_N.card * R_P.card := by
    calc C.card
        ≤ (((L_P ×ˢ R_N).image fun ab ↦ [ab.1, ab.2]) ∪
            ((L_N ×ˢ R_P).image fun ab ↦ [ab.1, ab.2])).card := Finset.card_le_card hsub
      _ ≤ ((L_P ×ˢ R_N).image fun ab ↦ [ab.1, ab.2]).card +
            ((L_N ×ˢ R_P).image fun ab ↦ [ab.1, ab.2]).card := Finset.card_union_le _ _
      _ ≤ (L_P ×ˢ R_N).card + (L_N ×ˢ R_P).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = L_P.card * R_N.card + L_N.card * R_P.card := by
          rw [Finset.card_product, Finset.card_product]
  rw [hRP, hRN] at hcard_le
  have hid : L_P.card * (negSet.card - L_N.card) + L_N.card * (posSet.card - L_P.card) +
      ((posSet.card - L_P.card) * (negSet.card - L_N.card) + L_P.card * L_N.card) =
      posSet.card * negSet.card := by
    have hp : L_P.card + (posSet.card - L_P.card) = posSet.card := Nat.add_sub_of_le hLP_le
    have hq : L_N.card + (negSet.card - L_N.card) = negSet.card := Nat.add_sub_of_le hLN_le
    conv_rhs => rw [← hp, ← hq]
    ring
  omega

/-- The maximum size of a polarity-balanced non-overlapping code of block length `2` is
`|Σ_P| |Σ_N|`. -/
theorem max_polarityBalanced_length_two (p q_neg : ℕ) :
    maxBalancedNonOverlappingCard p q_neg 2 0 = p * q_neg := by
  let α := Fin p ⊕ Fin q_neg
  let posSet : Finset α := Finset.univ.image Sum.inl
  let negSet : Finset α := Finset.univ.image Sum.inr
  have hpos_card : posSet.card = p := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hneg_card : negSet.card = q_neg := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]
    intro x hxP hxN
    rcases Finset.mem_image.mp hxP with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hxN with ⟨_, _, h⟩
    cases h
  have hunion : posSet ∪ negSet = Finset.univ := by
    ext x
    simp only [posSet, negSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      iff_true]
    cases x with
    | inl i => exact Or.inl ⟨i, rfl⟩
    | inr j => exact Or.inr ⟨j, rfl⟩
  rw [maxBalancedNonOverlappingCard_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun C hC ↦ ?_
    rcases Finset.mem_filter.mp hC with ⟨hC_no, hC_bal⟩
    calc C.card
        ≤ posSet.card * negSet.card := card_polarityBalanced_length_two_le hdisj hunion
            (mem_nonOverlappingCodes_iff.mp hC_no)
            (fun w hw ↦ by rw [isPolarityBalanced_def]; exact hC_bal w hw)
      _ = p * q_neg := by rw [hpos_card, hneg_card]
  · -- Witness code `C₀ = {[inl i, inr j] | i : Fin p, j : Fin q_neg}` of size `p * q_neg`.
    let C₀ : Finset (List α) := (posSet ×ˢ negSet).image fun ab ↦ [ab.1, ab.2]
    have hC₀_card : C₀.card = p * q_neg := by
      rw [Finset.card_image_of_injOn, Finset.card_product, hpos_card, hneg_card]
      rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [List.cons.injEq, and_true] at h
      exact Prod.ext h.1 h.2
    have hC₀_no : IsNonOverlapping 2 C₀ := by
      rw [isNonOverlapping_iff]
      refine ⟨fun w hw ↦ ?_, fun u hu v hv q hq_ne hq_lt hpref hsuff ↦ ?_⟩
      · rcases Finset.mem_image.mp hw with ⟨_, _, rfl⟩; rfl
      · rcases Finset.mem_image.mp hu with ⟨⟨a₁, b₁⟩, h₁, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨⟨a₂, b₂⟩, h₂, rfl⟩
        rcases Finset.mem_product.mp h₁ with ⟨ha₁, _⟩
        rcases Finset.mem_product.mp h₂ with ⟨_, hb₂⟩
        have hq_len : q.length = 1 := by
          have := List.length_pos_of_ne_nil hq_ne
          simp only [List.length_cons, List.length_nil] at hq_lt
          omega
        rcases q with _ | ⟨x, _ | _⟩
        · simp at hq_len
        · obtain ⟨_, hr⟩ := hpref
          obtain ⟨l, hl⟩ := hsuff
          have hx1 : x = a₁ := by simpa using congrArg List.head? hr
          have hl_len : l.length = 1 := by
            have := congrArg List.length hl; simp at this; omega
          rcases l with _ | ⟨y, _ | _⟩
          · simp at hl_len
          · simp only [List.singleton_append, List.cons.injEq, and_true] at hl
            subst hx1
            exact Finset.disjoint_left.mp hdisj ha₁ (hl.2 ▸ hb₂)
          · simp at hl_len
        · simp at hq_len
    have hC₀_bal : ∀ w ∈ C₀, IsEpsBalanced posSet 0 w := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_product.mp hab with ⟨haP, hbN⟩
      have hb_notP : b ∉ posSet := Finset.disjoint_right.mp hdisj hbN
      have hev : Even ([a, b] : List α).length := ⟨1, rfl⟩
      rw [isEpsBalanced_zero_iff_even hev]
      simp [haP, hb_notP]
    rw [← hC₀_card]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨mem_nonOverlappingCodes_iff.mpr hC₀_no, hC₀_bal⟩)

/-! ### Refined positive-count sets `L_i^j`, `R_i^j` and Propositions 7–9 -/

namespace FimmelPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (P : FimmelPartition α n)

/-- Refined left set `L_i^j` containing all words in `P.left i` with `j` positive letters. -/
def leftBal (posSet : Finset α) (i j : ℕ) : Finset (List α) :=
  (P.left i).filter fun w ↦ posCount posSet w = j

/-- Refined right set `R_i^j` containing all words in `P.right i` with `j` positive letters. -/
def rightBal (posSet : Finset α) (i j : ℕ) : Finset (List α) :=
  (P.right i).filter fun w ↦ posCount posSet w = j

lemma leftBal_def (posSet : Finset α) (i j : ℕ) :
    P.leftBal posSet i j = (P.left i).filter fun w ↦ posCount posSet w = j := by rfl

lemma rightBal_def (posSet : Finset α) (i j : ℕ) :
    P.rightBal posSet i j = (P.right i).filter fun w ↦ posCount posSet w = j := by rfl

@[simp, grind =] lemma mem_leftBal_iff {posSet : Finset α} {i j : ℕ} {w : List α} :
    w ∈ P.leftBal posSet i j ↔ w ∈ P.left i ∧ posCount posSet w = j := by
  rw [leftBal_def, Finset.mem_filter]

@[simp, grind =] lemma mem_rightBal_iff {posSet : Finset α} {i j : ℕ} {w : List α} :
    w ∈ P.rightBal posSet i j ↔ w ∈ P.right i ∧ posCount posSet w = j := by
  rw [rightBal_def, Finset.mem_filter]

lemma leftBal_subset_left (posSet : Finset α) (i j : ℕ) : P.leftBal posSet i j ⊆ P.left i :=
  Finset.filter_subset _ _

lemma rightBal_subset_right (posSet : Finset α) (i j : ℕ) : P.rightBal posSet i j ⊆ P.right i :=
  Finset.filter_subset _ _

lemma leftBal_eq_empty_of_gt (posSet : Finset α) {i j : ℕ} (hij : i < j) :
    P.leftBal posSet i j = ∅ := by
  ext w
  simp only [mem_leftBal_iff, Finset.notMem_empty, iff_false, not_and]
  intro hw hpos
  have hlen := P.length_of_mem_left hw
  have hle := posCount_le_length posSet w
  omega

lemma rightBal_eq_empty_of_gt (posSet : Finset α) {i j : ℕ} (hij : i < j) :
    P.rightBal posSet i j = ∅ := by
  ext w
  simp only [mem_rightBal_iff, Finset.notMem_empty, iff_false, not_and]
  intro hw hpos
  have hlen := P.length_of_mem_right hw
  have hle := posCount_le_length posSet w
  omega

/-- If `j > i`, then `L_i^j ∪ R_i^j = ∅`. -/
theorem leftBal_union_rightBal_eq_empty_of_gt (posSet : Finset α) {i j : ℕ} (hij : i < j) :
    P.leftBal posSet i j ∪ P.rightBal posSet i j = ∅ := by
  rw [P.leftBal_eq_empty_of_gt posSet hij, P.rightBal_eq_empty_of_gt posSet hij,
    Finset.union_empty]

/-- If `j ≠ k`, then `(L_i^j ∪ R_i^j) ∩ (L_i^k ∪ R_i^k) = ∅`. -/
theorem leftBal_union_rightBal_inter_eq_empty_of_ne (posSet : Finset α) (i : ℕ) {j k : ℕ}
    (hjk : j ≠ k) :
    (P.leftBal posSet i j ∪ P.rightBal posSet i j) ∩
      (P.leftBal posSet i k ∪ P.rightBal posSet i k) = ∅ := by
  ext w
  simp only [Finset.mem_inter, Finset.mem_union, mem_leftBal_iff, mem_rightBal_iff,
    Finset.notMem_empty, iff_false]
  rintro ⟨⟨_, hj⟩ | ⟨_, hj⟩, ⟨_, hk⟩ | ⟨_, hk⟩⟩ <;> exact hjk (hj.symm.trans hk)

/-- For `1 < i < n`,
`L_i^j ∪ R_i^j = ⋃_{k=1}^{i-1} ⋃_{m=⟨k+j-i⟩}^{min(j,k)} L_k^m R_{i-k}^{j-m}` (in particular
for `0 ≤ j ≤ i`). -/
theorem leftBal_union_rightBal_eq_biUnion (posSet : Finset α) {i : ℕ} (j : ℕ)
    (hi : 1 < i) (hin : i < n) :
    P.leftBal posSet i j ∪ P.rightBal posSet i j =
      (Finset.Icc 1 (i - 1)).biUnion fun k ↦
        (Finset.Icc (macaulayRamp ((k : ℤ) + j - i)) (min j k)).biUnion fun m ↦
          wordMul (P.leftBal posSet k m) (P.rightBal posSet (i - k) (j - m)) := by
  ext w
  have hunion : w ∈ P.leftBal posSet i j ∪ P.rightBal posSet i j ↔
      w ∈ P.left i ∪ P.right i ∧ posCount posSet w = j := by
    simp only [Finset.mem_union, mem_leftBal_iff, mem_rightBal_iff]
    tauto
  rw [hunion, P.union_step (by omega) hin]
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_wordMul, mem_leftBal_iff, mem_rightBal_iff]
  constructor
  · rintro ⟨⟨k, ⟨hk1, hk2⟩, u, hu, v, hv, rfl⟩, hpos⟩
    rw [posCount_append] at hpos
    have hu_le : posCount posSet u ≤ k := P.length_of_mem_left hu ▸ posCount_le_length posSet u
    have hv_le : posCount posSet v ≤ i - k :=
      P.length_of_mem_right hv ▸ posCount_le_length posSet v
    refine ⟨k, ⟨hk1, hk2⟩, posCount posSet u, ⟨?_, le_min (by omega) hu_le⟩,
      u, ⟨hu, rfl⟩, v, ⟨hv, by omega⟩, rfl⟩
    rw [macaulayRamp_def]
    omega
  · rintro ⟨k, ⟨hk1, hk2⟩, m, ⟨hm1, hm2⟩, u, ⟨hu, rfl⟩, v, ⟨hv, hv_pos⟩, rfl⟩
    have hm_le_j : posCount posSet u ≤ j := le_trans hm2 (min_le_left _ _)
    refine ⟨⟨k, ⟨hk1, hk2⟩, u, hu, v, hv, rfl⟩, ?_⟩
    rw [posCount_append, hv_pos]
    omega

/-- Positive-count decomposition of `P.code = ⋃_{i=1}^{n-1} L_i R_{n-i}` into `L_i^j R_{n-i}^{k-j}`.
-/
theorem code_eq_biUnion_bal (posSet : Finset α) :
    P.code =
      (Finset.Icc 1 (n - 1)).biUnion fun i ↦
        (Finset.Icc 0 i).biUnion fun j ↦
          (Finset.Icc j (n + j - i)).biUnion fun k ↦
            wordMul (P.leftBal posSet i j) (P.rightBal posSet (n - i) (k - j)) := by
  ext w
  simp only [P.mem_code_iff, Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and, mem_wordMul,
    mem_leftBal_iff, mem_rightBal_iff]
  constructor
  · rintro ⟨i, ⟨hi1, hi2⟩, u, hu, v, hv, rfl⟩
    have hu_le : posCount posSet u ≤ i := P.length_of_mem_left hu ▸ posCount_le_length posSet u
    have hv_le : posCount posSet v ≤ n - i :=
      P.length_of_mem_right hv ▸ posCount_le_length posSet v
    refine ⟨i, ⟨hi1, hi2⟩, posCount posSet u, hu_le,
      posCount posSet u + posCount posSet v, ⟨by omega, by omega⟩,
      u, ⟨hu, rfl⟩, v, ⟨hv, by omega⟩, rfl⟩
  · rintro ⟨i, ⟨hi1, hi2⟩, j, _, k, _, u, ⟨hu, _⟩, v, ⟨hv, _⟩, rfl⟩
    exact ⟨i, ⟨hi1, hi2⟩, u, hu, v, hv, rfl⟩

/-- The `ε`-balanced code extracted from `P` via positive-count partition blocks
`L_i^j R_{n-i}^{k-j}`. -/
noncomputable def epsBalancedCode (posSet : Finset α) (ε : ℝ) : Finset (List α) :=
  (Finset.Icc 1 (n - 1)).biUnion fun i ↦
    (Finset.Icc (epsMinPos n ε) (epsMaxPos n ε)).biUnion fun k ↦
      (Finset.Icc (macaulayRamp ((k : ℤ) + i - n)) (min i k)).biUnion fun j ↦
        wordMul (P.leftBal posSet i j) (P.rightBal posSet (n - i) (k - j))

lemma epsBalancedCode_def (posSet : Finset α) (ε : ℝ) :
    P.epsBalancedCode posSet ε =
      (Finset.Icc 1 (n - 1)).biUnion fun i ↦
        (Finset.Icc (epsMinPos n ε) (epsMaxPos n ε)).biUnion fun k ↦
          (Finset.Icc (macaulayRamp ((k : ℤ) + i - n)) (min i k)).biUnion fun j ↦
            wordMul (P.leftBal posSet i j) (P.rightBal posSet (n - i) (k - j)) := by
  rfl

/-- `P.epsBalancedCode posSet ε` equals the exact set of `ε`-balanced codewords in `P.code`. -/
theorem epsBalancedCode_eq_filter (posSet : Finset α) (ε : ℝ) :
    P.epsBalancedCode posSet ε = P.code.filter (IsEpsBalanced posSet ε) := by
  ext w
  simp only [epsBalancedCode_def, Finset.mem_biUnion, Finset.mem_Icc, mem_wordMul,
    mem_leftBal_iff, mem_rightBal_iff, Finset.mem_filter, P.mem_code_iff, isEpsBalanced_def]
  constructor
  · rintro ⟨i, ⟨hi1, hi2⟩, k, ⟨hk1, hk2⟩, j, ⟨_, hj2⟩, u, ⟨hu, hu_pos⟩, v, ⟨hv, hv_pos⟩, rfl⟩
    have hlen : (u ++ v).length = n := by
      rw [List.length_append, P.length_of_mem_left hu, P.length_of_mem_right hv]; omega
    have hj_le_k : j ≤ k := le_trans hj2 (min_le_right _ _)
    have hpos : posCount posSet (u ++ v) = k := by
      rw [posCount_append, hu_pos, hv_pos]; omega
    exact ⟨⟨i, ⟨hi1, hi2⟩, u, hu, v, hv, rfl⟩, by rwa [hlen, hpos], by rwa [hlen, hpos]⟩
  · rintro ⟨⟨i, ⟨hi1, hi2⟩, u, hu, v, hv, rfl⟩, hmin, hmax⟩
    have hlen : (u ++ v).length = n := by
      rw [List.length_append, P.length_of_mem_left hu, P.length_of_mem_right hv]; omega
    rw [hlen] at hmin hmax
    have hu_le : posCount posSet u ≤ i := P.length_of_mem_left hu ▸ posCount_le_length posSet u
    have hv_le : posCount posSet v ≤ n - i :=
      P.length_of_mem_right hv ▸ posCount_le_length posSet v
    refine ⟨i, ⟨hi1, hi2⟩, posCount posSet (u ++ v), ⟨hmin, hmax⟩,
      posCount posSet u, ⟨?_, le_min hu_le (by rw [posCount_append]; omega)⟩,
      u, ⟨hu, rfl⟩, v, ⟨hv, by rw [posCount_append]; omega⟩, rfl⟩
    rw [macaulayRamp_def, posCount_append]
    omega

/-- `P.epsBalancedCode posSet ε` is non-overlapping of block length `n`. -/
theorem epsBalancedCode_isNonOverlapping (posSet : Finset α) (ε : ℝ) :
    IsNonOverlapping n (P.epsBalancedCode posSet ε) := by
  rw [P.epsBalancedCode_eq_filter]
  exact P.code_isNonOverlapping.subset (Finset.filter_subset _ _)

/-- Every codeword of `P.epsBalancedCode posSet ε` is `ε`-balanced. -/
theorem epsBalancedCode_isEpsBalanced (posSet : Finset α) (ε : ℝ) :
    ∀ w ∈ P.epsBalancedCode posSet ε, IsEpsBalanced posSet ε w := by
  intro w hw
  rw [P.epsBalancedCode_eq_filter, Finset.mem_filter] at hw
  exact hw.2

/-- `P.epsBalancedCode posSet ε` contains every `ε`-balanced subcode of `P.code`. -/
theorem subset_epsBalancedCode (posSet : Finset α) (ε : ℝ) {D : Finset (List α)}
    (hD : D ⊆ P.code) (hbal : ∀ w ∈ D, IsEpsBalanced posSet ε w) :
    D ⊆ P.epsBalancedCode posSet ε := by
  rw [P.epsBalancedCode_eq_filter]
  exact fun w hw ↦ Finset.mem_filter.mpr ⟨hD hw, hbal w hw⟩

/-- Exact cardinality of `P.epsBalancedCode posSet ε` with lower summation index `⟨k + i - n⟩`. -/
theorem card_epsBalancedCode_repaired (posSet : Finset α) (ε : ℝ) :
    (P.epsBalancedCode posSet ε).card =
      ∑ i ∈ Finset.Icc 1 (n - 1),
        ∑ k ∈ Finset.Icc (epsMinPos n ε) (epsMaxPos n ε),
          ∑ j ∈ Finset.Icc (macaulayRamp ((k : ℤ) + i - n)) (min i k),
            (P.leftBal posSet i j).card * (P.rightBal posSet (n - i) (k - j)).card := by
  rw [epsBalancedCode_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine card_wordMul_of_injOn fun u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ heq ↦ ?_
        have hsp := P.unique_levelSplit hi hi
          (P.leftBal_subset_left _ _ _ hu₁) (P.rightBal_subset_right _ _ _ hv₁)
          (P.leftBal_subset_left _ _ _ hu₂) (P.rightBal_subset_right _ _ _ hv₂) heq
        exact ⟨hsp.2.1, hsp.2.2⟩
      · intro j₁ _ j₂ _ hj_ne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        rcases mem_wordMul.mp hw₁ with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
        rcases mem_wordMul.mp hw₂ with ⟨u₂, hu₂, v₂, hv₂, heq⟩
        rcases P.mem_leftBal_iff.mp hu₁ with ⟨hu₁L, hu₁_pos⟩
        rcases P.mem_leftBal_iff.mp hu₂ with ⟨hu₂L, hu₂_pos⟩
        have hsp := P.unique_levelSplit hi hi hu₁L (P.rightBal_subset_right _ _ _ hv₁)
          hu₂L (P.rightBal_subset_right _ _ _ hv₂) heq.symm
        exact hj_ne (hu₁_pos.symm.trans (hsp.2.1 ▸ hu₂_pos))
    · intro k₁ _ k₂ _ hk_ne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_biUnion.mp hw₁ with ⟨j₁, hj₁, hm₁⟩
      rcases Finset.mem_biUnion.mp hw₂ with ⟨j₂, hj₂, hm₂⟩
      rcases mem_wordMul.mp hm₁ with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
      rcases mem_wordMul.mp hm₂ with ⟨u₂, hu₂, v₂, hv₂, heq⟩
      have hj₁_le : j₁ ≤ k₁ := le_trans (Finset.mem_Icc.mp hj₁).2 (min_le_right _ _)
      have hj₂_le : j₂ ≤ k₂ := le_trans (Finset.mem_Icc.mp hj₂).2 (min_le_right _ _)
      have hp₁ : posCount posSet (u₁ ++ v₁) = k₁ := by
        rw [posCount_append, (P.mem_leftBal_iff.mp hu₁).2, (P.mem_rightBal_iff.mp hv₁).2]; omega
      have hp₂ : posCount posSet (u₂ ++ v₂) = k₂ := by
        rw [posCount_append, (P.mem_leftBal_iff.mp hu₂).2, (P.mem_rightBal_iff.mp hv₂).2]; omega
      exact hk_ne (hp₁.symm.trans (heq ▸ hp₂))
  · intro i₁ hi₁ i₂ hi₂ hi_ne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_biUnion.mp hw₁ with ⟨k₁, _, hw₁'⟩
    rcases Finset.mem_biUnion.mp hw₁' with ⟨j₁, _, hm₁⟩
    rcases Finset.mem_biUnion.mp hw₂ with ⟨k₂, _, hw₂'⟩
    rcases Finset.mem_biUnion.mp hw₂' with ⟨j₂, _, hm₂⟩
    rcases mem_wordMul.mp hm₁ with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
    rcases mem_wordMul.mp hm₂ with ⟨u₂, hu₂, v₂, hv₂, heq⟩
    exact hi_ne (P.unique_levelSplit hi₁ hi₂
      (P.leftBal_subset_left _ _ _ hu₁) (P.rightBal_subset_right _ _ _ hv₁)
      (P.leftBal_subset_left _ _ _ hu₂) (P.rightBal_subset_right _ _ _ hv₂) heq.symm).1

end FimmelPartition

end Papers.arxiv_2410_18458

