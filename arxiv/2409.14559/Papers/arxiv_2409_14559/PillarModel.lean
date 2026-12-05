module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Papers.arxiv_2409_14559.BorderProgressions
import CslibFrontier.Foundations.Combinatorics.Multidigraph.BEST
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# PILLAR Model, Binary De Bruijn Sequences, and Adversary Morphism (`arXiv:2409.14559` §5)

This module formalizes the foundational objects for Section 5 of Jakub Radoszewski and Wiktor Zuba,
*"Computing String Covers in Sublinear Time"* (`arXiv:2409.14559`, `main.tex:422-455`):

1. Existence of binary de Bruijn sequences of every order `k ≥ 1`, proved via the BEST theorem
   (`Cslib.Multidigraph.natCard_isEulerianCircuit`).
2. The six primitives of the PILLAR model (`Fragment`, `PillarOp`, `pillarOracle`, `ipmAnswer`,
   and `ipmAnswer_spec`).
3. The length-15 binary morphism `pillarMorphBit`/`pillarMorph` (`ϕ(0) = abababaabaababa`,
   `ϕ(1) = abababaababaaba`), its `aba` cover property, uniqueness of factors of length
   `≥ 15(k + 1) - 1`, and the superprimitivity of every single-bit flip `flipBit (pillarMorph B) i`.

## Main definitions

* `Papers.arxiv_2409_14559.Fragment`: half-open fragment `(idx, l, r)` into a collection.
* `Papers.arxiv_2409_14559.evalFrag`: substring represented by a `Fragment`.
* `Papers.arxiv_2409_14559.ipmAnswer`: exact arithmetic-progression `IPM` answer.
* `Papers.arxiv_2409_14559.PillarOp`: the six PILLAR query primitives.
* `Papers.arxiv_2409_14559.pillarOracle`: exact PILLAR oracle on a string collection.
* `Papers.arxiv_2409_14559.pillarMorphBit`, `pillarMorph`, `flipBit`: Section 5 morphism and
  single-bit flip construction.

## Main results

* `Papers.arxiv_2409_14559.exists_binary_deBruijn`: binary de Bruijn sequences of all orders.
* `Papers.arxiv_2409_14559.ipmAnswer_spec`: exactness of `ipmAnswer` for `0 < |X| ≤ |Y| ≤ 2|X|`.
* `Papers.arxiv_2409_14559.pillarMorph_isCover_aba`: `aba` covers `pillarMorph B`.
* `Papers.arxiv_2409_14559.pillarMorph_unique_long_factor`: uniqueness of factors of length
  `≥ 15 * (k + 1) - 1` in `pillarMorph B_k`.
* `Papers.arxiv_2409_14559.pillarMorph_flip_superprimitive`: every single-bit flip of
  `pillarMorph B` (`|B| ≥ 2`) is superprimitive.
-/

public section

namespace Papers.arxiv_2409_14559

/-! ## Binary De Bruijn Sequences via the BEST Theorem -/

/-- MSB-first `m`-bit representation of a number `v < 2^m`. -/
private def toBits (m : ℕ) (v : Fin (2 ^ m)) : List Bool :=
  (List.range m).map fun i ↦ decide ((v.val / 2 ^ (m - 1 - i)) % 2 = 1)

private theorem length_toBits (m : ℕ) (v : Fin (2 ^ m)) : (toBits m v).length = m := by
  simp [toBits]

private theorem toBits_injective (m : ℕ) : Function.Injective (toBits m) := by
  intro u v huv
  apply Fin.ext
  suffices h : ∀ k ≤ m, u.val / 2 ^ (m - k) = v.val / 2 ^ (m - k) by
    have h0 := h m le_rfl
    simpa using h0
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.sub_zero]
    rw [Nat.div_eq_of_lt u.isLt, Nat.div_eq_of_lt v.isLt]
  | succ k ih =>
    have hprev := ih (by omega)
    have hget : (toBits m u)[k]'(by rw [length_toBits]; omega) =
        (toBits m v)[k]'(by rw [length_toBits]; omega) := by
      simp [huv]
    simp only [toBits, List.getElem_map, List.getElem_range] at hget
    have hmod : (u.val / 2 ^ (m - 1 - k)) % 2 = (v.val / 2 ^ (m - 1 - k)) % 2 := by
      have hu2 : (u.val / 2 ^ (m - 1 - k)) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hv2 : (v.val / 2 ^ (m - 1 - k)) % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases hu1 : (u.val / 2 ^ (m - 1 - k)) % 2 = 1
      · simp only [hu1, decide_true, true_eq_decide_iff] at hget; omega
      · simp only [hu1, decide_false, false_eq_decide_iff] at hget; omega
    have hpow : 2 ^ (m - k) = 2 ^ (m - (k + 1)) * 2 := by
      have hexp : m - k = m - (k + 1) + 1 := by omega
      rw [hexp, Nat.pow_succ]
    have hdiv_u : u.val / 2 ^ (m - (k + 1)) / 2 = u.val / 2 ^ (m - k) := by
      rw [Nat.div_div_eq_div_mul, ← hpow]
    have hdiv_v : v.val / 2 ^ (m - (k + 1)) / 2 = v.val / 2 ^ (m - k) := by
      rw [Nat.div_div_eq_div_mul, ← hpow]
    have hsub : m - 1 - k = m - (k + 1) := by omega
    rw [hsub] at hmod
    have := Nat.div_add_mod (u.val / 2 ^ (m - (k + 1))) 2
    have := Nat.div_add_mod (v.val / 2 ^ (m - (k + 1))) 2
    omega

private theorem toBits_shift {m : ℕ} (hm : 1 ≤ m) (v : Fin (2 ^ m)) (b : Bool) :
    (toBits m v).tail ++ [b] =
      toBits m ⟨(2 * v.val + b.toNat) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ := by
  apply List.ext_getElem
  · simp [length_toBits]; omega
  · intro j hj1 hj2
    rw [length_toBits] at hj2
    by_cases hlast : j < m - 1
    · rw [List.getElem_append_left (by simp [length_toBits]; omega)]
      simp only [List.getElem_tail, toBits, List.getElem_map, List.getElem_range]
      congr 1
      set x := 2 * v.val + b.toNat with hx_def
      set e := m - 1 - j with he_def
      have he_pos : 1 ≤ e := by omega
      have hdiv_mod : (x % 2 ^ m) / 2 ^ e % 2 = x / 2 ^ e % 2 := by
        have hdvd : 2 ^ e * 2 ∣ 2 ^ m := by
          rw [← Nat.pow_succ]
          exact Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨c, hc⟩ := hdvd
        have hq := Nat.div_add_mod x (2 ^ m)
        have hpos : 0 < 2 ^ e := Nat.two_pow_pos e
        have h1 : x / 2 ^ e = x / 2 ^ m * (2 * c) + (x % 2 ^ m) / 2 ^ e := by
          have hmul : 2 ^ m * (x / 2 ^ m) = 2 ^ e * (x / 2 ^ m * (2 * c)) := by
            rw [hc]; ring
          calc x / 2 ^ e
              = (2 ^ m * (x / 2 ^ m) + x % 2 ^ m) / 2 ^ e := by rw [hq]
            _ = (2 ^ e * (x / 2 ^ m * (2 * c)) + x % 2 ^ m) / 2 ^ e := by rw [hmul]
            _ = x / 2 ^ m * (2 * c) + (x % 2 ^ m) / 2 ^ e := Nat.mul_add_div hpos _ _
        have heven : (x / 2 ^ m * (2 * c)) % 2 = 0 := by
          rw [show x / 2 ^ m * (2 * c) = 2 * (x / 2 ^ m * c) by ring]
          exact Nat.mul_mod_right 2 _
        calc (x % 2 ^ m) / 2 ^ e % 2
            = (0 + (x % 2 ^ m) / 2 ^ e % 2) % 2 := by simp
          _ = ((x / 2 ^ m * (2 * c)) % 2 + (x % 2 ^ m) / 2 ^ e % 2) % 2 := by rw [heven]
          _ = (x / 2 ^ m * (2 * c) + (x % 2 ^ m) / 2 ^ e) % 2 := (Nat.add_mod _ _ 2).symm
          _ = x / 2 ^ e % 2 := by rw [← h1]
      have hdiv2 : x / 2 ^ e = v.val / 2 ^ (m - 1 - (j + 1)) := by
        have hexp : e = (m - 1 - (j + 1)) + 1 := by omega
        rw [hexp, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        have hb : b.toNat < 2 := by cases b <;> decide
        have hstep : x / 2 = v.val := by
          rw [hx_def, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]
        rw [hstep]
      exact congrArg (· = 1) (hdiv_mod.trans (congrArg (· % 2) hdiv2)).symm
    · have hj_eq : j = m - 1 := by omega
      subst hj_eq
      rw [List.getElem_append_right (by simp [length_toBits])]
      simp only [List.length_tail, Nat.sub_self, List.getElem_singleton,
        toBits, List.getElem_map, List.getElem_range, Nat.pow_zero, Nat.div_one]
      have hdvd2 : 2 ∣ 2 ^ m := by simpa using Nat.pow_dvd_pow 2 hm
      rw [Nat.mod_mod_of_dvd _ hdvd2]
      cases b <;> simp

/-- Existence of binary de Bruijn sequences of every order `k ≥ 1` (`main.tex:445`):
there exists a binary string `B` of length `2^k + k - 1` whose length-`k` substrings are pairwise
distinct. Proved via the BEST theorem (`Cslib.Multidigraph.natCard_isEulerianCircuit`). -/
theorem exists_binary_deBruijn {k : ℕ} (hk : 1 ≤ k) :
    ∃ B : List Bool, B.length = 2 ^ k + k - 1 ∧
      ∀ i j, i + k ≤ B.length → j + k ≤ B.length →
        subword B i (i + k) = subword B j (j + k) → i = j := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨[false, true], rfl, fun i j hi hj heq ↦ ?_⟩
    have hi' : i ≤ 1 := by simp only [List.length_cons, List.length_nil] at hi; omega
    have hj' : j ≤ 1 := by simp only [List.length_cons, List.length_nil] at hj; omega
    have h0 : subword [false, true] 0 1 = [false] := rfl
    have h1 : subword [false, true] 1 2 = [true] := rfl
    interval_cases i <;> interval_cases j <;> simp_all
  · set m := k - 1 with hm_def
    have hm1 : 1 ≤ m := by omega
    have hk_eq : k = m + 1 := by omega
    let V := Fin (2 ^ m)
    let E := Fin (2 ^ m) × Bool
    let src : E → V := Prod.fst
    let tgt : E → V := fun e ↦
      ⟨(2 * e.1.val + e.2.toNat) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
    have hsrc_card : ∀ v : V, (Finset.univ.filter fun e : E ↦ src e = v).card = 2 := by
      intro v
      have heq : (Finset.univ.filter fun e : E ↦ src e = v) = {(v, false), (v, true)} := by
        ext ⟨u, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, src]
        change u = v ↔ (u, b) = (v, false) ∨ (u, b) = (v, true)
        cases b <;> simp
      have hne : ((v, false) : E) ≠ (v, true) := by
        intro h; exact Bool.noConfusion (congrArg Prod.snd h)
      rw [heq, Finset.card_pair hne]
    have htgt_card : ∀ v : V, (Finset.univ.filter fun e : E ↦ tgt e = v).card = 2 := by
      intro v
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq]
        rw [Nat.pow_succ']
      have hv_half : v.val / 2 < 2 ^ (m - 1) := by have := v.isLt; omega
      let b0 : Bool := decide (v.val % 2 = 1)
      let u0 : V := ⟨v.val / 2, by omega⟩
      let u1 : V := ⟨v.val / 2 + 2 ^ (m - 1), by omega⟩
      have hu_ne : (u0, b0) ≠ (u1, b0) := by
        intro h
        have h1 : u0.val = u1.val := congrArg (fun x : E ↦ x.1.val) h
        have : 0 < 2 ^ (m - 1) := Nat.two_pow_pos _
        dsimp [u0, u1] at h1
        omega
      have heq : (Finset.univ.filter fun e : E ↦ tgt e = v) = {(u0, b0), (u1, b0)} := by
        ext ⟨u, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, tgt]
        change (⟨(2 * u.val + b.toNat) % 2 ^ m, _⟩ : V) = v ↔
          (u, b) = (u0, b0) ∨ (u, b) = (u1, b0)
        rw [Fin.ext_iff, Prod.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
        have hb0_val : b0.toNat = v.val % 2 := by
          dsimp [b0]
          have h2 : v.val % 2 < 2 := Nat.mod_lt _ (by omega)
          by_cases h1 : v.val % 2 = 1
          · simp [h1]
          · simp [h1]; omega
        constructor
        · intro h
          have hval : (2 * u.val + b.toNat) % 2 ^ m = v.val := h
          have hmod2 : (2 * u.val + b.toNat) % 2 = v.val % 2 := by
            have hdvd : 2 ∣ 2 ^ m := by simpa using Nat.pow_dvd_pow 2 hm1
            calc (2 * u.val + b.toNat) % 2
                = ((2 * u.val + b.toNat) % 2 ^ m) % 2 := (Nat.mod_mod_of_dvd _ hdvd).symm
              _ = v.val % 2 := by rw [hval]
          have hb_eq : b = b0 := by
            cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] at hmod2 <;>
              dsimp [b0] <;> simp <;> omega
          have hbound : 2 * u.val + b.toNat < 2 * 2 ^ m := by
            have := u.isLt
            cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
          have hb_lt : b.toNat < 2 := by cases b <;> decide
          by_cases hlt : 2 * u.val + b.toNat < 2 ^ m
          · left
            rw [Nat.mod_eq_of_lt hlt] at hval
            exact ⟨by dsimp [u0]; omega, hb_eq⟩
          · right
            have hmod_sub : (2 * u.val + b.toNat) % 2 ^ m = 2 * u.val + b.toNat - 2 ^ m := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod_sub] at hval
            exact ⟨by dsimp [u1]; omega, hb_eq⟩
        · rintro (⟨hu, hb⟩ | ⟨hu, hb⟩)
          · change (2 * u.val + b.toNat) % 2 ^ m = v.val
            rw [hu, hb]; dsimp [u0]; rw [hb0_val, Nat.div_add_mod, Nat.mod_eq_of_lt v.isLt]
          · change (2 * u.val + b.toNat) % 2 ^ m = v.val
            rw [hu, hb]; dsimp [u1]; rw [hb0_val]
            have h1 : 2 * (v.val / 2 + 2 ^ (m - 1)) + v.val % 2 = 2 ^ m + v.val := by
              have := Nat.div_add_mod v.val 2; omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt v.isLt]
      rw [heq, Finset.card_pair hu_ne]
    have hbal : ∀ v : V,
        (Finset.univ.filter fun e : E ↦ src e = v).card =
          (Finset.univ.filter fun e : E ↦ tgt e = v).card :=
      fun v ↦ (hsrc_card v).trans (htgt_card v).symm
    have hpos : ∀ v : V, ∃ e : E, src e = v := fun v ↦ ⟨(v, false), rfl⟩
    let r : V := ⟨0, Nat.two_pow_pos m⟩
    let e0 : E := (r, false)
    let fArb : {v : V // v ≠ r} → E := fun v ↦ (v.1, false)
    let pMap : V → V := fun v ↦ ⟨(2 * v.val) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
    have hp_iter : ∀ t (v : V), (pMap^[t] v).val = (2 ^ t * v.val) % 2 ^ m := by
      intro t
      induction t with
      | zero => intro v; simp [Nat.mod_eq_of_lt v.isLt]
      | succ t ih =>
        intro v
        rw [Function.iterate_succ_apply']
        dsimp [pMap]
        rw [ih v, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.pow_succ, Nat.mul_comm (2 ^ t) 2]
    have hArb : Cslib.Multidigraph.IsInArborescence src tgt r fArb := by
      rw [Cslib.Multidigraph.isInArborescence_iff_exists_iterate (p := pMap) (fun v ↦ by
        apply Fin.ext; dsimp [pMap, tgt, fArb])]
      refine ⟨fun _ ↦ rfl, fun v ↦ ⟨m, Fin.ext ?_⟩⟩
      rw [hp_iter m v, Nat.mul_mod_right]
    have hcard := Cslib.Multidigraph.natCard_isEulerianCircuit src tgt hbal hpos e0
    have hcard_pos :
        0 < Nat.card {l : List E // Cslib.Multidigraph.IsEulerianCircuit src tgt e0 l} := by
      rw [hcard]
      refine Nat.mul_pos ?_ ?_
      · rw [Nat.card_pos_iff]
        exact ⟨⟨fArb, hArb⟩, inferInstance⟩
      · exact Finset.prod_pos fun v _ ↦ Nat.factorial_pos _
    have hne : Nonempty {l : List E // Cslib.Multidigraph.IsEulerianCircuit src tgt e0 l} :=
      (Nat.card_pos_iff.mp hcard_pos).1
    obtain ⟨⟨l, hl⟩⟩ := hne
    have hl_len : l.length = 2 ^ k := by
      have h1 : l.toFinset = Finset.univ := by ext e; simp [hl.mem]
      have h2 := List.toFinset_card_of_nodup hl.nodup
      rw [h1, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h2
      rw [← h2, hk_eq, Nat.pow_succ]
    let B : List Bool := toBits m r ++ l.map Prod.snd
    have hB_len : B.length = 2 ^ k + k - 1 := by
      simp [B, length_toBits, hl_len]; omega
    have hwin : ∀ i, (hi : i < l.length) → subword B i (i + m) = toBits m (src l[i]) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h0 : l[0]'hi = e0 := by
          have := hl.head
          cases l with
          | nil => simp at hi
          | cons hd tl => simp only [List.head?_cons, Option.some.injEq] at this; exact this
        rw [h0]
        change subword (toBits m r ++ l.map Prod.snd) 0 (0 + m) = toBits m r
        rw [Nat.zero_add, subword_zero, List.take_append_of_le_length (by rw [length_toBits]),
          List.take_of_length_le (by rw [length_toBits])]
      | succ i ih =>
        intro hi
        have hi' : i < l.length := by omega
        have hprev := ih hi'
        have hchain : tgt l[i] = src l[i + 1] := List.isChain_iff_getElem.mp hl.isChain i hi
        rw [← hchain, ← toBits_shift hm1 (src l[i]) l[i].2, ← hprev]
        have hsub1 : (subword B (i + 1) (i + 1 + m)).length = m := by
          rw [length_subword_of_le (by omega)]; omega
        have hsub0 : (subword B i (i + m)).length = m := by
          rw [length_subword_of_le (by omega)]; omega
        apply List.ext_getElem
        · simp [hsub1, hsub0]; omega
        · intro j hj1 hj2
          rw [hsub1] at hj1
          rw [getElem_subword (by omega)]
          by_cases hlast : j < m - 1
          · conv_rhs => rw [List.getElem_append_left (by rw [List.length_tail, hsub0]; omega)]
            rw [List.getElem_tail, getElem_subword (by omega)]
            congr 1; omega
          · have hj_eq : j = m - 1 := by omega
            subst hj_eq
            conv_rhs => rw [List.getElem_append_right (by rw [List.length_tail, hsub0])]
            simp only [List.length_tail, hsub0, Nat.sub_self, List.getElem_singleton]
            have hidx : i + 1 + (m - 1) = m + i := by omega
            simp only [hidx, B]
            rw [List.getElem_append_right (by rw [length_toBits]; omega)]
            simp [length_toBits]
    refine ⟨B, hB_len, fun i j hi hj heq ↦ ?_⟩
    have hi_l : i < l.length := by omega
    have hj_l : j < l.length := by omega
    have hpre_i : subword B i (i + m) = (subword B i (i + k)).take m := by
      apply List.ext_getElem
      · rw [length_subword_of_le (by omega), List.length_take, length_subword_of_le hi]; omega
      · intro t ht1 ht2
        rw [length_subword_of_le (by omega)] at ht1
        simp only [List.getElem_take]
        rw [getElem_subword (by rw [length_subword_of_le (by omega)]; omega),
            getElem_subword (by rw [length_subword_of_le hi]; omega)]
    have hpre_j : subword B j (j + m) = (subword B j (j + k)).take m := by
      apply List.ext_getElem
      · rw [length_subword_of_le (by omega), List.length_take, length_subword_of_le hj]; omega
      · intro t ht1 ht2
        rw [length_subword_of_le (by omega)] at ht1
        simp only [List.getElem_take]
        rw [getElem_subword (by rw [length_subword_of_le (by omega)]; omega),
            getElem_subword (by rw [length_subword_of_le hj]; omega)]
    have hsrc_eq : src l[i] = src l[j] := by
      apply toBits_injective m
      rw [← hwin i hi_l, ← hwin j hj_l, hpre_i, hpre_j, heq]
    have hsnd_eq : l[i].2 = l[j].2 := by
      have hget : (subword B i (i + k))[m]'(by rw [length_subword_of_le hi]; omega) =
          (subword B j (j + k))[m]'(by rw [length_subword_of_le hj]; omega) := by
        simp [heq]
      rw [getElem_subword (by rw [length_subword_of_le hi]; omega),
          getElem_subword (by rw [length_subword_of_le hj]; omega)] at hget
      have hB_at : ∀ t (ht : t < l.length), B[t + m]'(by omega) = l[t].2 := by
        intro t ht
        simp only [B]
        rw [List.getElem_append_right (by rw [length_toBits]; omega)]
        simp [length_toBits]
      rw [hB_at i hi_l, hB_at j hj_l] at hget
      exact hget
    have he_eq : l[i] = l[j] := Prod.ext hsrc_eq hsnd_eq
    exact (List.Nodup.getElem_inj_iff hl.nodup).mp he_eq

/-! ## The PILLAR Query Model (`main.tex:422-431`) -/

/-- A fragment `(idx, l, r)` referring to the half-open substring `col[idx][l .. r)` of a string
collection `col`. -/
@[ext]
structure Fragment where
  /-- Index of the string in the collection. -/
  idx : ℕ
  /-- Left endpoint (inclusive). -/
  l : ℕ
  /-- Right endpoint (exclusive). -/
  r : ℕ
deriving DecidableEq

/-- Evaluate a `Fragment` on a string collection `col : List (List Bool)`. -/
@[expose] def evalFrag (col : List (List Bool)) (F : Fragment) : List Bool :=
  match col[F.idx]? with
  | none => []
  | some S => subword S F.l F.r

theorem evalFrag_singleton_of_eq_zero (T : List Bool) {F : Fragment} (hF : F.idx = 0) :
    evalFrag [T] F = subword T F.l F.r := by
  simp [evalFrag, hF]

theorem evalFrag_singleton_of_ne_zero (T : List Bool) {F : Fragment} (hF : F.idx ≠ 0) :
    evalFrag [T] F = [] := by
  cases h : F.idx with
  | zero => exact absurd h hF
  | succ _ => simp [evalFrag, h]

theorem length_evalFrag_singleton_zero (T : List Bool) {F : Fragment} (hF : F.idx = 0) :
    (evalFrag [T] F).length = min F.r T.length - F.l := by
  rw [evalFrag_singleton_of_eq_zero T hF, length_subword]; omega

theorem getElem_evalFrag_singleton_zero (T : List Bool) {F : Fragment} (hF : F.idx = 0)
    {i : ℕ} (hi : i < (evalFrag [T] F).length) :
    (evalFrag [T] F)[i]'hi =
      T[F.l + i]'(by rw [length_evalFrag_singleton_zero T hF] at hi; omega) := by
  have hi' : i < (subword T F.l F.r).length := by
    rwa [evalFrag_singleton_of_eq_zero T hF] at hi
  simp only [evalFrag_singleton_of_eq_zero T hF]
  exact getElem_subword hi'

/-- Computable exact IPM answer: when `0 < |X|` and `|Y| ≤ 2 * |X|`, returns the arithmetic
progression of all starting positions of `X` in `Y` (or `none` if there are none or the precondition
fails). -/
@[expose] def ipmAnswer (X Y : List Bool) : Option ArithProg :=
  if X.length = 0 ∨ 2 * X.length < Y.length ∨ Y.length < X.length then
    none
  else
    let occs := (List.range (Y.length - X.length + 1)).filter
      fun p ↦ decide (subword Y p (p + X.length) = X)
    match occs with
    | [] => none
    | [a] => some ⟨a, 0, 1⟩
    | a :: b :: rest => some ⟨a, b - a, rest.length + 2⟩

theorem ipmAnswer_eq_none_of_invalid {X Y : List Bool}
    (h : X.length = 0 ∨ 2 * X.length < Y.length ∨ Y.length < X.length) :
    ipmAnswer X Y = none := by
  unfold ipmAnswer; simp only [h, ↓reduceIte]

theorem ipmAnswer_nil_left (Y : List Bool) : ipmAnswer [] Y = none :=
  ipmAnswer_eq_none_of_invalid (Or.inl rfl)

theorem ipmAnswer_nil_right (X : List Bool) : ipmAnswer X [] = none := by
  by_cases hX : X.length = 0
  · exact ipmAnswer_eq_none_of_invalid (Or.inl hX)
  · exact ipmAnswer_eq_none_of_invalid (Or.inr (Or.inr (by simp only [List.length_nil]; omega)))

theorem ipmAnswer_eq_of_occursAt_iff {X₁ Y₁ X₂ Y₂ : List Bool}
    (hX : X₁.length = X₂.length) (hY : Y₁.length = Y₂.length)
    (hocc : ∀ p, OccursAt X₁ Y₁ p ↔ OccursAt X₂ Y₂ p) :
    ipmAnswer X₁ Y₁ = ipmAnswer X₂ Y₂ := by
  unfold ipmAnswer
  rw [hX, hY]
  split_ifs with hbad
  · rfl
  · have hfilter :
        ((List.range (Y₂.length - X₂.length + 1)).filter
          fun p ↦ decide (subword Y₁ p (p + X₂.length) = X₁)) =
        ((List.range (Y₂.length - X₂.length + 1)).filter
          fun p ↦ decide (subword Y₂ p (p + X₂.length) = X₂)) := by
      apply List.filter_congr
      intro p hp
      rw [List.mem_range] at hp
      simp only [decide_eq_decide]
      have h1 : subword Y₁ p (p + X₂.length) = X₁ ↔ OccursAt X₁ Y₁ p := by
        rw [occursAt_iff_subword, hX]; exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
      have h2 : subword Y₂ p (p + X₂.length) = X₂ ↔ OccursAt X₂ Y₂ p := by
        rw [occursAt_iff_subword]; exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
      rw [h1, h2, hocc p]
    simp only [hfilter]

/-- When `0 < |X| ≤ |Y| ≤ 2 * |X|`, `ipmAnswer X Y` faithfully represents the exact set of
starting positions of occurrences of `X` in `Y`. -/
theorem ipmAnswer_spec {X Y : List Bool} (hX : 0 < X.length) (hXY : Y.length ≤ 2 * X.length) :
    match ipmAnswer X Y with
    | none => ∀ p, ¬ OccursAt X Y p
    | some ap => ∀ p, p ∈ ap.toFinset ↔ OccursAt X Y p := by
  by_cases hlt : Y.length < X.length
  · have hcond : X.length = 0 ∨ 2 * X.length < Y.length ∨ Y.length < X.length :=
      Or.inr (Or.inr hlt)
    simp only [ipmAnswer, hcond, ↓reduceIte]
    intro p hp
    have := hp.1; omega
  · have hcond : ¬ (X.length = 0 ∨ 2 * X.length < Y.length ∨ Y.length < X.length) := by omega
    simp only [ipmAnswer, hcond, ↓reduceIte]
    set occs := (List.range (Y.length - X.length + 1)).filter
      fun p ↦ decide (subword Y p (p + X.length) = X) with hoccs_def
    have hmem : ∀ p, p ∈ occs ↔ OccursAt X Y p := by
      intro p
      simp only [hoccs_def, List.mem_filter, List.mem_range, decide_eq_true_eq]
      rw [occursAt_iff_subword]
      exact ⟨fun ⟨hp, hsub⟩ ↦ ⟨by omega, hsub⟩, fun ⟨hp, hsub⟩ ↦ ⟨by omega, hsub⟩⟩
    have hsorted : occs.Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    generalize hmatch : occs = L
    match L with
    | [] =>
      intro p hp
      have := (hmem p).mpr hp
      rw [hmatch] at this
      exact List.not_mem_nil this
    | [a] =>
      intro p
      rw [ArithProg.mem_toFinset, ← hmem, hmatch]
      simp only [List.mem_singleton]
      constructor
      · rintro ⟨i, _, rfl⟩; simp
      · rintro rfl; exact ⟨0, by omega, by simp⟩
    | [a, b] =>
      intro p
      rw [ArithProg.mem_toFinset, ← hmem, hmatch]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      have hab : a < b := by
        rw [hmatch, List.pairwise_cons] at hsorted
        exact hsorted.1 b (List.mem_cons_self ..)
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp only [List.length_nil] at hi
        interval_cases i
        · left; omega
        · right; omega
      · rintro (rfl | rfl)
        · exact ⟨0, by simp, by omega⟩
        · exact ⟨1, by simp, by omega⟩
    | a :: b :: c :: rest' =>
      have hsorted' : (a :: b :: c :: rest').Pairwise (· < ·) := hmatch ▸ hsorted
      have hab : a < b := (List.pairwise_cons.mp hsorted').1 b (List.mem_cons_self ..)
      have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted').2).1 c
        (List.mem_cons_self ..)
      have ha_occ : OccursAt X Y a := (hmem a).mp (by rw [hmatch]; simp)
      have hb_occ : OccursAt X Y b := (hmem b).mp (by rw [hmatch]; simp)
      have hc_occ : OccursAt X Y c := (hmem c).mp (by rw [hmatch]; simp)
      set q := Cslib.Algorithms.Lean.KMP.minPeriod X with hq_def
      have hq_pos : 0 < q := Cslib.Algorithms.Lean.KMP.minPeriod_pos hX
      have hq_per : Cslib.Algorithms.Lean.KMP.IsPeriod X q :=
        Cslib.Algorithms.Lean.KMP.isPeriod_minPeriod hX
      have hba_le_sub : b - a ≤ X.length - q := by
        have hp2 := isPeriod_of_two_occursAt hbc.le hb_occ hc_occ
        have hq_le_cb := Cslib.Algorithms.Lean.KMP.minPeriod_le_of_isPeriod (by omega) hp2
        have := hc_occ.1
        omega
      have hq_dvd_ba : q ∣ (b - a) := by
        have hp1 := isPeriod_of_two_occursAt hab.le ha_occ hb_occ
        have hg := fine_and_wilf hq_pos (by omega) (by omega) hq_per hp1
        have hq_le := Cslib.Algorithms.Lean.KMP.minPeriod_le_of_isPeriod
          (Nat.gcd_pos_of_pos_left _ hq_pos) hg
        have hg_eq : Nat.gcd q (b - a) = q := le_antisymm (Nat.gcd_le_left _ hq_pos) hq_le
        exact hg_eq ▸ Nat.gcd_dvd_right q (b - a)
      have ha_min : ∀ p, OccursAt X Y p → a ≤ p := by
        intro p hp
        have hp_mem : p ∈ a :: b :: c :: rest' := hmatch ▸ (hmem p).mpr hp
        rcases List.mem_cons.mp hp_mem with rfl | hp_tl
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hsorted').1 p hp_tl).le
      have hq_le_ba : q ≤ b - a := Nat.le_of_dvd (by omega) hq_dvd_ba
      have ha_q_occ : OccursAt X Y (a + q) := by
        rw [occursAt_iff_getElem]
        refine ⟨by have := hb_occ.1; omega, fun j hj ↦ ?_⟩
        by_cases h1 : j + q < X.length
        · have e1 := ha_occ.getElem (j := j + q) h1
          have e2 := hq_per j h1
          calc Y[a + q + j]'(by have := hb_occ.1; omega)
              = Y[a + (j + q)]'(by have := ha_occ.1; omega) := by congr 1; omega
            _ = X[j + q]'h1 := e1
            _ = X[j]'hj := e2.symm
        · obtain ⟨t, ht⟩ := hq_dvd_ba
          have hba_eq : b = a + t * q := by rw [Nat.mul_comm]; omega
          have ht1 : 1 ≤ t := by
            rcases t with _ | t
            · simp at ht; omega
            · omega
          have hstep : b ≤ a + q + j := by omega
          have hj' : a + q + j - b < X.length := by omega
          have e1 := hb_occ.getElem (j := a + q + j - b) hj'
          have hmod : (a + q + j - b) % q = j % q := by
            have h1' : a + q + j - b + (t - 1) * q = j := by
              have : (t - 1) * q = t * q - q := by rw [Nat.sub_mul, Nat.one_mul]
              have : q ≤ t * q := Nat.le_mul_of_pos_left q ht1
              omega
            conv_rhs => rw [← h1', Nat.add_mul_mod_self_right]
          calc Y[a + q + j]'(by have := hb_occ.1; omega)
              = Y[b + (a + q + j - b)]'(by have := hb_occ.1; omega) := by congr 1; omega
            _ = X[a + q + j - b]'hj' := e1
            _ = X[j]'hj := isPeriod_getElem_mod hq_per hj' hj hmod
      have hba_eq_q : b - a = q := by
        have haq_mem : a + q ∈ a :: b :: c :: rest' := hmatch ▸ (hmem (a + q)).mpr ha_q_occ
        rcases List.mem_cons.mp haq_mem with h0 | h1
        · omega
        · rcases List.mem_cons.mp h1 with h2 | h3
          · omega
          · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted').2).1 (a + q) h3
            omega
      have hq_dvd_all : ∀ p, OccursAt X Y p → q ∣ (p - a) := by
        intro p hp
        have hap : a ≤ p := ha_min p hp
        rcases eq_or_lt_of_le hap with rfl | hap_lt
        · simp
        · by_cases hclose : p - a ≤ X.length - q
          · have hper := isPeriod_of_two_occursAt hap ha_occ hp
            have hg := fine_and_wilf hq_pos (by omega) (by omega) hq_per hper
            have hq_le := Cslib.Algorithms.Lean.KMP.minPeriod_le_of_isPeriod
              (Nat.gcd_pos_of_pos_left _ hq_pos) hg
            have hg_eq : Nat.gcd q (p - a) = q := le_antisymm (Nat.gcd_le_left _ hq_pos) hq_le
            exact hg_eq ▸ Nat.gcd_dvd_right q (p - a)
          · have hbp : b < p := by omega
            have hpb_le : p - b ≤ X.length - q := by have := hp.1; omega
            have hper := isPeriod_of_two_occursAt hbp.le hb_occ hp
            have hg := fine_and_wilf hq_pos (by omega) (by omega) hq_per hper
            have hq_le := Cslib.Algorithms.Lean.KMP.minPeriod_le_of_isPeriod
              (Nat.gcd_pos_of_pos_left _ hq_pos) hg
            have hg_eq : Nat.gcd q (p - b) = q := le_antisymm (Nat.gcd_le_left _ hq_pos) hq_le
            have hdvd_pb : q ∣ (p - b) := hg_eq ▸ Nat.gcd_dvd_right q (p - b)
            have hadd := Nat.dvd_add hq_dvd_ba hdvd_pb
            rwa [show b - a + (p - b) = p - a by omega] at hadd
      have hfill : ∀ {v : ℕ}, OccursAt X Y v →
          ∀ t, a + t * q ≤ v → OccursAt X Y (a + t * q) := by
        intro v hv t htv
        have hv_len : v + X.length ≤ Y.length := hv.1
        have ha_len : a + X.length ≤ Y.length := ha_occ.1
        rw [occursAt_iff_getElem]
        refine ⟨by omega, fun j hj ↦ ?_⟩
        have hsub_per : ∀ i, a ≤ i → ∀ hi2 : i + q < v + X.length,
            Y[i]'(by omega) = Y[i + q]'(by omega) := by
          intro i hi1 hi2
          by_cases h1 : i + q < a + X.length
          · have e1 := ha_occ.getElem (j := i - a) (by omega)
            have e2 := ha_occ.getElem (j := i - a + q) (by omega)
            have e3 := hq_per (i - a) (by omega)
            calc Y[i]'(by omega)
                = Y[a + (i - a)]'(by omega) := by congr 1; omega
              _ = X[i - a]'(by omega) := e1
              _ = X[i - a + q]'(by omega) := e3
              _ = Y[a + (i - a + q)]'(by omega) := e2.symm
              _ = Y[i + q]'(by omega) := by congr 1; omega
          · by_cases h2 : v ≤ i
            · have e1 := hv.getElem (j := i - v) (by omega)
              have e2 := hv.getElem (j := i - v + q) (by omega)
              have e3 := hq_per (i - v) (by omega)
              calc Y[i]'(by omega)
                  = Y[v + (i - v)]'(by omega) := by congr 1; omega
                _ = X[i - v]'(by omega) := e1
                _ = X[i - v + q]'(by omega) := e3
                _ = Y[v + (i - v + q)]'(by omega) := e2.symm
                _ = Y[i + q]'(by omega) := by congr 1; omega
            · -- Here `a + X.length - q ≤ i < v ≤ a + X.length`, and `2 * q ≤ X.length`, so `b ≤ i`
              -- and `i + q < b + X.length`!
              have h2q : 2 * q ≤ X.length := by omega
              have hbi : b ≤ i := by omega
              have hib : i + q < b + X.length := by omega
              have e1 := hb_occ.getElem (j := i - b) (by omega)
              have e2 := hb_occ.getElem (j := i - b + q) (by omega)
              have e3 := hq_per (i - b) (by omega)
              calc Y[i]'(by omega)
                  = Y[b + (i - b)]'(by omega) := by congr 1; omega
                _ = X[i - b]'(by omega) := e1
                _ = X[i - b + q]'(by omega) := e3
                _ = Y[b + (i - b + q)]'(by omega) := e2.symm
                _ = Y[i + q]'(by omega) := by congr 1; omega
        have hshift : ∀ s, ∀ hs : s ≤ t,
            Y[a + s * q + j]'(by
              have : s * q ≤ t * q := Nat.mul_le_mul_right q hs; omega) =
              Y[a + j]'(by omega) := by
          intro s
          induction s with
          | zero => intro _; simp
          | succ s ihs =>
            intro hs
            have hsq : (s + 1) * q ≤ t * q := Nat.mul_le_mul_right q hs
            have hsq' : s * q + q = (s + 1) * q := by ring
            have hstep := hsub_per (a + s * q + j) (by omega) (by omega)
            calc Y[a + (s + 1) * q + j]'(by omega)
                = Y[a + s * q + j + q]'(by omega) := by congr 1; ring
              _ = Y[a + s * q + j]'(by
                    have : s * q ≤ t * q := Nat.mul_le_mul_right q (by omega)
                    omega) := hstep.symm
              _ = Y[a + j]'(by omega) := ihs (by omega)
        rw [hshift t le_rfl]
        exact ha_occ.getElem hj
      have hne_occs : occs ≠ [] := by rw [hmatch]; simp
      set M := occs.getLast hne_occs with hM_def
      have hM_occ : OccursAt X Y M := (hmem M).mp (List.getLast_mem hne_occs)
      have hM_max : ∀ p, OccursAt X Y p → p ≤ M := by
        intro p hp
        have hp_mem : p ∈ occs := (hmem p).mpr hp
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp_mem
        rw [hM_def, List.getLast_eq_getElem]
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with h | h
        · simp [h]
        · exact (List.pairwise_iff_getElem.mp hsorted idx (occs.length - 1) hidx (by omega) h).le
      obtain ⟨K, hK⟩ := hq_dvd_all M hM_occ
      have hM_eq : M = a + K * q := by
        have := ha_min M hM_occ
        rw [Nat.mul_comm] at hK; omega
      have hset_eq : occs.toFinset = (ArithProg.mk a q (K + 1)).toFinset := by
        ext p
        rw [List.mem_toFinset, hmem, ArithProg.mem_toFinset]
        dsimp only
        constructor
        · intro hp
          have h1 := ha_min p hp
          have h2 := hM_max p hp
          obtain ⟨t, ht⟩ := hq_dvd_all p hp
          have htK : t ≤ K := by
            have : q * t ≤ q * K := by omega
            exact Nat.le_of_mul_le_mul_left this hq_pos
          exact ⟨t, by omega, by rw [Nat.mul_comm] at ht; omega⟩
        · rintro ⟨t, ht, rfl⟩
          have : t * q ≤ K * q := Nat.mul_le_mul_right q (by omega)
          exact hfill hM_occ t (by omega)
      have hcard_eq : occs.length = K + 1 := by
        have h1 := List.toFinset_card_of_nodup hsorted.nodup
        have hcard_ap : (ArithProg.mk a q (K + 1)).toFinset.card = K + 1 :=
          ArithProg.card_toFinset_eq_count (fun _ ↦ hq_pos)
        rw [hset_eq, hcard_ap] at h1
        exact h1.symm
      have hK_eq : rest'.length + 3 = K + 1 := by
        have : occs.length = rest'.length + 3 := by rw [hmatch]; simp
        omega
      intro p
      rw [← hmem, ← List.mem_toFinset, hset_eq]
      simp only [List.length_cons, hba_eq_q]
      rw [show rest'.length + 1 + 2 = K + 1 by omega]

/-- The six primitive operations of the PILLAR model (`main.tex:424-430`). -/
inductive PillarOp : Type → Type where
  /-- `Extract(S, l, r)`: retrieve the subfragment `S[l .. r)`. -/
  | extract (S : Fragment) (l r : ℕ) : PillarOp Fragment
  /-- `LCP(X, Y)`: length of longest common prefix of `X` and `Y`. -/
  | lcp (X Y : Fragment) : PillarOp ℕ
  /-- `LCP_R(X, Y)`: length of longest common suffix of `X` and `Y`. -/
  | lcpr (X Y : Fragment) : PillarOp ℕ
  /-- `IPM(X, Y)`: occurrences of `X` in `Y` (`|Y| ≤ 2 |X|`) as an arithmetic progression. -/
  | ipm (X Y : Fragment) : PillarOp (Option ArithProg)
  /-- `Access(S, i)`: retrieve the `i`-th character of `S`. -/
  | access (S : Fragment) (i : ℕ) : PillarOp (Option Bool)
  /-- `Length(S)`: retrieve the length `|S|`. -/
  | length (S : Fragment) : PillarOp ℕ

/-- The canonical PILLAR oracle for a string collection `col : List (List Bool)`. -/
@[expose] def pillarOracle (col : List (List Bool)) : {ι : Type} → PillarOp ι → ι
  | _, .extract S l r =>
    let l' := min (S.l + l) S.r
    ⟨S.idx, l', max l' (min (S.l + r) S.r)⟩
  | _, .lcp X Y => lcp (evalFrag col X) (evalFrag col Y)
  | _, .lcpr X Y => lcpr (evalFrag col X) (evalFrag col Y)
  | _, .ipm X Y => ipmAnswer (evalFrag col X) (evalFrag col Y)
  | _, .access S i => (evalFrag col S)[i]?
  | _, .length S => (evalFrag col S).length

theorem pillarOracle_extract (col : List (List Bool)) (S : Fragment) (l r : ℕ) :
    pillarOracle col (.extract S l r) =
      let l' := min (S.l + l) S.r
      ⟨S.idx, l', max l' (min (S.l + r) S.r)⟩ := rfl

theorem pillarOracle_lcp (col : List (List Bool)) (X Y : Fragment) :
    pillarOracle col (.lcp X Y) = lcp (evalFrag col X) (evalFrag col Y) := rfl

theorem pillarOracle_lcpr (col : List (List Bool)) (X Y : Fragment) :
    pillarOracle col (.lcpr X Y) = lcpr (evalFrag col X) (evalFrag col Y) := rfl

theorem pillarOracle_ipm (col : List (List Bool)) (X Y : Fragment) :
    pillarOracle col (.ipm X Y) = ipmAnswer (evalFrag col X) (evalFrag col Y) := rfl

theorem pillarOracle_access (col : List (List Bool)) (S : Fragment) (i : ℕ) :
    pillarOracle col (.access S i) = (evalFrag col S)[i]? := rfl

theorem pillarOracle_length (col : List (List Bool)) (S : Fragment) :
    pillarOracle col (.length S) = (evalFrag col S).length := rfl

/-! ## The Length-15 Morphism `ϕ` and Single-Bit Flips (`main.tex:438-455`) -/

/-- The length-15 morphism `ϕ : {0, 1} → {a, b}^15` (`main.tex:440-441`):
`ϕ(false) = abababa aba ababa`, `ϕ(true) = abababa ababa aba` (`true = a`, `false = b`). -/
@[expose] def pillarMorphBit : Bool → List Bool
  | false => [true, false, true, false, true, false, true,
              true, false, true,
              true, false, true, false, true]
  | true  => [true, false, true, false, true, false, true,
              true, false, true, false, true,
              true, false, true]

@[simp]
theorem length_pillarMorphBit (b : Bool) : (pillarMorphBit b).length = 15 := by
  cases b <;> rfl

/-- Morphism `ϕ(B)` applied to a binary word `B`. -/
@[expose] def pillarMorph (B : List Bool) : List Bool :=
  B.flatMap pillarMorphBit

theorem length_pillarMorph (B : List Bool) : (pillarMorph B).length = 15 * B.length := by
  induction B with
  | nil => rfl
  | cons b tl ih =>
    simp only [pillarMorph, List.flatMap_cons, List.length_append, List.length_cons,
      length_pillarMorphBit] at ih ⊢
    omega

theorem getElem_pillarMorph {B : List Bool} {p : ℕ} (hp : p < (pillarMorph B).length) :
    (pillarMorph B)[p]'hp =
      (pillarMorphBit (B[p / 15]'(by rw [length_pillarMorph] at hp; omega)))[p % 15]'(by
        rw [length_pillarMorphBit]; exact Nat.mod_lt p (by omega)) := by
  induction B generalizing p with
  | nil => simp [pillarMorph] at hp
  | cons b tl ih =>
    simp only [pillarMorph, List.flatMap_cons] at hp ⊢
    by_cases h15 : p < 15
    · rw [List.getElem_append_left (by rw [length_pillarMorphBit]; exact h15)]
      have hdiv : p / 15 = 0 := Nat.div_eq_of_lt h15
      have hmod : p % 15 = p := Nat.mod_eq_of_lt h15
      simp [hdiv, hmod]
    · rw [List.getElem_append_right (by rw [length_pillarMorphBit]; omega)]
      have hlen_tl : p - 15 < (pillarMorph tl).length := by
        rw [List.length_append, length_pillarMorphBit] at hp
        change p - 15 < (List.flatMap pillarMorphBit tl).length
        omega
      have hsub := ih (p := p - 15) hlen_tl
      have hdiv : p / 15 = (p - 15) / 15 + 1 := by omega
      have hmod : p % 15 = (p - 15) % 15 := by omega
      simp only [length_pillarMorphBit, hdiv, List.getElem_cons_succ, hmod]
      exact hsub

/-- `aba` (`[true, false, true]`) covers `pillarMorph B` for every `B` (`main.tex:443`). -/
theorem pillarMorph_isCover_aba (B : List Bool) :
    IsCover [true, false, true] (pillarMorph B) := by
  have hblk_cov : ∀ (b : Bool) (r : ℕ), r < 15 →
      ∃ d, d + 3 ≤ 15 ∧ d ≤ r ∧ r < d + 3 ∧
        subword (pillarMorphBit b) d (d + 3) = [true, false, true] := by
    intro b r hr
    cases b <;> interval_cases r
    all_goals first
      | exact ⟨0, by decide, by omega, by omega, by decide⟩
      | exact ⟨2, by decide, by omega, by omega, by decide⟩
      | exact ⟨4, by decide, by omega, by omega, by decide⟩
      | exact ⟨7, by decide, by omega, by omega, by decide⟩
      | exact ⟨9, by decide, by omega, by omega, by decide⟩
      | exact ⟨10, by decide, by omega, by omega, by decide⟩
      | exact ⟨12, by decide, by omega, by omega, by decide⟩
  refine ⟨by decide, fun p hp ↦ ?_⟩
  have hlen := length_pillarMorph B
  have hq : p / 15 < B.length := by omega
  have hr : p % 15 < 15 := Nat.mod_lt p (by omega)
  obtain ⟨d, hd15, hdle, hdgt, hsub⟩ := hblk_cov (B[p / 15]'hq) (p % 15) hr
  refine ⟨15 * (p / 15) + d, ?_, by omega, by simp; omega⟩
  rw [occursAt_iff_getElem]
  refine ⟨by simp; omega, fun j hj ↦ ?_⟩
  simp only [List.length_cons, List.length_nil] at hj
  rw [getElem_pillarMorph]
  have hdiv : (15 * (p / 15) + d + j) / 15 = p / 15 := by omega
  have hmod : (15 * (p / 15) + d + j) % 15 = d + j := by omega
  simp only [hdiv, hmod]
  have hget := congrArg (fun l : List Bool ↦ l[j]?) hsub
  have hsub_len : (subword (pillarMorphBit (B[p / 15]'hq)) d (d + 3)).length = 3 := by
    rw [length_subword_of_le (by rw [length_pillarMorphBit]; exact hd15)]; omega
  rw [List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (show j < [true, false, true].length by simp; omega)] at hget
  have hget' := Option.some.inj hget
  rw [getElem_subword (by omega)] at hget'
  exact hget'

/-- Finite check: no `bb` inside a single block or across a block boundary. -/
private theorem pillarMorphBit_no_bb :
    ∀ (b1 b2 : Bool) (r : Fin 15),
      ¬ ((pillarMorphBit b1 ++ pillarMorphBit b2)[r.val]'(by simp; omega) = false ∧
         (pillarMorphBit b1 ++ pillarMorphBit b2)[r.val + 1]'(by simp; omega) = false) := by
  decide

/-- Finite check: no `aaa` inside a single block or across a block boundary. -/
private theorem pillarMorphBit_no_aaa :
    ∀ (b1 b2 : Bool) (r : Fin 15),
      ¬ ((pillarMorphBit b1 ++ pillarMorphBit b2)[r.val]'(by simp; omega) = true ∧
         (pillarMorphBit b1 ++ pillarMorphBit b2)[r.val + 1]'(by simp; omega) = true ∧
         (pillarMorphBit b1 ++ pillarMorphBit b2)[r.val + 2]'(by simp; omega) = true) := by
  decide

/-- Finite check: `abababa` only starts at offset `0` in `ϕ(b1) ++ ϕ(b2)`. -/
private theorem pillarMorphBit_abababa_sync :
    ∀ (b1 b2 : Bool) (r : Fin 15),
      subword (pillarMorphBit b1 ++ pillarMorphBit b2) r.val (r.val + 7) =
        [true, false, true, false, true, false, true] → r.val = 0 := by
  decide

/-- Finite check: boundary and signature characters of `pillarMorphBit b`. -/
private theorem pillarMorphBit_chars :
    ∀ b : Bool,
      (pillarMorphBit b)[0]'(by simp) = true ∧
      (pillarMorphBit b)[1]'(by simp) = false ∧
      (pillarMorphBit b)[6]'(by simp) = true ∧
      (pillarMorphBit b)[7]'(by simp) = true ∧
      (pillarMorphBit b)[8]'(by simp) = false ∧
      (pillarMorphBit b)[13]'(by simp) = false ∧
      (pillarMorphBit b)[14]'(by simp) = true ∧
      subword (pillarMorphBit b) 0 7 = [true, false, true, false, true, false, true] ∧
      (pillarMorphBit b)[10]'(by simp) = !b := by
  decide

/-- Helper: relate `pillarMorph B` at `p + j` (`j < 15`) to
`pillarMorphBit b1 ++ pillarMorphBit b2`. -/
private theorem getElem_pillarMorph_pair {B : List Bool} {p j : ℕ}
    (hpj : p + j < (pillarMorph B).length) (hj : j < 15) (b2 : Bool)
    (hb2 : ∀ h : 15 ≤ p % 15 + j, p / 15 + 1 < B.length ∧
      B[p / 15 + 1]'(by have := length_pillarMorph B; omega) = b2) :
    (pillarMorph B)[p + j]'hpj =
      (pillarMorphBit (B[p / 15]'(by have := length_pillarMorph B; omega)) ++
        pillarMorphBit b2)[p % 15 + j]'(by simp; omega) := by
  have hlen := length_pillarMorph B
  rw [getElem_pillarMorph]
  by_cases h15 : p % 15 + j < 15
  · rw [List.getElem_append_left (by simp; omega)]
    have hdiv : (p + j) / 15 = p / 15 := by omega
    have hmod : (p + j) % 15 = p % 15 + j := by omega
    simp [hdiv, hmod]
  · rw [List.getElem_append_right (by simp; omega)]
    have hdiv : (p + j) / 15 = p / 15 + 1 := by omega
    have hmod : (p + j) % 15 = p % 15 + j - 15 := by omega
    have hb2' := (hb2 (by omega)).2
    simp only [length_pillarMorphBit, hdiv, hmod, hb2']

/-- `pillarMorph B` contains no `bb` (`[false, false]`). -/
private theorem pillarMorph_no_bb (B : List Bool) {p : ℕ} (hp : p + 1 < (pillarMorph B).length) :
    ¬ ((pillarMorph B)[p]'(by omega) = false ∧ (pillarMorph B)[p + 1]'hp = false) := by
  have hlen := length_pillarMorph B
  let b2 : Bool := if h : p / 15 + 1 < B.length then B[p / 15 + 1]'h else false
  have h0 := getElem_pillarMorph_pair (B := B) (p := p) (j := 0) (by omega) (by omega) b2
    (fun h ↦ by omega)
  have h1 := getElem_pillarMorph_pair (B := B) (p := p) (j := 1) hp (by omega) b2
    (fun h ↦ ⟨by omega, by simp [b2, show p / 15 + 1 < B.length by omega]⟩)
  simp only [Nat.add_zero] at h0
  rw [h0, h1]
  exact pillarMorphBit_no_bb _ b2 ⟨p % 15, Nat.mod_lt p (by omega)⟩

/-- `pillarMorph B` contains no `aaa` (`[true, true, true]`). -/
private theorem pillarMorph_no_aaa (B : List Bool) {p : ℕ} (hp : p + 2 < (pillarMorph B).length) :
    ¬ ((pillarMorph B)[p]'(by omega) = true ∧ (pillarMorph B)[p + 1]'(by omega) = true ∧
        (pillarMorph B)[p + 2]'hp = true) := by
  have hlen := length_pillarMorph B
  let b2 : Bool := if h : p / 15 + 1 < B.length then B[p / 15 + 1]'h else false
  have h0 := getElem_pillarMorph_pair (B := B) (p := p) (j := 0) (by omega) (by omega) b2
    (fun h ↦ by omega)
  have h1 := getElem_pillarMorph_pair (B := B) (p := p) (j := 1) (by omega) (by omega) b2
    (fun h ↦ ⟨by omega, by simp [b2, show p / 15 + 1 < B.length by omega]⟩)
  have h2 := getElem_pillarMorph_pair (B := B) (p := p) (j := 2) hp (by omega) b2
    (fun h ↦ ⟨by omega, by simp [b2, show p / 15 + 1 < B.length by omega]⟩)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2]
  exact pillarMorphBit_no_aaa _ b2 ⟨p % 15, Nat.mod_lt p (by omega)⟩

/-- Synchronization property of `pillarMorph B`: `abababa` occurs at position `p` iff `15 ∣ p`. -/
private theorem pillarMorph_abababa_sync (B : List Bool) {p : ℕ}
    (hp : p + 7 ≤ (pillarMorph B).length)
    (hocc : OccursAt [true, false, true, false, true, false, true] (pillarMorph B) p) :
    p % 15 = 0 := by
  have hlen := length_pillarMorph B
  let b2 : Bool := if h : p / 15 + 1 < B.length then B[p / 15 + 1]'h else false
  apply pillarMorphBit_abababa_sync (B[p / 15]'(by omega)) b2 ⟨p % 15, Nat.mod_lt p (by omega)⟩
  apply List.ext_getElem
  · rw [length_subword_of_le (by simp; omega)]; simp
  · intro j hj1 hj2
    simp only [List.length_cons, List.length_nil] at hj2
    rw [getElem_subword hj1]
    have hget := hocc.getElem (j := j) (by simp; omega)
    have hpair := getElem_pillarMorph_pair (B := B) (p := p) (j := j) (by omega) (by omega) b2
      (fun h ↦ ⟨by omega, by simp [b2, show p / 15 + 1 < B.length by omega]⟩)
    rw [← hpair, hget]

/-- Uniqueness of long factors of `T_k = pillarMorph B` (`main.tex:447`): if every length-`k`
factor of `B` (`k ≥ 1`) is unique, then every factor of `pillarMorph B` of length at least
`15 * (k + 1) - 1` occurs at most once. -/
theorem pillarMorph_unique_long_factor {B : List Bool} {k : ℕ} (hk : 1 ≤ k)
    (hdb : ∀ i j, i + k ≤ B.length → j + k ≤ B.length →
      subword B i (i + k) = subword B j (j + k) → i = j)
    {a b L : ℕ} (hL : 15 * (k + 1) - 1 ≤ L)
    (ha : a + L ≤ (pillarMorph B).length) (hb : b + L ≤ (pillarMorph B).length)
    (heq : subword (pillarMorph B) a (a + L) = subword (pillarMorph B) b (b + L)) :
    a = b := by
  have hlen := length_pillarMorph B
  set r := (15 - a % 15) % 15 with hr_def
  have hr_lt : r < 15 := Nat.mod_lt _ (by omega)
  have har_dvd : (a + r) % 15 = 0 := by omega
  have hocc_a : OccursAt [true, false, true, false, true, false, true] (pillarMorph B) (a + r) := by
    rw [occursAt_iff_getElem]
    refine ⟨by simp; omega, fun j hj ↦ ?_⟩
    simp only [List.length_cons, List.length_nil] at hj
    rw [getElem_pillarMorph]
    have hdiv : (a + r + j) / 15 = (a + r) / 15 := by omega
    have hmod : (a + r + j) % 15 = j := by omega
    simp only [hdiv, hmod]
    have h7 := (pillarMorphBit_chars (B[(a + r) / 15]'(by omega))).2.2.2.2.2.2.2.1
    have hget := congrArg (fun l : List Bool ↦ l[j]?) h7
    have h7len : (subword (pillarMorphBit (B[(a + r) / 15]'(by omega))) 0 7).length = 7 := by
      rw [length_subword_of_le (by simp)]
    rw [List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (show j < [true, false, true, false, true, false, true].length by
          simp; omega)] at hget
    have hget' := Option.some.inj hget
    rw [getElem_subword (by omega)] at hget'
    calc (pillarMorphBit (B[(a + r) / 15]'(by omega)))[j]'(by simp; omega)
        = (pillarMorphBit (B[(a + r) / 15]'(by omega)))[0 + j]'(by simp; omega) := by congr 1; omega
      _ = [true, false, true, false, true, false, true][j]'(by simp; omega) := hget'
  have hocc_b : OccursAt [true, false, true, false, true, false, true] (pillarMorph B) (b + r) := by
    rw [occursAt_iff_getElem]
    refine ⟨by simp; omega, fun j hj ↦ ?_⟩
    simp only [List.length_cons, List.length_nil] at hj
    have h1 : (subword (pillarMorph B) a (a + L))[r + j]'(by rw [length_subword_of_le ha]; omega) =
        (subword (pillarMorph B) b (b + L))[r + j]'(by rw [length_subword_of_le hb]; omega) := by
      simp [heq]
    rw [getElem_subword (by rw [length_subword_of_le ha]; omega),
        getElem_subword (by rw [length_subword_of_le hb]; omega)] at h1
    have h2 := hocc_a.getElem (j := j) (by simp; omega)
    calc (pillarMorph B)[b + r + j]'(by omega)
        = (pillarMorph B)[b + (r + j)]'(by omega) := by congr 1; omega
      _ = (pillarMorph B)[a + (r + j)]'(by omega) := h1.symm
      _ = (pillarMorph B)[a + r + j]'(by omega) := by congr 1; omega
      _ = [true, false, true, false, true, false, true][j]'(by simp; omega) := h2
  have hbr_dvd : (b + r) % 15 = 0 := pillarMorph_abababa_sync B (by omega) hocc_b
  set qa := (a + r) / 15
  set qb := (b + r) / 15
  have hqa_k : qa + k ≤ B.length := by omega
  have hqb_k : qb + k ≤ B.length := by omega
  have hB_eq : subword B qa (qa + k) = subword B qb (qb + k) := by
    apply List.ext_getElem
    · rw [length_subword_of_le hqa_k, length_subword_of_le hqb_k]; omega
    · intro t ht1 ht2
      rw [length_subword_of_le hqa_k] at ht1
      rw [getElem_subword (by rw [length_subword_of_le hqa_k]; omega),
          getElem_subword (by rw [length_subword_of_le hqb_k]; omega)]
      have h10 : (subword (pillarMorph B) a (a + L))[r + 15 * t + 10]'(by
          rw [length_subword_of_le ha]; omega) =
        (subword (pillarMorph B) b (b + L))[r + 15 * t + 10]'(by
          rw [length_subword_of_le hb]; omega) := by
        simp [heq]
      rw [getElem_subword (by rw [length_subword_of_le ha]; omega),
          getElem_subword (by rw [length_subword_of_le hb]; omega),
          getElem_pillarMorph, getElem_pillarMorph] at h10
      have hda : (a + (r + 15 * t + 10)) / 15 = qa + t := by omega
      have hdb' : (b + (r + 15 * t + 10)) / 15 = qb + t := by omega
      have hma : (a + (r + 15 * t + 10)) % 15 = 10 := by omega
      have hmb : (b + (r + 15 * t + 10)) % 15 = 10 := by omega
      simp only [hda, hdb', hma, hmb] at h10
      have hca := (pillarMorphBit_chars (B[qa + t]'(by omega))).2.2.2.2.2.2.2.2
      have hcb := (pillarMorphBit_chars (B[qb + t]'(by omega))).2.2.2.2.2.2.2.2
      rw [hca, hcb] at h10
      exact Bool.not_inj h10
  have hq_eq : qa = qb := hdb qa qb hqa_k hqb_k hB_eq
  omega

/-- Flip a single bit at index `i` in a binary string `T`. -/
@[expose] def flipBit (T : List Bool) (i : ℕ) : List Bool :=
  match T[i]? with
  | none => T
  | some b => T.set i (!b)

@[simp]
theorem length_flipBit (T : List Bool) (i : ℕ) : (flipBit T i).length = T.length := by
  unfold flipBit
  cases T[i]? <;> simp

theorem getElem_flipBit_eq {T : List Bool} {i : ℕ} (hi : i < T.length) :
    (flipBit T i)[i]'(by simp [hi]) = !(T[i]'hi) := by
  have h : flipBit T i = T.set i (!(T[i]'hi)) := by
    unfold flipBit; rw [List.getElem?_eq_getElem hi]
  simp [h]

theorem getElem_flipBit_ne {T : List Bool} {i j : ℕ} (hj : j < T.length) (hne : j ≠ i) :
    (flipBit T i)[j]'(by simp [hj]) = T[j]'hj := by
  by_cases hi : i < T.length
  · have h : flipBit T i = T.set i (!(T[i]'hi)) := by
      unfold flipBit; rw [List.getElem?_eq_getElem hi]
    simp [h, List.getElem_set_ne hne.symm]
  · have h : flipBit T i = T := by
      unfold flipBit; rw [List.getElem?_eq_none (by omega)]
    simp [h]

/-- Helper to rewrite dependent list indexing cleanly. -/
private theorem getElem_idx_eq {α : Type*} {L : List α} {p q : ℕ} (h : p = q)
    (hp : p < L.length) : L[p]'hp = L[q]'(h ▸ hp) := by
  subst h; rfl

/-- Every single-bit flip of `pillarMorph B` (for `|B| ≥ 2`) is superprimitive (`main.tex:453`). -/
theorem pillarMorph_flip_superprimitive {B : List Bool} (hB : 2 ≤ B.length)
    {i : ℕ} (hi : i < (pillarMorph B).length) :
    IsSuperprimitive (flipBit (pillarMorph B) i) := by
  set T := pillarMorph B with hT_def
  set T' := flipBit T i with hT'_def
  have hTlen : T.length = 15 * B.length := length_pillarMorph B
  have hPmLen : (pillarMorph B).length = 15 * B.length := length_pillarMorph B
  have hT'len : T'.length = T.length := length_flipBit T i
  have hflip_eq : T'[i]'(by omega) = !(T[i]'hi) := getElem_flipBit_eq hi
  have hflip_ne : ∀ j (hj : j < T.length), j ≠ i → T'[j]'(by omega) = T[j]'hj :=
    fun j hj hne ↦ getElem_flipBit_ne hj hne
  set blk := if i < 15 then 1 else 0
  have hblk_lt : blk < B.length := by dsimp [blk]; split_ifs <;> omega
  have hblk_untouched : ∀ j < 15, 15 * blk + j ≠ i := by
    intro j hj; dsimp [blk]; split_ifs <;> omega
  have hblk_at : ∀ j (hj : j < 15),
      T'[15 * blk + j]'(by omega) =
        (pillarMorphBit (B[blk]'hblk_lt))[j]'(by rw [length_pillarMorphBit]; exact hj) := by
    intro j hj
    rw [hflip_ne (15 * blk + j) (by omega) (hblk_untouched j hj)]
    change (pillarMorph B)[15 * blk + j]'(by omega) = _
    rw [getElem_pillarMorph]
    have hdiv : (15 * blk + j) / 15 = blk := by omega
    have hmod : (15 * blk + j) % 15 = j := by omega
    simp [hdiv, hmod]
  have h6 : T'[15 * blk + 6]'(by omega) = true := by
    rw [hblk_at 6 (by omega)]; exact (pillarMorphBit_chars _).2.2.1
  have h7 : T'[15 * blk + 7]'(by omega) = true := by
    rw [hblk_at 7 (by omega)]; exact (pillarMorphBit_chars _).2.2.2.1
  have h8 : T'[15 * blk + 8]'(by omega) = false := by
    rw [hblk_at 8 (by omega)]; exact (pillarMorphBit_chars _).2.2.2.2.1
  have hno_per1 : ¬ Cslib.Algorithms.Lean.KMP.IsPeriod T' 1 := by
    intro hp
    have h := hp (15 * blk + 7) (by omega)
    rw [getElem_idx_eq (show 15 * blk + 7 + 1 = 15 * blk + 8 by omega) (by omega)] at h
    rw [h7, h8] at h; exact Bool.noConfusion h
  have hno_per2 : ¬ Cslib.Algorithms.Lean.KMP.IsPeriod T' 2 := by
    intro hp
    have h := hp (15 * blk + 6) (by omega)
    rw [getElem_idx_eq (show 15 * blk + 6 + 2 = 15 * blk + 8 by omega) (by omega)] at h
    rw [h6, h8] at h; exact Bool.noConfusion h
  have hT0 : T[0]'(by omega) = true := by
    change (pillarMorph B)[0]'(by omega) = true
    rw [getElem_pillarMorph]; exact (pillarMorphBit_chars _).1
  have hT1 : T[1]'(by omega) = false := by
    change (pillarMorph B)[1]'(by omega) = false
    rw [getElem_pillarMorph]; exact (pillarMorphBit_chars _).2.1
  have hTn2 : T[T.length - 2]'(by omega) = false := by
    change (pillarMorph B)[T.length - 2]'(by omega) = false
    rw [getElem_pillarMorph]
    have hmod : (T.length - 2) % 15 = 13 := by omega
    simp only [hmod]; exact (pillarMorphBit_chars _).2.2.2.2.2.1
  have hTn1 : T[T.length - 1]'(by omega) = true := by
    change (pillarMorph B)[T.length - 1]'(by omega) = true
    rw [getElem_pillarMorph]
    have hmod : (T.length - 1) % 15 = 14 := by omega
    simp only [hmod]; exact (pillarMorphBit_chars _).2.2.2.2.2.2.1
  rw [isSuperprimitive_iff_no_proper_take]
  intro c hc1 hclt hcov
  set C := T'.take c with hC_def
  have hClen : C.length = c := List.length_take_of_le (by omega)
  have hbd : IsBorder C T' := hcov.isBorder (by omega)
  have hocc_suf : OccursAt C T' (T'.length - c) := by
    have h := (occursAt_sub_iff (by omega)).mpr hbd.2
    rwa [hClen] at h
  have hper_nc : Cslib.Algorithms.Lean.KMP.IsPeriod T' (T'.length - c) :=
    (isBorder_take_iff_isPeriod (by omega)).mp hbd
  have hC_has_true : ∃ j, ∃ hj : j < c, C[j]'(by rw [hClen]; exact hj) = true := by
    obtain ⟨p, hp_occ, hp_le, hp_gt⟩ := hcov.2 (15 * blk + 7) (by omega)
    rw [hClen] at hp_gt
    refine ⟨15 * blk + 7 - p, by omega, ?_⟩
    have hget := hp_occ.getElem (j := 15 * blk + 7 - p) (by rw [hClen]; omega)
    rw [getElem_idx_eq (show p + (15 * blk + 7 - p) = 15 * blk + 7 by omega) (by omega)] at hget
    rw [← hget, h7]
  have hC_has_false : ∃ j, ∃ hj : j < c, C[j]'(by rw [hClen]; exact hj) = false := by
    obtain ⟨p, hp_occ, hp_le, hp_gt⟩ := hcov.2 (15 * blk + 8) (by omega)
    rw [hClen] at hp_gt
    refine ⟨15 * blk + 8 - p, by omega, ?_⟩
    have hget := hp_occ.getElem (j := 15 * blk + 8 - p) (by rw [hClen]; omega)
    rw [getElem_idx_eq (show p + (15 * blk + 8 - p) = 15 * blk + 8 by omega) (by omega)] at hget
    rw [← hget, h8]
  have hc2 : 2 ≤ c := by
    obtain ⟨j1, hj1, h1⟩ := hC_has_true
    obtain ⟨j2, hj2, h2⟩ := hC_has_false
    by_contra hlt2
    have hj10 : j1 = 0 := by omega
    have hj20 : j2 = 0 := by omega
    subst hj10; subst hj20
    rw [h1] at h2; exact Bool.noConfusion h2
  cases hTi : T[i]'hi with
  | true =>
    have hbb_loc : ∀ p (hp : p + 1 < T'.length),
        T'[p]'(by omega) = false → T'[p + 1]'hp = false → p + 1 = i ∨ p = i := by
      intro p hp h1 h2
      by_contra hne
      have h1' : T[p]'(by omega) = false := by rw [← hflip_ne p (by omega) (by omega), h1]
      have h2' : T[p + 1]'(by omega) = false := by rw [← hflip_ne (p + 1) (by omega) (by omega), h2]
      exact pillarMorph_no_bb B (by omega) ⟨h1', h2'⟩
    have hC_has_bb : ∃ d, ∃ hd : d + 1 < c,
        C[d]'(by rw [hClen]; omega) = false ∧ C[d + 1]'(by rw [hClen]; omega) = false := by
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨0, by omega, ?_, ?_⟩
        · simp only [C, List.getElem_take]; rw [hflip_eq, hTi]; rfl
        · simp only [C, List.getElem_take]; rw [hflip_ne 1 (by omega) (by omega), hT1]
      · by_cases hin : i = T.length - 1
        · refine ⟨c - 2, by omega, ?_, ?_⟩
          · have e1 := hocc_suf.getElem (j := c - 2) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show T'.length - c + (c - 2) = T.length - 2 by omega)
              (by omega)] at e1
            rw [← e1, hflip_ne (T.length - 2) (by omega) (by omega), hTn2]
          · have e2 := hocc_suf.getElem (j := c - 1) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show T'.length - c + (c - 1) = i by omega) (by omega)] at e2
            rw [getElem_idx_eq (show c - 2 + 1 = c - 1 by omega) (by rw [hClen]; omega),
                ← e2, hflip_eq, hTi]; rfl
        · have hC_end : C[c - 1]'(by rw [hClen]; omega) = true := by
            have e := hocc_suf.getElem (j := c - 1) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show T'.length - c + (c - 1) = T.length - 1 by omega)
              (by omega)] at e
            rw [← e, hflip_ne (T.length - 1) (by omega) (by omega), hTn1]
          have hnb : (T[i - 1]'(by omega) = false) ∨ (T[i + 1]'(by omega) = false) := by
            by_contra hboth
            push Not at hboth
            have hL : T[i - 1]'(by omega) = true := by cases h : T[i - 1]'(by omega) <;> simp_all
            have hR : T[i + 1]'(by omega) = true := by cases h : T[i + 1]'(by omega) <;> simp_all
            have h3 := pillarMorph_no_aaa B (p := i - 1) (by omega)
            refine h3 ⟨hL, ?_, ?_⟩
            · rw [getElem_idx_eq (show i - 1 + 1 = i by omega) (by omega)]; exact hTi
            · rw [getElem_idx_eq (show i - 1 + 2 = i + 1 by omega) (by omega)]; exact hR
          have hex_r : ∃ r, ∃ hr : r + 1 < T'.length,
              T'[r]'(by omega) = false ∧ T'[r + 1]'hr = false := by
            rcases hnb with hL | hR
            · refine ⟨i - 1, by omega, ?_, ?_⟩
              · rw [hflip_ne (i - 1) (by omega) (by omega), hL]
              · rw [getElem_idx_eq (show i - 1 + 1 = i by omega) (by omega), hflip_eq, hTi]; rfl
            · refine ⟨i, by omega, ?_, ?_⟩
              · rw [hflip_eq, hTi]; rfl
              · rw [hflip_ne (i + 1) (by omega) (by omega), hR]
          obtain ⟨r, hr, hr0, hr1⟩ := hex_r
          obtain ⟨p, hp_occ, hp_le, hp_gt⟩ := hcov.2 r (by omega)
          rw [hClen] at hp_gt
          have hne_end : r - p ≠ c - 1 := by
            intro heq
            have e := hp_occ.getElem (j := r - p) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show p + (r - p) = r by omega) (by omega), hr0] at e
            have e' : C[c - 1]'(by rw [hClen]; omega) = false := by
              rw [e]; exact getElem_idx_eq heq.symm (by rw [hClen]; omega)
            rw [hC_end] at e'; exact Bool.noConfusion e'
          refine ⟨r - p, by omega, ?_, ?_⟩
          · have e := hp_occ.getElem (j := r - p) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show p + (r - p) = r by omega) (by omega), hr0] at e
            exact e.symm
          · have e := hp_occ.getElem (j := r - p + 1) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show p + (r - p + 1) = r + 1 by omega) (by omega), hr1] at e
            exact e.symm
    obtain ⟨d, hd, hC0, hC1⟩ := hC_has_bb
    have hbb1 : d + 1 = i ∨ d = i := by
      apply hbb_loc d (by omega)
      · simpa only [C, List.getElem_take] using hC0
      · simpa only [C, List.getElem_take] using hC1
    have hbb2 : (T'.length - c + d) + 1 = i ∨ (T'.length - c + d) = i := by
      apply hbb_loc (T'.length - c + d) (by omega)
      · rw [hocc_suf.getElem (j := d) (by rw [hClen]; omega)]; exact hC0
      · rw [getElem_idx_eq (show T'.length - c + d + 1 = T'.length - c + (d + 1) by omega)
            (by omega), hocc_suf.getElem (j := d + 1) (by rw [hClen]; omega)]
        exact hC1
    have hper1_eq : T'.length - c = 1 := by omega
    rw [hper1_eq] at hper_nc
    exact hno_per1 hper_nc
  | false =>
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      rw [getElem_idx_eq hi0 hi, hT0] at hTi
      exact Bool.noConfusion hTi
    have hi_lt : i + 1 < T.length := by
      by_contra hlast
      have hil : i = T.length - 1 := by omega
      rw [getElem_idx_eq hil hi, hTn1] at hTi
      exact Bool.noConfusion hTi
    have hTL : T[i - 1]'(by omega) = true := by
      cases h : T[i - 1]'(by omega)
      · exfalso
        have hnb := pillarMorph_no_bb B (p := i - 1) (by omega)
        refine hnb ⟨h, ?_⟩
        rw [getElem_idx_eq (show i - 1 + 1 = i by omega) (by omega)]; exact hTi
      · rfl
    have hTR : T[i + 1]'(by omega) = true := by
      cases h : T[i + 1]'(by omega)
      · exfalso; exact pillarMorph_no_bb B (p := i) (by omega) ⟨hTi, h⟩
      · rfl
    have haaa_loc : ∀ p (hp : p + 2 < T'.length),
        T'[p]'(by omega) = true → T'[p + 1]'(by omega) = true → T'[p + 2]'hp = true →
          i ≤ p + 2 ∧ p ≤ i := by
      intro p hp h1 h2 h3
      by_contra hne
      have h1' : T[p]'(by omega) = true := by rw [← hflip_ne p (by omega) (by omega), h1]
      have h2' : T[p + 1]'(by omega) = true := by rw [← hflip_ne (p + 1) (by omega) (by omega), h2]
      have h3' : T[p + 2]'(by omega) = true := by rw [← hflip_ne (p + 2) (by omega) (by omega), h3]
      exact pillarMorph_no_aaa B (by omega) ⟨h1', h2', h3'⟩
    have hT'i_m1 : T'[i - 1]'(by omega) = true := by
      rw [hflip_ne (i - 1) (by omega) (by omega), hTL]
    have hT'i : T'[i]'(by omega) = true := by rw [hflip_eq, hTi]; rfl
    have hT'i_p1 : T'[i + 1]'(by omega) = true := by
      rw [hflip_ne (i + 1) (by omega) (by omega), hTR]
    have hC_has_aaa : ∃ d, ∃ hd : d + 2 < c,
        C[d]'(by rw [hClen]; omega) = true ∧ C[d + 1]'(by rw [hClen]; omega) = true ∧
        C[d + 2]'(by rw [hClen]; omega) = true := by
      by_cases hi1 : i = 1
      · subst hi1
        have hc3 : 3 ≤ c := by
          obtain ⟨j, hj, hfalse⟩ := hC_has_false
          have hj0 : j ≠ 0 := by
            intro h; subst h; simp only [C, List.getElem_take] at hfalse
            rw [hT'i_m1] at hfalse; exact Bool.noConfusion hfalse
          have hj1 : j ≠ 1 := by
            intro h; subst h; simp only [C, List.getElem_take] at hfalse
            rw [hT'i] at hfalse; exact Bool.noConfusion hfalse
          have hj2 : j ≠ 2 := by
            intro h; subst h; simp only [C, List.getElem_take] at hfalse
            rw [hT'i_p1] at hfalse; exact Bool.noConfusion hfalse
          omega
        refine ⟨0, by omega, ?_, ?_, ?_⟩
        · simpa only [C, List.getElem_take] using hT'i_m1
        · simpa only [C, List.getElem_take] using hT'i
        · simpa only [C, List.getElem_take] using hT'i_p1
      · by_cases hin2 : i = T.length - 2
        · have hc3 : 3 ≤ c := by
            obtain ⟨j, hj, hfalse⟩ := hC_has_false
            have e := hocc_suf.getElem (j := j) (by rw [hClen]; exact hj)
            rw [hfalse] at e
            by_contra hlt3
            have hj1 : j = 0 ∨ j = 1 := by omega
            rcases hj1 with rfl | rfl
            · rw [getElem_idx_eq (show T'.length - c + 0 = i by omega) (by omega), hT'i] at e
              exact Bool.noConfusion e
            · rw [getElem_idx_eq (show T'.length - c + 1 = i + 1 by omega) (by omega), hT'i_p1] at e
              exact Bool.noConfusion e
          refine ⟨c - 3, by omega, ?_, ?_, ?_⟩
          · have e := hocc_suf.getElem (j := c - 3) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show T'.length - c + (c - 3) = i - 1 by omega) (by omega),
              hT'i_m1] at e
            exact e.symm
          · have e := hocc_suf.getElem (j := c - 2) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show T'.length - c + (c - 2) = i by omega) (by omega), hT'i] at e
            rw [getElem_idx_eq (show c - 3 + 1 = c - 2 by omega) (by rw [hClen]; omega)]
            exact e.symm
          · have e := hocc_suf.getElem (j := c - 1) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show T'.length - c + (c - 1) = i + 1 by omega) (by omega),
              hT'i_p1] at e
            rw [getElem_idx_eq (show c - 3 + 2 = c - 1 by omega) (by rw [hClen]; omega)]
            exact e.symm
        · have hC1 : C[1]'(by rw [hClen]; omega) = false := by
            simp only [C, List.getElem_take]
            rw [hflip_ne 1 (by omega) (by omega), hT1]
          have hCn2 : C[c - 2]'(by rw [hClen]; omega) = false := by
            have e := hocc_suf.getElem (j := c - 2) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show T'.length - c + (c - 2) = T.length - 2 by omega)
              (by omega)] at e
            rw [← e, hflip_ne (T.length - 2) (by omega) (by omega), hTn2]
          obtain ⟨p, hp_occ, hp_le, hp_gt⟩ := hcov.2 i (by omega)
          rw [hClen] at hp_gt
          have hp_lt : p < i := by
            by_contra hge
            have hpeq : p = i := by omega
            subst hpeq
            have e := hp_occ.getElem (j := 1) (by rw [hClen]; omega)
            rw [hC1, hT'i_p1] at e; exact Bool.noConfusion e
          have hp_end : i + 1 < p + c := by
            by_contra hge
            have e := hp_occ.getElem (j := c - 2) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show p + (c - 2) = i - 1 by omega) (by omega), hCn2, hT'i_m1] at e
            exact Bool.noConfusion e
          refine ⟨i - 1 - p, by omega, ?_, ?_, ?_⟩
          · have e := hp_occ.getElem (j := i - 1 - p) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show p + (i - 1 - p) = i - 1 by omega) (by omega), hT'i_m1] at e
            exact e.symm
          · have e := hp_occ.getElem (j := i - 1 - p + 1) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show p + (i - 1 - p + 1) = i by omega) (by omega), hT'i] at e
            exact e.symm
          · have e := hp_occ.getElem (j := i - 1 - p + 2) (by rw [hClen]; omega)
            rw [getElem_idx_eq (show p + (i - 1 - p + 2) = i + 1 by omega) (by omega),
              hT'i_p1] at e
            exact e.symm
    obtain ⟨d, hd, hC0, hC1, hC2⟩ := hC_has_aaa
    have h1 : i ≤ d + 2 ∧ d ≤ i := by
      apply haaa_loc d (by omega)
      · simpa only [C, List.getElem_take] using hC0
      · simpa only [C, List.getElem_take] using hC1
      · simpa only [C, List.getElem_take] using hC2
    have h2 : i ≤ (T'.length - c + d) + 2 ∧ T'.length - c + d ≤ i := by
      apply haaa_loc (T'.length - c + d) (by omega)
      · rw [hocc_suf.getElem (j := d) (by rw [hClen]; omega)]; exact hC0
      · rw [getElem_idx_eq (show T'.length - c + d + 1 = T'.length - c + (d + 1) by omega)
            (by omega), hocc_suf.getElem (j := d + 1) (by rw [hClen]; omega)]
        exact hC1
      · rw [getElem_idx_eq (show T'.length - c + d + 2 = T'.length - c + (d + 2) by omega)
            (by omega), hocc_suf.getElem (j := d + 2) (by rw [hClen]; omega)]
        exact hC2
    have hper12 : T'.length - c = 1 ∨ T'.length - c = 2 := by omega
    rcases hper12 with h1' | h2'
    · rw [h1'] at hper_nc; exact hno_per1 hper_nc
    · rw [h2'] at hper_nc; exact hno_per2 hper_nc

end Papers.arxiv_2409_14559

end
