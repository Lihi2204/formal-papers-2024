module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim L. Alderson, "Bounds on MLDR Codes Over
   ℤ pt", arXiv:2408.11107, https://arxiv.org/abs/2408.11107, DOI:
   https://doi.org/10.1109/tit.2025.3579249. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11107.Defs

/-!
# Established Bounds on $\Phi(n, K, p^t)$ Over $\mathbb{Z}_{p^t}$

This module formalizes Section 2.4 (`\label{subsec: Established bounds}`, lines 215–338 of
`MLDR_Codes_v2.tex`) of Tim L. Alderson, *"Bounds on MLDR Codes Over $\mathbb{Z}_{p^t}$"*
(`arXiv:2408.11107v3`), under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` coding-theory carriers:

* **Wyner–Graham Plotkin-type Lee bound**: general subset and linear-code forms
  (`wyner_graham_bound`, `wyner_graham_linearCode_bound`, `\label{thm: Wyner and Graham}`) and
  the MLDR rank corollary (`wyner_graham_mldr_bound`, `\label{cor: Wyner and Graham MLDR}`).
* **Shiromoto–Yoshida Singleton-type Lee bound**: linear-code and MLDR forms
  (`shiromoto_yoshida_bound`, `shiromoto_yoshida_mldr_bound`, `\cite{Shiromoto2001}`).
* **Chiang–Wolf and Alderson–Huntemann average-Lee-weight bounds**: integral $p^t$-type bound
  (`chiang_wolf_integral_ptType_bound`, `\label{ChiangWolfgeneral}`), free-rank linear-code
  bound (`chiang_wolf_bound`, `\label{thm: ChiangWolf}`), prime-field MLDR corollary
  (`chiang_wolf_prime_mldr_bound`, `\label{cor: Chiang and Wolf}`), and prime-power MLDR
  corollary (`chiang_wolf_general_mldr_bound`, `\label{cor: ChiangWolfgeneral}`).
* **Alderson–Huntemann maximum-Lee-weight $p^t$-type bound**: sharp general and linear-code
  forms (`leeMinDist_le_maxElemLeeWeight_mul_sub_floor_ptType`,
  `leeMinDist_linearCode_le_maxElemLeeWeight_mul_sub_floor_ptType`,
  `\label{maintheoremgeneralAH}`) and MLDR rank corollary
  (`mldrMaxLeeMinDist_le_maxElemLeeWeight_mul_sub_div`, `\label{cor: maintheoremgeneralAH}`).
* **Socle scaling, Bariffi–Weger, and Byrne–Weger bounds**: socle Lee-distance scaling
  (`leeMinDist_le_pow_sub_one_mul_leeMinDist_socleCode`), Byrne–Weger bound (`byrne_weger_bound`,
  `\label{thm: ByrneWeger}`), Bariffi–Weger bound (`bariffi_weger_bound`), and prime-alphabet
  coincidence of the Chiang–Wolf, Alderson–Huntemann, and Byrne–Weger upper bounds
  (`prime_established_mldr_bounds_coincide`, `\label{rem: compare with Chiang and Wolf}`).

## Source correspondence

* `MLDR_Codes_v2.tex`, Section 2.4
  (`\label{subsec: Established bounds}`): `\label{thm: Wyner and Graham}`,
  `\label{cor: Wyner and Graham MLDR}`, Lemma `\cite{Shiromoto2001}`,
  `\label{maintheoremgeneralAH}`, `\label{cor: maintheoremgeneralAH}`,
  `\label{thm: ChiangWolf}`, `\label{cor: Chiang and Wolf}`, `\label{ChiangWolfgeneral}`,
  `\label{cor: ChiangWolfgeneral}`, Bariffi–Weger display (L323), and `\label{thm: ByrneWeger}`.

## Formalization notes

1. In `\label{maintheoremgeneralAH}` and `\label{cor: maintheoremgeneralAH}`, the sporadic case
   $(n, \lfloor\kappa\rfloor, p^t) = (2, 1, 5)$ (corresponding to $(n, K, p, t) = (2, 1, 5, 1)$)
   violates $d_L(\mathcal{C}) \le M_L(5)(2 - 1) = 2$: the linear $[2, 1]_5$ code spanned by
   $(1, 2)$ has $p^t$-type $\kappa = 1 < 2$ and minimum Lee distance $3$
   (`alderson_huntemann_counterexample_two_one_five_one`,
   `alderson_huntemann_mldr_counterexample_two_one_five_one`). Excluding this single triplet
   makes both bounds hold unconditionally.
2. In `\label{thm: ChiangWolf}` and `\label{cor: ChiangWolfgeneral}`, positivity of the free
   rank ($k_1 \ge 1$) and of $\lfloor K / t \rfloor$ ($t \le K$) are required: for
   $(n, K, p, t) = (3, 1, 2, 2)$ over $\mathbb{Z}_4$, the linear code spanned by $(2, 2, 2)$
   has rank $K = 1$, free rank $k_1 = 0$, and $d_L(\mathcal{C}) = 6 > 16 / 3 = \mu_4 (3 - 0 + 1)$
   (`chiang_wolf_counterexample_freeRank_zero`,
   `chiang_wolf_general_mldr_counterexample_lt`).
-/

public section

namespace Papers.arxiv_2408_11107

open TauCeti InformationTheory.Coding

/-! ### 1. Wyner–Graham Bound -/

private def inArc {q : ℕ} (u a : ZMod q) : Bool :=
  decide ((a - u).val < q / 2)

private lemma inArc_eq {q : ℕ} (u a : ZMod q) : inArc u a = decide ((a - u).val < q / 2) := rfl

private lemma card_arc_diff_of_le_half {q : ℕ} [NeZero q] {z : ZMod q} (hz : z.val ≤ q / 2) :
    (Finset.univ.filter fun w : ZMod q ↦ decide (w.val < q / 2) ≠
        decide ((z + w).val < q / 2)).card = 2 * z.val := by
  set m := q / 2
  have h2m : 2 * m ≤ q := Nat.mul_div_le q 2
  let k := z.val
  let S₁ : Finset ℕ := Finset.Ico (m - k) m
  let S₂ : Finset ℕ := Finset.Ico (q - k) q
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rw [Finset.mem_Ico] at hx₁ hx₂; omega
  have hcardS : (S₁ ∪ S₂).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]; omega
  rw [← hcardS]
  refine Finset.card_bij (fun w _ ↦ w.val) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ ZMod.val_injective q h) (fun x hx ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, decide_eq_decide] at hw
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    have hwq : w.val < q := w.val_lt
    by_cases hwm : w.val < m
    · have hadd : (z + w).val = k + w.val := by
        rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
      have hge : ¬ (z + w).val < m := fun h ↦ hw (iff_of_true hwm h)
      left; omega
    · have hlt2 : (z + w).val < m := by by_contra hge; exact hw (iff_of_false hwm hge)
      by_cases hsum : z.val + w.val < q
      · rw [ZMod.val_add, Nat.mod_eq_of_lt hsum] at hlt2; omega
      · right; omega
  · rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico] at hx
    have hxq : x < q := by omega
    refine ⟨(x : ZMod q), ?_, ZMod.val_natCast_of_lt hxq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, decide_eq_decide]
    rw [ZMod.val_natCast_of_lt hxq]
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have hadd : (z + (x : ZMod q)).val = k + x := by
        rw [ZMod.val_add, ZMod.val_natCast_of_lt hxq, Nat.mod_eq_of_lt (by omega)]
      rw [hadd]; omega
    · have hadd : (z + (x : ZMod q)).val = k + x - q := by
        rw [ZMod.val_add, ZMod.val_natCast_of_lt hxq, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [hadd]; omega

private lemma card_inArc_xor_eq_two_mul_leeWeight {q : ℕ} [NeZero q] (a b : ZMod q) :
    (Finset.univ.filter fun u : ZMod q ↦ inArc u a ≠ inArc u b).card =
      2 * ZMod.leeWeight (a - b) := by
  have hbij : ∀ x y : ZMod q,
      (Finset.univ.filter fun u : ZMod q ↦ inArc u x ≠ inArc u y).card =
        (Finset.univ.filter fun w : ZMod q ↦
          decide (w.val < q / 2) ≠ decide (((x - y) + w).val < q / 2)).card := by
    intro x y
    refine Finset.card_bij (fun u _ ↦ y - u) (fun u hu ↦ ?_)
      (fun _ _ _ _ h ↦ sub_right_injective h) (fun w hw ↦ ⟨y - w, ?_, sub_sub_cancel y w⟩)
    · rw [Finset.mem_filter] at hu ⊢
      rw [inArc_eq, inArc_eq] at hu
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [show x - y + (y - u) = x - u by ring]; exact hu.2.symm
    · rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [inArc_eq, inArc_eq, show x - (y - w) = x - y + w by ring, sub_sub_cancel]
      exact hw.2.symm
  by_cases hle : (a - b).val ≤ q - (a - b).val
  · rw [hbij a b, card_arc_diff_of_le_half (by omega), ZMod.leeWeight_def, min_eq_left hle]
  · have hne : a - b ≠ 0 := by rintro h0; rw [h0, ZMod.val_zero] at hle; omega
    have hval_neg : (b - a).val = q - (a - b).val := by
      rw [show b - a = -(a - b) by ring, ZMod.neg_val, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne]
    have hsymm : (Finset.univ.filter fun u : ZMod q ↦ inArc u a ≠ inArc u b) =
        (Finset.univ.filter fun u : ZMod q ↦ inArc u b ≠ inArc u a) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
    rw [hsymm, hbij b a, card_arc_diff_of_le_half (by omega), hval_neg, ZMod.leeWeight_def,
      min_eq_right (by omega)]

private lemma card_inArc_eq_half (q : ℕ) [NeZero q] (a : ZMod q) :
    (Finset.univ.filter fun u : ZMod q ↦ inArc u a = true).card = q / 2 := by
  have hm : q / 2 ≤ q := Nat.div_le_self q 2
  rw [← Finset.card_range (q / 2)]
  refine Finset.card_bij (fun u _ ↦ (a - u).val) (fun u hu ↦ ?_)
    (fun _ _ _ _ h ↦ sub_right_injective (ZMod.val_injective q h))
    (fun k hk ↦ ⟨a - (k : ZMod q), ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inArc_eq, decide_eq_true_eq] at hu
    exact Finset.mem_range.mpr hu
  · have hkq : k < q := lt_of_lt_of_le (Finset.mem_range.mp hk) hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inArc_eq, decide_eq_true_eq,
      sub_sub_cancel, ZMod.val_natCast_of_lt hkq]
    exact Finset.mem_range.mp hk
  · rw [sub_sub_cancel, ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hm)]

private lemma half_mul_sub_div_eq_avgNonzeroLeeWeight {q : ℕ} (hq : 2 ≤ q) :
    ((q / 2 : ℕ) : ℚ) * ((q : ℚ) - ((q / 2 : ℕ) : ℚ)) / (q : ℚ) =
      ZMod.avgNonzeroLeeWeight q * (((q : ℚ) - 1) / (q : ℚ)) := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hq1 : (q : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  by_cases heven : Even q
  · have hm : ((q / 2 : ℕ) : ℚ) = (q : ℚ) / 2 := by
      obtain ⟨k, rfl⟩ := heven; rw [show (k + k) / 2 = k by omega]; push_cast; ring
    rw [ZMod.avgNonzeroLeeWeight_even hq heven, hm]; field_simp; ring
  · have hodd : Odd q := Nat.not_even_iff_odd.mp heven
    have hm : ((q / 2 : ℕ) : ℚ) = ((q : ℚ) - 1) / 2 := by
      obtain ⟨k, rfl⟩ := hodd; rw [show (2 * k + 1) / 2 = k by omega]; push_cast; ring
    rw [ZMod.avgNonzeroLeeWeight_odd hq hodd, hm]; field_simp; ring

private lemma sum_leeWeight_sub_le {q : ℕ} (hq : 2 ≤ q) {α : Type*} [Fintype α]
    (f : α → ZMod q) :
    ∑ x : α, ∑ y : α, (ZMod.leeWeight (f x - f y) : ℚ) ≤
      ZMod.avgNonzeroLeeWeight q * (((q : ℚ) - 1) / (q : ℚ)) * (Fintype.card α : ℚ) ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  let M := Fintype.card α
  let A : ZMod q → ℕ := fun u ↦ (Finset.univ.filter fun x : α ↦ inArc u (f x) = true).card
  have hA_le : ∀ u : ZMod q, A u ≤ M := fun _ ↦ Finset.card_filter_le _ _
  have hpair : ∀ u : ZMod q,
      ∑ x : α, ∑ y : α, (if inArc u (f x) ≠ inArc u (f y) then (1 : ℕ) else 0) =
        2 * A u * (M - A u) := by
    intro u
    let S := Finset.univ.filter fun x : α ↦ inArc u (f x) = true
    let T := Finset.univ.filter fun x : α ↦ inArc u (f x) = false
    have hST : A u + T.card = M := by
      simpa [A, T, Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (fun x : α ↦ inArc u (f x) = true)
          (s := Finset.univ)
    have hinner : ∀ x : α,
        ∑ y : α, (if inArc u (f x) ≠ inArc u (f y) then (1 : ℕ) else 0) =
          if inArc u (f x) = true then T.card else S.card := fun x ↦ by
      cases inArc u (f x) <;> simp [S, T]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      show (Finset.univ.filter fun x : α ↦ ¬ inArc u (f x) = true) = T by ext x; simp [T]]
    change A u * T.card + T.card * A u = 2 * A u * (M - A u)
    rw [show T.card = M - A u by omega]; ring
  have hsum_nat : ∑ x : α, ∑ y : α, ZMod.leeWeight (f x - f y) =
      ∑ u : ZMod q, A u * (M - A u) := by
    refine Nat.mul_left_cancel two_pos ?_
    calc 2 * ∑ x : α, ∑ y : α, ZMod.leeWeight (f x - f y)
        = ∑ x : α, ∑ y : α,
            ∑ u : ZMod q, (if inArc u (f x) ≠ inArc u (f y) then 1 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← card_inArc_xor_eq_two_mul_leeWeight (f x) (f y), Finset.card_filter]
      _ = ∑ u : ZMod q, 2 * A u * (M - A u) := by
          conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; simp_rw [hpair]
      _ = 2 * ∑ u : ZMod q, A u * (M - A u) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsumA_q : ∑ u : ZMod q, (A u : ℚ) = ((q / 2 : ℕ) : ℚ) * (M : ℚ) := by
    suffices h : ∑ u : ZMod q, A u = (q / 2) * M by exact_mod_cast h
    simp only [A, Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, card_inArc_eq_half]
    simp [M, mul_comm]
  have hsum_q : ∑ x : α, ∑ y : α, (ZMod.leeWeight (f x - f y) : ℚ) =
      (M : ℚ) * ∑ u : ZMod q, (A u : ℚ) - ∑ u : ZMod q, (A u : ℚ) ^ 2 := by
    rw [show (∑ x : α, ∑ y : α, (ZMod.leeWeight (f x - f y) : ℚ)) =
        ((∑ x : α, ∑ y : α, ZMod.leeWeight (f x - f y) : ℕ) : ℚ) by simp [Nat.cast_sum],
      hsum_nat, Nat.cast_sum]
    have hterm : ∀ u : ZMod q, ((A u * (M - A u) : ℕ) : ℚ) =
        (M : ℚ) * (A u : ℚ) - (A u : ℚ) ^ 2 := fun u ↦ by
      rw [Nat.cast_mul, Nat.cast_sub (hA_le u)]; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
  have hcs : (((q / 2 : ℕ) : ℚ) * (M : ℚ)) ^ 2 / (q : ℚ) ≤ ∑ u : ZMod q, (A u : ℚ) ^ 2 := by
    rw [div_le_iff₀ hq_pos]
    have hnn : (0 : ℚ) ≤
        ∑ u : ZMod q, ((q : ℚ) * (A u : ℚ) - ((q / 2 : ℕ) : ℚ) * (M : ℚ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ u : ZMod q, ((q : ℚ) * (A u : ℚ) - ((q / 2 : ℕ) : ℚ) * (M : ℚ)) ^ 2 =
        (q : ℚ) * ((q : ℚ) * ∑ u : ZMod q, (A u : ℚ) ^ 2 -
          (((q / 2 : ℕ) : ℚ) * (M : ℚ)) ^ 2) := by
      simp_rw [show ∀ u : ZMod q,
          ((q : ℚ) * (A u : ℚ) - ((q / 2 : ℕ) : ℚ) * (M : ℚ)) ^ 2 =
            (q : ℚ) ^ 2 * (A u : ℚ) ^ 2 -
              2 * (q : ℚ) * (((q / 2 : ℕ) : ℚ) * (M : ℚ)) * (A u : ℚ) +
              (((q / 2 : ℕ) : ℚ) * (M : ℚ)) ^ 2 from fun _ ↦ by ring]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hsumA_q]
      ring
    linarith [nonneg_of_mul_nonneg_right (hexp ▸ hnn) hq_pos]
  rw [← half_mul_sub_div_eq_avgNonzeroLeeWeight hq, hsum_q, hsumA_q]
  have hident : (M : ℚ) * (((q / 2 : ℕ) : ℚ) * (M : ℚ)) -
      (((q / 2 : ℕ) : ℚ) * (M : ℚ)) ^ 2 / (q : ℚ) =
      ((q / 2 : ℕ) : ℚ) * ((q : ℚ) - ((q / 2 : ℕ) : ℚ)) / (q : ℚ) * (M : ℚ) ^ 2 := by
    field_simp
  linarith

private lemma wyner_graham_zmod {q : ℕ} (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    {E : Set (ι → ZMod q)} (hE : E.Nontrivial) :
    (Set.leeMinDist E : ℚ) ≤
      (Fintype.card ι : ℚ) * ZMod.avgNonzeroLeeWeight q * (((q : ℚ) - 1) / (q : ℚ)) *
        ((Nat.card E : ℚ) / ((Nat.card E : ℚ) - 1)) := by
  classical
  have : NeZero q := ⟨by omega⟩
  let _ : Fintype E := Fintype.ofFinite E
  let M := Fintype.card E
  have hM_eq : Nat.card E = M := Nat.card_eq_fintype_card
  have _ : Nontrivial E := hE.coe_sort
  have hM2 : 2 ≤ M := Fintype.one_lt_card
  have hupper : ∑ x : E, ∑ y : E, (leeDist x.1 y.1 : ℚ) ≤
      (Fintype.card ι : ℚ) * (ZMod.avgNonzeroLeeWeight q * (((q : ℚ) - 1) / (q : ℚ)) *
        (M : ℚ) ^ 2) := by
    have hswap : ∑ x : E, ∑ y : E, (leeDist x.1 y.1 : ℚ) =
        ∑ i : ι, ∑ x : E, ∑ y : E, (ZMod.leeWeight (x.1 i - y.1 i) : ℚ) := by
      simp_rw [leeDist_def, leeNorm_def, Pi.sub_apply, Nat.cast_sum]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap]
    calc ∑ i : ι, ∑ x : E, ∑ y : E, (ZMod.leeWeight (x.1 i - y.1 i) : ℚ)
        ≤ ∑ _i : ι, (ZMod.avgNonzeroLeeWeight q * (((q : ℚ) - 1) / (q : ℚ)) * (M : ℚ) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ sum_leeWeight_sub_le hq (fun x : E ↦ x.1 i)
      _ = (Fintype.card ι : ℚ) * (ZMod.avgNonzeroLeeWeight q * (((q : ℚ) - 1) / (q : ℚ)) *
            (M : ℚ) ^ 2) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlower : (M : ℚ) * ((M : ℚ) - 1) * (Set.leeMinDist E : ℚ) ≤
      ∑ x : E, ∑ y : E, (leeDist x.1 y.1 : ℚ) := by
    have hsum_le : ∑ x : E, ∑ y : E, (if x ≠ y then (Set.leeMinDist E : ℚ) else 0) ≤
        ∑ x : E, ∑ y : E, (leeDist x.1 y.1 : ℚ) :=
      Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
        split_ifs with hxy
        · exact_mod_cast Set.leeMinDist_le x.2 y.2 (fun h ↦ hxy (Subtype.ext h))
        · positivity
    have hcount : ∀ x : E,
        ∑ y : E, (if x ≠ y then (Set.leeMinDist E : ℚ) else 0) =
          ((M : ℚ) - 1) * (Set.leeMinDist E : ℚ) := fun x ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        show (Finset.univ.filter fun y : E ↦ x ≠ y) = Finset.univ.erase x by ext y; simp [ne_comm],
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
        Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    simp_rw [hcount] at hsum_le
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at hsum_le
  have hM2_q : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM2
  have hM_pos : (0 : ℚ) < (M : ℚ) := by linarith
  have hM1_pos : (0 : ℚ) < (M : ℚ) - 1 := by linarith
  rw [hM_eq, show (Fintype.card ι : ℚ) * ZMod.avgNonzeroLeeWeight q * (((q : ℚ) - 1) / (q : ℚ)) *
      ((M : ℚ) / ((M : ℚ) - 1)) =
    ((Fintype.card ι : ℚ) * (ZMod.avgNonzeroLeeWeight q * (((q : ℚ) - 1) / (q : ℚ)) *
      (M : ℚ) ^ 2)) / ((M : ℚ) * ((M : ℚ) - 1)) by field_simp]
  rw [le_div_iff₀ (mul_pos hM_pos hM1_pos)]
  linarith

/-- **Wyner–Graham bound (1968)**: for prime $p$, $t \ge 1$, $q = p^t$, and any nontrivial code
$E \subseteq (\mathbb{Z}_{p^t})^\iota$,
$d_L(E) \le |\iota| \cdot \mu_q \cdot \frac{q - 1}{q} \cdot \frac{|E|}{|E| - 1}$. -/
theorem wyner_graham_bound {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) {ι : Type*} [Fintype ι]
    {E : Set (ι → ZMod (p ^ t))} (hE : E.Nontrivial) :
    (Set.leeMinDist E : ℚ) ≤
      (Fintype.card ι : ℚ) * ZMod.avgNonzeroLeeWeight (p ^ t) *
        ((((p ^ t : ℕ) : ℚ) - 1) / ((p ^ t : ℕ) : ℚ)) *
        ((Nat.card E : ℚ) / ((Nat.card E : ℚ) - 1)) :=
  wyner_graham_zmod (le_trans hp.two_le (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ht) p)) hE

/-- **Wyner–Graham bound for linear codes**: for prime $p$, $t \ge 1$, $q = p^t$, and any nonzero
linear code $C \le (\mathbb{Z}_{p^t})^\iota$,
$d_L(C) \le |\iota| \cdot \mu_q \cdot \frac{q - 1}{q} \cdot \frac{|C|}{|C| - 1}$. -/
theorem wyner_graham_linearCode_bound {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) {ι : Type*}
    [Fintype ι] {C : LinearCode (ZMod (p ^ t)) ι} (hC : C ≠ ⊥) :
    (Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) : ℚ) ≤
      (Fintype.card ι : ℚ) * ZMod.avgNonzeroLeeWeight (p ^ t) *
        ((((p ^ t : ℕ) : ℚ) - 1) / ((p ^ t : ℕ) : ℚ)) *
        ((Nat.card C : ℚ) / ((Nat.card C : ℚ) - 1)) := by
  obtain ⟨x, hx, hx0⟩ := C.exists_mem_ne_zero_of_ne_bot hC
  exact wyner_graham_bound hp ht ⟨0, C.zero_mem, x, hx, hx0.symm⟩

/-- **Wyner–Graham MLDR bound**: for prime $p$, $t \ge 1$, $q = p^t$, and $1 \le K \le n$,
$\Phi(n, K, p^t) \le n \cdot \mu_q \cdot \frac{q - 1}{q} \cdot \frac{p^K}{p^K - 1}$. -/
theorem wyner_graham_mldr_bound {n K p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (hK : 1 ≤ K)
    (hKn : K ≤ n) :
    (mldrMaxLeeMinDist n K p t : ℚ) ≤
      (n : ℚ) * ZMod.avgNonzeroLeeWeight (p ^ t) *
        ((((p ^ t : ℕ) : ℚ) - 1) / ((p ^ t : ℕ) : ℚ)) *
        (((p ^ K : ℕ) : ℚ) / (((p ^ K : ℕ) : ℚ) - 1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, hrank, hdist⟩ := exists_linearCode_leeMinDist_eq_mldrMaxLeeMinDist hp ht hKn
  have hC : C ≠ ⊥ := by
    rintro rfl; rw [(LinearCode.pRank_eq_zero_iff _).mp rfl] at hrank; omega
  have hwg := wyner_graham_linearCode_bound hp ht hC
  rw [Fintype.card_fin, hdist] at hwg
  have hcard : ((p ^ K : ℕ) : ℚ) ≤ (Nat.card C : ℚ) := by
    exact_mod_cast (hrank ▸ LinearCode.pow_pRank_le_natCard C)
  have hpK2 : (2 : ℚ) ≤ ((p ^ K : ℕ) : ℚ) := by
    exact_mod_cast le_trans hp.two_le (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hK) p)
  have hfrac : (Nat.card C : ℚ) / ((Nat.card C : ℚ) - 1) ≤
      ((p ^ K : ℕ) : ℚ) / (((p ^ K : ℕ) : ℚ) - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hq : 2 ≤ p ^ t := le_trans hp.two_le (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ht) p)
  have hq_q : (2 : ℚ) ≤ ((p ^ t : ℕ) : ℚ) := by exact_mod_cast hq
  have hpref_nn : (0 : ℚ) ≤ (n : ℚ) * ZMod.avgNonzeroLeeWeight (p ^ t) *
      ((((p ^ t : ℕ) : ℚ) - 1) / ((p ^ t : ℕ) : ℚ)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (ZMod.avgNonzeroLeeWeight_pos hq).le)
      (div_nonneg (by linarith) (by linarith))
  exact hwg.trans (mul_le_mul_of_nonneg_left hfrac hpref_nn)

/-! ### 2. Shiromoto–Yoshida Bound -/

/-- **Shiromoto–Yoshida bound (2001)**: for prime $p$, $t \ge 1$, and any nonzero linear code
$C \le (\mathbb{Z}_{p^t})^\iota$ of rank $K = r_p(C)$,
$d_L(C) \le M_L(p^t) \cdot (|\iota| - K + 1)$. -/
theorem shiromoto_yoshida_bound {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod (p ^ t)) ι} (hC : C ≠ ⊥) :
    Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) ≤
      ZMod.maxElemLeeWeight (p ^ t) * (Fintype.card ι - AddCommGroup.pRank C p + 1) :=
  Set.leeMinDist_le_maxElemLeeWeight_mul_hammingMinDist.trans
    (Nat.mul_le_mul_left _ (singleton_bound_prime_pow ht hC).2)

/-- **Shiromoto–Yoshida MLDR bound**: for prime $p$, $t \ge 1$, and $1 \le K \le n$,
$\Phi(n, K, p^t) \le M_L(p^t) \cdot (n - K + 1)$. -/
theorem shiromoto_yoshida_mldr_bound {n K p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (hK : 1 ≤ K)
    (hKn : K ≤ n) :
    mldrMaxLeeMinDist n K p t ≤ ZMod.maxElemLeeWeight (p ^ t) * (n - K + 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, hrank, hdist⟩ := exists_linearCode_leeMinDist_eq_mldrMaxLeeMinDist hp ht hKn
  have hC : C ≠ ⊥ := by
    rintro rfl; rw [(LinearCode.pRank_eq_zero_iff _).mp rfl] at hrank; omega
  simpa [Fintype.card_fin, hrank, hdist] using shiromoto_yoshida_bound ht hC

/-! ### 3. Chiang–Wolf and Alderson–Huntemann Integral $p^t$-Type Bounds -/

private lemma nontrivial_of_two_le_natCard {α : Type*} [Finite α] {E : Set α}
    (h2 : 2 ≤ Nat.card E) : E.Nontrivial := by
  let _ : Fintype E := Fintype.ofFinite E
  have _ : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  exact ⟨x.1, x.2, y.1, y.2, fun h ↦ hxy (Subtype.ext h)⟩

private lemma exists_tail_shortening {q n M : ℕ} [NeZero q] (hM2 : 2 ≤ M)
    {E : Set (Fin (n + 1) → ZMod q)} (hcard : q * M ≤ Nat.card E) :
    ∃ E' : Set (Fin n → ZMod q), M ≤ Nat.card E' ∧ Set.leeMinDist E ≤ Set.leeMinDist E' := by
  classical
  let s : Finset (Fin (n + 1) → ZMod q) := E.toFinset
  have hs_card : s.card = Nat.card E := by rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
  have hpigeon : ∃ a : ZMod q, M ≤ (s.filter fun x ↦ x 0 = a).card := by
    by_contra! hlt
    have hsum_eq : s.card = ∑ a : ZMod q, (s.filter fun x ↦ x 0 = a).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (n + 1) → ZMod q ↦ x 0) (s := s)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hlt a
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, ← hsum_eq, hs_card] at hsum_lt
    omega
  obtain ⟨a, ha⟩ := hpigeon
  let Fa : Set (Fin (n + 1) → ZMod q) := {x ∈ E | x 0 = a}
  have hFa_card : M ≤ Nat.card Fa := by
    have hto : Fa.toFinset = s.filter fun x ↦ x 0 = a := by ext x; simp [Fa, s]
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, hto]; exact ha
  have hdist_tail : ∀ x ∈ Fa, ∀ y ∈ Fa, leeDist (Fin.tail x) (Fin.tail y) = leeDist x y := by
    intro x hx y hy
    rw [leeDist_def, leeDist_def, leeNorm_def, leeNorm_def, Fin.sum_univ_succ]
    simp [Pi.sub_apply, hx.2, hy.2, Fin.tail]
  have hinj : Set.InjOn Fin.tail Fa := fun x hx y hy hxy ↦
    leeDist_eq_zero_iff.mp (by rw [← hdist_tail x hx y hy, hxy, leeDist_self])
  refine ⟨Fin.tail '' Fa, ?_, ?_⟩
  · have heq := Nat.card_congr (Equiv.Set.imageOfInjOn Fin.tail Fa hinj).symm
    omega
  · rw [Set.leeMinDist_image Fin.tail fun x hx y hy _ ↦ hdist_tail x hx y hy]
    exact Set.leeMinDist_le_of_subset (nontrivial_of_two_le_natCard (by omega)) fun _ hx ↦ hx.1

private lemma reindex_equiv_code {q : ℕ} [NeZero q] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (E : Set (ι → ZMod q)) :
    ∃ E₀ : Set (κ → ZMod q), Nat.card E₀ = Nat.card E ∧ Set.leeMinDist E₀ = Set.leeMinDist E := by
  let f : (ι → ZMod q) ≃ (κ → ZMod q) := Equiv.arrowCongr e.symm (Equiv.refl (ZMod q))
  have hf_apply : ∀ x : ι → ZMod q, f x = x ∘ e := fun x ↦ by
    ext i; simp [f, Equiv.arrowCongr_apply]
  refine ⟨f '' E, Nat.card_congr (Equiv.Set.image f E f.injective).symm, ?_⟩
  refine Set.leeMinDist_image f fun x _ y _ _ ↦ ?_
  rw [hf_apply, hf_apply]
  exact Equiv.leeDist_comp e x y

private lemma leeMinDist_le_avg_of_pow_le_fin {q : ℕ} (hq : 2 ≤ q) :
    ∀ {κ : ℕ}, 1 ≤ κ → ∀ {n : ℕ} {E : Set (Fin n → ZMod q)}, q ^ κ ≤ Nat.card E →
      (Set.leeMinDist E : ℚ) ≤ ZMod.avgNonzeroLeeWeight q * ((n : ℚ) - (κ : ℚ) + 1)
  | 0, hκ, _, _, _ => absurd hκ (by omega)
  | 1, _, n, E, hcard => by
      classical
      have : NeZero q := ⟨by omega⟩
      rw [pow_one] at hcard
      let s : Finset (Fin n → ZMod q) := E.toFinset
      have hs : q ≤ s.card := by rwa [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hs
      have hE'_card : Nat.card (t : Set (Fin n → ZMod q)) = q := by
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, htcard]
      have hE'_nt : (t : Set (Fin n → ZMod q)).Nontrivial :=
        nontrivial_of_two_le_natCard (by omega)
      have hE'_sub : (t : Set (Fin n → ZMod q)) ⊆ E := fun x hx ↦ by simpa [s] using hts hx
      have hle : (Set.leeMinDist E : ℚ) ≤ (Set.leeMinDist (t : Set (Fin n → ZMod q)) : ℚ) := by
        exact_mod_cast Set.leeMinDist_le_of_subset hE'_nt hE'_sub
      have hwg := wyner_graham_zmod hq hE'_nt
      rw [Fintype.card_fin, hE'_card] at hwg
      have hq0 : (q : ℚ) ≠ 0 := by positivity
      have hq1 : (q : ℚ) - 1 ≠ 0 := by
        have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
        linarith
      refine hle.trans (hwg.trans_eq ?_)
      push_cast; field_simp; ring
  | κ + 2, _, n, E, hcard => by
      have : NeZero q := ⟨by omega⟩
      have hbound : Nat.card E ≤ q ^ n := by
        simpa [Nat.card_fun, Nat.card_zmod, Nat.card_fin] using
          Nat.card_mono (Set.toFinite (Set.univ : Set (Fin n → ZMod q))) (Set.subset_univ E)
      have hκn : κ + 2 ≤ n := (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp (hcard.trans hbound)
      cases n with
      | zero => omega
      | succ n' =>
        have hM2 : 2 ≤ q ^ (κ + 1) := le_trans hq (Nat.le_self_pow (by omega) q)
        obtain ⟨E', hE'_card, hE'_dist⟩ :=
          exists_tail_shortening hM2 (show q * q ^ (κ + 1) ≤ Nat.card E by rwa [← pow_succ'])
        have hih := leeMinDist_le_avg_of_pow_le_fin hq (by omega : 1 ≤ κ + 1) hE'_card
        have hle : (Set.leeMinDist E : ℚ) ≤ (Set.leeMinDist E' : ℚ) := by exact_mod_cast hE'_dist
        refine hle.trans (hih.trans_eq ?_)
        push_cast; ring

/-- **Cardinality-form Alderson–Huntemann average-Lee-weight bound**: for prime $p$, $t \ge 1$,
$\kappa \ge 1$, and any code $E \subseteq (\mathbb{Z}_{p^t})^\iota$ with $|E| \ge (p^t)^\kappa$,
$d_L(E) \le \mu_{p^t} \cdot (|\iota| - \kappa + 1)$. -/
theorem leeMinDist_le_avgNonzeroLeeWeight_of_pow_le_natCard {p t κ : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) (hκ : 1 ≤ κ) {ι : Type*} [Fintype ι] {E : Set (ι → ZMod (p ^ t))}
    (hcard : (p ^ t) ^ κ ≤ Nat.card E) :
    (Set.leeMinDist E : ℚ) ≤
      ZMod.avgNonzeroLeeWeight (p ^ t) * ((Fintype.card ι : ℚ) - (κ : ℚ) + 1) := by
  have hq : 2 ≤ p ^ t := le_trans hp.two_le (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ht) p)
  have : NeZero (p ^ t) := ⟨by omega⟩
  obtain ⟨E₀, hcard₀, hdist₀⟩ := reindex_equiv_code (Fintype.equivFin ι).symm E
  rw [← hdist₀]
  exact leeMinDist_le_avg_of_pow_le_fin hq hκ (hcard₀.symm ▸ hcard)

/-- **Alderson–Huntemann integral $p^t$-type bound (2013)**: for prime $p$, $t \ge 1$, and any
code $E \subseteq (\mathbb{Z}_{p^t})^\iota$ of integral $p^t$-type $\kappa$,
$d_L(E) \le \mu_{p^t} \cdot (|\iota| - \kappa + 1)$. -/
theorem chiang_wolf_integral_ptType_bound {p t κ : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    {ι : Type*} [Fintype ι] {E : Set (ι → ZMod (p ^ t))} (hE : HasIntegralPtType p t κ E) :
    (Set.leeMinDist E : ℚ) ≤
      ZMod.avgNonzeroLeeWeight (p ^ t) * ((Fintype.card ι : ℚ) - (κ : ℚ) + 1) := by
  have hq : 2 ≤ p ^ t := le_trans hp.two_le (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ht) p)
  have : NeZero (p ^ t) := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · have h1 : Nat.card E = 1 := by simpa using hasIntegralPtType_iff.mp hE
    let _ : Finite E := Set.toFinite E
    have hsub : E.Subsingleton := fun x hx y hy ↦ by
      have _ : Subsingleton E := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : E) ⟨y, hy⟩)
    rw [Set.leeMinDist_eq_zero_of_subsingleton hsub]
    have hnn : (0 : ℚ) ≤ (Fintype.card ι : ℚ) - ((0 : ℕ) : ℚ) + 1 := by
      have : (0 : ℚ) ≤ (Fintype.card ι : ℚ) := Nat.cast_nonneg _
      norm_num; linarith
    exact mul_nonneg (ZMod.avgNonzeroLeeWeight_pos hq).le hnn
  · exact leeMinDist_le_avgNonzeroLeeWeight_of_pow_le_natCard hp ht hκ
      (hasIntegralPtType_iff.mp hE).ge

/-- **Chiang–Wolf bound (1971)**: for prime $p$, $t \ge 1$, and any linear code
$C \le (\mathbb{Z}_{p^t})^\iota$ with positive free rank $k_1 = \mathrm{freeRank}(C) \ge 1$,
$d_L(C) \le \mu_{p^t} \cdot (|\iota| - k_1 + 1)$. -/
theorem chiang_wolf_bound {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod (p ^ t)) ι} (hk1 : 1 ≤ freeRank C) :
    (Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) : ℚ) ≤
      ZMod.avgNonzeroLeeWeight (p ^ t) * ((Fintype.card ι : ℚ) - (freeRank C : ℚ) + 1) := by
  have hp : p.Prime := Fact.out
  have hq : 2 ≤ p ^ t := le_trans hp.two_le (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ht) p)
  have : NeZero (p ^ t) := ⟨by omega⟩
  obtain ⟨D, hDC, -, hDcard⟩ := LinearCode.exists_free_subcode_of_freeRank ht C
  rw [← freeRank_def] at hDcard
  have hD2 : 2 ≤ Nat.card (D : Set (ι → ZMod (p ^ t))) := by
    change 2 ≤ Nat.card D
    rw [hDcard]
    exact le_trans hq (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hk1) (p ^ t))
  have hle : (Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) : ℚ) ≤
      (Set.leeMinDist (D : Set (ι → ZMod (p ^ t))) : ℚ) := by
    exact_mod_cast Set.leeMinDist_le_of_subset (nontrivial_of_two_le_natCard hD2) hDC
  exact hle.trans (chiang_wolf_integral_ptType_bound hp ht (hasIntegralPtType_iff.mpr hDcard))

/-- **Chiang–Wolf prime-field MLDR bound**: for prime $p$ and $1 \le K \le n$,
$\Phi(n, K, p) \le \mu_p \cdot (n - K + 1)$. -/
theorem chiang_wolf_prime_mldr_bound {n K p : ℕ} (hp : p.Prime) (hK : 1 ≤ K) (hKn : K ≤ n) :
    (mldrMaxLeeMinDist n K p 1 : ℚ) ≤ ZMod.avgNonzeroLeeWeight p * ((n : ℚ) - (K : ℚ) + 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, hrank, hdist⟩ := exists_linearCode_leeMinDist_eq_mldrMaxLeeMinDist hp le_rfl hKn
  have hcard : (p ^ 1) ^ K ≤ Nat.card C := by
    simpa [pow_one, hrank] using LinearCode.pow_pRank_le_natCard C
  simpa [Fintype.card_fin, pow_one, hdist] using
    leeMinDist_le_avgNonzeroLeeWeight_of_pow_le_natCard hp le_rfl hK
      (E := (C : Set (Fin n → ZMod (p ^ 1)))) hcard

/-- **Alderson–Huntemann prime-power MLDR bound**: for prime $p$, $1 \le t \le K \le n$, and
$q = p^t$, $\Phi(n, K, p^t) \le \mu_q \cdot (n - \lfloor K / t \rfloor + 1)$. -/
theorem chiang_wolf_general_mldr_bound {n K p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (htK : t ≤ K)
    (hKn : K ≤ n) :
    (mldrMaxLeeMinDist n K p t : ℚ) ≤
      ZMod.avgNonzeroLeeWeight (p ^ t) * ((n : ℚ) - ((K / t : ℕ) : ℚ) + 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, hrank, hdist⟩ :=
    exists_linearCode_leeMinDist_eq_mldrMaxLeeMinDist hp ht hKn
  have hpow : (p ^ t) ^ (K / t) ≤ Nat.card C := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hp.pos (Nat.mul_div_le K t)).trans
      (hrank ▸ LinearCode.pow_pRank_le_natCard C)
  simpa [Fintype.card_fin, hdist] using
    leeMinDist_le_avgNonzeroLeeWeight_of_pow_le_natCard hp ht (Nat.div_pos htK ht)
      (E := (C : Set (Fin n → ZMod (p ^ t)))) hpow

private def zmodFourTwoRepCode : LinearCode (ZMod (2 ^ 2)) (Fin 3) :=
  Submodule.span (ZMod (2 ^ 2)) {(![2, 2, 2] : Fin 3 → ZMod (2 ^ 2))}

private lemma zmodFourTwoRepCode_props :
    zmodFourTwoRepCode ≠ ⊥ ∧
      Nat.card zmodFourTwoRepCode = 2 ∧
      AddCommGroup.pRank zmodFourTwoRepCode 2 = 1 ∧
      freeRank zmodFourTwoRepCode = 0 ∧
      Set.leeMinDist (zmodFourTwoRepCode : Set (Fin 3 → ZMod (2 ^ 2))) = 6 := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let v : Fin 3 → ZMod (2 ^ 2) := ![2, 2, 2]
  have hv_ne : v ≠ 0 := by decide
  have hv_mem : v ∈ zmodFourTwoRepCode := Submodule.subset_span rfl
  have hne : zmodFourTwoRepCode ≠ ⊥ := fun h ↦ hv_ne (Submodule.mem_bot _ |>.mp (h ▸ hv_mem))
  have hmem_iff : ∀ x : Fin 3 → ZMod (2 ^ 2), x ∈ zmodFourTwoRepCode ↔ x = 0 ∨ x = v := by
    intro x
    rw [zmodFourTwoRepCode, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
    · subst hc; fin_cases c <;> first | (left; decide) | (right; decide)
    · rintro (rfl | rfl); exacts [⟨0, by simp⟩, ⟨1, one_smul _ _⟩]
  have hcard : Nat.card zmodFourTwoRepCode = 2 := by
    have hto : (zmodFourTwoRepCode : Set (Fin 3 → ZMod (2 ^ 2))).toFinset = {0, v} := by
      ext x; simp [hmem_iff]
    change Nat.card (zmodFourTwoRepCode : Set (Fin 3 → ZMod (2 ^ 2))) = 2
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, hto, Finset.card_pair hv_ne.symm]
  have hrank : AddCommGroup.pRank zmodFourTwoRepCode 2 = 1 := by
    have h1 := LinearCode.pow_pRank_le_natCard (p := 2) zmodFourTwoRepCode
    rw [hcard] at h1
    have hpos : AddCommGroup.pRank zmodFourTwoRepCode 2 ≠ 0 :=
      fun h0 ↦ hne ((LinearCode.pRank_eq_zero_iff zmodFourTwoRepCode).mpr h0)
    by_contra hne1
    have hge4 : 2 ^ 2 ≤ 2 ^ AddCommGroup.pRank zmodFourTwoRepCode 2 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    norm_num at hge4; omega
  have hfree : freeRank zmodFourTwoRepCode = 0 := by
    by_contra hk1
    obtain ⟨D, hDC, -, hDcard⟩ :=
      LinearCode.exists_free_subcode_of_freeRank (by omega : 1 ≤ 2) zmodFourTwoRepCode
    rw [← freeRank_def] at hDcard
    have hle_card : Nat.card (D : Set (Fin 3 → ZMod (2 ^ 2))) ≤
        Nat.card (zmodFourTwoRepCode : Set (Fin 3 → ZMod (2 ^ 2))) :=
      Nat.card_mono (Set.toFinite _) hDC
    change Nat.card D ≤ Nat.card zmodFourTwoRepCode at hle_card
    have hge4 : 4 ≤ (2 ^ 2) ^ freeRank zmodFourTwoRepCode := Nat.le_self_pow hk1 4
    omega
  have hdist : Set.leeMinDist (zmodFourTwoRepCode : Set (Fin 3 → ZMod (2 ^ 2))) = 6 := by
    have hne' : zmodFourTwoRepCode.toAddSubgroup ≠ ⊥ :=
      fun h ↦ hne (Submodule.toAddSubgroup_injective h)
    have hv_norm : leeNorm v = 6 := by decide
    refine le_antisymm
      ((Set.leeMinDist_le_leeNorm zmodFourTwoRepCode.zero_mem hv_mem hv_ne).trans_eq hv_norm) ?_
    refine (Set.le_leeMinDist_iff_leeNorm (G := zmodFourTwoRepCode.toAddSubgroup) hne').mpr
      fun x hx hx0 ↦ ?_
    rcases (hmem_iff x).mp hx with rfl | rfl
    · exact absurd rfl hx0
    · exact hv_norm.ge
  exact ⟨hne, hcard, hrank, hfree, hdist⟩

/-- **Counterexample to Chiang–Wolf at $k_1 = 0$**: over $\mathbb{Z}_{2^2} = \mathbb{Z}_4$ in
length $n = 3$, there exists a nonzero linear code $C$ of rank $1$ and free rank $k_1 = 0$ with
$d_L(C) = 6 > 16 / 3 = \mu_4 \cdot (3 - k_1 + 1)$. -/
theorem chiang_wolf_counterexample_freeRank_zero :
    ∃ C : LinearCode (ZMod (2 ^ 2)) (Fin 3),
      C ≠ ⊥ ∧ AddCommGroup.pRank C 2 = 1 ∧ freeRank C = 0 ∧
        ZMod.avgNonzeroLeeWeight (2 ^ 2) *
            ((Fintype.card (Fin 3) : ℚ) - (freeRank C : ℚ) + 1) <
          (Set.leeMinDist (C : Set (Fin 3 → ZMod (2 ^ 2))) : ℚ) := by
  obtain ⟨hne, -, hrank, hfree, hdist⟩ := zmodFourTwoRepCode_props
  refine ⟨zmodFourTwoRepCode, hne, hrank, hfree, ?_⟩
  rw [Fintype.card_fin, hfree, hdist]
  norm_num [ZMod.avgNonzeroLeeWeight_four]

/-- **Counterexample to the prime-power MLDR average-Lee-weight bound when $K < t$**: for
$(n, K, p, t) = (3, 1, 2, 2)$,
$\Phi(3, 1, 2^2) = 6 > 16 / 3 = \mu_4 \cdot (3 - \lfloor 1 / 2 \rfloor + 1)$. -/
theorem chiang_wolf_general_mldr_counterexample_lt :
    mldrMaxLeeMinDist 3 1 2 2 = 6 ∧
      ZMod.avgNonzeroLeeWeight (2 ^ 2) * ((3 : ℚ) - ((1 / 2 : ℕ) : ℚ) + 1) <
        (mldrMaxLeeMinDist 3 1 2 2 : ℚ) := by
  obtain ⟨-, -, hrank, -, hdist⟩ := zmodFourTwoRepCode_props
  have hmldr : mldrMaxLeeMinDist 3 1 2 2 = 6 := by
    refine le_antisymm ?_ ?_
    · have hhi := shiromoto_yoshida_mldr_bound (n := 3) (K := 1) (p := 2) (t := 2)
        Nat.prime_two (by omega) le_rfl (by omega)
      rw [ZMod.maxElemLeeWeight_def] at hhi; omega
    · have hlo := leeMinDist_le_mldrMaxLeeMinDist zmodFourTwoRepCode
      rwa [Fintype.card_fin, hrank, hdist] at hlo
  refine ⟨hmldr, ?_⟩
  rw [hmldr]
  norm_num [ZMod.avgNonzeroLeeWeight_four]

/-! ### 4. Alderson–Huntemann $p^t$-Type Bound -/

private lemma avg_mul_succ_lt_max_mul_succ {q d : ℕ} (hq4 : 4 ≤ q)
    (hcase : (Even q ∧ 1 ≤ d) ∨ (Odd q ∧ 2 ≤ d)) :
    ZMod.avgNonzeroLeeWeight q * ((d : ℚ) + 1) <
      ((ZMod.maxElemLeeWeight q * d + 1 : ℕ) : ℚ) := by
  have hq2 : 2 ≤ q := by omega
  rw [ZMod.maxElemLeeWeight_def]
  rcases hcase with ⟨heven, hd1⟩ | ⟨hodd, hd2⟩
  · rw [ZMod.avgNonzeroLeeWeight_even hq2 heven]
    obtain ⟨r, rfl⟩ := heven
    have hr2_q : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 2 ≤ r by omega)
    have hd1_q : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd1
    rw [show (r + r) / 2 = r by omega]
    push_cast
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    have hcub : (0 : ℚ) ≤ (r : ℚ) * ((r : ℚ) - 1) * ((d : ℚ) - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hid : ((r : ℚ) * (d : ℚ) + 1) * (4 * ((r : ℚ) + (r : ℚ) - 1)) -
        ((r : ℚ) + (r : ℚ)) ^ 2 * ((d : ℚ) + 1) =
        4 * ((r : ℚ) * ((r : ℚ) - 1) * ((d : ℚ) - 1) + ((r : ℚ) - 1)) := by ring
    linarith
  · rw [ZMod.avgNonzeroLeeWeight_odd hq2 hodd]
    obtain ⟨r, rfl⟩ := hodd
    have hr2_q : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 2 ≤ r by omega)
    have hd2_q : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd2
    rw [show (2 * r + 1) / 2 = r by omega]
    push_cast
    nlinarith

private lemma one_and_two_ne_zero_zmod {q : ℕ} (hq3 : 3 ≤ q) :
    (1 : ZMod q) ≠ 0 ∧ (2 : ZMod q) ≠ 0 := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hv := congrArg ZMod.val h0
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; exact one_ne_zero hv
  · have hv := congrArg ZMod.val (show ((2 : ℕ) : ZMod q) = 0 from h0)
    rw [ZMod.val_natCast_of_lt (by omega : 2 < q), ZMod.val_zero] at hv; omega

private lemma not_three_le_leeMinDist_of_eq_five {q m : ℕ} (hq5 : q = 5) (hm2 : 2 ≤ m)
    {ι : Type*} [Fintype ι] {E : Set (ι → ZMod q)} (hcard_n : Fintype.card ι = m + 1)
    (hcard_E : q ^ m ≤ Nat.card E) :
    ¬ 3 ≤ Set.leeMinDist E := by
  classical
  have : NeZero q := ⟨by omega⟩
  let _ : Fintype E := Fintype.ofFinite E
  obtain ⟨h1_ne, h2_ne⟩ := one_and_two_ne_zero_zmod (by omega : 3 ≤ q)
  intro h3
  let step : Bool → ZMod q := fun b ↦ if b then 1 else -1
  let pert : E × Option (ι × Bool) → (ι → ZMod q) := fun ⟨x, o⟩ ↦
    match o with
    | none => x.1
    | some (i, b) => Function.update x.1 i (x.1 i + step b)
  have hstep_ne : ∀ b : Bool, step b ≠ 0 := fun b ↦ by
    cases b <;> simp [step, h1_ne]
  have hrad : ∀ x : E, ∀ o : Option (ι × Bool), leeDist x.1 (pert ⟨x, o⟩) ≤ 1 := by
    intro x o
    cases o with
    | none => simp [pert]
    | some ib =>
      rcases ib with ⟨i, b⟩
      rw [leeDist_def, leeNorm_def, Finset.sum_eq_single i]
      · cases b <;> simp [pert, step, ZMod.leeWeight_neg, ZMod.leeWeight_one (by omega : 2 ≤ q)]
      · intro j _ hji; simp [pert, hji]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hinj_same : ∀ x : E, Function.Injective fun o : Option (ι × Bool) ↦ pert ⟨x, o⟩ := by
    intro x o₁ o₂ heq
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some ib =>
        have hi := (congrFun heq ib.1).symm
        simp only [pert, Function.update_self, add_eq_left] at hi
        exact absurd hi (hstep_ne ib.2)
    | some ib₁ =>
      rcases ib₁ with ⟨i₁, b₁⟩
      cases o₂ with
      | none =>
        have hi := congrFun heq i₁
        simp only [pert, Function.update_self, add_eq_left] at hi
        exact absurd hi (hstep_ne b₁)
      | some ib₂ =>
        rcases ib₂ with ⟨i₂, b₂⟩
        by_cases hij : i₁ = i₂
        · subst hij
          have hi : step b₁ = step b₂ := by simpa [pert] using congrFun heq i₁
          cases b₁ <;> cases b₂
          · rfl
          · exfalso; exact h2_ne (by calc (2 : ZMod q) = 1 - (-1) := by ring
              _ = 0 := sub_eq_zero.mpr hi.symm)
          · exfalso; exact h2_ne (by calc (2 : ZMod q) = 1 - (-1) := by ring
              _ = 0 := sub_eq_zero.mpr hi)
          · rfl
        · exfalso
          have hi := congrFun heq i₁
          simp only [pert, Function.update_self, Function.update_of_ne hij, add_eq_left] at hi
          exact hstep_ne b₁ hi
  have hinj : Function.Injective pert := by
    rintro ⟨x, o₁⟩ ⟨y, o₂⟩ heq
    by_cases hxy : x = y
    · subst hxy; exact Prod.ext rfl (hinj_same x heq)
    · exfalso
      have hdist_xy : 3 ≤ leeDist x.1 y.1 :=
        h3.trans (Set.leeMinDist_le x.2 y.2 (fun h ↦ hxy (Subtype.ext h)))
      have htri : leeDist x.1 y.1 ≤ leeDist x.1 (pert ⟨x, o₁⟩) + leeDist y.1 (pert ⟨y, o₂⟩) := by
        calc leeDist x.1 y.1
            ≤ leeDist x.1 (pert ⟨x, o₁⟩) + leeDist (pert ⟨x, o₁⟩) y.1 := leeDist_triangle _ _ _
          _ = leeDist x.1 (pert ⟨x, o₁⟩) + leeDist y.1 (pert ⟨y, o₂⟩) := by
            rw [heq, leeDist_comm (pert ⟨y, o₂⟩) y.1]
      have h1 := hrad x o₁; have h2 := hrad y o₂; omega
  have hcard_le : Nat.card E * ((m + 1) * 2 + 1) ≤ q ^ (m + 1) := by
    have h := Fintype.card_le_of_injective pert hinj
    rw [Nat.card_eq_fintype_card]
    simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, ZMod.card, hcard_n] using h
  have hmul : q ^ m * ((m + 1) * 2 + 1) ≤ q ^ (m + 1) :=
    (Nat.mul_le_mul_right _ hcard_E).trans hcard_le
  rw [hq5, pow_succ] at hmul
  have hlin : (m + 1) * 2 + 1 ≤ 5 := Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) m)
  omega

private lemma iter_tail_to_fin_two {q : ℕ} (hq : 2 ≤ q) :
    ∀ {k : ℕ} {E : Set (Fin (k + 2) → ZMod q)}, q ^ (k + 1) ≤ Nat.card E →
      ∃ E' : Set (Fin 2 → ZMod q), q ≤ Nat.card E' ∧ Set.leeMinDist E ≤ Set.leeMinDist E'
  | 0, E, hcard => ⟨E, by simpa using hcard, le_rfl⟩
  | k + 1, E, hcard => by
      have : NeZero q := ⟨by omega⟩
      have hM2 : 2 ≤ q ^ (k + 1) := le_trans hq (Nat.le_self_pow (by omega) q)
      obtain ⟨E₁, hcard₁, hdist₁⟩ :=
        exists_tail_shortening hM2 (show q * q ^ (k + 1) ≤ Nat.card E by rwa [← pow_succ'])
      obtain ⟨E', hcard', hdist'⟩ := iter_tail_to_fin_two hq hcard₁
      exact ⟨E', hcard', hdist₁.trans hdist'⟩

private lemma not_half_succ_le_leeMinDist_fin_two {q : ℕ} (hodd : Odd q) (hq7 : 7 ≤ q)
    {E : Set (Fin 2 → ZMod q)} (hcard : q ≤ Nat.card E) :
    ¬ (q / 2 + 1 ≤ Set.leeMinDist E) := by
  classical
  have : NeZero q := ⟨by omega⟩
  let _ : Fintype E := Fintype.ofFinite E
  obtain ⟨h1_ne, h2_ne⟩ := one_and_two_ne_zero_zmod (by omega : 3 ≤ q)
  set r := q / 2
  have hqr : q = 2 * r + 1 := by obtain ⟨k, hk⟩ := hodd; omega
  intro hmin
  have hfst_inj : Function.Injective (fun x : E ↦ x.1 0) := by
    intro x y h0; dsimp only at h0
    by_contra hxy
    have hle : r + 1 ≤ leeDist x.1 y.1 :=
      hmin.trans (Set.leeMinDist_le x.2 y.2 (fun h ↦ hxy (Subtype.ext h)))
    rw [leeDist_def, leeNorm_def, Fin.sum_univ_two, Pi.sub_apply, Pi.sub_apply, h0, sub_self,
      ZMod.leeWeight_zero, zero_add] at hle
    have hwt : ZMod.leeWeight (x.1 1 - y.1 1) ≤ r := ZMod.leeWeight_le_maxElemLeeWeight _
    omega
  have hcardE_eq : Fintype.card E = q := le_antisymm
    (by simpa [ZMod.card] using Fintype.card_le_of_injective _ hfst_inj)
    (by rwa [← Nat.card_eq_fintype_card])
  have hfst_surj : Function.Surjective (fun x : E ↦ x.1 0) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hfst_inj, by rw [hcardE_eq, ZMod.card]⟩).2
  let w : ZMod q → Fin 2 → ZMod q := fun a ↦ (hfst_surj a).choose.1
  have hw_mem : ∀ a : ZMod q, w a ∈ E := fun a ↦ (hfst_surj a).choose.2
  have hw0 : ∀ a : ZMod q, w a 0 = a := fun a ↦ (hfst_surj a).choose_spec
  let π : ZMod q → ZMod q := fun a ↦ w a 1
  have hπ_inj : Function.Injective π := by
    intro a b hab; by_contra hne
    have hw_ne : w a ≠ w b := fun h ↦ hne (by simpa [hw0] using congrFun h 0)
    have hle : r + 1 ≤ leeDist (w a) (w b) :=
      hmin.trans (Set.leeMinDist_le (hw_mem a) (hw_mem b) hw_ne)
    rw [leeDist_def, leeNorm_def, Fin.sum_univ_two, Pi.sub_apply, Pi.sub_apply] at hle
    change r + 1 ≤ ZMod.leeWeight (w a 0 - w b 0) + ZMod.leeWeight (π a - π b) at hle
    rw [hab, sub_self, ZMod.leeWeight_zero, add_zero] at hle
    have hwt : ZMod.leeWeight (w a 0 - w b 0) ≤ r := ZMod.leeWeight_le_maxElemLeeWeight _
    omega
  have hstep : ∀ a : ZMod q, π (a + 1) - π a = (r : ZMod q) ∨
      π (a + 1) - π a = -(r : ZMod q) := by
    intro a
    have ha_ne : a + 1 ≠ a := fun h ↦ h1_ne (add_eq_left.mp h)
    have hw_ne : w (a + 1) ≠ w a := fun h ↦ ha_ne (by simpa [hw0] using congrFun h 0)
    have hle : r + 1 ≤ leeDist (w (a + 1)) (w a) :=
      hmin.trans (Set.leeMinDist_le (hw_mem (a + 1)) (hw_mem a) hw_ne)
    rw [leeDist_def, leeNorm_def, Fin.sum_univ_two, Pi.sub_apply, Pi.sub_apply, hw0, hw0,
      add_sub_cancel_left, ZMod.leeWeight_one (by omega : 2 ≤ q)] at hle
    change r + 1 ≤ 1 + ZMod.leeWeight (π (a + 1) - π a) at hle
    set z := π (a + 1) - π a
    have hwt_eq : ZMod.leeWeight z = r :=
      le_antisymm (ZMod.leeWeight_le_maxElemLeeWeight z) (by omega)
    rw [ZMod.leeWeight_def] at hwt_eq
    have hz_lt : z.val < q := z.val_lt
    rcases (show z.val = r ∨ z.val = r + 1 by omega) with hvr | hvr1
    · left; rw [← ZMod.natCast_zmod_val z, hvr]
    · right; refine eq_neg_of_add_eq_zero_left ?_
      rw [← ZMod.natCast_zmod_val z, hvr1, ← Nat.cast_add,
        show r + 1 + r = q by omega, ZMod.natCast_self]
  have h0_step := hstep 0; rw [zero_add] at h0_step
  have h1_step := hstep 1; rw [show (1 : ZMod q) + 1 = 2 by norm_num] at h1_step
  have hdiff_ne : π 2 - π 0 ≠ 0 := sub_ne_zero.mpr (hπ_inj.ne h2_ne)
  have hsum_step : π 2 - π 0 = (π 2 - π 1) + (π 1 - π 0) := by ring
  have h2r_neg1 : (r : ZMod q) + (r : ZMod q) = -1 := eq_neg_of_add_eq_zero_left <| by
    rw [show ((r : ZMod q) + (r : ZMod q)) + 1 = ((r + r + 1 : ℕ) : ZMod q) by push_cast; rfl,
      show r + r + 1 = q by omega, ZMod.natCast_self]
  have hwt_diff : ZMod.leeWeight (π 2 - π 0) = 1 := by
    rcases h0_step with h0r | h0nr <;> rcases h1_step with h1r | h1nr
    · rw [hsum_step, h1r, h0r, h2r_neg1, ZMod.leeWeight_neg,
        ZMod.leeWeight_one (by omega : 2 ≤ q)]
    · exfalso; apply hdiff_ne; rw [hsum_step, h1nr, h0r]; ring
    · exfalso; apply hdiff_ne; rw [hsum_step, h1r, h0nr]; ring
    · rw [hsum_step, h1nr, h0nr, ← neg_add, h2r_neg1, neg_neg,
        ZMod.leeWeight_one (by omega : 2 ≤ q)]
  have hw2_ne : w 2 ≠ w 0 := fun h ↦ h2_ne (by simpa [hw0] using congrFun h 0)
  have hle20 : r + 1 ≤ leeDist (w 2) (w 0) :=
    hmin.trans (Set.leeMinDist_le (hw_mem 2) (hw_mem 0) hw2_ne)
  rw [leeDist_def, leeNorm_def, Fin.sum_univ_two, Pi.sub_apply, Pi.sub_apply, hw0, hw0,
    sub_zero] at hle20
  change r + 1 ≤ ZMod.leeWeight ((2 : ℕ) : ZMod q) + ZMod.leeWeight (π 2 - π 0) at hle20
  have hwt2 : ZMod.leeWeight ((2 : ℕ) : ZMod q) = 2 := by
    rw [ZMod.leeWeight_def, ZMod.val_natCast_of_lt (by omega : 2 < q)]; omega
  rw [hwt2, hwt_diff] at hle20
  omega

private lemma leeMinDist_le_maxElemLeeWeight_mul_sub_zmod {q m : ℕ} (hq3 : 3 < q)
    {ι : Type*} [Fintype ι] {E : Set (ι → ZMod q)} (hmn : m < Fintype.card ι)
    (hcard : q ^ m ≤ Nat.card E) (hne5 : ¬ (Fintype.card ι = 2 ∧ m = 1 ∧ q = 5)) :
    Set.leeMinDist E ≤ ZMod.maxElemLeeWeight q * (Fintype.card ι - m) := by
  have hq2 : 2 ≤ q := by omega
  have : NeZero q := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [Nat.sub_zero, mul_comm]; exact Set.leeMinDist_le_card_mul_maxElemLeeWeight
  · by_cases hmain : Even q ∨ 2 ≤ Fintype.card ι - m
    · obtain ⟨E₀, hcard₀, hdist₀⟩ := reindex_equiv_code (Fintype.equivFin ι).symm E
      have havg := leeMinDist_le_avg_of_pow_le_fin hq2 hm1 (hcard₀.symm ▸ hcard)
      rw [hdist₀, ← Nat.cast_sub hmn.le] at havg
      have hcase : (Even q ∧ 1 ≤ Fintype.card ι - m) ∨ (Odd q ∧ 2 ≤ Fintype.card ι - m) := by
        rcases hmain with heven | hd2
        · exact Or.inl ⟨heven, by omega⟩
        · by_cases heven : Even q
          · exact Or.inl ⟨heven, by omega⟩
          · exact Or.inr ⟨Nat.not_even_iff_odd.mp heven, hd2⟩
      have hlt_q := havg.trans_lt (avg_mul_succ_lt_max_mul_succ (by omega : 4 ≤ q) hcase)
      have hlt_nat : Set.leeMinDist E < ZMod.maxElemLeeWeight q * (Fintype.card ι - m) + 1 := by
        exact_mod_cast hlt_q
      omega
    · push Not at hmain
      obtain ⟨hodd, hd_lt⟩ := hmain
      have hnm1 : Fintype.card ι - m = 1 := by omega
      have hn_eq : Fintype.card ι = m + 1 := by omega
      rw [hnm1, mul_one]
      rcases (show q = 5 ∨ 7 ≤ q by obtain ⟨r, hr⟩ := hodd; omega) with hq5 | hq7
      · have hm2 : 2 ≤ m := by
          by_contra hm_lt; exact hne5 ⟨by omega, by omega, hq5⟩
        have hdiv : ZMod.maxElemLeeWeight q = 2 := by rw [ZMod.maxElemLeeWeight_def, hq5]
        rw [hdiv]
        have hnot3 := not_three_le_leeMinDist_of_eq_five hq5 hm2 hn_eq hcard
        omega
      · let k := m - 1
        have hn_k : Fintype.card ι = Fintype.card (Fin (k + 2)) := by
          rw [Fintype.card_fin]; omega
        obtain ⟨E₁, hcard₁, hdist₁⟩ := reindex_equiv_code (Fintype.equivOfCardEq hn_k).symm E
        have hcard₁' : q ^ (k + 1) ≤ Nat.card E₁ := by
          rw [hcard₁, show k + 1 = m by omega]; exact hcard
        obtain ⟨E', hcard', hle'⟩ := iter_tail_to_fin_two hq2 hcard₁'
        have hnot := not_half_succ_le_leeMinDist_fin_two hodd hq7 hcard'
        rw [ZMod.maxElemLeeWeight_def]; rw [hdist₁] at hle'; omega

/-- **Alderson–Huntemann bound (2013)** (repaired for the sporadic case
$(|\iota|, \lfloor\kappa\rfloor, p^t) = (2, 1, 5)$): for prime $p$, $t \ge 1$, $p^t > 3$, and any
nonempty code $E \subseteq (\mathbb{Z}_{p^t})^\iota$ of $p^t$-type $\kappa < |\iota|$ with
$(|\iota|, \lfloor\kappa\rfloor, p^t) \ne (2, 1, 5)$,
$d_L(E) \le M_L(p^t) \cdot (|\iota| - \lfloor\kappa\rfloor)$. -/
theorem leeMinDist_le_maxElemLeeWeight_mul_sub_floor_ptType {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (hq3 : 3 < p ^ t) {ι : Type*} [Fintype ι] {E : Set (ι → ZMod (p ^ t))} (hE : E.Nonempty)
    (hlt : ptType p t E < (Fintype.card ι : ℝ))
    (hne5 : ¬ (Fintype.card ι = 2 ∧ ⌊ptType p t E⌋₊ = 1 ∧ p ^ t = 5)) :
    Set.leeMinDist E ≤
      ZMod.maxElemLeeWeight (p ^ t) * (Fintype.card ι - ⌊ptType p t E⌋₊) :=
  leeMinDist_le_maxElemLeeWeight_mul_sub_zmod hq3 (floor_ptType_lt_of_lt hp ht hE hlt)
    ((le_floor_ptType_iff hp ht hE).mp le_rfl) hne5

/-- **Alderson–Huntemann bound for linear codes**: for prime $p$, $t \ge 1$, $p^t > 3$, and any
linear code $C \le (\mathbb{Z}_{p^t})^\iota$ of $p^t$-type $\kappa < |\iota|$ with
$(|\iota|, \lfloor\kappa\rfloor, p^t) \ne (2, 1, 5)$,
$d_L(C) \le M_L(p^t) \cdot (|\iota| - \lfloor\kappa\rfloor)$. -/
theorem leeMinDist_linearCode_le_maxElemLeeWeight_mul_sub_floor_ptType {p t : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) (hq3 : 3 < p ^ t) {ι : Type*} [Fintype ι] (C : LinearCode (ZMod (p ^ t)) ι)
    (hlt : ptType p t (C : Set (ι → ZMod (p ^ t))) < (Fintype.card ι : ℝ))
    (hne5 : ¬ (Fintype.card ι = 2 ∧
      ⌊ptType p t (C : Set (ι → ZMod (p ^ t)))⌋₊ = 1 ∧ p ^ t = 5)) :
    Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) ≤
      ZMod.maxElemLeeWeight (p ^ t) *
        (Fintype.card ι - ⌊ptType p t (C : Set (ι → ZMod (p ^ t)))⌋₊) :=
  leeMinDist_le_maxElemLeeWeight_mul_sub_floor_ptType hp ht hq3 ⟨0, C.zero_mem⟩ hlt hne5

/-- **Alderson–Huntemann MLDR bound** (repaired for $(n, K, p^t) = (2, 1, 5)$): for prime $p$,
$t \ge 1$, $p^t > 3$, and $1 \le K < n$ with $(n, K, p^t) \ne (2, 1, 5)$,
$\Phi(n, K, p^t) \le M_L(p^t) \cdot (n - \lfloor K / t \rfloor)$. -/
theorem mldrMaxLeeMinDist_le_maxElemLeeWeight_mul_sub_div {n K p t : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) (hq3 : 3 < p ^ t) (hK : 1 ≤ K) (hKn : K < n)
    (hne5 : ¬ (n = 2 ∧ K = 1 ∧ p ^ t = 5)) :
    mldrMaxLeeMinDist n K p t ≤ ZMod.maxElemLeeWeight (p ^ t) * (n - K / t) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, hrank, hdist⟩ := exists_linearCode_leeMinDist_eq_mldrMaxLeeMinDist hp ht hKn.le
  obtain ⟨-, -, -, hpt_le, hdiv_le⟩ := ptType_bounds_of_pRank ht C
  rw [hrank] at hpt_le hdiv_le
  have hlt : ptType p t (C : Set (Fin n → ZMod (p ^ t))) < (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]; exact hpt_le.trans_lt (by exact_mod_cast hKn)
  have hne5' : ¬ (Fintype.card (Fin n) = 2 ∧
      ⌊ptType p t (C : Set (Fin n → ZMod (p ^ t)))⌋₊ = 1 ∧ p ^ t = 5) := by
    rintro ⟨hn2, -, hq5⟩; rw [Fintype.card_fin] at hn2; exact hne5 ⟨hn2, by omega, hq5⟩
  have hbound :=
    leeMinDist_linearCode_le_maxElemLeeWeight_mul_sub_floor_ptType hp ht hq3 C hlt hne5'
  rw [Fintype.card_fin, hdist] at hbound
  exact hbound.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hdiv_le n))

/-- **Counterexample to the Alderson–Huntemann $p^t$-type bound at
$(n, \lfloor\kappa\rfloor, p^t) = (2, 1, 5)$**: there exists a linear code
$C \le (\mathbb{Z}_{5^1})^2$ with $5^1 > 3$ and $p^t$-type $\kappa(C) = 1 < 2$ such that
$d_L(C) = 3 > 2 = M_L(5) \cdot (2 - \lfloor\kappa(C)\rfloor)$. -/
theorem alderson_huntemann_counterexample_two_one_five_one :
    ∃ C : LinearCode (ZMod (5 ^ 1)) (Fin 2),
      ptType 5 1 (C : Set (Fin 2 → ZMod (5 ^ 1))) = 1 ∧
        ptType 5 1 (C : Set (Fin 2 → ZMod (5 ^ 1))) < (Fintype.card (Fin 2) : ℝ) ∧
        ZMod.maxElemLeeWeight (5 ^ 1) *
            (Fintype.card (Fin 2) - ⌊ptType 5 1 (C : Set (Fin 2 → ZMod (5 ^ 1)))⌋₊) <
          Set.leeMinDist (C : Set (Fin 2 → ZMod (5 ^ 1))) := by
  have hp5 : Nat.Prime 5 := by decide
  let _ : Fact (Nat.Prime 5) := ⟨hp5⟩
  obtain ⟨C, hrank, hdist, -⟩ := exists_isMLDR_two_one_five_one
  obtain ⟨hlo, hhi, -, -, -⟩ := ptType_bounds_of_pRank (le_rfl : 1 ≤ 1) C
  rw [hrank] at hlo hhi
  have hcard : Nat.card (C : Set (Fin 2 → ZMod (5 ^ 1))) = (5 ^ 1) ^ 1 := by
    change Nat.card C = (5 ^ 1) ^ 1; omega
  have hpt : ptType 5 1 (C : Set (Fin 2 → ZMod (5 ^ 1))) = (1 : ℕ) :=
    HasIntegralPtType.ptType_eq hp5 le_rfl (hasIntegralPtType_iff.mpr hcard)
  rw [Nat.cast_one] at hpt
  refine ⟨C, hpt, by rw [hpt, Fintype.card_fin]; norm_num, ?_⟩
  rw [hpt, Nat.floor_one, Fintype.card_fin, hdist, ZMod.maxElemLeeWeight_def]; omega

/-- **Counterexample to the Alderson–Huntemann MLDR corollary at $(n, K, p, t) = (2, 1, 5, 1)$**:
$5^1 > 3$ and $1 < 2$, yet
$\Phi(2, 1, 5^1) = 3 > 2 = M_L(5^1) \cdot (2 - \lfloor 1 / 1 \rfloor)$. -/
theorem alderson_huntemann_mldr_counterexample_two_one_five_one :
    ZMod.maxElemLeeWeight (5 ^ 1) * (2 - 1 / 1) < mldrMaxLeeMinDist 2 1 5 1 := by
  rw [mldrMaxLeeMinDist_two_one_five_one, ZMod.maxElemLeeWeight_def]; omega

/-! ### 5. Socle Scaling, Bariffi–Weger, and Byrne–Weger Bounds -/

/-- **Socle Lee-distance scaling bound**: for prime $p$, $t \ge 1$, and any nonzero linear code
$C \le (\mathbb{Z}_{p^t})^\iota$, $d_L(C) \le p^{t - 1} \cdot d_L(C.\mathrm{socleCode})$. -/
theorem leeMinDist_le_pow_sub_one_mul_leeMinDist_socleCode {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod (p ^ t)) ι} (hC : C ≠ ⊥) :
    Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) ≤
      p ^ (t - 1) * Set.leeMinDist (C.socleCode ht : Set (ι → ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hsoc_ne : (C.socleCode ht).toAddSubgroup ≠ ⊥ := fun hbot ↦ hC <|
    (LinearCode.pRank_eq_zero_iff C).mpr <| by
      rw [LinearCode.pRank_eq_finrank_socleCode ht C,
        Submodule.toAddSubgroup_injective (a₂ := ⊥) hbot, finrank_bot]
  obtain ⟨u, hu, hu0, hwt⟩ :=
    Set.exists_leeNorm_eq_leeMinDist (G := (C.socleCode ht).toAddSubgroup) hsoc_ne
  let x := primePowWordEmbed p t ht ι u
  have hx0 : x ≠ 0 := fun h0 ↦
    hu0 (primePowWordEmbed_injective ht hp.ne_zero ι (h0.trans (map_zero _).symm))
  have hx_norm : leeNorm x = p ^ (t - 1) * leeNorm u := by
    change leeNorm (primePowWordEmbed p t ht ι u) = _
    rw [primePowWordEmbed_def]; simp_rw [ZMod.primePowMulHom_def]
    exact leeNorm_mulCastHom _ u
  have hle := Set.leeMinDist_le_leeNorm C.zero_mem
    ((LinearCode.mem_socleCode_iff (ht := ht) (C := C)).mp hu) hx0
  rwa [hx_norm, hwt] at hle

/-- **Byrne–Weger bound for linear codes (2023)**: for prime $p$, $t \ge 1$, and any nonzero linear
code $C \le (\mathbb{Z}_{p^t})^\iota$ of rank $K = r_p(C)$,
$d_L(C) \le p^{t - 1} \cdot \mu_p \cdot (|\iota| - K + 1)$. -/
theorem byrne_weger_linearCode_bound {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) {ι : Type*}
    [Fintype ι] {C : LinearCode (ZMod (p ^ t)) ι} (hC : C ≠ ⊥) :
    (Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) : ℚ) ≤
      ((p ^ (t - 1) : ℕ) : ℚ) * ZMod.avgNonzeroLeeWeight p *
        ((Fintype.card ι : ℚ) - (AddCommGroup.pRank C p : ℚ) + 1) := by
  have hp : p.Prime := Fact.out
  have hK1 : 1 ≤ AddCommGroup.pRank C p :=
    Nat.pos_of_ne_zero fun h0 ↦ hC ((LinearCode.pRank_eq_zero_iff C).mpr h0)
  have hsoc := leeMinDist_le_pow_sub_one_mul_leeMinDist_socleCode ht hC
  have hmldr1 := leeMinDist_le_mldrMaxLeeMinDist_one (C.socleCode ht)
  rw [← LinearCode.pRank_eq_finrank_socleCode ht C] at hmldr1
  have hcw := chiang_wolf_prime_mldr_bound hp hK1 (LinearCode.pRank_le_card C)
  have hstep1 : (Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) : ℚ) ≤
      ((p ^ (t - 1) : ℕ) : ℚ) *
        (mldrMaxLeeMinDist (Fintype.card ι) (AddCommGroup.pRank C p) p 1 : ℚ) := by
    exact_mod_cast hsoc.trans (Nat.mul_le_mul_left _ hmldr1)
  rw [mul_assoc]
  exact hstep1.trans (mul_le_mul_of_nonneg_left hcw (by positivity))

/-- **Byrne–Weger MLDR bound (2023)**: for prime $p$, $t \ge 1$, and $1 \le K \le n$,
$\Phi(n, K, p^t) \le p^{t - 1} \cdot \mu_p \cdot (n - K + 1)$. -/
theorem byrne_weger_bound {n K p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (hK : 1 ≤ K) (hKn : K ≤ n) :
    (mldrMaxLeeMinDist n K p t : ℚ) ≤
      ((p ^ (t - 1) : ℕ) : ℚ) * ZMod.avgNonzeroLeeWeight p * ((n : ℚ) - (K : ℚ) + 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, hrank, hdist⟩ := exists_linearCode_leeMinDist_eq_mldrMaxLeeMinDist hp ht hKn
  have hC : C ≠ ⊥ := by
    rintro rfl; rw [(LinearCode.pRank_eq_zero_iff _).mp rfl] at hrank; omega
  simpa [Fintype.card_fin, hrank, hdist] using byrne_weger_linearCode_bound ht hC

/-- **Bariffi–Weger MLDR bound (2023)**: for prime $p$, $t \ge 1$, and $1 \le K \le n$,
$\Phi(n, K, p^t) \le p^{t - 1} \cdot \lfloor p / 2 \rfloor \cdot (n - K + 1)$. -/
theorem bariffi_weger_bound {n K p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (hK : 1 ≤ K) (hKn : K ≤ n) :
    mldrMaxLeeMinDist n K p t ≤ p ^ (t - 1) * (p / 2) * (n - K + 1) := by
  have hbw := byrne_weger_bound hp ht hK hKn
  have hμ : ZMod.avgNonzeroLeeWeight p ≤ ((p / 2 : ℕ) : ℚ) := by
    rw [← ZMod.maxElemLeeWeight_def]; exact ZMod.avgNonzeroLeeWeight_le_maxElemLeeWeight p
  rw [show (n : ℚ) - (K : ℚ) + 1 = ((n - K + 1 : ℕ) : ℚ) by
    rw [Nat.cast_add, Nat.cast_sub hKn, Nat.cast_one]] at hbw
  have hrhs : ((p ^ (t - 1) : ℕ) : ℚ) * ZMod.avgNonzeroLeeWeight p * ((n - K + 1 : ℕ) : ℚ) ≤
      ((p ^ (t - 1) * (p / 2) * (n - K + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hμ (by positivity)) (by positivity)
  exact_mod_cast hbw.trans hrhs

/-- **Coincidence of established MLDR Lee bounds over prime alphabets**: at $t = 1$ (codes over
$\mathbb{Z}_p$), the Alderson–Huntemann prime-power average-Lee-weight bound expression
$\mu_{p^1} \cdot (n - \lfloor K / 1 \rfloor + 1)$ and the Byrne–Weger socle-scaling bound
expression $p^{1 - 1} \cdot \mu_p \cdot (n - K + 1)$ both coincide identically with the
Chiang–Wolf prime-alphabet bound expression $\mu_p \cdot (n - K + 1)$. -/
theorem prime_established_mldr_bounds_coincide (n K p : ℕ) :
    ZMod.avgNonzeroLeeWeight (p ^ 1) * ((n : ℚ) - ((K / 1 : ℕ) : ℚ) + 1) =
      ZMod.avgNonzeroLeeWeight p * ((n : ℚ) - (K : ℚ) + 1) ∧
    ((p ^ (1 - 1) : ℕ) : ℚ) * ZMod.avgNonzeroLeeWeight p * ((n : ℚ) - (K : ℚ) + 1) =
      ZMod.avgNonzeroLeeWeight p * ((n : ℚ) - (K : ℚ) + 1) := by
  simp

end Papers.arxiv_2408_11107
