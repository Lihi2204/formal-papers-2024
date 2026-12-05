module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Sivakumaran, K. Sankar, S. Prabhu,
   "Distance Antimagic Labeling of Zero-Divisor Graphs", arXiv:2407.08211,
   https://arxiv.org/abs/2407.08211v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08211.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Distance Antimagic Labeling of `Γ(ℤ₉) □ Γ(ℤ_{3m})`

This module formalizes in Lean 4 under standard Lean axioms the existence of a distance antimagic
labeling (`AdmitsDAML`) on the Cartesian product `Γ(ℤ₉) □ Γ(ℤ_{3m})` for every odd natural
number `m` with `m % 3 ≠ 0`, for V. Sivakumaran, K. Sankar, and S. Prabhu, *"Distance Antimagic
Labeling of Zero-Divisor Graphs"* (`arXiv:2407.08211`).

## Main declarations

* `Papers.arxiv_2407_08211.admitsDAML_zeroDivisorGraph_zmod_nine_boxProd_three_mul`
* `Papers.arxiv_2407_08211.card_zeroDivisorGraph_zmod_nine_boxProd_three_mul_errata`

## Source correspondence

* Section 2, Theorem 2.12 (`dalzdg3.tex`, lines 458–489):
  `admitsDAML_zeroDivisorGraph_zmod_nine_boxProd_three_mul`.

## Formalization Notes

* **Proof assumption `|V(G)| = 2m + 2` in Theorem 2.12 (`dalzdg3.tex`, lines 465–485)**:
  The proof in `dalzdg3.tex` asserts `|V(Γ(ℤ₉) □ Γ(ℤ_{3m}))| = 2m + 2`, which holds only when
  `m ≥ 5` is an odd prime (`|Z(ℤ_{3p})^*| = (p - 1) + 2 = p + 1`). It fails for `m = 1`
  (`|V| = 0 ≠ 4`, as `ZMod 3` is a field) and for composite odd `m` with `m % 3 ≠ 0` (for
  example `m = 25`, where `|V| = 68 ≠ 52`). The theorem statement itself still holds for all
  odd `m` with `m % 3 ≠ 0` and is proved here using the antipodal proper-divisor stratum labeling
  on `K₂ □ Γ(ℤ_{3m})` (and triviality for `m = 1`), with `m = 1` and `m = 25` vertex-count
  witnesses recorded in `card_zeroDivisorGraph_zmod_nine_boxProd_three_mul_errata`.
-/

public section

namespace Papers.arxiv_2407_08211

/-! ### 1. Negation Involution and Order Equivalence on `Ring.nonZeroZeroDivisors (ZMod N)` -/

private lemma val_pos_of_mem_zdiv {N : ℕ}
    (x : Ring.nonZeroZeroDivisors (ZMod N)) : 0 < x.1.val :=
  Nat.pos_of_ne_zero fun h ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h)

private def negZV {N : ℕ} (x : Ring.nonZeroZeroDivisors (ZMod N)) :
    Ring.nonZeroZeroDivisors (ZMod N) :=
  ⟨-x.1, by
    obtain ⟨hx0, y, hy0, hxy⟩ := Ring.mem_nonZeroZeroDivisors_iff.mp x.2
    exact Ring.mem_nonZeroZeroDivisors_iff.mpr
      ⟨neg_ne_zero.mpr hx0, y, hy0, by rw [neg_mul, hxy, neg_zero]⟩⟩

private lemma negZV_involutive {N : ℕ} (x : Ring.nonZeroZeroDivisors (ZMod N)) :
    negZV (negZV x) = x :=
  Subtype.ext (neg_neg x.1)

private lemma negZV_val {N : ℕ} [NeZero N] (x : Ring.nonZeroZeroDivisors (ZMod N)) :
    (negZV x).1.val = N - x.1.val := by
  have : NeZero x.1 := ⟨x.2.1⟩
  exact ZMod.val_neg_of_ne_zero x.1

private def zdivVals (N : ℕ)
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))] : Finset ℕ :=
  Finset.univ.image (fun x : Ring.nonZeroZeroDivisors (ZMod N) ↦ x.1.val)

private lemma zdivVals_card (N : ℕ) [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))] :
    (zdivVals N).card = Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) := by
  have hinj : Function.Injective (fun x : Ring.nonZeroZeroDivisors (ZMod N) ↦ x.1.val) :=
    fun x y h ↦ Subtype.ext (ZMod.val_injective N h)
  rw [zdivVals, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Nat.card_eq_fintype_card]

private noncomputable def zdivOrderEquiv (N : ℕ) [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))] :
    Ring.nonZeroZeroDivisors (ZMod N) ≃
      Fin (Nat.card (Ring.nonZeroZeroDivisors (ZMod N))) where
  toFun x :=
    ((zdivVals N).orderIsoOfFin (zdivVals_card N)).symm
      ⟨x.1.val, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  invFun i :=
    ⟨(((zdivVals N).orderIsoOfFin (zdivVals_card N) i).1 : ZMod N), by
      have hmem := ((zdivVals N).orderIsoOfFin (zdivVals_card N) i).2
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
      rw [← hx, ZMod.natCast_zmod_val]
      exact x.2⟩
  left_inv x := by
    ext1
    dsimp only
    rw [((zdivVals N).orderIsoOfFin (zdivVals_card N)).apply_symm_apply,
      ZMod.natCast_zmod_val]
  right_inv i := by
    apply ((zdivVals N).orderIsoOfFin (zdivVals_card N)).injective
    rw [((zdivVals N).orderIsoOfFin (zdivVals_card N)).apply_symm_apply]
    ext1
    have hmem := ((zdivVals N).orderIsoOfFin (zdivVals_card N) i).2
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
    have hlt : ((zdivVals N).orderIsoOfFin (zdivVals_card N) i).1 < N :=
      hx ▸ ZMod.val_lt x.1
    exact ZMod.val_natCast_of_lt hlt

private lemma zdivOrderEquiv_lt_iff {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    {x y : Ring.nonZeroZeroDivisors (ZMod N)} :
    zdivOrderEquiv N x < zdivOrderEquiv N y ↔ x.1.val < y.1.val := by
  have hx : x.1.val ∈ zdivVals N := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hy : y.1.val ∈ zdivVals N := Finset.mem_image_of_mem _ (Finset.mem_univ y)
  change ((zdivVals N).orderIsoOfFin (zdivVals_card N)).symm ⟨x.1.val, hx⟩ <
      ((zdivVals N).orderIsoOfFin (zdivVals_card N)).symm ⟨y.1.val, hy⟩ ↔
    x.1.val < y.1.val
  rw [OrderIso.lt_iff_lt]
  rfl

private lemma zdivOrderEquiv_le_iff {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    {x y : Ring.nonZeroZeroDivisors (ZMod N)} :
    zdivOrderEquiv N x ≤ zdivOrderEquiv N y ↔ x.1.val ≤ y.1.val := by
  rw [← not_lt, ← not_lt, zdivOrderEquiv_lt_iff]

private lemma zdivOrderEquiv_negZV {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    (x : Ring.nonZeroZeroDivisors (ZMod N)) :
    (zdivOrderEquiv N (negZV x)).val + (zdivOrderEquiv N x).val =
      Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 1 := by
  let e := zdivOrderEquiv N
  let n := Nat.card (Ring.nonZeroZeroDivisors (ZMod N))
  let f : Fin n → Fin n := fun i ↦ e (negZV (e.symm i))
  have hf_inv : ∀ i, f (f i) = i := fun i ↦ by
    dsimp only [f]
    rw [e.symm_apply_apply, negZV_involutive, e.apply_symm_apply]
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    simpa only [hf_inv] using congrArg f hab
  have hf_lt : ∀ a b, a < b ↔ f b < f a := fun a b ↦ by
    dsimp only [f]
    rw [zdivOrderEquiv_lt_iff, negZV_val, negZV_val]
    have ha_pos := val_pos_of_mem_zdiv (e.symm a)
    have hb_pos := val_pos_of_mem_zdiv (e.symm b)
    have ha_lt := ZMod.val_lt (e.symm a).1
    have hb_lt := ZMod.val_lt (e.symm b).1
    have hab : a < b ↔ (e.symm a).1.val < (e.symm b).1.val := by
      rw [← zdivOrderEquiv_lt_iff (N := N), e.apply_symm_apply, e.apply_symm_apply]
    omega
  let i := e x
  have him : Finset.Iio (f i) = (Finset.Ioi i).image f := by
    ext m
    simp only [Finset.mem_Iio, Finset.mem_image, Finset.mem_Ioi]
    refine ⟨fun hm ↦ ⟨f m, ?_, hf_inv m⟩, fun ⟨k, hk, hkm⟩ ↦ ?_⟩
    · rw [← hf_inv m, ← hf_lt] at hm
      exact hm
    · rw [← hkm, ← hf_lt]
      exact hk
  have hcard : (f i).val = n - 1 - i.val := by
    have h := congrArg Finset.card him
    rw [Fin.card_Iio, Finset.card_image_of_injective _ hf_inj, Fin.card_Ioi] at h
    exact h
  have hfi : f i = e (negZV x) := by
    dsimp only [f, i]
    rw [e.symm_apply_apply]
  have hi_lt : i.val < n := i.isLt
  rw [← hfi]
  change (f i).val + i.val = n - 1
  omega

/-! ### 2. Divisor-Stratum Neighborhoods and Closed-Form Weights on `K₂ □ Γ(ℤ_N)` -/

private lemma zeroDivisorGraph_adj_iff_quot_dvd {N : ℕ} [NeZero N]
    {x y : Ring.nonZeroZeroDivisors (ZMod N)} :
    (SimpleGraph.zeroDivisorGraph (ZMod N)).Adj x y ↔
      y ≠ x ∧ (N / Nat.gcd x.1.val N) ∣ y.1.val := by
  obtain ⟨hd_dvd, hd_gt, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
  set d := Nat.gcd x.1.val N
  have hd_pos : 0 < d := by omega
  have hdx : d ∣ x.1.val := Nat.gcd_dvd_left x.1.val N
  have hcop : (x.1.val / d).Coprime (N / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  refine ⟨fun hadj ↦ ⟨hadj.ne.symm, ?_⟩, fun ⟨hyx, hqd⟩ ↦ ?_⟩
  · have hdvd := (ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hadj.ne).mp hadj
    have h1 : d * (N / d) ∣ d * ((x.1.val / d) * y.1.val) := by
      calc d * (N / d) = N := Nat.mul_div_cancel' hd_dvd
        _ ∣ x.1.val * y.1.val := hdvd
        _ = d * ((x.1.val / d) * y.1.val) := by
          nth_rw 1 [← Nat.mul_div_cancel' hdx]; ring
    exact hcop.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hd_pos).mp h1)
  · rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hyx.symm]
    calc N = d * (N / d) := (Nat.mul_div_cancel' hd_dvd).symm
      _ ∣ x.1.val * y.1.val := mul_dvd_mul hdx hqd

private def multFinset (N q : ℕ)
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))] :
    Finset (Ring.nonZeroZeroDivisors (ZMod N)) :=
  Finset.univ.filter (fun y : Ring.nonZeroZeroDivisors (ZMod N) ↦ q ∣ y.1.val)

private lemma mem_multFinset_iff {N q : ℕ}
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    {y : Ring.nonZeroZeroDivisors (ZMod N)} :
    y ∈ multFinset N q ↔ q ∣ y.1.val := by
  simp [multFinset]

private lemma card_multFinset {N d : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    (hd_dvd : d ∣ N) (hd1 : 1 < d) (hdN : d < N) :
    (multFinset N (N / d)).card = d - 1 := by
  let q := N / d
  have hqd : q * d = N := Nat.div_mul_cancel hd_dvd
  have hq1 : 1 < q := by
    by_contra h
    have hq_le : q ≤ 1 := by omega
    have : N ≤ d := by nlinarith
    omega
  let toF : Fin (d - 1) → Ring.nonZeroZeroDivisors (ZMod N) := fun t ↦
    ⟨((q * (t.val + 1) : ℕ) : ZMod N), by
      have ht_lt := t.isLt
      have ht : t.val + 1 < d := by omega
      have hlt : q * (t.val + 1) < N := hqd ▸ Nat.mul_lt_mul_of_pos_left ht (by omega)
      rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt hlt, ← hqd,
        Nat.gcd_mul_left]
      have hgcd_le : Nat.gcd (t.val + 1) d ≤ t.val + 1 :=
        Nat.le_of_dvd (Nat.succ_pos _) (Nat.gcd_dvd_left _ _)
      have hgcd_pos : 0 < Nat.gcd (t.val + 1) d := Nat.gcd_pos_of_pos_left d (Nat.succ_pos _)
      exact ⟨lt_of_lt_of_le hq1 (Nat.le_mul_of_pos_right _ hgcd_pos),
        Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hgcd_le ht) (by omega)⟩⟩
  have htoF_mem : ∀ t, toF t ∈ multFinset N q := fun t ↦ by
    have ht_lt := t.isLt
    have ht : t.val + 1 < d := by omega
    have hlt : q * (t.val + 1) < N := hqd ▸ Nat.mul_lt_mul_of_pos_left ht (by omega)
    rw [mem_multFinset_iff]
    change q ∣ ((q * (t.val + 1) : ℕ) : ZMod N).val
    rw [ZMod.val_natCast_of_lt hlt]
    exact dvd_mul_right q _
  have htoF_inj : Function.Injective toF := fun a b hab ↦ by
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    have ha : a.val + 1 < d := by omega
    have hb : b.val + 1 < d := by omega
    have hlt_a : q * (a.val + 1) < N := hqd ▸ Nat.mul_lt_mul_of_pos_left ha (by omega)
    have hlt_b : q * (b.val + 1) < N := hqd ▸ Nat.mul_lt_mul_of_pos_left hb (by omega)
    have hv := congrArg (fun z : Ring.nonZeroZeroDivisors (ZMod N) ↦ z.1.val) hab
    change ((q * (a.val + 1) : ℕ) : ZMod N).val = ((q * (b.val + 1) : ℕ) : ZMod N).val at hv
    rw [ZMod.val_natCast_of_lt hlt_a, ZMod.val_natCast_of_lt hlt_b] at hv
    have hq_ne : q ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hq1)
    have heq : a.val + 1 = b.val + 1 := (Nat.mul_right_inj hq_ne).mp hv
    exact Fin.ext (by omega)
  have hsurj : ∀ y ∈ multFinset N q, ∃ t, toF t = y := fun y hy ↦ by
    rw [mem_multFinset_iff] at hy
    have hy_pos := val_pos_of_mem_zdiv y
    have hy_lt : y.1.val < q * d := hqd.symm ▸ ZMod.val_lt y.1
    obtain ⟨k, hk⟩ := hy
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega
    have hk_lt : k < d := lt_of_mul_lt_mul_left (hk ▸ hy_lt) (Nat.zero_le q)
    refine ⟨⟨k - 1, by omega⟩, Subtype.ext ?_⟩
    change ((q * (k - 1 + 1) : ℕ) : ZMod N) = y.1
    rw [Nat.sub_add_cancel hk_pos, ← hk, ZMod.natCast_zmod_val]
  have heq_img : multFinset N q = Finset.univ.image toF := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨hsurj y, fun ⟨t, ht⟩ ↦ ht ▸ htoF_mem t⟩
  rw [heq_img, Finset.card_image_of_injective _ htoF_inj, Finset.card_fin]

private lemma negZV_mem_multFinset_iff {N q : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))] (hqN : q ∣ N)
    (y : Ring.nonZeroZeroDivisors (ZMod N)) :
    negZV y ∈ multFinset N q ↔ y ∈ multFinset N q := by
  rw [mem_multFinset_iff, mem_multFinset_iff, negZV_val]
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.dvd_sub hqN h⟩
  have hsub : q ∣ N - (N - y.1.val) := Nat.dvd_sub hqN h
  have hy_le : y.1.val ≤ N := le_of_lt (ZMod.val_lt y.1)
  rwa [Nat.sub_sub_self hy_le] at hsub

private lemma two_mul_sum_multFinset {N d : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    (hd_dvd : d ∣ N) (hd1 : 1 < d) (hdN : d < N) :
    2 * ∑ y ∈ multFinset N (N / d), (zdivOrderEquiv N y).val =
      (d - 1) * (Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 1) := by
  set q := N / d
  set s := ∑ y ∈ multFinset N q, (zdivOrderEquiv N y).val
  have hqN : q ∣ N := Nat.div_dvd_of_dvd hd_dvd
  have hsum_neg : ∑ y ∈ multFinset N q, (zdivOrderEquiv N (negZV y)).val = s := by
    refine Finset.sum_bij (fun y _ ↦ negZV y) ?_ ?_ ?_ ?_
    · intro y hy; exact (negZV_mem_multFinset_iff hqN y).mpr hy
    · intro a _ b _ hab; simpa only [negZV_involutive] using congrArg negZV hab
    · intro b hb; exact ⟨negZV b, (negZV_mem_multFinset_iff hqN b).mpr hb, negZV_involutive b⟩
    · intro _ _; rfl
  calc 2 * s = ∑ y ∈ multFinset N q, (zdivOrderEquiv N (negZV y)).val +
        ∑ y ∈ multFinset N q, (zdivOrderEquiv N y).val := by rw [hsum_neg, two_mul]
    _ = ∑ y ∈ multFinset N q,
        ((zdivOrderEquiv N (negZV y)).val + (zdivOrderEquiv N y).val) :=
      Finset.sum_add_distrib.symm
    _ = ∑ _ ∈ multFinset N q, (Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 1) :=
      Finset.sum_congr rfl fun y _ ↦ zdivOrderEquiv_negZV y
    _ = (d - 1) * (Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 1) := by
      rw [Finset.sum_const, smul_eq_mul, card_multFinset hd_dvd hd1 hdN]

private lemma mem_multFinset_self_iff {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    (x : Ring.nonZeroZeroDivisors (ZMod N)) :
    x ∈ multFinset N (N / Nat.gcd x.1.val N) ↔ N ∣ (Nat.gcd x.1.val N) ^ 2 := by
  set d := Nat.gcd x.1.val N
  set q := N / d
  obtain ⟨hd_dvd, hd1, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
  have hd_pos : 0 < d := by omega
  have hdx : d ∣ x.1.val := Nat.gcd_dvd_left x.1.val N
  have hcop : (x.1.val / d).Coprime q := Nat.coprime_div_gcd_div_gcd hd_pos
  rw [mem_multFinset_iff]
  have hx_eq : x.1.val = d * (x.1.val / d) := (Nat.mul_div_cancel' hdx).symm
  have hqd_iff : q ∣ x.1.val ↔ q ∣ d := by
    nth_rw 1 [hx_eq]
    exact ⟨fun h ↦ hcop.symm.dvd_of_dvd_mul_right h, fun h ↦ dvd_mul_of_dvd_left h _⟩
  rw [hqd_iff, sq]
  calc q ∣ d ↔ d * q ∣ d * d := (Nat.mul_dvd_mul_iff_left hd_pos).symm
    _ ↔ N ∣ d * d := by rw [Nat.mul_div_cancel' hd_dvd]

private lemma fin_two_eq (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma neighborFinset_eq_erase_multFinset {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    (x : Ring.nonZeroZeroDivisors (ZMod N)) :
    (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x =
      (multFinset N (N / Nat.gcd x.1.val N)).erase x := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, mem_multFinset_iff,
    zeroDivisorGraph_adj_iff_quot_dvd]

private noncomputable def prodLabelEquiv (N : ℕ) [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))] :
    Fin 2 × Ring.nonZeroZeroDivisors (ZMod N) ≃
      Fin (2 * Nat.card (Ring.nonZeroZeroDivisors (ZMod N))) where
  toFun p :=
    if p.1.val = 0 then
      ⟨2 * (zdivOrderEquiv N p.2).val, by have := (zdivOrderEquiv N p.2).isLt; omega⟩
    else
      ⟨2 * Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 1 - 2 * (zdivOrderEquiv N p.2).val,
        by have := (zdivOrderEquiv N p.2).isLt; omega⟩
  invFun k :=
    if k.val % 2 = 0 then (0, (zdivOrderEquiv N).symm ⟨k.val / 2, by omega⟩)
    else (1, (zdivOrderEquiv N).symm
      ⟨(2 * Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 1 - k.val) / 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨a, x⟩
    rcases fin_two_eq a with rfl | rfl
    · simp only [Fin.val_zero, ↓reduceIte, Nat.mul_mod_right, Prod.mk.injEq, true_and]
      have hdiv : 2 * (zdivOrderEquiv N x).val / 2 = (zdivOrderEquiv N x).val :=
        Nat.mul_div_right _ (by decide)
      simp only [hdiv, Fin.eta, Equiv.symm_apply_apply]
    · have hlt := (zdivOrderEquiv N x).isLt
      have hmod :
          (2 * Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 1 -
            2 * (zdivOrderEquiv N x).val) % 2 ≠ 0 := by omega
      have hdiv :
          (2 * Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 1 -
            (2 * Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 1 -
              2 * (zdivOrderEquiv N x).val)) / 2 = (zdivOrderEquiv N x).val := by omega
      simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hmod, hdiv, Fin.eta,
        Equiv.symm_apply_apply]
  right_inv k := by
    have hk_lt := k.isLt
    by_cases hk : k.val % 2 = 0
    · simp only [hk, ↓reduceIte, Fin.val_zero]
      apply Fin.ext
      dsimp only
      rw [Equiv.apply_symm_apply]
      dsimp only
      omega
    · simp only [hk, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
      apply Fin.ext
      dsimp only
      rw [Equiv.apply_symm_apply]
      dsimp only
      omega

private lemma prodLabelEquiv_zero {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    (x : Ring.nonZeroZeroDivisors (ZMod N)) :
    (prodLabelEquiv N (0, x)).val + 1 = 2 * (zdivOrderEquiv N x).val + 1 := rfl

private lemma prodLabelEquiv_one {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    (x : Ring.nonZeroZeroDivisors (ZMod N)) :
    (prodLabelEquiv N (1, x)).val + 1 =
      2 * Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 2 * (zdivOrderEquiv N x).val := by
  have hlt := (zdivOrderEquiv N x).isLt
  have hv : (prodLabelEquiv N (1, x)).val =
      2 * Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 1 - 2 * (zdivOrderEquiv N x).val := rfl
  omega

private lemma neighborFinset_completeGraph_fin2_zero :
    (SimpleGraph.completeGraph (Fin 2)).neighborFinset 0 = {1} := by
  ext a
  fin_cases a <;> simp

private lemma neighborFinset_completeGraph_fin2_one :
    (SimpleGraph.completeGraph (Fin 2)).neighborFinset 1 = {0} := by
  ext a
  fin_cases a <;> simp

private lemma distanceWeight_boxProd_zero {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    (x : Ring.nonZeroZeroDivisors (ZMod N)) :
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod N))
      (fun p ↦ (prodLabelEquiv N p).val + 1) (0, x) =
      (2 * Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 2 * (zdivOrderEquiv N x).val) +
        (2 * (∑ y ∈ (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
            (zdivOrderEquiv N y).val) +
          ((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card) := by
  classical
  rw [distanceWeight_eq_sum_neighborFinset, SimpleGraph.neighborFinset_boxProd,
    Finset.sum_disjUnion, Finset.sum_product, Finset.sum_product,
    neighborFinset_completeGraph_fin2_zero, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton, prodLabelEquiv_one]
  have hnf_congr :
      (@SimpleGraph.neighborFinset _ (SimpleGraph.zeroDivisorGraph (ZMod N)) x _) =
        (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x := by
    ext y; simp [SimpleGraph.mem_neighborFinset]
  rw [hnf_congr]
  simp only [prodLabelEquiv_zero, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one, Finset.mul_sum]

private lemma distanceWeight_boxProd_one_add {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    (x : Ring.nonZeroZeroDivisors (ZMod N)) :
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod N))
      (fun p ↦ (prodLabelEquiv N p).val + 1) (1, x) +
      2 * (∑ y ∈ (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
        (zdivOrderEquiv N y).val) =
      2 * (zdivOrderEquiv N x).val + 1 +
        2 * Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) *
          ((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card := by
  classical
  rw [distanceWeight_eq_sum_neighborFinset, SimpleGraph.neighborFinset_boxProd,
    Finset.sum_disjUnion, Finset.sum_product, Finset.sum_product,
    neighborFinset_completeGraph_fin2_one, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton, prodLabelEquiv_zero]
  have hnf_congr :
      (@SimpleGraph.neighborFinset _ (SimpleGraph.zeroDivisorGraph (ZMod N)) x _) =
        (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x := by
    ext y; simp [SimpleGraph.mem_neighborFinset]
  rw [hnf_congr]
  have hsum_cancel :
      (∑ y ∈ (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
        ((prodLabelEquiv N (1, y)).val + 1)) +
      2 * ∑ y ∈ (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
        (zdivOrderEquiv N y).val =
      2 * Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) *
        ((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hpt : ∀ y : Ring.nonZeroZeroDivisors (ZMod N),
        ((prodLabelEquiv N (1, y)).val + 1) + 2 * (zdivOrderEquiv N y).val =
          2 * Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) := fun y ↦ by
      rw [prodLabelEquiv_one]
      have hlt := (zdivOrderEquiv N y).isLt
      omega
    rw [Finset.sum_congr rfl fun y _ ↦ hpt y, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [add_assoc, hsum_cancel]

private lemma degree_indep_stratum {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    {x : Ring.nonZeroZeroDivisors (ZMod N)}
    (hind : ¬ N ∣ (Nat.gcd x.1.val N) ^ 2) :
    ((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card =
      Nat.gcd x.1.val N - 1 ∧
    2 * ∑ y ∈ (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
      (zdivOrderEquiv N y).val =
        (Nat.gcd x.1.val N - 1) * (Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 1) := by
  obtain ⟨hd_dvd, hd1, hdN⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
  have hnotmem : x ∉ multFinset N (N / Nat.gcd x.1.val N) :=
    mt (mem_multFinset_self_iff x).mp hind
  have hnf : (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x =
      multFinset N (N / Nat.gcd x.1.val N) := by
    rw [neighborFinset_eq_erase_multFinset, Finset.erase_eq_of_notMem hnotmem]
  rw [hnf]
  exact ⟨card_multFinset hd_dvd hd1 hdN, two_mul_sum_multFinset hd_dvd hd1 hdN⟩

private lemma degree_clique_stratum {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    {x : Ring.nonZeroZeroDivisors (ZMod N)}
    (hclq : N ∣ (Nat.gcd x.1.val N) ^ 2) :
    ((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card =
      Nat.gcd x.1.val N - 2 ∧
    2 * (∑ y ∈ (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
      (zdivOrderEquiv N y).val + (zdivOrderEquiv N x).val) =
        (Nat.gcd x.1.val N - 1) * (Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) - 1) := by
  obtain ⟨hd_dvd, hd1, hdN⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
  have hmem : x ∈ multFinset N (N / Nat.gcd x.1.val N) :=
    (mem_multFinset_self_iff x).mpr hclq
  rw [neighborFinset_eq_erase_multFinset]
  refine ⟨?_, ?_⟩
  · rw [Finset.card_erase_of_mem hmem, card_multFinset hd_dvd hd1 hdN]
    omega
  · rw [Finset.sum_erase_add _ _ hmem]
    exact two_mul_sum_multFinset hd_dvd hd1 hdN

private lemma weight_indep_zero {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    {x : Ring.nonZeroZeroDivisors (ZMod N)}
    (hind : ¬ N ∣ (Nat.gcd x.1.val N) ^ 2) :
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod N))
      (fun p ↦ (prodLabelEquiv N p).val + 1) (0, x) + 2 * (zdivOrderEquiv N x).val =
      (((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card + 2) *
        Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) := by
  have hn_pos : 0 < Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) :=
    Nat.card_eq_fintype_card (α := Ring.nonZeroZeroDivisors (ZMod N)) ▸
      Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨hD, hS⟩ := degree_indep_stratum hind
  have hw := distanceWeight_boxProd_zero x
  have hi_lt := (zdivOrderEquiv N x).isLt
  set D := ((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card
  set n := Nat.card (Ring.nonZeroZeroDivisors (ZMod N))
  rw [← hD] at hS
  have hn_id : D * (n - 1) + D = D * n := by
    have : n = (n - 1) + 1 := by omega
    nth_rw 2 [this]
    ring
  rw [hw]
  have h1 : 2 * n - 2 * (zdivOrderEquiv N x).val + 2 * (zdivOrderEquiv N x).val = 2 * n := by
    omega
  calc (2 * n - 2 * (zdivOrderEquiv N x).val) +
        (2 * ∑ y ∈ (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
          (zdivOrderEquiv N y).val + D) + 2 * (zdivOrderEquiv N x).val
      = (2 * n - 2 * (zdivOrderEquiv N x).val + 2 * (zdivOrderEquiv N x).val) +
          (2 * ∑ y ∈ (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
            (zdivOrderEquiv N y).val + D) := by ring
    _ = 2 * n + (D * (n - 1) + D) := by rw [h1, hS]
    _ = 2 * n + D * n := by rw [hn_id]
    _ = (D + 2) * n := by ring

private lemma weight_indep_one {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    {x : Ring.nonZeroZeroDivisors (ZMod N)}
    (hind : ¬ N ∣ (Nat.gcd x.1.val N) ^ 2) :
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod N))
      (fun p ↦ (prodLabelEquiv N p).val + 1) (1, x) =
      ((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card *
        (Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) + 1) +
        2 * (zdivOrderEquiv N x).val + 1 := by
  have hn_pos : 0 < Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) :=
    Nat.card_eq_fintype_card (α := Ring.nonZeroZeroDivisors (ZMod N)) ▸
      Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨hD, hS⟩ := degree_indep_stratum hind
  have hw := distanceWeight_boxProd_one_add x
  set D := ((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card
  set n := Nat.card (Ring.nonZeroZeroDivisors (ZMod N))
  rw [← hD] at hS
  have hn_id : D * (n + 1) + D * (n - 1) = 2 * n * D := by
    have : n = (n - 1) + 1 := by omega
    nth_rw 1 3 [this]
    ring
  rw [hS] at hw
  exact Nat.add_right_cancel (m := D * (n - 1)) (by rw [hw, ← hn_id]; ring)

private lemma weight_clique_zero {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    {x : Ring.nonZeroZeroDivisors (ZMod N)}
    (hclq : N ∣ (Nat.gcd x.1.val N) ^ 2) :
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod N))
      (fun p ↦ (prodLabelEquiv N p).val + 1) (0, x) + 4 * (zdivOrderEquiv N x).val + 1 =
      (((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card + 3) *
        Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) := by
  have hn_pos : 0 < Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) :=
    Nat.card_eq_fintype_card (α := Ring.nonZeroZeroDivisors (ZMod N)) ▸
      Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨hD, hS⟩ := degree_clique_stratum hclq
  have hw := distanceWeight_boxProd_zero x
  have hi_lt := (zdivOrderEquiv N x).isLt
  obtain ⟨_, hd1, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
  set D := ((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card
  set n := Nat.card (Ring.nonZeroZeroDivisors (ZMod N))
  have hd_sub : Nat.gcd x.1.val N - 1 = D + 1 := by omega
  rw [hd_sub] at hS
  have hn_id : (D + 1) * (n - 1) + (D + 1) = (D + 1) * n := by
    have : n = (n - 1) + 1 := by omega
    nth_rw 2 [this]
    ring
  rw [hw]
  have h1 : 2 * n - 2 * (zdivOrderEquiv N x).val + 2 * (zdivOrderEquiv N x).val = 2 * n := by
    omega
  calc (2 * n - 2 * (zdivOrderEquiv N x).val) +
        (2 * ∑ y ∈ (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
          (zdivOrderEquiv N y).val + D) + 4 * (zdivOrderEquiv N x).val + 1
      = (2 * n - 2 * (zdivOrderEquiv N x).val + 2 * (zdivOrderEquiv N x).val) +
          (2 * (∑ y ∈ (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
            (zdivOrderEquiv N y).val + (zdivOrderEquiv N x).val) + (D + 1)) := by ring
    _ = 2 * n + ((D + 1) * (n - 1) + (D + 1)) := by rw [h1, hS]
    _ = 2 * n + (D + 1) * n := by rw [hn_id]
    _ = (D + 3) * n := by ring

private lemma weight_clique_one_add {N : ℕ} [NeZero N]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod N))]
    {x : Ring.nonZeroZeroDivisors (ZMod N)}
    (hclq : N ∣ (Nat.gcd x.1.val N) ^ 2) :
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod N))
      (fun p ↦ (prodLabelEquiv N p).val + 1) (1, x) +
      Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) =
      ((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card *
        Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) +
        ((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card +
        2 + 4 * (zdivOrderEquiv N x).val := by
  have hn_pos : 0 < Nat.card (Ring.nonZeroZeroDivisors (ZMod N)) :=
    Nat.card_eq_fintype_card (α := Ring.nonZeroZeroDivisors (ZMod N)) ▸
      Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨hD, hS⟩ := degree_clique_stratum hclq
  have hw := distanceWeight_boxProd_one_add x
  obtain ⟨_, hd1, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
  set D := ((SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x).card
  set n := Nat.card (Ring.nonZeroZeroDivisors (ZMod N))
  have hd_sub : Nat.gcd x.1.val N - 1 = D + 1 := by omega
  rw [hd_sub] at hS
  have hn_eq : n = (n - 1) + 1 := by omega
  have hid : (D * n + D + 2 + 4 * (zdivOrderEquiv N x).val) + (D + 1) * (n - 1) =
      (2 * (zdivOrderEquiv N x).val + 1 + 2 * n * D) + n + 2 * (zdivOrderEquiv N x).val := by
    nth_rw 1 3 4 [hn_eq]
    ring
  refine Nat.add_right_cancel (m := 2 * ∑ y ∈
      (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
        (zdivOrderEquiv N y).val + 2 * (zdivOrderEquiv N x).val) ?_
  calc distanceWeight ((SimpleGraph.completeGraph (Fin 2)) □
          SimpleGraph.zeroDivisorGraph (ZMod N))
          (fun p ↦ (prodLabelEquiv N p).val + 1) (1, x) + n +
        (2 * ∑ y ∈ (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
          (zdivOrderEquiv N y).val + 2 * (zdivOrderEquiv N x).val)
      = (distanceWeight ((SimpleGraph.completeGraph (Fin 2)) □
            SimpleGraph.zeroDivisorGraph (ZMod N))
            (fun p ↦ (prodLabelEquiv N p).val + 1) (1, x) +
          2 * ∑ y ∈ (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
            (zdivOrderEquiv N y).val) + n + 2 * (zdivOrderEquiv N x).val := by ring
    _ = (2 * (zdivOrderEquiv N x).val + 1 + 2 * n * D) + n + 2 * (zdivOrderEquiv N x).val := by
        rw [hw]
    _ = (D * n + D + 2 + 4 * (zdivOrderEquiv N x).val) + (D + 1) * (n - 1) := hid.symm
    _ = (D * n + D + 2 + 4 * (zdivOrderEquiv N x).val) +
          (2 * ∑ y ∈ (SimpleGraph.zeroDivisorGraph (ZMod N)).neighborFinset x,
            (zdivOrderEquiv N y).val + 2 * (zdivOrderEquiv N x).val) := by
        rw [← hS]; ring

/-! ### 3. Arithmetic Bounds and Stratum Separation for `N = 3 * m` -/

private lemma m_eq_one_or_five_le {m : ℕ} (hm_odd : Odd m) (hm3 : m % 3 ≠ 0) :
    m = 1 ∨ 5 ≤ m := by
  obtain ⟨k, rfl⟩ := hm_odd
  omega

private lemma proper_divisor_le_self_of_three_mul {m d : ℕ} (hm_odd : Odd m)
    (hd : d ∣ 3 * m) (hdlt : d < 3 * m) : d ≤ m := by
  obtain ⟨q, hq⟩ := hd
  have hq2 : 2 ≤ q := by
    by_contra h
    have hq_le : q ≤ 1 := by omega
    nlinarith
  have hq_odd : Odd q :=
    Odd.of_dvd_nat ((by decide : Odd 3).mul hm_odd) ⟨d, by rw [hq]; ring⟩
  obtain ⟨r, hr⟩ := hq_odd
  have hq3 : 3 ≤ q := by omega
  nlinarith

private lemma odd_of_dvd_three_mul {m d : ℕ} (hm_odd : Odd m) (hd : d ∣ 3 * m) : Odd d :=
  Odd.of_dvd_nat ((by decide : Odd 3).mul hm_odd) hd

private lemma card_nonZeroZeroDivisors_three_mul_ge {m : ℕ} (hm3 : m % 3 ≠ 0) (hm5 : 5 ≤ m) :
    m + 1 ≤ Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m))) := by
  classical
  have : NeZero (3 * m) := ⟨by omega⟩
  have hfin : Fintype (Ring.nonZeroZeroDivisors (ZMod (3 * m))) := Fintype.ofFinite _
  let f : Fin (m - 1) ⊕ Fin 2 → Ring.nonZeroZeroDivisors (ZMod (3 * m))
    | .inl t => ⟨((3 * (t.val + 1) : ℕ) : ZMod (3 * m)), by
        have ht_lt := t.isLt
        have ht : t.val + 1 < m := by omega
        have hlt : 3 * (t.val + 1) < 3 * m := by omega
        rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt hlt, Nat.gcd_mul_left]
        have hgcd_le : Nat.gcd (t.val + 1) m ≤ t.val + 1 :=
          Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
        have hgcd_pos : 0 < Nat.gcd (t.val + 1) m := Nat.gcd_pos_of_pos_left m (by omega)
        exact ⟨by omega, by omega⟩⟩
    | .inr 0 => ⟨(m : ZMod (3 * m)),
        ZMod.natCast_mem_nonZeroZeroDivisors ⟨3, by ring⟩ (by omega) (by omega)⟩
    | .inr 1 => ⟨((2 * m : ℕ) : ZMod (3 * m)), by
        have hlt : 2 * m < 3 * m := by omega
        rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt hlt,
          show 3 * m = m * 3 by ring, show 2 * m = m * 2 by ring, Nat.gcd_mul_left,
          show Nat.gcd 2 3 = 1 by decide, mul_one]
        omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hv := congrArg (fun z : Ring.nonZeroZeroDivisors (ZMod (3 * m)) ↦ z.1.val) hab
    rcases a with t₁ | i₁ <;> rcases b with t₂ | i₂
    · have ht₁ : 3 * (t₁.val + 1) < 3 * m := by have := t₁.isLt; omega
      have ht₂ : 3 * (t₂.val + 1) < 3 * m := by have := t₂.isLt; omega
      change ((3 * (t₁.val + 1) : ℕ) : ZMod (3 * m)).val =
        ((3 * (t₂.val + 1) : ℕ) : ZMod (3 * m)).val at hv
      rw [ZMod.val_natCast_of_lt ht₁, ZMod.val_natCast_of_lt ht₂] at hv
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have ht₁ : 3 * (t₁.val + 1) < 3 * m := by have := t₁.isLt; omega
      fin_cases i₂
      · change ((3 * (t₁.val + 1) : ℕ) : ZMod (3 * m)).val = (m : ZMod (3 * m)).val at hv
        rw [ZMod.val_natCast_of_lt ht₁, ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      · change ((3 * (t₁.val + 1) : ℕ) : ZMod (3 * m)).val =
          ((2 * m : ℕ) : ZMod (3 * m)).val at hv
        rw [ZMod.val_natCast_of_lt ht₁, ZMod.val_natCast_of_lt (by omega)] at hv
        omega
    · have ht₂ : 3 * (t₂.val + 1) < 3 * m := by have := t₂.isLt; omega
      fin_cases i₁
      · change (m : ZMod (3 * m)).val = ((3 * (t₂.val + 1) : ℕ) : ZMod (3 * m)).val at hv
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt ht₂] at hv
        omega
      · change ((2 * m : ℕ) : ZMod (3 * m)).val =
          ((3 * (t₂.val + 1) : ℕ) : ZMod (3 * m)).val at hv
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt ht₂] at hv
        omega
    · fin_cases i₁ <;> fin_cases i₂
      · rfl
      · change (m : ZMod (3 * m)).val = ((2 * m : ℕ) : ZMod (3 * m)).val at hv
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      · change ((2 * m : ℕ) : ZMod (3 * m)).val = (m : ZMod (3 * m)).val at hv
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      · rfl
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card] at hcard
  omega

private lemma clique_stratum_divisor_decomp {m d : ℕ} (hm_odd : Odd m) (hm3 : m % 3 ≠ 0)
    (hm5 : 5 ≤ m) (hd : d ∣ 3 * m) (hclq : 3 * m ∣ d ^ 2) :
    ∃ k, d = 3 * k ∧ k ∣ m ∧ m ∣ k ^ 2 ∧ 5 ≤ k ∧ Odd k := by
  have h3d : 3 ∣ d := Nat.prime_three.dvd_of_dvd_pow (dvd_trans ⟨m, rfl⟩ hclq)
  obtain ⟨k, rfl⟩ := h3d
  have hkm : k ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hd
  have hm3k : m ∣ 3 * k ^ 2 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp
    (by convert hclq using 1; ring)
  have hcop3m : Nat.Coprime m 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hmksq : m ∣ k ^ 2 := hcop3m.dvd_of_dvd_mul_left hm3k
  have hk_odd : Odd k := Odd.of_dvd_nat hm_odd hkm
  have hk3 : k % 3 ≠ 0 := fun h ↦ by
    have : 3 ∣ k := Nat.dvd_of_mod_eq_zero h
    have : 3 ∣ m := dvd_trans this hkm
    omega
  have hk_ne1 : k ≠ 1 := by
    rintro rfl
    rw [one_pow] at hmksq
    have := Nat.le_of_dvd (by decide) hmksq
    omega
  have hk5 : 5 ≤ k := (m_eq_one_or_five_le hk_odd hk3).resolve_left hk_ne1
  exact ⟨k, rfl, hkm, hmksq, hk5, hk_odd⟩

private lemma degree_sep_indep_clique {m dA dB : ℕ} (hm_odd : Odd m) (hm3 : m % 3 ≠ 0)
    (hm5 : 5 ≤ m) (hdA_dvd : dA ∣ 3 * m) (hdA1 : 1 < dA) (hdB_dvd : dB ∣ 3 * m)
    (hB_clq : 3 * m ∣ dB ^ 2) (hne : dA ≠ dB) :
    (dA - 1) + 5 ≤ (dB - 2) ∨ (dB - 2) + 5 ≤ (dA - 1) := by
  have hdA_odd : Odd dA := odd_of_dvd_three_mul hm_odd hdA_dvd
  obtain ⟨k, rfl, _, hm_ksq, hk5, hk_odd⟩ :=
    clique_stratum_divisor_decomp hm_odd hm3 hm5 hdB_dvd hB_clq
  by_cases h3A : 3 ∣ dA
  · obtain ⟨u, rfl⟩ := h3A
    have hu_odd : Odd u := Odd.of_dvd_nat hdA_odd ⟨3, by ring⟩
    have huk : u ≠ k := fun h ↦ hne (congrArg (3 * ·) h)
    obtain ⟨a, ha⟩ := hu_odd
    obtain ⟨b, hb⟩ := hk_odd
    omega
  · have hcop3A : Nat.Coprime dA 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3A).symm
    have hdA_m : dA ∣ m := hcop3A.dvd_of_dvd_mul_left (mul_comm 3 m ▸ hdA_dvd)
    let p := dA.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdA : p ∣ dA := Nat.minFac_dvd dA
    have hpm : p ∣ m := dvd_trans hpdA hdA_m
    have hpk : p ∣ k := hp.dvd_of_dvd_pow (dvd_trans hpm hm_ksq)
    have hp_odd : Odd p := Odd.of_dvd_nat hm_odd hpm
    have hp3 : p % 3 ≠ 0 := fun h ↦ by
      have : 3 ∣ m := dvd_trans (Nat.dvd_of_mod_eq_zero h) hpm
      omega
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      obtain ⟨r, hr⟩ := hp_odd
      omega
    let g := Nat.gcd k dA
    have hpg : p ∣ g := Nat.dvd_gcd hpk hpdA
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k (by omega)
    have hg5 : 5 ≤ g := le_trans hp5 (Nat.le_of_dvd hg_pos hpg)
    have hg_odd : Odd g := Odd.of_dvd_nat hk_odd (Nat.gcd_dvd_left k dA)
    have hg_3k : g ∣ 3 * k := dvd_mul_of_dvd_right (Nat.gcd_dvd_left k dA) 3
    have hg_dA : g ∣ dA := Nat.gcd_dvd_right k dA
    have hcop2g : Nat.Coprime 2 g :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
        obtain ⟨s, hs⟩ := h
        obtain ⟨t, ht⟩ := hg_odd
        omega
    rcases lt_trichotomy dA (3 * k) with hlt | heq | hgt
    · have h2_sub : 2 ∣ 3 * k - dA := by
        obtain ⟨a, ha⟩ := hk_odd
        obtain ⟨b, hb⟩ := hdA_odd
        refine ⟨3 * a - b + 1, ?_⟩
        omega
      have hg_sub : g ∣ 3 * k - dA := Nat.dvd_sub hg_3k hg_dA
      have h2g_sub : 2 * g ∣ 3 * k - dA := hcop2g.mul_dvd_of_dvd_of_dvd h2_sub hg_sub
      have h10 : 10 ≤ 3 * k - dA :=
        le_trans (by omega) (Nat.le_of_dvd (by omega) h2g_sub)
      left; omega
    · exact absurd heq hne
    · have h2_sub : 2 ∣ dA - 3 * k := by
        obtain ⟨a, ha⟩ := hk_odd
        obtain ⟨b, hb⟩ := hdA_odd
        refine ⟨b - 3 * a - 1, ?_⟩
        omega
      have hg_sub : g ∣ dA - 3 * k := Nat.dvd_sub hg_dA hg_3k
      have h2g_sub : 2 * g ∣ dA - 3 * k := hcop2g.mul_dvd_of_dvd_of_dvd h2_sub hg_sub
      have h10 : 10 ≤ dA - 3 * k :=
        le_trans (by omega) (Nat.le_of_dvd (by omega) h2g_sub)
      right; omega

private lemma degree_add_one_lt_card {m : ℕ} [NeZero (3 * m)]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod (3 * m)))]
    (hm_odd : Odd m) (hm3 : m % 3 ≠ 0) (hm5 : 5 ≤ m)
    (x : Ring.nonZeroZeroDivisors (ZMod (3 * m))) :
    ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x).card + 1 <
      Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m))) := by
  have hn_ge : m + 1 ≤ Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m))) :=
    card_nonZeroZeroDivisors_three_mul_ge hm3 hm5
  obtain ⟨hd, _, hlt⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
  have hdm : Nat.gcd x.1.val (3 * m) ≤ m := proper_divisor_le_self_of_three_mul hm_odd hd hlt
  by_cases hclq : 3 * m ∣ (Nat.gcd x.1.val (3 * m)) ^ 2
  · obtain ⟨hD, _⟩ := degree_clique_stratum hclq
    omega
  · obtain ⟨hD, _⟩ := degree_indep_stratum hclq
    omega

private lemma indep_stratum_bounds {m : ℕ} [NeZero (3 * m)]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod (3 * m)))]
    (hm_odd : Odd m) (hm3 : m % 3 ≠ 0) (hm5 : 5 ≤ m)
    (a : Fin 2) (x : Ring.nonZeroZeroDivisors (ZMod (3 * m)))
    (hind : ¬ 3 * m ∣ (Nat.gcd x.1.val (3 * m)) ^ 2) :
    Even ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x).card ∧
    (a = 0 → distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
      (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (a, x) % 2 = 0) ∧
    (a = 1 → distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
      (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (a, x) % 2 = 1) ∧
    ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x).card *
      Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m))) + 2 ≤
      distanceWeight
        ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
        (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (a, x) ∧
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
      (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (a, x) <
      (((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x).card + 3) *
        Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m))) := by
  obtain ⟨hD, _⟩ := degree_indep_stratum hind
  obtain ⟨hd, hd1, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
  obtain ⟨r, hr_gcd⟩ := odd_of_dvd_three_mul hm_odd hd
  have hr : ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x).card = 2 * r := by
    omega
  have hDn := degree_add_one_lt_card hm_odd hm3 hm5 x
  have hi_lt := (zdivOrderEquiv (3 * m) x).isLt
  rcases fin_two_eq a with rfl | rfl
  · have hw := weight_indep_zero hind
    refine ⟨⟨r, by omega⟩, fun _ ↦ ?_, fun h ↦ absurd h (by decide), ?_, ?_⟩
    · have hev : (((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x).card + 2) *
          Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m))) % 2 = 0 := by
        rw [hr]
        have : (2 * r + 2) * Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m))) =
            2 * ((r + 1) * Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m)))) := by ring
        rw [this, Nat.mul_mod_right]
      omega
    · nlinarith
    · nlinarith
  · have hw := weight_indep_one hind
    refine ⟨⟨r, by omega⟩, fun h ↦ absurd h (by decide), fun _ ↦ ?_, ?_, ?_⟩
    · rw [hw, hr]
      have : 2 * r * (Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m))) + 1) +
          2 * (zdivOrderEquiv (3 * m) x).val + 1 =
          2 * (r * (Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m))) + 1) +
            (zdivOrderEquiv (3 * m) x).val) + 1 := by ring
      rw [this]
      omega
    · have hD2 : 2 ≤ ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x).card := by
        omega
      nlinarith
    · nlinarith

private lemma clique_stratum_bounds {m : ℕ} [NeZero (3 * m)]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod (3 * m)))]
    (hm_odd : Odd m) (hm3 : m % 3 ≠ 0) (hm5 : 5 ≤ m)
    (a : Fin 2) (x : Ring.nonZeroZeroDivisors (ZMod (3 * m)))
    (hclq : 3 * m ∣ (Nat.gcd x.1.val (3 * m)) ^ 2) :
    ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x).card *
      Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m))) + 3 ≤
      distanceWeight
        ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
        (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (a, x) +
        Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m))) ∧
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
      (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (a, x) <
      (((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x).card + 4) *
        Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m))) := by
  have hDn := degree_add_one_lt_card hm_odd hm3 hm5 x
  have hi_lt := (zdivOrderEquiv (3 * m) x).isLt
  obtain ⟨hd, _, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
  obtain ⟨k, hdk, _, _, hk5, _⟩ := clique_stratum_divisor_decomp hm_odd hm3 hm5 hd hclq
  obtain ⟨hD, _⟩ := degree_clique_stratum hclq
  have hD1 : 1 ≤ ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x).card := by omega
  rcases fin_two_eq a with rfl | rfl
  · have hw := weight_clique_zero hclq
    constructor <;> nlinarith
  · have hw := weight_clique_one_add hclq
    constructor <;> nlinarith

private lemma clique_diff_layer_contradiction {m : ℕ} [NeZero (3 * m)]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod (3 * m)))]
    (hm_odd : Odd m) (hm3 : m % 3 ≠ 0) (hm5 : 5 ≤ m)
    {x₁ x₂ : Ring.nonZeroZeroDivisors (ZMod (3 * m))}
    (hd_eq : Nat.gcd x₁.1.val (3 * m) = Nat.gcd x₂.1.val (3 * m))
    (hclq : 3 * m ∣ (Nat.gcd x₁.1.val (3 * m)) ^ 2) :
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
      (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (0, x₁) ≠
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
      (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (1, x₂) := by
  intro hw_eq
  obtain ⟨hd₁_dvd, _, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x₁
  obtain ⟨k, hdk, _, _, hk5, _⟩ := clique_stratum_divisor_decomp hm_odd hm3 hm5 hd₁_dvd hclq
  have hclq₂ : 3 * m ∣ (Nat.gcd x₂.1.val (3 * m)) ^ 2 := hd_eq ▸ hclq
  obtain ⟨hD₁, _⟩ := degree_clique_stratum hclq
  obtain ⟨hD₂, _⟩ := degree_clique_stratum hclq₂
  set D₁ := ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₁).card
  set D₂ := ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₂).card
  set n := Nat.card (Ring.nonZeroZeroDivisors (ZMod (3 * m)))
  have hD_eq : D₁ = D₂ := by omega
  have hw₀ := weight_clique_zero hclq
  have hw₁ := weight_clique_one_add hclq₂
  change _ = D₂ * n + D₂ + 2 + 4 * (zdivOrderEquiv (3 * m) x₂).val at hw₁
  rw [← hD_eq] at hw₁
  have hD_sum : D₁ + 3 = 3 * k + 1 ∧ D₁ + 2 = 3 * k := by omega
  have hneg := zdivOrderEquiv_negZV x₁
  have hn_pos : 0 < n := by
    dsimp only [n]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨x₁⟩
  set i₁ := (zdivOrderEquiv (3 * m) x₁).val
  set i₂ := (zdivOrderEquiv (3 * m) x₂).val
  set j₁ := (zdivOrderEquiv (3 * m) (negZV x₁)).val
  change _ = (D₁ + 3) * n at hw₀
  have hlin : (D₁ + 3) * n + n = D₁ * n + D₁ + 2 + 4 * i₂ + 4 * i₁ + 1 := by
    have h0 := congrArg (· + n) hw₀.symm
    have h1 := congrArg (· + 4 * i₁ + 1) hw₁
    rw [hw_eq] at h0
    linarith only [h0, h1]
  have h4n : 4 * n = 3 * k + 4 * i₁ + 4 * i₂ + 1 := by
    have h1 : (D₁ + 3) * n + n = D₁ * n + 4 * n := by ring
    rw [h1] at hlin
    omega
  have hij : 4 * j₁ + 3 = 3 * k + 4 * i₂ := by
    have : n = j₁ + i₁ + 1 := by omega
    omega
  have hi₂_lt_j₁ : i₂ < j₁ := by omega
  have hj₁_sub_lt : j₁ - i₂ < k := by omega
  have he_lt : zdivOrderEquiv (3 * m) x₂ < zdivOrderEquiv (3 * m) (negZV x₁) :=
    Fin.lt_def.mpr hi₂_lt_j₁
  have hval_lt : x₂.1.val < (negZV x₁).1.val := zdivOrderEquiv_lt_iff.mp he_lt
  have h3k_x₂ : 3 * k ∣ x₂.1.val := by
    rw [← hdk, hd_eq]
    exact Nat.gcd_dvd_left x₂.1.val (3 * m)
  have h3k_neg : 3 * k ∣ (negZV x₁).1.val := by
    rw [negZV_val]
    have h3k_x₁ : 3 * k ∣ x₁.1.val := hdk ▸ Nat.gcd_dvd_left x₁.1.val (3 * m)
    have h3k_N : 3 * k ∣ 3 * m := hdk ▸ hd₁_dvd
    exact Nat.dvd_sub h3k_N h3k_x₁
  have hgap : x₂.1.val + 3 * k ≤ (negZV x₁).1.val := by
    obtain ⟨a, ha⟩ := h3k_x₂
    obtain ⟨b, hb⟩ := h3k_neg
    have hlt_mul : 3 * k * a < 3 * k * b := by rw [← ha, ← hb]; exact hval_lt
    have hab : a < b := (Nat.mul_lt_mul_left (by omega : 0 < 3 * k)).mp hlt_mul
    calc x₂.1.val + 3 * k = 3 * k * (a + 1) := by rw [ha]; ring
      _ ≤ 3 * k * b := Nat.mul_le_mul_left (3 * k) hab
      _ = (negZV x₁).1.val := hb.symm
  have hx₂_pos : 0 < x₂.1.val := val_pos_of_mem_zdiv x₂
  have hneg_lt : (negZV x₁).1.val < 3 * m := ZMod.val_lt (negZV x₁).1
  let z : Fin k → Ring.nonZeroZeroDivisors (ZMod (3 * m)) := fun t ↦
    ⟨((x₂.1.val + 3 * t.val : ℕ) : ZMod (3 * m)), by
      have ht := t.isLt
      have hlt_neg : x₂.1.val + 3 * t.val < (negZV x₁).1.val := by omega
      have hlt_N : x₂.1.val + 3 * t.val < 3 * m := lt_trans hlt_neg hneg_lt
      rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt hlt_N]
      have h3_x₂ : 3 ∣ x₂.1.val := dvd_trans ⟨k, rfl⟩ h3k_x₂
      have h3_z : 3 ∣ x₂.1.val + 3 * t.val := dvd_add h3_x₂ ⟨t.val, rfl⟩
      have h3_N : 3 ∣ 3 * m := ⟨m, rfl⟩
      have h3_gcd : 3 ∣ Nat.gcd (x₂.1.val + 3 * t.val) (3 * m) := Nat.dvd_gcd h3_z h3_N
      have hgcd_pos : 0 < Nat.gcd (x₂.1.val + 3 * t.val) (3 * m) :=
        Nat.gcd_pos_of_pos_left (3 * m) (by omega)
      have hgcd_le : Nat.gcd (x₂.1.val + 3 * t.val) (3 * m) ≤ x₂.1.val + 3 * t.val :=
        Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
      exact ⟨lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_of_dvd hgcd_pos h3_gcd),
        lt_of_le_of_lt hgcd_le hlt_N⟩⟩
  let g : Fin k → Fin n := fun t ↦ zdivOrderEquiv (3 * m) (z t)
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have hz_eq := (zdivOrderEquiv (3 * m)).injective hab
    have hv := congrArg (fun u : Ring.nonZeroZeroDivisors (ZMod (3 * m)) ↦ u.1.val) hz_eq
    have ha_lt : x₂.1.val + 3 * a.val < 3 * m := by have := a.isLt; omega
    have hb_lt : x₂.1.val + 3 * b.val < 3 * m := by have := b.isLt; omega
    change ((x₂.1.val + 3 * a.val : ℕ) : ZMod (3 * m)).val =
      ((x₂.1.val + 3 * b.val : ℕ) : ZMod (3 * m)).val at hv
    rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hv
    exact Fin.ext (by omega)
  have hg_mem : ∀ t : Fin k,
      g t ∈ Finset.Ico (zdivOrderEquiv (3 * m) x₂) (zdivOrderEquiv (3 * m) (negZV x₁)) :=
    fun t ↦ by
      have ht := t.isLt
      have hlt_N : x₂.1.val + 3 * t.val < 3 * m := by omega
      have hz_val : (z t).1.val = x₂.1.val + 3 * t.val := ZMod.val_natCast_of_lt hlt_N
      rw [Finset.mem_Ico]
      refine ⟨zdivOrderEquiv_le_iff.mpr (by omega), zdivOrderEquiv_lt_iff.mpr (by omega)⟩
  have hsub : Finset.univ.image g ⊆
      Finset.Ico (zdivOrderEquiv (3 * m) x₂) (zdivOrderEquiv (3 * m) (negZV x₁)) := by
    intro u hu
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    exact hg_mem t
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin, Fin.card_Ico] at hcard_le
  change k ≤ j₁ - i₂ at hcard_le
  omega

private lemma indep_indep_lt_ne {m : ℕ} [NeZero (3 * m)]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod (3 * m)))]
    (hm_odd : Odd m) (hm3 : m % 3 ≠ 0) (hm5 : 5 ≤ m)
    (a₁ a₂ : Fin 2) (x₁ x₂ : Ring.nonZeroZeroDivisors (ZMod (3 * m)))
    (h₁ : ¬ 3 * m ∣ (Nat.gcd x₁.1.val (3 * m)) ^ 2)
    (h₂ : ¬ 3 * m ∣ (Nat.gcd x₂.1.val (3 * m)) ^ 2)
    (hlt : ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₁).card <
      ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₂).card) :
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
      (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (a₁, x₁) ≠
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
      (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (a₂, x₂) := by
  intro hw_eq
  obtain ⟨⟨r₁, hr₁⟩, h0₁, h1₁, hl₁, hu₁⟩ := indep_stratum_bounds hm_odd hm3 hm5 a₁ x₁ h₁
  obtain ⟨⟨r₂, hr₂⟩, h0₂, h1₂, hl₂, hu₂⟩ := indep_stratum_bounds hm_odd hm3 hm5 a₂ x₂ h₂
  have hD_gap :
      ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₁).card + 2 ≤
        ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₂).card := by omega
  rcases fin_two_eq a₁ with rfl | rfl <;> rcases fin_two_eq a₂ with rfl | rfl
  · have hw₀₁ := weight_indep_zero h₁
    nlinarith
  · have := h0₁ rfl; have := h1₂ rfl; omega
  · have := h1₁ rfl; have := h0₂ rfl; omega
  · have hw₁₁ := weight_indep_one h₁
    have hw₁₂ := weight_indep_one h₂
    have hi₁ := (zdivOrderEquiv (3 * m) x₁).isLt
    nlinarith

private lemma clique_clique_lt_ne {m : ℕ} [NeZero (3 * m)]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod (3 * m)))]
    (hm_odd : Odd m) (hm3 : m % 3 ≠ 0) (hm5 : 5 ≤ m)
    (a₁ a₂ : Fin 2) (x₁ x₂ : Ring.nonZeroZeroDivisors (ZMod (3 * m)))
    (h₁ : 3 * m ∣ (Nat.gcd x₁.1.val (3 * m)) ^ 2)
    (h₂ : 3 * m ∣ (Nat.gcd x₂.1.val (3 * m)) ^ 2)
    (hlt : Nat.gcd x₁.1.val (3 * m) < Nat.gcd x₂.1.val (3 * m)) :
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
      (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (a₁, x₁) ≠
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
      (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (a₂, x₂) := by
  intro hw_eq
  obtain ⟨hd₁, _, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x₁
  obtain ⟨hd₂, _, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x₂
  obtain ⟨k₁, hk₁_eq, _, _, _, hk₁_odd⟩ := clique_stratum_divisor_decomp hm_odd hm3 hm5 hd₁ h₁
  obtain ⟨k₂, hk₂_eq, _, _, _, hk₂_odd⟩ := clique_stratum_divisor_decomp hm_odd hm3 hm5 hd₂ h₂
  obtain ⟨hD₁, _⟩ := degree_clique_stratum h₁
  obtain ⟨hD₂, _⟩ := degree_clique_stratum h₂
  obtain ⟨_, hu₁⟩ := clique_stratum_bounds hm_odd hm3 hm5 a₁ x₁ h₁
  obtain ⟨hl₂, _⟩ := clique_stratum_bounds hm_odd hm3 hm5 a₂ x₂ h₂
  obtain ⟨r₁, hr₁⟩ := hk₁_odd
  obtain ⟨r₂, hr₂⟩ := hk₂_odd
  have hD_gap :
      ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₁).card + 6 ≤
        ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₂).card := by omega
  nlinarith

private lemma indep_clique_ne {m : ℕ} [NeZero (3 * m)]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod (3 * m)))]
    (hm_odd : Odd m) (hm3 : m % 3 ≠ 0) (hm5 : 5 ≤ m)
    (a₁ a₂ : Fin 2) (x₁ x₂ : Ring.nonZeroZeroDivisors (ZMod (3 * m)))
    (h₁ : ¬ 3 * m ∣ (Nat.gcd x₁.1.val (3 * m)) ^ 2)
    (h₂ : 3 * m ∣ (Nat.gcd x₂.1.val (3 * m)) ^ 2)
    (hne : Nat.gcd x₁.1.val (3 * m) ≠ Nat.gcd x₂.1.val (3 * m)) :
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
      (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (a₁, x₁) ≠
    distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
      (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1) (a₂, x₂) := by
  intro hw_eq
  obtain ⟨hd₁, hd₁_gt, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x₁
  obtain ⟨hd₂, _, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x₂
  obtain ⟨hD₁, _⟩ := degree_indep_stratum h₁
  obtain ⟨hD₂, _⟩ := degree_clique_stratum h₂
  obtain ⟨_, _, _, hl₁, hu₁⟩ := indep_stratum_bounds hm_odd hm3 hm5 a₁ x₁ h₁
  obtain ⟨hl₂, hu₂⟩ := clique_stratum_bounds hm_odd hm3 hm5 a₂ x₂ h₂
  rcases degree_sep_indep_clique hm_odd hm3 hm5 hd₁ hd₁_gt hd₂ h₂ hne with hgap | hgap
  · have hD_gap :
        ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₁).card + 5 ≤
          ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₂).card := by omega
    nlinarith
  · have hD_gap :
        ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₂).card + 5 ≤
          ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₁).card := by omega
    nlinarith

private lemma boxProd_weights_injective {m : ℕ} [NeZero (3 * m)]
    [Fintype (Ring.nonZeroZeroDivisors (ZMod (3 * m)))]
    (hm_odd : Odd m) (hm3 : m % 3 ≠ 0) (hm5 : 5 ≤ m) :
    Function.Injective (distanceWeight
      ((SimpleGraph.completeGraph (Fin 2)) □ SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))
      (fun p ↦ (prodLabelEquiv (3 * m) p).val + 1)) := by
  rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ hw_eq
  by_cases hd_eq : Nat.gcd x₁.1.val (3 * m) = Nat.gcd x₂.1.val (3 * m)
  · by_cases hclq : 3 * m ∣ (Nat.gcd x₁.1.val (3 * m)) ^ 2
    · have hclq₂ : 3 * m ∣ (Nat.gcd x₂.1.val (3 * m)) ^ 2 := hd_eq ▸ hclq
      rcases fin_two_eq a₁ with rfl | rfl <;> rcases fin_two_eq a₂ with rfl | rfl
      · have hw₁ := weight_clique_zero hclq
        have hw₂ := weight_clique_zero hclq₂
        obtain ⟨hD₁, _⟩ := degree_clique_stratum hclq
        obtain ⟨hD₂, _⟩ := degree_clique_stratum hclq₂
        have hD_eq : ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₁).card =
            ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₂).card := by omega
        rw [hw_eq, hD_eq] at hw₁
        have he_val : (zdivOrderEquiv (3 * m) x₁).val = (zdivOrderEquiv (3 * m) x₂).val := by omega
        exact Prod.ext rfl ((zdivOrderEquiv (3 * m)).injective (Fin.ext he_val))
      · exact False.elim (clique_diff_layer_contradiction hm_odd hm3 hm5 hd_eq hclq hw_eq)
      · exact False.elim
          (clique_diff_layer_contradiction hm_odd hm3 hm5 hd_eq.symm (hd_eq ▸ hclq) hw_eq.symm)
      · have hw₁ := weight_clique_one_add hclq
        have hw₂ := weight_clique_one_add hclq₂
        obtain ⟨hD₁, _⟩ := degree_clique_stratum hclq
        obtain ⟨hD₂, _⟩ := degree_clique_stratum hclq₂
        have hD_eq : ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₁).card =
            ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₂).card := by omega
        rw [hw_eq, hD_eq] at hw₁
        have he_val : (zdivOrderEquiv (3 * m) x₁).val = (zdivOrderEquiv (3 * m) x₂).val := by omega
        exact Prod.ext rfl ((zdivOrderEquiv (3 * m)).injective (Fin.ext he_val))
    · have hind₂ : ¬ 3 * m ∣ (Nat.gcd x₂.1.val (3 * m)) ^ 2 := hd_eq ▸ hclq
      obtain ⟨_, h0₁, h1₁, _, _⟩ := indep_stratum_bounds hm_odd hm3 hm5 a₁ x₁ hclq
      obtain ⟨_, h0₂, h1₂, _, _⟩ := indep_stratum_bounds hm_odd hm3 hm5 a₂ x₂ hind₂
      obtain ⟨hD₁, _⟩ := degree_indep_stratum hclq
      obtain ⟨hD₂, _⟩ := degree_indep_stratum hind₂
      have hD_eq : ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₁).card =
          ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₂).card := by omega
      rcases fin_two_eq a₁ with rfl | rfl <;> rcases fin_two_eq a₂ with rfl | rfl
      · have hw₁ := weight_indep_zero hclq
        have hw₂ := weight_indep_zero hind₂
        rw [hw_eq, hD_eq] at hw₁
        have he_val : (zdivOrderEquiv (3 * m) x₁).val = (zdivOrderEquiv (3 * m) x₂).val := by omega
        exact Prod.ext rfl ((zdivOrderEquiv (3 * m)).injective (Fin.ext he_val))
      · have := h0₁ rfl; have := h1₂ rfl; omega
      · have := h1₁ rfl; have := h0₂ rfl; omega
      · have hw₁ := weight_indep_one hclq
        have hw₂ := weight_indep_one hind₂
        rw [hw_eq, hD_eq] at hw₁
        have he_val : (zdivOrderEquiv (3 * m) x₁).val = (zdivOrderEquiv (3 * m) x₂).val := by omega
        exact Prod.ext rfl ((zdivOrderEquiv (3 * m)).injective (Fin.ext he_val))
  · by_cases hclq₁ : 3 * m ∣ (Nat.gcd x₁.1.val (3 * m)) ^ 2 <;>
      by_cases hclq₂ : 3 * m ∣ (Nat.gcd x₂.1.val (3 * m)) ^ 2
    · rcases lt_or_gt_of_ne hd_eq with hlt | hlt
      · exact False.elim (clique_clique_lt_ne hm_odd hm3 hm5 a₁ a₂ x₁ x₂ hclq₁ hclq₂ hlt hw_eq)
      · exact False.elim
          (clique_clique_lt_ne hm_odd hm3 hm5 a₂ a₁ x₂ x₁ hclq₂ hclq₁ hlt hw_eq.symm)
    · exact False.elim
        (indep_clique_ne hm_odd hm3 hm5 a₂ a₁ x₂ x₁ hclq₂ hclq₁ (Ne.symm hd_eq) hw_eq.symm)
    · exact False.elim (indep_clique_ne hm_odd hm3 hm5 a₁ a₂ x₁ x₂ hclq₁ hclq₂ hd_eq hw_eq)
    · obtain ⟨hD₁, _⟩ := degree_indep_stratum hclq₁
      obtain ⟨hD₂, _⟩ := degree_indep_stratum hclq₂
      obtain ⟨_, hd₁_gt, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x₁
      obtain ⟨_, hd₂_gt, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x₂
      have hD_ne : ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₁).card ≠
          ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).neighborFinset x₂).card := by omega
      rcases lt_or_gt_of_ne hD_ne with hlt | hlt
      · exact False.elim (indep_indep_lt_ne hm_odd hm3 hm5 a₁ a₂ x₁ x₂ hclq₁ hclq₂ hlt hw_eq)
      · exact False.elim
          (indep_indep_lt_ne hm_odd hm3 hm5 a₂ a₁ x₂ x₁ hclq₂ hclq₁ hlt hw_eq.symm)

/-! ### 4. Main Distance Antimagic Labeling Theorem and Errata Witnesses -/

/-- The Cartesian product `Γ(ℤ₉) □ Γ(ℤ_{3m})` admits a distance antimagic labeling for every
odd natural number `m` not divisible by `3`. -/
theorem admitsDAML_zeroDivisorGraph_zmod_nine_boxProd_three_mul {m : ℕ} (hm_odd : Odd m)
    (hm3 : m % 3 ≠ 0) :
    AdmitsDAML ((SimpleGraph.zeroDivisorGraph (ZMod 9)) □
      (SimpleGraph.zeroDivisorGraph (ZMod (3 * m)))) := by
  let φ := isoBoxProdCongr zeroDivisorGraphZModNineIso
    (SimpleGraph.Iso.refl (G := SimpleGraph.zeroDivisorGraph (ZMod (3 * m))))
  refine (admitsDAML_congr φ).mpr ?_
  rcases m_eq_one_or_five_le hm_odd hm3 with rfl | hm5
  · have h_empty_zmod3 : IsEmpty (Ring.nonZeroZeroDivisors (ZMod (3 * 1))) := ⟨fun x ↦ by
      obtain ⟨v, hv⟩ := x
      rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd] at hv
      revert v
      decide⟩
    have : IsEmpty (Fin 2 × Ring.nonZeroZeroDivisors (ZMod (3 * 1))) :=
      ⟨fun p ↦ h_empty_zmod3.false p.2⟩
    exact admitsDAML_of_isEmpty _
  · classical
    have : NeZero (3 * m) := ⟨by omega⟩
    have hfin : Fintype (Ring.nonZeroZeroDivisors (ZMod (3 * m))) := Fintype.ofFinite _
    exact admitsDAML_of_equiv_fin _ (prodLabelEquiv (3 * m))
      (boxProd_weights_injective hm_odd hm3 hm5)

/-- Compiled errata witnesses on the genuine vertex carrier of `Γ(ℤ₉) □ Γ(ℤ_{3m})` showing that
`|V(Γ(ℤ₉) □ Γ(ℤ_{3m}))| ≠ 2m + 2` for `m = 1` (`0 ≠ 4`) and for the composite odd modulus `m = 25`
(`|V| ≥ 54 > 52`, indeed `|V| = 68`). -/
theorem card_zeroDivisorGraph_zmod_nine_boxProd_three_mul_errata :
    Nat.card (Ring.nonZeroZeroDivisors (ZMod 9) × Ring.nonZeroZeroDivisors (ZMod (3 * 1))) ≠
      2 * 1 + 2 ∧
    Nat.card (Ring.nonZeroZeroDivisors (ZMod 9) × Ring.nonZeroZeroDivisors (ZMod (3 * 25))) ≠
      2 * 25 + 2 := by
  have hcard9 : Nat.card (Ring.nonZeroZeroDivisors (ZMod 9)) = 2 := by
    rw [Nat.card_congr zeroDivisorGraphZModNineIso.toEquiv, Nat.card_fin]
  constructor
  · have h_empty : IsEmpty (Ring.nonZeroZeroDivisors (ZMod (3 * 1))) := ⟨fun x ↦ by
      obtain ⟨v, hv⟩ := x
      rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd] at hv
      revert v
      decide⟩
    have : IsEmpty
        (Ring.nonZeroZeroDivisors (ZMod 9) × Ring.nonZeroZeroDivisors (ZMod (3 * 1))) :=
      ⟨fun p ↦ h_empty.false p.2⟩
    rw [Nat.card_of_isEmpty]
    decide
  · classical
    have : NeZero (3 * 25) := ⟨by decide⟩
    have hfin : Fintype (Ring.nonZeroZeroDivisors (ZMod (3 * 25))) := Fintype.ofFinite _
    let f : Fin 24 ⊕ Fin 3 → Ring.nonZeroZeroDivisors (ZMod (3 * 25))
      | .inl t => ⟨((3 * (t.val + 1) : ℕ) : ZMod (3 * 25)), by
          have ht := t.isLt
          have hlt : 3 * (t.val + 1) < 3 * 25 := by omega
          rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt hlt,
            Nat.gcd_mul_left]
          have hgcd_le : Nat.gcd (t.val + 1) 25 ≤ t.val + 1 :=
            Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
          have hgcd_pos : 0 < Nat.gcd (t.val + 1) 25 := Nat.gcd_pos_of_pos_left 25 (by omega)
          exact ⟨by omega, by omega⟩⟩
      | .inr 0 => ⟨5, by rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd]; decide⟩
      | .inr 1 => ⟨10, by rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd]; decide⟩
      | .inr 2 => ⟨20, by rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd]; decide⟩
    have hinj : Function.Injective f := by
      intro a b hab
      have hv := congrArg (fun z : Ring.nonZeroZeroDivisors (ZMod (3 * 25)) ↦ z.1.val) hab
      rcases a with t₁ | i₁ <;> rcases b with t₂ | i₂
      · have ht₁ : 3 * (t₁.val + 1) < 3 * 25 := by have := t₁.isLt; omega
        have ht₂ : 3 * (t₂.val + 1) < 3 * 25 := by have := t₂.isLt; omega
        change ((3 * (t₁.val + 1) : ℕ) : ZMod (3 * 25)).val =
          ((3 * (t₂.val + 1) : ℕ) : ZMod (3 * 25)).val at hv
        rw [ZMod.val_natCast_of_lt ht₁, ZMod.val_natCast_of_lt ht₂] at hv
        exact congrArg Sum.inl (Fin.ext (by omega))
      · have ht₁ : 3 * (t₁.val + 1) < 3 * 25 := by have := t₁.isLt; omega
        fin_cases i₂
        · change ((3 * (t₁.val + 1) : ℕ) : ZMod (3 * 25)).val = (5 : ZMod 75).val at hv
          rw [ZMod.val_natCast_of_lt ht₁] at hv
          have h5 : (5 : ZMod 75).val = 5 := by decide
          omega
        · change ((3 * (t₁.val + 1) : ℕ) : ZMod (3 * 25)).val = (10 : ZMod 75).val at hv
          rw [ZMod.val_natCast_of_lt ht₁] at hv
          have h10 : (10 : ZMod 75).val = 10 := by decide
          omega
        · change ((3 * (t₁.val + 1) : ℕ) : ZMod (3 * 25)).val = (20 : ZMod 75).val at hv
          rw [ZMod.val_natCast_of_lt ht₁] at hv
          have h20 : (20 : ZMod 75).val = 20 := by decide
          omega
      · have ht₂ : 3 * (t₂.val + 1) < 3 * 25 := by have := t₂.isLt; omega
        fin_cases i₁
        · change (5 : ZMod 75).val = ((3 * (t₂.val + 1) : ℕ) : ZMod (3 * 25)).val at hv
          rw [ZMod.val_natCast_of_lt ht₂] at hv
          have h5 : (5 : ZMod 75).val = 5 := by decide
          omega
        · change (10 : ZMod 75).val = ((3 * (t₂.val + 1) : ℕ) : ZMod (3 * 25)).val at hv
          rw [ZMod.val_natCast_of_lt ht₂] at hv
          have h10 : (10 : ZMod 75).val = 10 := by decide
          omega
        · change (20 : ZMod 75).val = ((3 * (t₂.val + 1) : ℕ) : ZMod (3 * 25)).val at hv
          rw [ZMod.val_natCast_of_lt ht₂] at hv
          have h20 : (20 : ZMod 75).val = 20 := by decide
          omega
      · fin_cases i₁ <;> fin_cases i₂
        · rfl
        · change (5 : ZMod 75).val = (10 : ZMod 75).val at hv; exact absurd hv (by decide)
        · change (5 : ZMod 75).val = (20 : ZMod 75).val at hv; exact absurd hv (by decide)
        · change (10 : ZMod 75).val = (5 : ZMod 75).val at hv; exact absurd hv (by decide)
        · rfl
        · change (10 : ZMod 75).val = (20 : ZMod 75).val at hv; exact absurd hv (by decide)
        · change (20 : ZMod 75).val = (5 : ZMod 75).val at hv; exact absurd hv (by decide)
        · change (20 : ZMod 75).val = (10 : ZMod 75).val at hv; exact absurd hv (by decide)
        · rfl
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card] at hcard
    rw [Nat.card_prod, hcard9]
    omega

end Papers.arxiv_2407_08211
