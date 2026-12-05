module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Bradley Fox, Nathan H. Fox, Helen G.
   Grundman, Rachel Lynn, Changningphaabi Namoijam, Mary Vanderschoot, "Elated Numbers",
   arXiv:2409.09863, https://arxiv.org/abs/2409.09863. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09863.Heights
import Papers.arxiv_2409_09863.Table3
import Papers.arxiv_2409_09863.Base10Tables
import Papers.arxiv_2409_09863.Base10HeightTools

/-!
# Non-Leading Non-9 Digits of Minimal Base-10 Elated Numbers

This module formalizes the remark following Table 5 in Fox–Fox–Grundman–Lynn–Namoijam–Vanderschoot,
*Elated Numbers* (`arXiv:2409.09863`): for every $k \ge 1$, the number of non-leading non-$9$
digits of $\varepsilon_{k,10}$ is strictly less than $8$, and whenever this count is $6$ or $7$,
those digits form one of the strings `378888`, `188888`, `888888`, or `8888888`.

The proof combines the explicit values $\varepsilon_{k,10}$ for $1 \le k \le 12$ with Corollary 18
(`minPreimage_ten_eq_append`) and a certified lexicographic-minimum verifier for
$\mathscr{S}_{2,10}(a')$ across $486 < a' \le 567$, using only standard Lean axioms.
-/

namespace Papers.arxiv_2409_09863

public section

/-! ### Certified lexicographic-minimum search in $\mathscr{S}_{2,10}(a')$ -/

private lemma ofDigits_append_ten (u v : List ℕ) :
    Nat.ofDigits 10 (u ++ v) = Nat.ofDigits 10 u + 10 ^ u.length * Nat.ofDigits 10 v := by
  induction u with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, ih, List.length_cons, pow_succ']; ring

private lemma ofDigits_reverse_cons_ten (d : ℕ) (tl : List ℕ) :
    Nat.ofDigits 10 (d :: tl).reverse = d * 10 ^ tl.length + Nat.ofDigits 10 tl.reverse := by
  rw [List.reverse_cons, ofDigits_append_ten, List.length_reverse]
  simp [Nat.ofDigits_singleton, mul_comm, add_comm]

private lemma sum_sq_bounds_ten {L : List ℕ} {lo hi : ℕ} (h : ∀ d ∈ L, lo ≤ d ∧ d ≤ hi) :
    L.length * lo * lo ≤ (L.map (· ^ 2)).sum ∧ (L.map (· ^ 2)).sum ≤ L.length * hi * hi := by
  induction L with
  | nil => simp
  | cons d tl ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hd := h d (List.mem_cons_self ..)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem d hx))
    have h1 : lo * lo ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul hd.1 hd.1
    have h2 : d ^ 2 ≤ hi * hi := by rw [sq]; exact Nat.mul_le_mul hd.2 hd.2
    constructor <;> nlinarith

private def minNondecrLoop10 (recCall : ℕ → ℕ → Option (List ℕ)) (target : ℕ) :
    ℕ → ℕ → Option (List ℕ)
  | 0, _ => none
  | rem + 1, d =>
    if Nat.ble (Nat.mul d d) target then
      match recCall d (Nat.sub target (Nat.mul d d)) with
      | some tl => some (d :: tl)
      | none => minNondecrLoop10 recCall target rem (d + 1)
    else none

private def minNondecr10 : ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, target => if Nat.beq target 0 then some [] else none
  | len + 1, minD, target =>
    if Nat.ble (target + 1) (Nat.mul (Nat.mul (len + 1) minD) minD) ||
       Nat.ble (Nat.mul (len + 1) 81 + 1) target ||
       Nat.ble (len + 2) (dpGet dpFull10 target) then none
    else minNondecrLoop10 (minNondecr10 len) target (Nat.sub 10 minD) minD

private lemma minNondecrLoop10_some {recCall : ℕ → ℕ → Option (List ℕ)}
    {target rem lo : ℕ} {ds : List ℕ}
    (h : minNondecrLoop10 recCall target rem lo = some ds) :
    ∃ d tl, ds = d :: tl ∧ lo ≤ d ∧ d < lo + rem ∧ d * d ≤ target ∧
      recCall d (target - d * d) = some tl := by
  induction rem generalizing lo with
  | zero => simp [minNondecrLoop10] at h
  | succ rem ih =>
    unfold minNondecrLoop10 at h
    split_ifs at h with hsq
    cases hrec : recCall lo (Nat.sub target (Nat.mul lo lo)) with
    | some tl =>
      rw [hrec] at h
      simp only [Option.some.injEq] at h
      exact ⟨lo, tl, h.symm, le_rfl, by omega, Nat.ble_eq.mp hsq, hrec⟩
    | none =>
      rw [hrec] at h
      rcases ih h with ⟨d, tl, hds, hlo, hhi, hd_sq, hd_rec⟩
      exact ⟨d, tl, hds, by omega, by omega, hd_sq, hd_rec⟩

private lemma minNondecr10_sound {len minD target : ℕ} {ds : List ℕ}
    (h : minNondecr10 len minD target = some ds) :
    ds.length = len ∧ (∀ d ∈ ds, minD ≤ d ∧ d ≤ 9) ∧ ds.Pairwise (· ≤ ·) ∧
      (ds.map (· ^ 2)).sum = target := by
  induction len generalizing minD target ds with
  | zero =>
    unfold minNondecr10 at h
    split_ifs at h with ht
    simp only [Option.some.injEq] at h
    subst h
    have ht0 : target = 0 := Nat.beq_eq.mp ht
    exact ⟨rfl, by simp, List.Pairwise.nil, by simp [ht0]⟩
  | succ len ih =>
    unfold minNondecr10 at h
    split_ifs at h with hprune
    rcases minNondecrLoop10_some h with ⟨d, tl, rfl, hlo, hhi, hsq, hrec⟩
    rcases ih hrec with ⟨hlen, hmem, hpw, hsum⟩
    refine ⟨by simp [hlen], fun x hx => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · change x < minD + (10 - minD) at hhi; omega
      · have := hmem x hx'; omega
    · rw [List.pairwise_cons]
      exact ⟨fun x hx => (hmem x hx).1, hpw⟩
    · simp only [List.map_cons, List.sum_cons, hsum]; rw [sq]; omega

private lemma minNondecrLoop10_le {recCall : ℕ → ℕ → Option (List ℕ)}
    {target rem lo d' : ℕ} {tl_opt tl' : List ℕ}
    (hlo : lo ≤ d') (hhi : d' < lo + rem) (hsq : d' * d' ≤ target)
    (hrec : recCall d' (target - d' * d') = some tl_opt)
    (hrec_prop : ∀ d r tl, recCall d r = some tl → tl.length = tl'.length ∧ ∀ x ∈ tl, x < 10)
    (hopt_le : Nat.ofDigits 10 tl_opt.reverse ≤ Nat.ofDigits 10 tl'.reverse) :
    ∃ ds, minNondecrLoop10 recCall target rem lo = some ds ∧
      Nat.ofDigits 10 ds.reverse ≤ Nat.ofDigits 10 (d' :: tl').reverse := by
  induction rem generalizing lo with
  | zero => omega
  | succ rem ih =>
    have hlo_sq : Nat.ble (Nat.mul lo lo) target = true :=
      Nat.ble_eq.mpr (le_trans (Nat.mul_le_mul hlo hlo) hsq)
    unfold minNondecrLoop10
    simp only [hlo_sq, ↓reduceIte]
    cases hcall : recCall lo (Nat.sub target (Nat.mul lo lo)) with
    | some tl =>
      refine ⟨lo :: tl, rfl, ?_⟩
      rcases eq_or_lt_of_le hlo with rfl | hlt
      · have hcall' : recCall lo (target - lo * lo) = some tl := hcall
        have htl_eq : tl = tl_opt := Option.some.inj (hcall'.symm.trans hrec)
        subst htl_eq
        rcases hrec_prop lo _ tl hcall with ⟨hlen, _⟩
        rw [ofDigits_reverse_cons_ten, ofDigits_reverse_cons_ten, hlen]
        exact Nat.add_le_add_left hopt_le _
      · rcases hrec_prop lo _ tl hcall with ⟨hlen, hlt10⟩
        rw [ofDigits_reverse_cons_ten, ofDigits_reverse_cons_ten, hlen]
        have hbd : Nat.ofDigits 10 tl.reverse < 10 ^ tl'.length := by
          simpa [hlen, List.length_reverse] using
            Nat.ofDigits_lt_base_pow_length (b := 10) (l := tl.reverse) (by omega)
              fun x hx => hlt10 x (List.mem_reverse.mp hx)
        have hmul : (lo + 1) * 10 ^ tl'.length ≤ d' * 10 ^ tl'.length :=
          Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at hmul
        omega
    | none =>
      have hne : lo ≠ d' := fun heq => by
        subst heq
        have hcall' : recCall lo (target - lo * lo) = none := hcall
        rw [hcall'] at hrec; simp at hrec
      exact ih (by omega) (by omega)

private lemma minNondecr10_le {ds' : List ℕ} {len minD target : ℕ}
    (hminD : 1 ≤ minD) (ht : target ≤ 1216)
    (hlen : ds'.length = len) (hmem : ∀ d ∈ ds', minD ≤ d ∧ d ≤ 9)
    (hpw : ds'.Pairwise (· ≤ ·)) (hsum : (ds'.map (· ^ 2)).sum = target) :
    ∃ ds, minNondecr10 len minD target = some ds ∧
      Nat.ofDigits 10 ds.reverse ≤ Nat.ofDigits 10 ds'.reverse := by
  induction ds' generalizing len minD target with
  | nil =>
    simp only [List.length_nil] at hlen
    simp only [List.map_nil, List.sum_nil] at hsum
    subst hlen; subst hsum
    exact ⟨[], by simp [minNondecr10], le_rfl⟩
  | cons d' tl' ih =>
    simp only [List.length_cons] at hlen
    subst hlen
    have hd' := hmem d' (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have hbd := sum_sq_bounds_ten hmem
    have hdp : dpGet dpFull10 target ≤ tl'.length + 1 := by
      set v := Nat.ofDigits 10 (d' :: tl').reverse
      have hv_dig : Nat.digits 10 v = (d' :: tl').reverse :=
        Nat.digits_ofDigits 10 (by omega) (d' :: tl').reverse
          (fun x hx => by have := (hmem x (List.mem_reverse.mp hx)).2; omega)
          (fun _ => by rw [List.getLast_reverse]; exact Nat.ne_of_gt (by omega : 0 < d'))
      have hv_S : S₂ 10 v = target := by
        rw [S₂_def, hv_dig, List.map_reverse, List.sum_reverse, hsum]
      have hv_len : (Nat.digits 10 v).length = tl'.length + 1 := by simp [hv_dig]
      rw [← hv_len, ← hv_S]
      refine dp_le_digits_length dpFull10_ok (by norm_num) (fun x hx => ?_) (by omega)
      have := hmem x (List.mem_reverse.mp (hv_dig ▸ hx))
      omega
    have hpr1 : Nat.ble (target + 1) (Nat.mul (Nat.mul (tl'.length + 1) minD) minD) = false :=
      Bool.eq_false_iff.mpr fun h => by
        have h' : target + 1 ≤ (tl'.length + 1) * minD * minD := Nat.ble_eq.mp h
        simp only [List.length_cons] at hbd; omega
    have hpr2 : Nat.ble (Nat.mul (tl'.length + 1) 81 + 1) target = false :=
      Bool.eq_false_iff.mpr fun h => by
        have h' : (tl'.length + 1) * 81 + 1 ≤ target := Nat.ble_eq.mp h
        simp only [List.length_cons] at hbd; omega
    have hpr3 : Nat.ble (tl'.length + 2) (dpGet dpFull10 target) = false :=
      Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
    unfold minNondecr10
    simp only [hpr1, hpr2, hpr3, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hd'_sq : d' * d' ≤ target := by
      simp only [List.map_cons, List.sum_cons] at hsum; rw [sq] at hsum; omega
    have htl'_sum : (tl'.map (· ^ 2)).sum = target - d' * d' := by
      simp only [List.map_cons, List.sum_cons] at hsum; rw [sq] at hsum; omega
    rcases ih (by omega) (by omega) rfl
        (fun x hx => ⟨hpw'.1 x hx, (hmem x (List.mem_cons_of_mem d' hx)).2⟩)
        hpw'.2 htl'_sum with ⟨tl_opt, hrec, hopt_le⟩
    have hd'_hi : d' < minD + Nat.sub 10 minD := by change d' < minD + (10 - minD); omega
    exact minNondecrLoop10_le hd'.1 hd'_hi hd'_sq hrec
      (fun d r tl h => by
        rcases minNondecr10_sound h with ⟨hl, hm, _, _⟩
        exact ⟨hl, fun x hx => by have := (hm x hx).2; omega⟩)
      hopt_le

/-! ### Certificate over $486 < a' \le 567$ -/

private def isAllowedSixOrSeven (non9 : List ℕ) : Bool :=
  decide (non9 = [3, 7, 8, 8, 8, 8]) ||
  decide (non9 = [1, 8, 8, 8, 8, 8]) ||
  decide (non9 = [8, 8, 8, 8, 8, 8]) ||
  decide (non9 = [8, 8, 8, 8, 8, 8, 8])

private def checkRemark733 (a' : ℕ) : Bool :=
  match minNondecr10 (dpGet dpFull10 a') 1 a' with
  | none => false
  | some ds =>
    let non9 := ds.filter (fun d => !Nat.beq d 9)
    Nat.ble (non9.length + 1) 8 &&
      (if Nat.beq non9.length 6 || Nat.beq non9.length 7 then isAllowedSixOrSeven non9 else true)

private lemma checkRemark733_ok : allPow2 checkRemark733 568 7 487 = true := rfl

private lemma filter_ne_nine_eq (L : List ℕ) :
    L.filter (fun d => !Nat.beq d 9) = L.filter (· ≠ 9) := by
  refine List.filter_congr fun d _ => ?_
  by_cases h : d = 9
  · subst h; simp
  · have hb : Nat.beq d 9 = false := Bool.eq_false_iff.mpr fun hc => h (Nat.beq_eq.mp hc)
    simp [hb, h]

private lemma remark733_of_min_minPreimage {a' u : ℕ} (ha1 : 486 < a') (ha2 : a' ≤ 567)
    (hu : u ∈ minPreimage 10 a') (hmin : ∀ v ∈ minPreimage 10 a', u ≤ v) :
    ((digitsBE 10 u).filter (· ≠ 9)).length < 8 ∧
      ((((digitsBE 10 u).filter (· ≠ 9)).length = 6 ∨
        ((digitsBE 10 u).filter (· ≠ 9)).length = 7) →
        (digitsBE 10 u).filter (· ≠ 9) = [3, 7, 8, 8, 8, 8] ∨
        (digitsBE 10 u).filter (· ≠ 9) = [1, 8, 8, 8, 8, 8] ∨
        (digitsBE 10 u).filter (· ≠ 9) = [8, 8, 8, 8, 8, 8] ∨
        (digitsBE 10 u).filter (· ≠ 9) = [8, 8, 8, 8, 8, 8, 8]) := by
  have hchk := allPow2_sound checkRemark733_ok (a := a') (by omega) (by omega) (by omega)
  rcases (mem_minPreimage_iff 10 a' u).mp hu with ⟨hu_fb, hu_S, hu_len_min⟩
  rcases (isFullyBasic_iff 10 u).mp hu_fb with ⟨hu0, hu_pos, hu_pw⟩
  have hlen_u : (digitsBE 10 u).length = dpGet dpFull10 a' := by
    have hge : dpGet dpFull10 a' ≤ (Nat.digits 10 u).length := by
      rw [← hu_S]
      refine dp_le_digits_length dpFull10_ok (by norm_num) (fun d hd => ?_) (by omega)
      have h1 := hu_pos d (List.mem_reverse.mpr hd)
      have h2 := Nat.digits_lt_base (by omega : 1 < 10) hd
      omega
    rcases exists_fullyBasic_of_dp (b := 10) (maxD := 9) (a := a') (by omega) (by omega)
        dpFull10_ok (by norm_num) (by omega) (by omega) with ⟨v, hv_fb, hv_S, hv_len⟩
    have hle := hu_len_min v hv_fb hv_S
    simp only [digitsBE_def, List.length_reverse]
    omega
  have hu_mem : ∀ d ∈ digitsBE 10 u, 1 ≤ d ∧ d ≤ 9 := fun d hd => by
    have h1 := hu_pos d hd
    have h2 := Nat.digits_lt_base (by omega : 1 < 10) (List.mem_reverse.mp hd)
    omega
  have hu_sum : ((digitsBE 10 u).map (· ^ 2)).sum = a' := by
    rw [← S₂_eq_sum_digitsBE, hu_S]
  rcases minNondecr10_le (by omega) (by omega) hlen_u hu_mem hu_pw hu_sum with
    ⟨ds, hds_eq, hds_le⟩
  rcases minNondecr10_sound hds_eq with ⟨hds_len, hds_mem, hds_pw, hds_sum⟩
  set v := Nat.ofDigits 10 ds.reverse
  have hv_dig : Nat.digits 10 v = ds.reverse :=
    Nat.digits_ofDigits 10 (by omega) ds.reverse
      (fun d hd => by have := (hds_mem d (List.mem_reverse.mp hd)).2; omega)
      (fun hne => by have := (hds_mem _ (List.mem_reverse.mp (List.getLast_mem hne))).1; omega)
  have hv_pos : 0 < v := by
    by_contra hv0
    have hvz : v = 0 := by omega
    have hnil : ds.reverse = [] := by rw [← hv_dig, hvz]; simp
    have hds0 : ds = [] := List.reverse_eq_nil_iff.mp hnil
    simp [hds0] at hds_sum; omega
  have hv_fb : IsFullyBasic 10 v := (isFullyBasic_iff 10 v).mpr
    ⟨hv_pos, by simpa [digitsBE_def, hv_dig] using fun d hd => (by have := (hds_mem d hd).1; omega),
      by simpa [digitsBE_def, hv_dig] using hds_pw⟩
  have hv_S : S₂ 10 v = a' := by rw [S₂_def, hv_dig, List.map_reverse, List.sum_reverse, hds_sum]
  have hv_min : v ∈ minPreimage 10 a' :=
    mem_minPreimage_of_length_le hv_fb hv_S hu (by
      simp only [hv_dig, List.length_reverse, hds_len]
      simpa [digitsBE_def, List.length_reverse] using hlen_u.symm.le)
  have hu_le_v : u ≤ v := hmin v hv_min
  have hv_le_u : v ≤ u := by
    simpa [v, digitsBE_def, Nat.ofDigits_digits] using hds_le
  have huv : u = v := le_antisymm hu_le_v hv_le_u
  have hBE_eq : digitsBE 10 u = ds := by simp [huv, digitsBE_def, hv_dig]
  unfold checkRemark733 at hchk
  rw [hds_eq] at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq, filter_ne_nine_eq] at hchk
  rw [hBE_eq]
  refine ⟨by omega, fun h67 => ?_⟩
  have h2 := hchk.2
  have hcond : (Nat.beq (ds.filter (· ≠ 9)).length 6 ||
      Nat.beq (ds.filter (· ≠ 9)).length 7) = true := by
    rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq]
    exact h67
  simp only [hcond, ↓reduceIte] at h2
  simp only [isAllowedSixOrSeven, Bool.or_eq_true, decide_eq_true_eq] at h2
  tauto

/-! ### Reduction from `minElated 10 k` ($k \ge 13$) to $486 < a' \le 567$ -/

private lemma gt_7290_of_isElatedHeight_ge_12 {y m : ℕ} (hm : 12 ≤ m)
    (hy : IsElatedHeight 10 y m) : 7290 < y := by
  by_contra hle; push Not at hle
  have hy_gt : 2187 < y := lt_of_isElatedHeight_gt_ten (by omega) hy
  have hlead_lt : leadingDigit 10 y < 8 := by
    by_contra hge; push Not at hge
    have hlen4 : 4 ≤ (Nat.digits 10 y).length := by
      by_contra hlt4
      have : y < 10 ^ 3 := lt_of_lt_of_le (Nat.lt_base_pow_length_digits (b := 10) (by omega))
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hpow : 10 ^ 3 ≤ 10 ^ ((Nat.digits 10 y).length - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hlb := leadingDigit_mul_pow_le (b := 10) (by omega : 0 < y)
    have : 8 * 10 ^ 3 ≤ y := le_trans (Nat.mul_le_mul hge hpow) hlb
    omega
  have hE_le : E₂ 10 y ≤ 7 * (7 ^ 2 + 3 * 81) :=
    E₂_ten_le_of_leadingDigit_lt (d₀ := 8) (M := 3) (by omega) (by omega) (by omega) hlead_lt
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hEy_gt := lt_of_isElatedHeight_gt_ten (by omega) (isElatedHeight_succ_iff.mp hy).2.2
  omega

private lemma digitsBE_tail_of_decomp {d x' L : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hx'_len : (Nat.digits 10 x').length = L) :
    (digitsBE 10 (d * 10 ^ L + x')).tail = digitsBE 10 x' := by
  have hx'_lt : x' < 10 ^ L := by
    simpa [hx'_len] using Nat.lt_base_pow_length_digits (b := 10) (m := x') (by omega)
  have hdig := digits_mul_pow_add (b := 10) (x := d) (y := x') (s := L)
    (by omega) (by omega) hx'_lt
  rw [hx'_len, Nat.sub_self, List.replicate_zero, List.append_nil,
    Nat.digits_of_lt 10 d (by omega) (by omega)] at hdig
  simp [digitsBE_def, hdig]

private lemma digitsBE_append_nines {u q : ℕ} (hu : 0 < u) :
    digitsBE 10 (u * 10 ^ q + 9 * repunitShift 0 10 q) = digitsBE 10 u ++ List.replicate q 9 := by
  have hrep : 9 * repunitShift 0 10 q = 10 ^ q - 1 :=
    mul_repunitShift_zero_eq_pow_sub_one (b := 10) (by omega) q
  have hpow : 1 ≤ 10 ^ q := Nat.one_le_pow q 10 (by omega)
  have hlt : 10 ^ q - 1 < 10 ^ q := by omega
  have hdig := digits_mul_pow_add (b := 10) (x := u) (y := 10 ^ q - 1) (s := q)
    (by omega) hu hlt
  rw [digits_pow_sub_one (b := 10) (by omega) q, List.length_replicate,
    Nat.sub_self, List.replicate_zero, List.append_nil] at hdig
  rw [hrep]
  simp [digitsBE_def, hdig]

private lemma filter_append_replicate_nine (L : List ℕ) (q : ℕ) :
    (L ++ List.replicate q 9).filter (· ≠ 9) = L.filter (· ≠ 9) := by
  rw [List.filter_append]
  have hnil : (List.replicate q 9).filter (· ≠ 9) = [] := by
    induction q with
    | zero => rfl
    | succ q _ => simp [List.replicate_succ]
  rw [hnil, List.append_nil]

private lemma minElated_ten_ge13_tail_props {k : ℕ} (hk : 13 ≤ k) :
    ((digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9)).length < 8 ∧
      ((((digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9)).length = 6 ∨
        ((digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9)).length = 7) →
        (digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9) = [3, 7, 8, 8, 8, 8] ∨
        (digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9) = [1, 8, 8, 8, 8, 8] ∨
        (digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9) = [8, 8, 8, 8, 8, 8] ∨
        (digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9) = [8, 8, 8, 8, 8, 8, 8]) := by
  set x := minElated 10 k
  have hx_ht : IsElatedHeight 10 x k := minElated_spec (by omega)
  have hx_gt : 2187 < x := lt_of_isElatedHeight_gt_ten (by omega) hx_ht
  have htail := minElated_tail_pos_and_pairwise (b := 10) (k := k) (by omega) (by omega)
  have hx_bas : IsBasic 10 x := (isBasic_iff 10 x).mpr ⟨by omega, htail.1, htail.2⟩
  rcases isBasic_ten_decomp hx_bas with ⟨x', L, hL1, hx'_fb, hx'_len, _, hx_eq, hEx⟩
  set d := leadingDigit 10 x
  have hd_pos : 1 ≤ d := leadingDigit_pos (b := 10) (by omega)
  have hd_le : d ≤ 9 := Nat.le_sub_one_of_lt (leadingDigit_lt (b := 10) (by omega) (by omega))
  set a := S₂ 10 x'
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hx_s := isElatedHeight_succ_iff.mp hx_ht
  have hEx_gt : 7290 < E₂ 10 x := gt_7290_of_isElatedHeight_ge_12 (by omega) hx_s.2.2
  have ha_gt : 486 < a := by
    rw [hEx] at hEx_gt
    have hdsq : d ^ 2 ≤ 81 := by nlinarith
    nlinarith
  have hle_of_fb : ∀ y', IsFullyBasic 10 y' → S₂ 10 y' = a →
      L ≤ (Nat.digits 10 y').length ∧
        ((Nat.digits 10 y').length = L → x' ≤ y') := by
    intro y' hy'_fb hy'_S
    set M := (Nat.digits 10 y').length
    have hy'_pos : 0 < y' := ((isFullyBasic_iff 10 y').mp hy'_fb).1
    have hM_pos : 1 ≤ M := by
      have hne : Nat.digits 10 y' ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      exact List.length_pos_iff.mpr hne
    have hy'_lt : y' < 10 ^ M := Nat.lt_base_pow_length_digits (b := 10) (by omega)
    set y := d * 10 ^ M + y'
    have hEy : E₂ 10 y = E₂ 10 x := by
      rw [hEx, E₂_mul_pow_add (by omega) hd_pos hy'_lt, E₂_of_lt hd_pos (by omega),
        leadingDigit_of_lt hd_pos (by omega), hy'_S]
      ring
    have hy_gt1 : 1 < y := by
      have h10 : 10 ≤ 10 ^ M :=
        le_trans (by norm_num : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by omega) hM_pos)
      dsimp only [y]; nlinarith
    have hy_ht : IsElatedHeight 10 y (k' + 1) :=
      isElatedHeight_succ_iff.mpr ⟨by omega, by omega, hEy ▸ hx_s.2.2⟩
    have hxy : x ≤ y := minElated_le (by omega) hy_ht
    have hLM : L ≤ M := by
      by_contra hltM
      have hpow : 10 ^ (M + 1) ≤ 10 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : y < (d + 1) * 10 ^ M := by dsimp only [y]; linarith
      have h2 : (d + 1) * 10 ^ M ≤ 10 * 10 ^ M := Nat.mul_le_mul_right _ (by omega)
      have h3 : 10 * 10 ^ M = 10 ^ (M + 1) := by rw [pow_succ']
      have h4 : 10 ^ L ≤ d * 10 ^ L := Nat.le_mul_of_pos_left _ hd_pos
      omega
    refine ⟨hLM, fun hML => ?_⟩
    rw [hx_eq] at hxy
    dsimp only [y] at hxy
    rw [hML] at hxy
    omega
  have hx'_mem : x' ∈ minPreimage 10 a :=
    (mem_minPreimage_iff 10 a x').mpr
      ⟨hx'_fb, rfl, fun v hv hSv => by rw [hx'_len]; exact (hle_of_fb v hv hSv).1⟩
  have hx'_min : ∀ y' ∈ minPreimage 10 a, x' ≤ y' := fun y' hy' => by
    rcases (mem_minPreimage_iff 10 a y').mp hy' with ⟨hy'_fb, hy'_S, hy'_min⟩
    have h1 := (hle_of_fb y' hy'_fb hy'_S).1
    have h2 := hy'_min x' hx'_fb rfl
    exact (hle_of_fb y' hy'_fb hy'_S).2 (by omega)
  have hcor := minPreimage_ten_eq_append ha_gt
  dsimp only at hcor
  set q := (a - 1) / 81 - 6
  set a' := a - 81 * q
  have ha'1 : 486 < a' := by omega
  have ha'2 : a' ≤ 567 := by omega
  have hx'_img : x' ∈ (fun w => w * 10 ^ q + 9 * repunitShift 0 10 q) '' minPreimage 10 a' := by
    rwa [← hcor]
  rcases hx'_img with ⟨u, hu_mem, hu_eq⟩
  have hu_min : ∀ v ∈ minPreimage 10 a', u ≤ v := fun v hv => by
    have hv_img : v * 10 ^ q + 9 * repunitShift 0 10 q ∈ minPreimage 10 a := by
      rw [hcor]; exact ⟨v, hv, rfl⟩
    have hle := hx'_min _ hv_img
    rw [← hu_eq] at hle
    dsimp only at hle
    have hmul : u * 10 ^ q ≤ v * 10 ^ q := by omega
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega) q)
  have hu_pos : 0 < u := ((isFullyBasic_iff 10 u).mp ((mem_minPreimage_iff 10 a' u).mp hu_mem).1).1
  have hfilter_eq :
      (digitsBE 10 x).tail.filter (· ≠ 9) = (digitsBE 10 u).filter (· ≠ 9) := by
    rw [hx_eq, digitsBE_tail_of_decomp hd_pos hd_le hx'_len, ← hu_eq,
      digitsBE_append_nines hu_pos, filter_append_replicate_nine]
  rw [hfilter_eq]
  exact remark733_of_min_minPreimage ha'1 ha'2 hu_mem hu_min

/-! ### Main theorems for Remark on non-leading non-9 digits of $\varepsilon_{k,10}$ -/

private lemma digitsBE_tail_eq_fuel {n : ℕ} (hn : n < 10 ^ 10) :
    (digitsBE 10 n).tail = (digitsFuel 10 10 n).reverse.tail := by
  rw [digitsBE_def, digitsFuel_eq_digits (by omega) hn]

private lemma minElated_ten_tail_filter_lt_eight {k : ℕ} (hk : 1 ≤ k) :
    ((digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9)).length < 8 ∧
      ((((digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9)).length = 6 ∨
        ((digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9)).length = 7) →
        (digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9) = [3, 7, 8, 8, 8, 8] ∨
        (digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9) = [1, 8, 8, 8, 8, 8] ∨
        (digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9) = [8, 8, 8, 8, 8, 8] ∨
        (digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9) = [8, 8, 8, 8, 8, 8, 8]) := by
  by_cases h13 : 13 ≤ k
  · exact minElated_ten_ge13_tail_props h13
  · interval_cases k
    · rw [minElated_ten_1, digitsBE_tail_eq_fuel (by norm_num)]; decide
    · rw [minElated_ten_2, digitsBE_tail_eq_fuel (by norm_num)]; decide
    · rw [minElated_ten_3, digitsBE_tail_eq_fuel (by norm_num)]; decide
    · rw [minElated_ten_4, digitsBE_tail_eq_fuel (by norm_num)]; decide
    · rw [minElated_ten_5, digitsBE_tail_eq_fuel (by norm_num)]; decide
    · rw [minElated_ten_6, digitsBE_tail_eq_fuel (by norm_num)]; decide
    · rw [minElated_ten_7, digitsBE_tail_eq_fuel (by norm_num)]; decide
    · rw [minElated_ten_8, digitsBE_tail_eq_fuel (by norm_num)]; decide
    · rw [minElated_ten_9, digitsBE_tail_eq_fuel (by norm_num)]; decide
    · rw [minElated_ten_10, digitsBE_tail_eq_fuel (by norm_num)]; decide
    · rw [minElated_ten_11, digitsBE_tail_eq_fuel (by norm_num)]; decide
    · rw [minElated_ten_12, digitsBE_tail_eq_fuel (by norm_num)]; decide

/-- For every $k \ge 1$, the number of non-leading non-$9$ digits in the base-$10$ representation
of $\varepsilon_{k,10}$ is strictly less than $8$. -/
theorem minElated_ten_nonLeadingNonTopCount_lt_eight {k : ℕ} (hk : 1 ≤ k) :
    nonLeadingNonTopCount 10 (minElated 10 k) < 8 := by
  rw [nonLeadingNonTopCount_def, List.countP_eq_length_filter]
  exact (minElated_ten_tail_filter_lt_eight hk).1

/-- For every $k \ge 1$, if the number of non-leading non-$9$ digits of $\varepsilon_{k,10}$ is
$6$ or $7$, then those digits form one of the strings `378888`, `188888`, `888888`, or `8888888`.
-/
theorem minElated_ten_nonLeadingNonNine_six_or_seven {k : ℕ} (hk : 1 ≤ k)
    (h : nonLeadingNonTopCount 10 (minElated 10 k) = 6 ∨
      nonLeadingNonTopCount 10 (minElated 10 k) = 7) :
    ((digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9)) = [3, 7, 8, 8, 8, 8] ∨
    ((digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9)) = [1, 8, 8, 8, 8, 8] ∨
    ((digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9)) = [8, 8, 8, 8, 8, 8] ∨
    ((digitsBE 10 (minElated 10 k)).tail.filter (· ≠ 9)) = [8, 8, 8, 8, 8, 8, 8] := by
  rw [nonLeadingNonTopCount_def, List.countP_eq_length_filter] at h
  exact (minElated_ten_tail_filter_lt_eight hk).2 h

end

end Papers.arxiv_2409_09863
