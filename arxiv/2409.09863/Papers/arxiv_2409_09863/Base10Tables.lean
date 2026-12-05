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

public import Papers.arxiv_2409_09863.Table3
import Papers.arxiv_2409_09863.Cycles

/-!
# Base-10 Preimage Table (Table 5), Small Elated Heights (Table 4), and Lemma 19

This module verifies the base-10 computational tables and small-height classification of
Fox–Fox–Grundman–Lynn–Namoijam–Vanderschoot, *Elated Numbers* (`arXiv:2409.09863`), building on
the packed dynamic-programming table `dpFull10` and Corollary 18 from `Table3.lean`:

- Exact minimal shortest-length preimage sets $\mathscr{S}_{2,10}(a)$ for all 11 rows of Table 5,
  together with $\mathscr{S}_{2,10}(678) = \{888999999\}$ and the Corollary 18 example
  $\mathscr{S}_{2,10}(731) = \{6889999999\}$.
- Smallest base-10 elated numbers $\varepsilon_{k,10}$ for all $0 \le k \le 12$ (Table 4) and the
  uniqueness of $8888999999$ among basic base-10 elated numbers of height $12$ strictly below
  $8 \cdot 10^{10}$ (Lemma 19).

All verifications are carried out by structural kernel evaluators under standard Lean axioms.
-/

namespace Papers.arxiv_2409_09863

public section

/-! ### Structural enumerator and Table 5 ($\mathscr{S}_{2,10}(a)$) -/

private lemma ofDigits_pos_of_all_pos {b : ℕ} {L : List ℕ}
    (hne : L ≠ []) (hpos : ∀ d ∈ L, 0 < d) : 0 < Nat.ofDigits b L := by
  cases L with
  | nil => exact absurd rfl hne
  | cons d ds =>
    rw [Nat.ofDigits_cons]
    have hd : 0 < d := hpos d (List.mem_cons_self ..)
    omega

private def ofDigitsBE (b : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d => acc * b + d) 0

private lemma ofDigits_append_aux (b : ℕ) (u v : List ℕ) :
    Nat.ofDigits b (u ++ v) = Nat.ofDigits b u + b ^ u.length * Nat.ofDigits b v := by
  induction u with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, ih, List.length_cons, pow_succ']
    ring

private lemma foldl_ofDigitsBE (b : ℕ) (ds : List ℕ) (acc : ℕ) :
    ds.foldl (fun a d => a * b + d) acc = acc * b ^ ds.length + Nat.ofDigits b ds.reverse := by
  induction ds generalizing acc with
  | nil => simp
  | cons d tl ih =>
    simp only [List.foldl_cons, ih, List.length_cons, List.reverse_cons]
    rw [ofDigits_append_aux, List.length_reverse]
    simp only [Nat.ofDigits_singleton, pow_succ]
    ring

private lemma ofDigitsBE_eq_ofDigits (b : ℕ) (ds : List ℕ) :
    ofDigitsBE b ds = Nat.ofDigits b ds.reverse := by
  simpa [ofDigitsBE] using foldl_ofDigitsBE b ds 0

private def enumNondecrLoop (recCall : ℕ → ℕ → List (List ℕ)) (target : ℕ) :
    ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | rem + 1, d =>
    if Nat.ble (Nat.mul d d) target then
      ((recCall d (Nat.sub target (Nat.mul d d))).map (d :: ·)) ++
        enumNondecrLoop recCall target rem (d + 1)
    else []

private def enumNondecr : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, target => if Nat.beq target 0 then [[]] else []
  | len + 1, minD, target =>
    if Nat.ble (target + 1) (Nat.mul (Nat.mul (len + 1) minD) minD) ||
       Nat.ble (Nat.mul (len + 1) 81 + 1) target then []
    else enumNondecrLoop (enumNondecr len) target (Nat.sub 10 minD) minD

private lemma mem_enumNondecrLoop {recCall : ℕ → ℕ → List (List ℕ)} {target rem lo d : ℕ}
    {tl : List ℕ} (hlo : lo ≤ d) (hhi : d < lo + rem) (hsq : d * d ≤ target)
    (htl : tl ∈ recCall d (target - d * d)) :
    d :: tl ∈ enumNondecrLoop recCall target rem lo := by
  induction rem generalizing lo with
  | zero => omega
  | succ rem ih =>
    have hlo_sq : Nat.ble (Nat.mul lo lo) target = true :=
      Nat.ble_eq.mpr (le_trans (Nat.mul_le_mul hlo hlo) hsq)
    simp only [enumNondecrLoop, hlo_sq, ↓reduceIte, List.mem_append, List.mem_map]
    by_cases heq : d = lo
    · subst heq; exact Or.inl ⟨tl, htl, rfl⟩
    · exact Or.inr (ih (by omega) (by omega))

private lemma sum_sq_bounds {L : List ℕ} {lo hi : ℕ} (h : ∀ d ∈ L, lo ≤ d ∧ d ≤ hi) :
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

private lemma mem_enumNondecr {ds : List ℕ} {len minD target : ℕ}
    (hlen : ds.length = len) (hmem : ∀ d ∈ ds, minD ≤ d ∧ d ≤ 9)
    (hpw : ds.Pairwise (· ≤ ·)) (hsum : (ds.map (· ^ 2)).sum = target) :
    ds ∈ enumNondecr len minD target := by
  induction ds generalizing len minD target with
  | nil =>
    subst hlen
    simp only [List.map_nil, List.sum_nil] at hsum
    subst hsum
    simp [enumNondecr]
  | cons d tl ih =>
    subst hlen
    have hbnd := sum_sq_bounds hmem
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hsum hbnd
    have hprune :
        (Nat.ble (target + 1) (Nat.mul (Nat.mul (tl.length + 1) minD) minD) ||
          Nat.ble (Nat.mul (tl.length + 1) 81 + 1) target) = false := by
      rw [Bool.or_eq_false_iff]
      constructor <;> exact Bool.eq_false_iff.mpr fun h => by
        have h' := Nat.ble_eq.mp h
        simp only [Nat.mul_eq] at h'
        omega
    rw [List.length_cons, enumNondecr]
    simp only [hprune, Bool.false_eq_true, ↓reduceIte]
    have hd := hmem d (List.mem_cons_self ..)
    have hpw_c := List.pairwise_cons.mp hpw
    have htl_mem : ∀ x ∈ tl, d ≤ x ∧ x ≤ 9 := fun x hx =>
      ⟨hpw_c.1 x hx, (hmem x (List.mem_cons_of_mem d hx)).2⟩
    have htl_in := ih (target := target - d * d) rfl htl_mem hpw_c.2 (by rw [← hsum, sq]; omega)
    exact mem_enumNondecrLoop hd.1 (by change d < minD + (10 - minD); omega)
      (by rw [← hsum, sq]; omega) htl_in

private def checkMinPreimage10List (a L : ℕ) (us : List ℕ) : Bool :=
  us.all fun u =>
    decide (u < 10 ^ 10) && isFullyBasicFuel 10 10 u &&
      decide (S₂Fuel 10 10 u = a) && decide ((digitsFuel 10 10 u).length = L)

private lemma minPreimage_ten_eq_of_enum {a L : ℕ} {us : List ℕ}
    (ha_pos : 0 < a) (haM : a ≤ 1216) (hdpL : dpGet dpFull10 a = L)
    (henum : (enumNondecr L 1 a).map (ofDigitsBE 10) = us)
    (hchk : checkMinPreimage10List a L us = true) :
    minPreimage 10 a = {u : ℕ | u ∈ us} := by
  have hall := List.all_eq_true.mp hchk
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hu
    rcases (mem_minPreimage_iff 10 a u).mp hu with ⟨hu_fb, hu_S, hu_min⟩
    have hle1 : L ≤ (Nat.digits 10 u).length := by
      rw [← hdpL, ← hu_S]
      refine dp_le_digits_length dpFull10_ok (by norm_num) (fun x hx => ?_) (by omega)
      have hlt := Nat.digits_lt_base (by omega : 1 < 10) hx
      have hpos := ((isFullyBasic_iff 10 u).mp hu_fb).2.1 x (List.mem_reverse.mpr hx)
      omega
    rcases exists_fullyBasic_of_dp (b := 10) (by omega) (by omega) dpFull10_ok (by norm_num)
      ha_pos haM with ⟨v, hv_fb, hv_S, hv_len⟩
    have hle2 : (Nat.digits 10 u).length ≤ L := by
      rw [← hdpL, ← hv_len]; exact hu_min v hv_fb hv_S
    have hlen_BE : (digitsBE 10 u).length = L := by simp [digitsBE_def]; omega
    rcases (isFullyBasic_iff 10 u).mp hu_fb with ⟨_, hpos, hpw⟩
    have hmem_BE : ∀ d ∈ digitsBE 10 u, 1 ≤ d ∧ d ≤ 9 := fun d hd => by
      have h1 := hpos d hd
      have h2 := Nat.digits_lt_base (by omega : 1 < 10) (List.mem_reverse.mp hd)
      omega
    have hsum_BE : ((digitsBE 10 u).map (· ^ 2)).sum = a := by
      rw [← S₂_eq_sum_digitsBE, hu_S]
    have hin := mem_enumNondecr hlen_BE hmem_BE hpw hsum_BE
    have hmap : ofDigitsBE 10 (digitsBE 10 u) ∈ us := by
      rw [← henum]; exact List.mem_map_of_mem hin
    rwa [ofDigitsBE_eq_ofDigits, digitsBE_def, List.reverse_reverse, Nat.ofDigits_digits] at hmap
  · intro hu
    have hinfo := hall u hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hinfo
    rcases hinfo with ⟨⟨⟨hlt, hfb_b⟩, hS_b⟩, hlen_b⟩
    have hfb : IsFullyBasic 10 u := isFullyBasicFuel_sound (by omega) hlt hfb_b
    have hS : S₂ 10 u = a := by rwa [S₂Fuel_eq (by omega) hlt] at hS_b
    have hlen : (Nat.digits 10 u).length = L := by
      rwa [digitsFuel_eq_digits (by omega) hlt] at hlen_b
    refine (mem_minPreimage_iff 10 a u).mpr ⟨hfb, hS, fun v hv hSv => ?_⟩
    rw [hlen, ← hdpL, ← hSv]
    refine dp_le_digits_length dpFull10_ok (by norm_num) (fun x hx => ?_) (by omega)
    have hlt' := Nat.digits_lt_base (by omega : 1 < 10) hx
    have hpos := ((isFullyBasic_iff 10 v).mp hv).2.1 x (List.mem_reverse.mpr hx)
    omega

private def table5DPs (t : ℕ) : List ℕ :=
  match t with
  | 0 => []
  | t1 + 1 =>
    [487, 488, 529, 534, 543, 546, 549, 557, 561, 564, 567, 678, 718, 799].map
      (dpGet (t1 + 1))

private lemma dpFull10_table5_vals :
    dpGet dpFull10 487 = 7 ∧ dpGet dpFull10 488 = 7 ∧ dpGet dpFull10 529 = 8 ∧
    dpGet dpFull10 534 = 8 ∧ dpGet dpFull10 543 = 8 ∧ dpGet dpFull10 546 = 8 ∧
    dpGet dpFull10 549 = 8 ∧ dpGet dpFull10 557 = 9 ∧ dpGet dpFull10 561 = 9 ∧
    dpGet dpFull10 564 = 9 ∧ dpGet dpFull10 567 = 7 ∧ dpGet dpFull10 678 = 9 ∧
    dpGet dpFull10 718 = 11 ∧ dpGet dpFull10 799 = 12 := by
  have h : table5DPs dpFull10 = [7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 7, 9, 11, 12] := rfl
  have hpos : dpFull10 ≠ 0 := by
    intro h0
    rw [h0] at h
    simp [table5DPs] at h
  obtain ⟨t1, ht1⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  rw [ht1] at h ⊢
  simp only [table5DPs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- Table 5: $\mathscr{S}_{2,10}(487) = \{1999999\}$. -/
theorem minPreimage_ten_487 : minPreimage 10 487 = {1999999} := by
  have h := minPreimage_ten_eq_of_enum (a := 487) (L := 7) (us := [1999999])
    (by omega) (by omega) dpFull10_table5_vals.1 rfl rfl
  rw [h]; ext x; simp

/-- Table 5: $\mathscr{S}_{2,10}(488) = \{6889999\}$. -/
theorem minPreimage_ten_488 : minPreimage 10 488 = {6889999} := by
  have h := minPreimage_ten_eq_of_enum (a := 488) (L := 7) (us := [6889999])
    (by omega) (by omega) dpFull10_table5_vals.2.1 rfl rfl
  rw [h]; ext x; simp

/-- Table 5: $\mathscr{S}_{2,10}(529) = \{88888889\}$. -/
theorem minPreimage_ten_529 : minPreimage 10 529 = {88888889} := by
  have h := minPreimage_ten_eq_of_enum (a := 529) (L := 8) (us := [88888889])
    (by omega) (by omega) dpFull10_table5_vals.2.2.1 rfl rfl
  rw [h]; ext x; simp

/-- Table 5: $\mathscr{S}_{2,10}(534) = \{18899999, 47899999\}$. -/
theorem minPreimage_ten_534 : minPreimage 10 534 = {18899999, 47899999} := by
  have h := minPreimage_ten_eq_of_enum (a := 534) (L := 8) (us := [18899999, 47899999])
    (by omega) (by omega) dpFull10_table5_vals.2.2.2.1 rfl rfl
  rw [h]; ext x; simp

/-- Table 5: $\mathscr{S}_{2,10}(543) = \{57899999\}$. -/
theorem minPreimage_ten_543 : minPreimage 10 543 = {57899999} := by
  have h := minPreimage_ten_eq_of_enum (a := 543) (L := 8) (us := [57899999])
    (by omega) (by omega) dpFull10_table5_vals.2.2.2.2.1 rfl rfl
  rw [h]; ext x; simp

/-- Table 5: $\mathscr{S}_{2,10}(546) = \{88888899\}$. -/
theorem minPreimage_ten_546 : minPreimage 10 546 = {88888899} := by
  have h := minPreimage_ten_eq_of_enum (a := 546) (L := 8) (us := [88888899])
    (by omega) (by omega) dpFull10_table5_vals.2.2.2.2.2.1 rfl rfl
  rw [h]; ext x; simp

/-- Table 5: $\mathscr{S}_{2,10}(549) = \{48899999\}$. -/
theorem minPreimage_ten_549 : minPreimage 10 549 = {48899999} := by
  have h := minPreimage_ten_eq_of_enum (a := 549) (L := 8) (us := [48899999])
    (by omega) (by omega) dpFull10_table5_vals.2.2.2.2.2.2.1 rfl rfl
  rw [h]; ext x; simp

/-- Table 5: $\mathscr{S}_{2,10}(557) = \{378888999, 458889999, 466899999\}$. -/
theorem minPreimage_ten_557 : minPreimage 10 557 = {378888999, 458889999, 466899999} := by
  have h := minPreimage_ten_eq_of_enum (a := 557) (L := 9)
    (us := [378888999, 458889999, 466899999])
    (by omega) (by omega) dpFull10_table5_vals.2.2.2.2.2.2.2.1 rfl rfl
  rw [h]; ext x; simp

/-- Table 5: $\mathscr{S}_{2,10}(561) = \{157999999, 368889999, 377799999, 555999999,
788888888\}$. -/
theorem minPreimage_ten_561 :
    minPreimage 10 561 = {157999999, 368889999, 377799999, 555999999, 788888888} := by
  have h := minPreimage_ten_eq_of_enum (a := 561) (L := 9)
    (us := [157999999, 368889999, 377799999, 555999999, 788888888])
    (by omega) (by omega) dpFull10_table5_vals.2.2.2.2.2.2.2.2.1 rfl rfl
  rw [h]; ext x; simp

/-- Table 5: $\mathscr{S}_{2,10}(564) = \{188888999, 257999999, 478888999, 567799999\}$. -/
theorem minPreimage_ten_564 :
    minPreimage 10 564 = {188888999, 257999999, 478888999, 567799999} := by
  have h := minPreimage_ten_eq_of_enum (a := 564) (L := 9)
    (us := [188888999, 257999999, 478888999, 567799999])
    (by omega) (by omega) dpFull10_table5_vals.2.2.2.2.2.2.2.2.2.1 rfl rfl
  rw [h]; ext x; simp

/-- Table 5: $\mathscr{S}_{2,10}(567) = \{9999999\}$. -/
theorem minPreimage_ten_567 : minPreimage 10 567 = {9999999} := by
  have h := minPreimage_ten_eq_of_enum (a := 567) (L := 7) (us := [9999999])
    (by omega) (by omega) dpFull10_table5_vals.2.2.2.2.2.2.2.2.2.2.1 rfl rfl
  rw [h]; ext x; simp

/-- Minimal preimage set $\mathscr{S}_{2,10}(678) = \{888999999\}$. -/
theorem minPreimage_ten_678 : minPreimage 10 678 = {888999999} := by
  have h := minPreimage_ten_eq_of_enum (a := 678) (L := 9) (us := [888999999])
    (by omega) (by omega) dpFull10_table5_vals.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl
  rw [h]; ext x; simp

/-- Example of Corollary 18: $\mathscr{S}_{2,10}(731) = \{6889999999\}$. -/
theorem minPreimage_ten_731 : minPreimage 10 731 = {6889999999} := by
  have h := minPreimage_ten_eq_append (a := 731) (by omega)
  have hrep : repunitShift 0 10 3 = 111 := by
    simp [repunitShift_zero_succ, repunitShift_zero]
  simpa [minPreimage_ten_488, hrep] using h

/-- **Table 5** of Fox et al.: exact minimal shortest-length preimage sets
$\mathscr{S}_{2,10}(a)$ for all 11 tabulated values of $a$. -/
theorem table5_minPreimage :
    minPreimage 10 487 = {1999999} ∧
    minPreimage 10 488 = {6889999} ∧
    minPreimage 10 529 = {88888889} ∧
    minPreimage 10 534 = {18899999, 47899999} ∧
    minPreimage 10 543 = {57899999} ∧
    minPreimage 10 546 = {88888899} ∧
    minPreimage 10 549 = {48899999} ∧
    minPreimage 10 557 = {378888999, 458889999, 466899999} ∧
    minPreimage 10 561 = {157999999, 368889999, 377799999, 555999999, 788888888} ∧
    minPreimage 10 564 = {188888999, 257999999, 478888999, 567799999} ∧
    minPreimage 10 567 = {9999999} :=
  ⟨minPreimage_ten_487, minPreimage_ten_488, minPreimage_ten_529, minPreimage_ten_534,
   minPreimage_ten_543, minPreimage_ten_546, minPreimage_ten_549, minPreimage_ten_557,
   minPreimage_ten_561, minPreimage_ten_564, minPreimage_ten_567⟩

/-! ### Base-10 height classification up to `7290`, Table 4, and Lemma 19 -/

private def nonOneCycles10 : List ℕ :=
  [298, 46, 208, 136, 26, 80, 512, 150, 33, 54, 205, 58, 445, 228, 144]

private def ht10List : List ℕ :=
  [717, 755, 771, 1139, 1193, 1319, 1391, 1913, 1931]

private def E₂Fast4 (y : ℕ) : ℕ :=
  let d0 := Nat.mod y 10
  let q1 := Nat.div y 10
  if Nat.beq q1 0 then Nat.mul d0 (Nat.mul d0 d0)
  else
    let d1 := Nat.mod q1 10
    let q2 := Nat.div q1 10
    if Nat.beq q2 0 then Nat.mul d1 (Nat.add (Nat.mul d0 d0) (Nat.mul d1 d1))
    else
      let d2 := Nat.mod q2 10
      let q3 := Nat.div q2 10
      if Nat.beq q3 0 then
        Nat.mul d2 (Nat.add (Nat.add (Nat.mul d0 d0) (Nat.mul d1 d1)) (Nat.mul d2 d2))
      else
        Nat.mul q3
          (Nat.add (Nat.add (Nat.add (Nat.mul d0 d0) (Nat.mul d1 d1)) (Nat.mul d2 d2))
            (Nat.mul q3 q3))

private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private lemma E₂Fast4_eq {y : ℕ} (hy : y < 10 ^ 4) : E₂Fast4 y = E₂ 10 y := by
  unfold E₂Fast4
  dsimp only
  simp only [nat_div_eq, nat_mod_eq, Nat.mul_eq, Nat.add_eq]
  split_ifs with h1 h2 h3
  · have hq1 : y / 10 = 0 := Nat.beq_eq.mp h1
    rcases Nat.eq_zero_or_pos y with rfl | hy0
    · simp
    · have hlt : y < 10 := by omega
      have hmod : y % 10 = y := Nat.mod_eq_of_lt hlt
      rw [E₂_of_lt hy0 hlt, hmod]
      ring
  · have hq1 : y / 10 ≠ 0 := fun h => h1 (Nat.beq_eq.mpr h)
    have hq2 : y / 10 / 10 = 0 := Nat.beq_eq.mp h2
    have hdig : Nat.digits 10 y = [y % 10, (y / 10) % 10] := by
      rw [Nat.digits_def' (by omega) (by omega),
        Nat.digits_of_lt 10 (y / 10) hq1 (by omega)]
      simp [Nat.mod_eq_of_lt (by omega : y / 10 < 10)]
    simp only [E₂_def, leadingDigit_def, S₂_def, hdig, List.getLastD, List.getLast_cons_cons,
      List.getLast_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  · have hq1 : y / 10 ≠ 0 := fun h => h1 (Nat.beq_eq.mpr h)
    have hq2 : y / 10 / 10 ≠ 0 := fun h => h2 (Nat.beq_eq.mpr h)
    have hq3 : y / 10 / 10 / 10 = 0 := Nat.beq_eq.mp h3
    have hdig : Nat.digits 10 y = [y % 10, (y / 10) % 10, (y / 10 / 10) % 10] := by
      rw [Nat.digits_def' (by omega) (by omega),
        Nat.digits_def' (by omega) (by omega : 0 < y / 10),
        Nat.digits_of_lt 10 (y / 10 / 10) hq2 (by omega)]
      simp [Nat.mod_eq_of_lt (by omega : y / 10 / 10 < 10)]
    simp only [E₂_def, leadingDigit_def, S₂_def, hdig, List.getLastD, List.getLast_cons_cons,
      List.getLast_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  · have hq1 : y / 10 ≠ 0 := fun h => h1 (Nat.beq_eq.mpr h)
    have hq2 : y / 10 / 10 ≠ 0 := fun h => h2 (Nat.beq_eq.mpr h)
    have hq3 : y / 10 / 10 / 10 ≠ 0 := fun h => h3 (Nat.beq_eq.mpr h)
    have hdig : Nat.digits 10 y =
        [y % 10, (y / 10) % 10, (y / 10 / 10) % 10, y / 10 / 10 / 10] := by
      rw [Nat.digits_def' (by omega) (by omega),
        Nat.digits_def' (by omega) (by omega : 0 < y / 10),
        Nat.digits_def' (by omega) (by omega : 0 < y / 10 / 10),
        Nat.digits_of_lt 10 (y / 10 / 10 / 10) hq3 (by omega)]
    simp only [E₂_def, leadingDigit_def, S₂_def, hdig, List.getLastD, List.getLast_cons_cons,
      List.getLast_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring

private def isNonOneCycle10 (y : ℕ) : Bool :=
  if Nat.ble y 144 then
    if Nat.ble y 54 then
      if Nat.ble y 33 then Nat.beq y 26 || Nat.beq y 33
      else Nat.beq y 46 || Nat.beq y 54
    else
      if Nat.ble y 80 then Nat.beq y 58 || Nat.beq y 80
      else Nat.beq y 136 || Nat.beq y 144
  else if Nat.ble 513 y then false
  else if Nat.ble y 228 then
    if Nat.ble y 205 then Nat.beq y 150 || Nat.beq y 205
    else Nat.beq y 208 || Nat.beq y 228
  else
    Nat.beq y 298 || Nat.beq y 445 || Nat.beq y 512

private lemma isNonOneCycle10_sound {y : ℕ} (h : isNonOneCycle10 y = true) :
    y ∈ nonOneCycles10 := by
  unfold isNonOneCycle10 at h
  simp only [nonOneCycles10, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs at h
  all_goals simp only [Bool.or_eq_true, Nat.beq_eq] at h
  all_goals omega

private def isHt10 (y : ℕ) : Bool :=
  Nat.beq y 717 || Nat.beq y 755 || Nat.beq y 771 || Nat.beq y 1139 || Nat.beq y 1193 ||
  Nat.beq y 1319 || Nat.beq y 1391 || Nat.beq y 1913 || Nat.beq y 1931

private lemma isHt10_iff {y : ℕ} : isHt10 y = true ↔ y ∈ ht10List := by
  simp only [isHt10, ht10List, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, List.not_mem_nil,
    or_false]
  omega

private def table4Min : ℕ → ℕ
  | 0 => 1
  | 1 => 10
  | 2 => 13
  | 3 => 51
  | 4 => 67
  | 5 => 97
  | 6 => 668
  | 7 => 77
  | 8 => 746
  | 9 => 92
  | 10 => 717
  | _ => 0

private lemma nonOneCycles10_closed :
    (∀ c ∈ nonOneCycles10, c ≠ 1) ∧ (∀ c ∈ nonOneCycles10, E₂ 10 c ∈ nonOneCycles10) := by
  have h : nonOneCycles10.all (fun c =>
      decide (c ≠ 1) && decide (c < 10 ^ 4) && isNonOneCycle10 (E₂Fast4 c)) = true := rfl
  have hall := List.all_eq_true.mp h
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have h1 := hall c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1
  · have h1 := hall c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have hmem : E₂Fast4 c ∈ nonOneCycles10 := isNonOneCycle10_sound h1.2
    rwa [E₂Fast4_eq h1.1.2] at hmem

private lemma not_isElated_of_mem_nonOneCycles10 {c : ℕ} (hc : c ∈ nonOneCycles10) :
    ¬ IsElated 10 c := by
  intro hel
  rcases (isElated_iff 10 c).mp hel with ⟨_, m, hm⟩
  have hstay : ∀ k : ℕ, (E₂ 10)^[k] c ∈ nonOneCycles10 := by
    intro k
    induction k with
    | zero => exact hc
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact nonOneCycles10_closed.2 _ ih
  exact nonOneCycles10_closed.1 _ (hm ▸ hstay m) rfl

private def classifyHeight10 : ℕ → ℕ → Option (Option ℕ)
  | _, 0 => some none
  | 0, y =>
    if Nat.beq y 1 then some (some 0) else if isNonOneCycle10 y then some none else none
  | fuel + 1, y =>
    if Nat.beq y 1 then some (some 0)
    else if isNonOneCycle10 y then some none
    else match classifyHeight10 fuel (E₂Fast4 y) with
      | some (some k) => some (some (k + 1))
      | some none => some none
      | none => none

private lemma classifyHeight10_some_sound {fuel y k : ℕ} (hy0 : 0 < y) (hy : y < 10 ^ 4)
    (h : classifyHeight10 fuel y = some (some k)) : IsElatedHeight 10 y k := by
  induction fuel generalizing y k with
  | zero =>
    cases y with
    | zero => omega
    | succ y' =>
      simp only [classifyHeight10] at h
      split_ifs at h with h1 h2
      · have hy1 : y' + 1 = 1 := Nat.beq_eq.mp h1
        simp only [Option.some.injEq] at h
        subst h
        exact isElatedHeight_zero_iff.mpr hy1
      · simp at h
  | succ fuel ih =>
    cases y with
    | zero => omega
    | succ y' =>
      simp only [classifyHeight10] at h
      split_ifs at h with h1 h2
      · have hy1 : y' + 1 = 1 := Nat.beq_eq.mp h1
        simp only [Option.some.injEq] at h
        subst h
        exact isElatedHeight_zero_iff.mpr hy1
      · simp at h
      · have hne : y' + 1 ≠ 1 := fun heq => h1 (Nat.beq_eq.mpr heq)
        rw [E₂Fast4_eq hy] at h
        cases hc : classifyHeight10 fuel (E₂ 10 (y' + 1)) with
        | none => rw [hc] at h; simp at h
        | some r =>
          cases r with
          | none => rw [hc] at h; simp at h
          | some k' =>
            rw [hc] at h
            simp only [Option.some.injEq] at h
            subst h
            exact isElatedHeight_succ_iff.mpr
              ⟨hy0, hne, ih (E₂_pos hy0) (E₂_lt_pow_four (by omega) hy) hc⟩

private lemma classifyHeight10_none_sound {fuel y : ℕ} (hy : y < 10 ^ 4)
    (h : classifyHeight10 fuel y = some none) : ¬ IsElated 10 y := by
  induction fuel generalizing y with
  | zero =>
    cases y with
    | zero => intro hel; have := ((isElated_iff 10 0).mp hel).1; omega
    | succ y' =>
      simp only [classifyHeight10] at h
      split_ifs at h with h1 h2
      · simp at h
      · exact not_isElated_of_mem_nonOneCycles10 (isNonOneCycle10_sound h2)
  | succ fuel ih =>
    cases y with
    | zero => intro hel; have := ((isElated_iff 10 0).mp hel).1; omega
    | succ y' =>
      simp only [classifyHeight10] at h
      split_ifs at h with h1 h2
      · simp at h
      · exact not_isElated_of_mem_nonOneCycles10 (isNonOneCycle10_sound h2)
      · have hne : y' + 1 ≠ 1 := fun heq => h1 (Nat.beq_eq.mpr heq)
        rw [E₂Fast4_eq hy] at h
        cases hc : classifyHeight10 fuel (E₂ 10 (y' + 1)) with
        | none => rw [hc] at h; simp at h
        | some r =>
          cases r with
          | some k' => rw [hc] at h; simp at h
          | none =>
            have hnot := ih (E₂_lt_pow_four (by omega) hy) hc
            intro hel
            rcases (isElated_iff 10 (y' + 1)).mp hel with ⟨hpos, m, hm⟩
            cases m with
            | zero => simp only [Function.iterate_zero, id_eq] at hm; exact hne hm
            | succ m =>
              rw [Function.iterate_succ_apply] at hm
              exact hnot ((isElated_iff 10 _).mpr ⟨E₂_pos hpos, m, hm⟩)

private lemma isElatedHeight_unique {b a k₁ k₂ : ℕ}
    (h1 : IsElatedHeight b a k₁) (h2 : IsElatedHeight b a k₂) : k₁ = k₂ := by
  rcases (isElatedHeight_iff b a k₁).mp h1 with ⟨_, hm1, hmin1⟩
  rcases (isElatedHeight_iff b a k₂).mp h2 with ⟨_, hm2, hmin2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmin2 k₁ hlt hm1
  · exact hmin1 k₂ hgt hm2

private def checkSmall10 (y : ℕ) : Bool :=
  match classifyHeight10 25 y with
  | none => false
  | some none => true
  | some (some k) =>
    Nat.ble k 10 && Nat.ble (table4Min k) y &&
      (if Nat.beq k 10 && Nat.ble y 2044 then isHt10 y else true)

private lemma checkSmall10_chunk0 : allPow2 checkSmall10 2188 8 1 = true := rfl
private lemma checkSmall10_chunk1 : allPow2 checkSmall10 2188 8 257 = true := rfl
private lemma checkSmall10_chunk2 : allPow2 checkSmall10 2188 8 513 = true := rfl
private lemma checkSmall10_chunk3 : allPow2 checkSmall10 2188 8 769 = true := rfl
private lemma checkSmall10_chunk4 : allPow2 checkSmall10 2188 8 1025 = true := rfl
private lemma checkSmall10_chunk5 : allPow2 checkSmall10 2188 8 1281 = true := rfl
private lemma checkSmall10_chunk6 : allPow2 checkSmall10 2188 8 1537 = true := rfl
private lemma checkSmall10_chunk7 : allPow2 checkSmall10 2188 8 1793 = true := rfl
private lemma checkSmall10_chunk8 : allPow2 checkSmall10 2188 8 2049 = true := rfl

private lemma checkSmall10_sound {y : ℕ} (hy0 : 0 < y) (hy : y ≤ 2187) :
    checkSmall10 y = true := by
  by_cases h1 : y < 257
  · exact allPow2_sound checkSmall10_chunk0 (by omega) (by omega) (by omega)
  · by_cases h2 : y < 513
    · exact allPow2_sound checkSmall10_chunk1 (by omega) (by omega) (by omega)
    · by_cases h3 : y < 769
      · exact allPow2_sound checkSmall10_chunk2 (by omega) (by omega) (by omega)
      · by_cases h4 : y < 1025
        · exact allPow2_sound checkSmall10_chunk3 (by omega) (by omega) (by omega)
        · by_cases h5 : y < 1281
          · exact allPow2_sound checkSmall10_chunk4 (by omega) (by omega) (by omega)
          · by_cases h6 : y < 1537
            · exact allPow2_sound checkSmall10_chunk5 (by omega) (by omega) (by omega)
            · by_cases h7 : y < 1793
              · exact allPow2_sound checkSmall10_chunk6 (by omega) (by omega) (by omega)
              · by_cases h8 : y < 2049
                · exact allPow2_sound checkSmall10_chunk7 (by omega) (by omega) (by omega)
                · exact allPow2_sound checkSmall10_chunk8 (by omega) (by omega) (by omega)

private lemma small10_height_props {y k : ℕ} (hy_le : y ≤ 2187)
    (h : IsElatedHeight 10 y k) :
    k ≤ 10 ∧ table4Min k ≤ y ∧ (k = 10 → y ≤ 2044 → y ∈ ht10List) := by
  have hy0 : 0 < y := ((isElatedHeight_iff 10 y k).mp h).1
  have hchk := checkSmall10_sound hy0 hy_le
  unfold checkSmall10 at hchk
  cases hc : classifyHeight10 25 y with
  | none => rw [hc] at hchk; exact absurd hchk Bool.false_ne_true
  | some r =>
    cases r with
    | none =>
      exact absurd (isElated_of_isElatedHeight h) (classifyHeight10_none_sound (by omega) hc)
    | some k' =>
      have heq : k = k' := isElatedHeight_unique h (classifyHeight10_some_sound hy0 (by omega) hc)
      subst heq
      rw [hc] at hchk
      simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
      refine ⟨hchk.1.1, hchk.1.2, fun hk10 h2044 => ?_⟩
      have h3 := hchk.2
      have hcond : Nat.beq 10 10 = true ∧ y ≤ 2044 := ⟨rfl, h2044⟩
      rw [hk10] at h3
      simp only [hcond] at h3
      exact isHt10_iff.mp h3

/-- Any base-10 elated number of exact height at least $11$ is strictly greater than $2187$. -/
theorem lt_of_isElatedHeight_gt_ten {y k : ℕ} (hk : 11 ≤ k) (h : IsElatedHeight 10 y k) :
    2187 < y := by
  by_contra hle
  have := (small10_height_props (by omega) h).1
  omega

private lemma minElated_ten_small {k w : ℕ} (hw : table4Min k = w)
    (hw_le : w ≤ 2187) (hw_pos : 0 < w)
    (hcl : classifyHeight10 25 w = some (some k)) : minElated 10 k = w := by
  apply minElated_eq_of (by omega) (classifyHeight10_some_sound hw_pos (by omega) hcl)
  intro n hn
  by_cases hle : n ≤ 2187
  · rw [← hw]; exact (small10_height_props hle hn).2.1
  · omega

/-- Table 4: $\varepsilon_{0,10} = 1$. -/
theorem minElated_ten_0 : minElated 10 0 = 1 := minElated_zero (by omega)

/-- Table 4: $\varepsilon_{1,10} = 10$. -/
theorem minElated_ten_1 : minElated 10 1 = 10 := minElated_one (by omega)

/-- Table 4: $\varepsilon_{2,10} = 13$. -/
theorem minElated_ten_2 : minElated 10 2 = 13 :=
  minElated_ten_small rfl (by omega) (by omega) rfl

/-- Table 4: $\varepsilon_{3,10} = 51$. -/
theorem minElated_ten_3 : minElated 10 3 = 51 :=
  minElated_ten_small rfl (by omega) (by omega) rfl

/-- Table 4: $\varepsilon_{4,10} = 67$. -/
theorem minElated_ten_4 : minElated 10 4 = 67 :=
  minElated_ten_small rfl (by omega) (by omega) rfl

/-- Table 4: $\varepsilon_{5,10} = 97$. -/
theorem minElated_ten_5 : minElated 10 5 = 97 :=
  minElated_ten_small rfl (by omega) (by omega) rfl

/-- Table 4: $\varepsilon_{6,10} = 668$. -/
theorem minElated_ten_6 : minElated 10 6 = 668 :=
  minElated_ten_small rfl (by omega) (by omega) rfl

/-- Table 4: $\varepsilon_{7,10} = 77$. -/
theorem minElated_ten_7 : minElated 10 7 = 77 :=
  minElated_ten_small rfl (by omega) (by omega) rfl

/-- Table 4: $\varepsilon_{8,10} = 746$. -/
theorem minElated_ten_8 : minElated 10 8 = 746 :=
  minElated_ten_small rfl (by omega) (by omega) rfl

/-- Table 4: $\varepsilon_{9,10} = 92$. -/
theorem minElated_ten_9 : minElated 10 9 = 92 :=
  minElated_ten_small rfl (by omega) (by omega) rfl

/-- Table 4: $\varepsilon_{10,10} = 717$. -/
theorem minElated_ten_10 : minElated 10 10 = 717 :=
  minElated_ten_small rfl (by omega) (by omega) rfl

private def checkTuple4 : ℕ → Bool
  | 0 => true
  | d3 + 1 => checkA (d3 + 1) 10 && checkTuple4 d3
where
  checkA (d3 : ℕ) : ℕ → Bool
    | 0 => true
    | n + 1 => checkB d3 n (10 - n) n && checkA d3 n
  checkB (d3 a : ℕ) : ℕ → ℕ → Bool
    | 0, _ => true
    | rem + 1, b => checkC d3 a b (10 - b) b && checkB d3 a rem (b + 1)
  checkC (d3 a b : ℕ) : ℕ → ℕ → Bool
    | 0, _ => true
    | rem + 1, c =>
      (if isHt10 (Nat.mul d3 (Nat.add (Nat.add (Nat.add (Nat.mul d3 d3) (Nat.mul a a))
            (Nat.mul b b)) (Nat.mul c c))) then
        Nat.beq d3 5 && Nat.beq a 3 && Nat.beq b 6 && Nat.beq c 9
      else true) && checkC d3 a b rem (c + 1)

private lemma checkTuple4_ok : checkTuple4 7 = true := rfl

private lemma checkTuple4_sound {d3 a b c : ℕ}
    (hd3 : 1 ≤ d3) (hd3_le : d3 ≤ 7) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 9)
    (hmem : d3 * (d3 * d3 + a * a + b * b + c * c) ∈ ht10List) :
    d3 = 5 ∧ a = 3 ∧ b = 6 ∧ c = 9 := by
  have hC : ∀ rem lo, lo ≤ c → c < lo + rem → checkTuple4.checkC d3 a b rem lo = true →
      d3 = 5 ∧ a = 3 ∧ b = 6 ∧ c = 9 := by
    intro rem
    induction rem with
    | zero => intro _ _ _; omega
    | succ rem ih =>
      intro lo hlo hhi hchk
      simp only [checkTuple4.checkC, Bool.and_eq_true] at hchk
      by_cases heq : c = lo
      · subst heq
        have h1 := hchk.1
        have hht : isHt10 (Nat.mul d3 (Nat.add (Nat.add (Nat.add (Nat.mul d3 d3) (Nat.mul a a))
            (Nat.mul b b)) (Nat.mul c c))) = true := by
          exact isHt10_iff.mpr hmem
        simp only [hht, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at h1
        exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
      · exact ih (lo + 1) (by omega) (by omega) hchk.2
  have hB : ∀ rem lo, lo ≤ b → b < lo + rem → checkTuple4.checkB d3 a rem lo = true →
      checkTuple4.checkC d3 a b (10 - b) b = true := by
    intro rem
    induction rem with
    | zero => intro _ _ _; omega
    | succ rem ih =>
      intro lo hlo hhi hchk
      simp only [checkTuple4.checkB, Bool.and_eq_true] at hchk
      by_cases heq : b = lo
      · subst heq; exact hchk.1
      · exact ih (lo + 1) (by omega) (by omega) hchk.2
  have hA : ∀ m, a < m → checkTuple4.checkA d3 m = true →
      checkTuple4.checkB d3 a (10 - a) a = true := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro ham hchk
      simp only [checkTuple4.checkA, Bool.and_eq_true] at hchk
      by_cases heq : a = m
      · subst heq; exact hchk.1
      · exact ih (by omega) hchk.2
  have hD : ∀ m, 1 ≤ d3 → d3 ≤ m → checkTuple4 m = true →
      checkTuple4.checkA d3 10 = true := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro _ hdm hchk
      simp only [checkTuple4, Bool.and_eq_true] at hchk
      by_cases heq : d3 = m + 1
      · subst heq; exact hchk.1
      · exact ih (by omega) (by omega) hchk.2
  have ha := hD 7 hd3 hd3_le checkTuple4_ok
  have hb := hA 10 (by omega) ha
  have hc' := hB (10 - a) a hab (by omega) hb
  exact hC (10 - b) b hbc (by omega) hc'

private lemma sort3_exists (x y z : ℕ) :
    ∃ a b c, a ≤ b ∧ b ≤ c ∧ a * a + b * b + c * c = x * x + y * y + z * z ∧
      ((x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
       (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
       (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a)) := by
  by_cases hxy : x ≤ y
  · by_cases hyz : y ≤ z
    · exact ⟨x, y, z, hxy, hyz, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · by_cases hxz : x ≤ z
      · exact ⟨x, z, y, hxz, by omega, by ring, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · exact ⟨z, x, y, by omega, hxy, by ring,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
  · by_cases hxz : x ≤ z
    · exact ⟨y, x, z, by omega, hxz, by ring, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
    · by_cases hyz : y ≤ z
      · exact ⟨y, z, x, hyz, by omega, by ring,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
      · exact ⟨z, y, x, by omega, by omega, by ring,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩

private lemma E₂_ten_four_digits {y : ℕ} (hlo : 1000 ≤ y) (hhi : y < 10000) :
    E₂ 10 y =
      (y / 1000) *
        ((y / 1000) * (y / 1000) + ((y / 100) % 10) * ((y / 100) % 10) +
         ((y / 10) % 10) * ((y / 10) % 10) + (y % 10) * (y % 10)) := by
  rw [← E₂Fast4_eq hhi]
  unfold E₂Fast4
  dsimp only
  simp only [nat_div_eq, nat_mod_eq, Nat.mul_eq, Nat.add_eq]
  have hd2 : y / 10 / 10 = y / 100 := by omega
  have hd3 : y / 100 / 10 = y / 1000 := by omega
  have hq1 : Nat.beq (y / 10) 0 = false :=
    Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega
  have hq2 : Nat.beq (y / 100) 0 = false :=
    Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega
  have hq3 : Nat.beq (y / 1000) 0 = false :=
    Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega
  simp only [hd2, hd3, hq1, hq2, hq3, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma height11_le_7290_mem {y : ℕ} (hy_le : y ≤ 7290) (h : IsElatedHeight 10 y 11) :
    y = 5369 ∨ y = 5396 ∨ y = 5639 ∨ y = 5693 ∨ y = 5936 ∨ y = 5963 := by
  have hy_gt : 2187 < y := lt_of_isElatedHeight_gt_ten (by omega) h
  have hE := E₂_ten_four_digits (by omega : 1000 ≤ y) (by omega : y < 10000)
  set d3 := y / 1000
  set d2 := (y / 100) % 10
  set d1 := (y / 10) % 10
  set d0 := y % 10
  have hd3_ge : 1 ≤ d3 := by omega
  have hd3_le : d3 ≤ 7 := by omega
  have hd2_le : d2 ≤ 9 := by omega
  have hd1_le : d1 ≤ 9 := by omega
  have hd0_le : d0 ≤ 9 := by omega
  have hE_le : E₂ 10 y ≤ 2044 := by
    rw [hE]
    have hsq3 : d3 * d3 ≤ 49 := by nlinarith
    have hsq2 : d2 * d2 ≤ 81 := by nlinarith
    have hsq1 : d1 * d1 ≤ 81 := by nlinarith
    have hsq0 : d0 * d0 ≤ 81 := by nlinarith
    nlinarith
  have hEy_ht : IsElatedHeight 10 (E₂ 10 y) 10 := (isElatedHeight_succ_iff.mp h).2.2
  have hmem : E₂ 10 y ∈ ht10List :=
    (small10_height_props (by omega) hEy_ht).2.2 rfl hE_le
  rcases sort3_exists d2 d1 d0 with ⟨a, b, c, hab, hbc, hsq_eq, hperm⟩
  have hc_le : c ≤ 9 := by
    rcases hperm with ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩ |
      ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩ | ⟨rfl, _, _⟩ <;> omega
  have hmem' : d3 * (d3 * d3 + a * a + b * b + c * c) ∈ ht10List := by
    have : d3 * (d3 * d3 + a * a + b * b + c * c) = E₂ 10 y := by rw [hE]; congr 1; linarith
    rwa [this]
  rcases checkTuple4_sound hd3_ge hd3_le hab hbc hc_le hmem' with ⟨hd3_5, rfl, rfl, rfl⟩
  have hy_eq : y = d3 * 1000 + d2 * 100 + d1 * 10 + d0 := by omega
  rcases hperm with ⟨h2, h1, h0⟩ | ⟨h2, h1, h0⟩ | ⟨h2, h1, h0⟩ |
    ⟨h2, h1, h0⟩ | ⟨h2, h1, h0⟩ | ⟨h2, h1, h0⟩ <;> omega

/-- Table 4: $\varepsilon_{11,10} = 5369$. -/
theorem minElated_ten_11 : minElated 10 11 = 5369 := by
  have hE : E₂ 10 5369 = 755 := by
    rw [← E₂Fast4_eq (by norm_num)]; rfl
  have h755 : IsElatedHeight 10 755 10 :=
    classifyHeight10_some_sound (by omega) (by norm_num) (rfl : classifyHeight10 25 755 = _)
  have h5369 : IsElatedHeight 10 5369 11 :=
    isElatedHeight_succ_iff.mpr ⟨by omega, by omega, hE ▸ h755⟩
  apply minElated_eq_of (by omega) h5369
  intro n hn
  by_cases hle : n ≤ 7290
  · rcases height11_le_7290_mem hle hn with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · omega

/-- $8888999999$ has exact base-10 elated height $12$. -/
theorem isElatedHeight_ten_8888999999 : IsElatedHeight 10 8888999999 12 := by
  have hE1 : E₂ 10 8888999999 = 5936 := by
    rw [← E₂Fuel_eq (fuel := 10) (by omega) (by norm_num)]; rfl
  have hE2 : E₂ 10 5936 = 755 := by
    rw [← E₂Fast4_eq (by norm_num)]; rfl
  have h755 : IsElatedHeight 10 755 10 :=
    classifyHeight10_some_sound (by omega) (by norm_num) (rfl : classifyHeight10 25 755 = _)
  have h5936 : IsElatedHeight 10 5936 11 :=
    isElatedHeight_succ_iff.mpr ⟨by omega, by omega, hE2 ▸ h755⟩
  exact isElatedHeight_succ_iff.mpr ⟨by omega, by omega, hE1 ▸ h5936⟩

/-- **Lemma 19** of Fox et al.: any basic base-10 elated number of height $12$ strictly less than
$8 \cdot 10^{10}$ equals $8888999999$. -/
theorem eq_8888999999_of_isBasic_height_12 {x : ℕ}
    (hbas : IsBasic 10 x) (hht : IsElatedHeight 10 x 12) (hlt : x < 8 * 10 ^ 10) :
    x = 8888999999 := by
  rcases (isBasic_iff 10 x).mp hbas with ⟨hx10, hT_pos, hT_pw⟩
  have hx0 : 0 < x := by omega
  set d := leadingDigit 10 x
  set T := (digitsBE 10 x).tail
  have hD : digitsBE 10 x = d :: T := by
    dsimp only [d, T]
    rw [leadingDigit_eq_headD_digitsBE]
    cases h : digitsBE 10 x with
    | nil =>
      exfalso
      have : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      simp only [digitsBE_def, List.reverse_eq_nil_iff] at h
      exact this h
    | cons a tl => rfl
  have hT_ne : T ≠ [] := by
    intro hnil
    have hlen1 : (Nat.digits 10 x).length = 1 := by
      have : (digitsBE 10 x).length = 1 := by rw [hD, hnil]; rfl
      simpa [digitsBE_def] using this
    have : x < 10 ^ 1 := by rw [← hlen1]; exact Nat.lt_base_pow_length_digits (by omega)
    omega
  have hT_lt : ∀ t ∈ T, t < 10 := fun t ht =>
    Nat.digits_lt_base (by omega) (List.mem_reverse.mp
      (by rw [← digitsBE_def, hD]; exact List.mem_cons_of_mem d ht))
  set x' := Nat.ofDigits 10 T.reverse
  have hx'_dig : Nat.digits 10 x' = T.reverse :=
    Nat.digits_ofDigits 10 (by omega) T.reverse (fun t ht => hT_lt t (List.mem_reverse.mp ht))
      (fun hne => by
        have := hT_pos _ (List.mem_reverse.mp (List.getLast_mem hne))
        omega)
  have hx'_pos : 0 < x' :=
    ofDigits_pos_of_all_pos (by simp [hT_ne])
      (fun t ht => hT_pos t (List.mem_reverse.mp ht))
  have hx'_fb : IsFullyBasic 10 x' := (isFullyBasic_iff 10 x').mpr
    ⟨hx'_pos, by simpa [digitsBE_def, hx'_dig] using hT_pos,
      by simpa [digitsBE_def, hx'_dig] using hT_pw⟩
  set L := T.length
  have hx'_len : (Nat.digits 10 x').length = L := by simp [hx'_dig, L]
  have hx_eq : x = d * 10 ^ L + x' := by
    have hrev : Nat.digits 10 x = T.reverse ++ [d] := by
      have := congrArg List.reverse hD; simpa [digitsBE_def] using this
    calc x = Nat.ofDigits 10 (T.reverse ++ [d]) := by rw [← hrev, Nat.ofDigits_digits]
      _ = x' + 10 ^ T.reverse.length * Nat.ofDigits 10 [d] := ofDigits_append_aux 10 T.reverse [d]
      _ = d * 10 ^ L + x' := by simp [x', L]; ring
  have hd_pos : 1 ≤ d := leadingDigit_pos (b := 10) hx0
  have hd_le : d ≤ 9 := Nat.le_sub_one_of_lt (leadingDigit_lt (b := 10) (by omega) hx0)
  have hL_le10 : L ≤ 10 := by
    by_contra h11
    have hpow : 10 ^ 11 ≤ 10 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    have hdx : 10 ^ L ≤ x := by rw [hx_eq]; nlinarith
    have : 8 * 10 ^ 10 < 10 ^ 11 := by norm_num
    omega
  have hL_le9 : 8 ≤ d → L ≤ 9 := fun hd8 => by
    by_contra h10
    have hpow : 10 ^ 10 ≤ 10 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    have hdx : 8 * 10 ^ 10 ≤ x := by rw [hx_eq]; nlinarith
    omega
  set a := S₂ 10 x'
  have ha_pos : 0 < a := S₂_pos hx'_pos
  have ha_le : a ≤ L * 81 := by
    have hbd := (sum_sq_bounds (L := Nat.digits 10 x') (lo := 1) (hi := 9) (fun t ht => by
      have h1 := hT_pos t (by simpa [hx'_dig] using ht)
      have h2 := hT_lt t (by simpa [hx'_dig] using ht)
      omega)).2
    have ha_eq : a = ((Nat.digits 10 x').map (· ^ 2)).sum := S₂_def 10 x'
    rw [ha_eq, ← hx'_len]
    omega
  have hEx : E₂ 10 x = d * (d ^ 2 + a) := by
    have hx'_lt : x' < 10 ^ L := by
      simpa [hx'_len] using Nat.lt_base_pow_length_digits (b := 10) (m := x') (by omega)
    rw [hx_eq, E₂_mul_pow_add (by omega) hd_pos hx'_lt, E₂_of_lt hd_pos (by omega),
      leadingDigit_of_lt hd_pos (by omega)]
    ring
  have hEx_le : E₂ 10 x ≤ 7290 := by
    rw [hEx]
    by_cases hd8 : 8 ≤ d
    · have := hL_le9 hd8
      have hdsq : d ^ 2 ≤ 81 := by nlinarith
      nlinarith
    · have hdsq : d ^ 2 ≤ 49 := by nlinarith
      nlinarith
  have hEx_ht : IsElatedHeight 10 (E₂ 10 x) 11 := (isElatedHeight_succ_iff.mp hht).2.2
  have hdp_bound : a ≤ 1216 → dpGet dpFull10 a ≤ L := fun haM => by
    rw [← hx'_len]
    refine dp_le_digits_length dpFull10_ok (by norm_num) (fun t ht => ?_) haM
    have h1 := hT_pos t (by simpa [hx'_dig] using ht)
    have h2 := hT_lt t (by simpa [hx'_dig] using ht)
    omega
  have hcases : d = 8 ∧ a = 678 := by
    have hmem := height11_le_7290_mem hEx_le hEx_ht
    rw [hEx] at hmem
    have h718 := dpFull10_table5_vals.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h799 := dpFull10_table5_vals.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hmul_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
      omega
    rcases hmul_cases with hd | hd | hd | hd | hd | hd | hd | hd | hd
    all_goals rw [hd] at hmem
    all_goals rcases hmem with h | h | h | h | h | h
    all_goals try omega
    · have ha718 : a = 718 := by omega
      have hbd := hdp_bound (by omega)
      rw [ha718, h718] at hbd
      omega
    · have ha799 : a = 799 := by omega
      have hbd := hdp_bound (by omega)
      rw [ha799, h799] at hbd
      omega
  rcases hcases with ⟨hd8, ha678⟩
  have hL9 : L = 9 := by
    have h1 := hL_le9 (by omega)
    have h2 := hdp_bound (by omega)
    rw [ha678, dpFull10_table5_vals.2.2.2.2.2.2.2.2.2.2.2.1] at h2
    omega
  have hx'_mem : x' ∈ minPreimage 10 678 := by
    refine (mem_minPreimage_iff 10 678 x').mpr ⟨hx'_fb, ha678, fun v hv hSv => ?_⟩
    rw [hx'_len, hL9, ← dpFull10_table5_vals.2.2.2.2.2.2.2.2.2.2.2.1, ← hSv]
    refine dp_le_digits_length dpFull10_ok (by norm_num) (fun t ht => ?_) (by omega)
    have h1 := ((isFullyBasic_iff 10 v).mp hv).2.1 t (List.mem_reverse.mpr ht)
    have h2 := Nat.digits_lt_base (by omega : 1 < 10) ht
    omega
  rw [minPreimage_ten_678, Set.mem_singleton_iff] at hx'_mem
  rw [hx_eq, hd8, hL9, hx'_mem]
  norm_num

/-- **Lemma 19** (`↔` form): $x$ is a basic base-10 elated number of height $12$ strictly less
than $8 \cdot 10^{10}$ if and only if $x = 8888999999$. -/
theorem isBasic_height_12_lt_iff {x : ℕ} :
    (IsBasic 10 x ∧ IsElatedHeight 10 x 12 ∧ x < 8 * 10 ^ 10) ↔ x = 8888999999 := by
  constructor
  · rintro ⟨hbas, hht, hlt⟩
    exact eq_8888999999_of_isBasic_height_12 hbas hht hlt
  · rintro rfl
    refine ⟨?_, isElatedHeight_ten_8888999999, by norm_num⟩
    have hfb : IsFullyBasic 10 8888999999 :=
      isFullyBasicFuel_sound (b := 10) (fuel := 10) (by omega) (by norm_num) rfl
    rcases (isFullyBasic_iff 10 8888999999).mp hfb with ⟨_, hpos, hpw⟩
    refine (isBasic_iff 10 8888999999).mpr ⟨by omega, ?_, ?_⟩
    · intro d hd
      exact hpos d (List.mem_of_mem_tail hd)
    · cases h : digitsBE 10 8888999999 with
      | nil => simp
      | cons a tl => rw [h] at hpw; exact (List.pairwise_cons.mp hpw).2

/-- Table 4: $\varepsilon_{12,10} = 8888999999$. -/
theorem minElated_ten_12 : minElated 10 12 = 8888999999 := by
  set m := minElated 10 12
  have hm_ht : IsElatedHeight 10 m 12 := minElated_spec (by omega)
  have hm_le : m ≤ 8888999999 := minElated_le (by omega) isElatedHeight_ten_8888999999
  have hm_gt10 : 10 < m := by
    have := lt_of_isElatedHeight_gt_ten (by omega) hm_ht
    omega
  have htail := minElated_tail_pos_and_pairwise (b := 10) (k := 12) (by omega) (by omega)
  have hm_bas : IsBasic 10 m := (isBasic_iff 10 m).mpr ⟨hm_gt10, htail.1, htail.2⟩
  exact eq_8888999999_of_isBasic_height_12 hm_bas hm_ht (by omega)

/-- **Table 4** of Fox et al.: exact values of the smallest base-10 elated numbers
$\varepsilon_{k,10}$ for all $0 \le k \le 12$. -/
theorem table4_minElated_ten :
    minElated 10 0 = 1 ∧
    minElated 10 1 = 10 ∧
    minElated 10 2 = 13 ∧
    minElated 10 3 = 51 ∧
    minElated 10 4 = 67 ∧
    minElated 10 5 = 97 ∧
    minElated 10 6 = 668 ∧
    minElated 10 7 = 77 ∧
    minElated 10 8 = 746 ∧
    minElated 10 9 = 92 ∧
    minElated 10 10 = 717 ∧
    minElated 10 11 = 5369 ∧
    minElated 10 12 = 8888999999 :=
  ⟨minElated_ten_0, minElated_ten_1, minElated_ten_2, minElated_ten_3, minElated_ten_4,
   minElated_ten_5, minElated_ten_6, minElated_ten_7, minElated_ten_8, minElated_ten_9,
   minElated_ten_10, minElated_ten_11, minElated_ten_12⟩

end

end Papers.arxiv_2409_09863
