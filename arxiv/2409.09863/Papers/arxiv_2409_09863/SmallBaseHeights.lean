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
import Papers.arxiv_2409_09863.Base10Tables
import Papers.arxiv_2409_09863.Table3

/-!
# Small-Base Elated Heights (Table 2) and Base-2/Base-3 Happy Height Equality

This module verifies every entry of Table 2 (smallest $b$-elated numbers $\varepsilon_{k,b}$ of
small heights for bases $2 \le b \le 10$) and proves the remark that $\varepsilon_{k,b}$ coincides
with the smallest $b$-happy number of height $k$ for bases $b \in \{2, 3\}$ and all $k \ge 0$, from
Fox–Fox–Grundman–Lynn–Namoijam–Vanderschoot, *Elated Numbers* (`arXiv:2409.09863`).

All verifications are carried out by structural kernel evaluators under standard Lean axioms.
-/

namespace Papers.arxiv_2409_09863

public section

/-! ### Fast structural $E_{2,b}$ evaluator and exact bounded height checker -/

private def E₂FastLoop (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, n, acc =>
    let d := Nat.mod n b
    let q := Nat.div n b
    let acc' := Nat.add acc (Nat.mul d d)
    if Nat.beq q 0 then Nat.mul d acc'
    else E₂FastLoop b fuel q acc'

private def E₂Fast (b fuel n : ℕ) : ℕ :=
  E₂FastLoop b fuel n 0

private lemma E₂FastLoop_eq {b fuel n acc : ℕ} (hb : 2 ≤ b) (hn0 : 0 < n) (hn : n < b ^ fuel) :
    E₂FastLoop b fuel n acc = leadingDigit b n * (acc + S₂ b n) := by
  induction fuel generalizing n acc with
  | zero => simp only [pow_zero] at hn; omega
  | succ fuel ih =>
    unfold E₂FastLoop
    dsimp only
    have hdiv : Nat.div n b = n / b := rfl
    have hmod : Nat.mod n b = n % b := rfl
    rw [hdiv, hmod]
    split_ifs with hq
    · have hq0 : n / b = 0 := Nat.beq_eq.mp hq
      have hlt : n < b := by
        by_contra hge
        have : 1 ≤ n / b := Nat.div_pos (by omega) (by omega)
        omega
      have hmn : n % b = n := Nat.mod_eq_of_lt hlt
      rw [hmn, leadingDigit_of_lt hn0 hlt, S₂_of_lt hn0 hlt]
      simp only [Nat.add_eq, Nat.mul_eq, sq]
    · have hq_ne : n / b ≠ 0 := fun h => hq (Nat.beq_eq.mpr h)
      have hq_pos : 0 < n / b := Nat.pos_of_ne_zero hq_ne
      have hq_lt : n / b < b ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
        exact hn
      rw [ih hq_pos hq_lt]
      have hdig : Nat.digits b n = (n % b) :: Nat.digits b (n / b) :=
        Nat.digits_def' (by omega) hn0
      have hne_q : Nat.digits b (n / b) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hq_ne
      have hlead : leadingDigit b n = leadingDigit b (n / b) := by
        rw [leadingDigit_def, leadingDigit_def, hdig]
        cases h : Nat.digits b (n / b) with
        | nil => exact absurd h hne_q
        | cons x xs => rfl
      have hS : S₂ b n = (n % b) ^ 2 + S₂ b (n / b) := by
        rw [S₂_def, S₂_def, hdig, List.map_cons, List.sum_cons]
      rw [hlead, hS]
      simp only [Nat.add_eq, Nat.mul_eq, sq]
      ring

private lemma E₂Fast_eq {b fuel n : ℕ} (hb : 2 ≤ b) (hn0 : 0 < n) (hn : n < b ^ fuel) :
    E₂Fast b fuel n = E₂ b n := by
  rw [E₂Fast, E₂FastLoop_eq hb hn0 hn, zero_add, E₂_def]

private lemma list_sum_sq_le_mul_local {L : List ℕ} {M : ℕ} (hM : ∀ d ∈ L, d ≤ M) :
    (L.map (· ^ 2)).sum ≤ L.length * M ^ 2 := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hd : d ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (hM d (by simp)) 2
    have hds := ih (fun x hx => hM x (by simp [hx]))
    nlinarith

private lemma E₂_lt_pow_five {b y : ℕ} (hb : 4 ≤ b) (hy : y < b ^ 5) : E₂ b y < b ^ 5 := by
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp only [E₂_zero]; exact pow_pos (by omega) 5
  · have hlen : (Nat.digits b y).length ≤ 5 :=
      (Nat.digits_length_le_iff (by omega) y).mpr hy
    have hlead : leadingDigit b y ≤ b - 1 := by
      have := leadingDigit_lt (b := b) (by omega) hy0; omega
    have hS : S₂ b y ≤ 5 * (b - 1) ^ 2 := by
      rw [S₂_def]
      refine le_trans (list_sum_sq_le_mul_local fun d hd => ?_) (Nat.mul_le_mul_right _ hlen)
      have := Nat.digits_lt_base (by omega : 1 < b) hd; omega
    have hE : E₂ b y ≤ 5 * (b - 1) ^ 3 := by
      rw [E₂_def]
      have := Nat.mul_le_mul hlead hS
      calc leadingDigit b y * S₂ b y ≤ (b - 1) * (5 * (b - 1) ^ 2) := this
        _ = 5 * (b - 1) ^ 3 := by ring
    have h1 : (b - 1) ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : 5 * b ^ 3 < 16 * b ^ 3 := by
      have : 0 < b ^ 3 := pow_pos (by omega) 3; omega
    have h3 : 16 * b ^ 3 ≤ b ^ 2 * b ^ 3 :=
      Nat.mul_le_mul_right _ (by nlinarith : 16 ≤ b ^ 2)
    have h4 : b ^ 2 * b ^ 3 = b ^ 5 := by ring
    omega

private def exactHeightLe (b fuel : ℕ) : ℕ → ℕ → Option ℕ
  | 0, y => if Nat.beq y 1 then some 0 else none
  | steps + 1, y =>
    if Nat.beq y 1 then some 0
    else match exactHeightLe b fuel steps (E₂Fast b fuel y) with
      | none => none
      | some k => some (k + 1)

private lemma exactHeightLe_some_sound {b steps y k : ℕ} (hb : 4 ≤ b) (hy0 : 0 < y)
    (hy : y < b ^ 5) (h : exactHeightLe b 5 steps y = some k) : IsElatedHeight b y k := by
  induction steps generalizing y k with
  | zero =>
    unfold exactHeightLe at h
    split_ifs at h with h1
    simp only [Option.some.injEq] at h
    subst h
    exact isElatedHeight_zero_iff.mpr (Nat.beq_eq.mp h1)
  | succ steps ih =>
    unfold exactHeightLe at h
    split_ifs at h with h1
    · simp only [Option.some.injEq] at h
      subst h
      exact isElatedHeight_zero_iff.mpr (Nat.beq_eq.mp h1)
    · have hne1 : y ≠ 1 := fun heq => h1 (Nat.beq_eq.mpr heq)
      rw [E₂Fast_eq (by omega) hy0 hy] at h
      cases hc : exactHeightLe b 5 steps (E₂ b y) with
      | none => rw [hc] at h; simp at h
      | some k' =>
        rw [hc] at h
        simp only [Option.some.injEq] at h
        subst h
        exact isElatedHeight_succ_iff.mpr
          ⟨hy0, hne1, ih (E₂_pos hy0) (E₂_lt_pow_five hb hy) hc⟩

private lemma exactHeightLe_complete {b steps y k : ℕ} (hb : 4 ≤ b) (hy : y < b ^ 5)
    (hk : k ≤ steps) (h : IsElatedHeight b y k) : exactHeightLe b 5 steps y = some k := by
  induction steps generalizing y k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    have hy1 : y = 1 := isElatedHeight_zero_iff.mp h
    subst hy1; rfl
  | succ steps ih =>
    cases k with
    | zero =>
      have hy1 : y = 1 := isElatedHeight_zero_iff.mp h
      subst hy1; rfl
    | succ k' =>
      rcases isElatedHeight_succ_iff.mp h with ⟨hy0, hne1, hEy⟩
      unfold exactHeightLe
      have hbeq : Nat.beq y 1 = false :=
        Bool.eq_false_iff.mpr fun h1 => hne1 (Nat.beq_eq.mp h1)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [E₂Fast_eq (by omega) hy0 hy, ih (E₂_lt_pow_five hb hy) (by omega) hEy]

private def checkBaseRow (b maxK : ℕ) (minFn : ℕ → ℕ) (ys : List ℕ) (y : ℕ) : Bool :=
  match exactHeightLe b 5 maxK y with
  | none => true
  | some k => Nat.ble (minFn k) y && (if Nat.beq k maxK then ys.elem y else true)

private lemma baseRow_props {b maxK B : ℕ} {minFn : ℕ → ℕ} {ys : List ℕ}
    (hb : 4 ≤ b) (hB : B < b ^ 5)
    (hall : ∀ y, 1 ≤ y → y ≤ B → checkBaseRow b maxK minFn ys y = true)
    {y k : ℕ} (hy : y ≤ B) (hk : k ≤ maxK) (h : IsElatedHeight b y k) :
    minFn k ≤ y ∧ (k = maxK → y ∈ ys) := by
  have hy0 : 0 < y := ((isElatedHeight_iff b y k).mp h).1
  have hchk := hall y hy0 hy
  unfold checkBaseRow at hchk
  rw [exactHeightLe_complete hb (by omega) hk h] at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  refine ⟨hchk.1, fun hkeq => ?_⟩
  have h2 := hchk.2
  simp only [hkeq, Nat.beq_refl, ↓reduceIte] at h2
  exact List.elem_iff.mp h2

private lemma minElated_small_of_row {b maxK B k w : ℕ} {minFn : ℕ → ℕ} {ys : List ℕ}
    (hb : 4 ≤ b) (hB : B < b ^ 5)
    (hall : ∀ y, 1 ≤ y → y ≤ B → checkBaseRow b maxK minFn ys y = true)
    (hk : k ≤ maxK) (hw : minFn k = w) (hw0 : 0 < w) (hwB : w ≤ B)
    (hcl : exactHeightLe b 5 maxK w = some k) : minElated b k = w := by
  apply minElated_eq_of (by omega) (exactHeightLe_some_sound hb hw0 (by omega) hcl)
  intro n hn
  by_cases hle : n ≤ B
  · rw [← hw]; exact (baseRow_props hb hB hall hle hk hn).1
  · omega

/-! ### Unified deficit enumerator for large Table 2 entries -/

private def ofDigitsBE (b : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d => Nat.add (Nat.mul acc b) d) 0

private lemma ofDigits_append_local (b : ℕ) (u v : List ℕ) :
    Nat.ofDigits b (u ++ v) = Nat.ofDigits b u + b ^ u.length * Nat.ofDigits b v := by
  induction u with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, ih, List.length_cons, pow_succ']; ring

private lemma foldl_ofDigitsBE_local (b : ℕ) (ds : List ℕ) (acc : ℕ) :
    ds.foldl (fun a d => Nat.add (Nat.mul a b) d) acc =
      acc * b ^ ds.length + Nat.ofDigits b ds.reverse := by
  induction ds generalizing acc with
  | nil => simp
  | cons d tl ih =>
    simp only [List.foldl_cons, Nat.add_eq, Nat.mul_eq] at *
    rw [ih, List.length_cons, List.reverse_cons, ofDigits_append_local, List.length_reverse]
    simp only [Nat.ofDigits_singleton, pow_succ]
    ring

private lemma ofDigitsBE_eq_ofDigits (b : ℕ) (ds : List ℕ) :
    ofDigitsBE b ds = Nat.ofDigits b ds.reverse := by
  simpa [ofDigitsBE] using foldl_ofDigitsBE_local b ds 0

private def enumDeficitLoop (b topSq : ℕ) (recCall : ℕ → ℕ → List (List ℕ)) (defRem : ℕ) :
    ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | rem + 1, d =>
    let w := Nat.sub topSq (Nat.mul d d)
    (if Nat.ble w defRem then
      (recCall d (Nat.sub defRem w)).map (d :: ·)
    else []) ++ enumDeficitLoop b topSq recCall defRem rem (d + 1)

private def enumDeficit (b : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | _, _, 0 => [[]]
  | _, 0, _ + 1 => []
  | minD, maxCnt + 1, defRem + 1 =>
    let top := Nat.sub b 1
    let topSq := Nat.mul top top
    enumDeficitLoop b topSq (fun d r => enumDeficit b d maxCnt r) (defRem + 1)
      (Nat.sub top minD) minD

private lemma mem_enumDeficitLoop {b topSq defRem rem lo d : ℕ}
    {recCall : ℕ → ℕ → List (List ℕ)} {tl : List ℕ}
    (hlo : lo ≤ d) (hhi : d < lo + rem) (hw : topSq - d * d ≤ defRem)
    (htl : tl ∈ recCall d (defRem - (topSq - d * d))) :
    d :: tl ∈ enumDeficitLoop b topSq recCall defRem rem lo := by
  induction rem generalizing lo with
  | zero => omega
  | succ rem ih =>
    unfold enumDeficitLoop
    rw [List.mem_append]
    by_cases heq : d = lo
    · subst heq
      left
      have hble : Nat.ble (Nat.sub topSq (Nat.mul d d)) defRem = true := Nat.ble_eq.mpr hw
      simp only [hble, ↓reduceIte, List.mem_map]
      exact ⟨tl, htl, rfl⟩
    · right; exact ih (by omega) (by omega)

private lemma mem_enumDeficit {b : ℕ} (hb : 3 ≤ b) {P : List ℕ} {minD maxCnt defRem : ℕ}
    (hcnt : P.length ≤ maxCnt) (hmem : ∀ d ∈ P, minD ≤ d ∧ d ≤ b - 2)
    (hpw : P.Pairwise (· ≤ ·))
    (hsum : (P.map (fun d => (b - 1) ^ 2 - d ^ 2)).sum = defRem) :
    P ∈ enumDeficit b minD maxCnt defRem := by
  induction P generalizing minD maxCnt defRem with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hsum
    subst hsum; simp [enumDeficit]
  | cons d tl ih =>
    have hd := hmem d (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have hd_lt : d < b - 1 := by omega
    have hsq_lt : d ^ 2 < (b - 1) ^ 2 := Nat.pow_lt_pow_left hd_lt (by omega)
    have hdef_pos : 0 < defRem := by
      simp only [List.map_cons, List.sum_cons] at hsum; omega
    obtain ⟨r', rfl⟩ : ∃ r', defRem = r' + 1 := ⟨defRem - 1, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', maxCnt = c' + 1 := ⟨maxCnt - 1, by simp at hcnt; omega⟩
    unfold enumDeficit
    dsimp only
    have htop : Nat.sub b 1 = b - 1 := rfl
    have htopSq : Nat.mul (b - 1) (b - 1) = (b - 1) ^ 2 := by rw [sq]; rfl
    rw [htop, htopSq]
    have hhi : d < minD + Nat.sub (b - 1) minD := by change d < minD + ((b - 1) - minD); omega
    apply mem_enumDeficitLoop hd.1 hhi
    · simp only [List.map_cons, List.sum_cons] at hsum
      have : d * d = d ^ 2 := by rw [sq]
      omega
    · apply ih (by simp at hcnt; omega)
      · intro x hx
        exact ⟨hpw'.1 x hx, (hmem x (List.mem_cons_of_mem d hx)).2⟩
      · exact hpw'.2
      · simp only [List.map_cons, List.sum_cons] at hsum
        have : d * d = d ^ 2 := by rw [sq]
        omega

private lemma split_top_digits {L : List ℕ} {top : ℕ}
    (hle : ∀ d ∈ L, d ≤ top) (hpw : L.Pairwise (· ≤ ·)) :
    ∃ P : List ℕ, (∀ d ∈ P, d < top) ∧ P.Pairwise (· ≤ ·) ∧
      L = P ++ List.replicate (L.length - P.length) top := by
  induction L with
  | nil => exact ⟨[], by simp, List.Pairwise.nil, rfl⟩
  | cons d tl ih =>
    have hd := hle d (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    by_cases hlt : d < top
    · rcases ih (fun x hx => hle x (List.mem_cons_of_mem d hx)) hpw'.2 with ⟨P, hPlt, hPpw, hPeq⟩
      refine ⟨d :: P, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hlt
        · exact hPlt x hx'
      · rw [List.pairwise_cons]
        refine ⟨fun x hx => hpw'.1 x (by rw [hPeq]; exact List.mem_append_left _ hx), hPpw⟩
      · simp only [List.cons_append, List.length_cons, Nat.succ_sub_succ_eq_sub]
        exact congrArg (d :: ·) hPeq
    · have hdeq : d = top := by omega
      subst hdeq
      have hall : ∀ x ∈ d :: tl, x = d := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · rfl
        · have h1 := hpw'.1 x hx'
          have h2 := hle x (List.mem_cons_of_mem d hx')
          omega
      refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp only [List.nil_append, List.length_nil, Nat.sub_zero]
      exact (List.eq_replicate_iff.mpr ⟨rfl, hall⟩)

private lemma sum_sq_deficit_identity {P : List ℕ} {top : ℕ} (hP : ∀ d ∈ P, d ≤ top) :
    (P.map (fun d => top ^ 2 - d ^ 2)).sum + (P.map (· ^ 2)).sum = P.length * top ^ 2 := by
  induction P with
  | nil => simp
  | cons d tl ih =>
    have hd : d ^ 2 ≤ top ^ 2 := Nat.pow_le_pow_left (hP d (List.mem_cons_self ..)) 2
    have htl := ih (fun x hx => hP x (List.mem_cons_of_mem d hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul, one_mul]
    omega

private def checkTailCandidates (b N d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, m, a =>
    let top := Nat.sub b 1
    let topSq := Nat.mul top top
    let ok :=
      if Nat.ble a (Nat.mul m topSq) then
        (enumDeficit b 1 m (Nat.sub (Nat.mul m topSq) a)).all fun P =>
          Nat.ble N (ofDigitsBE b (d :: (P ++ List.replicate (Nat.sub m P.length) top)))
      else true
    ok && checkTailCandidates b N d rem (m + 1) a

private def checkLeadingDigits (b N L d₀ y : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, d =>
    let ok :=
      if Nat.beq (Nat.mod y d) 0 then
        let q := Nat.div y d
        let dSq := Nat.mul d d
        if Nat.ble (dSq + 1) q then
          let a := Nat.sub q dSq
          let maxM := if Nat.ble d d₀ then Nat.sub L 1 else Nat.sub L 2
          checkTailCandidates b N d maxM 1 a
        else true
      else true
    ok && checkLeadingDigits b N L d₀ y rem (d + 1)

private def noSmallerBasic (b N L d₀ : ℕ) (ys : List ℕ) : Bool :=
  ys.all fun y => checkLeadingDigits b N L d₀ y (Nat.sub b 1) 1

private lemma checkTailCandidates_sound {b N d rem lo m a : ℕ} {P : List ℕ}
    (h : checkTailCandidates b N d rem lo a = true)
    (hlo : lo ≤ m) (hhi : m < lo + rem)
    (ha : a ≤ m * (b - 1) ^ 2)
    (hP : P ∈ enumDeficit b 1 m (m * (b - 1) ^ 2 - a)) :
    N ≤ ofDigitsBE b (d :: (P ++ List.replicate (m - P.length) (b - 1))) := by
  induction rem generalizing lo with
  | zero => omega
  | succ rem ih =>
    unfold checkTailCandidates at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : m = lo
    · subst heq
      have h1 := h.1
      have htopSq : Nat.mul (Nat.sub b 1) (Nat.sub b 1) = (b - 1) ^ 2 := by rw [sq]; rfl
      have hble : Nat.ble a (Nat.mul m (Nat.mul (Nat.sub b 1) (Nat.sub b 1))) = true := by
        rw [htopSq]; exact Nat.ble_eq.mpr ha
      simp only [hble, ↓reduceIte, List.all_eq_true, Nat.ble_eq] at h1
      have hP' :
          P ∈ enumDeficit b 1 m
            (Nat.sub (Nat.mul m (Nat.mul (Nat.sub b 1) (Nat.sub b 1))) a) := by
        rw [htopSq]; exact hP
      exact h1 P hP'
    · exact ih h.2 (by omega) (by omega)

private lemma checkLeadingDigits_sound {b N L d₀ y rem lo d m a : ℕ} {P : List ℕ}
    (h : checkLeadingDigits b N L d₀ y rem lo = true)
    (hlo_pos : 1 ≤ lo) (hlo : lo ≤ d) (hhi : d < lo + rem)
    (hy : y = d * (d ^ 2 + a)) (ha0 : 0 < a)
    (hm1 : 1 ≤ m) (hm_hi : m ≤ if d ≤ d₀ then L - 1 else L - 2)
    (ha : a ≤ m * (b - 1) ^ 2)
    (hP : P ∈ enumDeficit b 1 m (m * (b - 1) ^ 2 - a)) :
    N ≤ ofDigitsBE b (d :: (P ++ List.replicate (m - P.length) (b - 1))) := by
  induction rem generalizing lo with
  | zero => omega
  | succ rem ih =>
    unfold checkLeadingDigits at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : d = lo
    · subst heq
      have h1 := h.1
      have hd_pos : 0 < d := by omega
      have hmod0 : Nat.beq (Nat.mod y d) 0 = true := by
        rw [Nat.beq_eq]; change y % d = 0; rw [hy]; exact Nat.mul_mod_right d _
      have hq : Nat.div y d = d ^ 2 + a := by
        change y / d = d ^ 2 + a; rw [hy, Nat.mul_div_right _ hd_pos]
      have hdSq : Nat.mul d d = d ^ 2 := by rw [sq]; rfl
      have hble1 : Nat.ble (Nat.mul d d + 1) (Nat.div y d) = true := by
        rw [hq, hdSq]; exact Nat.ble_eq.mpr (by omega)
      simp only [hmod0, ↓reduceIte, hble1] at h1
      have ha_eq : Nat.sub (Nat.div y d) (Nat.mul d d) = a := by
        rw [hq, hdSq]; change (d ^ 2 + a) - d ^ 2 = a; omega
      have hmaxM : (if Nat.ble d d₀ then Nat.sub L 1 else Nat.sub L 2) =
          (if d ≤ d₀ then L - 1 else L - 2) := by
        by_cases hdd : d ≤ d₀
        · simp [Nat.ble_eq.mpr hdd, hdd]
        · have hbf : Nat.ble d d₀ = false :=
            Bool.eq_false_iff.mpr fun hc => hdd (Nat.ble_eq.mp hc)
          simp [hbf, hdd]
      rw [ha_eq, hmaxM] at h1
      exact checkTailCandidates_sound h1 hm1 (by omega) ha hP
    · exact ih h.2 (by omega) (by omega) (by omega)

private lemma minElated_large_of_cert {b maxK B N L d₀ : ℕ} {minFn : ℕ → ℕ} {ys : List ℕ}
    (hb : 4 ≤ b) (hB : B < b ^ 5) (hmaxK : 1 ≤ maxK)
    (hall : ∀ y, 1 ≤ y → y ≤ B → checkBaseRow b maxK minFn ys y = true)
    (hL : 2 ≤ L) (hd₀_lt : d₀ < b)
    (hN_pos : 1 < N) (hN_lt : N < (d₀ + 1) * b ^ (L - 1))
    (hN_pow : N < b ^ 20)
    (hbound1 : d₀ * (d₀ ^ 2 + (L - 1) * (b - 1) ^ 2) ≤ B)
    (hbound2 : (b - 1) * ((L - 1) * (b - 1) ^ 2) ≤ B)
    (hys_gt : ∀ y ∈ ys, (b - 1) ^ 3 < y)
    (hEN_lt : E₂Fast b 20 N < b ^ 5)
    (hEN_ht : exactHeightLe b 5 maxK (E₂Fast b 20 N) = some maxK)
    (hcert : noSmallerBasic b N L d₀ ys = true) :
    minElated b (maxK + 1) = N := by
  have hEN_eq : E₂Fast b 20 N = E₂ b N := E₂Fast_eq (by omega) (by omega) hN_pow
  have hN_ht : IsElatedHeight b N (maxK + 1) := by
    refine isElatedHeight_succ_iff.mpr ⟨by omega, by omega, ?_⟩
    rw [← hEN_eq]
    exact exactHeightLe_some_sound hb (by rw [hEN_eq]; exact E₂_pos (by omega)) hEN_lt hEN_ht
  refine le_antisymm (minElated_le (by omega) hN_ht) ?_
  set x := minElated b (maxK + 1)
  have hx_ht : IsElatedHeight b x (maxK + 1) := minElated_spec (by omega)
  have hx_s := isElatedHeight_succ_iff.mp hx_ht
  have hx0 : 0 < x := hx_s.1
  by_contra hlt; push Not at hlt
  set d := leadingDigit b x
  set T := (digitsBE b x).tail
  have hD : digitsBE b x = d :: T := by
    dsimp only [d, T]
    rw [leadingDigit_eq_headD_digitsBE]
    cases h : digitsBE b x with
    | nil =>
      exfalso
      have hne : Nat.digits b x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      simp only [digitsBE_def, List.reverse_eq_nil_iff] at h
      exact hne h
    | cons a tl => rfl
  have hd_pos : 1 ≤ d := leadingDigit_pos (b := b) hx0
  have hd_lt : d < b := leadingDigit_lt (b := b) (by omega) hx0
  have hT_lt : ∀ t ∈ T, t < b := fun t ht =>
    Nat.digits_lt_base (by omega) (List.mem_reverse.mp
      (by rw [← digitsBE_def, hD]; exact List.mem_cons_of_mem d ht))
  have htail := minElated_tail_pos_and_pairwise (b := b) (k := maxK + 1) (by omega) (by omega)
  have hT_pos : ∀ t ∈ T, 0 < t := htail.1
  have hT_pw : T.Pairwise (· ≤ ·) := htail.2
  set m := T.length
  have hx_eq : x = d * b ^ m + Nat.ofDigits b T.reverse := by
    have hrev : Nat.digits b x = T.reverse ++ [d] := by
      have := congrArg List.reverse hD; simpa [digitsBE_def] using this
    calc x = Nat.ofDigits b (T.reverse ++ [d]) := by rw [← hrev, Nat.ofDigits_digits]
      _ = Nat.ofDigits b T.reverse + b ^ T.reverse.length * Nat.ofDigits b [d] :=
          ofDigits_append_local b T.reverse [d]
      _ = d * b ^ m + Nat.ofDigits b T.reverse := by simp [m]; ring
  have hm_bound : m ≤ if d ≤ d₀ then L - 1 else L - 2 := by
    split_ifs with hdd
    · by_contra hmgt
      have hpow : b ^ L ≤ b ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : b ^ L ≤ x := by
        rw [hx_eq]
        exact le_trans hpow (le_trans (Nat.le_mul_of_pos_left _ hd_pos) (Nat.le_add_right _ _))
      have h2 : (d₀ + 1) * b ^ (L - 1) ≤ b * b ^ (L - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : b * b ^ (L - 1) = b ^ L := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    · by_contra hmgt
      have hpow : b ^ (L - 1) ≤ b ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : (d₀ + 1) * b ^ (L - 1) ≤ d * b ^ m := Nat.mul_le_mul (by omega) hpow
      omega
  set a := (T.map (· ^ 2)).sum
  have ha_le : a ≤ m * (b - 1) ^ 2 := by
    simpa [a, m] using list_sum_sq_le_mul_local (L := T) (M := b - 1)
      (fun t ht => by have := hT_lt t ht; omega)
  have hEx : E₂ b x = d * (d ^ 2 + a) := by
    have hS : S₂ b x = d ^ 2 + a := by
      rw [S₂_eq_sum_digitsBE, hD]; simp [a]
    rw [E₂_def, hS]
  have hEx_le : E₂ b x ≤ B := by
    rw [hEx]
    by_cases hdd : d ≤ d₀
    · have hm' : m ≤ L - 1 := by simpa [hdd] using hm_bound
      have hdsq : d ^ 2 ≤ d₀ ^ 2 := Nat.pow_le_pow_left hdd 2
      have ha' : a ≤ (L - 1) * (b - 1) ^ 2 :=
        le_trans ha_le (Nat.mul_le_mul_right _ hm')
      exact le_trans (Nat.mul_le_mul hdd (Nat.add_le_add hdsq ha')) hbound1
    · have hm' : m ≤ L - 2 := by simpa [hdd] using hm_bound
      have hd_le : d ≤ b - 1 := by omega
      have hdsq : d ^ 2 ≤ (b - 1) ^ 2 := Nat.pow_le_pow_left hd_le 2
      have ha' : a ≤ (L - 2) * (b - 1) ^ 2 :=
        le_trans ha_le (Nat.mul_le_mul_right _ hm')
      have hsum : d ^ 2 + a ≤ (L - 1) * (b - 1) ^ 2 := by
        have hsplit : (L - 1) * (b - 1) ^ 2 = (b - 1) ^ 2 + (L - 2) * (b - 1) ^ 2 := by
          have : L - 1 = 1 + (L - 2) := by omega
          rw [this, add_mul, one_mul]
        omega
      exact le_trans (Nat.mul_le_mul hd_le hsum) hbound2
  have hEx_mem : E₂ b x ∈ ys :=
    (baseRow_props hb hB hall hEx_le le_rfl hx_s.2.2).2 rfl
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hTnil : T = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ha0 : a = 0 := by simp [a, hTnil]
    have hEx_cube : E₂ b x = d ^ 3 := by rw [hEx, ha0]; ring
    have hle : d ^ 3 ≤ (b - 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hgt := hys_gt _ hEx_mem
    omega
  have ha_pos : 0 < a := by
    cases hT : T with
    | nil => simp [m, hT] at hm_pos
    | cons t tl =>
      have ht := hT_pos t (by rw [hT]; simp)
      have hsq : 1 ≤ t ^ 2 := by nlinarith
      simp only [a, hT, List.map_cons, List.sum_cons]
      omega
  rcases split_top_digits (L := T) (top := b - 1)
      (fun t ht => by have := hT_lt t ht; omega) hT_pw with ⟨P, hPlt, hPpw, hTeq⟩
  have hP_len : P.length ≤ m := by
    have := congrArg List.length hTeq
    simp only [List.length_append, List.length_replicate] at this
    omega
  have hP_mem : ∀ t ∈ P, 1 ≤ t ∧ t ≤ b - 2 := fun t ht => by
    have h1 := hT_pos t (by rw [hTeq]; exact List.mem_append_left _ ht)
    have h2 := hPlt t ht
    omega
  have hdef_sum : (P.map (fun t => (b - 1) ^ 2 - t ^ 2)).sum = m * (b - 1) ^ 2 - a := by
    have ha_split : a = (P.map (· ^ 2)).sum + (m - P.length) * (b - 1) ^ 2 := by
      dsimp only [a]; rw [hTeq]
      simp [List.map_append, List.sum_append, List.map_replicate, m]
    have hid := sum_sq_deficit_identity (P := P) (top := b - 1)
      (fun t ht => by have := hPlt t ht; omega)
    have hmul : P.length * (b - 1) ^ 2 + (m - P.length) * (b - 1) ^ 2 = m * (b - 1) ^ 2 := by
      rw [← add_mul, Nat.add_sub_of_le hP_len]
    omega
  have hP_enum : P ∈ enumDeficit b 1 m (m * (b - 1) ^ 2 - a) :=
    mem_enumDeficit (by omega) hP_len hP_mem hPpw hdef_sum
  have hchk_y : checkLeadingDigits b N L d₀ (E₂ b x) (Nat.sub b 1) 1 = true :=
    List.all_eq_true.mp hcert (E₂ b x) hEx_mem
  have hd_hi : d < 1 + Nat.sub b 1 := by change d < 1 + (b - 1); omega
  have hN_le := checkLeadingDigits_sound hchk_y le_rfl hd_pos hd_hi hEx ha_pos hm_pos hm_bound
    ha_le hP_enum
  have hof_eq : ofDigitsBE b (d :: (P ++ List.replicate (m - P.length) (b - 1))) = x := by
    rw [ofDigitsBE_eq_ofDigits, ← hTeq, ← hD, digitsBE_def, List.reverse_reverse,
      Nat.ofDigits_digits]
  rw [hof_eq] at hN_le
  omega

/-! ### Table 2: Smallest $b$-elated numbers for $2 \le b \le 10$ -/

/-- Table 2, base $2$: $\varepsilon_{2,2} = 3$, $\varepsilon_{3,2} = 7$, $\varepsilon_{4,2} = 127$.
-/
theorem table2_base2 :
    minElated 2 2 = 3 ∧ minElated 2 3 = 7 ∧ minElated 2 4 = 127 := by
  have h2 : minElated 2 2 = 3 := by
    rw [(minElated_two_succ (k := 1) (by omega)).2, minElated_one (by omega)]; norm_num
  have h3 : minElated 2 3 = 7 := by
    rw [(minElated_two_succ (k := 2) (by omega)).2, h2]; norm_num
  have h4 : minElated 2 4 = 127 := by
    rw [(minElated_two_succ (k := 3) (by omega)).2, h3]; norm_num
  exact ⟨h2, h3, h4⟩

/-- Table 2, base $3$: $\varepsilon_{2,3} = 13$, $\varepsilon_{3,3} = 53$,
$\varepsilon_{4,3} = 3188645$. -/
theorem table2_base3 :
    minElated 3 2 = 13 ∧ minElated 3 3 = 53 ∧ minElated 3 4 = 3188645 := by
  have h4 : minElated 3 4 = 3188645 := by
    rw [(minElated_three_succ (k := 3) (by omega)).2, minElated_three_three]
    norm_num
  exact ⟨minElated_three_two, minElated_three_three, h4⟩

private def minBase4 : ℕ → ℕ
  | 0 => 1 | 1 => 4 | 2 => 10 | 3 => 7 | 4 => 26 | 5 => 11
  | 6 => 23 | 7 => 3 | 8 => 21 | 9 => 63 | 10 => 234 | _ => 0

private def ysBase4 : List ℕ := [234]

private lemma checkBase4_all :
    allPow2 (checkBaseRow 4 10 minBase4 ysBase4) 298 9 1 = true := rfl

private lemma base4_row_ok :
    ∀ y, 1 ≤ y → y ≤ 297 → checkBaseRow 4 10 minBase4 ysBase4 y = true := fun y h1 h2 =>
  allPow2_sound checkBase4_all (by omega) (by omega) (by omega)

/-- Table 2, base $4$: exact values of $\varepsilon_{k,4}$ for $2 \le k \le 11$. -/
theorem table2_base4 :
    minElated 4 2 = 10 ∧ minElated 4 3 = 7 ∧ minElated 4 4 = 26 ∧ minElated 4 5 = 11 ∧
    minElated 4 6 = 23 ∧ minElated 4 7 = 3 ∧ minElated 4 8 = 21 ∧ minElated 4 9 = 63 ∧
    minElated 4 10 = 234 ∧ minElated 4 11 = 3522559 := by
  refine ⟨
    minElated_small_of_row (by omega) (by norm_num) base4_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base4_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base4_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base4_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base4_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base4_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base4_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base4_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base4_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_large_of_cert (b := 4) (maxK := 10) (B := 297) (N := 3522559) (L := 11) (d₀ := 3)
      (by omega) (by norm_num) (by omega) base4_row_ok (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by decide) rfl rfl⟩

private def minBase5 : ℕ → ℕ
  | 0 => 1 | 1 => 5 | 2 => 7 | 3 => 3 | 4 => 19 | 5 => 43 | 6 => 499 | _ => 0

private def ysBase5 : List ℕ := [499, 849, 869, 873, 1049, 1109, 1121]

private lemma checkBase5_c0 : allPow2 (checkBaseRow 5 6 minBase5 ysBase5) 1153 9 1 = true := rfl
private lemma checkBase5_c1 : allPow2 (checkBaseRow 5 6 minBase5 ysBase5) 1153 9 513 = true := rfl
private lemma checkBase5_c2 :
    allPow2 (checkBaseRow 5 6 minBase5 ysBase5) 1153 8 1025 = true := rfl

private lemma base5_row_ok :
    ∀ y, 1 ≤ y → y ≤ 1152 → checkBaseRow 5 6 minBase5 ysBase5 y = true := fun y h1 h2 => by
  by_cases hA : y < 513
  · exact allPow2_sound checkBase5_c0 (by omega) (by omega) (by omega)
  · by_cases hB : y < 1025
    · exact allPow2_sound checkBase5_c1 (by omega) (by omega) (by omega)
    · exact allPow2_sound checkBase5_c2 (by omega) (by omega) (by omega)

/-- Table 2, base $5$: exact values of $\varepsilon_{k,5}$ for $2 \le k \le 7$. -/
theorem table2_base5 :
    minElated 5 2 = 7 ∧ minElated 5 3 = 3 ∧ minElated 5 4 = 19 ∧
    minElated 5 5 = 43 ∧ minElated 5 6 = 499 ∧ minElated 5 7 = 14343261718749 := by
  refine ⟨
    minElated_small_of_row (by omega) (by norm_num) base5_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base5_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base5_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base5_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base5_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_large_of_cert (b := 5) (maxK := 6) (B := 1152) (N := 14343261718749) (L := 19)
      (d₀ := 3) (by omega) (by norm_num) (by omega) base5_row_ok (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by decide) rfl rfl⟩

private def minBase6 : ℕ → ℕ
  | 0 => 1 | 1 => 6 | 2 => 44 | 3 => 93 | 4 => 741 | _ => 0

private def ysBase6 : List ℕ := [741, 771, 776, 964, 1024, 1034]

private lemma checkBase6_c0 : allPow2 (checkBaseRow 6 4 minBase6 ysBase6) 1126 9 1 = true := rfl
private lemma checkBase6_c1 : allPow2 (checkBaseRow 6 4 minBase6 ysBase6) 1126 9 513 = true := rfl
private lemma checkBase6_c2 :
    allPow2 (checkBaseRow 6 4 minBase6 ysBase6) 1126 8 1025 = true := rfl

private lemma base6_row_ok :
    ∀ y, 1 ≤ y → y ≤ 1125 → checkBaseRow 6 4 minBase6 ysBase6 y = true := fun y h1 h2 => by
  by_cases hA : y < 513
  · exact allPow2_sound checkBase6_c0 (by omega) (by omega) (by omega)
  · by_cases hB : y < 1025
    · exact allPow2_sound checkBase6_c1 (by omega) (by omega) (by omega)
    · exact allPow2_sound checkBase6_c2 (by omega) (by omega) (by omega)

/-- Table 2, base $6$: exact values of $\varepsilon_{k,6}$ for $2 \le k \le 5$. -/
theorem table2_base6 :
    minElated 6 2 = 44 ∧ minElated 6 3 = 93 ∧ minElated 6 4 = 741 ∧
    minElated 6 5 = 50388479 := by
  refine ⟨
    minElated_small_of_row (by omega) (by norm_num) base6_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base6_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base6_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_large_of_cert (b := 6) (maxK := 4) (B := 1125) (N := 50388479) (L := 10) (d₀ := 4)
      (by omega) (by norm_num) (by omega) base6_row_ok (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by decide) rfl rfl⟩

private def minBase7 : ℕ → ℕ
  | 0 => 1 | 1 => 7 | 2 => 401 | _ => 0

private def ysBase7 : List ℕ := [401, 407, 449, 571, 2459, 2465, 2507]

private lemma checkBase7_c0 : allPow2 (checkBaseRow 7 2 minBase7 ysBase7) 2593 10 1 = true := rfl
private lemma checkBase7_c1 :
    allPow2 (checkBaseRow 7 2 minBase7 ysBase7) 2593 10 1025 = true := rfl
private lemma checkBase7_c2 :
    allPow2 (checkBaseRow 7 2 minBase7 ysBase7) 2593 10 2049 = true := rfl

private lemma base7_row_ok :
    ∀ y, 1 ≤ y → y ≤ 2592 → checkBaseRow 7 2 minBase7 ysBase7 y = true := fun y h1 h2 => by
  by_cases hA : y < 1025
  · exact allPow2_sound checkBase7_c0 (by omega) (by omega) (by omega)
  · by_cases hB : y < 2049
    · exact allPow2_sound checkBase7_c1 (by omega) (by omega) (by omega)
    · exact allPow2_sound checkBase7_c2 (by omega) (by omega) (by omega)

/-- Table 2, base $7$: $\varepsilon_{2,7} = 401$ and $\varepsilon_{3,7} = 19773267429$. -/
theorem table2_base7 :
    minElated 7 2 = 401 ∧ minElated 7 3 = 19773267429 := by
  refine ⟨
    minElated_small_of_row (by omega) (by norm_num) base7_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_large_of_cert (b := 7) (maxK := 2) (B := 2592) (N := 19773267429) (L := 13)
      (d₀ := 1) (by omega) (by norm_num) (by omega) base7_row_ok (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by decide) rfl rfl⟩

private def minBase8 : ℕ → ℕ
  | 0 => 1 | 1 => 8 | 2 => 2 | 3 => 9 | 4 => 39 | 5 => 26 | 6 => 13 | 7 => 61
  | 8 => 45 | 9 => 191 | 10 => 47 | 11 => 102 | 12 => 29 | 13 => 247 | 14 => 1407 | _ => 0

private def ysBase8 : List ℕ := [1407, 1519, 1533]

private lemma checkBase8_c0 : allPow2 (checkBaseRow 8 14 minBase8 ysBase8) 1716 8 1 = true := rfl
private lemma checkBase8_c1 : allPow2 (checkBaseRow 8 14 minBase8 ysBase8) 1716 8 257 = true := rfl
private lemma checkBase8_c2 : allPow2 (checkBaseRow 8 14 minBase8 ysBase8) 1716 8 513 = true := rfl
private lemma checkBase8_c3 : allPow2 (checkBaseRow 8 14 minBase8 ysBase8) 1716 8 769 = true := rfl
private lemma checkBase8_c4 :
    allPow2 (checkBaseRow 8 14 minBase8 ysBase8) 1716 8 1025 = true := rfl
private lemma checkBase8_c5 :
    allPow2 (checkBaseRow 8 14 minBase8 ysBase8) 1716 8 1281 = true := rfl
private lemma checkBase8_c6 :
    allPow2 (checkBaseRow 8 14 minBase8 ysBase8) 1716 8 1537 = true := rfl

private lemma base8_row_ok :
    ∀ y, 1 ≤ y → y ≤ 1715 → checkBaseRow 8 14 minBase8 ysBase8 y = true := fun y h1 h2 => by
  by_cases h1' : y < 257
  · exact allPow2_sound checkBase8_c0 (by omega) (by omega) (by omega)
  · by_cases h2' : y < 513
    · exact allPow2_sound checkBase8_c1 (by omega) (by omega) (by omega)
    · by_cases h3' : y < 769
      · exact allPow2_sound checkBase8_c2 (by omega) (by omega) (by omega)
      · by_cases h4' : y < 1025
        · exact allPow2_sound checkBase8_c3 (by omega) (by omega) (by omega)
        · by_cases h5' : y < 1281
          · exact allPow2_sound checkBase8_c4 (by omega) (by omega) (by omega)
          · by_cases h6' : y < 1537
            · exact allPow2_sound checkBase8_c5 (by omega) (by omega) (by omega)
            · exact allPow2_sound checkBase8_c6 (by omega) (by omega) (by omega)

/-- Table 2, base $8$: exact values of $\varepsilon_{k,8}$ for $2 \le k \le 15$. -/
theorem table2_base8 :
    minElated 8 2 = 2 ∧ minElated 8 3 = 9 ∧ minElated 8 4 = 39 ∧ minElated 8 5 = 26 ∧
    minElated 8 6 = 13 ∧ minElated 8 7 = 61 ∧ minElated 8 8 = 45 ∧ minElated 8 9 = 191 ∧
    minElated 8 10 = 47 ∧ minElated 8 11 = 102 ∧ minElated 8 12 = 29 ∧ minElated 8 13 = 247 ∧
    minElated 8 14 = 1407 ∧ minElated 8 15 = 32191 := by
  refine ⟨
    minElated_small_of_row (by omega) (by norm_num) base8_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base8_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base8_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base8_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base8_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base8_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base8_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base8_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base8_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base8_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base8_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base8_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base8_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_large_of_cert (b := 8) (maxK := 14) (B := 1715) (N := 32191) (L := 5) (d₀ := 7)
      (by omega) (by norm_num) (by omega) base8_row_ok (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by decide) rfl rfl⟩

private def minBase9 : ℕ → ℕ
  | 0 => 1 | 1 => 9 | 2 => 101 | 3 => 5 | 4 => 11 | 5 => 93 | 6 => 1275 | _ => 0

private def ysBase9 : List ℕ := [1275, 2379, 2451, 2459]

private lemma checkBase9_c0 : allPow2 (checkBaseRow 9 6 minBase9 ysBase9) 2561 9 1 = true := rfl
private lemma checkBase9_c1 : allPow2 (checkBaseRow 9 6 minBase9 ysBase9) 2561 9 513 = true := rfl
private lemma checkBase9_c2 :
    allPow2 (checkBaseRow 9 6 minBase9 ysBase9) 2561 9 1025 = true := rfl
private lemma checkBase9_c3 :
    allPow2 (checkBaseRow 9 6 minBase9 ysBase9) 2561 9 1537 = true := rfl
private lemma checkBase9_c4 :
    allPow2 (checkBaseRow 9 6 minBase9 ysBase9) 2561 9 2049 = true := rfl

private lemma base9_row_ok :
    ∀ y, 1 ≤ y → y ≤ 2560 → checkBaseRow 9 6 minBase9 ysBase9 y = true := fun y h1 h2 => by
  by_cases h1' : y < 513
  · exact allPow2_sound checkBase9_c0 (by omega) (by omega) (by omega)
  · by_cases h2' : y < 1025
    · exact allPow2_sound checkBase9_c1 (by omega) (by omega) (by omega)
    · by_cases h3' : y < 1537
      · exact allPow2_sound checkBase9_c2 (by omega) (by omega) (by omega)
      · by_cases h4' : y < 2049
        · exact allPow2_sound checkBase9_c3 (by omega) (by omega) (by omega)
        · exact allPow2_sound checkBase9_c4 (by omega) (by omega) (by omega)

/-- Table 2, base $9$: exact values of $\varepsilon_{k,9}$ for $2 \le k \le 7$. -/
theorem table2_base9 :
    minElated 9 2 = 101 ∧ minElated 9 3 = 5 ∧ minElated 9 4 = 11 ∧
    minElated 9 5 = 93 ∧ minElated 9 6 = 1275 ∧ minElated 9 7 = 314117 := by
  refine ⟨
    minElated_small_of_row (by omega) (by norm_num) base9_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base9_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base9_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base9_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_small_of_row (by omega) (by norm_num) base9_row_ok (by omega) rfl (by omega)
      (by omega) rfl,
    minElated_large_of_cert (b := 9) (maxK := 6) (B := 2560) (N := 314117) (L := 6) (d₀ := 5)
      (by omega) (by norm_num) (by omega) base9_row_ok (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by decide) rfl rfl⟩

/-- Table 2, base $10$: exact values of $\varepsilon_{k,10}$ for $2 \le k \le 12$. -/
theorem table2_base10 :
    minElated 10 2 = 13 ∧ minElated 10 3 = 51 ∧ minElated 10 4 = 67 ∧ minElated 10 5 = 97 ∧
    minElated 10 6 = 668 ∧ minElated 10 7 = 77 ∧ minElated 10 8 = 746 ∧ minElated 10 9 = 92 ∧
    minElated 10 10 = 717 ∧ minElated 10 11 = 5369 ∧ minElated 10 12 = 8888999999 :=
  ⟨minElated_ten_2, minElated_ten_3, minElated_ten_4, minElated_ten_5, minElated_ten_6,
   minElated_ten_7, minElated_ten_8, minElated_ten_9, minElated_ten_10, minElated_ten_11,
   minElated_ten_12⟩

/-- **Table 2** (`smallbaseheights`) of Fox et al.: exact values of the smallest $b$-elated
numbers $\varepsilon_{k,b}$ for all listed small heights across bases $2 \le b \le 10$. -/
theorem table2_smallbaseheights :
    (minElated 2 2 = 3 ∧ minElated 2 3 = 7 ∧ minElated 2 4 = 127) ∧
    (minElated 3 2 = 13 ∧ minElated 3 3 = 53 ∧ minElated 3 4 = 3188645) ∧
    (minElated 4 2 = 10 ∧ minElated 4 3 = 7 ∧ minElated 4 4 = 26 ∧ minElated 4 5 = 11 ∧
     minElated 4 6 = 23 ∧ minElated 4 7 = 3 ∧ minElated 4 8 = 21 ∧ minElated 4 9 = 63 ∧
     minElated 4 10 = 234 ∧ minElated 4 11 = 3522559) ∧
    (minElated 5 2 = 7 ∧ minElated 5 3 = 3 ∧ minElated 5 4 = 19 ∧
     minElated 5 5 = 43 ∧ minElated 5 6 = 499 ∧ minElated 5 7 = 14343261718749) ∧
    (minElated 6 2 = 44 ∧ minElated 6 3 = 93 ∧ minElated 6 4 = 741 ∧
     minElated 6 5 = 50388479) ∧
    (minElated 7 2 = 401 ∧ minElated 7 3 = 19773267429) ∧
    (minElated 8 2 = 2 ∧ minElated 8 3 = 9 ∧ minElated 8 4 = 39 ∧ minElated 8 5 = 26 ∧
     minElated 8 6 = 13 ∧ minElated 8 7 = 61 ∧ minElated 8 8 = 45 ∧ minElated 8 9 = 191 ∧
     minElated 8 10 = 47 ∧ minElated 8 11 = 102 ∧ minElated 8 12 = 29 ∧ minElated 8 13 = 247 ∧
     minElated 8 14 = 1407 ∧ minElated 8 15 = 32191) ∧
    (minElated 9 2 = 101 ∧ minElated 9 3 = 5 ∧ minElated 9 4 = 11 ∧
     minElated 9 5 = 93 ∧ minElated 9 6 = 1275 ∧ minElated 9 7 = 314117) ∧
    (minElated 10 2 = 13 ∧ minElated 10 3 = 51 ∧ minElated 10 4 = 67 ∧ minElated 10 5 = 97 ∧
     minElated 10 6 = 668 ∧ minElated 10 7 = 77 ∧ minElated 10 8 = 746 ∧ minElated 10 9 = 92 ∧
     minElated 10 10 = 717 ∧ minElated 10 11 = 5369 ∧ minElated 10 12 = 8888999999) :=
  ⟨table2_base2, table2_base3, table2_base4, table2_base5, table2_base6,
   table2_base7, table2_base8, table2_base9, table2_base10⟩

/-! ### Base-2 and Base-3 coincidence of minimal elated and happy heights -/

private lemma E₂_two_eq_S₂_two {a : ℕ} (ha : 0 < a) : E₂ 2 a = S₂ 2 a := by
  have hlead : leadingDigit 2 a = 1 := by
    have h1 := leadingDigit_pos (b := 2) ha
    have h2 := leadingDigit_lt (b := 2) (by omega) ha
    omega
  simp [E₂_def, hlead]

private lemma isElatedHeight_two_iff_isHappyHeight_two (a k : ℕ) :
    IsElatedHeight 2 a k ↔ IsHappyHeight 2 a k := by
  induction k generalizing a with
  | zero => rw [isElatedHeight_zero_iff, isHappyHeight_zero_iff]
  | succ k ih =>
    rw [isElatedHeight_succ_iff, isHappyHeight_succ_iff]
    constructor
    · rintro ⟨ha, hne, hE⟩
      exact ⟨ha, hne, (ih (S₂ 2 a)).mp (E₂_two_eq_S₂_two ha ▸ hE)⟩
    · rintro ⟨ha, hne, hS⟩
      exact ⟨ha, hne, E₂_two_eq_S₂_two ha ▸ (ih (S₂ 2 a)).mpr hS⟩

/-- For base $2$ and every $k \ge 0$, the smallest $2$-elated number of height $k$ equals the
smallest $2$-happy number of height $k$. -/
theorem minElated_eq_minHappy_two (k : ℕ) : minElated 2 k = minHappy 2 k := by
  apply minElated_eq_of (by omega)
  · exact (isElatedHeight_two_iff_isHappyHeight_two _ _).mpr (minHappy_spec (by omega))
  · intro n hn
    exact minHappy_le (by omega) ((isElatedHeight_two_iff_isHappyHeight_two _ _).mp hn)

private lemma S₂_three_lt_81 {a : ℕ} (ha : a < 81) : S₂ 3 a < 81 := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · simp
  · have hlen : (Nat.digits 3 a).length ≤ 4 :=
      (Nat.digits_length_le_iff (by omega) a).mpr (by omega)
    have hS : S₂ 3 a ≤ (Nat.digits 3 a).length * 2 ^ 2 := by
      rw [S₂_def]
      exact list_sum_sq_le_mul_local fun d hd => by
        have := Nat.digits_lt_base (b := 3) (by omega) hd; omega
    omega

private lemma S₂_three_iter_eq_fuel {a : ℕ} (ha : a < 81) (k : ℕ) :
    (S₂ 3)^[k] a = (S₂Fuel 3 4)^[k] a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← S₂Fuel_eq (b := 3) (fuel := 4) (by omega) (by omega)]
    rw [S₂Fuel_eq (b := 3) (fuel := 4) (by omega) (by omega)]
    exact ih (S₂_three_lt_81 ha)

private lemma no_happy_height2_lt_13 :
    ∀ a : Fin 13, a.val = 0 ∨ (S₂Fuel 3 4)^[0] a.val = 1 ∨ (S₂Fuel 3 4)^[1] a.val = 1 ∨
      (S₂Fuel 3 4)^[2] a.val ≠ 1 := by decide

private lemma minHappy_three_two : minHappy 3 2 = 13 := by
  apply minHappy_eq_of (by omega)
  · rw [isHappyHeight_iff]
    refine ⟨by omega, by rw [S₂_three_iter_eq_fuel (by omega)]; rfl, fun j hj => ?_⟩
    rw [S₂_three_iter_eq_fuel (by omega)]; interval_cases j <;> decide
  · intro n hn; by_contra hlt; push Not at hlt
    rw [isHappyHeight_iff] at hn
    have h0 : n ≠ 0 := by omega
    have h1 : (S₂Fuel 3 4)^[0] n ≠ 1 := by
      rw [← S₂_three_iter_eq_fuel (by omega)]; exact hn.2.2 0 (by omega)
    have h2 : (S₂Fuel 3 4)^[1] n ≠ 1 := by
      rw [← S₂_three_iter_eq_fuel (by omega)]; exact hn.2.2 1 (by omega)
    have h3 : (S₂Fuel 3 4)^[2] n = 1 := by
      rw [← S₂_three_iter_eq_fuel (by omega)]; exact hn.2.1
    rcases no_happy_height2_lt_13 ⟨n, hlt⟩ with h | h | h | h <;> contradiction

private lemma list_eq_replicate_of_sum_sq_eq_local {L : List ℕ} {M : ℕ}
    (hM : ∀ d ∈ L, d ≤ M) (hsum : (L.map (· ^ 2)).sum = L.length * M ^ 2) :
    L = List.replicate L.length M := by
  rw [List.eq_replicate_iff]; refine ⟨rfl, ?_⟩
  induction L with
  | nil => intro d hd; cases hd
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hd : d ≤ M := hM d (by simp)
    have hds_le := list_sum_sq_le_mul_local (L := ds) (fun x hx => hM x (by simp [hx]))
    have hd_sq : d ^ 2 = M ^ 2 := by nlinarith
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · nlinarith
    · exact ih (fun y hy => hM y (by simp [hy])) (by nlinarith) x hx'

private lemma minHappy_three_step {k : ℕ} (hdvd : 4 ∣ (minHappy 3 k - 1))
    (hm_ge : 5 ≤ minHappy 3 k) :
    minHappy 3 (k + 1) = 2 * 3 ^ ((minHappy 3 k - 1) / 4) - 1 := by
  set m := minHappy 3 k
  set q := (m - 1) / 4
  set x := 2 * 3 ^ q - 1
  have hm_spec : IsHappyHeight 3 m k := minHappy_spec (by omega)
  have hm_eq : 1 + q * 4 = m := by have := Nat.mul_div_cancel' hdvd; omega
  have hq_pos : 1 ≤ q := by omega
  have hx_pow : 3 ≤ 3 ^ q :=
    le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by omega) hq_pos)
  have hSx : S₂ 3 x = m := by
    simpa [x, hm_eq] using S₂_mul_pow_sub_one (b := 3) (p := 2) (q := q) (by omega) (by omega)
  apply minHappy_eq_of (by omega)
    (isHappyHeight_succ_iff.mpr ⟨by omega, by omega, hSx ▸ hm_spec⟩)
  intro a ha; by_contra hlt; push Not at hlt
  have ha_s := isHappyHeight_succ_iff.mp ha
  have hm_le : m ≤ S₂ 3 a := minHappy_le (by omega) ha_s.2.2
  have hlen_le : (Nat.digits 3 a).length ≤ q + 1 :=
    (Nat.digits_length_le_iff (by omega) a).mpr (by rw [pow_succ']; omega)
  have hdig_le : ∀ d ∈ Nat.digits 3 a, d ≤ 2 := fun d hd => by
    have := Nat.digits_lt_base (b := 3) (by omega) hd; omega
  have hlen_eq : (Nat.digits 3 a).length = q + 1 := by
    by_contra hne
    have hle_q : (Nat.digits 3 a).length ≤ q := by omega
    have hS_le : S₂ 3 a ≤ q * 2 ^ 2 := by
      rw [S₂_def]
      exact le_trans (list_sum_sq_le_mul_local hdig_le) (Nat.mul_le_mul_right _ hle_q)
    omega
  have hne : Nat.digits 3 a ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt ha_s.1)
  have hlead1 : leadingDigit 3 a = 1 := by
    have h1 := leadingDigit_pos (b := 3) ha_s.1
    have h2 := leadingDigit_lt (b := 3) (by omega) ha_s.1
    by_contra hne1
    have hlead2 : leadingDigit 3 a = 2 := by omega
    have hdecomp : Nat.digits 3 a = (Nat.digits 3 a).dropLast ++ [2] := by
      have hlast : (Nat.digits 3 a).getLast hne = 2 := by
        rw [← leadingDigit_eq_getLast (Nat.ne_of_gt ha_s.1), hlead2]
      conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
    have hdl_len : (Nat.digits 3 a).dropLast.length = q := by
      have := congrArg List.length hdecomp
      simp only [List.length_append, List.length_singleton] at this; omega
    have ha_ge : 2 * 3 ^ q ≤ a := by
      calc 2 * 3 ^ q = 0 + 3 ^ (Nat.digits 3 a).dropLast.length * Nat.ofDigits 3 [2] := by
            rw [hdl_len]; simp [mul_comm]
        _ ≤ Nat.ofDigits 3 (Nat.digits 3 a).dropLast +
            3 ^ (Nat.digits 3 a).dropLast.length * Nat.ofDigits 3 [2] := by omega
        _ = Nat.ofDigits 3 ((Nat.digits 3 a).dropLast ++ [2]) :=
            (ofDigits_append_local 3 _ _).symm
        _ = a := by rw [← hdecomp, Nat.ofDigits_digits]
    omega
  have hdecomp : Nat.digits 3 a = (Nat.digits 3 a).dropLast ++ [1] := by
    have hlast : (Nat.digits 3 a).getLast hne = 1 := by
      rw [← leadingDigit_eq_getLast (Nat.ne_of_gt ha_s.1), hlead1]
    conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
  set L := (Nat.digits 3 a).dropLast
  have hL_len : L.length = q := by
    have := congrArg List.length hdecomp
    simp only [List.length_append, List.length_singleton] at this; omega
  have hL_le : ∀ d ∈ L, d ≤ 2 := fun d hd =>
    hdig_le d (by rw [hdecomp]; exact List.mem_append_left _ hd)
  have hS_a : S₂ 3 a = (L.map (· ^ 2)).sum + 1 := by rw [S₂_def, hdecomp]; simp
  have hL_sum_le := list_sum_sq_le_mul_local hL_le
  have hL_eq : L = List.replicate q 2 := by
    rw [← hL_len]; exact list_eq_replicate_of_sum_sq_eq_local hL_le (by omega)
  have hdig_eq : Nat.digits 3 a = Nat.digits 3 x := by
    rw [hdecomp, hL_eq, digits_mul_pow_sub_one (b := 3) (p := 2) (q := q) (by omega) (by omega)]
    simp
  have ha_eq : a = x := by rw [← Nat.ofDigits_digits 3 a, hdig_eq, Nat.ofDigits_digits]
  omega

/-- For base $3$ and every $k \ge 0$, the smallest $3$-elated number of height $k$ equals the
smallest $3$-happy number of height $k$. -/
theorem minElated_eq_minHappy_three (k : ℕ) : minElated 3 k = minHappy 3 k := by
  rcases k with _ | _ | m
  · rw [minElated_zero (by omega), minHappy_zero (by omega)]
  · rw [minElated_one (by omega), minHappy_one (by omega)]
  · have hmain : ∀ m : ℕ, minElated 3 (m + 2) = minHappy 3 (m + 2) ∧
        5 ≤ minHappy 3 (m + 2) := by
      intro m
      induction m with
      | zero => rw [minElated_three_two, minHappy_three_two]; omega
      | succ m ih =>
        have hel := minElated_three_succ (k := m + 2) (by omega)
        have hdvd : 4 ∣ (minHappy 3 (m + 2) - 1) := by rw [← ih.1]; exact hel.1
        have hstep := minHappy_three_step (k := m + 2) hdvd ih.2
        have heq : minElated 3 (m + 3) = minHappy 3 (m + 3) := by
          rw [hel.2, hstep, ih.1]
        have hge : 5 ≤ minHappy 3 (m + 3) := by
          rw [hstep]
          have hq : 1 ≤ (minHappy 3 (m + 2) - 1) / 4 := by omega
          have hp : 3 ≤ 3 ^ ((minHappy 3 (m + 2) - 1) / 4) :=
            le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by omega) hq)
          omega
        exact ⟨heq, hge⟩
    exact (hmain m).1

/-- For bases $b \in \{2, 3\}$ and every $k \ge 0$, the smallest $b$-elated number of height $k$
equals the smallest $b$-happy number of height $k$. -/
theorem minElated_eq_minHappy_of_two_or_three {b : ℕ} (hb : b = 2 ∨ b = 3) (k : ℕ) :
    minElated b k = minHappy b k := by
  rcases hb with rfl | rfl
  · exact minElated_eq_minHappy_two k
  · exact minElated_eq_minHappy_three k

end

end Papers.arxiv_2409_09863

