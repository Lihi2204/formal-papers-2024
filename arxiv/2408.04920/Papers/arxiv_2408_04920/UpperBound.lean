module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikuya Hamai, Kazushi Taketsugu, Yuto
   Nakashima, Shunsuke Inenaga, Hideo Bannai, Jakub Radoszewski, "Tight bounds on the number of
   non-equivalent parameterized squares in a word", arXiv:2408.04920,
   https://arxiv.org/abs/2408.04920. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04920.Defs
import Papers.arxiv_2408_04920.Periodicity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort

/-!
# Upper Bound on Non-Equivalent Parameterized Squares

Formalizes the two main upper-bound theorems of `arXiv:2408.04920`
(`main.tex`, Section 3):

- **Theorem 2 (`lem:prefix-squares`, `main.tex` L241–244, L388–452):**
  `card_uniquePSquarePrefixes_le` — every string containing $\sigma$ distinct characters has at
  most $\sigma$ prefixes that are parameterized squares with no other parameterized occurrence.
- **Theorem 1 (`thm:upperbound`, `main.tex` L233–236):**
  `numNonEquivParameterizedSquares_le` ($\mathit{PS}(s) \le \sigma (n - 1)$),
  `numNonEquivParameterizedSquares_lt` ($\mathit{PS}(s) < \sigma n$ for non-empty $s$), and
  `numNonEquivStrictParameterizedSquares_lt` ($\mathit{PS}'(s) < \sigma n$ for non-empty $s$).
- Unary specialization of `ParameterizedSquaresLinearConjecture`
  (`numNonEquivParameterizedSquares_lt_length_of_alphabet_card_eq_one`).
-/

public section

namespace Papers.arxiv_2408_04920

private theorem drop_take_append {α : Type*} {s : List α} {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (s.drop a).take (b - a) ++ (s.drop b).take (c - b) = (s.drop a).take (c - a) := by
  have hlen : b - a ≤ c - a := by omega
  have h1 : (s.drop a).take (c - a) =
      ((s.drop a).take (c - a)).take (b - a) ++ ((s.drop a).take (c - a)).drop (b - a) :=
    (List.take_append_drop (b - a) _).symm
  rw [h1, List.take_take, min_eq_left hlen, List.drop_take, List.drop_drop]
  have hidx1 : a + (b - a) = b := by omega
  have hidx2 : c - a - (b - a) = c - b := by omega
  rw [hidx1, hidx2]

section PrefixSquares

variable {α : Type*} [DecidableEq α]

private theorem sum_consecutive_diffs {m : ℕ} (f : Fin (m + 1) → ℕ)
    (hmono : ∀ i j : Fin (m + 1), i ≤ j → f i ≤ f j) :
    ∀ k : ℕ, (hk : k ≤ m) →
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
        (f ⟨i.1 + 1, by omega⟩ - f ⟨i.1, by omega⟩)) =
      f ⟨k, by omega⟩ - f ⟨0, by omega⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, Nat.sub_self]
  | succ k ih =>
    intro hk
    let j : Fin m := ⟨k, by omega⟩
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 < k + 1) =
        insert j (Finset.univ.filter (fun i : Fin m ↦ i.1 < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j]
      omega
    have hj_not : j ∉ Finset.univ.filter (fun i : Fin m ↦ i.1 < k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, j]
      omega
    rw [hfilt, Finset.sum_insert hj_not, ih (by omega)]
    have h0k : f ⟨0, by omega⟩ ≤ f ⟨k, by omega⟩ := hmono ⟨0, by omega⟩ ⟨k, by omega⟩ (by
      change 0 ≤ k; omega)
    have hkk1 : f ⟨k, by omega⟩ ≤ f ⟨k + 1, by omega⟩ := hmono ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by
      change k ≤ k + 1; omega)
    dsimp only [j]
    omega

private theorem sum_fin_diffs {m : ℕ} (f : Fin (m + 1) → ℕ)
    (hmono : ∀ i j : Fin (m + 1), i ≤ j → f i ≤ f j) :
    (∑ i : Fin m, (f ⟨i.1 + 1, by omega⟩ - f ⟨i.1, by omega⟩)) =
      f ⟨m, by omega⟩ - f ⟨0, by omega⟩ := by
  have h := sum_consecutive_diffs f hmono m (le_refl m)
  have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.2]
  rwa [hfilt] at h

/-- **Theorem 2 (`lem:prefix-squares`, `main.tex` L241–244, proof L388–452):**
For any string `s` containing $\sigma$ distinct characters, there are at most $\sigma$ prefixes of
`s` that are parameterized squares and have no other parameterized occurrence in `s`. -/
theorem card_uniquePSquarePrefixes_le (s : List α) :
    (uniquePSquarePrefixes s).card ≤ (alphabet s).card := by
  set σ : ℕ := (alphabet s).card
  -- Case σ = 0: s is empty, so it has no non-empty prefixes.
  by_cases hσ0 : σ = 0
  · have hnil : s = [] := by
      by_contra hne
      have := alphabet_card_pos_iff.mpr hne
      omega
    have hempty : uniquePSquarePrefixes s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_uniquePSquarePrefixes_iff] at hw
      rw [hnil] at hw
      exact hw.2.1.ne_nil (List.prefix_nil.mp hw.1)
    rw [hempty, Finset.card_empty]
    omega
  -- Case σ = 1: any two distinct prefixes allow the shorter one to occur again at index 1.
  by_cases hσ1 : σ = 1
  · by_contra hgt
    have h2 : 1 < (uniquePSquarePrefixes s).card := by omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp h2
    rw [mem_uniquePSquarePrefixes_iff] at hw₁ hw₂
    have hlen_ne : w₁.length ≠ w₂.length := by
      intro hlen
      apply hne
      rcases hw₁.1 with ⟨t₁, ht₁⟩
      rcases hw₂.1 with ⟨t₂, ht₂⟩
      have h1 : w₁ = s.take w₁.length := by rw [← ht₁, List.take_left]
      have h2' : w₂ = s.take w₂.length := by rw [← ht₂, List.take_left]
      rw [h1, h2', hlen]
    have hstep : ∀ {u v : List α},
        u <+: s → HasNoOtherPOccurrence s u → v <+: s → u.length < v.length → False := by
      intro u v hu hno hv hlt
      have hlen_le : 1 + u.length ≤ s.length := by
        have := hv.length_le
        omega
      have heq : u = (s.drop 1).take u.length := by
        apply List.ext_getElem
        · rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
        · intro i hi₁ hi₂
          have h1 : u[i] ∈ alphabet s :=
            alphabet_subset_of_isInfix hu.isInfix (mem_alphabet_iff.mpr (List.getElem_mem hi₁))
          have h2' : ((s.drop 1).take u.length)[i] ∈ alphabet s :=
            alphabet_subset_of_isInfix (drop_take_isInfix s 1 u.length)
              (mem_alphabet_iff.mpr (List.getElem_mem hi₂))
          exact Finset.card_le_one.mp (by omega) _ h1 _ h2'
      exact hasNoOtherPOccurrence_iff.mp hno 1 (by omega) hlen_le
        (heq ▸ ParameterizedEquiv.refl u)
    rcases lt_or_gt_of_ne hlen_ne with hlt | hgt'
    · exact hstep hw₁.1 hw₁.2.2 hw₂.1 hlt
    · exact hstep hw₂.1 hw₂.2.2 hw₁.1 hgt'
  -- Main case: σ ≥ 2. Assume for contradiction that there are at least σ + 1 unique prefixes.
  have hσ2 : 2 ≤ σ := by omega
  by_contra hgt
  have hcard_ge : σ + 1 ≤ (uniquePSquarePrefixes s).card := by omega
  -- Extract half-lengths of unique parameterized square prefixes.
  let halfLens : Finset ℕ := (uniquePSquarePrefixes s).image (fun w ↦ w.length / 2)
  have hhalf_inj : Set.InjOn (fun w : List α ↦ w.length / 2) (uniquePSquarePrefixes s) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, mem_uniquePSquarePrefixes_iff] at hw₁ hw₂
    rcases hw₁.2.1.exists_split with ⟨x₁, y₁, rfl, heq₁⟩
    rcases hw₂.2.1.exists_split with ⟨x₂, y₂, rfl, heq₂⟩
    have hl₁ : (x₁ ++ y₁).length = 2 * x₁.length := by
      simp only [List.length_append, heq₁.length_eq]; omega
    have hl₂ : (x₂ ++ y₂).length = 2 * x₂.length := by
      simp only [List.length_append, heq₂.length_eq]; omega
    dsimp only at heq
    have hlen_eq : (x₁ ++ y₁).length = (x₂ ++ y₂).length := by omega
    rcases hw₁.1 with ⟨t₁, ht₁⟩
    rcases hw₂.1 with ⟨t₂, ht₂⟩
    have h1 : x₁ ++ y₁ = s.take (x₁ ++ y₁).length := by rw [← ht₁, List.take_left]
    have h2' : x₂ ++ y₂ = s.take (x₂ ++ y₂).length := by rw [← ht₂, List.take_left]
    rw [h1, h2', hlen_eq]
  have hhalf_card : σ + 1 ≤ halfLens.card := by
    rw [Finset.card_image_of_injOn hhalf_inj]
    exact hcard_ge
  let emb : Fin halfLens.card ↪o ℕ := halfLens.orderEmbOfFin rfl
  let len : Fin (σ + 1) → ℕ := fun i ↦ emb ⟨i.1, by omega⟩
  have hlen_strict : StrictMono len := by
    intro i j hij
    exact emb.strictMono (by exact hij)
  have hlen_mono : ∀ i j : Fin (σ + 1), i ≤ j → len i ≤ len j := fun i j hij ↦
    hlen_strict.monotone hij
  -- For each i : Fin (σ + 1), let x i = s[0..len i) and x' i = s[len i..2*len i).
  let x : Fin (σ + 1) → List α := fun i ↦ s.take (len i)
  let x' : Fin (σ + 1) → List α := fun i ↦ (s.drop (len i)).take (len i)
  have hprop : ∀ i : Fin (σ + 1),
      0 < len i ∧ 2 * len i ≤ s.length ∧
      ParameterizedEquiv (x i) (x' i) ∧
      HasNoOtherPOccurrence s (x i ++ x' i) := by
    intro i
    have hmem : len i ∈ halfLens := Finset.orderEmbOfFin_mem halfLens rfl ⟨i.1, by omega⟩
    rcases Finset.mem_image.mp hmem with ⟨w, hw, hdiv⟩
    rw [mem_uniquePSquarePrefixes_iff] at hw
    have hne := hw.2.1.ne_nil
    rcases hw.2.1.exists_split with ⟨u, v, rfl, huv⟩
    have hu_len : u.length = v.length := huv.length_eq
    have hlen_w : (u ++ v).length = 2 * u.length := by
      simp only [List.length_append, hu_len]; omega
    have hli : len i = u.length := by omega
    have h2le : 2 * len i ≤ s.length := by
      have := hw.1.length_le
      omega
    have hpos : 0 < len i := by
      by_contra h0
      have hu0 : u.length = 0 := by omega
      have hv0 : v.length = 0 := by omega
      rw [List.length_eq_zero_iff] at hu0 hv0
      exact hne (by simp only [hu0, hv0, List.append_nil])
    have hu_eq : x i = u := by
      rcases hw.1 with ⟨t, ht⟩
      dsimp only [x]
      rw [← ht, hli, List.append_assoc, List.take_left]
    have hv_eq : x' i = v := by
      rcases hw.1 with ⟨t, ht⟩
      dsimp only [x']
      rw [← ht, hli, List.append_assoc, List.drop_left, hu_len, List.take_left]
    refine ⟨hpos, h2le, ?_, ?_⟩
    · rwa [hu_eq, hv_eq]
    · rw [hu_eq, hv_eq]
      exact hw.2.2
  have hx_len : ∀ i : Fin (σ + 1), (x i).length = len i := fun i ↦
    List.length_take_of_le (by have := (hprop i).2.1; omega)
  have hxx'_eq : ∀ i : Fin (σ + 1), x i ++ x' i = s.take (2 * len i) := by
    intro i
    have h1 := drop_take_append (s := s) (a := 0) (b := len i) (c := 2 * len i)
      (Nat.zero_le _) (by omega)
    simpa only [x, x', List.drop_zero, Nat.sub_zero,
      show 2 * len i - len i = len i by omega] using h1
  -- Step 1 (main.tex L395–396): len σ < 2 * len 0.
  let i0 : Fin (σ + 1) := ⟨0, by omega⟩
  let iLast : Fin (σ + 1) := ⟨σ, by omega⟩
  let iPrev : Fin (σ + 1) := ⟨σ - 1, by omega⟩
  have hlast_lt : len iLast < 2 * len i0 := by
    by_contra hge
    have h2le : 2 * len i0 ≤ len iLast := by omega
    have hpeq := (hprop iLast).2.2.1.take (2 * len i0)
    have h1 : (x iLast).take (2 * len i0) = x i0 ++ x' i0 := by
      rw [hxx'_eq i0]
      dsimp only [x]
      rw [List.take_take, min_eq_left h2le]
    have h2 : (x' iLast).take (2 * len i0) = (s.drop (len iLast)).take (2 * len i0) := by
      dsimp only [x']
      rw [List.take_take, min_eq_left h2le]
    rw [h1, h2] at hpeq
    have hno := (hprop i0).2.2.2
    have hlen_sq : (x i0 ++ x' i0).length = 2 * len i0 := by
      rw [hxx'_eq i0, List.length_take_of_le (hprop i0).2.1]
    exact hasNoOtherPOccurrence_iff.mp hno (len iLast) (hprop iLast).1
      (by have := (hprop iLast).2.1; omega) (by rwa [hlen_sq])
  -- Step 2 (main.tex L397–400): r k = len (k+1) - len k satisfies r k ‖ x k and r k ‖ x 0.
  let r : Fin σ → ℕ := fun k ↦ len ⟨k.1 + 1, by omega⟩ - len ⟨k.1, by omega⟩
  have hr_pos : ∀ k : Fin σ, 0 < r k := by
    intro k
    have hlt := hlen_strict (show (⟨k.1, by omega⟩ : Fin (σ + 1)) < ⟨k.1 + 1, by omega⟩ from
      Nat.lt_succ_self k.1)
    dsimp only [r]
    omega
  have hr_sum : (∑ k : Fin σ, r k) = len iLast - len i0 := sum_fin_diffs len hlen_mono
  have hr_per_xk : ∀ k : Fin σ, IsPPeriod (r k) (x ⟨k.1, by omega⟩) := by
    intro k
    let ik : Fin (σ + 1) := ⟨k.1, by omega⟩
    let ik1 : Fin (σ + 1) := ⟨k.1 + 1, by omega⟩
    have hak_lt : len ik < len ik1 := hlen_strict (Nat.lt_succ_self k.1)
    have hak1_le : len ik1 ≤ len iLast := hlen_mono ik1 iLast (by change k.1 + 1 ≤ σ; omega)
    have hi0_le : len i0 ≤ len ik := hlen_mono i0 ik (Nat.zero_le _)
    have h2a_gt : len ik1 < 2 * len ik := by omega
    have hrk : r k = len ik1 - len ik := rfl
    set d : ℕ := 2 * len ik - len ik1
    have hstep1 : ParameterizedEquiv ((x ik).take (len ik - r k)) ((s.drop (len ik1)).take d) := by
      have hpeq := (hprop ik1).2.2.1.take d
      have h1 : (x ik1).take d = (x ik).take (len ik - r k) := by
        dsimp only [x]
        rw [List.take_take, List.take_take, min_eq_left (by omega), min_eq_left (by omega)]
        congr 1
        omega
      have h2 : (x' ik1).take d = (s.drop (len ik1)).take d := by
        dsimp only [x']
        rw [List.take_take, min_eq_left (by omega)]
      rwa [h1, h2] at hpeq
    have hstep2 : ParameterizedEquiv ((x ik).drop (r k)) ((s.drop (len ik1)).take d) := by
      have hpeq := (hprop ik).2.2.1.drop (r k)
      have h2 : (x' ik).drop (r k) = (s.drop (len ik1)).take d := by
        dsimp only [x']
        rw [List.drop_take, List.drop_drop, show len ik + r k = len ik1 by omega,
          show len ik - r k = d by omega]
      rwa [h2] at hpeq
    have heq := hstep1.trans hstep2.symm
    rw [← hx_len ik] at heq
    exact isPPeriod_iff_parameterizedEquiv.mpr ⟨hr_pos k, heq⟩
  have hr_per_x0 : ∀ k : Fin σ, IsPPeriod (r k) (x i0) := by
    intro k
    have hpre : x i0 <+: x ⟨k.1, by omega⟩ := by
      dsimp only [x]
      have hle : len i0 ≤ len ⟨k.1, by omega⟩ := hlen_mono i0 ⟨k.1, by omega⟩ (Nat.zero_le _)
      refine ⟨(s.drop (len i0)).take (len ⟨k.1, by omega⟩ - len i0), ?_⟩
      have h1 := drop_take_append (s := s) (a := 0) (b := len i0) (c := len ⟨k.1, by omega⟩)
        (Nat.zero_le _) hle
      simpa only [List.drop_zero, Nat.sub_zero] using h1
    exact isPPeriod_of_isInfix (hr_per_xk k) hpre.isInfix
  -- Step 3 (main.tex L402–418): p₁ ∣ r_{σ-1} and p₁ ‖ x_{σ-1}.
  let p₁ : ℕ := minPPeriod (x i0)
  have hp₁_pos : 0 < p₁ := minPPeriod_pos (x i0)
  have hp₁_per_x0 : IsPPeriod p₁ (x i0) := isPPeriod_minPPeriod (x i0)
  have hp₁_le_r : ∀ k : Fin σ, p₁ ≤ r k := fun k ↦ minPPeriod_le (hr_per_x0 k)
  let kLast : Fin σ := ⟨σ - 1, by omega⟩
  have hsum_split : (σ - 1) * p₁ + r kLast ≤ ∑ k : Fin σ, r k := by
    have h1 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ kLast)
    have h2 : (Finset.univ.erase kLast).card * p₁ ≤ ∑ k ∈ Finset.univ.erase kLast, r k := by
      calc (Finset.univ.erase kLast).card * p₁
          = ∑ _k ∈ Finset.univ.erase kLast, p₁ := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ k ∈ Finset.univ.erase kLast, r k :=
            Finset.sum_le_sum fun k _ ↦ hp₁_le_r k
    have hcard_erase : (Finset.univ.erase kLast).card = σ - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ kLast), Finset.card_univ, Fintype.card_fin]
    rw [hcard_erase] at h2
    omega
  have hp₁_dvd_rLast : p₁ ∣ r kLast := by
    by_cases hα : (alphabet (x i0)).card ≤ 1
    · have h1 : IsPPeriod 1 (x i0) :=
        IsPPeriod.of_by (isPPeriodBy_one_of_alphabet_card_le_one hα (by omega))
      have hp₁_eq_one : p₁ = 1 := le_antisymm (minPPeriod_le h1) hp₁_pos
      rw [hp₁_eq_one]
      exact one_dvd _
    · have hα_le : (alphabet (x i0)).card ≤ σ :=
        alphabet_card_le_of_isInfix (List.take_prefix _ s).isInfix
      have hmin : min p₁ (r kLast) = p₁ := min_eq_left (hp₁_le_r kLast)
      have hbound : p₁ + r kLast + min p₁ (r kLast) * ((alphabet (x i0)).card - 2) ≤
          (x i0).length := by
        rw [hmin, hx_len i0]
        have hmul : p₁ * ((alphabet (x i0)).card - 2) ≤ p₁ * (σ - 2) :=
          Nat.mul_le_mul_left p₁ (by omega)
        have hstep : p₁ + p₁ * (σ - 2) = (σ - 1) * p₁ := by
          have : σ - 1 = (σ - 2) + 1 := by omega
          rw [this, Nat.add_mul, one_mul, mul_comm p₁ (σ - 2)]
          omega
        omega
      have hgcd_per := gcd_isPPeriod hp₁_per_x0 (hr_per_x0 kLast) (by omega) hbound
      have hp₁_le_gcd : p₁ ≤ Nat.gcd p₁ (r kLast) := minPPeriod_le hgcd_per
      have hgcd_le : Nat.gcd p₁ (r kLast) ≤ p₁ := Nat.gcd_le_left (r kLast) hp₁_pos
      have hgcd_eq : Nat.gcd p₁ (r kLast) = p₁ := le_antisymm hgcd_le hp₁_le_gcd
      rw [← hgcd_eq]
      exact Nat.gcd_dvd_right p₁ (r kLast)
  have hp₁_per_xPrev : IsPPeriod p₁ (x iPrev) := by
    rcases hp₁_dvd_rLast with ⟨ℓ, hℓ⟩
    have hpre : x i0 <+: x iPrev := by
      dsimp only [x]
      have hle : len i0 ≤ len iPrev := hlen_mono i0 iPrev (Nat.zero_le _)
      refine ⟨(s.drop (len i0)).take (len iPrev - len i0), ?_⟩
      have h1 := drop_take_append (s := s) (a := 0) (b := len i0) (c := len iPrev)
        (Nat.zero_le _) hle
      simpa only [List.drop_zero, Nat.sub_zero] using h1
    have hα_le : (alphabet (x iPrev)).card ≤ σ :=
      alphabet_card_le_of_isInfix (List.take_prefix _ s).isInfix
    have hbound : p₁ * ((alphabet (x iPrev)).card - 2) + r kLast + 1 ≤ (x i0).length := by
      rw [hx_len i0]
      have hmul : p₁ * ((alphabet (x iPrev)).card - 2) ≤ p₁ * (σ - 2) :=
        Nat.mul_le_mul_left p₁ (by omega)
      have hstep : p₁ * (σ - 2) + p₁ = (σ - 1) * p₁ := by
        have : σ - 1 = (σ - 2) + 1 := by omega
        rw [this, Nat.add_mul, one_mul, mul_comm p₁ (σ - 2)]
      omega
    exact period_extension_exists (hr_per_xk kLast) hpre hp₁_per_x0 hbound (by rw [hℓ, mul_comm])
  -- Step 4 (main.tex L420–440): |x 0| ‖ x σ, p₁ ∣ |x 0|, and p₁ ‖ x σ.
  have hx0_per_xLast : IsPPeriod (len i0) (x iLast) := by
    have hdiff_lt : len iLast - len i0 < len i0 := by omega
    have hpeq := (hprop i0).2.2.1.take (len iLast - len i0)
    have h1 : (x i0).take (len iLast - len i0) = (x iLast).take ((x iLast).length - len i0) := by
      rw [hx_len iLast]
      dsimp only [x]
      rw [List.take_take, List.take_take, min_eq_left (by omega), min_eq_left (by omega)]
    have h2 : (x' i0).take (len iLast - len i0) = (x iLast).drop (len i0) := by
      dsimp only [x, x']
      rw [List.take_take, min_eq_left (by omega), List.drop_take]
    rw [h1, h2] at hpeq
    exact isPPeriod_iff_parameterizedEquiv.mpr ⟨(hprop i0).1, hpeq⟩
  have hpre_prev_last : x iPrev <+: x iLast := by
    dsimp only [x]
    have hle : len iPrev ≤ len iLast := hlen_mono iPrev iLast (by change σ - 1 ≤ σ; omega)
    refine ⟨(s.drop (len iPrev)).take (len iLast - len iPrev), ?_⟩
    have h1 := drop_take_append (s := s) (a := 0) (b := len iPrev) (c := len iLast)
      (Nat.zero_le _) hle
    simpa only [List.drop_zero, Nat.sub_zero] using h1
  have hx0_per_xPrev : IsPPeriod (len i0) (x iPrev) :=
    isPPeriod_of_isInfix hx0_per_xLast hpre_prev_last.isInfix
  have hlen_prev_ge : len i0 + (σ - 1) * p₁ ≤ len iPrev := by
    have h1 := sum_consecutive_diffs len hlen_mono (σ - 1) (Nat.sub_le σ 1)
    have h2 : (Finset.univ.filter (fun k : Fin σ ↦ k.1 < σ - 1)).card * p₁ ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin σ ↦ k.1 < σ - 1), r k := by
      calc (Finset.univ.filter (fun k : Fin σ ↦ k.1 < σ - 1)).card * p₁
          = ∑ _k ∈ Finset.univ.filter (fun k : Fin σ ↦ k.1 < σ - 1), p₁ := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin σ ↦ k.1 < σ - 1), r k :=
            Finset.sum_le_sum fun k _ ↦ hp₁_le_r k
    have hfilt_eq : Finset.univ.filter (fun k : Fin σ ↦ k.1 < σ - 1) = Finset.univ.erase kLast := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
        Fin.ext_iff, kLast]
      have hk : k.1 < σ := k.2
      omega
    have hcard_f : (Finset.univ.filter (fun k : Fin σ ↦ k.1 < σ - 1)).card = σ - 1 := by
      rw [hfilt_eq, Finset.card_erase_of_mem (Finset.mem_univ kLast), Finset.card_univ,
        Fintype.card_fin]
    rw [hcard_f] at h2
    have hlen_le : len i0 ≤ len iPrev := hlen_mono i0 iPrev (Nat.zero_le _)
    change (∑ k ∈ Finset.univ.filter (fun k : Fin σ ↦ k.1 < σ - 1), r k) =
      len iPrev - len i0 at h1
    omega
  have hp₁_le_len0 : p₁ ≤ len i0 := by
    have h0 : p₁ ≤ r ⟨0, by omega⟩ := hp₁_le_r ⟨0, by omega⟩
    have hle_sum : r ⟨0, by omega⟩ ≤ ∑ k : Fin σ, r k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    omega
  have hp₁_dvd_len0 : p₁ ∣ len i0 := by
    by_cases hα : (alphabet (x iPrev)).card ≤ 1
    · have hα0 : (alphabet (x i0)).card ≤ 1 := by
        have hpre0 : x i0 <+: x iPrev := by
          dsimp only [x]
          refine ⟨(s.drop (len i0)).take (len iPrev - len i0), ?_⟩
          have h1 := drop_take_append (s := s) (a := 0) (b := len i0) (c := len iPrev)
            (Nat.zero_le _) (hlen_mono i0 iPrev (Nat.zero_le _))
          simpa only [List.drop_zero, Nat.sub_zero] using h1
        have := alphabet_card_le_of_isInfix hpre0.isInfix
        omega
      have h1 : IsPPeriod 1 (x i0) :=
        IsPPeriod.of_by (isPPeriodBy_one_of_alphabet_card_le_one hα0 (by omega))
      have hp₁_eq_one : p₁ = 1 := le_antisymm (minPPeriod_le h1) hp₁_pos
      rw [hp₁_eq_one]
      exact one_dvd _
    · have hα_le : (alphabet (x iPrev)).card ≤ σ :=
        alphabet_card_le_of_isInfix (List.take_prefix _ s).isInfix
      have hmin : min p₁ (len i0) = p₁ := min_eq_left hp₁_le_len0
      have hbound : p₁ + len i0 + min p₁ (len i0) * ((alphabet (x iPrev)).card - 2) ≤
          (x iPrev).length := by
        rw [hmin, hx_len iPrev]
        have hmul : p₁ * ((alphabet (x iPrev)).card - 2) ≤ p₁ * (σ - 2) :=
          Nat.mul_le_mul_left p₁ (by omega)
        have hstep : p₁ + p₁ * (σ - 2) = (σ - 1) * p₁ := by
          have : σ - 1 = (σ - 2) + 1 := by omega
          rw [this, Nat.add_mul, one_mul, mul_comm p₁ (σ - 2)]
          omega
        omega
      have hgcd_per := gcd_isPPeriod hp₁_per_xPrev hx0_per_xPrev (by omega) hbound
      have hpre0 : x i0 <+: x iPrev := by
        dsimp only [x]
        refine ⟨(s.drop (len i0)).take (len iPrev - len i0), ?_⟩
        have h1 := drop_take_append (s := s) (a := 0) (b := len i0) (c := len iPrev)
          (Nat.zero_le _) (hlen_mono i0 iPrev (Nat.zero_le _))
        simpa only [List.drop_zero, Nat.sub_zero] using h1
      have hgcd_per0 := isPPeriod_of_isInfix hgcd_per hpre0.isInfix
      have hp₁_le_gcd : p₁ ≤ Nat.gcd p₁ (len i0) := minPPeriod_le hgcd_per0
      have hgcd_le : Nat.gcd p₁ (len i0) ≤ p₁ := Nat.gcd_le_left (len i0) hp₁_pos
      have hgcd_eq : Nat.gcd p₁ (len i0) = p₁ := le_antisymm hgcd_le hp₁_le_gcd
      rw [← hgcd_eq]
      exact Nat.gcd_dvd_right p₁ (len i0)
  have hp₁_per_xLast : IsPPeriod p₁ (x iLast) := by
    rcases hp₁_dvd_len0 with ⟨m, hm⟩
    have hα_le : (alphabet (x iLast)).card ≤ σ :=
      alphabet_card_le_of_isInfix (List.take_prefix _ s).isInfix
    have hbound : p₁ * ((alphabet (x iLast)).card - 2) + len i0 + 1 ≤ (x iPrev).length := by
      rw [hx_len iPrev]
      have hmul : p₁ * ((alphabet (x iLast)).card - 2) ≤ p₁ * (σ - 2) :=
        Nat.mul_le_mul_left p₁ (by omega)
      have hstep : p₁ * (σ - 2) + p₁ = (σ - 1) * p₁ := by
        have : σ - 1 = (σ - 2) + 1 := by omega
        rw [this, Nat.add_mul, one_mul, mul_comm p₁ (σ - 2)]
      omega
    exact period_extension_exists hx0_per_xLast hpre_prev_last hp₁_per_xPrev hbound
      (by rw [hm, mul_comm])
  -- Step 5 (main.tex L442–451): overlap xLast & x' 0 -> p₁ ‖ x 0 ++ x' 0,
  -- then overlap (x 0 ++ x' 0) & x' 1 -> p₁ ‖ x 1 ++ x' 1 -> contradiction.
  have hp₁_per_x0x0' : IsPPeriod p₁ (x i0 ++ x' i0) := by
    let X : List α := x i0
    let Y : List α := (s.drop (len i0)).take (len iLast - len i0)
    let Z : List α := (s.drop (len iLast)).take (2 * len i0 - len iLast)
    have hXY : X ++ Y = x iLast := by
      dsimp only [X, Y, x]
      have h1 := drop_take_append (s := s) (a := 0) (b := len i0) (c := len iLast)
        (Nat.zero_le _) (hlen_mono i0 iLast (Nat.zero_le _))
      simpa only [List.drop_zero, Nat.sub_zero] using h1
    have hYZ : Y ++ Z = x' i0 := by
      dsimp only [Y, Z, x']
      have h1 := drop_take_append (s := s) (a := len i0) (b := len iLast) (c := 2 * len i0)
        (hlen_mono i0 iLast (Nat.zero_le _)) (le_of_lt hlast_lt)
      simpa only [show 2 * len i0 - len i0 = len i0 by omega] using h1
    have hXYZ : X ++ Y ++ Z = x i0 ++ x' i0 := by
      rw [List.append_assoc, hYZ]
    have hY_len : Y.length = len iLast - len i0 :=
      List.length_take_of_le (by rw [List.length_drop]; have := (hprop iLast).2.1; omega)
    have hY_ge : p₁ * (σ - 1) + 1 ≤ Y.length := by
      rw [hY_len, ← hr_sum]
      have hge_last : p₁ ≤ r kLast := hp₁_le_r kLast
      have hmul_comm : p₁ * (σ - 1) = (σ - 1) * p₁ := mul_comm _ _
      omega
    have hYZ_per : IsPPeriod p₁ (Y ++ Z) := by
      rw [hYZ]
      exact isPPeriod_of_parameterizedEquiv hp₁_per_x0 (hprop i0).2.2.1
    have hsub_s : X ++ Y ++ Z <:+: s := by
      rw [hXYZ, hxx'_eq i0]
      exact (List.take_prefix _ s).isInfix
    have hres := overlapping_isPPeriod_of_isInfix hsub_s
      (hXY.symm ▸ hp₁_per_xLast) hYZ_per hY_ge
    rwa [hXYZ] at hres
  let i1 : Fin (σ + 1) := ⟨1, by omega⟩
  have hlen_0_lt_1 : len i0 < len i1 := hlen_strict (by change 0 < 1; omega)
  have hlen_1_le_last : len i1 ≤ len iLast := hlen_mono i1 iLast (by change 1 ≤ σ; omega)
  have hp₁_per_x1x1' : IsPPeriod p₁ (x i1 ++ x' i1) := by
    let X' : List α := x i1
    let Y' : List α := (s.drop (len i1)).take (2 * len i0 - len i1)
    let Z' : List α := (s.drop (2 * len i0)).take (2 * len i1 - 2 * len i0)
    have hX'Y' : X' ++ Y' = x i0 ++ x' i0 := by
      rw [hxx'_eq i0]
      dsimp only [X', Y', x]
      have h1 := drop_take_append (s := s) (a := 0) (b := len i1) (c := 2 * len i0)
        (Nat.zero_le _) (by omega)
      simpa only [List.drop_zero, Nat.sub_zero] using h1
    have hY'Z' : Y' ++ Z' = x' i1 := by
      dsimp only [Y', Z', x']
      have h1 := drop_take_append (s := s) (a := len i1) (b := 2 * len i0) (c := 2 * len i1)
        (by omega) (by omega)
      simpa only [show 2 * len i1 - len i1 = len i1 by omega] using h1
    have hX'Y'Z' : X' ++ Y' ++ Z' = x i1 ++ x' i1 := by
      rw [List.append_assoc, hY'Z']
    have hY'_len : Y'.length = 2 * len i0 - len i1 :=
      List.length_take_of_le (by rw [List.length_drop]; have := (hprop i0).2.1; omega)
    have hsum_tail : (σ - 1) * p₁ ≤ len iLast - len i1 := by
      let k0 : Fin σ := ⟨0, by omega⟩
      have h1 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ k0)
      have h2 : (Finset.univ.erase k0).card * p₁ ≤ ∑ k ∈ Finset.univ.erase k0, r k := by
        calc (Finset.univ.erase k0).card * p₁
            = ∑ _k ∈ Finset.univ.erase k0, p₁ := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ k ∈ Finset.univ.erase k0, r k :=
              Finset.sum_le_sum fun k _ ↦ hp₁_le_r k
      have hcard_e : (Finset.univ.erase k0).card = σ - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]
      rw [hcard_e] at h2
      have hr0 : r k0 = len i1 - len i0 := rfl
      omega
    have hY'_ge : p₁ * (σ - 1) + 1 ≤ Y'.length := by
      rw [hY'_len]
      have hmul_comm : p₁ * (σ - 1) = (σ - 1) * p₁ := mul_comm _ _
      omega
    have hp₁_per_x1 : IsPPeriod p₁ (x i1) := by
      have hpre1 : x i1 <+: x iLast := by
        dsimp only [x]
        refine ⟨(s.drop (len i1)).take (len iLast - len i1), ?_⟩
        have h1 := drop_take_append (s := s) (a := 0) (b := len i1) (c := len iLast)
          (Nat.zero_le _) hlen_1_le_last
        simpa only [List.drop_zero, Nat.sub_zero] using h1
      exact isPPeriod_of_isInfix hp₁_per_xLast hpre1.isInfix
    have hY'Z'_per : IsPPeriod p₁ (Y' ++ Z') := by
      rw [hY'Z']
      exact isPPeriod_of_parameterizedEquiv hp₁_per_x1 (hprop i1).2.2.1
    have hsub_s : X' ++ Y' ++ Z' <:+: s := by
      rw [hX'Y'Z', hxx'_eq i1]
      exact (List.take_prefix _ s).isInfix
    have hres := overlapping_isPPeriod_of_isInfix hsub_s
      (hX'Y'.symm ▸ hp₁_per_x0x0') hY'Z'_per hY'_ge
    rwa [hX'Y'Z'] at hres
  -- Final contradiction: x 0 ++ x' 0 occurs again at positive offset p₁ inside x 1 ++ x' 1.
  have hpeq_full : ParameterizedEquiv ((x i1 ++ x' i1).take ((x i1 ++ x' i1).length - p₁))
      ((x i1 ++ x' i1).drop p₁) :=
    (isPPeriod_iff_parameterizedEquiv.mp hp₁_per_x1x1').2
  have hpeq_take := hpeq_full.take (2 * len i0)
  have hp₁_le_r0 : p₁ ≤ len i1 - len i0 := hp₁_le_r ⟨0, by omega⟩
  have hlen_x1sq : (x i1 ++ x' i1).length = 2 * len i1 := by
    rw [hxx'_eq i1, List.length_take_of_le (hprop i1).2.1]
  have h1 : ((x i1 ++ x' i1).take ((x i1 ++ x' i1).length - p₁)).take (2 * len i0) =
      x i0 ++ x' i0 := by
    rw [hlen_x1sq, hxx'_eq i0, hxx'_eq i1, List.take_take, List.take_take,
      min_eq_left (by omega), min_eq_left (by omega)]
  have h2 : ((x i1 ++ x' i1).drop p₁).take (2 * len i0) = (s.drop p₁).take (2 * len i0) := by
    rw [hxx'_eq i1, List.drop_take, List.take_take, min_eq_left (by omega)]
  rw [h1, h2] at hpeq_take
  have hlen_x0sq : (x i0 ++ x' i0).length = 2 * len i0 := by
    rw [hxx'_eq i0, List.length_take_of_le (hprop i0).2.1]
  have hbound_s : p₁ + (x i0 ++ x' i0).length ≤ s.length := by
    have := (hprop i1).2.1
    omega
  exact hasNoOtherPOccurrence_iff.mp (hprop i0).2.2.2 p₁ hp₁_pos hbound_s (by rwa [hlen_x0sq])

end PrefixSquares

section MainUpperBound

variable {α : Type*} [DecidableEq α]

/-- The common length of all strings in a parameterized equivalence class. -/
private def classLen (c : Quotient (parameterizedSetoid α)) : ℕ :=
  Quotient.lift List.length (fun _ _ h ↦ (parameterizedSetoid_rel.mp h).length_eq) c

/-- **Theorem 1 (sharpened form, `thm:upperbound`, `main.tex` L233–240):**
For any string `s`, $\mathit{PS}(s) \le |\Sigma_s| \cdot (|s| - 1)$. -/
theorem numNonEquivParameterizedSquares_le (s : List α) :
    numNonEquivParameterizedSquares s ≤ (alphabet s).card * (s.length - 1) := by
  classical
  rw [numNonEquivParameterizedSquares_eq_card]
  set Q : Finset (Quotient (parameterizedSetoid α)) := pSquareClasses s
  let occPos : Quotient (parameterizedSetoid α) → Finset ℕ := fun c ↦
    (Finset.range (s.length - 1)).filter fun i ↦
      i + classLen c ≤ s.length ∧
      Quotient.mk (parameterizedSetoid α) ((s.drop i).take (classLen c)) = c
  have hocc_ne : ∀ c ∈ Q, (occPos c).Nonempty := by
    intro c hc
    rw [mem_pSquareClasses_iff] at hc
    rcases hc with ⟨w, hw, rfl⟩
    rw [mem_parameterizedSquares_iff] at hw
    rcases hw.1 with ⟨u, v, huv⟩
    have hw_ge2 : 2 ≤ w.length := hw.2.two_le_length
    have hcl : classLen (Quotient.mk (parameterizedSetoid α) w) = w.length := rfl
    refine ⟨u.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩⟩
    · rw [← huv, List.length_append, List.length_append]
      omega
    · rw [hcl, ← huv, List.length_append, List.length_append]
      omega
    · rw [hcl]
      have hslice : (s.drop u.length).take w.length = w := by
        rw [← huv, List.append_assoc, List.drop_left, List.take_left]
      rw [hslice]
  let target : Finset (Σ _ : ℕ, List α) :=
    (Finset.range (s.length - 1)).sigma fun i ↦ uniquePSquarePrefixes (s.drop i)
  let φ : (c : Quotient (parameterizedSetoid α)) → c ∈ Q → (Σ _ : ℕ, List α) := fun c hc ↦
    let i := (occPos c).max' (hocc_ne c hc)
    ⟨i, (s.drop i).take (classLen c)⟩
  have hφ_mem : ∀ (c : Quotient (parameterizedSetoid α)) (hc : c ∈ Q), φ c hc ∈ target := by
    intro c hc
    dsimp only [φ, target]
    set i : ℕ := (occPos c).max' (hocc_ne c hc)
    have hi_mem : i ∈ occPos c := Finset.max'_mem (occPos c) (hocc_ne c hc)
    rw [Finset.mem_filter] at hi_mem
    rcases hi_mem with ⟨hi_range, hi_le, hi_quot⟩
    rw [Finset.mem_sigma]
    dsimp only
    refine ⟨hi_range, ?_⟩
    rw [mem_uniquePSquarePrefixes_iff]
    refine ⟨List.take_prefix _ _, ?_, hasNoOtherPOccurrence_iff.mpr ?_⟩
    · rw [mem_pSquareClasses_iff] at hc
      rcases hc with ⟨w, hw, rfl⟩
      rw [mem_parameterizedSquares_iff] at hw
      have hpeq : ParameterizedEquiv w ((s.drop i).take (classLen (Quotient.mk _ w))) :=
        (quotient_mk_eq_iff.mp hi_quot).symm
      exact hw.2.of_parameterizedEquiv hpeq
    · intro j hj_pos hj_le hpeq
      have hlen_w : ((s.drop i).take (classLen c)).length = classLen c :=
        List.length_take_of_le (by rw [List.length_drop]; omega)
      rw [hlen_w] at hj_le
      have hcl_ge2 : 2 ≤ classLen c := by
        rw [mem_pSquareClasses_iff] at hc
        rcases hc with ⟨w, hw, rfl⟩
        rw [mem_parameterizedSquares_iff] at hw
        exact hw.2.two_le_length
      have hij_le : (i + j) + classLen c ≤ s.length := by
        rw [List.length_drop] at hj_le
        omega
      have hij_range : i + j ∈ Finset.range (s.length - 1) := by
        rw [Finset.mem_range]
        omega
      have hij_slice : (((s.drop i).drop j).take ((s.drop i).take (classLen c)).length) =
          (s.drop (i + j)).take (classLen c) := by
        rw [hlen_w, List.drop_drop]
      rw [hij_slice] at hpeq
      have hij_quot : Quotient.mk (parameterizedSetoid α)
          ((s.drop (i + j)).take (classLen c)) = c :=
        (quotient_mk_eq_iff.mpr hpeq).symm.trans hi_quot
      have hij_mem : i + j ∈ occPos c :=
        Finset.mem_filter.mpr ⟨hij_range, hij_le, hij_quot⟩
      have hle_max : i + j ≤ i := Finset.le_max' (occPos c) (i + j) hij_mem
      omega
  have hφ_inj : ∀ (c₁ : Quotient (parameterizedSetoid α)) (hc₁ : c₁ ∈ Q)
      (c₂ : Quotient (parameterizedSetoid α)) (hc₂ : c₂ ∈ Q),
      φ c₁ hc₁ = φ c₂ hc₂ → c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ heq
    have h1 := (Finset.mem_filter.mp (Finset.max'_mem (occPos c₁) (hocc_ne c₁ hc₁))).2.2
    have h2 := (Finset.mem_filter.mp (Finset.max'_mem (occPos c₂) (hocc_ne c₂ hc₂))).2.2
    have hsnd : (φ c₁ hc₁).2 = (φ c₂ hc₂).2 := congrArg Sigma.snd heq
    change (s.drop ((occPos c₁).max' (hocc_ne c₁ hc₁))).take (classLen c₁) =
      (s.drop ((occPos c₂).max' (hocc_ne c₂ hc₂))).take (classLen c₂) at hsnd
    rw [← h1, ← h2, hsnd]
  have hcard_le : Q.card ≤ target.card := Finset.card_le_card_of_injOn
    (fun c ↦ if h : c ∈ Q then φ c h else ⟨0, []⟩)
    (fun c hc ↦ by
      rw [Finset.mem_coe] at hc ⊢
      simpa only [hc, ↓reduceDIte] using hφ_mem c hc)
    (fun c₁ hc₁ c₂ hc₂ h ↦ by
      rw [Finset.mem_coe] at hc₁ hc₂
      simp only [hc₁, hc₂, ↓reduceDIte] at h
      exact hφ_inj c₁ hc₁ c₂ hc₂ h)
  have htarget_le : target.card ≤ (alphabet s).card * (s.length - 1) := by
    rw [Finset.card_sigma]
    calc ∑ i ∈ Finset.range (s.length - 1), (uniquePSquarePrefixes (s.drop i)).card
        ≤ ∑ i ∈ Finset.range (s.length - 1), (alphabet (s.drop i)).card :=
          Finset.sum_le_sum fun i _ ↦ card_uniquePSquarePrefixes_le (s.drop i)
      _ ≤ ∑ _i ∈ Finset.range (s.length - 1), (alphabet s).card :=
          Finset.sum_le_sum fun i _ ↦ alphabet_card_le_of_isInfix (List.drop_suffix i s).isInfix
      _ = (s.length - 1) * (alphabet s).card := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = (alphabet s).card * (s.length - 1) := mul_comm _ _
  exact le_trans hcard_le htarget_le

/-- **Theorem 1 (`thm:upperbound`, `main.tex` L233–236):**
For any non-empty string `s` of length $n$ containing $\sigma$ distinct characters,
$\mathit{PS}(s) < \sigma n$. -/
theorem numNonEquivParameterizedSquares_lt {s : List α} (hs : s ≠ []) :
    numNonEquivParameterizedSquares s < (alphabet s).card * s.length := by
  have hle := numNonEquivParameterizedSquares_le s
  have hσ_pos : 0 < (alphabet s).card := alphabet_card_pos_iff.mpr hs
  have hn_pos : 0 < s.length := List.length_pos_iff.mpr hs
  have hlt : (alphabet s).card * (s.length - 1) < (alphabet s).card * s.length :=
    Nat.mul_lt_mul_of_pos_left (by omega) hσ_pos
  exact lt_of_le_of_lt hle hlt

/-- Corollary for strict parameterized squares (`main.tex` L177):
For any non-empty string `s` of length $n$ containing $\sigma$ distinct characters,
$\mathit{PS}'(s) < \sigma n$. -/
theorem numNonEquivStrictParameterizedSquares_lt {s : List α} (hs : s ≠ []) :
    numNonEquivStrictParameterizedSquares s < (alphabet s).card * s.length :=
  lt_of_le_of_lt (numNonEquivStrictParameterizedSquares_le s)
    (numNonEquivParameterizedSquares_lt hs)

/-- The open conjecture $\mathit{PS}(s) < |s|$ (`main.tex` L472–474) holds unconditionally for
all unary non-empty strings ($|\Sigma_s| = 1$). -/
theorem numNonEquivParameterizedSquares_lt_length_of_alphabet_card_eq_one
    {s : List α} (hs : s ≠ []) (hσ : (alphabet s).card = 1) :
    numNonEquivParameterizedSquares s < s.length := by
  have h := numNonEquivParameterizedSquares_lt hs
  rwa [hσ, one_mul] at h

end MainUpperBound

end Papers.arxiv_2408_04920
