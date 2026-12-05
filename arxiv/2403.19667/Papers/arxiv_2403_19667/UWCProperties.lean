module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "The Camel-Banana
   Problem", arXiv:2403.19667 (v1), https://arxiv.org/abs/2403.19667v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2403_19667.UWCStrategy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Properties and Affine Representation of the UWC-Strategy

Formalizes monotonicity of the UWC eating positions `e_N ≤ ... ≤ e_1`, the half-mile span
invariant `(a)`, explicit evaluations and example configurations (`N = 3, ..., 7`), and the
N-independent affine representation `c(N) = λ_{n,0} + ∑_{i=1}^n λ_{n,i} e_{n+i}` from Michiel
de Bondt's *The Camel-Banana Problem* (`arXiv:2403.19667v1`, compiled source `cbt.tex` lines
88–139 and 150–178).

## Main declarations

- `Papers.arxiv_2403_19667.uwcEatPos_antitone`: monotonicity `e_k ≤ e_j` for `1 ≤ j ≤ k ≤ N`.
- `Papers.arxiv_2403_19667.uwcEatPos_pair_span` and
  `Papers.arxiv_2403_19667.uwcConfig_sorted_and_span`: meal-time property `(a)`.
- `Papers.arxiv_2403_19667.uwcDist_four`, `uwcDist_five`, `uwcDist_six`, `uwcDist_seven`, and
  `uwcConfig_three_examples`–`uwcConfig_seven_examples`: explicit `N = 3, ..., 7` examples.
- `Papers.arxiv_2403_19667.uwcAffineCoeff`, `uwcAffineCoeff_sum_one`, and
  `Papers.arxiv_2403_19667.uwcDist_affine_repr`: affine combination weights `λ_{n,i}` and
  representation of `c(N)` in terms of `e_{n+1}, ..., e_{2n}`.

## Source correspondence

- `cbt.tex` lines 88–90 (meal-time property `(a)`)
- `cbt.tex` lines 113–139 (explicit examples `N = 3, 4, 5, 6, 7`)
- `cbt.tex` lines 150–178 (eating-position monotonicity and affine weights `λ_{n,i}`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_19667

public section

/-- Monotonicity of UWC eating positions: `1 ≤ j ≤ k ≤ N → e_k ≤ e_j`. -/
theorem uwcEatPos_antitone {N j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hkN : k ≤ N) :
    uwcEatPos N k ≤ uwcEatPos N j := by
  suffices hstep : ∀ i, 1 ≤ i → i + 1 ≤ N → uwcEatPos N (i + 1) ≤ uwcEatPos N i by
    induction hjk with
    | refl => exact le_rfl
    | @step m hm ih =>
        exact le_trans (hstep m (Nat.le_trans hj hm) hkN) (ih (Nat.le_of_succ_le hkN))
  intro i hi1 hiN
  suffices h : ∀ d, ∀ N i, 1 ≤ i → i + 1 ≤ N → N - i = d →
      uwcEatPos N (i + 1) ≤ uwcEatPos N i from
    h (N - i) N i hi1 hiN rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro N i hi1 hiN hd
      by_cases hN2 : N = 2
      · subst hN2; obtain rfl : i = 1 := by omega
        simp
      by_cases hN3 : N = 3
      · subst hN3
        have : i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl <;> simp; norm_num
      have hN4 : 4 ≤ N := by omega
      by_cases hi1_eq : i = 1
      · subst hi1_eq
        rw [uwcEatPos_one (by omega)]
        linarith
      by_cases hi2_eq : i = 2
      · subst hi2_eq
        rw [uwcEatPos_two hN4]
        by_cases hN4_eq : N = 4
        · subst hN4_eq
          have he3 : uwcEatPos (2 * 2) 3 = 0 := uwcEatPos_even_init le_rfl (by omega) (by omega)
          have he4 : uwcEatPos (2 * 2) 4 = 0 := uwcEatPos_even_init le_rfl (by omega) (by omega)
          change uwcEatPos (2 * 2) 3 ≤
            (2 / 3) * uwcEatPos (2 * 2) 3 + (1 / 3) * uwcEatPos (2 * 2) 4 + 2 / 3
          linarith
        by_cases hN5_eq : N = 5
        · subst hN5_eq
          have he3 : uwcEatPos (2 * 2 + 1) 3 = 1 / 4 := uwcEatPos_odd_pivot le_rfl
          have he4 : uwcEatPos (2 * 2 + 1) 4 = 0 := uwcEatPos_odd_mid le_rfl (by omega) (by omega)
          change uwcEatPos (2 * 2 + 1) 3 ≤
            (2 / 3) * uwcEatPos (2 * 2 + 1) 3 + (1 / 3) * uwcEatPos (2 * 2 + 1) 4 + 2 / 3
          linarith
        have hN6 : 6 ≤ N := by omega
        rw [uwcEatPos_rec (k := 3) (by omega) hN6]
        have h65 := ih (N - 5) (by omega) N 5 (by omega) (by omega) rfl
        have h54 := ih (N - 4) (by omega) N 4 (by omega) (by omega) rfl
        have h43 := ih (N - 3) (by omega) N 3 (by omega) (by omega) rfl
        linarith
      have hi3 : 3 ≤ i := by omega
      by_cases htop : N < 2 * i
      · rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
        · have hm : 2 ≤ m := by omega
          rw [uwcEatPos_even_init hm (by omega) hiN, uwcEatPos_even_init hm (by omega) (by omega)]
        · have hm : 2 ≤ m := by omega
          by_cases hipiv : i = m + 1
          · subst hipiv
            rw [uwcEatPos_odd_mid hm (by omega) (by omega), uwcEatPos_odd_pivot hm]
            norm_num
          · by_cases hi2m : i = 2 * m
            · subst hi2m
              rw [uwcEatPos_odd_top, uwcEatPos_odd_mid hm (by omega) (by omega)]
            · rw [uwcEatPos_odd_mid hm (by omega) (by omega),
                uwcEatPos_odd_mid hm (by omega) (by omega)]
      by_cases heq2 : N = 2 * i
      · subst heq2
        rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
        · have hm : 2 ≤ m := by omega
          have he_top : uwcEatPos (2 * (2 * m)) (2 * m + 1) = 0 :=
            uwcEatPos_even_init (by omega) (by omega) (by omega)
          rw [he_top]
          exact uwcEatPos_nonneg _ _
        · have hm : 1 ≤ m := by omega
          have he_top : uwcEatPos (2 * (2 * m + 1)) (2 * m + 2) = 0 :=
            uwcEatPos_even_init (by omega) (by omega) (by omega)
          rw [he_top]
          exact uwcEatPos_nonneg _ _
      by_cases heq2p1 : N = 2 * i + 1
      · subst heq2p1
        have he_top : uwcEatPos (2 * i + 1) (i + 1) = 1 / 4 := uwcEatPos_odd_pivot (by omega)
        rw [he_top, uwcEatPos_rec (k := i) (by omega) (by omega)]
        have h1 := uwcEatPos_nonneg (2 * i + 1) (2 * i - 2)
        have h2 := uwcEatPos_nonneg (2 * i + 1) (2 * i - 1)
        have h3 := uwcEatPos_nonneg (2 * i + 1) (2 * i)
        linarith
      have h2ip2 : 2 * (i + 1) ≤ N := by omega
      rw [uwcEatPos_rec (k := i + 1) (by omega) h2ip2, uwcEatPos_rec (k := i) (by omega) (by omega)]
      have h1 := ih (N - (2 * i - 2)) (by omega) N (2 * i - 2) (by omega) (by omega) rfl
      have h2 := ih (N - (2 * i - 1)) (by omega) N (2 * i - 1) (by omega) (by omega) rfl
      have h3 := ih (N - (2 * i)) (by omega) N (2 * i) (by omega) (by omega) rfl
      have h4 := ih (N - (2 * i + 1)) (by omega) N (2 * i + 1) (by omega) (by omega) rfl
      have e1 : 2 * i - 2 + 1 = 2 * i - 1 := by omega
      have e2 : 2 * i - 1 + 1 = 2 * i := by omega
      have e3 : 2 * (i + 1) - 2 = 2 * i := by omega
      have e4 : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
      have e5 : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
      rw [e1] at h1
      rw [e2] at h2
      rw [e3, e4, e5]
      linarith

/-- For `2 ≤ m` and `2 * m ≤ N`, the difference `e_{m+1} - e_{2m}` is at most `1 / 2`. -/
theorem uwcEatPos_pair_span {N m : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ N) :
    uwcEatPos N (m + 1) - uwcEatPos N (2 * m) ≤ 1 / 2 := by
  by_cases htop : N < 2 * (m + 1)
  · have hcases : N = 2 * m ∨ N = 2 * m + 1 := by omega
    rcases hcases with rfl | rfl
    · rw [uwcEatPos_even_init hm le_rfl (by omega),
        uwcEatPos_even_init hm (by omega) le_rfl]
      norm_num
    · rw [uwcEatPos_odd_pivot hm,
        uwcEatPos_odd_mid hm (by omega) (by omega)]
      norm_num
  · have h2mp2 : 2 * (m + 1) ≤ N := by omega
    rw [uwcEatPos_rec (k := m + 1) (by omega) h2mp2]
    have ha := uwcEatPos_antitone (N := N) (by omega)
      (show 2 * m ≤ 2 * (m + 1) - 1 by omega) (by omega)
    have hb := uwcEatPos_antitone (N := N) (by omega)
      (show 2 * m ≤ 2 * (m + 1) by omega) h2mp2
    have hc : 2 * (m + 1) - 2 = 2 * m := by omega
    rw [hc]
    linarith

private theorem pairwise_le_pairList : ∀ {ps : List ℝ},
    List.Pairwise (· ≤ ·) ps → List.Pairwise (· ≤ ·) (pairList ps)
  | [], _ => by simp
  | [p], _ => by simp
  | p :: q :: rest, h => by
      rw [List.pairwise_cons] at h
      rcases h with ⟨hp, hrest⟩
      have hpq : p ≤ q := hp q List.mem_cons_self
      have ih := pairwise_le_pairList hrest
      have hmem : ∀ x ∈ pairList (q :: rest), p ≤ x := by
        intro x hx
        have hqx : q ≤ x := by
          have ih' := ih
          rw [pairList_cons, List.pairwise_cons] at ih'
          rw [pairList_cons] at hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_rfl
          · exact ih'.1 x hx'
        exact le_trans hpq hqx
      rw [pairList_cons, List.pairwise_cons, List.pairwise_cons]
      exact ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ le_rfl) (hmem x), hmem, ih⟩

/-- At every meal `t < N`, `uwcConfig N t` is sorted in non-decreasing order and its span
`getLastD 0 - headD 0` is at most `1 / 2`. -/
theorem uwcConfig_sorted_and_span {N t : ℕ} (ht : t < N) :
    List.Pairwise (· ≤ ·) (uwcConfig N t) ∧
      (uwcConfig N t).getLastD 0 - (uwcConfig N t).headD 0 ≤ 1 / 2 := by
  obtain ⟨k, hk_eq⟩ : ∃ k, N - t = k := ⟨N - t, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have ht_eq : t = N - k := by omega
  rw [ht_eq]
  rcases eq_or_ne k 1 with rfl | hk_ne1
  · by_cases hN1 : N = 1
    · subst hN1; simp
    · have h2 := uwcConfig_even_pairs (N := N) (m := 1) le_rfl (by omega)
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.sub_zero, pairList_cons,
        pairList_nil] at h2
      rw [show N - 1 = (N - 2) + 1 by omega, uwcConfig_succ, h2]
      simp
  · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm1 : 1 ≤ m := by omega
      rw [uwcConfig_even_pairs hm1 (by omega)]
      have hpw : List.Pairwise (· ≤ ·)
          (List.ofFn (fun i : Fin m ↦ uwcEatPos N (2 * m - i.val))) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_ofFn]
        simp only [List.length_ofFn] at hi hj
        exact uwcEatPos_antitone (by omega) (by omega) (by omega)
      refine ⟨pairwise_le_pairList hpw, ?_⟩
      by_cases hm_eq1 : m = 1
      · subst hm_eq1
        simp [List.ofFn_succ, List.ofFn_zero]
      · obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
        have hhead : (pairList (List.ofFn
            (fun i : Fin (r + 2) ↦ uwcEatPos N (2 * (r + 2) - i.val)))).headD 0 =
            uwcEatPos N (2 * (r + 2)) := by
          simp [List.ofFn_succ]
        have hlast : (pairList (List.ofFn
            (fun i : Fin (r + 2) ↦ uwcEatPos N (2 * (r + 2) - i.val)))).getLastD 0 =
            uwcEatPos N (r + 3) := by
          have hsplit : List.ofFn (fun i : Fin (r + 2) ↦ uwcEatPos N (2 * (r + 2) - i.val)) =
              List.ofFn (fun i : Fin (r + 1) ↦ uwcEatPos N (2 * (r + 2) - i.val)) ++
                [uwcEatPos N (r + 3)] := by
            refine List.ext_getElem (by simp) (fun j hj1 hj2 ↦ ?_)
            simp only [List.length_ofFn] at hj1
            by_cases hjr : j < r + 1
            · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hjr]), List.getElem_ofFn]
            · have hjeq : j = r + 1 := by omega
              subst hjeq
              rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
              simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
              congr 1; omega
          rw [hsplit, pairList_append, pairList_cons, pairList_nil,
            show [uwcEatPos N (r + 3), uwcEatPos N (r + 3)] =
              [uwcEatPos N (r + 3)] ++ [uwcEatPos N (r + 3)] by rfl,
            ← List.append_assoc, List.getLastD_concat]
        rw [hhead, hlast]
        exact uwcEatPos_pair_span (N := N) (m := r + 2) (by omega) (by omega)
    · have hm1 : 1 ≤ m := by omega
      by_cases htop : N = 2 * m + 1
      · subst htop
        rw [Nat.sub_self, uwcConfig_zero]
        refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
        have hhead : (List.replicate (2 * m + 1) (0 : ℝ)).headD 0 = 0 := by
          rw [List.replicate_succ]; rfl
        have hlast : ∀ n : ℕ, (List.replicate (n + 1) (0 : ℝ)).getLastD 0 = 0 := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
              rw [List.replicate_succ]
              change (0 :: 0 :: List.replicate n 0).getLast?.getD 0 = 0
              rwa [List.getLast?_cons_cons]
        rw [hhead, hlast (2 * m)]
        norm_num
      · have h2m2 : 2 * m + 2 ≤ N := by omega
        rw [uwcConfig_odd_step hm1 h2m2]
        set top := (uwcEatPos N (2 * m + 2) + uwcEatPos N (2 * m + 1) + 1) / 2
        have hpw_pairs : List.Pairwise (· ≤ ·)
            (pairList (List.ofFn (fun i : Fin m ↦ uwcEatPos N (2 * m + 1 - i.val)))) := by
          refine pairwise_le_pairList ?_
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [List.getElem_ofFn]
          simp only [List.length_ofFn] at hi hj
          exact uwcEatPos_antitone (by omega) (by omega) (by omega)
        have hle_top : ∀ x ∈ pairList (List.ofFn
            (fun i : Fin m ↦ uwcEatPos N (2 * m + 1 - i.val))), x ≤ top := by
          have hmax_le : uwcEatPos N (m + 2) ≤ top := by
            have hsp := uwcEatPos_pair_span (N := N) (m := m + 1) (by omega) (by omega)
            have hant := uwcEatPos_antitone (N := N) (j := 2 * m + 1) (k := 2 * m + 2)
              (by omega) (by omega) h2m2
            rw [show m + 1 + 1 = m + 2 by omega, show 2 * (m + 1) = 2 * m + 2 by omega] at hsp
            dsimp only [top]; linarith
          have hmem_pair : ∀ ps : List ℝ, (∀ p ∈ ps, p ≤ top) → ∀ x ∈ pairList ps, x ≤ top := by
            intro ps hps
            induction ps with
            | nil => simp
            | cons p rest ih =>
                intro x hx
                simp only [pairList_cons, List.mem_cons] at hx
                rcases hx with rfl | rfl | hx'
                · exact hps x List.mem_cons_self
                · exact hps x List.mem_cons_self
                · exact ih (fun q hq ↦ hps q (List.mem_cons_of_mem p hq)) x hx'
          refine hmem_pair _ (fun p hp ↦ ?_)
          rw [List.mem_ofFn] at hp
          rcases hp with ⟨i, rfl⟩
          exact le_trans (uwcEatPos_antitone (by omega) (by omega) (by omega)) hmax_le
        refine ⟨List.pairwise_append.mpr ⟨hpw_pairs, List.pairwise_singleton _ _,
          fun x hx y hy ↦ by rw [List.mem_singleton.mp hy]; exact hle_top x hx⟩, ?_⟩
        rw [List.getLastD_concat]
        obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
        have hhead : (pairList (List.ofFn (fun i : Fin (r + 1) ↦
            uwcEatPos N (2 * (r + 1) + 1 - i.val))) ++ [top]).headD 0 =
            uwcEatPos N (2 * (r + 1) + 1) := by
          simp [List.ofFn_succ]
        rw [hhead]
        have hant := uwcEatPos_antitone (N := N) (j := 2 * (r + 1) + 1) (k := 2 * (r + 1) + 2)
          (by omega) (by omega) h2m2
        dsimp only [top]
        linarith

/-- Penetration distance `c(4) = 8 / 3`. -/
theorem uwcDist_four : uwcDist 4 = 8 / 3 := by
  rw [uwcDist_of_pos (by omega), uwcEatPos_one (by omega), uwcEatPos_two le_rfl]
  have h3 : uwcEatPos (2 * 2) 3 = 0 := uwcEatPos_even_init le_rfl le_rfl (by omega)
  have h4 : uwcEatPos (2 * 2) 4 = 0 := uwcEatPos_even_init le_rfl (by omega) le_rfl
  change (2 / 3) * uwcEatPos (2 * 2) 3 + (1 / 3) * uwcEatPos (2 * 2) 4 + 2 / 3 + 1 + 1 = 8 / 3
  linarith

/-- Penetration distance `c(5) = 17 / 6`. -/
theorem uwcDist_five : uwcDist 5 = 17 / 6 := by
  rw [uwcDist_of_pos (by omega), uwcEatPos_one (by omega), uwcEatPos_two (by omega)]
  have h3 : uwcEatPos (2 * 2 + 1) 3 = 1 / 4 := uwcEatPos_odd_pivot le_rfl
  have h4 : uwcEatPos (2 * 2 + 1) 4 = 0 := uwcEatPos_odd_mid le_rfl le_rfl (by omega)
  change (2 / 3) * uwcEatPos (2 * 2 + 1) 3 +
    (1 / 3) * uwcEatPos (2 * 2 + 1) 4 + 2 / 3 + 1 + 1 = 17 / 6
  linarith

/-- Penetration distance `c(6) = 3`. -/
theorem uwcDist_six : uwcDist 6 = 3 := by
  rw [uwcDist_of_pos (by omega), uwcEatPos_one (by omega), uwcEatPos_two (by omega),
    uwcEatPos_rec (k := 3) (by omega) (by omega)]
  have h4 : uwcEatPos (2 * 3) 4 = 0 := uwcEatPos_even_init (by omega) le_rfl (by omega)
  have h5 : uwcEatPos (2 * 3) 5 = 0 := uwcEatPos_even_init (by omega) (by omega) (by omega)
  have h6 : uwcEatPos (2 * 3) 6 = 0 := uwcEatPos_even_init (by omega) (by omega) le_rfl
  change (2 / 3) * ((1 / 4) * uwcEatPos (2 * 3) 4 + (1 / 2) * uwcEatPos (2 * 3) 5 +
    (1 / 4) * uwcEatPos (2 * 3) 6 + 1 / 2) + (1 / 3) * uwcEatPos (2 * 3) 4 +
    2 / 3 + 1 + 1 = 3
  linarith

/-- Penetration distance `c(7) = 25 / 8`. -/
theorem uwcDist_seven : uwcDist 7 = 25 / 8 := by
  rw [uwcDist_of_pos (by omega), uwcEatPos_one (by omega), uwcEatPos_two (by omega),
    uwcEatPos_rec (k := 3) (by omega) (by omega)]
  have h4 : uwcEatPos (2 * 3 + 1) 4 = 1 / 4 := uwcEatPos_odd_pivot (by omega)
  have h5 : uwcEatPos (2 * 3 + 1) 5 = 0 := uwcEatPos_odd_mid (by omega) le_rfl (by omega)
  have h6 : uwcEatPos (2 * 3 + 1) 6 = 0 := uwcEatPos_odd_mid (by omega) (by omega) (by omega)
  change (2 / 3) * ((1 / 4) * uwcEatPos (2 * 3 + 1) 4 + (1 / 2) * uwcEatPos (2 * 3 + 1) 5 +
    (1 / 4) * uwcEatPos (2 * 3 + 1) 6 + 1 / 2) + (1 / 3) * uwcEatPos (2 * 3 + 1) 4 +
    2 / 3 + 1 + 1 = 25 / 8
  linarith

/-- Explicit meal-time configurations for `N = 3`. -/
theorem uwcConfig_three_examples :
    uwcConfig 3 0 = [0, 0, 0] ∧
    uwcConfig 3 1 = [1 / 3, 1 / 3] ∧
    uwcConfig 3 2 = [4 / 3] := by
  norm_num [uwcStep_cons4]

/-- Explicit meal-time configurations for `N = 4`. -/
theorem uwcConfig_four_examples :
    uwcConfig 4 0 = [0, 0, 0, 0] ∧
    uwcConfig 4 1 = [0, 0, 1 / 2] ∧
    uwcConfig 4 2 = [2 / 3, 2 / 3] ∧
    uwcConfig 4 3 = [5 / 3] := by
  norm_num [uwcStep_cons4]

/-- Explicit meal-time configurations for `N = 5`. -/
theorem uwcConfig_five_examples :
    uwcConfig 5 0 = [0, 0, 0, 0, 0] ∧
    uwcConfig 5 1 = [0, 0, 1 / 4, 1 / 4] ∧
    uwcConfig 5 2 = [1 / 4, 1 / 4, 5 / 8] ∧
    uwcConfig 5 3 = [5 / 6, 5 / 6] ∧
    uwcConfig 5 4 = [11 / 6] := by
  norm_num [uwcStep_cons4]

/-- Explicit meal-time configurations for `N = 6`. -/
theorem uwcConfig_six_examples :
    uwcConfig 6 0 = [0, 0, 0, 0, 0, 0] ∧
    uwcConfig 6 1 = [0, 0, 0, 0, 1 / 2] ∧
    uwcConfig 6 2 = [0, 0, 1 / 2, 1 / 2] ∧
    uwcConfig 6 3 = [1 / 2, 1 / 2, 3 / 4] ∧
    uwcConfig 6 4 = [1, 1] ∧
    uwcConfig 6 5 = [2] := by
  norm_num [uwcStep_cons4]

/-- Explicit meal-time configurations for `N = 7`. -/
theorem uwcConfig_seven_examples :
    uwcConfig 7 0 = [0, 0, 0, 0, 0, 0, 0] ∧
    uwcConfig 7 1 = [0, 0, 0, 0, 1 / 4, 1 / 4] ∧
    uwcConfig 7 2 = [0, 0, 1 / 4, 1 / 4, 1 / 2] ∧
    uwcConfig 7 3 = [1 / 4, 1 / 4, 9 / 16, 9 / 16] ∧
    uwcConfig 7 4 = [9 / 16, 9 / 16, 29 / 32] ∧
    uwcConfig 7 5 = [9 / 8, 9 / 8] ∧
    uwcConfig 7 6 = [17 / 8] := by
  norm_num [uwcStep_cons4]

/-- Affine combination coefficients `λ_{n,i}` expressing
`uwcDist N = λ_{n,0} + ∑_{i=1}^n λ_{n,i} e_{n+i}` for `n ≥ 2` and `2 * n ≤ N`. -/
noncomputable def uwcAffineCoeff : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, 0 => 8 / 3
  | 2, 1 => 2 / 3
  | 2, 2 => 1 / 3
  | 2, _ + 3 => 0
  | n + 3, 0 => uwcAffineCoeff (n + 2) 0 + (1 / 2) * uwcAffineCoeff (n + 2) 1
  | n + 3, j + 1 =>
      if j + 1 ≤ n then uwcAffineCoeff (n + 2) (j + 2)
      else if j + 1 = n + 1 then
        uwcAffineCoeff (n + 2) (n + 2) + (1 / 4) * uwcAffineCoeff (n + 2) 1
      else if j + 1 = n + 2 then (1 / 2) * uwcAffineCoeff (n + 2) 1
      else if j + 1 = n + 3 then (1 / 4) * uwcAffineCoeff (n + 2) 1
      else 0

/-- Base constant coefficient `uwcAffineCoeff 2 0 = 8 / 3`. -/
theorem uwcAffineCoeff_two_zero : uwcAffineCoeff 2 0 = 8 / 3 := by rfl

/-- Base coefficient `uwcAffineCoeff 2 1 = 2 / 3`. -/
theorem uwcAffineCoeff_two_one : uwcAffineCoeff 2 1 = 2 / 3 := by rfl

/-- Base coefficient `uwcAffineCoeff 2 2 = 1 / 3`. -/
theorem uwcAffineCoeff_two_two : uwcAffineCoeff 2 2 = 1 / 3 := by rfl

/-- Constant-term recurrence for `uwcAffineCoeff`. -/
theorem uwcAffineCoeff_add_three_zero (n : ℕ) :
    uwcAffineCoeff (n + 3) 0 =
      uwcAffineCoeff (n + 2) 0 + (1 / 2) * uwcAffineCoeff (n + 2) 1 := by
  rfl

/-- Weight recurrence for `uwcAffineCoeff`. -/
theorem uwcAffineCoeff_add_three_succ (n j : ℕ) :
    uwcAffineCoeff (n + 3) (j + 1) =
      if j + 1 ≤ n then uwcAffineCoeff (n + 2) (j + 2)
      else if j + 1 = n + 1 then
        uwcAffineCoeff (n + 2) (n + 2) + (1 / 4) * uwcAffineCoeff (n + 2) 1
      else if j + 1 = n + 2 then (1 / 2) * uwcAffineCoeff (n + 2) 1
      else if j + 1 = n + 3 then (1 / 4) * uwcAffineCoeff (n + 2) 1
      else 0 := by
  rfl

/-- The linear weights `λ_{n,1}, ..., λ_{n,n}` sum to `1` for every `n ≥ 2`. -/
theorem uwcAffineCoeff_sum_one {n : ℕ} (hn : 2 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, uwcAffineCoeff n i) = 1 := by
  obtain ⟨d, hnd⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hnd
  subst hnd
  induction d with
  | zero =>
      have hset : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hset, Finset.sum_pair (by decide)]
      rw [uwcAffineCoeff, uwcAffineCoeff]
      norm_num
  | succ d ih =>
      have hsplit : Finset.Icc 1 (d + 3) =
          insert (d + 3) (insert (d + 2) (insert (d + 1) (Finset.Icc 1 d))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot3 : d + 3 ∉ insert (d + 2) (insert (d + 1) (Finset.Icc 1 d)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : d + 2 ∉ insert (d + 1) (Finset.Icc 1 d) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot1 : d + 1 ∉ Finset.Icc 1 d := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot3, Finset.sum_insert hnot2, Finset.sum_insert hnot1]
      have hshift :
          (∑ x ∈ Finset.Icc 1 d, uwcAffineCoeff (d + 3) x) =
            ∑ y ∈ Finset.Icc 2 (d + 1), uwcAffineCoeff (d + 2) y := by
        refine Finset.sum_bij (fun x _ ↦ x + 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
        · intro x₁ _ x₂ _ h; omega
        · intro y hy; simp only [Finset.mem_Icc] at hy
          refine ⟨y - 1, ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
        · intro x hx
          simp only [Finset.mem_Icc] at hx
          obtain ⟨k, hxk⟩ := Nat.exists_eq_add_of_le hx.1
          rw [Nat.add_comm] at hxk; subst hxk
          have hk : k + 1 ≤ d := by omega
          simp [uwcAffineCoeff, hk]
      rw [hshift]
      have hd1 : uwcAffineCoeff (d + 3) (d + 1) =
          uwcAffineCoeff (d + 2) (d + 2) + (1 / 4) * uwcAffineCoeff (d + 2) 1 := by
        have h1 : ¬(d + 1 ≤ d) := by omega
        simp [uwcAffineCoeff, h1]
      have hd2 : uwcAffineCoeff (d + 3) (d + 2) = (1 / 2) * uwcAffineCoeff (d + 2) 1 := by
        have h1 : ¬(d + 2 ≤ d) := by omega
        simp [uwcAffineCoeff, h1]
      have hd3 : uwcAffineCoeff (d + 3) (d + 3) = (1 / 4) * uwcAffineCoeff (d + 2) 1 := by
        have h1 : ¬(d + 3 ≤ d) := by omega
        simp [uwcAffineCoeff, h1]
      rw [hd1, hd2, hd3]
      have hrecomb :
          uwcAffineCoeff (d + 2) (d + 2) + (∑ y ∈ Finset.Icc 2 (d + 1), uwcAffineCoeff (d + 2) y) +
            uwcAffineCoeff (d + 2) 1 =
            ∑ i ∈ Finset.Icc 1 (d + 2), uwcAffineCoeff (d + 2) i := by
        have hset : Finset.Icc 1 (d + 2) =
            insert 1 (insert (d + 2) (Finset.Icc 2 (d + 1))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn1 : (1 : ℕ) ∉ insert (d + 2) (Finset.Icc 2 (d + 1)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hn2 : d + 2 ∉ Finset.Icc 2 (d + 1) := by
          simp only [Finset.mem_Icc]; omega
        rw [hset, Finset.sum_insert hn1, Finset.sum_insert hn2]; ring
      have ih' := ih (by omega)
      linarith

/-- For all `n ≥ 2` and `2 * n ≤ N`, `uwcDist N` equals
`uwcAffineCoeff n 0 + ∑ i ∈ Finset.Icc 1 n, uwcAffineCoeff n i * uwcEatPos N (n + i)`. -/
theorem uwcDist_affine_repr {n N : ℕ} (hn : 2 ≤ n) (hN : 2 * n ≤ N) :
    uwcDist N =
      uwcAffineCoeff n 0 + ∑ i ∈ Finset.Icc 1 n, uwcAffineCoeff n i * uwcEatPos N (n + i) := by
  obtain ⟨d, hnd⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hnd
  subst hnd
  induction d with
  | zero =>
      have hset : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hset, Finset.sum_pair (by decide)]
      rw [uwcAffineCoeff, uwcAffineCoeff, uwcAffineCoeff]
      rw [uwcDist_of_pos (by omega), uwcEatPos_one (by omega), uwcEatPos_two (by omega)]
      ring
  | succ d ih =>
      rw [ih (by omega) (by omega)]
      have hsplit_prev :
          Finset.Icc 1 (d + 2) = insert 1 (insert (d + 2) (Finset.Icc 2 (d + 1))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn1_prev : (1 : ℕ) ∉ insert (d + 2) (Finset.Icc 2 (d + 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hn2_prev : d + 2 ∉ Finset.Icc 2 (d + 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit_prev, Finset.sum_insert hn1_prev, Finset.sum_insert hn2_prev]
      have hsplit_next : Finset.Icc 1 (d + 3) =
          insert (d + 3) (insert (d + 2) (insert (d + 1) (Finset.Icc 1 d))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn3 : d + 3 ∉ insert (d + 2) (insert (d + 1) (Finset.Icc 1 d)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hn2 : d + 2 ∉ insert (d + 1) (Finset.Icc 1 d) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hn1 : d + 1 ∉ Finset.Icc 1 d := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit_next, Finset.sum_insert hn3, Finset.sum_insert hn2, Finset.sum_insert hn1]
      have hshift :
          (∑ x ∈ Finset.Icc 1 d, uwcAffineCoeff (d + 3) x * uwcEatPos N (d + 3 + x)) =
            ∑ y ∈ Finset.Icc 2 (d + 1), uwcAffineCoeff (d + 2) y * uwcEatPos N (d + 2 + y) := by
        refine Finset.sum_bij (fun x _ ↦ x + 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
        · intro x₁ _ x₂ _ h; omega
        · intro y hy; simp only [Finset.mem_Icc] at hy
          refine ⟨y - 1, ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
        · intro x hx
          simp only [Finset.mem_Icc] at hx
          obtain ⟨k, hxk⟩ := Nat.exists_eq_add_of_le hx.1
          rw [Nat.add_comm] at hxk; subst hxk
          have hk : k + 1 ≤ d := by omega
          have hidx : d + 3 + (k + 1) = d + 2 + (k + 1 + 1) := by omega
          simp [uwcAffineCoeff, hk, hidx]
      rw [hshift]
      have hd0 : uwcAffineCoeff (d + 3) 0 =
          uwcAffineCoeff (d + 2) 0 + (1 / 2) * uwcAffineCoeff (d + 2) 1 := by
        rw [uwcAffineCoeff]
      have hd1 : uwcAffineCoeff (d + 3) (d + 1) =
          uwcAffineCoeff (d + 2) (d + 2) + (1 / 4) * uwcAffineCoeff (d + 2) 1 := by
        have h1 : ¬(d + 1 ≤ d) := by omega
        simp [uwcAffineCoeff, h1]
      have hd2 : uwcAffineCoeff (d + 3) (d + 2) = (1 / 2) * uwcAffineCoeff (d + 2) 1 := by
        have h1 : ¬(d + 2 ≤ d) := by omega
        simp [uwcAffineCoeff, h1]
      have hd3 : uwcAffineCoeff (d + 3) (d + 3) = (1 / 4) * uwcAffineCoeff (d + 2) 1 := by
        have h1 : ¬(d + 3 ≤ d) := by omega
        simp [uwcAffineCoeff, h1]
      rw [hd0, hd1, hd2, hd3]
      have hrec :
          uwcEatPos N (d + 2 + 1) =
            (1 / 4) * uwcEatPos N (d + 3 + (d + 1)) +
              (1 / 2) * uwcEatPos N (d + 3 + (d + 2)) +
              (1 / 4) * uwcEatPos N (d + 3 + (d + 3)) + 1 / 2 := by
        have h := uwcEatPos_rec (N := N) (k := d + 3) (by omega) hN
        have h0 : d + 2 + 1 = d + 3 := by omega
        have h1 : 2 * (d + 3) - 2 = d + 3 + (d + 1) := by omega
        have h2 : 2 * (d + 3) - 1 = d + 3 + (d + 2) := by omega
        have h3 : 2 * (d + 3) = d + 3 + (d + 3) := by omega
        rw [h0, h1, h2, h3] at h
        exact h
      have hidx_last : d + 2 + (d + 2) = d + 3 + (d + 1) := by omega
      rw [hrec, hidx_last]
      ring

end

end Papers.arxiv_2403_19667
