module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Vojtěch Rödl, Mathias
   Schacht, "Ramsey-type problems for generalised Sidon sets", arXiv:2409.04809,
   https://arxiv.org/abs/2409.04809, DOI: https://doi.org/10.1090/proc/17675. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04809.Defs

/-!
# Explicit $B_{k,\ell}$-Set Witness (Non-Vacuity for Clause `(iv)` Refutation)

Constructive witness proving that for all integers $k, \ell \ge 2$, there exists a nonempty
$B_{k,\ell}$-set $X \subseteq \mathbb{N}$ under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), establishing non-vacuity of the hypotheses of
`Papers.arxiv_2409_04809.not_theorem_1_1_literal_clause_iv`.

## Main declarations

* `exists_isBklSet_of_le`: for all integers `k, l ≥ 2`, constructs an explicit nonempty
  $B_{k,\ell}$-set `X ⊆ ℕ` on standard Lean axioms.

## Source correspondence

Source preprint: `arXiv:2409.04809` (`main.tex`).
* Formalization-side non-vacuity witness supporting `not_theorem_1_1_literal_clause_iv`
  (Theorem 1.1, clause `(iv)`, line 460).
-/

public section

namespace Papers.arxiv_2409_04809

open Finset

private def witnessBase (k : ℕ) : ℕ := k * k + 1

private def witnessBlockSum (k l : ℕ) (j : Fin l) : ℕ :=
  ∑ i : Fin (k - 1), witnessBase k ^ (j.val * (k - 1) + i.val)

private def witnessLargeVal (k l : ℕ) (j : Fin l) : ℕ :=
  witnessBase k ^ (l * (k - 1) + 2) - witnessBlockSum k l j

private def witnessBklSet (k l : ℕ) : Set ℕ :=
  (Set.range fun p : Fin l × Fin (k - 1) ↦ witnessBase k ^ (p.1.val * (k - 1) + p.2.val)) ∪
    (Set.range (witnessLargeVal k l))

private lemma two_mul_lt_witnessBase {k : ℕ} (hk : 2 ≤ k) : 2 * k < witnessBase k := by
  dsimp [witnessBase]; nlinarith

private lemma two_le_witnessBase {k : ℕ} (hk : 2 ≤ k) : 2 ≤ witnessBase k := by
  have := two_mul_lt_witnessBase hk; omega

private lemma witnessExp_lt {k l : ℕ} (j : Fin l) (i : Fin (k - 1)) :
    j.val * (k - 1) + i.val < l * (k - 1) := by
  calc j.val * (k - 1) + i.val < j.val * (k - 1) + (k - 1) := Nat.add_lt_add_left i.isLt _
    _ = (j.val + 1) * (k - 1) := by ring
    _ ≤ l * (k - 1) := Nat.mul_le_mul_right _ j.isLt

private lemma two_mul_k_mul_pow_lt_pow_add_two {k l : ℕ} (hk : 2 ≤ k) :
    2 * k * witnessBase k ^ (l * (k - 1)) < witnessBase k ^ (l * (k - 1) + 2) := by
  have hm := two_le_witnessBase hk
  have h2k := two_mul_lt_witnessBase hk
  have h1 : 2 * k < witnessBase k * witnessBase k := by nlinarith
  calc 2 * k * witnessBase k ^ (l * (k - 1))
      < witnessBase k * witnessBase k * witnessBase k ^ (l * (k - 1)) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega))
    _ = witnessBase k ^ (l * (k - 1) + 2) := by rw [pow_add]; ring

private lemma witnessBlockSum_lt_pow {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (j : Fin l) :
    witnessBlockSum k l j < witnessBase k ^ (l * (k - 1)) := by
  have hm := two_le_witnessBase hk
  have hkm : k - 1 < witnessBase k := by have := two_mul_lt_witnessBase hk; omega
  have hD : 1 ≤ l * (k - 1) := Nat.mul_pos (by omega) (by omega)
  calc witnessBlockSum k l j
      ≤ ∑ _ : Fin (k - 1), witnessBase k ^ (l * (k - 1) - 1) := Finset.sum_le_sum fun i _ ↦
          Nat.pow_le_pow_right (by omega) (Nat.le_pred_of_lt (witnessExp_lt j i))
    _ = (k - 1) * witnessBase k ^ (l * (k - 1) - 1) := by simp
    _ < witnessBase k * witnessBase k ^ (l * (k - 1) - 1) :=
          Nat.mul_lt_mul_of_pos_right hkm (Nat.pow_pos (by omega))
    _ = witnessBase k ^ ((l * (k - 1) - 1) + 1) := by rw [← pow_succ']
    _ = witnessBase k ^ (l * (k - 1)) := by rw [Nat.sub_add_cancel hD]

private lemma witnessLargeVal_bounds {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (j : Fin l) :
    witnessBlockSum k l j < witnessBase k ^ (l * (k - 1) + 2) ∧
      witnessBase k ^ (l * (k - 1)) < witnessLargeVal k l j := by
  have hS := witnessBlockSum_lt_pow hk hl j
  have hN := two_mul_k_mul_pow_lt_pow_add_two (l := l) hk
  have h2 : 2 * witnessBase k ^ (l * (k - 1)) ≤ 2 * k * witnessBase k ^ (l * (k - 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp [witnessLargeVal]; omega

private lemma strictMono_witnessBlockSum {k l : ℕ} (hk : 2 ≤ k) :
    StrictMono (witnessBlockSum k l) := by
  intro j₁ j₂ hj
  have hm := two_le_witnessBase hk
  have hkm : k - 1 < witnessBase k := by have := two_mul_lt_witnessBase hk; omega
  have hk1 : 1 ≤ k - 1 := by omega
  have hup : witnessBlockSum k l j₁ < witnessBase k ^ ((j₁.val + 1) * (k - 1)) := by
    calc witnessBlockSum k l j₁
        ≤ ∑ _ : Fin (k - 1), witnessBase k ^ (j₁.val * (k - 1) + (k - 2)) :=
            Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_right (by omega) (by have := i.isLt; omega)
      _ = (k - 1) * witnessBase k ^ (j₁.val * (k - 1) + (k - 2)) := by simp
      _ < witnessBase k * witnessBase k ^ (j₁.val * (k - 1) + (k - 2)) :=
            Nat.mul_lt_mul_of_pos_right hkm (Nat.pow_pos (by omega))
      _ = witnessBase k ^ (j₁.val * (k - 1) + (k - 2) + 1) := by rw [← pow_succ']
      _ = witnessBase k ^ ((j₁.val + 1) * (k - 1)) := by
            congr 1; calc j₁.val * (k - 1) + (k - 2) + 1 = j₁.val * (k - 1) + (k - 1) := by omega
              _ = (j₁.val + 1) * (k - 1) := by ring
  have hlo : witnessBase k ^ ((j₁.val + 1) * (k - 1)) ≤ witnessBlockSum k l j₂ :=
    (Nat.pow_le_pow_right (by omega)
        (by simpa using Nat.mul_le_mul_right _ (Fin.lt_def.mp hj))).trans
      (Finset.single_le_sum (f := fun i : Fin (k - 1) ↦ witnessBase k ^ (j₂.val * (k - 1) + i.val))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hk1⟩ : Fin (k - 1))))
  exact lt_of_lt_of_le hup hlo

private lemma witnessLargeVal_injective {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    Function.Injective (witnessLargeVal k l) := by
  have hanti : StrictAnti (witnessLargeVal k l) := fun a b hab ↦ by
    have hs := strictMono_witnessBlockSum (l := l) hk hab
    have hleN := (witnessLargeVal_bounds hk hl b).1.le
    dsimp [witnessLargeVal]; omega
  exact hanti.injective

private def witnessRep (k l : ℕ) (j : Fin l) : Fin k → ℕ := fun r ↦
  if r.val < k - 1 then witnessBase k ^ (j.val * (k - 1) + r.val) else witnessLargeVal k l j

private lemma witnessRep_mem {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (j : Fin l) :
    witnessRep k l j ∈
      orderedAddRepSet (witnessBklSet k l) k (witnessBase k ^ (l * (k - 1) + 2)) := by
  refine ⟨fun r ↦ ?_, fun r₁ r₂ hr12 ↦ ?_, ?_⟩
  · dsimp [witnessRep]; split_ifs with hr
    · exact Or.inl ⟨(j, ⟨r.val, hr⟩), rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · dsimp [witnessRep]; split_ifs with h1 h2 h2
    · exact Nat.pow_le_pow_right (by have := two_le_witnessBase hk; omega)
        (Nat.add_le_add_left hr12 _)
    · exact (lt_trans (Nat.pow_lt_pow_right (two_le_witnessBase hk)
        (witnessExp_lt j ⟨r₁.val, h1⟩)) (witnessLargeVal_bounds hk hl j).2).le
    · have : r₁.val ≤ r₂.val := hr12; omega
    · exact le_rfl
  · rw [← (Equiv.sum_comp (finCongr (by omega : (k - 1) + 1 = k)) (witnessRep k l j)),
      Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin (k - 1), witnessRep k l j (finCongr (by omega) i.castSucc) =
        witnessBlockSum k l j := Finset.sum_congr rfl fun i _ ↦ by dsimp [witnessRep]; simp [i.isLt]
    have h2 : witnessRep k l j (finCongr (by omega) (Fin.last (k - 1))) =
        witnessLargeVal k l j := by dsimp [witnessRep]; simp
    rw [h1, h2]; have := (witnessLargeVal_bounds hk hl j).1.le; dsimp [witnessLargeVal]; omega

private lemma witnessRep_injective {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    Function.Injective (witnessRep k l) := fun j₁ j₂ heq ↦ by
  have hlast := congrFun heq ⟨k - 1, by omega⟩
  dsimp [witnessRep] at hlast; simp only [lt_self_iff_false, ↓reduceIte] at hlast
  exact witnessLargeVal_injective hk hl hlast

private def witnessLargeCount (k l : ℕ) (x : Fin k → ℕ) : ℕ :=
  #{r : Fin k | witnessBase k ^ (l * (k - 1)) < x r}

private def witnessLargeMult (k l : ℕ) (x : Fin k → ℕ) (j : Fin l) : ℕ :=
  #{r : Fin k | x r = witnessLargeVal k l j}

private def witnessSmallMult (k : ℕ) (x : Fin k → ℕ) (t : ℕ) : ℕ :=
  #{r : Fin k | x r = witnessBase k ^ t}

private abbrev witnessInBlock (k j t : ℕ) : Prop :=
  j * (k - 1) ≤ t ∧ t < (j + 1) * (k - 1)

private def witnessBlockMult (k l : ℕ) (x : Fin k → ℕ) (t : ℕ) : ℕ :=
  ∑ j : Fin l, if witnessInBlock k j.val t then witnessLargeMult k l x j else 0

private def witnessCoeff (k l : ℕ) (x : Fin k → ℕ) (t : ℕ) : ℤ :=
  if t = l * (k - 1) + 2 then (witnessLargeCount k l x : ℤ)
  else if t < l * (k - 1) then (witnessSmallMult k x t : ℤ) - (witnessBlockMult k l x t : ℤ)
  else 0

private lemma witness_mem_small_exp {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) {v : ℕ}
    (hv : v ∈ witnessBklSet k l) (hnot : ¬ witnessBase k ^ (l * (k - 1)) < v) :
    ∃ t ∈ Finset.range (l * (k - 1)), v = witnessBase k ^ t := by
  rcases hv with ⟨⟨j, i⟩, hij⟩ | ⟨j, hj⟩
  · dsimp only at hij
    exact ⟨j.val * (k - 1) + i.val, Finset.mem_range.mpr (witnessExp_lt j i), hij.symm⟩
  · exact absurd (hj ▸ (witnessLargeVal_bounds hk hl j).2) hnot

private lemma witness_mem_large_idx {k l : ℕ} (hk : 2 ≤ k) {v : ℕ}
    (hv : v ∈ witnessBklSet k l) (hlarge : witnessBase k ^ (l * (k - 1)) < v) :
    ∃ j : Fin l, v = witnessLargeVal k l j := by
  rcases hv with ⟨⟨j, i⟩, hij⟩ | ⟨j, hj⟩
  · dsimp only at hij
    have hlt := Nat.pow_lt_pow_right (two_le_witnessBase hk) (witnessExp_lt j i); omega
  · exact ⟨j, hj.symm⟩

private lemma witnessSmallMult_sum_mul {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {x : Fin k → ℕ} (hx : ∀ r, x r ∈ witnessBklSet k l)
    (f g : ℕ → ℤ) (hfg : ∀ r t, x r = witnessBase k ^ t → f t = g (x r)) :
    ∑ t ∈ Finset.range (l * (k - 1)), (witnessSmallMult k x t : ℤ) * f t =
      ∑ r : Fin k, if ¬ witnessBase k ^ (l * (k - 1)) < x r then g (x r) else 0 := by
  have hm := two_le_witnessBase hk
  simp_rw [witnessSmallMult, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hlarge : witnessBase k ^ (l * (k - 1)) < x r
  · simp only [hlarge, not_true_eq_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hlt := Nat.pow_lt_pow_right hm (Finset.mem_range.mp ht)
    split_ifs with heq <;> [omega; rfl]
  · simp only [hlarge, not_false_eq_true, ↓reduceIte]
    obtain ⟨t₀, ht₀, hxt₀⟩ := witness_mem_small_exp hk hl (hx r) hlarge
    rw [Finset.sum_eq_single t₀]
    · simp [hxt₀, hfg r t₀ hxt₀]
    · intro t _ hne; split_ifs with heq
      · exact (hne (Nat.pow_right_injective hm (heq.symm.trans hxt₀))).elim
      · rfl
    · intro hnot; exact (hnot ht₀).elim

private lemma witnessLargeMult_sum_mul {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {x : Fin k → ℕ} (hx : ∀ r, x r ∈ witnessBklSet k l)
    (f : Fin l → ℤ) (g : ℕ → ℤ) (hfg : ∀ r j, x r = witnessLargeVal k l j → f j = g (x r)) :
    ∑ j : Fin l, (witnessLargeMult k l x j : ℤ) * f j =
      ∑ r : Fin k, if witnessBase k ^ (l * (k - 1)) < x r then g (x r) else 0 := by
  simp_rw [witnessLargeMult, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hlarge : witnessBase k ^ (l * (k - 1)) < x r
  · simp only [hlarge, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := witness_mem_large_idx hk (hx r) hlarge
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀, hfg r j₀ hj₀]
    · intro j _ hne; split_ifs with heq
      · exact (hne (witnessLargeVal_injective hk hl (heq.symm.trans hj₀))).elim
      · rfl
    · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
  · simp only [hlarge, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hgt := (witnessLargeVal_bounds hk hl j).2
    split_ifs with heq <;> [omega; rfl]

private lemma witnessSmallMult_sum_eq {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {x : Fin k → ℕ} (hx : ∀ r, x r ∈ witnessBklSet k l) :
    ∑ t ∈ Finset.range (l * (k - 1)), witnessSmallMult k x t = k - witnessLargeCount k l x := by
  have hz := witnessSmallMult_sum_mul hk hl hx (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  simp only [mul_one, ← Nat.cast_sum] at hz
  have hcard : (∑ r : Fin k, if ¬ witnessBase k ^ (l * (k - 1)) < x r then (1 : ℤ) else 0) =
      (#{r : Fin k | ¬ witnessBase k ^ (l * (k - 1)) < x r} : ℤ) := by
    rw [Finset.card_filter]; push_cast; rfl
  have hnat := Int.ofNat.inj (hz.trans hcard)
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun r ↦ witnessBase k ^ (l * (k - 1)) < x r)
  rw [Finset.card_univ, Fintype.card_fin] at hpart; dsimp [witnessLargeCount]; omega

private lemma witnessLargeMult_sum_eq {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {x : Fin k → ℕ} (hx : ∀ r, x r ∈ witnessBklSet k l) :
    ∑ j : Fin l, witnessLargeMult k l x j = witnessLargeCount k l x := by
  have hz := witnessLargeMult_sum_mul hk hl hx (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  simp only [mul_one, ← Nat.cast_sum] at hz
  have hcard : (∑ r : Fin k, if witnessBase k ^ (l * (k - 1)) < x r then (1 : ℤ) else 0) =
      (witnessLargeCount k l x : ℤ) := by
    dsimp [witnessLargeCount]; rw [Finset.card_filter]; push_cast; rfl
  exact Int.ofNat.inj (hz.trans hcard)

private lemma filter_range_witnessInBlock {k l : ℕ} (j : Fin l) :
    (Finset.range (l * (k - 1))).filter (witnessInBlock k j.val) =
      Finset.Ico (j.val * (k - 1)) ((j.val + 1) * (k - 1)) := by
  ext t; simp only [Finset.mem_filter, Finset.mem_range, witnessInBlock, Finset.mem_Ico]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h.2 (Nat.mul_le_mul_right _ j.isLt), h⟩⟩

private lemma witnessBlockSum_eq_sum_range {k l : ℕ} (j : Fin l) :
    (witnessBlockSum k l j : ℤ) =
      ∑ t ∈ Finset.range (l * (k - 1)),
        (if witnessInBlock k j.val t then (1 : ℤ) else 0) * (witnessBase k : ℤ) ^ t := by
  have h1 : ∑ t ∈ Finset.range (l * (k - 1)),
      (if witnessInBlock k j.val t then (1 : ℤ) else 0) * (witnessBase k : ℤ) ^ t =
      ∑ t ∈ Finset.Ico (j.val * (k - 1)) ((j.val + 1) * (k - 1)), (witnessBase k : ℤ) ^ t := by
    simp_rw [ite_mul, one_mul, zero_mul]; rw [← Finset.sum_filter, filter_range_witnessInBlock]
  rw [h1]; dsimp [witnessBlockSum]; push_cast
  have hmul : (j.val + 1) * (k - 1) = j.val * (k - 1) + (k - 1) := by ring
  refine Finset.sum_bij (fun (i : Fin (k - 1)) _ ↦ j.val * (k - 1) + i.val)
    (fun i _ ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by have := i.isLt; omega⟩)
    (fun a _ b _ h ↦ Fin.ext (by omega))
    (fun t ht ↦ ⟨(⟨t - j.val * (k - 1), by have := Finset.mem_Ico.mp ht; omega⟩ : Fin (k - 1)),
      Finset.mem_univ _, by have := Finset.mem_Ico.mp ht; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma witnessCoeff_sum_eq {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {x : Fin k → ℕ} (hx : ∀ r, x r ∈ witnessBklSet k l) :
    ∑ t ∈ Finset.range (l * (k - 1) + 3), witnessCoeff k l x t * (witnessBase k : ℤ) ^ t =
      ∑ r : Fin k, (x r : ℤ) := by
  let D := l * (k - 1)
  have hsplit : ∑ t ∈ Finset.range (D + 3), witnessCoeff k l x t * (witnessBase k : ℤ) ^ t =
      (∑ t ∈ Finset.range D, (witnessSmallMult k x t : ℤ) * (witnessBase k : ℤ) ^ t) -
      (∑ t ∈ Finset.range D, (witnessBlockMult k l x t : ℤ) * (witnessBase k : ℤ) ^ t) +
      (witnessLargeCount k l x : ℤ) * (witnessBase k : ℤ) ^ (D + 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hD0 : witnessCoeff k l x D = 0 := by simp [witnessCoeff, D]
    have hD1 : witnessCoeff k l x (D + 1) = 0 := by simp [witnessCoeff, D]
    have hD2 : witnessCoeff k l x (D + 2) = (witnessLargeCount k l x : ℤ) := by
      simp [witnessCoeff, D]
    have hr : ∑ t ∈ Finset.range D, witnessCoeff k l x t * (witnessBase k : ℤ) ^ t =
        ∑ t ∈ Finset.range D, ((witnessSmallMult k x t : ℤ) - (witnessBlockMult k l x t : ℤ)) *
          (witnessBase k : ℤ) ^ t := Finset.sum_congr rfl fun t ht ↦ by
      have htD := Finset.mem_range.mp ht; have hne : t ≠ D + 2 := by omega
      simp [witnessCoeff, D, htD, hne]
    simp_rw [sub_mul, Finset.sum_sub_distrib] at hr
    rw [hr, hD0, hD1, hD2]; ring
  have hbm : ∑ j : Fin l, (witnessLargeMult k l x j : ℤ) * (witnessBlockSum k l j : ℤ) =
      ∑ t ∈ Finset.range D, (witnessBlockMult k l x t : ℤ) * (witnessBase k : ℤ) ^ t := by
    simp_rw [witnessBlockSum_eq_sum_range, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp [witnessBlockMult]; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hsm := witnessSmallMult_sum_mul hk hl hx (fun t ↦ (witnessBase k : ℤ) ^ t)
    (fun v ↦ (v : ℤ)) (fun r t h ↦ by rw [h, Nat.cast_pow])
  have hlg := witnessLargeMult_sum_mul hk hl hx (fun j ↦ (witnessLargeVal k l j : ℤ))
    (fun v ↦ (v : ℤ)) (fun r j h ↦ by rw [h])
  have hlg_exp : ∑ j : Fin l, (witnessLargeMult k l x j : ℤ) * (witnessLargeVal k l j : ℤ) =
      (witnessLargeCount k l x : ℤ) * (witnessBase k : ℤ) ^ (D + 2) -
        ∑ t ∈ Finset.range D, (witnessBlockMult k l x t : ℤ) * (witnessBase k : ℤ) ^ t := by
    have hterm : ∀ j : Fin l, (witnessLargeVal k l j : ℤ) =
        (witnessBase k : ℤ) ^ (D + 2) - (witnessBlockSum k l j : ℤ) := fun j ↦ by
      dsimp [witnessLargeVal, D]
      rw [Int.ofNat_sub (witnessLargeVal_bounds hk hl j).1.le]; push_cast; rfl
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hbm]
    rw [← Nat.cast_sum, witnessLargeMult_sum_eq hk hl hx]
  have hrhs : ∑ r : Fin k, (x r : ℤ) =
      (∑ r : Fin k, if witnessBase k ^ (l * (k - 1)) < x r then (x r : ℤ) else 0) +
      (∑ r : Fin k, if ¬ witnessBase k ^ (l * (k - 1)) < x r then (x r : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> omega
  rw [hsplit, hrhs, ← hlg, ← hsm, hlg_exp]; ring

private lemma abs_witnessCoeff_le {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {x : Fin k → ℕ} (hx : ∀ r, x r ∈ witnessBklSet k l) (t : ℕ) :
    |witnessCoeff k l x t| ≤ (k : ℤ) := by
  have hlc : witnessLargeCount k l x ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  have hsm : witnessSmallMult k x t ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  have hbm : witnessBlockMult k l x t ≤ k :=
    (Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega).trans
      ((witnessLargeMult_sum_eq hk hl hx).trans_le hlc)
  dsimp [witnessCoeff]
  split_ifs <;> [exact abs_le.mpr ⟨by omega, by omega⟩;
    exact abs_le.mpr ⟨by omega, by omega⟩; simp]

private lemma witnessBlockMult_eq_witnessLargeMult {k l : ℕ} (x : Fin k → ℕ)
    (j₀ : Fin l) (i : Fin (k - 1)) :
    witnessBlockMult k l x (j₀.val * (k - 1) + i.val) = witnessLargeMult k l x j₀ := by
  dsimp [witnessBlockMult]
  have hmul : (j₀.val + 1) * (k - 1) = j₀.val * (k - 1) + (k - 1) := by ring
  rw [Finset.sum_eq_single j₀]
  · have hin : witnessInBlock k j₀.val (j₀.val * (k - 1) + i.val) :=
      ⟨Nat.le_add_right _ _, by have := i.isLt; omega⟩
    simp [hin]
  · intro j _ hne
    have hnot : ¬ witnessInBlock k j.val (j₀.val * (k - 1) + i.val) := by
      rintro ⟨hlo, hhi⟩; rcases lt_trichotomy j.val j₀.val with hlt | heq | hgt
      · have h1 : (j.val + 1) * (k - 1) ≤ j₀.val * (k - 1) := Nat.mul_le_mul_right _ hlt; omega
      · exact hne (Fin.ext heq)
      · have h1 : (j₀.val + 1) * (k - 1) ≤ j.val * (k - 1) := Nat.mul_le_mul_right _ hgt
        have := i.isLt; omega
    simp [hnot]
  · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim

private lemma witness_base_m_eq_of_sum_eq {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {x y : Fin k → ℕ} (hx : ∀ r, x r ∈ witnessBklSet k l) (hy : ∀ r, y r ∈ witnessBklSet k l)
    (hsum : ∑ r, x r = ∑ r, y r) :
    witnessLargeCount k l x = witnessLargeCount k l y ∧
      ∀ t < l * (k - 1),
        witnessSmallMult k x t + witnessBlockMult k l y t =
          witnessSmallMult k y t + witnessBlockMult k l x t := by
  have hm := two_le_witnessBase hk; have h2k := two_mul_lt_witnessBase hk
  let a : ℕ → ℤ := fun t ↦ witnessCoeff k l x t - witnessCoeff k l y t
  have ha : ∀ t ∈ Finset.range (l * (k - 1) + 3), |a t| < (witnessBase k : ℤ) := fun t _ ↦
    (abs_sub _ _).trans_lt (lt_of_le_of_lt
      (add_le_add (abs_witnessCoeff_le hk hl hx t) (abs_witnessCoeff_le hk hl hy t)) (by omega))
  have hasum : ∑ t ∈ Finset.range (l * (k - 1) + 3), a t * (witnessBase k : ℤ) ^ t = 0 := by
    simp_rw [a, sub_mul, Finset.sum_sub_distrib]
    rw [witnessCoeff_sum_eq hk hl hx, witnessCoeff_sum_eq hk hl hy]
    have hsumz : (∑ r : Fin k, (x r : ℤ)) = ∑ r : Fin k, (y r : ℤ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum, hsum]
    rw [hsumz, sub_self]
  have hzero := int_eq_zero_of_sum_finset_mul_pow_eq_zero hm ha hasum
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hz := hzero (l * (k - 1) + 2) (Finset.mem_range.mpr (by omega))
    dsimp [a, witnessCoeff] at hz; simp only [↓reduceIte] at hz; omega
  · have hz := hzero t (Finset.mem_range.mpr (by omega))
    have hne : t ≠ l * (k - 1) + 2 := by omega
    dsimp [a, witnessCoeff] at hz; simp only [hne, ht, ↓reduceIte] at hz; omega

private lemma witness_eq_of_mult_eq {k l : ℕ}
    {x y : Fin k → ℕ} (hx : ∀ r, x r ∈ witnessBklSet k l) (hy : ∀ r, y r ∈ witnessBklSet k l)
    (hx_mono : Monotone x) (hy_mono : Monotone y)
    (hsm : ∀ t < l * (k - 1), witnessSmallMult k x t = witnessSmallMult k y t)
    (hlg : ∀ j : Fin l, witnessLargeMult k l x j = witnessLargeMult k l y j) : x = y := by
  have hcount : ∀ v : ℕ, #{r : Fin k | x r = v} = #{r : Fin k | y r = v} := fun v ↦ by
    by_cases hv : v ∈ witnessBklSet k l
    · rcases hv with ⟨⟨j, i⟩, rfl⟩ | ⟨j, rfl⟩
      · exact hsm _ (witnessExp_lt j i)
      · exact hlg j
    · exact (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ↦
        show x r ≠ v from fun h ↦ hv (h ▸ hx r))).trans (Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun r _ ↦ show y r ≠ v from fun h ↦ hv (h ▸ hy r))).symm
  have hle_eq : ∀ w : ℕ, #{r : Fin k | x r ≤ w} = #{r : Fin k | y r ≤ w} := fun w ↦ by
    have hcard : ∀ z : Fin k → ℕ, #{r : Fin k | z r ≤ w} =
        ∑ v ∈ Finset.range (w + 1), #{r : Fin k | z r = v} := fun z ↦ by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]
    rw [hcard x, hcard y]; exact Finset.sum_congr rfl fun v _ ↦ hcount v
  have hlt_imp : ∀ (a b : Fin k → ℕ), Monotone a → Monotone b →
      (∀ w, #{r : Fin k | a r ≤ w} = #{r : Fin k | b r ≤ w}) → ∀ r, ¬ a r < b r :=
    fun a b ha hb heq r hlt ↦ by
      have h1 : Finset.univ.filter (fun i : Fin k ↦ i ≤ r) ⊆
          Finset.univ.filter (fun i : Fin k ↦ a i ≤ a r) := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ha hi
      have h2 : Finset.univ.filter (fun i : Fin k ↦ b i ≤ a r) ⊆
          Finset.univ.filter (fun i : Fin k ↦ i < r) := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hnot
        exact absurd (lt_of_le_of_lt ((hb (not_lt.mp hnot)).trans hi) hlt) (lt_irrefl _)
      have hss : Finset.univ.filter (fun i : Fin k ↦ i < r) ⊂
          Finset.univ.filter (fun i : Fin k ↦ i ≤ r) :=
        (Finset.ssubset_iff_of_subset fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact le_of_lt hi).mpr
          ⟨r, by simp, by simp⟩
      have hltc := lt_of_le_of_lt (Finset.card_le_card h2)
        (lt_of_lt_of_le (Finset.card_lt_card hss) (Finset.card_le_card h1))
      rw [heq (a r)] at hltc; exact lt_irrefl _ hltc
  ext r; have := hlt_imp x y hx_mono hy_mono hle_eq r
  have := hlt_imp y x hy_mono hx_mono (fun w ↦ (hle_eq w).symm) r; omega

private lemma witness_card_block_ge_of_largeMult_lt {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {x y : Fin k → ℕ} (hx : ∀ r, x r ∈ witnessBklSet k l)
    (hmul : ∀ t < l * (k - 1), witnessSmallMult k x t + witnessBlockMult k l y t =
      witnessSmallMult k y t + witnessBlockMult k l x t)
    {j₀ : Fin l} (hj₀ : witnessLargeMult k l y j₀ < witnessLargeMult k l x j₀) :
    (∀ t ∈ Finset.Ico (j₀.val * (k - 1)) ((j₀.val + 1) * (k - 1)), 1 ≤ witnessSmallMult k x t) ∧
    k - 1 ≤ k - witnessLargeCount k l x := by
  let B := Finset.Ico (j₀.val * (k - 1)) ((j₀.val + 1) * (k - 1))
  have hB_sub : B ⊆ Finset.range (l * (k - 1)) := fun t ht ↦
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 (Nat.mul_le_mul_right _ j₀.isLt))
  have hmul' : (j₀.val + 1) * (k - 1) = j₀.val * (k - 1) + (k - 1) := by ring
  have hB_card : B.card = k - 1 := by rw [Nat.card_Ico]; omega
  have hge1 : ∀ t ∈ B, 1 ≤ witnessSmallMult k x t := fun t ht ↦ by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ht
    let i : Fin (k - 1) := ⟨t - j₀.val * (k - 1), by omega⟩
    have hteq : j₀.val * (k - 1) + i.val = t := by dsimp [i]; omega
    have h1 := hmul t (Finset.mem_range.mp (hB_sub ht))
    rw [← hteq] at h1 ⊢
    rw [witnessBlockMult_eq_witnessLargeMult x j₀ i,
      witnessBlockMult_eq_witnessLargeMult y j₀ i] at h1
    omega
  refine ⟨hge1, ?_⟩
  calc k - 1 = B.card := hB_card.symm
    _ = ∑ _ ∈ B, 1 := by simp
    _ ≤ ∑ t ∈ B, witnessSmallMult k x t := Finset.sum_le_sum hge1
    _ ≤ ∑ t ∈ Finset.range (l * (k - 1)), witnessSmallMult k x t :=
          Finset.sum_le_sum_of_subset hB_sub
    _ = k - witnessLargeCount k l x := witnessSmallMult_sum_eq hk hl hx

private lemma witness_not_largeCount_one_diff {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {n : ℕ} (hnN : n ≠ witnessBase k ^ (l * (k - 1) + 2))
    {a b : Fin k → ℕ} (ha : a ∈ orderedAddRepSet (witnessBklSet k l) k n)
    (hca1 : witnessLargeCount k l a = 1)
    (hmul : ∀ t < l * (k - 1), witnessSmallMult k a t + witnessBlockMult k l b t =
      witnessSmallMult k b t + witnessBlockMult k l a t)
    {j₀ : Fin l} (hj₀ : witnessLargeMult k l b j₀ < witnessLargeMult k l a j₀) : False := by
  obtain ⟨hge1, _⟩ := witness_card_block_ge_of_largeMult_lt hk hl ha.1 hmul hj₀
  have hsum1 := witnessLargeMult_sum_eq hk hl ha.1
  have hj₀_eq : witnessLargeMult k l a j₀ = 1 := by
    have hle1 := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)).trans
      (hsum1.trans hca1).le; omega
  have hother0 : ∀ j : Fin l, j ≠ j₀ → witnessLargeMult k l a j = 0 := fun j hjne ↦ by
    have hpair : witnessLargeMult k l a j + witnessLargeMult k l a j₀ ≤
        ∑ j' : Fin l, witnessLargeMult k l a j' :=
      (Finset.sum_pair (f := witnessLargeMult k l a) hjne).symm.trans_le
        (Finset.sum_le_sum_of_subset (Finset.subset_univ ({j, j₀} : Finset (Fin l))))
    omega
  have hbm_eq : ∀ t : ℕ, witnessBlockMult k l a t = if witnessInBlock k j₀.val t then 1 else 0 :=
    fun t ↦ by
      dsimp [witnessBlockMult]; rw [Finset.sum_eq_single j₀]
      · split_ifs <;> simp [hj₀_eq]
      · intro j _ hjne; simp [hother0 j hjne]
      · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
  have hbm_le_sm : ∀ t ∈ Finset.range (l * (k - 1)),
      witnessBlockMult k l a t ≤ witnessSmallMult k a t := fun t _ ↦ by
    rw [hbm_eq t]
    split_ifs with hin
    · exact hge1 t (Finset.mem_Ico.mpr hin)
    · exact Nat.zero_le _
  have hsum_bm : ∑ t ∈ Finset.range (l * (k - 1)), witnessBlockMult k l a t = k - 1 := by
    simp_rw [hbm_eq, ← Finset.sum_filter, filter_range_witnessInBlock, Finset.sum_const,
      smul_eq_mul, mul_one, Nat.card_Ico]
    have hmul' : (j₀.val + 1) * (k - 1) = j₀.val * (k - 1) + (k - 1) := by ring
    omega
  have hsum_sm : ∑ t ∈ Finset.range (l * (k - 1)), witnessSmallMult k a t = k - 1 := by
    rw [witnessSmallMult_sum_eq hk hl ha.1, hca1]
  have hsm_eq_bm : ∀ t ∈ Finset.range (l * (k - 1)),
      witnessBlockMult k l a t = witnessSmallMult k a t := by
    by_contra hnot; push Not at hnot; obtain ⟨t₀, ht₀, hne_t₀⟩ := hnot
    have hlt := Finset.sum_lt_sum hbm_le_sm ⟨t₀, ht₀, lt_of_le_of_ne (hbm_le_sm t₀ ht₀) hne_t₀⟩
    omega
  have hsum_N : ∑ r : Fin k, (a r : ℤ) = (witnessBase k ^ (l * (k - 1) + 2) : ℤ) := by
    rw [← witnessCoeff_sum_eq hk hl ha.1, Finset.sum_eq_single (l * (k - 1) + 2)]
    · simp [witnessCoeff, hca1]
    · intro t ht hne; by_cases htD : t < l * (k - 1)
      · simp [witnessCoeff, htD, hne, hsm_eq_bm t (Finset.mem_range.mpr htD)]
      · simp [witnessCoeff, htD, hne]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  exact hnN (ha.2.2.symm.trans (Int.ofNat.inj (by simpa using hsum_N)))

private lemma witnessLargeMult_of_unique {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {x : Fin k → ℕ} {r₀ : Fin k} {j₀ : Fin l} (h0 : x r₀ = witnessLargeVal k l j₀)
    (hother : ∀ r ≠ r₀, x r ≤ witnessBase k ^ (l * (k - 1))) (j : Fin l) :
    witnessLargeMult k l x j = if j = j₀ then 1 else 0 := by
  have hfil : Finset.univ.filter (fun r : Fin k ↦ x r = witnessLargeVal k l j) =
      if j = j₀ then {r₀} else ∅ := by
    ext r; split_ifs with hj
    · subst hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ by_contra fun hr ↦
        (witnessLargeVal_bounds hk hl j).2.not_ge (h ▸ hother r hr), fun h ↦ h ▸ h0⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; by_cases hr : r = r₀
      · exact hj (witnessLargeVal_injective hk hl (h.symm.trans (hr ▸ h0)))
      · exact (witnessLargeVal_bounds hk hl j).2.not_ge (h ▸ hother r hr)
  dsimp [witnessLargeMult]; rw [hfil]; split_ifs <;> simp

/-- Non-vacuity witness for `not_theorem_1_1_literal_clause_iv`: for all integers `k, l ≥ 2`,
there exists a nonempty $B_{k,\ell}$-set `X ⊆ ℕ` constructed explicitly on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem exists_isBklSet_of_le {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ∃ X : Set ℕ, X.Nonempty ∧ IsBklSet X k l := by
  let X := witnessBklSet k l
  let N := witnessBase k ^ (l * (k - 1) + 2)
  have hX_ne : X.Nonempty := ⟨witnessLargeVal k l ⟨0, by omega⟩, Or.inr ⟨⟨0, by omega⟩, rfl⟩⟩
  have hN_set : orderedAddRepSet X k N = Set.range (witnessRep k l) := by
    ext x; constructor
    · intro hx
      have hcnt1 : witnessLargeCount k l x = 1 := by
        by_contra hne1
        have hN := two_mul_k_mul_pow_lt_pow_add_two (l := l) hk
        have hsum_eq : ∑ r : Fin k, x r = N := hx.2.2
        rcases Nat.eq_zero_or_pos (witnessLargeCount k l x) with h0 | hpos
        · have hall_le : ∀ r : Fin k, x r ≤ witnessBase k ^ (l * (k - 1)) := fun r ↦ by
            by_contra hgt
            have : 0 < witnessLargeCount k l x := Finset.card_pos.mpr
              ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, not_le.mp hgt⟩⟩
            omega
          have hsum_le : ∑ r : Fin k, x r ≤ k * witnessBase k ^ (l * (k - 1)) :=
            (Finset.sum_le_sum fun r _ ↦ hall_le r).trans (by simp)
          have h1 : k * witnessBase k ^ (l * (k - 1)) ≤ 2 * k * witnessBase k ^ (l * (k - 1)) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        · have hge2 : 1 < #{r : Fin k | witnessBase k ^ (l * (k - 1)) < x r} := by
            dsimp [witnessLargeCount] at hne1 hpos; omega
          obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := Finset.one_lt_card.mp hge2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
          have hpair : x r₁ + x r₂ ≤ ∑ r : Fin k, x r :=
            (Finset.sum_pair (f := x) hrne).symm.trans_le
              (Finset.sum_le_sum_of_subset (Finset.subset_univ ({r₁, r₂} : Finset (Fin k))))
          have hget : ∀ r : Fin k, witnessBase k ^ (l * (k - 1)) < x r →
              N - witnessBase k ^ (l * (k - 1)) < x r := fun r hr ↦ by
            obtain ⟨j, hj⟩ := witness_mem_large_idx hk (hx.1 r) hr
            have hS := witnessBlockSum_lt_pow hk hl j
            have hS2 := (witnessLargeVal_bounds hk hl j).1
            rw [hj]; dsimp [witnessLargeVal, N]; omega
          have h1 := hget r₁ hr₁; have h2 := hget r₂ hr₂
          have h2m : 2 * witnessBase k ^ (l * (k - 1)) ≤
              2 * k * witnessBase k ^ (l * (k - 1)) := Nat.mul_le_mul_right _ (by omega)
          omega
      obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hcnt1
      have hr₀_mem : witnessBase k ^ (l * (k - 1)) < x r₀ := by
        have hmem : r₀ ∈ Finset.univ.filter (fun r ↦ witnessBase k ^ (l * (k - 1)) < x r) := by
          rw [hr₀]; exact Finset.mem_singleton_self r₀
        exact (Finset.mem_filter.mp hmem).2
      obtain ⟨j, hj⟩ := witness_mem_large_idx hk (hx.1 r₀) hr₀_mem
      let y := witnessRep k l j
      have hy : y ∈ orderedAddRepSet X k N := witnessRep_mem hk hl j
      have hx_other : ∀ r ≠ r₀, x r ≤ witnessBase k ^ (l * (k - 1)) := fun r hr ↦ by
        by_contra hgt
        have hmem : r ∈ Finset.univ.filter (fun r ↦ witnessBase k ^ (l * (k - 1)) < x r) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, not_le.mp hgt⟩
        rw [hr₀, Finset.mem_singleton] at hmem; exact hr hmem
      have hy_other : ∀ r ≠ (⟨k - 1, by omega⟩ : Fin k),
          y r ≤ witnessBase k ^ (l * (k - 1)) := fun r hr ↦ by
        have hrlt : r.val < k - 1 := by
          have := r.isLt; have : r.val ≠ k - 1 := fun h ↦ hr (Fin.ext h); omega
        simp only [y, witnessRep, hrlt, ↓reduceIte]
        exact (Nat.pow_lt_pow_right (two_le_witnessBase hk) (witnessExp_lt j ⟨r.val, hrlt⟩)).le
      have hy0 : y ⟨k - 1, by omega⟩ = witnessLargeVal k l j := by dsimp [y, witnessRep]; simp
      have hlm_eq : ∀ j' : Fin l, witnessLargeMult k l x j' = witnessLargeMult k l y j' :=
        fun j' ↦ (witnessLargeMult_of_unique hk hl hj hx_other j').trans
          (witnessLargeMult_of_unique hk hl hy0 hy_other j').symm
      obtain ⟨_, hmul⟩ := witness_base_m_eq_of_sum_eq hk hl hx.1 hy.1 (hx.2.2.trans hy.2.2.symm)
      have hsm_eq : ∀ t < l * (k - 1), witnessSmallMult k x t = witnessSmallMult k y t :=
        fun t ht ↦ by
          have h1 := hmul t ht
          have hbm : witnessBlockMult k l x t = witnessBlockMult k l y t :=
            Finset.sum_congr rfl fun j'' _ ↦ by rw [hlm_eq j'']
          omega
      exact ⟨j, (witness_eq_of_mult_eq hx.1 hy.1 hx.2.1 hy.2.1 hsm_eq hlm_eq).symm⟩
    · rintro ⟨j, rfl⟩; exact witnessRep_mem hk hl j
  have hN_count : orderedAddRepCount X k N = l := by
    rw [orderedAddRepCount_def, hN_set,
      Set.ncard_range_of_injective (witnessRep_injective hk hl), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hneN_le : ∀ n : ℕ, n ≠ N → orderedAddRepCount X k n ≤ 1 := by
    intro n hnN; by_contra hgt1; push Not at hgt1
    have h1lt : 1 < (orderedAddRepSet X k n).ncard := by rw [← orderedAddRepCount_def]; omega
    obtain ⟨x, y, hx, hy, hxy_ne⟩ := (Set.one_lt_ncard_iff (finite_orderedAddRepSet X k n)).mp h1lt
    obtain ⟨hcnt_eq, hmul⟩ :=
      witness_base_m_eq_of_sum_eq hk hl hx.1 hy.1 (hx.2.2.trans hy.2.2.symm)
    have hlm_eq : ∀ j : Fin l, witnessLargeMult k l x j = witnessLargeMult k l y j := by
      rcases Nat.eq_zero_or_pos (witnessLargeCount k l x) with hcx0 | hpos
      · intro j; have hcy0 := hcnt_eq.symm.trans hcx0
        have hx0 := Nat.le_zero.mp ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans ((witnessLargeMult_sum_eq hk hl hx.1).trans hcx0).le)
        have hy0 := Nat.le_zero.mp ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans ((witnessLargeMult_sum_eq hk hl hy.1).trans hcy0).le)
        exact hx0.trans hy0.symm
      · by_contra hne
        have hex_lt : (∃ j₀ : Fin l, witnessLargeMult k l y j₀ < witnessLargeMult k l x j₀) ∨
            (∃ j₀ : Fin l, witnessLargeMult k l x j₀ < witnessLargeMult k l y j₀) := by
          by_contra hnone; push Not at hnone; exact hne fun j ↦ le_antisymm (hnone.1 j) (hnone.2 j)
        rcases eq_or_lt_of_le (by omega : 1 ≤ witnessLargeCount k l x) with hc1 | hc2
        · rcases hex_lt with ⟨j₀, hj₀⟩ | ⟨j₀, hj₀⟩
          · exact (witness_not_largeCount_one_diff hk hl hnN hx hc1.symm hmul hj₀).elim
          · exact (witness_not_largeCount_one_diff hk hl hnN hy (hcnt_eq.symm.trans hc1.symm)
              (fun t ht ↦ (hmul t ht).symm) hj₀).elim
        · rcases hex_lt with ⟨j₀, hj₀⟩ | ⟨j₀, hj₀⟩
          · have hle := (witness_card_block_ge_of_largeMult_lt hk hl hx.1 hmul hj₀).2; omega
          · have hle := (witness_card_block_ge_of_largeMult_lt hk hl hy.1
              (fun t ht ↦ (hmul t ht).symm) hj₀).2; omega
    have hsm_eq : ∀ t < l * (k - 1), witnessSmallMult k x t = witnessSmallMult k y t :=
      fun t ht ↦ by
        have h1 := hmul t ht
        have hbm : witnessBlockMult k l x t = witnessBlockMult k l y t :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hlm_eq j]
        omega
    exact hxy_ne (witness_eq_of_mult_eq hx.1 hy.1 hx.2.1 hy.2.1 hsm_eq hlm_eq)
  refine ⟨X, hX_ne, isBklSet_iff.mpr ⟨fun n ↦ ?_, ⟨N, hN_count⟩⟩⟩
  by_cases hn : n = N
  · subst hn; exact hN_count.le
  · exact (hneN_le n hn).trans (by omega)

end Papers.arxiv_2409_04809
