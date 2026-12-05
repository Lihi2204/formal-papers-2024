module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "The Width of Hamming
   Balls", arXiv:2411.01496, https://arxiv.org/abs/2411.01496. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2411_01496.PosetLYM

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Log-Concave Posets and Harper's Product Theorem

Formalization of Section 2 of Kada Williams, "The Width of Hamming Balls" (`arXiv:2411.01496`):
log-concave finite posets, stability of log-concavity under arithmetic-progression layer
restrictions, rank and layer structure of product posets `P × Q`, the corrected block-interval
ratio proof of Harper's theorem (showing `P × Q` is both LYM and log-concave whenever `P` and `Q`
are log-concave LYM posets), and sharpness witnesses.

## Main declarations

- `Papers.arxiv_2411_01496.IsLogConcavePoset`,
  `Papers.arxiv_2411_01496.isLogConcavePoset_def`,
  `Papers.arxiv_2411_01496.isLogConcavePoset_iff`,
  `Papers.arxiv_2411_01496.isLogConcavePoset_iff_isLogConcaveSeq`,
  `Papers.arxiv_2411_01496.isLogConcavePoset_iff_hasLogConcaveCoeffsAt`: log-concavity of finite
  posets and bridges to `IsLogConcaveSeq` and `Polynomial.HasLogConcaveCoeffsAt`.
- `Papers.arxiv_2411_01496.ArithProgSubposet`,
  `Papers.arxiv_2411_01496.IsLogConcavePoset.arithProgSubposet`: arithmetic-progression layer
  subposets preserve log-concavity.
- `Papers.arxiv_2411_01496.posetRank_prod`,
  `Papers.arxiv_2411_01496.layerSize_prod`,
  `Papers.arxiv_2411_01496.rankPolynomial_prod`: rank and layer sizes on product posets.
- `Papers.arxiv_2411_01496.IsLogConcavePoset.prod`: product of log-concave posets is
  log-concave.
- `Papers.arxiv_2411_01496.harper_block_interval_ineq`,
  `Papers.arxiv_2411_01496.harper_prod_isLYMPoset`,
  `Papers.arxiv_2411_01496.harper_prod`,
  `Papers.arxiv_2411_01496.harper_prod_isSpernerPoset`: Harper's theorem and Sperner corollary.
- `Papers.arxiv_2411_01496.exists_finset_prod_harper_witness`,
  `Papers.arxiv_2411_01496.exists_lym_not_logConcave_prod_not_lym`: positive benchmark and
  log-concavity sharpness witness.

## Source correspondence

- `main.tex`, Section 2 (Harper's theorem on product posets):
  - Log-concave posets (Definition 7): `IsLogConcavePoset`,
    `isLogConcavePoset_iff_isLogConcaveSeq`, `isLogConcavePoset_iff_succ`.
  - Arithmetic-progression subposets: `ArithProgSubposet`,
    `IsLogConcavePoset.arithProgSubposet`.
  - Product poset (Definition 8): `Prod` partial order, `posetRank_prod`, `layerSize_prod`.
  - Harper's theorem (Theorem 9): `harper_block_interval_ineq`,
    `harper_prod_isLYMPoset`, `IsLogConcavePoset.prod`, `harper_prod`,
    `harper_prod_isSpernerPoset`.
-/

@[expose] public section

namespace Papers.arxiv_2411_01496

/-! ### Log-concave posets -/

section LogConcavePoset

variable {P Q : Type*} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]

variable (P) in
/-- A finite partial order `P` is *log-concave* if the layer-size ratios
`layerSize P (k + 1) / layerSize P k` are decreasing in `k` whenever defined (`0 < layerSize P k`).
-/
def IsLogConcavePoset : Prop :=
  ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → 0 < layerSize P k₁ → 0 < layerSize P k₂ →
    (layerSize P (k₂ + 1) : ℚ) / layerSize P k₂ ≤
      (layerSize P (k₁ + 1) : ℚ) / layerSize P k₁

variable (P) in
/-- Definitional characterization of `IsLogConcavePoset`. -/
theorem isLogConcavePoset_def :
    IsLogConcavePoset P ↔
      ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → 0 < layerSize P k₁ → 0 < layerSize P k₂ →
        (layerSize P (k₂ + 1) : ℚ) / layerSize P k₂ ≤
          (layerSize P (k₁ + 1) : ℚ) / layerSize P k₁ :=
  Iff.rfl

variable (P) in
/-- Characterization of `IsLogConcavePoset`. -/
@[simp, grind =] lemma isLogConcavePoset_iff :
    IsLogConcavePoset P ↔
      ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → 0 < layerSize P k₁ → 0 < layerSize P k₂ →
        (layerSize P (k₂ + 1) : ℚ) / layerSize P k₂ ≤
          (layerSize P (k₁ + 1) : ℚ) / layerSize P k₁ :=
  Iff.rfl

private lemma layerSize_pos_of_le_of_pos {a b c : ℕ} (hbc : b ≤ c)
    (ha : 0 < layerSize P a) (hc : 0 < layerSize P c) : 0 < layerSize P b := by
  have hne : Nonempty P := let ⟨x, _⟩ := layerSize_pos_iff_nonempty.mp ha; ⟨x⟩
  exact layerSize_pos_iff_le_rankHeight.mpr (hbc.trans (layerSize_pos_iff_le_rankHeight.mp hc))

/-- Cross-product characterization of `IsLogConcavePoset` at adjacent indices:
`layerSize P k * layerSize P (k + 2) ≤ layerSize P (k + 1) ^ 2` for all `k`. -/
theorem isLogConcavePoset_iff_succ :
    IsLogConcavePoset P ↔
      ∀ k : ℕ, layerSize P k * layerSize P (k + 2) ≤ layerSize P (k + 1) ^ 2 := by
  constructor
  · intro h k
    by_cases hk2 : 0 < layerSize P (k + 2)
    · have hne : Nonempty P := let ⟨x, _⟩ := layerSize_pos_iff_nonempty.mp hk2; ⟨x⟩
      have hk2_le : k + 2 ≤ rankHeight P := layerSize_pos_iff_le_rankHeight.mp hk2
      have hk0 : 0 < layerSize P k := layerSize_pos_iff_le_rankHeight.mpr (by omega)
      have hk1 : 0 < layerSize P (k + 1) := layerSize_pos_iff_le_rankHeight.mpr (by omega)
      have hdiv := h k (k + 1) (Nat.le_succ k) hk0 hk1
      rw [div_le_div_iff₀ (by exact_mod_cast hk1) (by exact_mod_cast hk0)] at hdiv
      have hsq : layerSize P (k + 2) * layerSize P k ≤ layerSize P (k + 1) * layerSize P (k + 1) :=
        by exact_mod_cast hdiv
      rw [sq, mul_comm]; exact hsq
    · rw [Nat.eq_zero_of_not_pos hk2, mul_zero]; exact Nat.zero_le _
  · intro h k₁ k₂ hk₁₂ hk₁ hk₂
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₁₂
    induction d with
    | zero => simp
    | succ d ih =>
      have hk_pos : 0 < layerSize P (k₁ + d) :=
        layerSize_pos_of_le_of_pos (Nat.le_succ _) hk₁ hk₂
      have ih' := ih (Nat.le_add_right k₁ d) hk_pos
      have hstep : (layerSize P (k₁ + d + 1 + 1) : ℚ) / layerSize P (k₁ + d + 1) ≤
          (layerSize P (k₁ + d + 1) : ℚ) / layerSize P (k₁ + d) := by
        rw [div_le_div_iff₀ (by exact_mod_cast hk₂) (by exact_mod_cast hk_pos)]
        have hmul := h (k₁ + d); rw [sq, mul_comm] at hmul; exact_mod_cast hmul
      exact hstep.trans ih'

/-- Equivalence between `IsLogConcavePoset P` and `IsLogConcaveSeq (layerSize P)`. -/
theorem isLogConcavePoset_iff_isLogConcaveSeq :
    IsLogConcavePoset P ↔ IsLogConcaveSeq (layerSize P) := by
  rw [isLogConcavePoset_iff_succ, isLogConcaveSeq_iff_succ]

/-- In a log-concave poset `P`, `layerSize P k₁ * layerSize P (k₂ + 1) ≤ layerSize P (k₁ + 1) *
layerSize P k₂` whenever `k₁ ≤ k₂` and `0 < layerSize P k₁` and `0 < layerSize P k₂`. -/
theorem IsLogConcavePoset.mul_succ_le_succ_mul (hP : IsLogConcavePoset P) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h₁ : 0 < layerSize P k₁) (h₂ : 0 < layerSize P k₂) :
    layerSize P k₁ * layerSize P (k₂ + 1) ≤ layerSize P (k₁ + 1) * layerSize P k₂ := by
  have hdiv := hP k₁ k₂ hk h₁ h₂
  rw [div_le_div_iff₀ (by exact_mod_cast h₂) (by exact_mod_cast h₁)] at hdiv
  exact_mod_cast (by linarith : (layerSize P k₁ : ℚ) * layerSize P (k₂ + 1) ≤
    layerSize P (k₁ + 1) * layerSize P k₂)

/-- `IsLogConcavePoset` is invariant under order isomorphism. -/
theorem OrderIso.isLogConcavePoset_iff (e : P ≃o Q) :
    IsLogConcavePoset P ↔ IsLogConcavePoset Q := by
  simp only [isLogConcavePoset_iff_succ, layerSize_orderIso e]

/-- The Boolean lattice `Finset α` is log-concave. -/
theorem isLogConcavePoset_finset {α : Type*} [Fintype α] : IsLogConcavePoset (Finset α) := by
  rw [isLogConcavePoset_iff_succ]
  intro k
  simp only [layerSize_finset]
  exact isLogConcaveSeq_iff_succ.mp (isLogConcaveSeq_choose (Fintype.card α)) k

variable (P) in
/-- Rank generating polynomial `∑ k ∈ range (rankHeight P + 1), layerSize P k * X ^ k` over `ℤ`.
-/
noncomputable def rankPolynomial : Polynomial ℤ :=
  ∑ k ∈ Finset.range (rankHeight P + 1), Polynomial.C (layerSize P k : ℤ) * Polynomial.X ^ k

variable (P) in
/-- Definitional characterization of `rankPolynomial`. -/
theorem rankPolynomial_def :
    rankPolynomial P =
      ∑ k ∈ Finset.range (rankHeight P + 1),
        Polynomial.C (layerSize P k : ℤ) * Polynomial.X ^ k :=
  rfl

/-- Coefficient formula for `rankPolynomial`. -/
theorem coeff_rankPolynomial (k : ℕ) :
    (rankPolynomial P).coeff k =
      if k ≤ rankHeight P then (layerSize P k : ℤ) else 0 := by
  rw [rankPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ rankHeight P
  · rw [ite_eq_left_iff.mpr fun hno ↦ (hno hk).elim, Finset.sum_eq_single k]
    · simp
    · intro b _ hbne; simp [hbne.symm]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim, Finset.sum_eq_zero]
    intro b hb; have hb_lt : b < rankHeight P + 1 := Finset.mem_range.mp hb
    simp [show k ≠ b by omega]

/-- `rankPolynomial P` has degree at most `rankHeight P`. -/
theorem degree_rankPolynomial_le : (rankPolynomial P).degree ≤ rankHeight P := by
  rw [rankPolynomial_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk_le : k ≤ rankHeight P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact ((Polynomial.degree_mul_le _ _).trans
    (add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le k))).trans
    (by simp only [zero_add]; exact_mod_cast hk_le)

/-- Bridge between `IsLogConcavePoset P` and `Polynomial.HasLogConcaveCoeffsAt` for nonempty `P`.
-/
theorem isLogConcavePoset_iff_hasLogConcaveCoeffsAt [Nonempty P] :
    IsLogConcavePoset P ↔ (rankPolynomial P).HasLogConcaveCoeffsAt (rankHeight P) := by
  rw [Polynomial.hasLogConcaveCoeffsAt_iff, isLogConcavePoset_iff_succ]
  refine ⟨fun h ↦ ⟨degree_rankPolynomial_le, fun i ↦ ?_, fun i j k hij hjk hi hk ↦ ?_,
      fun k hk ↦ ?_⟩,
    fun h k ↦ ?_⟩
  · change 0 ≤ (rankPolynomial P).coeff i.1
    rw [coeff_rankPolynomial, ite_eq_left_iff.mpr (fun hno ↦ (hno (Nat.lt_succ_iff.mp i.2)).elim)]
    exact Int.natCast_nonneg _
  · change 0 < (rankPolynomial P).coeff j.1
    rw [coeff_rankPolynomial, ite_eq_left_iff.mpr (fun hno ↦ (hno (Nat.lt_succ_iff.mp j.2)).elim)]
    exact_mod_cast layerSize_pos_iff_le_rankHeight.mpr (Nat.lt_succ_iff.mp j.2)
  · change (rankPolynomial P).coeff k * (rankPolynomial P).coeff (k + 2) ≤
      (rankPolynomial P).coeff (k + 1) ^ 2
    rw [coeff_rankPolynomial, ite_eq_left_iff.mpr (fun hno ↦ (hno (by omega)).elim),
      coeff_rankPolynomial, ite_eq_left_iff.mpr (fun hno ↦ (hno (by omega)).elim),
      coeff_rankPolynomial, ite_eq_left_iff.mpr (fun hno ↦ (hno (by omega)).elim)]
    exact_mod_cast h k
  · obtain ⟨_, _, _, hlc⟩ := h
    by_cases hk : k + 2 < rankHeight P + 1
    · have hstep := hlc k hk
      change (rankPolynomial P).coeff k * (rankPolynomial P).coeff (k + 2) ≤
        (rankPolynomial P).coeff (k + 1) ^ 2 at hstep
      rw [coeff_rankPolynomial, ite_eq_left_iff.mpr (fun hno ↦ (hno (by omega)).elim),
        coeff_rankPolynomial, ite_eq_left_iff.mpr (fun hno ↦ (hno (by omega)).elim),
        coeff_rankPolynomial, ite_eq_left_iff.mpr (fun hno ↦ (hno (by omega)).elim)] at hstep
      exact_mod_cast hstep
    · have h0 : layerSize P (k + 2) = 0 :=
        layerSize_eq_zero_iff_rankHeight_lt.mpr (by omega)
      rw [h0, mul_zero]; exact Nat.zero_le _

end LogConcavePoset

/-! ### Arithmetic-progression layer subposets -/

section ArithProgSubposet

variable {P : Type*} [PartialOrder P] [Fintype P]

variable (P) in
/-- The subposet of `P` consisting of all elements whose rank lies in the arithmetic progression
`{a + m * d | m : ℕ}`. -/
def ArithProgSubposet (a d : ℕ) : Type _ :=
  {x : P // ∃ m : ℕ, posetRank x = a + m * d}

/-- Induced `PartialOrder` on `ArithProgSubposet P a d`. -/
instance (a d : ℕ) : PartialOrder (ArithProgSubposet P a d) := Subtype.partialOrder _

/-- Induced `Fintype` instance on `ArithProgSubposet P a d`. -/
noncomputable instance (a d : ℕ) : Fintype (ArithProgSubposet P a d) := by
  classical
  exact Subtype.fintype _

/-- When `0 < d`, the rank of an element `x` in `ArithProgSubposet P a d` with
`posetRank x.1 = a + m * d` equals `m`. -/
theorem posetRank_arithProgSubposet {a d : ℕ} (hd : 0 < d) (x : ArithProgSubposet P a d)
    {m : ℕ} (hm : posetRank x.1 = a + m * d) : posetRank x = m := by
  have aux : ∀ n : ℕ, ∀ y : ArithProgSubposet P a d, posetRank y.1 = a + n * d → posetRank y = n :=
    fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro y hy
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          obtain ⟨z, hzy, hzrank⟩ := exists_lt_posetRank_eq hgt
          obtain ⟨k, hk⟩ := z.2
          have hltP : posetRank z.1 < posetRank y.1 := posetRank_strictMono hzy
          have hkn : k < n := by nlinarith
          have hz_eq : posetRank z = k := ih k hkn z hk
          omega
        · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · exact Nat.zero_le _
          · have hlt_rank : a + (n - 1) * d < posetRank y.1 := by
              rw [hy]; nlinarith [Nat.sub_add_cancel hn_pos]
            obtain ⟨z₀, hz₀y, hz₀rank⟩ := exists_lt_posetRank_eq hlt_rank
            let z : ArithProgSubposet P a d := ⟨z₀, ⟨n - 1, hz₀rank⟩⟩
            have hzy : z < y := hz₀y
            have hz_eq : posetRank z = n - 1 := ih (n - 1) (Nat.sub_lt hn_pos Nat.one_pos) z hz₀rank
            have hstrict := posetRank_strictMono hzy
            omega
  exact aux m x hm

/-- When `0 < d`, `layerSize (ArithProgSubposet P a d) m = layerSize P (a + m * d)`. -/
theorem layerSize_arithProgSubposet {a d : ℕ} (hd : 0 < d) (m : ℕ) :
    layerSize (ArithProgSubposet P a d) m = layerSize P (a + m * d) := by
  classical
  rw [layerSize_def, layerSize_def]
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ?_)
  · rw [mem_rankLayer_iff] at hx ⊢
    obtain ⟨m', hm'⟩ := x.2
    have hxm' := posetRank_arithProgSubposet hd x hm'
    rw [hm', ← hx, hxm']
  · rw [mem_rankLayer_iff] at hy
    refine ⟨⟨y, ⟨m, hy⟩⟩, mem_rankLayer_iff.mpr (posetRank_arithProgSubposet hd ⟨y, ⟨m, hy⟩⟩ hy),
      rfl⟩

/-- If `P` is a log-concave poset, then for every arithmetic progression `a + m * d`, the
subposet `ArithProgSubposet P a d` is also log-concave. -/
theorem IsLogConcavePoset.arithProgSubposet (hP : IsLogConcavePoset P) (a d : ℕ) :
    IsLogConcavePoset (ArithProgSubposet P a d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [isLogConcavePoset_iff_succ]
    intro k
    have h0 : layerSize (ArithProgSubposet P a 0) (k + 2) = 0 := by
      rw [layerSize_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx; rw [mem_rankLayer_iff] at hx
      have hmin : ∀ y : ArithProgSubposet P a 0, ¬ y < x := fun y hy ↦ by
        obtain ⟨_, hm⟩ := x.2; obtain ⟨_, hn⟩ := y.2
        have hlt := posetRank_strictMono (show y.1 < x.1 from hy)
        simp only [mul_zero, add_zero] at hm hn; omega
      have h0 := posetRank_eq_zero_of_not_lt hmin; omega
    rw [h0, mul_zero]; exact Nat.zero_le _
  · rw [isLogConcavePoset_iff_succ]
    intro k
    simp only [layerSize_arithProgSubposet hd]
    by_cases hk2 : 0 < layerSize P (a + (k + 2) * d)
    · have hne : Nonempty P := let ⟨x, _⟩ := layerSize_pos_iff_nonempty.mp hk2; ⟨x⟩
      have hle2 : a + (k + 2) * d ≤ rankHeight P := layerSize_pos_iff_le_rankHeight.mp hk2
      have hpos : ∀ t, t ≤ (k + 2) * d → 0 < layerSize P (a + t) := fun t ht ↦
        layerSize_pos_iff_le_rankHeight.mpr (by omega)
      have hprod_le : ∀ s ≤ d,
          layerSize P (a + k * d) * layerSize P (a + (k + 1) * d + s) ≤
            layerSize P (a + k * d + s) * layerSize P (a + (k + 1) * d) := by
        intro s hs
        induction s with
        | zero => simp [mul_comm]
        | succ s ih =>
          have ih' := ih (Nat.le_of_succ_le hs)
          have ha0 : 0 < layerSize P (a + k * d + s) := by
            rw [Nat.add_assoc]; exact hpos (k * d + s) (by nlinarith)
          have hb0 : 0 < layerSize P (a + (k + 1) * d + s) := by
            rw [Nat.add_assoc]; exact hpos ((k + 1) * d + s) (by nlinarith)
          have hstep := hP.mul_succ_le_succ_mul (by nlinarith : a + k * d + s ≤ a + (k + 1) * d + s)
            ha0 hb0
          have hmul1 := Nat.mul_le_mul_right (layerSize P (a + (k + 1) * d + s)) ih'
          have hmul2 := Nat.mul_le_mul_left (layerSize P (a + k * d)) hstep
          have hfinal : layerSize P (a + k * d + s) *
              (layerSize P (a + k * d) * layerSize P (a + (k + 1) * d + s + 1)) ≤
              layerSize P (a + k * d + s) *
                (layerSize P (a + k * d + s + 1) * layerSize P (a + (k + 1) * d)) := by
            nlinarith
          exact Nat.le_of_mul_le_mul_left hfinal ha0
      have hres := hprod_le d le_rfl
      rw [show a + (k + 1) * d + d = a + (k + 2) * d by ring,
        show a + k * d + d = a + (k + 1) * d by ring, ← sq] at hres
      exact hres
    · have hk2z : layerSize P (a + (k + 2) * d) = 0 := Nat.eq_zero_of_not_pos hk2
      rw [hk2z, mul_zero]; exact Nat.zero_le _

end ArithProgSubposet

/-! ### Product poset rank, layers, and log-concavity -/

section ProductPoset

variable {P Q : Type*} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]

/-- On the product poset `P × Q`, `posetRank (x, y) = posetRank x + posetRank y` (valid for all
finite posets, without requiring gradedness). -/
theorem posetRank_prod (x : P) (y : Q) : posetRank (x, y) = posetRank x + posetRank y := by
  have haux : ∀ p : P × Q, posetRank p = posetRank p.1 + posetRank p.2 := by
    intro p
    induction p using (Finite.to_wellFoundedLT (α := P × Q)).induction with
    | ind p ih =>
      rcases p with ⟨a, b⟩
      dsimp only
      apply le_antisymm
      · by_cases hlt : ∃ q : P × Q, q < (a, b)
        · rw [posetRank_eq_sSup_add_one hlt]
          obtain ⟨q₀, hq₀⟩ := hlt
          have hcs : sSup {n : ℕ | ∃ q : P × Q, q < (a, b) ∧ posetRank q = n} ≤
              posetRank a + posetRank b - 1 := by
            refine csSup_le ⟨posetRank q₀, q₀, hq₀, rfl⟩ ?_
            rintro n ⟨q, hq, rfl⟩
            rw [ih q hq]
            rcases lt_iff_le_and_ne.mp hq with ⟨⟨hq1, hq2⟩, hne⟩
            dsimp only at hq1 hq2
            rcases eq_or_lt_of_le hq1 with h1eq | h1lt
            · have h2lt : q.2 < b := lt_of_le_of_ne hq2 (fun h2eq ↦ hne (Prod.ext h1eq h2eq))
              have hr2 := posetRank_strictMono h2lt
              rw [h1eq]; omega
            · have hr1 := posetRank_strictMono h1lt
              have hr2 := posetRank_monotone hq2
              omega
          have hpos : 1 ≤ posetRank a + posetRank b := by
            rcases lt_iff_le_and_ne.mp hq₀ with ⟨⟨hq1, hq2⟩, hne⟩
            dsimp only at hq1 hq2
            rcases eq_or_lt_of_le hq1 with h1eq | h1lt
            · have h2lt : q₀.2 < b := lt_of_le_of_ne hq2 (fun h2eq ↦ hne (Prod.ext h1eq h2eq))
              have hr2 := posetRank_strictMono h2lt; omega
            · have hr1 := posetRank_strictMono h1lt; omega
          omega
        · push Not at hlt; rw [posetRank_eq_zero_of_not_lt hlt]; exact Nat.zero_le _
      · rcases Nat.eq_zero_or_pos (posetRank a) with ha0 | ha_pos
        · rcases Nat.eq_zero_or_pos (posetRank b) with hb0 | hb_pos
          · rw [ha0, hb0]; exact Nat.zero_le _
          · obtain ⟨b', hb'cov, hb'rank⟩ := exists_covBy_posetRank_add_one hb_pos
            have hlt : (a, b') < (a, b) := Prod.lt_iff.mpr (Or.inr ⟨le_rfl, hb'cov.lt⟩)
            have hstrict := posetRank_strictMono hlt
            rw [ih (a, b') hlt] at hstrict
            dsimp only at hstrict; omega
        · obtain ⟨a', ha'cov, ha'rank⟩ := exists_covBy_posetRank_add_one ha_pos
          have hlt : (a', b) < (a, b) := Prod.lt_iff.mpr (Or.inl ⟨ha'cov.lt, le_rfl⟩)
          have hstrict := posetRank_strictMono hlt
          rw [ih (a', b) hlt] at hstrict
          dsimp only at hstrict; omega
  exact haux (x, y)

/-- In `P × Q`, the `m`-th rank layer decomposes as the disjoint union over `k ≤ m` of
`rankLayer P k ×ˢ rankLayer Q (m - k)`. -/
theorem rankLayer_prod [DecidableEq P] [DecidableEq Q] (m : ℕ) :
    rankLayer (P × Q) m =
      (Finset.range (m + 1)).biUnion fun k ↦ rankLayer P k ×ˢ rankLayer Q (m - k) := by
  ext ⟨x, y⟩
  simp only [mem_rankLayer_iff, posetRank_prod, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_product]
  constructor
  · intro h; exact ⟨posetRank x, Nat.lt_succ_of_le (by omega), rfl, by omega⟩
  · rintro ⟨k, hk, hkx, hky⟩; omega

/-- Layer sizes of `P × Q` satisfy the Cauchy convolution formula
`layerSize (P × Q) m = ∑ k ∈ range (m + 1), layerSize P k * layerSize Q (m - k)`. -/
theorem layerSize_prod (m : ℕ) :
    layerSize (P × Q) m = ∑ k ∈ Finset.range (m + 1), layerSize P k * layerSize Q (m - k) := by
  classical
  rw [layerSize_def, rankLayer_prod, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_product, layerSize_def, layerSize_def]
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hx₁ hx₂
    rw [Finset.mem_product, mem_rankLayer_iff] at hx₁ hx₂
    exact hne (hx₁.1.symm.trans hx₂.1)

/-- For nonempty finite posets `P` and `Q`, `rankHeight (P × Q) = rankHeight P + rankHeight Q`. -/
theorem rankHeight_prod [Nonempty P] [Nonempty Q] :
    rankHeight (P × Q) = rankHeight P + rankHeight Q := by
  obtain ⟨x, hx⟩ := exists_posetRank_eq_of_le_rankHeight (P := P) le_rfl
  obtain ⟨y, hy⟩ := exists_posetRank_eq_of_le_rankHeight (P := Q) le_rfl
  refine le_antisymm (Finset.sup_le fun p _ ↦ ?_) ?_
  · rw [posetRank_prod]; exact Nat.add_le_add (posetRank_le_rankHeight p.1)
      (posetRank_le_rankHeight p.2)
  · have h := posetRank_le_rankHeight (x, y)
    rwa [posetRank_prod, hx, hy] at h

/-- For nonempty finite posets `P` and `Q`, `rankPolynomial (P × Q) = rankPolynomial P *
rankPolynomial Q`. -/
theorem rankPolynomial_prod [Nonempty P] [Nonempty Q] :
    rankPolynomial (P × Q) = rankPolynomial P * rankPolynomial Q := by
  ext m
  rw [coeff_rankPolynomial, rankHeight_prod, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (rankPolynomial P).coeff i * (rankPolynomial Q).coeff j)]
  by_cases hm : m ≤ rankHeight P + rankHeight Q
  · rw [ite_eq_left_iff.mpr fun hno ↦ (hno hm).elim, layerSize_prod]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_rankPolynomial, coeff_rankPolynomial]
    by_cases hkP : k ≤ rankHeight P <;> by_cases hkQ : m - k ≤ rankHeight Q
    · simp [hkP, hkQ]
    · have h0 : layerSize Q (m - k) = 0 := layerSize_eq_zero_iff_rankHeight_lt.mpr (by omega)
      simp [hkQ, h0]
    · have h0 : layerSize P k = 0 := layerSize_eq_zero_iff_rankHeight_lt.mpr (by omega)
      simp [hkP, h0]
    · have h0 : layerSize P k = 0 := layerSize_eq_zero_iff_rankHeight_lt.mpr (by omega)
      simp [hkP, hkQ, h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [coeff_rankPolynomial, coeff_rankPolynomial]
    by_cases hkP : k ≤ rankHeight P
    · have hkQ : ¬ m - k ≤ rankHeight Q := by omega
      simp [hkQ]
    · simp [hkP]

/-- **Product Log-Concavity**: if `P` and `Q` are log-concave finite posets, then `P × Q` is
log-concave. -/
theorem IsLogConcavePoset.prod (hP : IsLogConcavePoset P) (hQ : IsLogConcavePoset Q) :
    IsLogConcavePoset (P × Q) := by
  rcases isEmpty_or_nonempty P with hEP | hNP
  · intro k₁ _ _ h1 _; have ⟨p, _⟩ := layerSize_pos_iff_nonempty.mp h1; exact (hEP.false p.1).elim
  rcases isEmpty_or_nonempty Q with hEQ | hNQ
  · intro k₁ _ _ h1 _; have ⟨p, _⟩ := layerSize_pos_iff_nonempty.mp h1; exact (hEQ.false p.2).elim
  rw [isLogConcavePoset_iff_hasLogConcaveCoeffsAt, rankHeight_prod, rankPolynomial_prod]
  exact (isLogConcavePoset_iff_hasLogConcaveCoeffsAt.mp hP).mul
    (isLogConcavePoset_iff_hasLogConcaveCoeffsAt.mp hQ)

end ProductPoset

/-! ### Block-interval inequality and Harper's theorem -/

section HarperTheorem

variable {P Q : Type*} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]

variable (P) in
/-- Integer-indexed layer size `(layerSize P a.toNat : ℚ)` for `0 ≤ a`, extended by `0` for
negative indices. -/
noncomputable def zLayer (a : ℤ) : ℚ :=
  if 0 ≤ a then (layerSize P a.toNat : ℚ) else 0

variable (P) in
/-- Definitional characterization of `zLayer`. -/
theorem zLayer_def (a : ℤ) :
    zLayer P a = if 0 ≤ a then (layerSize P a.toNat : ℚ) else 0 :=
  rfl

private lemma zLayer_nonneg (a : ℤ) : 0 ≤ zLayer P a := by
  rw [zLayer_def]; split_ifs <;> positivity

/-- On natural numbers `k : ℕ`, `zLayer P k` equals `(layerSize P k : ℚ)`. -/
@[simp, grind =]
lemma zLayer_natCast (k : ℕ) : zLayer P (k : ℤ) = (layerSize P k : ℚ) := by
  simp [zLayer_def]

/-- For negative indices `a < 0`, `zLayer P a = 0`. -/
lemma zLayer_of_neg {a : ℤ} (ha : a < 0) : zLayer P a = 0 := by
  rw [zLayer_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ha)

private lemma zLayer_mul_succ_le (hP : IsLogConcavePoset P) {a b : ℤ} (hab : a ≤ b) :
    zLayer P a * zLayer P (b + 1) ≤ zLayer P (a + 1) * zLayer P b := by
  by_cases ha : 0 ≤ a
  · by_cases hbp1 : 0 < zLayer P (b + 1)
    · have hb : 0 ≤ b := by omega
      lift a to ℕ using ha
      lift b to ℕ using hb
      have hbp1_pos : 0 < layerSize P (b + 1) := by
        rw [show (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) by omega, zLayer_natCast] at hbp1
        exact_mod_cast hbp1
      have hne : Nonempty P := let ⟨x, _⟩ := layerSize_pos_iff_nonempty.mp hbp1_pos; ⟨x⟩
      have hb1_le : b + 1 ≤ rankHeight P := layerSize_pos_iff_le_rankHeight.mp hbp1_pos
      have ha_pos : 0 < layerSize P a := layerSize_pos_iff_le_rankHeight.mpr (by omega)
      have hb_pos : 0 < layerSize P b := layerSize_pos_iff_le_rankHeight.mpr (by omega)
      rw [zLayer_natCast, show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by omega, zLayer_natCast,
        zLayer_natCast, show (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) by omega, zLayer_natCast]
      exact_mod_cast hP.mul_succ_le_succ_mul (by exact_mod_cast hab) ha_pos hb_pos
    · have h0 : zLayer P (b + 1) = 0 := le_antisymm (not_lt.mp hbp1) (zLayer_nonneg _)
      rw [h0, mul_zero]; exact mul_nonneg (zLayer_nonneg _) (zLayer_nonneg _)
  · rw [zLayer_of_neg (by omega), zero_mul]
    exact mul_nonneg (zLayer_nonneg _) (zLayer_nonneg _)

private lemma sum_Icc_split_range (f : ℤ → ℚ) {t M : ℕ} (htM : (t : ℤ) ≤ M + 1) :
    ∑ j ∈ Finset.Icc (- (M : ℤ)) (M : ℤ), f j =
      (∑ j ∈ Finset.Ico (- (M : ℤ)) 0, f j) + (∑ j ∈ Finset.range t, f j) +
        (∑ j ∈ Finset.Icc (t : ℤ) (M : ℤ), f j) := by
  have hmid : ∑ j ∈ Finset.range t, f j = ∑ j ∈ Finset.Ico (0 : ℤ) (t : ℤ), f j :=
    Finset.sum_bij (fun (i : ℕ) _ ↦ (i : ℤ))
      (fun i hi ↦ Finset.mem_Ico.mpr
        ⟨Int.natCast_nonneg i, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun j hj ↦ by obtain ⟨h0, hlt⟩ := Finset.mem_Ico.mp hj; lift j to ℕ using h0
                     exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩) (fun _ _ ↦ rfl)
  have hs1 : Finset.Icc (- (M : ℤ)) (M : ℤ) = Finset.Ico (- (M : ℤ)) 0 ∪ Finset.Icc 0 (M : ℤ) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hs2 : Finset.Icc (0 : ℤ) (M : ℤ) = Finset.Ico (0 : ℤ) (t : ℤ) ∪ Finset.Icc (t : ℤ) M := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
  rw [hmid, hs1, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hj1 hj2; omega),
    hs2, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hj1 hj2; omega), add_assoc]

/-- **Block-interval normalized matching inequality** (Harper 1974 / Williams 2024): for
log-concave finite posets `P` and `Q`, any `k l : ℤ` and `t M : ℕ` with `(t : ℤ) ≤ M` satisfy the
cleared-denominator truncated-range block-interval inequality
`(∑ i ∈ range t, p_{k-i} q_{l+i}) * (∑ j ∈ [-M, M], p_{k+1-j} q_{l+j}) ≤`
`(∑ i ∈ range (t + 1), p_{k+1-i} q_{l+i}) * (∑ j ∈ [-M, M], p_{k-j} q_{l+j})`. -/
theorem harper_block_interval_ineq (hP : IsLogConcavePoset P) (hQ : IsLogConcavePoset Q)
    (k l : ℤ) (t M : ℕ) (htM : (t : ℤ) ≤ M) :
    (∑ i ∈ Finset.range t, zLayer P (k - i) * zLayer Q (l + i)) *
        (∑ j ∈ Finset.Icc (- (M : ℤ)) (M : ℤ), zLayer P (k + 1 - j) * zLayer Q (l + j)) ≤
      (∑ i ∈ Finset.range (t + 1), zLayer P (k + 1 - i) * zLayer Q (l + i)) *
        (∑ j ∈ Finset.Icc (- (M : ℤ)) (M : ℤ), zLayer P (k - j) * zLayer Q (l + j)) := by
  let S_neg_L := ∑ j ∈ Finset.Ico (- (M : ℤ)) 0,
    (∑ i ∈ Finset.range t, zLayer P (k - i) * zLayer Q (l + i)) *
      (zLayer P (k + 1 - j) * zLayer Q (l + j))
  let S_neg_R := ∑ j ∈ Finset.Ico (- (M : ℤ)) 0,
    (∑ i ∈ Finset.range (t + 1), zLayer P (k + 1 - i) * zLayer Q (l + i)) *
      (zLayer P (k - j) * zLayer Q (l + j))
  let S_pos_L := ∑ j ∈ Finset.Icc ((t : ℤ) + 1) (M : ℤ),
    (∑ i ∈ Finset.range t, zLayer P (k - i) * zLayer Q (l + i)) *
      (zLayer P (k + 1 - j) * zLayer Q (l + j))
  let S_pos_R := ∑ j ∈ Finset.Icc (t : ℤ) (M : ℤ),
    (∑ i ∈ Finset.range (t + 1), zLayer P (k + 1 - i) * zLayer Q (l + i)) *
      (zLayer P (k - j) * zLayer Q (l + j))
  have hpartL : ∑ j ∈ Finset.Icc (- (M : ℤ)) (M : ℤ), zLayer P (k + 1 - j) * zLayer Q (l + j) =
      (∑ j ∈ Finset.Ico (- (M : ℤ)) 0, zLayer P (k + 1 - j) * zLayer Q (l + j)) +
        (∑ j ∈ Finset.range (t + 1), zLayer P (k + 1 - j) * zLayer Q (l + j)) +
        (∑ j ∈ Finset.Icc ((t : ℤ) + 1) (M : ℤ), zLayer P (k + 1 - j) * zLayer Q (l + j)) := by
    have hs := sum_Icc_split_range (t := t + 1) (M := M)
      (fun j ↦ zLayer P (k + 1 - j) * zLayer Q (l + j)) (by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using hs
  have hpartR := sum_Icc_split_range (t := t) (M := M)
    (fun j ↦ zLayer P (k - j) * zLayer Q (l + j)) (by omega)
  have hneg : S_neg_L ≤ S_neg_R := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_neg : j < 0 := (Finset.mem_Ico.mp hj).2
    calc (∑ i ∈ Finset.range t, zLayer P (k - i) * zLayer Q (l + i)) *
          (zLayer P (k + 1 - j) * zLayer Q (l + j))
      _ = ∑ i ∈ Finset.range t,
            (zLayer P (k - i) * zLayer P (k + 1 - j)) * (zLayer Q (l + i) * zLayer Q (l + j)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.range t,
            (zLayer P (k + 1 - i) * zLayer P (k - j)) * (zLayer Q (l + i) * zLayer Q (l + j)) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (zLayer_nonneg _) (zLayer_nonneg _))
        have step := zLayer_mul_succ_le hP (by omega : k - (i : ℤ) ≤ k - j)
        rwa [show k - j + 1 = k + 1 - j by omega, show k - i + 1 = k + 1 - i by omega] at step
      _ = (∑ i ∈ Finset.range t, zLayer P (k + 1 - i) * zLayer Q (l + i)) *
            (zLayer P (k - j) * zLayer Q (l + j)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ (∑ i ∈ Finset.range (t + 1), zLayer P (k + 1 - i) * zLayer Q (l + i)) *
            (zLayer P (k - j) * zLayer Q (l + j)) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (zLayer_nonneg _) (zLayer_nonneg _))
        rw [Finset.sum_range_succ]
        exact le_add_of_nonneg_right (mul_nonneg (zLayer_nonneg _) (zLayer_nonneg _))
  have hpos : S_pos_L ≤ S_pos_R := by
    have hshift :
        S_pos_L = ∑ j ∈ Finset.Ico (t : ℤ) (M : ℤ),
          (∑ i ∈ Finset.range t, zLayer P (k - i) * zLayer Q (l + i)) *
            (zLayer P (k - j) * zLayer Q (l + (j + 1))) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
          by have := (Finset.mem_Icc.mp hj).2; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j' hj' ↦ ⟨j' + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hj').1; omega,
          by have := (Finset.mem_Ico.mp hj').2; omega⟩, by omega⟩)
        (fun j _ ↦ by rw [show k + 1 - j = k - (j - 1) by omega,
          show l + j = l + (j - 1 + 1) by omega])
    have hsub : S_pos_L ≤ ∑ j ∈ Finset.Icc (t : ℤ) (M : ℤ),
        (∑ i ∈ Finset.range t, zLayer P (k - i) * zLayer Q (l + i)) *
          (zLayer P (k - j) * zLayer Q (l + (j + 1))) := by
      rw [hshift]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le⟩)
        (fun j _ _ ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (zLayer_nonneg _) (zLayer_nonneg _))
          (mul_nonneg (zLayer_nonneg _) (zLayer_nonneg _)))
    refine hsub.trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hjt : (t : ℤ) ≤ j := (Finset.mem_Icc.mp hj).1
    have hprod_le :
        (∑ i ∈ Finset.range t, zLayer P (k - i) * zLayer Q (l + i)) *
          (zLayer P (k - j) * zLayer Q (l + (j + 1))) ≤
        (∑ i ∈ Finset.Ico 1 (t + 1), zLayer P (k + 1 - i) * zLayer Q (l + i)) *
          (zLayer P (k - j) * zLayer Q (l + j)) := by
      have hreidx :
          ∑ i ∈ Finset.range t,
            (zLayer P (k - i) * zLayer Q (l + i)) * (zLayer P (k - j) * zLayer Q (l + (j + 1))) =
          ∑ i ∈ Finset.Ico 1 (t + 1),
            (zLayer P (k + 1 - i) * zLayer P (k - j)) *
              (zLayer Q (l + (i - 1)) * zLayer Q (l + (j + 1))) := by
        refine Finset.sum_bij (fun i _ ↦ i + 1)
          (fun i hi ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_left 1 i,
            Nat.add_lt_add_right (Finset.mem_range.mp hi) 1⟩)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun i' hi' ↦ ⟨i' - 1, Finset.mem_range.mpr (by
            have := Finset.mem_Ico.mp hi'; omega),
            by have := Finset.mem_Ico.mp hi'; omega⟩)
          (fun i _ ↦ by
            have h1 : k - ((i : ℕ) : ℤ) = k + 1 - ((i + 1 : ℕ) : ℤ) := by omega
            have h2 : l + ((i : ℕ) : ℤ) = l + (((i + 1 : ℕ) : ℤ) - 1) := by omega
            rw [h1, h2]; ring)
      rw [Finset.sum_mul, hreidx, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
      have step := zLayer_mul_succ_le hQ (by omega : l + ((i : ℤ) - 1) ≤ l + j)
      have hstep' : zLayer Q (l + ((i : ℤ) - 1)) * zLayer Q (l + (j + 1)) ≤
          zLayer Q (l + i) * zLayer Q (l + j) := by
        rwa [show l + (i - 1) + 1 = l + i by omega, show l + j + 1 = l + (j + 1) by omega] at step
      have hmain := mul_le_mul_of_nonneg_left hstep'
        (mul_nonneg (zLayer_nonneg (P := P) (k + 1 - i)) (zLayer_nonneg (P := P) (k - j)))
      calc (zLayer P (k + 1 - i) * zLayer P (k - j)) *
            (zLayer Q (l + (i - 1)) * zLayer Q (l + (j + 1)))
        _ ≤ (zLayer P (k + 1 - i) * zLayer P (k - j)) * (zLayer Q (l + i) * zLayer Q (l + j)) :=
          hmain
        _ = zLayer P (k + 1 - i) * zLayer Q (l + i) * (zLayer P (k - j) * zLayer Q (l + j)) := by
          ring
    refine hprod_le.trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (zLayer_nonneg _) (zLayer_nonneg _)))
    have hsplit_t : Finset.range (t + 1) = {0} ∪ Finset.Ico 1 (t + 1) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    rw [hsplit_t, Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [Finset.mem_singleton, Finset.mem_Ico] at hi1 hi2; omega)]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (zLayer_nonneg _) (zLayer_nonneg _))
  rw [hpartL, hpartR, mul_add, mul_add, mul_add, mul_add]
  exact add_le_add (add_le_add (by simpa only [Finset.mul_sum] using hneg) (mul_comm _ _).le)
    (by simpa only [Finset.mul_sum] using hpos)

private lemma exists_rat_coupling_of_isLYMPoset (hP : IsLYMPoset P) (k : ℕ)
    (hne₀ : (rankLayer P k).Nonempty) (hne₁ : (rankLayer P (k + 1)).Nonempty) :
    ∃ f : {x : P // posetRank x = k} → {y : P // posetRank y = k + 1} → ℚ,
      TauCeti.IsEdgeSupportedCoupling (fun x y ↦ x.1 < y.1)
        (fun _ ↦ (1 : ℚ) / layerSize P k) (fun _ ↦ (1 : ℚ) / layerSize P (k + 1)) f := by
  obtain ⟨g, hsupp, hrow, hcol⟩ :=
    exists_nat_coupling_of_twoLayerLYM hP.hasTwoLayerLYM k
  have hL₀ : (layerSize P k : ℚ) ≠ 0 :=
    by exact_mod_cast (layerSize_pos_iff_nonempty.mpr hne₀).ne'
  have hL₁ : (layerSize P (k + 1) : ℚ) ≠ 0 :=
    by exact_mod_cast (layerSize_pos_iff_nonempty.mpr hne₁).ne'
  refine ⟨fun x y ↦ (g x y : ℚ) / (layerSize P k * layerSize P (k + 1)), ?_⟩
  rw [TauCeti.isEdgeSupportedCoupling_iff]
  refine ⟨fun x y ↦ div_nonneg (Nat.cast_nonneg _) (by positivity), fun x y hnot ↦ ?_,
    fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [hsupp x y hnot]; simp
  · rw [← Finset.sum_div]
    have hr : (∑ y, (g x y : ℚ)) = (layerSize P (k + 1) : ℚ) := by exact_mod_cast hrow x
    rw [hr, div_eq_div_iff (mul_ne_zero hL₀ hL₁) hL₀, one_mul, mul_comm]
  · rw [← Finset.sum_div]
    have hc : (∑ x, (g x y : ℚ)) = (layerSize P k : ℚ) := by exact_mod_cast hcol y
    rw [hc, div_eq_div_iff (mul_ne_zero hL₀ hL₁) hL₁, one_mul]

variable (P Q) in
private lemma sum_zLayer_prod_eq_fin [Nonempty P] (m : ℕ) :
    ∑ k : Fin (rankHeight P + 1), zLayer P k.1 * zLayer Q ((m : ℤ) - k.1) =
      (layerSize (P × Q) m : ℚ) := by
  rw [layerSize_prod]; push_cast
  let N := max (rankHeight P) m + 1
  have h1 : ∑ k : Fin (rankHeight P + 1), zLayer P k.1 * zLayer Q ((m : ℤ) - k.1) =
      ∑ k ∈ Finset.range N, zLayer P k * zLayer Q ((m : ℤ) - k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ zLayer P k * zLayer Q ((m : ℤ) - k))]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
    have hk_gt : rankHeight P < k := by rw [Finset.mem_range] at hk; omega
    have hz : layerSize P k = 0 := layerSize_eq_zero_iff_rankHeight_lt.mpr hk_gt
    rw [zLayer_natCast, hz, Nat.cast_zero, zero_mul]
  have h2 : ∑ k ∈ Finset.range (m + 1), (layerSize P k : ℚ) * (layerSize Q (m - k) : ℚ) =
      ∑ k ∈ Finset.range N, zLayer P k * zLayer Q ((m : ℤ) - k) := by
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
      (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
      rw [zLayer_of_neg (P := Q) (by omega), mul_zero]
    · rw [Finset.mem_range] at hk
      rw [zLayer_natCast, show (m : ℤ) - k = ((m - k : ℕ) : ℤ) by omega, zLayer_natCast]
  rw [h1, ← h2]

variable (P Q) in
private lemma sum_zLayer_prod_eq_Icc (k l : ℤ) (m M : ℕ) (hkl : k + l = m)
    (hM : ∀ r : ℕ, r ≤ m → k - r ∈ Finset.Icc (- (M : ℤ)) (M : ℤ)) :
    ∑ j ∈ Finset.Icc (- (M : ℤ)) (M : ℤ), zLayer P (k - j) * zLayer Q (l + j) =
      (layerSize (P × Q) m : ℚ) := by
  rw [layerSize_prod]; push_cast; symm
  refine Finset.sum_bij_ne_zero (fun (r : ℕ) _ _ ↦ k - r)
    (fun r hr _ ↦ hM r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
    (fun _ _ _ _ _ _ h ↦ by omega) (fun j _ hnz ↦ ?_) (fun r hr _ ↦ ?_)
  · have hposP : 0 ≤ k - j := by
      by_contra hneg; exact hnz (by rw [zLayer_of_neg (P := P) (by omega), zero_mul])
    have hposQ : 0 ≤ l + j := by
      by_contra hneg; exact hnz (by rw [zLayer_of_neg (P := Q) (by omega), mul_zero])
    refine ⟨(k - j).toNat, Finset.mem_range.mpr (by omega), ?_, by omega⟩
    rw [← zLayer_natCast, ← zLayer_natCast, show ((k - j).toNat : ℤ) = k - j by omega,
      show ((m - (k - j).toNat : ℕ) : ℤ) = l + j by omega]
    exact hnz
  · have hle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show k - (k - r) = (r : ℤ) by omega, show l + (k - r) = ((m - r : ℕ) : ℤ) by omega,
      zLayer_natCast, zLayer_natCast]

private def contRunLen {n : ℕ} (A : Finset (Fin n)) : ℕ → ℕ
  | 0 => if h : 0 < n then if ⟨0, h⟩ ∈ A then 1 else 0 else 0
  | k + 1 => if h : k + 1 < n then if ⟨k + 1, h⟩ ∈ A then contRunLen A k + 1 else 0 else 0

private lemma contRunLen_spec {n : ℕ} (A : Finset (Fin n)) :
    ∀ k : ℕ, k < n → contRunLen A k ≤ k + 1 ∧
      (∀ i < contRunLen A k, ∃ h : k - i < n, ⟨k - i, h⟩ ∈ A) ∧
      (contRunLen A k ≤ k → ∃ h : k - contRunLen A k < n, ⟨k - contRunLen A k, h⟩ ∉ A) := by
  intro k; induction k with
  | zero =>
    intro hk; by_cases hm : ⟨0, hk⟩ ∈ A
    · have hval : contRunLen A 0 = 1 := by simp [contRunLen, hk, hm]
      rw [hval]; refine ⟨le_rfl, fun i hi ↦ ?_, fun h ↦ absurd h (by omega)⟩
      have hiz : i = 0 := by omega
      subst hiz; exact ⟨hk, hm⟩
    · have hval : contRunLen A 0 = 0 := by simp [contRunLen, hk, hm]
      rw [hval]; exact ⟨Nat.zero_le _, fun _ hi ↦ absurd hi (by omega), fun _ ↦ ⟨hk, hm⟩⟩
  | succ k' ih =>
    intro hk; obtain ⟨ih_le, ih_mem, ih_not⟩ := ih (by omega)
    by_cases hm : ⟨k' + 1, hk⟩ ∈ A
    · have hval : contRunLen A (k' + 1) = contRunLen A k' + 1 := by simp [contRunLen, hk, hm]
      rw [hval]; refine ⟨by omega, fun i hi ↦ ?_, fun hle ↦ ?_⟩
      · cases i with
        | zero => exact ⟨hk, hm⟩
        | succ i' =>
          obtain ⟨hsub, hmem⟩ := ih_mem i' (by omega)
          simpa [Nat.succ_sub_succ] using ⟨hsub, hmem⟩
      · obtain ⟨hsub, hnot⟩ := ih_not (by omega)
        simpa [Nat.succ_sub_succ] using ⟨hsub, hnot⟩
    · have hval : contRunLen A (k' + 1) = 0 := by simp [contRunLen, hk, hm]
      rw [hval]; exact ⟨Nat.zero_le _, fun _ hi ↦ absurd hi (by omega), fun _ ↦ ⟨hk, hm⟩⟩

private lemma exists_harper_block_coupling [Nonempty P] [Nonempty Q]
    (hP : IsLogConcavePoset P) (hQ : IsLogConcavePoset Q) (m : ℕ)
    (hm : m < rankHeight P + rankHeight Q) :
    ∃ g : Fin (rankHeight P + 1) → Fin (rankHeight P + 1) → ℚ,
      TauCeti.IsEdgeSupportedCoupling (fun k k' ↦ k'.1 = k.1 ∨ k'.1 = k.1 + 1)
        (fun k ↦ zLayer P k.1 * zLayer Q ((m : ℤ) - k.1) / layerSize (P × Q) m)
        (fun k' ↦ zLayer P k'.1 * zLayer Q (((m + 1 : ℕ) : ℤ) - k'.1) / layerSize (P × Q) (m + 1))
        g := by
  have hm_pos : 0 < layerSize (P × Q) m :=
    layerSize_pos_iff_le_rankHeight.mpr (by rw [rankHeight_prod]; omega)
  have hm1_pos : 0 < layerSize (P × Q) (m + 1) :=
    layerSize_pos_iff_le_rankHeight.mpr (by rw [rankHeight_prod]; omega)
  let w₁ : Fin (rankHeight P + 1) → ℚ :=
    fun k ↦ zLayer P k.1 * zLayer Q ((m : ℤ) - k.1) / layerSize (P × Q) m
  let w₂ : Fin (rankHeight P + 1) → ℚ :=
    fun k' ↦ zLayer P k'.1 * zLayer Q (((m + 1 : ℕ) : ℤ) - k'.1) / layerSize (P × Q) (m + 1)
  have hw₁ : ∀ k, 0 ≤ w₁ k := fun k ↦ div_nonneg (mul_nonneg (zLayer_nonneg _) (zLayer_nonneg _))
    (Nat.cast_nonneg _)
  have hw₂ : ∀ k', 0 ≤ w₂ k' := fun k' ↦ div_nonneg (mul_nonneg (zLayer_nonneg _) (zLayer_nonneg _))
    (Nat.cast_nonneg _)
  refine (TauCeti.exists_isEdgeSupportedCoupling_iff hw₁ hw₂).mpr ⟨?_, ?_⟩
  · simp only [w₁, w₂, ← Finset.sum_div, sum_zLayer_prod_eq_fin]
    rw [div_self (by exact_mod_cast hm_pos.ne'), div_self (by exact_mod_cast hm1_pos.ne')]
  · intro A B hAB
    have hall : ∀ (n : ℕ) (A B : Finset (Fin (rankHeight P + 1))), A.card ≤ n →
        (∀ k ∈ A, ∀ k', (k'.1 = k.1 ∨ k'.1 = k.1 + 1) → k' ∈ B) →
        ∑ k ∈ A, w₁ k ≤ ∑ k' ∈ B, w₂ k' := by
      intro n; induction n with
      | zero =>
        intro A B hcard _; rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard), Finset.sum_empty]
        exact Finset.sum_nonneg fun k' _ ↦ hw₂ k'
      | succ n ih =>
        intro A B hcard hclosed
        rcases A.eq_empty_or_nonempty with rfl | hAne
        · simp only [Finset.sum_empty]; exact Finset.sum_nonneg fun k' _ ↦ hw₂ k'
        · let kmax : Fin (rankHeight P + 1) := A.max' hAne
          have hkmax_mem : kmax ∈ A := Finset.max'_mem A hAne
          obtain ⟨ht_le, ht_mem, ht_not⟩ := contRunLen_spec A kmax.1 kmax.2
          have ht_pos_raw : 1 ≤ contRunLen A kmax.1 := by
            by_contra h0
            have h0_eq : contRunLen A kmax.1 = 0 := by omega
            obtain ⟨hsub, hnot⟩ := ht_not (by omega)
            have hk_eq : (⟨kmax.1 - contRunLen A kmax.1, hsub⟩ : Fin (rankHeight P + 1)) = kmax :=
              Fin.ext (by simp [h0_eq])
            rw [hk_eq] at hnot; exact hnot hkmax_mem
          let t := contRunLen A kmax.1
          have ht_pos : 1 ≤ t := ht_pos_raw
          have htle_kmax : t ≤ kmax.1 + 1 := ht_le
          let lo := kmax.1 - (t - 1)
          let I : Finset (Fin (rankHeight P + 1)) := A.filter fun a ↦ lo ≤ a.1
          let A' : Finset (Fin (rankHeight P + 1)) := A.filter fun a ↦ a.1 < lo
          let J : Finset (Fin (rankHeight P + 1)) := B.filter fun k' ↦ lo ≤ k'.1
          let B' : Finset (Fin (rankHeight P + 1)) := B.filter fun k' ↦ k'.1 < lo
          have hA_split : A = I ∪ A' := by
            ext a; simp only [I, A', Finset.mem_union, Finset.mem_filter]
            by_cases h : lo ≤ a.1 <;> simp [h, not_le.mp]
          have hA_disj : Disjoint I A' := Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
            simp only [I, A', Finset.mem_filter] at ha1 ha2; omega
          have hB_split : B = J ∪ B' := by
            ext k'; simp only [J, B', Finset.mem_union, Finset.mem_filter]
            by_cases h : lo ≤ k'.1 <;> simp [h, not_le.mp]
          have hB_disj : Disjoint J B' := Finset.disjoint_left.mpr fun k' hk1 hk2 ↦ by
            simp only [J, B', Finset.mem_filter] at hk1 hk2; omega
          have hA'_card : A'.card ≤ n := by
            have hsum := Finset.card_union_of_disjoint hA_disj
            rw [← hA_split] at hsum
            have hIpos : 0 < I.card := Finset.card_pos.mpr ⟨kmax, Finset.mem_filter.mpr
              ⟨hkmax_mem, Nat.sub_le _ _⟩⟩
            omega
          have hA'_closed : ∀ a ∈ A', ∀ k', (k'.1 = a.1 ∨ k'.1 = a.1 + 1) → k' ∈ B' := by
            intro a ha k' hk'; rw [Finset.mem_filter] at ha
            refine Finset.mem_filter.mpr ⟨hclosed a ha.1 k' hk', ?_⟩
            rcases hk' with heq | heq
            · omega
            · by_contra hge
              obtain ⟨hsub, hnotA⟩ := ht_not (by dsimp only [lo] at *; omega)
              have ha_eq : a = ⟨kmax.1 - t, hsub⟩ := Fin.ext (by dsimp only [lo, t] at *; omega)
              rw [← ha_eq] at hnotA; exact hnotA ha.1
          have hrest : ∑ k ∈ A', w₁ k ≤ ∑ k' ∈ B', w₂ k' := ih A' B' hA'_card hA'_closed
          let M : ℕ := rankHeight P + m + t + 2
          let kZ : ℤ := (kmax.1 : ℤ)
          let lZ : ℤ := (m : ℤ) - (kmax.1 : ℤ)
          have hkmax_lt : kmax.1 ≤ rankHeight P := Nat.lt_succ_iff.mp kmax.2
          have hblk := harper_block_interval_ineq hP hQ kZ lZ t M (by dsimp only [M]; omega)
          have hdenL : ∑ j ∈ Finset.Icc (- (M : ℤ)) (M : ℤ),
              zLayer P (kZ + 1 - j) * zLayer Q (lZ + j) = (layerSize (P × Q) (m + 1) : ℚ) :=
            sum_zLayer_prod_eq_Icc P Q (kZ + 1) lZ (m + 1) M (by dsimp only [kZ, lZ]; omega)
              fun r hr ↦ Finset.mem_Icc.mpr ⟨by dsimp only [kZ, M]; omega,
                by dsimp only [kZ, M]; omega⟩
          have hdenR : ∑ j ∈ Finset.Icc (- (M : ℤ)) (M : ℤ),
              zLayer P (kZ - j) * zLayer Q (lZ + j) = (layerSize (P × Q) m : ℚ) :=
            sum_zLayer_prod_eq_Icc P Q kZ lZ m M (by dsimp only [kZ, lZ]; omega)
              fun r hr ↦ Finset.mem_Icc.mpr ⟨by dsimp only [kZ, M]; omega,
                by dsimp only [kZ, M]; omega⟩
          rw [hdenL, hdenR] at hblk
          have hI_eq : ∑ a ∈ I, w₁ a =
              (∑ i ∈ Finset.range t, zLayer P (kZ - i) * zLayer Q (lZ + i)) /
                layerSize (P × Q) m := by
            rw [← Finset.sum_div]; congr 1
            refine Finset.sum_bij (fun a _ ↦ kmax.1 - a.1) (fun a ha ↦ ?_)
              (fun a₁ ha₁ a₂ ha₂ h ↦ ?_) (fun i hi ↦ ?_) (fun a ha ↦ ?_)
            · rw [Finset.mem_filter] at ha
              have hle : a ≤ kmax := Finset.le_max' A a ha.1
              rw [Finset.mem_range]; dsimp only [lo] at ha; omega
            · rw [Finset.mem_filter] at ha₁ ha₂
              have h1 : a₁.1 ≤ kmax.1 := Finset.le_max' A a₁ ha₁.1
              have h2 : a₂.1 ≤ kmax.1 := Finset.le_max' A a₂ ha₂.1
              exact Fin.ext (by omega)
            · have hi' : i < t := Finset.mem_range.mp hi
              obtain ⟨hsub, hmem⟩ := ht_mem i hi'
              refine ⟨⟨kmax.1 - i, hsub⟩, Finset.mem_filter.mpr
                ⟨hmem, by dsimp only [lo]; omega⟩, by simp only; omega⟩
            · rw [Finset.mem_filter] at ha
              have hle : a.1 ≤ kmax.1 := Finset.le_max' A a ha.1
              rw [show kZ - ((kmax.1 - a.1 : ℕ) : ℤ) = (a.1 : ℤ) by dsimp only [kZ]; omega,
                show lZ + ((kmax.1 - a.1 : ℕ) : ℤ) = (m : ℤ) - a.1 by dsimp only [lZ]; omega]
          have hJ_ge : (∑ i ∈ Finset.range (t + 1), zLayer P (kZ + 1 - i) * zLayer Q (lZ + i)) /
              layerSize (P × Q) (m + 1) ≤ ∑ k' ∈ J, w₂ k' := by
            rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            let S := (Finset.range (t + 1)).filter (fun i ↦ kmax.1 + 1 - i ≤ rankHeight P)
            have hS_eq : ∑ i ∈ Finset.range (t + 1), zLayer P (kZ + 1 - i) * zLayer Q (lZ + i) =
                ∑ i ∈ S, zLayer P (kZ + 1 - i) * zLayer Q (lZ + i) := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ ?_
              have hi' : i < t + 1 := Finset.mem_range.mp hi
              rw [Finset.mem_filter, not_and] at hnot
              have hgt : rankHeight P < kmax.1 + 1 - i := by have := hnot hi; omega
              have hk0 : i = 0 ∧ kmax.1 = rankHeight P := by omega
              have hz : layerSize P (rankHeight P + 1) = 0 :=
                layerSize_eq_zero_iff_rankHeight_lt.mpr (by omega)
              rw [hk0.1, show kZ + 1 - ((0 : ℕ) : ℤ) = ((rankHeight P + 1 : ℕ) : ℤ) by
                  dsimp only [kZ]; omega, zLayer_natCast, hz, Nat.cast_zero, zero_mul]
            let φ : ℕ → Fin (rankHeight P + 1) :=
              fun i ↦ ⟨min (kmax.1 + 1 - i) (rankHeight P), Nat.lt_succ_of_le (min_le_right _ _)⟩
            have hφ_inj : Set.InjOn φ (S : Set ℕ) := by
              intro i₁ hi₁ i₂ hi₂ heq
              have h1 : i₁ ∈ S := hi₁; have h2 : i₂ ∈ S := hi₂
              dsimp only [S] at h1 h2; rw [Finset.mem_filter, Finset.mem_range] at h1 h2
              have hval := congrArg Fin.val heq
              dsimp only [φ] at hval; rw [min_eq_left h1.2, min_eq_left h2.2] at hval; omega
            have hS_img : S.image φ ⊆ J := by
              intro k' hk'; rcases Finset.mem_image.mp hk' with ⟨i, hi, rfl⟩
              rw [Finset.mem_filter, Finset.mem_range] at hi
              have hval : (φ i).1 = kmax.1 + 1 - i := min_eq_left hi.2
              refine Finset.mem_filter.mpr ⟨?_, by dsimp only [lo]; rw [hval]; omega⟩
              rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi.1) with rfl | hit
              · obtain ⟨hsub, hmem⟩ := ht_mem (t - 1) (by omega)
                exact hclosed ⟨kmax.1 - (t - 1), hsub⟩ hmem (φ t)
                  (Or.inl (by rw [hval]; simp; omega))
              · obtain ⟨hsub, hmem⟩ := ht_mem i hit
                exact hclosed ⟨kmax.1 - i, hsub⟩ hmem (φ i) (Or.inr (by rw [hval]; simp; omega))
            have hS_sum : ∑ i ∈ S, zLayer P (kZ + 1 - i) * zLayer Q (lZ + i) =
                ∑ k' ∈ S.image φ, zLayer P k'.1 * zLayer Q (((m + 1 : ℕ) : ℤ) - k'.1) := by
              symm; refine (Finset.sum_image (f := fun k' : Fin (rankHeight P + 1) ↦
                  zLayer P k'.1 * zLayer Q (((m + 1 : ℕ) : ℤ) - k'.1)) hφ_inj).trans ?_
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [Finset.mem_filter, Finset.mem_range] at hi
              have hval : (φ i).1 = kmax.1 + 1 - i := min_eq_left hi.2
              rw [hval, show ((kmax.1 + 1 - i : ℕ) : ℤ) = kZ + 1 - i by dsimp only [kZ]; omega,
                show (((m + 1 : ℕ) : ℤ) - (kZ + 1 - i)) = lZ + i by dsimp only [kZ, lZ]; omega]
            rw [hS_eq, hS_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg hS_img fun k' _ _ ↦
              mul_nonneg (zLayer_nonneg _) (zLayer_nonneg _)
          have hI_le_J : ∑ a ∈ I, w₁ a ≤ ∑ k' ∈ J, w₂ k' := by
            rw [hI_eq]; refine le_trans ?_ hJ_ge
            rw [div_le_div_iff₀ (by exact_mod_cast hm_pos) (by exact_mod_cast hm1_pos)]; exact hblk
          rw [hA_split, Finset.sum_union hA_disj, hB_split, Finset.sum_union hB_disj]
          exact add_le_add hI_le_J hrest
    exact hall (rankHeight P + 1) A B (le_trans (Finset.card_le_univ _) (by simp)) hAB

private lemma sum_prod_fst_slice [DecidableEq Q] {m k' : ℕ} (y : Q)
    (hy : k' + posetRank y = m) (f : {x' : P // posetRank x' = k'} → ℚ) :
    ∑ v : {v : P × Q // posetRank v = m},
      (if h : posetRank v.1.1 = k' ∧ y = v.1.2 then f ⟨v.1.1, h.1⟩ else 0) =
      ∑ x' : {x' : P // posetRank x' = k'}, f x' := by
  classical
  let φ : {x' : P // posetRank x' = k'} → {v : P × Q // posetRank v = m} :=
    fun x' ↦ ⟨(x'.1, y), by rw [posetRank_prod, x'.2, hy]⟩
  have hφ_inj : Function.Injective φ := fun a b h ↦
    Subtype.ext (congrArg Prod.fst (Subtype.ext_iff.mp h))
  have hsub : ∑ v : {v : P × Q // posetRank v = m},
      (if h : posetRank v.1.1 = k' ∧ y = v.1.2 then f ⟨v.1.1, h.1⟩ else 0) =
      ∑ v ∈ Finset.univ.image φ,
        (if h : posetRank v.1.1 = k' ∧ y = v.1.2 then f ⟨v.1.1, h.1⟩ else 0) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvnot ↦ ?_
    split_ifs with h
    · exfalso; apply hvnot; rw [Finset.mem_image]
      refine ⟨⟨v.1.1, h.1⟩, Finset.mem_univ _, Subtype.ext (Prod.ext rfl h.2)⟩
    · rfl
  rw [hsub, Finset.sum_image (fun a _ b _ h ↦ hφ_inj h)]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  have hcond : posetRank (φ x').1.1 = k' ∧ y = (φ x').1.2 := ⟨x'.2, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]

private lemma sum_prod_snd_slice [DecidableEq P] {m l' : ℕ} (x : P)
    (hx : posetRank x + l' = m) (f : {y' : Q // posetRank y' = l'} → ℚ) :
    ∑ v : {v : P × Q // posetRank v = m},
      (if h : posetRank v.1.2 = l' ∧ x = v.1.1 then f ⟨v.1.2, h.1⟩ else 0) =
      ∑ y' : {y' : Q // posetRank y' = l'}, f y' := by
  classical
  let φ : {y' : Q // posetRank y' = l'} → {v : P × Q // posetRank v = m} :=
    fun y' ↦ ⟨(x, y'.1), by rw [posetRank_prod, y'.2, hx]⟩
  have hφ_inj : Function.Injective φ := fun a b h ↦
    Subtype.ext (congrArg Prod.snd (Subtype.ext_iff.mp h))
  have hsub : ∑ v : {v : P × Q // posetRank v = m},
      (if h : posetRank v.1.2 = l' ∧ x = v.1.1 then f ⟨v.1.2, h.1⟩ else 0) =
      ∑ v ∈ Finset.univ.image φ,
        (if h : posetRank v.1.2 = l' ∧ x = v.1.1 then f ⟨v.1.2, h.1⟩ else 0) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvnot ↦ ?_
    split_ifs with h
    · exfalso; apply hvnot; rw [Finset.mem_image]
      refine ⟨⟨v.1.2, h.1⟩, Finset.mem_univ _, Subtype.ext (Prod.ext h.2 rfl)⟩
    · rfl
  rw [hsub, Finset.sum_image (fun a _ b _ h ↦ hφ_inj h)]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  have hcond : posetRank (φ y').1.2 = l' ∧ x = (φ y').1.1 := ⟨y'.2, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]

private lemma rat_coupling_heq {α : Type*} {r : α → ℕ}
    (f : (k : ℕ) → {x : α // r x = k} → {y : α // r y = k + 1} → ℚ)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) {x y : α} (hx₁ : r x = k₁) (hx₂ : r x = k₂)
    (hy₁ : r y = k₁ + 1) (hy₂ : r y = k₂ + 1) :
    f k₁ ⟨x, hx₁⟩ ⟨y, hy₁⟩ = f k₂ ⟨x, hx₂⟩ ⟨y, hy₂⟩ := by subst hk; rfl

private lemma g_row_split {h : ℕ} (g : Fin (h + 1) → Fin (h + 1) → ℚ)
    (hsupp : ∀ k k', ¬ (k'.1 = k.1 ∨ k'.1 = k.1 + 1) → g k k' = 0) (k : ℕ) (hk : k ≤ h) :
    (if hlt : k < h then g ⟨k, Nat.lt_succ_of_le hk⟩ ⟨k + 1, Nat.lt_succ_of_le hlt⟩ else 0) +
      g ⟨k, Nat.lt_succ_of_le hk⟩ ⟨k, Nat.lt_succ_of_le hk⟩ =
      ∑ k' : Fin (h + 1), g ⟨k, Nat.lt_succ_of_le hk⟩ k' := by
  let k₀ : Fin (h + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  by_cases hlt : k < h
  · simp only [hlt, ↓reduceDIte]
    let k₁ : Fin (h + 1) := ⟨k + 1, Nat.lt_succ_of_le hlt⟩
    have hne : k₁ ≠ k₀ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [k₁, k₀] at this; omega
    rw [← Finset.sum_subset (s₁ := {k₁, k₀}) (Finset.subset_univ _), Finset.sum_pair hne]
    intro k' _ hk'; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
    exact hsupp k₀ k' fun hrel ↦ hrel.elim (fun heq ↦ hk'.2 (Fin.ext heq))
      (fun heq ↦ hk'.1 (Fin.ext (by dsimp [k₁, k₀]; exact heq)))
  · simp only [hlt, ↓reduceDIte, zero_add]
    rw [Finset.sum_eq_single k₀]
    · intro k' _ hk'; exact hsupp k₀ k' fun hrel ↦ hrel.elim (fun heq ↦ hk' (Fin.ext heq))
        (fun heq ↦ by have := k'.2; dsimp [k₀] at heq; omega)
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma g_col_split {h : ℕ} (g : Fin (h + 1) → Fin (h + 1) → ℚ)
    (hsupp : ∀ k k', ¬ (k'.1 = k.1 ∨ k'.1 = k.1 + 1) → g k k' = 0) (k' : ℕ) (hk' : k' ≤ h) :
    (if hpos : 0 < k' then g ⟨k' - 1, by omega⟩ ⟨k', Nat.lt_succ_of_le hk'⟩ else 0) +
      g ⟨k', Nat.lt_succ_of_le hk'⟩ ⟨k', Nat.lt_succ_of_le hk'⟩ =
      ∑ k : Fin (h + 1), g k ⟨k', Nat.lt_succ_of_le hk'⟩ := by
  let k₁ : Fin (h + 1) := ⟨k', Nat.lt_succ_of_le hk'⟩
  by_cases hpos : 0 < k'
  · simp only [hpos, ↓reduceDIte]
    let k₀ : Fin (h + 1) := ⟨k' - 1, by omega⟩
    have hne : k₀ ≠ k₁ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [k₀, k₁] at this; omega
    rw [← Finset.sum_subset (s₁ := {k₀, k₁}) (Finset.subset_univ _), Finset.sum_pair hne]
    intro k _ hk; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hsupp k k₁ fun hrel ↦ hrel.elim (fun heq ↦ hk.2 (Fin.ext heq.symm))
      (fun heq ↦ hk.1 (Fin.ext (by dsimp [k₀, k₁] at heq ⊢; omega)))
  · simp only [hpos, ↓reduceDIte, zero_add]
    rw [Finset.sum_eq_single k₁]
    · intro k _ hk; exact hsupp k k₁ fun hrel ↦ hrel.elim (fun heq ↦ hk (Fin.ext heq.symm))
        (fun heq ↦ by dsimp [k₁] at heq; omega)
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- **Harper's product LYM theorem**: the product `P × Q` of two log-concave LYM posets is a LYM
poset. -/
theorem harper_prod_isLYMPoset (hPL : IsLYMPoset P) (hPC : IsLogConcavePoset P)
    (hQL : IsLYMPoset Q) (hQC : IsLogConcavePoset Q) : IsLYMPoset (P × Q) := by
  classical
  rcases isEmpty_or_nonempty P with hEP | hNP
  · intro A _; have : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p _ ↦ hEP.false p.1
    subst this; simp
  rcases isEmpty_or_nonempty Q with hEQ | hNQ
  · intro A _; have : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p _ ↦ hEQ.false p.2
    subst this; simp
  refine isLYMPoset_of_twoLayerLYM (hasTwoLayerLYM_of_couplings fun m _ hne₁ ↦ ?_)
  have hm1_pos : 0 < layerSize (P × Q) (m + 1) := layerSize_pos_iff_nonempty.mpr hne₁
  have hm_lt : m < rankHeight P + rankHeight Q := by
    have hle := layerSize_pos_iff_le_rankHeight.mp hm1_pos; rw [rankHeight_prod] at hle; omega
  obtain ⟨g, hg⟩ := exists_harper_block_coupling hPC hQC m hm_lt
  let cP : (k : ℕ) → {x : P // posetRank x = k} → {x' : P // posetRank x' = k + 1} → ℚ :=
    fun k x x' ↦ if hk : k < rankHeight P then (exists_rat_coupling_of_isLYMPoset hPL k
      (rankLayer_nonempty_of_le_rankHeight hk.le)
      (rankLayer_nonempty_of_le_rankHeight hk)).choose x x' else 0
  let cQ : (l : ℕ) → {y : Q // posetRank y = l} → {y' : Q // posetRank y' = l + 1} → ℚ :=
    fun l y y' ↦ if hl : l < rankHeight Q then (exists_rat_coupling_of_isLYMPoset hQL l
      (rankLayer_nonempty_of_le_rankHeight hl.le)
      (rankLayer_nonempty_of_le_rankHeight hl)).choose y y' else 0
  have hcP : ∀ (k : ℕ) (hk : k < rankHeight P),
      TauCeti.IsEdgeSupportedCoupling (fun x x' ↦ x.1 < x'.1)
        (fun _ ↦ (1 : ℚ) / layerSize P k) (fun _ ↦ (1 : ℚ) / layerSize P (k + 1)) (cP k) :=
    fun k hk ↦ by
      have hsub : cP k = (exists_rat_coupling_of_isLYMPoset hPL k
          (rankLayer_nonempty_of_le_rankHeight hk.le)
          (rankLayer_nonempty_of_le_rankHeight hk)).choose := by ext x x'; simp [cP, hk]
      rw [hsub]; exact (exists_rat_coupling_of_isLYMPoset hPL k
        (rankLayer_nonempty_of_le_rankHeight hk.le)
        (rankLayer_nonempty_of_le_rankHeight hk)).choose_spec
  have hcQ : ∀ (l : ℕ) (hl : l < rankHeight Q),
      TauCeti.IsEdgeSupportedCoupling (fun y y' ↦ y.1 < y'.1)
        (fun _ ↦ (1 : ℚ) / layerSize Q l) (fun _ ↦ (1 : ℚ) / layerSize Q (l + 1)) (cQ l) :=
    fun l hl ↦ by
      have hsub : cQ l = (exists_rat_coupling_of_isLYMPoset hQL l
          (rankLayer_nonempty_of_le_rankHeight hl.le)
          (rankLayer_nonempty_of_le_rankHeight hl)).choose := by ext y y'; simp [cQ, hl]
      rw [hsub]; exact (exists_rat_coupling_of_isLYMPoset hQL l
        (rankLayer_nonempty_of_le_rankHeight hl.le)
        (rankLayer_nonempty_of_le_rankHeight hl)).choose_spec
  let idxP : P → Fin (rankHeight P + 1) :=
    fun x ↦ ⟨posetRank x, Nat.lt_succ_of_le (posetRank_le_rankHeight x)⟩
  let F₁ : {u : P × Q // posetRank u = m} → {v : P × Q // posetRank v = m + 1} → ℚ :=
    fun u v ↦ if h : posetRank v.1.1 = posetRank u.1.1 + 1 ∧ u.1.2 = v.1.2 then
      g (idxP u.1.1) (idxP v.1.1) / layerSize Q (posetRank u.1.2) *
        cP (posetRank u.1.1) ⟨u.1.1, rfl⟩ ⟨v.1.1, h.1⟩ else 0
  let F₂ : {u : P × Q // posetRank u = m} → {v : P × Q // posetRank v = m + 1} → ℚ :=
    fun u v ↦ if h : posetRank v.1.2 = posetRank u.1.2 + 1 ∧ u.1.1 = v.1.1 then
      g (idxP u.1.1) (idxP v.1.1) / layerSize P (posetRank u.1.1) *
        cQ (posetRank u.1.2) ⟨u.1.2, rfl⟩ ⟨v.1.2, h.1⟩ else 0
  refine ⟨fun u v ↦ F₁ u v + F₂ u v, ?_⟩
  rw [TauCeti.isEdgeSupportedCoupling_iff]
  have hF₁_nn : ∀ u v, 0 ≤ F₁ u v := fun u v ↦ by
    dsimp only [F₁]; split_ifs with h
    · exact mul_nonneg (div_nonneg (hg.nonneg _ _) (Nat.cast_nonneg _))
        ((hcP _ (lt_of_lt_of_le (by omega) (posetRank_le_rankHeight v.1.1))).nonneg _ _)
    · exact le_rfl
  have hF₂_nn : ∀ u v, 0 ≤ F₂ u v := fun u v ↦ by
    dsimp only [F₂]; split_ifs with h
    · exact mul_nonneg (div_nonneg (hg.nonneg _ _) (Nat.cast_nonneg _))
        ((hcQ _ (lt_of_lt_of_le (by omega) (posetRank_le_rankHeight v.1.2))).nonneg _ _)
    · exact le_rfl
  refine ⟨fun u v ↦ add_nonneg (hF₁_nn u v) (hF₂_nn u v), fun u v hnot ↦ ?_, fun u ↦ ?_,
    fun v ↦ ?_⟩
  · have h1 : F₁ u v = 0 := by
      dsimp only [F₁]; split_ifs with h
      · have hk := lt_of_lt_of_le (by omega : posetRank u.1.1 < posetRank v.1.1)
          (posetRank_le_rankHeight v.1.1)
        rw [(hcP _ hk).eq_zero_of_not_rel fun hlt ↦ hnot (Prod.lt_iff.mpr (Or.inl ⟨hlt, h.2.le⟩)),
          mul_zero]
      · rfl
    have h2 : F₂ u v = 0 := by
      dsimp only [F₂]; split_ifs with h
      · have hl := lt_of_lt_of_le (by omega : posetRank u.1.2 < posetRank v.1.2)
          (posetRank_le_rankHeight v.1.2)
        rw [(hcQ _ hl).eq_zero_of_not_rel fun hlt ↦ hnot (Prod.lt_iff.mpr (Or.inr ⟨h.2.le, hlt⟩)),
          mul_zero]
      · rfl
    simp [h1, h2]
  · rcases u with ⟨⟨x, y⟩, hu⟩
    have hxy_rk : posetRank x + posetRank y = m := by rwa [posetRank_prod] at hu
    have hp_pos : (0 : ℚ) < layerSize P (posetRank x) := by exact_mod_cast layerSize_pos x
    have hq_pos : (0 : ℚ) < layerSize Q (posetRank y) := by exact_mod_cast layerSize_pos y
    have hrow1 : ∑ v : {v : P × Q // posetRank v = m + 1}, F₁ ⟨(x, y), hu⟩ v =
        (if hk : posetRank x < rankHeight P then
          g (idxP x) ⟨posetRank x + 1, Nat.lt_succ_of_le hk⟩ else 0) /
          (layerSize P (posetRank x) * layerSize Q (posetRank y)) := by
      by_cases hk : posetRank x < rankHeight P
      · simp only [hk, ↓reduceDIte]
        let k₁ : Fin (rankHeight P + 1) := ⟨posetRank x + 1, Nat.lt_succ_of_le hk⟩
        have hslice := sum_prod_fst_slice (P := P) (Q := Q) y (by omega : posetRank x + 1 +
          posetRank y = m + 1) (fun x' ↦ g (idxP x) k₁ / layerSize Q (posetRank y) *
            cP (posetRank x) ⟨x, rfl⟩ x')
        have heq : ∑ v : {v : P × Q // posetRank v = m + 1}, F₁ ⟨(x, y), hu⟩ v =
            ∑ v : {v : P × Q // posetRank v = m + 1},
              if h : posetRank v.1.1 = posetRank x + 1 ∧ y = v.1.2 then
                g (idxP x) k₁ / layerSize Q (posetRank y) *
                  cP (posetRank x) ⟨x, rfl⟩ ⟨v.1.1, h.1⟩ else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          dsimp only [F₁]; split_ifs with h
          · rw [show idxP v.1.1 = k₁ from Fin.ext h.1]
          · rfl
        rw [heq, hslice, ← Finset.mul_sum, (hcP _ hk).sum_right ⟨x, rfl⟩,
          div_mul_div_comm, mul_one, mul_comm (layerSize Q _ : ℚ)]
      · simp only [hk, ↓reduceDIte, zero_div]
        refine Finset.sum_eq_zero fun v _ ↦ ?_; dsimp only [F₁]; split_ifs with h
        · have := posetRank_le_rankHeight v.1.1; omega
        · rfl
    have hrow2 : ∑ v : {v : P × Q // posetRank v = m + 1}, F₂ ⟨(x, y), hu⟩ v =
        g (idxP x) (idxP x) / (layerSize P (posetRank x) * layerSize Q (posetRank y)) := by
      by_cases hl : posetRank y < rankHeight Q
      · have hslice := sum_prod_snd_slice (P := P) (Q := Q) x (by omega : posetRank x +
          (posetRank y + 1) = m + 1) (fun y' ↦ g (idxP x) (idxP x) / layerSize P (posetRank x) *
            cQ (posetRank y) ⟨y, rfl⟩ y')
        have heq : ∑ v : {v : P × Q // posetRank v = m + 1}, F₂ ⟨(x, y), hu⟩ v =
            ∑ v : {v : P × Q // posetRank v = m + 1},
              if h : posetRank v.1.2 = posetRank y + 1 ∧ x = v.1.1 then
                g (idxP x) (idxP x) / layerSize P (posetRank x) *
                  cQ (posetRank y) ⟨y, rfl⟩ ⟨v.1.2, h.1⟩ else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          dsimp only [F₂]; split_ifs with h
          · rw [show idxP v.1.1 = idxP x from Fin.ext (congrArg posetRank h.2.symm)]
          · rfl
        rw [heq, hslice, ← Finset.mul_sum, (hcQ _ hl).sum_right ⟨y, rfl⟩,
          div_mul_div_comm, mul_one]
      · have hzero : ∑ v : {v : P × Q // posetRank v = m + 1}, F₂ ⟨(x, y), hu⟩ v = 0 := by
          refine Finset.sum_eq_zero fun v _ ↦ ?_; dsimp only [F₂]; split_ifs with h
          · have := posetRank_le_rankHeight v.1.2; omega
          · rfl
        have hcol0 : ∑ k : Fin (rankHeight P + 1), g k (idxP x) = 0 := by
          rw [hg.sum_left (idxP x)]
          have hz : layerSize Q (posetRank y + 1) = 0 :=
            layerSize_eq_zero_iff_rankHeight_lt.mpr (by have := posetRank_le_rankHeight y; omega)
          have heq : (((m + 1 : ℕ) : ℤ) - (idxP x).1) = ((posetRank y + 1 : ℕ) : ℤ) := by
            dsimp [idxP]; omega
          rw [heq, zLayer_natCast (P := Q), hz, Nat.cast_zero, mul_zero, zero_div]
        have hg0 : g (idxP x) (idxP x) = 0 := le_antisymm
          (le_trans (Finset.single_le_sum (fun k _ ↦ hg.nonneg k (idxP x)) (Finset.mem_univ _))
            hcol0.le) (hg.nonneg _ _)
        rw [hzero, hg0, zero_div]
    have hgrow := g_row_split g (fun _ _ h ↦ hg.eq_zero_of_not_rel h) (posetRank x)
      (posetRank_le_rankHeight x)
    rw [hg.sum_right (idxP x)] at hgrow
    dsimp only [idxP] at hgrow
    have hm_pos_q : (0 : ℚ) < layerSize (P × Q) m :=
      by exact_mod_cast layerSize_pos_iff_le_rankHeight.mpr (by rw [rankHeight_prod]; omega)
    rw [Finset.sum_add_distrib, hrow1, hrow2, ← add_div, hgrow, zLayer_natCast,
      show (m : ℤ) - posetRank x = (posetRank y : ℤ) by omega, zLayer_natCast]
    field_simp [hp_pos.ne', hq_pos.ne', hm_pos_q.ne']
  · rcases v with ⟨⟨x', y'⟩, hv⟩
    have hx'y'_rk : posetRank x' + posetRank y' = m + 1 := by rwa [posetRank_prod] at hv
    have hp'_pos : (0 : ℚ) < layerSize P (posetRank x') := by exact_mod_cast layerSize_pos x'
    have hq'_pos : (0 : ℚ) < layerSize Q (posetRank y') := by exact_mod_cast layerSize_pos y'
    have hcol1 : ∑ u : {u : P × Q // posetRank u = m}, F₁ u ⟨(x', y'), hv⟩ =
        (if hk : 0 < posetRank x' then
          g ⟨posetRank x' - 1, by have := posetRank_le_rankHeight x'; omega⟩ (idxP x') else 0) /
          (layerSize P (posetRank x') * layerSize Q (posetRank y')) := by
      by_cases hk : 0 < posetRank x'
      · simp only [hk, ↓reduceDIte]
        let k₀ : Fin (rankHeight P + 1) :=
          ⟨posetRank x' - 1, by have := posetRank_le_rankHeight x'; omega⟩
        have hslice := sum_prod_fst_slice (P := P) (Q := Q) y'
          (by omega : posetRank x' - 1 + posetRank y' = m)
          (fun x ↦ g k₀ (idxP x') / layerSize Q (posetRank y') *
            cP (posetRank x' - 1) x ⟨x', by omega⟩)
        have heq : ∑ u : {u : P × Q // posetRank u = m}, F₁ u ⟨(x', y'), hv⟩ =
            ∑ u : {u : P × Q // posetRank u = m},
              if h : posetRank u.1.1 = posetRank x' - 1 ∧ y' = u.1.2 then
                g k₀ (idxP x') / layerSize Q (posetRank y') *
                  cP (posetRank x' - 1) ⟨u.1.1, h.1⟩ ⟨x', by omega⟩ else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_; dsimp only [F₁]
          by_cases h1 : posetRank x' = posetRank u.1.1 + 1 ∧ u.1.2 = y'
          · have h2 : posetRank u.1.1 = posetRank x' - 1 ∧ y' = u.1.2 := ⟨by omega, h1.2.symm⟩
            have hk_eq : posetRank u.1.1 = posetRank x' - 1 := by omega
            rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
              show idxP u.1.1 = k₀ from Fin.ext (by dsimp only [idxP, k₀]; omega),
              show posetRank u.1.2 = posetRank y' from congrArg posetRank h1.2,
              rat_coupling_heq cP hk_eq]
          · have h2 : ¬ (posetRank u.1.1 = posetRank x' - 1 ∧ y' = u.1.2) :=
              fun ⟨ha, hb⟩ ↦ h1 ⟨by omega, hb.symm⟩
            rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
        have hk_lt : posetRank x' - 1 < rankHeight P := by
          have := posetRank_le_rankHeight x'; omega
        rw [heq, hslice, ← Finset.mul_sum, (hcP _ hk_lt).sum_left ⟨x', by omega⟩,
          show posetRank x' - 1 + 1 = posetRank x' by omega,
          div_mul_div_comm, mul_one, mul_comm (layerSize Q _ : ℚ)]
      · simp only [hk, ↓reduceDIte, zero_div]
        refine Finset.sum_eq_zero fun u _ ↦ ?_; dsimp only [F₁]; split_ifs with h
        · omega
        · rfl
    have hcol2 : ∑ u : {u : P × Q // posetRank u = m}, F₂ u ⟨(x', y'), hv⟩ =
        g (idxP x') (idxP x') / (layerSize P (posetRank x') * layerSize Q (posetRank y')) := by
      by_cases hl : 0 < posetRank y'
      · have hslice := sum_prod_snd_slice (P := P) (Q := Q) x'
          (by omega : posetRank x' + (posetRank y' - 1) = m)
          (fun y ↦ g (idxP x') (idxP x') / layerSize P (posetRank x') *
            cQ (posetRank y' - 1) y ⟨y', by omega⟩)
        have heq : ∑ u : {u : P × Q // posetRank u = m}, F₂ u ⟨(x', y'), hv⟩ =
            ∑ u : {u : P × Q // posetRank u = m},
              if h : posetRank u.1.2 = posetRank y' - 1 ∧ x' = u.1.1 then
                g (idxP x') (idxP x') / layerSize P (posetRank x') *
                  cQ (posetRank y' - 1) ⟨u.1.2, h.1⟩ ⟨y', by omega⟩ else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_; dsimp only [F₂]
          by_cases h1 : posetRank y' = posetRank u.1.2 + 1 ∧ u.1.1 = x'
          · have h2 : posetRank u.1.2 = posetRank y' - 1 ∧ x' = u.1.1 := ⟨by omega, h1.2.symm⟩
            have hl_eq : posetRank u.1.2 = posetRank y' - 1 := by omega
            have hx_rk : posetRank u.1.1 = posetRank x' := congrArg posetRank h1.2
            rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
              show idxP u.1.1 = idxP x' from Fin.ext hx_rk, hx_rk, rat_coupling_heq cQ hl_eq]
          · have h2 : ¬ (posetRank u.1.2 = posetRank y' - 1 ∧ x' = u.1.1) :=
              fun ⟨ha, hb⟩ ↦ h1 ⟨by omega, hb.symm⟩
            rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
        have hl_lt : posetRank y' - 1 < rankHeight Q := by
          have := posetRank_le_rankHeight y'; omega
        rw [heq, hslice, ← Finset.mul_sum, (hcQ _ hl_lt).sum_left ⟨y', by omega⟩,
          show posetRank y' - 1 + 1 = posetRank y' by omega, div_mul_div_comm, mul_one]
      · have hzero : ∑ u : {u : P × Q // posetRank u = m}, F₂ u ⟨(x', y'), hv⟩ = 0 := by
          refine Finset.sum_eq_zero fun u _ ↦ ?_; dsimp only [F₂]; split_ifs with h
          · omega
          · rfl
        have hrow0 : ∑ k' : Fin (rankHeight P + 1), g (idxP x') k' = 0 := by
          rw [hg.sum_right (idxP x')]
          have hy0 : posetRank y' = 0 := by omega
          have hneg : (m : ℤ) - (idxP x').1 < 0 := by dsimp [idxP]; omega
          simp [zLayer_of_neg hneg]
        have hg0 : g (idxP x') (idxP x') = 0 := le_antisymm
          (le_trans (Finset.single_le_sum (fun k' _ ↦ hg.nonneg (idxP x') k') (Finset.mem_univ _))
            hrow0.le) (hg.nonneg _ _)
        rw [hzero, hg0, zero_div]
    have hgcol := g_col_split g (fun _ _ h ↦ hg.eq_zero_of_not_rel h) (posetRank x')
      (posetRank_le_rankHeight x')
    rw [hg.sum_left (idxP x')] at hgcol; dsimp only [idxP] at hgcol
    have hm1_pos_q : (0 : ℚ) < layerSize (P × Q) (m + 1) := by exact_mod_cast hm1_pos
    rw [Finset.sum_add_distrib, hcol1, hcol2, ← add_div, hgcol, zLayer_natCast,
      show (((m + 1 : ℕ) : ℤ) - posetRank x') = (posetRank y' : ℤ) by omega, zLayer_natCast]
    field_simp [hp'_pos.ne', hq'_pos.ne', hm1_pos_q.ne']

/-- **Harper's theorem**: if `P` and `Q` are log-concave LYM posets, then `P × Q` is both LYM and
log-concave. -/
theorem harper_prod (hPL : IsLYMPoset P) (hPC : IsLogConcavePoset P)
    (hQL : IsLYMPoset Q) (hQC : IsLogConcavePoset Q) :
    IsLYMPoset (P × Q) ∧ IsLogConcavePoset (P × Q) :=
  ⟨harper_prod_isLYMPoset hPL hPC hQL hQC, hPC.prod hQC⟩

/-- Corollary of Harper's theorem: the product `P × Q` of two log-concave LYM posets is a
Sperner poset. -/
theorem harper_prod_isSpernerPoset (hPL : IsLYMPoset P) (hPC : IsLogConcavePoset P)
    (hQL : IsLYMPoset Q) (hQC : IsLogConcavePoset Q) : IsSpernerPoset (P × Q) :=
  (harper_prod_isLYMPoset hPL hPC hQL hQC).isSpernerPoset

end HarperTheorem

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive benchmark: the product of two Boolean lattices `Finset (Fin 2) × Finset (Fin 3)` is
a LYM, log-concave, and Sperner poset. -/
theorem exists_finset_prod_harper_witness :
    IsLYMPoset (Finset (Fin 2) × Finset (Fin 3)) ∧
      IsLogConcavePoset (Finset (Fin 2) × Finset (Fin 3)) ∧
      IsSpernerPoset (Finset (Fin 2) × Finset (Fin 3)) :=
  ⟨harper_prod_isLYMPoset ymbl_finset_isLYMPoset isLogConcavePoset_finset
      ymbl_finset_isLYMPoset isLogConcavePoset_finset,
    isLogConcavePoset_finset.prod isLogConcavePoset_finset,
    harper_prod_isSpernerPoset ymbl_finset_isLYMPoset isLogConcavePoset_finset
      ymbl_finset_isLYMPoset isLogConcavePoset_finset⟩

@[ext] private structure BroomFive where val : Fin 5 deriving DecidableEq

private instance : Fintype BroomFive :=
  Fintype.ofEquiv (Fin 5) ⟨BroomFive.mk, BroomFive.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

private def broomFiveLe (a b : BroomFive) : Prop :=
  a.val = b.val ∨ a.val = 0 ∨ (a.val = 1 ∧ 2 ≤ b.val)

private instance : PartialOrder BroomFive where
  le := broomFiveLe
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ hab hbc; revert hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [broomFiveLe] <;> decide
  le_antisymm := by
    rintro ⟨a⟩ ⟨b⟩ hab hba; revert hab hba
    fin_cases a <;> fin_cases b <;>
      simp only [broomFiveLe, BroomFive.ext_iff] <;> decide

private instance : DecidableRel ((· ≤ ·) : BroomFive → BroomFive → Prop) := fun a b ↦
  inferInstanceAs (Decidable (a.val = b.val ∨ a.val = 0 ∨ (a.val = 1 ∧ 2 ≤ b.val)))

private instance : DecidableRel ((· < ·) : BroomFive → BroomFive → Prop) :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

private lemma broomFive_posetRank (x : BroomFive) :
    posetRank x = if x.val = 0 then 0 else if x.val = 1 then 1 else 2 := by
  refine posetRank_eq_of_graded (fun y : BroomFive ↦
    if y.val = 0 then 0 else if y.val = 1 then 1 else 2) ?_ ?_ x
  · rintro ⟨a⟩ ha; fin_cases a
    · rfl
    all_goals exact absurd (ha (Or.inr (Or.inl rfl) : (⟨0⟩ : BroomFive) ≤ _)) (by decide)
  · rintro ⟨a⟩ ⟨b⟩ ⟨hab, hcov⟩; fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | rfl |
        exact False.elim (hcov (show (⟨0⟩ : BroomFive) < ⟨1⟩ by decide) (by decide))

private lemma broomFive_layerSize (k : ℕ) (hk : k ≤ 2) :
    layerSize BroomFive k = if k = 2 then 3 else 1 := by
  rcases k with _ | _ | _ | k
  · rw [layerSize_def, show rankLayer BroomFive 0 = {⟨0⟩} by
      ext ⟨x⟩; rw [mem_rankLayer_iff, broomFive_posetRank]; fin_cases x <;> decide]; decide
  · rw [layerSize_def, show rankLayer BroomFive 1 = {⟨1⟩} by
      ext ⟨x⟩; rw [mem_rankLayer_iff, broomFive_posetRank]; fin_cases x <;> decide]; decide
  · rw [layerSize_def, show rankLayer BroomFive 2 = {⟨2⟩, ⟨3⟩, ⟨4⟩} by
      ext ⟨x⟩; rw [mem_rankLayer_iff, broomFive_posetRank]; fin_cases x <;> decide]; decide
  · omega

private lemma broomFive_isLYMPoset : IsLYMPoset BroomFive := by
  intro A hA; by_cases h0 : (⟨0⟩ : BroomFive) ∈ A
  · have hAeq : A = {⟨0⟩} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun b hb ↦ by
      by_contra hne; exact hA h0 hb (Ne.symm hne) (Or.inr (Or.inl rfl))⟩
    rw [hAeq, Finset.sum_singleton, broomFive_posetRank]; simp [broomFive_layerSize 0 (by omega)]
  · by_cases h1 : (⟨1⟩ : BroomFive) ∈ A
    · have hAeq : A = {⟨1⟩} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, fun ⟨b⟩ hb ↦ by
        fin_cases b <;> [exact False.elim (hA hb h1 (by decide) (by decide)); rfl;
          exact False.elim (hA h1 hb (by decide) (by decide));
          exact False.elim (hA h1 hb (by decide) (by decide));
          exact False.elim (hA h1 hb (by decide) (by decide))]⟩
      rw [hAeq, Finset.sum_singleton, broomFive_posetRank]; simp [broomFive_layerSize 1 (by omega)]
    · have hsub : A ⊆ {⟨2⟩, ⟨3⟩, ⟨4⟩} := fun ⟨b⟩ hb ↦ by
        fin_cases b <;> [exact (h0 hb).elim; exact (h1 hb).elim; simp; simp; simp]
      calc ∑ x ∈ A, (1 : ℚ) / layerSize BroomFive (posetRank x)
        _ ≤ ∑ x ∈ ({⟨2⟩, ⟨3⟩, ⟨4⟩} : Finset BroomFive),
              (1 : ℚ) / layerSize BroomFive (posetRank x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = 1 := by
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          simp only [broomFive_posetRank]; norm_num [broomFive_layerSize 2 le_rfl]

private lemma fin2_posetRank (x : Fin 2) : posetRank x = x.1 := by
  refine posetRank_eq_of_graded Fin.val ?_ ?_ x
  · intro a hmin; fin_cases a <;>
      [rfl; exact absurd (hmin (show (0 : Fin 2) ≤ 1 by decide)) (by decide)]
  · rintro a b ⟨hab, _⟩; fin_cases a <;> fin_cases b <;>
      [exact absurd hab (by decide); rfl;
       exact absurd hab (by decide); exact absurd hab (by decide)]

private lemma fin2_layerSize (k : ℕ) : layerSize (Fin 2) k = if k ≤ 1 then 1 else 0 := by
  rcases k with _ | _ | k
  · rw [layerSize_def, show rankLayer (Fin 2) 0 = {0} by
      ext x; rw [mem_rankLayer_iff, fin2_posetRank]; fin_cases x <;> decide]; decide
  · rw [layerSize_def, show rankLayer (Fin 2) 1 = {1} by
      ext x; rw [mem_rankLayer_iff, fin2_posetRank]; fin_cases x <;> decide]; decide
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), layerSize_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro x hx; rw [mem_rankLayer_iff, fin2_posetRank] at hx; omega

private lemma fin2_isLYMPoset : IsLYMPoset (Fin 2) := by
  intro A hA; by_cases h0 : (0 : Fin 2) ∈ A
  · have hAeq : A = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun b hb ↦ by
      fin_cases b <;> [rfl; exact False.elim (hA h0 hb (by decide) (by decide))]⟩
    rw [hAeq, Finset.sum_singleton, fin2_posetRank]; simp [fin2_layerSize 0]
  · have hsub : A ⊆ {1} := fun b hb ↦ by fin_cases b <;> [exact (h0 hb).elim; simp]
    calc ∑ x ∈ A, (1 : ℚ) / layerSize (Fin 2) (posetRank x)
      _ ≤ ∑ x ∈ ({1} : Finset (Fin 2)), (1 : ℚ) / layerSize (Fin 2) (posetRank x) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 1 := by simp [fin2_posetRank, fin2_layerSize 1]

private lemma fin2_isLogConcavePoset : IsLogConcavePoset (Fin 2) := by
  rw [isLogConcavePoset_iff_succ]
  intro k; rcases k with _ | k <;> simp [fin2_layerSize]

/-- Sharpness witness for Harper's theorem: log-concavity cannot be omitted, as the product of
the 5-element broom `(1, 1, 3)` (which is LYM but not log-concave) with the 2-element chain
(which is LYM and log-concave) fails to be a LYM poset. -/
theorem exists_lym_not_logConcave_prod_not_lym :
    ∃ (P Q : Type) (_ : PartialOrder P) (_ : Fintype P) (_ : PartialOrder Q) (_ : Fintype Q),
      IsLYMPoset P ∧ ¬ IsLogConcavePoset P ∧ IsLYMPoset Q ∧ IsLogConcavePoset Q ∧
      ¬ IsLYMPoset (P × Q) := by
  refine ⟨BroomFive, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    broomFive_isLYMPoset, ?_, fin2_isLYMPoset, fin2_isLogConcavePoset, ?_⟩
  · rw [isLogConcavePoset_iff_succ]; intro h; have h0 := h 0
    rw [broomFive_layerSize 0 (by omega), broomFive_layerSize 1 (by omega),
      broomFive_layerSize 2 le_rfl] at h0; norm_num at h0
  · intro hLYM
    let A : Finset (BroomFive × Fin 2) := {(⟨0⟩, 1), (⟨2⟩, 0), (⟨3⟩, 0), (⟨4⟩, 0)}
    have hanti : IsAntichain (· ≤ ·) (A : Set (BroomFive × Fin 2)) := by
      intro p hp q hq hne hle
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
        [exact (hne rfl).elim; exact absurd hle.2 (by decide); exact absurd hle.2 (by decide);
         exact absurd hle.2 (by decide); exact absurd hle.1 (by decide); exact (hne rfl).elim;
         exact absurd hle.1 (by decide); exact absurd hle.1 (by decide);
         exact absurd hle.1 (by decide); exact absurd hle.1 (by decide); exact (hne rfl).elim;
         exact absurd hle.1 (by decide); exact absurd hle.1 (by decide);
         exact absurd hle.1 (by decide); exact absurd hle.1 (by decide); exact (hne rfl).elim]
    have hPQ1 : layerSize (BroomFive × Fin 2) 1 = 2 := by
      rw [layerSize_prod, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, broomFive_layerSize 0 (by omega), broomFive_layerSize 1 (by omega),
        fin2_layerSize 0, fin2_layerSize 1]; decide
    have hPQ2 : layerSize (BroomFive × Fin 2) 2 = 4 := by
      rw [layerSize_prod, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, broomFive_layerSize 0 (by omega),
        broomFive_layerSize 1 (by omega), broomFive_layerSize 2 le_rfl,
        fin2_layerSize 0, fin2_layerSize 1, fin2_layerSize 2]; decide
    have hineq := hLYM A hanti
    have hsum : ∑ p ∈ A, (1 : ℚ) / layerSize (BroomFive × Fin 2) (posetRank p) =
        (1 : ℚ) / 2 + 3 / 4 := by
      simp only [A]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [posetRank_prod, broomFive_posetRank, fin2_posetRank]
      norm_num [hPQ1, hPQ2]
    rw [hsum] at hineq; norm_num at hineq

end Witnesses

end Papers.arxiv_2411_01496
