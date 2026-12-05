module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Szczepanik, Emil Zak, "Utilizing
   redundancies in Qubit Hilbert Space to reduce entangling gate counts in the Unitary
   Vibrational Coupled-Cluster Method", arXiv:2412.03955, https://arxiv.org/abs/2412.03955.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03955.Defs
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pauli-String Exponential Decomposition of the `m`-Excitation Unitary

This module formalizes the exponential decomposition baseline of Section 2 (`main.tex:344, 429`)
and Table 1 (`tab:exp`) of Szczepanik and Zak (`arXiv:2412.03955`):

- Single-qubit Pauli ladder identities `|0⟩⟨1| = (1 / 2) (X + i Y)` and
  `|1⟩⟨0| = (1 / 2) (X - i Y)` (`ket0Bra1_eq_pauli`, `ket1Bra0_eq_pauli`).
- Exact expansion of `excitationGen m = |e_m⟩⟨g_m| - |g_m⟩⟨e_m|` into `2 ^ (2 * m - 1)`
  pairwise-commuting skew-Hermitian `X/Y` Pauli strings (`excitationGen_eq_sum_oddYStrings`,
  `card_oddYStrings`, `pairwise_commute_excitationPauliTerm`).
- Exact zero-Trotter-error product factorization of `excitationUnitary m θ` into
  `2 ^ (2 * m - 1)` Pauli exponentials (`excitationUnitary_eq_noncommProd_pauliExp`).
- Explicit single-qubit-plus-CNOT circuit `expMethodCircuit m hm θ` implementing
  `excitationUnitary m θ` on the entire `4^m`-dimensional Hilbert space with exactly
  `4 ^ m * (2 * m - 1)` CNOT gates (`cnotCount_expMethodCircuit`, `expMethodCircuit_matrix`).
-/

public section

namespace Papers.arxiv_2412_03955

open Cslib.Quantum Matrix
open scoped Function

/-! ### Single-qubit ladder operators and `X/Y` Pauli strings -/

/-- Single-qubit lowering matrix `|0⟩⟨1|`. -/
def ket0Bra1 : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ if b = false ∧ c = true then 1 else 0

/-- Single-qubit raising matrix `|1⟩⟨0|`. -/
def ket1Bra0 : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ if b = true ∧ c = false then 1 else 0

/-- **Pauli lowering identity (`main.tex:344`)**: `|0⟩⟨1| = (1 / 2) (X + i Y)`. -/
theorem ket0Bra1_eq_pauli :
    ket0Bra1 = ((1 / 2 : ℂ) • (pauliX + Complex.I • pauliY)) := by
  ext b c
  cases b <;> cases c <;> simp [ket0Bra1, pauliX_apply, pauliY_apply]
  ring

/-- **Pauli raising identity (`main.tex:344`)**: `|1⟩⟨0| = (1 / 2) (X - i Y)`. -/
theorem ket1Bra0_eq_pauli :
    ket1Bra0 = ((1 / 2 : ℂ) • (pauliX - Complex.I • pauliY)) := by
  ext b c
  cases b <;> cases c <;> simp [ket1Bra0, pauliX_apply, pauliY_apply]
  ring

/-- `n`-qubit tensor product of Pauli-`X` (`s k = false`) and Pauli-`Y` (`s k = true`) operators. -/
noncomputable def xyPauliString {n : ℕ} (s : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦ ∏ k : Fin n, (if s k then pauliY else pauliX) (y k) (x k)

theorem xyPauliString_apply {n : ℕ} (s : Fin n → Bool) (y x : Fin n → Bool) :
    xyPauliString s y x = ∏ k : Fin n, (if s k then pauliY else pauliX) (y k) (x k) := by
  rfl

private theorem xyPauli_factor_eq_zero_of_eq (s b c : Bool) (h : b = c) :
    (if s then pauliY else pauliX) b c = 0 := by
  subst h; cases s <;> cases b <;> simp [pauliX_apply, pauliY_apply]

theorem xyPauliString_apply_eq_ite {n : ℕ} (s y x : Fin n → Bool) :
    xyPauliString s y x =
      if y = fun k ↦ !x k then
        ∏ k : Fin n, (if s k then (if x k then -Complex.I else Complex.I) else 1)
      else 0 := by
  rw [xyPauliString_apply]
  by_cases hy : y = fun k ↦ !x k
  · subst hy
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    cases hs : s k <;> cases hx : x k <;> simp [pauliX_apply, pauliY_apply, hx]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    have hex : ∃ k : Fin n, y k = x k := by
      by_contra hall
      push Not at hall
      apply hy
      funext k
      cases h1 : y k <;> cases h2 : x k
      · exact False.elim (hall k (by rw [h1, h2]))
      · simp
      · simp
      · exact False.elim (hall k (by rw [h1, h2]))
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k)
      (xyPauli_factor_eq_zero_of_eq (s k) (y k) (x k) hk)

theorem xyPauliString_mul_self {n : ℕ} (s : Fin n → Bool) :
    xyPauliString s * xyPauliString s = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [xyPauliString_apply_eq_ite]
  rw [Finset.sum_eq_single (fun k ↦ !x k)]
  · have hnotnot : (fun k ↦ !(!x k)) = x := funext fun k ↦ Bool.not_not (x k)
    rw [hnotnot, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      by_cases hyk : y k = true <;> cases s k <;> simp [hyk]
    · simp [hyx]
  · intro z _ hz
    have hneq : z ≠ fun k ↦ !x k := hz
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Subset of bitstrings `s : Fin (2 * m) → Bool` with an odd number of Pauli-`Y` factors. -/
def oddYStrings (m : ℕ) : Finset (Fin (2 * m) → Bool) :=
  Finset.univ.filter fun s ↦ Odd (Finset.univ.filter fun k ↦ s k = true).card

/-- Exact count of odd-`Y` Pauli strings (`main.tex:344`):
`(oddYStrings m).card = 2 ^ (2 * m - 1)`. -/
theorem card_oddYStrings {m : ℕ} (hm : 1 ≤ m) :
    (oddYStrings m).card = 2 ^ (2 * m - 1) := by
  let z : Fin (2 * m) := ⟨0, by omega⟩
  let evenY : Finset (Fin (2 * m) → Bool) :=
    Finset.univ.filter fun s ↦ ¬ Odd (Finset.univ.filter fun k ↦ s k = true).card
  let flip0 : (Fin (2 * m) → Bool) → (Fin (2 * m) → Bool) :=
    fun s ↦ Function.update s z (!s z)
  have hcard_flip : ∀ s : Fin (2 * m) → Bool,
      Odd (Finset.univ.filter fun k ↦ flip0 s k = true).card ↔
        ¬ Odd (Finset.univ.filter fun k ↦ s k = true).card := by
    intro s
    let S := Finset.univ.filter fun k : Fin (2 * m) ↦ s k = true
    let T := Finset.univ.filter fun k : Fin (2 * m) ↦ flip0 s k = true
    cases hs0 : s z
    · have hT : T = insert z S := by
        ext k
        simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip0]
        by_cases hk : k = z
        · subst hk; simp [hs0]
        · rw [Function.update_of_ne hk]; simp [hk]
      have hzS : z ∉ S := by simp [S, hs0]
      change Odd T.card ↔ ¬ Odd S.card
      rw [hT, Finset.card_insert_of_notMem hzS, Nat.odd_add_one]
    · have hS : S = insert z T := by
        ext k
        simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip0]
        by_cases hk : k = z
        · subst hk; simp [hs0]
        · rw [Function.update_of_ne hk]; simp [hk]
      have hzT : z ∉ T := by simp [T, flip0, hs0]
      change Odd T.card ↔ ¬ Odd S.card
      rw [hS, Finset.card_insert_of_notMem hzT, Nat.odd_add_one, not_not]
  have heq_card : (oddYStrings m).card = evenY.card := by
    refine Finset.card_bij (fun s _ ↦ flip0 s) ?_ ?_ ?_
    · intro s hs
      simp only [oddYStrings, evenY, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact fun h ↦ ((hcard_flip s).mp h) hs
    · intro s₁ _ s₂ _ h
      funext k
      by_cases hk : k = z
      · subst hk
        have h0 := congrFun h z
        simp only [flip0, Function.update_self] at h0
        cases h1 : s₁ z <;> cases h2 : s₂ z <;> simp_all
      · have hk' := congrFun h k
        simpa [flip0, Function.update_of_ne hk] using hk'
    · intro s hs
      refine ⟨flip0 s, ?_, ?_⟩
      · simp only [oddYStrings, evenY, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact (hcard_flip s).mpr hs
      · funext k
        by_cases hk : k = z
        · subst hk; simp [flip0]
        · simp [flip0, Function.update_of_ne hk]
  have hsum : (oddYStrings m).card + evenY.card = 2 ^ (2 * m) := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * m) → Bool)))
      (p := fun s ↦ Odd (Finset.univ.filter fun k ↦ s k = true).card)
    simpa [oddYStrings, evenY, Fintype.card_pi] using hpart
  have hpow : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- Real coefficient `(±1) / 2 ^ (2 * m - 1)` multiplying `i • xyPauliString s` in the expansion
of `excitationGen m = |e_m⟩⟨g_m| - |g_m⟩⟨e_m|`. -/
noncomputable def excitationPauliCoeff (m : ℕ) (s : Fin (2 * m) → Bool) : ℝ :=
  let cnt := (Finset.univ.filter fun k ↦ s k = true).card
  let oddPos := (Finset.univ.filter fun k ↦ s k = true ∧ k.1 % 2 = 1).card
  ((-1 : ℝ) ^ ((cnt - 1) / 2 + oddPos)) / (2 : ℝ) ^ (2 * m - 1)

/-- Individual skew-Hermitian Pauli-string generator `(i * excitationPauliCoeff m s) • P_s`. -/
noncomputable def excitationPauliTerm (m : ℕ) (s : Fin (2 * m) → Bool) :
    Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
  ((Complex.I * (excitationPauliCoeff m s : ℂ)) • xyPauliString s)

private theorem oddYStrings_commute_xy {m : ℕ} {s₁ s₂ : Fin (2 * m) → Bool}
    (h₁ : s₁ ∈ oddYStrings m) (h₂ : s₂ ∈ oddYStrings m) :
    Commute (xyPauliString s₁) (xyPauliString s₂) := by
  rw [Commute, SemiconjBy]
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [xyPauliString_apply_eq_ite]
  rw [Finset.sum_eq_single (fun k ↦ !x k), Finset.sum_eq_single (fun k ↦ !x k)]
  · have hnn : (fun k ↦ !(!x k)) = x := funext fun k ↦ Bool.not_not (x k)
    rw [hnn, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, ← Finset.prod_mul_distrib]
      have hfac (k : Fin (2 * m)) :
          (if s₁ k then if !y k then -Complex.I else Complex.I else (1 : ℂ)) *
              (if s₂ k then if y k then -Complex.I else Complex.I else 1) =
            (if s₁ k ≠ s₂ k then (-1 : ℂ) else 1) *
              ((if s₂ k then if !y k then -Complex.I else Complex.I else 1) *
                (if s₁ k then if y k then -Complex.I else Complex.I else 1)) := by
        cases s₁ k <;> cases s₂ k <;> cases y k <;> simp
      simp_rw [hfac, Finset.prod_mul_distrib]
      have hparity : (∏ k : Fin (2 * m), if s₁ k ≠ s₂ k then (-1 : ℂ) else 1) = 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        simp only [oddYStrings, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        let A := Finset.univ.filter fun k : Fin (2 * m) ↦ s₁ k = true
        let B := Finset.univ.filter fun k : Fin (2 * m) ↦ s₂ k = true
        let D := Finset.univ.filter fun k : Fin (2 * m) ↦ s₁ k ≠ s₂ k
        have hD : D = (A \ B) ∪ (B \ A) := by
          ext k
          simp only [D, A, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
            Finset.mem_univ, true_and]
          cases s₁ k <;> cases s₂ k <;> simp
        have hdisj : Disjoint (A \ B) (B \ A) :=
          Finset.disjoint_left.mpr fun k hk1 hk2 ↦
            (Finset.mem_sdiff.mp hk1).2 (Finset.mem_sdiff.mp hk2).1
        have hcardD : D.card + 2 * (A ∩ B).card = A.card + B.card := by
          rw [hD, Finset.card_union_of_disjoint hdisj]
          have hA := Finset.card_sdiff_add_card_inter A B
          have hB := Finset.card_sdiff_add_card_inter B A
          rw [Finset.inter_comm] at hB
          omega
        obtain ⟨a, ha⟩ := h₁
        obtain ⟨b, hb⟩ := h₂
        have heven : Even D.card := by
          refine ⟨a + b + 1 - (A ∩ B).card, ?_⟩
          have hAB : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
          have hAeq : A.card = 2 * a + 1 := ha
          have hBeq : B.card = 2 * b + 1 := hb
          omega
        exact heven.neg_one_pow
      rw [hparity, one_mul]
    · simp [hyx]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Pairwise commutativity of Pauli terms** (`main.tex:344`): all `2 ^ (2 * m - 1)` Pauli terms
in `excitationGen m` pairwise commute, so the exponential decomposition has zero Trotter error. -/
theorem pairwise_commute_excitationPauliTerm (m : ℕ) :
    ((oddYStrings m : Set (Fin (2 * m) → Bool))).Pairwise
      (Commute on excitationPauliTerm m) := by
  intro s₁ h₁ s₂ h₂ _
  simp only [Function.onFun, excitationPauliTerm]
  exact ((oddYStrings_commute_xy h₁ h₂).smul_left _).smul_right _

private theorem ket_prod_expansion (m : ℕ) (y x : Fin (2 * m) → Bool) :
    (if y = excitedBitstring m ∧ x = groundBitstring m then (1 : ℂ) else 0) =
      (1 / (2 : ℂ) ^ (2 * m)) *
        ∑ s : Fin (2 * m) → Bool,
          (∏ k : Fin (2 * m),
            if s k then (if k.1 % 2 = 0 then Complex.I else -Complex.I) else 1) *
          xyPauliString s y x := by
  have hprod :
      (if y = excitedBitstring m ∧ x = groundBitstring m then (1 : ℂ) else 0) =
        ∏ k : Fin (2 * m),
          (1 / 2 : ℂ) *
            (pauliX (y k) (x k) +
              (if k.1 % 2 = 0 then Complex.I else -Complex.I) * pauliY (y k) (x k)) := by
    have hfac (k : Fin (2 * m)) :
        (1 / 2 : ℂ) *
            (pauliX (y k) (x k) +
              (if k.1 % 2 = 0 then Complex.I else -Complex.I) * pauliY (y k) (x k)) =
          if y k = excitedBitstring m k ∧ x k = groundBitstring m k then 1 else 0 := by
      by_cases hpar : k.1 % 2 = 0
      · have h0 := congrFun (congrFun ket0Bra1_eq_pauli (y k)) (x k)
        simp only [ket0Bra1, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
          at h0
        simp only [hpar, ↓reduceIte, excitedBitstring_apply, groundBitstring_apply]
        exact h0.symm
      · have hmod : k.1 % 2 = 1 := by omega
        have h1 := congrFun (congrFun ket1Bra0_eq_pauli (y k)) (x k)
        simp only [ket1Bra0, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
          at h1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpar, excitedBitstring_apply,
          groundBitstring_apply, decide_eq_true hmod, decide_eq_false hpar]
        calc
          (1 / 2 : ℂ) * (pauliX (y k) (x k) + -Complex.I * pauliY (y k) (x k))
              = (1 / 2 : ℂ) * (pauliX (y k) (x k) - Complex.I * pauliY (y k) (x k)) := by ring
          _ = if y k = true ∧ x k = false then 1 else 0 := h1.symm
    simp_rw [hfac]
    by_cases hcond : y = excitedBitstring m ∧ x = groundBitstring m
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn]
      symm
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [hcond.1, hcond.2]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      symm
      have hex : ∃ k : Fin (2 * m), ¬ (y k = excitedBitstring m k ∧ x k = groundBitstring m k) := by
        by_contra hall
        push Not at hall
        exact hcond ⟨funext fun k ↦ (hall k).1, funext fun k ↦ (hall k).2⟩
      obtain ⟨k, hk⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right_iff.mpr fun h ↦ absurd h hk)
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_div, inv_pow, ← one_div]
  congr 1
  have hsum_fac (k : Fin (2 * m)) :
      pauliX (y k) (x k) +
          (if k.1 % 2 = 0 then Complex.I else -Complex.I) * pauliY (y k) (x k) =
        ∑ b : Bool,
          (if b then (if k.1 % 2 = 0 then Complex.I else -Complex.I) else 1) *
            (if b then pauliY else pauliX) (y k) (x k) := by
    rw [Fintype.sum_bool]
    simp [add_comm]
  simp_rw [hsum_fac]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_mul_distrib, xyPauliString_apply]

/-- **Exact Pauli-string expansion of the `m`-excitation generator (`main.tex:344`)**:
`excitationGen m = ∑ s ∈ oddYStrings m, excitationPauliTerm m s`. -/
theorem excitationGen_eq_sum_oddYStrings {m : ℕ} (hm : 1 ≤ m) :
    excitationGen m = ∑ s ∈ oddYStrings m, excitationPauliTerm m s := by
  ext y x
  rw [Matrix.sum_apply, excitationGen_apply, ket_prod_expansion m y x]
  have hswap :
      (if y = groundBitstring m ∧ x = excitedBitstring m then (1 : ℂ) else 0) =
        star (if x = excitedBitstring m ∧ y = groundBitstring m then (1 : ℂ) else 0) := by
    by_cases h1 : y = groundBitstring m ∧ x = excitedBitstring m
    · simp [h1.1, h1.2]
    · have h2 : ¬ (x = excitedBitstring m ∧ y = groundBitstring m) := fun h ↦ h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  rw [hswap, ket_prod_expansion m x y, star_mul', star_sum]
  have hstar_half : star (1 / (2 : ℂ) ^ (2 * m)) = 1 / (2 : ℂ) ^ (2 * m) := by simp
  rw [hstar_half, ← mul_sub, ← Finset.sum_sub_distrib]
  have hterm (s : Fin (2 * m) → Bool) :
      let c := ∏ k : Fin (2 * m),
        if s k then (if k.1 % 2 = 0 then Complex.I else -Complex.I) else (1 : ℂ)
      c * xyPauliString s y x - star (c * xyPauliString s x y) =
        if s ∈ oddYStrings m then (2 : ℂ) * (c * xyPauliString s y x) else 0 := by
    intro c
    have hHerm : star (xyPauliString s x y) = xyPauliString s y x := by
      simp only [xyPauliString_apply, star_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      cases s k
      · exact congrFun (congrFun pauliX_isHermitian (y k)) (x k)
      · exact congrFun (congrFun pauliY_isHermitian (y k)) (x k)
    rw [star_mul', hHerm, ← sub_mul]
    let cnt := (Finset.univ.filter fun k : Fin (2 * m) ↦ s k = true).card
    have hc_star : star c = (-1 : ℂ) ^ cnt * c := by
      simp only [c, star_prod]
      have hfac (k : Fin (2 * m)) :
          star (if s k then (if k.1 % 2 = 0 then Complex.I else -Complex.I) else (1 : ℂ)) =
            (if s k then (-1 : ℂ) else 1) *
              (if s k then (if k.1 % 2 = 0 then Complex.I else -Complex.I) else 1) := by
        cases s k <;> by_cases hpar : k.1 % 2 = 0 <;> simp [hpar]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
      rfl
    rw [hc_star]
    by_cases hs : s ∈ oddYStrings m
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs hn]
      simp only [oddYStrings, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [Odd.neg_one_pow hs]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
      simp only [oddYStrings, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.not_odd_iff_even] at hs
      rw [Even.neg_one_pow hs]
      ring
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [excitationPauliTerm, Matrix.smul_apply, smul_eq_mul, excitationPauliCoeff]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  simp only [oddYStrings, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  let cnt := (Finset.univ.filter fun k : Fin (2 * m) ↦ s k = true).card
  let oddPos := (Finset.univ.filter fun k : Fin (2 * m) ↦ s k = true ∧ k.1 % 2 = 1).card
  have hc_eval :
      (∏ k : Fin (2 * m),
        if s k then (if k.1 % 2 = 0 then Complex.I else -Complex.I) else (1 : ℂ)) =
      Complex.I * ((-1 : ℂ) ^ ((cnt - 1) / 2 + oddPos)) := by
    have hsplit (k : Fin (2 * m)) :
        (if s k then (if k.1 % 2 = 0 then Complex.I else -Complex.I) else (1 : ℂ)) =
          (if s k then Complex.I else 1) * (if s k = true ∧ k.1 % 2 = 1 then -1 else 1) := by
      cases hs_k : s k <;> by_cases hpar : k.1 % 2 = 0
      · simp
      · simp
      · simp [hpar]
      · have h1 : k.1 % 2 = 1 := by omega
        simp [h1]
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
    have hcnt : cnt = 2 * ((cnt - 1) / 2) + 1 := by
      obtain ⟨r, hr⟩ := hs
      have : cnt = 2 * r + 1 := hr
      omega
    have hIpow : Complex.I ^ cnt = Complex.I * (-1 : ℂ) ^ ((cnt - 1) / 2) := by
      conv_lhs => rw [hcnt]
      rw [pow_succ, pow_mul, Complex.I_sq, mul_comm]
    change Complex.I ^ cnt * (-1 : ℂ) ^ oddPos = _
    rw [hIpow, pow_add]
    ring
  rw [hc_eval]
  have hpow : (2 : ℂ) ^ (2 * m) = 2 * (2 : ℂ) ^ (2 * m - 1) := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow]
  push_cast
  have hne : (2 : ℂ) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hne]
  rfl

/-- **Exact zero-Trotter factorization of `excitationUnitary m θ` (`main.tex:344`)**:
`excitationUnitary m θ` equals the commuting product of `2 ^ (2 * m - 1)` Pauli-string
exponentials. -/
theorem excitationUnitary_eq_noncommProd_pauliExp {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    (excitationUnitary m θ : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ) =
      (oddYStrings m).noncommProd
        (fun s ↦ NormedSpace.exp ((θ : ℂ) • excitationPauliTerm m s))
        (fun _ h₁ _ h₂ hne ↦
          (((pairwise_commute_excitationPauliTerm m h₁ h₂ hne).smul_left _).smul_right _).exp) := by
  have hcomm : ((oddYStrings m : Set (Fin (2 * m) → Bool))).Pairwise
      (Commute on fun s ↦ (θ : ℂ) • excitationPauliTerm m s) := by
    intro s₁ h₁ s₂ h₂ hne
    exact ((pairwise_commute_excitationPauliTerm m h₁ h₂ hne).smul_left _).smul_right _
  rw [coe_excitationUnitary_eq_exp, excitationGen_eq_sum_oddYStrings hm, Finset.smul_sum]
  exact Matrix.exp_sum_of_commute (oddYStrings m)
    (fun s ↦ (θ : ℂ) • excitationPauliTerm m s) hcomm

/-! ### Explicit `4 ^ m * (2 * m - 1)`-CNOT exponential-decomposition circuit -/

/-- Single-qubit `Z`-rotation gate `RZ(φ) = diag(e^{-i φ/2}, e^{i φ/2})` as a `Gate 1`. -/
noncomputable def rzGate (φ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * (φ / 2 : ℝ))
        else Complex.exp (-Complex.I * (φ / 2 : ℝ))
      else 0, by
    rw [mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · have hstar (b : Bool) :
          star (if b then Complex.exp (Complex.I * (φ / 2 : ℝ))
            else Complex.exp (-Complex.I * (φ / 2 : ℝ))) =
          if b then Complex.exp (-Complex.I * (φ / 2 : ℝ))
          else Complex.exp (Complex.I * (φ / 2 : ℝ)) := by
        cases b <;> simp [RCLike.star_def, ← Complex.exp_conj, map_ofNat]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hstar]
      have hyx : (y = x) ↔ y 0 = x 0 :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
      rw [if_congr hyx rfl rfl]
      by_cases h0 : y 0 = x 0
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn, h0]
        cases x 0 <;> simp only [↓reduceIte, Bool.false_eq_true, ← Complex.exp_add] <;>
          [rw [show -Complex.I * ((φ / 2 : ℝ) : ℂ) + Complex.I * ((φ / 2 : ℝ) : ℂ) = 0 by ring,
            Complex.exp_zero];
           rw [show Complex.I * ((φ / 2 : ℝ) : ℂ) + -Complex.I * ((φ / 2 : ℝ) : ℂ) = 0 by ring,
            Complex.exp_zero]]
      · simp [h0]
    · intro z _ hz
      have hne : x 0 ≠ z 0 := fun h ↦ hz (funext fun i ↦ by rw [Fin.eq_zero i, h])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private theorem rzGate_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (rzGate φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * (φ / 2 : ℝ))
        else Complex.exp (-Complex.I * (φ / 2 : ℝ))
      else 0 := by
  rfl

private theorem place1_rzGate_eval_ket {n : ℕ} (φ : ℝ) (q : Fin n) (x : Fin n → Bool) :
    (place1 (rzGate φ) q).eval (ket x) =
      (if x q then Complex.exp (Complex.I * (φ / 2 : ℝ))
        else Complex.exp (-Complex.I * (φ / 2 : ℝ))) • ket x := by
  rw [place1_eval_ket]
  cases hx : x q
  · have hf : Function.update x q false = x := by
      funext j; by_cases hj : j = q <;> simp [hj, hx]
    simp [rzGate_apply, hf]
  · have ht : Function.update x q true = x := by
      funext j; by_cases hj : j = q <;> simp [hj, hx]
    simp [rzGate_apply, ht]

/-- Single-qubit basis-change circuit mapping `X ↦ Z` (`H`) and `Y ↦ Z` (`S†` then `H`) on
wires `0, …, r - 1` (`0` CNOT gates). -/
noncomputable def pauliBasisChange {n : ℕ} (s : Fin n → Bool) : (r : ℕ) → r ≤ n → Circuit n
  | 0, _ => []
  | r + 1, hr =>
      pauliBasisChange s r (by omega) ++
        if s ⟨r, by omega⟩ then [place1 phaseSdg ⟨r, by omega⟩, place1 Gate.hadamard ⟨r, by omega⟩]
        else [place1 Gate.hadamard ⟨r, by omega⟩]

/-- CNOT parity staircase `CX(q_r, q_{r-1}), …, CX(q_1, q_0)` using `r` CNOT gates. -/
noncomputable def cnotLadder {n : ℕ} : (r : ℕ) → r + 1 ≤ n → Circuit n
  | 0, _ => []
  | r + 1, hr =>
      placeCNOT ⟨r + 1, by omega⟩ ⟨r, by omega⟩ (by intro h; simp [Fin.ext_iff] at h) ::
        cnotLadder r (by omega)

/-- Explicit `2 * (2 * m - 1)`-CNOT circuit implementing `exp (i * r * xyPauliString s)`
(`main.tex:344`). -/
noncomputable def pauliExpCircuit {m : ℕ} (hm : 1 ≤ m) (s : Fin (2 * m) → Bool) (r : ℝ) :
    Circuit (2 * m) :=
  pauliBasisChange s (2 * m) le_rfl ++
    cnotLadder (n := 2 * m) (2 * m - 1) (by omega) ++
    [place1 (rzGate (-2 * r)) ⟨0, by omega⟩] ++
    circuitDagger (cnotLadder (n := 2 * m) (2 * m - 1) (by omega)) ++
    circuitDagger (pauliBasisChange s (2 * m) le_rfl)

private theorem cnotCount_pauliBasisChange {n : ℕ} (s : Fin n → Bool) (r : ℕ) (hr : r ≤ n) :
    cnotCount (pauliBasisChange s r hr) = 0 := by
  induction r with
  | zero => simp [pauliBasisChange]
  | succ r ih =>
      simp only [pauliBasisChange, cnotCount_append, ih (by omega), zero_add]
      split_ifs <;> simp

private theorem cnotCount_cnotLadder {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n) :
    cnotCount (cnotLadder (n := n) r hr) = r := by
  induction r with
  | zero => simp [cnotLadder]
  | succ r ih => simp [cnotLadder, ih (by omega)]

/-- Each `2m`-qubit Pauli exponential circuit uses exactly `2 * (2 * m - 1)` CNOT gates
(`main.tex:344`). -/
theorem cnotCount_pauliExpCircuit {m : ℕ} (hm : 1 ≤ m) (s : Fin (2 * m) → Bool) (r : ℝ) :
    cnotCount (pauliExpCircuit hm s r) = 2 * (2 * m - 1) := by
  simp only [pauliExpCircuit, cnotCount_append, cnotCount_pauliBasisChange, cnotCount_cnotLadder,
    cnotCount_cons_place1, cnotCount_nil, cnotCount_dagger]
  omega

private theorem isSingleQubitOrCNOT_pauliBasisChange {n : ℕ} (s : Fin n → Bool)
    (r : ℕ) (hr : r ≤ n) :
    IsSingleQubitOrCNOTCircuit (pauliBasisChange s r hr) := by
  induction r with
  | zero => exact isSingleQubitOrCNOT_nil
  | succ r ih =>
      refine isSingleQubitOrCNOT_append (ih (by omega)) ?_
      split_ifs
      · exact isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_place1 _ _)
          (isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_place1 _ _) isSingleQubitOrCNOT_nil)
      · exact isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_place1 _ _) isSingleQubitOrCNOT_nil

private theorem isSingleQubitOrCNOT_cnotLadder {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n) :
    IsSingleQubitOrCNOTCircuit (cnotLadder (n := n) r hr) := by
  induction r with
  | zero => exact isSingleQubitOrCNOT_nil
  | succ r ih =>
      exact isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_placeCNOT _ _ _) (ih (by omega))

theorem isSingleQubitOrCNOT_pauliExpCircuit {m : ℕ} (hm : 1 ≤ m) (s : Fin (2 * m) → Bool)
    (r : ℝ) :
    IsSingleQubitOrCNOTCircuit (pauliExpCircuit hm s r) :=
  isSingleQubitOrCNOT_append
    (isSingleQubitOrCNOT_append
      (isSingleQubitOrCNOT_append
        (isSingleQubitOrCNOT_append (isSingleQubitOrCNOT_pauliBasisChange s _ _)
          (isSingleQubitOrCNOT_cnotLadder _ _))
        (isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_place1 _ _) isSingleQubitOrCNOT_nil))
      (isSingleQubitOrCNOT_dagger (isSingleQubitOrCNOT_cnotLadder _ _)))
    (isSingleQubitOrCNOT_dagger (isSingleQubitOrCNOT_pauliBasisChange s _ _))

/-- Single-qubit basis-change unitary `B_s` on wire `k`: `H` if `s k = false`, `H · S†` if
`s k = true`. -/
private noncomputable def wireBasisGate (b : Bool) : Gate 1 :=
  if b then Gate.hadamard * phaseSdg else Gate.hadamard

private theorem pauliBasisChange_matrix_apply {n : ℕ} (s : Fin n → Bool) (r : ℕ) (hr : r ≤ n)
    (y x : Fin n → Bool) :
    ((Circuit.matrix (pauliBasisChange s r hr) : Matrix _ _ ℂ)) y x =
      (if ∀ j : Fin n, r ≤ j.1 → y j = x j then
        ∏ j : Fin r,
          (wireBasisGate (s ⟨j.1, by omega⟩) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ y ⟨j.1, by omega⟩) (fun _ ↦ x ⟨j.1, by omega⟩)
      else 0) := by
  induction r generalizing y x with
  | zero =>
      simp only [pauliBasisChange, Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply,
        Nat.zero_le, forall_true_left, Finset.univ_eq_empty, Finset.prod_empty]
      refine if_congr ⟨fun h j ↦ congrFun h j, fun h ↦ funext h⟩ rfl rfl
  | succ r ih =>
      have hstep_mat :
          Circuit.matrix (n := n)
              (if s ⟨r, by omega⟩ then
                [place1 phaseSdg ⟨r, by omega⟩, place1 Gate.hadamard ⟨r, by omega⟩]
              else [place1 Gate.hadamard ⟨r, by omega⟩]) =
            (place1 (wireBasisGate (s ⟨r, by omega⟩)) ⟨r, by omega⟩).matrix := by
        cases s ⟨r, by omega⟩ <;>
          simp [wireBasisGate, Circuit.matrix_cons, Circuit.matrix_nil, place1_matrix_mul]
      rw [pauliBasisChange, Circuit.matrix_append, hstep_mat, Submonoid.coe_mul, Matrix.mul_apply]
      let q : Fin n := ⟨r, by omega⟩
      simp_rw [place1_matrix_apply, ih (by omega)]
      by_cases hoff : ∀ j : Fin n, r + 1 ≤ j.1 → y j = x j
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hoff hn]
        let z₀ : Fin n → Bool := Function.update y q (x q)
        rw [Finset.sum_eq_single z₀]
        · have hyz : ∀ j : Fin n, j ≠ q → y j = z₀ j := fun j hj ↦
            (Function.update_of_ne hj (x q) y).symm
          have hzx : ∀ j : Fin n, r ≤ j.1 → z₀ j = x j := by
            intro j hj
            by_cases hjq : j = q
            · subst hjq; simp [z₀]
            · dsimp only [z₀]
              rw [Function.update_of_ne hjq]
              exact hoff j (by have : j.1 ≠ r := fun h ↦ hjq (Fin.ext h); omega)
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hyz hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd hzx hn, Fin.prod_univ_castSucc, mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hne : (⟨j.1, by have := j.isLt; omega⟩ : Fin n) ≠ q := by
              intro h; have hjlt := j.isLt; simp [q, Fin.ext_iff] at h; omega
            simp [z₀, Function.update_of_ne hne]
          · simp [z₀, q]
        · intro z _ hz
          by_cases hyz : ∀ j : Fin n, j ≠ q → y j = z j
          · have hneq : z q ≠ x q := by
              intro hzq
              apply hz
              funext j
              by_cases hj : j = q
              · subst hj; simpa [z₀] using hzq
              · dsimp only [z₀]
                rw [Function.update_of_ne hj]
                exact (hyz j hj).symm
            have hnot : ¬ ∀ j : Fin n, r ≤ j.1 → z j = x j := fun hall ↦ hneq (hall q le_rfl)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyz, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hoff]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hyz : ∀ j : Fin n, j ≠ q → y j = z j
        · have hnot : ¬ ∀ j : Fin n, r ≤ j.1 → z j = x j := by
            intro hzx
            apply hoff
            intro j hj
            have hjq : j ≠ q := by intro h; simp [q, Fin.ext_iff] at h; omega
            exact (hyz j hjq).trans (hzx j (by omega))
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyz, zero_mul]

private theorem wireBasisGate_conj_pauli (s : Bool) :
    (wireBasisGate s : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).conjTranspose *
        (Matrix.of fun y x : Fin 1 → Bool ↦ pauliZ (y 0) (x 0)) *
        (wireBasisGate s : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Matrix.of fun y x : Fin 1 → Bool ↦ (if s then pauliY else pauliX) (y 0) (x 0) := by
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext y x
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  have hsum1 (f : (Fin 1 → Bool) → ℂ) : (∑ z : Fin 1 → Bool, f z) =
      f (fun _ ↦ false) + f (fun _ ↦ true) := by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b ↦ f (fun _ ↦ b))
      (fun z ↦ congrArg f (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)), Fintype.sum_bool, add_comm]
  simp_rw [hsum1]
  have hy0 : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  have hx0 : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  conv_lhs => rw [hy0, hx0]
  cases s
  · cases y 0 <;> cases x 0 <;>
      simp only [wireBasisGate, Bool.false_eq_true, ↓reduceIte, Gate.hadamard_apply, pauliZ_apply,
        pauliX_apply, RCLike.star_def, map_mul, map_neg, map_one, Complex.conj_ofReal,
        Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true] <;>
      grind
  · cases y 0 <;> cases x 0 <;>
      simp only [wireBasisGate, ↓reduceIte, Submonoid.coe_mul, Matrix.mul_apply, hsum1,
        Gate.hadamard_apply, phaseSdg_apply, pauliZ_apply, pauliY_apply, RCLike.star_def,
        map_add, map_mul, map_neg, map_one, map_zero, Complex.conj_I, Complex.conj_ofReal,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq_false] <;>
      grind [Complex.I_sq]

private theorem cnotLadder_eval_ket_zero {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n) (x : Fin n → Bool) :
    ∃ y : Fin n → Bool,
      Circuit.eval (cnotLadder (n := n) r hr) (ket x) = ket y ∧
      y ⟨0, by omega⟩ = (List.ofFn (fun i : Fin (r + 1) ↦ x ⟨i.1, by omega⟩)).foldl xor false := by
  induction r generalizing x with
  | zero =>
      refine ⟨x, by simp [cnotLadder], by simp⟩
  | succ r ih =>
      rw [cnotLadder, Circuit.eval_cons, placeCNOT_eval_ket]
      obtain ⟨y, hy_eq, hy0⟩ := ih (by omega)
        (Function.update x ⟨r, by omega⟩ (x ⟨r, by omega⟩ ^^ x ⟨r + 1, by omega⟩))
      refine ⟨y, hy_eq, ?_⟩
      rw [hy0]
      have hfold (l : List Bool) (a b : Bool) :
          (l ++ [a, b]).foldl xor false = (l ++ [a ^^ b]).foldl xor false := by
        simp [List.foldl_append]
      have hl1 :
          List.ofFn (fun i : Fin (r + 2) ↦ x ⟨i.1, by omega⟩) =
            List.ofFn (fun i : Fin r ↦ x ⟨i.1, by omega⟩) ++
              [x ⟨r, by omega⟩, x ⟨r + 1, by omega⟩] := by
        rw [List.ofFn_succ', List.concat_eq_append, List.ofFn_succ', List.concat_eq_append]
        simp [List.append_assoc]
      have hl2 :
          List.ofFn (fun i : Fin (r + 1) ↦
              Function.update x ⟨r, by omega⟩ (x ⟨r, by omega⟩ ^^ x ⟨r + 1, by omega⟩)
                ⟨i.1, by omega⟩) =
            List.ofFn (fun i : Fin r ↦ x ⟨i.1, by omega⟩) ++
              [x ⟨r, by omega⟩ ^^ x ⟨r + 1, by omega⟩] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        congr 1
        · refine congrArg List.ofFn (funext fun i ↦ ?_)
          have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨r, by omega⟩ := by
            intro h; have hilt := i.isLt; simp [Fin.ext_iff] at h; omega
          simp [Function.update_of_ne hne]
        · simp
      rw [hl1, hl2, hfold]

private theorem xor_foldl_eq_prod_sign {n : ℕ} (x : Fin n → Bool) :
    (if (List.ofFn x).foldl xor false then (-1 : ℂ) else 1) =
      ∏ k : Fin n, if x k then (-1 : ℂ) else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, Fin.prod_univ_castSucc]
      have hsub := ih (fun i : Fin n ↦ x i.castSucc)
      simp only [List.foldl_cons, List.foldl_nil]
      cases hb : (List.ofFn fun i : Fin n ↦ x i.castSucc).foldl xor false <;>
        cases hx : x (Fin.last n) <;>
        (simp only [hb, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte] at hsub ⊢;
          rw [← hsub]; ring)

/-- Exactness of `pauliExpCircuit`: its matrix equals `exp (i * r * xyPauliString s)`. -/
theorem pauliExpCircuit_matrix {m : ℕ} (hm : 1 ≤ m) (s : Fin (2 * m) → Bool) (r : ℝ) :
    (Circuit.matrix (pauliExpCircuit hm s r) : Matrix _ _ ℂ) =
      NormedSpace.exp (((Complex.I * (r : ℂ)) • xyPauliString s)) := by
  have hsq : (Complex.I • xyPauliString s) * (Complex.I • xyPauliString s) = -1 := by
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, xyPauliString_mul_self, smul_smul,
      Complex.I_mul_I, neg_one_smul]
  have hexp := exp_smul_of_sq_eq_neg_proj hsq (one_mul 1) (one_mul _) r
  have hsmul : (r : ℂ) • (Complex.I • xyPauliString s) =
      (Complex.I * (r : ℂ)) • xyPauliString s := by
    rw [smul_smul]; congr 1; ring
  rw [← hsmul, hexp]
  let Zall : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
    Matrix.diagonal fun x ↦ ∏ k : Fin (2 * m), if x k then (-1 : ℂ) else 1
  have hmid :
      (Circuit.matrix (cnotLadder (n := 2 * m) (2 * m - 1) (by omega) ++
          [place1 (rzGate (-2 * r)) ⟨0, by omega⟩] ++
          circuitDagger (cnotLadder (n := 2 * m) (2 * m - 1) (by omega))) : Matrix _ _ ℂ) =
        (Real.cos r : ℂ) • (1 : Matrix _ _ ℂ) + (Complex.I * (Real.sin r : ℂ)) • Zall := by
    ext y x
    have hlhs :
        ((Circuit.matrix (cnotLadder (n := 2 * m) (2 * m - 1) (by omega) ++
            [place1 (rzGate (-2 * r)) ⟨0, by omega⟩] ++
            circuitDagger (cnotLadder (n := 2 * m) (2 * m - 1) (by omega))) : Matrix _ _ ℂ)) y x =
          (Circuit.eval (cnotLadder (n := 2 * m) (2 * m - 1) (by omega) ++
            [place1 (rzGate (-2 * r)) ⟨0, by omega⟩] ++
            circuitDagger (cnotLadder (n := 2 * m) (2 * m - 1) (by omega))) (ket x)).ofLp y := by
      simp [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
    rw [hlhs]
    obtain ⟨w, hw_eq, hw0⟩ := cnotLadder_eval_ket_zero (n := 2 * m) (2 * m - 1) (by omega) x
    have hL_inv :
        Circuit.eval (circuitDagger (cnotLadder (n := 2 * m) (2 * m - 1) (by omega))) (ket w) =
          ket x := by
      rw [← hw_eq, Circuit.eval, Circuit.eval, circuitDagger_matrix, ← unitaryEquiv_mul,
        inv_mul_cancel, unitaryEquiv_one]
    rw [Circuit.eval_append, Circuit.eval_append, hw_eq, Circuit.eval_cons, Circuit.eval_nil,
      place1_rzGate_eval_ket, map_smul, hL_inv]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Zall, Matrix.diagonal_apply]
    have hpar : (if w ⟨0, by omega⟩ then (-1 : ℂ) else 1) =
        ∏ k : Fin (2 * m), if x k then (-1 : ℂ) else 1 := by
      rw [hw0]
      have hof : List.ofFn (fun i : Fin ((2 * m - 1) + 1) ↦ x ⟨i.1, by omega⟩) = List.ofFn x := by
        refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
        simp only [List.getElem_ofFn]
      rw [hof]
      exact xor_foldl_eq_prod_sign x
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, mul_one, ← hpar]
      have hhalf : (-2 * r) / 2 = -r := by ring
      rw [hhalf]
      cases w ⟨0, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        rw [show -Complex.I * ((-r : ℝ) : ℂ) = (r : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        push_cast
        ring
      · simp only [↓reduceIte]
        rw [show Complex.I * ((-r : ℝ) : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]
        ring
    · simp [hyx]
  let B : unitaryGroup (Fin (2 * m) → Bool) ℂ := Circuit.matrix (pauliBasisChange s (2 * m) le_rfl)
  have hBconj : (B⁻¹).1 * Zall * B.1 = xyPauliString s := by
    have hBinv : (B⁻¹).1 = B.1ᴴ := by
      change (star B.1 : Matrix _ _ ℂ) = B.1ᴴ
      exact Matrix.star_eq_conjTranspose B.1
    rw [hBinv]
    ext y x
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [Zall, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Matrix.conjTranspose_apply]
    have hB_apply (u v : Fin (2 * m) → Bool) :
        B.1 u v =
          ∏ k : Fin (2 * m),
            (wireBasisGate (s k) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ ↦ u k) (fun _ ↦ v k) := by
      have h := pauliBasisChange_matrix_apply s (2 * m) le_rfl u v
      have hvac : ∀ j : Fin (2 * m), 2 * m ≤ j.1 → u j = v j := fun j hj ↦ by omega
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hvac hn] at h
      exact h
    simp_rw [hB_apply, star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (k : Fin (2 * m)) (b : Bool) ↦
      (star ((wireBasisGate (s k) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ b) (fun _ ↦ y k)) * (if b = true then (-1 : ℂ) else 1)) *
      (wireBasisGate (s k) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ b) (fun _ ↦ x k)), xyPauliString_apply]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hwire := congrFun (congrFun (wireBasisGate_conj_pauli (s k)) (fun _ ↦ y k)) (fun _ ↦ x k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply] at hwire
    have hsum2 (f : (Fin 1 → Bool) → ℂ) :
        (∑ z : Fin 1 → Bool, f z) = ∑ b : Bool, f (fun _ ↦ b) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b ↦ f (fun _ ↦ b))
        (fun z ↦ congrArg f (funext fun i ↦ by rw [Fin.eq_zero i]; rfl))
    rw [← hwire]
    simp_rw [hsum2]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp [pauliZ_apply]
    · intro c _ hcb; simp [pauliZ_apply, hcb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfull :
      (Circuit.matrix (pauliExpCircuit hm s r) : Matrix _ _ ℂ) =
        (B⁻¹).1 *
          (Circuit.matrix (cnotLadder (n := 2 * m) (2 * m - 1) (by omega) ++
            [place1 (rzGate (-2 * r)) ⟨0, by omega⟩] ++
            circuitDagger (cnotLadder (n := 2 * m) (2 * m - 1) (by omega))) : Matrix _ _ ℂ) *
          B.1 := by
    simp only [pauliExpCircuit, Circuit.matrix_append, circuitDagger_matrix, B, Submonoid.coe_mul,
      mul_assoc]
  have hBB : (B⁻¹).1 * B.1 = 1 := congrArg Subtype.val (inv_mul_cancel B)
  rw [hfull, hmid, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hBB, hBconj, smul_smul]
  have hsub : (1 : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ) +
      ((Real.cos r - 1 : ℝ) : ℂ) • 1 = (Real.cos r : ℂ) • 1 := by
    ext y x
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    split_ifs <;> ring
  rw [hsub]
  congr 2
  ring

/-- **Complete exponential-decomposition circuit (`main.tex:344, 429`)**: concatenates the
`2 ^ (2 * m - 1)` Pauli-string exponential circuits in arbitrary order (exact, zero Trotter error,
since all Pauli terms pairwise commute). -/
noncomputable def expMethodCircuit (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) : Circuit (2 * m) :=
  (oddYStrings m).toList.flatMap fun s ↦ pauliExpCircuit hm s (θ * excitationPauliCoeff m s)

theorem isSingleQubitOrCNOT_expMethodCircuit (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    IsSingleQubitOrCNOTCircuit (expMethodCircuit m hm θ) :=
  isSingleQubitOrCNOT_flatMap _ _ fun s _ ↦ isSingleQubitOrCNOT_pauliExpCircuit hm s _

/-- **Exact CNOT count of `expMethodCircuit`** (`main.tex:344, 429`, Table 1 `tab:exp`):
`cnotCount = 4 ^ m * (2 * m - 1)`. -/
theorem cnotCount_expMethodCircuit (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    cnotCount (expMethodCircuit m hm θ) = 4 ^ m * (2 * m - 1) := by
  have hflat : ∀ (l : List (Fin (2 * m) → Bool)),
      cnotCount (l.flatMap fun s ↦ pauliExpCircuit hm s (θ * excitationPauliCoeff m s)) =
        l.length * (2 * (2 * m - 1)) := by
    intro l
    induction l with
    | nil => simp
    | cons s ls ih =>
        simp only [List.flatMap_cons, cnotCount_append, cnotCount_pauliExpCircuit, ih,
          List.length_cons]
        ring
  rw [expMethodCircuit, hflat, Finset.length_toList, card_oddYStrings hm]
  have hpow : 2 ^ (2 * m - 1) * 2 = 4 ^ m := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
  calc
    2 ^ (2 * m - 1) * (2 * (2 * m - 1)) = (2 ^ (2 * m - 1) * 2) * (2 * m - 1) := by ring
    _ = 4 ^ m * (2 * m - 1) := by rw [hpow]

/-- **Exactness of `expMethodCircuit`**: its circuit matrix equals `excitationUnitary m θ` on the
entire `4^m`-dimensional Hilbert space. -/
theorem expMethodCircuit_matrix (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    Circuit.matrix (expMethodCircuit m hm θ) = excitationUnitary m θ := by
  apply Subtype.ext
  rw [excitationUnitary_eq_noncommProd_pauliExp hm θ]
  have hflat_mat : ∀ (l : List (Fin (2 * m) → Bool)),
      (Circuit.matrix (l.flatMap fun s ↦ pauliExpCircuit hm s (θ * excitationPauliCoeff m s)) :
          Matrix _ _ ℂ) =
        (l.reverse.map fun s ↦ NormedSpace.exp ((θ : ℂ) • excitationPauliTerm m s)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons s ls ih =>
        simp only [List.flatMap_cons, Circuit.matrix_append, Submonoid.coe_mul, ih,
          pauliExpCircuit_matrix, List.reverse_cons, List.map_append, List.map_cons,
          List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
        congr 2
        simp only [excitationPauliTerm, smul_smul]
        congr 1
        push_cast
        ring
  rw [expMethodCircuit, hflat_mat]
  let f : (Fin (2 * m) → Bool) → Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
    fun s ↦ NormedSpace.exp ((θ : ℂ) • excitationPauliTerm m s)
  have hnodup : (oddYStrings m).toList.reverse.Nodup :=
    List.nodup_reverse.mpr (Finset.nodup_toList _)
  have htoFinset : (oddYStrings m).toList.reverse.toFinset = oddYStrings m := by
    ext s
    simp
  have hcomm :
      ((oddYStrings m).toList.reverse.toFinset : Set (Fin (2 * m) → Bool)).Pairwise
        (Commute on f) := by
    intro x hx y hy hxy
    simp only [htoFinset, Finset.mem_coe] at hx hy
    exact (((pairwise_commute_excitationPauliTerm m hx hy hxy).smul_left _).smul_right _).exp
  have hprod := Finset.noncommProd_toFinset ((oddYStrings m).toList.reverse) f hcomm hnodup
  simpa only [htoFinset] using hprod.symm

end Papers.arxiv_2412_03955
