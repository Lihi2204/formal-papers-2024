module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cudby, Sergii Strelchuk, "Learning
   Gaussian Operations and the Matchgate Hierarchy", arXiv:2407.12649,
   https://arxiv.org/abs/2407.12649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12649.Gaussian
public import Papers.arxiv_2407_12649.Majorana
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Matchgate Hierarchy and Containment of the Clifford Hierarchy

This module formalizes Section 3 of Cudby and Strelchuk, *Learning Gaussian Operations and the
Matchgate Hierarchy* (`arXiv:2407.12649`, `main.tex:75-78,374-427`).

## Main definitions

* `Papers.arxiv_2407_12649.pauliGroupU1`: the `n`-qubit Pauli strings up to global phase `U(1)`
  (`𝒞₁`).
* `Papers.arxiv_2407_12649.cliffordHierarchy`: the Clifford Hierarchy `𝒞_k` (`main.tex:77`).
* `Papers.arxiv_2407_12649.matchgateHierarchy`: the Matchgate Hierarchy `ℳ_k`
  (`main.tex:382-383`).
* `Papers.arxiv_2407_12649.swapGate`: the 2-qubit `SWAP` gate (`main.tex:424`).

## Main results

* `mem_pauliGroupU1_iff_exists_phase_majoranaMonomial`: exact equivalence between Pauli strings
  and Majorana monomials up to global phase (`main.tex:416`).
* `mem_matchgateHierarchy_one_iff`: unitarity of `M = ∑ a_μ γ_μ` iff `∑ a_μ² = 1` (`main.tex:385`).
* `mem_matchgateHierarchy_two_iff_orthogonal`: `ℳ₂` coincides with extended Gaussian operations
  corresponding to `Q ∈ O(2n)` (`main.tex:387-405`).
* `matchgateHierarchy_mono`: `ℳ_k ⊆ ℳ_{k+1}` for every `k ≥ 1` (`main.tex:375`).
* `lemma_cliffordHierarchy_subset_matchgateHierarchy`: **Lemma 1** (`lem:c_in_m`,
  `main.tex:410-423`), `𝒞_k ⊆ ℳ_{k+1}` for every `k ≥ 1`.
* `swapGate_mem_matchgateHierarchy_three` and `swapGate_not_mem_matchgateHierarchy_two`:
  `SWAP ∈ ℳ₃ \ ℳ₂` (`main.tex:424-425`).
-/

public section

namespace Papers.arxiv_2407_12649

open Matrix Finset Cslib.Quantum

/-- Single-qubit Pauli matrices `{I, X, Y, Z}`. -/
def IsSinglePauli (A : Matrix Bool Bool ℂ) : Prop :=
  A = 1 ∨ A = pauliX ∨ A = pauliY ∨ A = pauliZ

/-- The `n`-qubit Pauli group modulo global phase, represented as its `U(1)`-saturated subset
`𝒞₁ ⊆ U(2^n)` of unit-phase multiples of Pauli strings (`main.tex:75,416`). -/
def pauliGroupU1 (n : ℕ) : Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  {P | ∃ (c : ℂ) (f : Fin n → Matrix Bool Bool ℂ),
    ‖c‖ = 1 ∧ (∀ j, IsSinglePauli (f j)) ∧ P = c • tensorOp f}

/-- Recursive Clifford Hierarchy `𝒞_k` (`main.tex:77`), represented as its `U(1)`-saturated
preimage in `U(2^n)` for `k ≥ 1`. -/
def cliffordHierarchy (n : ℕ) : ℕ → Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  | 0 => Set.univ
  | 1 => pauliGroupU1 n
  | k + 2 =>
      {U | U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
        ∀ P ∈ pauliGroupU1 n, U * P * Uᴴ ∈ cliffordHierarchy n (k + 1)}

/-- Recursive Matchgate Hierarchy `ℳ_k` (`main.tex:382-383`) for `k ≥ 1`. -/
def matchgateHierarchy (n : ℕ) : ℕ → Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  | 0 => ∅
  | 1 =>
      {M | M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
        ∃ a : Fin (2 * n) → ℝ, M = ∑ μ : Fin (2 * n), (a μ : ℂ) • majorana μ}
  | k + 2 =>
      {M | M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
        ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ ∈ matchgateHierarchy n (k + 1)}

/-- Every element of `ℳ_k` (`k ≥ 1`) is unitary. -/
theorem mem_unitaryGroup_of_mem_matchgateHierarchy {n k : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ matchgateHierarchy n k) :
    M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  cases k with
  | zero => exact False.elim hM
  | succ k =>
    cases k with
    | zero => exact hM.1
    | succ k => exact hM.1

/-- Conjugation stability of the Matchgate Hierarchy (`main.tex:382-383`):
if `M ∈ ℳ_{k+2}`, then `M γ_μ M† ∈ ℳ_{k+1}` for every Majorana generator `μ`. -/
theorem conj_majorana_mem_matchgateHierarchy {n k : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ matchgateHierarchy n (k + 2)) (μ : Fin (2 * n)) :
    M * majorana μ * Mᴴ ∈ matchgateHierarchy n (k + 1) :=
  hM.2 μ

private theorem isSinglePauli_mem_unitaryGroup {A : Matrix Bool Bool ℂ}
    (hA : IsSinglePauli A) : A ∈ Matrix.unitaryGroup Bool ℂ := by
  rcases hA with rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact pauliX_mem_unitaryGroup
  · exact pauliY_mem_unitaryGroup
  · exact pauliZ_mem_unitaryGroup

private theorem isSinglePauli_mul {A B : Matrix Bool Bool ℂ}
    (hA : IsSinglePauli A) (hB : IsSinglePauli B) :
    ∃ (c : ℂ) (C : Matrix Bool Bool ℂ), ‖c‖ = 1 ∧ IsSinglePauli C ∧ A * B = c • C := by
  have hXY : pauliX * pauliY = Complex.I • pauliZ := pauliX_mul_pauliY
  have hYX : pauliY * pauliX = (-Complex.I) • pauliZ := by
    rw [pauliY_mul_pauliX, hXY, neg_smul]
  have hYZ : pauliY * pauliZ = Complex.I • pauliX := by
    ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]
  have hZY : pauliZ * pauliY = (-Complex.I) • pauliX := by
    rw [pauliZ_mul_pauliY, hYZ, neg_smul]
  have hZX : pauliZ * pauliX = Complex.I • pauliY := by
    ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]
  have hXZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
    have := pauliZ_mul_pauliX
    rw [hZX] at this
    have h1 : pauliX * pauliZ = -(Complex.I • pauliY) := by
      have := congr_arg Neg.neg this
      simpa using this.symm
    rw [h1, neg_smul]
  rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by simp, Or.inl rfl, by simp⟩
  · exact ⟨1, pauliX, by simp, Or.inr (Or.inl rfl), by simp⟩
  · exact ⟨1, pauliY, by simp, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
  · exact ⟨1, pauliZ, by simp, Or.inr (Or.inr (Or.inr rfl)), by simp⟩
  · exact ⟨1, pauliX, by simp, Or.inr (Or.inl rfl), by simp⟩
  · exact ⟨1, 1, by simp, Or.inl rfl, by simp [pauliX_mul_self]⟩
  · exact ⟨Complex.I, pauliZ, by simp, Or.inr (Or.inr (Or.inr rfl)), hXY⟩
  · exact ⟨-Complex.I, pauliY, by simp, Or.inr (Or.inr (Or.inl rfl)), hXZ⟩
  · exact ⟨1, pauliY, by simp, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
  · exact ⟨-Complex.I, pauliZ, by simp, Or.inr (Or.inr (Or.inr rfl)), hYX⟩
  · exact ⟨1, 1, by simp, Or.inl rfl, by simp [pauliY_mul_self]⟩
  · exact ⟨Complex.I, pauliX, by simp, Or.inr (Or.inl rfl), hYZ⟩
  · exact ⟨1, pauliZ, by simp, Or.inr (Or.inr (Or.inr rfl)), by simp⟩
  · exact ⟨Complex.I, pauliY, by simp, Or.inr (Or.inr (Or.inl rfl)), hZX⟩
  · exact ⟨-Complex.I, pauliX, by simp, Or.inr (Or.inl rfl), hZY⟩
  · exact ⟨1, 1, by simp, Or.inl rfl, by simp [pauliZ_mul_self]⟩

private theorem pauliGroupU1_mul {n : ℕ} {P Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hP : P ∈ pauliGroupU1 n) (hQ : Q ∈ pauliGroupU1 n) : P * Q ∈ pauliGroupU1 n := by
  rcases hP with ⟨c₁, f₁, hc₁, hf₁, rfl⟩
  rcases hQ with ⟨c₂, f₂, hc₂, hf₂, rfl⟩
  choose d g hd hg hmul using fun j => isSinglePauli_mul (hf₁ j) (hf₂ j)
  refine ⟨c₁ * c₂ * ∏ j : Fin n, d j, g, ?_, hg, ?_⟩
  · simp [hc₁, hc₂, norm_prod, hd]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, tensorOp_mul]
    have htf : tensorOp (fun j => f₁ j * f₂ j) = (∏ j : Fin n, d j) • tensorOp g := by
      ext x y
      simp only [tensorOp_apply, Matrix.smul_apply, smul_eq_mul, hmul]
      rw [Finset.prod_mul_distrib]
    rw [htf, smul_smul]

/-- Every Majorana operator `γ_μ` belongs to `𝒞₁` (`main.tex:418`). -/
theorem majorana_mem_pauliGroupU1 {n : ℕ} (μ : Fin (2 * n)) :
    majorana μ ∈ pauliGroupU1 n := by
  rcases majorana_eq_tensorOp_pauli μ with ⟨f, hf, hEq⟩
  exact ⟨1, f, by simp, hf, by simp [hEq]⟩

/-- Every Majorana monomial `γ_S` belongs to `𝒞₁`. -/
theorem majoranaMonomial_mem_pauliGroupU1 {n : ℕ} (S : Finset (Fin (2 * n))) :
    majoranaMonomial S ∈ pauliGroupU1 n := by
  rw [majoranaMonomial_eq_listProd]
  suffices hlist : ∀ L : List (Fin (2 * n)), majoranaListProd L ∈ pauliGroupU1 n from
    hlist (S.sort (· ≤ ·))
  intro L
  induction L with
  | nil =>
    exact ⟨1, fun _ => 1, by simp, fun _ => Or.inl rfl, by simp [tensorOp_one]⟩
  | cons μ L ih =>
    rw [majoranaListProd_cons]
    exact pauliGroupU1_mul (majorana_mem_pauliGroupU1 μ) ih

private theorem qubitZ_eq_phase_majoranaPair {n : ℕ} (l : Fin n) :
    qubitZ l = (-Complex.I) •
      (majorana ⟨2 * l.val, by omega⟩ * majorana ⟨2 * l.val + 1, by omega⟩) := by
  rw [majorana_pair_mul, smul_smul]
  have h : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
  rw [h, one_smul]

private theorem exists_phase_majoranaMonomial_mul_closed {n : ℕ}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : ∃ (c : ℂ) (S : Finset (Fin (2 * n))), ‖c‖ = 1 ∧ A = c • majoranaMonomial S)
    (hB : ∃ (c : ℂ) (S : Finset (Fin (2 * n))), ‖c‖ = 1 ∧ B = c • majoranaMonomial S) :
    ∃ (c : ℂ) (S : Finset (Fin (2 * n))), ‖c‖ = 1 ∧ A * B = c • majoranaMonomial S := by
  rcases hA with ⟨c₁, S₁, hc₁, rfl⟩
  rcases hB with ⟨c₂, S₂, hc₂, rfl⟩
  rcases exists_sign_majoranaMonomial_mul S₁ S₂ with ⟨s, hs, hmul⟩
  refine ⟨c₁ * c₂ * (s : ℂ), symmDiff S₁ S₂, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> simp [hc₁, hc₂]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul]

private theorem qubitZ_exists_phase_majoranaMonomial {n : ℕ} (l : Fin n) :
    ∃ (c : ℂ) (S : Finset (Fin (2 * n))), ‖c‖ = 1 ∧ qubitZ l = c • majoranaMonomial S := by
  rw [qubitZ_eq_phase_majoranaPair]
  have hlt : (⟨2 * l.val, by omega⟩ : Fin (2 * n)) < ⟨2 * l.val + 1, by omega⟩ := by
    simp [Fin.lt_def]
  rw [← majoranaMonomial_pair hlt]
  exact ⟨-Complex.I, _, by simp, rfl⟩

private theorem prod_qubitZ_lt_eq {n : ℕ} (l : Fin n) :
    tensorOp (fun j : Fin n => if j.val < l.val then pauliZ else 1) =
      (((Finset.univ.filter (fun j : Fin n => j.val < l.val)).sort (· ≤ ·)).map qubitZ).prod := by
  suffices hlist : ∀ (L : List (Fin n)), L.Nodup →
      (L.map qubitZ).prod = tensorOp (fun j : Fin n => if j ∈ L then pauliZ else 1) by
    rw [hlist _ (Finset.sort_nodup _ _)]
    congr 1; funext j
    simp [Finset.mem_sort]
  intro L
  induction L with
  | nil =>
    intro _
    simp [tensorOp_one]
  | cons a L ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, ih hnd.2, qubitZ_mul_tensorOp]
    congr 1; funext j
    by_cases hja : j = a
    · subst hja; simp [hnd.1]
    · simp [hja]

private theorem qubitX_exists_phase_majoranaMonomial {n : ℕ} (l : Fin n) :
    ∃ (c : ℂ) (S : Finset (Fin (2 * n))), ‖c‖ = 1 ∧ qubitX l = c • majoranaMonomial S := by
  rw [← prod_pauliZ_lt_mul_majorana_even l, prod_qubitZ_lt_eq]
  have hlist_mem : ∀ L : List (Fin n),
      ∃ (c : ℂ) (S : Finset (Fin (2 * n))), ‖c‖ = 1 ∧
        (L.map qubitZ).prod = c • majoranaMonomial S := by
    intro L
    induction L with
    | nil => exact ⟨1, ∅, by simp, by simp⟩
    | cons a L ih =>
      rw [List.map_cons, List.prod_cons]
      exact exists_phase_majoranaMonomial_mul_closed (qubitZ_exists_phase_majoranaMonomial a) ih
  exact exists_phase_majoranaMonomial_mul_closed (hlist_mem _)
    ⟨1, {⟨2 * l.val, by omega⟩}, by simp, by simp⟩

private theorem qubitY_exists_phase_majoranaMonomial {n : ℕ} (l : Fin n) :
    ∃ (c : ℂ) (S : Finset (Fin (2 * n))), ‖c‖ = 1 ∧ qubitY l = c • majoranaMonomial S := by
  rw [← prod_pauliZ_lt_mul_majorana_odd l, prod_qubitZ_lt_eq]
  have hlist_mem : ∀ L : List (Fin n),
      ∃ (c : ℂ) (S : Finset (Fin (2 * n))), ‖c‖ = 1 ∧
        (L.map qubitZ).prod = c • majoranaMonomial S := by
    intro L
    induction L with
    | nil => exact ⟨1, ∅, by simp, by simp⟩
    | cons a L ih =>
      rw [List.map_cons, List.prod_cons]
      exact exists_phase_majoranaMonomial_mul_closed (qubitZ_exists_phase_majoranaMonomial a) ih
  exact exists_phase_majoranaMonomial_mul_closed (hlist_mem _)
    ⟨1, {⟨2 * l.val + 1, by omega⟩}, by simp, by simp⟩

/-- **Exact equivalence of `𝒞₁` and Majorana monomials up to global phase** (`main.tex:416`). -/
theorem mem_pauliGroupU1_iff_exists_phase_majoranaMonomial {n : ℕ}
    (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    P ∈ pauliGroupU1 n ↔
      ∃ (c : ℂ) (S : Finset (Fin (2 * n))), ‖c‖ = 1 ∧ P = c • majoranaMonomial S := by
  constructor
  · rintro ⟨c, f, hc, hf, rfl⟩
    suffices htensor : ∀ (L : List (Fin n)), L.Nodup →
        ∃ (d : ℂ) (S : Finset (Fin (2 * n))), ‖d‖ = 1 ∧
          tensorOp (fun j : Fin n => if j ∈ L then f j else 1) = d • majoranaMonomial S by
      rcases htensor (Finset.univ.sort (· ≤ ·)) (Finset.sort_nodup _ _) with ⟨d, S, hd, hEq⟩
      have hall : (fun j : Fin n => if j ∈ Finset.univ.sort (· ≤ ·) then f j else 1) = f := by
        funext j; simp [Finset.mem_sort]
      rw [hall] at hEq
      exact ⟨c * d, S, by simp [hc, hd], by rw [hEq, smul_smul]⟩
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨1, ∅, by simp, by simp [tensorOp_one]⟩
    | cons a L ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have hsplit :
          tensorOp (fun j : Fin n => if j ∈ a :: L then f j else 1) =
          tensorOp (fun j : Fin n => if j = a then f a else 1) *
          tensorOp (fun j : Fin n => if j ∈ L then f j else 1) := by
        rw [tensorOp_mul]
        congr 1; funext j
        by_cases hja : j = a
        · subst hja; simp [hnd.1]
        · simp [hja]
      rw [hsplit]
      have hsingle : ∃ (d : ℂ) (S : Finset (Fin (2 * n))), ‖d‖ = 1 ∧
          tensorOp (fun j : Fin n => if j = a then f a else 1) =
            d • majoranaMonomial S := by
        rcases hf a with h1 | hX | hY | hZ
        · simp only [h1, ite_self, tensorOp_one]
          exact ⟨1, ∅, by simp, by simp⟩
        · rw [hX, ← qubitX_eq_tensorOp]; exact qubitX_exists_phase_majoranaMonomial a
        · rw [hY, ← qubitY_eq_tensorOp]; exact qubitY_exists_phase_majoranaMonomial a
        · rw [hZ, ← qubitZ_eq_tensorOp]; exact qubitZ_exists_phase_majoranaMonomial a
      exact exists_phase_majoranaMonomial_mul_closed hsingle (ih hnd.2)
  · rintro ⟨c, S, hc, rfl⟩
    rcases majoranaMonomial_mem_pauliGroupU1 S with ⟨d, f, hd, hf, hEq⟩
    exact ⟨c * d, f, by simp [hc, hd], hf, by rw [hEq, smul_smul]⟩

/-- Characterization of `ℳ₁` (`main.tex:385`): `M ∈ ℳ₁` iff `M = ∑ a_μ γ_μ` with `∑ a_μ² = 1`. -/
theorem mem_matchgateHierarchy_one_iff {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    M ∈ matchgateHierarchy n 1 ↔
      ∃ a : Fin (2 * n) → ℝ, (∑ μ : Fin (2 * n), a μ ^ 2 = 1) ∧
        M = ∑ μ : Fin (2 * n), (a μ : ℂ) • majorana μ := by
  constructor
  · rintro ⟨hM_u, a, rfl⟩
    refine ⟨a, ?_, rfl⟩
    have hherm : (∑ μ : Fin (2 * n), (a μ : ℂ) • majorana μ)ᴴ =
        ∑ μ : Fin (2 * n), (a μ : ℂ) • majorana μ := by
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun μ _ => by
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            majorana_conjTranspose]
    have hu := Matrix.mem_unitaryGroup_iff.mp hM_u
    rw [Matrix.star_eq_conjTranspose, hherm, linearComb_majorana_mul_self] at hu
    have htr := congr_arg Matrix.trace hu
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        smul_eq_mul] at htr
    have h2 : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
    have hc : ((∑ μ : Fin (2 * n), a μ ^ 2 : ℝ) : ℂ) = 1 := by
      have hmul : (((∑ μ : Fin (2 * n), a μ ^ 2 : ℝ) : ℂ) - 1) * (2 ^ n : ℂ) = 0 := by
        calc
          (((∑ μ, a μ ^ 2 : ℝ) : ℂ) - 1) * (2 ^ n : ℂ)
              = ((∑ μ, a μ ^ 2 : ℝ) : ℂ) * (2 ^ n : ℂ) - (2 ^ n : ℂ) := by ring
          _ = (2 ^ n : ℂ) - (2 ^ n : ℂ) := by rw [htr]
          _ = 0 := sub_self _
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h2)
    exact Complex.ofReal_injective (by simpa using hc)
  · rintro ⟨a, ha, rfl⟩
    exact ⟨linearComb_majorana_mem_unitaryGroup ha, a, rfl⟩

/-- `ℳ₁ ⊆ ℳ₂`: every `M ∈ ℳ₁` conjugates Majorana generators by a negated Householder reflection
`2 a aᵀ - I ∈ O(2n)`. -/
theorem matchgateHierarchy_one_subset_two (n : ℕ) :
    matchgateHierarchy n 1 ⊆ matchgateHierarchy n 2 := by
  intro M hM
  rcases (mem_matchgateHierarchy_one_iff M).mp hM with ⟨a, ha, rfl⟩
  refine ⟨linearComb_majorana_mem_unitaryGroup ha, fun μ => ?_⟩
  rw [linearComb_majorana_conj_majorana ha μ]
  rw [mem_matchgateHierarchy_one_iff]
  refine ⟨fun ν => 2 * a μ * a ν - if μ = ν then 1 else 0, ?_, rfl⟩
  have hterm : ∀ ν : Fin (2 * n),
      (2 * a μ * a ν - if μ = ν then (1 : ℝ) else 0) ^ 2 =
      4 * a μ ^ 2 * a ν ^ 2 - (if μ = ν then 4 * a μ ^ 2 else 0) +
        (if μ = ν then 1 else 0) := by
    intro ν; split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ha, mul_one]
  have h1 : (∑ ν : Fin (2 * n), if μ = ν then 4 * a μ ^ 2 else 0) = 4 * a μ ^ 2 := by
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [Ne.symm hν]) (by simp)]; simp
  have h2 : (∑ ν : Fin (2 * n), if μ = ν then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [Ne.symm hν]) (by simp)]; simp
  rw [h1, h2]; ring

/-- Monotonicity of the Matchgate Hierarchy (`main.tex:375`): `ℳ_k ⊆ ℳ_{k+1}` for all `k ≥ 1`. -/
theorem matchgateHierarchy_mono (n : ℕ) :
    ∀ {k : ℕ}, 1 ≤ k → matchgateHierarchy n k ⊆ matchgateHierarchy n (k + 1)
  | 0, hk => absurd hk (by omega)
  | 1, _ => matchgateHierarchy_one_subset_two n
  | k + 2, _ => by
    intro M hM
    refine ⟨hM.1, fun μ => matchgateHierarchy_mono n (by omega) (hM.2 μ)⟩

/-- Characterization of `ℳ₂` as extended Gaussian operations (`main.tex:387-405`):
`M ∈ ℳ₂` iff `M` is unitary and `M γ_μ M† = ∑_ν Q_{μν} γ_ν` for some `Q ∈ O(2n)`. -/
theorem mem_matchgateHierarchy_two_iff_orthogonal {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    M ∈ matchgateHierarchy n 2 ↔
      M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
      ∃ Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
        Q ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ ∧
        ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν : Fin (2 * n), (Q μ ν : ℂ) • majorana ν := by
  constructor
  · rintro ⟨hM_u, hconj⟩
    choose Q hQ_norm hQ_eq using fun μ => (mem_matchgateHierarchy_one_iff _).mp (hconj μ)
    let Qm : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := Q
    refine ⟨hM_u, Qm, ?_, hQ_eq⟩
    rw [Matrix.mem_orthogonalGroup_iff]
    ext μ ν
    change (∑ σ : Fin (2 * n), Q μ σ * Q ν σ) = if μ = ν then 1 else 0
    -- Evaluate the anticommutator `{M γ_μ M†, M γ_ν M†}` in two ways (`main.tex:394-404`)
    have hMM' : Mᴴ * M = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp hM_u
      rwa [Matrix.star_eq_conjTranspose] at h
    have hMM : M * Mᴴ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp hM_u
      rwa [Matrix.star_eq_conjTranspose] at h
    have hlhs :
        (M * majorana μ * Mᴴ) * (M * majorana ν * Mᴴ) +
        (M * majorana ν * Mᴴ) * (M * majorana μ * Mᴴ) =
        (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      calc
        (M * majorana μ * Mᴴ) * (M * majorana ν * Mᴴ) +
            (M * majorana ν * Mᴴ) * (M * majorana μ * Mᴴ)
            = M * majorana μ * (Mᴴ * M) * majorana ν * Mᴴ +
              M * majorana ν * (Mᴴ * M) * majorana μ * Mᴴ := by noncomm_ring
        _ = M * (majorana μ * majorana ν + majorana ν * majorana μ) * Mᴴ := by
              rw [hMM']; noncomm_ring
        _ = M * ((if μ = ν then (2 : ℂ) else 0) • 1) * Mᴴ := by rw [majorana_anticommutator]
        _ = (if μ = ν then (2 : ℂ) else 0) • (M * Mᴴ) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, mul_one]
        _ = (if μ = ν then (2 : ℂ) else 0) • 1 := by rw [hMM]
    have hrhs :
        (M * majorana μ * Mᴴ) * (M * majorana ν * Mᴴ) +
        (M * majorana ν * Mᴴ) * (M * majorana μ * Mᴴ) =
        ((2 * ∑ σ : Fin (2 * n), Q μ σ * Q ν σ : ℝ) : ℂ) •
          (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      rw [hQ_eq μ, hQ_eq ν, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      have h1 :
          (∑ σ : Fin (2 * n),
            (((Q μ σ : ℂ) • majorana σ) * ∑ τ, (Q ν τ : ℂ) • majorana τ +
             ((Q ν σ : ℂ) • majorana σ) * ∑ τ, (Q μ τ : ℂ) • majorana τ)) =
          ∑ σ : Fin (2 * n), ∑ τ : Fin (2 * n),
            ((Q μ σ * Q ν τ : ℝ) : ℂ) • (majorana σ * majorana τ + majorana τ * majorana σ) := by
        have hA :
            (∑ σ : Fin (2 * n), ((Q μ σ : ℂ) • majorana σ) * ∑ τ, (Q ν τ : ℂ) • majorana τ) =
            ∑ σ : Fin (2 * n), ∑ τ : Fin (2 * n),
              ((Q μ σ * Q ν τ : ℝ) : ℂ) • (majorana σ * majorana τ) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
        have hB :
            (∑ σ : Fin (2 * n), ((Q ν σ : ℂ) • majorana σ) * ∑ τ, (Q μ τ : ℂ) • majorana τ) =
            ∑ σ : Fin (2 * n), ∑ τ : Fin (2 * n),
              ((Q μ σ * Q ν τ : ℝ) : ℂ) • (majorana τ * majorana σ) := by
          calc
            (∑ σ : Fin (2 * n), ((Q ν σ : ℂ) • majorana σ) * ∑ τ, (Q μ τ : ℂ) • majorana τ)
                = ∑ σ : Fin (2 * n), ∑ τ : Fin (2 * n),
                    ((Q ν σ * Q μ τ : ℝ) : ℂ) • (majorana σ * majorana τ) := by
                  refine Finset.sum_congr rfl fun σ _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun τ _ => by
                    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
            _ = ∑ τ : Fin (2 * n), ∑ σ : Fin (2 * n),
                    ((Q μ τ * Q ν σ : ℝ) : ℂ) • (majorana σ * majorana τ) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => by
                    rw [mul_comm (Q ν σ) (Q μ τ)]
        rw [Finset.sum_add_distrib, hA, hB, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ => by rw [smul_add]
      rw [h1]
      simp only [majorana_anticommutator, smul_smul]
      have hdiag : ∀ σ : Fin (2 * n),
          (∑ τ : Fin (2 * n),
            (((Q μ σ * Q ν τ : ℝ) : ℂ) * if σ = τ then (2 : ℂ) else 0) •
              (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
          ((2 * (Q μ σ * Q ν σ) : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
        intro σ
        rw [Finset.sum_eq_single σ (fun τ _ hτ => by simp [Ne.symm hτ]) (by simp)]
        simp only [↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [mul_comm]
      simp_rw [hdiag, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum]
    have heq := hlhs.symm.trans hrhs
    have htr := congr_arg Matrix.trace heq
    rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        smul_eq_mul, smul_eq_mul] at htr
    have h2n : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
    have hc : (if μ = ν then (2 : ℂ) else 0) = ((2 * ∑ σ : Fin (2 * n), Q μ σ * Q ν σ : ℝ) : ℂ) :=
      mul_right_cancel₀ h2n htr
    have hreal : (if μ = ν then (2 : ℝ) else 0) = 2 * ∑ σ : Fin (2 * n), Q μ σ * Q ν σ := by
      have hcast : (((if μ = ν then (2 : ℝ) else 0 : ℝ) : ℂ)) =
          ((2 * ∑ σ : Fin (2 * n), Q μ σ * Q ν σ : ℝ) : ℂ) := by
        convert hc using 1
        split_ifs <;> simp
      exact Complex.ofReal_injective hcast
    split_ifs at hreal ⊢ <;> linarith
  · rintro ⟨hM_u, Q, hQ, hact⟩
    refine ⟨hM_u, fun μ => ?_⟩
    rw [hact μ, mem_matchgateHierarchy_one_iff]
    refine ⟨fun ν => Q μ ν, ?_, rfl⟩
    have hQQT : Q * Qᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (n := Fin (2 * n)) (R := ℝ)).mp hQ
    have := congr_fun (congr_fun hQQT μ) μ
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using this

/-- Every Gaussian operation `M ∈ 𝒢_n` lies in `ℳ₂`. -/
theorem gaussianGroup_subset_matchgateHierarchy_two (n : ℕ) :
    gaussianGroup n ⊆ matchgateHierarchy n 2 := by
  intro M hM
  rcases mem_gaussianGroup_iff.mp hM with ⟨h, hh, rfl⟩
  rw [mem_matchgateHierarchy_two_iff_orthogonal]
  refine ⟨gaussianOfSkew_mem_unitaryGroup hh, NormedSpace.exp (4 • h),
    (Matrix.mem_specialOrthogonalGroup_iff.mp (exp_four_smul_mem_specialOrthogonalGroup hh)).1,
    gaussianOfSkew_conj_majorana hh⟩

/-- Every level `ℳ_k` with `k ≥ 2` is closed under global phase multiplication `c • M`
(`‖c‖ = 1`). -/
theorem matchgateHierarchy_smul_mem {n k : ℕ} (hk : 2 ≤ k) {c : ℂ} (hc : ‖c‖ = 1)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M ∈ matchgateHierarchy n k) :
    c • M ∈ matchgateHierarchy n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hM ⊢
  refine ⟨?_, fun μ => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.mul_conj', hc,
        Complex.ofReal_one, one_pow, one_smul]
    have hu := Matrix.mem_unitaryGroup_iff.mp hM.1
    rwa [Matrix.star_eq_conjTranspose] at hu
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Complex.star_def, Complex.conj_mul', hc, Complex.ofReal_one, one_pow, one_smul]
    exact hM.2 μ

/-- **Lemma 1** (`lem:c_in_m`, `main.tex:410-423`):
for every integer `k ≥ 1`, the Clifford Hierarchy is contained in the Matchgate Hierarchy:
`𝒞_k ⊆ ℳ_{k+1}`. -/
theorem lemma_cliffordHierarchy_subset_matchgateHierarchy (n : ℕ) :
    ∀ {k : ℕ}, 1 ≤ k → cliffordHierarchy n k ⊆ matchgateHierarchy n (k + 1)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    intro P hP
    rcases (mem_pauliGroupU1_iff_exists_phase_majoranaMonomial P).mp hP with ⟨c, S, hc, rfl⟩
    refine matchgateHierarchy_smul_mem (le_refl 2) hc ?_
    refine ⟨majoranaMonomial_mem_unitaryGroup S, fun μ => ?_⟩
    rw [majoranaMonomial_conj_majorana S μ, mem_matchgateHierarchy_one_iff]
    let s : ℝ := (-1 : ℝ) ^ (S.card - if μ ∈ S then 1 else 0)
    refine ⟨fun ν => if ν = μ then s else 0, ?_, ?_⟩
    · rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp)]
      simp only [↓reduceIte, s, ← pow_mul]
      have hev : Even ((S.card - if μ ∈ S then 1 else 0) * 2) := ⟨_, by ring⟩
      exact hev.neg_one_pow
    · rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp)]
      simp only [↓reduceIte, s]
      push_cast
      rfl
  | k + 2, _ => by
    intro C hC
    refine ⟨hC.1, fun μ => ?_⟩
    have hconj : C * majorana μ * Cᴴ ∈ cliffordHierarchy n (k + 1) :=
      hC.2 (majorana μ) (majorana_mem_pauliGroupU1 μ)
    exact lemma_cliffordHierarchy_subset_matchgateHierarchy n (by omega) hconj

/-- The 2-qubit `SWAP` gate (`main.tex:424`). -/
noncomputable def swapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  fun x y => if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0

/-- `SWAP` is Hermitian. -/
theorem swapGate_isHermitian : Matrix.IsHermitian swapGate := by
  ext x y
  simp only [Matrix.conjTranspose_apply, swapGate]
  split_ifs with h1 h2 h2
  · exact star_one ℂ
  · exact absurd ⟨h1.2.symm, h1.1.symm⟩ h2
  · exact absurd ⟨h2.2.symm, h2.1.symm⟩ h1
  · exact star_zero ℂ

/-- `SWAP` squares to the identity. -/
theorem swapGate_mul_self : swapGate * swapGate = 1 := by
  ext x y
  simp only [Matrix.mul_apply, swapGate, Matrix.one_apply]
  let z0 : Fin 2 → Bool := fun i => if i = 0 then x 1 else x 0
  have hz0 : z0 0 = x 1 := rfl
  have hz1 : z0 1 = x 0 := rfl
  rw [Finset.sum_eq_single z0]
  · have hx0 : x 0 = z0 1 ∧ x 1 = z0 0 := ⟨hz1.symm, hz0.symm⟩
    by_cases hxy : x = y
    · subst hxy
      have hy0 : z0 0 = x 1 ∧ z0 1 = x 0 := ⟨hz0, hz1⟩
      rw [ite_eq_left hx0, ite_eq_left hy0, ite_eq_left rfl, mul_one]
    · have hne : ¬(z0 0 = y 1 ∧ z0 1 = y 0) := by
        rintro ⟨h1, h2⟩
        apply hxy
        funext i; fin_cases i
        · exact hz1.symm.trans h2
        · exact hz0.symm.trans h1
      rw [ite_eq_left hx0, ite_eq_right hne, ite_eq_right hxy, mul_zero]
  · intro z _ hz
    have hnot : ¬(x 0 = z 1 ∧ x 1 = z 0) := by
      rintro ⟨h1, h2⟩
      apply hz
      funext i; fin_cases i
      · exact h2.symm.trans hz0.symm
      · exact h1.symm.trans hz1.symm
    rw [ite_eq_right hnot, zero_mul]
  · intro h; exact absurd (Finset.mem_univ z0) h

/-- `SWAP` is unitary. -/
theorem swapGate_mem_unitaryGroup : swapGate ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, swapGate_isHermitian.eq,
      swapGate_mul_self]

/-- Conjugating a 2-qubit tensor product by `SWAP` swaps the two tensor factors. -/
theorem swapGate_conj_tensorOp (f : Fin 2 → Matrix Bool Bool ℂ) :
    swapGate * tensorOp f * swapGateᴴ =
      tensorOp (fun i : Fin 2 => f (if i = 0 then 1 else 0)) := by
  rw [swapGate_isHermitian.eq]
  ext x y
  simp only [Matrix.mul_apply, swapGate, tensorOp_apply]
  let x' : Fin 2 → Bool := fun i => if i = 0 then x 1 else x 0
  let y' : Fin 2 → Bool := fun i => if i = 0 then y 1 else y 0
  have hx'0 : x' 0 = x 1 := rfl
  have hx'1 : x' 1 = x 0 := rfl
  have hy'0 : y' 0 = y 1 := rfl
  have hy'1 : y' 1 = y 0 := rfl
  rw [Finset.sum_eq_single y']
  · have hy' : y' 0 = y 1 ∧ y' 1 = y 0 := ⟨hy'0, hy'1⟩
    rw [ite_eq_left hy', mul_one]
    rw [Finset.sum_eq_single x']
    · have hx' : x 0 = x' 1 ∧ x 1 = x' 0 := ⟨hx'1.symm, hx'0.symm⟩
      rw [ite_eq_left hx', one_mul, Fin.prod_univ_two, Fin.prod_univ_two, hx'0, hx'1, hy'0, hy'1]
      simp [mul_comm]
    · intro z _ hz
      have hnot : ¬(x 0 = z 1 ∧ x 1 = z 0) := by
        rintro ⟨h1, h2⟩
        apply hz
        funext i; fin_cases i
        · exact h2.symm.trans hx'0.symm
        · exact h1.symm.trans hx'1.symm
      rw [ite_eq_right hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ x') h
  · intro z _ hz
    have hnot : ¬(z 0 = y 1 ∧ z 1 = y 0) := by
      rintro ⟨h1, h2⟩
      apply hz
      funext i; fin_cases i
      · exact h1.trans hy'0.symm
      · exact h2.trans hy'1.symm
    rw [ite_eq_right hnot, mul_zero]
  · intro h; exact absurd (Finset.mem_univ y') h

/-- `SWAP ∈ 𝒞₂` (2-qubit Clifford group). -/
theorem swapGate_mem_cliffordHierarchy_two : swapGate ∈ cliffordHierarchy 2 2 := by
  refine ⟨swapGate_mem_unitaryGroup, ?_⟩
  rintro P ⟨c, f, hc, hf, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, swapGate_conj_tensorOp]
  exact ⟨c, fun i => f (if i = 0 then 1 else 0), hc, fun i => hf _, rfl⟩

/-- Corollary of Lemma 1 (`main.tex:424`): `SWAP ∈ ℳ₃`. -/
theorem swapGate_mem_matchgateHierarchy_three : swapGate ∈ matchgateHierarchy 2 3 :=
  lemma_cliffordHierarchy_subset_matchgateHierarchy 2 (by omega) swapGate_mem_cliffordHierarchy_two

/-- `SWAP ∉ ℳ₂` (`main.tex:425`), witnessing strict containment `ℳ₂ ⊊ ℳ₃`. -/
theorem swapGate_not_mem_matchgateHierarchy_two : swapGate ∉ matchgateHierarchy 2 2 := by
  intro hM
  let m0 : Fin (2 * 2) := ⟨0, by omega⟩
  let m1 : Fin (2 * 2) := ⟨1, by omega⟩
  let m2 : Fin (2 * 2) := ⟨2, by omega⟩
  have h0 : swapGate * majorana m0 * swapGateᴴ ∈ matchgateHierarchy 2 1 := hM.2 m0
  rcases h0 with ⟨_, a, ha⟩
  have htr0 : ∀ ν : Fin (2 * 2),
      Matrix.trace (majorana ν * (swapGate * majorana m0 * swapGateᴴ)) = 0 := by
    have hswap0 : swapGate * majorana m0 * swapGateᴴ = qubitX (1 : Fin 2) := by
      rw [show m0 = ⟨2 * (0 : Fin 2).val, by omega⟩ from rfl, majorana_even_eq,
          swapGate_conj_tensorOp, qubitX_eq_tensorOp]
      congr 1; funext i; fin_cases i <;> simp
    rw [hswap0]
    intro ν
    have hq1 : qubitX (1 : Fin 2) =
        (-Complex.I) • (majorana m0 * majorana m1 * majorana m2) := by
      have hp := majorana_pair_mul (0 : Fin 2)
      change majorana m0 * majorana m1 = Complex.I • qubitZ (0 : Fin 2) at hp
      rw [hp, Matrix.smul_mul, smul_smul,
          show (-Complex.I) * Complex.I = 1 by simp [Complex.I_mul_I], one_smul]
      have h2 := prod_pauliZ_lt_mul_majorana_even (1 : Fin 2)
      have hz0 : qubitZ (0 : Fin 2) =
          tensorOp (fun j : Fin 2 => if j.val < (1 : Fin 2).val then pauliZ else 1) := by
        rw [qubitZ_eq_tensorOp]
        congr 1; funext i; fin_cases i <;> simp
      rw [hz0]
      exact h2.symm
    rw [hq1, Matrix.mul_smul, Matrix.trace_smul]
    have hprod : majorana m0 * majorana m1 * majorana m2 =
        majoranaMonomial ({m0, m1, m2} : Finset (Fin (2 * 2))) := by
      have hsort : ({m0, m1, m2} : Finset (Fin (2 * 2))).sort (· ≤ ·) = [m0, m1, m2] := by
        have hperm : List.Perm (({m0, m1, m2} : Finset (Fin (2 * 2))).sort (· ≤ ·))
            [m0, m1, m2] := by
          refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)).mpr fun x => ?_
          fin_cases x <;> simp [m0, m1, m2]
        exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (Finset.pairwise_sort _ _)
          (by decide)
      rw [majoranaMonomial_eq_listProd, hsort, majoranaListProd_cons, majoranaListProd_cons,
          majoranaListProd_cons, majoranaListProd_nil, mul_one, Matrix.mul_assoc]
    rw [hprod, ← majoranaMonomial_singleton ν]
    rcases exists_sign_majoranaMonomial_mul {ν} ({m0, m1, m2} : Finset (Fin (2 * 2)))
      with ⟨s, _, hmul⟩
    rw [hmul, Matrix.trace_smul, trace_majoranaMonomial]
    have hne : symmDiff ({ν} : Finset (Fin (2 * 2))) {m0, m1, m2} ≠ ∅ := by
      intro hemp
      have heq : ({ν} : Finset (Fin (2 * 2))) = {m0, m1, m2} := symmDiff_eq_bot.mp hemp
      have hcard := congr_arg Finset.card heq
      norm_num [m0, m1, m2] at hcard
    simp [hne]
  have ha0 : ∀ ν : Fin (2 * 2), a ν = 0 := by
    intro ν
    have h := htr0 ν
    rw [ha, Finset.mul_sum, Matrix.trace_sum] at h
    have hsum : ∑ μ : Fin (2 * 2), Matrix.trace (majorana ν * ((a μ : ℂ) • majorana μ)) =
        (a ν : ℂ) * (2 ^ 2 : ℂ) := by
      rw [Finset.sum_eq_single ν]
      · rw [Matrix.mul_smul, Matrix.trace_smul, ← hermMajorana_singleton ν, trace_hermMajorana_mul]
        simp
      · intro μ _ hμ
        rw [Matrix.mul_smul, Matrix.trace_smul, ← hermMajorana_singleton ν,
            ← hermMajorana_singleton μ, trace_hermMajorana_mul]
        simp [Ne.symm hμ]
      · intro h'; exact absurd (Finset.mem_univ ν) h'
    rw [hsum] at h
    have hca : (a ν : ℂ) = 0 := (mul_eq_zero.mp h).resolve_right (by norm_num)
    exact Complex.ofReal_injective (by simpa using hca)
  have hzero : swapGate * majorana m0 * swapGateᴴ = 0 := by
    rw [ha]
    exact Finset.sum_eq_zero fun ν _ => by simp [ha0 ν]
  have hu : (swapGate * majorana m0 * swapGateᴴ) *
      (swapGate * majorana m0 * swapGateᴴ)ᴴ = 1 := by
    have h' := Matrix.mem_unitaryGroup_iff.mp (hM.2 m0).1
    rwa [Matrix.star_eq_conjTranspose] at h'
  rw [hzero, Matrix.zero_mul] at hu
  have h01 := congr_fun (congr_fun hu (fun _ => false)) (fun _ => false)
  simp at h01

end Papers.arxiv_2407_12649
