module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Richter, Abhishek Y. Dubey, Axel
   Plinge, Christopher Mutschler, Daniel D. Scherer, Michael J. Hartmann, "Quantum Wasserstein
   Compilation: Unitary Compilation using the Quantum Earth Mover's Distance", arXiv:2409.05849,
   https://arxiv.org/abs/2409.05849. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05849.WassersteinDuality
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Pauli Basis and `k`-Local Quantum Wasserstein Distance (`eq:hamiltonian`, `eq:k-local-EM`)

This module formalizes the Pauli observable expansion and the `k`-local quantum Wasserstein
distance `W₁^{(k)}` from Section 4.2 (`main.tex:413-427`) of arXiv:2409.05849:

- **Pauli basis (`eq:hamiltonian`, `main.tex:413-417`)**: Hermiticity, unitarity, trace
  orthogonality (`trace_pauliString_mul`), exact cardinalities `card_pauliString` (`4^n`) and
  `card_kLocalPauli` (`∑_{j ≤ min k n} C(n, j) 3^j`), and completeness over all `n`-qubit
  Hermitian observables (`exists_pauliHamiltonian_eq_of_isHermitian`).
- **`k`-local quantum Wasserstein distance `W₁^{(k)}` (`eq:k-local-EM`, `main.tex:418-421`)**:
  operator-norm bound `‖H‖ ≤ n ‖H‖_L` for traceless Hermitian `H`, compactness of the traceless
  unit Lipschitz balls (`isCompact_kLocal_traceless_unit_ball`,
  `isCompact_herm_traceless_unit_ball`), attainment (`isGreatest_kLocalW1Dist_traceless`,
  `isGreatest_kLocalW1Dist`), monotonicity, exactness for `k ≥ n`
  (`kLocalW1Dist_eq_quantumW1Dist_of_le`), and the source discrepancy witness for `main.tex:420`
  (`not_isGreatest_kLocalW1Dist_strict`, `exists_not_isGreatest_kLocalW1Dist_strict`,
  `sSup_kLocalW1Dist_strict_eq`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

namespace Papers.arxiv_2409_05849

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-! ### Part 1: Pauli strings, basis completeness, and counting (`eq:hamiltonian`) -/

/-- Every `n`-qubit Pauli string `pauliString P` is Hermitian. -/
theorem pauliString_isHermitian {n : ℕ} (P : Fin n → PauliLetter) :
    (pauliString P).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply, pauliString_apply, pauliString_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj := congrFun (congrFun (pauliMatrix_isHermitian (P j)).eq (x j)) (y j)
  simpa [Matrix.conjTranspose_apply] using hj

/-- Every `n`-qubit Pauli string squares to the identity matrix. -/
theorem pauliString_mul_self {n : ℕ} (P : Fin n → PauliLetter) :
    pauliString P * pauliString P = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hprod : ∑ z : QubitIndex n, pauliString P x z * pauliString P z y =
      ∏ j : Fin n, ∑ b : Bool, pauliMatrix (P j) (x j) b * pauliMatrix (P j) b (y j) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [pauliString_apply, ← Finset.prod_mul_distrib]
  rw [hprod]
  have h1 : ∀ j : Fin n,
      (∑ b : Bool, pauliMatrix (P j) (x j) b * pauliMatrix (P j) b (y j)) =
        if x j = y j then (1 : ℂ) else 0 := by
    intro j
    have hj := congrFun (congrFun (pauliMatrix_mul_self (P j)) (x j)) (y j)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hj
  simp_rw [h1]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ j : Fin n, x j ≠ y j := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Every `n`-qubit Pauli string is unitary. -/
theorem pauliString_mem_unitaryGroup {n : ℕ} (P : Fin n → PauliLetter) :
    pauliString P ∈ Matrix.unitaryGroup (QubitIndex n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (pauliString_isHermitian P).eq]
  exact pauliString_mul_self P

/-- Every `n`-qubit Pauli string has Euclidean operator norm at most `1`. -/
theorem l2_opNorm_pauliString_le_one {n : ℕ} (P : Fin n → PauliLetter) :
    ‖pauliString P‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  let U : Matrix.unitaryGroup (QubitIndex n) ℂ := ⟨pauliString P, pauliString_mem_unitaryGroup P⟩
  exact le_of_eq (norm_applyUnitary U v)

/-- Trace orthogonality of `n`-qubit Pauli strings:
`Tr(H_P H_Q) = 2^n` if `P = Q`, and `0` otherwise. -/
theorem trace_pauliString_mul {n : ℕ} (P Q : Fin n → PauliLetter) :
    (pauliString P * pauliString Q).trace = if P = Q then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hprod : ∑ x : QubitIndex n, ∑ y : QubitIndex n,
        pauliString P x y * pauliString Q y x =
      ∏ j : Fin n, (pauliMatrix (P j) * pauliMatrix (Q j)).trace := by
    have h1 : ∀ j : Fin n, (pauliMatrix (P j) * pauliMatrix (Q j)).trace =
        ∑ p : Bool × Bool, pauliMatrix (P j) p.1 p.2 * pauliMatrix (Q j) p.2 p.1 := by
      intro j
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [h1]
    rw [Fintype.prod_sum]
    let e : (Fin n → Bool × Bool) ≃ QubitIndex n × QubitIndex n :=
      { toFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
        invFun := fun p j ↦ (p.1 j, p.2 j)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [pauliString_apply, ← Finset.prod_mul_distrib, e, Equiv.coe_fn_symm_mk]
  rw [hprod]
  simp_rw [trace_pauliMatrix_mul]
  by_cases hPQ : P = Q
  · subst hPQ; simp
  · simp only [hPQ, ↓reduceIte]
    have hex : ∃ j : Fin n, P j ≠ Q j := by
      by_contra h
      push Not at h
      exact hPQ (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- The all-identity Pauli string equals the identity matrix. -/
theorem pauliString_const_I {n : ℕ} :
    pauliString (fun _ : Fin n ↦ PauliLetter.I) = 1 := by
  ext x y
  rw [pauliString_apply, Matrix.one_apply]
  simp_rw [pauliMatrix_I, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ j : Fin n, x j ≠ y j := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Every real-weighted Pauli Hamiltonian is Hermitian. -/
theorem pauliHamiltonian_isHermitian {n : ℕ} (w : (Fin n → PauliLetter) → ℝ) :
    (pauliHamiltonian w).IsHermitian := by
  rw [pauliHamiltonian_eq]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Matrix.conjTranspose_smul, (pauliString_isHermitian P).eq, Complex.star_def,
    Complex.conj_ofReal]

/-- Trace of a Pauli Hamiltonian: `Tr(∑_P w_P H_P) = 2^n w_{I⋯I}`. -/
theorem trace_pauliHamiltonian_eq {n : ℕ} (w : (Fin n → PauliLetter) → ℝ) :
    (pauliHamiltonian w).trace = (2 : ℂ) ^ n * (w (fun _ ↦ .I) : ℂ) := by
  rw [pauliHamiltonian_eq, Matrix.trace_sum]
  rw [Finset.sum_eq_single (fun _ : Fin n ↦ PauliLetter.I)]
  · rw [Matrix.trace_smul, pauliString_const_I, Matrix.trace_one, smul_eq_mul, card_qubitIndex]
    push_cast; ring
  · intro P _ hP
    rw [Matrix.trace_smul, smul_eq_mul]
    have htr : (pauliString P).trace = 0 := by
      have h := trace_pauliString_mul P (fun _ ↦ .I)
      rw [pauliString_const_I, Matrix.mul_one] at h
      simpa [hP] using h
    rw [htr, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Total number of `n`-qubit Pauli strings is `4^n` (`main.tex:417`). -/
theorem card_pauliString (n : ℕ) :
    Fintype.card (Fin n → PauliLetter) = 4 ^ n := by
  have h4 : Fintype.card PauliLetter = 4 := by decide
  rw [Fintype.card_fun, h4, Fintype.card_fin]

/-- Exact count of `k`-local `n`-qubit Pauli strings (`main.tex:417`):
`#{P : pauliWeight P ≤ k} = ∑_{j = 0}^{min k n} C(n, j) 3^j`. -/
theorem card_kLocalPauli (n k : ℕ) :
    (Finset.univ.filter fun P : Fin n → PauliLetter ↦ pauliWeight P ≤ k).card =
      ∑ j ∈ Finset.range (min k n + 1), n.choose j * 3 ^ j := by
  have hfiber : (Finset.univ.filter fun P : Fin n → PauliLetter ↦ pauliWeight P ≤ k).card =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k),
        (Finset.univ.filter fun P : Fin n → PauliLetter ↦ pauliSupport P = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext P
      simp [pauliWeight_eq_card]
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro P h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have hcard_S : ∀ S : Finset (Fin n),
      (Finset.univ.filter fun P : Fin n → PauliLetter ↦ pauliSupport P = S).card = 3 ^ S.card := by
    intro S
    let toNonI : Fin 3 → PauliLetter := fun t ↦
      match t.1 with
      | 0 => .X
      | 1 => .Y
      | _ => .Z
    let fromNonI : PauliLetter → Fin 3 := fun p ↦
      match p with
      | .X => 0
      | .Y => 1
      | .Z => 2
      | .I => 0
    have hto_ne : ∀ t : Fin 3, toNonI t ≠ .I := by intro t; fin_cases t <;> decide
    have hleft : ∀ t : Fin 3, fromNonI (toNonI t) = t := by intro t; fin_cases t <;> decide
    have hright : ∀ p : PauliLetter, p ≠ .I → toNonI (fromNonI p) = p := by
      intro p hp; cases p <;> simp_all [toNonI, fromNonI]
    let e : {P : Fin n → PauliLetter // pauliSupport P = S} ≃ (S → Fin 3) :=
      { toFun := fun P j ↦ fromNonI (P.1 j.1)
        invFun := fun f ↦ ⟨fun j ↦ if h : j ∈ S then toNonI (f ⟨j, h⟩) else .I, by
          ext j
          rw [mem_pauliSupport]
          by_cases hj : j ∈ S
          · simp [hj, hto_ne]
          · simp [hj]⟩
        left_inv := fun ⟨P, hP⟩ ↦ by
          apply Subtype.ext
          funext j
          by_cases hj : j ∈ S
          · have hPj : P j ≠ .I := by rw [← mem_pauliSupport, hP]; exact hj
            simp [hj, hright (P j) hPj]
          · have hPj : P j = .I := by
              by_contra hne
              exact hj (hP ▸ mem_pauliSupport.mpr hne)
            simp [hj, hPj]
        right_inv := fun f ↦ by
          funext ⟨j, hj⟩
          simp [hj, hleft] }
    have hcoe : Fintype.card {P : Fin n → PauliLetter // pauliSupport P = S} =
        (Finset.univ.filter fun P : Fin n → PauliLetter ↦ pauliSupport P = S).card := by
      rw [Fintype.card_subtype]
    rw [← hcoe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [hfiber]
  simp_rw [hcard_S]
  have hsplit : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ k) =
      (Finset.range (min k n + 1)).biUnion fun j ↦ Finset.powersetCard j Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle
      have hcard_le : S.card ≤ n := by simpa using Finset.card_le_univ S
      exact ⟨S.card, by omega, rfl⟩
    · rintro ⟨j, hj, hSc⟩
      omega
  rw [hsplit, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), 3 ^ S.card =
        ∑ _S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), 3 ^ j := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

private theorem sum_pauliMatrix_mul_eq (a b c d : Bool) :
    ∑ p : PauliLetter, pauliMatrix p a b * pauliMatrix p c d =
      if a = d ∧ b = c then (2 : ℂ) else 0 := by
  have huniv : (Finset.univ : Finset PauliLetter) = {.I, .X, .Y, .Z} := by decide
  rw [huniv]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [pauliMatrix_I, pauliMatrix_X, pauliMatrix_Y, pauliMatrix_Z,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, pauliY_apply] <;>
    ring

/-- **Completeness of the `n`-qubit Pauli basis**: every Hermitian `n`-qubit observable `H`
is a real linear combination `pauliHamiltonian w` of Pauli strings. -/
theorem exists_pauliHamiltonian_eq_of_isHermitian {n : ℕ} {H : QubitMatrix n}
    (hH : H.IsHermitian) :
    ∃ w : (Fin n → PauliLetter) → ℝ, H = pauliHamiltonian w := by
  let w : (Fin n → PauliLetter) → ℝ := fun P ↦
    ((2 : ℝ) ^ n)⁻¹ * (H * pauliString P).trace.re
  refine ⟨w, ?_⟩
  have hreal : ∀ P : Fin n → PauliLetter,
      ((H * pauliString P).trace.re : ℂ) = (H * pauliString P).trace := by
    intro P
    have hconj : star (H * pauliString P).trace = (H * pauliString P).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        hH.eq, (pauliString_isHermitian P).eq, Matrix.trace_mul_comm]
    exact Complex.ext rfl (by
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢
      linarith)
  have hsum_pauli : ∀ a b c d : QubitIndex n,
      ∑ P : Fin n → PauliLetter, pauliString P a b * pauliString P c d =
        if a = d ∧ b = c then (2 : ℂ) ^ n else 0 := by
    intro a b c d
    have hprod : ∑ P : Fin n → PauliLetter, pauliString P a b * pauliString P c d =
        ∏ j : Fin n, ∑ p : PauliLetter, pauliMatrix p (a j) (b j) * pauliMatrix p (c j) (d j) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      simp only [pauliString_apply, ← Finset.prod_mul_distrib]
    rw [hprod]
    simp_rw [sum_pauliMatrix_mul_eq]
    by_cases h : a = d ∧ b = c
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ j : Fin n, ¬ (a j = d j ∧ b j = c j) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
      obtain ⟨j₀, hj₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  ext x y
  rw [pauliHamiltonian_eq]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, w, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat, hreal, mul_assoc]
  rw [← Finset.mul_sum]
  have hinner : ∑ P : Fin n → PauliLetter, (H * pauliString P).trace * pauliString P x y =
      (2 : ℂ) ^ n * H x y := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    calc ∑ P : Fin n → PauliLetter,
          (∑ a : QubitIndex n, ∑ b : QubitIndex n, H a b * pauliString P b a) *
            pauliString P x y
        = ∑ a : QubitIndex n, ∑ b : QubitIndex n,
            H a b * ∑ P : Fin n → PauliLetter, pauliString P b a * pauliString P x y := by
          have h1 : ∀ P : Fin n → PauliLetter,
              (∑ a : QubitIndex n, ∑ b : QubitIndex n, H a b * pauliString P b a) *
                pauliString P x y =
              ∑ a : QubitIndex n, ∑ b : QubitIndex n,
                H a b * (pauliString P b a * pauliString P x y) := by
            intro P
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = ∑ a : QubitIndex n, ∑ b : QubitIndex n,
            H a b * (if b = y ∧ a = x then (2 : ℂ) ^ n else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hsum_pauli]
      _ = (2 : ℂ) ^ n * H x y := by
          rw [Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single y]
            · simp [mul_comm]
            · intro b _ hb; simp [hb]
            · intro hy; exact absurd (Finset.mem_univ y) hy
          · intro a _ ha
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [ha]
          · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hinner, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Every `k`-local observable is Hermitian. -/
theorem isKLocalObservable_isHermitian {n k : ℕ} {H : QubitMatrix n}
    (hH : IsKLocalObservable k H) : H.IsHermitian := by
  obtain ⟨w, -, rfl⟩ := isKLocalObservable_iff.mp hH
  exact pauliHamiltonian_isHermitian w

/-- `0` is a `k`-local observable. -/
theorem isKLocalObservable_zero {n k : ℕ} : IsKLocalObservable k (0 : QubitMatrix n) := by
  refine isKLocalObservable_iff.mpr ⟨0, fun _ _ ↦ rfl, ?_⟩
  rw [pauliHamiltonian_eq]
  simp

/-- `k`-local observables are closed under addition. -/
theorem isKLocalObservable_add {n k : ℕ} {H₁ H₂ : QubitMatrix n}
    (h₁ : IsKLocalObservable k H₁) (h₂ : IsKLocalObservable k H₂) :
    IsKLocalObservable k (H₁ + H₂) := by
  obtain ⟨w₁, hw₁, rfl⟩ := isKLocalObservable_iff.mp h₁
  obtain ⟨w₂, hw₂, rfl⟩ := isKLocalObservable_iff.mp h₂
  refine isKLocalObservable_iff.mpr ⟨w₁ + w₂, fun P hP ↦ ?_, ?_⟩
  · simp [hw₁ P hP, hw₂ P hP]
  · simp only [pauliHamiltonian_eq, Pi.add_apply, Complex.ofReal_add, add_smul,
      Finset.sum_add_distrib]

/-- `k`-local observables are closed under real scalar multiplication. -/
theorem isKLocalObservable_smul {n k : ℕ} (r : ℝ) {H : QubitMatrix n}
    (hH : IsKLocalObservable k H) : IsKLocalObservable k ((r : ℂ) • H) := by
  obtain ⟨w, hw, rfl⟩ := isKLocalObservable_iff.mp hH
  refine isKLocalObservable_iff.mpr ⟨fun P ↦ r * w P, fun P hP ↦ by simp [hw P hP], ?_⟩
  simp only [pauliHamiltonian_eq, Complex.ofReal_mul, Finset.smul_sum, smul_smul]

/-- Real multiples of the identity are `k`-local observables for every `k`. -/
theorem isKLocalObservable_const_one {n k : ℕ} (c : ℝ) :
    IsKLocalObservable k ((c : ℂ) • (1 : QubitMatrix n)) := by
  refine isKLocalObservable_iff.mpr
    ⟨fun P ↦ if P = (fun _ ↦ .I) then c else 0, fun P hP ↦ ?_, ?_⟩
  · have hne : P ≠ (fun _ ↦ .I) := by
      rintro rfl
      have h0 : pauliWeight (fun _ : Fin n ↦ PauliLetter.I) = 0 := by
        rw [pauliWeight_eq_card]
        have : pauliSupport (fun _ : Fin n ↦ PauliLetter.I) = ∅ := by
          ext j; simp [mem_pauliSupport]
        rw [this, Finset.card_empty]
      omega
    simp [hne]
  · rw [pauliHamiltonian_eq, Finset.sum_eq_single (fun _ : Fin n ↦ PauliLetter.I)]
    · simp [pauliString_const_I]
    · intro P _ hP; simp [hP]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Monotonicity of `IsKLocalObservable` in the locality bound `k`. -/
theorem isKLocalObservable_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {H : QubitMatrix n}
    (hH : IsKLocalObservable k₁ H) : IsKLocalObservable k₂ H := by
  obtain ⟨w, hw, rfl⟩ := isKLocalObservable_iff.mp hH
  exact isKLocalObservable_iff.mpr ⟨w, fun P hP ↦ hw P (lt_of_le_of_lt hk hP), rfl⟩

/-- When `n ≤ k`, every `n`-qubit Hermitian observable is `k`-local. -/
theorem isKLocalObservable_of_le {n k : ℕ} (hk : n ≤ k) {H : QubitMatrix n}
    (hH : H.IsHermitian) : IsKLocalObservable k H := by
  obtain ⟨w, rfl⟩ := exists_pauliHamiltonian_eq_of_isHermitian hH
  refine isKLocalObservable_iff.mpr ⟨w, fun P hP ↦ ?_, rfl⟩
  exfalso
  have hle : pauliWeight P ≤ n := by
    rw [pauliWeight_eq_card]
    simpa using Finset.card_le_univ (pauliSupport P)
  omega

/-! ### Part 2: Lipschitz continuity, compactness of unit balls, and `kLocalW1Dist` -/

/-- `qubitLipschitz i` is invariant under negation. -/
theorem qubitLipschitz_neg {n : ℕ} (i : Fin n) (H : QubitMatrix n) :
    qubitLipschitz i (-H) = qubitLipschitz i H := by
  apply le_antisymm
  · refine le_qubitLipschitz i H fun K hK ↦ ?_
    have hnegK : (-K).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hK.eq]
    have h1 := qubitLipschitz_le i (-H) hnegK
    have hten : tensorIdentityQubit i (-K) = -tensorIdentityQubit i K := by
      ext x y; simp [tensorIdentityQubit_apply]
    have hnorm : ‖-H - tensorIdentityQubit i (-K)‖ = ‖H - tensorIdentityQubit i K‖ := by
      rw [hten, show -H - -tensorIdentityQubit i K = -(H - tensorIdentityQubit i K) by abel,
        norm_neg]
    rwa [hnorm] at h1
  · refine le_qubitLipschitz i (-H) fun K hK ↦ ?_
    have hnegK : (-K).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hK.eq]
    have h1 := qubitLipschitz_le i H hnegK
    have hten : tensorIdentityQubit i (-K) = -tensorIdentityQubit i K := by
      ext x y; simp [tensorIdentityQubit_apply]
    have hnorm : ‖H - tensorIdentityQubit i (-K)‖ = ‖-H - tensorIdentityQubit i K‖ := by
      rw [hten, show H - -tensorIdentityQubit i K = -(-H - tensorIdentityQubit i K) by abel,
        norm_neg]
    rwa [hnorm] at h1

/-- `qubitLipschitz i` is homogeneous under real scalar multiplication. -/
theorem qubitLipschitz_smul {n : ℕ} (i : Fin n) (r : ℝ) (H : QubitMatrix n) :
    qubitLipschitz i ((r : ℂ) • H) = |r| * qubitLipschitz i H := by
  by_cases hr : r = 0
  · subst hr
    simp only [Complex.ofReal_zero, zero_smul, abs_zero, zero_mul]
    apply le_antisymm
    · have h0 := qubitLipschitz_le i (0 : QubitMatrix n) (K := 0) Matrix.isHermitian_zero
      have hten : tensorIdentityQubit i (0 : Matrix ({j : Fin n // j ≠ i} → Bool) _ ℂ) = 0 := by
        ext x y; simp [tensorIdentityQubit_apply]
      rw [hten, sub_zero, norm_zero, mul_zero] at h0
      exact h0
    · exact qubitLipschitz_nonneg i 0
  · have habs_pos : 0 < |r| := abs_pos.mpr hr
    have hstep : ∀ (a : ℝ) (M : QubitMatrix n), a ≠ 0 →
        qubitLipschitz i ((a : ℂ) • M) ≤ |a| * qubitLipschitz i M := by
      intro a M ha
      have ha_pos : 0 < |a| := abs_pos.mpr ha
      have hdiv : qubitLipschitz i ((a : ℂ) • M) / |a| ≤ qubitLipschitz i M := by
        refine le_qubitLipschitz i M fun K hK ↦ ?_
        have haK : ((a : ℂ) • K).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hK.eq, Complex.star_def,
            Complex.conj_ofReal]
        have h1 := qubitLipschitz_le i ((a : ℂ) • M) haK
        have hten : tensorIdentityQubit i ((a : ℂ) • K) = (a : ℂ) • tensorIdentityQubit i K := by
          ext x y; simp [tensorIdentityQubit_apply]
        rw [hten, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
        rw [div_le_iff₀ ha_pos]
        linarith
      exact ((div_le_iff₀ ha_pos).mp hdiv).trans_eq (mul_comm _ _)
    apply le_antisymm (hstep r H hr)
    have hback := hstep r⁻¹ ((r : ℂ) • H) (inv_ne_zero hr)
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr, Complex.ofReal_one, one_smul,
      abs_inv] at hback
    have := mul_le_mul_of_nonneg_left hback habs_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ habs_pos.ne', one_mul] at this

/-- `qubitLipschitz i` is subadditive. -/
theorem qubitLipschitz_add_le {n : ℕ} (i : Fin n) (A B : QubitMatrix n) :
    qubitLipschitz i (A + B) ≤ qubitLipschitz i A + qubitLipschitz i B := by
  have h1 : qubitLipschitz i (A + B) - qubitLipschitz i B ≤ qubitLipschitz i A := by
    refine le_qubitLipschitz i A fun K₁ hK₁ ↦ ?_
    have h2 : qubitLipschitz i (A + B) - 2 * ‖A - tensorIdentityQubit i K₁‖ ≤
        qubitLipschitz i B := by
      refine le_qubitLipschitz i B fun K₂ hK₂ ↦ ?_
      have hle := qubitLipschitz_le i (A + B) (hK₁.add hK₂)
      have hten : tensorIdentityQubit i (K₁ + K₂) =
          tensorIdentityQubit i K₁ + tensorIdentityQubit i K₂ := tensorIdentityQubit_add i K₁ K₂
      have hsplit : A + B - (tensorIdentityQubit i K₁ + tensorIdentityQubit i K₂) =
          (A - tensorIdentityQubit i K₁) + (B - tensorIdentityQubit i K₂) := by abel
      rw [hten, hsplit] at hle
      have htri := norm_add_le (A - tensorIdentityQubit i K₁) (B - tensorIdentityQubit i K₂)
      linarith
    linarith
  linarith

/-- `qubitLipschitz i` is `2`-Lipschitz with respect to the Euclidean operator norm. -/
theorem abs_qubitLipschitz_sub_le {n : ℕ} (i : Fin n) (A B : QubitMatrix n) :
    |qubitLipschitz i A - qubitLipschitz i B| ≤ 2 * ‖A - B‖ := by
  have hle_two : ∀ M : QubitMatrix n, qubitLipschitz i M ≤ 2 * ‖M‖ := by
    intro M
    have h0 := qubitLipschitz_le i M (K := 0) Matrix.isHermitian_zero
    have hten : tensorIdentityQubit i (0 : Matrix ({j : Fin n // j ≠ i} → Bool) _ ℂ) = 0 := by
      ext x y; simp [tensorIdentityQubit_apply]
    rwa [hten, sub_zero] at h0
  have hpos : qubitLipschitz i A - qubitLipschitz i B ≤ 2 * ‖A - B‖ := by
    have hadd := qubitLipschitz_add_le i (A - B) B
    rw [sub_add_cancel] at hadd
    linarith [hle_two (A - B)]
  have hneg : qubitLipschitz i B - qubitLipschitz i A ≤ 2 * ‖A - B‖ := by
    have hadd := qubitLipschitz_add_le i (B - A) A
    rw [sub_add_cancel] at hadd
    have hnorm : ‖B - A‖ = ‖A - B‖ := norm_sub_rev B A
    linarith [hle_two (B - A)]
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- `quantumLipschitzNorm` is `2`-Lipschitz with respect to the Euclidean operator norm. -/
theorem abs_quantumLipschitzNorm_sub_le {n : ℕ} (A B : QubitMatrix n) :
    |quantumLipschitzNorm A - quantumLipschitzNorm B| ≤ 2 * ‖A - B‖ := by
  have hdir : ∀ X Y : QubitMatrix n,
      quantumLipschitzNorm X - quantumLipschitzNorm Y ≤ 2 * ‖X - Y‖ := by
    intro X Y
    have hle : quantumLipschitzNorm X ≤ quantumLipschitzNorm Y + 2 * ‖X - Y‖ := by
      rw [quantumLipschitzNorm_le_iff X
        (add_nonneg (quantumLipschitzNorm_nonneg Y) (by positivity))]
      intro i
      have hi := (abs_le.mp (abs_qubitLipschitz_sub_le i X Y)).2
      linarith [qubitLipschitz_le_quantumLipschitzNorm i Y]
    linarith
  exact abs_le.mpr ⟨by
    have h := hdir B A
    rw [norm_sub_rev] at h
    linarith, hdir A B⟩

/-- `quantumLipschitzNorm` is continuous on `QubitMatrix n`. -/
theorem continuous_quantumLipschitzNorm {n : ℕ} :
    Continuous (quantumLipschitzNorm (n := n)) := by
  rw [Metric.continuous_iff]
  intro A ε hε
  refine ⟨ε / 3, by positivity, fun B hB ↦ ?_⟩
  rw [Real.dist_eq]
  have hdist : ‖B - A‖ < ε / 3 := by simpa [dist_eq_norm] using hB
  calc |quantumLipschitzNorm B - quantumLipschitzNorm A|
      ≤ 2 * ‖B - A‖ := abs_quantumLipschitzNorm_sub_le B A
    _ ≤ 3 * ‖B - A‖ := by linarith [norm_nonneg (B - A)]
    _ < 3 * (ε / 3) := by linarith
    _ = ε := by ring

/-- `quantumLipschitzNorm` is invariant under negation. -/
theorem quantumLipschitzNorm_neg {n : ℕ} (H : QubitMatrix n) :
    quantumLipschitzNorm (-H) = quantumLipschitzNorm H := by
  apply le_antisymm
  · rw [quantumLipschitzNorm_le_iff (-H) (quantumLipschitzNorm_nonneg H)]
    intro i; rw [qubitLipschitz_neg]; exact qubitLipschitz_le_quantumLipschitzNorm i H
  · rw [quantumLipschitzNorm_le_iff H (quantumLipschitzNorm_nonneg (-H))]
    intro i; rw [← qubitLipschitz_neg]; exact qubitLipschitz_le_quantumLipschitzNorm i (-H)

/-- `quantumLipschitzNorm` is homogeneous under real scalar multiplication. -/
theorem quantumLipschitzNorm_smul {n : ℕ} (r : ℝ) (H : QubitMatrix n) :
    quantumLipschitzNorm ((r : ℂ) • H) = |r| * quantumLipschitzNorm H := by
  apply le_antisymm
  · rw [quantumLipschitzNorm_le_iff _ (mul_nonneg (abs_nonneg r) (quantumLipschitzNorm_nonneg H))]
    intro i
    rw [qubitLipschitz_smul]
    exact mul_le_mul_of_nonneg_left (qubitLipschitz_le_quantumLipschitzNorm i H) (abs_nonneg r)
  · by_cases hr : r = 0
    · subst hr; simp [quantumLipschitzNorm_nonneg]
    · have habs : 0 < |r| := abs_pos.mpr hr
      rw [← le_div_iff₀' habs]
      rw [quantumLipschitzNorm_le_iff H (div_nonneg (quantumLipschitzNorm_nonneg _) habs.le)]
      intro i
      rw [le_div_iff₀' habs, ← qubitLipschitz_smul]
      exact qubitLipschitz_le_quantumLipschitzNorm i ((r : ℂ) • H)

/-- Adding a real multiple of the identity does not change `quantumLipschitzNorm`. -/
theorem quantumLipschitzNorm_add_const_one {n : ℕ} (H : QubitMatrix n) (c : ℝ) :
    quantumLipschitzNorm (H + (c : ℂ) • 1) = quantumLipschitzNorm H := by
  have hq : ∀ i : Fin n, qubitLipschitz i (H + (c : ℂ) • 1) = qubitLipschitz i H := by
    intro i
    have hten : tensorIdentityQubit i ((c : ℂ) • (1 : Matrix ({j : Fin n // j ≠ i} → Bool) _ ℂ)) =
        (c : ℂ) • (1 : QubitMatrix n) := by
      ext x y
      simp only [tensorIdentityQubit_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hnot : ¬ (x i = y i ∧ (fun j : {j : Fin n // j ≠ i} ↦ x j.1) =
            (fun j : {j : Fin n // j ≠ i} ↦ y j.1)) := by
          rintro ⟨hi, hrest⟩
          apply hxy
          funext j
          by_cases hj : j = i
          · subst hj; exact hi
          · exact congrFun hrest ⟨j, hj⟩
        by_cases hxi : x i = y i
        · have hne : (fun j : {j : Fin n // j ≠ i} ↦ x j.1) ≠
              (fun j : {j : Fin n // j ≠ i} ↦ y j.1) := fun h ↦ hnot ⟨hxi, h⟩
          simp [hxy, hxi, hne]
        · simp [hxy, hxi]
    have h0 : qubitLipschitz i ((c : ℂ) • (1 : QubitMatrix n)) = 0 := by
      apply le_antisymm
      · have hcK : ((c : ℂ) • (1 : Matrix ({j : Fin n // j ≠ i} → Bool) _ ℂ)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
            Complex.star_def, Complex.conj_ofReal]
        have hle := qubitLipschitz_le i ((c : ℂ) • (1 : QubitMatrix n)) hcK
        rw [hten, sub_self, norm_zero, mul_zero] at hle
        exact hle
      · exact qubitLipschitz_nonneg i _
    have hneg0 : qubitLipschitz i ((-c : ℂ) • (1 : QubitMatrix n)) = 0 := by
      have heq : ((-c : ℂ) • (1 : QubitMatrix n)) = -((c : ℂ) • (1 : QubitMatrix n)) := by
        ext x y; simp
      rw [heq, qubitLipschitz_neg, h0]
    apply le_antisymm
    · linarith [qubitLipschitz_add_le i H ((c : ℂ) • 1), h0]
    · have hback := qubitLipschitz_add_le i (H + (c : ℂ) • 1) ((-c : ℂ) • 1)
      have hcancel : H + (c : ℂ) • (1 : QubitMatrix n) + (-c : ℂ) • (1 : QubitMatrix n) = H := by
        ext x y; simp
      rw [hcancel] at hback
      linarith [hneg0]
  apply le_antisymm
  · rw [quantumLipschitzNorm_le_iff _ (quantumLipschitzNorm_nonneg H)]
    intro i; rw [hq i]; exact qubitLipschitz_le_quantumLipschitzNorm i H
  · rw [quantumLipschitzNorm_le_iff H (quantumLipschitzNorm_nonneg _)]
    intro i; rw [← hq i]; exact qubitLipschitz_le_quantumLipschitzNorm i _

/-- Scaled weak duality: `|Re Tr(H X)| ≤ ‖H‖_L · ‖X‖_{W₁}` for any Hermitian `H` and
traceless Hermitian `X`. -/
theorem abs_re_trace_mul_le_lipschitz_mul_quantumW1Norm {n : ℕ} {H X : QubitMatrix n}
    (hH : H.IsHermitian) (hX : X.IsHermitian) (htr : X.trace = 0) :
    |(H * X).trace.re| ≤ quantumLipschitzNorm H * quantumW1Norm X := by
  have hpos_dir : ∀ M : QubitMatrix n, M.IsHermitian →
      (M * X).trace.re ≤ quantumLipschitzNorm M * quantumW1Norm X := by
    intro M hM
    by_cases hL : quantumLipschitzNorm M = 0
    · rw [hL, zero_mul]
      by_contra hgt
      push Not at hgt
      let t : ℝ := (quantumW1Norm X + 1) / (M * X).trace.re
      have ht_pos : 0 < t := div_pos (by linarith [quantumW1Norm_nonneg X]) hgt
      have hMt : ((t : ℂ) • M).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM.eq, Complex.star_def,
          Complex.conj_ofReal]
      have hLip : quantumLipschitzNorm ((t : ℂ) • M) ≤ 1 := by
        rw [quantumLipschitzNorm_smul, hL, mul_zero]; exact zero_le_one
      have hle := re_trace_mul_le_quantumW1Norm hMt hLip hX htr
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hle
      have heq : t * (M * X).trace.re = quantumW1Norm X + 1 := div_mul_cancel₀ _ hgt.ne'
      linarith
    · have hL_pos : 0 < quantumLipschitzNorm M :=
        lt_of_le_of_ne (quantumLipschitzNorm_nonneg M) (Ne.symm hL)
      let c : ℝ := (quantumLipschitzNorm M)⁻¹
      have hc_pos : 0 < c := inv_pos.mpr hL_pos
      have hMc : ((c : ℂ) • M).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM.eq, Complex.star_def,
          Complex.conj_ofReal]
      have hLip : quantumLipschitzNorm ((c : ℂ) • M) ≤ 1 := by
        rw [quantumLipschitzNorm_smul, abs_of_pos hc_pos, inv_mul_cancel₀ hL_pos.ne']
      have hle := re_trace_mul_le_quantumW1Norm hMc hLip hX htr
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hle
      have := mul_le_mul_of_nonneg_left hle hL_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul] at this
  have h1 := hpos_dir H hH
  have h2 := hpos_dir (-H) (by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hH.eq])
  rw [neg_mul, Matrix.trace_neg, Complex.neg_re, quantumLipschitzNorm_neg] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Operator-norm bound for traceless observables**: if `H` is a traceless Hermitian `n`-qubit
observable, then `‖H‖ ≤ n · ‖H‖_L`. -/
theorem l2_opNorm_le_mul_quantumLipschitzNorm_of_trace_eq_zero {n : ℕ} {H : QubitMatrix n}
    (hH : H.IsHermitian) (htr : H.trace = 0) :
    ‖H‖ ≤ (n : ℝ) * quantumLipschitzNorm H := by
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (quantumLipschitzNorm_nonneg H))]
  intro k
  rw [Real.norm_eq_abs]
  let ψ : QubitSpace n := hH.eigenvectorBasis k
  have hψ : ‖ψ‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
  let ρ : QubitMatrix n := Cslib.Quantum.pureState ψ
  have hρ : Cslib.Quantum.IsDensityMatrix ρ := Cslib.Quantum.isDensityMatrix_pureState hψ
  let c : ℝ := ((2 : ℝ) ^ n)⁻¹
  have hc_nonneg : 0 ≤ c := by dsimp only [c]; positivity
  let σ : QubitMatrix n := (c : ℂ) • (1 : QubitMatrix n)
  have hσ : Cslib.Quantum.IsDensityMatrix σ := by
    refine ⟨?_, ?_⟩
    · exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hc_nonneg)
    · rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      have hcard : (Fintype.card (QubitIndex n) : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by
        rw [card_qubitIndex]; push_cast; rfl
      rw [hcard, ← Complex.ofReal_mul]
      dsimp only [c]
      rw [inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  have heig_mul : H * ρ = (hH.eigenvalues k : ℂ) • ρ := by
    ext x y
    have hmul : H *ᵥ ψ.ofLp = (hH.eigenvalues k : ℂ) • ψ.ofLp :=
      hH.mulVec_eigenvectorBasis k
    simp only [Matrix.mul_apply, ρ, Cslib.Quantum.pureState_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ j : QubitIndex n, H x j * (ψ.ofLp j * star (ψ.ofLp y))
        = (∑ j : QubitIndex n, H x j * ψ.ofLp j) * star (ψ.ofLp y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
      _ = (H *ᵥ ψ.ofLp) x * star (ψ.ofLp y) := rfl
      _ = (hH.eigenvalues k : ℂ) * (ψ.ofLp x * star (ψ.ofLp y)) := by
          rw [hmul]; simp [mul_assoc]
  have hval : (H * (ρ - σ)).trace.re = hH.eigenvalues k := by
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re, heig_mul, Matrix.trace_smul,
      hρ.trace_eq_one, smul_eq_mul, mul_one, Complex.ofReal_re]
    have hσ0 : (H * σ).trace = 0 := by
      dsimp only [σ]
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htr, smul_zero]
    rw [hσ0, Complex.zero_re, sub_zero]
  have hX_herm : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  have hX_tr : (ρ - σ).trace = 0 := by
    rw [Matrix.trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self]
  have hW1_le : quantumW1Norm (ρ - σ) ≤ (n : ℝ) := by
    have hw := (half_traceNorm_le_quantumW1Dist_le hρ hσ).2
    rw [quantumW1Dist_eq_norm_sub] at hw
    have htri : (ρ - σ).traceNorm ≤ 2 := by
      have hρ_tr : ρ.traceNorm = 1 := by
        rw [traceNorm_pureState ψ, hψ]; norm_num
      have hσ_tr : σ.traceNorm = 1 := by
        dsimp only [σ]
        rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
        have h1_tr : (1 : QubitMatrix n).traceNorm = (2 : ℝ) ^ n := by
          unfold Matrix.traceNorm
          rw [Matrix.conjTranspose_one, Matrix.mul_one, CFC.sqrt_one, Matrix.trace_one]
          have hcard : (Fintype.card (QubitIndex n) : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by
            rw [card_qubitIndex]; push_cast; rfl
          rw [hcard, Complex.ofReal_re]
        rw [h1_tr]
        dsimp only [c]
        exact inv_mul_cancel₀ (by positivity)
      calc (ρ - σ).traceNorm = (ρ + -σ).traceNorm := by rw [sub_eq_add_neg]
        _ ≤ ρ.traceNorm + (-σ).traceNorm := Matrix.traceNorm_add_le ρ (-σ)
        _ = ρ.traceNorm + σ.traceNorm := by rw [Matrix.traceNorm_neg]
        _ = 2 := by rw [hρ_tr, hσ_tr]; norm_num
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← hval]
  calc |(H * (ρ - σ)).trace.re|
      ≤ quantumLipschitzNorm H * quantumW1Norm (ρ - σ) :=
        abs_re_trace_mul_le_lipschitz_mul_quantumW1Norm hH hX_herm hX_tr
    _ ≤ quantumLipschitzNorm H * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hW1_le (quantumLipschitzNorm_nonneg H)
    _ = (n : ℝ) * quantumLipschitzNorm H := mul_comm _ _

/-- The set of traceless `k`-local observables with `‖H‖_L ≤ 1` is compact. -/
theorem isCompact_kLocal_traceless_unit_ball (n k : ℕ) :
    IsCompact { H : QubitMatrix n |
      IsKLocalObservable k H ∧ H.trace = 0 ∧ quantumLipschitzNorm H ≤ 1 } := by
  let S_k : Submodule ℝ (QubitMatrix n) :=
    { carrier := { H | IsKLocalObservable k H }
      add_mem' := fun ha hb ↦ isKLocalObservable_add ha hb
      zero_mem' := isKLocalObservable_zero
      smul_mem' := fun r _ hH ↦ isKLocalObservable_smul r hH }
  have hclosed_k : IsClosed { H : QubitMatrix n | IsKLocalObservable k H } :=
    S_k.isClosed_of_finiteDimensional
  have hclosed_tr : IsClosed { H : QubitMatrix n | H.trace = 0 } := by
    have hcont : Continuous (fun H : QubitMatrix n ↦ H.trace) := by
      have : (fun H : QubitMatrix n ↦ H.trace) = fun H ↦ ∑ x : QubitIndex n, H x x := rfl
      rw [this]; fun_prop
    exact isClosed_eq hcont continuous_const
  have hclosed_lip : IsClosed { H : QubitMatrix n | quantumLipschitzNorm H ≤ 1 } :=
    isClosed_le continuous_quantumLipschitzNorm continuous_const
  have hclosed : IsClosed { H : QubitMatrix n |
      IsKLocalObservable k H ∧ H.trace = 0 ∧ quantumLipschitzNorm H ≤ 1 } :=
    hclosed_k.inter (hclosed_tr.inter hclosed_lip)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : QubitMatrix n) (n : ℝ))
    hclosed ?_
  rintro H ⟨hHk, htr, hlip⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖H‖ ≤ (n : ℝ) * quantumLipschitzNorm H :=
        l2_opNorm_le_mul_quantumLipschitzNorm_of_trace_eq_zero
          (isKLocalObservable_isHermitian hHk) htr
    _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hlip (Nat.cast_nonneg n)
    _ = (n : ℝ) := mul_one _

/-- The set of all traceless Hermitian observables with `‖H‖_L ≤ 1` is compact. -/
theorem isCompact_herm_traceless_unit_ball (n : ℕ) :
    IsCompact { H : QubitMatrix n |
      H.IsHermitian ∧ H.trace = 0 ∧ quantumLipschitzNorm H ≤ 1 } := by
  have heq : { H : QubitMatrix n | H.IsHermitian ∧ H.trace = 0 ∧ quantumLipschitzNorm H ≤ 1 } =
      { H : QubitMatrix n |
        IsKLocalObservable n H ∧ H.trace = 0 ∧ quantumLipschitzNorm H ≤ 1 } := by
    ext H
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨isKLocalObservable_of_le le_rfl h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨isKLocalObservable_isHermitian h1, h2, h3⟩⟩
  rw [heq]
  exact isCompact_kLocal_traceless_unit_ball n n

private theorem continuous_re_trace_mul {n : ℕ} (X : QubitMatrix n) :
    Continuous (fun H : QubitMatrix n ↦ (H * X).trace.re) := by
  have heq : (fun H : QubitMatrix n ↦ (H * X).trace.re) =
      fun H ↦ (∑ x : QubitIndex n, ∑ y : QubitIndex n, H x y * X y x).re := by
    funext H; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [heq]
  fun_prop

/-- **Attainment of `k`-local `W₁^{(k)}` by a traceless `k`-local observable (`eq:k-local-EM`)**:
for any `n`-qubit density matrices `ρ, σ`, `kLocalW1Dist k ρ σ` is attained by a traceless
`k`-local observable `H` with `‖H‖_L ≤ 1`. -/
theorem isGreatest_kLocalW1Dist_traceless {n : ℕ} (k : ℕ) {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    IsGreatest { r : ℝ | ∃ H : QubitMatrix n,
      IsKLocalObservable k H ∧ H.trace = 0 ∧ quantumLipschitzNorm H ≤ 1 ∧
        r = (H * (ρ - σ)).trace.re }
      (kLocalW1Dist k ρ σ) := by
  let K : Set (QubitMatrix n) :=
    { H | IsKLocalObservable k H ∧ H.trace = 0 ∧ quantumLipschitzNorm H ≤ 1 }
  have hK_comp : IsCompact K := isCompact_kLocal_traceless_unit_ball n k
  have hK_ne : K.Nonempty :=
    ⟨0, isKLocalObservable_zero, Matrix.trace_zero _ _, by
      rw [quantumLipschitzNorm_le_iff 0 zero_le_one]
      intro i
      have h0 := qubitLipschitz_le i (0 : QubitMatrix n) (K := 0) Matrix.isHermitian_zero
      have hten : tensorIdentityQubit i (0 : Matrix ({j : Fin n // j ≠ i} → Bool) _ ℂ) = 0 := by
        ext x y; simp [tensorIdentityQubit_apply]
      rw [hten, sub_zero, norm_zero, mul_zero] at h0
      linarith⟩
  obtain ⟨H₀, hH₀_mem, hH₀_max⟩ :=
    hK_comp.exists_isMaxOn hK_ne (continuous_re_trace_mul (ρ - σ)).continuousOn
  have hshift : ∀ H : QubitMatrix n, IsKLocalObservable k H → quantumLipschitzNorm H ≤ 1 →
      ∃ H' ∈ K, (H' * (ρ - σ)).trace.re = (H * (ρ - σ)).trace.re := by
    intro H hHk hHlip
    have hH_herm := isKLocalObservable_isHermitian hHk
    have htr_real : (H.trace.re : ℂ) = H.trace := by
      have hconj : star H.trace = H.trace := by
        rw [← Matrix.trace_conjTranspose, hH_herm.eq]
      exact Complex.ext rfl (by
        have him := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢
        linarith)
    let c : ℝ := -(((2 : ℝ) ^ n)⁻¹ * H.trace.re)
    let H' : QubitMatrix n := H + (c : ℂ) • 1
    have hH'_k : IsKLocalObservable k H' :=
      isKLocalObservable_add hHk (isKLocalObservable_const_one c)
    have hH'_tr : H'.trace = 0 := by
      dsimp only [H', c]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      have hcard : (Fintype.card (QubitIndex n) : ℂ) = (2 : ℂ) ^ n := by
        rw [card_qubitIndex]; push_cast; rfl
      rw [hcard, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_ofNat, htr_real]
      have h2 : (2 : ℂ) ^ n ≠ 0 := by positivity
      field_simp [h2]
      ring
    have hH'_lip : quantumLipschitzNorm H' ≤ 1 := by
      dsimp only [H']; rwa [quantumLipschitzNorm_add_const_one]
    have hval : (H' * (ρ - σ)).trace.re = (H * (ρ - σ)).trace.re := by
      dsimp only [H']
      rw [add_mul, Matrix.trace_add, Complex.add_re, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, Matrix.trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self,
        smul_zero, Complex.zero_re, add_zero]
    exact ⟨H', ⟨hH'_k, hH'_tr, hH'_lip⟩, hval⟩
  have hval_eq : kLocalW1Dist k ρ σ = (H₀ * (ρ - σ)).trace.re := by
    rw [kLocalW1Dist_eq_sSup]
    refine IsGreatest.csSup_eq ⟨⟨H₀, hH₀_mem.1, hH₀_mem.2.2, rfl⟩, ?_⟩
    rintro r ⟨H, hHk, hHlip, rfl⟩
    obtain ⟨H', hH'K, hH'val⟩ := hshift H hHk hHlip
    rw [← hH'val]
    exact hH₀_max hH'K
  rw [hval_eq]
  refine ⟨⟨H₀, hH₀_mem.1, hH₀_mem.2.1, hH₀_mem.2.2, rfl⟩, ?_⟩
  rintro r ⟨H, hHk, htr, hHlip, rfl⟩
  exact hH₀_max ⟨hHk, htr, hHlip⟩

/-- **Attainment of `k`-local `W₁^{(k)}` (`eq:k-local-EM`)**: `kLocalW1Dist k ρ σ` is the maximum
of `Re Tr[H (ρ - σ)]` over all `k`-local observables `H` with `‖H‖_L ≤ 1`. -/
theorem isGreatest_kLocalW1Dist {n : ℕ} (k : ℕ) {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    IsGreatest { r : ℝ | ∃ H : QubitMatrix n,
      IsKLocalObservable k H ∧ quantumLipschitzNorm H ≤ 1 ∧ r = (H * (ρ - σ)).trace.re }
      (kLocalW1Dist k ρ σ) := by
  obtain ⟨⟨H₀, hH₀k, -, hH₀lip, hH₀val⟩, hmax⟩ := isGreatest_kLocalW1Dist_traceless k hρ hσ
  refine ⟨⟨H₀, hH₀k, hH₀lip, hH₀val⟩, ?_⟩
  rintro r ⟨H, hHk, hHlip, rfl⟩
  have hH_herm := isKLocalObservable_isHermitian hHk
  have htr_real : (H.trace.re : ℂ) = H.trace := by
    have hconj : star H.trace = H.trace := by rw [← Matrix.trace_conjTranspose, hH_herm.eq]
    exact Complex.ext rfl (by
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢
      linarith)
  let c : ℝ := -(((2 : ℝ) ^ n)⁻¹ * H.trace.re)
  let H' : QubitMatrix n := H + (c : ℂ) • 1
  have hH'_k : IsKLocalObservable k H' :=
    isKLocalObservable_add hHk (isKLocalObservable_const_one c)
  have hH'_tr : H'.trace = 0 := by
    dsimp only [H', c]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have hcard : (Fintype.card (QubitIndex n) : ℂ) = (2 : ℂ) ^ n := by
      rw [card_qubitIndex]; push_cast; rfl
    rw [hcard, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat, htr_real]
    have h2 : (2 : ℂ) ^ n ≠ 0 := by positivity
    field_simp [h2]
    ring
  have hH'_lip : quantumLipschitzNorm H' ≤ 1 := by
    dsimp only [H']; rwa [quantumLipschitzNorm_add_const_one]
  have hval : (H' * (ρ - σ)).trace.re = (H * (ρ - σ)).trace.re := by
    dsimp only [H']
    rw [add_mul, Matrix.trace_add, Complex.add_re, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self,
      smul_zero, Complex.zero_re, add_zero]
  rw [← hval]
  exact hmax ⟨H', hH'_k, hH'_tr, hH'_lip, rfl⟩

/-- `kLocalW1Dist k ρ σ ≥ 0` for all density matrices `ρ, σ`. -/
theorem kLocalW1Dist_nonneg {n : ℕ} (k : ℕ) {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    0 ≤ kLocalW1Dist k ρ σ := by
  have hmax := (isGreatest_kLocalW1Dist k hρ hσ).2
  have h0lip : quantumLipschitzNorm (0 : QubitMatrix n) ≤ 1 := by
    rw [quantumLipschitzNorm_le_iff 0 zero_le_one]
    intro i
    have h0 := qubitLipschitz_le i (0 : QubitMatrix n) (K := 0) Matrix.isHermitian_zero
    have hten : tensorIdentityQubit i (0 : Matrix ({j : Fin n // j ≠ i} → Bool) _ ℂ) = 0 := by
      ext x y; simp [tensorIdentityQubit_apply]
    rw [hten, sub_zero, norm_zero, mul_zero] at h0
    linarith
  have hmem : (0 : ℝ) ∈ { r : ℝ | ∃ H : QubitMatrix n,
      IsKLocalObservable k H ∧ quantumLipschitzNorm H ≤ 1 ∧ r = (H * (ρ - σ)).trace.re } :=
    ⟨0, isKLocalObservable_zero, h0lip, by simp⟩
  exact hmax hmem

/-- `kLocalW1Dist` is monotone in the locality parameter `k`. -/
theorem kLocalW1Dist_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    kLocalW1Dist k₁ ρ σ ≤ kLocalW1Dist k₂ ρ σ := by
  obtain ⟨H, hHk, hHlip, hHval⟩ := (isGreatest_kLocalW1Dist k₁ hρ hσ).1
  rw [hHval]
  exact (isGreatest_kLocalW1Dist k₂ hρ hσ).2 ⟨H, isKLocalObservable_mono hk hHk, hHlip, rfl⟩

/-- `kLocalW1Dist k ρ σ ≤ quantumW1Dist ρ σ` for all `k`. -/
theorem kLocalW1Dist_le_quantumW1Dist {n : ℕ} (k : ℕ) {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    kLocalW1Dist k ρ σ ≤ quantumW1Dist ρ σ := by
  obtain ⟨H, hHk, hHlip, hHval⟩ := (isGreatest_kLocalW1Dist k hρ hσ).1
  rw [hHval]
  exact (isGreatest_quantumW1Dual hρ hσ).2 ⟨H, isKLocalObservable_isHermitian hHk, hHlip, rfl⟩

/-- When `n ≤ k`, `kLocalW1Dist k ρ σ = quantumW1Dist ρ σ` (`main.tex:427`). -/
theorem kLocalW1Dist_eq_quantumW1Dist_of_le {n k : ℕ} (hk : n ≤ k) {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    kLocalW1Dist k ρ σ = quantumW1Dist ρ σ := by
  apply le_antisymm (kLocalW1Dist_le_quantumW1Dist k hρ hσ)
  obtain ⟨H, hHherm, hHlip, hHval⟩ := (isGreatest_quantumW1Dual hρ hσ).1
  rw [hHval]
  exact (isGreatest_kLocalW1Dist k hρ hσ).2 ⟨H, isKLocalObservable_of_le hk hHherm, hHlip, rfl⟩

/-- **Source discrepancy witness (`eq:k-local-EM`, `main.tex:420`)**:
Eq. `eq:k-local-EM` writes a strict inequality `‖H‖_L < 1` inside `max`. Whenever
`W₁^{(k)}(ρ, σ) > 0`, no maximum is attained on the open ball `‖H‖_L < 1`. -/
theorem not_isGreatest_kLocalW1Dist_strict {n : ℕ} (k : ℕ) {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ)
    (hpos : 0 < kLocalW1Dist k ρ σ) :
    ¬ ∃ m : ℝ, IsGreatest { r : ℝ | ∃ H : QubitMatrix n,
      IsKLocalObservable k H ∧ quantumLipschitzNorm H < 1 ∧ r = (H * (ρ - σ)).trace.re } m := by
  rintro ⟨m, ⟨H, hHk, hHlip, hm_eq⟩, hmax⟩
  have h1 : ∃ r, r ∈ { r : ℝ | ∃ H' : QubitMatrix n,
      IsKLocalObservable k H' ∧ quantumLipschitzNorm H' < 1 ∧ r = (H' * (ρ - σ)).trace.re } ∧
      m < r := by
    by_cases hm_pos : 0 < m
    · by_cases hL0 : quantumLipschitzNorm H = 0
      · refine ⟨2 * m,
          ⟨((2 : ℝ) : ℂ) • H, isKLocalObservable_smul 2 hHk, ?_, ?_⟩, by linarith⟩
        · rw [quantumLipschitzNorm_smul, hL0, mul_zero]; exact zero_lt_one
        · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hm_eq]
      · have hL_pos : 0 < quantumLipschitzNorm H :=
          lt_of_le_of_ne (quantumLipschitzNorm_nonneg H) (Ne.symm hL0)
        let t : ℝ := (1 + quantumLipschitzNorm H) / (2 * quantumLipschitzNorm H)
        have ht_gt : 1 < t := by
          dsimp only [t]
          rw [one_lt_div (by positivity)]
          linarith
        have ht_lip : t * quantumLipschitzNorm H < 1 := by
          dsimp only [t]
          have : (1 + quantumLipschitzNorm H) / (2 * quantumLipschitzNorm H) *
              quantumLipschitzNorm H = (1 + quantumLipschitzNorm H) / 2 := by
            field_simp [hL_pos.ne']
          rw [this]
          linarith
        refine ⟨t * m, ⟨(t : ℂ) • H, isKLocalObservable_smul t hHk, ?_, ?_⟩, ?_⟩
        · rw [quantumLipschitzNorm_smul, abs_of_pos (by linarith)]
          exact ht_lip
        · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hm_eq]
        · nlinarith
    · push Not at hm_pos
      obtain ⟨H₀, hH₀k, hH₀lip, hH₀val⟩ := (isGreatest_kLocalW1Dist k hρ hσ).1
      refine ⟨(1 / 2 : ℝ) * kLocalW1Dist k ρ σ,
        ⟨((1 / 2 : ℝ) : ℂ) • H₀, isKLocalObservable_smul (1 / 2) hH₀k, ?_, ?_⟩, by linarith⟩
      · rw [quantumLipschitzNorm_smul, abs_of_pos (by norm_num)]
        linarith
      · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hH₀val]
  obtain ⟨r, hr_mem, hlt⟩ := h1
  exact not_lt_of_ge (hmax hr_mem) hlt

/-- Concrete 1-qubit witness showing that the strict-inequality maximum in `main.tex:420`
is unattained on `|0⟩, |1⟩`. -/
theorem exists_not_isGreatest_kLocalW1Dist_strict :
    ∃ (ρ σ : QubitMatrix 1),
      Cslib.Quantum.IsDensityMatrix ρ ∧ Cslib.Quantum.IsDensityMatrix σ ∧
      ¬ ∃ m : ℝ, IsGreatest { r : ℝ | ∃ H : QubitMatrix 1,
        IsKLocalObservable 1 H ∧ quantumLipschitzNorm H < 1 ∧
          r = (H * (ρ - σ)).trace.re } m := by
  let ψ : QubitSpace 1 := WithLp.toLp 2 fun x : QubitIndex 1 ↦ if x 0 = false then 1 else 0
  let φ : QubitSpace 1 := WithLp.toLp 2 fun x : QubitIndex 1 ↦ if x 0 = true then 1 else 0
  have hsum1 : ∀ f : QubitIndex 1 → ℝ,
      ∑ x : QubitIndex 1, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    let e : QubitIndex 1 ≃ Bool :=
      { toFun := fun x ↦ x 0
        invFun := fun b _ ↦ b
        left_inv := fun x ↦ by funext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.symm.sum_comp, Fintype.sum_bool]
    simp [e, add_comm]
  have hψ : ‖ψ‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg ψ])
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ x : QubitIndex 1, ‖ψ.ofLp x‖ ^ 2 = 1
    rw [hsum1]; simp [ψ]
  have hφ : ‖φ‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg φ])
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ x : QubitIndex 1, ‖φ.ofLp x‖ ^ 2 = 1
    rw [hsum1]; simp [φ]
  let ρ := Cslib.Quantum.pureState ψ
  let σ := Cslib.Quantum.pureState φ
  have hρ := Cslib.Quantum.isDensityMatrix_pureState hψ
  have hσ := Cslib.Quantum.isDensityMatrix_pureState hφ
  have hne : ρ - σ ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 (fun _ ↦ false)) (fun _ ↦ false)
    simp [ρ, σ, ψ, φ, Cslib.Quantum.pureState_apply] at h
  have hW_pos : 0 < quantumW1Dist ρ σ := by
    have hge := quantumW1Dist_nonneg ρ σ
    refine lt_of_le_of_ne hge (Ne.symm ?_)
    intro h0
    rw [quantumW1Dist_eq_norm_sub, quantumW1Norm_eq_zero_iff
      (hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian)
      (by rw [Matrix.trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self])] at h0
    exact hne h0
  have hk_pos : 0 < kLocalW1Dist 1 ρ σ := by
    rwa [kLocalW1Dist_eq_quantumW1Dist_of_le le_rfl hρ hσ]
  exact ⟨ρ, σ, hρ, hσ, not_isGreatest_kLocalW1Dist_strict 1 hρ hσ hk_pos⟩

/-- **Repair for `eq:k-local-EM` (`main.tex:420`)**: the supremum over the open ball `‖H‖_L < 1`
equals the attained maximum `kLocalW1Dist k ρ σ` over the closed ball `‖H‖_L ≤ 1`. -/
theorem sSup_kLocalW1Dist_strict_eq {n : ℕ} (k : ℕ) {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    sSup { r : ℝ | ∃ H : QubitMatrix n,
      IsKLocalObservable k H ∧ quantumLipschitzNorm H < 1 ∧ r = (H * (ρ - σ)).trace.re } =
      kLocalW1Dist k ρ σ := by
  let S : Set ℝ := { r : ℝ | ∃ H : QubitMatrix n,
    IsKLocalObservable k H ∧ quantumLipschitzNorm H < 1 ∧ r = (H * (ρ - σ)).trace.re }
  have h0lip : quantumLipschitzNorm (0 : QubitMatrix n) = 0 := by
    apply le_antisymm
    · rw [quantumLipschitzNorm_le_iff 0 le_rfl]
      intro i
      have h := qubitLipschitz_le i (0 : QubitMatrix n) (K := 0) Matrix.isHermitian_zero
      have hten : tensorIdentityQubit i (0 : Matrix ({j : Fin n // j ≠ i} → Bool) _ ℂ) = 0 := by
        ext x y; simp [tensorIdentityQubit_apply]
      rwa [hten, sub_zero, norm_zero, mul_zero] at h
    · exact quantumLipschitzNorm_nonneg 0
  have h0mem : (0 : ℝ) ∈ S :=
    ⟨0, isKLocalObservable_zero, by rw [h0lip]; exact zero_lt_one, by simp⟩
  have hS_ne : S.Nonempty := ⟨0, h0mem⟩
  have hS_ub : ∀ r ∈ S, r ≤ kLocalW1Dist k ρ σ := by
    rintro r ⟨H, hHk, hHlip, rfl⟩
    exact (isGreatest_kLocalW1Dist k hρ hσ).2 ⟨H, hHk, hHlip.le, rfl⟩
  apply le_antisymm (csSup_le hS_ne hS_ub)
  by_contra hlt
  push Not at hlt
  have h0le : 0 ≤ sSup S := le_csSup ⟨kLocalW1Dist k ρ σ, hS_ub⟩ h0mem
  have hpos : 0 < kLocalW1Dist k ρ σ := by linarith
  obtain ⟨H₀, hH₀k, hH₀lip, hH₀val⟩ := (isGreatest_kLocalW1Dist k hρ hσ).1
  let t : ℝ := (sSup S / kLocalW1Dist k ρ σ + 1) / 2
  have hdiv_lt : sSup S / kLocalW1Dist k ρ σ < 1 := (div_lt_one hpos).mpr hlt
  have ht_lt : t < 1 := by dsimp only [t]; linarith
  have ht_pos : 0 < t := by
    have : 0 ≤ sSup S / kLocalW1Dist k ρ σ := div_nonneg h0le hpos.le
    dsimp only [t]; linarith
  have ht_mem : t * kLocalW1Dist k ρ σ ∈ S := by
    refine ⟨(t : ℂ) • H₀, isKLocalObservable_smul t hH₀k, ?_, ?_⟩
    · rw [quantumLipschitzNorm_smul, abs_of_pos ht_pos]
      calc t * quantumLipschitzNorm H₀ ≤ t * 1 := mul_le_mul_of_nonneg_left hH₀lip ht_pos.le
        _ = t := mul_one t
        _ < 1 := ht_lt
    · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hH₀val]
  have hle := le_csSup ⟨kLocalW1Dist k ρ σ, hS_ub⟩ ht_mem
  have hgt : sSup S < t * kLocalW1Dist k ρ σ := by
    dsimp only [t]
    have hmul : (sSup S / kLocalW1Dist k ρ σ + 1) / 2 * kLocalW1Dist k ρ σ =
        (sSup S + kLocalW1Dist k ρ σ) / 2 := by
      field_simp [hpos.ne']
    rw [hmul]
    linarith
  linarith

end Papers.arxiv_2409_05849
