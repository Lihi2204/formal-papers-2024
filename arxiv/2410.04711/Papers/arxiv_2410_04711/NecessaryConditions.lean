module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas T. Anderson, Matthew Weippert,
   "Controlled Gates in the Clifford Hierarchy", arXiv:2410.04711,
   https://arxiv.org/abs/2410.04711. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04711.DirectSum
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Necessary Conditions for Block-Diagonal and Controlled Gates in the Clifford Hierarchy

This module formalizes Section 2 of `arXiv:2410.04711` (*Controlled Gates in
the Clifford Hierarchy*, Jonas T. Anderson and Matthew Weippert).

## Main results

* `Papers.arxiv_2410_04711.trace_pauliString_mul_directSum_eq_zero_of_head_true`: trace
  vanishing for $X$- and $Y$-headed Pauli strings against block-diagonal unitaries (Section 2,
  proof of Lemma 2.1).
* `Papers.arxiv_2410_04711.directSum_mem_cliffordLevel_one_iff`: **Lemma 2.1** —
  $U_1 \oplus U_2 \in \mathcal{CH}_1 \iff U_1 = \pm U_2$ and $U_1, U_2 \in \mathcal{CH}_1$.
* `Papers.arxiv_2410_04711.inCliffordLevel_of_directSum`,
  `Papers.arxiv_2410_04711.inCliffordHierarchy_of_directSum`: **Theorem 2.1** —
  $U_1 \oplus U_2 \in \mathcal{CH}$ only if $U_1, U_2 \in \mathcal{CH}$ (proved both level-by-level
  and via the recursive Pauli-tuple map $\mathcal{F}_U$).
* `Papers.arxiv_2410_04711.inCliffordHierarchy_of_controlledGate`,
  `Papers.arxiv_2410_04711.inCliffordHierarchy_of_controlledOnQubit`,
  `Papers.arxiv_2410_04711.inCliffordHierarchy_of_cliffordBasisControlled`:
  **Corollary 2.1.1** — ${\bf C}(U) \in \mathcal{CH}$ (on any control qubit or
  Clifford control basis, Section 1.1) only if $U \in \mathcal{CH}$.
* `Papers.arxiv_2410_04711.directSum_conj_xFirstGate`: **Lemma 2.2** —
  $(U_1 \oplus U_2)(X \otimes I)(U_1^\dagger \oplus U_2^\dagger) =
  (U_1 U_2^\dagger \oplus U_2 U_1^\dagger)(X \otimes I)$.
* `Papers.arxiv_2410_04711.directSum_inCliffordHierarchy_necessary`:
  **Theorem 2.3** — $U_1 \oplus U_2 \in \mathcal{CH}$ only if there exists
  $m > 0$ such that $A = (U_1 U_2^\dagger)^{2^m} = \pm (U_2 U_1^\dagger)^{2^m} = B$ and both
  $A, B \in \mathcal{CH}_1$ (and in fact $A, B$ lie in the $\{\pm 1, \pm i\}$-phase Pauli group).
* `Papers.arxiv_2410_04711.controlledGate_inCliffordHierarchy_necessary`,
  `Papers.arxiv_2410_04711.exists_orderOf_eq_pow_two_of_controlledGate_inCliffordHierarchy`,
  `Papers.arxiv_2410_04711.exists_projOrder_eq_pow_two_of_controlledGate_inCliffordHierarchy`:
  **Corollary 2.3.1** — ${\bf C}(U) \in \mathcal{CH}$ only if
  $U \in \mathcal{CH}$,
  $U^{2^m} \in \mathcal{CH}_1$ for some $m > 0$, and $U$ has power-of-two exact and projective
  order.
-/

public section

namespace Papers.arxiv_2410_04711

open Matrix Cslib.Quantum Cslib.BitString

section Section2

variable {n : ℕ}

/-! ### Lemma 2.1: Block-diagonal Pauli characterization -/

/-- Any Pauli string starting with $X$ or $Y$ (`a 0 = true`) is Hilbert-Schmidt orthogonal to
every block-diagonal unitary $U_1 \oplus U_2$ (Section 2, trace step in proof of Lemma 2.1). -/
theorem trace_pauliString_mul_directSum_eq_zero_of_head_true (U₁ U₂ : Gate n)
    {a b : Fin (n + 1) → Bool} (ha : a 0 = true) :
    (pauliString a b * (directSum U₁ U₂ : Matrix _ _ ℂ)).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
  rw [pauliString_apply, directSum_apply]
  by_cases hz : z = y + a
  · have h0 : z 0 ≠ y 0 := by
      have h := congrFun hz 0
      simp only [Pi.add_apply, ha] at h
      cases hy : y 0 <;> simp_all
    simp only [h0, ↓reduceIte, mul_zero]
  · simp [hz]

/-- **Lemma 2.1 (`\label{lem1}`, `main.tex:67-68`)**: A block-diagonal unitary
$U = U_1 \oplus U_2$ lies in $\mathcal{CH}_1$ if and only if $U_1 = \pm U_2$ and
$U_1, U_2 \in \mathcal{CH}_1$. -/
theorem directSum_mem_cliffordLevel_one_iff (U₁ U₂ : Gate n) :
    InCliffordLevel 1 (directSum U₁ U₂) ↔
      (U₁ = U₂ ∨ U₁ = negGate U₂) ∧ InCliffordLevel 1 U₁ ∧ InCliffordLevel 1 U₂ := by
  simp only [inCliffordLevel_one]
  constructor
  · rintro ⟨α, a, b, hα, hU⟩
    -- Step 1: a 0 must be false by trace orthogonality (or off-diagonal vanishing)
    have ha0 : a 0 = false := by
      by_contra hne
      have hat : a 0 = true := by cases h : a 0 <;> simp_all
      have htr0 := trace_pauliString_mul_directSum_eq_zero_of_head_true U₁ U₂ hat (b := b)
      rw [hU, Matrix.mul_smul, Matrix.trace_smul, trace_pauliString_mul_pauliString] at htr0
      simp only [and_self, ↓reduceIte, smul_eq_mul] at htr0
      have hαne : α ≠ 0 := by intro h; simp [h] at hα
      have hsignne : (signVal (a ⬝ᵥ b) : ℂ) ≠ 0 := by
        cases a ⬝ᵥ b <;> simp [signVal_false, signVal_true]
      have hpowne : (2 ^ Fintype.card (Fin (n + 1)) : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_ne_zero hαne (mul_ne_zero hsignne hpowne) htr0
    -- Step 2: match the two blocks against pauliString (Fin.tail a) (Fin.tail b)
    have ha_eq : a = Fin.cons false (Fin.tail a) := by
      ext i; exact Fin.cases ha0 (fun _ ↦ rfl) i
    cases hb0 : b 0
    · have hb_eq : b = Fin.cons false (Fin.tail b) := by
        ext i; exact Fin.cases hb0 (fun _ ↦ rfl) i
      have hP := directSum_pauliStringGate_self (Fin.tail a) (Fin.tail b)
      have hU' : directSum U₁ U₂ =
          directSum (scalarGate α hα * pauliStringGate (Fin.tail a) (Fin.tail b))
            (scalarGate α hα * pauliStringGate (Fin.tail a) (Fin.tail b)) := by
        rw [directSum_scalar_mul, hP, ← ha_eq, ← hb_eq]
        exact Subtype.ext (by rw [hU]; simp)
      rcases directSum_eq_iff.mp hU' with ⟨rfl, rfl⟩
      have hmem : IsPauliGate (scalarGate α hα * pauliStringGate (Fin.tail a) (Fin.tail b)) :=
        (isPauliGate_scalarGate α hα).mul (isPauliGate_pauliStringGate _ _)
      exact ⟨Or.inl rfl, hmem, hmem⟩
    · have hb_eq : b = Fin.cons true (Fin.tail b) := by
        ext i; exact Fin.cases hb0 (fun _ ↦ rfl) i
      have hP := directSum_pauliStringGate_neg (Fin.tail a) (Fin.tail b)
      have hU' : directSum U₁ U₂ =
          directSum (scalarGate α hα * pauliStringGate (Fin.tail a) (Fin.tail b))
            (scalarGate α hα * negGate (pauliStringGate (Fin.tail a) (Fin.tail b))) := by
        rw [directSum_scalar_mul, hP, ← ha_eq, ← hb_eq]
        exact Subtype.ext (by rw [hU]; simp)
      rcases directSum_eq_iff.mp hU' with ⟨rfl, rfl⟩
      have hmem1 : IsPauliGate (scalarGate α hα * pauliStringGate (Fin.tail a) (Fin.tail b)) :=
        (isPauliGate_scalarGate α hα).mul (isPauliGate_pauliStringGate _ _)
      have hmem2 : IsPauliGate
          (scalarGate α hα * negGate (pauliStringGate (Fin.tail a) (Fin.tail b))) :=
        (isPauliGate_scalarGate α hα).mul (isPauliGate_pauliStringGate _ _).neg
      have hneg : scalarGate α hα * pauliStringGate (Fin.tail a) (Fin.tail b) =
          negGate (scalarGate α hα * negGate (pauliStringGate (Fin.tail a) (Fin.tail b))) := by
        ext y x
        simp
      exact ⟨Or.inr hneg, hmem1, hmem2⟩
  · rintro ⟨hsign, hU₁, _⟩
    rcases hU₁ with ⟨α, a, b, hα, hU₁eq⟩
    have hU₁' : U₁ = scalarGate α hα * pauliStringGate a b := by
      ext y x; simp [hU₁eq]
    rcases hsign with rfl | hneg
    · rw [hU₁', directSum_scalar_mul, directSum_pauliStringGate_self]
      exact (isPauliGate_scalarGate α hα).mul (isPauliGate_pauliStringGate _ _)
    · have hU₂' : U₂ = scalarGate α hα * negGate (pauliStringGate a b) := by
        ext y x
        have h := congrFun (congrFun (congrArg Subtype.val hneg) y) x
        simp only [hU₁', MulMemClass.coe_mul, coe_scalarGate, coe_negGate, coe_pauliStringGate,
          Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul] at h ⊢
        linear_combination h
      rw [hU₁', hU₂', directSum_scalar_mul, directSum_pauliStringGate_neg]
      exact (isPauliGate_scalarGate α hα).mul (isPauliGate_pauliStringGate _ _)

/-- Finite-phase ($\{\pm 1, \pm i\}$) version of Lemma 2.1. -/
theorem directSum_isFinitePhasePauliGate_iff (U₁ U₂ : Gate n) :
    IsFinitePhasePauliGate (directSum U₁ U₂) ↔
      (U₁ = U₂ ∨ U₁ = negGate U₂) ∧ IsFinitePhasePauliGate U₁ ∧ IsFinitePhasePauliGate U₂ := by
  constructor
  · intro h
    have h1 := (directSum_mem_cliffordLevel_one_iff U₁ U₂).mp h.isPauliGate
    rcases h with ⟨r, a, b, hU⟩
    have hU₁_fin : IsFinitePhasePauliGate U₁ := by
      have ha0 : a 0 = false := by
        by_contra hne
        have hat : a 0 = true := by cases ha : a 0 <;> simp_all
        have htr0 := trace_pauliString_mul_directSum_eq_zero_of_head_true U₁ U₂ hat (b := b)
        rw [hU, Matrix.mul_smul, Matrix.trace_smul, trace_pauliString_mul_pauliString] at htr0
        simp only [and_self, ↓reduceIte, smul_eq_mul] at htr0
        have hIne : (Complex.I : ℂ) ^ r.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
        have hsignne : (signVal (a ⬝ᵥ b) : ℂ) ≠ 0 := by
          cases a ⬝ᵥ b <;> simp [signVal_false, signVal_true]
        have hpowne : (2 ^ Fintype.card (Fin (n + 1)) : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact mul_ne_zero hIne (mul_ne_zero hsignne hpowne) htr0
      refine ⟨r, Fin.tail a, Fin.tail b, ?_⟩
      ext u v
      have h := congrFun (congrFun hU (Fin.cons false u)) (Fin.cons false v)
      simp only [directSum_cons_false_false, Matrix.smul_apply, smul_eq_mul,
        pauliString_apply] at h ⊢
      rw [h]
      congr 1
      have hiff : (Fin.cons false v = Fin.cons false u + a) ↔ (v = u + Fin.tail a) := by
        constructor
        · intro heq; ext i
          have hi := congrFun heq i.succ
          simpa [Fin.tail] using hi
        · intro heq; ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · change false = false + a 0
            rw [ha0]; decide
          · simpa [Fin.tail] using congrFun heq j
      have hdot : b ⬝ᵥ Fin.cons false v = Fin.tail b ⬝ᵥ v := by
        simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
        have h0 : b 0 * false = 0 := by cases b 0 <;> decide
        rw [h0, zero_add]
      simp only [hiff, hdot]
    have hU₂_fin : IsFinitePhasePauliGate U₂ := by
      rcases h1.1 with rfl | hneg
      · exact hU₁_fin
      · have hU₂eq : U₂ = negGate U₁ := by
          ext y x
          have h := congrFun (congrFun (congrArg Subtype.val hneg) y) x
          simp only [coe_negGate, Matrix.neg_apply] at h ⊢
          linear_combination h
        rw [hU₂eq]
        exact hU₁_fin.neg
    exact ⟨h1.1, hU₁_fin, hU₂_fin⟩
  · rintro ⟨hsign, hU₁, _⟩
    rcases hU₁ with ⟨r, a, b, hU₁eq⟩
    have hU₁' : U₁ = scalarGate (Complex.I ^ r.val) (by simp) * pauliStringGate a b := by
      ext y x; simp [hU₁eq]
    rcases hsign with rfl | hneg
    · refine ⟨r, Fin.cons false a, Fin.cons false b, ?_⟩
      rw [hU₁', directSum_scalar_mul, directSum_pauliStringGate_self]
      ext y x; simp
    · have hU₂' : U₂ =
          scalarGate (Complex.I ^ r.val) (by simp) * negGate (pauliStringGate a b) := by
        ext y x
        have h := congrFun (congrFun (congrArg Subtype.val hneg) y) x
        simp only [hU₁', MulMemClass.coe_mul, coe_scalarGate, coe_negGate, coe_pauliStringGate,
          Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul] at h ⊢
        linear_combination h
      refine ⟨r, Fin.cons false a, Fin.cons true b, ?_⟩
      rw [hU₁', hU₂', directSum_scalar_mul, directSum_pauliStringGate_neg]
      ext y x; simp

/-! ### Theorem 2.1 and Corollary 2.1.1 -/

/-- Action of $\mathcal{F}_{U_1 \oplus U_2}$ on tuples of Pauli gates of the form
$(I \otimes P_1, \dots, I \otimes P_m)$ (Section 2, equations (122)–(153)). -/
theorem iterConj_directSum_onTailGate (U₁ U₂ : Gate n) (ps : List (Gate n)) :
    iterConj (directSum U₁ U₂) (ps.map onTailGate) =
      directSum (iterConj U₁ ps) (iterConj U₂ ps) := by
  induction ps generalizing U₁ U₂ with
  | nil => simp
  | cons P rest ih =>
    simp only [List.map_cons, iterConj_cons, onTailGate_eq_directSum, directSum_inv, directSum_mul]
    exact ih (U₁ * P * U₁⁻¹) (U₂ * P * U₂⁻¹)

/-- Level-preserving strengthening of **Theorem 2.1**:
if $U_1 \oplus U_2 \in \mathcal{CH}_k$, then $U_1 \in \mathcal{CH}_k$ and
$U_2 \in \mathcal{CH}_k$. -/
theorem inCliffordLevel_of_directSum {k : ℕ} {U₁ U₂ : Gate n}
    (h : InCliffordLevel k (directSum U₁ U₂)) :
    InCliffordLevel k U₁ ∧ InCliffordLevel k U₂ := by
  have hk : 1 ≤ k := h.pos
  rw [inCliffordLevel_iff_forall_iterConj hk] at h ⊢
  rw [inCliffordLevel_iff_forall_iterConj hk]
  constructor <;> (intro ps hlen hps)
  · have hmap : IsPauliGate (iterConj (directSum U₁ U₂) (ps.map onTailGate)) :=
      h (ps.map onTailGate) (by simpa using hlen) (by
        intro Q hQ
        rcases List.mem_map.mp hQ with ⟨P, hP, rfl⟩
        exact isPauliGate_onTailGate (hps P hP))
    rw [iterConj_directSum_onTailGate] at hmap
    exact ((directSum_mem_cliffordLevel_one_iff _ _).mp hmap).2.1
  · have hmap : IsPauliGate (iterConj (directSum U₁ U₂) (ps.map onTailGate)) :=
      h (ps.map onTailGate) (by simpa using hlen) (by
        intro Q hQ
        rcases List.mem_map.mp hQ with ⟨P, hP, rfl⟩
        exact isPauliGate_onTailGate (hps P hP))
    rw [iterConj_directSum_onTailGate] at hmap
    exact ((directSum_mem_cliffordLevel_one_iff _ _).mp hmap).2.2

/-- **Theorem 2.1 (`\label{thm1.1}`, `main.tex:95-96`)**: $U_1 \oplus U_2$ is in the Clifford
hierarchy only if both $U_1$ and $U_2$ are in the Clifford hierarchy. -/
theorem inCliffordHierarchy_of_directSum {U₁ U₂ : Gate n}
    (h : InCliffordHierarchy (directSum U₁ U₂)) :
    InCliffordHierarchy U₁ ∧ InCliffordHierarchy U₂ := by
  rcases h with ⟨k, hk⟩
  have h12 := inCliffordLevel_of_directSum hk
  exact ⟨⟨k, h12.1⟩, ⟨k, h12.2⟩⟩

/-- Level-preserving strengthening of **Corollary 2.1.1**:
if ${\bf C}(U) \in \mathcal{CH}_k$, then $U \in \mathcal{CH}_k$. -/
theorem inCliffordLevel_of_controlledGate {k : ℕ} {U : Gate n}
    (h : InCliffordLevel k (controlledGate U)) : InCliffordLevel k U := by
  rw [controlledGate_eq_directSum] at h
  exact (inCliffordLevel_of_directSum h).2

/-- **Corollary 2.1.1 (`\label{cor1}`, `main.tex:158-160`)**: The controlled-$U$ gate ${\bf C}(U)$
is in the Clifford hierarchy only if $U$ is in the Clifford hierarchy. -/
theorem inCliffordHierarchy_of_controlledGate {U : Gate n}
    (h : InCliffordHierarchy (controlledGate U)) : InCliffordHierarchy U := by
  rw [controlledGate_eq_directSum] at h
  exact (inCliffordHierarchy_of_directSum h).2

/-- Extension of Corollary 2.1.1 to control on an arbitrary qubit `c : Fin (n + 1)`
(Section 1.1). -/
theorem inCliffordHierarchy_of_controlledOnQubit {U : Gate n} (c : Fin (n + 1))
    (h : InCliffordHierarchy (reindexGate (Equiv.swap 0 c) (controlledGate U))) :
    InCliffordHierarchy U :=
  inCliffordHierarchy_of_controlledGate ((inCliffordHierarchy_reindexGate_iff _ _).mp h)

/-- Extension of Corollary 2.1.1 to any Clifford-rotated control basis (`|0⟩`, `|+⟩`, `|-⟩`,
`|+i⟩`, `|-i⟩`, Section 1.1). -/
theorem inCliffordHierarchy_of_cliffordBasisControlled {U : Gate n} {C : Gate 1}
    (hC : InCliffordLevel 2 C)
    (h : InCliffordHierarchy
      (tensorFirstTail C 1 * controlledGate U * (tensorFirstTail C 1)⁻¹)) :
    InCliffordHierarchy U := by
  have hCfull : InCliffordLevel 2 (tensorFirstTail C (1 : Gate n)) :=
    InCliffordLevel.tensorFirstTail_clifford hC isPauliGate_one.inCliffordLevel_two
  have hconj := h.conj_clifford hCfull.clifford_inv
  have heq : (tensorFirstTail C 1)⁻¹ *
      (tensorFirstTail C 1 * controlledGate U * (tensorFirstTail C 1)⁻¹) *
      ((tensorFirstTail C 1)⁻¹)⁻¹ = controlledGate U := by group
  rw [heq] at hconj
  exact inCliffordHierarchy_of_controlledGate hconj

/-! ### Lemma 2.2, Theorem 2.3,
  and Corollary 2.3.1 -/

/-- **Lemma 2.2 (`\label{AB}`, `main.tex:170-201`)**:
$(U_1 \oplus U_2)(X \otimes I)(U_1^\dagger \oplus U_2^\dagger) =
(U_1 U_2^\dagger \oplus U_2 U_1^\dagger)(X \otimes I)$. -/
theorem directSum_conj_xFirstGate (U₁ U₂ : Gate n) :
    directSum U₁ U₂ * xFirstGate n * (directSum U₁ U₂)⁻¹ =
      directSum (U₁ * U₂⁻¹) (U₂ * U₁⁻¹) * xFirstGate n := by
  rw [directSum_inv, mul_assoc, xFirstGate_mul_directSum, ← mul_assoc, directSum_mul]

/-- The iterated gate $((U_1 U_2^\dagger)^{2^m} \oplus (U_2 U_1^\dagger)^{2^m})(X \otimes I)$
appearing in Equation `\ref{gateForm2}` of Section 2. -/
noncomputable def iterBlockX (U₁ U₂ : Gate n) (m : ℕ) : Gate (n + 1) :=
  directSum ((U₁ * U₂⁻¹) ^ (2 ^ m)) ((U₂ * U₁⁻¹) ^ (2 ^ m)) * xFirstGate n

/-- Characterization of `iterBlockX` as a direct sum times `xFirstGate n`. -/
theorem iterBlockX_eq (U₁ U₂ : Gate n) (m : ℕ) :
    iterBlockX U₁ U₂ m =
      directSum ((U₁ * U₂⁻¹) ^ (2 ^ m)) ((U₂ * U₁⁻¹) ^ (2 ^ m)) * xFirstGate n := by rfl

/-- Right-multiplying `iterBlockX U₁ U₂ m` by `xFirstGate n` yields the block-diagonal factor. -/
theorem iterBlockX_mul_xFirstGate (U₁ U₂ : Gate n) (m : ℕ) :
    iterBlockX U₁ U₂ m * xFirstGate n =
      directSum ((U₁ * U₂⁻¹) ^ (2 ^ m)) ((U₂ * U₁⁻¹) ^ (2 ^ m)) := by
  simp [iterBlockX, mul_assoc]

/-- Conjugating $X \otimes I$ by `iterBlockX U₁ U₂ m` doubles the exponent to
`iterBlockX U₁ U₂ (m + 1)` (Section 2, proof of Theorem 2.3). -/
theorem iterBlockX_conj_xFirstGate (U₁ U₂ : Gate n) (m : ℕ) :
    iterBlockX U₁ U₂ m * xFirstGate n * (iterBlockX U₁ U₂ m)⁻¹ =
      iterBlockX U₁ U₂ (m + 1) := by
  have hinv1 : ((U₁ * U₂⁻¹) ^ (2 ^ m))⁻¹ = (U₂ * U₁⁻¹) ^ (2 ^ m) := by
    rw [← inv_pow]; congr 1; group
  have hinv2 : ((U₂ * U₁⁻¹) ^ (2 ^ m))⁻¹ = (U₁ * U₂⁻¹) ^ (2 ^ m) := by
    rw [← inv_pow]; congr 1; group
  have hinv : (iterBlockX U₁ U₂ m)⁻¹ =
      xFirstGate n * directSum ((U₂ * U₁⁻¹) ^ (2 ^ m)) ((U₁ * U₂⁻¹) ^ (2 ^ m)) := by
    refine inv_eq_of_mul_eq_one_right ?_
    simp only [iterBlockX, mul_assoc]
    rw [← mul_assoc (xFirstGate n) (xFirstGate n), xFirstGate_mul_self, one_mul, directSum_mul,
      ← hinv1, mul_inv_cancel, ← hinv2, inv_inv, mul_inv_cancel, directSum_one_one]
  rw [hinv]
  simp only [iterBlockX]
  calc directSum ((U₁ * U₂⁻¹) ^ (2 ^ m)) ((U₂ * U₁⁻¹) ^ (2 ^ m)) * xFirstGate n * xFirstGate n *
        (xFirstGate n * directSum ((U₂ * U₁⁻¹) ^ (2 ^ m)) ((U₁ * U₂⁻¹) ^ (2 ^ m)))
      = directSum ((U₁ * U₂⁻¹) ^ (2 ^ m)) ((U₂ * U₁⁻¹) ^ (2 ^ m)) *
          (xFirstGate n * xFirstGate n) * xFirstGate n *
          directSum ((U₂ * U₁⁻¹) ^ (2 ^ m)) ((U₁ * U₂⁻¹) ^ (2 ^ m)) := by
            simp only [mul_assoc]
    _ = directSum ((U₁ * U₂⁻¹) ^ (2 ^ m)) ((U₂ * U₁⁻¹) ^ (2 ^ m)) *
          (xFirstGate n * directSum ((U₂ * U₁⁻¹) ^ (2 ^ m)) ((U₁ * U₂⁻¹) ^ (2 ^ m))) := by
            rw [xFirstGate_mul_self, mul_one, mul_assoc]
    _ = directSum ((U₁ * U₂⁻¹) ^ (2 ^ m)) ((U₂ * U₁⁻¹) ^ (2 ^ m)) *
          directSum ((U₁ * U₂⁻¹) ^ (2 ^ m)) ((U₂ * U₁⁻¹) ^ (2 ^ m)) * xFirstGate n := by
            rw [xFirstGate_mul_directSum, ← mul_assoc]
    _ = directSum ((U₁ * U₂⁻¹) ^ (2 ^ m) * (U₁ * U₂⁻¹) ^ (2 ^ m))
          ((U₂ * U₁⁻¹) ^ (2 ^ m) * (U₂ * U₁⁻¹) ^ (2 ^ m)) * xFirstGate n := by
            rw [directSum_mul]
    _ = directSum ((U₁ * U₂⁻¹) ^ (2 ^ (m + 1))) ((U₂ * U₁⁻¹) ^ (2 ^ (m + 1))) * xFirstGate n := by
            rw [← pow_add, ← pow_add, pow_succ, mul_two]

/-- Level descent for `iterBlockX`: if $U_1 \oplus U_2 \in \mathcal{CH}_k$ and $m + 2 \le k$,
then `iterBlockX U₁ U₂ m` lies in $\mathcal{CH}_{k - 1 - m}$ (Equation `\ref{gateForm2}`). -/
theorem iterBlockX_inCliffordLevel {k : ℕ} {U₁ U₂ : Gate n}
    (h : InCliffordLevel k (directSum U₁ U₂)) :
    ∀ m : ℕ, m + 2 ≤ k → InCliffordLevel (k - 1 - m) (iterBlockX U₁ U₂ m) := by
  intro m hm
  induction m with
  | zero =>
    have hstep : InCliffordLevel (k - 1)
        (directSum U₁ U₂ * xFirstGate n * (directSum U₁ U₂)⁻¹) := by
      have hk : k = (k - 1) + 1 := by omega
      rw [hk] at h
      exact (inCliffordLevel_succ_iff (by omega) _).mp h (xFirstGate n) (isPauliGate_xFirstGate n)
    rw [directSum_conj_xFirstGate] at hstep
    simpa [iterBlockX] using hstep
  | succ m ih =>
    have hprev := ih (by omega)
    have hsplit : k - 1 - m = (k - 1 - (m + 1)) + 1 := by omega
    rw [hsplit] at hprev
    have hnext := (inCliffordLevel_succ_iff (by omega) _).mp hprev (xFirstGate n)
      (isPauliGate_xFirstGate n)
    rwa [iterBlockX_conj_xFirstGate] at hnext

private lemma isFinitePhasePauliGate_of_self_eq_pm_inv {A : Gate n}
    (hP : IsPauliGate A) (hsign : A = A⁻¹ ∨ A = negGate A⁻¹) :
    IsFinitePhasePauliGate A := by
  rcases hP with ⟨α, a, b, hα, hA⟩
  have hsq : A.1 * A.1 = 1 ∨ A.1 * A.1 = -1 := by
    have hAAinv : A.1 * star A.1 = 1 := Matrix.mem_unitaryGroup_iff.mp A.2
    rcases hsign with heq | hneg
    · left
      have hstar : A.1 = star A.1 := congrArg Subtype.val heq
      conv_lhs => rhs; rw [hstar]
      exact hAAinv
    · right
      have hstar : A.1 = -star A.1 := by
        simpa [coe_negGate] using congrArg Subtype.val hneg
      conv_lhs => rhs; rw [hstar]
      rw [Matrix.mul_neg, hAAinv]
  have hsq' : A.1 * A.1 =
      (α ^ 2 * (signVal (a ⬝ᵥ b) : ℂ)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    rw [hA, Matrix.smul_mul, Matrix.mul_smul, pauliString_mul_self, smul_smul, smul_smul]
    congr 1; ring
  have hαsq : α ^ 2 = 1 ∨ α ^ 2 = -1 := by
    have hsign_sq : (signVal (a ⬝ᵥ b) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self (a ⬝ᵥ b)
    rcases hsq with h1 | hm1
    · have he := congrFun (congrFun (hsq'.symm.trans h1) 0) 0
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at he
      have hα2 : α ^ 2 = (signVal (a ⬝ᵥ b) : ℂ) := by
        linear_combination he * (signVal (a ⬝ᵥ b) : ℂ) - α ^ 2 * hsign_sq
      cases hs : a ⬝ᵥ b <;> simp [hs, signVal_false, signVal_true] at hα2 <;> simp [hα2]
    · have he := congrFun (congrFun (hsq'.symm.trans hm1) 0) 0
      simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at he
      have hα2 : α ^ 2 = -(signVal (a ⬝ᵥ b) : ℂ) := by
        linear_combination he * (signVal (a ⬝ᵥ b) : ℂ) - α ^ 2 * hsign_sq
      cases hs : a ⬝ᵥ b <;> simp [hs, signVal_false, signVal_true] at hα2 <;> simp [hα2]
  have hα_pow : ∃ r : ZMod 4, α = Complex.I ^ r.val := by
    rcases hαsq with h1 | hm1
    · rcases sq_eq_one_iff.mp h1 with rfl | rfl
      · exact ⟨0, by simp⟩
      · refine ⟨2, ?_⟩
        have h2 : (2 : ZMod 4).val = 2 := by decide
        rw [h2, Complex.I_sq]
    · have hsub : (α - Complex.I) * (α + Complex.I) = 0 := by
        linear_combination hm1 - Complex.I_sq
      rcases mul_eq_zero.mp hsub with h | h
      · exact ⟨1, by have h1 : (1 : ZMod 4).val = 1 := by decide
                     simp [h1, sub_eq_zero.mp h]⟩
      · exact ⟨3, by have h3 : (3 : ZMod 4).val = 3 := by decide
                     rw [h3, pow_succ, Complex.I_sq]; linear_combination h⟩
  rcases hα_pow with ⟨r, rfl⟩
  exact ⟨r, a, b, hA⟩

/-- **Theorem 2.3 (`\label{thm2.1}`, `main.tex:203-204`)**: $U_1 \oplus U_2$ is in the Clifford
hierarchy only if there exists an integer $m > 0$ such that
$A = (U_1 U_2^\dagger)^{2^m} = \pm (U_2 U_1^\dagger)^{2^m} = B$ and both $A$ and $B$ belong to
$\mathcal{CH}_1$. -/
theorem directSum_inCliffordHierarchy_necessary {U₁ U₂ : Gate n}
    (h : InCliffordHierarchy (directSum U₁ U₂)) :
    ∃ m : ℕ, 0 < m ∧
      ((U₁ * U₂⁻¹) ^ (2 ^ m) = (U₂ * U₁⁻¹) ^ (2 ^ m) ∨
        (U₁ * U₂⁻¹) ^ (2 ^ m) = negGate ((U₂ * U₁⁻¹) ^ (2 ^ m))) ∧
      InCliffordLevel 1 ((U₁ * U₂⁻¹) ^ (2 ^ m)) ∧
      InCliffordLevel 1 ((U₂ * U₁⁻¹) ^ (2 ^ m)) := by
  rcases h with ⟨k, hk⟩
  -- Raise level to at least 3 by monotonicity so m = k' - 2 > 0
  let k' := max k 3
  have hk' : InCliffordLevel k' (directSum U₁ U₂) := hk.mono (le_max_left k 3)
  have hk'3 : 3 ≤ k' := le_max_right k 3
  let m := k' - 2
  have hm_pos : 0 < m := by omega
  have hiter : InCliffordLevel 1 (iterBlockX U₁ U₂ m) := by
    have h := iterBlockX_inCliffordLevel hk' m (by omega)
    have hsub : k' - 1 - m = 1 := by omega
    rwa [hsub] at h
  -- Multiply on the right by X ⊗ I ∈ CH_1 to remove the trailing (X ⊗ I) factor
  have hdiag : InCliffordLevel 1
      (directSum ((U₁ * U₂⁻¹) ^ (2 ^ m)) ((U₂ * U₁⁻¹) ^ (2 ^ m))) := by
    have hmul : iterBlockX U₁ U₂ m * xFirstGate n =
        directSum ((U₁ * U₂⁻¹) ^ (2 ^ m)) ((U₂ * U₁⁻¹) ^ (2 ^ m)) := by
      simp [iterBlockX, mul_assoc]
    rw [← hmul]
    exact hiter.mul_pauli (isPauliGate_xFirstGate n)
  exact ⟨m, hm_pos, (directSum_mem_cliffordLevel_one_iff _ _).mp hdiag⟩

/-- Strengthening of Theorem 2.3: the Pauli powers $A = (U_1 U_2^\dagger)^{2^m}$
and $B = (U_2 U_1^\dagger)^{2^m}$ automatically lie in the finite-phase ($\{\pm 1, \pm i\}$)
Pauli group. -/
theorem directSum_inCliffordHierarchy_necessary_finitePhase {U₁ U₂ : Gate n}
    (h : InCliffordHierarchy (directSum U₁ U₂)) :
    ∃ m : ℕ, 0 < m ∧
      ((U₁ * U₂⁻¹) ^ (2 ^ m) = (U₂ * U₁⁻¹) ^ (2 ^ m) ∨
        (U₁ * U₂⁻¹) ^ (2 ^ m) = negGate ((U₂ * U₁⁻¹) ^ (2 ^ m))) ∧
      IsFinitePhasePauliGate ((U₁ * U₂⁻¹) ^ (2 ^ m)) ∧
      IsFinitePhasePauliGate ((U₂ * U₁⁻¹) ^ (2 ^ m)) := by
  rcases directSum_inCliffordHierarchy_necessary h with ⟨m, hm, hsign, hA, hB⟩
  have hinvA : ((U₁ * U₂⁻¹) ^ (2 ^ m))⁻¹ = (U₂ * U₁⁻¹) ^ (2 ^ m) := by
    rw [← inv_pow]; congr 1; group
  have hinvB : ((U₂ * U₁⁻¹) ^ (2 ^ m))⁻¹ = (U₁ * U₂⁻¹) ^ (2 ^ m) := by
    rw [← inv_pow]; congr 1; group
  have hA_fin : IsFinitePhasePauliGate ((U₁ * U₂⁻¹) ^ (2 ^ m)) :=
    isFinitePhasePauliGate_of_self_eq_pm_inv hA (by rwa [hinvA])
  have hB_fin : IsFinitePhasePauliGate ((U₂ * U₁⁻¹) ^ (2 ^ m)) := by
    refine isFinitePhasePauliGate_of_self_eq_pm_inv hB ?_
    rw [hinvB]
    rcases hsign with heq | hneg
    · exact Or.inl heq.symm
    · right
      ext y x
      have hx := congrFun (congrFun (congrArg Subtype.val hneg) y) x
      simp only [coe_negGate, Matrix.neg_apply] at hx ⊢
      linear_combination hx
  exact ⟨m, hm, hsign, hA_fin, hB_fin⟩

/-- **Corollary 2.3.1 (`\label{cor2.4}`, `main.tex:263-265`)**: A controlled-unitary gate
${\bf C}(U)$ is in the Clifford hierarchy only if $U^{2^m}$ is Pauli for some $m > 0$ and
$U \in \mathcal{CH}$. -/
theorem controlledGate_inCliffordHierarchy_necessary {U : Gate n}
    (h : InCliffordHierarchy (controlledGate U)) :
    (∃ m : ℕ, 0 < m ∧ InCliffordLevel 1 (U ^ (2 ^ m))) ∧ InCliffordHierarchy U := by
  refine ⟨?_, inCliffordHierarchy_of_controlledGate h⟩
  rw [controlledGate_eq_directSum] at h
  rcases directSum_inCliffordHierarchy_necessary h with ⟨m, hm, _, _, hB⟩
  exact ⟨m, hm, by simpa using hB⟩

/-- From the proof of Corollary 2.3.1 (`main.tex:268`): if ${\bf C}(U) \in \mathcal{CH}$, then
there exists $m > 0$ such that $U^{2^m} = \pm 1$ (hence $U^{2^{m+1}} = 1$). -/
theorem exists_pow_two_eq_pm_one_of_controlledGate_inCliffordHierarchy {U : Gate n}
    (h : InCliffordHierarchy (controlledGate U)) :
    ∃ m : ℕ, 0 < m ∧ (U ^ (2 ^ m) = 1 ∨ U ^ (2 ^ m) = negGate 1) := by
  rw [controlledGate_eq_directSum] at h
  rcases directSum_inCliffordHierarchy_necessary h with ⟨m, hm, hsign, _, _⟩
  simp only [one_mul, inv_one, mul_one] at hsign
  refine ⟨m + 1, by omega, ?_⟩
  have hpow : U ^ (2 ^ (m + 1)) = U ^ (2 ^ m) * U ^ (2 ^ m) := by
    rw [← pow_add, pow_succ, mul_two]
  have hinv_eq : U⁻¹ ^ (2 ^ m) = (U ^ (2 ^ m))⁻¹ := inv_pow U (2 ^ m)
  rw [hinv_eq] at hsign
  rcases hsign with heq | hneg
  · left
    rw [hpow]
    conv_lhs => lhs; rw [← heq]
    exact inv_mul_cancel _
  · right
    ext y x
    have hmat : ((U ^ (2 ^ m))⁻¹).1 = -(U ^ (2 ^ m)).1 := by
      simpa [coe_negGate] using congrArg Subtype.val hneg
    have hmul : (U ^ (2 ^ m)).1 * ((U ^ (2 ^ m))⁻¹).1 = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (U ^ (2 ^ m)).2
    have hsq : (U ^ (2 ^ m)).1 * (U ^ (2 ^ m)).1 = -1 := by
      have h1 : -((U ^ (2 ^ m)).1 * (U ^ (2 ^ m)).1) = 1 := by
        rw [← Matrix.mul_neg, ← hmat, hmul]
      calc (U ^ (2 ^ m)).1 * (U ^ (2 ^ m)).1
          = -(-((U ^ (2 ^ m)).1 * (U ^ (2 ^ m)).1)) := by simp
        _ = -1 := by rw [h1]
    rw [hpow]
    simp only [MulMemClass.coe_mul, hsq, coe_negGate, OneMemClass.coe_one]

/-- Consequence of Corollary 2.3.1: if ${\bf C}(U) \in \mathcal{CH}$, then $U^{2^m} = 1$ for some
integer $m > 0$. -/
theorem exists_pow_two_eq_one_of_controlledGate_inCliffordHierarchy {U : Gate n}
    (h : InCliffordHierarchy (controlledGate U)) :
    ∃ m : ℕ, 0 < m ∧ U ^ (2 ^ m) = 1 := by
  rcases exists_pow_two_eq_pm_one_of_controlledGate_inCliffordHierarchy h with ⟨m, hm, hpm⟩
  refine ⟨m + 1, by omega, ?_⟩
  have hpow : U ^ (2 ^ (m + 1)) = U ^ (2 ^ m) * U ^ (2 ^ m) := by
    rw [← pow_add, pow_succ, mul_two]
  rw [hpow]
  rcases hpm with h1 | hm1
  · rw [h1, mul_one]
  · rw [hm1]
    ext y x
    simp only [MulMemClass.coe_mul, coe_negGate, OneMemClass.coe_one, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, Matrix.one_mul]

/-- Exact-order consequence of Corollary 2.3.1 (`main.tex:268`): if ${\bf C}(U) \in \mathcal{CH}$,
then `U` has exact matrix order $2^r$ for some $r \in \mathbb{N}$ (with $r > 0$ whenever
$U \neq 1$). -/
theorem exists_orderOf_eq_pow_two_of_controlledGate_inCliffordHierarchy {U : Gate n}
    (h : InCliffordHierarchy (controlledGate U)) :
    ∃ r : ℕ, orderOf U = 2 ^ r := by
  rcases exists_pow_two_eq_one_of_controlledGate_inCliffordHierarchy h with ⟨m, _, hpow⟩
  have hdvd : orderOf U ∣ 2 ^ m := orderOf_dvd_of_pow_eq_one hpow
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨r, _, hr⟩
  exact ⟨r, hr⟩

/-- Projective-order consequence of Corollary 2.3.1 (`main.tex:268`): if
${\bf C}(U) \in \mathcal{CH}$, then the projective order of $U$ in $U(2^n)/U(1)$ is $2^s$ for some
$s \in \mathbb{N}$. -/
theorem exists_projOrder_eq_pow_two_of_controlledGate_inCliffordHierarchy {U : Gate n}
    (h : InCliffordHierarchy (controlledGate U)) :
    ∃ s : ℕ, orderOf (QuotientGroup.mk U : Gate n ⧸ scalarSubgroup (Fin n)) = 2 ^ s := by
  rcases exists_pow_two_eq_one_of_controlledGate_inCliffordHierarchy h with ⟨m, _, hpow⟩
  have hq : (QuotientGroup.mk U : Gate n ⧸ scalarSubgroup (Fin n)) ^ (2 ^ m) = 1 := by
    rw [← QuotientGroup.mk_pow, hpow, QuotientGroup.mk_one]
  have hdvd : orderOf (QuotientGroup.mk U : Gate n ⧸ scalarSubgroup (Fin n)) ∣ 2 ^ m :=
    orderOf_dvd_of_pow_eq_one hq
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨s, _, hs⟩
  exact ⟨s, hs⟩

end Section2

end Papers.arxiv_2410_04711
