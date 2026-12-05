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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Section 4: Extensions to Qudits

This module formalizes Section 4 (*Extensions to Qudits*, `main.tex:300-302`) of
`arXiv:2410.04711` (*Controlled Gates in the Clifford Hierarchy*, Jonas T. Anderson and Matthew
Weippert), generalizing Lemma 2.1 and Theorem 2.1 to arbitrary local qudit dimension $d \ge 2$
(in particular every prime dimension $d$), and stating the paper's open qudit order conjecture
as a `Prop`.

## Main definitions

* `Papers.arxiv_2410_04711.quditOmega`: the primitive $d$-th root of unity
  $\omega_d = e^{2\pi i / d}$.
* `Papers.arxiv_2410_04711.quditPauliString`, `Papers.arxiv_2410_04711.quditPauliStringGate`:
  multi-qudit Heisenberg-Weyl Pauli string $X^a Z^b$ on `Fin n → ZMod d`.
* `Papers.arxiv_2410_04711.QuditIsPauliGate`, `Papers.arxiv_2410_04711.QuditInCliffordLevel`,
  `Papers.arxiv_2410_04711.QuditInCliffordHierarchy`: the $d$-dimensional qudit Clifford
  hierarchy.
* `Papers.arxiv_2410_04711.quditBlockDiag`: block-diagonal $(n + 1)$-qudit unitary
  $\bigoplus_{j \in \mathbb{Z}/d\mathbb{Z}} U_j$ consisting of $d$ blocks of size
  $d^n \times d^n$.
* `Papers.arxiv_2410_04711.QuditControlledOrderConjecture`: the open problem from Section 4
  asking whether a controlled qudit gate ${\bf C}(U)$ lies in the qudit Clifford hierarchy only if
  $U$ has order $d^m$ for some $m \in \mathbb{N}$.

## Main results

* `Papers.arxiv_2410_04711.quditBlockDiag_mem_cliffordLevel_one_iff`: qudit generalization of
  Lemma 2.1 — $\bigoplus_j U_j \in \mathcal{CH}_1^{(d)}$ iff there exists $b_0 \in \mathbb{Z}/d$
  such that $U_0 \in \mathcal{CH}_1^{(d)}$ and $U_j = \omega_d^{b_0 j} U_0$ for all $j$.
* `Papers.arxiv_2410_04711.qudit_inCliffordLevel_of_blockDiag`,
  `Papers.arxiv_2410_04711.qudit_inCliffordHierarchy_of_blockDiag`: qudit generalization of
  Theorem 2.1 — if a $d$-block-diagonal qudit unitary $\bigoplus_j U_j$ lies in
  $\mathcal{CH}_k^{(d)}$ (resp. $\mathcal{CH}^{(d)}$), then every block $U_j$ lies in
  $\mathcal{CH}_k^{(d)}$ (resp. $\mathcal{CH}^{(d)}$).
-/

public section

namespace Papers.arxiv_2410_04711

open Matrix

/-- An `n`-qudit unitary gate of local dimension `d`. -/
abbrev QuditGate (d n : ℕ) [NeZero d] := Matrix.unitaryGroup (Fin n → ZMod d) ℂ

section Qudits

variable {d : ℕ} [NeZero d] {n : ℕ}

/-- The primitive `d`-th root of unity $\omega_d = e^{2\pi i / d}$. -/
noncomputable def quditOmega (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

theorem norm_quditOmega (d : ℕ) : ‖quditOmega d‖ = 1 := by
  rw [quditOmega]
  have harg : (2 * Real.pi * Complex.I / (d : ℂ)) =
    ((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem quditOmega_pow_card : (quditOmega d) ^ d = 1 := by
  rw [quditOmega, ← Complex.exp_nat_mul]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have harg : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hd]
  rw [harg, Complex.exp_two_pi_mul_I]

theorem quditOmega_pow_zmod_add (r s : ZMod d) :
    (quditOmega d) ^ (r + s).val = (quditOmega d) ^ r.val * (quditOmega d) ^ s.val := by
  have hmod : (r + s).val = (r.val + s.val) % d := ZMod.val_add r s
  rw [hmod, ← pow_add]
  have hdiv := Nat.div_add_mod (r.val + s.val) d
  conv_rhs => rw [← hdiv, pow_add, pow_mul, quditOmega_pow_card, one_pow, one_mul]

omit [NeZero d] in
theorem star_quditOmega_pow (m : ℕ) :
    star ((quditOmega d) ^ m) * (quditOmega d) ^ m = 1 := by
  rw [star_pow, ← mul_pow]
  have h1 : star (quditOmega d) * quditOmega d = 1 := by
    have hnorm : (‖quditOmega d‖ : ℂ) ^ 2 = 1 := by rw [norm_quditOmega]; norm_num
    rw [RCLike.star_def, Complex.conj_mul']
    exact hnorm
  rw [h1, one_pow]

/-- Multi-qudit Heisenberg-Weyl Pauli string $X^a Z^b$ on `Fin n → ZMod d`:
$(X^a Z^b)_{y, x} = \delta_{x, y + a}\, \omega_d^{b \cdot x}$. -/
noncomputable def quditPauliString (a b : Fin n → ZMod d) :
    Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ :=
  Matrix.of fun y x ↦ if x = y + a then (quditOmega d) ^ (∑ i : Fin n, b i * x i).val else 0

omit [NeZero d] in
@[simp]
theorem quditPauliString_apply (a b y x : Fin n → ZMod d) :
    quditPauliString a b y x =
      if x = y + a then (quditOmega d) ^ (∑ i : Fin n, b i * x i).val else 0 := by rfl

theorem quditPauliString_mem_unitaryGroup (a b : Fin n → ZMod d) :
    quditPauliString a b ∈ Matrix.unitaryGroup (Fin n → ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, quditPauliString_apply]
  rw [Finset.sum_eq_single (y + a)]
  · by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, mul_comm (quditOmega d ^ _), star_quditOmega_pow]
    · have hne : y + a ≠ x + a := fun h ↦ hyx (add_right_cancel h)
      simp [hyx, hne]
  · intro z _ hz; simp [hz]
  · simp

/-- Multi-qudit Pauli string `X^a Z^b` bundled as a unitary qudit gate. -/
noncomputable def quditPauliStringGate (a b : Fin n → ZMod d) : QuditGate d n :=
  ⟨quditPauliString a b, quditPauliString_mem_unitaryGroup a b⟩

@[simp]
theorem coe_quditPauliStringGate (a b : Fin n → ZMod d) :
    (quditPauliStringGate a b : Matrix _ _ ℂ) = quditPauliString a b := by rfl

/-- Membership in the $d$-dimensional qudit Pauli group $\mathcal{CH}_1^{(d)}$ (with $U(1)$
phases). -/
@[expose] def QuditIsPauliGate (U : QuditGate d n) : Prop :=
  ∃ (α : ℂ) (a b : Fin n → ZMod d), ‖α‖ = 1 ∧
    (U : Matrix _ _ ℂ) = α • quditPauliString a b

/-- The `k`-th level $\mathcal{CH}_k^{(d)}$ of the $d$-dimensional qudit Clifford hierarchy. -/
@[expose] def QuditInCliffordLevel : ℕ → QuditGate d n → Prop
  | 0, _ => False
  | 1, U => QuditIsPauliGate U
  | k + 2, U => ∀ P : QuditGate d n,
      QuditIsPauliGate P → QuditInCliffordLevel (k + 1) (U * P * U⁻¹)

/-- Membership in the full $d$-dimensional qudit Clifford hierarchy $\mathcal{CH}^{(d)}$. -/
@[expose] def QuditInCliffordHierarchy (U : QuditGate d n) : Prop :=
  ∃ k : ℕ, QuditInCliffordLevel k U

private lemma sum_fin_succ_zmod {α : Type*} [AddCommMonoid α] (f : (Fin (n + 1) → ZMod d) → α) :
    ∑ z : Fin (n + 1) → ZMod d, f z =
      ∑ j : ZMod d, ∑ w : Fin n → ZMod d, f (Fin.cons j w) := by
  let eqv : ZMod d × (Fin n → ZMod d) ≃ (Fin (n + 1) → ZMod d) := Fin.consEquiv (fun _ ↦ ZMod d)
  rw [← Fintype.sum_equiv eqv (fun p ↦ f (Fin.cons p.1 p.2)) f (fun _ ↦ rfl),
    Fintype.sum_prod_type]

/-- Block-diagonal $(n + 1)$-qudit unitary $\bigoplus_{j \in \mathbb{Z}/d\mathbb{Z}} U_j$
with `d` unitary blocks of size $d^n \times d^n$ (Section 4). -/
noncomputable def quditBlockDiag (U : ZMod d → QuditGate d n) : QuditGate d (n + 1) :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (U (x 0) : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail x) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, sum_fin_succ_zmod]
    simp only [Matrix.star_apply, Matrix.of_apply, Fin.cons_zero, Fin.tail_cons]
    rw [Finset.sum_eq_single (y 0)]
    · by_cases h0 : y 0 = x 0
      · have hU : (U (y 0)).1 * star (U (y 0)).1 = 1 :=
          Matrix.mem_unitaryGroup_iff.mp (U (y 0)).2
        have hentry := congrFun (congrFun hU (Fin.tail y)) (Fin.tail x)
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hentry
        simp only [↓reduceIte, h0]
        rw [← h0, hentry]
        have hiff : Fin.tail y = Fin.tail x ↔ y = x :=
          ⟨fun ht ↦ by ext i; exact Fin.cases h0 (fun j ↦ congrFun ht j) i,
           fun heq ↦ by rw [heq]⟩
        simp [hiff]
      · have hne : y ≠ x := fun h ↦ h0 (by rw [h])
        simp [hne, Ne.symm h0]
    · intro j _ hj; simp [Ne.symm hj]
    · simp⟩

@[simp]
theorem quditBlockDiag_apply (U : ZMod d → QuditGate d n) (y x : Fin (n + 1) → ZMod d) :
    (quditBlockDiag U : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then (U (x 0) : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail x) else 0 := by rfl

@[simp]
theorem quditBlockDiag_mul (U V : ZMod d → QuditGate d n) :
    quditBlockDiag U * quditBlockDiag V = quditBlockDiag (fun j ↦ U j * V j) := by
  ext y x
  change ((quditBlockDiag U).1 * (quditBlockDiag V).1) y x = _
  rw [Matrix.mul_apply, sum_fin_succ_zmod]
  simp only [quditBlockDiag_apply, Fin.cons_zero, Fin.tail_cons]
  rw [Finset.sum_eq_single (y 0)]
  · by_cases h0 : y 0 = x 0
    · simp [h0, Matrix.mul_apply]
    · simp [h0]
  · intro j _ hj; simp [Ne.symm hj]
  · simp

@[simp]
theorem quditBlockDiag_inv (U : ZMod d → QuditGate d n) :
    (quditBlockDiag U)⁻¹ = quditBlockDiag (fun j ↦ (U j)⁻¹) := by
  ext y x
  change star ((quditBlockDiag U : Matrix _ _ ℂ) x y) = _
  simp only [quditBlockDiag_apply]
  by_cases h0 : y 0 = x 0
  · simp [h0, Matrix.star_apply]
  · simp [h0, Ne.symm h0]

/-- Qudit tensor embedding $I_d \otimes U = \bigoplus_j U$. -/
noncomputable def quditOnTailGate (U : QuditGate d n) : QuditGate d (n + 1) :=
  quditBlockDiag (fun _ ↦ U)

theorem quditIsPauliGate_onTailGate {P : QuditGate d n} (hP : QuditIsPauliGate P) :
    QuditIsPauliGate (quditOnTailGate P) := by
  rcases hP with ⟨α, a, b, hα, hPeq⟩
  refine ⟨α, Fin.cons 0 a, Fin.cons 0 b, hα, ?_⟩
  ext y x
  simp only [quditOnTailGate, quditBlockDiag_apply, hPeq, Matrix.smul_apply, smul_eq_mul,
    quditPauliString_apply]
  have hiff : (x = y + Fin.cons 0 a) ↔ (y 0 = x 0 ∧ Fin.tail x = Fin.tail y + a) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have h0 := congrFun h 0; simpa using h0.symm
      · ext i; simpa [Fin.tail] using congrFun h i.succ
    · rintro ⟨h0, ht⟩
      ext i
      refine Fin.cases ?_ (fun j ↦ by simpa [Fin.tail] using congrFun ht j) i
      simpa using h0.symm
  have hsum : ∑ i : Fin (n + 1), (Fin.cons 0 b : Fin (n + 1) → ZMod d) i * x i =
      ∑ i : Fin n, b i * Fin.tail x i := by
    simp [Fin.sum_univ_succ, Fin.tail]
  simp only [hiff, hsum]
  by_cases h0 : y 0 = x 0 <;> simp [h0]

/-- **Qudit generalization of Lemma 2.1 (Section 4, `main.tex:301`)**: a $d$-block-diagonal
unitary $\bigoplus_{j \in \mathbb{Z}/d\mathbb{Z}} U_j$ lies in $\mathcal{CH}_1^{(d)}$ if and
only if $U_0 \in \mathcal{CH}_1^{(d)}$ and there exists $b_0 \in \mathbb{Z}/d\mathbb{Z}$ such
that $U_j = \omega_d^{b_0 j} U_0$ for every $j \in \mathbb{Z}/d\mathbb{Z}$. -/
theorem quditBlockDiag_mem_cliffordLevel_one_iff (U : ZMod d → QuditGate d n) :
    QuditInCliffordLevel 1 (quditBlockDiag U) ↔
      QuditIsPauliGate (U 0) ∧
        ∃ b₀ : ZMod d, ∀ j : ZMod d,
          (U j : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) =
            ((quditOmega d) ^ (b₀ * j).val) •
              (U 0 : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) := by
  constructor
  · rintro ⟨α, a, b, hα, hU⟩
    -- Step 1: a 0 must be 0, else block-diagonal entry at (cons 0 0, cons (a 0) (Fin.tail a)) ≠ 0
    have ha0 : a 0 = 0 := by
      by_contra hne
      have h1 := congrFun (congrFun hU (Fin.cons 0 0)) (Fin.cons (a 0) (Fin.tail a))
      simp only [quditBlockDiag_apply, Fin.cons_zero, Matrix.smul_apply, smul_eq_mul,
        quditPauliString_apply] at h1
      have h0ne : (0 : ZMod d) ≠ a 0 := Ne.symm hne
      have heq : Fin.cons (a 0) (Fin.tail a) = Fin.cons (0 : ZMod d) 0 + a := by
        ext i; refine Fin.cases (by simp) (fun j ↦ by simp [Fin.tail]) i
      simp only [h0ne, ↓reduceIte, heq] at h1
      have hαne : α ≠ 0 := by intro h; simp [h] at hα
      have hωne : (quditOmega d) ^
          (∑ i : Fin (n + 1), b i * ((Fin.cons 0 0 : Fin (n + 1) → ZMod d) + a) i).val ≠ 0 := by
        refine pow_ne_zero _ ?_
        intro h; have := norm_quditOmega d; simp [h] at this
      exact mul_ne_zero hαne hωne h1.symm
    -- Step 2: evaluate at each block j
    have hblock : ∀ j : ZMod d, (U j : Matrix _ _ ℂ) =
        (α * (quditOmega d) ^ (b 0 * j).val) • quditPauliString (Fin.tail a) (Fin.tail b) := by
      intro j
      ext u v
      have h := congrFun (congrFun hU (Fin.cons j u)) (Fin.cons j v)
      simp only [quditBlockDiag_apply, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
        Matrix.smul_apply, smul_eq_mul, quditPauliString_apply] at h ⊢
      have hiff : (Fin.cons j v = Fin.cons j u + a) ↔ (v = u + Fin.tail a) := by
        constructor
        · intro heq; ext i; simpa [Fin.tail] using congrFun heq i.succ
        · intro heq; ext i
          refine Fin.cases ?_ (fun k ↦ by simpa [Fin.tail] using congrFun heq k) i
          simp [ha0]
      have hsum : ∑ i : Fin (n + 1), b i * (Fin.cons j v : Fin (n + 1) → ZMod d) i =
          b 0 * j + ∑ i : Fin n, Fin.tail b i * v i := by
        simp [Fin.sum_univ_succ, Fin.tail]
      simp only [hiff, hsum, quditOmega_pow_zmod_add] at h
      by_cases hv : v = u + Fin.tail a
      · simp only [hv, ↓reduceIte] at h ⊢
        rw [h]; ring
      · simpa [hv] using h
    have hU0 : (U 0 : Matrix _ _ ℂ) = α • quditPauliString (Fin.tail a) (Fin.tail b) := by
      simpa using hblock 0
    refine ⟨⟨α, Fin.tail a, Fin.tail b, hα, hU0⟩, b 0, fun j ↦ ?_⟩
    rw [hblock j, hU0, smul_smul, mul_comm]
  · rintro ⟨⟨α, a, b, hα, hU0⟩, b₀, hblocks⟩
    refine ⟨α, Fin.cons 0 a, Fin.cons b₀ b, hα, ?_⟩
    ext y x
    simp only [quditBlockDiag_apply, Matrix.smul_apply, smul_eq_mul, quditPauliString_apply]
    have hiff : (x = y + Fin.cons 0 a) ↔ (y 0 = x 0 ∧ Fin.tail x = Fin.tail y + a) := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · have h0 := congrFun h 0; simpa using h0.symm
        · ext i; simpa [Fin.tail] using congrFun h i.succ
      · rintro ⟨h0, ht⟩
        ext i
        refine Fin.cases ?_ (fun k ↦ by simpa [Fin.tail] using congrFun ht k) i
        simpa using h0.symm
    have hsum : ∑ i : Fin (n + 1), (Fin.cons b₀ b : Fin (n + 1) → ZMod d) i * x i =
        b₀ * x 0 + ∑ i : Fin n, b i * Fin.tail x i := by
      simp [Fin.sum_univ_succ, Fin.tail]
    simp only [hiff, hsum, quditOmega_pow_zmod_add]
    by_cases h0 : y 0 = x 0
    · simp only [h0, ↓reduceIte, true_and]
      rw [hblocks (x 0), hU0]
      simp only [Matrix.smul_apply, smul_eq_mul, quditPauliString_apply]
      by_cases ht : Fin.tail x = Fin.tail y + a
      · simp only [ht, ↓reduceIte]; ring
      · simp [ht]
    · simp [h0]

/-- **Qudit generalization of Theorem 2.1 (Section 4, `main.tex:301`)**, level-preserving:
if $\bigoplus_{j \in \mathbb{Z}/d\mathbb{Z}} U_j \in \mathcal{CH}_k^{(d)}$, then every block
$U_j$ belongs to $\mathcal{CH}_k^{(d)}$. -/
theorem qudit_inCliffordLevel_of_blockDiag {k : ℕ} {U : ZMod d → QuditGate d n}
    (h : QuditInCliffordLevel k (quditBlockDiag U)) (j : ZMod d) :
    QuditInCliffordLevel k (U j) := by
  induction k generalizing U with
  | zero => exact h.elim
  | succ m ih =>
    cases m with
    | zero =>
      rcases (quditBlockDiag_mem_cliffordLevel_one_iff U).mp h with ⟨⟨α, a, b, hα, hU0⟩, b₀, hbl⟩
      refine ⟨(quditOmega d) ^ (b₀ * j).val * α, a, b, ?_, ?_⟩
      · rw [norm_mul, norm_pow, norm_quditOmega, one_pow, one_mul, hα]
      · rw [hbl j, hU0, smul_smul]
    | succ r =>
      intro P hP
      have hconj := h (quditOnTailGate P) (quditIsPauliGate_onTailGate hP)
      have heq : quditBlockDiag U * quditOnTailGate P * (quditBlockDiag U)⁻¹ =
          quditBlockDiag (fun l ↦ U l * P * (U l)⁻¹) := by
        simp [quditOnTailGate]
      rw [heq] at hconj
      exact ih hconj

/-- **Qudit generalization of Theorem 2.1 (Section 4, `main.tex:301`)**:
if $\bigoplus_{j \in \mathbb{Z}/d\mathbb{Z}} U_j$ lies in the qudit Clifford hierarchy
$\mathcal{CH}^{(d)}$, then every block $U_j$ lies in $\mathcal{CH}^{(d)}$. -/
theorem qudit_inCliffordHierarchy_of_blockDiag {U : ZMod d → QuditGate d n}
    (h : QuditInCliffordHierarchy (quditBlockDiag U)) (j : ZMod d) :
    QuditInCliffordHierarchy (U j) := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, qudit_inCliffordLevel_of_blockDiag hk j⟩

/-- Controlled-$U$ qudit gate ${\bf C}_d(U)$ acting as $U$ on the $|1\rangle$ control sector
and $I$ on all other control sectors (for $d \ge 2$). -/
noncomputable def quditControlledGate (U : QuditGate d n) : QuditGate d (n + 1) :=
  quditBlockDiag (fun j ↦ if j = 1 then U else 1)

/-- Characterization of `quditControlledGate U` as a `quditBlockDiag`. -/
theorem quditControlledGate_eq_blockDiag (U : QuditGate d n) :
    quditControlledGate U = quditBlockDiag (fun j ↦ if j = 1 then U else 1) := by rfl

/-- Qudit generalization of Corollary 2.1.1: if ${\bf C}_d(U) \in \mathcal{CH}^{(d)}$, then
$U \in \mathcal{CH}^{(d)}$. -/
theorem qudit_inCliffordHierarchy_of_controlledGate {U : QuditGate d n}
    (h : QuditInCliffordHierarchy (quditControlledGate U)) :
    QuditInCliffordHierarchy U := by
  rw [quditControlledGate_eq_blockDiag] at h
  have h1 := qudit_inCliffordHierarchy_of_blockDiag h 1
  simpa using h1

end Qudits

/-- **Open Conjecture (Section 4, `main.tex:301`)**: for a prime local qudit dimension $d$,
a controlled qudit gate ${\bf C}_d(U)$ lies in the qudit Clifford hierarchy only if $U$ has
order $d^m$ for some non-negative integer $m$. Stated as a `Prop` predicate (not an axiom). -/
@[expose] def QuditControlledOrderConjecture (d : ℕ) [NeZero d] : Prop :=
  Nat.Prime d → ∀ (n : ℕ) (U : QuditGate d n),
    QuditInCliffordHierarchy (quditControlledGate U) → ∃ m : ℕ, orderOf U = d ^ m

end Papers.arxiv_2410_04711
