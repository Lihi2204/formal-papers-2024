module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)",
   arXiv:2404.07828, https://arxiv.org/abs/2404.07828, DOI: https://doi.org/10.4204/EPTCS.406.4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2404_07828.Triorthogonal

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The ZX-Calculus: Syntax, Linear-Map Semantics, and the Clifford ZX Rules

This module formalizes Section 1 (`eq:spiders`, Figure 1 `fig:zx-rules`) of Kissinger and van de
Wetering (`arXiv:2404.07828`):

* **Syntax (`ZXDiagram m n`)**: genuine symmetric monoidal PROP of ZX-diagrams with wire
  bijections `wire`, `cup`, `cap`, `hadamard`, `zSpider m n α`, `xSpider m n α`, sequential
  composition `comp`, and parallel tensor product `tens`.
* **Linear-map semantics (`ZXDiagram.sem`)**: exact `2^n × 2^m` complex matrices matching
  Eq. `eq:spiders` and `Cslib.Quantum.Gate.hadamard`, together with equality up to nonzero
  scalar `ScalarEq` (`∝`).
* **Clifford ZX-calculus (`CliffordZXEq`)**: the symmetric monoidal PROP axioms ("only
  connectivity matters") plus the 7 rules of Figure 1 (`fig:zx-rules`): spider fusion, colour
  change, `π`-copy, strong complementarity (bialgebra + copy), identity, H-cancellation, and
  Euler decomposition of `H`.
* **Soundness (`CliffordZXEq.sound`)**: every derivation in `CliffordZXEq` preserves `sem` up to
  a nonzero complex scalar.
* **Derived Clifford rules**: colour-reversed rules, `X(±π/2)` state/gate conversions, and the
  **Hopf law** (`hopf`) derived directly from the 7 Clifford rules.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real
open scoped Kronecker

/-! ### 1. Bit-string splitting and wire-routing equivalences -/

/-- Left prefix of a concatenated bitstring `Fin (a + b) → Bool`. -/
@[expose] def bitLeft {a b : ℕ} (w : Fin (a + b) → Bool) : Fin a → Bool :=
  fun i ↦ w (Fin.castAdd b i)

/-- Right suffix of a concatenated bitstring `Fin (a + b) → Bool`. -/
@[expose] def bitRight {a b : ℕ} (w : Fin (a + b) → Bool) : Fin b → Bool :=
  fun j ↦ w (Fin.natAdd a j)

/-- Concatenation of two bitstrings `u : Fin a → Bool` and `v : Fin b → Bool`. -/
@[expose] def bitAppend {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) : Fin (a + b) → Bool :=
  Fin.addCases u v

/-- Canonical equivalence `(Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool)`. -/
@[expose] def bitAppendEquiv {a b : ℕ} :
    (Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool) where
  toFun p := bitAppend p.1 p.2
  invFun w := (bitLeft w, bitRight w)
  left_inv p := by
    ext i
    · simp [bitLeft, bitAppend]
    · simp [bitRight, bitAppend]
  right_inv w := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [bitLeft, bitAppend]
    · simp [bitRight, bitAppend]

@[simp]
theorem bitLeft_bitAppend {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    bitLeft (bitAppend u v) = u := by
  ext i; simp [bitLeft, bitAppend]

@[simp]
theorem bitRight_bitAppend {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    bitRight (bitAppend u v) = v := by
  ext j; simp [bitRight, bitAppend]

@[simp]
theorem bitAppend_bitLeft_bitRight {a b : ℕ} (w : Fin (a + b) → Bool) :
    bitAppend (bitLeft w) (bitRight w) = w :=
  bitAppendEquiv.right_inv w

theorem bitLeft_apply {a b : ℕ} (w : Fin (a + b) → Bool) (i : Fin a) :
    bitLeft w i = w (Fin.castAdd b i) := rfl
theorem bitRight_apply {a b : ℕ} (w : Fin (a + b) → Bool) (j : Fin b) :
    bitRight w j = w (Fin.natAdd a j) := rfl
@[simp] theorem bitAppend_castAdd {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (i : Fin a) :
    bitAppend u v (Fin.castAdd b i) = u i := by simp [bitAppend]
@[simp] theorem bitAppend_natAdd {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (j : Fin b) :
    bitAppend u v (Fin.natAdd a j) = v j := by simp [bitAppend]

/-- Sum of two finite-index equivalences `Fin (m₁ + m₂) ≃ Fin (n₁ + n₂)`. -/
@[expose] def finAddCongr {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    Fin (m₁ + m₂) ≃ Fin (n₁ + n₂) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)

theorem finAddCongr_castAdd {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂)
    (i : Fin m₁) : finAddCongr e₁ e₂ (Fin.castAdd m₂ i) = Fin.castAdd n₂ (e₁ i) := by
  simp [finAddCongr, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left]
theorem finAddCongr_natAdd {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂)
    (j : Fin m₂) : finAddCongr e₁ e₂ (Fin.natAdd m₁ j) = Fin.natAdd n₁ (e₂ j) := by
  simp [finAddCongr, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right]
theorem finAddCongr_refl (a b : ℕ) :
    finAddCongr (Equiv.refl (Fin a)) (Equiv.refl (Fin b)) = Equiv.refl (Fin (a + b)) := by
  ext k; simp [finAddCongr]

/-- Block-swap equivalence `Fin (a + b) ≃ Fin (b + a)`. -/
@[expose] def blockSwap (a b : ℕ) : Fin (a + b) ≃ Fin (b + a) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin a) (Fin b)).trans finSumFinEquiv)

theorem blockSwap_castAdd (a b : ℕ) (i : Fin a) :
    blockSwap a b (Fin.castAdd b i) = Fin.natAdd b i := by
  simp [blockSwap, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_right]
theorem blockSwap_natAdd (a b : ℕ) (j : Fin b) :
    blockSwap a b (Fin.natAdd a j) = Fin.castAdd a j := by
  simp [blockSwap, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left]

/-- Middle-wire swap `Fin 4 ≃ Fin 4` used in the bialgebra law (`![0, 2, 1, 3]`). -/
@[expose] def bialgPerm : Equiv.Perm (Fin 4) :=
  Equiv.swap (1 : Fin 4) (2 : Fin 4)

/-! ### 2. Syntax of ZX-diagrams -/

/-- Syntactic ZX-diagrams with `m` inputs and `n` outputs (PROP presentation). -/
inductive ZXDiagram : ℕ → ℕ → Type
  | wire {m n : ℕ} (e : Fin m ≃ Fin n) : ZXDiagram m n
  | cup : ZXDiagram 0 2
  | cap : ZXDiagram 2 0
  | hadamard : ZXDiagram 1 1
  | zSpider (m n : ℕ) (α : ℝ) : ZXDiagram m n
  | xSpider (m n : ℕ) (α : ℝ) : ZXDiagram m n
  | comp {m k n : ℕ} (g : ZXDiagram k n) (f : ZXDiagram m k) : ZXDiagram m n
  | tens {m₁ n₁ m₂ n₂ : ℕ} (f : ZXDiagram m₁ n₁) (g : ZXDiagram m₂ n₂) :
      ZXDiagram (m₁ + m₂) (n₁ + n₂)

namespace ZXDiagram

/-- Identity diagram on `n` wires. -/
@[expose] def id (n : ℕ) : ZXDiagram n n := wire (Equiv.refl (Fin n))

/-- Swap of `2` wires. -/
@[expose] def swap : ZXDiagram 2 2 := wire (Equiv.swap (0 : Fin 2) (1 : Fin 2))

/-- Parallel layer of `n` Hadamard gates. -/
@[expose] def hadamardLayer : (n : ℕ) → ZXDiagram n n
  | 0 => id 0
  | n + 1 => tens (hadamardLayer n) hadamard

/-- Parallel layer of `n` single-qubit `X(α)` phase gates. -/
@[expose] def xGateLayer : (n : ℕ) → ℝ → ZXDiagram n n
  | 0, _ => id 0
  | n + 1, α => tens (xGateLayer n α) (xSpider 1 1 α)

/-- Parallel layer of `n` single-qubit `Z(α)` phase gates. -/
@[expose] def zGateLayer : (n : ℕ) → ℝ → ZXDiagram n n
  | 0, _ => id 0
  | n + 1, α => tens (zGateLayer n α) (zSpider 1 1 α)

/-- Parallel layer of `n` single-qubit `X(α)` states (`0 → n`). -/
@[expose] def xStateLayer : (n : ℕ) → ℝ → ZXDiagram 0 n
  | 0, _ => id 0
  | n + 1, α => comp (tens (xStateLayer n α) (xSpider 0 1 α)) (wire (finCongr (Nat.add_zero 0)))

/-- Parallel layer of `n` single-qubit `X(α)` effects (`n → 0`). -/
@[expose] def xEffectLayer : (n : ℕ) → ℝ → ZXDiagram n 0
  | 0, _ => id 0
  | n + 1, α => comp (wire (finCongr (Nat.add_zero 0))) (tens (xEffectLayer n α) (xSpider 1 0 α))

/-- Parallel layer of `n` single-qubit `Z(α)` states (`0 → n`). -/
@[expose] def zStateLayer : (n : ℕ) → ℝ → ZXDiagram 0 n
  | 0, _ => id 0
  | n + 1, α => comp (tens (zStateLayer n α) (zSpider 0 1 α)) (wire (finCongr (Nat.add_zero 0)))

/-- Parallel layer of `n` single-qubit `Z(α)` effects (`n → 0`). -/
@[expose] def zEffectLayer : (n : ℕ) → ℝ → ZXDiagram n 0
  | 0, _ => id 0
  | n + 1, α => comp (wire (finCongr (Nat.add_zero 0))) (tens (zEffectLayer n α) (zSpider 1 0 α))

theorem xStateLayer_zero (α : ℝ) : xStateLayer 0 α = id 0 := rfl
theorem xStateLayer_succ (n : ℕ) (α : ℝ) :
    xStateLayer (n + 1) α =
      comp (tens (xStateLayer n α) (xSpider 0 1 α)) (wire (finCongr (Nat.add_zero 0))) := rfl
theorem zStateLayer_zero (α : ℝ) : zStateLayer 0 α = id 0 := rfl
theorem zStateLayer_succ (n : ℕ) (α : ℝ) :
    zStateLayer (n + 1) α =
      comp (tens (zStateLayer n α) (zSpider 0 1 α)) (wire (finCongr (Nat.add_zero 0))) := rfl
theorem zEffectLayer_zero (α : ℝ) : zEffectLayer 0 α = id 0 := rfl
theorem zEffectLayer_succ (n : ℕ) (α : ℝ) :
    zEffectLayer (n + 1) α =
      comp (wire (finCongr (Nat.add_zero 0))) (tens (zEffectLayer n α) (zSpider 1 0 α)) := rfl

/-! ### 3. Linear-map semantics (`sem`) and equality up to nonzero scalar (`ScalarEq`) -/

/-- Equality of complex matrices up to a nonzero scalar factor (`∝`, Section 1). -/
@[expose] def ScalarEq {α β : Type*} (A B : Matrix α β ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ A = c • B

theorem ScalarEq.refl {α β : Type*} (A : Matrix α β ℂ) : ScalarEq A A :=
  ⟨1, one_ne_zero, by simp⟩

theorem ScalarEq.symm {α β : Type*} {A B : Matrix α β ℂ} (h : ScalarEq A B) : ScalarEq B A := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨c⁻¹, inv_ne_zero hc, by simp [smul_smul, inv_mul_cancel₀ hc]⟩

theorem ScalarEq.trans {α β : Type*} {A B C : Matrix α β ℂ}
    (h1 : ScalarEq A B) (h2 : ScalarEq B C) : ScalarEq A C := by
  rcases h1 with ⟨c₁, hc₁, rfl⟩
  rcases h2 with ⟨c₂, hc₂, rfl⟩
  exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by simp [smul_smul]⟩

theorem ScalarEq.mul {α β γ : Type*} [Fintype β] {A₁ A₂ : Matrix α β ℂ} {B₁ B₂ : Matrix β γ ℂ}
    (hA : ScalarEq A₁ A₂) (hB : ScalarEq B₁ B₂) : ScalarEq (A₁ * B₁) (A₂ * B₂) := by
  rcases hA with ⟨c₁, hc₁, rfl⟩
  rcases hB with ⟨c₂, hc₂, rfl⟩
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem ScalarEq.kronecker {α₁ β₁ α₂ β₂ : Type*}
    {A₁ A₂ : Matrix α₁ β₁ ℂ} {B₁ B₂ : Matrix α₂ β₂ ℂ}
    (hA : ScalarEq A₁ A₂) (hB : ScalarEq B₁ B₂) :
    ScalarEq (A₁ ⊗ₖ B₁) (A₂ ⊗ₖ B₂) := by
  rcases hA with ⟨c₁, hc₁, rfl⟩
  rcases hB with ⟨c₂, hc₂, rfl⟩
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem ScalarEq.submatrix {α β α' β' : Type*} {A B : Matrix α β ℂ}
    (h : ScalarEq A B) (f : α' → α) (g : β' → β) :
    ScalarEq (A.submatrix f g) (B.submatrix f g) := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨c, hc, rfl⟩

/-- Closed-form matrix of `n` parallel Hadamard gates `H^{⊗ n}`. -/
noncomputable def hadamardLayerMat (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦
    (∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1) *
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n

/-- Closed-form matrix of a `Z`-spider `zSpider m n α` (Eq. `eq:spiders`). -/
noncomputable def zSpiderMat (m n : ℕ) (α : ℝ) : Matrix (Fin n → Bool) (Fin m → Bool) ℂ :=
  Matrix.of fun y x ↦
    (if (∀ i : Fin m, x i = false) ∧ (∀ j : Fin n, y j = false) then (1 : ℂ) else 0) +
    (if (∀ i : Fin m, x i = true) ∧ (∀ j : Fin n, y j = true) then
      Complex.exp (Complex.I * (α : ℂ)) else 0)

/-- Standard linear-map semantics `⟦·⟧` of a ZX-diagram (Eq. `eq:spiders`). -/
noncomputable def sem : {m n : ℕ} → ZXDiagram m n → Matrix (Fin n → Bool) (Fin m → Bool) ℂ
  | _, _, wire e => Matrix.of fun y x ↦ if y ∘ e = x then 1 else 0
  | _, _, cup => Matrix.of fun y _ ↦ if y 0 = y 1 then 1 else 0
  | _, _, cap => Matrix.of fun _ x ↦ if x 0 = x 1 then 1 else 0
  | _, _, hadamard => (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  | _, _, zSpider m n α => zSpiderMat m n α
  | _, _, xSpider m n α => hadamardLayerMat n * zSpiderMat m n α * hadamardLayerMat m
  | _, _, comp g f => sem g * sem f
  | _, _, tens f g =>
      (sem f ⊗ₖ sem g).submatrix bitAppendEquiv.symm bitAppendEquiv.symm

@[simp]
theorem sem_comp {m k n : ℕ} (g : ZXDiagram k n) (f : ZXDiagram m k) :
    (comp g f).sem = g.sem * f.sem := by rfl

@[simp]
theorem sem_wire {m n : ℕ} (e : Fin m ≃ Fin n) (y : Fin n → Bool) (x : Fin m → Bool) :
    (wire e).sem y x = if y ∘ e = x then 1 else 0 := by rfl

theorem sem_cup_apply (y : Fin 2 → Bool) (x : Fin 0 → Bool) :
    cup.sem y x = if y 0 = y 1 then 1 else 0 := by rfl

theorem sem_cap_apply (y : Fin 0 → Bool) (x : Fin 2 → Bool) :
    cap.sem y x = if x 0 = x 1 then 1 else 0 := by rfl

theorem sem_hadamard_apply (y x : Fin 1 → Bool) :
    hadamard.sem y x =
      (if y 0 && x 0 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rfl

theorem sem_zSpider_apply (m n : ℕ) (α : ℝ) (y : Fin n → Bool) (x : Fin m → Bool) :
    (zSpider m n α).sem y x =
      (if (∀ i : Fin m, x i = false) ∧ (∀ j : Fin n, y j = false) then (1 : ℂ) else 0) +
      (if (∀ i : Fin m, x i = true) ∧ (∀ j : Fin n, y j = true) then
        Complex.exp (Complex.I * (α : ℂ)) else 0) := by rfl

theorem sem_id (n : ℕ) : (id n).sem = 1 := by
  ext y x
  simp only [id, sem_wire, Matrix.one_apply, Equiv.coe_refl, Function.comp_id]
  by_cases h : y = x <;> simp [h]

theorem sem_tens_apply {m₁ n₁ m₂ n₂ : ℕ} (f : ZXDiagram m₁ n₁) (g : ZXDiagram m₂ n₂)
    (y : Fin (n₁ + n₂) → Bool) (x : Fin (m₁ + m₂) → Bool) :
    (tens f g).sem y x = f.sem (bitLeft y) (bitLeft x) * g.sem (bitRight y) (bitRight x) := by
  rfl

theorem sem_hadamardLayer_eq (n : ℕ) : (hadamardLayer n).sem = hadamardLayerMat n := by
  induction n with
  | zero =>
    ext y x
    have hyx : y = x := funext fun i ↦ i.elim0
    subst hyx
    simp [hadamardLayer, sem_id, hadamardLayerMat]
  | succ n ih =>
    ext y x
    rw [hadamardLayer, sem_tens_apply, ih]
    simp only [hadamardLayerMat, Matrix.of_apply, sem_hadamard_apply]
    rw [Fin.prod_univ_castSucc, pow_succ]
    have hl : ∀ i : Fin n, bitLeft y i = y i.castSucc ∧ bitLeft x i = x i.castSucc :=
      fun _ ↦ ⟨rfl, rfl⟩
    have hr : bitRight y 0 = y (Fin.last n) ∧ bitRight x 0 = x (Fin.last n) := ⟨rfl, rfl⟩
    simp_rw [hl, hr]
    ring

theorem sem_hadamardLayer_apply (n : ℕ) (y x : Fin n → Bool) :
    (hadamardLayer n).sem y x =
      (∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  rw [sem_hadamardLayer_eq]; rfl

theorem sem_hadamardLayer_mul_self (n : ℕ) :
    (hadamardLayer n).sem * (hadamardLayer n).sem = 1 := by
  induction n with
  | zero => simp [hadamardLayer, sem_id]
  | succ n ih =>
    rw [hadamardLayer]
    have hmul : (tens (hadamardLayer n) hadamard).sem * (tens (hadamardLayer n) hadamard).sem =
        (tens (comp (hadamardLayer n) (hadamardLayer n)) (comp hadamard hadamard)).sem := by
      simp only [sem, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
    rw [hmul]
    ext y x
    rw [sem_tens_apply, sem_comp, ih, sem_comp]
    have hH : hadamard.sem * hadamard.sem = 1 := by
      have h := congrArg Subtype.val Cslib.Quantum.Gate.hadamard_mul_self
      rw [Submonoid.coe_mul, OneMemClass.coe_one] at h
      exact h
    rw [hH]
    simp only [Matrix.one_apply]
    have heq : (y = x) ↔ (bitLeft y = bitLeft x ∧ bitRight y = bitRight x) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        rw [← bitAppend_bitLeft_bitRight y, ← bitAppend_bitLeft_bitRight x, h1, h2]
    rw [if_congr heq rfl rfl]
    by_cases h1 : bitLeft y = bitLeft x <;> by_cases h2 : bitRight y = bitRight x <;> simp [h1, h2]

/-- Closed-form matrix entry of `xSpider m n α` via Hadamard conjugation of `zSpider m n α`. -/
theorem sem_xSpider_apply (m n : ℕ) (α : ℝ) (y : Fin n → Bool) (x : Fin m → Bool) :
    (xSpider m n α).sem y x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + n) *
        (1 + Complex.exp (Complex.I * (α : ℂ)) *
          (∏ j : Fin n, if y j then (-1 : ℂ) else 1) *
          (∏ i : Fin m, if x i then (-1 : ℂ) else 1)) := by
  have hx_eq : (xSpider m n α).sem =
      (hadamardLayer n).sem * (zSpider m n α).sem * (hadamardLayer m).sem := by
    rw [sem_hadamardLayer_eq, sem_hadamardLayer_eq]; rfl
  rw [hx_eq, Matrix.mul_apply]
  have hrow : ∀ w : Fin m → Bool,
      ((hadamardLayer n).sem * (zSpider m n α).sem) y w =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
          ((if ∀ i : Fin m, w i = false then 1 else 0) +
           (if ∀ i : Fin m, w i = true then
              Complex.exp (Complex.I * (α : ℂ)) * (∏ j : Fin n, if y j then (-1 : ℂ) else 1)
            else 0)) := by
    intro w
    rw [Matrix.mul_apply]
    have hterm : ∀ z : Fin n → Bool,
        (hadamardLayer n).sem y z * (zSpider m n α).sem z w =
        (if z = fun _ ↦ false then
          (if ∀ i, w i = false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n else 0) else 0) +
        (if z = fun _ ↦ true then
          (if ∀ i, w i = true then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * Complex.exp (Complex.I * (α : ℂ)) *
              (∏ j : Fin n, if y j then (-1 : ℂ) else 1)
          else 0) else 0) := by
      intro z
      rw [sem_hadamardLayer_apply, sem_zSpider_apply]
      have hz0 : (∀ j : Fin n, z j = false) ↔ z = fun _ ↦ false := ⟨funext, fun h j ↦ congrFun h j⟩
      have hz1 : (∀ j : Fin n, z j = true) ↔ z = fun _ ↦ true := ⟨funext, fun h j ↦ congrFun h j⟩
      rw [mul_add]
      congr 1
      · by_cases hz : z = fun _ ↦ false
        · subst hz; simp
        · have hnot : ¬ ∀ j : Fin n, z j = false := fun h ↦ hz (hz0.mp h)
          simp [hz, hnot]
      · by_cases hz : z = fun _ ↦ true
        · subst hz
          by_cases hw : ∀ i, w i = true
          · simp [hw]; ring
          · simp [hw]
        · have hnot : ¬ ∀ j : Fin n, z j = true := fun h ↦ hz (hz1.mp h)
          simp [hz, hnot]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_add]
    congr 1
    · split_ifs <;> ring
    · split_ifs <;> ring
  simp_rw [hrow, sem_hadamardLayer_apply]
  have hsum_term : ∀ w : Fin m → Bool,
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
        ((if ∀ i : Fin m, w i = false then 1 else 0) +
         (if ∀ i : Fin m, w i = true then
            Complex.exp (Complex.I * (α : ℂ)) * (∏ j : Fin n, if y j then (-1 : ℂ) else 1)
          else 0)) *
      ((∏ i : Fin m, if w i && x i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) =
      (if w = fun _ ↦ false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + n) else 0) +
      (if w = fun _ ↦ true then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + n) * Complex.exp (Complex.I * (α : ℂ)) *
          (∏ j : Fin n, if y j then (-1 : ℂ) else 1) * (∏ i : Fin m, if x i then (-1 : ℂ) else 1)
      else 0) := by
    intro w
    have hw0 : (∀ i : Fin m, w i = false) ↔ w = fun _ ↦ false := ⟨funext, fun h i ↦ congrFun h i⟩
    have hw1 : (∀ i : Fin m, w i = true) ↔ w = fun _ ↦ true := ⟨funext, fun h i ↦ congrFun h i⟩
    rw [mul_add, add_mul]
    congr 1
    · by_cases hw : w = fun _ ↦ false
      · subst hw; simp [pow_add]; ring
      · have hnot : ¬ ∀ i : Fin m, w i = false := fun h ↦ hw (hw0.mp h)
        simp [hw, hnot]
    · by_cases hw : w = fun _ ↦ true
      · subst hw; simp [pow_add]; ring
      · have hnot : ¬ ∀ i : Fin m, w i = true := fun h ↦ hw (hw1.mp h)
        simp [hw, hnot]
  simp_rw [hsum_term]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Parity sign product `∏ i, (-1)^{x_i}` equals `(-1)^{∑ x_i}`. -/
private theorem zmod2_cases (v : ZMod 2) : v = 0 ∨ v = 1 := by
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem prod_neg_one_eq_parity {n : ℕ} (x : Fin n → Bool) :
    (∏ i : Fin n, if x i then (-1 : ℂ) else 1) =
      if (∑ i : Fin n, boolToZMod2 (x i)) = 1 then -1 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, ih]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_cases (∑ i : Fin n, boolToZMod2 (x i.castSucc)) with hs | hs <;>
      cases x (Fin.last n) <;> simp [hs, h11]

/-- Closed-form matrix entry of a phase-free `X`-spider `xSpider m n 0`: nonzero iff the total
input parity equals the total output parity. -/
theorem sem_xSpider_zero_apply (m n : ℕ) (y : Fin n → Bool) (x : Fin m → Bool) :
    (xSpider m n 0).sem y x =
      if (∑ j : Fin n, boolToZMod2 (y j)) = (∑ i : Fin m, boolToZMod2 (x i)) then
        2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + n)
      else 0 := by
  rw [sem_xSpider_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    prod_neg_one_eq_parity y, prod_neg_one_eq_parity x]
  rcases zmod2_cases (∑ j : Fin n, boolToZMod2 (y j)) with hy | hy <;>
    rcases zmod2_cases (∑ i : Fin m, boolToZMod2 (x i)) with hx | hx <;>
    simp [hy, hx] <;> ring

/-- Exact matrix entry of `xSpider 1 1 π` (Pauli `X`). -/
theorem sem_xSpider_pi_apply (y x : Fin 1 → Bool) :
    (xSpider 1 1 π).sem y x = if y 0 = !x 0 then 1 else 0 := by
  rw [sem_xSpider_apply]
  have hpi : Complex.exp (Complex.I * (π : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_pi, Complex.sin_pi]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (1 + 1) = (2 : ℂ)⁻¹ := by
    rw [pow_two, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  rw [hpi, hsq]
  simp only [Fin.prod_univ_one]
  cases y 0 <;> cases x 0 <;> norm_num

/-! ### 4. The Clifford ZX-Calculus (Figure 1, `fig:zx-rules`) -/

/-- The **Clifford ZX-calculus** equivalence relation on `ZXDiagram m n`, generated by the
symmetric monoidal PROP axioms ("only connectivity matters") and the 7 Clifford rules of
Figure 1 (`fig:zx-rules`): spider fusion, colour change, `π`-copy, strong complementarity
(bialgebra + copy), identity, H-cancellation, and Euler decomposition of `H`. -/
inductive CliffordZXEq : {m n : ℕ} → ZXDiagram m n → ZXDiagram m n → Prop
  -- Equivalence & congruence
  | refl {m n : ℕ} (d : ZXDiagram m n) : CliffordZXEq d d
  | symm {m n : ℕ} {d₁ d₂ : ZXDiagram m n} : CliffordZXEq d₁ d₂ → CliffordZXEq d₂ d₁
  | trans {m n : ℕ} {d₁ d₂ d₃ : ZXDiagram m n} :
      CliffordZXEq d₁ d₂ → CliffordZXEq d₂ d₃ → CliffordZXEq d₁ d₃
  | comp_cong {m k n : ℕ} {g₁ g₂ : ZXDiagram k n} {f₁ f₂ : ZXDiagram m k} :
      CliffordZXEq g₁ g₂ → CliffordZXEq f₁ f₂ → CliffordZXEq (comp g₁ f₁) (comp g₂ f₂)
  | tens_cong {m₁ n₁ m₂ n₂ : ℕ} {f₁ f₂ : ZXDiagram m₁ n₁} {g₁ g₂ : ZXDiagram m₂ n₂} :
      CliffordZXEq f₁ f₂ → CliffordZXEq g₁ g₂ → CliffordZXEq (tens f₁ g₁) (tens f₂ g₂)
  -- Symmetric monoidal PROP ("only connectivity matters")
  | comp_assoc {m k l n : ℕ} (h : ZXDiagram l n) (g : ZXDiagram k l) (f : ZXDiagram m k) :
      CliffordZXEq (comp h (comp g f)) (comp (comp h g) f)
  | id_comp {m n : ℕ} (f : ZXDiagram m n) : CliffordZXEq (comp (id n) f) f
  | comp_id {m n : ℕ} (f : ZXDiagram m n) : CliffordZXEq (comp f (id m)) f
  | wire_comp {m k n : ℕ} (e₁ : Fin m ≃ Fin k) (e₂ : Fin k ≃ Fin n) :
      CliffordZXEq (comp (wire e₂) (wire e₁)) (wire (e₁.trans e₂))
  | wire_tens {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
      CliffordZXEq (tens (wire e₁) (wire e₂)) (wire (finAddCongr e₁ e₂))
  | tens_comp {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
      (g₁ : ZXDiagram k₁ n₁) (f₁ : ZXDiagram m₁ k₁)
      (g₂ : ZXDiagram k₂ n₂) (f₂ : ZXDiagram m₂ k₂) :
      CliffordZXEq (comp (tens g₁ g₂) (tens f₁ f₂)) (tens (comp g₁ f₁) (comp g₂ f₂))
  | tens_assoc {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
      (f : ZXDiagram m₁ n₁) (g : ZXDiagram m₂ n₂) (h : ZXDiagram m₃ n₃) :
      CliffordZXEq
        (comp (wire (finCongr (Nat.add_assoc n₁ n₂ n₃))) (tens (tens f g) h))
        (comp (tens f (tens g h)) (wire (finCongr (Nat.add_assoc m₁ m₂ m₃))))
  | tens_zero_left {m n : ℕ} (f : ZXDiagram m n) :
      CliffordZXEq
        (comp (wire (finCongr (Nat.zero_add n))) (tens (id 0) f))
        (comp f (wire (finCongr (Nat.zero_add m))))
  | tens_zero_right {m n : ℕ} (f : ZXDiagram m n) :
      CliffordZXEq
        (comp (wire (finCongr (Nat.add_zero n))) (tens f (id 0)))
        (comp f (wire (finCongr (Nat.add_zero m))))
  | tens_swap {m₁ n₁ m₂ n₂ : ℕ} (f : ZXDiagram m₁ n₁) (g : ZXDiagram m₂ n₂) :
      CliffordZXEq
        (comp (wire (blockSwap n₁ n₂)) (tens f g))
        (comp (tens g f) (wire (blockSwap m₁ m₂)))
  -- Compact closed / wire symmetry of spiders
  | cup_eq_zSpider : CliffordZXEq cup (zSpider 0 2 0)
  | cap_eq_zSpider : CliffordZXEq cap (zSpider 2 0 0)
  | hadamard_cup : CliffordZXEq (comp (tens hadamard hadamard) cup) cup
  | hadamard_cap : CliffordZXEq (comp cap (tens hadamard hadamard)) cap
  | zSpider_perm {m n : ℕ} (e₁ : Equiv.Perm (Fin m)) (e₂ : Equiv.Perm (Fin n)) (α : ℝ) :
      CliffordZXEq (comp (wire e₂) (comp (zSpider m n α) (wire e₁))) (zSpider m n α)
  -- Rule 1: Spider fusion (f) + self-loop + 2π periodicity + nonzero scalar removal
  | zSpider_fuse (m₁ n₁ m₂ n₂ : ℕ) (α β : ℝ) :
      CliffordZXEq
        (comp (tens (id n₁) (zSpider (1 + m₂) n₂ β))
          (comp (wire (finCongr (Nat.add_assoc n₁ 1 m₂)))
            (tens (zSpider m₁ (n₁ + 1) α) (id m₂))))
        (zSpider (m₁ + m₂) (n₁ + n₂) (α + β))
  | zSpider_selfLoop (m n : ℕ) (α : ℝ) :
      CliffordZXEq
        (comp (wire (finCongr (Nat.add_zero n)))
          (comp (tens (id n) cap) (zSpider m (n + 2) α)))
        (zSpider m n α)
  | zSpider_period (m n : ℕ) (α : ℝ) :
      CliffordZXEq (zSpider m n (α + 2 * π)) (zSpider m n α)
  | zSpider_zero_scalar : CliffordZXEq (zSpider 0 0 0) (id 0)
  -- Rule 2: Colour change (h)
  | color_change (m n : ℕ) (α : ℝ) :
      CliffordZXEq (xSpider m n α) (comp (hadamardLayer n) (comp (zSpider m n α) (hadamardLayer m)))
  -- Rule 3: π-copy (π)
  | pi_copy (n : ℕ) (α : ℝ) :
      CliffordZXEq (comp (zSpider 1 n α) (xSpider 1 1 π))
        (comp (xGateLayer n π) (zSpider 1 n (-α)))
  -- Rule 4: Strong complementarity (b) = copy + bialgebra
  | copy_state (n : ℕ) (α : ℝ) :
      CliffordZXEq (comp (zSpider 1 n α) (xSpider 0 1 0)) (xStateLayer n 0)
  | copy_effect (m : ℕ) (α : ℝ) :
      CliffordZXEq (comp (xSpider 1 0 0) (zSpider m 1 α)) (xEffectLayer m 0)
  | bialgebra :
      CliffordZXEq (comp (zSpider 1 2 0) (xSpider 2 1 0))
        (comp (tens (xSpider 2 1 0) (xSpider 2 1 0))
          (comp (wire bialgPerm) (tens (zSpider 1 2 0) (zSpider 1 2 0))))
  -- Rule 5: Identity (id)
  | zSpider_id : CliffordZXEq (zSpider 1 1 0) (id 1)
  -- Rule 6: H-cancellation (hh)
  | hadamard_cancel : CliffordZXEq (comp hadamard hadamard) (id 1)
  -- Rule 7: Euler decomposition of H (eu)
  | euler :
      CliffordZXEq hadamard
        (comp (zSpider 1 1 (π / 2)) (comp (xSpider 1 1 (π / 2)) (zSpider 1 1 (π / 2))))

/-! ### 5. Soundness of `CliffordZXEq` with respect to `ScalarEq` -/

private theorem sem_xStateLayer_zero (n : ℕ) (y : Fin n → Bool) (x : Fin 0 → Bool) :
    (xStateLayer n 0).sem y x =
      if ∀ j : Fin n, y j = false then (Real.sqrt 2 : ℂ) ^ n else 0 := by
  induction n generalizing x with
  | zero =>
    have hx : x = fun i ↦ i.elim0 := funext fun i ↦ i.elim0
    have hy : y = fun i ↦ i.elim0 := funext fun i ↦ i.elim0
    subst hx; subst hy
    simp [xStateLayer, sem_id]
  | succ n ih =>
    rw [xStateLayer, sem_comp, Matrix.mul_apply]
    have huniq : ∀ z : Fin (0 + 0) → Bool, z = fun i ↦ i.elim0 := fun z ↦ funext fun i ↦ i.elim0
    rw [Finset.sum_eq_single (fun i ↦ i.elim0)]
    · rw [sem_tens_apply, ih, sem_xSpider_zero_apply, sem_wire]
      have hw : (fun i : Fin (0 + 0) ↦ i.elim0) ∘ finCongr (Nat.add_zero 0) = x :=
        funext fun i ↦ i.elim0
      simp only [hw, ↓reduceIte, mul_one]
      have hsq : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (0 + 1) = (Real.sqrt 2 : ℂ) := by
        rw [zero_add, pow_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
        congr 1
        have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        field_simp [hpos.ne']
        exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
      have h0sum : (∑ i : Fin 0, boolToZMod2 (bitRight (fun i : Fin (0 + 0) ↦ i.elim0) i)) = 0 :=
        Finset.sum_empty
      have h1sum : (∑ j : Fin 1, boolToZMod2 (bitRight y j)) = boolToZMod2 (y (Fin.last n)) := by
        rw [Fin.sum_univ_one]; rfl
      rw [h0sum, h1sum, hsq]
      have hall : (∀ j : Fin (n + 1), y j = false) ↔
          (∀ j : Fin n, bitLeft y j = false) ∧ y (Fin.last n) = false := by
        constructor
        · intro h; exact ⟨fun j ↦ h j.castSucc, h (Fin.last n)⟩
        · rintro ⟨hl, hr⟩ j
          refine Fin.lastCases hr (fun i ↦ hl i) j
      have hbool : (boolToZMod2 (y (Fin.last n)) = 0) ↔ y (Fin.last n) = false := by
        cases y (Fin.last n) <;> simp
      rw [if_congr hall rfl rfl, if_congr hbool rfl rfl, pow_succ]
      split_ifs <;> simp_all
    · intro z _ hz; exact absurd (huniq z) hz
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem sem_xEffectLayer_zero (m : ℕ) (y : Fin 0 → Bool) (x : Fin m → Bool) :
    (xEffectLayer m 0).sem y x =
      if ∀ i : Fin m, x i = false then (Real.sqrt 2 : ℂ) ^ m else 0 := by
  induction m generalizing y with
  | zero =>
    have hx : x = fun i ↦ i.elim0 := funext fun i ↦ i.elim0
    have hy : y = fun i ↦ i.elim0 := funext fun i ↦ i.elim0
    subst hx; subst hy
    simp [xEffectLayer, sem_id]
  | succ m ih =>
    rw [xEffectLayer, sem_comp, Matrix.mul_apply]
    have huniq : ∀ z : Fin (0 + 0) → Bool, z = fun i ↦ i.elim0 := fun z ↦ funext fun i ↦ i.elim0
    rw [Finset.sum_eq_single (fun i ↦ i.elim0)]
    · rw [sem_wire, sem_tens_apply, ih, sem_xSpider_zero_apply]
      have hw : y ∘ finCongr (Nat.add_zero 0) = fun i : Fin (0 + 0) ↦ i.elim0 :=
        funext fun i ↦ i.elim0
      simp only [hw, ↓reduceIte, one_mul]
      have hsq : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (1 + 0) = (Real.sqrt 2 : ℂ) := by
        rw [add_zero, pow_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
        congr 1
        have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        field_simp [hpos.ne']
        exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
      have h0sum : (∑ j : Fin 0, boolToZMod2 (bitRight (fun i : Fin (0 + 0) ↦ i.elim0) j)) = 0 :=
        Finset.sum_empty
      have h1sum : (∑ i : Fin 1, boolToZMod2 (bitRight x i)) = boolToZMod2 (x (Fin.last m)) := by
        rw [Fin.sum_univ_one]; rfl
      rw [h0sum, h1sum, hsq]
      have hall : (∀ i : Fin (m + 1), x i = false) ↔
          (∀ i : Fin m, bitLeft x i = false) ∧ x (Fin.last m) = false := by
        constructor
        · intro h; exact ⟨fun i ↦ h i.castSucc, h (Fin.last m)⟩
        · rintro ⟨hl, hr⟩ i
          refine Fin.lastCases hr (fun k ↦ hl k) i
      have hbool : (0 = boolToZMod2 (x (Fin.last m))) ↔ x (Fin.last m) = false := by
        cases x (Fin.last m) <;> simp
      rw [if_congr hall rfl rfl, if_congr hbool rfl rfl, pow_succ]
      split_ifs <;> simp_all
    · intro z _ hz; exact absurd (huniq z) hz
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem sem_xGateLayer_pi (n : ℕ) (y x : Fin n → Bool) :
    (xGateLayer n π).sem y x = if y = fun i ↦ !x i then 1 else 0 := by
  induction n with
  | zero =>
    have h1 : y = x := funext fun i ↦ i.elim0
    have h2 : x = fun i ↦ !x i := funext fun i ↦ i.elim0
    rw [h1, ← h2]
    simp [xGateLayer, sem_id]
  | succ n ih =>
    rw [xGateLayer, sem_tens_apply, ih, sem_xSpider_pi_apply]
    have heq : (y = fun i ↦ !x i) ↔
        (bitLeft y = fun i ↦ !bitLeft x i) ∧ bitRight y 0 = !bitRight x 0 := by
      constructor
      · intro h
        refine ⟨funext fun i ↦ congrFun h i.castSucc, congrFun h (Fin.last n)⟩
      · rintro ⟨hl, hr⟩
        ext k
        refine Fin.lastCases hr (fun i ↦ congrFun hl i) k
    rw [if_congr heq rfl rfl]
    split_ifs <;> simp_all

/-- **Soundness of the Clifford ZX-calculus**: every equation provable in `CliffordZXEq` holds
for the linear-map semantics `sem` up to a nonzero complex scalar. -/
theorem CliffordZXEq.sound {m n : ℕ} {d₁ d₂ : ZXDiagram m n} (h : CliffordZXEq d₁ d₂) :
    ScalarEq d₁.sem d₂.sem := by
  induction h with
  | refl d => exact ScalarEq.refl d.sem
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_cong _ _ ihg ihf => exact ihg.mul ihf
  | tens_cong _ _ ihf ihg => exact (ihf.kronecker ihg).submatrix _ _
  | comp_assoc h g f =>
    exact ⟨1, one_ne_zero, by simp [sem, Matrix.mul_assoc]⟩
  | id_comp f =>
    exact ⟨1, one_ne_zero, by simp [sem_id]⟩
  | comp_id f =>
    exact ⟨1, one_ne_zero, by simp [sem_id]⟩
  | wire_comp e₁ e₂ =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    rw [sem_comp, Matrix.mul_apply, sem_wire]
    rw [Finset.sum_eq_single (y ∘ e₂)]
    · simp only [sem_wire, ↓reduceIte, one_mul]
      rfl
    · intro z _ hz; simp [sem_wire, Ne.symm hz]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | wire_tens e₁ e₂ =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    rw [sem_tens_apply, sem_wire, sem_wire, sem_wire]
    have hiff : (y ∘ finAddCongr e₁ e₂ = x) ↔
        (bitLeft y ∘ e₁ = bitLeft x ∧ bitRight y ∘ e₂ = bitRight x) := by
      constructor
      · intro h
        refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
        · have hi := congrFun h (Fin.castAdd _ i)
          simpa [finAddCongr, bitLeft, finSumFinEquiv_symm_apply_castAdd] using hi
        · have hj := congrFun h (Fin.natAdd _ j)
          simpa [finAddCongr, bitRight, finSumFinEquiv_symm_apply_natAdd] using hj
      · rintro ⟨h1, h2⟩
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · have hi := congrFun h1 i
          simpa [finAddCongr, bitLeft, finSumFinEquiv_symm_apply_castAdd] using hi
        · have hj := congrFun h2 j
          simpa [finAddCongr, bitRight, finSumFinEquiv_symm_apply_natAdd] using hj
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp_all
  | tens_comp g₁ f₁ g₂ f₂ =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    simp only [sem, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
  | tens_assoc f g h =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    rw [sem_comp, sem_comp, Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (y ∘ finCongr (Nat.add_assoc _ _ _))]
    · rw [Finset.sum_eq_single (x ∘ (finCongr (Nat.add_assoc _ _ _)).symm)]
      · simp only [sem_wire, ↓reduceIte, one_mul, sem_tens_apply]
        have hcomp : (x ∘ (finCongr (Nat.add_assoc _ _ _)).symm) ∘ finCongr (Nat.add_assoc _ _ _) =
            x := by ext i; simp
        simp only [hcomp, ↓reduceIte, mul_one]
        have hl1 : bitLeft (bitLeft (y ∘ finCongr (Nat.add_assoc _ _ _))) = bitLeft y := by
          ext i; rfl
        have hr1 : bitRight (bitLeft (y ∘ finCongr (Nat.add_assoc _ _ _))) =
            bitLeft (bitRight y) := by
          ext i; exact congrArg y (Fin.ext (by simp))
        have hr2 : bitRight (y ∘ finCongr (Nat.add_assoc _ _ _)) = bitRight (bitRight y) := by
          ext i; exact congrArg y (Fin.ext (by simp [Nat.add_assoc]))
        have hxl1 : bitLeft (bitLeft x) =
            bitLeft (x ∘ (finCongr (Nat.add_assoc _ _ _)).symm) := by
          ext i; rfl
        have hxr1 : bitRight (bitLeft x) =
            bitLeft (bitRight (x ∘ (finCongr (Nat.add_assoc _ _ _)).symm)) := by
          ext i; exact congrArg x (Fin.ext (by simp))
        have hxr2 : bitRight x =
            bitRight (bitRight (x ∘ (finCongr (Nat.add_assoc _ _ _)).symm)) := by
          ext i; exact congrArg x (Fin.ext (by simp [Nat.add_assoc]))
        rw [hl1, hr1, hr2, hxl1, hxr1, hxr2]; ring
      · intro z _ hz
        have hne : z ∘ finCongr (Nat.add_assoc _ _ _) ≠ x := fun heq ↦ hz (by
          ext i; have := congrFun heq ((finCongr (Nat.add_assoc _ _ _)).symm i); simpa using this)
        simp [sem_wire, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hz; simp [sem_wire, Ne.symm hz]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | tens_zero_left f =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    rw [sem_comp, sem_comp, Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (y ∘ finCongr (Nat.zero_add _))]
    · rw [Finset.sum_eq_single (x ∘ (finCongr (Nat.zero_add _)).symm)]
      · simp only [sem_wire, ↓reduceIte, one_mul, sem_tens_apply, sem_id]
        have hcomp : (x ∘ (finCongr (Nat.zero_add _)).symm) ∘ finCongr (Nat.zero_add _) = x := by
          ext i; simp
        simp only [hcomp, ↓reduceIte, mul_one]
        have h0 : bitLeft (y ∘ finCongr (Nat.zero_add _)) = bitLeft x := funext fun i ↦ i.elim0
        rw [h0, Matrix.one_apply_eq, one_mul]
        congr 1
        · ext i; simp [bitRight]
        · ext i; simp [bitRight]
      · intro z _ hz
        have hne : z ∘ finCongr (Nat.zero_add _) ≠ x := fun heq ↦ hz (by
          ext i; have := congrFun heq ((finCongr (Nat.zero_add _)).symm i); simpa using this)
        simp only [sem_wire, hne, ↓reduceIte, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hz; simp only [sem_wire, Ne.symm hz, ↓reduceIte, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | tens_zero_right f =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    rw [sem_comp, sem_comp, Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (y ∘ finCongr (Nat.add_zero _))]
    · rw [Finset.sum_eq_single (x ∘ (finCongr (Nat.add_zero _)).symm)]
      · simp only [sem_wire, ↓reduceIte, one_mul, sem_tens_apply, sem_id]
        have hcomp : (x ∘ (finCongr (Nat.add_zero _)).symm) ∘ finCongr (Nat.add_zero _) = x := by
          ext i; simp
        simp only [hcomp, ↓reduceIte, mul_one]
        have h0 : bitRight (y ∘ finCongr (Nat.add_zero _)) = bitRight x := funext fun i ↦ i.elim0
        rw [h0, Matrix.one_apply_eq, mul_one]
        rfl
      · intro z _ hz
        have hne : z ∘ finCongr (Nat.add_zero _) ≠ x := fun heq ↦ hz (by
          ext i; have := congrFun heq ((finCongr (Nat.add_zero _)).symm i); simpa using this)
        simp only [sem_wire, hne, ↓reduceIte, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hz; simp only [sem_wire, Ne.symm hz, ↓reduceIte, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | tens_swap f g =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    rw [sem_comp, sem_comp, Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (y ∘ blockSwap _ _)]
    · rw [Finset.sum_eq_single (x ∘ (blockSwap _ _).symm)]
      · simp only [sem_wire, ↓reduceIte, one_mul, sem_tens_apply]
        have hcomp : (x ∘ (blockSwap _ _).symm) ∘ blockSwap _ _ = x := by ext i; simp
        simp only [hcomp, ↓reduceIte, mul_one]
        have hl : bitLeft (y ∘ blockSwap _ _) = bitRight y := by
          ext i; simp [bitLeft, bitRight, blockSwap, finSumFinEquiv_symm_apply_castAdd]
        have hr : bitRight (y ∘ blockSwap _ _) = bitLeft y := by
          ext j; simp [bitLeft, bitRight, blockSwap, finSumFinEquiv_symm_apply_natAdd]
        have hxl : bitLeft (x ∘ (blockSwap _ _).symm) = bitRight x := by
          ext i; simp [bitLeft, bitRight, blockSwap, finSumFinEquiv_symm_apply_castAdd]
        have hxr : bitRight (x ∘ (blockSwap _ _).symm) = bitLeft x := by
          ext j; simp [bitLeft, bitRight, blockSwap, finSumFinEquiv_symm_apply_natAdd]
        rw [hl, hr, hxl, hxr, mul_comm]
      · intro z _ hz
        have hne : z ∘ blockSwap _ _ ≠ x := fun heq ↦ hz (by
          ext i; have := congrFun heq ((blockSwap _ _).symm i); simpa using this)
        simp [sem_wire, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hz; simp [sem_wire, Ne.symm hz]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | cup_eq_zSpider =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    rw [sem_cup_apply, sem_zSpider_apply]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      IsEmpty.forall_iff, true_and, Fin.forall_fin_two, Fin.isValue]
    cases y 0 <;> cases y 1 <;> simp
  | cap_eq_zSpider =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    rw [sem_cap_apply, sem_zSpider_apply]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      IsEmpty.forall_iff, and_true, Fin.forall_fin_two, Fin.isValue]
    cases x 0 <;> cases x 1 <;> simp
  | hadamard_cup =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    rw [sem_comp, Matrix.mul_apply]
    change (∑ z : Fin 2 → Bool, (tens hadamard hadamard).sem y z * (if z 0 = z 1 then 1 else 0)) =
      if y 0 = y 1 then 1 else 0
    have hsum : (∑ z : Fin 2 → Bool,
        (tens hadamard hadamard).sem y z * (if z 0 = z 1 then 1 else 0)) =
        (tens hadamard hadamard).sem y (fun _ ↦ false) +
        (tens hadamard hadamard).sem y (fun _ ↦ true) := by
      let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
        { toFun := fun z ↦ (z 0, z 1)
          invFun := fun p i ↦ if i = 0 then p.1 else p.2
          left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun p ↦ by ext <;> rfl }
      rw [Fintype.sum_equiv eqv _ (fun p : Bool × Bool ↦
        (tens hadamard hadamard).sem y (eqv.symm p) * (if p.1 = p.2 then 1 else 0)) (fun z ↦ by
          have hz : eqv.symm (eqv z) = z := eqv.left_inv z
          rw [hz]; rfl), Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, mul_one,
        mul_zero, add_zero, zero_add]
      have hf : eqv.symm (false, false) = fun _ ↦ false := by ext i; fin_cases i <;> rfl
      have ht : eqv.symm (true, true) = fun _ ↦ true := by ext i; fin_cases i <;> rfl
      rw [hf, ht, add_comm]
    rw [hsum, sem_tens_apply, sem_tens_apply]
    have h2 : (((Real.sqrt 2 : ℂ)⁻¹) : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
      have hr : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast; ring
      simpa using hr
    have hH : ∀ a b : Bool, hadamard.sem (fun _ ↦ a) (fun _ ↦ b) =
        (if a && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := fun _ _ ↦ rfl
    have hl0 : bitLeft y = fun _ ↦ y 0 := by ext i; fin_cases i; rfl
    have hr0 : bitRight y = fun _ ↦ y 1 := by ext i; fin_cases i; rfl
    rw [hl0, hr0]
    have hfl : bitLeft (fun _ : Fin (1 + 1) ↦ false) = fun _ ↦ false := rfl
    have hfr : bitRight (fun _ : Fin (1 + 1) ↦ false) = fun _ ↦ false := rfl
    have htl : bitLeft (fun _ : Fin (1 + 1) ↦ true) = fun _ ↦ true := rfl
    have htr : bitRight (fun _ : Fin (1 + 1) ↦ true) = fun _ ↦ true := rfl
    rw [hfl, hfr, htl, htr, hH, hH, hH, hH]
    cases y 0 <;> cases y 1 <;> simp <;> linear_combination 2 * h2
  | hadamard_cap =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    rw [sem_comp, Matrix.mul_apply]
    change (∑ z : Fin 2 → Bool, (if z 0 = z 1 then 1 else 0) * (tens hadamard hadamard).sem z x) =
      if x 0 = x 1 then 1 else 0
    have hsum : (∑ z : Fin 2 → Bool,
        (if z 0 = z 1 then 1 else 0) * (tens hadamard hadamard).sem z x) =
        (tens hadamard hadamard).sem (fun _ ↦ false) x +
        (tens hadamard hadamard).sem (fun _ ↦ true) x := by
      let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
        { toFun := fun z ↦ (z 0, z 1)
          invFun := fun p i ↦ if i = 0 then p.1 else p.2
          left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun p ↦ by ext <;> rfl }
      rw [Fintype.sum_equiv eqv _ (fun p : Bool × Bool ↦
        (if p.1 = p.2 then 1 else 0) * (tens hadamard hadamard).sem (eqv.symm p) x) (fun z ↦ by
          have hz : eqv.symm (eqv z) = z := eqv.left_inv z
          rw [hz]; rfl), Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, one_mul,
        zero_mul, add_zero, zero_add]
      have hf : eqv.symm (false, false) = fun _ ↦ false := by ext i; fin_cases i <;> rfl
      have ht : eqv.symm (true, true) = fun _ ↦ true := by ext i; fin_cases i <;> rfl
      rw [hf, ht, add_comm]
    rw [hsum, sem_tens_apply, sem_tens_apply]
    have h2 : (((Real.sqrt 2 : ℂ)⁻¹) : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
      have hr : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast; ring
      simpa using hr
    have hH : ∀ a b : Bool, hadamard.sem (fun _ ↦ a) (fun _ ↦ b) =
        (if a && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := fun _ _ ↦ rfl
    have hl0 : bitLeft x = fun _ ↦ x 0 := by ext i; fin_cases i; rfl
    have hr0 : bitRight x = fun _ ↦ x 1 := by ext i; fin_cases i; rfl
    rw [hl0, hr0]
    have hfl : bitLeft (fun _ : Fin (1 + 1) ↦ false) = fun _ ↦ false := rfl
    have hfr : bitRight (fun _ : Fin (1 + 1) ↦ false) = fun _ ↦ false := rfl
    have htl : bitLeft (fun _ : Fin (1 + 1) ↦ true) = fun _ ↦ true := rfl
    have htr : bitRight (fun _ : Fin (1 + 1) ↦ true) = fun _ ↦ true := rfl
    rw [hfl, hfr, htl, htr, hH, hH, hH, hH]
    cases x 0 <;> cases x 1 <;> simp <;> linear_combination 2 * h2
  | zSpider_perm e₁ e₂ α =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    rw [sem_comp, sem_comp, Matrix.mul_apply]
    rw [Finset.sum_eq_single (y ∘ e₂)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ e₁.symm)]
      · simp only [sem_wire, ↓reduceIte, one_mul]
        have hcomp : (x ∘ e₁.symm) ∘ e₁ = x := by ext i; simp
        simp only [hcomp, ↓reduceIte, mul_one]
        have hf1 : (∀ i, (x ∘ e₁.symm) i = false) ↔ ∀ i, x i = false :=
          (Equiv.forall_congr_left e₁ (p := fun i ↦ x i = false)).symm
        have hf2 : (∀ j, (y ∘ e₂) j = false) ↔ ∀ j, y j = false :=
          (Equiv.forall_congr_left e₂.symm (p := fun j ↦ y j = false)).symm
        have ht1 : (∀ i, (x ∘ e₁.symm) i = true) ↔ ∀ i, x i = true :=
          (Equiv.forall_congr_left e₁ (p := fun i ↦ x i = true)).symm
        have ht2 : (∀ j, (y ∘ e₂) j = true) ↔ ∀ j, y j = true :=
          (Equiv.forall_congr_left e₂.symm (p := fun j ↦ y j = true)).symm
        simp only [sem_zSpider_apply, hf1, hf2, ht1, ht2]
      · intro z _ hz
        have hne : z ∘ e₁ ≠ x := fun heq ↦ hz (by
          ext i
          have h := congrFun heq (e₁.symm i)
          simpa using h)
        simp only [sem_wire, hne, ↓reduceIte, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hz; simp only [sem_wire, Ne.symm hz, ↓reduceIte, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | zSpider_fuse m₁ n₁ m₂ n₂ α β =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    rw [sem_comp, sem_comp, Matrix.mul_apply]
    -- Collapse the middle wire reindex
    have hmid : ∀ z : Fin (n₁ + (1 + m₂)) → Bool,
        ((wire (finCongr (Nat.add_assoc n₁ 1 m₂))).sem *
          (tens (zSpider m₁ (n₁ + 1) α) (id m₂)).sem) z x =
        (tens (zSpider m₁ (n₁ + 1) α) (id m₂)).sem
          (z ∘ finCongr (Nat.add_assoc n₁ 1 m₂)) x := by
      intro z
      rw [Matrix.mul_apply, Finset.sum_eq_single (z ∘ finCongr (Nat.add_assoc n₁ 1 m₂))]
      · simp [sem_wire]
      · intro w _ hw; simp only [sem_wire, Ne.symm hw, ↓reduceIte, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hmid, sem_tens_apply, sem_id]
    have hidx_r : ∀ i : Fin m₂,
        finCongr (Nat.add_assoc n₁ 1 m₂) (Fin.natAdd (n₁ + 1) i) =
          Fin.natAdd n₁ (Fin.natAdd 1 i) := fun i ↦
      Fin.ext (by simp [Nat.add_assoc])
    have hidx_mid :
        finCongr (Nat.add_assoc n₁ 1 m₂) (Fin.castAdd m₂ (Fin.last n₁)) =
          Fin.natAdd n₁ (Fin.castAdd m₂ 0) :=
      Fin.ext (by simp)
    have hidx_l : ∀ i : Fin n₁,
        finCongr (Nat.add_assoc n₁ 1 m₂) (Fin.castAdd m₂ i.castSucc) =
          Fin.castAdd (1 + m₂) i := fun i ↦
      Fin.ext (by simp)
    let z0 : Fin (n₁ + (1 + m₂)) → Bool :=
      bitAppend (bitLeft y) (bitAppend (fun _ : Fin 1 ↦ false) (bitRight x))
    let z1 : Fin (n₁ + (1 + m₂)) → Bool :=
      bitAppend (bitLeft y) (bitAppend (fun _ : Fin 1 ↦ true) (bitRight x))
    have hz_ne : z0 ≠ z1 := by
      intro h
      have := congrFun h (Fin.natAdd n₁ (Fin.castAdd m₂ 0))
      simp [z0, z1, bitAppend] at this
    have hsum : (∑ z : Fin (n₁ + (1 + m₂)) → Bool,
        (1 : Matrix _ _ ℂ) (bitLeft y) (bitLeft z) *
          (zSpider (1 + m₂) n₂ β).sem (bitRight y) (bitRight z) *
        ((zSpider m₁ (n₁ + 1) α).sem (bitLeft (z ∘ finCongr (Nat.add_assoc n₁ 1 m₂))) (bitLeft x) *
          (1 : Matrix _ _ ℂ) (bitRight (z ∘ finCongr (Nat.add_assoc n₁ 1 m₂))) (bitRight x))) =
        (zSpider (1 + m₂) n₂ β).sem (bitRight y) (bitRight z0) *
          (zSpider m₁ (n₁ +
            1) α).sem (bitLeft (z0 ∘ finCongr (Nat.add_assoc n₁ 1 m₂))) (bitLeft x) +
        (zSpider (1 + m₂) n₂ β).sem (bitRight y) (bitRight z1) *
          (zSpider m₁ (n₁ +
            1) α).sem (bitLeft (z1 ∘ finCongr (Nat.add_assoc n₁ 1 m₂))) (bitLeft x) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({z0, z1} : Finset _))]
      · rw [Finset.sum_pair hz_ne]
        have hl0 : bitLeft z0 = bitLeft y := bitLeft_bitAppend _ _
        have hl1 : bitLeft z1 = bitLeft y := bitLeft_bitAppend _ _
        have hr0 : bitRight (z0 ∘ finCongr (Nat.add_assoc n₁ 1 m₂)) = bitRight x := by
          ext i; simp only [bitRight, Function.comp_apply, hidx_r, z0, bitAppend,
            Fin.addCases_right]
        have hr1 : bitRight (z1 ∘ finCongr (Nat.add_assoc n₁ 1 m₂)) = bitRight x := by
          ext i; simp only [bitRight, Function.comp_apply, hidx_r, z1, bitAppend,
            Fin.addCases_right]
        rw [hl0, hl1, hr0, hr1, Matrix.one_apply_eq, Matrix.one_apply_eq]
        ring
      · intro z _ hzn
        by_cases hl : bitLeft y = bitLeft z
        · by_cases hr : bitRight (z ∘ finCongr (Nat.add_assoc n₁ 1 m₂)) = bitRight x
          · exfalso
            apply hzn
            rw [Finset.mem_insert, Finset.mem_singleton]
            rcases Bool.eq_false_or_eq_true (z (Fin.natAdd n₁ (Fin.castAdd m₂ 0))) with hb | hb
            · right
              ext k
              refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
              · have := congrFun hl i; simpa [z1, bitLeft, bitAppend] using this.symm
              · refine Fin.addCases (fun u ↦ ?_) (fun v ↦ ?_) j
                · fin_cases u; simpa [z1, bitAppend] using hb
                · have hv := congrFun hr v
                  simp only [bitRight, Function.comp_apply, hidx_r] at hv
                  simpa [z1, bitAppend, bitRight] using hv
            · left
              ext k
              refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
              · have := congrFun hl i; simpa [z0, bitLeft, bitAppend] using this.symm
              · refine Fin.addCases (fun u ↦ ?_) (fun v ↦ ?_) j
                · fin_cases u; simpa [z0, bitAppend] using hb
                · have hv := congrFun hr v
                  simp only [bitRight, Function.comp_apply, hidx_r] at hv
                  simpa [z0, bitAppend, bitRight] using hv
          · simp [Matrix.one_apply_ne hr]
        · simp [Matrix.one_apply_ne hl]
    rw [hsum]
    have h0_true : ¬ ∀ i : Fin (1 + m₂), bitRight z0 i = true := fun h ↦ by
      have := h (Fin.castAdd m₂ 0); simp [z0, bitRight, bitAppend] at this
    have h1_false : ¬ ∀ i : Fin (1 + m₂), bitRight z1 i = false := fun h ↦ by
      have := h (Fin.castAdd m₂ 0); simp [z1, bitRight, bitAppend] at this
    have h0_true' : ¬ ∀ j : Fin (n₁ + 1), bitLeft (z0 ∘ finCongr (Nat.add_assoc n₁ 1 m₂)) j =
      true :=
      fun h ↦ by
        have := h (Fin.last n₁)
        simp only [bitLeft, Function.comp_apply, hidx_mid, z0, bitAppend, Fin.addCases_right,
          Fin.addCases_left, Bool.false_eq_true] at this
    have h1_false' : ¬ ∀ j : Fin (n₁ + 1), bitLeft (z1 ∘ finCongr (Nat.add_assoc n₁ 1 m₂)) j =
      false :=
      fun h ↦ by
        have := h (Fin.last n₁)
        simp only [bitLeft, Function.comp_apply, hidx_mid, z1, bitAppend, Fin.addCases_right,
          Fin.addCases_left, Bool.true_eq_false] at this
    have hall_f_x : (∀ i : Fin (m₁ + m₂), x i = false) ↔
        (∀ i : Fin m₁, bitLeft x i = false) ∧ (∀ i : Fin (1 + m₂), bitRight z0 i = false) := by
      constructor
      · intro h
        refine ⟨fun i ↦ h (Fin.castAdd m₂ i), fun j ↦ ?_⟩
        refine Fin.addCases (fun _ ↦ by simp [z0, bitRight, bitAppend])
          (fun v ↦ by simpa [z0, bitRight, bitAppend] using h (Fin.natAdd m₁ v)) j
      · rintro ⟨h1, h2⟩ k
        refine Fin.addCases (fun i ↦ h1 i) (fun v ↦ ?_) k
        simpa [z0, bitRight, bitAppend] using h2 (Fin.natAdd 1 v)
    have hall_f_y : (∀ j : Fin (n₁ + n₂), y j = false) ↔
        (∀ j : Fin (n₁ + 1), bitLeft (z0 ∘ finCongr (Nat.add_assoc n₁ 1 m₂)) j = false) ∧
        (∀ j : Fin n₂, bitRight y j = false) := by
      constructor
      · intro h
        refine ⟨fun j ↦ ?_, fun j ↦ h (Fin.natAdd n₁ j)⟩
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [bitLeft, Function.comp_apply, hidx_mid, z0, bitAppend, Fin.addCases_right,
            Fin.addCases_left]
        · simp only [bitLeft, Function.comp_apply, hidx_l, z0, bitAppend, Fin.addCases_left]
          exact h (Fin.castAdd n₂ i)
      · rintro ⟨h1, h2⟩ k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ h2 j) k
        have hi := h1 i.castSucc
        simp only [bitLeft, Function.comp_apply, hidx_l, z0, bitAppend, Fin.addCases_left] at hi
        exact hi
    have hall_t_x : (∀ i : Fin (m₁ + m₂), x i = true) ↔
        (∀ i : Fin m₁, bitLeft x i = true) ∧ (∀ i : Fin (1 + m₂), bitRight z1 i = true) := by
      constructor
      · intro h
        refine ⟨fun i ↦ h (Fin.castAdd m₂ i), fun j ↦ ?_⟩
        refine Fin.addCases (fun _ ↦ by simp [z1, bitRight, bitAppend])
          (fun v ↦ by simpa [z1, bitRight, bitAppend] using h (Fin.natAdd m₁ v)) j
      · rintro ⟨h1, h2⟩ k
        refine Fin.addCases (fun i ↦ h1 i) (fun v ↦ ?_) k
        simpa [z1, bitRight, bitAppend] using h2 (Fin.natAdd 1 v)
    have hall_t_y : (∀ j : Fin (n₁ + n₂), y j = true) ↔
        (∀ j : Fin (n₁ + 1), bitLeft (z1 ∘ finCongr (Nat.add_assoc n₁ 1 m₂)) j = true) ∧
        (∀ j : Fin n₂, bitRight y j = true) := by
      constructor
      · intro h
        refine ⟨fun j ↦ ?_, fun j ↦ h (Fin.natAdd n₁ j)⟩
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [bitLeft, Function.comp_apply, hidx_mid, z1, bitAppend, Fin.addCases_right,
            Fin.addCases_left]
        · simp only [bitLeft, Function.comp_apply, hidx_l, z1, bitAppend, Fin.addCases_left]
          exact h (Fin.castAdd n₂ i)
      · rintro ⟨h1, h2⟩ k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ h2 j) k
        have hi := h1 i.castSucc
        simp only [bitLeft, Function.comp_apply, hidx_l, z1, bitAppend, Fin.addCases_left] at hi
        exact hi
    simp only [sem_zSpider_apply, h0_true, h1_false, h0_true', h1_false', false_and, and_false,
      ↓reduceIte, add_zero, zero_add, hall_f_x, hall_f_y, hall_t_x, hall_t_y, Complex.ofReal_add,
      mul_add, Complex.exp_add]
    congr 1
    · by_cases h1 : (∀ i : Fin m₁, bitLeft x i = false) <;>
        by_cases h2 : (∀ i : Fin (1 + m₂), bitRight z0 i = false) <;>
        by_cases h3 : (∀ j : Fin (n₁ + 1), bitLeft (z0 ∘ finCongr (Nat.add_assoc n₁ 1 m₂)) j =
          false) <;>
        by_cases h4 : (∀ j : Fin n₂, bitRight y j = false) <;>
        simp [h1, h2, h3, h4]
    · by_cases h1 : (∀ i : Fin m₁, bitLeft x i = true) <;>
        by_cases h2 : (∀ i : Fin (1 + m₂), bitRight z1 i = true) <;>
        by_cases h3 : (∀ j : Fin (n₁ + 1), bitLeft (z1 ∘ finCongr (Nat.add_assoc n₁ 1 m₂)) j =
          true) <;>
        by_cases h4 : (∀ j : Fin n₂, bitRight y j = true) <;>
        simp [h1, h2, h3, h4, mul_comm]
  | zSpider_selfLoop m n α =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    rw [sem_comp, sem_comp, Matrix.mul_apply]
    rw [Finset.sum_eq_single (y ∘ finCongr (Nat.add_zero n))]
    · simp only [sem_wire, ↓reduceIte, one_mul]
      rw [Matrix.mul_apply]
      let z0 : Fin (n + 2) → Bool := bitAppend y (fun _ : Fin 2 ↦ false)
      let z1 : Fin (n + 2) → Bool := bitAppend y (fun _ : Fin 2 ↦ true)
      have hz_ne : z0 ≠ z1 := fun h ↦ by
        have := congrFun h (Fin.natAdd n 0); simp [z0, z1] at this
      have hsum : (∑ z : Fin (n + 2) → Bool,
          (tens (id n) cap).sem (y ∘ finCongr (Nat.add_zero n)) z * (zSpider m (n + 2) α).sem z x) =
          (zSpider m (n + 2) α).sem z0 x + (zSpider m (n + 2) α).sem z1 x := by
        rw [← Finset.sum_subset (Finset.subset_univ ({z0, z1} : Finset _))]
        · rw [Finset.sum_pair hz_ne, sem_tens_apply, sem_tens_apply, sem_id]
          have hl : bitLeft (y ∘ finCongr (Nat.add_zero n)) = y := by ext i; simp [bitLeft]
          have hl0 : bitLeft z0 = y := bitLeft_bitAppend _ _
          have hl1 : bitLeft z1 = y := bitLeft_bitAppend _ _
          rw [hl, hl0, hl1, Matrix.one_apply_eq, sem_cap_apply, sem_cap_apply]
          simp [z0, z1, bitRight]
        · intro z _ hzn
          rw [sem_tens_apply, sem_id]
          have hl : bitLeft (y ∘ finCongr (Nat.add_zero n)) = y := by ext i; simp [bitLeft]
          rw [hl]
          by_cases hly : y = bitLeft z
          · by_cases hcap : bitRight z 0 = bitRight z 1
            · exfalso; apply hzn
              rw [Finset.mem_insert, Finset.mem_singleton]
              rcases Bool.eq_false_or_eq_true (bitRight z 0) with hb | hb
              · right; ext k
                refine Fin.addCases
                  (fun i ↦ by simpa [z1, bitAppend, bitLeft] using (congrFun hly i).symm)
                  (fun j ↦ by
                    fin_cases j
                    · simpa [z1, bitAppend, bitRight] using hb
                    · simpa [z1, bitAppend, bitRight] using hcap.symm.trans hb) k
              · left; ext k
                refine Fin.addCases
                  (fun i ↦ by simpa [z0, bitAppend, bitLeft] using (congrFun hly i).symm)
                  (fun j ↦ by
                    fin_cases j
                    · simpa [z0, bitAppend, bitRight] using hb
                    · simpa [z0, bitAppend, bitRight] using hcap.symm.trans hb) k
            · simp only [sem_cap_apply, hcap, ↓reduceIte, mul_zero, zero_mul]
          · simp [Matrix.one_apply_ne hly]
      rw [hsum]
      have h0t : ¬ ∀ j : Fin (n + 2), z0 j = true := fun h ↦ by
        have := h (Fin.natAdd n 0); simp [z0] at this
      have h1f : ¬ ∀ j : Fin (n + 2), z1 j = false := fun h ↦ by
        have := h (Fin.natAdd n 0); simp [z1] at this
      have h0f : (∀ j : Fin (n + 2), z0 j = false) ↔ ∀ j : Fin n, y j = false := by
        constructor
        · intro h j; simpa [z0, bitAppend] using h (Fin.castAdd 2 j)
        · intro h k; refine Fin.addCases (fun j ↦ by simpa [z0, bitAppend] using h j)
            (fun j ↦ by simp [z0]) k
      have h1t : (∀ j : Fin (n + 2), z1 j = true) ↔ ∀ j : Fin n, y j = true := by
        constructor
        · intro h j; simpa [z1, bitAppend] using h (Fin.castAdd 2 j)
        · intro h k; refine Fin.addCases (fun j ↦ by simpa [z1, bitAppend] using h j)
            (fun j ↦ by simp [z1]) k
      simp only [sem_zSpider_apply, h0t, h1f, and_false, ↓reduceIte, add_zero, zero_add, h0f, h1t]
    · intro z _ hz; simp only [sem_wire, Ne.symm hz, ↓reduceIte, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | zSpider_period m n α =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    simp only [sem_zSpider_apply]
    have hexp : Complex.exp (Complex.I * ((α + 2 * π : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (α : ℂ)) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
      have h2pi : Complex.exp (Complex.I * ((2 * π : ℝ) : ℂ)) = 1 := by
        rw [mul_comm, Complex.ofReal_mul, Complex.ofReal_ofNat]
        exact Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one]
    rw [hexp]
  | zSpider_zero_scalar =>
    refine ⟨2, by norm_num, ?_⟩
    ext y x
    have hyx : y = x := funext fun i ↦ i.elim0
    subst hyx
    simp [sem_zSpider_apply, sem_id]
    norm_num
  | color_change m n α =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, sem_comp, sem_comp, sem_hadamardLayer_eq, sem_hadamardLayer_eq]
    rw [← Matrix.mul_assoc]; rfl
  | pi_copy n α =>
    refine ⟨Complex.exp (Complex.I * (α : ℂ)), Complex.exp_ne_zero _, ?_⟩
    ext y x
    rw [sem_comp, sem_comp, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (fun _ ↦ !x 0)]
    · rw [Finset.sum_eq_single (fun i ↦ !y i)]
      · rw [sem_xSpider_pi_apply, sem_xGateLayer_pi]
        have h2 : (fun i ↦ !(fun j ↦ !y j) i) = y := by ext i; simp
        rw [h2]
        simp only [↓reduceIte, mul_one, one_mul]
        simp only [sem_zSpider_apply, Fin.forall_fin_one, Fin.isValue]
        have hnotf : (∀ j : Fin n, (!y j) = false) ↔ ∀ j : Fin n, y j = true := by
          simp
        have hnott : (∀ j : Fin n, (!y j) = true) ↔ ∀ j : Fin n, y j = false := by
          simp
        simp only [hnotf, hnott, Complex.ofReal_neg, mul_neg]
        cases x 0
        · simp
        · simp [← Complex.exp_add]
      · intro z _ hz
        have hne : y ≠ fun i ↦ !z i := fun heq ↦ hz (by ext i; have := congrFun heq i; simp [this])
        simp [sem_xGateLayer_pi, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hz
      have hne : z 0 ≠ !x 0 := fun h ↦ hz (by ext i; fin_cases i; exact h)
      simp [sem_xSpider_pi_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | copy_state n α =>
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    refine ⟨(Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) ^ n)⁻¹,
      mul_ne_zero hsqrt_ne (inv_ne_zero (pow_ne_zero _ hsqrt_ne)), ?_⟩
    ext y x
    rw [sem_comp, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, sem_xStateLayer_zero]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ false)]
    · rw [sem_xSpider_zero_apply]
      have h0sum : (∑ i : Fin 0, boolToZMod2 (x i)) = 0 := Finset.sum_empty
      have h1sum : (∑ j : Fin 1, boolToZMod2 ((fun _ : Fin 1 ↦ false) j)) = 0 := by simp
      simp only [h0sum, h1sum, ↓reduceIte]
      have hsq : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (0 + 1) = (Real.sqrt 2 : ℂ) := by
        rw [zero_add, pow_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
        congr 1
        have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        field_simp [hpos.ne']
        exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
      rw [hsq]
      simp only [sem_zSpider_apply, Bool.false_eq_true, false_and, ↓reduceIte, add_zero,
        forall_const, true_and]
      have hnz : (Real.sqrt 2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ hsqrt_ne
      by_cases hy : ∀ j : Fin n, y j = false
      · simp only [hy, implies_true, ↓reduceIte, one_mul]
        rw [mul_assoc, inv_mul_cancel₀ hnz, mul_one]
      · simp [hy]
    · intro z _ hz
      have h1 : z 0 = true := by
        by_contra hf
        apply hz; ext i; fin_cases i
        exact Bool.eq_false_iff.mpr hf
      rw [sem_xSpider_zero_apply]
      have h0sum : (∑ i : Fin 0, boolToZMod2 (x i)) = 0 := Finset.sum_empty
      have h1sum : (∑ j : Fin 1, boolToZMod2 (z j)) = 1 := by
        rw [Fin.sum_univ_one, h1, boolToZMod2_true]
      rw [h0sum, h1sum]
      simp
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | copy_effect m α =>
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    refine ⟨(Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) ^ m)⁻¹,
      mul_ne_zero hsqrt_ne (inv_ne_zero (pow_ne_zero _ hsqrt_ne)), ?_⟩
    ext y x
    rw [sem_comp, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, sem_xEffectLayer_zero]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ false)]
    · rw [sem_xSpider_zero_apply]
      have h0sum : (∑ j : Fin 0, boolToZMod2 (y j)) = 0 := Finset.sum_empty
      have h1sum : (∑ i : Fin 1, boolToZMod2 ((fun _ : Fin 1 ↦ false) i)) = 0 := by simp
      simp only [h0sum, h1sum, ↓reduceIte]
      have hsq : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (1 + 0) = (Real.sqrt 2 : ℂ) := by
        rw [add_zero, pow_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
        congr 1
        have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        field_simp [hpos.ne']
        exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
      rw [hsq]
      simp only [sem_zSpider_apply, Bool.false_eq_true, and_false, ↓reduceIte, add_zero,
        forall_const, and_true]
      have hnz : (Real.sqrt 2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ hsqrt_ne
      by_cases hx : ∀ i : Fin m, x i = false
      · simp only [hx, implies_true, ↓reduceIte, mul_one]
        rw [mul_assoc, inv_mul_cancel₀ hnz, mul_one]
      · simp [hx]
    · intro z _ hz
      have h1 : z 0 = true := by
        by_contra hf
        apply hz; ext i; fin_cases i
        exact Bool.eq_false_iff.mpr hf
      rw [sem_xSpider_zero_apply]
      have h0sum : (∑ j : Fin 0, boolToZMod2 (y j)) = 0 := Finset.sum_empty
      have h1sum : (∑ i : Fin 1, boolToZMod2 (z i)) = 1 := by
        rw [Fin.sum_univ_one, h1, boolToZMod2_true]
      rw [h0sum, h1sum]
      simp
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | bialgebra =>
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    refine ⟨(Real.sqrt 2 : ℂ), hsqrt_ne, ?_⟩
    ext y x
    rw [sem_comp, sem_comp, sem_comp, Matrix.smul_apply, smul_eq_mul]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hlhs : ((zSpider 1 2 0).sem * (xSpider 2 1 0).sem) y x =
        if y 0 = y 1 ∧ y 0 = (x 0 ^^ x 1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
      rw [Matrix.mul_apply]
      have hsum : (∑ z : Fin 1 → Bool, (zSpider 1 2 0).sem y z * (xSpider 2 1 0).sem z x) =
          (zSpider 1 2 0).sem y (fun _ ↦ false) * (xSpider 2 1 0).sem (fun _ ↦ false) x +
          (zSpider 1 2 0).sem y (fun _ ↦ true) * (xSpider 2 1 0).sem (fun _ ↦ true) x := by
        let eqv : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
        rw [Fintype.sum_equiv eqv _ (fun b ↦ (zSpider 1 2 0).sem y (fun _ ↦ b) *
          (xSpider 2 1 0).sem (fun _ ↦ b) x) (fun z ↦ by
            have hz : z = fun _ ↦ eqv z := by ext i; fin_cases i; rfl
            conv_lhs => rw [hz]), Fintype.sum_bool, add_comm]
      rw [hsum, sem_xSpider_zero_apply, sem_xSpider_zero_apply]
      have hsq : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 + 1) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        have h2 : (2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) = 1 := by
          rw [pow_two, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast; norm_num
        calc (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 + 1) =
            ((2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by ring
          _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rw [h2, one_mul]
      rw [hsq]
      simp only [sem_zSpider_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        Fin.forall_fin_one, Fin.forall_fin_two, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue]
      cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;> simp [h11]
    have hrhs : ((tens (xSpider 2 1 0) (xSpider 2 1 0)).sem *
        ((wire bialgPerm).sem * (tens (zSpider 1 2 0) (zSpider 1 2 0)).sem)) y x =
        if y 0 = y 1 ∧ y 0 = (x 0 ^^ x 1) then (2 : ℂ)⁻¹ else 0 := by
      let w0 : Fin 4 → Bool := ![x 0, x 1, x 0, x 1]
      have hmid : ∀ z : Fin 4 → Bool,
          ((wire bialgPerm).sem * (tens (zSpider 1 2 0) (zSpider 1 2 0)).sem) z x =
            if z = w0 then 1 else 0 := by
        intro z
        rw [Matrix.mul_apply, Finset.sum_eq_single (z ∘ bialgPerm)]
        · simp only [sem_wire, ↓reduceIte, one_mul]
          rw [sem_tens_apply]
          simp only [sem_zSpider_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
            Fin.forall_fin_one, Fin.forall_fin_two, Fin.isValue]
          have hiff : z = w0 ↔
              (z 0 = x 0 ∧ z 2 = x 0 ∧ z 1 = x 1 ∧ z 3 = x 1) := by
            constructor
            · rintro rfl; simp [w0]
            · rintro ⟨h0, h2, h1, h3⟩; ext i; fin_cases i <;> simp [w0, h0, h1, h2, h3]
          rw [if_congr hiff rfl rfl]
          have hb0 : bitLeft (a := 2) (b := 2) (z ∘ bialgPerm) 0 = z 0 := rfl
          have hb1 : bitLeft (a := 2) (b := 2) (z ∘ bialgPerm) 1 = z 2 := rfl
          have hb2 : bitRight (a := 2) (b := 2) (z ∘ bialgPerm) 0 = z 1 := rfl
          have hb3 : bitRight (a := 2) (b := 2) (z ∘ bialgPerm) 1 = z 3 := rfl
          have hxl : bitLeft (a := 1) (b := 1) x 0 = x 0 := rfl
          have hxr : bitRight (a := 1) (b := 1) x 0 = x 1 := rfl
          rw [hb0, hb1, hb2, hb3, hxl, hxr]
          cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;>
            cases x 0 <;> cases x 1 <;> simp
        · intro w _ hw; simp only [sem_wire, Ne.symm hw, ↓reduceIte, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [Matrix.mul_apply]
      simp_rw [hmid]
      rw [Finset.sum_eq_single w0]
      · simp only [↓reduceIte, mul_one]
        rw [sem_tens_apply, sem_xSpider_zero_apply, sem_xSpider_zero_apply]
        have hsq : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 + 1) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          have h2 : (2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) = 1 := by
            rw [pow_two, ← Complex.ofReal_mul, ← mul_inv,
              Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            push_cast; norm_num
          calc (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 + 1) =
              ((2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by ring
            _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rw [h2, one_mul]
        have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
          have hr : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
            rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            push_cast; rfl
          simpa using hr
        rw [hsq]
        simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue]
        have hw0l0 : bitLeft (a := 2) (b := 2) w0 0 = x 0 := rfl
        have hw0l1 : bitLeft (a := 2) (b := 2) w0 1 = x 1 := rfl
        have hw0r0 : bitRight (a := 2) (b := 2) w0 0 = x 0 := rfl
        have hw0r1 : bitRight (a := 2) (b := 2) w0 1 = x 1 := rfl
        have hyl : bitLeft (a := 1) (b := 1) y 0 = y 0 := rfl
        have hyr : bitRight (a := 1) (b := 1) y 0 = y 1 := rfl
        rw [hw0l0, hw0l1, hw0r0, hw0r1, hyl, hyr]
        cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;> simp [h2, h11]
      · intro z _ hz; simp [hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hlhs, hrhs]
    have hmul : (Real.sqrt 2 : ℂ) * (2 : ℂ)⁻¹ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [hpos.ne']
      exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    split_ifs <;> simp [hmul]
  | zSpider_id =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; ext y x
    simp only [sem_zSpider_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Fin.forall_fin_one, Fin.isValue, sem_id, Matrix.one_apply]
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
    rw [if_congr heq rfl rfl]
    cases y 0 <;> cases x 0 <;> simp
  | hadamard_cancel =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, sem_comp, sem_id]
    have h := congrArg Subtype.val Cslib.Quantum.Gate.hadamard_mul_self
    rw [Submonoid.coe_mul, OneMemClass.coe_one] at h
    exact h
  | euler =>
    refine ⟨Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))), Complex.exp_ne_zero _, ?_⟩
    ext y x
    rw [sem_comp, sem_comp, Matrix.smul_apply, smul_eq_mul]
    have hZ : ∀ a b : Bool, (zSpider 1 1 (π / 2)).sem (fun _ ↦ a) (fun _ ↦ b) =
        if a = b then (if a then Complex.I else 1) else 0 := by
      intro a b
      have hpi2 : Complex.exp (Complex.I * ((π / 2 : ℝ) : ℂ)) = Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      simp only [sem_zSpider_apply, Fin.forall_fin_one, hpi2]
      cases a <;> cases b <;> simp
    have hX : ∀ a b : Bool, (xSpider 1 1 (π / 2)).sem (fun _ ↦ a) (fun _ ↦ b) =
        (2 : ℂ)⁻¹ * (1 + Complex.I * (if a then -1 else 1) * (if b then -1 else 1)) := by
      intro a b
      rw [sem_xSpider_apply]
      have hpi2 : Complex.exp (Complex.I * ((π / 2 : ℝ) : ℂ)) = Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (1 + 1) = (2 : ℂ)⁻¹ := by
        rw [pow_two, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast; rfl
      rw [hpi2, hsq]
      simp only [Fin.prod_univ_one]
    have hprod : ((zSpider 1 1 (π / 2)).sem *
        ((xSpider 1 1 (π / 2)).sem * (zSpider 1 1 (π / 2)).sem)) y x =
        (if y 0 then Complex.I else 1) *
          ((2 : ℂ)⁻¹ * (1 + Complex.I * (if y 0 then -1 else 1) * (if x 0 then -1 else 1))) *
          (if x 0 then Complex.I else 1) := by
      have hy_eq : y = fun _ ↦ y 0 := by ext i; fin_cases i; rfl
      have hx_eq : x = fun _ ↦ x 0 := by ext i; fin_cases i; rfl
      rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · rw [Matrix.mul_apply, Finset.sum_eq_single x]
        · conv_lhs => rw [hy_eq, hx_eq]
          rw [hZ, hX, hZ]
          simp [mul_assoc]
        · intro z _ hzx
          have hne : z 0 ≠ x 0 := fun h ↦ hzx (by ext i; fin_cases i; exact h)
          have hz_eq : z = fun _ ↦ z 0 := by ext i; fin_cases i; rfl
          rw [hz_eq, hx_eq, hZ]
          simp only [hne, ↓reduceIte, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hzy
        have hne : y 0 ≠ z 0 := fun h ↦ hzy (by ext i; fin_cases i; exact h.symm)
        have hz_eq : z = fun _ ↦ z 0 := by ext i; fin_cases i; rfl
        rw [hy_eq, hz_eq, hZ]
        simp only [hne, ↓reduceIte, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hprod]
    have hexp : Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I) := by
      have harg : -(Complex.I * ((π / 4 : ℝ) : ℂ)) = ((-(π / 4) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hdiv : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
        have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        field_simp [hpos.ne']
        exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      rw [hdiv]
      push_cast; ring
    rw [sem_hadamard_apply, hexp]
    cases y 0 <;> cases x 0 <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

end ZXDiagram

end Papers.arxiv_2404_07828
