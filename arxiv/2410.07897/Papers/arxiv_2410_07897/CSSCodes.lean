module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Stylianou, Vladimir Sidorenko,
   Christian Deppe, Holger Boche, "Minimal Trellises for non-Degenerate and Degenerate Decoding
   of Quantum Stabilizer Codes", arXiv:2410.07897 (v1), https://arxiv.org/abs/2410.07897v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07897.PauliStabilizer
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Tactic

/-!
# CSS Stabilizer Codes, Syndrome Factorization, and Independent-Error DML Decoding

Formalizes Section 6 and Section 6.1 of Stylianou, Sidorenko, Deppe, and Boche
(`arXiv:2410.07897v1`):
- `cssXVec`, `cssZVec`, `IsPureX`, `IsPureZ`: binary embeddings $X^\alpha \in \{I, X\}^n$ and
  $Z^\beta \in \{I, Z\}^n$ into $P_1^n$ and exact phase-space identification.
- `cssStabilizerX`, `cssStabilizerZ`, `cssNormalizerX`, `cssNormalizerZ`, `cssStabilizerCode`:
  CSS stabilizer code associated to classical binary linear codes `C₁, C₂ : LinearCode (ZMod 2)
  (Fin n)` satisfying `C₂.euclideanDual ≤ C₁`, with logical dimension `finrank C₁ + finrank C₂ - n`,
  `S_eff = C₁⊥ × C₂⊥`, and `N_eff = C₂ × C₁` via `TauCeti.symplecticDual_prod`.
- `cssSyndromeX`, `cssSyndromeZ`: decomposition of the CSS syndrome across parity-check matrices
  `H₁, H₂` of `C₁, C₂`.
- `sum_cssCosetMul_channelProb_factor`, `css_dml_independent_optimality`: exact factorization and
  independent optimality of CSS degenerate maximum-likelihood decoding when $X$ and $Z$ channel
  errors are independent.
-/

public section

namespace Papers.arxiv_2410_07897

open QuantumInformation TauCeti

/-! ### 1. Pure-X and Pure-Z Pauli Subgroups -/

private lemma zmod2_cases' {P : ZMod 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ a : ZMod 2, P a
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

/-- Binary-to-Pauli embedding `X^α ∈ P_1^n` sending `0 ↦ I` and `1 ↦ X`. -/
@[expose] def cssXVec {n : ℕ} (α : Fin n → ZMod 2) : Fin n → Pauli1 :=
  fun i ↦ Pauli1.ofBool (decide (α i ≠ 0)) false

/-- Binary-to-Pauli embedding `Z^β ∈ P_1^n` sending `0 ↦ I` and `1 ↦ Z`. -/
@[expose] def cssZVec {n : ℕ} (β : Fin n → ZMod 2) : Fin n → Pauli1 :=
  fun i ↦ Pauli1.ofBool false (decide (β i ≠ 0))

/-- Predicate asserting that every coordinate of `v : Fin n → Pauli1` lies in `{I, X}`. -/
def IsPureX {n : ℕ} (v : Fin n → Pauli1) : Prop := ∀ i, v i = .I ∨ v i = .X

/-- Predicate asserting that every coordinate of `v : Fin n → Pauli1` lies in `{I, Z}`. -/
def IsPureZ {n : ℕ} (v : Fin n → Pauli1) : Prop := ∀ i, v i = .I ∨ v i = .Z

lemma cssXVec_apply {n : ℕ} (α : Fin n → ZMod 2) (i : Fin n) :
    cssXVec α i = if α i = 0 then .I else .X := by
  dsimp only [cssXVec]; by_cases h : α i = 0 <;> simp [h] <;> rfl

lemma cssZVec_apply {n : ℕ} (β : Fin n → ZMod 2) (i : Fin n) :
    cssZVec β i = if β i = 0 then .I else .Z := by
  dsimp only [cssZVec]; by_cases h : β i = 0 <;> simp [h] <;> rfl

@[simp] lemma cssXVec_zero (n : ℕ) : cssXVec (0 : Fin n → ZMod 2) = 1 := by
  ext i; simp [cssXVec_apply, Pauli1.one_def]

@[simp] lemma cssZVec_zero (n : ℕ) : cssZVec (0 : Fin n → ZMod 2) = 1 := by
  ext i; simp [cssZVec_apply, Pauli1.one_def]

@[simp] lemma cssXVec_add {n : ℕ} (α₁ α₂ : Fin n → ZMod 2) :
    cssXVec (α₁ + α₂) = cssXVec α₁ * cssXVec α₂ := by
  have h : ∀ a b : ZMod 2, (if a + b = 0 then Pauli1.I else .X) =
      (if a = 0 then .I else .X) * (if b = 0 then .I else .X) := by decide
  ext i; simp only [Pi.add_apply, Pi.mul_apply, cssXVec_apply]; exact h _ _

@[simp] lemma cssZVec_add {n : ℕ} (β₁ β₂ : Fin n → ZMod 2) :
    cssZVec (β₁ + β₂) = cssZVec β₁ * cssZVec β₂ := by
  have h : ∀ a b : ZMod 2, (if a + b = 0 then Pauli1.I else .Z) =
      (if a = 0 then .I else .Z) * (if b = 0 then .I else .Z) := by decide
  ext i; simp only [Pi.add_apply, Pi.mul_apply, cssZVec_apply]; exact h _ _

@[simp] lemma phaseVecEquiv_cssXVec {n : ℕ} (α : Fin n → ZMod 2) :
    phaseVecEquiv n (cssXVec α) = (α, 0) := by
  have h1 : ∀ a : ZMod 2, (pauli1PhaseEquiv (if a = 0 then Pauli1.I else .X)).1 = a := by decide
  have h2 : ∀ a : ZMod 2, (pauli1PhaseEquiv (if a = 0 then Pauli1.I else .X)).2 = 0 := by decide
  rw [phaseVecEquiv_apply]; ext i
  · change (pauli1PhaseEquiv (cssXVec α i)).1 = α i; rw [cssXVec_apply]; exact h1 _
  · change (pauli1PhaseEquiv (cssXVec α i)).2 = 0; rw [cssXVec_apply]; exact h2 _

@[simp] lemma phaseVecEquiv_cssZVec {n : ℕ} (β : Fin n → ZMod 2) :
    phaseVecEquiv n (cssZVec β) = (0, β) := by
  have h1 : ∀ a : ZMod 2, (pauli1PhaseEquiv (if a = 0 then Pauli1.I else .Z)).1 = 0 := by decide
  have h2 : ∀ a : ZMod 2, (pauli1PhaseEquiv (if a = 0 then Pauli1.I else .Z)).2 = a := by decide
  rw [phaseVecEquiv_apply]; ext i
  · change (pauli1PhaseEquiv (cssZVec β i)).1 = 0; rw [cssZVec_apply]; exact h1 _
  · change (pauli1PhaseEquiv (cssZVec β i)).2 = β i; rw [cssZVec_apply]; exact h2 _

lemma phaseVecEquiv_cssXVec_mul_cssZVec {n : ℕ}
    (α β : Fin n → ZMod 2) :
    phaseVecEquiv n (cssXVec α * cssZVec β) = (α, β) := by
  rw [phaseVecEquiv_mul, phaseVecEquiv_cssXVec, phaseVecEquiv_cssZVec]; ext i <;> simp

lemma cssXVec_mul_cssZVec_eq_symm {n : ℕ} (α β : Fin n → ZMod 2) :
    cssXVec α * cssZVec β = (phaseVecEquiv n).symm (α, β) :=
  (phaseVecEquiv n).injective (by simp)

lemma cssXVec_injective {n : ℕ} : Function.Injective (cssXVec (n := n)) := fun α₁ α₂ h ↦ by
  have hp := congrArg (phaseVecEquiv n) h; simpa using hp

lemma cssZVec_injective {n : ℕ} : Function.Injective (cssZVec (n := n)) := fun β₁ β₂ h ↦ by
  have hp := congrArg (phaseVecEquiv n) h; simpa using hp

lemma cssXVec_isPureX {n : ℕ} (α : Fin n → ZMod 2) : IsPureX (cssXVec α) := fun i ↦ by
  rw [cssXVec_apply]; split_ifs <;> simp

lemma cssZVec_isPureZ {n : ℕ} (β : Fin n → ZMod 2) : IsPureZ (cssZVec β) := fun i ↦ by
  rw [cssZVec_apply]; split_ifs <;> simp

lemma isPureX_iff_exists_cssXVec {n : ℕ} {v : Fin n → Pauli1} :
    IsPureX v ↔ ∃ α : Fin n → ZMod 2, v = cssXVec α := by
  refine ⟨fun h ↦ ⟨(phaseVecEquiv n v).1, funext fun i ↦ ?_⟩, ?_⟩
  · rw [cssXVec_apply, phaseVecEquiv_apply]
    rcases h i with hvi | hvi <;> simp [hvi, ← Pauli1.one_def]
  · rintro ⟨α, rfl⟩; exact cssXVec_isPureX α

lemma isPureZ_iff_exists_cssZVec {n : ℕ} {v : Fin n → Pauli1} :
    IsPureZ v ↔ ∃ β : Fin n → ZMod 2, v = cssZVec β := by
  refine ⟨fun h ↦ ⟨(phaseVecEquiv n v).2, funext fun i ↦ ?_⟩, ?_⟩
  · rw [cssZVec_apply, phaseVecEquiv_apply]
    rcases h i with hvi | hvi <;> simp [hvi, ← Pauli1.one_def]
  · rintro ⟨β, rfl⟩; exact cssZVec_isPureZ β

lemma isPureX_mul {n : ℕ} {u v : Fin n → Pauli1} (hu : IsPureX u) (hv : IsPureX v) :
    IsPureX (u * v) := by
  obtain ⟨α, rfl⟩ := isPureX_iff_exists_cssXVec.mp hu
  obtain ⟨β, rfl⟩ := isPureX_iff_exists_cssXVec.mp hv
  rw [← cssXVec_add]; exact cssXVec_isPureX _

lemma isPureZ_mul {n : ℕ} {u v : Fin n → Pauli1} (hu : IsPureZ u) (hv : IsPureZ v) :
    IsPureZ (u * v) := by
  obtain ⟨α, rfl⟩ := isPureZ_iff_exists_cssZVec.mp hu
  obtain ⟨β, rfl⟩ := isPureZ_iff_exists_cssZVec.mp hv
  rw [← cssZVec_add]; exact cssZVec_isPureZ _

lemma mul_pureX_pureZ_inj {n : ℕ} {x₁ x₂ z₁ z₂ : Fin n → Pauli1}
    (hx₁ : IsPureX x₁) (hx₂ : IsPureX x₂) (hz₁ : IsPureZ z₁) (hz₂ : IsPureZ z₂)
    (heq : x₁ * z₁ = x₂ * z₂) : x₁ = x₂ ∧ z₁ = z₂ := by
  obtain ⟨α₁, rfl⟩ := isPureX_iff_exists_cssXVec.mp hx₁
  obtain ⟨α₂, rfl⟩ := isPureX_iff_exists_cssXVec.mp hx₂
  obtain ⟨β₁, rfl⟩ := isPureZ_iff_exists_cssZVec.mp hz₁
  obtain ⟨β₂, rfl⟩ := isPureZ_iff_exists_cssZVec.mp hz₂
  have hp := congrArg (phaseVecEquiv n) heq
  simp only [phaseVecEquiv_cssXVec_mul_cssZVec, Prod.mk.injEq] at hp
  exact ⟨congrArg cssXVec hp.1, congrArg cssZVec hp.2⟩

lemma pauliInner_cssXVec_cssXVec {n : ℕ} (α₁ α₂ : Fin n → ZMod 2) :
    pauliInner (cssXVec α₁) (cssXVec α₂) = 0 := by
  rw [pauliInner_eq_symplecticForm, phaseVecEquiv_cssXVec, phaseVecEquiv_cssXVec,
    TauCeti.symplecticForm_apply]
  simp

lemma pauliInner_cssZVec_cssZVec {n : ℕ} (β₁ β₂ : Fin n → ZMod 2) :
    pauliInner (cssZVec β₁) (cssZVec β₂) = 0 := by
  rw [pauliInner_eq_symplecticForm, phaseVecEquiv_cssZVec, phaseVecEquiv_cssZVec,
    TauCeti.symplecticForm_apply]
  simp

lemma pauliInner_cssXVec_cssZVec {n : ℕ} (α β : Fin n → ZMod 2) :
    pauliInner (cssXVec α) (cssZVec β) = α ⬝ᵥ β := by
  rw [pauliInner_eq_symplecticForm, phaseVecEquiv_cssXVec, phaseVecEquiv_cssZVec,
    TauCeti.symplecticForm_apply]
  simp

lemma pauliInner_cssZVec_cssXVec {n : ℕ} (β α : Fin n → ZMod 2) :
    pauliInner (cssZVec β) (cssXVec α) = β ⬝ᵥ α := by
  rw [pauliInner_comm, pauliInner_cssXVec_cssZVec, dotProduct_comm]

/-! ### 2. CSS Subgroups `S_X`, `S_Z`, `N_X`, `N_Z`, and `cssStabilizerCode` -/

/-- Logical dimension $k = k_1 + k_2 - n$ of a CSS code constructed from `C₁` and `C₂`. -/
noncomputable def cssDim {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) : ℕ :=
  Module.finrank (ZMod 2) C₁ + Module.finrank (ZMod 2) C₂ - n

/-- Pure-$X$ subgroup `{X^α | α ∈ C}` of `Fin n → Pauli1` attached to a binary linear code `C`. -/
def pauliXSubgroup {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) : Subgroup (Fin n → Pauli1) :=
  pauliSubgroup (C.prod (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)))

/-- Pure-$Z$ subgroup `{Z^β | β ∈ C}` of `Fin n → Pauli1` attached to a binary linear code `C`. -/
def pauliZSubgroup {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) : Subgroup (Fin n → Pauli1) :=
  pauliSubgroup ((⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)).prod C)

/-- Pure-$X$ stabilizer subgroup $S_X = \{X^\alpha : \alpha \in C_1^\perp\}$. -/
def cssStabilizerX {n : ℕ} (C₁ : LinearCode (ZMod 2) (Fin n)) : Subgroup (Fin n → Pauli1) :=
  pauliXSubgroup C₁.euclideanDual

/-- Pure-$Z$ stabilizer subgroup $S_Z = \{Z^\beta : \beta \in C_2^\perp\}$. -/
def cssStabilizerZ {n : ℕ} (C₂ : LinearCode (ZMod 2) (Fin n)) : Subgroup (Fin n → Pauli1) :=
  pauliZSubgroup C₂.euclideanDual

/-- Pure-$X$ normalizer code $N_X = \{X^\alpha : \alpha \in C_2\}$. -/
def cssNormalizerX {n : ℕ} (C₂ : LinearCode (ZMod 2) (Fin n)) : Subgroup (Fin n → Pauli1) :=
  pauliXSubgroup C₂

/-- Pure-$Z$ normalizer code $N_Z = \{Z^\beta : \beta \in C_1\}$. -/
def cssNormalizerZ {n : ℕ} (C₁ : LinearCode (ZMod 2) (Fin n)) : Subgroup (Fin n → Pauli1) :=
  pauliZSubgroup C₁

@[simp] lemma mem_pauliXSubgroup_iff {n : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {v : Fin n → Pauli1} : v ∈ pauliXSubgroup C ↔ ∃ α ∈ C, v = cssXVec α := by
  rw [pauliXSubgroup, mem_pauliSubgroup, Submodule.mem_prod, Submodule.mem_bot]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(phaseVecEquiv n v).1, h1, (phaseVecEquiv n).injective ?_⟩
    rw [phaseVecEquiv_cssXVec]; exact Prod.ext rfl h2
  · rintro ⟨α, hα, rfl⟩; simpa using hα

@[simp] lemma mem_pauliZSubgroup_iff {n : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {v : Fin n → Pauli1} : v ∈ pauliZSubgroup C ↔ ∃ β ∈ C, v = cssZVec β := by
  rw [pauliZSubgroup, mem_pauliSubgroup, Submodule.mem_prod, Submodule.mem_bot]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(phaseVecEquiv n v).2, h2, (phaseVecEquiv n).injective ?_⟩
    rw [phaseVecEquiv_cssZVec]; exact Prod.ext h1 rfl
  · rintro ⟨β, hβ, rfl⟩; simpa using hβ

lemma mem_cssStabilizerX_iff {n : ℕ} {C₁ : LinearCode (ZMod 2) (Fin n)} {v : Fin n → Pauli1} :
    v ∈ cssStabilizerX C₁ ↔ ∃ α ∈ C₁.euclideanDual, v = cssXVec α := mem_pauliXSubgroup_iff

lemma mem_cssStabilizerZ_iff {n : ℕ} {C₂ : LinearCode (ZMod 2) (Fin n)} {v : Fin n → Pauli1} :
    v ∈ cssStabilizerZ C₂ ↔ ∃ β ∈ C₂.euclideanDual, v = cssZVec β := mem_pauliZSubgroup_iff

lemma mem_cssNormalizerX_iff {n : ℕ} {C₂ : LinearCode (ZMod 2) (Fin n)} {v : Fin n → Pauli1} :
    v ∈ cssNormalizerX C₂ ↔ ∃ α ∈ C₂, v = cssXVec α := mem_pauliXSubgroup_iff

lemma mem_cssNormalizerZ_iff {n : ℕ} {C₁ : LinearCode (ZMod 2) (Fin n)} {v : Fin n → Pauli1} :
    v ∈ cssNormalizerZ C₁ ↔ ∃ β ∈ C₁, v = cssZVec β := mem_pauliZSubgroup_iff

lemma cssStabilizerX_le_cssNormalizerX {n : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
    (hdual : C₂.euclideanDual ≤ C₁) : cssStabilizerX C₁ ≤ cssNormalizerX C₂ := by
  intro v hv; obtain ⟨α, hα, rfl⟩ := mem_cssStabilizerX_iff.mp hv
  rw [← Submodule.euclideanDual_euclideanDual C₂]
  exact mem_cssNormalizerX_iff.mpr ⟨α, Submodule.euclideanDual_antitone hdual hα, rfl⟩

lemma cssStabilizerZ_le_cssNormalizerZ {n : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
    (hdual : C₂.euclideanDual ≤ C₁) : cssStabilizerZ C₂ ≤ cssNormalizerZ C₁ := by
  intro v hv; obtain ⟨β, hβ, rfl⟩ := mem_cssStabilizerZ_iff.mp hv
  exact mem_cssNormalizerZ_iff.mpr ⟨β, hdual hβ, rfl⟩

lemma pauliXSubgroup_inf_pauliZSubgroup {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) :
    pauliXSubgroup C₁ ⊓ pauliZSubgroup C₂ = ⊥ := by
  rw [eq_bot_iff]; rintro v ⟨hvX, hvZ⟩
  obtain ⟨α, _, rfl⟩ := mem_pauliXSubgroup_iff.mp hvX
  obtain ⟨β, _, hβ⟩ := mem_pauliZSubgroup_iff.mp hvZ
  have hp := congrArg (phaseVecEquiv n) hβ
  simp only [phaseVecEquiv_cssXVec, phaseVecEquiv_cssZVec, Prod.mk.injEq] at hp
  rw [hp.1, cssXVec_zero]; rfl

lemma natCard_pauliXSubgroup {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) :
    Nat.card ↥(pauliXSubgroup C) = 2 ^ Module.finrank (ZMod 2) C := by
  rw [pauliXSubgroup, natCard_subgroup_eq_pow_finrank, phaseSubmodule_pauliSubgroup,
    (Submodule.prodEquiv C (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2))).finrank_eq,
    Module.finrank_prod, finrank_bot, add_zero]

lemma natCard_pauliZSubgroup {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) :
    Nat.card ↥(pauliZSubgroup C) = 2 ^ Module.finrank (ZMod 2) C := by
  rw [pauliZSubgroup, natCard_subgroup_eq_pow_finrank, phaseSubmodule_pauliSubgroup,
    (Submodule.prodEquiv (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) C).finrank_eq,
    Module.finrank_prod, finrank_bot, zero_add]

theorem natCard_cssStabilizerX {n : ℕ} (C₁ : LinearCode (ZMod 2) (Fin n)) :
    Nat.card ↥(cssStabilizerX C₁) = 2 ^ (n - Module.finrank (ZMod 2) C₁) := by
  have hd := Submodule.finrank_add_finrank_euclideanDual C₁
  rw [Fintype.card_fin] at hd
  rw [cssStabilizerX, natCard_pauliXSubgroup, show Module.finrank (ZMod 2) C₁.euclideanDual =
    n - Module.finrank (ZMod 2) C₁ from by omega]

theorem natCard_cssStabilizerZ {n : ℕ} (C₂ : LinearCode (ZMod 2) (Fin n)) :
    Nat.card ↥(cssStabilizerZ C₂) = 2 ^ (n - Module.finrank (ZMod 2) C₂) := by
  have hd := Submodule.finrank_add_finrank_euclideanDual C₂
  rw [Fintype.card_fin] at hd
  rw [cssStabilizerZ, natCard_pauliZSubgroup, show Module.finrank (ZMod 2) C₂.euclideanDual =
    n - Module.finrank (ZMod 2) C₂ from by omega]

theorem natCard_cssNormalizerX {n : ℕ} (C₂ : LinearCode (ZMod 2) (Fin n)) :
    Nat.card ↥(cssNormalizerX C₂) = 2 ^ Module.finrank (ZMod 2) C₂ :=
  natCard_pauliXSubgroup C₂

theorem natCard_cssNormalizerZ {n : ℕ} (C₁ : LinearCode (ZMod 2) (Fin n)) :
    Nat.card ↥(cssNormalizerZ C₁) = 2 ^ Module.finrank (ZMod 2) C₁ :=
  natCard_pauliZSubgroup C₁

lemma cssDim_le {n : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hdual : C₂.euclideanDual ≤ C₁) :
    n ≤ Module.finrank (ZMod 2) C₁ + Module.finrank (ZMod 2) C₂ ∧ cssDim C₁ C₂ ≤ n ∧
      n - cssDim C₁ C₂ =
        Module.finrank (ZMod 2) C₁.euclideanDual + Module.finrank (ZMod 2) C₂.euclideanDual := by
  have h1 := Submodule.finrank_add_finrank_euclideanDual C₁
  have h2 := Submodule.finrank_add_finrank_euclideanDual C₂
  have hl := Submodule.finrank_mono hdual
  have hr1 : Module.finrank (ZMod 2) C₁ ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₁
  have hr2 : Module.finrank (ZMod 2) C₂ ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₂
  rw [Fintype.card_fin] at h1 h2
  dsimp only [cssDim]; omega

theorem natCard_quotient_cssNormalizerX_stabilizerX {n : ℕ}
    {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hdual : C₂.euclideanDual ≤ C₁) :
    Nat.card (↥(cssNormalizerX C₂) ⧸
      (cssStabilizerX C₁).subgroupOf (cssNormalizerX C₂)) = 2 ^ cssDim C₁ C₂ := by
  have hsub := cssStabilizerX_le_cssNormalizerX hdual
  have h := Subgroup.card_mul_index ((cssStabilizerX C₁).subgroupOf (cssNormalizerX C₂))
  rw [Subgroup.index_eq_card, natCard_cssNormalizerX, Nat.card_congr
    (⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, hsub x.2⟩, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      ↥((cssStabilizerX C₁).subgroupOf (cssNormalizerX C₂)) ≃ ↥(cssStabilizerX C₁)),
    natCard_cssStabilizerX] at h
  have hr1 : Module.finrank (ZMod 2) C₁ ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₁
  have hdim := (cssDim_le hdual).1
  exact Nat.eq_of_mul_eq_mul_left (by positivity)
    (h.trans (by rw [← pow_add]; congr 1; dsimp only [cssDim]; omega))

theorem natCard_quotient_cssNormalizerZ_stabilizerZ {n : ℕ}
    {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hdual : C₂.euclideanDual ≤ C₁) :
    Nat.card (↥(cssNormalizerZ C₁) ⧸
      (cssStabilizerZ C₂).subgroupOf (cssNormalizerZ C₁)) = 2 ^ cssDim C₁ C₂ := by
  have hsub := cssStabilizerZ_le_cssNormalizerZ hdual
  have h := Subgroup.card_mul_index ((cssStabilizerZ C₂).subgroupOf (cssNormalizerZ C₁))
  rw [Subgroup.index_eq_card, natCard_cssNormalizerZ, Nat.card_congr
    (⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, hsub x.2⟩, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      ↥((cssStabilizerZ C₂).subgroupOf (cssNormalizerZ C₁)) ≃ ↥(cssStabilizerZ C₂)),
    natCard_cssStabilizerZ] at h
  have hr2 : Module.finrank (ZMod 2) C₂ ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₂
  have hdim := (cssDim_le hdual).1
  exact Nat.eq_of_mul_eq_mul_left (by positivity)
    (h.trans (by rw [← pow_add]; congr 1; dsimp only [cssDim]; omega))

/-- Unitary pure-$X$ Pauli lift `equivPauliQubitGroup n (0, fun i ↦ decide (α i ≠ 0), 0)`. -/
noncomputable def liftPauliX {n : ℕ} (α : Fin n → ZMod 2) : ↥(pauliQubitGroup n) :=
  equivPauliQubitGroup n (0, fun i ↦ decide (α i ≠ 0), fun _ ↦ false)

/-- Unitary pure-$Z$ Pauli lift `equivPauliQubitGroup n (0, 0, fun i ↦ decide (β i ≠ 0))`. -/
noncomputable def liftPauliZ {n : ℕ} (β : Fin n → ZMod 2) : ↥(pauliQubitGroup n) :=
  equivPauliQubitGroup n (0, fun _ ↦ false, fun i ↦ decide (β i ≠ 0))

private lemma pauliMulPhase_false_right (a c : Bool) : pauliMulPhase a false c false = 0 := by
  cases a <;> cases c <;> decide

private lemma pauliMulPhase_false_left (b d : Bool) : pauliMulPhase false b false d = 0 := by
  cases b <;> cases d <;> decide

private lemma effOfPauli_liftPauliX {n : ℕ} (α : Fin n → ZMod 2) :
    effOfPauli (liftPauliX α) = cssXVec α := by
  change effOfPauli (equivPauliQubitGroup n (0, _, _)) = _
  rw [show equivPauliQubitGroup n (0, fun i ↦ decide (α i ≠ 0), fun _ ↦ false) =
      ⟨pauliNUnitary 0 (fun i ↦ decide (α i ≠ 0)) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ from Subtype.ext (equivPauliQubitGroup_apply _)]
  exact effOfPauli_pauliNUnitary 0 _ _

private lemma effOfPauli_liftPauliZ {n : ℕ} (β : Fin n → ZMod 2) :
    effOfPauli (liftPauliZ β) = cssZVec β := by
  change effOfPauli (equivPauliQubitGroup n (0, _, _)) = _
  rw [show equivPauliQubitGroup n (0, fun _ ↦ false, fun i ↦ decide (β i ≠ 0)) =
      ⟨pauliNUnitary 0 (fun _ ↦ false) (fun i ↦ decide (β i ≠ 0)),
        pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ from Subtype.ext (equivPauliQubitGroup_apply _)]
  exact effOfPauli_pauliNUnitary 0 _ _

private lemma liftPauliX_zero (n : ℕ) : liftPauliX (0 : Fin n → ZMod 2) = 1 := by
  apply Subtype.ext; change (equivPauliQubitGroup n (0, _, _)).1 = _
  rw [equivPauliQubitGroup_apply]; simp [pauliNUnitary_zero_false_false]

private lemma liftPauliZ_zero (n : ℕ) : liftPauliZ (0 : Fin n → ZMod 2) = 1 := by
  apply Subtype.ext; change (equivPauliQubitGroup n (0, _, _)).1 = _
  rw [equivPauliQubitGroup_apply]; simp [pauliNUnitary_zero_false_false]

private lemma liftPauliX_mul {n : ℕ} (α₁ α₂ : Fin n → ZMod 2) :
    liftPauliX α₁ * liftPauliX α₂ = liftPauliX (α₁ + α₂) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, liftPauliX, liftPauliX, equivPauliQubitGroup_apply,
    equivPauliQubitGroup_apply, pauliNUnitary_mul]
  have hdec : ∀ a b : ZMod 2, xor (decide (a ≠ 0)) (decide (b ≠ 0)) = decide (a + b ≠ 0) := by
    decide
  have hfn : (fun i ↦ xor (decide (α₁ i ≠ 0)) (decide (α₂ i ≠ 0))) =
      fun i ↦ decide ((α₁ + α₂) i ≠ 0) := funext fun i ↦ hdec _ _
  simp_rw [pauliMulPhase_false_right, Finset.sum_const_zero, add_zero]
  rw [hfn]; rfl

private lemma liftPauliZ_mul {n : ℕ} (β₁ β₂ : Fin n → ZMod 2) :
    liftPauliZ β₁ * liftPauliZ β₂ = liftPauliZ (β₁ + β₂) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, liftPauliZ, liftPauliZ, equivPauliQubitGroup_apply,
    equivPauliQubitGroup_apply, pauliNUnitary_mul]
  have hdec : ∀ a b : ZMod 2, xor (decide (a ≠ 0)) (decide (b ≠ 0)) = decide (a + b ≠ 0) := by
    decide
  have hfn : (fun i ↦ xor (decide (β₁ i ≠ 0)) (decide (β₂ i ≠ 0))) =
      fun i ↦ decide ((β₁ + β₂) i ≠ 0) := funext fun i ↦ hdec _ _
  simp_rw [pauliMulPhase_false_left, Finset.sum_const_zero, add_zero]
  rw [hfn]; rfl

private lemma liftPauliX_comm_liftPauliZ {n : ℕ} {α β : Fin n → ZMod 2} (hdot : α ⬝ᵥ β = 0) :
    liftPauliX α * liftPauliZ β = liftPauliZ β * liftPauliX α := by
  rw [commute_iff_pauliInner_eq_zero, effOfPauli_liftPauliX, effOfPauli_liftPauliZ,
    pauliInner_cssXVec_cssZVec, hdot]

/-- Unitary CSS stabilizer subgroup `S_unitary = { liftPauliX α * liftPauliZ β | α ∈ C₁⊥,
β ∈ C₂⊥ } ≤ pauliQubitGroup n` when `C₂.euclideanDual ≤ C₁`. -/
noncomputable def cssUnitaryStabilizer {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) : Subgroup ↥(pauliQubitGroup n) where
  carrier := { g | ∃ α ∈ C₁.euclideanDual, ∃ β ∈ C₂.euclideanDual,
    g = liftPauliX α * liftPauliZ β }
  one_mem' := ⟨0, C₁.euclideanDual.zero_mem, 0, C₂.euclideanDual.zero_mem,
    by rw [liftPauliX_zero, liftPauliZ_zero, mul_one]⟩
  mul_mem' := by
    rintro _ _ ⟨α₁, hα₁, β₁, hβ₁, rfl⟩ ⟨α₂, hα₂, β₂, hβ₂, rfl⟩
    have hdot : α₂ ⬝ᵥ β₁ = 0 := Submodule.mem_euclideanDual'.mp hα₂ β₁ (hdual hβ₁)
    refine ⟨α₁ + α₂, C₁.euclideanDual.add_mem hα₁ hα₂,
      β₁ + β₂, C₂.euclideanDual.add_mem hβ₁ hβ₂, ?_⟩
    calc (liftPauliX α₁ * liftPauliZ β₁) * (liftPauliX α₂ * liftPauliZ β₂)
        = liftPauliX α₁ * (liftPauliZ β₁ * liftPauliX α₂) * liftPauliZ β₂ := by group
      _ = liftPauliX α₁ * (liftPauliX α₂ * liftPauliZ β₁) * liftPauliZ β₂ := by
          rw [← liftPauliX_comm_liftPauliZ hdot]
      _ = (liftPauliX α₁ * liftPauliX α₂) * (liftPauliZ β₁ * liftPauliZ β₂) := by group
      _ = liftPauliX (α₁ + α₂) * liftPauliZ (β₁ + β₂) := by rw [liftPauliX_mul, liftPauliZ_mul]
  inv_mem' := by
    rintro _ ⟨α, hα, β, hβ, rfl⟩
    have hdot : α ⬝ᵥ β = 0 := Submodule.mem_euclideanDual'.mp hα β (hdual hβ)
    refine ⟨α, hα, β, hβ, inv_eq_of_mul_eq_one_left ?_⟩
    calc (liftPauliX α * liftPauliZ β) * (liftPauliX α * liftPauliZ β)
        = liftPauliX α * (liftPauliZ β * liftPauliX α) * liftPauliZ β := by group
      _ = liftPauliX α * (liftPauliX α * liftPauliZ β) * liftPauliZ β := by
          rw [← liftPauliX_comm_liftPauliZ hdot]
      _ = (liftPauliX α * liftPauliX α) * (liftPauliZ β * liftPauliZ β) := by group
      _ = liftPauliX (α + α) * liftPauliZ (β + β) := by rw [liftPauliX_mul, liftPauliZ_mul]
      _ = 1 := by
          have hadd : ∀ v : Fin n → ZMod 2, v + v = 0 := fun v ↦
            funext fun i ↦ CharTwo.add_self_eq_zero (v i)
          rw [hadd α, hadd β, liftPauliX_zero, liftPauliZ_zero, mul_one]

private noncomputable def cssGenFun {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) :
    Fin (n - cssDim C₁ C₂) → ↥(cssUnitaryStabilizer C₁ C₂ hdual) :=
  let G₁ := (LinearCode.exists_isGeneratorMatrix C₁.euclideanDual).choose
  let hG₁ := (LinearCode.exists_isGeneratorMatrix C₁.euclideanDual).choose_spec
  let G₂ := (LinearCode.exists_isGeneratorMatrix C₂.euclideanDual).choose
  let hG₂ := (LinearCode.exists_isGeneratorMatrix C₂.euclideanDual).choose_spec
  let r₁ := Module.finrank (ZMod 2) C₁.euclideanDual
  let r₂ := Module.finrank (ZMod 2) C₂.euclideanDual
  let hdim : r₁ + r₂ = n - cssDim C₁ C₂ := (cssDim_le hdual).2.2.symm
  fun idx ↦ Fin.addCases
    (fun i ↦ ⟨liftPauliX (G₁.row i), G₁.row i,
      Eq.mp (congrArg (G₁.row i ∈ ·)
          ((LinearCode.isGeneratorMatrix_def C₁.euclideanDual G₁).mp hG₁.1))
        (Matrix.row_mem_generatedBy G₁ i),
      0, C₂.euclideanDual.zero_mem, by rw [liftPauliZ_zero, mul_one]⟩)
    (fun j ↦ ⟨liftPauliZ (G₂.row j), 0, C₁.euclideanDual.zero_mem,
      G₂.row j,
      Eq.mp (congrArg (G₂.row j ∈ ·)
          ((LinearCode.isGeneratorMatrix_def C₂.euclideanDual G₂).mp hG₂.1))
        (Matrix.row_mem_generatedBy G₂ j),
      by rw [liftPauliX_zero, one_mul]⟩)
    (Fin.cast hdim.symm idx)

/-- The `[[n, finrank C₁ + finrank C₂ - n]]` CSS stabilizer code constructed from binary linear
codes `C₁, C₂` with `C₂.euclideanDual ≤ C₁`. -/
noncomputable def cssStabilizerCode {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) : StabilizerCode n (cssDim C₁ C₂) where
  hk := (cssDim_le hdual).2.1
  S_unitary := cssUnitaryStabilizer C₁ C₂ hdual
  S_comm := by
    rintro _ ⟨α₁, hα₁, β₁, hβ₁, rfl⟩ _ ⟨α₂, hα₂, β₂, hβ₂, rfl⟩
    rw [commute_iff_pauliInner_eq_zero]
    simp only [map_mul, effOfPauli_liftPauliX, effOfPauli_liftPauliZ, pauliInner_mul_left,
      pauliInner_mul_right, pauliInner_cssXVec_cssXVec, pauliInner_cssZVec_cssZVec,
      pauliInner_cssXVec_cssZVec, pauliInner_cssZVec_cssXVec, zero_add, add_zero]
    rw [Submodule.mem_euclideanDual.mp hα₂ β₁ (hdual hβ₁),
      Submodule.mem_euclideanDual'.mp hα₁ β₂ (hdual hβ₂), add_zero]
  negOne_not_mem := by
    rintro ⟨α, _, β, _, heq⟩
    have h0 : (1 : Fin n → Pauli1) = cssXVec α * cssZVec β := by
      have h1 := congrArg effOfPauli heq
      rw [map_mul, effOfPauli_liftPauliX, effOfPauli_liftPauliZ] at h1
      have heff2 : effOfPauli (equivPauliQubitGroup n (2, fun _ ↦ false, fun _ ↦ false)) =
          (1 : Fin n → Pauli1) := by
        rw [show equivPauliQubitGroup n (2, fun _ ↦ false, fun _ ↦ false) =
            ⟨pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ false),
              pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ from
          Subtype.ext (equivPauliQubitGroup_apply _), effOfPauli_pauliNUnitary]
        rfl
      exact heff2.symm.trans h1
    have hp := congrArg (phaseVecEquiv n) h0
    simp only [phaseVecEquiv_one, phaseVecEquiv_cssXVec_mul_cssZVec] at hp
    obtain ⟨hα0, hβ0⟩ := Prod.mk.inj hp
    rw [← hα0, ← hβ0, liftPauliX_zero, liftPauliZ_zero, mul_one] at heq
    have hone : (1 : ↥(pauliQubitGroup n)) =
        equivPauliQubitGroup n (0, fun _ ↦ false, fun _ ↦ false) := by
      apply Subtype.ext; apply Subtype.ext
      exact ((congrArg Subtype.val pauliNUnitary_zero_false_false).symm.trans
        (congrArg Subtype.val
          (equivPauliQubitGroup_apply (0, fun _ ↦ false, fun _ ↦ false)).symm))
    rw [hone] at heq
    exact absurd (Prod.mk.inj ((equivPauliQubitGroup n).injective heq)).1 (by decide)
  gens := cssGenFun C₁ C₂ hdual
  closure_gens := by
    let G₁ := (LinearCode.exists_isGeneratorMatrix C₁.euclideanDual).choose
    have hG₁ := (LinearCode.exists_isGeneratorMatrix C₁.euclideanDual).choose_spec
    let G₂ := (LinearCode.exists_isGeneratorMatrix C₂.euclideanDual).choose
    have hG₂ := (LinearCode.exists_isGeneratorMatrix C₂.euclideanDual).choose_spec
    let r₁ := Module.finrank (ZMod 2) C₁.euclideanDual
    let r₂ := Module.finrank (ZMod 2) C₂.euclideanDual
    have hdim : r₁ + r₂ = n - cssDim C₁ C₂ := (cssDim_le hdual).2.2.symm
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]; rintro _ ⟨idx, rfl⟩; exact (cssGenFun C₁ C₂ hdual idx).2
    rintro g ⟨α, hα, β, hβ, rfl⟩
    have hα_gen : α ∈ G₁.generatedBy :=
      ((LinearCode.isGeneratorMatrix_def C₁.euclideanDual G₁).mp hG₁.1).symm ▸ hα
    have hβ_gen : β ∈ G₂.generatedBy :=
      ((LinearCode.isGeneratorMatrix_def C₂.euclideanDual G₂).mp hG₂.1).symm ▸ hβ
    clear hα hβ
    rw [Matrix.generatedBy_eq_span_rows] at hα_gen hβ_gen
    have hx : liftPauliX α ∈
        Subgroup.closure (Set.range (Subtype.val ∘ cssGenFun C₁ C₂ hdual)) := by
      induction hα_gen using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨i, rfl⟩ := hx
        refine Subgroup.subset_closure ⟨Fin.cast hdim (Fin.castAdd r₂ i), ?_⟩
        dsimp only [Function.comp_apply, cssGenFun]
        simp only [Fin.cast_cast, Fin.cast_refl, id_eq]; erw [Fin.addCases_left]
      | zero => rw [liftPauliX_zero]; exact Subgroup.one_mem _
      | add _ _ _ _ ha hb => rw [← liftPauliX_mul]; exact Subgroup.mul_mem _ ha hb
      | smul c x _ hx =>
        have hc : c = 0 ∨ c = 1 := by revert c; decide
        rcases hc with rfl | rfl
        · rw [zero_smul, liftPauliX_zero]; exact Subgroup.one_mem _
        · rwa [one_smul]
    have hz : liftPauliZ β ∈
        Subgroup.closure (Set.range (Subtype.val ∘ cssGenFun C₁ C₂ hdual)) := by
      induction hβ_gen using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨j, rfl⟩ := hx
        refine Subgroup.subset_closure ⟨Fin.cast hdim (Fin.natAdd r₁ j), ?_⟩
        dsimp only [Function.comp_apply, cssGenFun]
        simp only [Fin.cast_cast, Fin.cast_refl, id_eq]; erw [Fin.addCases_right]
      | zero => rw [liftPauliZ_zero]; exact Subgroup.one_mem _
      | add _ _ _ _ ha hb => rw [← liftPauliZ_mul]; exact Subgroup.mul_mem _ ha hb
      | smul c x _ hx =>
        have hc : c = 0 ∨ c = 1 := by revert c; decide
        rcases hc with rfl | rfl
        · rw [zero_smul, liftPauliZ_zero]; exact Subgroup.one_mem _
        · rwa [one_smul]
    exact Subgroup.mul_mem _ hx hz
  gens_linearIndependent := by
    let G₁ := (LinearCode.exists_isGeneratorMatrix C₁.euclideanDual).choose
    have hG₁ := (LinearCode.exists_isGeneratorMatrix C₁.euclideanDual).choose_spec
    let G₂ := (LinearCode.exists_isGeneratorMatrix C₂.euclideanDual).choose
    have hG₂ := (LinearCode.exists_isGeneratorMatrix C₂.euclideanDual).choose_spec
    let r₁ := Module.finrank (ZMod 2) C₁.euclideanDual
    let r₂ := Module.finrank (ZMod 2) C₂.euclideanDual
    have hdim : r₁ + r₂ = n - cssDim C₁ C₂ := (cssDim_le hdual).2.2.symm
    let eqv : Fin (n - cssDim C₁ C₂) ≃ Fin r₁ ⊕ Fin r₂ :=
      (Fin.castOrderIso hdim).toEquiv.symm.trans finSumFinEquiv.symm
    have heq : (fun idx : Fin (n - cssDim C₁ C₂) ↦
          phaseVecEquiv n (effOfPauli (cssGenFun C₁ C₂ hdual idx).1)) =
        (Sum.elim (fun i ↦ (G₁.row i, (0 : Fin n → ZMod 2)))
          (fun j ↦ ((0 : Fin n → ZMod 2), G₂.row j))) ∘ eqv := by
      funext idx
      induction k : Fin.cast hdim.symm idx using Fin.addCases with
      | left i =>
        have heqv : eqv idx = Sum.inl i := by
          dsimp only [eqv, Equiv.trans_apply, OrderIso.toEquiv_symm, RelIso.coe_fn_toEquiv]
          change finSumFinEquiv.symm (Fin.cast hdim.symm idx) = Sum.inl i
          rw [k, finSumFinEquiv.symm_apply_eq]; rfl
        rw [Function.comp_apply, heqv, Sum.elim_inl]
        dsimp only [cssGenFun]; rw [k, Fin.addCases_left]
        dsimp only; rw [effOfPauli_liftPauliX, phaseVecEquiv_cssXVec]
      | right j =>
        have heqv : eqv idx = Sum.inr j := by
          dsimp only [eqv, Equiv.trans_apply, OrderIso.toEquiv_symm, RelIso.coe_fn_toEquiv]
          change finSumFinEquiv.symm (Fin.cast hdim.symm idx) = Sum.inr j
          rw [k, finSumFinEquiv.symm_apply_eq]; rfl
        rw [Function.comp_apply, heqv, Sum.elim_inr]
        dsimp only [cssGenFun]; rw [k, Fin.addCases_right]
        dsimp only; rw [effOfPauli_liftPauliZ, phaseVecEquiv_cssZVec]
    rw [heq]
    have hsum : (LinearIndependent (ZMod 2)
        (Sum.elim (fun i ↦ (G₁.row i, (0 : Fin n → ZMod 2)))
          (fun j ↦ ((0 : Fin n → ZMod 2), G₂.row j)))) := by
      rw [Fintype.linearIndependent_iff]; rintro c hc (i | j)
      · have hfst := congrArg Prod.fst hc
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Prod.fst_add,
          Prod.fst_sum, Prod.smul_fst, add_zero, Prod.fst_zero, smul_zero, Finset.sum_const_zero]
          at hfst
        exact Fintype.linearIndependent_iff.mp hG₁.2 (fun i' ↦ c (.inl i')) hfst i
      · have hsnd := congrArg Prod.snd hc
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Prod.snd_add,
          Prod.snd_sum, Prod.smul_snd, zero_add, Prod.snd_zero, smul_zero, Finset.sum_const_zero]
          at hsnd
        exact Fintype.linearIndependent_iff.mp hG₂.2 (fun j' ↦ c (.inr j')) hsnd j
    exact hsum.comp eqv eqv.injective

/-- Exact phase-space identification `S_eff = C₁⊥ × C₂⊥` of `cssStabilizerCode`. -/
theorem cssStabilizerCode_S_eff {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) :
    (cssStabilizerCode C₁ C₂ hdual).S_eff = C₁.euclideanDual.prod C₂.euclideanDual := by
  ext ⟨α, β⟩
  change (phaseVecEquiv n).symm (α, β) ∈ (cssUnitaryStabilizer C₁ C₂ hdual).map effOfPauli ↔ _
  rw [Submodule.mem_prod, Subgroup.mem_map]; constructor
  · rintro ⟨_, ⟨α', hα', β', hβ', rfl⟩, heq⟩
    rw [map_mul, effOfPauli_liftPauliX, effOfPauli_liftPauliZ,
      cssXVec_mul_cssZVec_eq_symm] at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((phaseVecEquiv n).symm.injective heq)
    exact ⟨hα', hβ'⟩
  · rintro ⟨hα, hβ⟩
    refine ⟨liftPauliX α * liftPauliZ β, ⟨α, hα, β, hβ, rfl⟩, ?_⟩
    rw [map_mul, effOfPauli_liftPauliX, effOfPauli_liftPauliZ, cssXVec_mul_cssZVec_eq_symm]

/-- Exact phase-space identification `N_eff = C₂ × C₁` via `TauCeti.symplecticDual_prod`. -/
theorem cssStabilizerCode_N_eff {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) :
    (cssStabilizerCode C₁ C₂ hdual).N_eff = C₂.prod C₁ := by
  change TauCeti.symplecticDual (cssStabilizerCode C₁ C₂ hdual).S_eff = C₂.prod C₁
  rw [cssStabilizerCode_S_eff, TauCeti.symplecticDual_prod,
    Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_euclideanDual]

theorem mem_cssStabilizerCode_S_group_iff {n : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
    {hdual : C₂.euclideanDual ≤ C₁} {e : Fin n → Pauli1} :
    e ∈ (cssStabilizerCode C₁ C₂ hdual).S_group ↔
      ∃ x ∈ cssStabilizerX C₁, ∃ z ∈ cssStabilizerZ C₂, e = x * z := by
  rw [← pauliSubgroup_phaseSubmodule (cssStabilizerCode C₁ C₂ hdual).S_group, mem_pauliSubgroup]
  change phaseVecEquiv n e ∈ (cssStabilizerCode C₁ C₂ hdual).S_eff ↔ _
  rw [cssStabilizerCode_S_eff, Submodule.mem_prod]; constructor
  · rintro ⟨hα, hβ⟩
    refine ⟨cssXVec (phaseVecEquiv n e).1, mem_cssStabilizerX_iff.mpr ⟨_, hα, rfl⟩,
      cssZVec (phaseVecEquiv n e).2, mem_cssStabilizerZ_iff.mpr ⟨_, hβ, rfl⟩, ?_⟩
    exact (phaseVecEquiv n).injective (by simp)
  · rintro ⟨_, hx, _, hz, rfl⟩
    obtain ⟨α, hα, rfl⟩ := mem_cssStabilizerX_iff.mp hx
    obtain ⟨β, hβ, rfl⟩ := mem_cssStabilizerZ_iff.mp hz
    rw [phaseVecEquiv_cssXVec_mul_cssZVec]; exact Submodule.mem_prod.mpr ⟨hα, hβ⟩

theorem mem_cssStabilizerCode_N_group_iff {n : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
    {hdual : C₂.euclideanDual ≤ C₁} {e : Fin n → Pauli1} :
    e ∈ (cssStabilizerCode C₁ C₂ hdual).N_group ↔
      ∃ x ∈ cssNormalizerX C₂, ∃ z ∈ cssNormalizerZ C₁, e = x * z := by
  change phaseVecEquiv n e ∈ (cssStabilizerCode C₁ C₂ hdual).N_eff ↔ _
  rw [cssStabilizerCode_N_eff, Submodule.mem_prod]
  constructor
  · rintro ⟨hα, hβ⟩
    refine ⟨cssXVec (phaseVecEquiv n e).1, mem_cssNormalizerX_iff.mpr ⟨_, hα, rfl⟩,
      cssZVec (phaseVecEquiv n e).2, mem_cssNormalizerZ_iff.mpr ⟨_, hβ, rfl⟩, ?_⟩
    exact (phaseVecEquiv n).injective (by simp)
  · rintro ⟨_, hx, _, hz, rfl⟩
    obtain ⟨α, hα, rfl⟩ := mem_cssNormalizerX_iff.mp hx
    obtain ⟨β, hβ, rfl⟩ := mem_cssNormalizerZ_iff.mp hz
    rw [phaseVecEquiv_cssXVec_mul_cssZVec]; exact ⟨hα, hβ⟩

/-! ### 3. Syndrome Factorization Against Parity-Check Matrices `H₁, H₂` -/

/-- $X$-stabilizer syndrome $\sigma_X(e)_i = s_X^i * e$ from parity-check matrix `H₁` of `C₁`. -/
def cssSyndromeX {r₁ n : ℕ} (H₁ : Matrix (Fin r₁) (Fin n) (ZMod 2))
    (e : Fin n → Pauli1) : Fin r₁ → ZMod 2 :=
  fun i ↦ pauliInner (cssXVec (H₁.row i)) e

/-- $Z$-stabilizer syndrome $\sigma_Z(e)_j = s_Z^j * e$ from parity-check matrix `H₂` of `C₂`. -/
def cssSyndromeZ {r₂ n : ℕ} (H₂ : Matrix (Fin r₂) (Fin n) (ZMod 2))
    (e : Fin n → Pauli1) : Fin r₂ → ZMod 2 :=
  fun j ↦ pauliInner (cssZVec (H₂.row j)) e

lemma cssSyndromeX_eq_mulVec {r₁ n : ℕ} (H₁ : Matrix (Fin r₁) (Fin n) (ZMod 2))
    (e : Fin n → Pauli1) : cssSyndromeX H₁ e = Matrix.mulVec H₁ (phaseVecEquiv n e).2 := by
  have he : e = cssXVec (phaseVecEquiv n e).1 * cssZVec (phaseVecEquiv n e).2 :=
    (phaseVecEquiv n).injective (by simp)
  ext i; rw [cssSyndromeX]; nth_rw 1 [he]
  rw [pauliInner_mul_right, pauliInner_cssXVec_cssXVec, zero_add, pauliInner_cssXVec_cssZVec]
  rfl

lemma cssSyndromeZ_eq_mulVec {r₂ n : ℕ} (H₂ : Matrix (Fin r₂) (Fin n) (ZMod 2))
    (e : Fin n → Pauli1) : cssSyndromeZ H₂ e = Matrix.mulVec H₂ (phaseVecEquiv n e).1 := by
  have he : e = cssXVec (phaseVecEquiv n e).1 * cssZVec (phaseVecEquiv n e).2 :=
    (phaseVecEquiv n).injective (by simp)
  ext j; rw [cssSyndromeZ]; nth_rw 1 [he]
  rw [pauliInner_mul_right, pauliInner_cssZVec_cssZVec, add_zero, pauliInner_cssZVec_cssXVec]
  rfl

@[simp] lemma cssSyndromeX_cssXVec {r₁ n : ℕ} (H₁ : Matrix (Fin r₁) (Fin n) (ZMod 2))
    (α : Fin n → ZMod 2) : cssSyndromeX H₁ (cssXVec α) = 0 := by
  rw [cssSyndromeX_eq_mulVec, phaseVecEquiv_cssXVec, Matrix.mulVec_zero]

@[simp] lemma cssSyndromeZ_cssZVec {r₂ n : ℕ} (H₂ : Matrix (Fin r₂) (Fin n) (ZMod 2))
    (β : Fin n → ZMod 2) : cssSyndromeZ H₂ (cssZVec β) = 0 := by
  rw [cssSyndromeZ_eq_mulVec, phaseVecEquiv_cssZVec, Matrix.mulVec_zero]

lemma cssSyndromeX_mul {r₁ n : ℕ} (H₁ : Matrix (Fin r₁) (Fin n) (ZMod 2))
    (e₁ e₂ : Fin n → Pauli1) :
    cssSyndromeX H₁ (e₁ * e₂) = cssSyndromeX H₁ e₁ + cssSyndromeX H₁ e₂ := by
  ext i; simp [cssSyndromeX, pauliInner_mul_right]

lemma cssSyndromeZ_mul {r₂ n : ℕ} (H₂ : Matrix (Fin r₂) (Fin n) (ZMod 2))
    (e₁ e₂ : Fin n → Pauli1) :
    cssSyndromeZ H₂ (e₁ * e₂) = cssSyndromeZ H₂ e₁ + cssSyndromeZ H₂ e₂ := by
  ext j; simp [cssSyndromeZ, pauliInner_mul_right]

private lemma euclideanDual_eq_generatedBy_of_isParityCheck {r n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) : C.euclideanDual = H.generatedBy := by
  have h1 := Matrix.checkedBy_eq_orthogonal_generatedBy H
  have h2 := Submodule.euclideanDual_eq_orthogonalBilin H.generatedBy
  rw [LinearCode.isParityCheckMatrix_def] at hH
  rw [hH] at h1
  change C = Submodule.orthogonalBilin (dotProductBilin (ZMod 2) (ZMod 2)) H.generatedBy at h1
  rw [h1, ← h2, Submodule.euclideanDual_euclideanDual]

theorem cssStabilizerX_eq_closure_rows {r₁ n : ℕ} {C₁ : LinearCode (ZMod 2) (Fin n)}
    {H₁ : Matrix (Fin r₁) (Fin n) (ZMod 2)} (hH₁ : C₁.IsParityCheckMatrix H₁) :
    cssStabilizerX C₁ = Subgroup.closure (Set.range fun i ↦ cssXVec (H₁.row i)) := by
  have hgen : C₁.euclideanDual = Submodule.span (ZMod 2) (Set.range H₁.row) := by
    rw [euclideanDual_eq_generatedBy_of_isParityCheck hH₁, Matrix.generatedBy_eq_span_rows]
  refine le_antisymm ?_ ?_
  · intro v hv; rcases mem_cssStabilizerX_iff.mp hv with ⟨α, hα, rfl⟩
    clear hv; rw [hgen] at hα
    induction hα using Submodule.span_induction with
    | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact Subgroup.subset_closure ⟨i, rfl⟩
    | zero => rw [cssXVec_zero]; exact Subgroup.one_mem _
    | add _ _ _ _ ha hb => rw [cssXVec_add]; exact Subgroup.mul_mem _ ha hb
    | smul c x _ hx =>
      have hc : c = 0 ∨ c = 1 := by revert c; decide
      rcases hc with rfl | rfl
      · rw [zero_smul, cssXVec_zero]; exact Subgroup.one_mem _
      · rwa [one_smul]
  · rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩
    exact mem_cssStabilizerX_iff.mpr
      ⟨H₁.row i, by rw [hgen]; exact Submodule.subset_span ⟨i, rfl⟩, rfl⟩

theorem cssStabilizerZ_eq_closure_rows {r₂ n : ℕ} {C₂ : LinearCode (ZMod 2) (Fin n)}
    {H₂ : Matrix (Fin r₂) (Fin n) (ZMod 2)} (hH₂ : C₂.IsParityCheckMatrix H₂) :
    cssStabilizerZ C₂ = Subgroup.closure (Set.range fun j ↦ cssZVec (H₂.row j)) := by
  have hgen : C₂.euclideanDual = Submodule.span (ZMod 2) (Set.range H₂.row) := by
    rw [euclideanDual_eq_generatedBy_of_isParityCheck hH₂, Matrix.generatedBy_eq_span_rows]
  refine le_antisymm ?_ ?_
  · intro v hv; rcases mem_cssStabilizerZ_iff.mp hv with ⟨β, hβ, rfl⟩
    clear hv; rw [hgen] at hβ
    induction hβ using Submodule.span_induction with
    | mem _ hx => obtain ⟨j, rfl⟩ := hx; exact Subgroup.subset_closure ⟨j, rfl⟩
    | zero => rw [cssZVec_zero]; exact Subgroup.one_mem _
    | add _ _ _ _ ha hb => rw [cssZVec_add]; exact Subgroup.mul_mem _ ha hb
    | smul c x _ hx =>
      have hc : c = 0 ∨ c = 1 := by revert c; decide
      rcases hc with rfl | rfl
      · rw [zero_smul, cssZVec_zero]; exact Subgroup.one_mem _
      · rwa [one_smul]
  · rw [Subgroup.closure_le]; rintro _ ⟨j, rfl⟩
    exact mem_cssStabilizerZ_iff.mpr
      ⟨H₂.row j, by rw [hgen]; exact Submodule.subset_span ⟨j, rfl⟩, rfl⟩

theorem cssSyndromeX_eq_zero_iff_mem_cssNormalizerZ {r₁ n : ℕ}
    {C₁ : LinearCode (ZMod 2) (Fin n)} {H₁ : Matrix (Fin r₁) (Fin n) (ZMod 2)}
    (hH₁ : C₁.IsParityCheckMatrix H₁) {e : Fin n → Pauli1} (heZ : IsPureZ e) :
    cssSyndromeX H₁ e = 0 ↔ e ∈ cssNormalizerZ C₁ := by
  obtain ⟨β, rfl⟩ := isPureZ_iff_exists_cssZVec.mp heZ
  rw [cssSyndromeX_eq_mulVec, phaseVecEquiv_cssZVec, mem_cssNormalizerZ_iff,
    ← LinearCode.isParityCheckMatrix_iff_mem.mp hH₁]
  exact ⟨fun h ↦ ⟨β, h, rfl⟩, fun ⟨_, hβ, h⟩ ↦ (cssZVec_injective h) ▸ hβ⟩

theorem cssSyndromeZ_eq_zero_iff_mem_cssNormalizerX {r₂ n : ℕ}
    {C₂ : LinearCode (ZMod 2) (Fin n)} {H₂ : Matrix (Fin r₂) (Fin n) (ZMod 2)}
    (hH₂ : C₂.IsParityCheckMatrix H₂) {e : Fin n → Pauli1} (heX : IsPureX e) :
    cssSyndromeZ H₂ e = 0 ↔ e ∈ cssNormalizerX C₂ := by
  obtain ⟨α, rfl⟩ := isPureX_iff_exists_cssXVec.mp heX
  rw [cssSyndromeZ_eq_mulVec, phaseVecEquiv_cssXVec, mem_cssNormalizerX_iff,
    ← LinearCode.isParityCheckMatrix_iff_mem.mp hH₂]
  exact ⟨fun h ↦ ⟨α, h, rfl⟩, fun ⟨_, hα, h⟩ ↦ (cssXVec_injective h) ▸ hα⟩

theorem cssSyndrome_eq_zero_iff_mem_N_group {r₁ r₂ n : ℕ}
    {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hdual : C₂.euclideanDual ≤ C₁)
    {H₁ : Matrix (Fin r₁) (Fin n) (ZMod 2)} {H₂ : Matrix (Fin r₂) (Fin n) (ZMod 2)}
    (hH₁ : C₁.IsParityCheckMatrix H₁) (hH₂ : C₂.IsParityCheckMatrix H₂) (e : Fin n → Pauli1) :
    cssSyndromeX H₁ e = 0 ∧ cssSyndromeZ H₂ e = 0 ↔
      e ∈ (cssStabilizerCode C₁ C₂ hdual).N_group := by
  change _ ↔ phaseVecEquiv n e ∈ (cssStabilizerCode C₁ C₂ hdual).N_eff
  rw [cssStabilizerCode_N_eff, Submodule.mem_prod,
    cssSyndromeX_eq_mulVec, cssSyndromeZ_eq_mulVec,
    ← LinearCode.isParityCheckMatrix_iff_mem.mp hH₂,
    ← LinearCode.isParityCheckMatrix_iff_mem.mp hH₁, and_comm]

/-! ### 4. Independent-Error DML Coset Factorization and Optimality (§6.1) -/

/-- Single-qubit independent $X$/$Z$ error distribution with marginals `pX, pZ : Bool → ℝ`. -/
def independentXZProb (pX pZ : Bool → ℝ) (a : Pauli1) : ℝ :=
  pX a.toBool.1 * pZ a.toBool.2

@[simp] lemma independentXZProb_apply (pX pZ : Bool → ℝ) (x z : Bool) :
    independentXZProb pX pZ (Pauli1.ofBool x z) = pX x * pZ z := by
  simp [independentXZProb]

/-- **CSS DML Coset Sum-Product Factorization (§6.1, lines 1029–1034)**:
for independent $X$ and $Z$ errors (`p = independentXZProb pX pZ`) and any representatives
`ρ_X, ℓ_X ∈ {I, X}^n` and `ρ_Z, ℓ_Z ∈ {I, Z}^n`, the scaled full coset sum-product equals the
product of the separate $X$- and $Z$-coset sum-products. -/
theorem sum_cssCosetMul_channelProb_factor {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) (pX pZ : Bool → ℝ)
    {ρ_X ρ_Z ℓ_X ℓ_Z : Fin n → Pauli1}
    (hρX : IsPureX ρ_X) (hρZ : IsPureZ ρ_Z) (hℓX : IsPureX ℓ_X) (hℓZ : IsPureZ ℓ_Z) :
    (independentXZProb pX pZ .I) ^ n *
        (∑ w ∈ @Finset.filter _ (· ∈ cosetMul (ρ_X * ρ_Z)
            (cosetMul (ℓ_X * ℓ_Z)
              ((cssStabilizerCode C₁ C₂ hdual).S_group : Set (Fin n → Pauli1))))
            (Classical.decPred _) Finset.univ,
          channelProb (independentXZProb pX pZ) w) =
      (∑ w_X ∈ @Finset.filter _ (· ∈ cosetMul ℓ_X (cssStabilizerX C₁ : Set (Fin n → Pauli1)))
            (Classical.decPred _) Finset.univ,
          ∏ i : Fin n, independentXZProb pX pZ (ρ_X i * w_X i)) *
        (∑ w_Z ∈ @Finset.filter _ (· ∈ cosetMul ℓ_Z (cssStabilizerZ C₂ : Set (Fin n → Pauli1)))
            (Classical.decPred _) Finset.univ,
          ∏ i : Fin n, independentXZProb pX pZ (ρ_Z i * w_Z i)) := by
  classical
  let p := independentXZProb pX pZ
  let SX_set := @Finset.filter _ (· ∈ cosetMul ℓ_X (cssStabilizerX C₁ : Set (Fin n → Pauli1)))
    (Classical.decPred _) Finset.univ
  let SZ_set := @Finset.filter _ (· ∈ cosetMul ℓ_Z (cssStabilizerZ C₂ : Set (Fin n → Pauli1)))
    (Classical.decPred _) Finset.univ
  let S_full := @Finset.filter _ (· ∈ cosetMul (ρ_X * ρ_Z)
    (cosetMul (ℓ_X * ℓ_Z) ((cssStabilizerCode C₁ C₂ hdual).S_group : Set (Fin n → Pauli1))))
    (Classical.decPred _) Finset.univ
  have hwX_pure : ∀ w_X ∈ SX_set, IsPureX w_X := fun w_X hw ↦ by
    rcases (Finset.mem_filter.mp hw).2 with ⟨s_X, hsX, rfl⟩
    obtain ⟨α, _, rfl⟩ := mem_cssStabilizerX_iff.mp hsX
    exact isPureX_mul hℓX (cssXVec_isPureX α)
  have hwZ_pure : ∀ w_Z ∈ SZ_set, IsPureZ w_Z := fun w_Z hw ↦ by
    rcases (Finset.mem_filter.mp hw).2 with ⟨s_Z, hsZ, rfl⟩
    obtain ⟨β, _, rfl⟩ := mem_cssStabilizerZ_iff.mp hsZ
    exact isPureZ_mul hℓZ (cssZVec_isPureZ β)
  have hprod_id : ∀ (w_X w_Z : Fin n → Pauli1), IsPureX w_X → IsPureZ w_Z →
      p .I ^ n * channelProb p ((ρ_X * w_X) * (ρ_Z * w_Z)) =
        (∏ i : Fin n, p (ρ_X i * w_X i)) * (∏ i : Fin n, p (ρ_Z i * w_Z i)) := by
    intro w_X w_Z hwX hwZ
    have huX := isPureX_mul hρX hwX; have huZ := isPureZ_mul hρZ hwZ
    have hpow : p .I ^ n = ∏ _ : Fin n, p .I := by simp
    rw [hpow, channelProb_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hax : ∃ a : Bool, ρ_X i * w_X i = Pauli1.ofBool a false :=
      (huX i).elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
    have hbz : ∃ b : Bool, ρ_Z i * w_Z i = Pauli1.ofBool false b :=
      (huZ i).elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
    obtain ⟨a, ha⟩ := hax; obtain ⟨b, hb⟩ := hbz
    change p .I * p ((ρ_X i * w_X i) * (ρ_Z i * w_Z i)) =
      p (ρ_X i * w_X i) * p (ρ_Z i * w_Z i)
    rw [show ρ_X i * w_X i = Pauli1.ofBool a false from ha,
      show ρ_Z i * w_Z i = Pauli1.ofBool false b from hb, ← Pauli1.ofBool_xor]
    simp only [p, independentXZProb, Pauli1.toBool_ofBool, Bool.xor_false, Bool.false_xor]
    change (pX false * pZ false) * (pX a * pZ b) = (pX a * pZ false) * (pX false * pZ b)
    ring
  have hin_full : ∀ (w_X w_Z : Fin n → Pauli1),
      w_X ∈ SX_set → w_Z ∈ SZ_set → (ρ_X * w_X) * (ρ_Z * w_Z) ∈ S_full := by
    rintro w_X w_Z hwX hwZ
    rw [Finset.mem_filter] at hwX hwZ
    obtain ⟨s_X, hsX, rfl⟩ := hwX.2; obtain ⟨s_Z, hsZ, rfl⟩ := hwZ.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_cosetMul_iff.mpr ⟨(ℓ_X * s_X) * (ℓ_Z * s_Z),
        mem_cosetMul_iff.mpr ⟨s_X * s_Z, mem_cssStabilizerCode_S_group_iff.mpr
          ⟨s_X, hsX, s_Z, hsZ, rfl⟩, by ac_rfl⟩, by ac_rfl⟩⟩
  rw [Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij'
    (fun w _ ↦ (ρ_X * cssXVec (phaseVecEquiv n w).1, ρ_Z * cssZVec (phaseVecEquiv n w).2))
    (fun q _ ↦ (ρ_X * q.1) * (ρ_Z * q.2)) ?_ ?_ ?_ ?_ ?_
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cosetMul_iff] at hw
    obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := hw
    obtain ⟨s_X, hsX, s_Z, hsZ, rfl⟩ := mem_cssStabilizerCode_S_group_iff.mp hs
    obtain ⟨α_ρ, rfl⟩ := isPureX_iff_exists_cssXVec.mp hρX
    obtain ⟨α_ℓ, rfl⟩ := isPureX_iff_exists_cssXVec.mp hℓX
    obtain ⟨α_s, hαs, rfl⟩ := mem_cssStabilizerX_iff.mp hsX
    obtain ⟨β_ρ, rfl⟩ := isPureZ_iff_exists_cssZVec.mp hρZ
    obtain ⟨β_ℓ, rfl⟩ := isPureZ_iff_exists_cssZVec.mp hℓZ
    obtain ⟨β_s, hβs, rfl⟩ := mem_cssStabilizerZ_iff.mp hsZ
    have heff : ((cssXVec α_ρ * cssZVec β_ρ) * ((cssXVec α_ℓ * cssZVec β_ℓ) *
        (cssXVec α_s * cssZVec β_s))) =
        cssXVec (α_ρ + α_ℓ + α_s) * cssZVec (β_ρ + β_ℓ + β_s) := by
      simp only [cssXVec_add, cssZVec_add]; ac_rfl
    rw [heff, phaseVecEquiv_cssXVec_mul_cssZVec]
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_cosetMul_iff.mpr ⟨cssXVec α_s, mem_cssStabilizerX_iff.mpr ⟨α_s, hαs, rfl⟩, ?_⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_cosetMul_iff.mpr ⟨cssZVec β_s, mem_cssStabilizerZ_iff.mpr ⟨β_s, hβs, rfl⟩, ?_⟩⟩⟩
    · simp only [cssXVec_add, ← mul_assoc, mul_self_effective, one_mul]
    · simp only [cssZVec_add, ← mul_assoc, mul_self_effective, one_mul]
  · rintro ⟨w_X, w_Z⟩ hmem; rw [Finset.mem_product] at hmem
    exact hin_full w_X w_Z hmem.1 hmem.2
  · intro w _
    have hw_eq : w = cssXVec (phaseVecEquiv n w).1 * cssZVec (phaseVecEquiv n w).2 :=
      (phaseVecEquiv n).injective (by simp)
    dsimp only
    calc (ρ_X * (ρ_X * cssXVec (phaseVecEquiv n w).1)) *
          (ρ_Z * (ρ_Z * cssZVec (phaseVecEquiv n w).2))
        = cssXVec (phaseVecEquiv n w).1 * cssZVec (phaseVecEquiv n w).2 := by
          simp only [← mul_assoc, mul_self_effective, one_mul]
      _ = w := hw_eq.symm
  · rintro ⟨w_X, w_Z⟩ hmem; rw [Finset.mem_product] at hmem
    have hx := isPureX_mul hρX (hwX_pure w_X hmem.1)
    have hz := isPureZ_mul hρZ (hwZ_pure w_Z hmem.2)
    obtain ⟨α, hα⟩ := isPureX_iff_exists_cssXVec.mp hx
    obtain ⟨β, hβ⟩ := isPureZ_iff_exists_cssZVec.mp hz
    dsimp only; rw [hα, hβ, phaseVecEquiv_cssXVec_mul_cssZVec]
    ext1
    · rw [← hα, ← mul_assoc, mul_self_effective, one_mul]
    · rw [← hβ, ← mul_assoc, mul_self_effective, one_mul]
  · intro w _
    have hw_eq : w = (ρ_X * (ρ_X * cssXVec (phaseVecEquiv n w).1)) *
        (ρ_Z * (ρ_Z * cssZVec (phaseVecEquiv n w).2)) := by
      simp only [← mul_assoc, mul_self_effective, one_mul]
      exact (phaseVecEquiv n).injective (by simp)
    have h1 := hprod_id (ρ_X * cssXVec (phaseVecEquiv n w).1)
      (ρ_Z * cssZVec (phaseVecEquiv n w).2)
      (isPureX_mul hρX (cssXVec_isPureX _)) (isPureZ_mul hρZ (cssZVec_isPureZ _))
    dsimp only; rw [← hw_eq] at h1; exact h1

/-- **Separate CSS DML optimality (§6.1, lines 1015–1034)**: under an independent $X$/$Z$ error
channel with `p .I > 0` and nonnegative marginals, choosing optimal pure-$X$ and pure-$Z$ logical
coset representatives `ℓ_X ∈ N_X` and `ℓ_Z ∈ N_Z` independently maximizes the full stabilizer coset
sum-product `∑ w ∈ cosetMul (ρ_X * ρ_Z) (cosetMul (ℓ * ℓ') S), channelProb p w` over all
`ℓ' ∈ N_group`. -/
theorem css_dml_independent_optimality {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) (pX pZ : Bool → ℝ)
    (hpX : ∀ b, 0 ≤ pX b) (hpZ : ∀ b, 0 ≤ pZ b) (hp0 : 0 < independentXZProb pX pZ .I)
    {ρ_X ρ_Z ℓ_X ℓ_Z : Fin n → Pauli1}
    (hρX : IsPureX ρ_X) (hρZ : IsPureZ ρ_Z) (hℓX : IsPureX ℓ_X) (hℓZ : IsPureZ ℓ_Z)
    (hoptX : ∀ ℓ'_X ∈ cssNormalizerX C₂,
      (∑ w_X ∈ @Finset.filter _ (· ∈ cosetMul ℓ'_X (cssStabilizerX C₁ : Set (Fin n → Pauli1)))
            (Classical.decPred _) Finset.univ,
          ∏ i : Fin n, independentXZProb pX pZ (ρ_X i * w_X i)) ≤
        ∑ w_X ∈ @Finset.filter _ (· ∈ cosetMul ℓ_X (cssStabilizerX C₁ : Set (Fin n → Pauli1)))
            (Classical.decPred _) Finset.univ,
          ∏ i : Fin n, independentXZProb pX pZ (ρ_X i * w_X i))
    (hoptZ : ∀ ℓ'_Z ∈ cssNormalizerZ C₁,
      (∑ w_Z ∈ @Finset.filter _ (· ∈ cosetMul ℓ'_Z (cssStabilizerZ C₂ : Set (Fin n → Pauli1)))
            (Classical.decPred _) Finset.univ,
          ∏ i : Fin n, independentXZProb pX pZ (ρ_Z i * w_Z i)) ≤
        ∑ w_Z ∈ @Finset.filter _ (· ∈ cosetMul ℓ_Z (cssStabilizerZ C₂ : Set (Fin n → Pauli1)))
            (Classical.decPred _) Finset.univ,
          ∏ i : Fin n, independentXZProb pX pZ (ρ_Z i * w_Z i))
    {ℓ' : Fin n → Pauli1} (hℓ' : ℓ' ∈ (cssStabilizerCode C₁ C₂ hdual).N_group) :
    (∑ w ∈ @Finset.filter _ (· ∈ cosetMul (ρ_X * ρ_Z)
          (cosetMul ℓ' ((cssStabilizerCode C₁ C₂ hdual).S_group : Set (Fin n → Pauli1))))
          (Classical.decPred _) Finset.univ,
        channelProb (independentXZProb pX pZ) w) ≤
      ∑ w ∈ @Finset.filter _ (· ∈ cosetMul (ρ_X * ρ_Z)
          (cosetMul (ℓ_X * ℓ_Z) ((cssStabilizerCode C₁ C₂ hdual).S_group : Set (Fin n → Pauli1))))
          (Classical.decPred _) Finset.univ,
        channelProb (independentXZProb pX pZ) w := by
  classical
  obtain ⟨ℓ'_X, hℓ'_X, ℓ'_Z, hℓ'_Z, rfl⟩ := mem_cssStabilizerCode_N_group_iff.mp hℓ'
  have hpureX' : IsPureX ℓ'_X := by
    obtain ⟨α, _, rfl⟩ := mem_cssNormalizerX_iff.mp hℓ'_X; exact cssXVec_isPureX α
  have hpureZ' : IsPureZ ℓ'_Z := by
    obtain ⟨β, _, rfl⟩ := mem_cssNormalizerZ_iff.mp hℓ'_Z; exact cssZVec_isPureZ β
  have hfac' := sum_cssCosetMul_channelProb_factor C₁ C₂ hdual pX pZ hρX hρZ hpureX' hpureZ'
  have hfac := sum_cssCosetMul_channelProb_factor C₁ C₂ hdual pX pZ hρX hρZ hℓX hℓZ
  have hnonneg : ∀ (b : Fin n → Pauli1), 0 ≤ ∏ i : Fin n, independentXZProb pX pZ (b i) :=
    fun b ↦ Finset.prod_nonneg fun i _ ↦ mul_nonneg (hpX _) (hpZ _)
  have hmul_le :
      (∑ w_X ∈ @Finset.filter _ (· ∈ cosetMul ℓ'_X (cssStabilizerX C₁ : Set (Fin n → Pauli1)))
            (Classical.decPred _) Finset.univ,
          ∏ i : Fin n, independentXZProb pX pZ (ρ_X i * w_X i)) *
        (∑ w_Z ∈ @Finset.filter _ (· ∈ cosetMul ℓ'_Z (cssStabilizerZ C₂ : Set (Fin n → Pauli1)))
            (Classical.decPred _) Finset.univ,
          ∏ i : Fin n, independentXZProb pX pZ (ρ_Z i * w_Z i)) ≤
      (∑ w_X ∈ @Finset.filter _ (· ∈ cosetMul ℓ_X (cssStabilizerX C₁ : Set (Fin n → Pauli1)))
            (Classical.decPred _) Finset.univ,
          ∏ i : Fin n, independentXZProb pX pZ (ρ_X i * w_X i)) *
        (∑ w_Z ∈ @Finset.filter _ (· ∈ cosetMul ℓ_Z (cssStabilizerZ C₂ : Set (Fin n → Pauli1)))
            (Classical.decPred _) Finset.univ,
          ∏ i : Fin n, independentXZProb pX pZ (ρ_Z i * w_Z i)) :=
    mul_le_mul (hoptX ℓ'_X hℓ'_X) (hoptZ ℓ'_Z hℓ'_Z)
      (Finset.sum_nonneg fun _ _ ↦ hnonneg _)
      (le_trans (Finset.sum_nonneg fun _ _ ↦ hnonneg _) (hoptX ℓ'_X hℓ'_X))
  have hpow_pos : 0 < independentXZProb pX pZ .I ^ n := pow_pos hp0 n
  have hle_scaled :
      independentXZProb pX pZ .I ^ n *
          (∑ w ∈ @Finset.filter _ (· ∈ cosetMul (ρ_X * ρ_Z)
              (cosetMul (ℓ'_X * ℓ'_Z)
                ((cssStabilizerCode C₁ C₂ hdual).S_group : Set (Fin n → Pauli1))))
              (Classical.decPred _) Finset.univ,
            channelProb (independentXZProb pX pZ) w) ≤
        independentXZProb pX pZ .I ^ n *
          (∑ w ∈ @Finset.filter _ (· ∈ cosetMul (ρ_X * ρ_Z)
              (cosetMul (ℓ_X * ℓ_Z)
                ((cssStabilizerCode C₁ C₂ hdual).S_group : Set (Fin n → Pauli1))))
              (Classical.decPred _) Finset.univ,
            channelProb (independentXZProb pX pZ) w) := by
    calc _ = _ := hfac'
      _ ≤ _ := hmul_le
      _ = _ := hfac.symm
  exact (mul_le_mul_iff_right₀ hpow_pos).mp (by convert hle_scaled)

end Papers.arxiv_2410_07897
end
