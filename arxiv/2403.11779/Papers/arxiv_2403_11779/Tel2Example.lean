module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerard Memmi, "Home Spaces and Invariants
   to Analyze Parameterized Petri Nets", arXiv:2403.11779, https://arxiv.org/abs/2403.11779.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11779.Decomposition
public import Papers.arxiv_2403_11779.Defs
public import Papers.arxiv_2403_11779.TelExample

import Mathlib.Tactic.Ring
import Papers.arxiv_2403_11779.HomeSpaces

/-!
# Section 6.2 (Part 2): Corrected Telecommunication Petri Net `TEL2(x,y)`

This module formalizes the corrected Petri net `TEL2(x,y)` from Section 6.2 of Gerard Memmi,
*"Home Spaces and Invariants to Analyze Parameterized Petri Nets"* (`arXiv:2403.11779`,
`main.tex:993-1023`, Figure `\label{fig: mame2}`).

## Main definitions

- `Tel2Place`, `tel2Net`, `tel2Init`, `tel2F₁`, `tel2F₂`, `tel2F₃`, `tel2F₄`, `tel2GB₂`.

## Main results

- `tel2GB₂_isGeneratingSet_nat`, `tel2Net_isMinimalSemiflow_iff`, `tel2GB₂_minimalSupports`.
- `tel2Net_mu_CLA`, `tel2Net_mu_CA`, and `tel2Net_propP2` (`q(CLA) ≤ min(x, y)` and
  `q(CA) ≤ min(x, y)`).
- `tel2Net_init_isHomeState`, `tel2Net_isLive`, `tel2Net_propP1`.
-/

public section

namespace Papers.arxiv_2403_11779

section TEL2

/-- Places of `TEL2(x,y)` (`main.tex:996`, Figure `\label{fig: mame2}`):
`P_TEL` extended with place `WA`. -/
inductive Tel2Place : Type
  | LA
  | CLA
  | WLA
  | A
  | CA
  | PU
  | S
  | F
  | R
  | WA
  deriving DecidableEq

/-- `Fintype` instance for `Tel2Place`. -/
instance instFintypeTel2Place : Fintype Tel2Place where
  elems := {.LA, .CLA, .WLA, .A, .CA, .PU, .S, .F, .R, .WA}
  complete p := by cases p <;> simp

private def tel2Unit (p₀ : Tel2Place) : Tel2Place → ℕ :=
  fun p => if p = p₀ then 1 else 0

/-- The Petri net `TEL2(x,y)` (`main.tex:996,1017-1020`, Figure `\label{fig: mame2}`):
obtained from `TEL(x,y)` by adding place `WA` as output of `t₈` and input of `t₉`. -/
def tel2Net : PetriNet Tel2Place TelTrans where
  pre p t :=
    match t, p with
    | .t₁, .LA => 1
    | .t₂, .S => 1
    | .t₃, .CLA => 1
    | .t₃, .F => 1
    | .t₄, .CLA => 1
    | .t₅, .S => 1
    | .t₆, .WLA => 1
    | .t₆, .F => 1
    | .t₇, .A => 1
    | .t₇, .PU => 1
    | .t₈, .CA => 1
    | .t₉, .R => 1
    | .t₉, .WA => 1
    | _, _ => 0
  post p t :=
    match t, p with
    | .t₁, .PU => 1
    | .t₂, .CLA => 1
    | .t₃, .LA => 1
    | .t₃, .R => 1
    | .t₄, .WLA => 1
    | .t₄, .R => 1
    | .t₅, .WLA => 1
    | .t₅, .R => 1
    | .t₆, .LA => 1
    | .t₇, .S => 1
    | .t₇, .CA => 1
    | .t₈, .F => 1
    | .t₈, .WA => 1
    | .t₉, .A => 1
    | _, _ => 0

/-- Parameterized initial marking `q₀` of `TEL2(x,y)`: `q₀(LA) = x`, `q₀(A) = y`, `0` elsewhere. -/
def tel2Init (x y : ℕ) : Tel2Place → ℕ
  | .LA => x
  | .A => y
  | _ => 0

/-- Minimal semiflow `f₁` of `TEL2(x,y)`. -/
def tel2F₁ : Tel2Place → ℕ
  | .LA | .CLA | .WLA | .PU | .S => 1
  | _ => 0

/-- Minimal semiflow `f₂` of `TEL2(x,y)`. -/
def tel2F₂ : Tel2Place → ℕ
  | .LA | .PU | .F | .CA => 1
  | _ => 0

/-- Minimal semiflow `f₃` of `TEL2(x,y)`. -/
def tel2F₃ : Tel2Place → ℕ
  | .CLA | .S | .R | .A => 1
  | _ => 0

/-- Fourth minimal semiflow `f₄` of `TEL2(x,y)` (`main.tex:998,1018`):
support `{A, CA, WA}`. -/
def tel2F₄ : Tel2Place → ℕ
  | .A | .CA | .WA => 1
  | _ => 0

/-- Augmented generating set `𝒢ℬ₂ = {f₁, f₂, f₃, f₄}` of `TEL2(x,y)` (`main.tex:1018`). -/
def tel2GB₂ : Finset (Tel2Place → ℕ) :=
  {tel2F₁, tel2F₂, tel2F₃, tel2F₄}

private theorem tel2Place_sum (f : Tel2Place → ℕ) :
    ∑ p : Tel2Place, f p =
      f .LA + f .CLA + f .WLA + f .A + f .CA + f .PU + f .S + f .F + f .R + f .WA := by
  have huniv : (Finset.univ : Finset Tel2Place) =
      {.LA, .CLA, .WLA, .A, .CA, .PU, .S, .F, .R, .WA} := by
    ext p; cases p <;> simp
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true]
  ring

/-- Evaluation of `f₁ᵀ q` on `TEL2(x,y)`. -/
theorem tel2F₁_dotProduct (q : Tel2Place → ℕ) :
    dotProduct tel2F₁ q = q .LA + q .CLA + q .WLA + q .PU + q .S := by
  simp only [dotProduct, tel2Place_sum, tel2F₁, one_mul, zero_mul]; omega

/-- Evaluation of `f₂ᵀ q` on `TEL2(x,y)`. -/
theorem tel2F₂_dotProduct (q : Tel2Place → ℕ) :
    dotProduct tel2F₂ q = q .LA + q .PU + q .F + q .CA := by
  simp only [dotProduct, tel2Place_sum, tel2F₂, one_mul, zero_mul]; omega

/-- Evaluation of `f₃ᵀ q` on `TEL2(x,y)`. -/
theorem tel2F₃_dotProduct (q : Tel2Place → ℕ) :
    dotProduct tel2F₃ q = q .CLA + q .S + q .R + q .A := by
  simp only [dotProduct, tel2Place_sum, tel2F₃, one_mul, zero_mul]; omega

/-- Evaluation of `f₄ᵀ q` on `TEL2(x,y)`. -/
theorem tel2F₄_dotProduct (q : Tel2Place → ℕ) :
    dotProduct tel2F₄ q = q .A + q .CA + q .WA := by
  simp only [dotProduct, tel2Place_sum, tel2F₄, one_mul, zero_mul]; omega

/-- Exact characterization of `ℱ⁺(TEL2)`: every positive semiflow is uniquely an `ℕ`-linear
combination `f(WLA) • f₁ + f(F) • f₂ + f(R) • f₃ + f(WA) • f₄`. -/
theorem tel2Net_isPosSemiflow_iff (f : Tel2Place → ℕ) :
    tel2Net.IsPosSemiflow f ↔
      f = f .WLA • tel2F₁ + f .F • tel2F₂ + f .R • tel2F₃ + f .WA • tel2F₄ := by
  rw [tel2Net.isPosSemiflow_iff]
  constructor
  · intro hf
    have h1 := hf .t₁
    have h2 := hf .t₂
    have h4 := hf .t₄
    have h6 := hf .t₆
    have h8 := hf .t₈
    have h9 := hf .t₉
    simp only [dotProduct, tel2Place_sum, tel2Net, mul_zero, mul_one, add_zero, zero_add]
      at h1 h2 h4 h6 h8 h9
    funext p
    cases p <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tel2F₁, tel2F₂, tel2F₃, tel2F₄] <;>
      omega
  · intro heq t
    rw [heq]
    cases t <;>
      simp only [dotProduct, tel2Place_sum, tel2Net, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        tel2F₁, tel2F₂, tel2F₃, tel2F₄] <;> omega

/-- `f₁` is a positive semiflow of `TEL2(x,y)`. -/
theorem tel2F₁_isPosSemiflow : tel2Net.IsPosSemiflow tel2F₁ := by
  rw [tel2Net_isPosSemiflow_iff]; funext p; cases p <;> simp [tel2F₁]

/-- `f₂` is a positive semiflow of `TEL2(x,y)`. -/
theorem tel2F₂_isPosSemiflow : tel2Net.IsPosSemiflow tel2F₂ := by
  rw [tel2Net_isPosSemiflow_iff]; funext p; cases p <;> simp [tel2F₂]

/-- `f₃` is a positive semiflow of `TEL2(x,y)`. -/
theorem tel2F₃_isPosSemiflow : tel2Net.IsPosSemiflow tel2F₃ := by
  rw [tel2Net_isPosSemiflow_iff]; funext p; cases p <;> simp [tel2F₃]

/-- `f₄` is a positive semiflow of `TEL2(x,y)`. -/
theorem tel2F₄_isPosSemiflow : tel2Net.IsPosSemiflow tel2F₄ := by
  rw [tel2Net_isPosSemiflow_iff]; funext p; cases p <;> simp [tel2F₄]

/-- `𝒢ℬ₂ = {f₁, f₂, f₃, f₄}` is a generating set of `ℱ⁺(TEL2)` over `ℕ` (and hence over
`ℚ≥0` and `ℚ`, `main.tex:1018`). -/
theorem tel2GB₂_isGeneratingSet_nat :
    tel2Net.IsGeneratingSetOver ℕ (tel2GB₂ : Set (Tel2Place → ℕ)) := by
  rw [tel2Net.isGeneratingSetOver_iff]
  refine ⟨?_, fun f hf => ?_⟩
  · intro g hg
    simp only [tel2GB₂, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact tel2F₁_isPosSemiflow
    · exact tel2F₂_isPosSemiflow
    · exact tel2F₃_isPosSemiflow
    · exact tel2F₄_isPosSemiflow
  · have hdecomp := (tel2Net_isPosSemiflow_iff f).mp hf
    have h12 : tel2F₁ ≠ tel2F₂ := fun h => by simpa [tel2F₁, tel2F₂] using congrFun h .WLA
    have h13 : tel2F₁ ≠ tel2F₃ := fun h => by simpa [tel2F₁, tel2F₃] using congrFun h .WLA
    have h14 : tel2F₁ ≠ tel2F₄ := fun h => by simpa [tel2F₁, tel2F₄] using congrFun h .WLA
    have h23 : tel2F₂ ≠ tel2F₃ := fun h => by simpa [tel2F₂, tel2F₃] using congrFun h .F
    have h24 : tel2F₂ ≠ tel2F₄ := fun h => by simpa [tel2F₂, tel2F₄] using congrFun h .F
    have h34 : tel2F₃ ≠ tel2F₄ := fun h => by simpa [tel2F₃, tel2F₄] using congrFun h .R
    refine ⟨tel2GB₂, fun g =>
      if g = tel2F₁ then f .WLA else
        if g = tel2F₂ then f .F else
          if g = tel2F₃ then f .R else f .WA,
      Set.Subset.rfl, fun p => ?_⟩
    simp only [Nat.cast_id, tel2GB₂]
    rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]), Finset.sum_singleton]
    have hp := congrFun hdecomp p
    simp only [↓reduceIte, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
    omega

/-- `TEL2(x,y)` has exactly four minimal semiflows: `f₁`, `f₂`, `f₃`, `f₄` (`main.tex:996,1018`). -/
theorem tel2Net_isMinimalSemiflow_iff (f : Tel2Place → ℕ) :
    tel2Net.IsMinimalSemiflow f ↔ f ∈ tel2GB₂ := by
  constructor
  · intro hmin
    have hmem := (isMinimalSemiflow_iff_mem_every_nat_generatingSet tel2Net f).mp hmin
      (tel2GB₂ : Set (Tel2Place → ℕ)) tel2GB₂_isGeneratingSet_nat
    exact Finset.mem_coe.mp hmem
  · intro hmem
    simp only [tel2GB₂, Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [tel2Net.isMinimalSemiflow_iff]
    rcases hmem with rfl | rfl | rfl | rfl
    · refine ⟨tel2F₁_isPosSemiflow, fun h => by simpa [tel2F₁] using congrFun h .WLA,
        fun g hg hg0 hle => ?_⟩
      have hdecomp := (tel2Net_isPosSemiflow_iff g).mp hg
      have hF0 : g .F = 0 := Nat.eq_zero_of_le_zero (hle .F)
      have hR0 : g .R = 0 := Nat.eq_zero_of_le_zero (hle .R)
      have hWA0 : g .WA = 0 := Nat.eq_zero_of_le_zero (hle .WA)
      have hW_le : g .WLA ≤ 1 := hle .WLA
      have hW_ne0 : g .WLA ≠ 0 := by
        intro h0; apply hg0; rw [hdecomp, h0, hF0, hR0, hWA0]; simp
      have hW1 : g .WLA = 1 := by omega
      rw [hdecomp, hW1, hF0, hR0, hWA0]; simp
    · refine ⟨tel2F₂_isPosSemiflow, fun h => by simpa [tel2F₂] using congrFun h .F,
        fun g hg hg0 hle => ?_⟩
      have hdecomp := (tel2Net_isPosSemiflow_iff g).mp hg
      have hW0 : g .WLA = 0 := Nat.eq_zero_of_le_zero (hle .WLA)
      have hR0 : g .R = 0 := Nat.eq_zero_of_le_zero (hle .R)
      have hWA0 : g .WA = 0 := Nat.eq_zero_of_le_zero (hle .WA)
      have hF_le : g .F ≤ 1 := hle .F
      have hF_ne0 : g .F ≠ 0 := by
        intro h0; apply hg0; rw [hdecomp, hW0, h0, hR0, hWA0]; simp
      have hF1 : g .F = 1 := by omega
      rw [hdecomp, hW0, hF1, hR0, hWA0]; simp
    · refine ⟨tel2F₃_isPosSemiflow, fun h => by simpa [tel2F₃] using congrFun h .R,
        fun g hg hg0 hle => ?_⟩
      have hdecomp := (tel2Net_isPosSemiflow_iff g).mp hg
      have hW0 : g .WLA = 0 := Nat.eq_zero_of_le_zero (hle .WLA)
      have hF0 : g .F = 0 := Nat.eq_zero_of_le_zero (hle .F)
      have hWA0 : g .WA = 0 := Nat.eq_zero_of_le_zero (hle .WA)
      have hR_le : g .R ≤ 1 := hle .R
      have hR_ne0 : g .R ≠ 0 := by
        intro h0; apply hg0; rw [hdecomp, hW0, hF0, h0, hWA0]; simp
      have hR1 : g .R = 1 := by omega
      rw [hdecomp, hW0, hF0, hR1, hWA0]; simp
    · refine ⟨tel2F₄_isPosSemiflow, fun h => by simpa [tel2F₄] using congrFun h .WA,
        fun g hg hg0 hle => ?_⟩
      have hdecomp := (tel2Net_isPosSemiflow_iff g).mp hg
      have hW0 : g .WLA = 0 := Nat.eq_zero_of_le_zero (hle .WLA)
      have hF0 : g .F = 0 := Nat.eq_zero_of_le_zero (hle .F)
      have hR0 : g .R = 0 := Nat.eq_zero_of_le_zero (hle .R)
      have hWA_le : g .WA ≤ 1 := hle .WA
      have hWA_ne0 : g .WA ≠ 0 := by
        intro h0; apply hg0; rw [hdecomp, hW0, hF0, hR0, h0]; simp
      have hWA1 : g .WA = 1 := by omega
      rw [hdecomp, hW0, hF0, hR0, hWA1]; simp

/-- Each of `f₁`, `f₂`, `f₃`, `f₄` has minimal support in `TEL2(x,y)` (`main.tex:996,1018`). -/
theorem tel2GB₂_minimalSupports :
    tel2Net.IsMinimalSupport (Function.support tel2F₁) ∧
      tel2Net.IsMinimalSupport (Function.support tel2F₂) ∧
      tel2Net.IsMinimalSupport (Function.support tel2F₃) ∧
      tel2Net.IsMinimalSupport (Function.support tel2F₄) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tel2Net.isMinimalSupport_iff]
    refine ⟨⟨tel2F₁, tel2F₁_isPosSemiflow, rfl⟩, ⟨.WLA, by simp [tel2F₁]⟩, fun g hg hg0 hss => ?_⟩
    have hdecomp := (tel2Net_isPosSemiflow_iff g).mp hg
    have hF0 : g .F = 0 := by
      by_contra h
      have : Tel2Place.F ∈ Function.support tel2F₁ := hss.subset h
      simp [tel2F₁] at this
    have hR0 : g .R = 0 := by
      by_contra h
      have : Tel2Place.R ∈ Function.support tel2F₁ := hss.subset h
      simp [tel2F₁] at this
    have hWA0 : g .WA = 0 := by
      by_contra h
      have : Tel2Place.WA ∈ Function.support tel2F₁ := hss.subset h
      simp [tel2F₁] at this
    have hW_ne0 : g .WLA ≠ 0 := by
      intro h0; apply hg0; rw [hdecomp, h0, hF0, hR0, hWA0]; simp
    have hsupp : Function.support g = Function.support tel2F₁ := by
      rw [hdecomp, hF0, hR0, hWA0, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero,
        support_smul_nat_eq hW_ne0]
    exact hss.ne hsupp
  · rw [tel2Net.isMinimalSupport_iff]
    refine ⟨⟨tel2F₂, tel2F₂_isPosSemiflow, rfl⟩, ⟨.F, by simp [tel2F₂]⟩, fun g hg hg0 hss => ?_⟩
    have hdecomp := (tel2Net_isPosSemiflow_iff g).mp hg
    have hW0 : g .WLA = 0 := by
      by_contra h
      have : Tel2Place.WLA ∈ Function.support tel2F₂ := hss.subset h
      simp [tel2F₂] at this
    have hR0 : g .R = 0 := by
      by_contra h
      have : Tel2Place.R ∈ Function.support tel2F₂ := hss.subset h
      simp [tel2F₂] at this
    have hWA0 : g .WA = 0 := by
      by_contra h
      have : Tel2Place.WA ∈ Function.support tel2F₂ := hss.subset h
      simp [tel2F₂] at this
    have hF_ne0 : g .F ≠ 0 := by
      intro h0; apply hg0; rw [hdecomp, hW0, h0, hR0, hWA0]; simp
    have hsupp : Function.support g = Function.support tel2F₂ := by
      rw [hdecomp, hW0, hR0, hWA0, zero_smul, zero_smul, zero_smul, zero_add, add_zero, add_zero,
        support_smul_nat_eq hF_ne0]
    exact hss.ne hsupp
  · rw [tel2Net.isMinimalSupport_iff]
    refine ⟨⟨tel2F₃, tel2F₃_isPosSemiflow, rfl⟩, ⟨.R, by simp [tel2F₃]⟩, fun g hg hg0 hss => ?_⟩
    have hdecomp := (tel2Net_isPosSemiflow_iff g).mp hg
    have hW0 : g .WLA = 0 := by
      by_contra h
      have : Tel2Place.WLA ∈ Function.support tel2F₃ := hss.subset h
      simp [tel2F₃] at this
    have hF0 : g .F = 0 := by
      by_contra h
      have : Tel2Place.F ∈ Function.support tel2F₃ := hss.subset h
      simp [tel2F₃] at this
    have hWA0 : g .WA = 0 := by
      by_contra h
      have : Tel2Place.WA ∈ Function.support tel2F₃ := hss.subset h
      simp [tel2F₃] at this
    have hR_ne0 : g .R ≠ 0 := by
      intro h0; apply hg0; rw [hdecomp, hW0, hF0, h0, hWA0]; simp
    have hsupp : Function.support g = Function.support tel2F₃ := by
      rw [hdecomp, hW0, hF0, hWA0]
      simp only [zero_smul, zero_add, add_zero]
      exact support_smul_nat_eq hR_ne0 tel2F₃
    exact hss.ne hsupp
  · rw [tel2Net.isMinimalSupport_iff]
    refine ⟨⟨tel2F₄, tel2F₄_isPosSemiflow, rfl⟩, ⟨.WA, by simp [tel2F₄]⟩, fun g hg hg0 hss => ?_⟩
    have hdecomp := (tel2Net_isPosSemiflow_iff g).mp hg
    have hW0 : g .WLA = 0 := by
      by_contra h
      have : Tel2Place.WLA ∈ Function.support tel2F₄ := hss.subset h
      simp [tel2F₄] at this
    have hF0 : g .F = 0 := by
      by_contra h
      have : Tel2Place.F ∈ Function.support tel2F₄ := hss.subset h
      simp [tel2F₄] at this
    have hR0 : g .R = 0 := by
      by_contra h
      have : Tel2Place.R ∈ Function.support tel2F₄ := hss.subset h
      simp [tel2F₄] at this
    have hWA_ne0 : g .WA ≠ 0 := by
      intro h0; apply hg0; rw [hdecomp, hW0, hF0, hR0, h0]; simp
    have hsupp : Function.support g = Function.support tel2F₄ := by
      rw [hdecomp, hW0, hF0, hR0]
      simp only [zero_smul, zero_add, add_zero]
      exact support_smul_nat_eq hWA_ne0 tel2F₄
    exact hss.ne hsupp

/-- `CLA` belongs to the maximum semiflow support of `TEL2`. -/
theorem tel2Net_CLA_mem_maxSupport : Tel2Place.CLA ∈ tel2Net.maxSemiflowSupport :=
  tel2Net.mem_maxSemiflowSupport_iff.mpr ⟨tel2F₁, tel2F₁_isPosSemiflow, by simp [tel2F₁]⟩

/-- `CA` belongs to the maximum semiflow support of `TEL2`. -/
theorem tel2Net_CA_mem_maxSupport : Tel2Place.CA ∈ tel2Net.maxSemiflowSupport :=
  tel2Net.mem_maxSemiflowSupport_iff.mpr ⟨tel2F₂, tel2F₂_isPosSemiflow, by simp [tel2F₂]⟩

/-- Computing `μ(CLA, q₀) = min(x, y)` for `TEL2(x,y)` via Theorem 4
and `𝒢ℬ₂`. -/
theorem tel2Net_mu_CLA (x y : ℕ) :
    tel2Net.minSemiflowBound .CLA (tel2Init x y) tel2Net_CLA_mem_maxSupport =
      ((min x y : ℕ) : ℚ) := by
  have hleast := minSemiflowBound_isLeast_generatingSet
    (isGeneratingSetOver_nnrat_of_nat tel2GB₂_isGeneratingSet_nat)
    (tel2Init x y) tel2Net_CLA_mem_maxSupport
  have h1_ratio : semiflowRatio tel2F₁ (tel2Init x y) .CLA = (x : ℚ) := by
    rw [semiflowRatio_of_eq_one (by rfl)]; simp [tel2F₁_dotProduct, tel2Init]
  have h3_ratio : semiflowRatio tel2F₃ (tel2Init x y) .CLA = (y : ℚ) := by
    rw [semiflowRatio_of_eq_one (by rfl)]; simp [tel2F₃_dotProduct, tel2Init]
  have hmin_least :
      IsLeast { r : ℚ | ∃ e ∈ tel2GB₂, e .CLA ≠ 0 ∧ r = semiflowRatio e (tel2Init x y) .CLA }
        ((min x y : ℕ) : ℚ) := by
    refine ⟨?_, ?_⟩
    · rcases le_total x y with hxy | hyx
      · refine ⟨tel2F₁, by simp [tel2GB₂], by simp [tel2F₁], ?_⟩
        rw [h1_ratio, min_eq_left hxy]
      · refine ⟨tel2F₃, by simp [tel2GB₂], by simp [tel2F₃], ?_⟩
        rw [h3_ratio, min_eq_right hyx]
    · rintro r ⟨e, he, heCLA, rfl⟩
      simp only [tel2GB₂, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · rw [h1_ratio]; exact_mod_cast min_le_left x y
      · simp [tel2F₂] at heCLA
      · rw [h3_ratio]; exact_mod_cast min_le_right x y
      · simp [tel2F₄] at heCLA
  exact hleast.unique hmin_least

/-- Computing `μ(CA, q₀) = min(x, y)` for `TEL2(x,y)` via Theorem 4
and `𝒢ℬ₂` (`main.tex:1019-1020`). -/
theorem tel2Net_mu_CA (x y : ℕ) :
    tel2Net.minSemiflowBound .CA (tel2Init x y) tel2Net_CA_mem_maxSupport =
      ((min x y : ℕ) : ℚ) := by
  have hleast := minSemiflowBound_isLeast_generatingSet
    (isGeneratingSetOver_nnrat_of_nat tel2GB₂_isGeneratingSet_nat)
    (tel2Init x y) tel2Net_CA_mem_maxSupport
  have h2_ratio : semiflowRatio tel2F₂ (tel2Init x y) .CA = (x : ℚ) := by
    rw [semiflowRatio_of_eq_one (by rfl)]; simp [tel2F₂_dotProduct, tel2Init]
  have h4_ratio : semiflowRatio tel2F₄ (tel2Init x y) .CA = (y : ℚ) := by
    rw [semiflowRatio_of_eq_one (by rfl)]; simp [tel2F₄_dotProduct, tel2Init]
  have hmin_least :
      IsLeast { r : ℚ | ∃ e ∈ tel2GB₂, e .CA ≠ 0 ∧ r = semiflowRatio e (tel2Init x y) .CA }
        ((min x y : ℕ) : ℚ) := by
    refine ⟨?_, ?_⟩
    · rcases le_total x y with hxy | hyx
      · refine ⟨tel2F₂, by simp [tel2GB₂], by simp [tel2F₂], ?_⟩
        rw [h2_ratio, min_eq_left hxy]
      · refine ⟨tel2F₄, by simp [tel2GB₂], by simp [tel2F₄], ?_⟩
        rw [h4_ratio, min_eq_right hyx]
    · rintro r ⟨e, he, heCA, rfl⟩
      simp only [tel2GB₂, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · simp [tel2F₁] at heCA
      · rw [h2_ratio]; exact_mod_cast min_le_left x y
      · simp [tel2F₃] at heCA
      · rw [h4_ratio]; exact_mod_cast min_le_right x y
  exact hleast.unique hmin_least

/-- Property `𝒫₂(x,y)` holds for `TEL2(x,y)` (`main.tex:1020`):
`∀ q ∈ RS(TEL2(x,y), q₀), q(CLA) ≤ min(x, y) ∧ q(CA) ≤ min(x, y)`. -/
theorem tel2Net_propP2 (x y : ℕ) {q : Tel2Place → ℕ}
    (hq : q ∈ ReachabilitySet tel2Net.toLTS {tel2Init x y}) :
    q .CLA ≤ min x y ∧ q .CA ≤ min x y := by
  have hCLA := marking_le_minSemiflowBound tel2Net_CLA_mem_maxSupport hq
  have hCA := marking_le_minSemiflowBound tel2Net_CA_mem_maxSupport hq
  rw [tel2Net_mu_CLA] at hCLA
  rw [tel2Net_mu_CA] at hCA
  exact ⟨by exact_mod_cast hCLA, by exact_mod_cast hCA⟩

/-- The four semiflow invariants of `TEL2(x,y)`. -/
theorem tel2Net_invariants (x y : ℕ) {q : Tel2Place → ℕ}
    (hq : q ∈ ReachabilitySet tel2Net.toLTS {tel2Init x y}) :
    dotProduct tel2F₁ q = x ∧ dotProduct tel2F₂ q = x ∧
      dotProduct tel2F₃ q = y ∧ dotProduct tel2F₄ q = y := by
  have h1 := tel2F₁_isPosSemiflow.dotProduct_eq hq
  have h2 := tel2F₂_isPosSemiflow.dotProduct_eq hq
  have h3 := tel2F₃_isPosSemiflow.dotProduct_eq hq
  have h4 := tel2F₄_isPosSemiflow.dotProduct_eq hq
  simp only [tel2F₁_dotProduct, tel2F₂_dotProduct, tel2F₃_dotProduct, tel2F₄_dotProduct,
    tel2Init] at h1 h2 h3 h4
  exact ⟨by simpa [tel2F₁_dotProduct] using h1,
    by simpa [tel2F₂_dotProduct] using h2,
    by simpa [tel2F₃_dotProduct] using h3,
    by simpa [tel2F₄_dotProduct] using h4⟩

private theorem tel2_step_t5 :
    tel2Net.toLTS.CanReach (tel2Unit .S) (tel2Unit .WLA + tel2Unit .R) := by
  convert canReach_of_single_fire tel2Net .t₅ using 1 <;>
    · funext p; cases p <;> simp [tel2Net, tel2Unit]

private theorem tel2_step_t4 :
    tel2Net.toLTS.CanReach (tel2Unit .CLA) (tel2Unit .WLA + tel2Unit .R) := by
  convert canReach_of_single_fire tel2Net .t₄ using 1 <;>
    · funext p; cases p <;> simp [tel2Net, tel2Unit]

private theorem tel2_step_t8 :
    tel2Net.toLTS.CanReach (tel2Unit .CA) (tel2Unit .F + tel2Unit .WA) := by
  convert canReach_of_single_fire tel2Net .t₈ using 1 <;>
    · funext p; cases p <;> simp [tel2Net, tel2Unit]

private theorem tel2_step_t9 :
    tel2Net.toLTS.CanReach (tel2Unit .R + tel2Unit .WA) (tel2Unit .A) := by
  convert canReach_of_single_fire tel2Net .t₉ using 1 <;>
    · funext p; cases p <;> simp [tel2Net, tel2Unit]

private theorem tel2_step_t6 :
    tel2Net.toLTS.CanReach (tel2Unit .WLA + tel2Unit .F) (tel2Unit .LA) := by
  convert canReach_of_single_fire tel2Net .t₆ using 1 <;>
    · funext p; cases p <;> simp [tel2Net, tel2Unit]

private theorem tel2_step_t7_t5_t8_t9 :
    tel2Net.toLTS.CanReach (tel2Unit .A + tel2Unit .PU)
      (tel2Unit .A + (tel2Unit .WLA + tel2Unit .F)) := by
  have h7 : tel2Net.toLTS.CanReach (tel2Unit .A + tel2Unit .PU) (tel2Unit .S + tel2Unit .CA) := by
    convert canReach_of_single_fire tel2Net .t₇ using 1 <;>
      · funext p; cases p <;> simp [tel2Net, tel2Unit]
  have h5 := PetriNet.toLTS_canReach_add (r := tel2Unit .CA) tel2_step_t5
  have h8 := PetriNet.toLTS_canReach_add (r := tel2Unit .WLA + tel2Unit .R) tel2_step_t8
  have h9 := PetriNet.toLTS_canReach_add (r := tel2Unit .WLA + tel2Unit .F) tel2_step_t9
  have hc1 : (tel2Unit .WLA + tel2Unit .R) + tel2Unit .CA =
      tel2Unit .CA + (tel2Unit .WLA + tel2Unit .R) := add_comm _ _
  have hc2 : (tel2Unit .F + tel2Unit .WA) + (tel2Unit .WLA + tel2Unit .R) =
      (tel2Unit .R + tel2Unit .WA) + (tel2Unit .WLA + tel2Unit .F) := by
    funext p; simp only [Pi.add_apply]; omega
  exact canReach_trans h7 (canReach_trans h5 (canReach_trans (hc1 ▸ h8) (hc2 ▸ h9)))

private theorem tel2_step_t1_t7_t2 :
    tel2Net.toLTS.CanReach (tel2Unit .LA + tel2Unit .A) (tel2Unit .CLA + tel2Unit .CA) := by
  have h1 : tel2Net.toLTS.CanReach (tel2Unit .LA + tel2Unit .A) (tel2Unit .PU + tel2Unit .A) := by
    have h := PetriNet.toLTS_canReach_add (r := tel2Unit .A) (canReach_of_single_fire tel2Net .t₁)
    convert h using 1 <;>
      · funext p; cases p <;> simp [tel2Net, tel2Unit]
  have h7 : tel2Net.toLTS.CanReach (tel2Unit .PU + tel2Unit .A) (tel2Unit .S + tel2Unit .CA) := by
    convert canReach_of_single_fire tel2Net .t₇ using 1 <;>
      · funext p; cases p <;> simp [tel2Net, tel2Unit]
  have h2 : tel2Net.toLTS.CanReach (tel2Unit .S + tel2Unit .CA) (tel2Unit .CLA + tel2Unit .CA) := by
    have h := PetriNet.toLTS_canReach_add (r := tel2Unit .CA) (canReach_of_single_fire tel2Net .t₂)
    convert h using 1 <;>
      · funext p; cases p <;> simp [tel2Net, tel2Unit]
  exact canReach_trans h1 (canReach_trans h7 h2)

/-- `q₀ = tel2Init x y` is a home state of `TEL2(x,y)` whenever `y > 0` (`main.tex:1020`). -/
theorem tel2Net_init_isHomeState (x : ℕ) {y : ℕ} (hy : 0 < y) :
    IsHomeState tel2Net.toLTS (tel2Init x y) := by
  rw [isHomeState_iff]
  intro q hq_reach
  -- Step 1: drain S, CLA, CA via t₅^{q(S)} t₄^{q(CLA)} t₈^{q(CA)}
  let rem₁ : Tel2Place → ℕ := fun p =>
    match p with
    | .S | .CLA | .CA => 0
    | _ => q p
  have hq_split : q =
      q .S • tel2Unit .S + (q .CLA • tel2Unit .CLA + (q .CA • tel2Unit .CA + rem₁)) := by
    funext p; cases p <;> simp [tel2Unit, rem₁]
  have hs1 := PetriNet.toLTS_canReach_add
    (r := q .CLA • tel2Unit .CLA + (q .CA • tel2Unit .CA + rem₁))
    (canReach_iter_delta tel2Net _ _ tel2_step_t5 (q .S))
  let a₁ := q .S • (tel2Unit .WLA + tel2Unit .R)
  have hs2 := PetriNet.toLTS_canReach_add
    (r := a₁ + (q .CA • tel2Unit .CA + rem₁))
    (canReach_iter_delta tel2Net _ _ tel2_step_t4 (q .CLA))
  let a₂ := q .CLA • (tel2Unit .WLA + tel2Unit .R)
  have hs3 := PetriNet.toLTS_canReach_add
    (r := a₂ + a₁ + rem₁)
    (canReach_iter_delta tel2Net _ _ tel2_step_t8 (q .CA))
  have hc1 : a₁ + (q .CLA • tel2Unit .CLA + (q .CA • tel2Unit .CA + rem₁)) =
      q .CLA • tel2Unit .CLA + (a₁ + (q .CA • tel2Unit .CA + rem₁)) := by
    funext p; simp only [Pi.add_apply]; omega
  have hc2 : a₂ + (a₁ + (q .CA • tel2Unit .CA + rem₁)) =
      q .CA • tel2Unit .CA + (a₂ + a₁ + rem₁) := by
    funext p; simp only [Pi.add_apply]; omega
  let q₁ := q .CA • (tel2Unit .F + tel2Unit .WA) + (a₂ + a₁ + rem₁)
  have hr1 : tel2Net.toLTS.CanReach q q₁ := by
    rw [hq_split]
    exact canReach_trans hs1 (canReach_trans (hc1 ▸ hs2) (hc2 ▸ hs3))
  have hq₁_S : q₁ .S = 0 := by simp [q₁, a₁, a₂, tel2Unit, rem₁]
  have hq₁_CLA : q₁ .CLA = 0 := by simp [q₁, a₁, a₂, tel2Unit, rem₁]
  have hq₁_CA : q₁ .CA = 0 := by simp [q₁, a₁, a₂, tel2Unit, rem₁]
  have hinv1 := tel2Net_invariants x y
    (mem_reachabilitySet_singleton_iff.mpr (canReach_trans hq_reach hr1))
  have hR_eq_WA : q₁ .R = q₁ .WA := by
    have h3 := hinv1.2.2.1
    have h4 := hinv1.2.2.2
    rw [tel2F₃_dotProduct, hq₁_CLA, hq₁_S] at h3
    rw [tel2F₄_dotProduct, hq₁_CA] at h4
    omega
  -- Step 2: drain R and WA simultaneously via t₉^{q₁(R)}
  let rem₂ : Tel2Place → ℕ := fun p =>
    match p with
    | .R | .WA => 0
    | _ => q₁ p
  have hq₁_split : q₁ = q₁ .R • (tel2Unit .R + tel2Unit .WA) + rem₂ := by
    funext p; cases p <;> simp [tel2Unit, rem₂, hR_eq_WA]
  let q₂ := q₁ .R • tel2Unit .A + rem₂
  have hr2 : tel2Net.toLTS.CanReach q₁ q₂ := by
    rw [hq₁_split]
    exact PetriNet.toLTS_canReach_add (canReach_iter_delta tel2Net _ _ tel2_step_t9 (q₁ .R))
  have hq₂_S : q₂ .S = 0 := by simp [q₂, tel2Unit, rem₂, hq₁_S]
  have hq₂_CLA : q₂ .CLA = 0 := by simp [q₂, tel2Unit, rem₂, hq₁_CLA]
  have hq₂_CA : q₂ .CA = 0 := by simp [q₂, tel2Unit, rem₂, hq₁_CA]
  have hq₂_R : q₂ .R = 0 := by simp [q₂, tel2Unit, rem₂]
  have hq₂_WA : q₂ .WA = 0 := by simp [q₂, tel2Unit, rem₂]
  have hinv2 := tel2Net_invariants x y
    (mem_reachabilitySet_singleton_iff.mpr (canReach_trans hq_reach (canReach_trans hr1 hr2)))
  have hq₂_A : q₂ .A = y := by
    have h3 := hinv2.2.2.1
    rw [tel2F₃_dotProduct, hq₂_CLA, hq₂_S, hq₂_R] at h3
    omega
  -- Step 3: drain PU via (t₇ t₅ t₈ t₉)^{q₂(PU)}
  let rem₃ : Tel2Place → ℕ := fun p =>
    match p with
    | .A => y - 1
    | .PU => 0
    | _ => q₂ p
  have hq₂_split : q₂ = (tel2Unit .A + q₂ .PU • tel2Unit .PU) + rem₃ := by
    funext p; cases p <;> simp [tel2Unit, rem₃, hq₂_A]
    omega
  let q₃ := (tel2Unit .A + q₂ .PU • (tel2Unit .WLA + tel2Unit .F)) + rem₃
  have hr3 : tel2Net.toLTS.CanReach q₂ q₃ := by
    rw [hq₂_split]
    exact PetriNet.toLTS_canReach_add
      (canReach_iter_catalyst tel2Net _ _ _ tel2_step_t7_t5_t8_t9 (q₂ .PU))
  have hq₃_S : q₃ .S = 0 := by simp [q₃, tel2Unit, rem₃, hq₂_S]
  have hq₃_CLA : q₃ .CLA = 0 := by simp [q₃, tel2Unit, rem₃, hq₂_CLA]
  have hq₃_CA : q₃ .CA = 0 := by simp [q₃, tel2Unit, rem₃, hq₂_CA]
  have hq₃_R : q₃ .R = 0 := by simp [q₃, tel2Unit, rem₃, hq₂_R]
  have hq₃_WA : q₃ .WA = 0 := by simp [q₃, tel2Unit, rem₃, hq₂_WA]
  have hq₃_PU : q₃ .PU = 0 := by simp [q₃, tel2Unit, rem₃]
  have hq₃_A : q₃ .A = y := by simp [q₃, tel2Unit, rem₃]; omega
  have hinv3 := tel2Net_invariants x y
    (mem_reachabilitySet_singleton_iff.mpr
      (canReach_trans hq_reach (canReach_trans hr1 (canReach_trans hr2 hr3))))
  have hWLA_eq_F : q₃ .WLA = q₃ .F := by
    have h1 := hinv3.1
    have h2 := hinv3.2.1
    rw [tel2F₁_dotProduct, hq₃_CLA, hq₃_PU, hq₃_S] at h1
    rw [tel2F₂_dotProduct, hq₃_PU, hq₃_CA] at h2
    omega
  have hLA_add_F : q₃ .LA + q₃ .F = x := by
    have h2 := hinv3.2.1
    rw [tel2F₂_dotProduct, hq₃_PU, hq₃_CA] at h2
    omega
  -- Step 4: drain WLA and F via t₆^{q₃(F)} to reach tel2Init x y
  let rem₄ : Tel2Place → ℕ := fun p =>
    match p with
    | .LA => q₃ .LA
    | .A => y
    | _ => 0
  have hq₃_split : q₃ = q₃ .F • (tel2Unit .WLA + tel2Unit .F) + rem₄ := by
    funext p; cases p <;>
      simp [tel2Unit, rem₄, hq₃_S, hq₃_CLA, hq₃_CA, hq₃_R, hq₃_WA, hq₃_PU, hq₃_A, hWLA_eq_F]
  have htarget : q₃ .F • tel2Unit .LA + rem₄ = tel2Init x y := by
    funext p; cases p <;> simp [tel2Unit, rem₄, tel2Init]
    omega
  have hr4 : tel2Net.toLTS.CanReach q₃ (tel2Init x y) := by
    rw [hq₃_split, ← htarget]
    exact PetriNet.toLTS_canReach_add (canReach_iter_delta tel2Net _ _ tel2_step_t6 (q₃ .F))
  exact canReach_trans hr1 (canReach_trans hr2 (canReach_trans hr3 hr4))

/-- `TEL2(x,y)` is live for all `x > 0` and `y > 0` (`main.tex:1020`). -/
theorem tel2Net_isLive {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    tel2Net.IsLiveNet (tel2Init x y) := by
  have hhome := tel2Net_init_isHomeState x hy
  rw [tel2Net.isLiveNet_iff]
  intro t
  rw [isLiveTransition_iff_appearsInLRG_of_isHomeState hhome, appearsInLRG_iff]
  let q₀ := tel2Init x y
  have hen1 : tel2Net.IsEnabled q₀ .t₁ := by
    rw [tel2Net.isEnabled_iff]; intro p; cases p <;> simp [tel2Net, q₀, tel2Init]; omega
  let q₁ := tel2Net.fire q₀ .t₁
  have h01 : tel2Net.toLTS.CanReach q₀ q₁ := canReach_of_tr (tel2Net.toLTS_tr_fire hen1)
  have hen7 : tel2Net.IsEnabled q₁ .t₇ := by
    rw [tel2Net.isEnabled_iff]
    intro p; cases p <;> simp [tel2Net, q₁, q₀, tel2Init, PetriNet.fire_apply]; omega
  let q₂ := tel2Net.fire q₁ .t₇
  have h02 : tel2Net.toLTS.CanReach q₀ q₂ := canReach_stepR h01 (tel2Net.toLTS_tr_fire hen7)
  have hen2 : tel2Net.IsEnabled q₂ .t₂ := by
    rw [tel2Net.isEnabled_iff]
    intro p; cases p <;> simp [tel2Net, q₂, q₁, q₀, tel2Init, PetriNet.fire_apply]
  have hen5 : tel2Net.IsEnabled q₂ .t₅ := by
    rw [tel2Net.isEnabled_iff]
    intro p; cases p <;> simp [tel2Net, q₂, q₁, q₀, tel2Init, PetriNet.fire_apply]
  have hen8 : tel2Net.IsEnabled q₂ .t₈ := by
    rw [tel2Net.isEnabled_iff]
    intro p; cases p <;> simp [tel2Net, q₂, q₁, q₀, tel2Init, PetriNet.fire_apply]
  let q₃ := tel2Net.fire q₂ .t₂
  have h03 : tel2Net.toLTS.CanReach q₀ q₃ := canReach_stepR h02 (tel2Net.toLTS_tr_fire hen2)
  have hen4 : tel2Net.IsEnabled q₃ .t₄ := by
    rw [tel2Net.isEnabled_iff]
    intro p; cases p <;> simp [tel2Net, q₃, q₂, q₁, q₀, tel2Init, PetriNet.fire_apply]
  have hen8_3 : tel2Net.IsEnabled q₃ .t₈ := by
    rw [tel2Net.isEnabled_iff]
    intro p; cases p <;> simp [tel2Net, q₃, q₂, q₁, q₀, tel2Init, PetriNet.fire_apply]
  let q₄ := tel2Net.fire q₃ .t₈
  have h04 : tel2Net.toLTS.CanReach q₀ q₄ := canReach_stepR h03 (tel2Net.toLTS_tr_fire hen8_3)
  have hen3 : tel2Net.IsEnabled q₄ .t₃ := by
    rw [tel2Net.isEnabled_iff]
    intro p; cases p <;> simp [tel2Net, q₄, q₃, q₂, q₁, q₀, tel2Init, PetriNet.fire_apply]
  have hen4_4 : tel2Net.IsEnabled q₄ .t₄ := by
    rw [tel2Net.isEnabled_iff]
    intro p; cases p <;> simp [tel2Net, q₄, q₃, q₂, q₁, q₀, tel2Init, PetriNet.fire_apply]
  let q₅ := tel2Net.fire q₄ .t₄
  have h05 : tel2Net.toLTS.CanReach q₀ q₅ := canReach_stepR h04 (tel2Net.toLTS_tr_fire hen4_4)
  have hen6 : tel2Net.IsEnabled q₅ .t₆ := by
    rw [tel2Net.isEnabled_iff]
    intro p; cases p <;> simp [tel2Net, q₅, q₄, q₃, q₂, q₁, q₀, tel2Init, PetriNet.fire_apply]
  have hen9 : tel2Net.IsEnabled q₅ .t₉ := by
    rw [tel2Net.isEnabled_iff]
    intro p; cases p <;> simp [tel2Net, q₅, q₄, q₃, q₂, q₁, q₀, tel2Init, PetriNet.fire_apply]
  cases t
  · exact ⟨q₀, subset_reachabilitySet _ _ rfl, _, tel2Net.toLTS_tr_fire hen1⟩
  · exact ⟨q₂, mem_reachabilitySet_singleton_iff.mpr h02, _, tel2Net.toLTS_tr_fire hen2⟩
  · exact ⟨q₄, mem_reachabilitySet_singleton_iff.mpr h04, _, tel2Net.toLTS_tr_fire hen3⟩
  · exact ⟨q₃, mem_reachabilitySet_singleton_iff.mpr h03, _, tel2Net.toLTS_tr_fire hen4⟩
  · exact ⟨q₂, mem_reachabilitySet_singleton_iff.mpr h02, _, tel2Net.toLTS_tr_fire hen5⟩
  · exact ⟨q₅, mem_reachabilitySet_singleton_iff.mpr h05, _, tel2Net.toLTS_tr_fire hen6⟩
  · exact ⟨q₁, mem_reachabilitySet_singleton_iff.mpr h01, _, tel2Net.toLTS_tr_fire hen7⟩
  · exact ⟨q₂, mem_reachabilitySet_singleton_iff.mpr h02, _, tel2Net.toLTS_tr_fire hen8⟩
  · exact ⟨q₅, mem_reachabilitySet_singleton_iff.mpr h05, _, tel2Net.toLTS_tr_fire hen9⟩

/-- Property `𝒫₁(x,y)` holds for `TEL2(x,y)` (`main.tex:1020`):
whenever `y > 0` and `z ≤ min(x, y)`, `{q | q(CLA) = z ∧ q(CA) = z}` is a `{q₀}`-home space. -/
theorem tel2Net_propP1 (x : ℕ) {y : ℕ} (hy : 0 < y) {z : ℕ} (hz : z ≤ min x y) :
    IsHomeSpace tel2Net.toLTS {tel2Init x y} { q | q .CLA = z ∧ q .CA = z } := by
  have hhome := isHomeState_iff.mp (tel2Net_init_isHomeState x hy)
  rw [isHomeSpace_singleton_iff]
  intro q hq
  let rem : Tel2Place → ℕ := fun p =>
    match p with
    | .LA => x - z
    | .A => y - z
    | _ => 0
  have hzx : z ≤ x := le_trans hz (min_le_left x y)
  have hzy : z ≤ y := le_trans hz (min_le_right x y)
  have hsplit : tel2Init x y = z • (tel2Unit .LA + tel2Unit .A) + rem := by
    funext p; cases p <;> simp [tel2Init, tel2Unit, rem] <;> omega
  let qz := z • (tel2Unit .CLA + tel2Unit .CA) + rem
  have hreach : tel2Net.toLTS.CanReach (tel2Init x y) qz := by
    rw [hsplit]
    exact PetriNet.toLTS_canReach_add (canReach_iter_delta tel2Net _ _ tel2_step_t1_t7_t2 z)
  exact ⟨qz, ⟨by simp [qz, tel2Unit, rem], by simp [qz, tel2Unit, rem]⟩,
    canReach_trans (hhome q hq) hreach⟩

end TEL2

end Papers.arxiv_2403_11779
