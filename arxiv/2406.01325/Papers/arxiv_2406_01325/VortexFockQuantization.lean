module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei V. Talalov, "The system of the
   vortex-like structures: the viewpoint on a turbulence modelling", arXiv:2406.01325 (v1),
   https://arxiv.org/abs/2406.01325, DOI: https://doi.org/10.1016/j.chaos.2024.115097. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Vortex Fock Quantization, Energy Spectrum, and Partition Function

This module formalizes the quantum-mechanical sector and statistical-mechanics partition
function of Sergei V. Talalov's vortex-filament turbulence model (`arXiv:2406.01325v1`,
Sections 3 and 4):

1. Single-vortex Hilbert spaces `H_pq = L²(ℝ³; ℂ)` and `H_j = ℓ²(ℕ^K; ℂ)` with orthonormal
   occupation basis states `|n⟩`.
2. Multi-vortex internal oscillator creation and annihilation operators `â^+_k(ℓ)` and `â_k(ℓ)`
   acting on `ℓ²((ℕ^K)^M; ℂ)`, their canonical commutation relations, and the symmetrized
   occupation number operator `â^+_k(ℓ) â_k(ℓ) + â_k(ℓ) â^+_k(ℓ)`.
3. The `M`-vortex Bose-symmetric Fock sector, Bose-symmetrized product eigenstates, Fock ladder
   operators `â(p, n)` and number/kinetic operators, the free Hamiltonian eigenvalue theorem,
   and an explicit counterexample for the kinetic prefactor `(2 m₀ M)⁻¹` vs. `ħ² / (2 m₀)`.
4. Additive single-filament decomposition of the energy spectrum, multiplicative factorization
   of the canonical partition function `Z` across `M` vortex filaments, and the closed-form
   geometric product formula for the infinite oscillator partition sum.

All results are proven using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_01325

open scoped BigOperators

/-! ## 1. Single-Vortex Hilbert Spaces -/

/-- External spatial Hilbert space `H_pq = L²(ℝ³; ℂ)` of a single vortex filament. -/
abbrev ExternalHilbert : Type :=
  MeasureTheory.Lp ℂ 2
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))

/-- `K`-mode internal oscillator occupation multi-index `[n₁, ..., n_K]`. -/
abbrev ModeOccupations (K : ℕ) : Type := Fin K → ℕ

/-- Internal harmonic-oscillator Hilbert space `H_j = ℓ²(ℕ^K; ℂ)` for `K` excited modes. -/
abbrev OscillatorHilbert (K : ℕ) : Type :=
  lp (fun _ : ModeOccupations K ↦ ℂ) 2

/-- Orthonormal occupation basis vector `|n⟩` in `OscillatorHilbert K`. -/
noncomputable def oscillatorBasis (K : ℕ) (n : ModeOccupations K) : OscillatorHilbert K :=
  lp.single 2 n 1

@[simp]
theorem oscillatorBasis_apply (K : ℕ) (n m : ModeOccupations K) :
    oscillatorBasis K n m = if m = n then 1 else 0 := by
  simp [oscillatorBasis, lp.single_apply, Pi.single_apply]

theorem oscillatorBasis_apply_self (K : ℕ) (n : ModeOccupations K) :
    oscillatorBasis K n n = 1 := by
  simp

theorem oscillatorBasis_apply_ne (K : ℕ) {n m : ModeOccupations K} (h : m ≠ n) :
    oscillatorBasis K n m = 0 := by
  simp [h]

theorem oscillatorBasis_injective (K : ℕ) : Function.Injective (oscillatorBasis K) := by
  intro n m h
  have h1 : oscillatorBasis K n n = oscillatorBasis K m n :=
    congrFun (congrArg (fun f : OscillatorHilbert K ↦ (f : ModeOccupations K → ℂ)) h) n
  simp only [oscillatorBasis_apply, ↓reduceIte] at h1
  split_ifs at h1 with hnm
  · exact hnm
  · exact absurd h1 one_ne_zero

/-! ## 2. Multi-Vortex Oscillator Space and Ladder Operators -/

/-- Occupation multi-index configuration `(s₁, ..., s_M)` for `M` vortex filaments. -/
abbrev MultiModeOccupations (M K : ℕ) : Type := Fin M → ModeOccupations K

/-- `M`-vortex internal oscillator Hilbert space `H_j^M = ℓ²((ℕ^K)^M; ℂ)`. -/
abbrev MultiOscillatorHilbert (M K : ℕ) : Type :=
  lp (fun _ : MultiModeOccupations M K ↦ ℂ) 2

/-- Orthonormal basis state `|s⟩ = |s₁⟩ ⋯ |s_M⟩` in `MultiOscillatorHilbert M K`. -/
noncomputable def multiOscBasis (M K : ℕ) (s : MultiModeOccupations M K) :
    MultiOscillatorHilbert M K :=
  lp.single 2 s 1

@[simp]
theorem multiOscBasis_apply (M K : ℕ) (s t : MultiModeOccupations M K) :
    multiOscBasis M K s t = if t = s then 1 else 0 := by
  simp [multiOscBasis, lp.single_apply, Pi.single_apply]

theorem multiOscBasis_apply_self (M K : ℕ) (s : MultiModeOccupations M K) :
    multiOscBasis M K s s = 1 := by
  simp

theorem multiOscBasis_apply_ne (M K : ℕ) {s t : MultiModeOccupations M K} (h : t ≠ s) :
    multiOscBasis M K s t = 0 := by
  simp [h]

/-- Increment the `k`-th oscillator occupation number of the `ℓ`-th filament by `1`. -/
def incOcc {M K : ℕ} (ℓ : Fin M) (k : Fin K) (s : MultiModeOccupations M K) :
    MultiModeOccupations M K :=
  Function.update s ℓ (Function.update (s ℓ) k (s ℓ k + 1))

/-- Decrement the `k`-th oscillator occupation number of the `ℓ`-th filament by `1`. -/
def decOcc {M K : ℕ} (ℓ : Fin M) (k : Fin K) (s : MultiModeOccupations M K) :
    MultiModeOccupations M K :=
  Function.update s ℓ (Function.update (s ℓ) k (s ℓ k - 1))

private theorem incOcc_apply_self {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (s : MultiModeOccupations M K) :
    incOcc ℓ k s ℓ k = s ℓ k + 1 := by
  simp [incOcc]

private theorem incOcc_apply_of_ne {M K : ℕ} {ℓ ℓ' : Fin M} {k k' : Fin K}
    (hne : ¬(ℓ = ℓ' ∧ k = k')) (s : MultiModeOccupations M K) :
    incOcc ℓ k s ℓ' k' = s ℓ' k' := by
  by_cases hℓ : ℓ' = ℓ
  · subst hℓ
    have hk : k' ≠ k := fun h ↦ hne ⟨rfl, h.symm⟩
    simp [incOcc, hk]
  · simp [incOcc, hℓ]

private theorem decOcc_apply_self {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (s : MultiModeOccupations M K) :
    decOcc ℓ k s ℓ k = s ℓ k - 1 := by
  simp [decOcc]

private theorem decOcc_apply_of_ne {M K : ℕ} {ℓ ℓ' : Fin M} {k k' : Fin K}
    (hne : ¬(ℓ = ℓ' ∧ k = k')) (s : MultiModeOccupations M K) :
    decOcc ℓ k s ℓ' k' = s ℓ' k' := by
  by_cases hℓ : ℓ' = ℓ
  · subst hℓ
    have hk : k' ≠ k := fun h ↦ hne ⟨rfl, h.symm⟩
    simp [decOcc, hk]
  · simp [decOcc, hℓ]

private theorem decOcc_incOcc {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (s : MultiModeOccupations M K) :
    decOcc ℓ k (incOcc ℓ k s) = s := by
  ext j m
  by_cases hj : j = ℓ
  · subst hj
    by_cases hm : m = k
    · subst hm
      simp [decOcc, incOcc]
    · simp [decOcc, incOcc]
  · simp [decOcc, incOcc, hj]

private theorem incOcc_decOcc {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    {s : MultiModeOccupations M K} (hs : s ℓ k ≠ 0) :
    incOcc ℓ k (decOcc ℓ k s) = s := by
  ext j m
  by_cases hj : j = ℓ
  · subst hj
    by_cases hm : m = k
    · subst hm
      have hsub : s j m - 1 + 1 = s j m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hs)
      simp [decOcc, incOcc, hsub]
    · simp [decOcc, incOcc, hm]
  · simp [decOcc, incOcc, hj]

private theorem incOcc_eq_iff {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (s t : MultiModeOccupations M K) :
    incOcc ℓ k s = t ↔ t ℓ k ≠ 0 ∧ s = decOcc ℓ k t := by
  constructor
  · rintro rfl
    refine ⟨?_, (decOcc_incOcc ℓ k s).symm⟩
    simp [incOcc]
  · rintro ⟨ht, rfl⟩
    exact incOcc_decOcc ℓ k ht

private theorem decOcc_eq_iff_of_ne {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    {s t : MultiModeOccupations M K} (hs : s ℓ k ≠ 0) :
    decOcc ℓ k s = t ↔ s = incOcc ℓ k t := by
  constructor
  · rintro rfl
    exact (incOcc_decOcc ℓ k hs).symm
  · rintro rfl
    exact decOcc_incOcc ℓ k t

private theorem incOcc_decOcc_comm {M K : ℕ} {ℓ ℓ' : Fin M} {k k' : Fin K}
    (hne : ¬(ℓ = ℓ' ∧ k = k')) (s : MultiModeOccupations M K) :
    incOcc ℓ' k' (decOcc ℓ k s) = decOcc ℓ k (incOcc ℓ' k' s) := by
  ext j m
  by_cases hj1 : j = ℓ'
  · subst hj1
    by_cases hm1 : m = k'
    · subst hm1
      have hne' : ¬(ℓ = j ∧ k = m) := fun h ↦ hne ⟨h.1, h.2⟩
      simp [incOcc, decOcc_apply_of_ne hne']
    · by_cases hj2 : j = ℓ
      · subst hj2
        by_cases hm2 : m = k
        · subst hm2
          simp [incOcc, decOcc, hm1]
        · simp [incOcc, decOcc, hm1, hm2]
      · simp [incOcc, decOcc, hm1, hj2]
  · by_cases hj2 : j = ℓ
    · subst hj2
      by_cases hm2 : m = k
      · subst hm2
        simp [incOcc, decOcc, hj1]
      · simp [incOcc, decOcc, hj1, hm2]
    · simp [incOcc, decOcc, hj1, hj2]

private noncomputable def annihilateCoeff {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (ψ : MultiOscillatorHilbert M K) (s : MultiModeOccupations M K) : ℂ :=
  (Real.sqrt (s ℓ k + 1) : ℂ) * ψ (incOcc ℓ k s)

private noncomputable def createCoeff {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (ψ : MultiOscillatorHilbert M K) (s : MultiModeOccupations M K) : ℂ :=
  if s ℓ k = 0 then 0 else (Real.sqrt (s ℓ k) : ℂ) * ψ (decOcc ℓ k s)

/-- Internal oscillator annihilation operator `â_k(ℓ)` on `MultiOscillatorHilbert M K`. -/
noncomputable def oscAnnihilate {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (ψ : MultiOscillatorHilbert M K) : MultiOscillatorHilbert M K := by
  classical
  exact if h : Memℓp (annihilateCoeff ℓ k ψ) 2 then ⟨annihilateCoeff ℓ k ψ, h⟩ else 0

/-- Internal oscillator creation operator `â^+_k(ℓ)` on `MultiOscillatorHilbert M K`. -/
noncomputable def oscCreate {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (ψ : MultiOscillatorHilbert M K) : MultiOscillatorHilbert M K := by
  classical
  exact if h : Memℓp (createCoeff ℓ k ψ) 2 then ⟨createCoeff ℓ k ψ, h⟩ else 0

@[simp]
theorem oscAnnihilate_zero {M K : ℕ} (ℓ : Fin M) (k : Fin K) :
    oscAnnihilate ℓ k (0 : MultiOscillatorHilbert M K) = 0 := by
  have h0 : annihilateCoeff ℓ k (0 : MultiOscillatorHilbert M K) =
      ⇑(0 : MultiOscillatorHilbert M K) := by
    ext s
    simp [annihilateCoeff]
  have hmem : Memℓp (annihilateCoeff ℓ k (0 : MultiOscillatorHilbert M K)) 2 :=
    h0 ▸ (0 : MultiOscillatorHilbert M K).2
  unfold oscAnnihilate
  split_ifs with h
  · ext s
    simp [h0]
  · exact absurd hmem h

@[simp]
theorem oscCreate_zero {M K : ℕ} (ℓ : Fin M) (k : Fin K) :
    oscCreate ℓ k (0 : MultiOscillatorHilbert M K) = 0 := by
  have h0 : createCoeff ℓ k (0 : MultiOscillatorHilbert M K) =
      ⇑(0 : MultiOscillatorHilbert M K) := by
    ext s
    simp [createCoeff]
  have hmem : Memℓp (createCoeff ℓ k (0 : MultiOscillatorHilbert M K)) 2 :=
    h0 ▸ (0 : MultiOscillatorHilbert M K).2
  unfold oscCreate
  split_ifs with h
  · ext s
    simp [h0]
  · exact absurd hmem h

theorem oscAnnihilate_smul {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (c : ℂ) (ψ : MultiOscillatorHilbert M K) :
    oscAnnihilate ℓ k (c • ψ) = c • oscAnnihilate ℓ k ψ := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hψ : Memℓp (annihilateCoeff ℓ k ψ) 2
    · set φ : MultiOscillatorHilbert M K := ⟨annihilateCoeff ℓ k ψ, hψ⟩
      have hfn : annihilateCoeff ℓ k (c • ψ) = ⇑(c • φ) := by
        ext s
        simp [annihilateCoeff, φ, mul_left_comm]
      have hmem : Memℓp (annihilateCoeff ℓ k (c • ψ)) 2 := hfn ▸ (c • φ).2
      simp only [oscAnnihilate, hmem, hψ, ↓reduceDIte]
      ext s
      simp [hfn, φ]
    · have hnot : ¬Memℓp (annihilateCoeff ℓ k (c • ψ)) 2 := by
        intro hcψ
        set φ' : MultiOscillatorHilbert M K := ⟨annihilateCoeff ℓ k (c • ψ), hcψ⟩
        have hfn' : annihilateCoeff ℓ k ψ = ⇑(c⁻¹ • φ') := by
          ext s
          simp [annihilateCoeff, φ', hc, mul_left_comm]
        exact hψ (hfn' ▸ (c⁻¹ • φ').2)
      simp only [oscAnnihilate, hnot, hψ, ↓reduceDIte, smul_zero]

theorem oscCreate_smul {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (c : ℂ) (ψ : MultiOscillatorHilbert M K) :
    oscCreate ℓ k (c • ψ) = c • oscCreate ℓ k ψ := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hψ : Memℓp (createCoeff ℓ k ψ) 2
    · set φ : MultiOscillatorHilbert M K := ⟨createCoeff ℓ k ψ, hψ⟩
      have hfn : createCoeff ℓ k (c • ψ) = ⇑(c • φ) := by
        ext s
        by_cases hs : s ℓ k = 0 <;> simp [createCoeff, φ, hs, mul_left_comm]
      have hmem : Memℓp (createCoeff ℓ k (c • ψ)) 2 := hfn ▸ (c • φ).2
      simp only [oscCreate, hmem, hψ, ↓reduceDIte]
      ext s
      simp [hfn, φ]
    · have hnot : ¬Memℓp (createCoeff ℓ k (c • ψ)) 2 := by
        intro hcψ
        set φ' : MultiOscillatorHilbert M K := ⟨createCoeff ℓ k (c • ψ), hcψ⟩
        have hfn' : createCoeff ℓ k ψ = ⇑(c⁻¹ • φ') := by
          ext s
          by_cases hs : s ℓ k = 0 <;> simp [createCoeff, φ', hs, hc, mul_left_comm]
        exact hψ (hfn' ▸ (c⁻¹ • φ').2)
      simp only [oscCreate, hnot, hψ, ↓reduceDIte, smul_zero]

/-- Action of the oscillator annihilation operator `â_k(ℓ)` on a basis state `|s⟩`. -/
theorem oscAnnihilate_basis {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (s : MultiModeOccupations M K) :
    oscAnnihilate ℓ k (multiOscBasis M K s) =
      if s ℓ k = 0 then 0
      else (Real.sqrt (s ℓ k) : ℂ) • multiOscBasis M K (decOcc ℓ k s) := by
  by_cases hs : s ℓ k = 0
  · simp only [hs, ↓reduceIte]
    have hfn : annihilateCoeff ℓ k (multiOscBasis M K s) =
        ⇑(0 : MultiOscillatorHilbert M K) := by
      ext t
      have hne : incOcc ℓ k t ≠ s := by
        intro heq
        have := congrFun (congrFun heq ℓ) k
        simp [incOcc, hs] at this
      simp [annihilateCoeff, hne]
    have hmem : Memℓp (annihilateCoeff ℓ k (multiOscBasis M K s)) 2 :=
      hfn ▸ (0 : MultiOscillatorHilbert M K).2
    unfold oscAnnihilate
    split_ifs with h
    · ext t
      simp [hfn]
    · exact absurd hmem h
  · simp only [hs, ↓reduceIte]
    set res : MultiOscillatorHilbert M K :=
      (Real.sqrt (s ℓ k) : ℂ) • multiOscBasis M K (decOcc ℓ k s)
    have hfn : annihilateCoeff ℓ k (multiOscBasis M K s) = ⇑res := by
      ext t
      simp only [annihilateCoeff, multiOscBasis_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, res]
      by_cases ht : t = decOcc ℓ k s
      · subst ht
        have hinc : incOcc ℓ k (decOcc ℓ k s) = s := incOcc_decOcc ℓ k hs
        have hval : (decOcc ℓ k s ℓ k : ℝ) + 1 = (s ℓ k : ℝ) := by
          have hsub : decOcc ℓ k s ℓ k + 1 = s ℓ k := by
            simp [decOcc, Nat.sub_add_cancel (Nat.pos_of_ne_zero hs)]
          exact_mod_cast hsub
        simp [hinc, hval]
      · have hinc : incOcc ℓ k t ≠ s := by
          rw [ne_eq, incOcc_eq_iff]
          exact fun h ↦ ht h.2
        simp [ht, hinc]
    have hmem : Memℓp (annihilateCoeff ℓ k (multiOscBasis M K s)) 2 := hfn ▸ res.2
    unfold oscAnnihilate
    split_ifs with h
    · ext t
      simp [hfn]
    · exact absurd hmem h

/-- Action of the oscillator creation operator `â^+_k(ℓ)` on a basis state `|s⟩`. -/
theorem oscCreate_basis {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (s : MultiModeOccupations M K) :
    oscCreate ℓ k (multiOscBasis M K s) =
      (Real.sqrt (s ℓ k + 1) : ℂ) • multiOscBasis M K (incOcc ℓ k s) := by
  set res : MultiOscillatorHilbert M K :=
    (Real.sqrt (s ℓ k + 1) : ℂ) • multiOscBasis M K (incOcc ℓ k s)
  have hfn : createCoeff ℓ k (multiOscBasis M K s) = ⇑res := by
    ext t
    simp only [createCoeff, multiOscBasis_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, res]
    by_cases ht0 : t ℓ k = 0
    · have hne : t ≠ incOcc ℓ k s := by
        intro heq
        have := congrFun (congrFun heq ℓ) k
        simp [incOcc, ht0] at this
      simp [ht0, hne]
    · simp only [ht0, ↓reduceIte]
      by_cases ht : t = incOcc ℓ k s
      · subst ht
        have hdec : decOcc ℓ k (incOcc ℓ k s) = s := decOcc_incOcc ℓ k s
        have hval : (incOcc ℓ k s ℓ k : ℝ) = (s ℓ k : ℝ) + 1 := by
          have hadd : incOcc ℓ k s ℓ k = s ℓ k + 1 := incOcc_apply_self ℓ k s
          exact_mod_cast hadd
        simp [hdec, hval]
      · have hdec : decOcc ℓ k t ≠ s := by
          rw [ne_eq, decOcc_eq_iff_of_ne ℓ k ht0]
          exact ht
        simp [ht, hdec]
  have hmem : Memℓp (createCoeff ℓ k (multiOscBasis M K s)) 2 := hfn ▸ res.2
  unfold oscCreate
  split_ifs with h
  · ext t
    simp [hfn]
  · exact absurd hmem h

private theorem complex_sqrt_nat_mul_self (n : ℕ) :
    (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)

private theorem complex_sqrt_nat_add_one_mul_self (n : ℕ) :
    (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) = (n : ℂ) + 1 := by
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  exact_mod_cast Real.mul_self_sqrt hnonneg

/-- Canonical commutation relation `[â_k(ℓ), â^+_{k'}(ℓ')] |s⟩ = δ_{ℓ,ℓ'} δ_{k,k'} |s⟩`. -/
theorem oscAnnihilate_oscCreate_sub_oscCreate_oscAnnihilate {M K : ℕ}
    (ℓ ℓ' : Fin M) (k k' : Fin K) (s : MultiModeOccupations M K) :
    oscAnnihilate ℓ k (oscCreate ℓ' k' (multiOscBasis M K s)) -
      oscCreate ℓ' k' (oscAnnihilate ℓ k (multiOscBasis M K s)) =
      (if ℓ = ℓ' ∧ k = k' then (1 : ℂ) else 0) • multiOscBasis M K s := by
  by_cases hsame : ℓ = ℓ' ∧ k = k'
  · rcases hsame with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, one_smul]
    have h1 : oscAnnihilate ℓ k (oscCreate ℓ k (multiOscBasis M K s)) =
        ((s ℓ k : ℂ) + 1) • multiOscBasis M K s := by
      rw [oscCreate_basis, oscAnnihilate_smul, oscAnnihilate_basis, incOcc_apply_self,
        decOcc_incOcc]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
        Nat.cast_one, smul_smul, complex_sqrt_nat_add_one_mul_self]
    have h2 : oscCreate ℓ k (oscAnnihilate ℓ k (multiOscBasis M K s)) =
        (s ℓ k : ℂ) • multiOscBasis M K s := by
      rw [oscAnnihilate_basis]
      by_cases hs : s ℓ k = 0
      · simp [hs]
      · simp only [hs, ↓reduceIte, oscCreate_smul, oscCreate_basis, smul_smul]
        have hsub1 : (decOcc ℓ k s ℓ k : ℝ) + 1 = (s ℓ k : ℝ) := by
          have : decOcc ℓ k s ℓ k + 1 = s ℓ k := by
            simp [decOcc, Nat.sub_add_cancel (Nat.pos_of_ne_zero hs)]
          exact_mod_cast this
        rw [hsub1, incOcc_decOcc ℓ k hs, complex_sqrt_nat_mul_self]
    rw [h1, h2, ← sub_smul, add_sub_cancel_left, one_smul]
  · simp only [hsame, ↓reduceIte, zero_smul]
    have hne' : ¬(ℓ' = ℓ ∧ k' = k) := fun h ↦ hsame ⟨h.1.symm, h.2.symm⟩
    have h1 : oscAnnihilate ℓ k (oscCreate ℓ' k' (multiOscBasis M K s)) =
        ((Real.sqrt ((s ℓ' k' : ℝ) + 1) : ℂ) * (Real.sqrt (s ℓ k : ℝ) : ℂ)) •
          (if s ℓ k = 0 then 0 else multiOscBasis M K (decOcc ℓ k (incOcc ℓ' k' s))) := by
      rw [oscCreate_basis, oscAnnihilate_smul, oscAnnihilate_basis, incOcc_apply_of_ne hne']
      by_cases hs : s ℓ k = 0
      · simp [hs]
      · simp only [hs, ↓reduceIte, smul_smul]
    have h2 : oscCreate ℓ' k' (oscAnnihilate ℓ k (multiOscBasis M K s)) =
        ((Real.sqrt (s ℓ k : ℝ) : ℂ) * (Real.sqrt ((s ℓ' k' : ℝ) + 1) : ℂ)) •
          (if s ℓ k = 0 then 0 else multiOscBasis M K (incOcc ℓ' k' (decOcc ℓ k s))) := by
      rw [oscAnnihilate_basis]
      by_cases hs : s ℓ k = 0
      · simp [hs]
      · simp only [hs, ↓reduceIte, oscCreate_smul, oscCreate_basis,
          decOcc_apply_of_ne hsame, smul_smul]
    rw [h1, h2, incOcc_decOcc_comm hsame, mul_comm (Real.sqrt ((s ℓ' k' : ℝ) + 1) : ℂ)]
    exact sub_self _

/-- Symmetrized oscillator occupation operator `â^+_k(ℓ) â_k(ℓ) + â_k(ℓ) â^+_k(ℓ)`. -/
noncomputable def oscSymmNumber {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (ψ : MultiOscillatorHilbert M K) : MultiOscillatorHilbert M K :=
  oscCreate ℓ k (oscAnnihilate ℓ k ψ) + oscAnnihilate ℓ k (oscCreate ℓ k ψ)

theorem oscSymmNumber_def {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (ψ : MultiOscillatorHilbert M K) :
    oscSymmNumber ℓ k ψ =
      oscCreate ℓ k (oscAnnihilate ℓ k ψ) + oscAnnihilate ℓ k (oscCreate ℓ k ψ) := by
  exact oscSymmNumber.eq_def ℓ k ψ

/-- Eigenvalue action of the symmetrized occupation operator on basis states `|s⟩`. -/
theorem oscSymmNumber_basis {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (s : MultiModeOccupations M K) :
    oscSymmNumber ℓ k (multiOscBasis M K s) =
      ((2 : ℂ) * ((s ℓ k : ℂ) + 1 / 2)) • multiOscBasis M K s := by
  have h1 : oscAnnihilate ℓ k (oscCreate ℓ k (multiOscBasis M K s)) =
      ((s ℓ k : ℂ) + 1) • multiOscBasis M K s := by
    rw [oscCreate_basis, oscAnnihilate_smul, oscAnnihilate_basis, incOcc_apply_self,
      decOcc_incOcc]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
      Nat.cast_one, smul_smul, complex_sqrt_nat_add_one_mul_self]
  have h2 : oscCreate ℓ k (oscAnnihilate ℓ k (multiOscBasis M K s)) =
      (s ℓ k : ℂ) • multiOscBasis M K s := by
    rw [oscAnnihilate_basis]
    by_cases hs : s ℓ k = 0
    · simp [hs]
    · simp only [hs, ↓reduceIte, oscCreate_smul, oscCreate_basis, smul_smul]
      have hsub1 : (decOcc ℓ k s ℓ k : ℝ) + 1 = (s ℓ k : ℝ) := by
        have : decOcc ℓ k s ℓ k + 1 = s ℓ k := by
          simp [decOcc, Nat.sub_add_cancel (Nat.pos_of_ne_zero hs)]
        exact_mod_cast this
      rw [hsub1, incOcc_decOcc ℓ k hs, complex_sqrt_nat_mul_self]
  rw [oscSymmNumber, h1, h2, ← add_smul]
  congr 1
  ring

/-! ## 3. M-Vortex Fock Sector, Free Hamiltonian, and Eigenvalues -/

/-- `M`-vortex Fock-sector wavefunction `f^M_{n₁,...,n_M}(p₁,...,p_M)`. -/
abbrev VortexFockWavefunction (M K : ℕ) : Type :=
  MultiModeOccupations M K → (Fin M → EuclideanSpace ℝ (Fin 3)) → ℂ

/-- Bose exchange symmetry under simultaneous permutation of occupation and momentum labels. -/
def IsBoseSymmetric {M K : ℕ} (Ψ : VortexFockWavefunction M K) : Prop :=
  ∀ (π : Equiv.Perm (Fin M)) (n : MultiModeOccupations M K)
    (p : Fin M → EuclideanSpace ℝ (Fin 3)),
    Ψ (n ∘ π) (p ∘ π) = Ψ n p

theorem isBoseSymmetric_def {M K : ℕ} (Ψ : VortexFockWavefunction M K) :
    IsBoseSymmetric Ψ =
      (∀ (π : Equiv.Perm (Fin M)) (n : MultiModeOccupations M K)
        (p : Fin M → EuclideanSpace ℝ (Fin 3)),
        Ψ (n ∘ π) (p ∘ π) = Ψ n p) := by
  exact IsBoseSymmetric.eq_def Ψ

/-- Bose-symmetrized `M`-vortex product eigenstate wavefunction `f^M_{n₁,...,n_M}(p₁,...,p_M)`. -/
noncomputable def boseEigenstateWavefunction {M K : ℕ}
    (w : Fin M → ℕ) (s : MultiModeOccupations M K)
    (g : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ) : VortexFockWavefunction M K :=
  fun n p ↦
    (((M.factorial : ℂ) ^ 2)⁻¹) *
      (∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M, g (w ℓ) (p (π ℓ))) *
      (∑ τ : Equiv.Perm (Fin M), ∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0)

theorem boseEigenstateWavefunction_def {M K : ℕ}
    (w : Fin M → ℕ) (s : MultiModeOccupations M K)
    (g : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ) :
    boseEigenstateWavefunction w s g =
      fun n p ↦
        (((M.factorial : ℂ) ^ 2)⁻¹) *
          (∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M, g (w ℓ) (p (π ℓ))) *
          (∑ τ : Equiv.Perm (Fin M), ∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0) := by
  funext n p
  exact boseEigenstateWavefunction.eq_def w s g n p

/-- Every Bose-symmetrized product eigenstate satisfies `IsBoseSymmetric`. -/
theorem boseEigenstateWavefunction_isBoseSymmetric {M K : ℕ}
    (w : Fin M → ℕ) (s : MultiModeOccupations M K)
    (g : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ) :
    IsBoseSymmetric (boseEigenstateWavefunction w s g) := by
  intro σ n p
  simp only [boseEigenstateWavefunction, Function.comp_apply]
  have hp : (∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M, g (w ℓ) (p (σ (π ℓ)))) =
      ∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M, g (w ℓ) (p (π ℓ)) := by
    refine Equiv.sum_comp (Equiv.mulLeft σ) (fun π ↦ ∏ ℓ : Fin M, g (w ℓ) (p (π ℓ)))
  have hn : (∑ τ : Equiv.Perm (Fin M), ∏ ℓ : Fin M, if s ℓ = n (σ (τ ℓ)) then (1 : ℂ) else 0) =
      ∑ τ : Equiv.Perm (Fin M), ∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0 := by
    refine Equiv.sum_comp (Equiv.mulLeft σ)
      (fun τ ↦ ∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0)
  rw [hp, hn]

/-- Fock annihilation operator `â(p, m) : H_{M+1} → H_M` acting on `(M + 1)`-vortex states. -/
noncomputable def fockAnnihilate {M K : ℕ}
    (p : EuclideanSpace ℝ (Fin 3)) (m : ModeOccupations K)
    (Ψ : VortexFockWavefunction (M + 1) K) : VortexFockWavefunction M K :=
  fun n q ↦ (Real.sqrt (M + 1 : ℕ) : ℂ) * Ψ (Fin.snoc n m) (Fin.snoc q p)

theorem fockAnnihilate_def {M K : ℕ}
    (p : EuclideanSpace ℝ (Fin 3)) (m : ModeOccupations K)
    (Ψ : VortexFockWavefunction (M + 1) K) :
    fockAnnihilate p m Ψ =
      fun n q ↦ (Real.sqrt (M + 1 : ℕ) : ℂ) * Ψ (Fin.snoc n m) (Fin.snoc q p) := by
  funext n q
  exact fockAnnihilate.eq_def p m Ψ n q

/-- Permutation on `Fin (M + 1)` mapping `Fin.last M` to `j` and `Fin.castSucc i` to
`j.succAbove i`. -/
private def insertAtLastPerm {M : ℕ} (j : Fin (M + 1)) : Equiv.Perm (Fin (M + 1)) where
  toFun i :=
    ⟨if i.1 = M then j.1 else if i.1 < j.1 then i.1 else i.1 + 1, by split_ifs <;> omega⟩
  invFun k :=
    ⟨if k.1 = j.1 then M else if k.1 < j.1 then k.1 else k.1 - 1, by split_ifs <;> omega⟩
  left_inv i := by
    ext
    dsimp only
    split_ifs <;> omega
  right_inv k := by
    ext
    dsimp only
    split_ifs <;> omega

private theorem snoc_removeNth_eq_comp {M : ℕ} {α : Type*} (j : Fin (M + 1))
    (x : Fin (M + 1) → α) :
    Fin.snoc (Fin.removeNth j x) (x j) = x ∘ insertAtLastPerm j := by
  ext i
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp [insertAtLastPerm]
  · have hr : r.1 ≠ M := Nat.ne_of_lt r.2
    by_cases hlt : r.castSucc < j
    · simp [Fin.snoc_castSucc, Fin.removeNth, Fin.succAbove_of_castSucc_lt _ _ hlt,
        insertAtLastPerm, hlt, hr]
      rfl
    · have hle : j ≤ r.castSucc := not_lt.mp hlt
      simp [Fin.snoc_castSucc, Fin.removeNth, Fin.succAbove_of_le_castSucc _ _ hle,
        insertAtLastPerm, hlt, hr]
      rfl

/-- Integrated Fock number operator `∑_n ∫ d³p â^+(p, n) â(p, n)` on `M`-vortex wavefunctions. -/
noncomputable def fockNumberOperator {M K : ℕ}
    (Ψ : VortexFockWavefunction M K) : VortexFockWavefunction M K :=
  match M with
  | 0 => 0
  | M' + 1 => fun n p ↦
      ∑ j : Fin (M' + 1),
        (1 / (Real.sqrt (M' + 1 : ℕ) : ℂ)) *
          (fockAnnihilate (p j) (n j) Ψ) (Fin.removeNth j n) (Fin.removeNth j p)

theorem fockNumberOperator_def {M K : ℕ}
    (Ψ : VortexFockWavefunction M K) :
    fockNumberOperator Ψ =
      match M with
      | 0 => 0
      | M' + 1 => fun n p ↦
          ∑ j : Fin (M' + 1),
            (1 / (Real.sqrt (M' + 1 : ℕ) : ℂ)) *
              (fockAnnihilate (p j) (n j) Ψ) (Fin.removeNth j n) (Fin.removeNth j p) := by
  exact fockNumberOperator.eq_def Ψ

/-- Integrated Fock kinetic operator `∑_n ∫ d³p ‖p‖² â^+(p, n) â(p, n)` on `M`-vortex states. -/
noncomputable def fockKineticOperator {M K : ℕ}
    (Ψ : VortexFockWavefunction M K) : VortexFockWavefunction M K :=
  match M with
  | 0 => 0
  | M' + 1 => fun n p ↦
      ∑ j : Fin (M' + 1),
        ((‖p j‖ ^ 2 : ℝ) : ℂ) * (1 / (Real.sqrt (M' + 1 : ℕ) : ℂ)) *
          (fockAnnihilate (p j) (n j) Ψ) (Fin.removeNth j n) (Fin.removeNth j p)

theorem fockKineticOperator_def {M K : ℕ}
    (Ψ : VortexFockWavefunction M K) :
    fockKineticOperator Ψ =
      match M with
      | 0 => 0
      | M' + 1 => fun n p ↦
          ∑ j : Fin (M' + 1),
            ((‖p j‖ ^ 2 : ℝ) : ℂ) * (1 / (Real.sqrt (M' + 1 : ℕ) : ℂ)) *
              (fockAnnihilate (p j) (n j) Ψ) (Fin.removeNth j n) (Fin.removeNth j p) := by
  exact fockKineticOperator.eq_def Ψ

/-- On any Bose-symmetric `M`-vortex state, the Fock number operator acts as multiplication
by `M`. -/
theorem fockNumberOperator_of_isBoseSymmetric {M K : ℕ}
    {Ψ : VortexFockWavefunction M K} (hΨ : IsBoseSymmetric Ψ)
    (n : MultiModeOccupations M K) (p : Fin M → EuclideanSpace ℝ (Fin 3)) :
    fockNumberOperator Ψ n p = (M : ℂ) * Ψ n p := by
  cases M with
  | zero => simp [fockNumberOperator]
  | succ M' =>
    have hsqrt : (Real.sqrt (M' + 1 : ℕ) : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < Real.sqrt (M' + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    simp only [fockNumberOperator, fockAnnihilate, snoc_removeNth_eq_comp,
      hΨ (insertAtLastPerm _) n p, one_div, inv_mul_cancel_left₀ hsqrt,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- On any Bose-symmetric `M`-vortex state, the Fock kinetic operator acts as multiplication
by `∑ j, ‖p j‖²`. -/
theorem fockKineticOperator_of_isBoseSymmetric {M K : ℕ}
    {Ψ : VortexFockWavefunction M K} (hΨ : IsBoseSymmetric Ψ)
    (n : MultiModeOccupations M K) (p : Fin M → EuclideanSpace ℝ (Fin 3)) :
    fockKineticOperator Ψ n p = ((∑ j : Fin M, ‖p j‖ ^ 2 : ℝ) : ℂ) * Ψ n p := by
  cases M with
  | zero => simp [fockKineticOperator]
  | succ M' =>
    have hsqrt : (Real.sqrt (M' + 1 : ℕ) : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < Real.sqrt (M' + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    simp only [fockKineticOperator, fockAnnihilate, snoc_removeNth_eq_comp,
      hΨ (insertAtLastPerm _) n p, one_div, mul_assoc, inv_mul_cancel_left₀ hsqrt,
      ← Finset.sum_mul, Complex.ofReal_sum]

/-- Normal-mode oscillator frequency `Ω_k = (k + 1) √((k + 1)² - 1)` for `k : Fin K`
(indexing physical mode numbers `1, ..., K`). -/
noncomputable def oscModeFreq {K : ℕ} (k : Fin K) : ℝ :=
  (k.1 + 1 : ℝ) * Real.sqrt (((k.1 + 1 : ℝ) ^ 2) - 1)

theorem oscModeFreq_def {K : ℕ} (k : Fin K) :
    oscModeFreq k = (k.1 + 1 : ℝ) * Real.sqrt (((k.1 + 1 : ℝ) ^ 2) - 1) := by
  exact oscModeFreq.eq_def k

theorem oscModeFreq_nonneg {K : ℕ} (k : Fin K) : 0 ≤ oscModeFreq k := by
  unfold oscModeFreq
  positivity

theorem oscModeFreq_pos {K : ℕ} {k : Fin K} (hk : 0 < k.1) : 0 < oscModeFreq k := by
  unfold oscModeFreq
  have hk1 : (2 : ℝ) ≤ (k.1 + 1 : ℝ) := by
    have : (1 : ℝ) ≤ (k.1 : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hsq : (0 : ℝ) < ((k.1 + 1 : ℝ) ^ 2) - 1 := by nlinarith
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr hsq)

/-- Free `M`-vortex Hamiltonian action `Ĥ_0^M` specialized to `N = 1, b₀ = 1`
with kinetic prefactor `ħ² / (2 m₀)`. -/
noncomputable def freeVortexHamiltonianAction {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ)
    (Ψ : VortexFockWavefunction M K) : VortexFockWavefunction M K :=
  fun n p ↦
    (((ħ ^ 2 / (2 * m₀) : ℝ) : ℂ)) * fockKineticOperator Ψ n p +
      (((ħ / (2 * t₀) : ℝ) : ℂ)) *
        (∑ ℓ : Fin M, ∑ k : Fin K,
          ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
            (oscSymmNumber ℓ k (multiOscBasis M K n)) n) * Ψ n p

theorem freeVortexHamiltonianAction_def {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ)
    (Ψ : VortexFockWavefunction M K) :
    freeVortexHamiltonianAction ħ m₀ t₀ α₁ Ψ =
      fun n p ↦
        (((ħ ^ 2 / (2 * m₀) : ℝ) : ℂ)) * fockKineticOperator Ψ n p +
          (((ħ / (2 * t₀) : ℝ) : ℂ)) *
            (∑ ℓ : Fin M, ∑ k : Fin K,
              ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
                (oscSymmNumber ℓ k (multiOscBasis M K n)) n) * Ψ n p := by
  funext n p
  exact freeVortexHamiltonianAction.eq_def ħ m₀ t₀ α₁ Ψ n p

/-- Literal free Hamiltonian action with kinetic prefactor `(2 m₀ M)⁻¹` as written in the
specialized display formula of the source preprint. -/
noncomputable def literalHamFree1Action {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ)
    (Ψ : VortexFockWavefunction M K) : VortexFockWavefunction M K :=
  fun n p ↦
    ((((2 * m₀ * (M : ℝ))⁻¹ : ℝ) : ℂ)) * fockKineticOperator Ψ n p +
      (((ħ / (2 * t₀) : ℝ) : ℂ)) *
        (∑ ℓ : Fin M, ∑ k : Fin K,
          ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
            (oscSymmNumber ℓ k (multiOscBasis M K n)) n) * Ψ n p

theorem literalHamFree1Action_def {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ)
    (Ψ : VortexFockWavefunction M K) :
    literalHamFree1Action ħ m₀ t₀ α₁ Ψ =
      fun n p ↦
        ((((2 * m₀ * (M : ℝ))⁻¹ : ℝ) : ℂ)) * fockKineticOperator Ψ n p +
          (((ħ / (2 * t₀) : ℝ) : ℂ)) *
            (∑ ℓ : Fin M, ∑ k : Fin K,
              ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
                (oscSymmNumber ℓ k (multiOscBasis M K n)) n) * Ψ n p := by
  funext n p
  exact literalHamFree1Action.eq_def ħ m₀ t₀ α₁ Ψ n p

/-- Exact `M`-vortex energy eigenvalue `E_[σ](α₁(1), ..., α₁(M))`. -/
noncomputable def vortexEnergySpectrum {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ) (lam : ℕ → ℝ)
    (w : Fin M → ℕ) (s : MultiModeOccupations M K) : ℝ :=
  (ħ ^ 2 / (2 * m₀)) * ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 +
    (ħ / t₀) * ∑ ℓ : Fin M, ∑ k : Fin K,
      α₁ ℓ * oscModeFreq k * ((s ℓ k : ℝ) + 1 / 2)

theorem vortexEnergySpectrum_def {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ) (lam : ℕ → ℝ)
    (w : Fin M → ℕ) (s : MultiModeOccupations M K) :
    vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s =
      (ħ ^ 2 / (2 * m₀)) * ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 +
        (ħ / t₀) * ∑ ℓ : Fin M, ∑ k : Fin K,
          α₁ ℓ * oscModeFreq k * ((s ℓ k : ℝ) + 1 / 2) := by
  exact vortexEnergySpectrum.eq_def ħ m₀ t₀ α₁ lam w s

/-- Exact eigenvalue theorem: every Bose-symmetrized product state
`boseEigenstateWavefunction w s g` whose single-particle modes `g i` are supported on the
Dirichlet Laplacian energy shells `‖q‖² = (lam i)²` is an eigenstate of
`freeVortexHamiltonianAction` with eigenvalue `vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s`. -/
theorem freeVortexHamiltonian_eigenvalue {M K : ℕ}
    (ħ m₀ t₀ α : ℝ) (α₁ : Fin M → ℝ) (hα : ∀ ℓ : Fin M, α₁ ℓ = α)
    (lam : ℕ → ℝ) (w : Fin M → ℕ) (s : MultiModeOccupations M K)
    (g : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hg : ∀ (i : ℕ) (q : EuclideanSpace ℝ (Fin 3)), g i q ≠ 0 → ‖q‖ ^ 2 = (lam i) ^ 2)
    (n : MultiModeOccupations M K) (p : Fin M → EuclideanSpace ℝ (Fin 3)) :
    freeVortexHamiltonianAction ħ m₀ t₀ α₁ (boseEigenstateWavefunction w s g) n p =
      (vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s : ℂ) *
        boseEigenstateWavefunction w s g n p := by
  by_cases hzero : boseEigenstateWavefunction w s g n p = 0
  · simp only [freeVortexHamiltonianAction, hzero, mul_zero, add_zero]
    cases M with
    | zero => simp [fockKineticOperator]
    | succ M' =>
      have hsymm := boseEigenstateWavefunction_isBoseSymmetric w s g
      rw [fockKineticOperator_of_isBoseSymmetric hsymm, hzero, mul_zero, mul_zero]
  · have hsp_ne : (∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M, g (w ℓ) (p (π ℓ))) ≠ 0 := by
      intro h0
      apply hzero
      simp [boseEigenstateWavefunction, h0]
    have hocc_ne :
        (∑ τ : Equiv.Perm (Fin M), ∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0) ≠ 0 := by
      intro h0
      apply hzero
      simp [boseEigenstateWavefunction, h0]
    obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsp_ne
    obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hocc_ne
    have hmom : (∑ ℓ : Fin M, ‖p ℓ‖ ^ 2) = ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 := by
      have h1 : (∑ ℓ : Fin M, ‖p ℓ‖ ^ 2) = ∑ ℓ : Fin M, ‖p (π ℓ)‖ ^ 2 :=
        (Equiv.sum_comp π (fun ℓ ↦ ‖p ℓ‖ ^ 2)).symm
      rw [h1]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hgℓ : g (w ℓ) (p (π ℓ)) ≠ 0 := fun h0 ↦ hπ (Finset.prod_eq_zero (Finset.mem_univ ℓ) h0)
      exact hg (w ℓ) (p (π ℓ)) hgℓ
    have hocc_eq : ∀ ℓ : Fin M, s ℓ = n (τ ℓ) := by
      intro ℓ
      by_contra hne
      apply hτ
      refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
      simp [hne]
    have hosc_sum :
        (∑ ℓ : Fin M, ∑ k : Fin K, α₁ ℓ * oscModeFreq k * ((n ℓ k : ℝ) + 1 / 2)) =
          ∑ ℓ : Fin M, ∑ k : Fin K, α₁ ℓ * oscModeFreq k * ((s ℓ k : ℝ) + 1 / 2) := by
      simp_rw [hα]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hperm :
          (∑ ℓ : Fin M, α * oscModeFreq k * ((n ℓ k : ℝ) + 1 / 2)) =
            ∑ ℓ : Fin M, α * oscModeFreq k * ((n (τ ℓ) k : ℝ) + 1 / 2) :=
        (Equiv.sum_comp τ (fun ℓ ↦ α * oscModeFreq k * ((n ℓ k : ℝ) + 1 / 2))).symm
      rw [hperm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← hocc_eq ℓ]
    have hsymm := boseEigenstateWavefunction_isBoseSymmetric w s g
    rw [freeVortexHamiltonianAction, fockKineticOperator_of_isBoseSymmetric hsymm, hmom]
    have hosc_basis :
        (∑ ℓ : Fin M, ∑ k : Fin K,
          ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
            (oscSymmNumber ℓ k (multiOscBasis M K n)) n) =
          ((2 : ℂ) *
            ((∑ ℓ : Fin M, ∑ k : Fin K,
              α₁ ℓ * oscModeFreq k * ((s ℓ k : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
      simp only [oscSymmNumber_basis, lp.coeFn_smul, Pi.smul_apply, multiOscBasis_apply_self,
        smul_eq_mul, mul_one]
      rw [← hosc_sum]
      push_cast
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hosc_basis]
    simp only [vortexEnergySpectrum]
    push_cast
    ring

/-- Eigenvalue formula for `literalHamFree1Action` with kinetic prefactor `(2 m₀ M)⁻¹`. -/
theorem literalHamFree1_eigenvalue {M K : ℕ}
    (ħ m₀ t₀ α : ℝ) (α₁ : Fin M → ℝ) (hα : ∀ ℓ : Fin M, α₁ ℓ = α)
    (lam : ℕ → ℝ) (w : Fin M → ℕ) (s : MultiModeOccupations M K)
    (g : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hg : ∀ (i : ℕ) (q : EuclideanSpace ℝ (Fin 3)), g i q ≠ 0 → ‖q‖ ^ 2 = (lam i) ^ 2)
    (n : MultiModeOccupations M K) (p : Fin M → EuclideanSpace ℝ (Fin 3)) :
    literalHamFree1Action ħ m₀ t₀ α₁ (boseEigenstateWavefunction w s g) n p =
      ((((2 * m₀ * (M : ℝ))⁻¹ * ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 +
        (ħ / t₀) * ∑ ℓ : Fin M, ∑ k : Fin K,
          α₁ ℓ * oscModeFreq k * ((s ℓ k : ℝ) + 1 / 2) : ℝ) : ℂ)) *
        boseEigenstateWavefunction w s g n p := by
  have hmain := freeVortexHamiltonian_eigenvalue ħ m₀ t₀ α α₁ hα lam w s g hg n p
  simp only [freeVortexHamiltonianAction, literalHamFree1Action, vortexEnergySpectrum] at hmain ⊢
  have hsymm := boseEigenstateWavefunction_isBoseSymmetric w s g
  rw [fockKineticOperator_of_isBoseSymmetric hsymm] at hmain ⊢
  by_cases hzero : boseEigenstateWavefunction w s g n p = 0
  · simp [hzero]
  · have hsp_ne : (∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M, g (w ℓ) (p (π ℓ))) ≠ 0 := by
      intro h0
      apply hzero
      simp [boseEigenstateWavefunction, h0]
    obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsp_ne
    have hmom : (∑ ℓ : Fin M, ‖p ℓ‖ ^ 2) = ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 := by
      have h1 : (∑ ℓ : Fin M, ‖p ℓ‖ ^ 2) = ∑ ℓ : Fin M, ‖p (π ℓ)‖ ^ 2 :=
        (Equiv.sum_comp π (fun ℓ ↦ ‖p ℓ‖ ^ 2)).symm
      rw [h1]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hgℓ : g (w ℓ) (p (π ℓ)) ≠ 0 := fun h0 ↦ hπ (Finset.prod_eq_zero (Finset.mem_univ ℓ) h0)
      exact hg (w ℓ) (p (π ℓ)) hgℓ
    rw [hmom] at hmain ⊢
    calc
      (((2 * m₀ * (M : ℝ))⁻¹ : ℝ) : ℂ) *
          (((∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 : ℝ) : ℂ) * boseEigenstateWavefunction w s g n p) +
          (((ħ / (2 * t₀) : ℝ) : ℂ)) *
            (∑ ℓ : Fin M, ∑ k : Fin K,
              ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
                (oscSymmNumber ℓ k (multiOscBasis M K n)) n) *
            boseEigenstateWavefunction w s g n p
        = (((2 * m₀ * (M : ℝ))⁻¹ : ℝ) : ℂ) *
            (((∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 : ℝ) : ℂ) * boseEigenstateWavefunction w s g n p) +
          ((((ħ ^ 2 / (2 * m₀) : ℝ) : ℂ)) *
              (((∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 : ℝ) : ℂ) * boseEigenstateWavefunction w s g n p) +
            (((ħ / (2 * t₀) : ℝ) : ℂ)) *
              (∑ ℓ : Fin M, ∑ k : Fin K,
                ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
                  (oscSymmNumber ℓ k (multiOscBasis M K n)) n) *
              boseEigenstateWavefunction w s g n p) -
          (((ħ ^ 2 / (2 * m₀) : ℝ) : ℂ)) *
            (((∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 : ℝ) : ℂ) * boseEigenstateWavefunction w s g n p) := by
        ring
      _ = _ := by
        rw [hmain]
        push_cast
        ring

/-- Counterexample demonstrating that the literal kinetic prefactor `(2 m₀ M)⁻¹` differs from
`ħ² / (2 m₀)` (`1 / 4 ≠ 1 / 2` for `M = 2`, `ħ = 1`, `m₀ = 1`, `lam = fun _ ↦ 1`). -/
theorem errata_ham_free1_kinetic_prefactor_counterexample :
    let M : ℕ := 2
    let ħ : ℝ := 1
    let m₀ : ℝ := 1
    let lam : ℕ → ℝ := fun _ ↦ 1
    let w : Fin M → ℕ := fun _ ↦ 0
    (2 * m₀ * (M : ℝ))⁻¹ * ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 ≠
      (ħ ^ 2 / (2 * m₀)) * ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 := by
  norm_num

/-- Counterexample demonstrating that when `α₁` varies across filaments (`M = 2`, `K = 2`,
`α₁ = ![1, 2]`), the Bose-symmetrized state `boseEigenstateWavefunction` is not an eigenstate
of `freeVortexHamiltonianAction` with eigenvalue `vortexEnergySpectrum`. -/
theorem errata_freeVortexHamiltonian_nonuniform_alpha_counterexample :
    let α₁ : Fin 2 → ℝ := ![1, 2]
    let lam : ℕ → ℝ := fun _ ↦ 0
    let w : Fin 2 → ℕ := fun _ ↦ 0
    let g : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ := fun _ _ ↦ 1
    let s : MultiModeOccupations 2 2 := ![![0, 1], ![0, 0]]
    let n : MultiModeOccupations 2 2 := ![![0, 0], ![0, 1]]
    let p : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    freeVortexHamiltonianAction 1 1 1 α₁ (boseEigenstateWavefunction w s g) n p ≠
      (vortexEnergySpectrum 1 1 1 α₁ lam w s : ℂ) *
        boseEigenstateWavefunction w s g n p := by
  intro α₁ lam w g s n p
  have hfreq0 : oscModeFreq (0 : Fin 2) = 0 := by simp [oscModeFreq]
  have hfreq : 0 < oscModeFreq (⟨1, by decide⟩ : Fin 2) := oscModeFreq_pos (by decide)
  have h01 : (![0, 1] : ModeOccupations 2) ≠ ![0, 0] := by
    intro h
    have := congrFun h 1
    simp at this
  have hwf : boseEigenstateWavefunction w s g n p = (1 / 2 : ℂ) := by
    rw [boseEigenstateWavefunction_def]
    dsimp only
    have hperm :
        (∑ τ : Equiv.Perm (Fin 2),
          ∏ ℓ : Fin 2, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single (Equiv.swap (0 : Fin 2) 1)]
      · simp [s, n]
      · intro τ _ hτ
        rw [Fin.prod_univ_two]
        match h0 : τ 0 with
        | 0 => simp [s, n, h01]
        | 1 =>
          match h1 : τ 1 with
          | 0 =>
            exfalso
            apply hτ
            ext i
            fin_cases i <;> simp [h0, h1]
          | 1 =>
            have hinj : (0 : Fin 2) = 1 := τ.injective (h0.trans h1.symm)
            exact absurd hinj (by decide)
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [hperm]
    simp only [w, g, Nat.factorial_two, Nat.cast_ofNat, Fin.prod_univ_two, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num
  have hsymm := boseEigenstateWavefunction_isBoseSymmetric w s g
  have hact :
      freeVortexHamiltonianAction 1 1 1 α₁ (boseEigenstateWavefunction w s g) n p =
        (((7 / 4 : ℝ) * oscModeFreq (⟨1, by decide⟩ : Fin 2) : ℝ) : ℂ) := by
    rw [freeVortexHamiltonianAction_def]
    dsimp only
    rw [fockKineticOperator_of_isBoseSymmetric hsymm, hwf]
    simp only [oscSymmNumber_basis, lp.coeFn_smul, Pi.smul_apply, multiOscBasis_apply_self,
      smul_eq_mul, mul_one, Fin.sum_univ_two, Fin.isValue, p, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      Complex.ofReal_zero, zero_add, α₁, n, hfreq0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one]
    push_cast
    ring
  have hspec :
      (vortexEnergySpectrum 1 1 1 α₁ lam w s : ℂ) *
        boseEigenstateWavefunction w s g n p =
        (((5 / 4 : ℝ) * oscModeFreq (⟨1, by decide⟩ : Fin 2) : ℝ) : ℂ) := by
    rw [vortexEnergySpectrum_def, hwf]
    simp only [Fin.sum_univ_two, Fin.isValue, lam, α₁, s, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, hfreq0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one]
    push_cast
    ring
  rw [hact, hspec]
  intro heq
  have hreal : (7 / 4 : ℝ) * oscModeFreq (⟨1, by decide⟩ : Fin 2) =
      (5 / 4 : ℝ) * oscModeFreq (⟨1, by decide⟩ : Fin 2) :=
    Complex.ofReal_injective heq
  linarith

/-! ## 4. Canonical Partition Function Factorization -/

/-- Single-filament energy contribution `E_{w(ℓ), s_ℓ}(ℓ)` for filament `ℓ`. -/
noncomputable def singleFilamentEnergy {K : ℕ}
    (ħ m₀ t₀ α lam_w : ℝ) (s_ℓ : ModeOccupations K) : ℝ :=
  (ħ ^ 2 / (2 * m₀)) * lam_w ^ 2 +
    (ħ / t₀) * ∑ k : Fin K, α * oscModeFreq k * ((s_ℓ k : ℝ) + 1 / 2)

theorem singleFilamentEnergy_def {K : ℕ}
    (ħ m₀ t₀ α lam_w : ℝ) (s_ℓ : ModeOccupations K) :
    singleFilamentEnergy ħ m₀ t₀ α lam_w s_ℓ =
      (ħ ^ 2 / (2 * m₀)) * lam_w ^ 2 +
        (ħ / t₀) * ∑ k : Fin K, α * oscModeFreq k * ((s_ℓ k : ℝ) + 1 / 2) := by
  exact singleFilamentEnergy.eq_def ħ m₀ t₀ α lam_w s_ℓ

/-- Additive decomposition of the `M`-vortex energy spectrum across individual filaments. -/
theorem vortexEnergySpectrum_eq_sum {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ) (lam : ℕ → ℝ)
    (w : Fin M → ℕ) (s : MultiModeOccupations M K) :
    vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s =
      ∑ ℓ : Fin M, singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam (w ℓ)) (s ℓ) := by
  rw [vortexEnergySpectrum]
  simp only [singleFilamentEnergy, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Single-filament canonical partition sum over finite sets of spatial modes `W` and
oscillator occupation configurations `S_ℓ`, at inverse temperature `β = (k_B T)⁻¹`. -/
noncomputable def singleFilamentPartitionSum {K : ℕ}
    (β : ℝ) (W : Finset ℕ) (S_ℓ : Finset (ModeOccupations K))
    (ħ m₀ t₀ α : ℝ) (lam : ℕ → ℝ) : ℝ :=
  ∑ w_ℓ ∈ W, ∑ s_ℓ ∈ S_ℓ, Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ α (lam w_ℓ) s_ℓ)

theorem singleFilamentPartitionSum_def {K : ℕ}
    (β : ℝ) (W : Finset ℕ) (S_ℓ : Finset (ModeOccupations K))
    (ħ m₀ t₀ α : ℝ) (lam : ℕ → ℝ) :
    singleFilamentPartitionSum β W S_ℓ ħ m₀ t₀ α lam =
      ∑ w_ℓ ∈ W, ∑ s_ℓ ∈ S_ℓ, Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ α (lam w_ℓ) s_ℓ) := by
  exact singleFilamentPartitionSum.eq_def β W S_ℓ ħ m₀ t₀ α lam

/-- `M`-vortex canonical partition function `Z` over product spatial and oscillator state sets. -/
noncomputable def vortexPartitionFunction {M K : ℕ}
    (β : ℝ) (W : Fin M → Finset ℕ) (S : Fin M → Finset (ModeOccupations K))
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ) (lam : ℕ → ℝ) : ℝ :=
  ∑ w ∈ Fintype.piFinset W, ∑ s ∈ Fintype.piFinset S,
    Real.exp (-β * vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s)

theorem vortexPartitionFunction_def {M K : ℕ}
    (β : ℝ) (W : Fin M → Finset ℕ) (S : Fin M → Finset (ModeOccupations K))
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ) (lam : ℕ → ℝ) :
    vortexPartitionFunction β W S ħ m₀ t₀ α₁ lam =
      ∑ w ∈ Fintype.piFinset W, ∑ s ∈ Fintype.piFinset S,
        Real.exp (-β * vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s) := by
  exact vortexPartitionFunction.eq_def β W S ħ m₀ t₀ α₁ lam

/-- Multiplicative factorization `Z = ∏_{ℓ=1}^M Z_ℓ` of the `M`-vortex canonical partition
function into single-filament partition sums. -/
theorem vortexPartitionFunction_eq_prod {M K : ℕ}
    (β : ℝ) (W : Fin M → Finset ℕ) (S : Fin M → Finset (ModeOccupations K))
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ) (lam : ℕ → ℝ) :
    vortexPartitionFunction β W S ħ m₀ t₀ α₁ lam =
      ∏ ℓ : Fin M, singleFilamentPartitionSum β (W ℓ) (S ℓ) ħ m₀ t₀ (α₁ ℓ) lam := by
  unfold vortexPartitionFunction singleFilamentPartitionSum
  simp_rw [vortexEnergySpectrum_eq_sum]
  have hexp : ∀ (w : Fin M → ℕ) (s : MultiModeOccupations M K),
      Real.exp (-β * ∑ ℓ : Fin M, singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam (w ℓ)) (s ℓ)) =
        ∏ ℓ : Fin M, Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam (w ℓ)) (s ℓ)) := by
    intro w s
    rw [Finset.mul_sum, Real.exp_sum]
  have hinner : ∀ w : Fin M → ℕ,
      (∑ s ∈ Fintype.piFinset S,
        ∏ ℓ : Fin M, Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam (w ℓ)) (s ℓ))) =
      ∏ ℓ : Fin M, ∑ s_ℓ ∈ S ℓ,
        Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam (w ℓ)) s_ℓ) := by
    intro w
    exact (Finset.prod_univ_sum S (fun ℓ s_ℓ ↦
      Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam (w ℓ)) s_ℓ))).symm
  simp_rw [hexp, hinner]
  exact (Finset.prod_univ_sum W (fun ℓ w_ℓ ↦ ∑ s_ℓ ∈ S ℓ,
    Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam w_ℓ) s_ℓ))).symm

/-- Closed-form geometric product formula for the infinite single-filament oscillator partition
sum over all occupation numbers `m ∈ ℕ` in excited modes `k : Fin K` with `0 < k.1`
(physical mode numbers `2 ≤ k.1 + 1`, avoiding the zero-frequency `k = 0` mode). -/
noncomputable def singleFilamentOscillatorPartition (K : ℕ)
    (β ħ m₀ t₀ α lam_w : ℝ) : ℝ :=
  Real.exp (-β * ((ħ ^ 2 / (2 * m₀)) * lam_w ^ 2)) *
    ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ 0 < k.1),
      Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k) / 2) *
        (1 - Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k)))⁻¹

theorem singleFilamentOscillatorPartition_def (K : ℕ)
    (β ħ m₀ t₀ α lam_w : ℝ) :
    singleFilamentOscillatorPartition K β ħ m₀ t₀ α lam_w =
      Real.exp (-β * ((ħ ^ 2 / (2 * m₀)) * lam_w ^ 2)) *
        ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ 0 < k.1),
          Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k) / 2) *
            (1 - Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k)))⁻¹ := by
  exact singleFilamentOscillatorPartition.eq_def K β ħ m₀ t₀ α lam_w

/-- Positivity of `singleFilamentOscillatorPartition` whenever every excited mode (`0 < k.1`)
has positive dimensionless Boltzmann spacing `0 < β * ((ħ / t₀) * α * oscModeFreq k)`. -/
theorem singleFilamentOscillatorPartition_pos (K : ℕ)
    {β ħ m₀ t₀ α lam_w : ℝ}
    (hpos : ∀ k : Fin K, 0 < k.1 → 0 < β * ((ħ / t₀) * α * oscModeFreq k)) :
    0 < singleFilamentOscillatorPartition K β ħ m₀ t₀ α lam_w := by
  rw [singleFilamentOscillatorPartition_def]
  refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun k hk ↦ ?_)
  have hk0 : 0 < k.1 := (Finset.mem_filter.mp hk).2
  have hx : 0 < β * ((ħ / t₀) * α * oscModeFreq k) := hpos k hk0
  have hlt1 : Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_pos (Real.exp_pos _) (inv_pos.mpr (sub_pos.mpr hlt1))

/-- Concrete non-vacuity check for `K = 2` (`0 < singleFilamentOscillatorPartition 2 1 1 1 1 1 1`).
-/
theorem singleFilamentOscillatorPartition_two_pos :
    0 < singleFilamentOscillatorPartition 2 1 1 1 1 1 1 := by
  refine singleFilamentOscillatorPartition_pos 2 fun k hk ↦ ?_
  have hfreq : 0 < oscModeFreq k := oscModeFreq_pos hk
  linarith

/-- Equivalence of the closed-form geometric product `singleFilamentOscillatorPartition` with
the product of infinite geometric Boltzmann series over `m : ℕ` for excited modes `0 < k.1`. -/
theorem singleFilamentOscillatorPartition_eq_prod_tsum (K : ℕ)
    {β ħ m₀ t₀ α lam_w : ℝ}
    (hpos : ∀ k : Fin K, 0 < k.1 → 0 < β * ((ħ / t₀) * α * oscModeFreq k)) :
    singleFilamentOscillatorPartition K β ħ m₀ t₀ α lam_w =
      Real.exp (-β * ((ħ ^ 2 / (2 * m₀)) * lam_w ^ 2)) *
        ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ 0 < k.1),
          ∑' m : ℕ, Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k) * ((m : ℝ) + 1 / 2)) := by
  simp only [singleFilamentOscillatorPartition]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk0 : 0 < k.1 := (Finset.mem_filter.mp hk).2
  set x : ℝ := β * ((ħ / t₀) * α * oscModeFreq k)
  have hx : 0 < x := hpos k hk0
  have hterm : ∀ m : ℕ,
      Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k) * ((m : ℝ) + 1 / 2)) =
        Real.exp (-x / 2) * (Real.exp (-x)) ^ m := by
    intro m
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    dsimp only [x]
    ring
  have hlt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hlt1]
  dsimp only [x]
  ring_nf

end Papers.arxiv_2406_01325
