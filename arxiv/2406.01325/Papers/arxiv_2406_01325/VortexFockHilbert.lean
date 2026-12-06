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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vortex Filament Hilbert Spaces and Multi-Vortex Oscillator Algebra

This module formalizes the Hilbert-space foundations of Sergei V. Talalov's vortex-filament
quantization (`arXiv:2406.01325v1`, Section 3, Eqs. (26)–(27)):

1. Single-vortex Hilbert spaces `H_pq = L²(ℝ³; ℂ)`, `H_j = ℓ²(ℕ^K; ℂ)`, and their tensor
   product `H₁ = H_pq ⊗ H_j ≃ ℓ²(ℕ^K; L²(ℝ³; ℂ))` with pure tensors `singleVortexTensor`.
2. Multi-vortex internal oscillator Hilbert space `H_j^M = ℓ²((ℕ^K)^M; ℂ)`, creation and
   annihilation operators `â^+_k(ℓ)` and `â_k(ℓ)`, canonical commutation relations, and the
   symmetrized occupation number operator `â^+_k(ℓ) â_k(ℓ) + â_k(ℓ) â^+_k(ℓ)`.
3. Multi-vortex external space `H_pq^M = L²((ℝ³)^M; ℂ)`, full `M`-vortex Hilbert space
   `H_M = H_pq^M ⊗ H_j^M`, Fock space `ℌ = ⨁_{M=0}^∞ H_M`, and tensor-product constructors
   `externalTensorProd` and `vortexTensorState`.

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

/-- Single-vortex Hilbert space `H₁ = H_pq ⊗ H_j ≃ ℓ²(ℕ^K; L²(ℝ³; ℂ))`. -/
abbrev SingleVortexHilbert (K : ℕ) : Type :=
  lp (fun _ : ModeOccupations K ↦ ExternalHilbert) 2

/-- Pure tensor state `φ ⊗ ψ` in `SingleVortexHilbert K` built from `φ ∈ ExternalHilbert` and
`ψ ∈ OscillatorHilbert K`. -/
noncomputable def singleVortexTensor {K : ℕ}
    (φ : ExternalHilbert) (ψ : OscillatorHilbert K) : SingleVortexHilbert K :=
  ⟨fun m ↦ ψ m • φ, by
    change Memℓp (fun m : ModeOccupations K ↦ ψ m • φ) 2
    rw [memℓp_gen_iff (by norm_num)]
    have hs : Summable fun m : ModeOccupations K ↦ ‖φ‖ ^ (2 : ℝ) * ‖ψ m‖ ^ (2 : ℝ) :=
      ((lp.memℓp ψ).summable (by norm_num)).mul_left (‖φ‖ ^ (2 : ℝ))
    refine hs.congr fun m ↦ ?_
    simp only [ENNReal.toReal_ofNat]
    rw [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm]⟩

theorem singleVortexTensor_apply {K : ℕ}
    (φ : ExternalHilbert) (ψ : OscillatorHilbert K) (m : ModeOccupations K) :
    singleVortexTensor φ ψ m = ψ m • φ := by
  rw [singleVortexTensor.eq_def]

theorem norm_singleVortexTensor {K : ℕ}
    (φ : ExternalHilbert) (ψ : OscillatorHilbert K) :
    ‖singleVortexTensor φ ψ‖ = ‖φ‖ * ‖ψ‖ := by
  have hsq : ‖singleVortexTensor φ ψ‖ ^ (2 : ENNReal).toReal =
      (‖φ‖ * ‖ψ‖) ^ (2 : ENNReal).toReal := by
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      lp.norm_rpow_eq_tsum (f := singleVortexTensor φ ψ) (by norm_num),
      lp.norm_rpow_eq_tsum (f := ψ) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [singleVortexTensor_apply, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      mul_comm]
  exact (Real.rpow_left_inj (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by norm_num)).mp hsq

theorem inner_singleVortexTensor {K : ℕ}
    (φ₁ φ₂ : ExternalHilbert) (ψ₁ ψ₂ : OscillatorHilbert K) :
    @inner ℂ _ _ (singleVortexTensor φ₁ ψ₁) (singleVortexTensor φ₂ ψ₂) =
      @inner ℂ _ _ φ₁ φ₂ * @inner ℂ _ _ ψ₁ ψ₂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [singleVortexTensor_apply, singleVortexTensor_apply, inner_smul_left, inner_smul_right,
    RCLike.inner_apply]
  ring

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

theorem norm_multiOscBasis (M K : ℕ) (s : MultiModeOccupations M K) :
    ‖multiOscBasis M K s‖ = 1 := by
  rw [multiOscBasis, lp.norm_single (by simp)]
  simp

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

theorem oscAnnihilate_apply_of_memℓp {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (ψ : MultiOscillatorHilbert M K)
    (h : Memℓp (fun t ↦ (Real.sqrt (t ℓ k + 1) : ℂ) * ψ (incOcc ℓ k t)) 2)
    (s : MultiModeOccupations M K) :
    oscAnnihilate ℓ k ψ s = (Real.sqrt (s ℓ k + 1) : ℂ) * ψ (incOcc ℓ k s) := by
  classical
  have h' : Memℓp (annihilateCoeff ℓ k ψ) 2 := h
  simp only [oscAnnihilate, h', ↓reduceDIte]
  rfl

theorem oscAnnihilate_apply_of_not_memℓp {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (ψ : MultiOscillatorHilbert M K)
    (h : ¬Memℓp (fun t ↦ (Real.sqrt (t ℓ k + 1) : ℂ) * ψ (incOcc ℓ k t)) 2)
    (s : MultiModeOccupations M K) :
    oscAnnihilate ℓ k ψ s = 0 := by
  classical
  have h' : ¬Memℓp (annihilateCoeff ℓ k ψ) 2 := h
  simp only [oscAnnihilate, h', ↓reduceDIte, lp.coeFn_zero, Pi.zero_apply]

theorem oscCreate_apply_of_memℓp {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (ψ : MultiOscillatorHilbert M K)
    (h : Memℓp
      (fun t ↦ if t ℓ k = 0 then 0 else (Real.sqrt (t ℓ k) : ℂ) * ψ (decOcc ℓ k t)) 2)
    (s : MultiModeOccupations M K) :
    oscCreate ℓ k ψ s =
      if s ℓ k = 0 then 0 else (Real.sqrt (s ℓ k) : ℂ) * ψ (decOcc ℓ k s) := by
  classical
  have h' : Memℓp (createCoeff ℓ k ψ) 2 := h
  simp only [oscCreate, h', ↓reduceDIte]
  rfl

theorem oscCreate_apply_of_not_memℓp {M K : ℕ} (ℓ : Fin M) (k : Fin K)
    (ψ : MultiOscillatorHilbert M K)
    (h : ¬Memℓp
      (fun t ↦ if t ℓ k = 0 then 0 else (Real.sqrt (t ℓ k) : ℂ) * ψ (decOcc ℓ k t)) 2)
    (s : MultiModeOccupations M K) :
    oscCreate ℓ k ψ s = 0 := by
  classical
  have h' : ¬Memℓp (createCoeff ℓ k ψ) 2 := h
  simp only [oscCreate, h', ↓reduceDIte, lp.coeFn_zero, Pi.zero_apply]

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

/-! ## 3. Multi-Vortex Fock Hilbert Spaces -/

/-- `M`-vortex external spatial Hilbert space `H_pq^M = L²((ℝ³)^M; ℂ)`. -/
abbrev ExternalHilbertM (M : ℕ) : Type :=
  MeasureTheory.Lp ℂ 2
    (MeasureTheory.Measure.pi fun _ : Fin M ↦
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))))

/-- `M`-vortex Hilbert space `H_M = H_pq^M ⊗ H_j^M ≃ ℓ²((ℕ^K)^M; L²((ℝ³)^M; ℂ))`. -/
abbrev MVortexHilbert (M K : ℕ) : Type :=
  lp (fun _ : MultiModeOccupations M K ↦ ExternalHilbertM M) 2

/-- Total vortex-tangle Fock Hilbert space `ℌ = ⨁_{M=0}^∞ H_M`. -/
abbrev VortexFockHilbert (K : ℕ) : Type :=
  lp (fun M : ℕ ↦ MVortexHilbert M K) 2

private lemma memLp_pi_prod : ∀ (M : ℕ) (f : Fin M → EuclideanSpace ℝ (Fin 3) → ℂ),
    (∀ ℓ, MeasureTheory.MemLp (f ℓ) 2 MeasureTheory.volume) →
    MeasureTheory.MemLp (fun p : Fin M → EuclideanSpace ℝ (Fin 3) ↦ ∏ ℓ : Fin M, f ℓ (p ℓ)) 2
      (MeasureTheory.Measure.pi fun _ : Fin M ↦
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))) := by
  intro M f hf
  induction M with
  | zero =>
    have hconst : (fun p : Fin 0 → EuclideanSpace ℝ (Fin 3) ↦
        ∏ ℓ : Fin 0, f ℓ (p ℓ)) = fun _ ↦ (1 : ℂ) := by
      funext p; simp
    rw [hconst]
    exact MeasureTheory.memLp_const (1 : ℂ)
  | succ M ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ EuclideanSpace ℝ (Fin 3)) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (M + 1) ↦
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))) 0
    have hprod :
        (fun p : Fin (M + 1) → EuclideanSpace ℝ (Fin 3) ↦
          ∏ ℓ : Fin (M + 1), f ℓ (p ℓ)) =
          (fun z : EuclideanSpace ℝ (Fin 3) × (Fin M → EuclideanSpace ℝ (Fin 3)) ↦
            f 0 z.1 * ∏ ℓ : Fin M, f ℓ.succ (z.2 ℓ)) ∘ e := by
      funext p
      change ∏ ℓ : Fin (M + 1), f ℓ (p ℓ) = f 0 (p 0) * ∏ ℓ : Fin M, f ℓ.succ (Fin.tail p ℓ)
      exact Fin.prod_univ_succ _
    rw [hprod]
    have hih := ih (fun ℓ ↦ f ℓ.succ) (fun ℓ ↦ hf ℓ.succ)
    have h_ae : MeasureTheory.AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin 3) × (Fin M → EuclideanSpace ℝ (Fin 3)) ↦
          f 0 z.1 * ∏ ℓ : Fin M, f ℓ.succ (z.2 ℓ))
        (MeasureTheory.volume.prod (MeasureTheory.Measure.pi fun _ : Fin M ↦
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))))) :=
      (hf 0).aestronglyMeasurable.comp_fst.mul hih.aestronglyMeasurable.comp_snd
    have hint0 : MeasureTheory.Integrable (fun x ↦ ‖f 0 x‖ ^ 2) MeasureTheory.volume :=
      (MeasureTheory.memLp_two_iff_integrable_sq_norm (hf 0).aestronglyMeasurable).mp (hf 0)
    have hint_tail : MeasureTheory.Integrable
        (fun y : Fin M → EuclideanSpace ℝ (Fin 3) ↦ ‖∏ ℓ : Fin M, f ℓ.succ (y ℓ)‖ ^ 2)
        (MeasureTheory.Measure.pi fun _ : Fin M ↦
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))) :=
      (MeasureTheory.memLp_two_iff_integrable_sq_norm hih.aestronglyMeasurable).mp hih
    have hmem_prod : MeasureTheory.MemLp
        (fun z : EuclideanSpace ℝ (Fin 3) × (Fin M → EuclideanSpace ℝ (Fin 3)) ↦
          f 0 z.1 * ∏ ℓ : Fin M, f ℓ.succ (z.2 ℓ))
        2 (MeasureTheory.volume.prod (MeasureTheory.Measure.pi fun _ : Fin M ↦
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))))) := by
      rw [MeasureTheory.memLp_two_iff_integrable_sq_norm h_ae]
      refine (hint0.mul_prod hint_tail).congr (Filter.Eventually.of_forall fun z ↦ ?_)
      simp [mul_pow]
    exact hmem_prod.comp_measurePreserving hmp

/-- `M`-particle external tensor product `φ₀ ⊗ ⋯ ⊗ φ_{M-1}` in `ExternalHilbertM M`. -/
noncomputable def externalTensorProd {M : ℕ}
    (φ : Fin M → ExternalHilbert) : ExternalHilbertM M :=
  (memLp_pi_prod M (fun ℓ ↦ (φ ℓ : EuclideanSpace ℝ (Fin 3) → ℂ))
    (fun ℓ ↦ MeasureTheory.Lp.memLp (φ ℓ))).toLp
    (fun p ↦ ∏ ℓ : Fin M, (φ ℓ : EuclideanSpace ℝ (Fin 3) → ℂ) (p ℓ))

theorem externalTensorProd_ae {M : ℕ} (φ : Fin M → ExternalHilbert) :
    (externalTensorProd φ : (Fin M → EuclideanSpace ℝ (Fin 3)) → ℂ) =ᵐ[MeasureTheory.Measure.pi
        fun _ : Fin M ↦ (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))]
      fun p ↦ ∏ ℓ : Fin M, (φ ℓ : EuclideanSpace ℝ (Fin 3) → ℂ) (p ℓ) :=
  MeasureTheory.MemLp.coeFn_toLp _

theorem externalTensorProd_apply_ae {M : ℕ} (φ : Fin M → ExternalHilbert) :
    (externalTensorProd φ : (Fin M → EuclideanSpace ℝ (Fin 3)) → ℂ) =ᵐ[MeasureTheory.Measure.pi
        fun _ : Fin M ↦ (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))]
      fun p ↦ ∏ ℓ : Fin M, (φ ℓ : EuclideanSpace ℝ (Fin 3) → ℂ) (p ℓ) :=
  externalTensorProd_ae φ

private lemma lp2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (f : MeasureTheory.Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : α → ℂ) x‖ ^ 2 ∂μ := by
  have hsq : ((‖f‖ : ℂ) ^ 2) = @inner ℂ _ _ f f :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
  have hre_norm : ‖f‖ ^ 2 = (@inner ℂ _ _ f f).re := by
    rw [← Complex.ofReal_pow] at hsq
    exact_mod_cast congrArg Complex.re hsq
  rw [hre_norm, MeasureTheory.L2.inner_def]
  have hre : (∫ x, @inner ℂ ℂ _ ((f : α → ℂ) x) ((f : α → ℂ) x) ∂μ).re =
      ∫ x, RCLike.re (@inner ℂ ℂ _ ((f : α → ℂ) x) ((f : α → ℂ) x)) ∂μ :=
    (Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner f f)).symm
  rw [hre]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp
  norm_cast

theorem norm_externalTensorProd {M : ℕ} (φ : Fin M → ExternalHilbert) :
    ‖externalTensorProd φ‖ = ∏ ℓ : Fin M, ‖φ ℓ‖ := by
  have hsq : ‖externalTensorProd φ‖ ^ 2 = (∏ ℓ : Fin M, ‖φ ℓ‖) ^ 2 := by
    induction M with
    | zero =>
      rw [lp2_norm_sq_eq_integral]
      have hcongr :
          (fun p : Fin 0 → EuclideanSpace ℝ (Fin 3) ↦
            ‖(externalTensorProd φ : _ → ℂ) p‖ ^ 2) =ᵐ[MeasureTheory.Measure.pi fun _ : Fin 0 ↦
              (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))]
            fun _ ↦ (1 : ℝ) := by
        filter_upwards [externalTensorProd_ae φ] with p hp
        simp [hp]
      rw [MeasureTheory.integral_congr_ae hcongr, MeasureTheory.integral_const, smul_eq_mul,
        mul_one, MeasureTheory.Measure.pi_of_empty]
      simp [MeasureTheory.measureReal_def]
    | succ M' ih =>
      let μM := MeasureTheory.Measure.pi fun _ : Fin M' ↦
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
      let μS := MeasureTheory.Measure.pi fun _ : Fin (M' + 1) ↦
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
      have hcongr :
          (fun p : Fin (M' + 1) → EuclideanSpace ℝ (Fin 3) ↦
            ‖(externalTensorProd φ : _ → ℂ) p‖ ^ 2) =ᵐ[μS]
            fun p ↦ ‖∏ ℓ : Fin (M' + 1), (φ ℓ : EuclideanSpace ℝ (Fin 3) → ℂ) (p ℓ)‖ ^ 2 := by
        filter_upwards [externalTensorProd_ae φ] with p hp
        rw [hp]
      rw [lp2_norm_sq_eq_integral, MeasureTheory.integral_congr_ae hcongr]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M' + 1) ↦ EuclideanSpace ℝ (Fin 3)) 0
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (M' + 1) ↦
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))) 0
      have hcomp :
          (fun p : Fin (M' + 1) → EuclideanSpace ℝ (Fin 3) ↦
            ‖∏ ℓ : Fin (M' + 1), (φ ℓ : EuclideanSpace ℝ (Fin 3) → ℂ) (p ℓ)‖ ^ 2) =
            fun p ↦
              ‖(φ 0 : EuclideanSpace ℝ (Fin 3) → ℂ) (e p).1‖ ^ 2 *
                ‖∏ ℓ : Fin M', (φ ℓ.succ : EuclideanSpace ℝ (Fin 3) → ℂ) ((e p).2 ℓ)‖ ^ 2 := by
        funext p
        change ‖∏ ℓ : Fin (M' + 1), (φ ℓ : _ → ℂ) (p ℓ)‖ ^ 2 =
          ‖(φ 0 : _ → ℂ) (p 0)‖ ^ 2 * ‖∏ ℓ : Fin M', (φ ℓ.succ : _ → ℂ) (Fin.tail p ℓ)‖ ^ 2
        rw [Fin.prod_univ_succ, norm_mul, mul_pow]
        rfl
      rw [hcomp, hmp.integral_comp' (g := fun z : EuclideanSpace ℝ (Fin 3) ×
          (Fin M' → EuclideanSpace ℝ (Fin 3)) ↦
            ‖(φ 0 : EuclideanSpace ℝ (Fin 3) → ℂ) z.1‖ ^ 2 *
              ‖∏ ℓ : Fin M', (φ ℓ.succ : EuclideanSpace ℝ (Fin 3) → ℂ) (z.2 ℓ)‖ ^ 2),
        MeasureTheory.integral_prod_mul
          (f := fun x : EuclideanSpace ℝ (Fin 3) ↦
            ‖(φ 0 : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ^ 2)
          (g := fun y : Fin M' → EuclideanSpace ℝ (Fin 3) ↦
            ‖∏ ℓ : Fin M', (φ ℓ.succ : EuclideanSpace ℝ (Fin 3) → ℂ) (y ℓ)‖ ^ 2)]
      have h0 : (∫ x : EuclideanSpace ℝ (Fin 3),
          ‖(φ 0 : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ^ 2 ∂MeasureTheory.volume) = ‖φ 0‖ ^ 2 :=
        (lp2_norm_sq_eq_integral (φ 0)).symm
      have htail_congr :
          (fun y : Fin M' → EuclideanSpace ℝ (Fin 3) ↦
            ‖∏ ℓ : Fin M', (φ ℓ.succ : EuclideanSpace ℝ (Fin 3) → ℂ) (y ℓ)‖ ^ 2) =ᵐ[μM]
            fun y ↦ ‖(externalTensorProd (fun ℓ ↦ φ ℓ.succ) : _ → ℂ) y‖ ^ 2 := by
        filter_upwards [externalTensorProd_ae (fun ℓ ↦ φ ℓ.succ)] with y hy
        rw [hy]
      have htail :
          (∫ y : Fin M' → EuclideanSpace ℝ (Fin 3),
            ‖∏ ℓ : Fin M', (φ ℓ.succ : EuclideanSpace ℝ (Fin 3) → ℂ) (y ℓ)‖ ^ 2 ∂μM) =
            (∏ ℓ : Fin M', ‖φ ℓ.succ‖) ^ 2 := by
        rw [MeasureTheory.integral_congr_ae htail_congr, ← lp2_norm_sq_eq_integral,
          ih (fun ℓ ↦ φ ℓ.succ)]
      rw [h0, htail, ← mul_pow, Fin.prod_univ_succ]
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun ℓ _ ↦ norm_nonneg _)).mp hsq

/-- Pure tensor state `Φ ⊗ ψ` in `MVortexHilbert M K` from `Φ ∈ ExternalHilbertM M` and
`ψ ∈ MultiOscillatorHilbert M K`. -/
noncomputable def vortexTensorState {M K : ℕ}
    (Φ : ExternalHilbertM M) (ψ : MultiOscillatorHilbert M K) : MVortexHilbert M K :=
  ⟨fun n ↦ ψ n • Φ, by
    change Memℓp (fun n : MultiModeOccupations M K ↦ ψ n • Φ) 2
    rw [memℓp_gen_iff (by norm_num)]
    have hs : Summable fun n : MultiModeOccupations M K ↦ ‖Φ‖ ^ (2 : ℝ) * ‖ψ n‖ ^ (2 : ℝ) :=
      ((lp.memℓp ψ).summable (by norm_num)).mul_left (‖Φ‖ ^ (2 : ℝ))
    refine hs.congr fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat]
    rw [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm]⟩

theorem vortexTensorState_apply {M K : ℕ}
    (Φ : ExternalHilbertM M) (ψ : MultiOscillatorHilbert M K) (n : MultiModeOccupations M K) :
    vortexTensorState Φ ψ n = ψ n • Φ := by
  rw [vortexTensorState.eq_def]

theorem norm_vortexTensorState {M K : ℕ}
    (Φ : ExternalHilbertM M) (ψ : MultiOscillatorHilbert M K) :
    ‖vortexTensorState Φ ψ‖ = ‖Φ‖ * ‖ψ‖ := by
  have hsq : ‖vortexTensorState Φ ψ‖ ^ (2 : ENNReal).toReal =
      (‖Φ‖ * ‖ψ‖) ^ (2 : ENNReal).toReal := by
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      lp.norm_rpow_eq_tsum (f := vortexTensorState Φ ψ) (by norm_num),
      lp.norm_rpow_eq_tsum (f := ψ) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [vortexTensorState_apply, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      mul_comm]
  exact (Real.rpow_left_inj (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by norm_num)).mp hsq

end Papers.arxiv_2406_01325

end
