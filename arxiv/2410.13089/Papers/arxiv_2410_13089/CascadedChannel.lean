module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems",
   arXiv:2410.13089 (v1), https://arxiv.org/abs/2410.13089v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13089.Defs

import Papers.arxiv_2410_13089.MultiportCircuit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scattering-Parameter Channel Model, Diagonal Realization, and Concrete Witness

This module proves the scattering-matrix channel equivalence (Equations (14)–(18)) of Section III
of Matteo Nerini, Gabriele Gradoni, and Bruno Clerckx, *"Physics-Compliant Modeling and Scaling Laws
of Multi-RIS Aided Systems"*, `arXiv:2410.13089v1`, establishes the lossless reactive diagonal
impedance realization of diagonal unit-modulus scattering matrices, and constructs a concrete
non-degenerate `L = 2`, `N_I = 2`, `Z₀ = 50` multi-RIS witness under standard Lean axioms.

## Main declarations

* `inv_risImpedance_add_ref_eq`, `channelOfImpedance_eq_physicsCompliantChannel`,
  `rxVoltage_eq_physicsCompliantChannel`, `physicsCompliantChannel_eq_widelyUsedChannel_sub`,
  `channelOfImpedance_eq_widelyUsedChannel_sub`: Cayley resolvent substitution, equivalence
  between the impedance-domain channel and `physicsCompliantChannel`, end-to-end circuit theorem,
  and structural-scattering relation with `widelyUsedChannel`.
* `diagonalImpedanceOfUnitScattering`, `isUnit_diagonalImpedanceOfUnitScattering_add_ref`,
  `scatteringMatrix_diagonalImpedanceOfUnitScattering`,
  `conjTranspose_diagonalImpedanceOfUnitScattering`: lossless reactive diagonal impedance
  realization of arbitrary non-open-circuit unit-modulus diagonal scattering matrices.
* `witnessNetwork`, `witnessZI`, `witness_multiport_assumptions`, `witness_channel_eq`,
  `witness_channel_ne_zero`, `witness_ne_widelyUsedChannel`: concrete non-degenerate `L = 2`,
  `N_I = 2`, `Z₀ = 50` lossless reactive multi-RIS witness separating the physics-compliant and
  widely used models.

## Source correspondence

* `main.tex`, Section III, Eqs. (14)–(18) (lines 279–309):
  `inv_risImpedance_add_ref_eq`,
  `channelOfImpedance_eq_physicsCompliantChannel`, `rxVoltage_eq_physicsCompliantChannel`,
  `physicsCompliantChannel_eq_widelyUsedChannel_sub`, `channelOfImpedance_eq_widelyUsedChannel_sub`.

## Formalization Notes

None in the scope of this module (see `README.md#formalization-notes` for Section IV-A).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_13089

/-! ### 1. Scattering Matrix Substitution and Physics-Compliant Channel Model -/

section ScatteringChannelModel

/-- Resolvent identity `(Z_I + Z₀ • 1)⁻¹ = -(2 * Z₀)⁻¹ • (Θ - 1)` expressing the inverse
shifted RIS impedance in terms of its scattering matrix `Θ = scatteringMatrix Z_I Z₀`. -/
theorem inv_risImpedance_add_ref_eq {N_I : ℕ}
    (ZI : Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ)
    (hUnit : IsUnit (ZI + Z₀ • 1)) (hZ₀ : Z₀ ≠ 0) :
    (ZI + Z₀ • 1)⁻¹ = -(2 * Z₀)⁻¹ • (scatteringMatrix ZI Z₀ - 1) := by
  rw [scatteringMatrix_def]
  exact Matrix.inv_add_smul_one_eq_cayleyTransform ZI Z₀ hUnit
    (mul_ne_zero two_ne_zero hZ₀).isUnit

private lemma list_ofFn_smul_prod {N_I : ℕ} (a : ℂ) :
    ∀ {m : ℕ} (f : Fin m → Matrix (Fin N_I) (Fin N_I) ℂ),
      (List.ofFn fun k : Fin m ↦ a • f k).prod = a ^ m • (List.ofFn f).prod
  | 0, _ => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, list_ofFn_smul_prod a (fun k ↦ f k.succ),
      List.ofFn_succ, List.prod_cons, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']

/-- Under single-hop blocking, unilateral, nearest-neighbor, and matched uncoupled RIS conditions
with `Z₀ ≠ 0` and invertible `Z_{I,ℓ} + Z₀ • 1`, `channelOfImpedance` equals
`physicsCompliantChannel` evaluated at the normalized channel blocks and RIS scattering matrices. -/
theorem channelOfImpedance_eq_physicsCompliantChannel {m N_I : ℕ}
    (net : MultiportNetwork (m + 1) N_I)
    (ZI : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ)
    (hBlock : IsSingleHopBlocked net) (hUniRIS : IsUnilateralRIS net)
    (hNN : IsNearestNeighborRIS net) (hMatchRIS : IsMatchedUncoupledRIS net Z₀)
    (hZ₀ : Z₀ ≠ 0) (hUnit : ∀ ℓ, IsUnit (ZI ℓ + Z₀ • 1)) :
    channelOfImpedance net ZI Z₀ =
      physicsCompliantChannel (normalizedRisToRx net Z₀) (normalizedTxToRis net Z₀)
        (normalizedInterRis net Z₀) (fun ℓ ↦ scatteringMatrix (ZI ℓ) Z₀) := by
  let c : ℂ := (2 * Z₀)⁻¹
  let Θ : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ := fun ℓ ↦ scatteringMatrix (ZI ℓ) Z₀
  let core : Matrix Unit Unit ℂ :=
    net.risToRxBlock (Fin.last m) * (Θ (Fin.last m) - 1) *
      (List.ofFn fun k : Fin m ↦
        net.risSubBlock ⟨m - k, by omega⟩ ⟨m - k - 1, by omega⟩ *
          (Θ ⟨m - k - 1, by omega⟩ - 1)).prod *
      net.txToRisBlock 0
  have hL :
      channelOfImpedance net ZI Z₀ =
        (-((-1 : ℂ) ^ m * c) * (-c) * (-c) ^ m) * core () () := by
    rw [channelOfImpedance_eq_impedanceProduct net ZI Z₀ hBlock hUniRIS hNN hMatchRIS hUnit]
    have hinv_last : (ZI (Fin.last m) + Z₀ • 1)⁻¹ = (-c) • (Θ (Fin.last m) - 1) := by
      simpa [c, Θ, neg_smul] using inv_risImpedance_add_ref_eq (ZI (Fin.last m)) Z₀ (hUnit _) hZ₀
    have hinv_k : ∀ k : Fin m,
        net.risSubBlock ⟨m - k, by omega⟩ ⟨m - k - 1, by omega⟩ *
          (ZI ⟨m - k - 1, by omega⟩ + Z₀ • 1)⁻¹ =
        (-c) • (net.risSubBlock ⟨m - k, by omega⟩ ⟨m - k - 1, by omega⟩ *
          (Θ ⟨m - k - 1, by omega⟩ - 1)) := by
      intro k
      have hk : (ZI ⟨m - k - 1, by omega⟩ + Z₀ • 1)⁻¹ =
          (-c) • (Θ ⟨m - k - 1, by omega⟩ - 1) := by
        simpa [c, Θ, neg_smul] using
          inv_risImpedance_add_ref_eq (ZI ⟨m - k - 1, by omega⟩) Z₀ (hUnit _) hZ₀
      rw [hk, Matrix.mul_smul]
    rw [hinv_last]
    have hlist :
        (List.ofFn fun k : Fin m ↦
          net.risSubBlock ⟨m - k, by omega⟩ ⟨m - k - 1, by omega⟩ *
            (ZI ⟨m - k - 1, by omega⟩ + Z₀ • 1)⁻¹) =
        List.ofFn fun k : Fin m ↦
          (-c) • (net.risSubBlock ⟨m - k, by omega⟩ ⟨m - k - 1, by omega⟩ *
            (Θ ⟨m - k - 1, by omega⟩ - 1)) := by
      congr 1
      funext k
      exact hinv_k k
    rw [hlist, list_ofFn_smul_prod (-c)]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, core, c,
      div_eq_mul_inv]
    ring
  have hR :
      physicsCompliantChannel (normalizedRisToRx net Z₀) (normalizedTxToRis net Z₀)
        (normalizedInterRis net Z₀) Θ =
        (c * c ^ m * c) * core () () := by
    rw [physicsCompliantChannel_def]
    have hlist :
        (List.ofFn fun k : Fin m ↦
          normalizedInterRis net Z₀ k * (Θ ⟨m - k - 1, by omega⟩ - 1)) =
        List.ofFn fun k : Fin m ↦
          c • (net.risSubBlock ⟨m - k, by omega⟩ ⟨m - k - 1, by omega⟩ *
            (Θ ⟨m - k - 1, by omega⟩ - 1)) := by
      congr 1
      funext k
      rw [normalizedInterRis_def, Matrix.smul_mul]
    rw [normalizedRisToRx_def, normalizedTxToRis_def, hlist, list_ofFn_smul_prod c]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, core]
    ring
  rw [hL, hR]
  congr 1
  rw [neg_pow c m]
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow]
    simp
  calc
    -((-1 : ℂ) ^ m * c) * (-c) * ((-1 : ℂ) ^ m * c ^ m)
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (c * c ^ m * c) := by ring
    _ = c * c ^ m * c := by rw [hsign, one_mul]

/-- End-to-end circuit-to-scattering theorem: on any solution of Ohm's law with RIS and receiver
terminations under all six multiport assumptions, `Z₀ ≠ 0`, and invertible `Z_{I,ℓ} + Z₀ • 1`,
`v_R = physicsCompliantChannel ... * v_T`. -/
theorem rxVoltage_eq_physicsCompliantChannel {m N_I : ℕ}
    (net : MultiportNetwork (m + 1) N_I)
    (ZI : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ)
    (v i : PortIdx (m + 1) N_I → ℂ)
    (hOhm : net.toMatrix *ᵥ i = v)
    (hRIS : (fun p ↦ v (Sum.inr (Sum.inl p))) =
      -(risBlockDiagonal ZI) *ᵥ (fun p ↦ i (Sum.inr (Sum.inl p))))
    (hRx : v (Sum.inr (Sum.inr ())) = -Z₀ * i (Sum.inr (Sum.inr ())))
    (hUni : IsUnilateralTxRx net) (hMatch : IsMatchedTxRx net Z₀)
    (hBlock : IsSingleHopBlocked net) (hUniRIS : IsUnilateralRIS net)
    (hNN : IsNearestNeighborRIS net) (hMatchRIS : IsMatchedUncoupledRIS net Z₀)
    (hZ₀ : Z₀ ≠ 0) (hUnit : ∀ ℓ, IsUnit (ZI ℓ + Z₀ • 1)) :
    v (Sum.inr (Sum.inr ())) =
      physicsCompliantChannel (normalizedRisToRx net Z₀) (normalizedTxToRis net Z₀)
        (normalizedInterRis net Z₀) (fun ℓ ↦ scatteringMatrix (ZI ℓ) Z₀) *
        v (Sum.inl ()) := by
  have hUnitSum : IsUnit (risBlockDiagonal ZI + net.ZII) := by
    rw [risSumImpedance_eq_blockLowerBidiagonal net ZI Z₀ hUniRIS hNN hMatchRIS]
    exact Matrix.isUnit_blockLowerBidiagonal_of_isUnit _ _ hUnit
  rw [channel_eq_of_circuit net ZI Z₀ v i hOhm hRIS hRx hUni hMatch hZ₀ hUnitSum,
    channelOfImpedance_eq_physicsCompliantChannel net ZI Z₀ hBlock hUniRIS hNN hMatchRIS hZ₀ hUnit]

/-- Structural scattering correspondence: `physicsCompliantChannel` equals `widelyUsedChannel`
with each RIS scattering matrix `Θ ℓ` replaced by `Θ ℓ - 1`. -/
theorem physicsCompliantChannel_eq_widelyUsedChannel_sub {m N_I : ℕ}
    (hRL : Matrix Unit (Fin N_I) ℂ)
    (hIT : Matrix (Fin N_I) Unit ℂ)
    (HInter : Fin m → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ) :
    physicsCompliantChannel hRL hIT HInter Θ =
      widelyUsedChannel hRL hIT HInter (fun ℓ ↦ Θ ℓ - 1) := by
  rw [physicsCompliantChannel_def, widelyUsedChannel_def]

/-- Under single-hop blocking and unilateral, nearest-neighbor, matched uncoupled RIS conditions,
`channelOfImpedance` equals `widelyUsedChannel` evaluated at `scatteringMatrix (ZI ℓ) Z₀ - 1`. -/
theorem channelOfImpedance_eq_widelyUsedChannel_sub {m N_I : ℕ}
    (net : MultiportNetwork (m + 1) N_I)
    (ZI : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ)
    (hBlock : IsSingleHopBlocked net) (hUniRIS : IsUnilateralRIS net)
    (hNN : IsNearestNeighborRIS net) (hMatchRIS : IsMatchedUncoupledRIS net Z₀)
    (hZ₀ : Z₀ ≠ 0) (hUnit : ∀ ℓ, IsUnit (ZI ℓ + Z₀ • 1)) :
    channelOfImpedance net ZI Z₀ =
      widelyUsedChannel (normalizedRisToRx net Z₀) (normalizedTxToRis net Z₀)
        (normalizedInterRis net Z₀) (fun ℓ ↦ scatteringMatrix (ZI ℓ) Z₀ - 1) := by
  rw [channelOfImpedance_eq_physicsCompliantChannel net ZI Z₀ hBlock hUniRIS hNN hMatchRIS
    hZ₀ hUnit, physicsCompliantChannel_eq_widelyUsedChannel_sub]

/-! ### 2. Lossless Reactive Diagonal Impedance Realization of Diagonal Scattering Matrices -/

/-- Inverse Cayley diagonal RIS impedance `diag(Z₀ * (1 + s n) / (1 - s n))` realizing a diagonal
scattering matrix `diag(s)` whenever `s n ≠ 1`. -/
noncomputable def diagonalImpedanceOfUnitScattering {N_I : ℕ}
    (s : Fin N_I → ℂ) (Z₀ : ℂ) : Matrix (Fin N_I) (Fin N_I) ℂ :=
  Matrix.diagonal fun n ↦ Z₀ * (1 + s n) / (1 - s n)

theorem diagonalImpedanceOfUnitScattering_def {N_I : ℕ}
    (s : Fin N_I → ℂ) (Z₀ : ℂ) :
    diagonalImpedanceOfUnitScattering s Z₀ =
      Matrix.diagonal fun n ↦ Z₀ * (1 + s n) / (1 - s n) := by
  rfl

/-- For `Z₀ ≠ 0` and `∀ n, s n ≠ 1`, `diagonalImpedanceOfUnitScattering s Z₀ + Z₀ • 1` is an
invertible diagonal matrix. -/
theorem isUnit_diagonalImpedanceOfUnitScattering_add_ref {N_I : ℕ}
    (s : Fin N_I → ℂ) (Z₀ : ℂ) (hZ₀ : Z₀ ≠ 0) (hs : ∀ n, s n ≠ 1) :
    IsUnit (diagonalImpedanceOfUnitScattering s Z₀ + Z₀ • 1) := by
  have hsum :
      diagonalImpedanceOfUnitScattering s Z₀ + Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ) =
        Matrix.diagonal fun n ↦ 2 * Z₀ / (1 - s n) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have h1 : 1 - s i ≠ 0 := sub_ne_zero.mpr (hs i).symm
      simp only [diagonalImpedanceOfUnitScattering_def, Matrix.add_apply, Matrix.diagonal_apply_eq,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      field_simp [h1]
      ring
    · simp [diagonalImpedanceOfUnitScattering_def, hij]
  rw [hsum, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  intro n _
  exact div_ne_zero (mul_ne_zero two_ne_zero hZ₀) (sub_ne_zero.mpr (hs n).symm)

/-- The scattering matrix of `diagonalImpedanceOfUnitScattering s Z₀` at reference impedance
`Z₀ ≠ 0` is `Matrix.diagonal s` whenever `∀ n, s n ≠ 1`. -/
theorem scatteringMatrix_diagonalImpedanceOfUnitScattering {N_I : ℕ}
    (s : Fin N_I → ℂ) (Z₀ : ℂ) (hZ₀ : Z₀ ≠ 0) (hs : ∀ n, s n ≠ 1) :
    scatteringMatrix (diagonalImpedanceOfUnitScattering s Z₀) Z₀ = Matrix.diagonal s := by
  have hsum :
      diagonalImpedanceOfUnitScattering s Z₀ + Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ) =
        Matrix.diagonal fun n ↦ 2 * Z₀ / (1 - s n) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have h1 : 1 - s i ≠ 0 := sub_ne_zero.mpr (hs i).symm
      simp only [diagonalImpedanceOfUnitScattering_def, Matrix.add_apply, Matrix.diagonal_apply_eq,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      field_simp [h1]
      ring
    · simp [diagonalImpedanceOfUnitScattering_def, hij]
  have hdiff :
      diagonalImpedanceOfUnitScattering s Z₀ - Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ) =
        Matrix.diagonal fun n ↦ 2 * Z₀ * s n / (1 - s n) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have h1 : 1 - s i ≠ 0 := sub_ne_zero.mpr (hs i).symm
      simp only [diagonalImpedanceOfUnitScattering_def, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      field_simp [h1]
      ring
    · simp [diagonalImpedanceOfUnitScattering_def, hij]
  have hinv :
      (Matrix.diagonal fun n ↦ 2 * Z₀ / (1 - s n))⁻¹ =
        Matrix.diagonal fun n ↦ (1 - s n) / (2 * Z₀) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have h1 : 1 - s i ≠ 0 := sub_ne_zero.mpr (hs i).symm
      have h2 : 2 * Z₀ ≠ 0 := mul_ne_zero two_ne_zero hZ₀
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      field_simp [h1, h2]
    · simp [hij]
  rw [scatteringMatrix_def, Matrix.cayleyTransform_def, hsum, hdiff, hinv,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext n
  have h1 : 1 - s n ≠ 0 := sub_ne_zero.mpr (hs n).symm
  have h2 : 2 * Z₀ ≠ 0 := mul_ne_zero two_ne_zero hZ₀
  field_simp [h1, h2]

/-- When `Z₀` is real (`star Z₀ = Z₀`) and every reflection coefficient has unit modulus
(`star (s n) * s n = 1`) with `s n ≠ 1`, `diagonalImpedanceOfUnitScattering s Z₀` is
skew-Hermitian (`Z_Iᴴ = -Z_I`), i.e., lossless reactive. -/
theorem conjTranspose_diagonalImpedanceOfUnitScattering {N_I : ℕ}
    (s : Fin N_I → ℂ) (Z₀ : ℂ) (hZ₀ : star Z₀ = Z₀)
    (hunit : ∀ n, star (s n) * s n = 1) (hs : ∀ n, s n ≠ 1) :
    (diagonalImpedanceOfUnitScattering s Z₀)ᴴ = -diagonalImpedanceOfUnitScattering s Z₀ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonalImpedanceOfUnitScattering_def, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply_eq, Matrix.neg_apply, star_div₀, star_mul', star_add, star_sub,
      star_one, hZ₀]
    have h1 : 1 - s i ≠ 0 := sub_ne_zero.mpr (hs i).symm
    have h1s : 1 - star (s i) ≠ 0 := by
      intro h0
      have hbar : star (s i) = 1 := (sub_eq_zero.mp h0).symm
      have hsi : s i = 1 := by simpa [hbar] using hunit i
      exact hs i hsi
    field_simp [h1, h1s]
    linear_combination -2 * Z₀ * hunit i
  · simp [diagonalImpedanceOfUnitScattering_def, hij, Ne.symm hij]

end ScatteringChannelModel

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witness (`L = 2, N_I = 2, Z₀ = 50`) -/

section ConcreteWitness

/-- Concrete `2`-RIS, `2`-element-per-RIS multiport network matched to `Z₀ = 50`, with active
transmitter-to-RIS-1 link, upper-triangular full-rank RIS-1-to-RIS-2 transmission, and active
RIS-2-to-receiver link. -/
def witnessNetwork : MultiportNetwork 2 2 where
  zTT := 50
  zTI := 0
  zTR := 0
  zIT := Matrix.of fun p _ ↦ if p.1 = 0 then 100 else 0
  ZII := Matrix.of fun p q ↦
    if p.1 = q.1 then (if p.2 = q.2 then 50 else 0)
    else if p.1 = 1 ∧ q.1 = 0 then (if p.2 = 0 ∨ q.2 = 1 then 100 else 0)
    else 0
  zIR := 0
  zRT := 0
  zRI := Matrix.of fun _ q ↦ if q.1 = 1 then 100 else 0
  zRR := 50

/-- Concrete lossless reactive RIS impedance matrices `Z_{I,0} = diag(50j, 50j)` and
`Z_{I,1} = diag(50j, -50j)` for `L = 2`, `N_I = 2`. -/
def witnessZI : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => Matrix.of fun a b ↦ if a = b then 50 * Complex.I else 0
  | ⟨1, _⟩ => Matrix.of fun a b ↦
      if a = b then (if a = 0 then 50 * Complex.I else -(50 * Complex.I)) else 0

theorem witnessNetwork_def :
    witnessNetwork =
      { zTT := 50
        zTI := 0
        zTR := 0
        zIT := Matrix.of fun p _ ↦ if p.1 = 0 then 100 else 0
        ZII := Matrix.of fun p q ↦
          if p.1 = q.1 then (if p.2 = q.2 then 50 else 0)
          else if p.1 = 1 ∧ q.1 = 0 then (if p.2 = 0 ∨ q.2 = 1 then 100 else 0)
          else 0
        zIR := 0
        zRT := 0
        zRI := Matrix.of fun _ q ↦ if q.1 = 1 then 100 else 0
        zRR := 50 } := by rfl

theorem witnessZI_def (ℓ : Fin 2) :
    witnessZI ℓ =
      if ℓ = 0 then Matrix.of fun a b ↦ if a = b then 50 * Complex.I else 0
      else Matrix.of fun a b ↦
        if a = b then (if a = 0 then 50 * Complex.I else -(50 * Complex.I)) else 0 := by
  fin_cases ℓ <;> rfl

/-- Joint satisfaction of all six multiport assumptions and invertibility of `Z_{I,ℓ} + 50 • 1`
on `witnessNetwork` and `witnessZI`. -/
theorem witness_multiport_assumptions :
    IsUnilateralTxRx witnessNetwork ∧
    IsMatchedTxRx witnessNetwork 50 ∧
    IsSingleHopBlocked witnessNetwork ∧
    IsUnilateralRIS witnessNetwork ∧
    IsNearestNeighborRIS witnessNetwork ∧
    IsMatchedUncoupledRIS witnessNetwork 50 ∧
    (∀ ℓ : Fin 2, IsUnit (witnessZI ℓ + (50 : ℂ) • 1)) := by
  simp only [isUnilateralTxRx_iff, isMatchedTxRx_iff, isSingleHopBlocked_iff,
    isUnilateralRIS_iff, isNearestNeighborRIS_iff, isMatchedUncoupledRIS_iff]
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, rfl⟩
    · intro ℓ hℓ
      fin_cases ℓ
      · exact False.elim (hℓ rfl)
      · ext n u
        simp [witnessNetwork]
    · intro ℓ hℓ
      fin_cases ℓ
      · ext u n
        simp [witnessNetwork]
      · exact False.elim (hℓ rfl)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij
    · omega
    · ext a b
      simp [witnessNetwork]
    · omega
    · omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> omega
  · intro ℓ
    fin_cases ℓ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [witnessNetwork]
  · intro ℓ
    rw [Matrix.isUnit_iff_isUnit_det]
    fin_cases ℓ
    · dsimp
      have hdet : (witnessZI 0 + (50 : ℂ) • 1).det = (50 + 50 * Complex.I) ^ 2 := by
        simp [witnessZI, Matrix.det_fin_two]
        ring
      rw [hdet]
      refine IsUnit.pow 2 (Ne.isUnit ?_)
      intro h0
      have him := congrArg Complex.im h0
      norm_num at him
    · dsimp
      have hdet : (witnessZI 1 + (50 : ℂ) • 1).det = 5000 := by
        simp [witnessZI, Matrix.det_fin_two]
        ring_nf
        rw [Complex.I_sq]
        norm_num
      rw [hdet]
      norm_num

private lemma matrix_inv_eq_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hUnit : IsUnit A) (hMul : A * B = 1) :
    A⁻¹ = B := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hUnit
  calc
    A⁻¹ = A⁻¹ * (A * B) := by rw [hMul, mul_one]
    _ = (A⁻¹ * A) * B := by rw [Matrix.mul_assoc]
    _ = B := by rw [Matrix.nonsing_inv_mul A hdet, one_mul]

private lemma witness_scattering_0 :
    scatteringMatrix (witnessZI 0) 50 = Complex.I • 1 := by
  have hunit := witness_multiport_assumptions.2.2.2.2.2.2 0
  let inv0 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun a b ↦ if a = b then (1 - Complex.I) / 100 else 0
  have hinv : (witnessZI 0 + (50 : ℂ) • 1)⁻¹ = inv0 := by
    refine matrix_inv_eq_of_mul_eq_one hunit ?_
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [witnessZI, inv0, Matrix.mul_apply]
    all_goals ring_nf; rw [Complex.I_sq]; norm_num
  rw [scatteringMatrix_def, Matrix.cayleyTransform_def, hinv]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [witnessZI, inv0, Matrix.mul_apply]
  all_goals ring_nf; rw [Complex.I_sq]; norm_num

private lemma witness_scattering_1 :
    scatteringMatrix (witnessZI 1) 50 =
      Matrix.of fun a b ↦ if a = b then (if a = 0 then Complex.I else -Complex.I) else 0 := by
  have hunit := witness_multiport_assumptions.2.2.2.2.2.2 1
  let inv1 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun a b ↦
      if a = b then (if a = 0 then (1 - Complex.I) / 100 else (1 + Complex.I) / 100) else 0
  have hinv : (witnessZI 1 + (50 : ℂ) • 1)⁻¹ = inv1 := by
    refine matrix_inv_eq_of_mul_eq_one hunit ?_
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [witnessZI, inv1, Matrix.mul_apply]
    all_goals ring_nf; rw [Complex.I_sq]; norm_num
  rw [scatteringMatrix_def, Matrix.cayleyTransform_def, hinv]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [witnessZI, inv1, Matrix.mul_apply]
  all_goals ring_nf; rw [Complex.I_sq]; ring

/-- Exact evaluation of `channelOfImpedance` and `physicsCompliantChannel` on the `L = 2`,
`N_I = 2`, `Z₀ = 50` witness, yielding `2 - 4 * Complex.I`. -/
theorem witness_channel_eq :
    channelOfImpedance witnessNetwork witnessZI 50 =
      physicsCompliantChannel (normalizedRisToRx witnessNetwork 50)
        (normalizedTxToRis witnessNetwork 50) (normalizedInterRis witnessNetwork 50)
        (fun ℓ ↦ scatteringMatrix (witnessZI ℓ) 50) ∧
    channelOfImpedance witnessNetwork witnessZI 50 = 2 - 4 * Complex.I := by
  rcases witness_multiport_assumptions with ⟨_, _, h3, h4, h5, h6, h7⟩
  have hZ₀ : (50 : ℂ) ≠ 0 := by norm_num
  have hmain := channelOfImpedance_eq_physicsCompliantChannel witnessNetwork witnessZI 50
    h3 h4 h5 h6 hZ₀ h7
  refine ⟨hmain, ?_⟩
  rw [hmain, physicsCompliantChannel_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, Matrix.mul_one]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.reduceSub, Fin.last]
  have hΘ0 : scatteringMatrix (witnessZI ⟨0, by omega⟩) 50 = Complex.I • 1 := witness_scattering_0
  have hΘ1 : scatteringMatrix (witnessZI ⟨1, by omega⟩) 50 =
      Matrix.of fun a b ↦ if a = b then (if a = 0 then Complex.I else -Complex.I) else 0 :=
    witness_scattering_1
  rw [hΘ0, hΘ1]
  simp only [normalizedRisToRx_def, normalizedTxToRis_def, normalizedInterRis_def,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    MultiportNetwork.risToRxBlock_apply, MultiportNetwork.txToRisBlock_apply,
    MultiportNetwork.risSubBlock_apply, witnessNetwork, Fin.sum_univ_two]
  norm_num
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Non-degeneracy of the `L = 2, N_I = 2, Z₀ = 50` witness: the resulting channel gain is
nonzero. -/
theorem witness_channel_ne_zero :
    channelOfImpedance witnessNetwork witnessZI 50 ≠ 0 := by
  rw [witness_channel_eq.2]
  intro h0
  have hre := congrArg Complex.re h0
  norm_num at hre

/-- Structural scattering separation on the `L = 2, N_I = 2, Z₀ = 50` witness: the
physics-compliant channel (`2 - 4 * Complex.I`) differs from the widely used model (`-1`). -/
theorem witness_ne_widelyUsedChannel :
    channelOfImpedance witnessNetwork witnessZI 50 ≠
      widelyUsedChannel (normalizedRisToRx witnessNetwork 50)
        (normalizedTxToRis witnessNetwork 50) (normalizedInterRis witnessNetwork 50)
        (fun ℓ ↦ scatteringMatrix (witnessZI ℓ) 50) := by
  rw [witness_channel_eq.2, widelyUsedChannel_def, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, Matrix.mul_one]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.reduceSub, Fin.last]
  have hΘ0 : scatteringMatrix (witnessZI ⟨0, by omega⟩) 50 = Complex.I • 1 := witness_scattering_0
  have hΘ1 : scatteringMatrix (witnessZI ⟨1, by omega⟩) 50 =
      Matrix.of fun a b ↦ if a = b then (if a = 0 then Complex.I else -Complex.I) else 0 :=
    witness_scattering_1
  rw [hΘ0, hΘ1]
  simp only [normalizedRisToRx_def, normalizedTxToRis_def, normalizedInterRis_def,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    MultiportNetwork.risToRxBlock_apply, MultiportNetwork.txToRisBlock_apply,
    MultiportNetwork.risSubBlock_apply, witnessNetwork, Fin.sum_univ_two]
  norm_num
  intro heq
  have him := congrArg Complex.im heq
  norm_num at him

end ConcreteWitness

end Papers.arxiv_2410_13089
