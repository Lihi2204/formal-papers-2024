module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Buchała, "Unitarily equivalent
   bilateral weighted shifts with operator weights", arXiv:2402.08770,
   https://arxiv.org/abs/2402.08770, DOI: https://doi.org/10.7494/OpMath.2024.44.5.651. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08770.Preliminaries

/-!
# Basic Properties, Intertwining, and Polar Decomposition of Bilateral Shifts

This module develops weight products `posProd`, matrix representations and moduli of powers of
bilateral weighted shifts and their adjoints, matrix-entry intertwining characterizations for
operators intertwining two bilateral weighted shifts, and the polar decomposition of a bilateral
weighted shift on `ℓ²(ℤ, H)`.

## Main declarations

* `posProd`: ordered finite operator weight product `S_{j+n} ⋯ S_{j+1}` for `j : ℤ` and `n : ℕ`,
  with uniform boundedness, quasi-invertibility, strict positivity (under commutativity), and
  modulus factorization for doubly commuting families.
* `bilateralShift_pow_apply`, `bilateralShift_pow_single`, `matrixEntry_bilateralShift_pow`,
  `matrixEntry_bilateralShift_adjoint_pow`, `matrixEntry_bilateralShift_adjoint_pow_comp_pow`,
  `matrixEntry_bilateralShift_pow_comp_adjoint_pow`, `bilateralShift_pow_modulus`,
  `bilateralShift_adjoint_pow_modulus`, `bilateralShift_modulus`: matrix entries, diagonal
  representations, and moduli for powers `S^n`, `(S†)^n`, `(S†)^n S^n`, and `S^n (S†)^n`.
* `comp_bilateralShift_pow_eq_iff`, `comp_bilateralShift_adjoint_pow_eq_iff`: matrix-entry
  characterizations of `A ∘L S^n = T^n ∘L A` and `A ∘L (S†)^n = (T†)^n ∘L A`.
* `bilateralShift_polarFactor`, `polarFactor_bilateralShift_mem_unitary_of_isQuasiInvertible`:
  identification of `(bilateralShift S hS).polarFactor` with the bilateral shift of pointwise
  polar factors `(S i).polarFactor`, and unitarity when the weights are quasi-invertible.

## Source correspondence

Formalizes the remainder of Section 2 (`preliminaries.tex`, from the basic properties of operator
shifts through the polar decomposition of a bilateral weighted shift) of `arXiv:2402.08770`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_08770

open scoped InnerProduct InnerProductSpace ENNReal ComplexOrder lp
open ContinuousLinearMap

/-! ### Auxiliary boundedness, positivity, and diagonal helpers -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H]

section Normed

variable [NormedSpace ℂ H]

/-- Pointwise powers of a uniformly bounded operator family are uniformly bounded. -/
theorem IsUniformlyBounded.pow {ι : Type*} {A : ι → H →L[ℂ] H}
    (hA : IsUniformlyBounded A) (n : ℕ) : IsUniformlyBounded (fun i ↦ A i ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using IsUniformlyBounded.const ι (1 : H →L[ℂ] H)
  | succ n ih => simpa only [pow_succ, mul_def] using ih.comp hA

end Normed

section InnerProduct

variable [InnerProductSpace ℂ H]

private theorem complex_pos_inner_self {v : H} (hv : v ≠ 0) : (0 : ℂ) < ⟪v, v⟫_ℂ := by
  rw [Complex.pos_iff]
  refine ⟨?_, ?_⟩
  · change 0 < RCLike.re ⟪v, v⟫_ℂ
    rw [← norm_sq_eq_re_inner]
    exact pow_pos (norm_pos_iff.2 hv) 2
  · change 0 = RCLike.im ⟪v, v⟫_ℂ
    rw [inner_self_im]

/-- The identity operator on a complex inner product space is strictly positive. -/
theorem isStrictPositiveOp_one : IsStrictPositiveOp (1 : H →L[ℂ] H) := by
  intro h hh
  rw [one_apply_eq_self]
  exact complex_pos_inner_self hh

/-- Matrix entries of `A ∘L diagOp D hD` are right-multiplied by `D j`. -/
@[simp]
theorem matrixEntry_comp_diagOp (A : l2Z H →L[ℂ] l2Z H) (D : ℤ → H →L[ℂ] H)
    (hD : IsUniformlyBounded D) (i j : ℤ) :
    matrixEntry (A ∘L diagOp D hD) i j = matrixEntry A i j ∘L D j := by
  ext x
  simp [matrixEntry_apply]

/-- Matrix entries of `diagOp D hD ∘L A` are left-multiplied by `D i`. -/
@[simp]
theorem matrixEntry_diagOp_comp (D : ℤ → H →L[ℂ] H) (hD : IsUniformlyBounded D)
    (A : l2Z H →L[ℂ] l2Z H) (i j : ℤ) :
    matrixEntry (diagOp D hD ∘L A) i j = D i ∘L matrixEntry A i j := by
  ext x
  simp [matrixEntry_apply]

/-- Intertwining with diagonal operators in terms of matrix entries. -/
theorem comp_diagOp_eq_iff (A : l2Z H →L[ℂ] l2Z H) (D₁ D₂ : ℤ → H →L[ℂ] H)
    (hD₁ : IsUniformlyBounded D₁) (hD₂ : IsUniformlyBounded D₂) :
    A ∘L diagOp D₁ hD₁ = diagOp D₂ hD₂ ∘L A ↔
      ∀ i j : ℤ, matrixEntry A i j ∘L D₁ j = D₂ i ∘L matrixEntry A i j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ext_matrixEntry fun i j ↦ ?_⟩
  · have hm := congrArg (fun T ↦ matrixEntry T i j) h
    simpa only [matrixEntry_comp_diagOp, matrixEntry_diagOp_comp] using hm
  · simpa only [matrixEntry_comp_diagOp, matrixEntry_diagOp_comp] using h i j

end InnerProduct

section Hilbert

variable [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every unitary operator has norm at most `1`. -/
theorem norm_le_one_of_mem_unitary {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    ‖U‖ ≤ 1 := by
  have hU' := Unitary.mem_iff.1 hU
  simp only [star_eq_adjoint, mul_def, one_def] at hU'
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hinner : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
      rw [← adjoint_inner_left, ← comp_apply (U†) U x, hU'.1, id_apply]
    have hre := congrArg Complex.re hinner
    simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] using hre
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq.le

/-- Any family of unitary operators is uniformly bounded (with norm bound `1`). -/
theorem isUniformlyBounded_of_mem_unitary {ι : Type*} {U : ι → H →L[ℂ] H}
    (hU : ∀ i, U i ∈ unitary (H →L[ℂ] H)) : IsUniformlyBounded U :=
  isUniformlyBounded_iff.2 ⟨1, zero_le_one, fun i ↦ norm_le_one_of_mem_unitary (hU i)⟩

/-- The polar factor of any bounded operator has norm at most `1`. -/
theorem norm_polarFactor_le_one (T : H →L[ℂ] H) : ‖T.polarFactor‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖T.polarFactor x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hinner : ⟪T.polarFactor x, T.polarFactor x⟫_ℂ = ⟪T.kerᗮ.starProjection x, x⟫_ℂ := by
      rw [← adjoint_inner_left, ← comp_apply (T.polarFactor†) T.polarFactor x,
        T.adjoint_polarFactor_comp_polarFactor]
    have hre : ‖T.polarFactor x‖ ^ 2 = (⟪T.kerᗮ.starProjection x, x⟫_ℂ).re := by
      have hr := congrArg Complex.re hinner
      simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] using hr
    calc ‖T.polarFactor x‖ ^ 2 = (⟪T.kerᗮ.starProjection x, x⟫_ℂ).re := hre
      _ ≤ ‖⟪T.kerᗮ.starProjection x, x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖T.kerᗮ.starProjection x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_right (T.kerᗮ.norm_starProjection_apply_le x) (norm_nonneg x)
      _ = ‖x‖ ^ 2 := (sq ‖x‖).symm
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- The sequence of polar factors of any operator family is uniformly bounded. -/
theorem isUniformlyBounded_polarFactor {ι : Type*} (S : ι → H →L[ℂ] H) :
    IsUniformlyBounded (fun i ↦ (S i).polarFactor) :=
  isUniformlyBounded_iff.2 ⟨1, zero_le_one, fun i ↦ norm_polarFactor_le_one (S i)⟩

/-- A unitary operator has modulus `1`. -/
theorem modulus_eq_one_of_mem_unitary {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    U.modulus = 1 := by
  have hU' := Unitary.mem_iff.1 hU
  simp only [star_eq_adjoint, mul_def] at hU'
  exact (eq_modulus_iff.2 ⟨isPositive_one, by rw [one_def, id_comp, ← one_def, hU'.1]⟩).symm

/-- A unitary operator equals its own polar factor. -/
theorem polarFactor_eq_self_of_mem_unitary {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    U.polarFactor = U := by
  refine (eq_polarFactor ?_ fun x hx ↦ ?_).symm
  · rw [modulus_eq_one_of_mem_unitary hU, one_def, comp_id]
  · have hinj : Function.Injective U := (mem_unitary_isQuasiInvertible hU).injective
    have hker : U.ker = ⊥ := LinearMap.ker_eq_bot.2 hinj
    rw [hker] at hx
    simp only [Submodule.mem_bot] at hx
    rw [hx, map_zero]

section StrictPos

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

/-- A bounded operator on a complex Hilbert space is strictly positive iff it is positive in the
Loewner order and injective. -/
theorem isStrictPositiveOp_iff_isPositive_and_injective {T : H →L[ℂ] H} :
    IsStrictPositiveOp T ↔ T.IsPositive ∧ Function.Injective T := by
  refine ⟨fun hT ↦ ⟨hT.isPositive, hT.injective⟩, fun ⟨hpos, hinj⟩ h hh ↦ ?_⟩
  let R : H →L[ℂ] H := CFC.sqrt T
  have hT0 : (0 : H →L[ℂ] H) ≤ T := nonneg_iff_isPositive.2 hpos
  have hR0 : (0 : H →L[ℂ] H) ≤ R := CFC.sqrt_nonneg T
  have hR_sa : IsSelfAdjoint R := (nonneg_iff_isPositive.1 hR0).isSelfAdjoint
  have hRR : R ∘L R = T := by
    rw [← mul_def]
    exact CFC.sqrt_mul_sqrt_self T hT0
  have hRh : R h ≠ 0 := by
    intro h0
    apply hh
    exact hinj (by rw [← hRR, comp_apply, h0, map_zero, map_zero])
  have hinner : ⟪T h, h⟫_ℂ = ⟪R h, R h⟫_ℂ := by
    calc ⟪T h, h⟫_ℂ = ⟪R (R h), h⟫_ℂ := by rw [← hRR, comp_apply]
      _ = ⟪R h, (R†) h⟫_ℂ := (adjoint_inner_right R (R h) h).symm
      _ = ⟪R h, R h⟫_ℂ := by rw [hR_sa.adjoint_eq]
  rw [hinner]
  exact complex_pos_inner_self hRh

end StrictPos

/-- The composition of two commuting strictly positive operators is strictly positive. -/
theorem IsStrictPositiveOp.comp_of_commute {A B : H →L[ℂ] H}
    (hA : IsStrictPositiveOp A) (hB : IsStrictPositiveOp B) (hAB : Commute A B) :
    IsStrictPositiveOp (A ∘L B) := by
  refine isStrictPositiveOp_iff_isPositive_and_injective.2 ⟨?_, hA.injective.comp hB.injective⟩
  rw [← nonneg_iff_isPositive, ← mul_def]
  exact hAB.mul_nonneg (nonneg_iff_isPositive.2 hA.isPositive)
    (nonneg_iff_isPositive.2 hB.isPositive)

/-- The adjoint of `unweightedShiftUnit H ^ k` is `unweightedShiftUnit H ^ (-k)`. -/
@[simp]
theorem unweightedShift_zpow_adjoint (k : ℤ) :
    (((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H)†) =
      ((unweightedShiftUnit H ^ (-k) : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simp only [lp.inner_eq_tsum, unweightedShift_zpow_apply]
  refine ((Equiv.subRight k).tsum_eq (fun i ↦ ⟪x (i - (-k)), y i⟫_ℂ)).symm.trans ?_
  refine tsum_congr fun i ↦ ?_
  simp [sub_neg_eq_add, sub_add_cancel]

/-- Moving a diagonal operator to the left past `F^k` shifts its indices by `-k`. -/
theorem unweightedShift_zpow_comp_diagOp (k : ℤ) (A : ℤ → H →L[ℂ] H)
    (hA : IsUniformlyBounded A) :
    ((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) ∘L diagOp A hA =
      diagOp (fun i ↦ A (i - k)) (hA.comp_index (· - k)) ∘L
        ((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) := by
  ext x i
  simp

/-- Moving a diagonal operator to the right past `F^k` shifts its indices by `+k`. -/
theorem diagOp_comp_unweightedShift_zpow (A : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A)
    (k : ℤ) :
    diagOp A hA ∘L ((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) =
      ((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) ∘L
        diagOp (fun i ↦ A (i + k)) (hA.shift k) := by
  ext x i
  simp [sub_add_cancel]

/-- Conjugating a diagonal operator by `F^k` shifts its diagonal entries by `-k`. -/
theorem unweightedShift_zpow_conj_diagOp (k : ℤ) (A : ℤ → H →L[ℂ] H)
    (hA : IsUniformlyBounded A) :
    ((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) ∘L
        diagOp A hA ∘L
        ((unweightedShiftUnit H ^ (-k) : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) =
      diagOp (fun i ↦ A (i - k)) (hA.comp_index (· - k)) := by
  ext x i
  simp only [comp_apply, unweightedShift_zpow_apply, diagOp_apply, sub_neg_eq_add, sub_add_cancel]

end Hilbert

end Helpers

/-! ### Weight products `posProd` -/

section WeightProducts

variable {H : Type*} [NormedAddCommGroup H]

section Normed

variable [NormedSpace ℂ H]

/-- Ordered finite product of operator weights:
`posProd S j 0 = 1` and `posProd S j (n + 1) = S (j + n + 1) ∘L posProd S j n`,
so for `n ≥ 1`, `posProd S j n = S_{j+n} ⋯ S_{j+1}`. -/
def posProd (S : ℤ → H →L[ℂ] H) (j : ℤ) : ℕ → H →L[ℂ] H
  | 0 => 1
  | n + 1 => S (j + n + 1) ∘L posProd S j n

/-- Base case `n = 0` of `posProd`. -/
@[simp]
theorem posProd_zero (S : ℤ → H →L[ℂ] H) (j : ℤ) : posProd S j 0 = 1 :=
  rfl

/-- Right-factor recurrence for `posProd`. -/
theorem posProd_succ (S : ℤ → H →L[ℂ] H) (j : ℤ) (n : ℕ) :
    posProd S j (n + 1) = S (j + n + 1) ∘L posProd S j n :=
  rfl

/-- Base case `n = 1` of `posProd`. -/
@[simp]
theorem posProd_one (S : ℤ → H →L[ℂ] H) (j : ℤ) : posProd S j 1 = S (j + 1) := by
  rw [posProd_succ, posProd_zero, one_def, comp_id, Nat.cast_zero, add_zero]

/-- Left-factor peeling for `posProd`:
`posProd S j (n + 1) = posProd S (j + 1) n ∘L S (j + 1)`. -/
theorem posProd_succ_left (S : ℤ → H →L[ℂ] H) (j : ℤ) (n : ℕ) :
    posProd S j (n + 1) = posProd S (j + 1) n ∘L S (j + 1) := by
  induction n with
  | zero =>
    rw [posProd_one, posProd_zero, one_def, id_comp]
  | succ n ih =>
    rw [posProd_succ, ih, ← comp_assoc, posProd_succ]
    have hidx : j + ↑(n + 1) + 1 = (j + 1) + ↑n + 1 := by
      push_cast
      ring
    rw [hidx]

/-- Multiplicativity of `posProd` with respect to length addition:
`posProd S j (m + n) = posProd S (j + m) n ∘L posProd S j m`. -/
theorem posProd_add (S : ℤ → H →L[ℂ] H) (j : ℤ) (m n : ℕ) :
    posProd S j (m + n) = posProd S (j + m) n ∘L posProd S j m := by
  induction n with
  | zero =>
    rw [add_zero, posProd_zero, one_def, id_comp]
  | succ n ih =>
    rw [← add_assoc, posProd_succ, ih, ← comp_assoc, posProd_succ]
    have hidx : j + ↑(m + n) + 1 = (j + ↑m) + ↑n + 1 := by
      push_cast
      ring
    rw [hidx]

/-- Congruence for `posProd` under pointwise agreement of weight sequences. -/
theorem posProd_congr {S T : ℤ → H →L[ℂ] H} (h : ∀ i, S i = T i) (j : ℤ) (n : ℕ) :
    posProd S j n = posProd T j n := by
  have hfun : S = T := funext h
  subst hfun
  rfl

/-- Norm bound on `posProd S j n` from a uniform bound on the weights. -/
theorem norm_posProd_le {S : ℤ → H →L[ℂ] H} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, ‖S i‖ ≤ C)
    (j : ℤ) (n : ℕ) : ‖posProd S j n‖ ≤ C ^ n := by
  induction n with
  | zero =>
    rw [posProd_zero, pow_zero, one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [posProd_succ, pow_succ']
    exact (opNorm_comp_le _ _).trans (mul_le_mul (hC _) ih (norm_nonneg _) hC0)

/-- For every fixed length `n`, the weight products `(posProd S j n)_{j ∈ ℤ}` of a uniformly
bounded sequence `S` form a uniformly bounded family. -/
theorem posProd_isUniformlyBounded {S : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (n : ℕ) :
    IsUniformlyBounded (fun j ↦ posProd S j n) := by
  obtain ⟨C, hC0, hC⟩ := hS.exists_nonneg_bound
  exact isUniformlyBounded_iff.2 ⟨C ^ n, pow_nonneg hC0 n, fun j ↦ norm_posProd_le hC0 hC j n⟩

/-- If an operator commutes with every weight `S k`, it commutes with `posProd S j n`. -/
theorem commute_posProd_right {A : H →L[ℂ] H} {S : ℤ → H →L[ℂ] H}
    (hA : ∀ k, Commute A (S k)) (j : ℤ) (n : ℕ) : Commute A (posProd S j n) := by
  induction n with
  | zero =>
    rw [posProd_zero]
    exact Commute.one_right A
  | succ n ih =>
    rw [posProd_succ, ← mul_def]
    exact (hA _).mul_right ih

/-- If every weight `S k` commutes with `A`, then `posProd S j n` commutes with `A`. -/
theorem commute_posProd_left {S : ℤ → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hA : ∀ k, Commute (S k) A) (j : ℤ) (n : ℕ) : Commute (posProd S j n) A :=
  (commute_posProd_right (fun k ↦ (hA k).symm) j n).symm

end Normed

section Hilbert

variable [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Adjoint recurrence for `posProd` from the right. -/
theorem posProd_adjoint_succ (S : ℤ → H →L[ℂ] H) (j : ℤ) (n : ℕ) :
    (posProd S j (n + 1))† = (posProd S j n)† ∘L (S (j + n + 1))† := by
  rw [posProd_succ, adjoint_comp]

/-- Adjoint recurrence for `posProd` from the left. -/
theorem posProd_adjoint_succ_left (S : ℤ → H →L[ℂ] H) (j : ℤ) (n : ℕ) :
    (posProd S j (n + 1))† = (S (j + 1))† ∘L (posProd S (j + 1) n)† := by
  rw [posProd_succ_left, adjoint_comp]

/-- Adjoint multiplicativity for `posProd`. -/
theorem posProd_adjoint_add (S : ℤ → H →L[ℂ] H) (j : ℤ) (m n : ℕ) :
    (posProd S j (m + n))† = (posProd S j m)† ∘L (posProd S (j + m) n)† := by
  rw [posProd_add, adjoint_comp]

/-- Weight products of quasi-invertible operators are quasi-invertible. -/
theorem posProd_isQuasiInvertible {S : ℤ → H →L[ℂ] H}
    (hS : ∀ i, IsQuasiInvertible (S i)) (j : ℤ) (n : ℕ) :
    IsQuasiInvertible (posProd S j n) := by
  induction n with
  | zero =>
    rw [posProd_zero, one_def]
    exact isQuasiInvertible_id
  | succ n ih =>
    rw [posProd_succ]
    exact (hS _).comp ih

/-- Weight products of pairwise commuting strictly positive operators are strictly positive. -/
theorem posProd_isStrictPositiveOp {S : ℤ → H →L[ℂ] H}
    (hS : ∀ i, IsStrictPositiveOp (S i)) (hc : ∀ i k, Commute (S i) (S k))
    (j : ℤ) (n : ℕ) : IsStrictPositiveOp (posProd S j n) := by
  induction n with
  | zero =>
    rw [posProd_zero]
    exact isStrictPositiveOp_one
  | succ n ih =>
    rw [posProd_succ]
    exact (hS _).comp_of_commute ih (commute_posProd_right (fun k ↦ hc _ k) j n)

/-- For a pairwise commuting family `S`, the adjoint `(posProd S j n)†` equals the weight product
of the adjoints `posProd (fun k ↦ (S k)†) j n`. -/
theorem posProd_adjoint_of_commute {S : ℤ → H →L[ℂ] H}
    (hc : ∀ i k, Commute (S i) (S k)) (j : ℤ) (n : ℕ) :
    (posProd S j n)† = posProd (fun k ↦ (S k)†) j n := by
  induction n with
  | zero =>
    rw [posProd_zero, posProd_zero, ← star_eq_adjoint, star_one]
  | succ n ih =>
    rw [posProd_succ, adjoint_comp, ih, posProd_succ, ← mul_def, ← mul_def]
    refine (commute_posProd_left (fun k ↦ ?_) j n).eq
    simpa only [← star_eq_adjoint] using (hc k (j + n + 1)).star_star

/-- For a doubly commuting family `S`, the modulus of `posProd S j n` factors as the product of
the individual moduli: `(posProd S j n).modulus = posProd (fun k ↦ (S k).modulus) j n`. -/
theorem posProd_modulus_of_isDoublyCommuting {S : ℤ → H →L[ℂ] H}
    (hS : IsDoublyCommuting S) (j : ℤ) (n : ℕ) :
    (posProd S j n).modulus = posProd (fun k ↦ (S k).modulus) j n := by
  induction n with
  | zero =>
    rw [posProd_zero, posProd_zero]
    exact (eq_modulus_iff.2 ⟨isPositive_one, by rw [one_def, adjoint_id, id_comp]⟩).symm
  | succ n ih =>
    rw [posProd_succ, posProd_succ, ← ih]
    exact modulus_comp_of_commute
      (commute_posProd_right (fun k ↦ hS.commute _ k) j n)
      (commute_posProd_right (fun k ↦ hS.commute_adjoint _ k) j n)

/-- For a doubly commuting family `S`, the modulus of `(posProd S j n)†` factors as the product
of the adjoint moduli: `((posProd S j n)†).modulus = posProd (fun k ↦ ((S k)†).modulus) j n`. -/
theorem posProd_adjoint_modulus_of_isDoublyCommuting {S : ℤ → H →L[ℂ] H}
    (hS : IsDoublyCommuting S) (j : ℤ) (n : ℕ) :
    ((posProd S j n)†).modulus = posProd (fun k ↦ ((S k)†).modulus) j n := by
  rw [posProd_adjoint_of_commute (fun i k ↦ hS.commute i k) j n]
  exact posProd_modulus_of_isDoublyCommuting hS.adjoint j n

end Hilbert

end WeightProducts

/-! ### Basic properties of powers of bilateral weighted shifts -/

section ShiftPowers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem posProd_id (j : ℤ) (n : ℕ) :
    posProd (fun _ : ℤ ↦ ContinuousLinearMap.id ℂ H) j n = ContinuousLinearMap.id ℂ H := by
  induction n with
  | zero => simp [one_def]
  | succ n ih => rw [posProd_succ, ih, id_comp]

/-- Coordinatewise action of `S^n` for a bilateral weighted shift `S`:
`((S^n) x)_i = posProd S (i - n) n (x (i - n))`. -/
@[simp]
theorem bilateralShift_pow_apply (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (n : ℕ) (x : l2Z H) (i : ℤ) :
    ((bilateralShift S hS ^ n) x) i = posProd S (i - n) n (x (i - n)) := by
  induction n generalizing i with
  | zero =>
    simp [one_def]
  | succ n ih =>
    rw [pow_succ', mul_def, comp_apply, bilateralShift_apply, ih (i - 1)]
    have hidx : i - 1 - (n : ℤ) = i - ((n + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hidx, posProd_succ, comp_apply]
    have htop : i - ((n + 1 : ℕ) : ℤ) + (n : ℤ) + 1 = i := by
      push_cast
      ring
    rw [htop]

/-- Action of `S^n` on a single-coordinate vector `lp.single 2 j x`. -/
@[simp]
theorem bilateralShift_pow_single (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (n : ℕ) (j : ℤ) (x : H) :
    (bilateralShift S hS ^ n) (lp.single 2 j x) = lp.single 2 (j + n) (posProd S j n x) := by
  ext i
  rw [bilateralShift_pow_apply]
  rcases eq_or_ne i (j + n) with rfl | h
  · simp [add_sub_cancel_right]
  · have h' : i - (n : ℤ) ≠ j := fun h0 ↦ h (by omega)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- Matrix entries of `S^n`: `(S^n)_{i,j} = posProd S j n` if `i = j + n`, and `0` otherwise. -/
@[simp]
theorem matrixEntry_bilateralShift_pow (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (n : ℕ) (i j : ℤ) :
    matrixEntry (bilateralShift S hS ^ n) i j = if i = j + n then posProd S j n else 0 := by
  ext x
  simp only [matrixEntry_apply, bilateralShift_pow_single]
  split_ifs with h
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Diagonal factorization `S^n = F^n ∘L D[(posProd S j n)_{j ∈ ℤ}]`. -/
theorem bilateralShift_pow_eq_unweightedShift_pow_comp_diagOp
    (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (n : ℕ) :
    bilateralShift S hS ^ n =
      (unweightedShift H ^ n) ∘L diagOp (fun j ↦ posProd S j n)
        (posProd_isUniformlyBounded hS n) := by
  ext x i
  rw [bilateralShift_pow_apply, comp_apply]
  change _ = ((bilateralShift (fun _ ↦ ContinuousLinearMap.id ℂ H)
    (IsUniformlyBounded.const ℤ _) ^ n) _) i
  rw [bilateralShift_pow_apply, posProd_id, id_apply, diagOp_apply]

end ShiftPowers

section ShiftPowersHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Diagonal factorization of `S^n` using `unweightedShiftUnit H ^ (n : ℤ)`. -/
theorem bilateralShift_pow_eq_zpow_comp_diagOp
    (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (n : ℕ) :
    bilateralShift S hS ^ n =
      ((unweightedShiftUnit H ^ (n : ℤ) : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) ∘L
        diagOp (fun j ↦ posProd S j n) (posProd_isUniformlyBounded hS n) := by
  rw [unweightedShiftUnit_zpow_natCast]
  exact bilateralShift_pow_eq_unweightedShift_pow_comp_diagOp S hS n

/-- Matrix entries of `(S†)^n`: `((S†)^n)_{i,j} = (posProd S i n)†` if `j = i + n`, and `0`
otherwise. -/
@[simp]
theorem matrixEntry_bilateralShift_adjoint_pow (S : ℤ → H →L[ℂ] H)
    (hS : IsUniformlyBounded S) (n : ℕ) (i j : ℤ) :
    matrixEntry ((bilateralShift S hS)† ^ n) i j =
      if j = i + n then (posProd S i n)† else 0 := by
  have hadj : (bilateralShift S hS)† ^ n = (bilateralShift S hS ^ n)† := by
    simp only [← star_eq_adjoint, star_pow]
  rw [hadj, matrixEntry_adjoint, matrixEntry_bilateralShift_pow]
  split_ifs
  · rfl
  · simp only [← star_eq_adjoint, star_zero]

/-- Coordinatewise action of `(S†)^n`: `((S†)^n x)_i = (posProd S i n)† (x (i + n))`. -/
@[simp]
theorem bilateralShift_adjoint_pow_apply (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (n : ℕ) (x : l2Z H) (i : ℤ) :
    (((bilateralShift S hS)† ^ n) x) i = ((posProd S i n)†) (x (i + n)) := by
  have hadj : (bilateralShift S hS)† ^ n = (bilateralShift S hS ^ n)† := by
    simp only [← star_eq_adjoint, star_pow]
  rw [hadj, bilateralShift_pow_eq_zpow_comp_diagOp, adjoint_comp, diagOp_adjoint,
    unweightedShift_zpow_adjoint, comp_apply, diagOp_apply, unweightedShift_zpow_apply,
    sub_neg_eq_add]

/-- Action of `(S†)^n` on a single-coordinate vector `lp.single 2 j x`. -/
@[simp]
theorem bilateralShift_adjoint_pow_single (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (n : ℕ) (j : ℤ) (x : H) :
    ((bilateralShift S hS)† ^ n) (lp.single 2 j x) =
      lp.single 2 (j - n) (((posProd S (j - n) n)†) x) := by
  ext i
  rw [bilateralShift_adjoint_pow_apply]
  rcases eq_or_ne i (j - n) with rfl | h
  · simp [sub_add_cancel]
  · have h' : i + (n : ℤ) ≠ j := fun h0 ↦ h (by omega)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- Diagonal factorization of `(S†)^n` as `F^(-n) ∘L D[((posProd S (j - n) n)†)_{j ∈ ℤ}]`. -/
theorem bilateralShift_adjoint_pow_eq_zpow_comp_diagOp
    (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (n : ℕ) :
    (bilateralShift S hS)† ^ n =
      ((unweightedShiftUnit H ^ (-(n : ℤ)) : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) ∘L
        diagOp (fun j ↦ (posProd S (j - n) n)†)
          ((posProd_isUniformlyBounded hS n).comp_index (· - n)).adjoint := by
  ext x i
  simp only [bilateralShift_adjoint_pow_apply, comp_apply, unweightedShift_zpow_apply,
    diagOp_apply, sub_neg_eq_add, add_sub_cancel_right]

/-- Diagonal form of `(S†)^n ∘L S^n`: it equals `D[(|posProd S j n|^2)_{j ∈ ℤ}]`. -/
theorem bilateralShift_adjoint_pow_comp_pow (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (n : ℕ) :
    ((bilateralShift S hS)† ^ n) ∘L (bilateralShift S hS ^ n) =
      diagOp (fun j ↦ (posProd S j n).modulus ^ 2)
        ((posProd_isUniformlyBounded hS n).modulus.pow 2) := by
  have hadj : (bilateralShift S hS)† ^ n = (bilateralShift S hS ^ n)† := by
    simp only [← star_eq_adjoint, star_pow]
  rw [hadj, bilateralShift_pow_eq_zpow_comp_diagOp, adjoint_comp, diagOp_adjoint,
    unweightedShift_zpow_adjoint, comp_assoc, ← comp_assoc
      ((unweightedShiftUnit H ^ (-(n : ℤ)) : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H)]
  have hunit :
      ((unweightedShiftUnit H ^ (-(n : ℤ)) : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) ∘L
        ((unweightedShiftUnit H ^ (n : ℤ) : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) =
        1 := by
    rw [← mul_def, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  rw [hunit, one_def, id_comp, diagOp_comp]
  refine diagOp_congr (funext fun j ↦ ?_) _ _
  rw [sq, mul_def, modulus_comp_modulus]

/-- Matrix entries of `(S†)^n ∘L S^n`: diagonal entries `(posProd S j n).modulus ^ 2`. -/
@[simp]
theorem matrixEntry_bilateralShift_adjoint_pow_comp_pow
    (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (n : ℕ) (i j : ℤ) :
    matrixEntry (((bilateralShift S hS)† ^ n) ∘L (bilateralShift S hS ^ n)) i j =
      if i = j then (posProd S j n).modulus ^ 2 else 0 := by
  rw [bilateralShift_adjoint_pow_comp_pow, matrixEntry_diagOp]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Modulus of `S^n` as a diagonal operator: `|S^n| = D[(|posProd S j n|)_{j ∈ ℤ}]`. -/
@[simp]
theorem bilateralShift_pow_modulus (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (n : ℕ) :
    (bilateralShift S hS ^ n).modulus =
      diagOp (fun j ↦ (posProd S j n).modulus) (posProd_isUniformlyBounded hS n).modulus := by
  let D : l2Z H →L[ℂ] l2Z H :=
    diagOp (fun j ↦ posProd S j n) (posProd_isUniformlyBounded hS n)
  have hDmod : D.modulus =
      diagOp (fun j ↦ (posProd S j n).modulus) (posProd_isUniformlyBounded hS n).modulus :=
    diagOp_modulus _ _
  rw [← hDmod]
  refine (eq_modulus_iff.2 ⟨D.isPositive_modulus, ?_⟩).symm
  rw [modulus_comp_modulus]
  dsimp only [D]
  rw [diagOp_adjoint, diagOp_comp]
  have hadj : (bilateralShift S hS ^ n)† = (bilateralShift S hS)† ^ n := by
    simp only [← star_eq_adjoint, star_pow]
  rw [hadj, bilateralShift_adjoint_pow_comp_pow]
  refine diagOp_congr (funext fun j ↦ ?_) _ _
  rw [sq, mul_def, modulus_comp_modulus]

/-- Modulus of a bilateral weighted shift: `|S| = D[(|S_{i+1}|)_{i ∈ ℤ}]`. -/
@[simp]
theorem bilateralShift_modulus (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) :
    (bilateralShift S hS).modulus =
      diagOp (fun i ↦ (S (i + 1)).modulus) (hS.shift 1).modulus := by
  simpa only [pow_one] using
    (bilateralShift_pow_modulus S hS 1).trans
      (diagOp_congr (funext fun i ↦ by rw [posProd_one]) _ _)

/-- Diagonal form of `S^n ∘L (S†)^n`: it equals `D[(|(posProd S (i - n) n)†|^2)_{i ∈ ℤ}]`. -/
theorem bilateralShift_pow_comp_adjoint_pow (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (n : ℕ) :
    (bilateralShift S hS ^ n) ∘L ((bilateralShift S hS)† ^ n) =
      diagOp (fun i ↦ ((posProd S (i - n) n)†).modulus ^ 2)
        (((posProd_isUniformlyBounded hS n).comp_index (· - n)).adjoint.modulus.pow 2) := by
  have hadj : (bilateralShift S hS)† ^ n = (bilateralShift S hS ^ n)† := by
    simp only [← star_eq_adjoint, star_pow]
  rw [hadj, bilateralShift_pow_eq_zpow_comp_diagOp, adjoint_comp, diagOp_adjoint,
    unweightedShift_zpow_adjoint, comp_assoc,
    ← comp_assoc (diagOp (fun j ↦ posProd S j n) _), diagOp_comp,
    unweightedShift_zpow_conj_diagOp]
  refine diagOp_congr (funext fun i ↦ ?_) _ _
  have hmod : (((posProd S (i - n) n)†).modulus) ^ 2 =
      posProd S (i - n) n ∘L (posProd S (i - n) n)† := by
    rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint]
  exact hmod.symm

/-- Matrix entries of `S^n ∘L (S†)^n`: diagonal entries `((posProd S (i - n) n)†).modulus ^ 2`.
-/
@[simp]
theorem matrixEntry_bilateralShift_pow_comp_adjoint_pow
    (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (n : ℕ) (i j : ℤ) :
    matrixEntry ((bilateralShift S hS ^ n) ∘L ((bilateralShift S hS)† ^ n)) i j =
      if i = j then ((posProd S (i - n) n)†).modulus ^ 2 else 0 := by
  rw [bilateralShift_pow_comp_adjoint_pow, matrixEntry_diagOp]

/-- Modulus of `(S†)^n` as a diagonal operator:
`|(S†)^n| = D[(|(posProd S (i - n) n)†|)_{i ∈ ℤ}]`. -/
@[simp]
theorem bilateralShift_adjoint_pow_modulus (S : ℤ → H →L[ℂ] H)
    (hS : IsUniformlyBounded S) (n : ℕ) :
    ((bilateralShift S hS)† ^ n).modulus =
      diagOp (fun i ↦ ((posProd S (i - n) n)†).modulus)
        ((posProd_isUniformlyBounded hS n).comp_index (· - n)).adjoint.modulus := by
  let D : l2Z H →L[ℂ] l2Z H :=
    diagOp (fun i ↦ (posProd S (i - n) n)†)
      ((posProd_isUniformlyBounded hS n).comp_index (· - n)).adjoint
  have hDmod : D.modulus =
      diagOp (fun i ↦ ((posProd S (i - n) n)†).modulus)
        ((posProd_isUniformlyBounded hS n).comp_index (· - n)).adjoint.modulus :=
    diagOp_modulus _ _
  rw [← hDmod]
  refine (eq_modulus_iff.2 ⟨D.isPositive_modulus, ?_⟩).symm
  have hadj : ((bilateralShift S hS)† ^ n)† = bilateralShift S hS ^ n := by
    simp only [← star_eq_adjoint, star_pow, star_star]
  rw [hadj, bilateralShift_pow_comp_adjoint_pow, modulus_comp_modulus]
  dsimp only [D]
  rw [diagOp_adjoint, diagOp_comp]
  refine diagOp_congr (funext fun i ↦ ?_) _ _
  rw [sq, mul_def, modulus_comp_modulus]

/-- Modulus of `S†`: `|S†| = D[(|S_i*|)_{i ∈ ℤ}]`. -/
@[simp]
theorem bilateralShift_adjoint_modulus (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) :
    ((bilateralShift S hS)†).modulus =
      diagOp (fun i ↦ ((S i)†).modulus) hS.adjoint.modulus := by
  simpa only [pow_one] using
    (bilateralShift_adjoint_pow_modulus S hS 1).trans
      (diagOp_congr (funext fun i ↦ by rw [Nat.cast_one, posProd_one, sub_add_cancel]) _ _)

end ShiftPowersHilbert

/-! ### Operators intertwining bilateral weighted shifts -/

section Intertwining

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Matrix entries of `A ∘L S^n`: `(A S^n)_{i,j} = A_{i, j+n} ∘L posProd S j n`. -/
theorem matrixEntry_comp_bilateralShift_pow (A : l2Z H →L[ℂ] l2Z H)
    (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (n : ℕ) (i j : ℤ) :
    matrixEntry (A ∘L (bilateralShift S hS ^ n)) i j =
      matrixEntry A i (j + n) ∘L posProd S j n := by
  rw [matrixEntry_comp_eq_of_ne_zero (k₀ := j + n)]
  · rw [matrixEntry_bilateralShift_pow, ite_eq_left rfl]
  · intro k hk
    rw [matrixEntry_bilateralShift_pow, ite_eq_right hk, comp_zero]

/-- Matrix entries of `T^n ∘L A`: `(T^n A)_{i,j} = posProd T (i - n) n ∘L A_{i-n, j}`. -/
theorem matrixEntry_bilateralShift_pow_comp (T : ℤ → H →L[ℂ] H) (hT : IsUniformlyBounded T)
    (A : l2Z H →L[ℂ] l2Z H) (n : ℕ) (i j : ℤ) :
    matrixEntry ((bilateralShift T hT ^ n) ∘L A) i j =
      posProd T (i - n) n ∘L matrixEntry A (i - n) j := by
  rw [matrixEntry_comp_eq_of_ne_zero (k₀ := i - n)]
  · rw [matrixEntry_bilateralShift_pow, ite_eq_left (sub_add_cancel i (n : ℤ)).symm]
  · intro k hk
    have hne : i ≠ k + (n : ℤ) := fun h ↦ hk (by omega)
    rw [matrixEntry_bilateralShift_pow, ite_eq_right hne, zero_comp]

/-- Characterization of `A ∘L S^n = T^n ∘L A` in terms of the matrix entries of `A`. -/
theorem comp_bilateralShift_pow_eq_iff (A : l2Z H →L[ℂ] l2Z H)
    (S T : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T) (n : ℕ) :
    A ∘L (bilateralShift S hS ^ n) = (bilateralShift T hT ^ n) ∘L A ↔
      ∀ i j : ℤ,
        matrixEntry A (i + n) (j + n) ∘L posProd S j n = posProd T i n ∘L matrixEntry A i j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ext_matrixEntry fun i j ↦ ?_⟩
  · have hm := congrArg (fun M ↦ matrixEntry M (i + n) j) h
    rw [matrixEntry_comp_bilateralShift_pow, matrixEntry_bilateralShift_pow_comp,
      add_sub_cancel_right] at hm
    exact hm
  · rw [matrixEntry_comp_bilateralShift_pow, matrixEntry_bilateralShift_pow_comp]
    simpa only [sub_add_cancel] using h (i - n) j

/-- Characterization of `A ∘L S = T ∘L A` in terms of the matrix entries of `A`. -/
theorem comp_bilateralShift_eq_iff (A : l2Z H →L[ℂ] l2Z H)
    (S T : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T) :
    A ∘L bilateralShift S hS = bilateralShift T hT ∘L A ↔
      ∀ i j : ℤ, matrixEntry A (i + 1) (j + 1) ∘L S (j + 1) = T (i + 1) ∘L matrixEntry A i j := by
  simpa only [pow_one, Nat.cast_one, posProd_one] using
    comp_bilateralShift_pow_eq_iff A S T hS hT 1

section AdjointIntertwining

variable [CompleteSpace H]

/-- Matrix entries of `A ∘L (S†)^n`:
`(A (S†)^n)_{i,j} = A_{i, j-n} ∘L (posProd S (j - n) n)†`. -/
theorem matrixEntry_comp_bilateralShift_adjoint_pow (A : l2Z H →L[ℂ] l2Z H)
    (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (n : ℕ) (i j : ℤ) :
    matrixEntry (A ∘L ((bilateralShift S hS)† ^ n)) i j =
      matrixEntry A i (j - n) ∘L (posProd S (j - n) n)† := by
  rw [matrixEntry_comp_eq_of_ne_zero (k₀ := j - n)]
  · rw [matrixEntry_bilateralShift_adjoint_pow,
      ite_eq_left (sub_add_cancel j (n : ℤ)).symm]
  · intro k hk
    have hne : j ≠ k + (n : ℤ) := fun h ↦ hk (by omega)
    rw [matrixEntry_bilateralShift_adjoint_pow, ite_eq_right hne, comp_zero]

/-- Matrix entries of `(T†)^n ∘L A`:
`((T†)^n A)_{i,j} = (posProd T i n)† ∘L A_{i+n, j}`. -/
theorem matrixEntry_bilateralShift_adjoint_pow_comp (T : ℤ → H →L[ℂ] H)
    (hT : IsUniformlyBounded T) (A : l2Z H →L[ℂ] l2Z H) (n : ℕ) (i j : ℤ) :
    matrixEntry (((bilateralShift T hT)† ^ n) ∘L A) i j =
      (posProd T i n)† ∘L matrixEntry A (i + n) j := by
  rw [matrixEntry_comp_eq_of_ne_zero (k₀ := i + n)]
  · rw [matrixEntry_bilateralShift_adjoint_pow, ite_eq_left rfl]
  · intro k hk
    rw [matrixEntry_bilateralShift_adjoint_pow, ite_eq_right hk, zero_comp]

/-- Characterization of `A ∘L (S†)^n = (T†)^n ∘L A` in terms of the matrix entries of `A`. -/
theorem comp_bilateralShift_adjoint_pow_eq_iff (A : l2Z H →L[ℂ] l2Z H)
    (S T : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T) (n : ℕ) :
    A ∘L ((bilateralShift S hS)† ^ n) = ((bilateralShift T hT)† ^ n) ∘L A ↔
      ∀ i j : ℤ,
        matrixEntry A i j ∘L (posProd S j n)† =
          (posProd T i n)† ∘L matrixEntry A (i + n) (j + n) := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ext_matrixEntry fun i j ↦ ?_⟩
  · have hm := congrArg (fun M ↦ matrixEntry M i (j + n)) h
    rw [matrixEntry_comp_bilateralShift_adjoint_pow, matrixEntry_bilateralShift_adjoint_pow_comp,
      add_sub_cancel_right] at hm
    exact hm
  · rw [matrixEntry_comp_bilateralShift_adjoint_pow, matrixEntry_bilateralShift_adjoint_pow_comp]
    simpa only [sub_add_cancel] using h i (j - n)

/-- Characterization of `A ∘L S† = T† ∘L A` in terms of the matrix entries of `A`. -/
theorem comp_bilateralShift_adjoint_eq_iff (A : l2Z H →L[ℂ] l2Z H)
    (S T : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T) :
    A ∘L (bilateralShift S hS)† = (bilateralShift T hT)† ∘L A ↔
      ∀ i j : ℤ,
        matrixEntry A i j ∘L (S (j + 1))† = (T (i + 1))† ∘L matrixEntry A (i + 1) (j + 1) := by
  simpa only [pow_one, Nat.cast_one, posProd_one] using
    comp_bilateralShift_adjoint_pow_eq_iff A S T hS hT 1

end AdjointIntertwining

end Intertwining

/-! ### Polar decomposition of a bilateral weighted shift -/

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Characterization of the kernel of a bilateral weighted shift. -/
theorem bilateralShift_ker_iff (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (x : l2Z H) :
    x ∈ (bilateralShift S hS).ker ↔ ∀ i : ℤ, x (i - 1) ∈ (S i).ker := by
  simp only [LinearMap.mem_ker, coe_coe]
  refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · have h := congrArg (fun z : l2Z H ↦ z i) hx
    simpa only [bilateralShift_apply, lp.coeFn_zero, Pi.zero_apply] using h
  · ext i
    simpa only [bilateralShift_apply, lp.coeFn_zero, Pi.zero_apply] using hx i

end

section PolarDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The polar factor of a bilateral weighted shift `S` is the bilateral weighted shift whose weights
are the polar factors `(S i).polarFactor` of the weights of `S`. -/
theorem bilateralShift_polarFactor (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) :
    bilateralShift (fun i ↦ (S i).polarFactor) (isUniformlyBounded_polarFactor S) =
      (bilateralShift S hS).polarFactor := by
  refine eq_polarFactor ?_ fun x hx ↦ ?_
  · rw [bilateralShift_eq_unweightedShift_comp_diagOp, bilateralShift_modulus, comp_assoc,
      diagOp_comp, bilateralShift_eq_unweightedShift_comp_diagOp]
    congr 1
    exact diagOp_congr (funext fun i ↦ (S (i + 1)).polarFactor_comp_modulus) _ _
  · rw [bilateralShift_ker_iff] at hx
    ext i
    rw [bilateralShift_apply, lp.coeFn_zero, Pi.zero_apply]
    exact (S i).polarFactor_apply_of_mem_ker (hx i)

/-- Diagonal form of the polar factor of a bilateral weighted shift. -/
theorem bilateralShift_polarFactor_eq_unweightedShift_comp_diagOp
    (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) :
    (bilateralShift S hS).polarFactor =
      unweightedShift H ∘L
        diagOp (fun i ↦ (S (i + 1)).polarFactor) ((isUniformlyBounded_polarFactor S).shift 1) := by
  rw [← bilateralShift_polarFactor S hS, bilateralShift_eq_unweightedShift_comp_diagOp]

/-- The bilateral weighted shift of polar factors is a partial isometry. -/
theorem isPartialIsometry_bilateralShift_polarFactor
    (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) :
    (bilateralShift (fun i ↦ (S i).polarFactor)
      (isUniformlyBounded_polarFactor S)).IsPartialIsometry := by
  rw [bilateralShift_polarFactor S hS]
  exact (bilateralShift S hS).isPartialIsometry_polarFactor

/-- The bilateral weighted shift of polar factors has the same kernel as `bilateralShift S hS`. -/
theorem ker_bilateralShift_polarFactor (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) :
    (bilateralShift (fun i ↦ (S i).polarFactor) (isUniformlyBounded_polarFactor S)).ker =
      (bilateralShift S hS).ker := by
  rw [bilateralShift_polarFactor S hS]
  exact (bilateralShift S hS).ker_polarFactor

/-- Polar decomposition identity `V ∘L |S| = S` for the bilateral shift of polar factors. -/
theorem bilateralShift_polarFactor_comp_modulus
    (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) :
    bilateralShift (fun i ↦ (S i).polarFactor) (isUniformlyBounded_polarFactor S) ∘L
      (bilateralShift S hS).modulus = bilateralShift S hS := by
  rw [bilateralShift_polarFactor S hS]
  exact (bilateralShift S hS).polarFactor_comp_modulus

/-- A bilateral weighted shift is unitary iff every weight `S i` is unitary. -/
theorem bilateralShift_mem_unitary_iff (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) :
    bilateralShift S hS ∈ unitary (l2Z H →L[ℂ] l2Z H) ↔
      ∀ i : ℤ, S i ∈ unitary (H →L[ℂ] H) := by
  rw [bilateralShift_eq_unweightedShift_comp_diagOp]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hD : diagOp (fun j ↦ S (j + 1)) (hS.shift 1) ∈ unitary (l2Z H →L[ℂ] l2Z H) := by
      have hFu := Unitary.star_mem (unweightedShift_mem_unitary (H := H))
      have hmul := (unitary (l2Z H →L[ℂ] l2Z H)).mul_mem hFu h
      have hF' := Unitary.mem_iff.1 (unweightedShift_mem_unitary (H := H))
      simp only [star_eq_adjoint, mul_def] at hmul hF'
      rwa [← comp_assoc, hF'.1, one_def, id_comp] at hmul
    have hD' := (diagOp_mem_unitary_iff _ _).1 hD (i - 1)
    simpa only [sub_add_cancel] using hD'
  · have hD : diagOp (fun j ↦ S (j + 1)) (hS.shift 1) ∈ unitary (l2Z H →L[ℂ] l2Z H) :=
      (diagOp_mem_unitary_iff _ _).2 fun j ↦ h (j + 1)
    rw [← mul_def]
    exact (unitary (l2Z H →L[ℂ] l2Z H)).mul_mem unweightedShift_mem_unitary hD

/-- A bilateral weighted shift with unitary weights is unitary. -/
theorem bilateralShift_mem_unitary (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (hu : ∀ i : ℤ, S i ∈ unitary (H →L[ℂ] H)) :
    bilateralShift S hS ∈ unitary (l2Z H →L[ℂ] l2Z H) :=
  (bilateralShift_mem_unitary_iff S hS).2 hu

/-- A bilateral weighted shift is quasi-invertible iff every weight `S i` is quasi-invertible. -/
theorem isQuasiInvertible_bilateralShift_iff (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) :
    IsQuasiInvertible (bilateralShift S hS) ↔ ∀ i : ℤ, IsQuasiInvertible (S i) := by
  simp only [isQuasiInvertible_iff_injective, injective_iff_map_eq_zero]
  refine ⟨fun ⟨h1, h2⟩ i ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun h ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have hs : bilateralShift S hS (lp.single 2 (i - 1) x) = 0 := by
      rw [bilateralShift_single, sub_add_cancel, hx]
      exact lp.single_zero (E := fun _ : ℤ ↦ H) (p := 2) i
    have h0 := congrArg (fun z : l2Z H ↦ z (i - 1)) (h1 _ hs)
    simpa only [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] using h0
  · have hs : ((bilateralShift S hS)†) (lp.single 2 i x) = 0 := by
      ext j
      rw [bilateralShift_adjoint_apply, lp.coeFn_zero, Pi.zero_apply]
      rcases eq_or_ne (j + 1) i with hij | hij
      · rw [hij, lp.single_apply_self, hx]
      · simp [Pi.single_eq_of_ne hij]
    have h0 := congrArg (fun z : l2Z H ↦ z i) (h2 _ hs)
    simpa only [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] using h0
  · ext i
    have hi := congrArg (fun z : l2Z H ↦ z (i + 1)) hx
    rw [bilateralShift_apply, add_sub_cancel_right, lp.coeFn_zero, Pi.zero_apply] at hi
    exact (h (i + 1)).1 (x i) hi
  · ext i
    have hi := congrArg (fun z : l2Z H ↦ z (i - 1)) hx
    rw [bilateralShift_adjoint_apply, sub_add_cancel, lp.coeFn_zero, Pi.zero_apply] at hi
    exact (h i).2 (x i) hi

/-- A bilateral weighted shift with quasi-invertible weights is quasi-invertible. -/
theorem isQuasiInvertible_bilateralShift (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (hq : ∀ i : ℤ, IsQuasiInvertible (S i)) : IsQuasiInvertible (bilateralShift S hS) :=
  (isQuasiInvertible_bilateralShift_iff S hS).2 hq

/-- If every weight `S i` is quasi-invertible, then `(bilateralShift S hS).polarFactor` is a
unitary bilateral weighted shift (with unitary weights `(S i).polarFactor`). -/
theorem polarFactor_bilateralShift_mem_unitary_of_isQuasiInvertible
    (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) (hq : ∀ i : ℤ, IsQuasiInvertible (S i)) :
    (bilateralShift S hS).polarFactor ∈ unitary (l2Z H →L[ℂ] l2Z H) := by
  rw [← bilateralShift_polarFactor S hS]
  exact bilateralShift_mem_unitary _ _ fun i ↦ (hq i).polarFactor_mem_unitary

/-- If every weight `S i` is unitary, then `bilateralShift S hS` equals its own polar factor. -/
theorem polarFactor_bilateralShift_eq_self_of_mem_unitary
    (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (hu : ∀ i : ℤ, S i ∈ unitary (H →L[ℂ] H)) :
    (bilateralShift S hS).polarFactor = bilateralShift S hS := by
  rw [← bilateralShift_polarFactor S hS]
  exact bilateralShift_congr (funext fun i ↦ polarFactor_eq_self_of_mem_unitary (hu i)) _ _

end PolarDecomposition

end Papers.arxiv_2402_08770
