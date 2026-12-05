module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frederik Uy, Dorian A. Gangloff,
   "Qudit-based quantum error-correcting codes from irreducible representations of SU(d)",
   arXiv:2410.02407 (v1), https://arxiv.org/abs/2410.02407. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RepresentationTheory.Character
public import Papers.arxiv_2410_02407.Defs
public import TauCeti.RepresentationTheory.Pi.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Heisenberg–Weyl Group Embedding and Branching Rules for `Sym^N(ℂ^d)`

Formalization of the Heisenberg–Weyl representation theory, parity obstruction for even `d`,
embedding `HW(d) ↪ SU(d)` for odd `d`, counterexample to the swapped-exponent formula, character
evaluation on the centre of `HW(d)`, the branching rule decomposition of `π_{d;N}|_{HW(d)}`, and
the existence of valid covariant code spaces whenever `N ≡ 1 (mod d)`.

All proofs use standard Lean axioms only.

## Main declarations

- `det_quditPhase_of_even`, `hwMatrix_not_subset_specialUnitaryGroup_of_even`.
- `hwToSU`, `hwToSU_injective`, `symSUdRep_comp_hwToSU`.
- `literalHWMap`, `literalHWMap_not_multiplicative`.
- `hwRep_injective`, `hwRep_character`, `hwRep_isIrreducible`.
- `symHWRep_character_center`, `symSUdRep_character_center`.
- `branching_multiplicity`, `branching_dvd_choose`, `branching_intertwining_finrank`,
  `symHWRepEquivPi`, `symHWRep_equiv_directSum`, `symHWRep_equiv_directSum_of_coprime`.
- `finrank_intertwining_hwRep_one_pos`, `exists_valid_code_of_mod_one`.

## Source correspondence

- `ms.tex:180–199`: `hwRep` characters (`Eq. (190)`), `literalHWMap` discrepancy (`Eq. (180)`),
  and even-`d` determinant obstruction (`det Z_d = -1`).
- `ms.tex:228–235` (`\label{character Heis centre}`, Lemma 1): `symHWRep_character_center`,
  `symSUdRep_character_center`.
- `ms.tex:248–255` (`\label{branching rules}`, Theorem 2): `branching_multiplicity`,
  `symHWRep_equiv_directSum`, `symHWRep_equiv_directSum_of_coprime`.
- `ms.tex:273–276` (`\label{valid code spaces}`, Corollary 3): `exists_valid_code_of_mod_one`.

## Formalization Notes

- `literalHWMap_not_multiplicative` disproves the literal formula at `ms.tex:180` for every
  `d ≥ 2` and `z ∈ (ZMod d)ˣ`.
-/

public section

namespace Papers.arxiv_2410_02407

open scoped ComplexConjugate InnerProductSpace Matrix Papers.arxiv_2410_02407

/-! ### Auxiliary root-of-unity, modular-sum, and Euclidean-linear helpers -/

private theorem sum_zmod_eq_choose (d : ℕ) [NeZero d] :
    ∑ k : ZMod d, k = ((d * (d - 1) / 2 : ℕ) : ZMod d) := by
  let e : Fin d ≃ ZMod d :=
    { toFun := fun i => (i.val : ZMod d)
      invFun := fun k => ⟨k.val, k.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun k => ZMod.natCast_zmod_val k }
  have h1 : ∑ k : ZMod d, k = ∑ i ∈ Finset.range d, (i : ZMod d) := by
    calc
      ∑ k : ZMod d, k = ∑ i : Fin d, (i.val : ZMod d) :=
        (Fintype.sum_equiv e (fun i : Fin d => (i.val : ZMod d)) (fun k : ZMod d => k)
          (fun _ => rfl)).symm
      _ = ∑ i ∈ Finset.range d, (i : ZMod d) :=
        Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ZMod d)) d
  rw [h1, ← Nat.cast_sum, Finset.sum_range_id]

private theorem sum_zmod_of_odd {d : ℕ} [NeZero d] (hd : Odd d) :
    ∑ k : ZMod d, k = 0 := by
  obtain ⟨m, rfl⟩ := hd
  rw [sum_zmod_eq_choose]
  have hdiv : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
    have hmul : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
      simp only [Nat.add_sub_cancel]
      ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem sum_zmod_of_even {d : ℕ} [NeZero d] (hd : Even d) :
    ∑ k : ZMod d, k = ((d / 2 : ℕ) : ZMod d) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨m, rfl⟩ := hd
  have hm : 0 < m := by omega
  rw [sum_zmod_eq_choose]
  have hhalf : (m + m) / 2 = m := by omega
  have hmul : (m + m) * (m + m - 1) / 2 = (m + m) * (m - 1) + m := by
    have heq : (m + m) * (m + m - 1) = 2 * ((m + m) * (m - 1) + m) := by
      cases m with
      | zero => omega
      | succ k =>
        have h1 : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
        have h2 : k + 1 - 1 = k := by omega
        rw [h1, h2]
        ring
    rw [heq, Nat.mul_div_cancel_left _ (by omega)]
  rw [hmul, hhalf, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

private theorem sum_rootOfUnity_mul {d : ℕ} [NeZero d] (c : ZMod d) :
    ∑ r : ZMod d, WeylHeisenberg.rootOfUnity (r * c) = if c = 0 then (d : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [ZMod.card]
  · simp only [hc, ↓reduceIte]
    have hshift :
        WeylHeisenberg.rootOfUnity c * ∑ r : ZMod d, WeylHeisenberg.rootOfUnity (r * c) =
          ∑ r : ZMod d, WeylHeisenberg.rootOfUnity (r * c) := by
      rw [Finset.mul_sum]
      calc
        ∑ r : ZMod d, WeylHeisenberg.rootOfUnity c * WeylHeisenberg.rootOfUnity (r * c)
            = ∑ r : ZMod d, WeylHeisenberg.rootOfUnity ((r + 1) * c) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← WeylHeisenberg.rootOfUnity_add]
              congr 1
              ring
        _ = ∑ r : ZMod d, WeylHeisenberg.rootOfUnity (r * c) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) _ _ (fun _ => rfl)
    have hne : WeylHeisenberg.rootOfUnity c - 1 ≠ 0 := by
      rw [sub_ne_zero, ne_eq, WeylHeisenberg.rootOfUnity_eq_one_iff]
      exact hc
    have hzero :
        (WeylHeisenberg.rootOfUnity c - 1) *
          ∑ r : ZMod d, WeylHeisenberg.rootOfUnity (r * c) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left hne

private theorem rootOfUnity_ne_zero {d : ℕ} (a : ZMod d) :
    WeylHeisenberg.rootOfUnity a ≠ 0 := by
  rw [WeylHeisenberg.rootOfUnity_def]
  exact Complex.exp_ne_zero _

private theorem toEuclideanLin_apply_ofLp {d : ℕ} [NeZero d]
    (M : Matrix (ZMod d) (ZMod d) ℂ) (v : QuditSpace d) (j : ZMod d) :
    (Matrix.toEuclideanLin M v).ofLp j = ∑ k : ZMod d, M j k * v.ofLp k := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.single]
  · intro i _ hij
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, Ne.symm hij]
  · intro hj
    exact absurd (Finset.mem_univ _) hj

/-! ### Even-`d` determinant obstruction -/

/-- For even `d > 0`, the qudit phase matrix `Z_d` has determinant `-1`. -/
theorem det_quditPhase_of_even {d : ℕ} [NeZero d] (hd : Even d) :
    (Matrix.quditPhase d).det = -1 := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [Matrix.quditPhase_def, Matrix.det_diagonal, WeylHeisenberg.rootOfUnity_prod,
    sum_zmod_of_even hd, WeylHeisenberg.rootOfUnity_def]
  obtain ⟨m, rfl⟩ := hd
  have hm : 0 < m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  have hval : ((m : ZMod (m + m)).val : ℂ) = (m : ℂ) := by
    rw [ZMod.val_natCast_of_lt (by omega)]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hhalf, hval]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((m + m : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast
    field_simp [hmC]
    ring
  rw [hexp, Complex.exp_pi_mul_I]

/-- For even `d > 0`, `Z_d` does not belong to `SU(d)`. -/
theorem quditPhase_not_mem_specialUnitaryGroup_of_even {d : ℕ} [NeZero d] (hd : Even d) :
    Matrix.quditPhase d ∉ Matrix.specialUnitaryGroup (ZMod d) ℂ := by
  intro hmem
  have hdet : (Matrix.quditPhase d).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hmem).2
  rw [det_quditPhase_of_even hd] at hdet
  norm_num at hdet

/-- For even `d > 0` and any `z ∈ (ZMod d)ˣ`, the image of `hwMatrix d z` is not contained in
`SU(d)`, because `Z_d = hwMatrix d z ⟨z⁻¹, 0, 0⟩` has determinant `-1`. -/
theorem hwMatrix_not_subset_specialUnitaryGroup_of_even {d : ℕ} [NeZero d] (hd : Even d)
    (z : (ZMod d)ˣ) :
    ∃ g : TauCeti.HeisenbergGroup (ZMod d),
      hwMatrix d z g ∉ Matrix.specialUnitaryGroup (ZMod d) ℂ := by
  refine ⟨⟨z⁻¹.1, 0, 0⟩, ?_⟩
  have hZ : hwMatrix d z ⟨z⁻¹.1, 0, 0⟩ = Matrix.quditPhase d := by
    rw [hwMatrix_def]
    simp [Matrix.weylHeisenberg_zero_one]
  rw [hZ]
  exact quditPhase_not_mem_specialUnitaryGroup_of_even hd

/-! ### Odd-`d` embedding `HW(d) ↪ SU(d)` -/

/-- For odd `d`, the qudit phase matrix `Z_d` has determinant `1`. -/
theorem det_quditPhase_of_odd {d : ℕ} [NeZero d] (hd : Odd d) :
    (Matrix.quditPhase d).det = 1 := by
  rw [Matrix.quditPhase_def, Matrix.det_diagonal, WeylHeisenberg.rootOfUnity_prod,
    sum_zmod_of_odd hd, WeylHeisenberg.rootOfUnity_zero]

/-- For odd `d`, the qudit shift matrix `X_d` has determinant `1`. -/
theorem det_quditShift_of_odd {d : ℕ} [NeZero d] (hd : Odd d) :
    (Matrix.quditShift d).det = 1 := by
  let σ : Equiv.Perm (ZMod d) := (Equiv.addRight (1 : ZMod d)).symm
  have hperm : Matrix.quditShift d = Matrix.submatrix (1 : Matrix (ZMod d) (ZMod d) ℂ) σ id := by
    ext y x
    simp only [Matrix.quditShift_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, σ,
      Equiv.addRight_symm_apply]
    refine if_congr ?_ rfl rfl
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  have hsign : (Matrix.quditShift d).det = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    rw [hperm, Matrix.det_permute, Matrix.det_one, mul_one]
  have hpow : (Matrix.quditShift d).det ^ d = 1 := by
    rw [← Matrix.det_pow, Matrix.quditShift_pow_self, Matrix.det_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
  · rw [hsign, h1]
    simp
  · rw [hsign, hneg] at hpow
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, hd.neg_one_pow] at hpow
    norm_num at hpow

/-- For odd `d`, every matrix `hwMatrix d z g` belongs to `SU(d)`. -/
theorem hwMatrix_mem_specialUnitaryGroup {d : ℕ} [NeZero d] (hd : Odd d) (z : (ZMod d)ˣ)
    (g : TauCeti.HeisenbergGroup (ZMod d)) :
    hwMatrix d z g ∈ Matrix.specialUnitaryGroup (ZMod d) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, hwMatrix_def]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    have hU := Matrix.mem_unitaryGroup_iff'.mp
      (Matrix.weylHeisenberg_mem_unitaryGroup g.y (g.x * z.1))
    rw [star_smul, Matrix.smul_mul, mul_smul_comm, smul_smul,
      WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add, neg_add_cancel,
      WeylHeisenberg.rootOfUnity_zero, one_smul]
    exact hU
  · rw [Matrix.det_smul, ZMod.card, WeylHeisenberg.rootOfUnity_pow, ZMod.natCast_self,
      zero_mul, WeylHeisenberg.rootOfUnity_zero, one_mul, Matrix.weylHeisenberg_def,
      Matrix.det_mul, Matrix.det_pow, Matrix.det_pow, det_quditShift_of_odd hd,
      det_quditPhase_of_odd hd, one_pow, one_pow, mul_one]

/-- The group homomorphism `HW(d) →* SU(d)` induced by `hwMatrix d z` for odd `d`. -/
noncomputable def hwToSU (d : ℕ) [NeZero d] (hd : Odd d) (z : (ZMod d)ˣ) :
    TauCeti.HeisenbergGroup (ZMod d) →* Matrix.specialUnitaryGroup (ZMod d) ℂ where
  toFun g := ⟨hwMatrix d z g, hwMatrix_mem_specialUnitaryGroup hd z g⟩
  map_one' := Subtype.ext (hwMatrix_one d z)
  map_mul' g h := Subtype.ext (hwMatrix_mul d z g h)

@[simp]
theorem hwToSU_apply_coe {d : ℕ} [NeZero d] (hd : Odd d) (z : (ZMod d)ˣ)
    (g : TauCeti.HeisenbergGroup (ZMod d)) :
    ((hwToSU d hd z g : Matrix.specialUnitaryGroup (ZMod d) ℂ) : Matrix (ZMod d) (ZMod d) ℂ) =
      hwMatrix d z g := by
  rfl

/-- Restricting the `SU(d)` symmetric-power representation along `hwToSU d hd 1` recovers
`symHWRep d N`. -/
theorem symSUdRep_comp_hwToSU {d N : ℕ} [NeZero d] (hd : Odd d) :
    (symSUdRep d N).comp (hwToSU d hd 1) = symHWRep d N := by
  ext g ψ f
  simp [symSUdRep_apply, symHWRep_apply]

/-! ### Counterexample to the literal swapped-exponent map -/

/-- Literal map `⟨a, b, c⟩ ↦ ζ_d^{cz} X_d^a Z_d^{bz}` on `TauCeti.HeisenbergGroup (ZMod d)`. -/
noncomputable def literalHWMap (d : ℕ) [NeZero d] (z : (ZMod d)ˣ)
    (g : TauCeti.HeisenbergGroup (ZMod d)) : Matrix (ZMod d) (ZMod d) ℂ :=
  WeylHeisenberg.rootOfUnity (g.z * z.1) •
    (Matrix.quditShift d ^ g.x.val * Matrix.quditPhase d ^ (g.y * z.1).val)

theorem literalHWMap_def (d : ℕ) [NeZero d] (z : (ZMod d)ˣ)
    (g : TauCeti.HeisenbergGroup (ZMod d)) :
    literalHWMap d z g =
      WeylHeisenberg.rootOfUnity (g.z * z.1) •
        (Matrix.quditShift d ^ g.x.val * Matrix.quditPhase d ^ (g.y * z.1).val) := by
  rfl

/-- For every `d ≥ 2` and `z ∈ (ZMod d)ˣ`, `literalHWMap d z` is not multiplicative on
`TauCeti.HeisenbergGroup (ZMod d)`. -/
theorem literalHWMap_not_multiplicative {d : ℕ} [NeZero d] (hd : 2 ≤ d) (z : (ZMod d)ˣ) :
    literalHWMap d z ((⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod d)) * ⟨0, 1, 0⟩) ≠
      literalHWMap d z ⟨1, 0, 0⟩ * literalHWMap d z ⟨0, 1, 0⟩ := by
  intro heq
  have hmul :
      (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod d)) * ⟨0, 1, 0⟩ = ⟨1, 1, 1⟩ := by
    cases h : (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod d)) * ⟨0, 1, 0⟩ with
    | mk x y w =>
      have hx : x = 1 := by
        simpa [h] using TauCeti.HeisenbergGroup.mul_x
          (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod d)) ⟨0, 1, 0⟩
      have hy : y = 1 := by
        simpa [h] using TauCeti.HeisenbergGroup.mul_y
          (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod d)) ⟨0, 1, 0⟩
      have hw : w = 1 := by
        simpa [h] using TauCeti.HeisenbergGroup.mul_z
          (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod d)) ⟨0, 1, 0⟩
      subst hx; subst hy; subst hw; rfl
  have hlhs :
      literalHWMap d z ((⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod d)) * ⟨0, 1, 0⟩) =
        WeylHeisenberg.rootOfUnity z.1 • Matrix.weylHeisenberg (1 : ZMod d) z.1 := by
    rw [hmul, literalHWMap_def]
    simp only [one_mul, Matrix.weylHeisenberg_def]
  have hrhs :
      literalHWMap d z ⟨1, 0, 0⟩ * literalHWMap d z ⟨0, 1, 0⟩ =
        Matrix.weylHeisenberg (1 : ZMod d) z.1 := by
    rw [literalHWMap_def, literalHWMap_def]
    simp [Matrix.weylHeisenberg_def]
  rw [hlhs, hrhs] at heq
  have hentry := congrArg (fun M : Matrix (ZMod d) (ZMod d) ℂ => M 1 0) heq
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.weylHeisenberg_apply, zero_add, ↓reduceIte,
    mul_zero, WeylHeisenberg.rootOfUnity_zero, mul_one] at hentry
  rw [WeylHeisenberg.rootOfUnity_eq_one_iff] at hentry
  have h10 : (1 : ZMod d) ≠ 0 := by
    have : Fact (1 < d) := ⟨by omega⟩
    exact one_ne_zero
  have hz0 : (1 : ZMod d) = 0 := by
    calc
      (1 : ZMod d) = z.1 * z⁻¹.1 := by simp
      _ = 0 * z⁻¹.1 := by rw [hentry]
      _ = 0 := zero_mul _
  exact h10 hz0

/-! ### Faithfulness, character, and irreducibility of `hwRep d z` -/

/-- The matrix map `hwMatrix d z` is injective for every `d ≥ 1` and `z ∈ (ZMod d)ˣ`. -/
theorem hwMatrix_injective {d : ℕ} [NeZero d] (z : (ZMod d)ˣ) :
    Function.Injective (hwMatrix d z) := by
  intro g h hgh
  have htr :
      ((Matrix.weylHeisenberg g.y (g.x * z.1))ᴴ * hwMatrix d z g).trace =
        ((Matrix.weylHeisenberg g.y (g.x * z.1))ᴴ * hwMatrix d z h).trace := by
    rw [hgh]
  simp only [hwMatrix_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_conjTranspose_weylHeisenberg_mul, and_self, ↓reduceIte] at htr
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hcond : g.y = h.y ∧ g.x * z.1 = h.x * z.1 := by
    by_contra hc
    simp only [hc, ↓reduceIte, mul_zero] at htr
    exact mul_ne_zero (rootOfUnity_ne_zero _) hd0 htr
  have hy : g.y = h.y := hcond.1
  have hx : g.x = h.x := by
    calc
      g.x = g.x * z.1 * z⁻¹.1 := by simp [mul_assoc]
      _ = h.x * z.1 * z⁻¹.1 := by rw [hcond.2]
      _ = h.x := by simp [mul_assoc]
  simp only [hcond] at htr
  have hroot :
      WeylHeisenberg.rootOfUnity (g.z * z.1) = WeylHeisenberg.rootOfUnity (h.z * z.1) :=
    mul_right_cancel₀ hd0 (by simpa using htr)
  have hzz : g.z * z.1 = h.z * z.1 := WeylHeisenberg.rootOfUnity_injective hroot
  have hz : g.z = h.z := by
    calc
      g.z = g.z * z.1 * z⁻¹.1 := by simp [mul_assoc]
      _ = h.z * z.1 * z⁻¹.1 := by rw [hzz]
      _ = h.z := by simp [mul_assoc]
  cases g
  cases h
  simp only at hx hy hz
  subst hx; subst hy; subst hz
  rfl

/-- For odd `d` and any `z ∈ (ZMod d)ˣ`, the embedding `hwToSU d hd z : HW(d) →* SU(d)` is
injective. -/
theorem hwToSU_injective {d : ℕ} [NeZero d] (hd : Odd d) (z : (ZMod d)ˣ) :
    Function.Injective (hwToSU d hd z) := by
  intro g h hgh
  exact hwMatrix_injective z (congrArg Subtype.val hgh)

/-- The representation `hwRep d z` is faithful for every `d ≥ 1` and `z ∈ (ZMod d)ˣ`. -/
theorem hwRep_injective {d : ℕ} [NeZero d] (z : (ZMod d)ˣ) :
    Function.Injective (hwRep d z) := by
  intro g h hgh
  have hmat : hwMatrix d z g = hwMatrix d z h :=
    Matrix.toEuclideanLin.injective (by simpa [hwRep_apply] using hgh)
  exact hwMatrix_injective z hmat

/-- Character of `hwRep d z`: supported on the centre `x = 0 ∧ y = 0` with value
`d * ζ_d^{g.z * z}`. -/
theorem hwRep_character {d : ℕ} [NeZero d] (z : (ZMod d)ˣ)
    (g : TauCeti.HeisenbergGroup (ZMod d)) :
    (hwRep d z).character g =
      if g.x = 0 ∧ g.y = 0 then (d : ℂ) * WeylHeisenberg.rootOfUnity (g.z * z.1) else 0 := by
  rw [Representation.character, hwRep_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (ZMod d) ℂ).toBasis,
    LinearMap.toMatrix_toLin, hwMatrix_def, Matrix.trace_smul, Matrix.trace_weylHeisenberg,
    smul_eq_mul]
  have hiff : (g.y = 0 ∧ g.x * z.1 = 0) ↔ (g.x = 0 ∧ g.y = 0) := by
    constructor
    · rintro ⟨hy, hxz⟩
      refine ⟨?_, hy⟩
      calc
        g.x = g.x * z.1 * z⁻¹.1 := by simp [mul_assoc]
        _ = 0 := by rw [hxz, zero_mul]
    · rintro ⟨hx, hy⟩
      exact ⟨hy, by rw [hx, zero_mul]⟩
  rw [if_congr hiff rfl rfl]
  split_ifs <;> ring

/-- Action of `hwRep d z g` on a logical basis ket `|k⟩_L`. -/
theorem hwRep_logicalKet {d : ℕ} [NeZero d] (z : (ZMod d)ˣ)
    (g : TauCeti.HeisenbergGroup (ZMod d)) (k : ZMod d) :
    hwRep d z g (logicalKet k) =
      WeylHeisenberg.rootOfUnity (g.z * z.1 + (g.x * z.1) * k) • logicalKet (k + g.y) := by
  ext j
  rw [hwRep_apply, hwMatrix_def, toEuclideanLin_apply_ofLp]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.weylHeisenberg_apply, logicalKet_apply,
    PiLp.smul_apply]
  rw [Finset.sum_eq_single k]
  · by_cases hj : j = k + g.y
    · simp [hj, WeylHeisenberg.rootOfUnity_add]
    · simp [hj]
  · intro l _ hlk
    simp [hlk]
  · intro hk
    exact absurd (Finset.mem_univ _) hk

private theorem hwRep_phase_apply {d : ℕ} [NeZero d] (z : (ZMod d)ˣ) (r : ZMod d)
    (v : QuditSpace d) (j : ZMod d) :
    (hwRep d z ⟨r, 0, 0⟩ v).ofLp j = WeylHeisenberg.rootOfUnity (r * z.1 * j) * v.ofLp j := by
  rw [hwRep_apply, hwMatrix_def, zero_mul, WeylHeisenberg.rootOfUnity_zero, one_smul,
    toEuclideanLin_apply_ofLp]
  simp only [Matrix.weylHeisenberg_apply, add_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    simp [Ne.symm hlj]
  · intro hj
    exact absurd (Finset.mem_univ _) hj

/-- Each representation `hwRep d z` (`z ∈ (ZMod d)ˣ`) of `HW(d)` is irreducible. -/
theorem hwRep_isIrreducible {d : ℕ} [NeZero d] (z : (ZMod d)ˣ) :
    Representation.IsIrreducible (hwRep d z) := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
  refine
    { exists_pair_ne := ⟨⊥, ⊤, ?_⟩
      eq_bot_or_eq_top := fun S => ?_ }
  · intro h
    have h0 : (hwRep d z).asModuleEquiv.symm (logicalKet (0 : ZMod d)) = 0 := by
      have : (hwRep d z).asModuleEquiv.symm (logicalKet (0 : ZMod d)) ∈
          (⊥ : Submodule (MonoidAlgebra ℂ (TauCeti.HeisenbergGroup (ZMod d)))
            (hwRep d z).asModule) := by
        rw [h]
        trivial
      simpa using this
    have h1 : logicalKet (0 : ZMod d) = 0 := by
      simpa using congrArg (hwRep d z).asModuleEquiv h0
    have h2 := congrArg (fun v : QuditSpace d => v 0) h1
    simp at h2
  · by_cases hS : S = ⊥
    · exact Or.inl hS
    · right
      have hex : ∃ x ∈ S, x ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hS
        exact le_antisymm (fun x hx => by simp [hall x hx]) bot_le
      obtain ⟨x, hxS, hx0⟩ := hex
      set v : QuditSpace d := (hwRep d z).asModuleEquiv x
      have hv0 : v ≠ 0 := fun hv =>
        hx0 ((hwRep d z).asModuleEquiv.injective (by simpa [v] using hv))
      have hexk : ∃ k : ZMod d, v k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv0 (by ext k; exact hall k)
      obtain ⟨k, hvk⟩ := hexk
      let proj : MonoidAlgebra ℂ (TauCeti.HeisenbergGroup (ZMod d)) :=
        ∑ r : ZMod d, MonoidAlgebra.single (⟨r, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod d))
          (WeylHeisenberg.rootOfUnity (-(r * z.1 * k)))
      have hprojS : proj • x ∈ S := S.smul_mem proj hxS
      have hproj_eq :
          (hwRep d z).asModuleEquiv (proj • x) = ((d : ℂ) * v k) • logicalKet k := by
        rw [Representation.asModuleEquiv_map_smul, map_sum]
        ext j
        simp only [LinearMap.sum_apply, Representation.asAlgebraHom_single, LinearMap.smul_apply,
          WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, hwRep_phase_apply,
          logicalKet_apply]
        have hsum :
            ∑ r : ZMod d,
              WeylHeisenberg.rootOfUnity (-(r * z.1 * k)) *
                (WeylHeisenberg.rootOfUnity (r * z.1 * j) * v.ofLp j) =
              (∑ r : ZMod d, WeylHeisenberg.rootOfUnity (r * (z.1 * (j - k)))) * v.ofLp j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← mul_assoc, ← WeylHeisenberg.rootOfUnity_add]
          congr 2
          ring
        rw [hsum, sum_rootOfUnity_mul]
        have hiff : z.1 * (j - k) = 0 ↔ j = k := by
          constructor
          · intro h0
            have hjk : j - k = 0 := by
              calc
                j - k = z⁻¹.1 * (z.1 * (j - k)) := by simp [← mul_assoc]
                _ = 0 := by rw [h0, mul_zero]
            exact sub_eq_zero.mp hjk
          · rintro rfl
            simp
        by_cases hjk : j = k
        · subst hjk
          simp
        · have hne : z.1 * (j - k) ≠ 0 := fun hc => hjk (hiff.mp hc)
          simp [hjk, hne]
      have hketk : (hwRep d z).asModuleEquiv.symm (logicalKet k) ∈ S := by
        have hscalar : ((d : ℂ) * v k) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d)) hvk
        have hsmul :
            algebraMap ℂ (MonoidAlgebra ℂ (TauCeti.HeisenbergGroup (ZMod d)))
              ((d : ℂ) * v k)⁻¹ • (proj • x) ∈ S := S.smul_mem _ hprojS
        have heq :
            algebraMap ℂ (MonoidAlgebra ℂ (TauCeti.HeisenbergGroup (ZMod d)))
              ((d : ℂ) * v k)⁻¹ • (proj • x) =
              (hwRep d z).asModuleEquiv.symm (logicalKet k) := by
          apply (hwRep d z).asModuleEquiv.injective
          rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul, hproj_eq,
            AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
            one_apply_eq_self, smul_smul, inv_mul_cancel₀ hscalar, one_smul]
        rw [← heq]
        exact hsmul
      have hket_all : ∀ j : ZMod d, (hwRep d z).asModuleEquiv.symm (logicalKet j) ∈ S := by
        intro j
        have hshift :
            MonoidAlgebra.of ℂ (TauCeti.HeisenbergGroup (ZMod d)) ⟨0, j - k, 0⟩ •
              (hwRep d z).asModuleEquiv.symm (logicalKet k) =
            (hwRep d z).asModuleEquiv.symm (logicalKet j) := by
          rw [← Representation.asModuleEquiv_symm_map_rho]
          congr 1
          rw [hwRep_logicalKet]
          simp
        rw [← hshift]
        exact S.smul_mem _ hketk
      rw [eq_top_iff]
      intro y _
      set u : QuditSpace d := (hwRep d z).asModuleEquiv y
      have hu : u = ∑ j : ZMod d, u j • logicalKet j := by
        ext l
        simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
          logicalKet_apply]
        rw [Finset.sum_eq_single l]
        · simp
        · intro j _ hjl
          simp [Ne.symm hjl]
        · intro hl
          exact absurd (Finset.mem_univ _) hl
      have hy : y = ∑ j : ZMod d,
          algebraMap ℂ (MonoidAlgebra ℂ (TauCeti.HeisenbergGroup (ZMod d))) (u j) •
            (hwRep d z).asModuleEquiv.symm (logicalKet j) := by
        apply (hwRep d z).asModuleEquiv.injective
        rw [map_sum]
        calc
          (hwRep d z).asModuleEquiv y = u := rfl
          _ = ∑ j : ZMod d, u j • logicalKet j := hu
          _ = ∑ j : ZMod d, (hwRep d z).asModuleEquiv
              (algebraMap ℂ (MonoidAlgebra ℂ (TauCeti.HeisenbergGroup (ZMod d))) (u j) •
                (hwRep d z).asModuleEquiv.symm (logicalKet j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Representation.asModuleEquiv_symm_map_smul, LinearEquiv.apply_symm_apply]
      rw [hy]
      exact S.sum_mem fun j _ => S.smul_mem _ (hket_all j)

/-! ### Action of `HW(d)` on the symmetric basis and centre character -/

/-- Shifting a weight vector twice adds the shift amounts. -/
theorem shiftWeight_shiftWeight {d N : ℕ} [NeZero d] (u : WeightVec d N) (a b : ZMod d) :
    shiftWeight (shiftWeight u a) b = shiftWeight u (a + b) := by
  ext ξ
  simp [shiftWeight_apply, sub_sub, add_comm]

/-- Shifting a weight vector by `0` is the identity. -/
@[simp]
theorem shiftWeight_zero {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    shiftWeight u 0 = u := by
  ext ξ
  simp [shiftWeight_apply]

/-- Cyclic shift changes the modular weighted sum by `δ * N (mod d)`. -/
theorem weightedSum_shiftWeight {d N : ℕ} [NeZero d] (u : WeightVec d N) (δ : ZMod d) :
    weightedSum (shiftWeight u δ) = weightedSum u + δ * (N : ZMod d) := by
  simp only [weightedSum_def, shiftWeight_apply]
  have h1 :
      ∑ ξ : ZMod d, ξ * (u.1 (ξ - δ) : ZMod d) =
        ∑ ξ : ZMod d, (ξ + δ) * (u.1 ξ : ZMod d) :=
    Fintype.sum_equiv (Equiv.subRight δ) _ _ fun ξ => by
      simp [Equiv.subRight_apply]
  rw [h1]
  calc
    ∑ ξ : ZMod d, (ξ + δ) * (u.1 ξ : ZMod d)
        = (∑ ξ : ZMod d, ξ * (u.1 ξ : ZMod d)) + ∑ ξ : ZMod d, δ * (u.1 ξ : ZMod d) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ξ _ => by ring
    _ = (∑ ξ : ZMod d, ξ * (u.1 ξ : ZMod d)) + δ * ∑ ξ : ZMod d, (u.1 ξ : ZMod d) := by
          rw [← Finset.mul_sum]
    _ = (∑ ξ : ZMod d, ξ * (u.1 ξ : ZMod d)) + δ * (N : ZMod d) := by
          rw [← Nat.cast_sum, u.2]

private theorem sum_tuple_eq_weightedSum {d N : ℕ} [NeZero d] (f : Fin N → ZMod d) :
    ∑ m : Fin N, f m = weightedSum (countOf f) := by
  rw [weightedSum_def]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
    (t := (Finset.univ : Finset (ZMod d))) (g := f) (fun _ _ => Finset.mem_univ _) (f := f)
  rw [← hfib]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  calc
    ∑ m ∈ Finset.univ.filter fun m : Fin N => f m = ξ, f m
        = ∑ _m ∈ Finset.univ.filter fun m : Fin N => f m = ξ, ξ :=
          Finset.sum_congr rfl fun m hm => (Finset.mem_filter.mp hm).2
    _ = (Finset.univ.filter fun m : Fin N => f m = ξ).card • ξ := Finset.sum_const ξ
    _ = ξ * ((countOf f).1 ξ : ZMod d) := by
          rw [countOf_apply, nsmul_eq_mul, mul_comm]

private theorem countOf_sub_const_eq_iff {d N : ℕ} [NeZero d] (f : Fin N → ZMod d) (a : ZMod d)
    (u : WeightVec d N) :
    countOf (fun m => f m - a) = u ↔ countOf f = shiftWeight u a := by
  constructor
  · intro h
    ext ξ
    have hξ := congrArg (fun w : WeightVec d N => w.1 (ξ - a)) h
    simp only [countOf_apply, shiftWeight_apply] at hξ ⊢
    rw [← hξ]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hm => by rw [hm], fun hm => by linear_combination hm⟩
  · intro h
    ext ξ
    have hξ := congrArg (fun w : WeightVec d N => w.1 (ξ + a)) h
    simp only [countOf_apply, shiftWeight_apply, add_sub_cancel_right] at hξ ⊢
    rw [← hξ]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hm => by linear_combination hm, fun hm => by rw [hm, add_sub_cancel_right]⟩

/-- Action of a tensor-power Weyl–Heisenberg operator `(X_d^a Z_d^b)^{⊗ N}` on `|S_u⟩`. -/
theorem symRepOp_weylHeisenberg_symBasisVec {d N : ℕ} [NeZero d] (a b : ZMod d)
    (u : WeightVec d N) :
    symRepOp (Matrix.weylHeisenberg a b) (symBasisVec u) =
      WeylHeisenberg.rootOfUnity (b * weightedSum u) • symBasisVec (shiftWeight u a) := by
  apply Subtype.ext
  ext f
  simp only [symRepOp_coe_apply, Matrix.weylHeisenberg_apply, symBasisVec_coe_apply,
    SetLike.val_smul, PiLp.smul_apply, smul_eq_mul]
  let g₀ : Fin N → ZMod d := fun m => f m - a
  rw [Finset.sum_eq_single g₀]
  · have hprod :
        ∏ m : Fin N, (if f m = g₀ m + a then WeylHeisenberg.rootOfUnity (b * g₀ m) else 0) =
          WeylHeisenberg.rootOfUnity (b * weightedSum (countOf g₀)) := by
      calc
        ∏ m : Fin N, (if f m = g₀ m + a then WeylHeisenberg.rootOfUnity (b * g₀ m) else 0)
            = ∏ m : Fin N, WeylHeisenberg.rootOfUnity (b * g₀ m) := by
              refine Finset.prod_congr rfl fun m _ => ?_
              simp [g₀]
        _ = WeylHeisenberg.rootOfUnity (∑ m : Fin N, b * g₀ m) :=
              WeylHeisenberg.rootOfUnity_prod _ _
        _ = WeylHeisenberg.rootOfUnity (b * ∑ m : Fin N, g₀ m) := by rw [Finset.mul_sum]
        _ = WeylHeisenberg.rootOfUnity (b * weightedSum (countOf g₀)) := by
              rw [sum_tuple_eq_weightedSum]
    rw [hprod]
    by_cases hgu : countOf g₀ = u
    · have hfu : countOf f = shiftWeight u a := (countOf_sub_const_eq_iff f a u).mp hgu
      simp [hgu, hfu]
    · have hfu : countOf f ≠ shiftWeight u a := fun hc =>
        hgu ((countOf_sub_const_eq_iff f a u).mpr hc)
      simp [hgu, hfu]
  · intro g _ hgg₀
    have hex : ∃ m : Fin N, f m ≠ g m + a := by
      by_contra hall
      push Not at hall
      apply hgg₀
      funext m
      have hm := hall m
      simp only [g₀]
      linear_combination -hm
    obtain ⟨m, hm⟩ := hex
    have hprod :
        ∏ i : Fin N, (if f i = g i + a then WeylHeisenberg.rootOfUnity (b * g i) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
    rw [hprod, zero_mul]
  · intro hg₀
    exact absurd (Finset.mem_univ _) hg₀

/-- Action of `X̄_d` on `|S_u⟩` cyclically shifts the weight vector by `1`. -/
theorem opX_symBasisVec {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    opX d N (symBasisVec u) = symBasisVec (shiftWeight u 1) := by
  rw [opX_def, ← Matrix.weylHeisenberg_one_zero, symRepOp_weylHeisenberg_symBasisVec]
  simp

/-- Action of `Z̄_d` on `|S_u⟩` multiplies by `ζ_d^{weightedSum u}`. -/
theorem opZ_symBasisVec {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    opZ d N (symBasisVec u) =
      WeylHeisenberg.rootOfUnity (weightedSum u) • symBasisVec u := by
  rw [opZ_def, ← Matrix.weylHeisenberg_zero_one, symRepOp_weylHeisenberg_symBasisVec]
  simp

/-- Action of `symHWRep d N g` on a symmetric basis vector `|S_u⟩`. -/
theorem symHWRep_symBasisVec {d N : ℕ} [NeZero d] (g : TauCeti.HeisenbergGroup (ZMod d))
    (u : WeightVec d N) :
    symHWRep d N g (symBasisVec u) =
      WeylHeisenberg.rootOfUnity ((N : ZMod d) * g.z + g.x * weightedSum u) •
        symBasisVec (shiftWeight u g.y) := by
  rw [symHWRep_apply, hwMatrix_def]
  simp only [Units.val_one, mul_one]
  rw [symRepOp_smul, LinearMap.smul_apply, symRepOp_weylHeisenberg_symBasisVec, smul_smul,
    WeylHeisenberg.rootOfUnity_pow, ← WeylHeisenberg.rootOfUnity_add]

/-- Character of `π_{d;N}|_{HW(d)}` on the centre `⟨0, 0, l⟩` of `HW(d)`. -/
theorem symHWRep_character_center {d N : ℕ} [NeZero d] (l : ZMod d) :
    (symHWRep d N).character ⟨0, 0, l⟩ =
      (Nat.choose (N + d - 1) N : ℂ) * WeylHeisenberg.rootOfUnity ((N : ZMod d) * l) := by
  rw [Representation.character]
  have hop :
      symHWRep d N ⟨0, 0, l⟩ =
        WeylHeisenberg.rootOfUnity l ^ N • (LinearMap.id : symSpace d N →ₗ[ℂ] symSpace d N) := by
    rw [symHWRep_apply, hwMatrix_def]
    simp [Matrix.weylHeisenberg_zero_zero, symRepOp_smul, symRepOp_one]
  rw [hop, map_smul, LinearMap.trace_id, smul_eq_mul, finrank_symSpace,
    WeylHeisenberg.rootOfUnity_pow, mul_comm]

/-- Character of `π_{d;N}` evaluated on the central image `hwToSU d hd 1 ⟨0, 0, l⟩ ∈ SU(d)`. -/
theorem symSUdRep_character_center {d N : ℕ} [NeZero d] (hd : Odd d) (l : ZMod d) :
    (symSUdRep d N).character (hwToSU d hd 1 ⟨0, 0, l⟩) =
      (Nat.choose (N + d - 1) N : ℂ) * WeylHeisenberg.rootOfUnity ((N : ZMod d) * l) := by
  have h : (symSUdRep d N).character (hwToSU d hd 1 ⟨0, 0, l⟩) =
      (symHWRep d N).character ⟨0, 0, l⟩ := by
    rw [Representation.character, Representation.character]
    have hcomp := congrArg (fun ρ : Representation ℂ (TauCeti.HeisenbergGroup (ZMod d))
      (symSpace d N) => ρ ⟨0, 0, l⟩) (symSUdRep_comp_hwToSU (N := N) hd)
    exact congrArg (LinearMap.trace ℂ (symSpace d N)) hcomp
  rw [h, symHWRep_character_center]

/-! ### Branching rules for `π_{d;N}|_{HW(d)}` -/

/-- Character inner product computing the multiplicity of `ρ_m` inside `π_{d;N}|_{HW(d)}` when
`N ≡ η (mod d)` for a unit `η ∈ (ZMod d)ˣ`. -/
theorem branching_multiplicity {d N : ℕ} [NeZero d] (η m : (ZMod d)ˣ)
    (hN : (N : ZMod d) = η.1) :
    (Nat.card (TauCeti.HeisenbergGroup (ZMod d)) : ℂ)⁻¹ *
        ∑ g : TauCeti.HeisenbergGroup (ZMod d),
          (symHWRep d N).character g * (hwRep d m).character g⁻¹ =
      if m = η then (Nat.choose (N + d - 1) N : ℂ) / (d : ℂ) else 0 := by
  have hcard : Nat.card (TauCeti.HeisenbergGroup (ZMod d)) = d ^ 3 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsum :
      ∑ g : TauCeti.HeisenbergGroup (ZMod d),
          (symHWRep d N).character g * (hwRep d m).character g⁻¹ =
        ∑ l : ZMod d,
          (symHWRep d N).character ⟨0, 0, l⟩ * (hwRep d m).character ⟨0, 0, -l⟩ := by
    rw [Fintype.sum_equiv TauCeti.HeisenbergGroup.equivProd _
      (fun p : ZMod d × ZMod d × ZMod d =>
        (symHWRep d N).character ⟨p.1, p.2.1, p.2.2⟩ *
          (hwRep d m).character (⟨p.1, p.2.1, p.2.2⟩ : TauCeti.HeisenbergGroup (ZMod d))⁻¹)
      (fun g => by cases g; simp [TauCeti.HeisenbergGroup.equivProd_apply])]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : ZMod d)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : ZMod d)]
      · refine Finset.sum_congr rfl fun l _ => ?_
        have hinv :
            (⟨0, 0, l⟩ : TauCeti.HeisenbergGroup (ZMod d))⁻¹ = ⟨0, 0, -l⟩ := by
          cases h : (⟨0, 0, l⟩ : TauCeti.HeisenbergGroup (ZMod d))⁻¹ with
          | mk x y w =>
            have hx : x = 0 := by
              simpa [h] using TauCeti.HeisenbergGroup.inv_x
                (⟨0, 0, l⟩ : TauCeti.HeisenbergGroup (ZMod d))
            have hy : y = 0 := by
              simpa [h] using TauCeti.HeisenbergGroup.inv_y
                (⟨0, 0, l⟩ : TauCeti.HeisenbergGroup (ZMod d))
            have hw : w = -l := by
              simpa [h] using TauCeti.HeisenbergGroup.inv_z
                (⟨0, 0, l⟩ : TauCeti.HeisenbergGroup (ZMod d))
            subst hx; subst hy; subst hw; rfl
        rw [hinv]
      · intro y _ hy0
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [hwRep_character, TauCeti.HeisenbergGroup.inv_y]
        have hny : -y ≠ 0 := neg_ne_zero.mpr hy0
        simp [hny]
      · intro h0
        exact absurd (Finset.mem_univ _) h0
    · intro x _ hx0
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun l _ => ?_
      rw [hwRep_character, TauCeti.HeisenbergGroup.inv_x]
      have hnx : -x ≠ 0 := neg_ne_zero.mpr hx0
      simp [hnx]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  rw [hcard, hsum]
  have hcenter :
      ∑ l : ZMod d,
          (symHWRep d N).character ⟨0, 0, l⟩ * (hwRep d m).character ⟨0, 0, -l⟩ =
        (Nat.choose (N + d - 1) N : ℂ) * (d : ℂ) *
          ∑ l : ZMod d, WeylHeisenberg.rootOfUnity (l * (η.1 - m.1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [symHWRep_character_center, hwRep_character, hN]
    simp only [and_self, ↓reduceIte]
    have hrot :
        WeylHeisenberg.rootOfUnity (η.1 * l) * WeylHeisenberg.rootOfUnity (-l * m.1) =
          WeylHeisenberg.rootOfUnity (l * (η.1 - m.1)) := by
      rw [← WeylHeisenberg.rootOfUnity_add]
      congr 1
      ring
    calc
      (Nat.choose (N + d - 1) N : ℂ) * WeylHeisenberg.rootOfUnity (η.1 * l) *
          ((d : ℂ) * WeylHeisenberg.rootOfUnity (-l * m.1))
          = (Nat.choose (N + d - 1) N : ℂ) * (d : ℂ) *
              (WeylHeisenberg.rootOfUnity (η.1 * l) * WeylHeisenberg.rootOfUnity (-l * m.1)) := by
            ring
      _ = (Nat.choose (N + d - 1) N : ℂ) * (d : ℂ) *
            WeylHeisenberg.rootOfUnity (l * (η.1 - m.1)) := by rw [hrot]
  rw [hcenter, sum_rootOfUnity_mul]
  have hiff : η.1 - m.1 = 0 ↔ m = η := by
    constructor
    · intro h
      exact Units.ext (sub_eq_zero.mp h).symm
    · rintro rfl
      exact sub_self _
  by_cases hm : m = η
  · subst hm
    simp only [sub_self, ↓reduceIte, Nat.cast_pow]
    field_simp [hd0]
  · have hsub : η.1 - m.1 ≠ 0 := fun hc => hm (hiff.mp hc)
    simp [hm, hsub]

/-- When `N (mod d)` is a unit in `ZMod d`, `d` divides `dim(Sym^N(ℂ^d))`. -/
theorem branching_dvd_choose {d N : ℕ} [NeZero d] (η : (ZMod d)ˣ) (hN : (N : ZMod d) = η.1) :
    d ∣ Nat.choose (N + d - 1) N := by
  have hcard_ne : (Nat.card (TauCeti.HeisenbergGroup (ZMod d)) : ℂ) ≠ 0 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod, Nat.cast_pow]
    exact pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne d))
  have : Invertible (Nat.card (TauCeti.HeisenbergGroup (ZMod d)) : ℂ) :=
    invertibleOfNonzero hcard_ne
  have hfin := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (hwRep d η) (symHWRep d N)
  rw [branching_multiplicity η η hN] at hfin
  simp only [↓reduceIte] at hfin
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hmulC :
      ((Module.finrank ℂ (Representation.IntertwiningMap (hwRep d η) (symHWRep d N)) * d : ℕ) :
        ℂ) = (Nat.choose (N + d - 1) N : ℂ) := by
    push_cast
    rw [← hfin, div_mul_cancel₀ _ hd0]
  have hmul :
      Module.finrank ℂ (Representation.IntertwiningMap (hwRep d η) (symHWRep d N)) * d =
        Nat.choose (N + d - 1) N := Nat.cast_injective hmulC
  exact ⟨Module.finrank ℂ (Representation.IntertwiningMap (hwRep d η) (symHWRep d N)),
    by rw [mul_comm, hmul]⟩

/-- Dimension of the intertwining space `Hom_{HW(d)}(ρ_m, π_{d;N}|_{HW(d)})`. -/
theorem branching_intertwining_finrank {d N : ℕ} [NeZero d] (η m : (ZMod d)ˣ)
    (hN : (N : ZMod d) = η.1) :
    Module.finrank ℂ (Representation.IntertwiningMap (hwRep d m) (symHWRep d N)) =
      if m = η then Nat.choose (N + d - 1) N / d else 0 := by
  have hcard_ne : (Nat.card (TauCeti.HeisenbergGroup (ZMod d)) : ℂ) ≠ 0 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod, Nat.cast_pow]
    exact pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne d))
  have : Invertible (Nat.card (TauCeti.HeisenbergGroup (ZMod d)) : ℂ) :=
    invertibleOfNonzero hcard_ne
  have hfin := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (hwRep d m) (symHWRep d N)
  rw [branching_multiplicity η m hN] at hfin
  by_cases hm : m = η
  · subst hm
    simp only [↓reduceIte] at hfin ⊢
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hmulC :
        ((Module.finrank ℂ (Representation.IntertwiningMap (hwRep d m) (symHWRep d N)) * d : ℕ) :
          ℂ) = (Nat.choose (N + d - 1) N : ℂ) := by
      push_cast
      rw [← hfin, div_mul_cancel₀ _ hd0]
    have hmul :
        Module.finrank ℂ (Representation.IntertwiningMap (hwRep d m) (symHWRep d N)) * d =
          Nat.choose (N + d - 1) N := Nat.cast_injective hmulC
    have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    rw [← hmul, Nat.mul_div_cancel _ hdpos]
  · simp only [hm, ↓reduceIte] at hfin ⊢
    exact Nat.cast_eq_zero.mp hfin.symm

/-- Bijection `U_{d,N,0} × ZMod d ≃ WeightVec d N` induced by cyclic shifts when `N ≡ η (mod d)`
for a unit `η ∈ (ZMod d)ˣ`. -/
def weightVecEquivUsetProd {d N : ℕ} [NeZero d] (η : (ZMod d)ˣ) (hN : (N : ZMod d) = η.1) :
    {u : WeightVec d N // u ∈ Uset d N 0} × ZMod d ≃ WeightVec d N where
  toFun p := shiftWeight p.1.1 p.2
  invFun w :=
    (⟨shiftWeight w (-(η⁻¹.1 * weightedSum w)), by
        rw [mem_Uset_iff, weightedSum_shiftWeight, hN]
        have : -(η⁻¹.1 * weightedSum w) * η.1 = -weightedSum w := by
          calc
            -(η⁻¹.1 * weightedSum w) * η.1 = -((η⁻¹.1 * η.1) * weightedSum w) := by ring
            _ = -weightedSum w := by simp
        rw [this, add_neg_cancel]⟩,
      η⁻¹.1 * weightedSum w)
  left_inv p := by
    rcases p with ⟨⟨u, hu⟩, k⟩
    have hu' : weightedSum u = 0 := mem_Uset_iff.mp hu
    have hws : weightedSum (shiftWeight u k) = k * η.1 := by
      rw [weightedSum_shiftWeight, hu', zero_add, hN]
    have hk : η⁻¹.1 * weightedSum (shiftWeight u k) = k := by
      rw [hws]
      calc
        η⁻¹.1 * (k * η.1) = (η⁻¹.1 * η.1) * k := by ring
        _ = k := by simp
    refine Prod.ext (Subtype.ext ?_) hk
    dsimp only
    rw [hk, shiftWeight_shiftWeight, add_neg_cancel, shiftWeight_zero]
  right_inv w := by
    dsimp only
    rw [shiftWeight_shiftWeight, neg_add_cancel, shiftWeight_zero]

/-- Cardinality of `U_{d,N,0}` equals `Nat.choose (N + d - 1) N / d` when `N (mod d)` is a
unit. -/
theorem card_uset_zero {d N : ℕ} [NeZero d] (η : (ZMod d)ˣ) (hN : (N : ZMod d) = η.1) :
    Nat.card {u : WeightVec d N // u ∈ Uset d N 0} = Nat.choose (N + d - 1) N / d := by
  classical
  have hcard := Fintype.card_congr (weightVecEquivUsetProd η hN)
  rw [Fintype.card_prod, ZMod.card, card_weightVec] at hcard
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [Nat.card_eq_fintype_card, ← hcard, Nat.mul_div_cancel _ hdpos]

/-- Explicit representation equivalence decomposing `π_{d;N}|_{HW(d)}` as the direct sum of
`dim(Sym^N(ℂ^d)) / d` copies of `ρ_η` whenever `N ≡ η (mod d)` is a unit. -/
noncomputable def symHWRepEquivPi (d N : ℕ) [NeZero d] (η : (ZMod d)ˣ)
    (hN : (N : ZMod d) = η.1) :
    Representation.Equiv (symHWRep d N)
      (Representation.pi (fun _ : Fin (Nat.choose (N + d - 1) N / d) => hwRep d η)) := by
  classical
  let m : ℕ := Nat.choose (N + d - 1) N / d
  have hcardU : Fintype.card {u : WeightVec d N // u ∈ Uset d N 0} = m := by
    rw [← Nat.card_eq_fintype_card]
    exact card_uset_zero η hN
  let eIdx : {u : WeightVec d N // u ∈ Uset d N 0} ≃ Fin m :=
    Fintype.equivFinOfCardEq hcardU
  let eWeight : WeightVec d N ≃ Fin m × ZMod d :=
    (weightVecEquivUsetProd η hN).symm.trans (Equiv.prodCongrLeft fun _ => eIdx)
  let bPi : Module.Basis (Fin m × ZMod d) ℂ (Fin m → QuditSpace d) :=
    Module.Basis.mk
      (v := fun ik => Pi.single ik.1 (logicalKet ik.2))
      (by
        rw [Fintype.linearIndependent_iff]
        intro c hsum ⟨i, k⟩
        have hi := congrFun hsum i
        have hik := congrArg (fun v : QuditSpace d => v.ofLp k) hi
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, WithLp.ofLp_sum,
          PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul] at hik
        rw [Finset.sum_eq_single (i, k)] at hik
        · simp only [Pi.single_eq_same, logicalKet_apply, ↓reduceIte, mul_one] at hik
          exact hik
        · rintro ⟨i', k'⟩ _ hne
          by_cases hii : i' = i
          · subst hii
            have hkk : k' ≠ k := fun hc => hne (by subst hc; rfl)
            simp [Ne.symm hkk]
          · simp [Pi.single_eq_of_ne (Ne.symm hii)]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem)
      (by
        intro f _
        have hf :
            f = ∑ ik : Fin m × ZMod d, (f ik.1 ik.2) • Pi.single ik.1 (logicalKet ik.2) := by
          ext i k
          simp only [Finset.sum_apply, Pi.smul_apply, WithLp.ofLp_sum, PiLp.smul_apply,
            smul_eq_mul]
          rw [Finset.sum_eq_single (i, k)]
          · simp
          · rintro ⟨i', k'⟩ _ hne
            by_cases hii : i' = i
            · subst hii
              have hkk : k' ≠ k := fun hc => hne (by subst hc; rfl)
              simp [Ne.symm hkk]
            · simp [Pi.single_eq_of_ne (Ne.symm hii)]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hf]
        exact Submodule.sum_mem _ fun ik _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨ik, rfl⟩))
  let linEquiv : symSpace d N ≃ₗ[ℂ] (Fin m → QuditSpace d) :=
    (symBasis d N).equiv bPi eWeight
  have hlin_apply :
      ∀ (u : {u : WeightVec d N // u ∈ Uset d N 0}) (k : ZMod d),
        linEquiv (symBasisVec (shiftWeight u.1 k)) = Pi.single (eIdx u) (logicalKet k) := by
    intro u k
    have hew : eWeight (shiftWeight u.1 k) = (eIdx u, k) := by
      change (eIdx ((weightVecEquivUsetProd η hN).symm (shiftWeight u.1 k)).1,
        ((weightVecEquivUsetProd η hN).symm (shiftWeight u.1 k)).2) = (eIdx u, k)
      have hleft := (weightVecEquivUsetProd η hN).left_inv (u, k)
      change (weightVecEquivUsetProd η hN).symm (shiftWeight u.1 k) = (u, k) at hleft
      rw [hleft]
    rw [← symBasis_apply (shiftWeight u.1 k)]
    change (symBasis d N).equiv bPi eWeight (symBasis d N (shiftWeight u.1 k)) = _
    rw [Module.Basis.equiv_apply, hew]
    simp [bPi]
  refine Representation.Equiv.mk linEquiv fun g => ?_
  apply (symBasis d N).ext
  intro w
  obtain ⟨⟨u, k⟩, rfl⟩ := (weightVecEquivUsetProd η hN).surjective w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, symBasis_apply]
  change linEquiv (symHWRep d N g (symBasisVec (shiftWeight u.1 k))) =
    Representation.pi (fun _ : Fin m => hwRep d η) g (linEquiv (symBasisVec (shiftWeight u.1 k)))
  rw [symHWRep_symBasisVec, shiftWeight_shiftWeight, map_smul, hlin_apply, hlin_apply]
  have hws : weightedSum (shiftWeight u.1 k) = k * η.1 := by
    rw [weightedSum_shiftWeight, mem_Uset_iff.mp u.2, zero_add, hN]
  rw [hws, hN]
  ext i j
  rw [Representation.pi_apply]
  by_cases hi : i = eIdx u
  · subst hi
    simp only [Pi.smul_apply, Pi.single_eq_same, PiLp.smul_apply, smul_eq_mul, hwRep_logicalKet]
    congr 2
    ring
  · simp [Pi.single_eq_of_ne hi]

/-- Branching rule decomposition: when `N ≡ η (mod d)` for a unit `η ∈ (ZMod d)ˣ`,
`π_{d;N}|_{HW(d)}` is isomorphic to the direct sum of `dim(Sym^N(ℂ^d)) / d` copies of `ρ_η`. -/
theorem symHWRep_equiv_directSum (d N : ℕ) [NeZero d] (η : (ZMod d)ˣ)
    (hN : (N : ZMod d) = η.1) :
    Nonempty (Representation.Equiv (symHWRep d N)
      (Representation.pi (fun _ : Fin (Nat.choose (N + d - 1) N / d) => hwRep d η))) :=
  ⟨symHWRepEquivPi d N η hN⟩

/-- Branching rule decomposition (`ms.tex:248–255`, Theorem 2) directly in terms of
`Nat.Coprime N d`. -/
theorem symHWRep_equiv_directSum_of_coprime (d N : ℕ) [NeZero d] (hcop : Nat.Coprime N d) :
    Nonempty (Representation.Equiv (symHWRep d N)
      (Representation.pi (fun _ : Fin (Nat.choose (N + d - 1) N / d) =>
        hwRep d (ZMod.unitOfCoprime N hcop)))) :=
  symHWRep_equiv_directSum d N (ZMod.unitOfCoprime N hcop) (ZMod.coe_unitOfCoprime N hcop).symm

/-! ### Existence of valid covariant code spaces when `N ≡ 1 (mod d)` -/

/-- When `N ≡ 1 (mod d)`, the fundamental representation `ρ_1` occurs with strictly positive
multiplicity in `π_{d;N}|_{HW(d)}`. -/
theorem finrank_intertwining_hwRep_one_pos {d N : ℕ} [NeZero d] (hN : (N : ZMod d) = 1) :
    0 < Module.finrank ℂ (Representation.IntertwiningMap (hwRep d 1) (symHWRep d N)) := by
  rw [branching_intertwining_finrank (η := 1) (m := 1) hN]
  simp only [↓reduceIte]
  have hdvd : d ∣ Nat.choose (N + d - 1) N := branching_dvd_choose (η := 1) hN
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hchoose_pos : 0 < Nat.choose (N + d - 1) N := Nat.choose_pos (by omega)
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 0 < q := by
    by_contra hq0
    have hqe : q = 0 := by omega
    rw [hqe, mul_zero] at hq
    omega
  rw [hq, Nat.mul_div_cancel_left _ hdpos]
  exact hqpos

/-- When `N ≡ 1 (mod d)`, `Sym^N(ℂ^d)` contains a valid covariant qudit code space. -/
theorem exists_valid_code_of_mod_one {d N : ℕ} [NeZero d] (hN : (N : ZMod d) = 1) :
    ∃ C : QuditSpace d →ₗᵢ[ℂ] symSpace d N, IsQuditCode C := by
  let u₀ : WeightVec d N :=
    ⟨fun ξ => if ξ = 0 then N else 0, by simp⟩
  have hu₀ : u₀ ∈ Uset d N 0 := by
    rw [mem_Uset_iff, weightedSum_def]
    simp [u₀]
  have hshift_inj : ∀ j k : ZMod d, shiftWeight u₀ j = shiftWeight u₀ k ↔ j = k := by
    intro j k
    constructor
    · intro h
      have hpair :
          weightVecEquivUsetProd (1 : (ZMod d)ˣ) hN (⟨u₀, hu₀⟩, j) =
            weightVecEquivUsetProd (1 : (ZMod d)ˣ) hN (⟨u₀, hu₀⟩, k) := h
      exact congrArg Prod.snd ((weightVecEquivUsetProd (1 : (ZMod d)ˣ) hN).injective hpair)
    · rintro rfl
      rfl
  have hmult : ∀ k : ZMod d, Nat.multinomial Finset.univ (shiftWeight u₀ k).1 = 1 := by
    intro k
    have hspec := Nat.multinomial_spec Finset.univ (shiftWeight u₀ k).1
    rw [(shiftWeight u₀ k).2] at hspec
    have hprod : ∏ ξ : ZMod d, Nat.factorial ((shiftWeight u₀ k).1 ξ) = Nat.factorial N := by
      rw [Finset.prod_eq_single k]
      · simp [shiftWeight_apply, u₀]
      · intro ξ _ hξk
        have hsub : ξ - k ≠ 0 := sub_ne_zero.mpr hξk
        simp [shiftWeight_apply, u₀, hsub]
      · intro hk
        exact absurd (Finset.mem_univ _) hk
    rw [hprod] at hspec
    have hpos : 0 < Nat.factorial N := Nat.factorial_pos N
    exact Nat.eq_of_mul_eq_mul_left hpos (by simpa using hspec)
  have hinner : ∀ j k : ZMod d,
      ⟪symBasisVec (shiftWeight u₀ j), symBasisVec (shiftWeight u₀ k)⟫_ℂ =
        if j = k then 1 else 0 := by
    intro j k
    rw [inner_symBasisVec, hmult j]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hne : shiftWeight u₀ j ≠ shiftWeight u₀ k := fun hc => hjk ((hshift_inj j k).mp hc)
      simp [hjk, hne]
  let f : QuditSpace d →ₗ[ℂ] symSpace d N :=
    { toFun := fun v => ∑ k : ZMod d, v k • symBasisVec (shiftWeight u₀ k)
      map_add' := fun v w => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hf_norm : ∀ v : QuditSpace d, ‖f v‖ = ‖v‖ := by
    intro v
    have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 : ((‖f v‖ ^ 2 : ℝ) : ℂ) = ⟪f v, f v⟫_ℂ := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f v)).symm
      have h2 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
      have hinner_fv : ⟪f v, f v⟫_ℂ = ⟪v, v⟫_ℂ := by
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, inner_smul_left,
          inner_smul_right, hinner, PiLp.inner_apply, RCLike.inner_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro k _ hkj
          simp [hkj]
        · intro hj
          exact absurd (Finset.mem_univ _) hj
      exact Complex.ofReal_injective (by rw [h1, h2, hinner_fv])
    nlinarith [norm_nonneg (f v), norm_nonneg v]
  let C : QuditSpace d →ₗᵢ[ℂ] symSpace d N := ⟨f, hf_norm⟩
  have hC_ket : ∀ k : ZMod d, C (logicalKet k) = symBasisVec (shiftWeight u₀ k) := by
    intro k
    change ∑ j : ZMod d, logicalKet k j • symBasisVec (shiftWeight u₀ j) = _
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · intro hk
      exact absurd (Finset.mem_univ _) hk
  refine ⟨C, (isQuditCode_iff C).mpr ⟨?_, ?_⟩⟩
  · rw [hC_ket 0, shiftWeight_zero, opZ_symBasisVec, mem_Uset_iff.mp hu₀,
      WeylHeisenberg.rootOfUnity_zero, one_smul]
  · intro k
    rw [hC_ket k, hC_ket (k + 1), opX_symBasisVec, shiftWeight_shiftWeight]

end Papers.arxiv_2410_02407
