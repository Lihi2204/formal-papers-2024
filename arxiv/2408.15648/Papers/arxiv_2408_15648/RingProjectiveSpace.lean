module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.NumberTheory.Height.Rat

/-!
# Normalized Primitive Projective Coordinates and Residue-Ring Projective Spaces

Formalizes canonical normalized primitive integer tuple representatives of rational projective
space `ℙ^m(ℚ)`, their multiplicative Weil height formula, projective space `ℙ^m(R)` over a
commutative ring `R`, and prime-power modular reduction `ℙ^m(ℚ) → ℙ^m(ℤ/p^nℤ)` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.ProjSpaceQ`, `Papers.arxiv_2408_15648.ProjCoeffSpace`: rational
  projective spaces `ℙ^m(ℚ)` and `ℙ^{2d+1}(ℚ)` on Mathlib's `Projectivization`.
* `Papers.arxiv_2408_15648.IsNormalizedPrimTuple`,
  `Papers.arxiv_2408_15648.primTupleEquivProj`: canonical primitive integer tuple representatives
  of `ℙ^m(ℚ)` with positive first nonzero entry and bijection with `ℙ^m(ℚ)`.
* `Papers.arxiv_2408_15648.mulHeight_primTupleToProj`,
  `Papers.arxiv_2408_15648.mulHeight_projToPrimTuple`: multiplicative Weil height formula
  `H([Q]) = max_i |Q_i|` on primitive integer coordinates.
* `Papers.arxiv_2408_15648.HasUnitCoord`, `Papers.arxiv_2408_15648.RingProj`,
  `Papers.arxiv_2408_15648.ringProjEquivProjectivization`,
  `Papers.arxiv_2408_15648.projRedPrimePow`: projective space `ℙ^m(R)` over a commutative ring
  and prime-power reduction of rational projective points.

## Source correspondence

* `arXiv:2408.15648v3`, Section 2.1 (`v5_Submitted.tex:336-348`): unique
  primitive integer tuple representatives of `ℙ^m(ℚ)` and Weil height formula.
* `arXiv:2408.15648v3`, Section 3.1 (`v5_Submitted.tex:474-488`): projective space `ℙ^m(R)` over a
  commutative unital ring and reduction modulo prime powers.

## Formalization Notes

* See `Papers.arxiv_2408_15648.RationalMapModels` (`composite_modulus_reduction_counterexample`)
  for `v5_Submitted.tex:485` regarding composite moduli `N ≥ 2` versus prime powers `p^n`.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open Height

/-! ### 1. Projective space over `ℚ` and normalized primitive integer tuples -/

/-- Projective space `ℙ^m(ℚ)` modeled on Mathlib's `Projectivization ℚ (Fin (m + 1) → ℚ)`. -/
abbrev ProjSpaceQ (m : ℕ) : Type :=
  Projectivization ℚ (Fin (m + 1) → ℚ)

/-- Projective coefficient space `ℙ^{2d+1}(ℚ)` parameterizing homogeneous pairs of degree `d`. -/
abbrev ProjCoeffSpace (d : ℕ) : Type :=
  ProjSpaceQ (2 * d + 1)

/-- An integer tuple has positive first nonzero coordinate if some coordinate is nonzero and the
first nonzero coordinate is strictly positive. -/
def HasPosFirstNonzero {N : ℕ} (Q : Fin N → ℤ) : Prop :=
  ∃ i : Fin N, 0 < Q i ∧ ∀ j : Fin N, j < i → Q j = 0

theorem hasPosFirstNonzero_def {N : ℕ} (Q : Fin N → ℤ) :
    HasPosFirstNonzero Q = ∃ i : Fin N, 0 < Q i ∧ ∀ j : Fin N, j < i → Q j = 0 :=
  rfl

@[simp, grind =]
theorem hasPosFirstNonzero_iff {N : ℕ} {Q : Fin N → ℤ} :
    HasPosFirstNonzero Q ↔ ∃ i : Fin N, 0 < Q i ∧ ∀ j : Fin N, j < i → Q j = 0 :=
  Iff.rfl

/-- Normalized primitive integer representatives of `ℙ^{N-1}(ℚ)`: the first nonzero coordinate is
positive and the greatest common divisor of all coordinates equals `1`. -/
def IsNormalizedPrimTuple {N : ℕ} (Q : Fin N → ℤ) : Prop :=
  HasPosFirstNonzero Q ∧ Finset.univ.gcd Q = 1

theorem isNormalizedPrimTuple_def {N : ℕ} (Q : Fin N → ℤ) :
    IsNormalizedPrimTuple Q = (HasPosFirstNonzero Q ∧ Finset.univ.gcd Q = 1) :=
  rfl

@[simp, grind =]
theorem isNormalizedPrimTuple_iff {N : ℕ} {Q : Fin N → ℤ} :
    IsNormalizedPrimTuple Q ↔ HasPosFirstNonzero Q ∧ Finset.univ.gcd Q = 1 :=
  Iff.rfl

/-- Any integer tuple whose coordinates have gcd `1` is nonzero. -/
theorem ne_zero_of_gcd_eq_one {N : ℕ} {Q : Fin N → ℤ} (hgcd : Finset.univ.gcd Q = 1) :
    Q ≠ 0 := by
  rintro rfl
  have h0 : Finset.univ.gcd (0 : Fin N → ℤ) = 0 :=
    Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
  rw [h0] at hgcd
  exact zero_ne_one hgcd

/-- Any tuple with positive first nonzero coordinate is nonzero. -/
theorem HasPosFirstNonzero.ne_zero {N : ℕ} {Q : Fin N → ℤ} (h : HasPosFirstNonzero Q) :
    Q ≠ 0 := by
  rcases h with ⟨i, hi, _⟩
  intro h0
  simp [h0] at hi

/-- Any normalized primitive integer tuple is nonzero. -/
theorem IsNormalizedPrimTuple.ne_zero {N : ℕ} {Q : Fin N → ℤ} (h : IsNormalizedPrimTuple Q) :
    Q ≠ 0 :=
  h.1.ne_zero

/-- Coordinate gcd of a normalized primitive integer tuple equals `1`. -/
theorem IsNormalizedPrimTuple.gcd_eq_one {N : ℕ} {Q : Fin N → ℤ} (h : IsNormalizedPrimTuple Q) :
    Finset.univ.gcd Q = 1 :=
  h.2

/-- `Q` and `-Q` cannot both have positive first nonzero coordinate. -/
theorem HasPosFirstNonzero.not_neg {N : ℕ} {Q : Fin N → ℤ} (h : HasPosFirstNonzero Q) :
    ¬ HasPosFirstNonzero (-Q) := by
  rcases h with ⟨i, hi, hlt⟩
  rintro ⟨i', hi', hlt'⟩
  rcases lt_trichotomy i i' with hii' | rfl | hi'i
  · have := hlt' i hii'
    simp only [Pi.neg_apply, neg_eq_zero] at this
    omega
  · simp only [Pi.neg_apply] at hi'
    omega
  · have := hlt i' hi'i
    simp only [Pi.neg_apply, this] at hi'
    omega

/-- If `Q : Fin N → ℤ` is nonzero, exclusively one of `Q` or `-Q` has positive first nonzero
coordinate. -/
theorem hasPosFirstNonzero_xor_neg {N : ℕ} {Q : Fin N → ℤ} (hQ : Q ≠ 0) :
    (HasPosFirstNonzero Q ∧ ¬ HasPosFirstNonzero (-Q)) ∨
      (¬ HasPosFirstNonzero Q ∧ HasPosFirstNonzero (-Q)) := by
  classical
  have hex : ∃ i : Fin N, Q i ≠ 0 := Function.ne_iff.mp hQ
  let S : Finset (Fin N) := Finset.univ.filter fun i ↦ Q i ≠ 0
  have hS : S.Nonempty := by
    rcases hex with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin N := S.min' hS
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
  have hi₀_ne : Q i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hmin : ∀ j : Fin N, j < i₀ → Q j = 0 := by
    intro j hj
    by_contra hj0
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
    exact not_le_of_gt hj (Finset.min'_le S j hjS)
  rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
  · right
    have hpos_neg : HasPosFirstNonzero (-Q) :=
      ⟨i₀, by simp [hneg], fun j hj ↦ by simp [hmin j hj]⟩
    exact ⟨fun hp ↦ hp.not_neg hpos_neg, hpos_neg⟩
  · left
    have hp : HasPosFirstNonzero Q := ⟨i₀, hpos, hmin⟩
    exact ⟨hp, hp.not_neg⟩

private lemma gcd_neg_univ {N : ℕ} (Q : Fin N → ℤ) :
    Finset.univ.gcd (-Q) = Finset.univ.gcd Q := by
  change Finset.univ.gcd (fun i ↦ -Q i) = Finset.univ.gcd Q
  refine dvd_antisymm_of_normalize_eq
    (a := Finset.univ.gcd (fun i ↦ -Q i)) (b := Finset.univ.gcd Q)
    Finset.normalize_gcd Finset.normalize_gcd ?_ ?_
  · exact Finset.dvd_gcd fun i hi ↦ dvd_neg.mp (Finset.gcd_dvd (f := fun j ↦ -Q j) hi)
  · exact Finset.dvd_gcd fun i hi ↦ dvd_neg.mpr (Finset.gcd_dvd hi)

/-- For any coprime integer tuple `Q`, exclusively one of `Q` or `-Q` is a normalized primitive
tuple (`v5_Submitted.tex:344`). -/
theorem isNormalizedPrimTuple_xor_neg {N : ℕ} {Q : Fin N → ℤ}
    (hgcd : Finset.univ.gcd Q = 1) :
    (IsNormalizedPrimTuple Q ∧ ¬ IsNormalizedPrimTuple (-Q)) ∨
      (¬ IsNormalizedPrimTuple Q ∧ IsNormalizedPrimTuple (-Q)) := by
  rcases hasPosFirstNonzero_xor_neg (ne_zero_of_gcd_eq_one hgcd) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨⟨h1, hgcd⟩, fun h ↦ h2 h.1⟩
  · right
    exact ⟨fun h ↦ h1 h.1, ⟨h2, by rwa [gcd_neg_univ]⟩⟩

/-- Negating a normalized primitive integer tuple preserves `gcd = 1`. -/
theorem IsNormalizedPrimTuple.gcd_neg {N : ℕ} {Q : Fin N → ℤ} (h : IsNormalizedPrimTuple Q) :
    Finset.univ.gcd (-Q) = 1 := by
  rw [gcd_neg_univ]
  exact h.2

/-- Casting a nonzero integer tuple to `ℚ` yields a nonzero rational vector. -/
theorem intCast_comp_ne_zero {N : ℕ} {Q : Fin N → ℤ} (hQ : Q ≠ 0) :
    (((↑) : ℤ → ℚ) ∘ Q) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hQ
  intro h0
  have := congr_fun h0 i
  simp only [Function.comp_apply, Pi.zero_apply, Int.cast_eq_zero] at this
  exact hi this

/-- Two normalized primitive integer tuples spanning the same rational line are equal. -/
theorem eq_of_isNormalizedPrimTuple_of_smul {N : ℕ} {P Q : Fin N → ℤ}
    (hP : IsNormalizedPrimTuple P) (hQ : IsNormalizedPrimTuple Q) {c : ℚ} (hc : c ≠ 0)
    (h : ∀ i : Fin N, (P i : ℚ) = c * (Q i : ℚ)) : P = Q := by
  have hden_q : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  have hmul : ∀ i : Fin N, (c.den : ℤ) * P i = c.num * Q i := by
    intro i
    have hi := h i
    rw [← Rat.num_div_den c] at hi
    have hclear : (c.den : ℚ) * (P i : ℚ) = (c.num : ℚ) * (Q i : ℚ) := by
      rw [hi]
      field_simp [hden_q]
    exact_mod_cast hclear
  have hcop : IsCoprime c.num (c.den : ℤ) := Rat.isCoprime_num_den c
  have hden_dvd_Q : ∀ i : Fin N, (c.den : ℤ) ∣ Q i := by
    intro i
    refine hcop.symm.dvd_of_dvd_mul_left ?_
    rw [← hmul i]
    exact dvd_mul_right _ _
  have hden_dvd_one : (c.den : ℤ) ∣ 1 := by
    rw [← hQ.2]
    exact Finset.dvd_gcd fun i _ ↦ hden_dvd_Q i
  have hden_eq_one : c.den = 1 := by
    have hle : (c.den : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hden_dvd_one
    have hpos : 0 < c.den := c.den_pos
    omega
  have hnum_dvd_P : ∀ i : Fin N, c.num ∣ P i := by
    intro i
    have hi := hmul i
    rw [hden_eq_one, Nat.cast_one, one_mul] at hi
    exact ⟨Q i, hi⟩
  have hnum_dvd_one : c.num ∣ 1 := by
    rw [← hP.2]
    exact Finset.dvd_gcd fun i _ ↦ hnum_dvd_P i
  rcases hnum_dvd_one with ⟨u, hu⟩
  have hnum_unit : c.num = 1 ∨ c.num = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hu.symm
  rcases hnum_unit with h1 | hm1
  · ext i
    have hi := hmul i
    rw [hden_eq_one, Nat.cast_one, one_mul, h1, one_mul] at hi
    exact hi
  · exfalso
    have hPQ : P = -Q := by
      ext i
      have hi := hmul i
      rw [hden_eq_one, Nat.cast_one, one_mul, hm1, neg_one_mul] at hi
      exact hi
    rw [hPQ] at hP
    exact hQ.1.not_neg hP.1

/-- Every nonzero rational tuple is a nonzero rational multiple of a normalized primitive integer
tuple. -/
theorem exists_isNormalizedPrimTuple_of_ratVec {N : ℕ} {v : Fin N → ℚ} (hv : v ≠ 0) :
    ∃ Q : Fin N → ℤ, IsNormalizedPrimTuple Q ∧
      ∃ a : ℚˣ, (a : ℚ) • (((↑) : ℤ → ℚ) ∘ Q) = v := by
  classical
  let D : ℕ := ∏ i : Fin N, (v i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (v i).den_pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let Z : Fin N → ℤ := fun i ↦ (v i).num * ↑(D / (v i).den)
  have hZ_cast : ∀ i : Fin N, (Z i : ℚ) = (D : ℚ) * v i := by
    intro i
    have hdvd : (v i).den ∣ D := Finset.dvd_prod_of_mem (fun j ↦ (v j).den) (Finset.mem_univ i)
    have hmul_nat : (v i).den * (D / (v i).den) = D := Nat.mul_div_cancel' hdvd
    have hden_ne : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_nz
    calc (Z i : ℚ)
        = (v i).num * ((D / (v i).den : ℕ) : ℚ) := by push_cast [Z]; rfl
      _ = ((v i).num / (v i).den) * (((v i).den : ℚ) * ((D / (v i).den : ℕ) : ℚ)) := by
          field_simp [hden_ne]
      _ = v i * (D : ℚ) := by
          rw [Rat.num_div_den]
          congr 1
          exact_mod_cast hmul_nat
      _ = (D : ℚ) * v i := mul_comm _ _
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  simp only [Pi.zero_apply] at hi₀
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨Y, hZY, hYgcd⟩ := Finset.univ.extract_gcd Z Finset.univ_nonempty
  let g : ℤ := Finset.univ.gcd Z
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hZi : Z i₀ = 0 := Finset.gcd_eq_zero_iff.mp hg0 i₀ (Finset.mem_univ i₀)
    have hcast := hZ_cast i₀
    rw [hZi, Int.cast_zero] at hcast
    exact mul_ne_zero hD_ne hi₀ hcast.symm
  have hY_cast : ∀ i : Fin N, ((g : ℚ) / (D : ℚ)) * (Y i : ℚ) = v i := by
    intro i
    have h1 : (Z i : ℚ) = (g : ℚ) * (Y i : ℚ) := by
      exact_mod_cast hZY i (Finset.mem_univ i)
    have h2 := hZ_cast i
    rw [h1] at h2
    calc ((g : ℚ) / (D : ℚ)) * (Y i : ℚ)
        = ((g : ℚ) * (Y i : ℚ)) / (D : ℚ) := by ring
      _ = ((D : ℚ) * v i) / (D : ℚ) := by rw [h2]
      _ = v i := mul_div_cancel_left₀ (v i) hD_ne
  have hgD_ne : (g : ℚ) / (D : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hg_ne) hD_ne
  rcases isNormalizedPrimTuple_xor_neg hYgcd with ⟨hY, _⟩ | ⟨_, hnY⟩
  · refine ⟨Y, hY, Units.mk0 ((g : ℚ) / (D : ℚ)) hgD_ne, ?_⟩
    ext i
    exact hY_cast i
  · refine ⟨-Y, hnY, Units.mk0 (-((g : ℚ) / (D : ℚ))) (neg_ne_zero.mpr hgD_ne), ?_⟩
    ext i
    simp only [Pi.smul_apply, Function.comp_apply, Pi.neg_apply, Int.cast_neg, smul_eq_mul,
      Units.val_mk0, neg_mul_neg]
    exact hY_cast i

/-- Projective point in `ℙ^m(ℚ)` associated to a normalized primitive integer tuple. -/
noncomputable def primTupleToProj {m : ℕ}
    (Q : {Q : Fin (m + 1) → ℤ // IsNormalizedPrimTuple Q}) : ProjSpaceQ m :=
  Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q.1) (intCast_comp_ne_zero Q.2.ne_zero)

theorem primTupleToProj_def {m : ℕ}
    (Q : {Q : Fin (m + 1) → ℤ // IsNormalizedPrimTuple Q}) :
    primTupleToProj Q =
      Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q.1) (intCast_comp_ne_zero Q.2.ne_zero) :=
  rfl

/-- Unique normalized primitive integer representative of a point in `ℙ^m(ℚ)`. -/
noncomputable def projToPrimTuple {m : ℕ} (P : ProjSpaceQ m) :
    {Q : Fin (m + 1) → ℤ // IsNormalizedPrimTuple Q} :=
  ⟨(exists_isNormalizedPrimTuple_of_ratVec P.rep_ne_zero).choose,
    (exists_isNormalizedPrimTuple_of_ratVec P.rep_ne_zero).choose_spec.1⟩

/-- `projToPrimTuple P` spans the same rational line as `P.rep`. -/
theorem exists_units_smul_projToPrimTuple {m : ℕ} (P : ProjSpaceQ m) :
    ∃ a : ℚˣ, (a : ℚ) • (((↑) : ℤ → ℚ) ∘ (projToPrimTuple P).1) = P.rep :=
  (exists_isNormalizedPrimTuple_of_ratVec P.rep_ne_zero).choose_spec.2

/-- Canonical bijection between normalized primitive integer tuples in `ℤ^{m+1}` and `ℙ^m(ℚ)`
(`v5_Submitted.tex:336-345`). -/
noncomputable def primTupleEquivProj (m : ℕ) :
    {Q : Fin (m + 1) → ℤ // IsNormalizedPrimTuple Q} ≃ ProjSpaceQ m where
  toFun := primTupleToProj
  invFun := projToPrimTuple
  left_inv Q := by
    apply Subtype.ext
    obtain ⟨a, ha⟩ := exists_units_smul_projToPrimTuple (primTupleToProj Q)
    obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℚ
      (((↑) : ℤ → ℚ) ∘ Q.1) (intCast_comp_ne_zero Q.2.ne_zero)
    have hrel : ∀ i : Fin (m + 1),
        ((projToPrimTuple (primTupleToProj Q)).1 i : ℚ) =
          ((a⁻¹ * b : ℚˣ) : ℚ) * (Q.1 i : ℚ) := by
      intro i
      have ha_i := congr_fun ha i
      have hb_i := congr_fun hb i
      simp only [Pi.smul_apply, Function.comp_apply, Units.smul_def, smul_eq_mul] at ha_i hb_i
      have hrep : (primTupleToProj Q).rep i = (b : ℚ) * (Q.1 i : ℚ) := hb_i.symm
      rw [hrep] at ha_i
      have ha_ne : (a : ℚ) ≠ 0 := Units.ne_zero a
      calc ((projToPrimTuple (primTupleToProj Q)).1 i : ℚ)
          = (a : ℚ)⁻¹ * ((a : ℚ) * ((projToPrimTuple (primTupleToProj Q)).1 i : ℚ)) := by
            field_simp [ha_ne]
        _ = (a : ℚ)⁻¹ * ((b : ℚ) * (Q.1 i : ℚ)) := by
            rw [ha_i]
        _ = ((a⁻¹ * b : ℚˣ) : ℚ) * (Q.1 i : ℚ) := by simp [mul_assoc]
    exact eq_of_isNormalizedPrimTuple_of_smul (projToPrimTuple (primTupleToProj Q)).2 Q.2
      (Units.ne_zero _) hrel
  right_inv P := by
    obtain ⟨a, ha⟩ := exists_units_smul_projToPrimTuple P
    conv_rhs => rw [← P.mk_rep]
    rw [primTupleToProj_def, Projectivization.mk_eq_mk_iff ℚ]
    exact ⟨a⁻¹, by rw [← ha, ← Units.smul_def, inv_smul_smul]⟩

@[simp]
theorem primTupleEquivProj_apply {m : ℕ}
    (Q : {Q : Fin (m + 1) → ℤ // IsNormalizedPrimTuple Q}) :
    primTupleEquivProj m Q = primTupleToProj Q :=
  rfl

@[simp]
theorem primTupleEquivProj_symm_apply {m : ℕ} (P : ProjSpaceQ m) :
    (primTupleEquivProj m).symm P = projToPrimTuple P :=
  rfl

/-- For a normalized primitive integer tuple `Q`, the multiplicative Weil height of `[Q] ∈ ℙ^m(ℚ)`
equals `max_i |Q_i|` (`v5_Submitted.tex:346-348`). -/
theorem mulHeight_primTupleToProj {m : ℕ}
    (Q : {Q : Fin (m + 1) → ℤ // IsNormalizedPrimTuple Q}) :
    (primTupleToProj Q).mulHeight = ⨆ i : Fin (m + 1), |(Q.1 i : ℝ)| := by
  unfold primTupleToProj
  rw [Projectivization.mulHeight_mk, Rat.mulHeight_eq_max_abs_of_gcd_eq_one Q.2.2,
    Finite.map_iSup_of_monotone _ Int.cast_mono]
  simp only [Int.cast_abs]

/-- Multiplicative Weil height of `P ∈ ℙ^m(ℚ)` in terms of its normalized primitive representative
`projToPrimTuple P`. -/
theorem mulHeight_projToPrimTuple {m : ℕ} (P : ProjSpaceQ m) :
    P.mulHeight = ⨆ i : Fin (m + 1), |((projToPrimTuple P).1 i : ℝ)| := by
  conv_lhs => rw [← (primTupleEquivProj m).right_inv P]
  exact mulHeight_primTupleToProj (projToPrimTuple P)

/-! ### 2. Projective space over commutative rings and prime-power reduction -/

/-- A tuple in `R^N` has a unit entry if at least one coordinate lies in `Rˣ`
(`v5_Submitted.tex:475`). -/
def HasUnitCoord {N : ℕ} {R : Type*} [CommRing R] (x : Fin N → R) : Prop :=
  ∃ i : Fin N, IsUnit (x i)

theorem hasUnitCoord_def {N : ℕ} {R : Type*} [CommRing R] (x : Fin N → R) :
    HasUnitCoord x = ∃ i : Fin N, IsUnit (x i) :=
  rfl

@[simp, grind =]
theorem hasUnitCoord_iff {N : ℕ} {R : Type*} [CommRing R] {x : Fin N → R} :
    HasUnitCoord x ↔ ∃ i : Fin N, IsUnit (x i) :=
  Iff.rfl

/-- Componentwise scaling action of `Rˣ` on unit-entry tuples in `R^N`. -/
instance instMulActionUnitsHasUnitCoord {N : ℕ} {R : Type*} [CommRing R] :
    MulAction Rˣ {x : Fin N → R // HasUnitCoord x} where
  smul c x := ⟨fun i ↦ (c : R) * x.1 i, by
    rcases x.2 with ⟨i, hi⟩
    exact ⟨i, c.isUnit.mul hi⟩⟩
  one_smul x := Subtype.ext (funext fun i ↦ one_mul (x.1 i))
  mul_smul c₁ c₂ x := Subtype.ext (funext fun i ↦ mul_assoc (c₁ : R) (c₂ : R) (x.1 i))

/-- Projective space `ℙ^m(R)` over a commutative unital ring `R`, defined as unit-entry tuples in
`R^{m+1}` modulo scaling by `Rˣ` (`v5_Submitted.tex:474-478`). -/
abbrev RingProj (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  Quotient (MulAction.orbitRel Rˣ {x : Fin (m + 1) → R // HasUnitCoord x})

/-- Equivalence class `[x] ∈ ℙ^m(R)` of a tuple `x : Fin (m + 1) → R` having a unit coordinate. -/
def ringProjMk {R : Type*} [CommRing R] {m : ℕ} (x : Fin (m + 1) → R) (hx : HasUnitCoord x) :
    RingProj R m :=
  Quotient.mk _ ⟨x, hx⟩

/-- Equality criterion in `RingProj R m` via `Rˣ`-scaling. -/
theorem ringProjMk_eq_ringProjMk_iff {R : Type*} [CommRing R] {m : ℕ}
    {x y : Fin (m + 1) → R} (hx : HasUnitCoord x) (hy : HasUnitCoord y) :
    ringProjMk x hx = ringProjMk y hy ↔ ∃ c : Rˣ, ∀ i : Fin (m + 1), x i = (c : R) * y i := by
  unfold ringProjMk
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun i ↦ (congr_fun (congr_arg Subtype.val hc) i).symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, Subtype.ext (funext fun i ↦ (hc i).symm)⟩

/-- The scaling action of `Rˣ` on `{x : Fin N → R // HasUnitCoord x}` is free. -/
theorem units_smul_eq_self_iff {N : ℕ} {R : Type*} [CommRing R] (c : Rˣ)
    (x : {x : Fin N → R // HasUnitCoord x}) : c • x = x ↔ c = 1 := by
  constructor
  · intro h
    rcases x.2 with ⟨i, u, hu⟩
    have hi : (c : R) * x.1 i = x.1 i := congr_fun (congr_arg Subtype.val h) i
    rw [← hu] at hi
    have hc1 : (c : R) = 1 := by
      have := congr_arg (· * (↑u⁻¹ : R)) hi
      simpa [mul_assoc] using this
    exact Units.ext hc1
  · rintro rfl
    exact one_smul _ _

/-- Over a field `K`, `RingProj K m` is canonically equivalent to
`Projectivization K (Fin (m + 1) → K)`. -/
noncomputable def ringProjEquivProjectivization (K : Type*) [Field K] (m : ℕ) :
    RingProj K m ≃ Projectivization K (Fin (m + 1) → K) where
  toFun := Quotient.lift
    (fun x ↦ Projectivization.mk K x.1 (by
      rcases x.2 with ⟨i, hi⟩
      intro h0
      exact hi.ne_zero (congr_fun h0 i)))
    (by
      rintro x y ⟨c, rfl⟩
      rw [Projectivization.mk_eq_mk_iff K]
      refine ⟨c, ?_⟩
      ext i
      rfl)
  invFun P := ringProjMk P.rep (by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp P.rep_ne_zero
    exact ⟨i, hi.isUnit⟩)
  left_inv := Quotient.ind fun x ↦ by
    dsimp only
    have hx_ne : x.1 ≠ 0 := by
      rcases x.2 with ⟨i, hi⟩
      intro h0
      exact hi.ne_zero (congr_fun h0 i)
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K x.1 hx_ne
    change ringProjMk _ _ = Quotient.mk _ x
    rw [show Quotient.mk _ x = ringProjMk x.1 x.2 from rfl, ringProjMk_eq_ringProjMk_iff]
    exact ⟨c, fun i ↦ by
      have hi := congr_fun hc i
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at hi
      exact hi.symm⟩
  right_inv P := P.mk_rep

/-- Every coprime integer tuple reduces modulo any prime power `p^n` (`p` prime) to a tuple with a
unit coordinate in `ZMod (p ^ n)`. -/
theorem hasUnitCoord_zmod_prime_pow_of_gcd_eq_one {N p n : ℕ} (hp : p.Prime)
    {Q : Fin N → ℤ} (hgcd : Finset.univ.gcd Q = 1) :
    HasUnitCoord (fun i : Fin N ↦ (Q i : ZMod (p ^ n))) := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp (ne_zero_of_gcd_eq_one hgcd)
  by_cases hn0 : n = 0
  · subst hn0
    rw [pow_zero]
    exact ⟨i₀, isUnit_of_subsingleton _⟩
  · by_contra hall
    rw [hasUnitCoord_iff] at hall
    push Not at hall
    have hp_dvd : ∀ i : Fin N, (p : ℤ) ∣ Q i := by
      intro i
      have hni : ¬ IsUnit (Q i : ZMod (p ^ n)) := hall i
      have hcop_not : ¬ Nat.Coprime (Q i).natAbs (p ^ n) := by
        intro hcop
        have hu : IsUnit ((Q i).natAbs : ZMod (p ^ n)) :=
          (ZMod.isUnit_iff_coprime (Q i).natAbs (p ^ n)).mpr hcop
        rcases Int.natAbs_eq (Q i) with hpos | hneg
        · apply hni
          have hcast : (Q i : ZMod (p ^ n)) = ((Q i).natAbs : ZMod (p ^ n)) := by
            conv_lhs => rw [hpos]
            simp
          rwa [hcast]
        · apply hni
          have hcast : (Q i : ZMod (p ^ n)) = -((Q i).natAbs : ZMod (p ^ n)) := by
            conv_lhs => rw [hneg]
            simp
          rw [hcast]
          exact hu.neg
      rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hn0), Nat.coprime_comm,
        hp.coprime_iff_not_dvd, not_not] at hcop_not
      exact Int.ofNat_dvd_left.mpr hcop_not
    have hp_dvd_one : (p : ℤ) ∣ 1 := by
      rw [← hgcd]
      exact Finset.dvd_gcd fun i _ ↦ hp_dvd i
    have hp_le_one : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hp_dvd_one
    have hp_gt : 1 < p := hp.one_lt
    omega

/-- Reduction of `P ∈ ℙ^m(ℚ)` modulo a prime power `p^n` (`v5_Submitted.tex:485-488`). -/
noncomputable def projRedPrimePow {m p n : ℕ} (hp : p.Prime) (P : ProjSpaceQ m) :
    RingProj (ZMod (p ^ n)) m :=
  ringProjMk (fun i ↦ ((projToPrimTuple P).1 i : ZMod (p ^ n)))
    (hasUnitCoord_zmod_prime_pow_of_gcd_eq_one hp (projToPrimTuple P).2.2)

theorem projRedPrimePow_def {m p n : ℕ} (hp : p.Prime) (P : ProjSpaceQ m) :
    projRedPrimePow (n := n) hp P =
      ringProjMk (fun i ↦ ((projToPrimTuple P).1 i : ZMod (p ^ n)))
        (hasUnitCoord_zmod_prime_pow_of_gcd_eq_one hp (projToPrimTuple P).2.2) :=
  rfl

/-- For any coprime integer tuple `Q` representing `P ∈ ℙ^m(ℚ)`, its mod-`p^n` class in
`RingProj (ZMod (p ^ n)) m` agrees with `projRedPrimePow hp P`. -/
theorem projRedPrimePow_eq_of_gcd_eq_one {m p n : ℕ} (hp : p.Prime) {Q : Fin (m + 1) → ℤ}
    (hgcd : Finset.univ.gcd Q = 1) :
    projRedPrimePow (n := n) hp
        (Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q)
          (intCast_comp_ne_zero (ne_zero_of_gcd_eq_one hgcd))) =
      ringProjMk (fun i ↦ (Q i : ZMod (p ^ n)))
        (hasUnitCoord_zmod_prime_pow_of_gcd_eq_one hp hgcd) := by
  let P := Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q)
    (intCast_comp_ne_zero (ne_zero_of_gcd_eq_one hgcd))
  rcases isNormalizedPrimTuple_xor_neg hgcd with ⟨hQ, _⟩ | ⟨_, hnQ⟩
  · have hPQ : projToPrimTuple P = ⟨Q, hQ⟩ := (primTupleEquivProj m).left_inv ⟨Q, hQ⟩
    unfold projRedPrimePow
    change ringProjMk (fun i ↦ ((projToPrimTuple P).1 i : ZMod (p ^ n))) _ = _
    simp only [hPQ]
  · have hPneg : P = primTupleToProj ⟨-Q, hnQ⟩ := by
      unfold primTupleToProj
      rw [Projectivization.mk_eq_mk_iff ℚ]
      exact ⟨-1, by ext i; simp⟩
    have hPQ : (projToPrimTuple P).1 = -Q := by
      rw [hPneg]
      exact congr_arg Subtype.val ((primTupleEquivProj m).left_inv ⟨-Q, hnQ⟩)
    unfold projRedPrimePow
    rw [ringProjMk_eq_ringProjMk_iff]
    refine ⟨-1, fun i ↦ ?_⟩
    have hPQ_i : (projToPrimTuple P).1 i = -Q i := congr_fun hPQ i
    rw [hPQ_i]
    simp

end Papers.arxiv_2408_15648
