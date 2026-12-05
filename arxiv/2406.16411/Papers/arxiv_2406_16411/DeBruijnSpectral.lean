module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuo Li,
"On the Orthogonality of Generalized Pattern Sequences", arXiv:2406.16411 (v1),
https://arxiv.org/abs/2406.16411v1 (EPTCS 403, 2024, pp. 139-144, doi:10.4204/EPTCS.403.29).
Original paper copyright (c) 2024 Shuo Li, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Rigidity and Cesàro Decay for Phase-Weighted de Bruijn Matrices

Spectral theory, combinatorial power identities, Wielandt-type boundary rigidity, and
Cesàro averaging lemmas for unit-modulus phase-weighted de Bruijn transition matrices
`deBruijnPhaseMatrix`.

## Main declarations

* `GeneralizedPatternSequence.deBruijnPhaseMatrix`, `deBruijnPhaseMatrix_def`,
  `deBruijnPhaseMatrix_apply`, `deBruijnPhaseMatrix_apply_coord`,
  `deBruijnPhaseMatrix_apply_eq_zero_of_ne`, `deBruijnPhaseMatrix_coord_iff`,
  `deBruijnPhaseMatrix_mulVec_apply`, `deBruijnPhaseMatrix_mulVec_apply_at`.
* `GeneralizedPatternSequence.unweightedDeBruijnMatrix`, `unweightedDeBruijnMatrix_def`,
  `unweightedDeBruijnMatrix_apply`, `unweightedDeBruijnMatrix_mulVec_apply`,
  `unweightedDeBruijnMatrix_pow_mulVec_apply`, `unweightedDeBruijnMatrix_pow_self_mulVec_apply`,
  `unweightedDeBruijnMatrix_pow_self_apply`, `unweightedDeBruijnMatrix_pow_pred_mulVec_apply`,
  `unweightedDeBruijnMatrix_pow_pred_mulVec_of_periodic`,
  `unweightedDeBruijnMatrix_pow_pred_mulVec_eq_zero_iff_of_periodic`,
  `unweightedDeBruijnMatrix_pow_pred_mulVec_eq_zero_iff_pow_self_of_periodic`,
  `unweightedDeBruijnMatrix_mulVec_ones`, `hasEigenvalue_unweightedDeBruijnMatrix`.
* `GeneralizedPatternSequence.mem_spectrum_iff_hasEigenvalue`,
  `hasEigenvalue_iff_exists_mulVec_eq_smul`, `mem_spectrum_iff_exists_mulVec_eq_smul`,
  `norm_le_of_mem_spectrum_deBruijnPhaseMatrix`, `eq_base_and_forall_eq_one_of_norm_eq`,
  `hasEigenvalue_deBruijnPhaseMatrix_iff_forall_eq_one`,
  `norm_lt_of_mem_spectrum_of_not_hasEigenvalue`,
  `exists_pow_mulVec_bound_of_not_hasEigenvalue`,
  `exists_subcritical_bound_of_not_hasEigenvalue`.
* `GeneralizedPatternSequence.tendsto_cesaro_zero_of_adic_block_bound`,
  `tendsto_cesaro_periodic`, `tendsto_cesaro_periodic_iff`.

## Source correspondence

Formalizes the de Bruijn transition matrix construction and spectral/Cesàro engine supporting
`blockcounting.tex` (`arXiv:2406.16411v1`), Section 3
(`\label{thm:matr}` and `\label{thm:sum}`), independent of pattern-sequence definitions.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Topology
open Filter

namespace GeneralizedPatternSequence

/-! ### 1. Index arithmetic and de Bruijn phase matrices -/

section DeBruijnMatrix

private theorem pow_eq_mul_pow_sub_one {b l : ℕ} (hl : 1 ≤ l) :
    b ^ l = b * b ^ (l - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ']

private theorem pow_eq_pow_sub_one_mul {b l : ℕ} (hl : 1 ≤ l) :
    b ^ l = b ^ (l - 1) * b := by
  conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ]

private theorem mul_add_lt_mul_of_lt {a A c B : ℕ} (ha : a < A) (hc : c < B) :
    a * B + c < A * B := by
  calc a * B + c < a * B + B := Nat.add_lt_add_left hc (a * B)
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right B ha

private theorem mul_add_mod_mul {A B C u : ℕ} (hB : 0 < B) (hu : u < C) :
    (A * C + u) % (B * C) = (A % B) * C + u := by
  have h1 : (A % B) * C + u < B * C := mul_add_lt_mul_of_lt (Nat.mod_lt A hB) hu
  have hdecomp : A * C + u = (A / B) * (B * C) + ((A % B) * C + u) := by
    calc A * C + u = (B * (A / B) + A % B) * C + u := by rw [Nat.div_add_mod]
      _ = (A / B) * (B * C) + ((A % B) * C + u) := by ring
  rw [hdecomp, Nat.mul_comm (A / B) (B * C), Nat.mul_add_mod, Nat.mod_eq_of_lt h1]

private theorem mod_pow_mod_pow_of_le {b m n x : ℕ} (hmn : m ≤ n) :
    (x % b ^ n) % b ^ m = x % b ^ m :=
  Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow b hmn)

private theorem div_pow_sub_one_lt {b l : ℕ} (hl : 1 ≤ l) (x : Fin (b ^ l)) :
    x.1 / b ^ (l - 1) < b :=
  Nat.div_lt_of_lt_mul
    (x.2.trans_eq (by rw [← pow_succ, Nat.sub_add_cancel hl] : b ^ l = b ^ (l - 1) * b))

private theorem div_base_lt {b l : ℕ} (hl : 1 ≤ l) (y : Fin (b ^ l)) :
    y.1 / b < b ^ (l - 1) :=
  Nat.div_lt_of_lt_mul
    (y.2.trans_eq (by rw [← pow_succ', Nat.sub_add_cancel hl] : b ^ l = b * b ^ (l - 1)))

private def colEquiv (b l : ℕ) (hb : 1 < b) (hl : 1 ≤ l) :
    Fin (b ^ (l - 1)) × Fin b ≃ Fin (b ^ l) where
  toFun p := ⟨p.1.1 * b + p.2.1, by
    rw [pow_eq_pow_sub_one_mul hl]
    exact mul_add_lt_mul_of_lt p.1.2 p.2.2⟩
  invFun y := (⟨y.1 / b, div_base_lt hl y⟩, ⟨y.1 % b, Nat.mod_lt y.1 (by omega)⟩)
  left_inv p := by
    ext
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt p.2.2,
        Nat.zero_add]
    · dsimp
      rw [Nat.mul_comm p.1.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv y := by
    ext
    dsimp
    exact Nat.div_add_mod' y.1 b

/-- The `b ^ l × b ^ l` phase-weighted de Bruijn transition matrix associated to phase weights
`V : Fin b → Fin (b ^ l) → ℂ` (returning `0` outside the base/length regime `1 ≤ l ∧ 1 < b`). -/
def deBruijnPhaseMatrix (b l : ℕ) (V : Fin b → Fin (b ^ l) → ℂ) :
    Matrix (Fin (b ^ l)) (Fin (b ^ l)) ℂ :=
  if h : 1 ≤ l ∧ 1 < b then
    Matrix.of fun x y ↦
      if x.1 % b ^ (l - 1) = y.1 / b then
        V ⟨x.1 / b ^ (l - 1), Nat.div_lt_of_lt_mul
          (x.2.trans_eq (by rw [← pow_succ, Nat.sub_add_cancel h.1]))⟩ y
      else 0
  else 0

/-- Definitional unfolding of `deBruijnPhaseMatrix`. -/
theorem deBruijnPhaseMatrix_def (b l : ℕ) (V : Fin b → Fin (b ^ l) → ℂ) :
    deBruijnPhaseMatrix b l V =
      if h : 1 ≤ l ∧ 1 < b then
        Matrix.of fun x y ↦
          if x.1 % b ^ (l - 1) = y.1 / b then
            V ⟨x.1 / b ^ (l - 1), Nat.div_lt_of_lt_mul
              (x.2.trans_eq (by rw [← pow_succ, Nat.sub_add_cancel h.1]))⟩ y
          else 0
      else 0 := rfl

@[simp, grind =]
theorem deBruijnPhaseMatrix_apply {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (V : Fin b → Fin (b ^ l) → ℂ) (x y : Fin (b ^ l)) :
    deBruijnPhaseMatrix b l V x y =
      if x.1 % b ^ (l - 1) = y.1 / b then
        V ⟨x.1 / b ^ (l - 1), Nat.div_lt_of_lt_mul
          (x.2.trans_eq (by rw [← pow_succ, Nat.sub_add_cancel hl]))⟩ y
      else 0 := by
  simp only [deBruijnPhaseMatrix_def, hl, hb, and_self, ↓reduceDIte, Matrix.of_apply]

/-- Coordinate entry formula for `deBruijnPhaseMatrix` at `(s * b ^ (l - 1) + r, r * b + t)`. -/
theorem deBruijnPhaseMatrix_apply_coord {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (V : Fin b → Fin (b ^ l) → ℂ) (s t : Fin b) (r : Fin (b ^ (l - 1))) :
    deBruijnPhaseMatrix b l V
        ⟨s.1 * b ^ (l - 1) + r.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 _) (by
            rw [← Nat.succ_mul]
            exact (Nat.mul_le_mul_right _ s.2).trans_eq
              (by rw [← pow_succ', Nat.sub_add_cancel hl]))⟩
        ⟨r.1 * b + t.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _) (by
            rw [← Nat.succ_mul]
            exact (Nat.mul_le_mul_right _ r.2).trans_eq
              (by rw [← pow_succ, Nat.sub_add_cancel hl]))⟩ =
      V s
        ⟨r.1 * b + t.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _) (by
            rw [← Nat.succ_mul]
            exact (Nat.mul_le_mul_right _ r.2).trans_eq
              (by rw [← pow_succ, Nat.sub_add_cancel hl]))⟩ := by
  rw [deBruijnPhaseMatrix_apply hb hl]
  have hmod : (s.1 * b ^ (l - 1) + r.1) % b ^ (l - 1) = r.1 := by
    rw [Nat.mul_comm s.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  have hdiv : (r.1 * b + t.1) / b = r.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt t.2, Nat.zero_add]
  have hdiv_row : (s.1 * b ^ (l - 1) + r.1) / b ^ (l - 1) = s.1 := by
    have hpow_pos : 0 < b ^ (l - 1) := pow_pos (by omega) _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt r.2, Nat.zero_add]
  have hcond : (s.1 * b ^ (l - 1) + r.1) % b ^ (l - 1) = (r.1 * b + t.1) / b :=
    hmod.trans hdiv.symm
  simp only [hcond, ↓reduceIte]
  congr 1
  exact Fin.ext hdiv_row

/-- Entries of `deBruijnPhaseMatrix` vanish whenever `x % b ^ (l - 1) ≠ y / b`. -/
theorem deBruijnPhaseMatrix_apply_eq_zero_of_ne {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (V : Fin b → Fin (b ^ l) → ℂ) {x y : Fin (b ^ l)}
    (hxy : x.1 % b ^ (l - 1) ≠ y.1 / b) :
    deBruijnPhaseMatrix b l V x y = 0 := by
  rw [deBruijnPhaseMatrix_apply hb hl]
  simp only [hxy, ↓reduceIte]

/-- Equivalence between having overlapping `(l - 1)`-digit prefix/suffix coordinates and the
de Bruijn transition condition `x % b ^ (l - 1) = y / b`. -/
theorem deBruijnPhaseMatrix_coord_iff {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (x y : Fin (b ^ l)) :
    (∃ (r : Fin (b ^ (l - 1))) (s t : Fin b),
      x.1 = s.1 * b ^ (l - 1) + r.1 ∧ y.1 = r.1 * b + t.1) ↔
      x.1 % b ^ (l - 1) = y.1 / b := by
  constructor
  · rintro ⟨r, s, t, hx, hy⟩
    rw [hx, hy, Nat.mul_comm s.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2,
      Nat.add_comm (r.1 * b), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt t.2, Nat.zero_add]
  · intro hxy
    refine ⟨⟨x.1 % b ^ (l - 1), Nat.mod_lt x.1 (pow_pos (by omega) _)⟩,
      ⟨x.1 / b ^ (l - 1), div_pow_sub_one_lt hl x⟩,
      ⟨y.1 % b, Nat.mod_lt y.1 (by omega)⟩, ?_, ?_⟩
    · exact (Nat.div_add_mod' x.1 (b ^ (l - 1))).symm
    · dsimp
      rw [hxy]
      exact (Nat.div_add_mod' y.1 b).symm

/-- Row-action formula for `deBruijnPhaseMatrix b l V *ᵥ v` at row index
`s * b ^ (l - 1) + r`. -/
theorem deBruijnPhaseMatrix_mulVec_apply {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (V : Fin b → Fin (b ^ l) → ℂ) (v : Fin (b ^ l) → ℂ)
    (s : Fin b) (r : Fin (b ^ (l - 1))) :
    (deBruijnPhaseMatrix b l V *ᵥ v)
        ⟨s.1 * b ^ (l - 1) + r.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 _) (by
            rw [← Nat.succ_mul]
            exact (Nat.mul_le_mul_right _ s.2).trans_eq
              (by rw [← pow_succ', Nat.sub_add_cancel hl]))⟩ =
      ∑ t : Fin b,
        V s
          ⟨r.1 * b + t.1,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _) (by
              rw [← Nat.succ_mul]
              exact (Nat.mul_le_mul_right _ r.2).trans_eq
                (by rw [← pow_succ, Nat.sub_add_cancel hl]))⟩ *
        v ⟨r.1 * b + t.1,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _) (by
              rw [← Nat.succ_mul]
              exact (Nat.mul_le_mul_right _ r.2).trans_eq
                (by rw [← pow_succ, Nat.sub_add_cancel hl]))⟩ := by
  rw [Matrix.mulVec, dotProduct]
  rw [← (colEquiv b l hb hl).sum_comp]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_eq_single r ?_ (fun hr ↦ absurd (Finset.mem_univ r) hr)).trans ?_
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hne : (s.1 * b ^ (l - 1) + r.1) % b ^ (l - 1) ≠ (r'.1 * b + t.1) / b := by
      rw [Nat.mul_comm s.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2,
        Nat.add_comm (r'.1 * b), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt t.2, Nat.zero_add]
      exact fun heq ↦ hr' (Fin.ext heq.symm)
    change deBruijnPhaseMatrix b l V ⟨s.1 * b ^ (l - 1) + r.1, _⟩ ⟨r'.1 * b + t.1, _⟩ * v _ = 0
    rw [deBruijnPhaseMatrix_apply_eq_zero_of_ne hb hl _ hne, zero_mul]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    change deBruijnPhaseMatrix b l V ⟨s.1 * b ^ (l - 1) + r.1, _⟩ ⟨r.1 * b + t.1, _⟩ *
      v ⟨r.1 * b + t.1, _⟩ = _
    rw [deBruijnPhaseMatrix_apply_coord hb hl V s t r]

/-- Row-action formula for `deBruijnPhaseMatrix b l V *ᵥ v` at an arbitrary row index
`x : Fin (b ^ l)`. -/
theorem deBruijnPhaseMatrix_mulVec_apply_at {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (V : Fin b → Fin (b ^ l) → ℂ) (v : Fin (b ^ l) → ℂ) (x : Fin (b ^ l)) :
    (deBruijnPhaseMatrix b l V *ᵥ v) x =
      ∑ t : Fin b,
        V ⟨x.1 / b ^ (l - 1), Nat.div_lt_of_lt_mul
          (x.2.trans_eq (by rw [← pow_succ, Nat.sub_add_cancel hl]))⟩
          ⟨(x.1 % b ^ (l - 1)) * b + t.1,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _) (by
              rw [← Nat.succ_mul]
              exact (Nat.mul_le_mul_right _ (Nat.mod_lt x.1 (pow_pos (by omega) _))).trans_eq
                (by rw [← pow_succ, Nat.sub_add_cancel hl]))⟩ *
        v ⟨(x.1 % b ^ (l - 1)) * b + t.1,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _) (by
              rw [← Nat.succ_mul]
              exact (Nat.mul_le_mul_right _ (Nat.mod_lt x.1 (pow_pos (by omega) _))).trans_eq
                (by rw [← pow_succ, Nat.sub_add_cancel hl]))⟩ := by
  let s : Fin b := ⟨x.1 / b ^ (l - 1), div_pow_sub_one_lt hl x⟩
  let r : Fin (b ^ (l - 1)) := ⟨x.1 % b ^ (l - 1), Nat.mod_lt x.1 (pow_pos (by omega) _)⟩
  have hx : x = ⟨s.1 * b ^ (l - 1) + r.1, rowCoord_lt hl s r⟩ := by
    ext
    exact (Nat.div_add_mod' x.1 (b ^ (l - 1))).symm
  conv_lhs => rw [hx]
  exact deBruijnPhaseMatrix_mulVec_apply hb hl V v s r
where
  rowCoord_lt {b l : ℕ} (hl : 1 ≤ l) (s : Fin b) (r : Fin (b ^ (l - 1))) :
      s.1 * b ^ (l - 1) + r.1 < b ^ l := by
    rw [pow_eq_mul_pow_sub_one hl]
    exact mul_add_lt_mul_of_lt s.2 r.2

end DeBruijnMatrix

/-! ### 2. Unweighted de Bruijn matrix and powers -/

section UnweightedDeBruijn

private theorem pow_block_lt {b l k : ℕ} (hb : 0 < b) (hk : k ≤ l)
    (x : Fin (b ^ l)) (u : Fin (b ^ k)) :
    (x.1 % b ^ (l - k)) * b ^ k + u.1 < b ^ l := by
  have hlt : (x.1 % b ^ (l - k)) * b ^ k + u.1 < b ^ (l - k) * b ^ k :=
    mul_add_lt_mul_of_lt (Nat.mod_lt x.1 (pow_pos hb _)) u.2
  rwa [← pow_add, Nat.sub_add_cancel hk] at hlt

private def powSplitEquiv (b k : ℕ) (hb : 1 < b) :
    Fin b × Fin (b ^ k) ≃ Fin (b ^ (k + 1)) where
  toFun p := ⟨p.1.1 * b ^ k + p.2.1, by
    rw [pow_succ']
    exact mul_add_lt_mul_of_lt p.1.2 p.2.2⟩
  invFun u :=
    (⟨u.1 / b ^ k, Nat.div_lt_of_lt_mul (u.2.trans_eq (pow_succ b k))⟩,
     ⟨u.1 % b ^ k, Nat.mod_lt u.1 (pow_pos (by omega) _)⟩)
  left_inv p := by
    ext
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by omega) _),
        Nat.div_eq_of_lt p.2.2, Nat.zero_add]
    · dsimp
      rw [Nat.mul_comm p.1.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv u := by
    ext
    dsimp
    exact Nat.div_add_mod' u.1 (b ^ k)

/-- The unweighted `b ^ l × b ^ l` de Bruijn transition matrix obtained by setting all phase
weights to `1`. -/
def unweightedDeBruijnMatrix (b l : ℕ) : Matrix (Fin (b ^ l)) (Fin (b ^ l)) ℂ :=
  deBruijnPhaseMatrix b l (fun _ _ ↦ 1)

/-- Definitional unfolding of `unweightedDeBruijnMatrix`. -/
theorem unweightedDeBruijnMatrix_def (b l : ℕ) :
    unweightedDeBruijnMatrix b l = deBruijnPhaseMatrix b l (fun _ _ ↦ 1) := rfl

@[simp, grind =]
theorem unweightedDeBruijnMatrix_apply {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (x y : Fin (b ^ l)) :
    unweightedDeBruijnMatrix b l x y =
      if x.1 % b ^ (l - 1) = y.1 / b then 1 else 0 := by
  rw [unweightedDeBruijnMatrix_def, deBruijnPhaseMatrix_apply hb hl]

/-- Row-action formula for `unweightedDeBruijnMatrix b l *ᵥ v`. -/
theorem unweightedDeBruijnMatrix_mulVec_apply {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (v : Fin (b ^ l) → ℂ) (x : Fin (b ^ l)) :
    (unweightedDeBruijnMatrix b l *ᵥ v) x =
      ∑ t : Fin b,
        v ⟨(x.1 % b ^ (l - 1)) * b + t.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _) (by
            rw [← Nat.succ_mul]
            exact (Nat.mul_le_mul_right _ (Nat.mod_lt x.1 (pow_pos (by omega) _))).trans_eq
              (by rw [← pow_succ, Nat.sub_add_cancel hl]))⟩ := by
  rw [unweightedDeBruijnMatrix_def, deBruijnPhaseMatrix_mulVec_apply_at hb hl]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [one_mul]

/-- Action of powers `(unweightedDeBruijnMatrix b l ^ k) *ᵥ v` for `k ≤ l`. -/
theorem unweightedDeBruijnMatrix_pow_mulVec_apply {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    {k : ℕ} (hk : k ≤ l) (v : Fin (b ^ l) → ℂ) (x : Fin (b ^ l)) :
    ((unweightedDeBruijnMatrix b l ^ k) *ᵥ v) x =
      ∑ u : Fin (b ^ k),
        v ⟨(x.1 % b ^ (l - k)) * b ^ k + u.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left u.2 _) (by
            rw [← Nat.succ_mul]
            exact (Nat.mul_le_mul_right _ (Nat.mod_lt x.1 (pow_pos (by omega) _))).trans_eq
              (by rw [← pow_add, Nat.sub_add_cancel hk]))⟩ := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    have hcard : (Finset.univ : Finset (Fin (b ^ 0))) = {⟨0, by simp⟩} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      exact Nat.lt_one_iff.mp (by simpa only [pow_zero] using u.2)
    rw [hcard, Finset.sum_singleton]
    congr 1
    ext
    simp [Nat.mod_eq_of_lt x.2]
  | succ k ih =>
    have hk_le : k ≤ l := Nat.le_of_succ_le hk
    rw [pow_succ', ← Matrix.mulVec_mulVec, unweightedDeBruijnMatrix_mulVec_apply hb hl]
    simp_rw [ih hk_le]
    rw [← (powSplitEquiv b k hb).sum_comp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    ext
    dsimp [powSplitEquiv]
    have hsub : l - k = (l - (k + 1)) + 1 := by omega
    have hle : l - (k + 1) ≤ l - 1 := by omega
    have hpow_sub : b ^ (l - k) = b ^ (l - (k + 1)) * b := by rw [hsub, pow_succ]
    have hmod1 : ((x.1 % b ^ (l - 1)) * b + t.1) % b ^ (l - k) =
        (x.1 % b ^ (l - (k + 1))) * b + t.1 := by
      rw [hpow_sub, mul_add_mod_mul (pow_pos (by omega) _) t.2, mod_pow_mod_pow_of_le hle]
    rw [hmod1, pow_succ']
    ring

/-- Applying `unweightedDeBruijnMatrix b l ^ l` to any vector sums all entries. -/
theorem unweightedDeBruijnMatrix_pow_self_mulVec_apply {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (v : Fin (b ^ l) → ℂ) (x : Fin (b ^ l)) :
    ((unweightedDeBruijnMatrix b l ^ l) *ᵥ v) x = ∑ y : Fin (b ^ l), v y := by
  rw [unweightedDeBruijnMatrix_pow_mulVec_apply hb hl le_rfl]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy : (⟨(x.1 % b ^ (l - l)) * b ^ l + y.1,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left y.2 _) (by
        rw [← Nat.succ_mul]
        exact (Nat.mul_le_mul_right _ (Nat.mod_lt x.1 (pow_pos (by omega) _))).trans_eq
          (by rw [← pow_add, Nat.sub_add_cancel le_rfl]))⟩ : Fin (b ^ l)) = y := by
    ext
    simp only [Nat.sub_self, pow_zero, Nat.mod_one, zero_mul, zero_add]
  rw [hy]

/-- Every entry of `unweightedDeBruijnMatrix b l ^ l` equals `1`. -/
theorem unweightedDeBruijnMatrix_pow_self_apply {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (x y : Fin (b ^ l)) :
    (unweightedDeBruijnMatrix b l ^ l) x y = 1 := by
  have h := unweightedDeBruijnMatrix_pow_self_mulVec_apply hb hl (Pi.single y 1) x
  simpa [Matrix.mulVec_single_one] using h

/-- Action of `(unweightedDeBruijnMatrix b l ^ (l - 1)) *ᵥ v`. -/
theorem unweightedDeBruijnMatrix_pow_pred_mulVec_apply {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (v : Fin (b ^ l) → ℂ) (x : Fin (b ^ l)) :
    ((unweightedDeBruijnMatrix b l ^ (l - 1)) *ᵥ v) x =
      ∑ u : Fin (b ^ (l - 1)),
        v ⟨(x.1 % b) * b ^ (l - 1) + u.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left u.2 _) (by
            rw [← Nat.succ_mul]
            exact (Nat.mul_le_mul_right _ (Nat.mod_lt x.1 (by omega))).trans_eq
              (by rw [← pow_succ', Nat.sub_add_cancel hl]))⟩ := by
  have h := unweightedDeBruijnMatrix_pow_mulVec_apply hb hl (Nat.sub_le l 1) v x
  have h1 : l - (l - 1) = 1 := by omega
  simpa [h1] using h

/-- If `v` is periodic with period `b ^ (l - 1)`, then `(M ^ (l - 1)) *ᵥ v` is constant with
value `∑ u : Fin (b ^ (l - 1)), v u`. -/
theorem unweightedDeBruijnMatrix_pow_pred_mulVec_of_periodic {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    {v : Fin (b ^ l) → ℂ}
    (hv : ∀ (d : Fin b) (u : Fin (b ^ (l - 1))),
      v ⟨d.1 * b ^ (l - 1) + u.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left u.2 _) (by
          rw [← Nat.succ_mul]
          exact (Nat.mul_le_mul_right _ d.2).trans_eq
            (by rw [← pow_succ', Nat.sub_add_cancel hl]))⟩ =
        v ⟨u.1, Nat.lt_of_lt_of_le u.2 (by
          rw [← Nat.sub_add_cancel hl, pow_succ']
          exact Nat.le_mul_of_pos_left _ (by omega))⟩)
    (x : Fin (b ^ l)) :
    ((unweightedDeBruijnMatrix b l ^ (l - 1)) *ᵥ v) x =
      ∑ u : Fin (b ^ (l - 1)),
        v ⟨u.1, Nat.lt_of_lt_of_le u.2 (by
          rw [← Nat.sub_add_cancel hl, pow_succ']
          exact Nat.le_mul_of_pos_left _ (by omega))⟩ := by
  rw [unweightedDeBruijnMatrix_pow_pred_mulVec_apply hb hl]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact hv ⟨x.1 % b, Nat.mod_lt x.1 (by omega)⟩ u

/-- For a `b ^ (l - 1)`-periodic vector `v`, `(M ^ (l - 1)) *ᵥ v = 0` iff the first period sum
vanishes. -/
theorem unweightedDeBruijnMatrix_pow_pred_mulVec_eq_zero_iff_of_periodic {b l : ℕ} (hb : 1 < b)
    (hl : 1 ≤ l) {v : Fin (b ^ l) → ℂ}
    (hv : ∀ (d : Fin b) (u : Fin (b ^ (l - 1))),
      v ⟨d.1 * b ^ (l - 1) + u.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left u.2 _) (by
          rw [← Nat.succ_mul]
          exact (Nat.mul_le_mul_right _ d.2).trans_eq
            (by rw [← pow_succ', Nat.sub_add_cancel hl]))⟩ =
        v ⟨u.1, Nat.lt_of_lt_of_le u.2 (by
          rw [← Nat.sub_add_cancel hl, pow_succ']
          exact Nat.le_mul_of_pos_left _ (by omega))⟩) :
    (unweightedDeBruijnMatrix b l ^ (l - 1)) *ᵥ v = 0 ↔
      ∑ u : Fin (b ^ (l - 1)),
        v ⟨u.1, Nat.lt_of_lt_of_le u.2 (by
          rw [← Nat.sub_add_cancel hl, pow_succ']
          exact Nat.le_mul_of_pos_left _ (by omega))⟩ = 0 := by
  have hx0 : 0 < b ^ l := pow_pos (by omega) _
  let x0 : Fin (b ^ l) := ⟨0, hx0⟩
  constructor
  · intro hzero
    have h0 := congr_fun hzero x0
    rwa [unweightedDeBruijnMatrix_pow_pred_mulVec_of_periodic hb hl hv x0, Pi.zero_apply] at h0
  · intro hsum
    ext x
    rw [unweightedDeBruijnMatrix_pow_pred_mulVec_of_periodic hb hl hv x, hsum, Pi.zero_apply]

/-- For a `b ^ (l - 1)`-periodic vector `v`, `(M ^ (l - 1)) *ᵥ v = 0` iff `(M ^ l) *ᵥ v = 0`. -/
theorem unweightedDeBruijnMatrix_pow_pred_mulVec_eq_zero_iff_pow_self_of_periodic {b l : ℕ}
    (hb : 1 < b) (hl : 1 ≤ l) {v : Fin (b ^ l) → ℂ}
    (hv : ∀ (d : Fin b) (u : Fin (b ^ (l - 1))),
      v ⟨d.1 * b ^ (l - 1) + u.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left u.2 _) (by
          rw [← Nat.succ_mul]
          exact (Nat.mul_le_mul_right _ d.2).trans_eq
            (by rw [← pow_succ', Nat.sub_add_cancel hl]))⟩ =
        v ⟨u.1, Nat.lt_of_lt_of_le u.2 (by
          rw [← Nat.sub_add_cancel hl, pow_succ']
          exact Nat.le_mul_of_pos_left _ (by omega))⟩) :
    (unweightedDeBruijnMatrix b l ^ (l - 1)) *ᵥ v = 0 ↔
      (unweightedDeBruijnMatrix b l ^ l) *ᵥ v = 0 := by
  rw [unweightedDeBruijnMatrix_pow_pred_mulVec_eq_zero_iff_of_periodic hb hl hv]
  let hrowEquiv : Fin b × Fin (b ^ (l - 1)) ≃ Fin (b ^ l) :=
    { toFun := fun p ↦ ⟨p.1.1 * b ^ (l - 1) + p.2.1, by
        rw [pow_eq_mul_pow_sub_one hl]
        exact mul_add_lt_mul_of_lt p.1.2 p.2.2⟩
      invFun := fun y ↦
        (⟨y.1 / b ^ (l - 1), div_pow_sub_one_lt hl y⟩,
         ⟨y.1 % b ^ (l - 1), Nat.mod_lt y.1 (pow_pos (by omega) _)⟩)
      left_inv := fun p ↦ by
        ext
        · dsimp
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by omega) _),
            Nat.div_eq_of_lt p.2.2, Nat.zero_add]
        · dsimp
          rw [Nat.mul_comm p.1.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
      right_inv := fun y ↦ by
        ext
        exact Nat.div_add_mod' y.1 (b ^ (l - 1)) }
  let S : ℂ := ∑ u : Fin (b ^ (l - 1)),
    v ⟨u.1, Nat.lt_of_lt_of_le u.2 (by
      rw [← Nat.sub_add_cancel hl, pow_succ']
      exact Nat.le_mul_of_pos_left _ (by omega))⟩
  have htotal : ∑ y : Fin (b ^ l), v y = (b : ℂ) * S := by
    rw [← hrowEquiv.sum_comp, Fintype.sum_prod_type]
    have hconst : ∀ d : Fin b, ∑ u : Fin (b ^ (l - 1)), v (hrowEquiv (d, u)) = S :=
      fun d ↦ Finset.sum_congr rfl fun u _ ↦ by dsimp [hrowEquiv]; exact hv d u
    simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hx0 : 0 < b ^ l := pow_pos (by omega) _
  let x0 : Fin (b ^ l) := ⟨0, hx0⟩
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hS
    change S = 0 at hS
    ext x
    rw [unweightedDeBruijnMatrix_pow_self_mulVec_apply hb hl, htotal, hS, mul_zero, Pi.zero_apply]
  · intro hpow
    have h0 := congr_fun hpow x0
    rw [unweightedDeBruijnMatrix_pow_self_mulVec_apply hb hl, htotal, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left hb0

/-- The all-ones vector is an eigenvector of `unweightedDeBruijnMatrix b l` with eigenvalue `b`. -/
theorem unweightedDeBruijnMatrix_mulVec_ones {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l) :
    unweightedDeBruijnMatrix b l *ᵥ (fun _ ↦ 1) = (b : ℂ) • (fun _ ↦ 1) := by
  ext x
  rw [unweightedDeBruijnMatrix_mulVec_apply hb hl]
  simp

/-- `(b : ℂ)` is an eigenvalue of `Matrix.toLin' (unweightedDeBruijnMatrix b l)`. -/
theorem hasEigenvalue_unweightedDeBruijnMatrix {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l) :
    Module.End.HasEigenvalue (Matrix.toLin' (unweightedDeBruijnMatrix b l)) (b : ℂ) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ ↦ 1) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    simpa [Matrix.toLin'_apply'] using unweightedDeBruijnMatrix_mulVec_ones hb hl
  · intro h0
    have hval := congr_fun h0 ⟨0, pow_pos (by omega) _⟩
    simp at hval

end UnweightedDeBruijn

/-! ### 3. Wielandt spectral rigidity and subcritical decay -/

section SpectralRigidity

/-- Membership in `spectrum ℂ M` is equivalent to `Module.End.HasEigenvalue (Matrix.toLin' M)`. -/
theorem mem_spectrum_iff_hasEigenvalue {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ Module.End.HasEigenvalue (Matrix.toLin' M) μ := by
  rw [← Matrix.spectrum_toLin' M, Module.End.hasEigenvalue_iff_mem_spectrum]

/-- `Module.End.HasEigenvalue (Matrix.toLin' M) μ` is equivalent to the existence of a nonzero
vector `v` satisfying `M *ᵥ v = μ • v`. -/
theorem hasEigenvalue_iff_exists_mulVec_eq_smul {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' M) μ ↔ ∃ v : Fin N → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine ⟨v, hv.2, ?_⟩
    simpa [Matrix.toLin'_apply'] using hv.apply_eq_smul
  · rintro ⟨v, hv_ne, hv_eq⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    simpa [Matrix.toLin'_apply'] using hv_eq

/-- Membership in `spectrum ℂ M` is equivalent to the existence of a nonzero eigenvector
`v : Fin N → ℂ` with `M *ᵥ v = μ • v`. -/
theorem mem_spectrum_iff_exists_mulVec_eq_smul {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ ∃ v : Fin N → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v :=
  (mem_spectrum_iff_hasEigenvalue M μ).trans (hasEigenvalue_iff_exists_mulVec_eq_smul M μ)

/-- Every eigenvalue of a unit-modulus phase-weighted de Bruijn matrix has norm at most `b`. -/
theorem norm_le_of_mem_spectrum_deBruijnPhaseMatrix {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    {V : Fin b → Fin (b ^ l) → ℂ} (hV_norm : ∀ s y, ‖V s y‖ = 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (deBruijnPhaseMatrix b l V)) :
    ‖μ‖ ≤ (b : ℝ) := by
  obtain ⟨v, hv_ne, hv_eq⟩ := (mem_spectrum_iff_exists_mulVec_eq_smul _ μ).mp hμ
  have hne : (Finset.univ : Finset (Fin (b ^ l))).Nonempty := ⟨⟨0, pow_pos (by omega) _⟩, by simp⟩
  obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_eq_sup' hne (fun x ↦ ‖v x‖)
  set c : ℝ := Finset.univ.sup' hne (fun x ↦ ‖v x‖)
  have hc_pos : 0 < c := by
    obtain ⟨x1, hx1⟩ := Function.ne_iff.mp hv_ne
    have hnorm1 : 0 < ‖v x1‖ := norm_pos_iff.mpr hx1
    exact lt_of_lt_of_le hnorm1 (Finset.le_sup' (fun x ↦ ‖v x‖) (Finset.mem_univ x1))
  have hmax : ‖v x0‖ = c := hx0.symm
  have hmul : ‖μ‖ * c = ‖(deBruijnPhaseMatrix b l V *ᵥ v) x0‖ := by
    rw [← hmax, ← norm_mul]
    congr 1
    simpa [Pi.smul_apply, smul_eq_mul] using (congr_fun hv_eq x0).symm
  have hbound : ‖(deBruijnPhaseMatrix b l V *ᵥ v) x0‖ ≤ (b : ℝ) * c := by
    rw [deBruijnPhaseMatrix_mulVec_apply_at hb hl]
    calc ‖∑ t : Fin b,
          V ⟨x0.1 / b ^ (l - 1), _⟩ ⟨(x0.1 % b ^ (l - 1)) * b + t.1, _⟩ *
            v ⟨(x0.1 % b ^ (l - 1)) * b + t.1, _⟩‖
        ≤ ∑ t : Fin b,
          ‖V ⟨x0.1 / b ^ (l - 1), _⟩ ⟨(x0.1 % b ^ (l - 1)) * b + t.1, _⟩ *
            v ⟨(x0.1 % b ^ (l - 1)) * b + t.1, _⟩‖ := norm_sum_le _ _
      _ = ∑ t : Fin b, ‖v ⟨(x0.1 % b ^ (l - 1)) * b + t.1, _⟩‖ := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [norm_mul, hV_norm, one_mul]
      _ ≤ ∑ _ : Fin b, c := Finset.sum_le_sum fun t _ ↦
          Finset.le_sup' (fun x ↦ ‖v x‖) (Finset.mem_univ _)
      _ = (b : ℝ) * c := by simp [nsmul_eq_mul]
  rw [← hmul] at hbound
  exact le_of_mul_le_mul_right hbound hc_pos

private theorem complex_eq_one_of_norm_eq_one_of_sum_eq_card {b : ℕ} (z : Fin b → ℂ)
    (hnorm : ∀ t : Fin b, ‖z t‖ = 1) (hsum : ∑ t : Fin b, z t = (b : ℂ)) :
    ∀ t : Fin b, z t = 1 := by
  have hre_sum : ∑ t : Fin b, (z t).re = ∑ _ : Fin b, (1 : ℝ) := by
    have hre := congr_arg Complex.re hsum
    simp only [Complex.re_sum, Complex.natCast_re] at hre
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hre
  have hre_le : ∀ t : Fin b, (z t).re ≤ 1 := fun t ↦ (Complex.re_le_norm (z t)).trans_eq (hnorm t)
  have hdiff : ∑ t : Fin b, (1 - (z t).re) = 0 := by
    rw [Finset.sum_sub_distrib, hre_sum, sub_self]
  have hre_eq : ∀ t : Fin b, (z t).re = 1 := fun t ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hre_le i)).mp
      hdiff t (Finset.mem_univ t)
    linarith
  intro t
  have him_eq : (z t).im = 0 := by
    have hre1 := hre_eq t
    have habs : |(z t).re| = ‖z t‖ := by rw [hre1, hnorm t, abs_one]
    exact Complex.abs_re_eq_norm.mp habs
  exact Complex.ext (hre_eq t) him_eq

private theorem forall_norm_eq_max_of_deBruijn_eigenvector {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    {V : Fin b → Fin (b ^ l) → ℂ} (hV_norm : ∀ s y, ‖V s y‖ = 1)
    {μ : ℂ} (hμ_norm : ‖μ‖ = (b : ℝ)) {v : Fin (b ^ l) → ℂ}
    (hv_ne : v ≠ 0) (hv_eq : deBruijnPhaseMatrix b l V *ᵥ v = μ • v) :
    ∃ c > 0, ∀ y : Fin (b ^ l), ‖v y‖ = c := by
  have hne : (Finset.univ : Finset (Fin (b ^ l))).Nonempty := ⟨⟨0, pow_pos (by omega) _⟩, by simp⟩
  obtain ⟨x_max, _, hx_max⟩ := Finset.exists_mem_eq_sup' hne (fun x ↦ ‖v x‖)
  set c : ℝ := Finset.univ.sup' hne (fun x ↦ ‖v x‖)
  have hc_pos : 0 < c := by
    obtain ⟨x1, hx1⟩ := Function.ne_iff.mp hv_ne
    exact lt_of_lt_of_le (norm_pos_iff.mpr hx1)
      (Finset.le_sup' (fun x ↦ ‖v x‖) (Finset.mem_univ x1))
  have hle_c : ∀ y : Fin (b ^ l), ‖v y‖ ≤ c := fun y ↦
    Finset.le_sup' (fun x ↦ ‖v x‖) (Finset.mem_univ y)
  have col_lt : ∀ (r : Fin (b ^ (l - 1))) (t : Fin b), r.1 * b + t.1 < b ^ l := fun r t ↦ by
    rw [pow_eq_pow_sub_one_mul hl]
    exact mul_add_lt_mul_of_lt r.2 t.2
  have hstep : ∀ x : Fin (b ^ l), ‖v x‖ = c →
      ∀ t : Fin b,
        ‖v ⟨(x.1 % b ^ (l - 1)) * b + t.1,
          col_lt ⟨x.1 % b ^ (l - 1), Nat.mod_lt x.1 (pow_pos (by omega) _)⟩ t⟩‖ = c := by
    intro x hxc
    have hmul : (b : ℝ) * c = ‖(deBruijnPhaseMatrix b l V *ᵥ v) x‖ := by
      have hcongr := congr_fun hv_eq x
      simp only [Pi.smul_apply, smul_eq_mul] at hcongr
      rw [hcongr, norm_mul, hμ_norm, hxc]
    have hsum_ge : (b : ℝ) * c ≤
        ∑ t : Fin b, ‖v ⟨(x.1 % b ^ (l - 1)) * b + t.1,
          col_lt ⟨x.1 % b ^ (l - 1), Nat.mod_lt x.1 (pow_pos (by omega) _)⟩ t⟩‖ := by
      calc (b : ℝ) * c = ‖(deBruijnPhaseMatrix b l V *ᵥ v) x‖ := hmul
        _ = ‖∑ t : Fin b,
            V ⟨x.1 / b ^ (l - 1), _⟩ ⟨(x.1 % b ^ (l - 1)) * b + t.1, _⟩ *
              v ⟨(x.1 % b ^ (l - 1)) * b + t.1, _⟩‖ := by
            rw [deBruijnPhaseMatrix_mulVec_apply_at hb hl]
        _ ≤ ∑ t : Fin b,
            ‖V ⟨x.1 / b ^ (l - 1), _⟩ ⟨(x.1 % b ^ (l - 1)) * b + t.1, _⟩ *
              v ⟨(x.1 % b ^ (l - 1)) * b + t.1, _⟩‖ := norm_sum_le _ _
        _ = ∑ t : Fin b, ‖v ⟨(x.1 % b ^ (l - 1)) * b + t.1, _⟩‖ := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [norm_mul, hV_norm, one_mul]
    have hsum_le : ∑ t : Fin b, ‖v ⟨(x.1 % b ^ (l - 1)) * b + t.1,
          col_lt ⟨x.1 % b ^ (l - 1), Nat.mod_lt x.1 (pow_pos (by omega) _)⟩ t⟩‖ ≤
        (b : ℝ) * c := by
      calc ∑ t : Fin b, ‖v ⟨(x.1 % b ^ (l - 1)) * b + t.1, _⟩‖
          ≤ ∑ _ : Fin b, c := Finset.sum_le_sum fun t _ ↦ hle_c _
        _ = (b : ℝ) * c := by simp [nsmul_eq_mul]
    have hsum_eq : ∑ t : Fin b, (c - ‖v ⟨(x.1 % b ^ (l - 1)) * b + t.1,
          col_lt ⟨x.1 % b ^ (l - 1), Nat.mod_lt x.1 (pow_pos (by omega) _)⟩ t⟩‖) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      linarith [le_antisymm hsum_le hsum_ge]
    intro t
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      sub_nonneg.mpr (hle_c _)).mp hsum_eq t (Finset.mem_univ t)
    linarith
  have hreach : ∀ k : ℕ, (hk : k ≤ l) → ∀ u : Fin (b ^ k),
      ‖v ⟨(x_max.1 % b ^ (l - k)) * b ^ k + u.1,
        pow_block_lt (by omega) hk x_max u⟩‖ = c := by
    intro k
    induction k with
    | zero =>
      intro hk u
      have hu0 : u.1 = 0 := Nat.lt_one_iff.mp (by simpa using u.2)
      have hidx : (⟨(x_max.1 % b ^ (l - 0)) * b ^ 0 + u.1,
          pow_block_lt (by omega) hk x_max u⟩ : Fin (b ^ l)) = x_max := by
        ext
        simp [hu0, Nat.mod_eq_of_lt x_max.2]
      rw [hidx]
      exact hx_max.symm
    | succ k ih =>
      intro hk u
      have hk_le : k ≤ l := Nat.le_of_succ_le hk
      let u_hi : Fin (b ^ k) :=
        ⟨u.1 / b, Nat.div_lt_of_lt_mul (u.2.trans_eq (pow_succ' b k))⟩
      let t : Fin b := ⟨u.1 % b, Nat.mod_lt u.1 (by omega)⟩
      let x' : Fin (b ^ l) :=
        ⟨(x_max.1 % b ^ (l - k)) * b ^ k + u_hi.1, pow_block_lt (by omega) hk_le x_max u_hi⟩
      have hx' : ‖v x'‖ = c := ih hk_le u_hi
      have hnext := hstep x' hx' t
      have hmod_x' : x'.1 % b ^ (l - 1) = (x_max.1 % b ^ (l - (k + 1))) * b ^ k + u_hi.1 := by
        have hsub1 : l - 1 = (l - (k + 1)) + k := by omega
        have hpow1 : b ^ (l - 1) = b ^ (l - (k + 1)) * b ^ k := by rw [hsub1, pow_add]
        have hle1 : l - (k + 1) ≤ l - k := by omega
        dsimp [x']
        rw [hpow1, mul_add_mod_mul (pow_pos (by omega) _) u_hi.2, mod_pow_mod_pow_of_le hle1]
      have hidx_eq : (⟨(x'.1 % b ^ (l - 1)) * b + t.1,
          col_lt ⟨x'.1 % b ^ (l - 1), Nat.mod_lt x'.1 (pow_pos (by omega) _)⟩ t⟩ :
          Fin (b ^ l)) =
          ⟨(x_max.1 % b ^ (l - (k + 1))) * b ^ (k + 1) + u.1,
            pow_block_lt (by omega) hk x_max u⟩ := by
        ext
        dsimp
        calc (x'.1 % b ^ (l - 1)) * b + t.1
            = ((x_max.1 % b ^ (l - (k + 1))) * b ^ k + u_hi.1) * b + t.1 := by rw [hmod_x']
          _ = (x_max.1 % b ^ (l - (k + 1))) * (b ^ k * b) + (u_hi.1 * b + t.1) := by ring
          _ = (x_max.1 % b ^ (l - (k + 1))) * b ^ (k + 1) + u.1 := by
              rw [← pow_succ, Nat.div_add_mod']
      rwa [← hidx_eq]
  refine ⟨c, hc_pos, fun y ↦ ?_⟩
  have h := hreach l le_rfl y
  have hy_eq : (⟨(x_max.1 % b ^ (l - l)) * b ^ l + y.1,
      pow_block_lt (by omega) le_rfl x_max y⟩ : Fin (b ^ l)) = y := by
    ext
    simp only [Nat.sub_self, pow_zero, Nat.mod_one, zero_mul, zero_add]
  rwa [hy_eq] at h

private theorem mul_eq_div_base_of_deBruijn_eigenvector {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    {V : Fin b → Fin (b ^ l) → ℂ} (hV_norm : ∀ s y, ‖V s y‖ = 1)
    {μ : ℂ} (hμ_norm : ‖μ‖ = (b : ℝ)) {v : Fin (b ^ l) → ℂ}
    (hv_eq : deBruijnPhaseMatrix b l V *ᵥ v = μ • v)
    {c : ℝ} (hc_pos : 0 < c) (hconst_norm : ∀ y : Fin (b ^ l), ‖v y‖ = c)
    (s : Fin b) (r : Fin (b ^ (l - 1))) (t : Fin b) :
    V s ⟨r.1 * b + t.1, by
        rw [pow_eq_pow_sub_one_mul hl]
        exact mul_add_lt_mul_of_lt r.2 t.2⟩ *
      v ⟨r.1 * b + t.1, by
        rw [pow_eq_pow_sub_one_mul hl]
        exact mul_add_lt_mul_of_lt r.2 t.2⟩ =
      (μ / (b : ℂ)) * v ⟨s.1 * b ^ (l - 1) + r.1, by
        rw [pow_eq_mul_pow_sub_one hl]
        exact mul_add_lt_mul_of_lt s.2 r.2⟩ := by
  have hb_pos_real : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one hb
  have hb_ne_zero : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hμ_ne_zero : μ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hμ_norm
    linarith
  have hv_nonzero : ∀ y : Fin (b ^ l), v y ≠ 0 := fun y hy ↦ by
    have h0 := hconst_norm y
    rw [hy, norm_zero] at h0
    linarith
  let x : Fin (b ^ l) := ⟨s.1 * b ^ (l - 1) + r.1, by
    rw [pow_eq_mul_pow_sub_one hl]
    exact mul_add_lt_mul_of_lt s.2 r.2⟩
  let denom : ℂ := (μ / (b : ℂ)) * v x
  have hdenom_norm : ‖denom‖ = c := by
    dsimp [denom]
    rw [norm_mul, norm_div, hμ_norm, Complex.norm_natCast, div_self hb_pos_real.ne',
      one_mul, hconst_norm x]
  have hdenom_ne : denom ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hdenom_norm
    linarith
  let z : Fin b → ℂ := fun t' ↦
    (V s ⟨r.1 * b + t'.1, by
      rw [pow_eq_pow_sub_one_mul hl]
      exact mul_add_lt_mul_of_lt r.2 t'.2⟩ *
      v ⟨r.1 * b + t'.1, by
        rw [pow_eq_pow_sub_one_mul hl]
        exact mul_add_lt_mul_of_lt r.2 t'.2⟩) / denom
  have hz_norm : ∀ t' : Fin b, ‖z t'‖ = 1 := fun t' ↦ by
    dsimp [z]
    rw [norm_div, norm_mul, hV_norm, one_mul, hconst_norm, hdenom_norm, div_self hc_pos.ne']
  have hz_sum : ∑ t' : Fin b, z t' = (b : ℂ) := by
    dsimp [z]
    rw [← Finset.sum_div, ← deBruijnPhaseMatrix_mulVec_apply hb hl V v s r]
    have hcongr := congr_fun hv_eq x
    simp only [Pi.smul_apply, smul_eq_mul] at hcongr
    rw [hcongr]
    dsimp [denom]
    field_simp [hμ_ne_zero, hv_nonzero x, hb_ne_zero]
  exact eq_of_div_eq_one (complex_eq_one_of_norm_eq_one_of_sum_eq_card z hz_norm hz_sum t)

/-- **Wielandt spectral rigidity** for `deBruijnPhaseMatrix`: if `‖μ‖ = b` for some
`μ ∈ spectrum ℂ (deBruijnPhaseMatrix b l V)` with unit-modulus phases `V` and anchored row
`V 0 = 1`, then `μ = b` and every phase entry equals `1`. -/
theorem eq_base_and_forall_eq_one_of_norm_eq {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    {V : Fin b → Fin (b ^ l) → ℂ} (hV_norm : ∀ s y, ‖V s y‖ = 1)
    (hV_zero : ∀ y, V ⟨0, by omega⟩ y = 1)
    {μ : ℂ} (hμ_mem : μ ∈ spectrum ℂ (deBruijnPhaseMatrix b l V))
    (hμ_norm : ‖μ‖ = (b : ℝ)) :
    μ = (b : ℂ) ∧ ∀ s y, V s y = 1 := by
  obtain ⟨v, hv_ne, hv_eq⟩ := (mem_spectrum_iff_exists_mulVec_eq_smul _ μ).mp hμ_mem
  obtain ⟨c, hc_pos, hconst_norm⟩ :=
    forall_norm_eq_max_of_deBruijn_eigenvector hb hl hV_norm hμ_norm hv_ne hv_eq
  have hv_nonzero : ∀ y : Fin (b ^ l), v y ≠ 0 := fun y hy ↦ by
    have h0 := hconst_norm y
    rw [hy, norm_zero] at h0
    linarith
  have col_lt : ∀ (r : Fin (b ^ (l - 1))) (t : Fin b), r.1 * b + t.1 < b ^ l := fun r t ↦ by
    rw [pow_eq_pow_sub_one_mul hl]
    exact mul_add_lt_mul_of_lt r.2 t.2
  have row_lt : ∀ (s : Fin b) (r : Fin (b ^ (l - 1))), s.1 * b ^ (l - 1) + r.1 < b ^ l :=
    fun s r ↦ by
      rw [pow_eq_mul_pow_sub_one hl]
      exact mul_add_lt_mul_of_lt s.2 r.2
  have hterm_eq := fun s r t ↦
    mul_eq_div_base_of_deBruijn_eigenvector hb hl hV_norm hμ_norm hv_eq hc_pos hconst_norm s r t
  have hμ_eq_b : μ = (b : ℂ) := by
    let s0 : Fin b := ⟨0, by omega⟩
    let r0 : Fin (b ^ (l - 1)) := ⟨0, pow_pos (by omega) _⟩
    let t0 : Fin b := ⟨0, by omega⟩
    have h00 := hterm_eq s0 r0 t0
    have hidx00_row : (⟨s0.1 * b ^ (l - 1) + r0.1, row_lt s0 r0⟩ : Fin (b ^ l)) =
        ⟨0, pow_pos (by omega) _⟩ := by
      ext; simp [s0, r0]
    have hidx00_col : (⟨r0.1 * b + t0.1, col_lt r0 t0⟩ : Fin (b ^ l)) =
        ⟨0, pow_pos (by omega) _⟩ := by
      ext; simp [r0, t0]
    rw [hV_zero, one_mul, hidx00_col, hidx00_row] at h00
    have hdiv_eq : μ / (b : ℂ) = 1 := mul_right_cancel₀ (hv_nonzero ⟨0, pow_pos (by omega) _⟩)
      (by simpa using h00.symm)
    exact eq_of_div_eq_one hdiv_eq
  refine ⟨hμ_eq_b, ?_⟩
  have hb_ne_zero : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv1 : μ / (b : ℂ) = 1 := by rw [hμ_eq_b, div_self hb_ne_zero]
  have hv_const : ∀ y : Fin (b ^ l), v y = v ⟨0, pow_pos (by omega) _⟩ := by
    have hstrong : ∀ n : ℕ, (hn : n < b ^ l) →
        v ⟨n, hn⟩ = v ⟨0, pow_pos (by omega) _⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · rfl
        · let r : Fin (b ^ (l - 1)) := ⟨n / b, div_base_lt hl ⟨n, hn⟩⟩
          let t : Fin b := ⟨n % b, Nat.mod_lt n (by omega)⟩
          have hr_lt : r.1 < n := Nat.div_lt_self hn_pos hb
          have hrt_eq : (⟨r.1 * b + t.1, col_lt r t⟩ : Fin (b ^ l)) = ⟨n, hn⟩ := by
            ext; exact Nat.div_add_mod' n b
          have hr0_eq : (⟨(⟨0, by omega⟩ : Fin b).1 * b ^ (l - 1) + r.1,
              row_lt ⟨0, by omega⟩ r⟩ : Fin (b ^ l)) =
              ⟨r.1, Nat.lt_of_lt_of_le r.2 (by
                rw [pow_eq_mul_pow_sub_one hl]; exact Nat.le_mul_of_pos_left _ (by omega))⟩ := by
            ext; simp
          have hstep0 := hterm_eq ⟨0, by omega⟩ r t
          rw [hV_zero, one_mul, hdiv1, one_mul, hrt_eq, hr0_eq] at hstep0
          rw [hstep0]
          exact ih r.1 hr_lt _
    intro y
    exact hstrong y.1 y.2
  intro s y
  let r : Fin (b ^ (l - 1)) := ⟨y.1 / b, div_base_lt hl y⟩
  let t : Fin b := ⟨y.1 % b, Nat.mod_lt y.1 (by omega)⟩
  have hy_eq : (⟨r.1 * b + t.1, col_lt r t⟩ : Fin (b ^ l)) = y := by
    ext; exact Nat.div_add_mod' y.1 b
  have hst := hterm_eq s r t
  rw [hy_eq, hdiv1, one_mul, hv_const y, hv_const ⟨s.1 * b ^ (l - 1) + r.1, row_lt s r⟩] at hst
  exact mul_right_cancel₀ (hv_nonzero ⟨0, pow_pos (by omega) _⟩) (by simpa using hst)

/-- For unit-modulus phase weights `V` with `V 0 = 1`, `(b : ℂ)` is an eigenvalue of
`Matrix.toLin' (deBruijnPhaseMatrix b l V)` iff every phase entry equals `1`. -/
theorem hasEigenvalue_deBruijnPhaseMatrix_iff_forall_eq_one {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    {V : Fin b → Fin (b ^ l) → ℂ} (hV_norm : ∀ s y, ‖V s y‖ = 1)
    (hV_zero : ∀ y, V ⟨0, by omega⟩ y = 1) :
    Module.End.HasEigenvalue (Matrix.toLin' (deBruijnPhaseMatrix b l V)) (b : ℂ) ↔
      ∀ s y, V s y = 1 := by
  constructor
  · intro heig
    have hmem : (b : ℂ) ∈ spectrum ℂ (deBruijnPhaseMatrix b l V) :=
      (mem_spectrum_iff_hasEigenvalue _ _).mpr heig
    exact (eq_base_and_forall_eq_one_of_norm_eq hb hl hV_norm hV_zero hmem
      (Complex.norm_natCast b)).2
  · intro h1
    have hV_eq : V = fun _ _ ↦ 1 := by ext s y; exact h1 s y
    rw [hV_eq, ← unweightedDeBruijnMatrix_def]
    exact hasEigenvalue_unweightedDeBruijnMatrix hb hl

/-- If `(b : ℂ)` is not an eigenvalue of `deBruijnPhaseMatrix b l V`, then every element of its
spectrum has norm strictly less than `b`. -/
theorem norm_lt_of_mem_spectrum_of_not_hasEigenvalue {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    {V : Fin b → Fin (b ^ l) → ℂ} (hV_norm : ∀ s y, ‖V s y‖ = 1)
    (hV_zero : ∀ y, V ⟨0, by omega⟩ y = 1)
    (hnot : ¬ Module.End.HasEigenvalue (Matrix.toLin' (deBruijnPhaseMatrix b l V)) (b : ℂ))
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (deBruijnPhaseMatrix b l V)) :
    ‖μ‖ < (b : ℝ) := by
  have hle := norm_le_of_mem_spectrum_deBruijnPhaseMatrix hb hl hV_norm hμ
  refine lt_of_le_of_ne hle fun heq ↦ hnot ?_
  have hbase := (eq_base_and_forall_eq_one_of_norm_eq hb hl hV_norm hV_zero hμ heq).1
  rw [mem_spectrum_iff_hasEigenvalue, hbase] at hμ
  exact hμ

/-- Subcritical geometric power bound for `deBruijnPhaseMatrix b l V` when `(b : ℂ)` is not an
eigenvalue: there exist `C > 0` and `ρ ∈ (0, b)` bounding every coordinate of `(M ^ t) *ᵥ A₀`. -/
theorem exists_pow_mulVec_bound_of_not_hasEigenvalue {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    {V : Fin b → Fin (b ^ l) → ℂ} (hV_norm : ∀ s y, ‖V s y‖ = 1)
    (hV_zero : ∀ y, V ⟨0, by omega⟩ y = 1)
    (hnot : ¬ Module.End.HasEigenvalue (Matrix.toLin' (deBruijnPhaseMatrix b l V)) (b : ℂ)) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) (b : ℝ),
      ∀ (t : ℕ) (A₀ : Fin (b ^ l) → ℂ) (x : Fin (b ^ l)),
        ‖((deBruijnPhaseMatrix b l V ^ t) *ᵥ A₀) x‖ ≤
          C * (∑ y : Fin (b ^ l), ‖A₀ y‖) * ρ ^ t := by
  let _ : NormedRing (Matrix (Fin (b ^ l)) (Fin (b ^ l)) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin (b ^ l)) (Fin (b ^ l)) ℂ) :=
    Matrix.linftyOpNormedAlgebra
  have hne : Nonempty (Fin (b ^ l)) := ⟨⟨0, pow_pos (by omega) _⟩⟩
  set M := deBruijnPhaseMatrix b l V
  have hspec_lt : ∀ μ ∈ spectrum ℂ M, ‖μ‖₊ < (b : NNReal) := fun μ hμ ↦
    NNReal.coe_lt_coe.mp
      (norm_lt_of_mem_spectrum_of_not_hasEigenvalue hb hl hV_norm hV_zero hnot hμ)
  have hsr_lt : spectralRadius ℂ M < (b : NNReal) :=
    spectrum.spectralRadius_lt_of_forall_lt M hspec_lt
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hsr_lt
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one hb
  have hg_lt : gelfandRadius M < (b : ℝ) := by
    have hcoe : ((b : NNReal) : ENNReal) = ENNReal.ofReal (b : ℝ) := by
      simp [ENNReal.ofReal_natCast]
    rw [hcoe] at hsr_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mp hsr_lt
  set ρ : ℝ := (gelfandRadius M + (b : ℝ)) / 2 with hρ_def
  have hg_nn : 0 ≤ gelfandRadius M := gelfandRadius_nonneg M
  have hρ_pos : 0 < ρ := by linarith [hρ_def]
  have hρ_lt_b : ρ < (b : ℝ) := by linarith [hρ_def]
  have hg_lt_ρ : gelfandRadius M < ρ := by linarith [hρ_def]
  obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt M hg_lt_ρ
  refine ⟨C, hC, ρ, ⟨hρ_pos, hρ_lt_b⟩, fun t A₀ x ↦ ?_⟩
  calc ‖((M ^ t) *ᵥ A₀) x‖
      = ‖∑ y : Fin (b ^ l), (M ^ t) x y * A₀ y‖ := rfl
    _ ≤ ∑ y : Fin (b ^ l), ‖(M ^ t) x y * A₀ y‖ := norm_sum_le _ _
    _ = ∑ y : Fin (b ^ l), ‖(M ^ t) x y‖ * ‖A₀ y‖ := by
        refine Finset.sum_congr rfl fun y _ ↦ norm_mul _ _
    _ ≤ ∑ y : Fin (b ^ l), ‖M ^ t‖ * ‖A₀ y‖ :=
        Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_right
            (Matrix.norm_apply_le_linfty_opNorm (M ^ t) x y) (norm_nonneg _)
    _ = ‖M ^ t‖ * ∑ y : Fin (b ^ l), ‖A₀ y‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ (C * ρ ^ t) * ∑ y : Fin (b ^ l), ‖A₀ y‖ :=
        mul_le_mul_of_nonneg_right (hpow t) (Finset.sum_nonneg fun y _ ↦ norm_nonneg _)
    _ = C * (∑ y : Fin (b ^ l), ‖A₀ y‖) * ρ ^ t := by ring

/-- Fixed-vector subcritical decay sequence `B : ℕ → ℝ` with `B t / b ^ t → 0` bounding
`((deBruijnPhaseMatrix b l V ^ t) *ᵥ A₀) x` uniformly in `x` when `b` is not an eigenvalue. -/
theorem exists_subcritical_bound_of_not_hasEigenvalue {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    {V : Fin b → Fin (b ^ l) → ℂ} (hV_norm : ∀ s y, ‖V s y‖ = 1)
    (hV_zero : ∀ y, V ⟨0, by omega⟩ y = 1)
    (hnot : ¬ Module.End.HasEigenvalue (Matrix.toLin' (deBruijnPhaseMatrix b l V)) (b : ℂ))
    (A₀ : Fin (b ^ l) → ℂ) :
    ∃ B : ℕ → ℝ, (∀ t, 0 ≤ B t) ∧
      Filter.Tendsto (fun t : ℕ ↦ B t / (b : ℝ) ^ t) Filter.atTop (nhds 0) ∧
      ∀ t x, ‖((deBruijnPhaseMatrix b l V ^ t) *ᵥ A₀) x‖ ≤ B t := by
  obtain ⟨C, hC, ρ, ⟨hρ_pos, hρ_lt⟩, hbound⟩ :=
    exists_pow_mulVec_bound_of_not_hasEigenvalue hb hl hV_norm hV_zero hnot
  set K : ℝ := C * ∑ y : Fin (b ^ l), ‖A₀ y‖
  have hK_nn : 0 ≤ K := mul_nonneg hC.le (Finset.sum_nonneg fun y _ ↦ norm_nonneg _)
  refine ⟨fun t ↦ K * ρ ^ t, fun t ↦ mul_nonneg hK_nn (pow_nonneg hρ_pos.le t), ?_,
    fun t x ↦ hbound t A₀ x⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one hb
  have hratio_nn : 0 ≤ ρ / (b : ℝ) := div_nonneg hρ_pos.le hb_pos.le
  have hratio_lt : ρ / (b : ℝ) < 1 := (div_lt_one hb_pos).mpr hρ_lt
  have hlim_pow : Filter.Tendsto (fun t : ℕ ↦ (ρ / (b : ℝ)) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
  have hlim_mul := hlim_pow.const_mul K
  rw [mul_zero] at hlim_mul
  refine hlim_mul.congr fun t ↦ ?_
  rw [div_pow, mul_div_assoc']

end SpectralRigidity

/-! ### 4. Base-`b` prefix-block and periodic Cesàro decay lemmas -/

section CesaroDecay

private theorem sum_range_mul_eq_sum_Ico {α : Type*} [AddCommMonoid α] (a : ℕ → α) (Q M : ℕ) :
    ∑ n ∈ Finset.range (Q * M), a n =
      ∑ q ∈ Finset.range Q, ∑ n ∈ Finset.Ico (q * M) ((q + 1) * M), a n := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.succ_mul]
    have hsplit : Finset.range (Q * M + M) =
        Finset.range (Q * M) ∪ Finset.Ico (Q * M) (Q * M + M) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)).symm
    have hdisj : Disjoint (Finset.range (Q * M)) (Finset.Ico (Q * M) (Q * M + M)) := by
      rw [Finset.range_eq_Ico]
      exact Finset.Ico_disjoint_Ico_consecutive 0 (Q * M) (Q * M + M)
    rw [hsplit, Finset.sum_union hdisj]

/-- **Base-`b` prefix-block Cesàro decay**: if `‖a n‖ ≤ 1` for all `n` and every `b ^ t`-length
aligned block `[q * b ^ t, (q + 1) * b ^ t)` has sum bounded in norm by `B t` with
`B t / b ^ t → 0`, then the Cesàro averages `(1 / N) * ∑ n ≤ N, a n` tend to `0`. -/
theorem tendsto_cesaro_zero_of_adic_block_bound {b : ℕ} (hb : 1 < b) (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (B : ℕ → ℝ)
    (hB_lim : Filter.Tendsto (fun t : ℕ ↦ B t / (b : ℝ) ^ t) Filter.atTop (nhds 0))
    (hB_block : ∀ t q : ℕ, ‖∑ n ∈ Finset.Ico (q * b ^ t) ((q + 1) * b ^ t), a n‖ ≤ B t) :
    Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ Finset.range (N + 1), a n)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hb0 : 0 < b := Nat.lt_trans Nat.zero_lt_one hb
  have hB_ev : ∀ᶠ t in Filter.atTop, B t / (b : ℝ) ^ t < ε / 4 :=
    (tendsto_order.mp hB_lim).2 (ε / 4) (by positivity)
  obtain ⟨t, ht⟩ := hB_ev.exists
  have hb_real : (0 : ℝ) < (b : ℝ) ^ t := by positivity
  obtain ⟨N1, hN1⟩ := exists_nat_gt (2 * (b : ℝ) ^ t / ε)
  refine ⟨max 1 N1, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 N1) hN)
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN1_lt : 2 * (b : ℝ) ^ t / ε < (N : ℝ) :=
    lt_of_lt_of_le hN1 (by exact_mod_cast le_trans (le_max_right 1 N1) hN)
  let M : ℕ := b ^ t
  have hM_pos : 0 < M := pow_pos hb0 t
  let Q : ℕ := (N + 1) / M
  have hQM_le : Q * M ≤ N + 1 := Nat.div_mul_le_self (N + 1) M
  have hR_lt : N + 1 - Q * M < M := by
    have hrem : N + 1 - Q * M = (N + 1) % M := by
      have hdiv : Q * M + (N + 1) % M = N + 1 := Nat.div_add_mod' (N + 1) M
      omega
    rw [hrem]
    exact Nat.mod_lt (N + 1) hM_pos
  have hsplit : Finset.range (N + 1) = Finset.range (Q * M) ∪ Finset.Ico (Q * M) (N + 1) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hQM_le).symm
  have hdisj : Disjoint (Finset.range (Q * M)) (Finset.Ico (Q * M) (N + 1)) := by
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 (Q * M) (N + 1)
  have hmain_bound : ‖∑ n ∈ Finset.range (Q * M), a n‖ ≤ (Q : ℝ) * B t := by
    rw [sum_range_mul_eq_sum_Ico]
    calc ‖∑ q ∈ Finset.range Q, ∑ n ∈ Finset.Ico (q * M) ((q + 1) * M), a n‖
        ≤ ∑ q ∈ Finset.range Q, ‖∑ n ∈ Finset.Ico (q * M) ((q + 1) * M), a n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range Q, B t := Finset.sum_le_sum fun q _ ↦ hB_block t q
      _ = (Q : ℝ) * B t := by simp [nsmul_eq_mul]
  have hrem_bound : ‖∑ n ∈ Finset.Ico (Q * M) (N + 1), a n‖ ≤ (b : ℝ) ^ t := by
    calc ‖∑ n ∈ Finset.Ico (Q * M) (N + 1), a n‖
        ≤ ∑ n ∈ Finset.Ico (Q * M) (N + 1), ‖a n‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.Ico (Q * M) (N + 1), (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ ha n
      _ = ((N + 1 - Q * M : ℕ) : ℝ) := by simp [Nat.card_Ico]
      _ ≤ (M : ℝ) := by exact_mod_cast hR_lt.le
      _ = (b : ℝ) ^ t := by simp [M]
  have hsum_bound : ‖∑ n ∈ Finset.range (N + 1), a n‖ ≤ (Q : ℝ) * B t + (b : ℝ) ^ t := by
    rw [hsplit, Finset.sum_union hdisj]
    exact (norm_add_le _ _).trans (add_le_add hmain_bound hrem_bound)
  have hB_nn : 0 ≤ B t := (norm_nonneg _).trans (hB_block t 0)
  have hQM_real : (Q : ℝ) * (b : ℝ) ^ t ≤ 2 * (N : ℝ) := by
    have h1 : (Q : ℝ) * (b : ℝ) ^ t ≤ (N : ℝ) + 1 := by exact_mod_cast hQM_le
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    linarith
  have hQ_bound : (Q : ℝ) * B t < (N : ℝ) * (ε / 2) := by
    calc (Q : ℝ) * B t = ((Q : ℝ) * (b : ℝ) ^ t) * (B t / (b : ℝ) ^ t) := by
          field_simp [hb_real.ne']
      _ ≤ (2 * (N : ℝ)) * (B t / (b : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_right hQM_real (div_nonneg hB_nn hb_real.le)
      _ < (2 * (N : ℝ)) * (ε / 4) := by
          exact mul_lt_mul_of_pos_left ht (by positivity)
      _ = (N : ℝ) * (ε / 2) := by ring
  have htail_bound : (b : ℝ) ^ t < (N : ℝ) * (ε / 2) := by
    have hmul := mul_lt_mul_of_pos_right hN1_lt hε
    have hdiv : (2 * (b : ℝ) ^ t / ε) * ε = 2 * (b : ℝ) ^ t := by field_simp [hε.ne']
    linarith
  rw [dist_zero_right, norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div]
  rw [inv_mul_lt_iff₀ hN_real]
  linarith [hsum_bound, hQ_bound, htail_bound]

private theorem periodic_shift {P : ℕ} {a : ℕ → ℂ} (ha : ∀ n, a (n + P) = a n)
    (q r : ℕ) : a (q * P + r) = a r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_right_comm, ha, ih]

private theorem sum_range_mul_periodic {P : ℕ} {a : ℕ → ℂ} (ha : ∀ n, a (n + P) = a n)
    (q : ℕ) :
    ∑ n ∈ Finset.range (q * P), a n = (q : ℂ) * ∑ n ∈ Finset.range P, a n := by
  rw [sum_range_mul_eq_sum_Ico]
  have hblock : ∀ j : ℕ, ∑ n ∈ Finset.Ico (j * P) ((j + 1) * P), a n =
      ∑ n ∈ Finset.range P, a n := fun j ↦ by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub : (j + 1) * P - j * P = P := by rw [Nat.succ_mul]; omega
    rw [hsub]
    refine Finset.sum_congr rfl fun r _ ↦ periodic_shift ha j r
  simp_rw [hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Periodic Cesàro convergence**: if `1 ≤ P` and `a : ℕ → ℂ` is `P`-periodic, then the
Cesàro averages `(1 / N) * ∑ n ≤ N, a n` converge to `(1 / P) * ∑ n < P, a n`. -/
theorem tendsto_cesaro_periodic {P : ℕ} (hP : 1 ≤ P) {a : ℕ → ℂ} (ha : ∀ n, a (n + P) = a n) :
    Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ Finset.range (N + 1), a n)
      Filter.atTop (nhds ((1 / (P : ℂ)) * ∑ n ∈ Finset.range P, a n)) := by
  set S₀ : ℂ := ∑ n ∈ Finset.range P, a n
  set M : ℝ := ∑ k ∈ Finset.range P, ‖a k‖
  have hP_pos : 0 < P := hP
  have hP_real : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  have hP_complex : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (‖S₀‖ + M) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_pos : 0 < N := hN
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_complex : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let q : ℕ := (N + 1) / P
  let r : ℕ := (N + 1) % P
  have hqr : q * P + r = N + 1 := Nat.div_add_mod' (N + 1) P
  have hr_lt : r < P := Nat.mod_lt (N + 1) hP_pos
  have hqP_le : q * P ≤ N + 1 := Nat.div_mul_le_self (N + 1) P
  have hsplit : Finset.range (N + 1) = Finset.range (q * P) ∪ Finset.Ico (q * P) (N + 1) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hqP_le).symm
  have hdisj : Disjoint (Finset.range (q * P)) (Finset.Ico (q * P) (N + 1)) := by
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 (q * P) (N + 1)
  have hrem_sum : ∑ n ∈ Finset.Ico (q * P) (N + 1), a n = ∑ k ∈ Finset.range r, a k := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub : N + 1 - q * P = r := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun k _ ↦ periodic_shift ha q k
  have hdecomp : (1 / (N : ℂ)) * ∑ n ∈ Finset.range (N + 1), a n - (1 / (P : ℂ)) * S₀ =
      ((q : ℂ) / (N : ℂ) - 1 / (P : ℂ)) * S₀ +
        (1 / (N : ℂ)) * ∑ k ∈ Finset.range r, a k := by
    rw [hsplit, Finset.sum_union hdisj, sum_range_mul_periodic ha q, hrem_sum]
    ring
  have hcoeff : ‖(q : ℂ) / (N : ℂ) - 1 / (P : ℂ)‖ ≤ 1 / (N : ℝ) := by
    have heq : (q : ℂ) / (N : ℂ) - 1 / (P : ℂ) =
        (((((q * P : ℕ) : ℝ) - (N : ℝ)) : ℝ) : ℂ) / ((N : ℂ) * (P : ℂ)) := by
      push_cast
      field_simp [hN_complex, hP_complex]
    have habs_diff : |((q * P : ℕ) : ℝ) - (N : ℝ)| ≤ (P : ℝ) := by
      have h1 : q * P ≤ N + 1 := hqr ▸ Nat.le_add_right _ _
      have h2 : N + 1 < q * P + P := by omega
      have h1r : ((q * P : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h1
      have h2r : (N : ℝ) + 1 < ((q * P : ℕ) : ℝ) + (P : ℝ) := by exact_mod_cast h2
      have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
      rw [abs_le]
      constructor <;> linarith
    rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast]
    calc |((q * P : ℕ) : ℝ) - (N : ℝ)| / ((N : ℝ) * (P : ℝ))
        ≤ (P : ℝ) / ((N : ℝ) * (P : ℝ)) :=
          div_le_div_of_nonneg_right habs_diff (by positivity)
      _ = 1 / (N : ℝ) := by field_simp [hP_real.ne', hN_real.ne']
  have hrem_norm : ‖∑ k ∈ Finset.range r, a k‖ ≤ M :=
    (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr_lt.le)
        fun _ _ _ ↦ norm_nonneg _)
  rw [hdecomp]
  calc ‖((q : ℂ) / (N : ℂ) - 1 / (P : ℂ)) * S₀ +
        (1 / (N : ℂ)) * ∑ k ∈ Finset.range r, a k‖
      ≤ ‖((q : ℂ) / (N : ℂ) - 1 / (P : ℂ)) * S₀‖ +
          ‖(1 / (N : ℂ)) * ∑ k ∈ Finset.range r, a k‖ := norm_add_le _ _
    _ = ‖(q : ℂ) / (N : ℂ) - 1 / (P : ℂ)‖ * ‖S₀‖ +
          (1 / (N : ℝ)) * ‖∑ k ∈ Finset.range r, a k‖ := by
        rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    _ ≤ (1 / (N : ℝ)) * ‖S₀‖ + (1 / (N : ℝ)) * M :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hrem_norm (by positivity))
    _ = (‖S₀‖ + M) / (N : ℝ) := by ring

/-- A `P`-periodic sequence (`1 ≤ P`) has Cesàro limit `0` iff its sum over one period vanishes. -/
theorem tendsto_cesaro_periodic_iff {P : ℕ} (hP : 1 ≤ P) {a : ℕ → ℂ} (ha : ∀ n, a (n + P) = a n) :
    Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ Finset.range (N + 1), a n)
      Filter.atTop (nhds 0) ↔ ∑ n ∈ Finset.range P, a n = 0 := by
  have hlim := tendsto_cesaro_periodic hP ha
  constructor
  · intro h0
    have heq := tendsto_nhds_unique hlim h0
    have hP_ne : (1 / (P : ℂ)) ≠ 0 :=
      one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne')
    exact (mul_eq_zero.mp heq).resolve_left hP_ne
  · intro hsum
    simpa [hsum] using hlim

end CesaroDecay

end GeneralizedPatternSequence
