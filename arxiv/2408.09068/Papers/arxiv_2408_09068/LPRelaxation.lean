module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angus Gaudry, Vicky Mak-Hau, "A Rapid
   Algorithm for Beam Illumination Patterns and Hopping Time Plan", arXiv:2408.09068,
   https://arxiv.org/abs/2408.09068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2408_09068.Defs
public import Papers.arxiv_2408_09068.Form3Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# LP Relaxations of Fixed- and Flexible-Length Beam Hopping Models

Sharp linear-programming relaxation lower bounds and attainability witnesses under standard Lean
axioms for the fixed-length and flexible-length super-frame beam-hopping models of Gaudry and
Mak-Hau (`arXiv:2408.09068v1`, `ijcai22.tex`), building on
`Papers.arxiv_2408_09068.Defs` and `Papers.arxiv_2408_09068.Form3Defs`.

## Main declarations

- **Fixed-length LP relaxation**: `Papers.arxiv_2408_09068.form2_lp_ge_one`,
  `Papers.arxiv_2408_09068.form2_lp_exists_eq_one`,
  `Papers.arxiv_2408_09068.form2_lp_opt_isLeast_one`,
  `Papers.arxiv_2408_09068.form2_lp_opt_sInf_eq_one`,
  `Papers.arxiv_2408_09068.form2_lp_ge_one_sharpWeightSet`,
  `Papers.arxiv_2408_09068.form2_lp_exists_eq_one_sharpWeightSet`,
  `Papers.arxiv_2408_09068.form2_lp_opt_isLeast_one_sharpWeightSet`,
  `Papers.arxiv_2408_09068.form2_lp_opt_sInf_eq_one_sharpWeightSet`.
- **Flexible-length LP relaxation**: `Papers.arxiv_2408_09068.form3_lp_ge_one`,
  `Papers.arxiv_2408_09068.form3_lp_exists_eq_one`,
  `Papers.arxiv_2408_09068.form3_lp_opt_isLeast_one`,
  `Papers.arxiv_2408_09068.form3_lp_opt_sInf_eq_one`.

## Source correspondence

Anchored to `ijcai22.tex` (Sections 3.1–3.2):
- Proposition 1 (lines 379–408): `form2_lp_ge_one`, `form2_lp_exists_eq_one`,
  `form2_lp_opt_isLeast_one`, `form2_lp_opt_sInf_eq_one`, and the `sharpWeightSet` corollaries.
- Proposition 2 (lines 468–495): `form3_lp_ge_one`, `form3_lp_exists_eq_one`,
  `form3_lp_opt_isLeast_one`, `form3_lp_opt_sInf_eq_one`.

## Formalization Notes

- **Proposition 1 (lines 379–408)**: The proof constructs a weight-`M` fractional solution with
  `y^{p, M}_b ≤ 0.5` and `∑_p y^{p, M}_b = D_b / M`. Section 3.1 defines the weight set
  `{1, ..., min W Ω}` (`paperWeightSet`), which need not contain `M = max_b D_b`; moreover,
  `M > 0`, `max_b D_b = M`, `0 ≤ D_b ≤ M`, `∀ h ∈ H, h ≤ M`, and `2 ≤ Fintype.card P` are
  needed for `1` to be both a lower bound and attainable without violating adjacent-beam
  interference. The theorems use these sharp hypotheses and specialize to `sharpWeightSet M`.
- **Proposition 2 (lines 468–495)**: The lower bound `1 ≤ flexSFObj z` requires `∃ b, 0 < D b`
  (otherwise `D ≡ 0` admits objective `0`), and attaining `1` with `z^p ≤ 0.5` requires
  `2 ≤ Fintype.card P` and `∀ b, 0 ≤ D b ≤ M`.
-/

public section

namespace Papers.arxiv_2408_09068

/-! ### 1. Fixed-length super-frame LP relaxation -/

section FixedSFLPRelaxation

/-- If `0 < M`, some beam has demand `M`, and every weight in `H` is at most `M`, then every
LP-feasible linearized fixed-length super-frame solution satisfies `1 ≤ fixedSFObj H z`. -/
theorem form2_lp_ge_one {P B : Type*} [Fintype P] {G : SimpleGraph B} {H : Finset ℕ}
    {D : B → ℝ} {M : ℕ} {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ}
    (hM_pos : 0 < M) (hD_max : ∃ b, D b = (M : ℝ)) (hH_le : ∀ h' ∈ H, h' ≤ M)
    (h : IsForm2LPFeasible G H D z y) :
    1 ≤ fixedSFObj H z := by
  obtain ⟨bstar, hbstar⟩ := hD_max
  rw [isForm2LPFeasible_iff, isForm1Core_iff] at h
  rcases h with ⟨_, hyIcc, ⟨hyz, _, _⟩, hdem⟩
  have hM_cast_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hsum_le : (M : ℝ) ≤ (M : ℝ) * fixedSFObj H z := by
    calc
      (M : ℝ) = D bstar := hbstar.symm
      _ = ∑ p : P, ∑ h' ∈ H, (h' : ℝ) * y p h' bstar := (hdem bstar).symm
      _ ≤ ∑ p : P, ∑ h' ∈ H, (M : ℝ) * z p h' := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun h' hh' ↦ ?_
        have hh_le : (h' : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hH_le h' hh')
        have hy0 : 0 ≤ y p h' bstar := (hyIcc p h' bstar hh').1
        calc
          (h' : ℝ) * y p h' bstar ≤ (M : ℝ) * y p h' bstar :=
            mul_le_mul_of_nonneg_right hh_le hy0
          _ ≤ (M : ℝ) * z p h' :=
            mul_le_mul_of_nonneg_left (hyz p h' bstar hh') hM_cast_pos.le
      _ = (M : ℝ) * fixedSFObj H z := by
        rw [fixedSFObj_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
  have hmul : (M : ℝ) * 1 ≤ (M : ℝ) * fixedSFObj H z := by simpa using hsum_le
  exact le_of_mul_le_mul_left hmul hM_cast_pos

/-- When `2 ≤ Fintype.card P`, `0 ≤ D b ≤ M`, `0 < M`, some beam achieves demand `M`, and
`M ∈ H`, there exists an LP-feasible linearized fixed-length super-frame solution with objective
`fixedSFObj H z = 1`. -/
theorem form2_lp_exists_eq_one {P B : Type*} [Fintype P] (G : SimpleGraph B)
    (H : Finset ℕ) (D : B → ℝ) (M : ℕ)
    (hP : 2 ≤ Fintype.card P) (hD_nonneg : ∀ b, 0 ≤ D b) (hM_pos : 0 < M)
    (hD_le : ∀ b, D b ≤ (M : ℝ)) (hD_max : ∃ b, D b = (M : ℝ)) (hM_mem : M ∈ H) :
    ∃ (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ),
      IsForm2LPFeasible G H D z y ∧ fixedSFObj H z = 1 := by
  classical
  obtain ⟨bstar, hbstar⟩ := hD_max
  have hn_ge2 : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hP
  let n : ℝ := (Fintype.card P : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; linarith
  have hM_cast_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hnM_pos : 0 < n * (M : ℝ) := mul_pos hn_pos hM_cast_pos
  let y : P → ℕ → B → ℝ := fun _ h' b ↦ if h' = M then D b / (n * (M : ℝ)) else 0
  let z : P → ℕ → ℝ := fun p h' ↦ y p h' bstar
  have hy_le_half : ∀ b, D b / (n * (M : ℝ)) ≤ 1 / 2 := fun b ↦ by
    have h1 : D b / (n * (M : ℝ)) ≤ (M : ℝ) / (n * (M : ℝ)) :=
      div_le_div_of_nonneg_right (hD_le b) hnM_pos.le
    have h2 : (M : ℝ) / (n * (M : ℝ)) = 1 / n := by field_simp
    have h3 : 1 / n ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hn_ge2
    linarith
  have hz_eq : ∀ p, z p M = 1 / n := fun p ↦ by
    dsimp [z, y]; simp only [ite_true, hbstar]; field_simp
  refine ⟨z, y, ?_, ?_⟩
  · rw [isForm2LPFeasible_iff, isForm1Core_iff]
    refine ⟨fun p h' hh' ↦ ?_, fun p h' b hh' ↦ ?_, ⟨fun p h' b hh' ↦ ?_, fun p ↦ ?_,
      fun p h' b b' hh' _ ↦ ?_⟩, fun b ↦ ?_⟩
    · by_cases hm : h' = M
      · subst hm; rw [hz_eq p]
        exact ⟨div_nonneg zero_le_one hn_pos.le,
          (div_le_div_of_nonneg_left zero_le_one (by norm_num) hn_ge2).trans (by norm_num)⟩
      · dsimp [z, y]; simp [hm]
    · dsimp [y]; split_ifs
      · exact ⟨div_nonneg (hD_nonneg b) hnM_pos.le, (hy_le_half b).trans (by norm_num)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · dsimp [z, y]; split_ifs
      · exact div_le_div_of_nonneg_right (hbstar ▸ hD_le b) hnM_pos.le
      · exact le_rfl
    · rw [Finset.sum_eq_single M]
      · rw [hz_eq p]
        exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) hn_ge2).trans (by norm_num)
      · intro h' _ hne; dsimp [z, y]; simp [hne]
      · exact fun hnot ↦ absurd hM_mem hnot
    · dsimp [y]; split_ifs
      · linarith [hy_le_half b, hy_le_half b']
      · norm_num
    · have hinner : ∀ p : P, ∑ h' ∈ H, (h' : ℝ) * y p h' b = D b / n := fun p ↦ by
        rw [Finset.sum_eq_single M]
        · dsimp [y]; simp only [ite_true]; field_simp
        · intro h' _ hne; dsimp [y]; simp [hne]
        · exact fun hnot ↦ absurd hM_mem hnot
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n * (D b / n) = D b
      field_simp
  · rw [fixedSFObj_def]
    have hinner : ∀ p : P, ∑ h' ∈ H, z p h' = 1 / n := fun p ↦ by
      rw [Finset.sum_eq_single M]
      · exact hz_eq p
      · intro h' _ hne; dsimp [z, y]; simp [hne]
      · exact fun hnot ↦ absurd hM_mem hnot
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * (1 / n) = 1
    field_simp

/-- Under `2 ≤ Fintype.card P`, `0 ≤ D b ≤ M`, `0 < M`, some beam achieving demand `M`,
`M ∈ H`, and `∀ h' ∈ H, h' ≤ M`, `1` is the least objective value in `form2LPValues P G H D`. -/
theorem form2_lp_opt_isLeast_one {P B : Type*} [Fintype P] (G : SimpleGraph B)
    (H : Finset ℕ) (D : B → ℝ) (M : ℕ)
    (hP : 2 ≤ Fintype.card P) (hD_nonneg : ∀ b, 0 ≤ D b) (hM_pos : 0 < M)
    (hD_le : ∀ b, D b ≤ (M : ℝ)) (hD_max : ∃ b, D b = (M : ℝ))
    (hM_mem : M ∈ H) (hH_le : ∀ h' ∈ H, h' ≤ M) :
    IsLeast (form2LPValues P G H D) 1 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, y, hfeas, hobj⟩ :=
      form2_lp_exists_eq_one G H D M hP hD_nonneg hM_pos hD_le hD_max hM_mem
    rw [mem_form2LPValues_iff]
    exact ⟨z, y, hfeas, hobj.symm⟩
  · intro v hv
    rw [mem_form2LPValues_iff] at hv
    obtain ⟨z, y, hfeas, rfl⟩ := hv
    exact form2_lp_ge_one hM_pos hD_max hH_le hfeas

/-- Under `2 ≤ Fintype.card P`, `0 ≤ D b ≤ M`, `0 < M`, some beam achieving demand `M`,
`M ∈ H`, and `∀ h' ∈ H, h' ≤ M`, `sInf (form2LPValues P G H D) = 1`. -/
theorem form2_lp_opt_sInf_eq_one {P B : Type*} [Fintype P] (G : SimpleGraph B)
    (H : Finset ℕ) (D : B → ℝ) (M : ℕ)
    (hP : 2 ≤ Fintype.card P) (hD_nonneg : ∀ b, 0 ≤ D b) (hM_pos : 0 < M)
    (hD_le : ∀ b, D b ≤ (M : ℝ)) (hD_max : ∃ b, D b = (M : ℝ))
    (hM_mem : M ∈ H) (hH_le : ∀ h' ∈ H, h' ≤ M) :
    sInf (form2LPValues P G H D) = 1 :=
  (form2_lp_opt_isLeast_one G H D M hP hD_nonneg hM_pos hD_le hD_max hM_mem hH_le).csInf_eq

/-- Lower bound over the canonical weight set `sharpWeightSet M`: if `0 < M` and some beam has
demand `M`, every LP-feasible linearized fixed-length super-frame solution satisfies
`1 ≤ fixedSFObj (sharpWeightSet M) z`. -/
theorem form2_lp_ge_one_sharpWeightSet {P B : Type*} [Fintype P] {G : SimpleGraph B}
    {D : B → ℝ} {M : ℕ} {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ}
    (hM_pos : 0 < M) (hD_max : ∃ b, D b = (M : ℝ))
    (h : IsForm2LPFeasible G (sharpWeightSet M) D z y) :
    1 ≤ fixedSFObj (sharpWeightSet M) z :=
  form2_lp_ge_one hM_pos hD_max (fun h' hh' ↦ ((mem_sharpWeightSet_iff M h').mp hh').2) h

/-- Objective-`1` witness over `sharpWeightSet M`: when `2 ≤ Fintype.card P`, `0 ≤ D b ≤ M`,
`0 < M`, and some beam has demand `M`, there exists an LP-feasible linearized fixed-length
super-frame solution achieving objective `1`. -/
theorem form2_lp_exists_eq_one_sharpWeightSet {P B : Type*} [Fintype P] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℕ)
    (hP : 2 ≤ Fintype.card P) (hD_nonneg : ∀ b, 0 ≤ D b) (hM_pos : 0 < M)
    (hD_le : ∀ b, D b ≤ (M : ℝ)) (hD_max : ∃ b, D b = (M : ℝ)) :
    ∃ (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ),
      IsForm2LPFeasible G (sharpWeightSet M) D z y ∧ fixedSFObj (sharpWeightSet M) z = 1 :=
  form2_lp_exists_eq_one G (sharpWeightSet M) D M hP hD_nonneg hM_pos hD_le hD_max
    (self_mem_sharpWeightSet hM_pos)

/-- `IsLeast` specialization over `sharpWeightSet M`: `1` is the least objective value in
`form2LPValues P G (sharpWeightSet M) D` when `2 ≤ Fintype.card P`, `0 ≤ D b ≤ M`, `0 < M`, and
some beam achieves `M`. -/
theorem form2_lp_opt_isLeast_one_sharpWeightSet {P B : Type*} [Fintype P] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℕ)
    (hP : 2 ≤ Fintype.card P) (hD_nonneg : ∀ b, 0 ≤ D b) (hM_pos : 0 < M)
    (hD_le : ∀ b, D b ≤ (M : ℝ)) (hD_max : ∃ b, D b = (M : ℝ)) :
    IsLeast (form2LPValues P G (sharpWeightSet M) D) 1 :=
  form2_lp_opt_isLeast_one G (sharpWeightSet M) D M hP hD_nonneg hM_pos hD_le hD_max
    (self_mem_sharpWeightSet hM_pos) (fun h' hh' ↦ ((mem_sharpWeightSet_iff M h').mp hh').2)

/-- `sInf` specialization over `sharpWeightSet M`: `sInf (form2LPValues P G (sharpWeightSet M) D)
= 1` when `2 ≤ Fintype.card P`, `0 ≤ D b ≤ M`, `0 < M`, and some beam achieves `M`. -/
theorem form2_lp_opt_sInf_eq_one_sharpWeightSet {P B : Type*} [Fintype P] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℕ)
    (hP : 2 ≤ Fintype.card P) (hD_nonneg : ∀ b, 0 ≤ D b) (hM_pos : 0 < M)
    (hD_le : ∀ b, D b ≤ (M : ℝ)) (hD_max : ∃ b, D b = (M : ℝ)) :
    sInf (form2LPValues P G (sharpWeightSet M) D) = 1 :=
  (form2_lp_opt_isLeast_one_sharpWeightSet G D M hP hD_nonneg hM_pos hD_le hD_max).csInf_eq

end FixedSFLPRelaxation

/-! ### 2. Flexible-length super-frame LP relaxation -/

section FlexibleSFLPRelaxation

/-- Whenever at least one beam has strictly positive demand `0 < D b`, every LP-feasible
flexible-length super-frame solution satisfies `1 ≤ flexSFObj z`. -/
theorem form3_lp_ge_one {P B : Type*} [Fintype P] {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (hD_pos : ∃ b, 0 < D b) (h : IsForm3LPFeasible G D M z y T x) :
    1 ≤ flexSFObj z := by
  obtain ⟨b₀, hb₀⟩ := hD_pos
  rw [isForm3LPFeasible_iff, isForm3Core_iff] at h
  rcases h with ⟨_, _, _, _, ⟨hyz, hxy, hdem, _, _, _⟩⟩
  have hsum_le : D b₀ ≤ D b₀ * ∑ p : P, y p b₀ := by
    calc
      D b₀ = ∑ p : P, x p b₀ := (hdem b₀).symm
      _ ≤ ∑ p : P, D b₀ * y p b₀ := Finset.sum_le_sum fun p _ ↦ hxy p b₀
      _ = D b₀ * ∑ p : P, y p b₀ := (Finset.mul_sum _ _ _).symm
  have hy_ge : 1 ≤ ∑ p : P, y p b₀ := by
    have hmul : D b₀ * 1 ≤ D b₀ * ∑ p : P, y p b₀ := by simpa using hsum_le
    exact le_of_mul_le_mul_left hmul hb₀
  have hy_le_z : ∑ p : P, y p b₀ ≤ flexSFObj z := by
    rw [flexSFObj_def]
    exact Finset.sum_le_sum fun p _ ↦ hyz p b₀
  exact hy_ge.trans hy_le_z

/-- When `2 ≤ Fintype.card P`, `0 ≤ D b ≤ M`, and at least one beam has `0 < D b`, there exists
an LP-feasible flexible-length super-frame solution with `T ≡ 0` and objective `flexSFObj z = 1`.
-/
theorem form3_lp_exists_eq_one {P B : Type*} [Fintype P] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℝ)
    (hP : 2 ≤ Fintype.card P) (hD_nonneg : ∀ b, 0 ≤ D b) (hD_pos : ∃ b, 0 < D b)
    (hD_le : ∀ b, D b ≤ M) :
    ∃ (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ),
      IsForm3LPFeasible G D M z y T x ∧ flexSFObj z = 1 := by
  classical
  obtain ⟨b₀, hb₀⟩ := hD_pos
  have hn_ge2 : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hP
  let n : ℝ := (Fintype.card P : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; linarith
  have hinv_nonneg : 0 ≤ 1 / n := div_nonneg zero_le_one hn_pos.le
  have hinv_le_half : 1 / n ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hn_ge2
  let y : P → B → ℝ := fun _ b ↦ if 0 < D b then 1 / n else 0
  let z : P → ℝ := fun p ↦ y p b₀
  let T : P → ℝ := fun _ ↦ 0
  let x : P → B → ℝ := fun p b ↦ D b * y p b
  have hz_eq : ∀ p, z p = 1 / n := fun p ↦ by
    dsimp [z, y]
    split_ifs
    rfl
  refine ⟨z, y, T, x, ?_, ?_⟩
  · rw [isForm3LPFeasible_iff, isForm3Core_iff]
    refine ⟨fun p ↦ ?_, fun p b ↦ ?_, fun _ ↦ le_rfl, fun p b ↦ ?_,
      ⟨fun p b ↦ ?_, fun _ _ ↦ le_rfl, fun b ↦ ?_, fun p b ↦ ?_, fun p b ↦ ?_,
        fun p b b' _ ↦ ?_⟩⟩
    · rw [hz_eq p]
      exact ⟨hinv_nonneg, hinv_le_half.trans (by norm_num)⟩
    · dsimp [y]
      split_ifs
      · exact ⟨hinv_nonneg, hinv_le_half.trans (by norm_num)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · exact mul_nonneg (hD_nonneg b) (by dsimp [y]; split_ifs <;> linarith)
    · rw [hz_eq p]
      dsimp [y]
      split_ifs
      · exact le_rfl
      · exact hinv_nonneg
    · by_cases hb : 0 < D b
      · have hyb : ∀ p : P, x p b = D b * (1 / n) := fun p ↦ by simp [x, y, hb]
        simp_rw [hyb]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change n * (D b * (1 / n)) = D b
        field_simp
      · have hD0 : D b = 0 := le_antisymm (not_lt.mp hb) (hD_nonneg b)
        simp [x, hD0]
    · dsimp [x, T, y]
      split_ifs
      · have hM0 : 0 ≤ M := (hD_nonneg b).trans (hD_le b)
        have h1 : D b * (1 / n) ≤ M * (1 / n) :=
          mul_le_mul_of_nonneg_right (hD_le b) hinv_nonneg
        have h2 : M * (1 / n) ≤ M * (1 - 1 / n) :=
          mul_le_mul_of_nonneg_left (by linarith) hM0
        linarith
      · have hM0 : 0 ≤ M := (hD_nonneg b).trans (hD_le b)
        linarith
    · dsimp [x, T, y]
      have hM0 : 0 ≤ M := (hD_nonneg b).trans (hD_le b)
      split_ifs
      · have hmul : 0 ≤ M * (1 - 1 / n) := mul_nonneg hM0 (by linarith)
        have hx0 : 0 ≤ D b * (1 / n) := mul_nonneg (hD_nonneg b) hinv_nonneg
        linarith
      · linarith
    · dsimp [y]
      split_ifs <;> linarith
  · rw [flexSFObj_def]
    simp_rw [hz_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * (1 / n) = 1
    field_simp

/-- Under `2 ≤ Fintype.card P`, `0 ≤ D b ≤ M`, and `∃ b, 0 < D b`, `1` is the least objective
value in `form3LPValues P G D M`. -/
theorem form3_lp_opt_isLeast_one {P B : Type*} [Fintype P] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℝ)
    (hP : 2 ≤ Fintype.card P) (hD_nonneg : ∀ b, 0 ≤ D b) (hD_pos : ∃ b, 0 < D b)
    (hD_le : ∀ b, D b ≤ M) :
    IsLeast (form3LPValues P G D M) 1 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, y, T, x, hfeas, hobj⟩ := form3_lp_exists_eq_one G D M hP hD_nonneg hD_pos hD_le
    rw [mem_form3LPValues_iff]
    exact ⟨z, y, T, x, hfeas, hobj.symm⟩
  · intro v hv
    rw [mem_form3LPValues_iff] at hv
    obtain ⟨z, y, T, x, hfeas, rfl⟩ := hv
    exact form3_lp_ge_one hD_pos hfeas

/-- Under `2 ≤ Fintype.card P`, `0 ≤ D b ≤ M`, and `∃ b, 0 < D b`,
`sInf (form3LPValues P G D M) = 1`. -/
theorem form3_lp_opt_sInf_eq_one {P B : Type*} [Fintype P] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℝ)
    (hP : 2 ≤ Fintype.card P) (hD_nonneg : ∀ b, 0 ≤ D b) (hD_pos : ∃ b, 0 < D b)
    (hD_le : ∀ b, D b ≤ M) :
    sInf (form3LPValues P G D M) = 1 :=
  (form3_lp_opt_isLeast_one G D M hP hD_nonneg hD_pos hD_le).csInf_eq

end FlexibleSFLPRelaxation

end Papers.arxiv_2408_09068
