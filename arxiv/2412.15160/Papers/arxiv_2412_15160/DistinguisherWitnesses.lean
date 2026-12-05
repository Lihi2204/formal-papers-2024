module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Couvreur, Rakhi Pratihar, Nihan
   Tanısalı, Ilaria Zappatore, "On the structure of the Schur squares of Twisted Generalized
   Reed-Solomon codes and application to cryptanalysis", arXiv:2412.15160 (v2),
   https://arxiv.org/abs/2412.15160v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15160.DistinguisherBounds

/-!
# Concrete Non-Vacuity Witnesses for the Schur-Square Distinguisher

Concrete `ZMod 13`, `ZMod 17`, and `ZMod 19` joint non-vacuity witnesses for the Section 4
Schur-square distinguisher theorems of `arXiv:2412.15160v2` (`One_file.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open TauCeti CodingTheory Polynomial

/-! ### Concrete non-vacuity witnesses over `ZMod 13`, `ZMod 17`, and `ZMod 19` -/

section ConcreteWitnesses

local instance instFactPrimeThirteen' : Fact (Nat.Prime 13) := ⟨by decide⟩

local instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

local instance instFactPrimeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem card_zmod13SquaresSet' : zmod13SquaresSet.card = 6 := by
  rw [zmod13SquaresSet_def]
  decide

private theorem pow_six_eq_one_of_mem_zmod13SquaresSet {x : ZMod 13}
    (hx : x ∈ zmod13SquaresSet) : x ^ 6 = 1 := by
  rw [zmod13SquaresSet_def] at hx
  revert x hx
  decide

private theorem finset_sum_coeff_poly {R α : Type*} [Semiring R] (s : Finset α) (g : α → R[X])
    (m : ℕ) : (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Concrete `[6, 3, 4]_{13}` `1`-TGRS witness (`I = ∅` and `I = {1}`): the code over
`zmod13SquaresSet` satisfies `lem_one_twist_sq_bound` (with `dim C² ≤ 7` and `dim C_{1}² ≤ 5`),
attains exact Schur-square dimension `6`, and its shortening at `{1}` satisfies
`dim C_{1}² ≤ 3`. -/
theorem finrank_schurSquare_trsCode_zmod13_eta_two :
    let C := trsCode (Subtype.val : zmod13SquaresSet → ZMod 13)
      (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13)
    let I₁ : Finset zmod13SquaresSet := {⟨1, one_mem_zmod13SquaresSet⟩}
    Module.finrank (ZMod 13) (schurSquare C) = 6 ∧
      Module.finrank (ZMod 13) (schurSquare C) ≤ 2 * 3 + 1 ∧
      Module.finrank (ZMod 13) (schurSquare (shorten C {x | x ∉ (∅ : Finset zmod13SquaresSet)})) ≤
        2 * (3 - (∅ : Finset zmod13SquaresSet).card) + 1 ∧
      Module.finrank (ZMod 13) (schurSquare (shorten C {x | x ∉ I₁})) ≤
        2 * (3 - I₁.card) + 1 ∧
      Module.finrank (ZMod 13) (schurSquare (shorten C {x | x ∉ I₁})) ≤ 3 := by
  classical
  let C := trsCode (Subtype.val : zmod13SquaresSet → ZMod 13)
    (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13)
  let I₁ : Finset zmod13SquaresSet := {⟨1, one_mem_zmod13SquaresSet⟩}
  have hC_eq : C = tgrsCode (Subtype.val : zmod13SquaresSet → ZMod 13) 1
      (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13) :=
    trsCode_def _ _ _ _
  have hcard : Fintype.card zmod13SquaresSet = 6 := by
    rw [Fintype.card_coe]; exact card_zmod13SquaresSet'
  have hCdim : Module.finrank (ZMod 13) C = 3 :=
    isQuasiGRS_trsCode_zmod13_eta_two.finrank_eq Subtype.val_injective (by rw [hcard]; omega)
  have hdim0 :
      Module.finrank (ZMod 13)
          (shorten (tgrsCode (Subtype.val : zmod13SquaresSet → ZMod 13) 1
            (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13))
            {x | x ∉ (∅ : Finset zmod13SquaresSet)}) =
        3 - (∅ : Finset zmod13SquaresSet).card := by
    rw [← hC_eq, finrank_shorten_empty, Finset.card_empty, Nat.sub_zero]
    exact hCdim
  have hcard1 : I₁.card = 1 := Finset.card_singleton _
  have hdim1 :
      Module.finrank (ZMod 13)
          (shorten (tgrsCode (Subtype.val : zmod13SquaresSet → ZMod 13) 1
            (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13))
            {x | x ∉ I₁}) =
        3 - I₁.card := by
    rw [← hC_eq, hcard1]
    exact isQuasiGRS_shorten_trsCode_zmod13_eta_two.1
  have hlem0 := lem_one_twist_sq_bound (F := ZMod 13) Subtype.val_injective 1
    (k := 3) (by omega) (by rw [hcard]; omega) 0 1 (by omega) (by rw [hcard]; omega) 2
    (I := ∅) (by simp) hdim0
  have hlem1 := lem_one_twist_sq_bound (F := ZMod 13) Subtype.val_injective 1
    (k := 3) (by omega) (by rw [hcard]; omega) 0 1 (by omega) (by rw [hcard]; omega) 2
    (I := I₁) (by rw [hcard1]; omega) hdim1
  have hsq_top : schurSquare C = ⊤ := by
    let P := tgrsPolySubspace (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13)
    let ev := grsFullEvalLinearMap (Subtype.val : zmod13SquaresSet → ZMod 13) 1
    change schurSquare (trsCode Subtype.val (![0] : Fin 1 → Fin 3) ![1] ![2]) = ⊤
    rw [trsCode_def, tgrsCode_def, schurSquare_map_grsFullEvalLinearMap, one_mul]
    have h1p : (1 + 2 * (X : (ZMod 13)[X]) ^ 3) ∈ P := by
      rw [mem_tgrsPolySubspace]
      refine ⟨![1, 0, 0], ?_⟩
      rw [tgrsTwistedPoly_apply]
      simp [Fin.sum_univ_three, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_ofNat]
    have hXp : (X : (ZMod 13)[X]) ∈ P := by
      rw [mem_tgrsPolySubspace]
      refine ⟨![0, 1, 0], ?_⟩
      rw [tgrsTwistedPoly_apply]
      simp [Fin.sum_univ_three, ← Polynomial.C_mul_X_pow_eq_monomial]
    have hX2p : (X : (ZMod 13)[X]) ^ 2 ∈ P := by
      rw [mem_tgrsPolySubspace]
      refine ⟨![0, 0, 1], ?_⟩
      rw [tgrsTwistedPoly_apply]
      simp [Fin.sum_univ_three, ← Polynomial.C_mul_X_pow_eq_monomial]
    set S := (Polynomial.squareSubspace P).map ev
    have hX2s : ev (X ^ 2) ∈ S := Submodule.mem_map_of_mem (by
      simpa [sq] using Polynomial.mul_mem_squareSubspace hXp hXp)
    have hX3s : ev (X ^ 3) ∈ S := Submodule.mem_map_of_mem (by
      have : (X : (ZMod 13)[X]) * X ^ 2 = X ^ 3 := by ring
      exact this ▸ Polynomial.mul_mem_squareSubspace hXp hX2p)
    have hX4s : ev (X ^ 4) ∈ S := Submodule.mem_map_of_mem (by
      have : (X : (ZMod 13)[X]) ^ 2 * X ^ 2 = X ^ 4 := by ring
      exact this ▸ Polynomial.mul_mem_squareSubspace hX2p hX2p)
    have hXs : ev X ∈ S := by
      have hprod : ev (X * (1 + 2 * X ^ 3)) ∈ S :=
        Submodule.mem_map_of_mem (Polynomial.mul_mem_squareSubspace hXp h1p)
      have hrel : ev X = ev (X * (1 + 2 * X ^ 3)) - (2 : ZMod 13) • ev (X ^ 4) := by
        ext j; simp [ev]; ring
      rw [hrel]
      exact Submodule.sub_mem _ hprod (Submodule.smul_mem _ _ hX4s)
    have hX5s : ev (X ^ 5) ∈ S := by
      have hprod : ev (X ^ 2 * (1 + 2 * X ^ 3)) ∈ S :=
        Submodule.mem_map_of_mem (Polynomial.mul_mem_squareSubspace hX2p h1p)
      have hrel : ev (X ^ 5) =
          (7 : ZMod 13) • (ev (X ^ 2 * (1 + 2 * X ^ 3)) - ev (X ^ 2)) := by
        ext j
        simp only [ev, grsFullEvalLinearMap_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply,
          smul_eq_mul, Units.val_one, one_mul, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
        have h72 : (7 : ZMod 13) * 2 = 1 := by decide
        calc
          (j.1 : ZMod 13) ^ 5 = (7 * 2) * (j.1 : ZMod 13) ^ 5 := by rw [h72, one_mul]
          _ = 7 * ((j.1 : ZMod 13) ^ 2 * (1 + 2 * (j.1 : ZMod 13) ^ 3) -
                (j.1 : ZMod 13) ^ 2) := by ring
      rw [hrel]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hprod hX2s)
    have h1s : ev 1 ∈ S := by
      have hprod : ev ((1 + 2 * X ^ 3) * (1 + 2 * X ^ 3)) ∈ S :=
        Submodule.mem_map_of_mem (Polynomial.mul_mem_squareSubspace h1p h1p)
      have hrel : ev 1 =
          (8 : ZMod 13) •
            (ev ((1 + 2 * X ^ 3) * (1 + 2 * X ^ 3)) - (4 : ZMod 13) • ev (X ^ 3)) := by
        ext j
        simp only [ev, grsFullEvalLinearMap_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply,
          smul_eq_mul, Units.val_one, one_mul, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
        have hj6 : (j.1 : ZMod 13) ^ 6 = 1 := pow_six_eq_one_of_mem_zmod13SquaresSet j.2
        have h85 : (8 : ZMod 13) * 5 = 1 := by decide
        calc
          (1 : ZMod 13) = 8 * 5 := h85.symm
          _ = 8 * (1 + 4 * (j.1 : ZMod 13) ^ 6) := by rw [hj6]; ring
          _ = 8 * ((1 + 2 * (j.1 : ZMod 13) ^ 3) * (1 + 2 * (j.1 : ZMod 13) ^ 3) -
                4 * (j.1 : ZMod 13) ^ 3) := by ring
      rw [hrel]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hprod (Submodule.smul_mem _ _ hX3s))
    rw [eq_top_iff, ← reedSolomonCode_eq_top_of_card_le Subtype.val_injective (k := 6)
      (by rw [hcard]), reedSolomonCode_eq_map_degreeLT, Submodule.map_le_iff_le_comap]
    intro p hp
    have hpeq : p = ∑ m ∈ Finset.range 6, p.coeff m • (X : (ZMod 13)[X]) ^ m := by
      ext r
      rw [finset_sum_coeff_poly]
      simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hr : r < 6
      · rw [Finset.sum_eq_single r]
        · simp
        · intro m _ hm; simp [hm.symm]
        · intro hm; exact absurd (Finset.mem_range.mpr hr) hm
      · rw [Polynomial.coeff_eq_zero_of_degree_lt
          ((Polynomial.mem_degreeLT.mp hp).trans_le (Nat.cast_le.mpr (Nat.le_of_not_lt hr))),
          Finset.sum_eq_zero]
        intro m hm
        have hne : m ≠ r := Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm)
          (Nat.le_of_not_lt hr))
        simp [hne.symm]
    rw [hpeq]
    refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap]
    rw [Finset.mem_range] at hm
    interval_cases m
    · simpa using h1s
    · simpa using hXs
    · simpa using hX2s
    · simpa using hX3s
    · simpa using hX4s
    · simpa using hX5s
  have hsq_dim : Module.finrank (ZMod 13) (schurSquare C) = 6 := by
    rw [hsq_top, finrank_top, Module.finrank_fintype_fun_eq_card, hcard]
  have hI₁_sq_le : Module.finrank (ZMod 13) (schurSquare (shorten C {x | x ∉ I₁})) ≤ 3 := by
    have hdim1' : Module.finrank (ZMod 13) (shorten C {x | x ∉ I₁}) = 2 := by
      rw [hC_eq, hdim1, hcard1]
    have hle := finrank_schurSquare_le (shorten C {x | x ∉ I₁})
    rwa [hdim1'] at hle
  have hb01 : Module.finrank (ZMod 13) (schurSquare C) ≤ 2 * 3 + 1 := by
    have h := hlem0.1
    rw [← hC_eq] at h
    simpa using h
  have hb02 :
      Module.finrank (ZMod 13) (schurSquare (shorten C {x | x ∉ (∅ : Finset zmod13SquaresSet)})) ≤
        2 * (3 - (∅ : Finset zmod13SquaresSet).card) + 1 := by
    have h := hlem0.2
    rw [← hC_eq] at h
    simpa using h
  have hb12 :
      Module.finrank (ZMod 13) (schurSquare (shorten C {x | x ∉ I₁})) ≤
        2 * (3 - I₁.card) + 1 := by
    have h := hlem1.2
    rw [← hC_eq] at h
    rw [hcard1] at h ⊢
    simpa using h
  exact ⟨hsq_dim, hb01, hb02, hb12, hI₁_sq_le⟩

/-- Injective evaluation locus `{0, ..., 14}` in `ZMod 17`. -/
def zmod17Loc : Fin 15 → ZMod 17 := fun i ↦ (i : ZMod 17)

/-- Pointwise evaluation formula for `zmod17Loc`. -/
@[simp]
theorem zmod17Loc_apply (i : Fin 15) : zmod17Loc i = (i : ZMod 17) := (rfl)

/-- `zmod17Loc` is injective. -/
theorem zmod17Loc_injective : Function.Injective zmod17Loc := by
  intro i j hij
  have hval := congrArg ZMod.val hij
  simp only [zmod17Loc_apply, ZMod.val_natCast] at hval
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  exact Fin.ext hval

/-- Joint concrete distinguishing witness (`k = 5, n = 15, ℓ = 1`, over `ZMod 17`, `I = ∅`):
`C = trsCode zmod17Loc ![0] ![5] ![1]` satisfies `10 ≤ 15 - 5`, has `dim C² ≤ 3 * 5 - 1 = 14`,
and satisfies `thm_one_twist_distinguisher_range` (`dim C² < min 15 15 = 15`). -/
theorem distinguisher_witness_zmod17 :
    let C := trsCode zmod17Loc (![0] : Fin 1 → Fin 5) (![5] : Fin 1 → ℕ) (![1] : Fin 1 → ZMod 17)
    let I : Finset (Fin 15) := ∅
    IsQuasiGRS zmod17Loc 1 5 1 C ∧
      Module.finrank (ZMod 17) (shorten C {x | x ∉ I}) = 5 ∧
      Module.finrank (ZMod 17) (schurSquare (shorten C {x | x ∉ I})) ≤ 14 ∧
      Module.finrank (ZMod 17) (schurSquare (shorten C {x | x ∉ I})) <
        min (Fintype.card (Fin 15) - I.card) ((5 + 1).choose 2) ∧
      Module.finrank (ZMod 17) (schurSquare C) ≤ 14 ∧
      Module.finrank (ZMod 17) (schurSquare C) < 15 := by
  let C := trsCode zmod17Loc (![0] : Fin 1 → Fin 5) (![5] : Fin 1 → ℕ) (![1] : Fin 1 → ZMod 17)
  let I : Finset (Fin 15) := ∅
  have hC_eq : C = tgrsCode zmod17Loc 1
      (![0] : Fin 1 → Fin 5) (![5] : Fin 1 → ℕ) (![1] : Fin 1 → ZMod 17) :=
    trsCode_def _ _ _ _
  have hC : IsQuasiGRS zmod17Loc 1 5 1 C := by
    rw [hC_eq]
    exact isQuasiGRS_tgrsCode_of_injective (F := ZMod 17) zmod17Loc_injective 1
      (k := 5) (by simp) (h := (![0] : Fin 1 → Fin 5)) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (t := (![5] : Fin 1 → ℕ)) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun r ↦ by fin_cases r; simp) (fun r ↦ by fin_cases r; simp)
      (η := (![1] : Fin 1 → ZMod 17)) (fun r ↦ by fin_cases r; decide)
  have hCdim : Module.finrank (ZMod 17) C = 5 :=
    hC.finrank_eq zmod17Loc_injective (by simp)
  have hdimI : Module.finrank (ZMod 17) (shorten C {x | x ∉ I}) = 5 := by
    rw [finrank_shorten_empty, hCdim]
  have hdimI' :
      Module.finrank (ZMod 17)
          (shorten (tgrsCode zmod17Loc 1
            (![0] : Fin 1 → Fin 5) (![5] : Fin 1 → ℕ) (![1] : Fin 1 → ZMod 17))
            {x | x ∉ I}) =
        5 - I.card := by
    rw [← hC_eq, Finset.card_empty, Nat.sub_zero]
    exact hdimI
  have hlem := lem_one_twist_sq_bound zmod17Loc_injective 1 (k := 5) (by omega) (by simp)
    0 5 (by omega) (by simp) (1 : ZMod 17) (I := I) (by simp [I]) hdimI'
  have hrange := thm_one_twist_distinguisher_range zmod17Loc_injective hC (by omega) (by simp)
    (I := I) (by simp [I]) hdimI
  have hsqI14 : Module.finrank (ZMod 17) (schurSquare (shorten C {x | x ∉ I})) ≤ 14 := by
    have h := hlem.2
    rw [← hC_eq] at h
    simpa [I] using h
  have hsq14 : Module.finrank (ZMod 17) (schurSquare C) ≤ 14 := by
    have h := hlem.1
    rw [← hC_eq] at h
    simpa using h
  exact ⟨hC, hdimI, hsqI14, hrange, hsq14, hsq14.trans_lt (by decide)⟩

/-- Injective evaluation locus `{0, ..., 17}` in `ZMod 19`. -/
def zmod19Loc : Fin 18 → ZMod 19 := fun i ↦ (i : ZMod 19)

/-- Pointwise evaluation formula for `zmod19Loc`. -/
@[simp]
theorem zmod19Loc_apply (i : Fin 18) : zmod19Loc i = (i : ZMod 19) := (rfl)

/-- `zmod19Loc` is injective. -/
theorem zmod19Loc_injective : Function.Injective zmod19Loc := by
  intro i j hij
  have hval := congrArg ZMod.val hij
  simp only [zmod19Loc_apply, ZMod.val_natCast] at hval
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  exact Fin.ext hval

/-- Joint concrete witness for the repaired general distinguisher range theorem
(`thm_distinguisher_range_repaired`) with `k = 6, n = 18, ℓ = 1` over `ZMod 19` and `I = ∅`. -/
theorem distinguisher_witness_zmod19 :
    let C := trsCode zmod19Loc (![0] : Fin 1 → Fin 6) (![6] : Fin 1 → ℕ) (![1] : Fin 1 → ZMod 19)
    let I : Finset (Fin 18) := ∅
    IsQuasiGRS zmod19Loc 1 6 1 C ∧
      Module.finrank (ZMod 19) (shorten C {x | x ∉ I}) = 6 - I.card ∧
      Module.finrank (ZMod 19) (schurSquare (shorten C {x | x ∉ I})) <
        min (Fintype.card (Fin 18) - I.card) ((6 - I.card + 1).choose 2) := by
  let C := trsCode zmod19Loc (![0] : Fin 1 → Fin 6) (![6] : Fin 1 → ℕ) (![1] : Fin 1 → ZMod 19)
  let I : Finset (Fin 18) := ∅
  have hC : IsQuasiGRS zmod19Loc 1 6 1 C := by
    dsimp only [C]
    rw [trsCode_def]
    exact isQuasiGRS_tgrsCode_of_injective (F := ZMod 19) zmod19Loc_injective 1
      (k := 6) (by simp) (h := (![0] : Fin 1 → Fin 6)) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (t := (![6] : Fin 1 → ℕ)) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun r ↦ by fin_cases r; simp) (fun r ↦ by fin_cases r; simp)
      (η := (![1] : Fin 1 → ZMod 19)) (fun r ↦ by fin_cases r; decide)
  have hdimI : Module.finrank (ZMod 19) (shorten C {x | x ∉ I}) = 6 - I.card := by
    rw [finrank_shorten_empty, hC.finrank_eq zmod19Loc_injective (by simp), Finset.card_empty,
      Nat.sub_zero]
  have hrange := thm_distinguisher_range_repaired zmod19Loc_injective hC (by omega)
    (by simp) (I := I) (by simp [I]) hdimI
  exact ⟨hC, hdimI, hrange⟩

end ConcreteWitnesses

end Papers.arxiv_2412_15160
