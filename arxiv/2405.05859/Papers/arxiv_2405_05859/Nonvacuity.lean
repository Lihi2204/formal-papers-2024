module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals of
Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2405_05859.CodimTwoClassification
public import Papers.arxiv_2405_05859.LowDimTables4A
public import Papers.arxiv_2405_05859.LowDimTables4B
public import Papers.arxiv_2405_05859.ModelFiliformInvariants
public import Papers.arxiv_2405_05859.Oscillator

import Mathlib.Tactic.FinCases

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

Explicit unconditional witness theorems showing that the hypotheses of all main theorems across
Sections 2–5 are jointly inhabited on concrete, non-trivial, finite-dimensional Poisson algebras:
- `nonvacuity_codimOne_maximal`: 3-dimensional non-trivial complex Poisson algebra `P314` with
  `alpha = 2 = 3 - 1`, `beta = 2`, and a 2-dimensional abelian maximal subalgebra (witnessing
  `\label{prop22}`, and `\label{PACODIM1}`).
- `nonvacuity_sl2Plus_and_codimTwo_nonIdeal`: 4-dimensional non-trivial complex Poisson algebra
  `P4 ℂ 0` with `alpha = 2 = 4 - 2`, `beta = 1`, non-solvable Lie part `L₁(0) ⊕ ℂ`, and a
  2-dimensional abelian subalgebra inside a 3-dimensional non-Lie-ideal subalgebra (witnessing
  `\label{sl2+}`, `\label{lPACODIM2a}` Case 2, and the general codimension-two classification).
- `nonvacuity_codimTwo_nilpotent_and_lieIdeal`: 4-dimensional nilpotent non-trivial complex
  Poisson algebras `P407` (`alpha = beta = 2`) and `P416` (`isNilpotent`, `alpha = beta = 2`,
  `alphaA = betaA = 3`) (witnessing `\label{normnil}`, `\label{lPACODIM2a}` Case 1, the solvable
  `\label{PACODIM2}` corollary, and the nilpotent codimension-two theorem).
- `nonvacuity_codimTwo_maximal`: 3-dimensional complex Poisson algebra `P318` (`alpha = 1 = 3 - 2`,
  3-step solvable) and 4-dimensional characteristic-two semisimple Lie/Poisson algebra
  `ZeroMul Q4Lie.CharTwoExample` (`alpha = 2 = 4 - 2`, `beta = 0`) (witnessing `\label{maxLie}`,
  and the Lie/Poisson codimension-two classifications).
- `nonvacuity_modelFiliform`: 4-dimensional non-trivial complex model filiform Poisson algebra
  `ModelFiliformPoisson ℂ 4 1 2 3` (witnessing Theorem `\label{n-filiform}`).
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace PoissonAlgebra

/-- Unconditional joint witness on `P314` (dimension `3` over `ℂ`) for the codimension-one and
maximal-subalgebra theorems (`prop22`, `propac`, `thmpa1`, `nilpcodim1cor`, `ACCODIM1`, `lPACODIM1`,
`PACODIM1`). -/
theorem nonvacuity_codimOne_maximal :
    IsAlgClosed ℂ ∧
      IsPoissonBracket P314.bracket ∧
      IsNonTrivial P314.bracket ∧
      Module.finrank ℂ P314 = 3 ∧
      alpha ℂ P314.bracket = 2 ∧
      beta ℂ P314.bracket = 2 ∧
      alphaA ℂ P314 = 2 ∧
      betaA ℂ P314 = 2 ∧
      ∃ A : Submodule ℂ P314,
        IsAbelian P314.bracket A ∧ IsMaximalSubalgebra P314.bracket A ∧
          IsIdeal P314.bracket A ∧ Module.finrank ℂ A = 2 := by
  obtain ⟨ha, hb, haA, hbA, _, _⟩ := P314.invariants
  have hdim : Module.finrank ℂ P314 = 3 := finrank_commAssoc_fin _ _ _
  have hnt : IsNonTrivial P314.bracket := by
    refine ⟨⟨CommAssocSpace.basis 0, CommAssocSpace.basis 0, ?_⟩, ?_⟩
    · intro h
      have h1 := congrArg (fun v : P314 ↦ v.val 1) h
      rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h1
      have hm1 : P314.mul (fun j : Fin 3 ↦ if j = 0 then (1 : ℂ) else 0)
          (fun j : Fin 3 ↦ if j = 0 then (1 : ℂ) else 0) 1 = 1 := by
        change diagDyad (R := ℂ) (n := 3) 0 1 _ _ 1 = 1
        simp
      rw [hm1] at h1
      exact one_ne_zero h1
    · intro h
      have h0 : P314.bracket (CommAssocSpace.basis 0) (CommAssocSpace.basis 2) = 0 := by simp [h]
      have h2 := congrArg (fun v : P314 ↦ v.val 2) h0
      have hb2 : (P314.bracket (CommAssocSpace.basis 0) (CommAssocSpace.basis 2)).val 2 = 1 := by
        change skewDyad (R := ℂ) (n := 3) 0 2 2 _ _ 2 = 1
        simp
      rw [hb2, CommAssocSpace.zero_val, Pi.zero_apply] at h2
      exact one_ne_zero h2
  let A : Submodule ℂ P314 := LinearMap.ker (CommAssocSpace.coord 0)
  have hdimA : Module.finrank ℂ A = 2 := finrank_ker_coord 0
  have hmul_eq0 : ∀ x y : P314, x.val 0 = 0 → x * y = 0 := fun x y hx0 ↦ by
    apply ext_val3 <;>
      (rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val]
       change diagDyad (R := ℂ) (n := 3) 0 1 x.val y.val _ = 0
       simp [hx0])
  have hbr_eq0 : ∀ x y : P314, x.val 0 = 0 → y.val 0 = 0 → P314.bracket x y = 0 :=
    fun x y hx0 hy0 ↦ by
      apply ext_val3 <;>
        (rw [CommAssocSpace.zero_val]
         change skewDyad (R := ℂ) (n := 3) 0 2 2 x.val y.val _ = 0
         simp [hx0, hy0])
  have hAb : IsAbelian P314.bracket A := isAbelian_iff.mpr fun x hx y hy ↦
    ⟨hmul_eq0 x y hx, hbr_eq0 x y hx hy⟩
  have hId : IsIdeal P314.bracket A :=
    (isIdeal_iff_of_isPoissonBracket P314.isPoissonBracket).mpr fun x _ y ↦
      ⟨by change (x * y).val 0 = 0
          rw [CommAssocSpace.mul_val]
          change diagDyad (R := ℂ) (n := 3) 0 1 x.val y.val 0 = 0
          simp,
        by change (P314.bracket x y).val 0 = 0
           change skewDyad (R := ℂ) (n := 3) 0 2 2 x.val y.val 0 = 0
           simp⟩
  have hmax : IsMaximalSubalgebra P314.bracket A := by
    refine ⟨hAb.isSubalgebra, fun htop ↦ by rw [htop, finrank_top, hdim] at hdimA; omega,
      fun S _ hAS ↦ ?_⟩
    by_cases hSA : S = A
    · exact Or.inl hSA
    · right
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hAS (Ne.symm hSA))
      have hle := Submodule.finrank_le S
      exact Submodule.eq_top_of_finrank_eq (by omega)
  exact ⟨inferInstance, P314.isPoissonBracket, hnt, hdim, ha, hb, haA, hbA,
    A, hAb, hmax, hId, hdimA⟩

/-- Unconditional joint witness on `P4 ℂ 0` (dimension `4` over `ℂ`) for `sl2+`, `lPACODIM2`,
`lPACODIM2a` Case 2, `PACODIM2`, `acod2`, and `codimTwo_classification`. -/
theorem nonvacuity_sl2Plus_and_codimTwo_nonIdeal :
    IsAlgClosed ℂ ∧
      IsPoissonBracket (P4Bracket ℂ 0) ∧
      IsNonTrivial (P4Bracket ℂ 0) ∧
      Module.finrank ℂ (P4 ℂ 0) = 4 ∧
      alpha ℂ (P4Bracket ℂ 0) = 2 ∧
      beta ℂ (P4Bracket ℂ 0) = 1 ∧
      ¬ LieAlgebra.IsSolvable (isPoissonBracket_P4Bracket ℂ 0).LieAlg ∧
      ∃ A B_sub : Submodule ℂ (P4 ℂ 0),
        IsAbelian (P4Bracket ℂ 0) A ∧ Module.finrank ℂ A = 2 ∧
        IsSubalgebra (P4Bracket ℂ 0) B_sub ∧ Module.finrank ℂ B_sub = 3 ∧
        A ≤ B_sub ∧ ¬ IsLieIdeal (P4Bracket ℂ 0) B_sub := by
  have hB := isPoissonBracket_P4Bracket ℂ 0
  have hnt := isNonTrivial_P4Bracket ℂ 0
  have hdim : Module.finrank ℂ (P4 ℂ 0) = 4 := finrank_P4 ℂ 0
  let ePn : PoissonEquiv ℂ (P4Bracket ℂ 0) (PnBracket ℂ 0 0) :=
    { toFun := fun x ↦ (x, 0)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Prod.ext rfl (ZeroPoisson.ext (funext fun i ↦ Fin.elim0 i))
      map_add' := fun _ _ ↦ Prod.ext rfl (ZeroPoisson.ext (funext fun i ↦ Fin.elim0 i))
      map_smul' := fun _ _ ↦ Prod.ext rfl (ZeroPoisson.ext (funext fun i ↦ Fin.elim0 i))
      map_mul' := fun _ _ ↦ Prod.ext rfl (ZeroPoisson.ext (funext fun i ↦ Fin.elim0 i))
      map_bracket' := fun _ _ ↦ Prod.ext rfl (ZeroPoisson.ext (funext fun i ↦ Fin.elim0 i)) }
  have hβ : beta ℂ (P4Bracket ℂ 0) = 1 :=
    (beta_congr ℂ ePn).trans (Pn.beta_eq ℂ 0 0)
  have hnsol : ¬ LieAlgebra.IsSolvable hB.LieAlg := by
    let e1L : hB.LieAlg := ⟨P4.e1 ℂ 0⟩
    let e2L : hB.LieAlg := ⟨P4.e2 ℂ 0⟩
    let e3L : hB.LieAlg := ⟨P4.e3 ℂ 0⟩
    have hmem_ds : ∀ k : ℕ,
        e1L ∈ _root_.LieAlgebra.derivedSeries ℂ hB.LieAlg k ∧
        e2L ∈ _root_.LieAlgebra.derivedSeries ℂ hB.LieAlg k ∧
        e3L ∈ _root_.LieAlgebra.derivedSeries ℂ hB.LieAlg k := by
      intro k
      induction k with
      | zero => exact ⟨trivial, trivial, trivial⟩
      | succ k ih =>
        rw [_root_.LieAlgebra.derivedSeries_def, _root_.LieAlgebra.derivedSeriesOfIdeal_succ,
          ← _root_.LieAlgebra.derivedSeries_def]
        refine ⟨?_, ?_, ?_⟩
        · have heq : e1L = ⁅e2L, e3L⁆ := LiePart.ext (P4Bracket_e2_e3 0).symm
          rw [heq]
          exact LieSubmodule.lie_mem_lie ih.2.1 ih.2.2
        · have heq : e2L = ⁅e1L, e2L⁆ := LiePart.ext (P4Bracket_e1_e2 0).symm
          rw [heq]
          exact LieSubmodule.lie_mem_lie ih.1 ih.2.1
        · have heq : e3L = ⁅e3L, e1L⁆ :=
          LiePart.ext (by change P4.e3 ℂ 0 = P4Bracket ℂ 0 (P4.e3 ℂ 0) (P4.e1 ℂ 0); simp)
          rw [heq]
          exact LieSubmodule.lie_mem_lie ih.2.2 ih.1
    intro hsol
    obtain ⟨k, hk⟩ := (_root_.LieAlgebra.isSolvable_iff ℂ hB.LieAlg).mp hsol
    have hbot : e1L ∈ (⊥ : LieIdeal ℂ hB.LieAlg) := hk ▸ (hmem_ds k).1
    rw [LieSubmodule.mem_bot] at hbot
    have h0 : P4.e1 ℂ 0 = 0 := congrArg LiePart.val hbot
    exact one_ne_zero (by simpa using congrFun (congrArg P4.coords h0) 0 : (1 : ℂ) = 0)
  have hα_up : alpha ℂ (P4Bracket ℂ 0) ≤ 2 := by
    have h1 := alpha_le_alphaL ℂ (P4Bracket ℂ 0)
    have h2 : alphaL ℂ (P4Bracket ℂ 0) =
        LieAlgebra.alpha ℂ (LieAlgebra.L1 ℂ 0 × LieAlgebra.AbelianLie ℂ 1) :=
      (alphaL_eq_lieAlgebra_alpha ℂ hB).trans (LieAlgebra.alpha_congr ℂ (P4.lieAlgEquiv ℂ 0))
    obtain ⟨S, hS_ab, hS_dim⟩ :=
      LieAlgebra.exists_lieSubalgebra_finrank_eq_alpha ℂ
        (L := LieAlgebra.L1 ℂ 0 × LieAlgebra.AbelianLie ℂ 1)
    let π : (LieAlgebra.L1 ℂ 0 × LieAlgebra.AbelianLie ℂ 1) →ₗ⁅ℂ⁆ LieAlgebra.L1 ℂ 0 :=
      LieHom.fst ℂ (LieAlgebra.L1 ℂ 0) (LieAlgebra.AbelianLie ℂ 1)
    let S₁ : LieSubalgebra ℂ (LieAlgebra.L1 ℂ 0) := S.map π
    have hS₁_ab : _root_.IsLieAbelian S₁ := ⟨fun x y ↦ by
      rcases x with ⟨x, x', hx', hx_eq⟩
      rcases y with ⟨y, y', hy', hy_eq⟩
      apply Subtype.ext
      change ⁅x, y⁆ = 0
      have hx_eq' : π x' = x := hx_eq
      have hy_eq' : π y' = y := hy_eq
      rw [← hx_eq', ← hy_eq', ← π.map_lie]
      have h0 : (⁅(⟨x', hx'⟩ : S), ⟨y', hy'⟩⁆ : S) = 0 := hS_ab.trivial ⟨x', hx'⟩ ⟨y', hy'⟩
      have h0' : (⁅x', y'⁆ : LieAlgebra.L1 ℂ 0 × LieAlgebra.AbelianLie ℂ 1) = 0 :=
        congrArg Subtype.val h0
      rw [h0', map_zero]⟩
    have hdimS₁ : Module.finrank ℂ S₁ ≤ 1 := by
      have hle := LieAlgebra.finrank_le_alpha ℂ S₁ hS₁_ab
      rw [LieAlgebra.L1.alpha_eq_one] at hle
      exact hle
    have hdimS₁' : Module.finrank ℂ S₁.toSubmodule ≤ 1 := hdimS₁
    let f : S →ₗ[ℂ] LieAlgebra.L1 ℂ 0 := π.toLinearMap.comp S.toSubmodule.subtype
    have hrange : LinearMap.range f = S₁.toSubmodule := by
      ext x
      exact ⟨fun ⟨⟨a, ha⟩, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, h⟩⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange] at hrn
    have hinjK : Function.Injective
        (fun u : LinearMap.ker f ↦ (u.1.1.2.coords 0 : ℂ)) := by
      intro u v huv
      have hu0 : u.1.1.1 = 0 := LinearMap.mem_ker.mp u.2
      have hv0 : v.1.1.1 = 0 := LinearMap.mem_ker.mp v.2
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact hu0.trans hv0.symm
      · ext i; fin_cases i; exact huv
    have hdimK : Module.finrank ℂ (LinearMap.ker f) ≤ 1 := by
      let gK : LinearMap.ker f →ₗ[ℂ] ℂ :=
        { toFun := fun u ↦ u.1.1.2.coords 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hleK := LinearMap.finrank_le_finrank_of_injective (f := gK) hinjK
      simpa using hleK
    omega
  let A : Submodule ℂ (P4 ℂ 0) :=
    { carrier := {u | u.coords 0 = 0 ∧ u.coords 2 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      smul_mem' := fun r _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
  let B_sub : Submodule ℂ (P4 ℂ 0) :=
    { carrier := {u | u.coords 2 = 0}
      zero_mem' := rfl
      add_mem' := fun {x y} hx hy ↦ by
        change (x + y).coords 2 = 0
        have hx2 : x.coords 2 = 0 := hx
        have hy2 : y.coords 2 = 0 := hy
        simp [hx2, hy2]
      smul_mem' := fun r {x} hx ↦ by
        change (r • x).coords 2 = 0
        have hx2 : x.coords 2 = 0 := hx
        simp [hx2] }
  have hAb : IsAbelian (P4Bracket ℂ 0) A := isAbelian_iff.mpr fun x hx y hy ↦ by
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> simp [hx.1, hx.2, hy.1, hy.2]
    · ext i; fin_cases i <;> simp [hx.1, hx.2, hy.1, hy.2]
  have hdimA : Module.finrank ℂ A = 2 := by
    let eA : A ≃ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun u ↦ ![u.1.coords 1, u.1.coords 3]
        invFun := fun q ↦ ⟨⟨![0, q 0, 0, q 1]⟩, rfl, rfl⟩
        left_inv := fun u ↦ Subtype.ext (by ext i; fin_cases i <;> simp [u.2.1, u.2.2])
        right_inv := fun q ↦ by ext i; fin_cases i <;> rfl
        map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun r u ↦ by ext i; fin_cases i <;> rfl }
    exact eA.finrank_eq.trans (Module.finrank_fin_fun ℂ)
  have hα : alpha ℂ (P4Bracket ℂ 0) = 2 :=
    le_antisymm hα_up (hdimA ▸ finrank_le_alpha ℂ hAb)
  have hSub : IsSubalgebra (P4Bracket ℂ 0) B_sub := isSubalgebra_iff.mpr fun x hx y hy ↦ by
    have hx2 : x.coords 2 = 0 := hx
    have hy2 : y.coords 2 = 0 := hy
    refine ⟨?_, ?_⟩
    · change (x * y).coords 2 = 0; simp
    · change (P4Bracket ℂ 0 x y).coords 2 = 0; simp [hx2, hy2]
  have hdimB : Module.finrank ℂ B_sub = 3 := by
    let eB : B_sub ≃ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun u ↦ ![u.1.coords 0, u.1.coords 1, u.1.coords 3]
        invFun := fun q ↦ ⟨⟨![q 0, q 1, 0, q 2]⟩, rfl⟩
        left_inv := fun u ↦ Subtype.ext (by
          have hu2 : u.1.coords 2 = 0 := u.2
          ext i; fin_cases i <;> simp [hu2])
        right_inv := fun q ↦ by ext i; fin_cases i <;> rfl
        map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun r u ↦ by ext i; fin_cases i <;> rfl }
    exact eB.finrank_eq.trans (Module.finrank_fin_fun ℂ)
  have hAB : A ≤ B_sub := fun _ hx ↦ hx.2
  have hnotLieI : ¬ IsLieIdeal (P4Bracket ℂ 0) B_sub := fun hI ↦ by
    have he1 : P4.e1 ℂ 0 ∈ B_sub := rfl
    have hmem : P4Bracket ℂ 0 (P4.e1 ℂ 0) (P4.e3 ℂ 0) ∈ B_sub := (hI _ he1 (P4.e3 ℂ 0)).1
    rw [P4Bracket_e1_e3] at hmem
    change (0 • P4.e2 ℂ 0 - P4.e3 ℂ 0).coords 2 = 0 at hmem
    simp at hmem
  exact ⟨inferInstance, hB, hnt, hdim, hα, hβ, hnsol,
    A, B_sub, hAb, hdimA, hSub, hdimB, hAB, hnotLieI⟩

/-- Unconditional joint witness on `P407` and `P416` (dimension `4` over `ℂ`) for `normnil`,
`lPACODIM2a` Case 1, the solvable `PACODIM2` corollary, and the nilpotent codimension-two
theorem. -/
theorem nonvacuity_codimTwo_nilpotent_and_lieIdeal :
    (IsPoissonBracket P407.bracket ∧
      IsNonTrivial P407.bracket ∧
      IsNilpotent P407.bracket ∧
      Module.finrank ℂ P407 = 4 ∧
      alpha ℂ P407.bracket = 2 ∧
      beta ℂ P407.bracket = 2 ∧
      ∃ A B_sub : Submodule ℂ P407,
        IsAbelian P407.bracket A ∧ Module.finrank ℂ A = 2 ∧
        IsSubalgebra P407.bracket B_sub ∧ Module.finrank ℂ B_sub = 3 ∧
        A ≤ B_sub ∧ IsLieIdeal P407.bracket B_sub) ∧
    (IsPoissonBracket P416.bracket ∧
      IsNilpotent P416.bracket ∧
      Module.finrank ℂ P416 = 4 ∧
      alpha ℂ P416.bracket = 2 ∧
      beta ℂ P416.bracket = 2) := by
  obtain ⟨ha, hb, _, _, _, _⟩ := P407.invariants
  have hdim : Module.finrank ℂ P407 = 4 := finrank_commAssoc_fin _ _ _
  have hnt : IsNonTrivial P407.bracket := by
    refine ⟨⟨CommAssocSpace.basis 0, CommAssocSpace.basis 0, ?_⟩, ?_⟩
    · intro h
      have h3 := congrArg (fun v : P407 ↦ v.val 3) h
      rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h3
      have hm3 : P407.mul (fun j : Fin 4 ↦ if j = 0 then (1 : ℂ) else 0)
          (fun j : Fin 4 ↦ if j = 0 then (1 : ℂ) else 0) 3 = 1 := by
        change diagDyad (R := ℂ) (n := 4) 0 3 _ _ 3 = 1
        simp
      rw [hm3] at h3
      exact one_ne_zero h3
    · intro h
      have h0 : P407.bracket (CommAssocSpace.basis 1) (CommAssocSpace.basis 2) = 0 := by simp [h]
      have h3 := congrArg (fun v : P407 ↦ v.val 3) h0
      have hb3 : (P407.bracket (CommAssocSpace.basis 1) (CommAssocSpace.basis 2)).val 3 = 1 := by
        change skewDyad (R := ℂ) (n := 4) 1 2 3 _ _ 3 = 1
        simp
      rw [hb3, CommAssocSpace.zero_val, Pi.zero_apply] at h3
      exact one_ne_zero h3
  have hkill3 : ∀ x y : P407,
      (∀ i : Fin 4, i ≠ 3 → x.val i = 0) → x * y = 0 ∧ P407.bracket x y = 0 :=
    fun x y hx ↦ by
      refine ⟨?_, ?_⟩
      · apply ext_val4 <;>
          (rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val]
           change diagDyad (R := ℂ) (n := 4) 0 3 x.val y.val _ = 0
           simp [hx 0 (by decide)])
      · apply ext_val4 <;>
          (rw [CommAssocSpace.zero_val]
           change skewDyad (R := ℂ) (n := 4) 1 2 3 x.val y.val _ = 0
           simp [hx 1 (by decide), hx 2 (by decide)])
  have hnil : IsNilpotent P407.bracket := by
    refine ⟨2, ?_⟩
    rw [← lowerCentralSeries_def, eq_bot_iff,
      show (2 : ℕ) = 1 + 1 from rfl, lowerCentralSeries_succ_eq P407.isPoissonBracket 1]
    have hlcs1 : ∀ z ∈ lowerCentralSeries P407.bracket 1, ∀ i : Fin 4, i ≠ 3 → z.val i = 0 := by
      intro z hz i hi
      rw [show (1 : ℕ) = 0 + 1 from rfl, lowerCentralSeries_succ_eq P407.isPoissonBracket 0,
        lowerCentralSeries_zero] at hz
      have hle : Dialgebra.prodSubmodule (mulBil ℂ P407) ⊤ ⊤ ⊔
          Dialgebra.prodSubmodule P407.bracket ⊤ ⊤ ≤ LinearMap.ker (CommAssocSpace.coord i) := by
        refine sup_le
          (Dialgebra.prodSubmodule_le_iff.mpr fun x _ y _ ↦ ?_)
          (Dialgebra.prodSubmodule_le_iff.mpr fun x _ y _ ↦ ?_)
        · change (x * y).val i = 0
          rw [CommAssocSpace.mul_val]
          change diagDyad (R := ℂ) (n := 4) 0 3 x.val y.val i = 0
          simp [hi]
        · change (P407.bracket x y).val i = 0
          change skewDyad (R := ℂ) (n := 4) 1 2 3 x.val y.val i = 0
          simp [hi]
      exact hle hz
    refine sup_le
      (Dialgebra.prodSubmodule_le_iff.mpr fun x hx y _ ↦ ?_)
      (Dialgebra.prodSubmodule_le_iff.mpr fun x hx y _ ↦ ?_)
    · rw [mulBil_apply, (hkill3 x y (hlcs1 x hx)).1]
      exact (⊥ : Submodule ℂ P407).zero_mem
    · rw [(hkill3 x y (hlcs1 x hx)).2]
      exact (⊥ : Submodule ℂ P407).zero_mem
  let A : Submodule ℂ P407 :=
    LinearMap.ker (LinearMap.prod (CommAssocSpace.coord 0) (CommAssocSpace.coord 1))
  let B_sub : Submodule ℂ P407 := LinearMap.ker (CommAssocSpace.coord 0)
  have hAb : IsAbelian P407.bracket A := isAbelian_iff.mpr fun x hx y hy ↦ by
    obtain ⟨hx0, hx1⟩ := (mem_ker_prod_iff _ _ x).mp hx
    obtain ⟨hy0, hy1⟩ := (mem_ker_prod_iff _ _ y).mp hy
    rw [CommAssocSpace.coord_apply] at hx0 hx1 hy0 hy1
    refine ⟨?_, ?_⟩
    · apply ext_val4 <;>
        (rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val]
         change diagDyad (R := ℂ) (n := 4) 0 3 x.val y.val _ = 0
         simp [hx0, hy0])
    · apply ext_val4 <;>
        (rw [CommAssocSpace.zero_val]
         change skewDyad (R := ℂ) (n := 4) 1 2 3 x.val y.val _ = 0
         simp [hx1, hy1])
  have hdimA : Module.finrank ℂ A = 2 := finrank_ker_coord_pair (by decide)
  have hSub : IsSubalgebra P407.bracket B_sub := isSubalgebra_iff.mpr fun x _ y _ ↦
    ⟨by change (x * y).val 0 = 0
        rw [CommAssocSpace.mul_val]
        change diagDyad (R := ℂ) (n := 4) 0 3 x.val y.val 0 = 0
        simp,
      by change (P407.bracket x y).val 0 = 0
         change skewDyad (R := ℂ) (n := 4) 1 2 3 x.val y.val 0 = 0
         simp⟩
  have hdimB : Module.finrank ℂ B_sub = 3 := finrank_ker_coord 0
  have hAB : A ≤ B_sub := fun x hx ↦ ((mem_ker_prod_iff _ _ x).mp hx).1
  have hLieId : IsLieIdeal P407.bracket B_sub :=
    (isLieIdeal_iff_of_isPoissonBracket P407.isPoissonBracket).mpr fun x _ y ↦ by
      change (P407.bracket x y).val 0 = 0
      change skewDyad (R := ℂ) (n := 4) 1 2 3 x.val y.val 0 = 0
      simp
  obtain ⟨ha16, hb16, _, _, _, _⟩ := P416.invariants
  exact ⟨⟨P407.isPoissonBracket, hnt, hnil, hdim, ha, hb,
      A, B_sub, hAb, hdimA, hSub, hdimB, hAB, hLieId⟩,
    ⟨P416.isPoissonBracket, P416.isNilpotent, finrank_commAssoc_fin _ _ _, ha16, hb16⟩⟩

/-- Unconditional joint witness on `P318` (dimension `3` over `ℂ`) and
`ZeroMul LieAlgebra.Q4Lie.CharTwoExample` (dimension `4` over `(ℤ/2ℤ)(s)`) for `maxLie`,
`lPACODIM2b`, and the codimension-two classifications. -/
theorem nonvacuity_codimTwo_maximal :
    (IsPoissonBracket P318.bracket ∧
      Module.finrank ℂ P318 = 3 ∧
      alpha ℂ P318.bracket = 1 ∧
      beta ℂ P318.bracket = 1) ∧
    (Module.finrank (RatFunc (ZMod 2))
        (ZeroMul LieAlgebra.Q4Lie.CharTwoExample) = 4 ∧
      alpha (RatFunc (ZMod 2))
        (LieAlgebra.bracketOnZeroMul (RatFunc (ZMod 2))
          (L := LieAlgebra.Q4Lie.CharTwoExample)) = 2 ∧
      beta (RatFunc (ZMod 2))
        (LieAlgebra.bracketOnZeroMul (RatFunc (ZMod 2))
          (L := LieAlgebra.Q4Lie.CharTwoExample)) = 0) := by
  obtain ⟨ha18, hb18, _, _, _, _⟩ := P318.invariants
  refine ⟨⟨P318.isPoissonBracket, finrank_commAssoc_fin _ _ _, ha18, hb18⟩,
    ZeroMul.finrank_eq.trans LieAlgebra.Q4Lie.finrank_charTwoExample,
    (LieAlgebra.alpha_zeroMul_eq (RatFunc (ZMod 2))).trans
      LieAlgebra.Q4Lie.alpha_charTwoExample,
    (LieAlgebra.beta_zeroMul_eq (RatFunc (ZMod 2))).trans
      LieAlgebra.Q4Lie.beta_charTwoExample⟩

/-- Unconditional joint witness on `ModelFiliformPoisson ℂ 4 1 2 3` (dimension `4` over `ℂ`) for
Theorem `\label{n-filiform}`. -/
theorem nonvacuity_modelFiliform :
    IsPoissonBracket (modelFiliformBracket ℂ 4 1 2 3) ∧
      Module.finrank ℂ (ModelFiliformPoisson ℂ 4 1 2 3) = 4 ∧
      alpha ℂ (modelFiliformBracket ℂ 4 1 2 3) = 2 ∧
      beta ℂ (modelFiliformBracket ℂ 4 1 2 3) = 2 := by
  obtain ⟨ha, hb⟩ :=
    modelFiliform_case1_four_le (lam₁ := (1 : ℂ)) (lam₂ := (2 : ℂ)) (lam₃ := (3 : ℂ))
      (le_refl 4) one_ne_zero (by norm_num)
  exact ⟨isPoissonBracket_modelFiliformBracket ℂ 4 1 2 3,
    finrank_modelFiliformPoisson ℂ 4 1 2 3, ha, hb⟩

end PoissonAlgebra

end Papers.arxiv_2405_05859
