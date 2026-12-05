/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Dmitrii Sheptunov, Xin Geng,
   "On induced L-infinity action of diffeomorphisms on Cochains", arXiv:2406.17922,
   https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17922.BVTransfer.MasterEquation
public import Papers.arxiv_2406_17922.Circle
public import Papers.arxiv_2406_17922.Interval
public import Papers.arxiv_2406_17922.Square

/-!
# Cochain Discretization and Induced BV Master Actions on $[0, 1]$, $S^1$, and $[0, 1]^2$ (§2.5)

Formalizes §2.5 (`L253–270`, Eq. (20)) of Andrey Losev, Dmitrii Sheptunov, and Xin Geng,
*On induced L-infinity action of diffeomorphisms on Cochains* (`arXiv:2406.17922v1`), instantiating
the Batalin–Vilkovisky Classical Master Equation $\{S^{\mathrm{ind}}, S^{\mathrm{ind}}\} = 0$ and
higher-bracket nonvanishing on finite-dimensional diffeomorphism subalgebras across all three
manifolds studied in Sections 3, 4, and 5:

* **Lie-homomorphism pullback**: `pullbackBrackets`, `isLInfinityModule_pullbackBrackets`,
  `sl2Basis`, `twoTermCochainsBasis`.
* **Interval (§3, $\mathfrak{sl}_2(\mathbb{R})$)**: `intervalSl2Hom`, `intervalSl2BVAction`,
  `isClassicalMasterEquation_intervalSl2BVAction`, `intervalSl2_bracket_one_ne_zero`.
* **Circle (§4, $\mathfrak{sl}_2(\mathbb{C})$)**: `circleSl2Hom`, `circleSl2BVAction`,
  `isClassicalMasterEquation_circleSl2BVAction`, `circleSl2_brackets_ne_zero`.
* **Square (§5, $\mathfrak{sl}_3(\mathbb{R})$)**: `sl3Basis`, `squareCochainsBasis`,
  `squareSl3BVAction`, `isClassicalMasterEquation_squareSl3BVAction`,
  `squareSl3_cubic_bracket_ne_zero`.

## Source correspondence

Corresponds to Section 2, §2.5 (`L253–270`, Eq. (20)) wired to Sections 3, 4, and 5 of
`arXiv:2406.17922v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators DirectSum

namespace Papers.arxiv_2406_17922.BVTransfer

open DifferentialGraded

/-! ### 1. Pullback along Lie homomorphisms and standard finite bases -/

section PullbackAndCochainExamples

/-- Pullback of an alternating $L_\infty$-module bracket family along a Lie algebra homomorphism
`φ : G →ₗ⁅R⁆ L`. -/
def pullbackBrackets {R G L M : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
    (φ : G →ₗ⁅R⁆ L) (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))) (p : ℕ) :
    AlternatingMap R G (Module.End R M) (Fin (p + 1)) :=
  (T p).compLinearMap φ.toLinearMap

@[simp]
theorem pullbackBrackets_apply {R G L M : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
    (φ : G →ₗ⁅R⁆ L) (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1)))
    (p : ℕ) (x : Fin (p + 1) → G) :
    pullbackBrackets φ T p x = T p (fun k ↦ φ (x k)) := by rfl

/-- Pulling back an `IsLInfinityModule` along any Lie algebra homomorphism `φ : G →ₗ⁅R⁆ L` yields
an `IsLInfinityModule` over `G`. -/
theorem isLInfinityModule_pullbackBrackets {R G L M : Type*} [CommRing R]
    [LieRing G] [LieAlgebra R G] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] {ℳ : ℤ → Submodule R M} {d : Module.End R M}
    (φ : G →ₗ⁅R⁆ L) {T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))}
    (hT : IsLInfinityModule ℳ d T) :
    IsLInfinityModule ℳ d (pullbackBrackets φ T) where
  d_mem := hT.d_mem
  d_sq_zero := hT.d_sq_zero
  bracket_mem p _ x _ hm := hT.bracket_mem p (fun k ↦ φ (x k)) hm
  rel_zero g := by
    have h1 : (fun k : Fin 1 ↦ φ (![g] k)) = ![φ g] := funext fun k ↦ by fin_cases k; rfl
    rw [pullbackBrackets_apply, h1]
    exact hT.rel_zero (φ g)
  rel_succ n x := by
    have hchev : linfChevalleyTerm (pullbackBrackets φ T) n x =
        linfChevalleyTerm T n (fun k ↦ φ (x k)) := by
      rw [linfChevalleyTerm_def, linfChevalleyTerm_def]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs with hab
      · rw [pullbackBrackets_apply]
        congr 2
        funext k
        cases k using Fin.cases with
        | zero => simp only [linfPairTuple_zero, φ.map_lie]
        | succ r =>
          rw [linfPairTuple_def, linfPairTuple_def, Fin.cons_succ, Fin.cons_succ]
          rfl
      · rfl
    have hunsh : linfUnshuffleTerm (pullbackBrackets φ T) n x =
        linfUnshuffleTerm T n (fun k ↦ φ (x k)) := rfl
    rw [pullbackBrackets_apply, hchev, hunsh]
    exact hT.rel_succ n (fun k ↦ φ (x k))

/-- Standard `3`-element basis `(E₀₁, E₁₀, E₀₀ - E₁₁)` of `sl₂(R)`. -/
def sl2Basis (R : Type*) [CommRing R] :
    Module.Basis (Fin 3) R (LieAlgebra.SpecialLinear.sl (Fin 2) R) :=
  Module.Basis.ofEquivFun
    { toFun A := ![A.1 0 1, A.1 1 0, A.1 0 0]
      invFun f :=
        ⟨Matrix.of ![![f 2, f 0], ![f 1, -f 2]], LinearMap.mem_ker.mpr (by
          simp [Matrix.trace, Fin.sum_univ_two, Matrix.of_apply])⟩
      map_add' A B := by ext i; fin_cases i <;> simp
      map_smul' r A := by ext i; fin_cases i <;> simp
      left_inv A := by
        have htr : A.1 0 0 + A.1 1 1 = 0 := by
          simpa [Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2
        ext i j
        fin_cases i <;> fin_cases j <;>
          first | rfl | (change -A.1 0 0 = A.1 1 1; exact neg_eq_iff_add_eq_zero.mpr htr)
      right_inv f := by ext i; fin_cases i <;> rfl }

/-- Standard basis of a two-term cochain complex `(Fin m → R) × (Fin n → R)` indexed by
`Fin m ⊕ Fin n`. -/
def twoTermCochainsBasis (R : Type*) [CommRing R] (m n : ℕ) :
    Module.Basis (Fin m ⊕ Fin n) R ((Fin m → R) × (Fin n → R)) :=
  Module.Basis.ofEquivFun
    { toFun c := Sum.elim c.1 c.2
      invFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
      map_add' _ _ := by ext (_ | _) <;> rfl
      map_smul' _ _ := by ext (_ | _) <;> rfl
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv f := by ext (_ | _) <;> rfl }

/-! ### 2. Section 3 instantiation: $\mathfrak{sl}_2(\mathbb{R})$ on interval cochains -/

/-- Projective `sl₂(ℝ)` Lie homomorphism into `Interval.IntervalVectorField` spanning
`{v₀, v₁, v₂}`. -/
def intervalSl2Hom :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Interval.IntervalVectorField where
  toFun A :=
    (-A.1 1 0) • Interval.basisVF 0 + (A.1 0 0 - A.1 1 1) • Interval.basisVF 1 +
      A.1 0 1 • Interval.basisVF 2
  map_add' A B := by ext t; simp [Interval.basisVF_apply]; ring
  map_smul' c A := by ext t; simp [Interval.basisVF_apply]; ring
  map_lie' {A B} := by
    have h10 : ⁅Interval.basisVF 1, Interval.basisVF 0⁆ = -Interval.basisVF 0 := by
      rw [← lie_skew, Interval.lie_basisVF_zero_one]
    have h20 : ⁅Interval.basisVF 2, Interval.basisVF 0⁆ = -((2 : ℝ) • Interval.basisVF 1) := by
      rw [← lie_skew, Interval.lie_basisVF_zero_two]
    have h21 : ⁅Interval.basisVF 2, Interval.basisVF 1⁆ = -Interval.basisVF 2 := by
      rw [← lie_skew, Interval.lie_basisVF_one_two]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
      Interval.lie_basisVF_zero_one, Interval.lie_basisVF_zero_two, Interval.lie_basisVF_one_two,
      h10, h20, h21]
    ext t
    simp only [LieAlgebra.SpecialLinear.sl_bracket, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Interval.IntervalVectorField.val_add,
      Interval.IntervalVectorField.val_neg, Interval.IntervalVectorField.val_smul,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Induced BV master action on `Interval.Cochains n` for the projective `sl₂(ℝ)` subalgebra. -/
def intervalSl2BVAction {n : ℕ} (P : Interval.IntervalPartition n) :
    BVAlgebra ℝ (Fin (n + 1)) (Fin 3 ⊕ Fin n) :=
  bvActionLInfinityModule (sl2Basis ℝ) (twoTermCochainsBasis ℝ (n + 1) n)
    (Interval.cochainD n) 2 (pullbackBrackets intervalSl2Hom P.transferredBrackets)

/-- **§2.5 + §3 BV Master Equation**: for every simplicial partition `P : IntervalPartition n`,
`intervalSl2BVAction P` satisfies `{S^{\mathrm{ind}}, S^{\mathrm{ind}}} = 0`. -/
theorem isClassicalMasterEquation_intervalSl2BVAction {n : ℕ}
    (P : Interval.IntervalPartition n) :
    IsClassicalMasterEquation (intervalSl2BVAction P) := by
  have hinf := isLInfinityModule_pullbackBrackets intervalSl2Hom
    P.isLInfinityModule_transferredBrackets
  have hvan : ∀ p ≥ 2, pullbackBrackets intervalSl2Hom P.transferredBrackets p = 0 :=
    fun p hp ↦ AlternatingMap.ext fun x ↦ by
      simp only [pullbackBrackets_apply, P.transferredBrackets_eq_zero_of_two_le hp, zero_apply]
  let deg : Fin (n + 1) ⊕ Fin n → ℤ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hbM : ∀ u : Fin (n + 1) ⊕ Fin n,
      twoTermCochainsBasis ℝ (n + 1) n u ∈ Interval.cochainsGrading n (deg u) := by
    rintro (i | j)
    · change twoTermCochainsBasis ℝ (n + 1) n (.inl i) ∈ Submodule.prod ⊤ ⊥
      simp only [Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and]
      ext k; simp [twoTermCochainsBasis, Module.Basis.ofEquivFun]
    · change twoTermCochainsBasis ℝ (n + 1) n (.inr j) ∈ Submodule.prod ⊥ ⊤
      simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, and_true]
      ext k; simp [twoTermCochainsBasis, Module.Basis.ofEquivFun]
  have hdeg : ∀ u : Fin (n + 1) ⊕ Fin n,
      (Even (deg u) ↔ ∃ i₀ : Fin (n + 1), u = .inl i₀) ∧
        (Odd (deg u) ↔ ∃ i₁ : Fin n, u = .inr i₁) := by
    rintro (i | j) <;> simp [deg]
  exact (isClassicalMasterEquation_bvActionLInfinityModule_iff_of_vanish (sl2Basis ℝ)
    (twoTermCochainsBasis ℝ (n + 1) n) deg hbM hdeg hinf.d_mem
    (fun p _ _ x _ hm ↦ hinf.bracket_mem p x hm) hvan).mpr hinf

/-- On `IntervalPartition.lagrange 2`, the `sl₂(ℝ)` quadratic $L_\infty$-module bracket `T₂` is
nonzero. -/
theorem intervalSl2_bracket_one_ne_zero :
    pullbackBrackets intervalSl2Hom
      (Interval.IntervalPartition.lagrange 2 (by decide)).transferredBrackets 1 ≠ 0 := by
  intro h0
  let fneg := LieAlgebra.SpecialLinear.single (n := Fin 2) (R := ℝ) 1 0 (by decide) (-1)
  let epos := LieAlgebra.SpecialLinear.single (n := Fin 2) (R := ℝ) 0 1 (by decide) 1
  have hf : intervalSl2Hom fneg = Interval.basisVF 0 := by
    ext t; simp [intervalSl2Hom, fneg, Interval.basisVF_apply]
  have he : intervalSl2Hom epos = Interval.basisVF 2 := by
    ext t; simp [intervalSl2Hom, epos, Interval.basisVF_apply]
  have hval := congrArg (fun c : Interval.Cochains 2 ↦ c.1 1)
    (LinearMap.congr_fun (DFunLike.congr_fun h0 ![fneg, epos])
      (0, fun j ↦ if j = 0 then 1 else 0))
  have htup : (fun k : Fin 2 ↦ intervalSl2Hom (![fneg, epos] k)) =
      ![Interval.basisVF 0, Interval.basisVF 2] := by
    ext k; fin_cases k <;> simp [hf, he]
  simp only [pullbackBrackets_apply, htup, zero_apply, LinearMap.zero_apply,
    Prod.fst_zero, Pi.zero_apply] at hval
  rw [Interval.lagrange2_transferredBracket_one_nonvanishing_witness] at hval
  exact one_ne_zero hval

/-! ### 3. Section 4 instantiation: $\mathfrak{sl}_2(\mathbb{C})$ on circle cochains -/

/-- Möbius `sl₂(ℂ)` Lie homomorphism into `Circle.CircleVectorField` spanning
`{v_{-1}, v_0, v_1}` via `E ↦ v₁`, `F ↦ v_{-1}`, `H ↦ -2 i v₀`. -/
def circleSl2Hom :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Circle.CircleVectorField where
  toFun A :=
    A.1 1 0 • Circle.wittGen (-1) + ((A.1 1 1 - A.1 0 0) * Complex.I) • Circle.wittGen 0 +
      A.1 0 1 • Circle.wittGen 1
  map_add' A B := by
    apply Circle.CircleVectorField.ext; funext t; simp; ring
  map_smul' c A := by
    apply Circle.CircleVectorField.ext; funext t; simp; ring
  map_lie' {A B} := by
    have hm10 : ⁅Circle.wittGen (-1), Circle.wittGen 0⁆ = Complex.I • Circle.wittGen (-1) := by
      rw [Circle.lie_wittGen]; simp
    have h0m1 : ⁅Circle.wittGen 0, Circle.wittGen (-1)⁆ = (-Complex.I) • Circle.wittGen (-1) := by
      rw [Circle.lie_wittGen]; simp
    have hm11 : ⁅Circle.wittGen (-1), Circle.wittGen 1⁆ =
        (2 * Complex.I) • Circle.wittGen 0 := by
      rw [Circle.lie_wittGen]
      congr 1; norm_num; ring
    have h1m1 : ⁅Circle.wittGen 1, Circle.wittGen (-1)⁆ =
        (-(2 * Complex.I)) • Circle.wittGen 0 := by
      rw [Circle.lie_wittGen]
      congr 1; norm_num; ring
    have h01 : ⁅Circle.wittGen 0, Circle.wittGen 1⁆ = Complex.I • Circle.wittGen 1 := by
      rw [Circle.lie_wittGen]; simp
    have h10 : ⁅Circle.wittGen 1, Circle.wittGen 0⁆ = (-Complex.I) • Circle.wittGen 1 := by
      rw [Circle.lie_wittGen]; simp
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
      hm10, h0m1, hm11, h1m1, h01, h10, smul_smul]
    apply Circle.CircleVectorField.ext; funext t
    simp only [LieAlgebra.SpecialLinear.sl_bracket, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Circle.CircleVectorField.add_apply,
      Circle.CircleVectorField.smul_apply]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Induced BV master action over `ℂ` on `Circle.Cochains n` for the Möbius `sl₂(ℂ)` subalgebra. -/
def circleSl2BVAction {n : ℕ} [NeZero n] (P : Circle.CirclePartition n) :
    BVAlgebra ℂ (Fin n) (Fin 3 ⊕ Fin n) :=
  bvActionLInfinityModule (sl2Basis ℂ) (twoTermCochainsBasis ℂ n n)
    (Circle.cochainD n) 2 (pullbackBrackets circleSl2Hom (Circle.transferredBrackets P))

/-- **§2.5 + §4 BV Master Equation**: for every smooth periodic partition `P : CirclePartition n`
(`n ≥ 1`), `circleSl2BVAction P` satisfies `{S^{\mathrm{ind}}, S^{\mathrm{ind}}} = 0`. -/
theorem isClassicalMasterEquation_circleSl2BVAction {n : ℕ} [NeZero n]
    (P : Circle.CirclePartition n) :
    IsClassicalMasterEquation (circleSl2BVAction P) := by
  have hinf := isLInfinityModule_pullbackBrackets circleSl2Hom
    (Circle.isLInfinityModule_transferredBrackets P)
  have hvan : ∀ p ≥ 2,
      pullbackBrackets circleSl2Hom (Circle.transferredBrackets P) p = 0 :=
    fun p hp ↦ AlternatingMap.ext fun x ↦ by
      simp only [pullbackBrackets_apply, Circle.transferredBrackets_eq_zero_of_two_le P hp,
        zero_apply]
  let deg : Fin n ⊕ Fin n → ℤ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hbM : ∀ u : Fin n ⊕ Fin n,
      twoTermCochainsBasis ℂ n n u ∈ Circle.cochainsGrading n (deg u) := by
    rintro (i | j)
    · change twoTermCochainsBasis ℂ n n (.inl i) ∈ Submodule.prod ⊤ ⊥
      simp only [Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and]
      ext k; simp [twoTermCochainsBasis, Module.Basis.ofEquivFun]
    · change twoTermCochainsBasis ℂ n n (.inr j) ∈ Submodule.prod ⊥ ⊤
      simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, and_true]
      ext k; simp [twoTermCochainsBasis, Module.Basis.ofEquivFun]
  have hdeg : ∀ u : Fin n ⊕ Fin n,
      (Even (deg u) ↔ ∃ i₀ : Fin n, u = .inl i₀) ∧
        (Odd (deg u) ↔ ∃ i₁ : Fin n, u = .inr i₁) := by
    rintro (i | j) <;> simp [deg]
  exact (isClassicalMasterEquation_bvActionLInfinityModule_iff_of_vanish (sl2Basis ℂ)
    (twoTermCochainsBasis ℂ n n) deg hbM hdeg hinf.d_mem
    (fun p _ _ x _ hm ↦ hinf.bracket_mem p x hm) hvan).mpr hinf

/-- On `CirclePartition.trigTwo`, both the unary (`p = 0`) and quadratic (`p = 1`) `sl₂(ℂ)`
transferred brackets are nonzero. -/
theorem circleSl2_brackets_ne_zero :
    pullbackBrackets circleSl2Hom (Circle.transferredBrackets Circle.CirclePartition.trigTwo) 0 ≠ 0
      ∧ pullbackBrackets circleSl2Hom
          (Circle.transferredBrackets Circle.CirclePartition.trigTwo) 1 ≠ 0 := by
  let P := Circle.CirclePartition.trigTwo
  obtain ⟨ht1, ht2⟩ := Circle.trigTwo_t1_t2_nonzero_witness
  let h01 := LieAlgebra.SpecialLinear.singleSubSingle (n := Fin 2) (R := ℂ) 0 1 (Complex.I / 2)
  let e01 := LieAlgebra.SpecialLinear.single (n := Fin 2) (R := ℂ) 0 1 (by decide) 1
  have hh0 : circleSl2Hom h01 = Circle.wittGen 0 := by
    apply Circle.CircleVectorField.ext; funext t
    simp [circleSl2Hom, h01]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have he1 : circleSl2Hom e01 = Circle.wittGen 1 := by
    apply Circle.CircleVectorField.ext; funext t
    simp [circleSl2Hom, e01]
  refine ⟨fun hz0 ↦ ht1 ?_, fun hz1 ↦ ht2 ?_⟩
  · have h := DFunLike.congr_fun hz0 ![h01]
    have htup : (fun k : Fin 1 ↦ circleSl2Hom (![h01] k)) = ![Circle.wittGen 0] :=
      funext fun k ↦ by fin_cases k; exact hh0
    rw [pullbackBrackets_apply, htup, Circle.transferredBrackets_zero_eq, zero_apply] at h
    exact h
  · have h := DFunLike.congr_fun hz1 ![h01, e01]
    have htup : (fun k : Fin 2 ↦ circleSl2Hom (![h01, e01] k)) =
        ![Circle.wittGen 0, Circle.wittGen 1] :=
      funext fun k ↦ by fin_cases k <;> [exact hh0; exact he1]
    rw [pullbackBrackets_apply, htup, Circle.transferredBrackets_one_eq, zero_apply] at h
    exact h

/-! ### 4. Section 5 instantiation: $\mathfrak{sl}_3(\mathbb{R})$ on Whitney square cochains -/

/-- Standard `8`-element basis of `sl₃(ℝ)`. -/
def sl3Basis : Module.Basis (Fin 8) ℝ (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :=
  Module.Basis.ofEquivFun
    { toFun A := ![A.1 0 1, A.1 0 2, A.1 1 0, A.1 1 2, A.1 2 0, A.1 2 1, A.1 0 0, A.1 1 1]
      invFun f :=
        ⟨Matrix.of ![![f 6, f 0, f 1], ![f 2, f 7, f 3], ![f 4, f 5, -f 6 - f 7]],
          LinearMap.mem_ker.mpr (by simp [Matrix.trace, Fin.sum_univ_three, Matrix.of_apply])⟩
      map_add' _ _ := by ext i; fin_cases i <;> simp
      map_smul' _ _ := by ext i; fin_cases i <;> simp
      left_inv A := by
        have htr : A.1 0 0 + A.1 1 1 + A.1 2 2 = 0 := by
          simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using LinearMap.mem_ker.mp A.2
        ext i j
        fin_cases i <;> fin_cases j <;>
          first | rfl | (change -A.1 0 0 - A.1 1 1 = A.1 2 2; linarith)
      right_inv f := by ext i; fin_cases i <;> rfl }

/-- Homogeneous basis of `Square.SquareCochains` with even degrees `0, 2` indexed by
`Fin 4 ⊕ Unit` and odd degree `1` indexed by `Fin 4`. -/
def squareCochainsBasis :
    Module.Basis ((Fin 4 ⊕ Unit) ⊕ Fin 4) ℝ Square.SquareCochains :=
  Module.Basis.ofEquivFun
    { toFun c := Sum.elim (Sum.elim c.1 (fun _ ↦ c.2.2)) c.2.1
      invFun f := (f ∘ Sum.inl ∘ Sum.inl, f ∘ Sum.inr, f (.inl (.inr ())))
      map_add' _ _ := by ext ((_ | _) | _) <;> rfl
      map_smul' _ _ := by ext ((_ | _) | _) <;> rfl
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv f := by ext ((_ | _) | _) <;> rfl }

/-- Induced BV master action on `Square.SquareCochains` for the projective `sl₃(ℝ)` diffeomorphism
subalgebra (`Square.projectiveSl3Hom`). -/
def squareSl3BVAction : BVAlgebra ℝ (Fin 4 ⊕ Unit) (Fin 8 ⊕ Fin 4) :=
  bvActionLInfinityModule sl3Basis squareCochainsBasis Square.squareCochainD 3
    (pullbackBrackets Square.projectiveSl3Hom Square.transferredBrackets)

/-- **§2.5 + §5 BV Master Equation**: the projective `sl₃(ℝ)` induced BV action `squareSl3BVAction`
on Whitney cochains of `[0, 1]²` satisfies `{S^{\mathrm{ind}}, S^{\mathrm{ind}}} = 0`. -/
theorem isClassicalMasterEquation_squareSl3BVAction :
    IsClassicalMasterEquation squareSl3BVAction := by
  have hinf := isLInfinityModule_pullbackBrackets Square.projectiveSl3Hom
    Square.isLInfinityModule_transferredBrackets
  have hvan : ∀ p ≥ 3,
      pullbackBrackets Square.projectiveSl3Hom Square.transferredBrackets p = 0 :=
    fun p hp ↦ AlternatingMap.ext fun x ↦ by
      simp only [pullbackBrackets_apply, Square.transferredBrackets_eq_zero_of_three_le hp,
        zero_apply]
  let deg : (Fin 4 ⊕ Unit) ⊕ Fin 4 → ℤ :=
    Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 2)) (fun _ ↦ 1)
  have hbM : ∀ u : (Fin 4 ⊕ Unit) ⊕ Fin 4,
      squareCochainsBasis u ∈ Square.squareCochainsGrading (deg u) := by
    rintro ((i | u) | j)
    · change squareCochainsBasis (.inl (.inl i)) ∈ Submodule.prod ⊤ (Submodule.prod ⊥ ⊥)
      simp only [Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and]
      refine ⟨?_, ?_⟩
      · ext k; simp [squareCochainsBasis, Module.Basis.ofEquivFun]
      · simp [squareCochainsBasis, Module.Basis.ofEquivFun]
    · change squareCochainsBasis (.inl (.inr u)) ∈ Submodule.prod ⊥ (Submodule.prod ⊥ ⊤)
      simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, and_true]
      refine ⟨?_, ?_⟩ <;> (ext k; simp [squareCochainsBasis, Module.Basis.ofEquivFun])
    · change squareCochainsBasis (.inr j) ∈ Submodule.prod ⊥ (Submodule.prod ⊤ ⊥)
      simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, true_and]
      refine ⟨?_, ?_⟩
      · ext k; simp [squareCochainsBasis, Module.Basis.ofEquivFun]
      · simp [squareCochainsBasis, Module.Basis.ofEquivFun]
  have hdeg : ∀ u : (Fin 4 ⊕ Unit) ⊕ Fin 4,
      (Even (deg u) ↔ ∃ i₀ : Fin 4 ⊕ Unit, u = .inl i₀) ∧
        (Odd (deg u) ↔ ∃ i₁ : Fin 4, u = .inr i₁) := by
    rintro ((i | _) | j) <;> simp [deg]
  exact (isClassicalMasterEquation_bvActionLInfinityModule_iff_of_vanish sl3Basis
    squareCochainsBasis deg hbM hdeg hinf.d_mem
    (fun p _ _ x _ hm ↦ hinf.bracket_mem p x hm) hvan).mpr hinf

/-- Even after restricting to the `8`-dimensional projective Lie subalgebra `sl₃(ℝ)` of
`SquareVectorField`, the `3`-ary (`p = 2`) homotopy-transferred bracket is nonzero (`= 3 / 4` on
`(-e₀₂, -e₁₂, e₂₀)` at `(0, 0, 1)` and vertex `0`). -/
theorem squareSl3_cubic_bracket_ne_zero :
    pullbackBrackets Square.projectiveSl3Hom Square.transferredBrackets 2 ≠ 0 := by
  intro h0
  let g0 := LieAlgebra.SpecialLinear.single (n := Fin 3) (R := ℝ) 0 2 (by decide) (-1)
  let g1 := LieAlgebra.SpecialLinear.single (n := Fin 3) (R := ℝ) 1 2 (by decide) (-1)
  let g2 := LieAlgebra.SpecialLinear.single (n := Fin 3) (R := ℝ) 2 0 (by decide) 1
  have hsl3 : ∀ A : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ,
      Square.projectiveSl3Hom A =
        (-A.1 0 2) • Square.monomialVecX 0 0 + (A.1 2 2 - A.1 0 0) • Square.monomialVecX 1 0 +
          (-A.1 0 1) • Square.monomialVecX 0 1 + A.1 2 0 • Square.monomialVecX 2 0 +
          A.1 2 1 • Square.monomialVecX 1 1 + (-A.1 1 2) • Square.monomialVecY 0 0 +
          (-A.1 1 0) • Square.monomialVecY 1 0 + (A.1 2 2 - A.1 1 1) • Square.monomialVecY 0 1 +
          A.1 2 0 • Square.monomialVecY 1 1 + A.1 2 1 • Square.monomialVecY 0 2 :=
    fun _ ↦ rfl
  have hg0 : Square.projectiveSl3Hom g0 = Square.monomialVecX 0 0 := by
    rw [hsl3]; simp [g0]
  have hg1 : Square.projectiveSl3Hom g1 = Square.monomialVecY 0 0 := by
    rw [hsl3]; simp [g1]
  have hg2 : Square.projectiveSl3Hom g2 =
      Square.monomialVecX 2 0 + Square.monomialVecY 1 1 :=
    Square.projectiveSl3_witness.2.1
  let V0 := Square.monomialVecX 0 0
  let V1 := Square.monomialVecY 0 0
  let V2 := Square.monomialVecX 2 0
  let W2 := Square.monomialVecY 1 1
  have hdiv2 : Square.lieDeriv2 W2 Square.gammaForm =
      (1 / 2 : ℝ) • Square.lieDeriv2 V2 Square.gammaForm := by
    ext q
    rw [Square.form2Coeff_smul, Square.form2Coeff_lieDeriv2_gammaForm,
      Square.form2Coeff_lieDeriv2_gammaForm]
    have hdV2 : Square.divVec V2 q = 2 * q.1 := by
      have hx : HasFDerivAt (fun r : ℝ × ℝ ↦ r.1 ^ 2)
          ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
        simpa [smul_eq_mul] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).pow 2
      have hx' : Square.vecX V2 = fun r : ℝ × ℝ ↦ r.1 ^ 2 := funext fun r ↦ by simp [V2]
      have hy' : Square.vecY V2 = fun _ : ℝ × ℝ ↦ 0 := funext fun r ↦ by simp [V2]
      rw [Square.divVec_def, hx', hy', hx.fderiv]; simp
    have hdW2 : Square.divVec W2 q = q.1 := by
      have hy : HasFDerivAt (fun r : ℝ × ℝ ↦ r.1 * r.2)
          (q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + q.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).mul hasFDerivAt_snd
        convert h using 1
        refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp; ring
      have hx' : Square.vecX W2 = fun _ : ℝ × ℝ ↦ 0 := funext fun r ↦ by simp [W2]
      have hy' : Square.vecY W2 = fun r : ℝ × ℝ ↦ r.1 * r.2 := funext fun r ↦ by simp [W2]
      rw [Square.divVec_def, hx', hy', hy.fderiv]; simp
    rw [hdV2, hdW2]; simp
  have hdiv0 : Square.lieDeriv2 V0 Square.gammaForm = 0 := by
    ext q
    have hx' : Square.vecX V0 = fun _ : ℝ × ℝ ↦ 1 := funext fun r ↦ by simp [V0]
    have hy' : Square.vecY V0 = fun _ : ℝ × ℝ ↦ 0 := funext fun r ↦ by simp [V0]
    rw [Square.form2Coeff_lieDeriv2_gammaForm, Square.divVec_def, hx', hy']; simp
  have hdiv1 : Square.lieDeriv2 V1 Square.gammaForm = 0 := by
    ext q
    have hx' : Square.vecX V1 = fun _ : ℝ × ℝ ↦ 0 := funext fun r ↦ by simp [V1]
    have hy' : Square.vecY V1 = fun _ : ℝ × ℝ ↦ 1 := funext fun r ↦ by simp [V1]
    rw [Square.form2Coeff_lieDeriv2_gammaForm, Square.divVec_def, hx', hy']; simp
  have hscale : Square.transferredBrackets 2 ![V0, V1, W2] ((0, 0, 1) : Square.SquareCochains) =
      (1 / 2 : ℝ) • Square.transferredBrackets 2 ![V0, V1, V2] (0, 0, 1) := by
    let c := Square.squareContraction.toLinearContraction
    have hincl : c.incl ((0, 0, 1) : Square.SquareCochains) = (0, 0, Square.gammaForm) := by
      change Square.inclZ ((0, 0, 1) : Square.SquareCochains) = (0, 0, Square.gammaForm)
      rw [Square.inclZ_apply]
      exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    change homotopyTransferBracket c Square.lieDerivSquareHom 2 ![V0, V1, W2] (0, 0, 1) =
      (1 / 2 : ℝ) • homotopyTransferBracket c Square.lieDerivSquareHom 2 ![V0, V1, V2] (0, 0, 1)
    simp only [homotopyTransferBracket_apply, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [LinearMap.smul_apply]
    rw [Units.smul_def, Units.smul_def, smul_comm (1 / 2 : ℝ) (Equiv.Perm.sign σ : ℤ)]
    congr 1
    simp only [LinearMap.comp_apply, hincl, htOp_succ, htOp_zero, Function.comp_apply,
      Square.lieDerivSquareHom_apply]
    by_cases hσ2 : σ 2 = 2
    · have h0ne2 : σ 0 ≠ 2 := fun h ↦ absurd (σ.injective (h.trans hσ2.symm)) (by decide)
      have h1ne2 : σ 1 ≠ 2 := fun h ↦ absurd (σ.injective (h.trans hσ2.symm)) (by decide)
      have harg0 : ![V0, V1, W2] (σ 0) = ![V0, V1, V2] (σ 0) := by
        generalize h : σ 0 = k; fin_cases k
        · rfl
        · rfl
        · exact absurd h h0ne2
      have harg1 : Fin.tail (![V0, V1, W2] ∘ ⇑σ) 0 = Fin.tail (![V0, V1, V2] ∘ ⇑σ) 0 := by
        change ![V0, V1, W2] (σ 1) = ![V0, V1, V2] (σ 1)
        generalize h : σ 1 = k; fin_cases k
        · rfl
        · rfl
        · exact absurd h h1ne2
      have harg2W : Fin.tail (Fin.tail (![V0, V1, W2] ∘ ⇑σ)) 0 = W2 := by
        change ![V0, V1, W2] (σ 2) = W2; rw [hσ2]; rfl
      have harg2V : Fin.tail (Fin.tail (![V0, V1, V2] ∘ ⇑σ)) 0 = V2 := by
        change ![V0, V1, V2] (σ 2) = V2; rw [hσ2]; rfl
      have hlW : Square.lieDerivSquare W2 (0, 0, Square.gammaForm) =
          (1 / 2 : ℝ) • Square.lieDerivSquare V2 (0, 0, Square.gammaForm) := by
        simp [Square.lieDerivSquare_apply, hdiv2]
      rw [harg0, harg1, harg2W, harg2V, hlW, map_smul, map_smul, map_smul, map_smul, map_smul]
    · have hkill : ∀ U : Square.SquareVectorField,
          Square.lieDerivSquare (![V0, V1, U] (σ 2)) (0, 0, Square.gammaForm) = 0 := fun U ↦ by
        generalize h : σ 2 = k; fin_cases k
        · simp [Square.lieDerivSquare_apply, hdiv0]
        · simp [Square.lieDerivSquare_apply, hdiv1]
        · exact absurd h hσ2
      have htlW : Fin.tail (Fin.tail (![V0, V1, W2] ∘ ⇑σ)) 0 = ![V0, V1, W2] (σ 2) := rfl
      have htlV : Fin.tail (Fin.tail (![V0, V1, V2] ∘ ⇑σ)) 0 = ![V0, V1, V2] (σ 2) := rfl
      simp only [htlW, htlV, hkill W2, hkill V2, map_zero, smul_zero]
  have htup : (fun k : Fin 3 ↦ Square.projectiveSl3Hom (![g0, g1, g2] k)) =
      Function.update ![V0, V1, V2] 2 (V2 + W2) := by
    funext k; fin_cases k <;> simp [hg0, hg1, hg2, V0, V1, V2, W2]
  have hv := congrArg (fun c : Square.SquareCochains ↦ c.1 0)
    (LinearMap.congr_fun (DFunLike.congr_fun h0 ![g0, g1, g2]) (0, 0, 1))
  have hupd1 : Function.update ![V0, V1, V2] 2 V2 = ![V0, V1, V2] := by
    funext k; fin_cases k <;> rfl
  have hupd2 : Function.update ![V0, V1, V2] 2 W2 = ![V0, V1, W2] := by
    funext k; fin_cases k <;> rfl
  simp only [pullbackBrackets_apply, htup, AlternatingMap.map_update_add, LinearMap.add_apply,
    hupd1, hupd2, hscale, zero_apply, LinearMap.zero_apply, Prod.fst_add,
    Prod.fst_zero, Pi.add_apply, Pi.zero_apply] at hv
  have hw : (Square.transferredBrackets 2 ![V0, V1, V2] (0, 0, 1)).1 0 = 1 / 2 :=
    Square.cubic_transferredBracket_two_nonvanishing_witness
  change (Square.transferredBrackets 2 ![V0, V1, V2] (0, 0, 1)).1 0 +
    (1 / 2 : ℝ) * (Square.transferredBrackets 2 ![V0, V1, V2] (0, 0, 1)).1 0 = 0 at hv
  rw [hw] at hv
  norm_num at hv

end PullbackAndCochainExamples

end Papers.arxiv_2406_17922.BVTransfer

end
