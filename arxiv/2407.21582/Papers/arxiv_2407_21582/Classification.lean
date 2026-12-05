module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma, Sushil Singla, "Non-linear
   classification of finite-dimensional simple $C^*$-algebras", arXiv:2407.21582,
   https://arxiv.org/abs/2407.21582. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21582.PenultimateExtensions
public import PaperLib.Analysis.CStarAlgebra.Real.FiniteDimensional
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.TFAE

/-!
# Non-Linear Classification of Finite-Dimensional Simple $C^*$-Algebras (Section 2)

This module formalizes all results of **Section 2** (**Theorem 2.1**, **Example 2.2**, and
**Corollary 2.3**) of Bojan Kuzma and Sushil Singla, *Non-linear classification of
finite-dimensional simple $C^*$-algebras* (`arXiv:2407.21582`), proved under standard Lean axioms:

- **Complex finite-dimensional simple $C^*$-algebra Wedderburn–Artin**
  (`exists_isometric_starAlgEquiv_matrix_complex_of_isSimpleRing`): every simple finite-dimensional
  unital complex $C^*$-algebra `A` is isometrically `ℂ`-`⋆`-isomorphic to `Matrix (Fin n) (Fin n) ℂ`
  (`n ≥ 1`) equipped with the `ℓ²` operator norm.
- **Theorem 2.1 (`\label{thm:simple}`, `main.tex:184-196`)**:
  - `theorem_2_1_real`: complete graphological classification of simple finite-dimensional real
    $C^*$-algebras `A` (`dim Γ(A) > 1`) across `Γ₀`, `Γ`, and `Γ̂₀` into cases (i) `M_n(ℂ)`,
    (ii) `M_n(ℍ)`, and (iii) `M_n(ℝ)`.
  - `theorem_2_1_complex`: complete graphological classification of simple finite-dimensional
    complex $C^*$-algebras `A` (`dim Γ(A) > 1`) across `Γ₀`, `Γ`, and `Γ̂₀` into case (iv) `M_n(ℂ)`
    (with cases (i)–(iii) ruled out graphologically).
- **Example 2.2 (`main.tex:199-206`)**:
  - `example_2_2_orthogonality_m1`: in `M_1(𝕜)`, `X ⊥_BJ Y ↔ X = 0 ∨ Y = 0`.
  - `example_2_2_spatial`, `example_2_2_projective`, `example_2_2_reduced`: explicit canonical
    graph models (continuum looped-center star, loopless `K_1`, and 2-vertex `K_2` with one loop)
    and digraph isomorphisms `Γ₀(M_1(ℝ)) ≃ Γ₀(M_1(ℂ))`, `Γ(M_1(ℝ)) ≃ Γ(M_1(ℂ))`, and
    `Γ̂₀(M_1(ℝ)) ≃ Γ̂₀(M_1(ℂ))`.
- **Corollary 2.3 (`main.tex:210-218`)**:
  - `corollary_2_3_real` and `corollary_2_3_complex`: 4-way `List.TFAE` between `Γ₀`-isomorphism,
    `Γ`-isomorphism, `Γ̂₀`-isomorphism, and isometric `⋆`-isomorphism of simple $C^*$-algebras,
    assuming `[FiniteDimensional]` only on `A₁`.
  - `corollary_2_3_not_iso_real_complex`: cross-field impossibility of `Γ₀`-, `Γ`-, or
    `Γ̂₀`-isomorphism between a simple real $C^*$-algebra and a simple complex $C^*$-algebra when
    either has finite dimension `> 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21582

open scoped ComplexConjugate LinearAlgebra.Projectivization Matrix Quaternion

/-! ### Section 1: Isometric Wedderburn–Artin for Simple Complex $C^*$-Algebras -/

section ComplexSimpleWedderburn

private lemma center_matrix_entries {R : Type*} [Ring R] {n : ℕ} [NeZero n]
    {Z : Matrix (Fin n) (Fin n) R} (hcomm : ∀ M : Matrix (Fin n) (Fin n) R, Z * M = M * Z) :
    (∀ i j : Fin n, i ≠ j → Z i j = 0) ∧
    (∀ i : Fin n, Z i i = Z 0 0) ∧
    (∀ r : R, Z 0 0 * r = r * Z 0 0) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun r ↦ ?_⟩
  · let E : Matrix (Fin n) (Fin n) R := Matrix.of fun a b ↦ if a = j ∧ b = j then 1 else 0
    have h := congrFun (congrFun (hcomm E) i) j
    have hL : (Z * E) i j = Z i j := by
      simp only [E, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hR : (E * Z) i j = 0 := by
      simp only [E, Matrix.mul_apply, Matrix.of_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hij]
    rwa [hL, hR] at h
  · let E : Matrix (Fin n) (Fin n) R := Matrix.of fun a b ↦ if a = 0 ∧ b = i then 1 else 0
    have h := congrFun (congrFun (hcomm E) 0) i
    have hL : (Z * E) 0 i = Z 0 0 := by
      simp only [E, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [hk0]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have hR : (E * Z) 0 i = Z i i := by
      simp only [E, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact ((hL.symm.trans h).trans hR).symm
  · let E : Matrix (Fin n) (Fin n) R := Matrix.of fun a b ↦ if a = 0 ∧ b = 0 then r else 0
    have h := congrFun (congrFun (hcomm E) 0) 0
    have hL : (Z * E) 0 0 = Z 0 0 * r := by
      simp only [E, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [hk0]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have hR : (E * Z) 0 0 = r * Z 0 0 := by
      simp only [E, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [hk0]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    rwa [hL, hR] at h

private def conjMatrixStarAlgEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun M := M.map (starRingEnd ℂ)
  invFun M := M.map (starRingEnd ℂ)
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp
  map_mul' M N := by ext i j; simp [Matrix.mul_apply]
  map_add' M N := by ext i j; simp
  map_smul' r M := by ext i j; simp [Complex.real_smul]
  map_star' M := by
    ext i j
    change starRingEnd ℂ (star M i j) = (star (M.map (starRingEnd ℂ))) i j
    simp [Matrix.star_apply]

/-- **Isometric Wedderburn–Artin classification of simple finite-dimensional complex
$C^*$-algebras**: every simple finite-dimensional unital complex $C^*$-algebra `A` is isometrically
`ℂ`-`⋆`-isomorphic to `Matrix (Fin n) (Fin n) ℂ` (`n ≥ 1`) equipped with the `ℓ²` operator norm. -/
theorem exists_isometric_starAlgEquiv_matrix_complex_of_isSimpleRing
    {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [IsSimpleRing A] :
    ∃ (n : ℕ) (_ : NeZero n),
      open scoped Matrix.Norms.L2Operator in
        ∃ φ : A ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ, Isometry φ := by
  let : CStarAlgebra.RealCStarAlgebra A := CStarAlgebra.RealCStarAlgebra.ofCStarAlgebra A
  have : FiniteDimensional ℝ A := .trans ℝ ℂ A
  obtain ⟨n, hn, hclass⟩ :=
    CStarAlgebra.RealCStarAlgebra.exists_starAlgEquiv_matrix_of_isSimpleRing (A := A)
  let iA : A := algebraMap ℂ A Complex.I
  have hiA_sq : iA * iA = -1 := by
    dsimp [iA]; rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hiA_comm : ∀ x : A, iA * x = x * iA := fun x ↦ Algebra.commutes Complex.I x
  rcases hclass with hR | hC | hH
  · -- Impossible: `M_n(ℝ)` has no central square root of `-1`
    exfalso
    obtain ⟨ψ⟩ := hR
    let J := ψ iA
    have hJc : ∀ M : Matrix (Fin n) (Fin n) ℝ, J * M = M * J := fun M ↦ by
      obtain ⟨x, hx⟩ := ψ.surjective M
      have hx' : ψ x = M := hx
      rw [← hx']; dsimp [J]; rw [← map_mul, ← map_mul, hiA_comm x]
    obtain ⟨hoff, _, _⟩ := center_matrix_entries hJc
    have hJ_sq : J * J = -1 := by dsimp [J]; rw [← map_mul, hiA_sq, map_neg, map_one]
    have h00 := congrFun (congrFun hJ_sq 0) 0
    rw [Matrix.mul_apply, Finset.sum_eq_single 0] at h00
    · simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
      nlinarith [mul_self_nonneg (J 0 0)]
    · intro k _ hk0; rw [hoff 0 k hk0.symm, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  · -- `M_n(ℂ)`: promote `ψ` (or `conjMatrixStarAlgEquiv.comp ψ`) to `A ≃⋆ₐ[ℂ] M_n(ℂ)`
    obtain ⟨ψ⟩ := hC
    refine ⟨n, hn, ?_⟩
    open scoped Matrix.Norms.L2Operator in
    let J := ψ iA
    have hJc : ∀ M : Matrix (Fin n) (Fin n) ℂ, J * M = M * J := fun M ↦ by
      obtain ⟨x, hx⟩ := ψ.surjective M
      have hx' : ψ x = M := hx
      rw [← hx']; dsimp [J]; rw [← map_mul, ← map_mul, hiA_comm x]
    obtain ⟨hoff, hdiag, _⟩ := center_matrix_entries hJc
    have hJ_smul : J = J 0 0 • 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [hdiag a]
      · simp [hoff a b hab, hab]
    have hJ_sq : J * J = -1 := by dsimp [J]; rw [← map_mul, hiA_sq, map_neg, map_one]
    have h00 : J 0 0 * J 0 0 = -1 := by
      have h := congrFun (congrFun hJ_sq 0) 0
      rw [hJ_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at h
      simpa using h
    have hroot : J 0 0 = Complex.I ∨ J 0 0 = -Complex.I := by
      have hprod : (J 0 0 - Complex.I) * (J 0 0 + Complex.I) = 0 := by
        calc (J 0 0 - Complex.I) * (J 0 0 + Complex.I)
            = J 0 0 * J 0 0 - Complex.I * Complex.I := by ring
          _ = 0 := by rw [h00, Complex.I_mul_I]; ring
      rcases mul_eq_zero.mp hprod with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    have hex_ψ' : ∃ ψ' : A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ, ψ' iA = Complex.I • 1 := by
      rcases hroot with hpos | hneg
      · exact ⟨ψ, by rw [← hpos]; exact hJ_smul⟩
      · refine ⟨ψ.trans (conjMatrixStarAlgEquiv n), ?_⟩
        change (conjMatrixStarAlgEquiv n) J = Complex.I • 1
        rw [hJ_smul, hneg]
        ext a b
        by_cases hab : a = b <;> simp [conjMatrixStarAlgEquiv, hab]
    obtain ⟨ψ', hψ'_I⟩ := hex_ψ'
    let φ : A ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      { ψ' with
        map_smul' := fun z x ↦ by
          change ψ' (z • x) = z • ψ' x
          have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
          have hz_x : z • x = z.re • x + z.im • (iA * x) := by
            conv_lhs => rw [hz]
            rw [add_smul, mul_smul, Algebra.smul_def Complex.I x]
            rfl
          rw [hz_x, map_add, map_smul, map_smul, map_mul, hψ'_I]
          ext a b
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.one_mul,
            Complex.real_smul, smul_eq_mul]
          conv_rhs => rw [hz]
          ring }
    exact ⟨φ, CStarAlgebra.complex_isometry_of_starAlgEquiv_of_finiteDimensional φ⟩
  · -- Impossible: `M_n(ℍ[ℝ])` has center `ℝ • 1`, so no central square root of `-1`
    exfalso
    obtain ⟨ψ⟩ := hH
    let J := ψ iA
    have hJc : ∀ M : Matrix (Fin n) (Fin n) ℍ[ℝ], J * M = M * J := fun M ↦ by
      obtain ⟨x, hx⟩ := ψ.surjective M
      have hx' : ψ x = M := hx
      rw [← hx']; dsimp [J]; rw [← map_mul, ← map_mul, hiA_comm x]
    obtain ⟨hoff, _, hcenter⟩ := center_matrix_entries hJc
    let q : ℍ[ℝ] := J 0 0
    have hqi := hcenter ⟨0, 1, 0, 0⟩
    have hqj := hcenter ⟨0, 0, 1, 0⟩
    have himK : q.imK = 0 := by
      have := congrArg QuaternionAlgebra.imJ hqi; simp at this; linarith
    have himJ : q.imJ = 0 := by
      have := congrArg QuaternionAlgebra.imK hqi; simp at this; linarith
    have himI : q.imI = 0 := by
      have := congrArg QuaternionAlgebra.imK hqj; simp at this; linarith
    have hq_re : q = (q.re : ℍ[ℝ]) := by ext <;> simp [himI, himJ, himK]
    have hJ_sq : J * J = -1 := by dsimp [J]; rw [← map_mul, hiA_sq, map_neg, map_one]
    have h00 := congrFun (congrFun hJ_sq 0) 0
    rw [Matrix.mul_apply, Finset.sum_eq_single 0] at h00
    · change q * q = -1 at h00
      rw [hq_re, ← Quaternion.coe_mul] at h00
      have hre := congrArg QuaternionAlgebra.re h00
      simp at hre
      nlinarith [mul_self_nonneg q.re]
    · intro k _ hk0; rw [hoff 0 k hk0.symm, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Bundled `ℂ`-linear isometric equivalence `A ≃ₗᵢ[ℂ] B` from a `ℂ`-`⋆`-equiv
between finite-dimensional complex $C^*$-algebras. -/
@[expose]
def complexStarAlgEquivToLinearIsometryEquiv {A B : Type*}
    [CStarAlgebra A] [CStarAlgebra B] [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (φ : A ≃⋆ₐ[ℂ] B) : A ≃ₗᵢ[ℂ] B where
  toLinearEquiv := φ.toAlgEquiv.toLinearEquiv
  norm_map' x := by
    simpa [dist_zero_right] using
      (CStarAlgebra.complex_isometry_of_starAlgEquiv_of_finiteDimensional φ).dist_eq x 0

end ComplexSimpleWedderburn

/-! ### Section 2: Arithmetic & Digraph Transport Helpers for Theorem 2.1 -/

section Theorem21Helpers

private theorem not_isSquare_two_mul_sq {n : ℕ} (hn : n ≠ 0) : ¬ IsSquare (2 * n ^ 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨k, hk⟩
    have h2k2 : 2 ∣ k ^ 2 := ⟨n ^ 2, by ring_nf; linarith⟩
    obtain ⟨m, rfl⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2k2
    have hn2 : 2 ∣ n ^ 2 := ⟨m ^ 2, by ring_nf at hk ⊢; linarith⟩
    obtain ⟨l, rfl⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hn2
    have hl0 : l ≠ 0 := fun h0 ↦ hn (by simp [h0])
    have hl_lt : l < 2 * l := by omega
    exact ih l hl_lt hl0 ⟨m, by ring_nf at hk ⊢; linarith⟩

/-- Digraph-level penultimate extension set `{X^⊥ | ¬ D.Adj X X ∧ v^⊥ ⊂ X^⊥}` at a vertex `v`. -/
@[expose]
def penultimateOutNeighborExtensions {V : Type*} (D : Digraph V) (v : V) : Set (Set V) :=
  {T : Set V | ∃ x : V, ¬ D.Adj x x ∧ D.outNeighborSet v ⊂ D.outNeighborSet x ∧
    T = D.outNeighborSet x}

theorem mem_penultimateOutNeighborExtensions_iff {V : Type*} {D : Digraph V} {v : V}
    {T : Set V} :
    T ∈ penultimateOutNeighborExtensions D v ↔
      ∃ x : V, ¬ D.Adj x x ∧ D.outNeighborSet v ⊂ D.outNeighborSet x ∧
        T = D.outNeighborSet x := by
  exact Iff.rfl

private lemma image_ssubset_image {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {s t : Set α} (h : s ⊂ t) : f '' s ⊂ f '' t :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨Set.image_mono h.subset, fun hEq ↦ h.ne ((Set.image_eq_image hf).mp hEq)⟩

private theorem penultimateOutNeighborExtensions_iso_equiv {V W : Type*}
    {D₁ : Digraph V} {D₂ : Digraph W} (ψ : D₁.Iso D₂) (v : V) :
    penultimateOutNeighborExtensions D₂ (ψ v) =
      (fun S : Set V ↦ ψ '' S) '' penultimateOutNeighborExtensions D₁ v := by
  have hss_iff : ∀ a b : V,
      D₂.outNeighborSet (ψ a) ⊂ D₂.outNeighborSet (ψ b) ↔
        D₁.outNeighborSet a ⊂ D₁.outNeighborSet b := fun a b ↦ by
    rw [← ψ.image_outNeighborSet, ← ψ.image_outNeighborSet]
    exact ⟨fun h ↦ Set.ssubset_iff_subset_ne.mpr
        ⟨(Set.image_subset_image_iff ψ.injective).mp h.subset,
          fun hEq ↦ h.ne (congrArg _ hEq)⟩,
      fun h ↦ image_ssubset_image ψ.injective h⟩
  ext T
  simp only [mem_penultimateOutNeighborExtensions_iff, Set.mem_image]
  constructor
  · rintro ⟨y, hyloop, hss, rfl⟩
    let x : V := ψ.symm y
    have hxy : ψ x = y := ψ.apply_symm_apply y
    rw [← hxy] at hyloop hss ⊢
    exact ⟨D₁.outNeighborSet x,
      ⟨x, ψ.map_rel_iff.not.mp hyloop, (hss_iff v x).mp hss, rfl⟩,
      ψ.image_outNeighborSet x⟩
  · rintro ⟨_, ⟨x, hxloop, hss, rfl⟩, rfl⟩
    exact ⟨ψ x, ψ.map_rel_iff.not.mpr hxloop, (hss_iff v x).mpr hss, ψ.image_outNeighborSet x⟩

private theorem penultimateOutNeighborExtensions_finite_ncard_iff {V W : Type*}
    {D₁ : Digraph V} {D₂ : Digraph W} (ψ : D₁.Iso D₂) (v : V) (k : ℕ) :
    ((penultimateOutNeighborExtensions D₁ v).Finite ∧
        (penultimateOutNeighborExtensions D₁ v).ncard = k) ↔
      ((penultimateOutNeighborExtensions D₂ (ψ v)).Finite ∧
        (penultimateOutNeighborExtensions D₂ (ψ v)).ncard = k) := by
  have hinj : Function.Injective (fun S : Set V ↦ ψ '' S) :=
    fun _ _ h ↦ (Set.image_eq_image ψ.injective).mp h
  rw [penultimateOutNeighborExtensions_iso_equiv ψ v,
    Set.finite_image_iff hinj.injOn, Set.ncard_image_of_injective _ hinj]

private theorem penultimateOutNeighborExtensions_infinite_iff {V W : Type*}
    {D₁ : Digraph V} {D₂ : Digraph W} (ψ : D₁.Iso D₂) (v : V) :
    (penultimateOutNeighborExtensions D₁ v).Infinite ↔
      (penultimateOutNeighborExtensions D₂ (ψ v)).Infinite := by
  simp only [Set.Infinite, not_iff_not]
  have hinj : Function.Injective (fun S : Set V ↦ ψ '' S) :=
    fun _ _ h ↦ (Set.image_eq_image ψ.injective).mp h
  rw [penultimateOutNeighborExtensions_iso_equiv ψ v, Set.finite_image_iff hinj.injOn]

private theorem transport_maximal_chains {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (ψ : D₁.Iso D₂) {n : ℕ}
    (hext₂ : ∀ {C₀ : Set W}, D₂.IsOrthoChain C₀ → ∃ C, C₀ ⊆ C ∧ D₂.IsMaximalOrthoChain C)
    (hcard₂ : ∀ {C : Set W}, D₂.IsMaximalOrthoChain C → C.Finite ∧ C.ncard = n) :
    (∃ C : Set V, D₁.IsMaximalOrthoChain C) ∧
    (∀ {C : Set V}, D₁.IsMaximalOrthoChain C → C.Finite ∧ C.ncard = n) := by
  refine ⟨?_, fun {C} hC ↦ ?_⟩
  · obtain ⟨C₂, _, hC₂⟩ := hext₂ (Digraph.isOrthoChain_empty D₂)
    refine ⟨ψ.symm '' C₂, (Digraph.Iso.isMaximalOrthoChain_image ψ.symm).mpr hC₂⟩
  · have hC₂ : D₂.IsMaximalOrthoChain (ψ '' C) :=
      (Digraph.Iso.isMaximalOrthoChain_image ψ).mpr hC
    obtain ⟨hfin₂, hnc₂⟩ := hcard₂ hC₂
    exact ⟨(Set.finite_image_iff ψ.injective.injOn).mp hfin₂,
      (Set.ncard_image_of_injective C ψ.injective).symm.trans hnc₂⟩

end Theorem21Helpers

/-! ### Section 3: Theorem 2.1 (`\label{thm:simple}`, `main.tex:184-196`) -/

section Theorem21

/-- **Theorem 2.1 for simple finite-dimensional real $C^*$-algebras** (`\label{thm:simple}`,
`main.tex:184-196`):
1. Every maximal ortho-chain in `Γ₀(A)`, `Γ(A)`, and `Γ̂₀(A)` has the same finite length `n ≥ 1`
   (and maximal ortho-chains exist in all three digraphs).
2. When `dim Γ(A) > 1` (with `d = finrank ℝ A` so `(orthoDim : ℕ∞) = d`):
   - **(i)** `¬ IsSquare d` holds iff `A` is isometrically `ℝ`-`⋆`-isomorphic to `M_n(ℂ)`
     (`d = 2n²`).
   - **(ii)** `4 ∣ d ∧ n = Nat.sqrt d / 2` holds iff `A` is isometrically `ℝ`-`⋆`-isomorphic to
     `M_n(ℍ)` (`d = 4n²`).
   - **(iii)** `d = n ^ 2` (and for every maximal loopless chain `(f 0, ..., f (n - 1))` in each of
     `Γ₀(A)`, `Γ(A)`, `Γ̂₀(A)`, `penultimateOutNeighborExtensions` has cardinality `2`) holds iff
     `A` is isometrically `ℝ`-`⋆`-isomorphic to `M_n(ℝ)` (`n ≥ 2`). -/
theorem theorem_2_1_real {A : Type*} [CStarAlgebra.RealCStarAlgebra A] [FiniteDimensional ℝ A]
    [IsSimpleRing A] :
    ∃ (n : ℕ) (hn : NeZero n),
      -- Common finite maximal chain length `n` across `Γ₀`, `Γ`, `Γ̂₀`:
      (∃ C, (NormedSpace.spatialOrthoDigraph ℝ A).IsMaximalOrthoChain C) ∧
      (∀ C, (NormedSpace.spatialOrthoDigraph ℝ A).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) ∧
      (∃ C, (NormedSpace.projectiveOrthoDigraph ℝ A).IsMaximalOrthoChain C) ∧
      (∀ C, (NormedSpace.projectiveOrthoDigraph ℝ A).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) ∧
      (∃ C, (NormedSpace.reducedOrthoDigraph ℝ A).IsMaximalOrthoChain C) ∧
      (∀ C, (NormedSpace.reducedOrthoDigraph ℝ A).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) ∧
      -- Classification when `dim Γ(A) > 1`:
      (∀ _hgt : (1 : ℕ∞) < (NormedSpace.spatialOrthoDigraph ℝ A).orthoDim,
        let d := Module.finrank ℝ A
        ((¬ IsSquare d) ↔
          (open scoped Matrix.Norms.L2Operator in
            ∃ φ : A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ, Isometry φ)) ∧
        ((4 ∣ d ∧ n = Nat.sqrt d / 2) ↔
          (open scoped Matrix.Norms.QuatL2Operator in
            ∃ φ : A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℍ[ℝ], Isometry φ)) ∧
        ((d = n ^ 2 ∧ 2 ≤ n ∧
          (∀ (f : Fin n → A), (∀ i, f i ≠ 0) →
            (∀ i j, i < j →
              (NormedSpace.spatialOrthoDigraph ℝ A).outNeighborSet (f i) ⊂
                (NormedSpace.spatialOrthoDigraph ℝ A).outNeighborSet (f j)) →
            (penultimateOutNeighborExtensions (NormedSpace.spatialOrthoDigraph ℝ A)
              (f ⟨n - 2, Nat.sub_lt hn.pos (by decide)⟩)).Finite ∧
            (penultimateOutNeighborExtensions (NormedSpace.spatialOrthoDigraph ℝ A)
              (f ⟨n - 2, Nat.sub_lt hn.pos (by decide)⟩)).ncard = 2) ∧
          (∀ (f : Fin n → ℙ ℝ A),
            (∀ i j, i < j →
              (NormedSpace.projectiveOrthoDigraph ℝ A).outNeighborSet (f i) ⊂
                (NormedSpace.projectiveOrthoDigraph ℝ A).outNeighborSet (f j)) →
            (penultimateOutNeighborExtensions (NormedSpace.projectiveOrthoDigraph ℝ A)
              (f ⟨n - 2, Nat.sub_lt hn.pos (by decide)⟩)).Finite ∧
            (penultimateOutNeighborExtensions (NormedSpace.projectiveOrthoDigraph ℝ A)
              (f ⟨n - 2, Nat.sub_lt hn.pos (by decide)⟩)).ncard = 2) ∧
          (∀ (f : Fin n → (NormedSpace.spatialOrthoDigraph ℝ A).TwinClass),
            (∀ i, ¬ (NormedSpace.reducedOrthoDigraph ℝ A).Adj (f i) (f i)) →
            (∀ i j, i < j →
              (NormedSpace.reducedOrthoDigraph ℝ A).outNeighborSet (f i) ⊂
                (NormedSpace.reducedOrthoDigraph ℝ A).outNeighborSet (f j)) →
            (penultimateOutNeighborExtensions (NormedSpace.reducedOrthoDigraph ℝ A)
              (f ⟨n - 2, Nat.sub_lt hn.pos (by decide)⟩)).Finite ∧
            (penultimateOutNeighborExtensions (NormedSpace.reducedOrthoDigraph ℝ A)
              (f ⟨n - 2, Nat.sub_lt hn.pos (by decide)⟩)).ncard = 2)) ↔
          (open scoped Matrix.Norms.L2Operator in
            ∃ φ : A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ, Isometry φ)) ∧
        -- Exhaustiveness over `ℝ`: one of (i), (ii), (iii) holds!
        ((¬ IsSquare d) ∨ (4 ∣ d ∧ n = Nat.sqrt d / 2) ∨ d = n ^ 2)) := by
  obtain ⟨n, hn, hclass⟩ :=
    CStarAlgebra.RealCStarAlgebra.exists_isometric_starAlgEquiv_matrix_of_isSimpleRing (A := A)
  have hn_pos : 0 < n := NeZero.pos n
  have hdim_eq : (NormedSpace.spatialOrthoDigraph ℝ A).orthoDim = (Module.finrank ℝ A : ℕ∞) :=
    NormedSpace.finiteDimensional_orthoDim_spatial_eq_finrank
  rcases hclass with hR | hC | hH
  · -- Model `(M_n(ℝ), ℝ)`:
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨φ, hφ_iso⟩ := hR
    let e : A ≃ₗᵢ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      CStarAlgebra.starAlgEquivToLinearIsometryEquiv φ
    have hfinrank : Module.finrank ℝ A = n ^ 2 := by
      rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
        Module.finrank_self, mul_one, sq]
    obtain ⟨hex_sp, hcard_sp⟩ := transport_maximal_chains e.toSpatialOrthoDigraphIso
      (corollary_3_6_rclike (𝕜 := ℝ) n).1 (corollary_3_6_rclike (𝕜 := ℝ) n).2.1
    obtain ⟨hex_pr, hcard_pr⟩ := transport_maximal_chains e.toProjectiveOrthoDigraphIso
      (exists_maximalOrthoChain_projective_and_reduced_rclike (𝕜 := ℝ) n).1
      (corollary_3_6_rclike (𝕜 := ℝ) n).2.2.1
    obtain ⟨hex_rd, hcard_rd⟩ := transport_maximal_chains e.toReducedOrthoDigraphIso
      (exists_maximalOrthoChain_projective_and_reduced_rclike (𝕜 := ℝ) n).2
      (corollary_3_6_rclike (𝕜 := ℝ) n).2.2.2
    refine ⟨n, hn, hex_sp, fun C hC ↦ hcard_sp hC, hex_pr, fun C hC ↦ hcard_pr hC,
      hex_rd, fun C hC ↦ hcard_rd hC, fun hgt ↦ ?_⟩
    rw [hdim_eq, hfinrank] at hgt
    have hd_gt1 : 1 < n ^ 2 := by exact_mod_cast hgt
    have hn2 : 2 ≤ n := by nlinarith
    have hsq_d : IsSquare (Module.finrank ℝ A) := ⟨n, by rw [hfinrank, sq]⟩
    have hnot_ii : ¬ (4 ∣ Module.finrank ℝ A ∧ n = Nat.sqrt (Module.finrank ℝ A) / 2) := by
      rintro ⟨_, hnsq⟩
      rw [hfinrank, sq, Nat.sqrt_eq] at hnsq
      omega
    have hnot_C : ¬ (∃ ψ : A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ, Isometry ψ) := by
      rintro ⟨ψ, _⟩
      have hfr2 : Module.finrank ℝ A = 2 * n ^ 2 := by
        rw [ψ.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
          Complex.finrank_real_complex]; ring
      nlinarith [hfinrank]
    have hnot_H : ¬ (open scoped Matrix.Norms.QuatL2Operator in
        ∃ ψ : A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℍ[ℝ], Isometry ψ) := by
      open scoped Matrix.Norms.QuatL2Operator in
      rintro ⟨ψ, _⟩
      have hq : Module.finrank ℝ ℍ[ℝ] = 4 := by
        simpa using Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq
      have hfr4 : Module.finrank ℝ A = 4 * n ^ 2 := by
        rw [ψ.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, hq]
        ring
      nlinarith [hfinrank]
    have hiii_holds :
        Module.finrank ℝ A = n ^ 2 ∧ 2 ≤ n ∧
          (∀ (f : Fin n → A), (∀ i, f i ≠ 0) →
            (∀ i j, i < j →
              (NormedSpace.spatialOrthoDigraph ℝ A).outNeighborSet (f i) ⊂
                (NormedSpace.spatialOrthoDigraph ℝ A).outNeighborSet (f j)) →
            (penultimateOutNeighborExtensions (NormedSpace.spatialOrthoDigraph ℝ A)
              (f ⟨n - 2, by omega⟩)).Finite ∧
            (penultimateOutNeighborExtensions (NormedSpace.spatialOrthoDigraph ℝ A)
              (f ⟨n - 2, by omega⟩)).ncard = 2) ∧
          (∀ (f : Fin n → ℙ ℝ A),
            (∀ i j, i < j →
              (NormedSpace.projectiveOrthoDigraph ℝ A).outNeighborSet (f i) ⊂
                (NormedSpace.projectiveOrthoDigraph ℝ A).outNeighborSet (f j)) →
            (penultimateOutNeighborExtensions (NormedSpace.projectiveOrthoDigraph ℝ A)
              (f ⟨n - 2, by omega⟩)).Finite ∧
            (penultimateOutNeighborExtensions (NormedSpace.projectiveOrthoDigraph ℝ A)
              (f ⟨n - 2, by omega⟩)).ncard = 2) ∧
          (∀ (f : Fin n → (NormedSpace.spatialOrthoDigraph ℝ A).TwinClass),
            (∀ i, ¬ (NormedSpace.reducedOrthoDigraph ℝ A).Adj (f i) (f i)) →
            (∀ i j, i < j →
              (NormedSpace.reducedOrthoDigraph ℝ A).outNeighborSet (f i) ⊂
                (NormedSpace.reducedOrthoDigraph ℝ A).outNeighborSet (f j)) →
            (penultimateOutNeighborExtensions (NormedSpace.reducedOrthoDigraph ℝ A)
              (f ⟨n - 2, by omega⟩)).Finite ∧
            (penultimateOutNeighborExtensions (NormedSpace.reducedOrthoDigraph ℝ A)
              (f ⟨n - 2, by omega⟩)).ncard = 2) := by
      have hpen := penultimate_extensions_real_ncard_eq_two hn2
      refine ⟨hfinrank, hn2, fun f hf hmono ↦ ?_, fun f hmono ↦ ?_, fun f hfloop hmono ↦ ?_⟩
      · let ψ := e.toSpatialOrthoDigraphIso
        rw [penultimateOutNeighborExtensions_finite_ncard_iff ψ]
        have hg_ne : ∀ i, ψ (f i) ≠ 0 := fun i ↦ by
          dsimp [ψ]
          rw [LinearIsometryEquiv.toSpatialOrthoDigraphIso_apply]
          exact e.map_ne_zero_iff.mpr (hf i)
        have hg_mono : ∀ i j, i < j →
            (NormedSpace.spatialOrthoDigraph ℝ _).outNeighborSet (ψ (f i)) ⊂
              (NormedSpace.spatialOrthoDigraph ℝ _).outNeighborSet (ψ (f j)) := fun i j hij ↦ by
          rw [← ψ.image_outNeighborSet, ← ψ.image_outNeighborSet]
          exact image_ssubset_image ψ.injective (hmono i j hij)
        exact hpen.1 (fun i ↦ ψ (f i)) hg_ne hg_mono
      · let ψ := e.toProjectiveOrthoDigraphIso
        rw [penultimateOutNeighborExtensions_finite_ncard_iff ψ]
        let g : Fin n → ℙ ℝ (Matrix (Fin n) (Fin n) ℝ) := fun i ↦ ψ (f i)
        have hg_mono : ∀ i j, i < j →
            (NormedSpace.projectiveOrthoDigraph ℝ _).outNeighborSet (g i) ⊂
              (NormedSpace.projectiveOrthoDigraph ℝ _).outNeighborSet (g j) := fun i j hij ↦ by
          dsimp [g]
          rw [← ψ.image_outNeighborSet, ← ψ.image_outNeighborSet]
          exact image_ssubset_image ψ.injective (hmono i j hij)
        have hg_inj : Function.Injective g := fun i j hij ↦ by
          rcases lt_trichotomy i j with hlt | hEq | hgt
          · exact absurd (congrArg _ hij) (hg_mono i j hlt).ne
          · exact hEq
          · exact absurd (congrArg _ hij.symm) (hg_mono j i hgt).ne
        have hg_chain : (NormedSpace.projectiveOrthoDigraph ℝ _).IsOrthoChain (Set.range g) := by
          rw [Digraph.isOrthoChain_range_iff hg_inj]
          refine ⟨fun i ↦ NormedSpace.projectiveOrthoDigraph_adj_self _, fun i j hij ↦ ?_⟩
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact Or.inl (hg_mono i j hlt)
          · exact Or.inr (hg_mono j i hgt)
        obtain ⟨C, hsub, hC_max⟩ :=
          (exists_maximalOrthoChain_projective_and_reduced_rclike (𝕜 := ℝ) n).1 hg_chain
        obtain ⟨hC_fin, hC_nc⟩ := (corollary_3_6_rclike (𝕜 := ℝ) n).2.2.1 hC_max
        have hEq_C : Set.range g = C :=
          Set.eq_of_subset_of_ncard_le hsub
            (by rw [hC_nc, Set.ncard_range_of_injective hg_inj, Nat.card_fin]) hC_fin
        have hC_max' : (NormedSpace.projectiveOrthoDigraph ℝ _).IsMaximalOrthoChain
            (Set.range g) := hEq_C.symm ▸ hC_max
        have hnc_g : (Set.range g).ncard = n := hEq_C.symm ▸ hC_nc
        let g' : Fin (Set.range g).ncard → ℙ ℝ (Matrix (Fin n) (Fin n) ℝ) :=
          fun i ↦ g (finCongr hnc_g i)
        have hg'_range : Set.range g' = Set.range g := by
          ext p; simp [g', (finCongr hnc_g).surjective.exists]
        have hg'_mono : ∀ i j, i < j →
            (NormedSpace.projectiveOrthoDigraph ℝ _).outNeighborSet (g' i) ⊂
              (NormedSpace.projectiveOrthoDigraph ℝ _).outNeighborSet (g' j) :=
          fun i j hij ↦ hg_mono _ _ (by simpa using hij)
        have hres := hpen.2.1 (Set.range g) hC_max' g' hg'_range hg'_mono
        have hidx : ∀ hp, g' ⟨(Set.range g).ncard - 2, hp⟩ =
            ψ (f ⟨n - 2, Nat.sub_lt hn.pos (by decide)⟩) := fun _ ↦ by
          change g (finCongr hnc_g _) = g _; congr 1; ext; simp [hnc_g]
        dsimp only [penultimateOutNeighborExtensions] at hres ⊢
        rw [hidx] at hres
        exact hres
      · let ψ := e.toReducedOrthoDigraphIso
        rw [penultimateOutNeighborExtensions_finite_ncard_iff ψ]
        let g : Fin n → (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℝ)).TwinClass :=
          fun i ↦ ψ (f i)
        have hg_loop : ∀ i, ¬ (NormedSpace.reducedOrthoDigraph ℝ _).Adj (g i) (g i) :=
          fun i ↦ ψ.map_rel_iff.not.mpr (hfloop i)
        have hg_mono : ∀ i j, i < j →
            (NormedSpace.reducedOrthoDigraph ℝ _).outNeighborSet (g i) ⊂
              (NormedSpace.reducedOrthoDigraph ℝ _).outNeighborSet (g j) := fun i j hij ↦ by
          dsimp [g]
          rw [← ψ.image_outNeighborSet, ← ψ.image_outNeighborSet]
          exact image_ssubset_image ψ.injective (hmono i j hij)
        have hg_inj : Function.Injective g := fun i j hij ↦ by
          rcases lt_trichotomy i j with hlt | hEq | hgt
          · exact absurd (congrArg _ hij) (hg_mono i j hlt).ne
          · exact hEq
          · exact absurd (congrArg _ hij.symm) (hg_mono j i hgt).ne
        have hg_chain : (NormedSpace.reducedOrthoDigraph ℝ _).IsOrthoChain (Set.range g) := by
          rw [Digraph.isOrthoChain_range_iff hg_inj]
          refine ⟨hg_loop, fun i j hij ↦ ?_⟩
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact Or.inl (hg_mono i j hlt)
          · exact Or.inr (hg_mono j i hgt)
        obtain ⟨C, hsub, hC_max⟩ :=
          (exists_maximalOrthoChain_projective_and_reduced_rclike (𝕜 := ℝ) n).2 hg_chain
        obtain ⟨hC_fin, hC_nc⟩ := (corollary_3_6_rclike (𝕜 := ℝ) n).2.2.2 hC_max
        have hEq_C : Set.range g = C :=
          Set.eq_of_subset_of_ncard_le hsub
            (by rw [hC_nc, Set.ncard_range_of_injective hg_inj, Nat.card_fin]) hC_fin
        have hC_max' : (NormedSpace.reducedOrthoDigraph ℝ _).IsMaximalOrthoChain
            (Set.range g) := hEq_C.symm ▸ hC_max
        have hnc_g : (Set.range g).ncard = n := hEq_C.symm ▸ hC_nc
        let g' : Fin (Set.range g).ncard → _ := fun i ↦ g (finCongr hnc_g i)
        have hg'_range : Set.range g' = Set.range g := by
          ext q; simp [g', (finCongr hnc_g).surjective.exists]
        have hg'_mono : ∀ i j, i < j →
            (NormedSpace.reducedOrthoDigraph ℝ _).outNeighborSet (g' i) ⊂
              (NormedSpace.reducedOrthoDigraph ℝ _).outNeighborSet (g' j) :=
          fun i j hij ↦ hg_mono _ _ (by simpa using hij)
        have hres := hpen.2.2 (Set.range g) hC_max' g' hg'_range hg'_mono
        have hidx : ∀ hp, g' ⟨(Set.range g).ncard - 2, hp⟩ =
            ψ (f ⟨n - 2, Nat.sub_lt hn.pos (by decide)⟩) := fun _ ↦ by
          change g (finCongr hnc_g _) = g _; congr 1; ext; simp [hnc_g]
        dsimp only [penultimateOutNeighborExtensions] at hres ⊢
        rw [hidx] at hres
        exact hres
    exact ⟨⟨fun h ↦ absurd hsq_d h, fun h ↦ absurd h hnot_C⟩,
      ⟨fun h ↦ absurd h hnot_ii, fun h ↦ absurd h hnot_H⟩,
      ⟨fun _ ↦ ⟨φ, hφ_iso⟩, fun _ ↦ hiii_holds⟩,
      Or.inr (Or.inr hfinrank)⟩
  · -- Model `(M_n(ℂ), ℝ)`:
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨φ, hφ_iso⟩ := hC
    let e : A ≃ₗᵢ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      CStarAlgebra.starAlgEquivToLinearIsometryEquiv φ
    have hfinrank : Module.finrank ℝ A = 2 * n ^ 2 := by
      rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
        Complex.finrank_real_complex]; ring
    obtain ⟨hex_sp, hcard_sp⟩ := transport_maximal_chains e.toSpatialOrthoDigraphIso
      (corollary_3_6_complex_real n).1 (corollary_3_6_complex_real n).2.1
    obtain ⟨hex_pr, hcard_pr⟩ := transport_maximal_chains e.toProjectiveOrthoDigraphIso
      (exists_maximalOrthoChain_projective_and_reduced_complex_real n).1
      (corollary_3_6_complex_real n).2.2.1
    obtain ⟨hex_rd, hcard_rd⟩ := transport_maximal_chains e.toReducedOrthoDigraphIso
      (exists_maximalOrthoChain_projective_and_reduced_complex_real n).2
      (corollary_3_6_complex_real n).2.2.2
    refine ⟨n, hn, hex_sp, fun C hC ↦ hcard_sp hC, hex_pr, fun C hC ↦ hcard_pr hC,
      hex_rd, fun C hC ↦ hcard_rd hC, fun _ ↦ ?_⟩
    have hnot_sq : ¬ IsSquare (Module.finrank ℝ A) := hfinrank ▸ not_isSquare_two_mul_sq hn.out
    have hnot_ii : ¬ (4 ∣ Module.finrank ℝ A ∧ n = Nat.sqrt (Module.finrank ℝ A) / 2) := by
      rintro ⟨_, hnsq⟩
      have hlt : 2 * n ^ 2 < (2 * n) ^ 2 := by nlinarith [hn_pos]
      have hsqrt_lt : Nat.sqrt (2 * n ^ 2) < 2 * n := Nat.sqrt_lt'.mpr (by ring_nf at hlt ⊢; omega)
      rw [hfinrank] at hnsq
      omega
    have hnot_dn2 : Module.finrank ℝ A ≠ n ^ 2 := by nlinarith [hfinrank, hn_pos]
    have hnot_R : ¬ (∃ ψ : A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ, Isometry ψ) := by
      rintro ⟨ψ, _⟩
      have hfr1 : Module.finrank ℝ A = n ^ 2 := by
        rw [ψ.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
          Module.finrank_self, mul_one, sq]
      nlinarith [hfinrank, hn_pos]
    have hnot_H : ¬ (open scoped Matrix.Norms.QuatL2Operator in
        ∃ ψ : A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℍ[ℝ], Isometry ψ) := by
      open scoped Matrix.Norms.QuatL2Operator in
      rintro ⟨ψ, _⟩
      have hq : Module.finrank ℝ ℍ[ℝ] = 4 := by
        simpa using Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq
      have hfr4 : Module.finrank ℝ A = 4 * n ^ 2 := by
        rw [ψ.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, hq]
        ring
      nlinarith [hfinrank, hn_pos]
    exact ⟨⟨fun _ ↦ ⟨φ, hφ_iso⟩, fun _ ↦ hnot_sq⟩,
      ⟨fun h ↦ absurd h hnot_ii, fun h ↦ absurd h hnot_H⟩,
      ⟨fun h ↦ absurd h.1 hnot_dn2, fun h ↦ absurd h hnot_R⟩,
      Or.inl hnot_sq⟩
  · -- Model `(M_n(ℍ), ℝ)`:
    open scoped Matrix.Norms.QuatL2Operator in
    obtain ⟨φ, hφ_iso⟩ := hH
    let e : A ≃ₗᵢ[ℝ] Matrix (Fin n) (Fin n) ℍ[ℝ] :=
      CStarAlgebra.starAlgEquivToLinearIsometryEquiv φ
    have hq : Module.finrank ℝ ℍ[ℝ] = 4 := by
      simpa using Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq
    have hfinrank : Module.finrank ℝ A = 4 * n ^ 2 := by
      rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, hq]; ring
    obtain ⟨hex_sp, hcard_sp⟩ := transport_maximal_chains e.toSpatialOrthoDigraphIso
      (corollary_3_6_quat n).1 (corollary_3_6_quat n).2.1
    obtain ⟨hex_pr, hcard_pr⟩ := transport_maximal_chains e.toProjectiveOrthoDigraphIso
      (exists_maximalOrthoChain_projective_and_reduced_quat n).1 (corollary_3_6_quat n).2.2.1
    obtain ⟨hex_rd, hcard_rd⟩ := transport_maximal_chains e.toReducedOrthoDigraphIso
      (exists_maximalOrthoChain_projective_and_reduced_quat n).2 (corollary_3_6_quat n).2.2.2
    refine ⟨n, hn, hex_sp, fun C hC ↦ hcard_sp hC, hex_pr, fun C hC ↦ hcard_pr hC,
      hex_rd, fun C hC ↦ hcard_rd hC, fun _ ↦ ?_⟩
    have hsq_d : IsSquare (Module.finrank ℝ A) := ⟨2 * n, by rw [hfinrank]; ring⟩
    have hii_holds : 4 ∣ Module.finrank ℝ A ∧ n = Nat.sqrt (Module.finrank ℝ A) / 2 := by
      refine ⟨⟨n ^ 2, hfinrank⟩, ?_⟩
      have h2n : 4 * n ^ 2 = (2 * n) * (2 * n) := by ring
      rw [hfinrank, h2n, Nat.sqrt_eq]
      omega
    have hnot_dn2 : Module.finrank ℝ A ≠ n ^ 2 := by nlinarith [hfinrank, hn_pos]
    have hnot_C : ¬ (open scoped Matrix.Norms.L2Operator in
        ∃ ψ : A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ, Isometry ψ) := by
      open scoped Matrix.Norms.L2Operator in
      rintro ⟨ψ, _⟩
      have hfr2 : Module.finrank ℝ A = 2 * n ^ 2 := by
        rw [ψ.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
          Complex.finrank_real_complex]; ring
      nlinarith [hfinrank, hn_pos]
    have hnot_R : ¬ (open scoped Matrix.Norms.L2Operator in
        ∃ ψ : A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ, Isometry ψ) := by
      open scoped Matrix.Norms.L2Operator in
      rintro ⟨ψ, _⟩
      have hfr1 : Module.finrank ℝ A = n ^ 2 := by
        rw [ψ.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
          Module.finrank_self, mul_one, sq]
      nlinarith [hfinrank, hn_pos]
    exact ⟨⟨fun h ↦ absurd hsq_d h, fun h ↦ absurd h hnot_C⟩,
      ⟨fun _ ↦ ⟨φ, hφ_iso⟩, fun _ ↦ hii_holds⟩,
      ⟨fun h ↦ absurd h.1 hnot_dn2, fun h ↦ absurd h hnot_R⟩,
      Or.inr (Or.inl hii_holds)⟩

/-- **Theorem 2.1 for simple finite-dimensional complex $C^*$-algebras** (`\label{thm:simple}`,
`main.tex:184-196`, branch (iv)):
1. Every maximal ortho-chain in `Γ₀(A)`, `Γ(A)`, and `Γ̂₀(A)` has the same finite length `n ≥ 1`,
   and `A` is isometrically `ℂ`-`⋆`-isomorphic to `M_n(ℂ)`.
2. When `dim Γ(A) > 1` (`d = finrank ℂ A = n²`, `n ≥ 2`), branches (i), (ii), and (iii) all fail
   (specifically `IsSquare d`, `n ≠ Nat.sqrt d / 2`, and for every maximal loopless chain in each
   of `Γ₀(A)`, `Γ(A)`, `Γ̂₀(A)`, `penultimateOutNeighborExtensions` is infinite). -/
theorem theorem_2_1_complex {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [IsSimpleRing A] :
    ∃ (n : ℕ) (hn : NeZero n),
      (open scoped Matrix.Norms.L2Operator in
        ∃ φ : A ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ, Isometry φ) ∧
      (∃ C, (NormedSpace.spatialOrthoDigraph ℂ A).IsMaximalOrthoChain C) ∧
      (∀ C, (NormedSpace.spatialOrthoDigraph ℂ A).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) ∧
      (∃ C, (NormedSpace.projectiveOrthoDigraph ℂ A).IsMaximalOrthoChain C) ∧
      (∀ C, (NormedSpace.projectiveOrthoDigraph ℂ A).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) ∧
      (∃ C, (NormedSpace.reducedOrthoDigraph ℂ A).IsMaximalOrthoChain C) ∧
      (∀ C, (NormedSpace.reducedOrthoDigraph ℂ A).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) ∧
      (∀ _hgt : (1 : ℕ∞) < (NormedSpace.spatialOrthoDigraph ℂ A).orthoDim,
        let d := Module.finrank ℂ A
        d = n ^ 2 ∧ 2 ≤ n ∧ IsSquare d ∧ ¬ (n = Nat.sqrt d / 2) ∧
          (∀ (f : Fin n → A), (∀ i, f i ≠ 0) →
            (∀ i j, i < j →
              (NormedSpace.spatialOrthoDigraph ℂ A).outNeighborSet (f i) ⊂
                (NormedSpace.spatialOrthoDigraph ℂ A).outNeighborSet (f j)) →
            (penultimateOutNeighborExtensions (NormedSpace.spatialOrthoDigraph ℂ A)
              (f ⟨n - 2, Nat.sub_lt hn.pos (by decide)⟩)).Infinite) ∧
          (∀ (f : Fin n → ℙ ℂ A),
            (∀ i j, i < j →
              (NormedSpace.projectiveOrthoDigraph ℂ A).outNeighborSet (f i) ⊂
                (NormedSpace.projectiveOrthoDigraph ℂ A).outNeighborSet (f j)) →
            (penultimateOutNeighborExtensions (NormedSpace.projectiveOrthoDigraph ℂ A)
              (f ⟨n - 2, Nat.sub_lt hn.pos (by decide)⟩)).Infinite) ∧
          (∀ (f : Fin n → (NormedSpace.spatialOrthoDigraph ℂ A).TwinClass),
            (∀ i, ¬ (NormedSpace.reducedOrthoDigraph ℂ A).Adj (f i) (f i)) →
            (∀ i j, i < j →
              (NormedSpace.reducedOrthoDigraph ℂ A).outNeighborSet (f i) ⊂
                (NormedSpace.reducedOrthoDigraph ℂ A).outNeighborSet (f j)) →
            (penultimateOutNeighborExtensions (NormedSpace.reducedOrthoDigraph ℂ A)
              (f ⟨n - 2, Nat.sub_lt hn.pos (by decide)⟩)).Infinite)) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨n, hn, φ, hφ_iso⟩ :=
    exists_isometric_starAlgEquiv_matrix_complex_of_isSimpleRing (A := A)
  let e : A ≃ₗᵢ[ℂ] Matrix (Fin n) (Fin n) ℂ := complexStarAlgEquivToLinearIsometryEquiv φ
  have hfinrank : Module.finrank ℂ A = n ^ 2 := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, sq]
  obtain ⟨hex_sp, hcard_sp⟩ := transport_maximal_chains e.toSpatialOrthoDigraphIso
    (corollary_3_6_rclike (𝕜 := ℂ) n).1 (corollary_3_6_rclike (𝕜 := ℂ) n).2.1
  obtain ⟨hex_pr, hcard_pr⟩ := transport_maximal_chains e.toProjectiveOrthoDigraphIso
    (exists_maximalOrthoChain_projective_and_reduced_rclike (𝕜 := ℂ) n).1
    (corollary_3_6_rclike (𝕜 := ℂ) n).2.2.1
  obtain ⟨hex_rd, hcard_rd⟩ := transport_maximal_chains e.toReducedOrthoDigraphIso
    (exists_maximalOrthoChain_projective_and_reduced_rclike (𝕜 := ℂ) n).2
    (corollary_3_6_rclike (𝕜 := ℂ) n).2.2.2
  refine ⟨n, hn, ⟨φ, hφ_iso⟩, hex_sp, fun C hC ↦ hcard_sp hC, hex_pr, fun C hC ↦ hcard_pr hC,
    hex_rd, fun C hC ↦ hcard_rd hC, fun hgt ↦ ?_⟩
  rw [NormedSpace.finiteDimensional_orthoDim_spatial_eq_finrank, hfinrank] at hgt
  have hd_gt1 : 1 < n ^ 2 := by exact_mod_cast hgt
  have hn2 : 2 ≤ n := by nlinarith
  have hnot_ii : ¬ (n = Nat.sqrt (Module.finrank ℂ A) / 2) := by
    rw [hfinrank, sq, Nat.sqrt_eq]; omega
  have hinf := remark_4B_complex_infinite hn2
  refine ⟨hfinrank, hn2, ⟨n, by rw [hfinrank, sq]⟩, hnot_ii,
    fun f hf hmono ↦ ?_, fun f hmono ↦ ?_, fun f hfloop hmono ↦ ?_⟩
  · let ψ := e.toSpatialOrthoDigraphIso
    rw [penultimateOutNeighborExtensions_infinite_iff ψ]
    have hg_ne : ∀ i, ψ (f i) ≠ 0 := fun i ↦ by
      dsimp [ψ]
      rw [LinearIsometryEquiv.toSpatialOrthoDigraphIso_apply]
      exact e.map_ne_zero_iff.mpr (hf i)
    have hg_mono : ∀ i j, i < j →
        (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (ψ (f i)) ⊂
          (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (ψ (f j)) := fun i j hij ↦ by
      rw [← ψ.image_outNeighborSet, ← ψ.image_outNeighborSet]
      exact image_ssubset_image ψ.injective (hmono i j hij)
    exact (hinf.1 (fun i ↦ ψ (f i)) hg_ne hg_mono).1
  · let ψ := e.toProjectiveOrthoDigraphIso
    rw [penultimateOutNeighborExtensions_infinite_iff ψ]
    let g : Fin n → ℙ ℂ (Matrix (Fin n) (Fin n) ℂ) := fun i ↦ ψ (f i)
    have hg_mono : ∀ i j, i < j →
        (NormedSpace.projectiveOrthoDigraph ℂ _).outNeighborSet (g i) ⊂
          (NormedSpace.projectiveOrthoDigraph ℂ _).outNeighborSet (g j) := fun i j hij ↦ by
      dsimp [g]
      rw [← ψ.image_outNeighborSet, ← ψ.image_outNeighborSet]
      exact image_ssubset_image ψ.injective (hmono i j hij)
    have hg_inj : Function.Injective g := fun i j hij ↦ by
      rcases lt_trichotomy i j with hlt | hEq | hgt
      · exact absurd (congrArg _ hij) (hg_mono i j hlt).ne
      · exact hEq
      · exact absurd (congrArg _ hij.symm) (hg_mono j i hgt).ne
    have hg_chain : (NormedSpace.projectiveOrthoDigraph ℂ _).IsOrthoChain (Set.range g) := by
      rw [Digraph.isOrthoChain_range_iff hg_inj]
      refine ⟨fun i ↦ NormedSpace.projectiveOrthoDigraph_adj_self _, fun i j hij ↦ ?_⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inl (hg_mono i j hlt)
      · exact Or.inr (hg_mono j i hgt)
    obtain ⟨C, hsub, hC_max⟩ :=
      (exists_maximalOrthoChain_projective_and_reduced_rclike (𝕜 := ℂ) n).1 hg_chain
    obtain ⟨hC_fin, hC_nc⟩ := (corollary_3_6_rclike (𝕜 := ℂ) n).2.2.1 hC_max
    have hEq_C : Set.range g = C :=
      Set.eq_of_subset_of_ncard_le hsub
        (by rw [hC_nc, Set.ncard_range_of_injective hg_inj, Nat.card_fin]) hC_fin
    have hC_max' : (NormedSpace.projectiveOrthoDigraph ℂ _).IsMaximalOrthoChain (Set.range g) :=
      hEq_C.symm ▸ hC_max
    have hnc_g : (Set.range g).ncard = n := hEq_C.symm ▸ hC_nc
    let g' : Fin (Set.range g).ncard → _ := fun i ↦ g (finCongr hnc_g i)
    have hg'_range : Set.range g' = Set.range g := by
      ext p; simp [g', (finCongr hnc_g).surjective.exists]
    have hg'_mono : ∀ i j, i < j →
        (NormedSpace.projectiveOrthoDigraph ℂ _).outNeighborSet (g' i) ⊂
          (NormedSpace.projectiveOrthoDigraph ℂ _).outNeighborSet (g' j) :=
      fun i j hij ↦ hg_mono _ _ (by simpa using hij)
    have hres := (hinf.2.1 (Set.range g) hC_max' g' hg'_range hg'_mono).1
    have hidx : ∀ hp, g' ⟨(Set.range g).ncard - 2, hp⟩ =
        ψ (f ⟨n - 2, Nat.sub_lt hn.pos (by decide)⟩) := fun _ ↦ by
      change g (finCongr hnc_g _) = g _; congr 1; ext; simp [hnc_g]
    dsimp only [penultimateOutNeighborExtensions] at hres ⊢
    rw [hidx] at hres
    exact hres
  · let ψ := e.toReducedOrthoDigraphIso
    rw [penultimateOutNeighborExtensions_infinite_iff ψ]
    let g : Fin n → _ := fun i ↦ ψ (f i)
    have hg_loop : ∀ i, ¬ (NormedSpace.reducedOrthoDigraph ℂ _).Adj (g i) (g i) :=
      fun i ↦ ψ.map_rel_iff.not.mpr (hfloop i)
    have hg_mono : ∀ i j, i < j →
        (NormedSpace.reducedOrthoDigraph ℂ _).outNeighborSet (g i) ⊂
          (NormedSpace.reducedOrthoDigraph ℂ _).outNeighborSet (g j) := fun i j hij ↦ by
      dsimp [g]
      rw [← ψ.image_outNeighborSet, ← ψ.image_outNeighborSet]
      exact image_ssubset_image ψ.injective (hmono i j hij)
    have hg_inj : Function.Injective g := fun i j hij ↦ by
      rcases lt_trichotomy i j with hlt | hEq | hgt
      · exact absurd (congrArg _ hij) (hg_mono i j hlt).ne
      · exact hEq
      · exact absurd (congrArg _ hij.symm) (hg_mono j i hgt).ne
    have hg_chain : (NormedSpace.reducedOrthoDigraph ℂ _).IsOrthoChain (Set.range g) := by
      rw [Digraph.isOrthoChain_range_iff hg_inj]
      refine ⟨hg_loop, fun i j hij ↦ ?_⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inl (hg_mono i j hlt)
      · exact Or.inr (hg_mono j i hgt)
    obtain ⟨C, hsub, hC_max⟩ :=
      (exists_maximalOrthoChain_projective_and_reduced_rclike (𝕜 := ℂ) n).2 hg_chain
    obtain ⟨hC_fin, hC_nc⟩ := (corollary_3_6_rclike (𝕜 := ℂ) n).2.2.2 hC_max
    have hEq_C : Set.range g = C :=
      Set.eq_of_subset_of_ncard_le hsub
        (by rw [hC_nc, Set.ncard_range_of_injective hg_inj, Nat.card_fin]) hC_fin
    have hC_max' : (NormedSpace.reducedOrthoDigraph ℂ _).IsMaximalOrthoChain (Set.range g) :=
      hEq_C.symm ▸ hC_max
    have hnc_g : (Set.range g).ncard = n := hEq_C.symm ▸ hC_nc
    let g' : Fin (Set.range g).ncard → _ := fun i ↦ g (finCongr hnc_g i)
    have hg'_range : Set.range g' = Set.range g := by
      ext q; simp [g', (finCongr hnc_g).surjective.exists]
    have hg'_mono : ∀ i j, i < j →
        (NormedSpace.reducedOrthoDigraph ℂ _).outNeighborSet (g' i) ⊂
          (NormedSpace.reducedOrthoDigraph ℂ _).outNeighborSet (g' j) :=
      fun i j hij ↦ hg_mono _ _ (by simpa using hij)
    have hres := (hinf.2.2 (Set.range g) hC_max' g' hg'_range hg'_mono).1
    have hidx : ∀ hp, g' ⟨(Set.range g).ncard - 2, hp⟩ =
        ψ (f ⟨n - 2, Nat.sub_lt hn.pos (by decide)⟩) := fun _ ↦ by
      change g (finCongr hnc_g _) = g _; congr 1; ext; simp [hnc_g]
    dsimp only [penultimateOutNeighborExtensions] at hres ⊢
    rw [hidx] at hres
    exact hres

/-- Concrete non-vacuity witnesses for all 4 branches (i), (ii), (iii), (iv) of Theorem 2.1 on
`M_1(ℂ)` over `ℝ`, `M_1(ℍ)` over `ℝ`, `M_2(ℝ)` over `ℝ`, and `M_2(ℂ)` over `ℂ`. -/
theorem theorem_2_1_four_branches_nonvacuous :
    (open scoped Matrix.Norms.L2Operator in
      (1 : ℕ∞) < (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin 1) (Fin 1) ℂ)).orthoDim ∧
        ¬ IsSquare (Module.finrank ℝ (Matrix (Fin 1) (Fin 1) ℂ))) ∧
    (open scoped Matrix.Norms.QuatL2Operator in
      (1 : ℕ∞) < (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin 1) (Fin 1) ℍ[ℝ])).orthoDim ∧
        4 ∣ Module.finrank ℝ (Matrix (Fin 1) (Fin 1) ℍ[ℝ]) ∧
        1 = Nat.sqrt (Module.finrank ℝ (Matrix (Fin 1) (Fin 1) ℍ[ℝ])) / 2) ∧
    (open scoped Matrix.Norms.L2Operator in
      (1 : ℕ∞) < (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin 2) (Fin 2) ℝ)).orthoDim ∧
        Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) = 2 ^ 2) ∧
    (open scoped Matrix.Norms.L2Operator in
      (1 : ℕ∞) < (NormedSpace.spatialOrthoDigraph ℂ (Matrix (Fin 2) (Fin 2) ℂ)).orthoDim ∧
        Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) = 2 ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    rw [NormedSpace.finiteDimensional_orthoDim_spatial_eq_finrank]
    have hfr : Module.finrank ℝ (Matrix (Fin 1) (Fin 1) ℂ) = 2 := by
      simp [Module.finrank_matrix, Complex.finrank_real_complex]
    rw [hfr]
    refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk⟩
    have : k ≤ 2 := by nlinarith
    interval_cases k <;> omega
  · open scoped Matrix.Norms.QuatL2Operator in
    rw [NormedSpace.finiteDimensional_orthoDim_spatial_eq_finrank]
    have hq : Module.finrank ℝ ℍ[ℝ] = 4 := by
      simpa using Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq
    have hfr : Module.finrank ℝ (Matrix (Fin 1) (Fin 1) ℍ[ℝ]) = 4 := by
      simp [Module.finrank_matrix, hq]
    rw [hfr]
    exact ⟨by norm_num, dvd_refl 4, by have : 4 = 2 * 2 := rfl; rw [this, Nat.sqrt_eq]⟩
  · open scoped Matrix.Norms.L2Operator in
    rw [NormedSpace.finiteDimensional_orthoDim_spatial_eq_finrank]
    have hfr : Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) = 4 := by simp [Module.finrank_matrix]
    rw [hfr]; exact ⟨by norm_num, by norm_num⟩
  · open scoped Matrix.Norms.L2Operator in
    rw [NormedSpace.finiteDimensional_orthoDim_spatial_eq_finrank]
    have hfr : Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) = 4 := by simp [Module.finrank_matrix]
    rw [hfr]; exact ⟨by norm_num, by norm_num⟩

end Theorem21

/-! ### Section 4: Example 2.2 (`main.tex:199-206`) -/

section Example22

open scoped Matrix.Norms.L2Operator

/-- **Example 2.2 scalar orthogonality** (`main.tex:199-200`): in `M_1(𝕜)` over `[RCLike 𝕜]`,
`X ⊥_BJ Y` holds if and only if `X = 0 ∨ Y = 0`. -/
theorem example_2_2_orthogonality_m1 {𝕜 : Type*} [RCLike 𝕜]
    (X Y : Matrix (Fin 1) (Fin 1) 𝕜) :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 X Y ↔ X = 0 ∨ Y = 0 := by
  refine ⟨fun horth ↦ ?_, fun h ↦ h.elim
    (fun h0 ↦ h0 ▸ NormedSpace.isBirkhoffOrthogonal_zero_left Y)
    (fun h0 ↦ h0 ▸ NormedSpace.isBirkhoffOrthogonal_zero_right X)⟩
  by_contra hne
  push Not at hne
  obtain ⟨hX, hY⟩ := hne
  have hY00 : Y 0 0 ≠ 0 := fun h0 ↦ hY (by ext i j; fin_cases i; fin_cases j; exact h0)
  let c : 𝕜 := -(X 0 0 / Y 0 0)
  have hsum0 : X + c • Y = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [c, div_mul_cancel₀ _ hY00]
  have hle := NormedSpace.isBirkhoffOrthogonal_def.mp horth c
  rw [hsum0, norm_zero] at hle
  exact hX (norm_le_zero_iff.mp hle)

/-- Canonical looped-center star digraph on `ℝ` (`K_{1, 𝔠}` with self-loop at `0`). -/
@[expose]
def continuumLoopedStarDigraph : Digraph ℝ where
  Adj x y := x = 0 ∨ y = 0

/-- Canonical loopless 1-vertex null digraph `K_1` on `Unit`. -/
@[expose]
def singleVertexNullDigraph : Digraph Unit where
  Adj _ _ := False

/-- Canonical 2-vertex `K_2` digraph on `Bool` with self-loop at `false` and loopless `true`. -/
@[expose]
def twoVertexOneLoopDigraph : Digraph Bool where
  Adj a b := a = false ∨ b = false

/-- **Example 2.2(b)** (`main.tex:202`): `Γ(M_1(ℝ))` and `Γ(M_1(ℂ))` are both isomorphic to the
single-vertex loopless null digraph `K_1`, and hence isomorphic to each other. -/
theorem example_2_2_projective :
    Nonempty ((NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin 1) (Fin 1) ℝ)).Iso
      singleVertexNullDigraph) ∧
    Nonempty ((NormedSpace.projectiveOrthoDigraph ℂ (Matrix (Fin 1) (Fin 1) ℂ)).Iso
      singleVertexNullDigraph) ∧
    Nonempty ((NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin 1) (Fin 1) ℝ)).Iso
      (NormedSpace.projectiveOrthoDigraph ℂ (Matrix (Fin 1) (Fin 1) ℂ))) := by
  have hiso : ∀ (𝕜 : Type) [RCLike 𝕜],
      Nonempty ((NormedSpace.projectiveOrthoDigraph 𝕜 (Matrix (Fin 1) (Fin 1) 𝕜)).Iso
        singleVertexNullDigraph) := fun 𝕜 _ ↦ by
    have h1 : (1 : Matrix (Fin 1) (Fin 1) 𝕜) ≠ 0 := one_ne_zero
    let p₀ : ℙ 𝕜 (Matrix (Fin 1) (Fin 1) 𝕜) := Projectivization.mk 𝕜 1 h1
    have hall : ∀ p : ℙ 𝕜 (Matrix (Fin 1) (Fin 1) 𝕜), p = p₀ := fun p ↦ by
      induction p using Projectivization.ind with | h X hX =>
      have hX00 : X 0 0 ≠ 0 := fun h0 ↦ hX (by ext i j; fin_cases i; fin_cases j; exact h0)
      refine (Projectivization.mk_eq_mk_iff' 𝕜 X 1 hX h1).mpr ⟨X 0 0, ?_⟩
      ext i j; fin_cases i; fin_cases j; simp
    refine ⟨{
      toFun := fun _ ↦ ()
      invFun := fun _ ↦ p₀
      left_inv := fun p ↦ (hall p).symm
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        change False ↔ (NormedSpace.projectiveOrthoDigraph 𝕜 _).Adj a b
        rw [hall a, hall b]
        exact ⟨False.elim, NormedSpace.projectiveOrthoDigraph_adj_self p₀⟩ }⟩
  obtain ⟨eR⟩ := hiso ℝ
  obtain ⟨eC⟩ := hiso ℂ
  exact ⟨⟨eR⟩, ⟨eC⟩, ⟨eR.trans eC.symm⟩⟩

/-- **Example 2.2(a)** (`main.tex:201`): `Γ₀(M_1(ℝ))` and `Γ₀(M_1(ℂ))` are both isomorphic to the
looped-center star digraph `continuumLoopedStarDigraph` on continuum many (`#ℝ = 𝔠`) vertices, and
hence isomorphic to each other. -/
theorem example_2_2_spatial :
    Cardinal.mk ℝ = Cardinal.continuum ∧
    Nonempty ((NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin 1) (Fin 1) ℝ)).Iso
      continuumLoopedStarDigraph) ∧
    Nonempty ((NormedSpace.spatialOrthoDigraph ℂ (Matrix (Fin 1) (Fin 1) ℂ)).Iso
      continuumLoopedStarDigraph) ∧
    Nonempty ((NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin 1) (Fin 1) ℝ)).Iso
      (NormedSpace.spatialOrthoDigraph ℂ (Matrix (Fin 1) (Fin 1) ℂ))) := by
  obtain ⟨_, _, ⟨eProj⟩⟩ := example_2_2_projective
  obtain ⟨eSpRC⟩ :=
    NormedSpace.spatialOrthoDigraph_iso_of_projectiveOrthoDigraph_iso_of_rclike eProj
  have eR_star : (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin 1) (Fin 1) ℝ)).Iso
      continuumLoopedStarDigraph :=
    { toFun := fun X ↦ X 0 0
      invFun := fun r ↦ Matrix.of fun _ _ ↦ r
      left_inv := fun X ↦ by ext i j; fin_cases i; fin_cases j; rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {X Y} ↦ by
        change (X 0 0 = 0 ∨ Y 0 0 = 0) ↔
          (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin 1) (Fin 1) ℝ)).Adj X Y
        rw [NormedSpace.spatialOrthoDigraph_adj, example_2_2_orthogonality_m1]
        have h0_iff : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, M 0 0 = 0 ↔ M = 0 := fun M ↦
          ⟨fun h ↦ by ext i j; fin_cases i; fin_cases j; exact h, fun h ↦ by simp [h]⟩
        rw [h0_iff X, h0_iff Y] }
  exact ⟨Cardinal.mk_real, ⟨eR_star⟩, ⟨eSpRC.symm.trans eR_star⟩, ⟨eSpRC⟩⟩

/-- **Example 2.2(c)** (`main.tex:203`): `Γ̂₀(M_1(ℝ))` and `Γ̂₀(M_1(ℂ))` are both isomorphic to the
2-vertex `K_2` digraph `twoVertexOneLoopDigraph` with one looped vertex (`false`) and one loopless
vertex (`true`), and hence isomorphic to each other. -/
theorem example_2_2_reduced :
    Nonempty ((NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin 1) (Fin 1) ℝ)).Iso
      twoVertexOneLoopDigraph) ∧
    Nonempty ((NormedSpace.reducedOrthoDigraph ℂ (Matrix (Fin 1) (Fin 1) ℂ)).Iso
      twoVertexOneLoopDigraph) ∧
    Nonempty ((NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin 1) (Fin 1) ℝ)).Iso
      (NormedSpace.reducedOrthoDigraph ℂ (Matrix (Fin 1) (Fin 1) ℂ))) := by
  have hiso : ∀ (𝕜 : Type) [RCLike 𝕜],
      Nonempty ((NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin 1) (Fin 1) 𝕜)).Iso
        twoVertexOneLoopDigraph) := fun 𝕜 _ ↦ by
    classical
    have htwin_nz : ∀ {X : Matrix (Fin 1) (Fin 1) 𝕜}, X ≠ 0 →
        (⟦X⟧ : (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin 1) (Fin 1) 𝕜)).TwinClass) = ⟦1⟧ :=
      fun {X} hX ↦ Quotient.sound <| by
        have h1 : (1 : Matrix (Fin 1) (Fin 1) 𝕜) ≠ 0 := one_ne_zero
        have hout : (NormedSpace.spatialOrthoDigraph 𝕜 _).outNeighborSet X =
            (NormedSpace.spatialOrthoDigraph 𝕜 _).outNeighborSet 1 := by
          ext Z
          simp [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
            example_2_2_orthogonality_m1, hX, h1]
        have hin : (NormedSpace.spatialOrthoDigraph 𝕜 _).inNeighborSet X =
            (NormedSpace.spatialOrthoDigraph 𝕜 _).inNeighborSet 1 := by
          ext Z
          simp [Digraph.mem_inNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
            example_2_2_orthogonality_m1, hX, h1]
        exact ⟨hout, hin⟩
    let toB : (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin 1) (Fin 1) 𝕜)).TwinClass → Bool :=
      fun q ↦ decide (q ≠ ⟦0⟧)
    let ofB : Bool → (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin 1) (Fin 1) 𝕜)).TwinClass :=
      fun b ↦ if b then ⟦1⟧ else ⟦0⟧
    have h1_ne_0 : (⟦(1 : Matrix (Fin 1) (Fin 1) 𝕜)⟧ :
        (NormedSpace.spatialOrthoDigraph 𝕜 _).TwinClass) ≠ ⟦0⟧ := by
      rw [ne_eq, NormedSpace.reducedOrthoDigraph_mk_eq_zero_iff]
      exact one_ne_zero
    refine ⟨{
      toFun := toB
      invFun := ofB
      left_inv := fun q ↦ Quotient.inductionOn' q fun X ↦ by
        by_cases hX : X = 0
        · subst hX; simp [toB, ofB]
        · simp [toB, ofB, htwin_nz hX]
      right_inv := fun b ↦ by cases b <;> simp [toB, ofB, h1_ne_0]
      map_rel_iff' := fun {q₁ q₂} ↦ Quotient.inductionOn₂' q₁ q₂ fun X Y ↦ by
        dsimp only [twoVertexOneLoopDigraph, toB]
        change (decide ((⟦X⟧ : (NormedSpace.spatialOrthoDigraph 𝕜 _).TwinClass) ≠ ⟦0⟧) = false ∨
            decide ((⟦Y⟧ : (NormedSpace.spatialOrthoDigraph 𝕜 _).TwinClass) ≠ ⟦0⟧) = false) ↔
          (NormedSpace.reducedOrthoDigraph 𝕜 _).Adj ⟦X⟧ ⟦Y⟧
        simp only [decide_eq_false_iff_not, not_not,
          NormedSpace.reducedOrthoDigraph_mk_eq_zero_iff,
          NormedSpace.reducedOrthoDigraph_adj_mk, example_2_2_orthogonality_m1] }⟩
  obtain ⟨eR⟩ := hiso ℝ
  obtain ⟨eC⟩ := hiso ℂ
  exact ⟨⟨eR⟩, ⟨eC⟩, ⟨eR.trans eC.symm⟩⟩

end Example22

/-! ### Section 5: Corollary 2.3 (`main.tex:210-218`) and Unified Theorem 2.1 -/

section Corollary23

private theorem real_matrix_chain_finrank {B : Type*} [CStarAlgebra.RealCStarAlgebra B]
    [FiniteDimensional ℝ B] {n m : ℕ} [NeZero n]
    (hex : ∃ C, (NormedSpace.reducedOrthoDigraph ℝ B).IsMaximalOrthoChain C)
    (hcard : ∀ C, (NormedSpace.reducedOrthoDigraph ℝ B).IsMaximalOrthoChain C →
      C.Finite ∧ C.ncard = m) :
    ((open scoped Matrix.Norms.L2Operator in
        ∃ φ : B ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ, Isometry φ) →
      m = n ∧ Module.finrank ℝ B = n ^ 2) ∧
    ((open scoped Matrix.Norms.L2Operator in
        ∃ φ : B ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ, Isometry φ) →
      m = n ∧ Module.finrank ℝ B = 2 * n ^ 2) ∧
    ((open scoped Matrix.Norms.QuatL2Operator in
        ∃ φ : B ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℍ[ℝ], Isometry φ) →
      m = n ∧ Module.finrank ℝ B = 4 * n ^ 2) := by
  obtain ⟨CB, hCB⟩ := hex
  refine ⟨?_, ?_, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    rintro ⟨φ, _⟩
    let eB := (CStarAlgebra.starAlgEquivToLinearIsometryEquiv φ).toReducedOrthoDigraphIso
    have h1 := (hcard CB hCB).2
    have h2 := ((corollary_3_6_rclike (𝕜 := ℝ) n).2.2.2
      ((Digraph.Iso.isMaximalOrthoChain_image eB).mpr hCB)).2
    rw [Set.ncard_image_of_injective CB eB.injective, h1] at h2
    refine ⟨h2, ?_⟩
    rw [φ.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, sq]
  · open scoped Matrix.Norms.L2Operator in
    rintro ⟨φ, _⟩
    let eB := (CStarAlgebra.starAlgEquivToLinearIsometryEquiv φ).toReducedOrthoDigraphIso
    have h1 := (hcard CB hCB).2
    have h2 := ((corollary_3_6_complex_real n).2.2.2
      ((Digraph.Iso.isMaximalOrthoChain_image eB).mpr hCB)).2
    rw [Set.ncard_image_of_injective CB eB.injective, h1] at h2
    refine ⟨h2, ?_⟩
    rw [φ.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
      Complex.finrank_real_complex]; ring
  · open scoped Matrix.Norms.QuatL2Operator in
    rintro ⟨φ, _⟩
    let eB := (CStarAlgebra.starAlgEquivToLinearIsometryEquiv φ).toReducedOrthoDigraphIso
    have h1 := (hcard CB hCB).2
    have h2 := ((corollary_3_6_quat n).2.2.2
      ((Digraph.Iso.isMaximalOrthoChain_image eB).mpr hCB)).2
    rw [Set.ncard_image_of_injective CB eB.injective, h1] at h2
    have hq : Module.finrank ℝ ℍ[ℝ] = 4 := by
      simpa using Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq
    refine ⟨h2, ?_⟩
    rw [φ.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, hq]
    ring

/-- **Corollary 2.3 (same-field real case)** (`main.tex:210-218`): for simple real $C^*$-algebras
`A₁, A₂` with `FiniteDimensional ℝ A₁` (and no finite-dimensionality assumed a priori on `A₂`),
`Γ₀`-isomorphism, `Γ`-isomorphism, `Γ̂₀`-isomorphism, and isometric `ℝ`-`⋆`-isomorphism are all
equivalent. -/
theorem corollary_2_3_real {A₁ A₂ : Type*}
    [CStarAlgebra.RealCStarAlgebra A₁] [IsSimpleRing A₁] [FiniteDimensional ℝ A₁]
    [CStarAlgebra.RealCStarAlgebra A₂] [IsSimpleRing A₂] :
    List.TFAE
      [Nonempty ((NormedSpace.spatialOrthoDigraph ℝ A₁).Iso
          (NormedSpace.spatialOrthoDigraph ℝ A₂)),
       Nonempty ((NormedSpace.projectiveOrthoDigraph ℝ A₁).Iso
          (NormedSpace.projectiveOrthoDigraph ℝ A₂)),
       Nonempty ((NormedSpace.reducedOrthoDigraph ℝ A₁).Iso
          (NormedSpace.reducedOrthoDigraph ℝ A₂)),
       ∃ φ : A₁ ≃⋆ₐ[ℝ] A₂, Isometry φ] := by
  tfae_have 4 → 2 := fun ⟨φ, hφ_iso⟩ ↦ by
    let e : A₁ ≃ₗᵢ[ℝ] A₂ :=
      { φ.toAlgEquiv.toLinearEquiv with
        norm_map' := fun x ↦ by simpa [dist_zero_right] using hφ_iso.dist_eq x 0 }
    exact ⟨e.toProjectiveOrthoDigraphIso⟩
  tfae_have 2 → 1 := fun ⟨ψ⟩ ↦
    NormedSpace.spatialOrthoDigraph_iso_of_projectiveOrthoDigraph_iso_of_rclike ψ
  tfae_have 1 → 3 := fun ⟨ψ⟩ ↦
    NormedSpace.reducedOrthoDigraph_iso_of_spatialOrthoDigraph_iso ψ
  tfae_have 3 → 4 := fun ⟨ψ⟩ ↦ by
    have hdim_eq : (NormedSpace.reducedOrthoDigraph ℝ A₂).orthoDim =
        (NormedSpace.reducedOrthoDigraph ℝ A₁).orthoDim :=
      Digraph.Iso.orthoDim_eq ψ.symm
    have hne_top : (NormedSpace.reducedOrthoDigraph ℝ A₂).orthoDim ≠ ⊤ := by
      rw [hdim_eq, NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank]
      exact ENat.natCast_ne_top _
    have : FiniteDimensional ℝ A₂ :=
      NormedSpace.orthoDim_reduced_ne_top_iff_finiteDimensional.mp hne_top
    have hfr_eq : Module.finrank ℝ A₁ = Module.finrank ℝ A₂ := by
      rw [NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank,
        NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank] at hdim_eq
      exact Nat.cast_injective hdim_eq.symm
    obtain ⟨n₁, hn₁, hcl₁⟩ :=
      CStarAlgebra.RealCStarAlgebra.exists_isometric_starAlgEquiv_matrix_of_isSimpleRing (A := A₁)
    obtain ⟨n₂, hn₂, hcl₂⟩ :=
      CStarAlgebra.RealCStarAlgebra.exists_isometric_starAlgEquiv_matrix_of_isSimpleRing (A := A₂)
    obtain ⟨m₁, _, _, _, _, _, ⟨C₁, hC₁⟩, hcard₁, _⟩ := theorem_2_1_real (A := A₁)
    obtain ⟨m₂, _, _, _, _, _, _, hcard₂, _⟩ := theorem_2_1_real (A := A₂)
    -- Match `m₁ = n₁` and `m₂ = n₂` and `m₁ = m₂`:
    have hm₁2 : m₁ = m₂ := by
      have hC₂ : (NormedSpace.reducedOrthoDigraph ℝ A₂).IsMaximalOrthoChain (ψ '' C₁) :=
        (Digraph.Iso.isMaximalOrthoChain_image ψ).mpr hC₁
      have h1 := (hcard₁ C₁ hC₁).2
      have h2 := (hcard₂ (ψ '' C₁) hC₂).2
      rw [Set.ncard_image_of_injective C₁ ψ.injective, h1] at h2
      exact h2
    have hex₂ : ∃ C, (NormedSpace.reducedOrthoDigraph ℝ A₂).IsMaximalOrthoChain C :=
      ⟨ψ '' C₁, (Digraph.Iso.isMaximalOrthoChain_image ψ).mpr hC₁⟩
    have hb₁ := real_matrix_chain_finrank (n := n₁) ⟨C₁, hC₁⟩ hcard₁
    have hb₂ := real_matrix_chain_finrank (n := n₂) hex₂ hcard₂
    have hn_pos₁ : 0 < n₁ := NeZero.pos n₁
    rcases hcl₁ with hR₁ | hC₁' | hH₁ <;> rcases hcl₂ with hR₂ | hC₂' | hH₂
    · open scoped Matrix.Norms.L2Operator in
      obtain ⟨φ₁, _⟩ := hR₁; obtain ⟨φ₂, _⟩ := hR₂
      have hn12 : n₁ = n₂ := (hb₁.1 ⟨φ₁, ‹_›⟩).1.symm.trans (hm₁2.trans (hb₂.1 ⟨φ₂, ‹_›⟩).1)
      subst hn12
      exact ⟨φ₁.trans φ₂.symm,
        CStarAlgebra.isometry_of_starAlgEquiv_of_finiteDimensional (φ₁.trans φ₂.symm)⟩
    · exfalso
      have ⟨h1, hfr1⟩ := hb₁.1 hR₁; have ⟨h2, hfr2⟩ := hb₂.2.1 hC₂'
      have hn12 : n₁ = n₂ := h1.symm.trans (hm₁2.trans h2); subst hn12
      nlinarith [hfr_eq, hfr1, hfr2, hn_pos₁]
    · exfalso
      have ⟨h1, hfr1⟩ := hb₁.1 hR₁; have ⟨h2, hfr2⟩ := hb₂.2.2 hH₂
      have hn12 : n₁ = n₂ := h1.symm.trans (hm₁2.trans h2); subst hn12
      nlinarith [hfr_eq, hfr1, hfr2, hn_pos₁]
    · exfalso
      have ⟨h1, hfr1⟩ := hb₁.2.1 hC₁'; have ⟨h2, hfr2⟩ := hb₂.1 hR₂
      have hn12 : n₁ = n₂ := h1.symm.trans (hm₁2.trans h2); subst hn12
      nlinarith [hfr_eq, hfr1, hfr2, hn_pos₁]
    · open scoped Matrix.Norms.L2Operator in
      obtain ⟨φ₁, _⟩ := hC₁'; obtain ⟨φ₂, _⟩ := hC₂'
      have hn12 : n₁ = n₂ := (hb₁.2.1 ⟨φ₁, ‹_›⟩).1.symm.trans (hm₁2.trans (hb₂.2.1 ⟨φ₂, ‹_›⟩).1)
      subst hn12
      exact ⟨φ₁.trans φ₂.symm,
        CStarAlgebra.isometry_of_starAlgEquiv_of_finiteDimensional (φ₁.trans φ₂.symm)⟩
    · exfalso
      have ⟨h1, hfr1⟩ := hb₁.2.1 hC₁'; have ⟨h2, hfr2⟩ := hb₂.2.2 hH₂
      have hn12 : n₁ = n₂ := h1.symm.trans (hm₁2.trans h2); subst hn12
      nlinarith [hfr_eq, hfr1, hfr2, hn_pos₁]
    · exfalso
      have ⟨h1, hfr1⟩ := hb₁.2.2 hH₁; have ⟨h2, hfr2⟩ := hb₂.1 hR₂
      have hn12 : n₁ = n₂ := h1.symm.trans (hm₁2.trans h2); subst hn12
      nlinarith [hfr_eq, hfr1, hfr2, hn_pos₁]
    · exfalso
      have ⟨h1, hfr1⟩ := hb₁.2.2 hH₁; have ⟨h2, hfr2⟩ := hb₂.2.1 hC₂'
      have hn12 : n₁ = n₂ := h1.symm.trans (hm₁2.trans h2); subst hn12
      nlinarith [hfr_eq, hfr1, hfr2, hn_pos₁]
    · open scoped Matrix.Norms.QuatL2Operator in
      obtain ⟨φ₁, _⟩ := hH₁; obtain ⟨φ₂, _⟩ := hH₂
      have hn12 : n₁ = n₂ := (hb₁.2.2 ⟨φ₁, ‹_›⟩).1.symm.trans (hm₁2.trans (hb₂.2.2 ⟨φ₂, ‹_›⟩).1)
      subst hn12
      exact ⟨φ₁.trans φ₂.symm,
        CStarAlgebra.isometry_of_starAlgEquiv_of_finiteDimensional (φ₁.trans φ₂.symm)⟩
  tfae_finish

/-- **Corollary 2.3 (same-field complex case)** (`main.tex:210-218`): for simple complex
$C^*$-algebras `A₁, A₂` with `FiniteDimensional ℂ A₁` (and no finite-dimensionality assumed a
priori on `A₂`), `Γ₀`-isomorphism, `Γ`-isomorphism, `Γ̂₀`-isomorphism, and isometric
`ℂ`-`⋆`-isomorphism are all equivalent. -/
theorem corollary_2_3_complex {A₁ A₂ : Type*}
    [CStarAlgebra A₁] [IsSimpleRing A₁] [FiniteDimensional ℂ A₁]
    [CStarAlgebra A₂] [IsSimpleRing A₂] :
    List.TFAE
      [Nonempty ((NormedSpace.spatialOrthoDigraph ℂ A₁).Iso
          (NormedSpace.spatialOrthoDigraph ℂ A₂)),
       Nonempty ((NormedSpace.projectiveOrthoDigraph ℂ A₁).Iso
          (NormedSpace.projectiveOrthoDigraph ℂ A₂)),
       Nonempty ((NormedSpace.reducedOrthoDigraph ℂ A₁).Iso
          (NormedSpace.reducedOrthoDigraph ℂ A₂)),
       ∃ φ : A₁ ≃⋆ₐ[ℂ] A₂, Isometry φ] := by
  tfae_have 4 → 2 := fun ⟨φ, hφ_iso⟩ ↦ by
    let e : A₁ ≃ₗᵢ[ℂ] A₂ :=
      { φ.toAlgEquiv.toLinearEquiv with
        norm_map' := fun x ↦ by simpa [dist_zero_right] using hφ_iso.dist_eq x 0 }
    exact ⟨e.toProjectiveOrthoDigraphIso⟩
  tfae_have 2 → 1 := fun ⟨ψ⟩ ↦
    NormedSpace.spatialOrthoDigraph_iso_of_projectiveOrthoDigraph_iso_of_rclike ψ
  tfae_have 1 → 3 := fun ⟨ψ⟩ ↦
    NormedSpace.reducedOrthoDigraph_iso_of_spatialOrthoDigraph_iso ψ
  tfae_have 3 → 4 := fun ⟨ψ⟩ ↦ by
    have hdim_eq : (NormedSpace.reducedOrthoDigraph ℂ A₂).orthoDim =
        (NormedSpace.reducedOrthoDigraph ℂ A₁).orthoDim :=
      Digraph.Iso.orthoDim_eq ψ.symm
    have hne_top : (NormedSpace.reducedOrthoDigraph ℂ A₂).orthoDim ≠ ⊤ := by
      rw [hdim_eq, NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank]
      exact ENat.natCast_ne_top _
    have : FiniteDimensional ℂ A₂ :=
      NormedSpace.orthoDim_reduced_ne_top_iff_finiteDimensional.mp hne_top
    have hfr_eq : Module.finrank ℂ A₁ = Module.finrank ℂ A₂ := by
      rw [NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank,
        NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank] at hdim_eq
      exact Nat.cast_injective hdim_eq.symm
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨n₁, _, φ₁, _⟩ := exists_isometric_starAlgEquiv_matrix_complex_of_isSimpleRing (A := A₁)
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨n₂, _, φ₂, _⟩ := exists_isometric_starAlgEquiv_matrix_complex_of_isSimpleRing (A := A₂)
    have hfr1 : Module.finrank ℂ A₁ = n₁ ^ 2 := by
      rw [φ₁.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
        Module.finrank_self, mul_one, sq]
    have hfr2 : Module.finrank ℂ A₂ = n₂ ^ 2 := by
      rw [φ₂.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
        Module.finrank_self, mul_one, sq]
    have hn_eq : n₁ = n₂ := (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (hfr1.symm.trans
      (hfr_eq.trans hfr2))
    subst hn_eq
    exact ⟨φ₁.trans φ₂.symm,
      CStarAlgebra.complex_isometry_of_starAlgEquiv_of_finiteDimensional (φ₁.trans φ₂.symm)⟩
  tfae_finish

/-- **Corollary 2.3 (cross-field impossibility)** (`main.tex:210-218`): if `A₁` is a simple real
$C^*$-algebra and `A₂` is a simple complex $C^*$-algebra, and either `A₁` has finite real dimension
`> 1` or `A₂` has finite complex dimension `> 1`, then `A₁` and `A₂` cannot be `Γ₀`-, `Γ`-, or
`Γ̂₀`-isomorphic. -/
theorem corollary_2_3_not_iso_real_complex {A₁ A₂ : Type*}
    [CStarAlgebra.RealCStarAlgebra A₁] [IsSimpleRing A₁]
    [CStarAlgebra A₂] [IsSimpleRing A₂]
    (hdim : (FiniteDimensional ℝ A₁ ∧ 1 < Module.finrank ℝ A₁) ∨
      (FiniteDimensional ℂ A₂ ∧ 1 < Module.finrank ℂ A₂)) :
    IsEmpty ((NormedSpace.spatialOrthoDigraph ℝ A₁).Iso
      (NormedSpace.spatialOrthoDigraph ℂ A₂)) ∧
    IsEmpty ((NormedSpace.projectiveOrthoDigraph ℝ A₁).Iso
      (NormedSpace.projectiveOrthoDigraph ℂ A₂)) ∧
    IsEmpty ((NormedSpace.reducedOrthoDigraph ℝ A₁).Iso
      (NormedSpace.reducedOrthoDigraph ℂ A₂)) := by
  have hno_red : IsEmpty ((NormedSpace.reducedOrthoDigraph ℝ A₁).Iso
      (NormedSpace.reducedOrthoDigraph ℂ A₂)) := by
    refine ⟨fun ψ ↦ ?_⟩
    have hdim_eq := Digraph.Iso.orthoDim_eq ψ
    have ⟨hfd₁, hfd₂, hgt₁⟩ :
        FiniteDimensional ℝ A₁ ∧ FiniteDimensional ℂ A₂ ∧ 1 < Module.finrank ℝ A₁ := by
      rcases hdim with ⟨h1, hg1⟩ | ⟨h2, hg2⟩
      · have : FiniteDimensional ℝ A₁ := h1
        have hne2 : (NormedSpace.reducedOrthoDigraph ℂ A₂).orthoDim ≠ ⊤ := by
          rw [← hdim_eq, NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank]
          exact ENat.natCast_ne_top _
        exact ⟨h1, NormedSpace.orthoDim_reduced_ne_top_iff_finiteDimensional.mp hne2, hg1⟩
      · have : FiniteDimensional ℂ A₂ := h2
        have hne1 : (NormedSpace.reducedOrthoDigraph ℝ A₁).orthoDim ≠ ⊤ := by
          rw [hdim_eq, NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank]
          exact ENat.natCast_ne_top _
        have h1 := NormedSpace.orthoDim_reduced_ne_top_iff_finiteDimensional.mp hne1
        rw [NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank,
          NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank] at hdim_eq
        exact ⟨h1, h2, (Nat.cast_injective hdim_eq).symm ▸ hg2⟩
    have : FiniteDimensional ℝ A₁ := hfd₁; have : FiniteDimensional ℂ A₂ := hfd₂
    have hfr_eq : Module.finrank ℝ A₁ = Module.finrank ℂ A₂ := by
      rw [NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank,
        NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank] at hdim_eq
      exact Nat.cast_injective hdim_eq
    obtain ⟨n₁, hn₁, _, _, _, _, ⟨C₁, hC₁⟩, hcard₁, hcls₁⟩ := theorem_2_1_real (A := A₁)
    obtain ⟨n₂, hn₂, _, _, _, _, _, _, hcard₂, hcls₂⟩ := theorem_2_1_complex (A := A₂)
    have hgt₁_sp : (1 : ℕ∞) < (NormedSpace.spatialOrthoDigraph ℝ A₁).orthoDim := by
      rw [NormedSpace.finiteDimensional_orthoDim_spatial_eq_finrank]; exact_mod_cast hgt₁
    have hgt₂_sp : (1 : ℕ∞) < (NormedSpace.spatialOrthoDigraph ℂ A₂).orthoDim := by
      rw [NormedSpace.finiteDimensional_orthoDim_spatial_eq_finrank, ← hfr_eq]; exact_mod_cast hgt₁
    have hn12 : n₁ = n₂ := by
      have h1 := (hcard₁ C₁ hC₁).2
      have h2 := (hcard₂ (ψ '' C₁) ((Digraph.Iso.isMaximalOrthoChain_image ψ).mpr hC₁)).2
      rw [Set.ncard_image_of_injective C₁ ψ.injective, h1] at h2
      exact h2
    subst hn12
    obtain ⟨hd₂_sq, hn2, hsq_d₂, hnot_ii₂, _, _, hinf_rd₂⟩ := hcls₂ hgt₂_sp
    obtain ⟨hi_iff, hii_iff, hiii_iff, hexh⟩ := hcls₁ hgt₁_sp
    rcases hexh with hnot_sq₁ | hii₁ | hd₁_sq
    · exact hnot_sq₁ (hfr_eq ▸ hsq_d₂)
    · exact hnot_ii₂ (hfr_eq ▸ hii₁.2)
    · -- Both have `dim = n₁ ^ 2` (`n₁ ≥ 2`): distinguish via penultimate extension finiteness!
      obtain ⟨hC₁_fin, hC₁_nc⟩ := hcard₁ C₁ hC₁
      obtain ⟨f₀, _, hf₀_range, hf₀_mono⟩ := hC₁.isOrthoChain.strictMono_fin hC₁_fin
      let f₁ : Fin n₁ → (NormedSpace.spatialOrthoDigraph ℝ A₁).TwinClass :=
        fun i ↦ f₀ (finCongr hC₁_nc.symm i)
      have hf₁_loop : ∀ i, ¬ (NormedSpace.reducedOrthoDigraph ℝ A₁).Adj (f₁ i) (f₁ i) :=
        fun i ↦ hC₁.isOrthoChain.not_adj_self (hf₀_range ▸ ⟨_, rfl⟩)
      have hf₁_mono : ∀ i j, i < j →
          (NormedSpace.reducedOrthoDigraph ℝ A₁).outNeighborSet (f₁ i) ⊂
            (NormedSpace.reducedOrthoDigraph ℝ A₁).outNeighborSet (f₁ j) :=
        fun i j hij ↦ hf₀_mono _ _ (by simpa using hij)
      -- Wait: recover `M_{n₁}(ℝ)` from `hd₁_sq : Module.finrank ℝ A₁ = n₁ ^ 2`:
      have hA₁_real : open scoped Matrix.Norms.L2Operator in
          ∃ φ : A₁ ≃⋆ₐ[ℝ] Matrix (Fin n₁) (Fin n₁) ℝ, Isometry φ := by
        -- Neither (i) nor (ii) can hold when `finrank ℝ A₁ = n₁ ^ 2` and `n₁ ≥ 2`:
        obtain ⟨m, hm, hcl⟩ :=
          CStarAlgebra.RealCStarAlgebra.exists_isometric_starAlgEquiv_matrix_of_isSimpleRing
            (A := A₁)
        rcases hcl with hR | hC | hH
        · open scoped Matrix.Norms.L2Operator in
          obtain ⟨φ, hφ⟩ := hR
          have hfr_m : Module.finrank ℝ A₁ = m ^ 2 := by
            rw [φ.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
              Module.finrank_self, mul_one, sq]
          have hmn : m = n₁ :=
            (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (hfr_m.symm.trans hd₁_sq)
          subst hmn; exact ⟨φ, hφ⟩
        · open scoped Matrix.Norms.L2Operator in
          obtain ⟨φ, _⟩ := hC
          have hfr_m : Module.finrank ℝ A₁ = 2 * m ^ 2 := by
            rw [φ.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
              Complex.finrank_real_complex]; ring
          exfalso; exact not_isSquare_two_mul_sq hm.out ⟨n₁, by rw [← hfr_m, hd₁_sq, sq]⟩
        · open scoped Matrix.Norms.QuatL2Operator in
          obtain ⟨φ, _⟩ := hH
          let eQ := (CStarAlgebra.starAlgEquivToLinearIsometryEquiv φ).toReducedOrthoDigraphIso
          have h2 := ((corollary_3_6_quat m).2.2.2
            ((Digraph.Iso.isMaximalOrthoChain_image eQ).mpr hC₁)).2
          rw [Set.ncard_image_of_injective C₁ eQ.injective, hC₁_nc] at h2
          have hq : Module.finrank ℝ ℍ[ℝ] = 4 := by
            simpa using Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq
          have hfr_m : Module.finrank ℝ A₁ = 4 * m ^ 2 := by
            rw [φ.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, hq]
            ring
          subst h2; nlinarith [hd₁_sq, hfr_m]
      have hfin_pen₁ := (hiii_iff.mpr hA₁_real).2.2.2.2 f₁ hf₁_loop hf₁_mono
      let f₂ : Fin n₁ → (NormedSpace.spatialOrthoDigraph ℂ A₂).TwinClass := fun i ↦ ψ (f₁ i)
      have hf₂_loop : ∀ i, ¬ (NormedSpace.reducedOrthoDigraph ℂ A₂).Adj (f₂ i) (f₂ i) :=
        fun i ↦ ψ.map_rel_iff.not.mpr (hf₁_loop i)
      have hf₂_mono : ∀ i j, i < j →
          (NormedSpace.reducedOrthoDigraph ℂ A₂).outNeighborSet (f₂ i) ⊂
            (NormedSpace.reducedOrthoDigraph ℂ A₂).outNeighborSet (f₂ j) := fun i j hij ↦ by
        dsimp [f₂]; rw [← ψ.image_outNeighborSet, ← ψ.image_outNeighborSet]
        exact image_ssubset_image ψ.injective (hf₁_mono i j hij)
      have hinf_pen₂ := hinf_rd₂ f₂ hf₂_loop hf₂_mono
      have hfin_pen₂ :=
        ((penultimateOutNeighborExtensions_finite_ncard_iff ψ (f₁ ⟨n₁ - 2, by omega⟩) 2).mp
          hfin_pen₁).1
      exact hinf_pen₂ hfin_pen₂
  refine ⟨⟨fun ψ ↦ ?_⟩, ⟨fun ψ ↦ ?_⟩, hno_red⟩
  · obtain ⟨ψ_red⟩ := NormedSpace.reducedOrthoDigraph_iso_of_spatialOrthoDigraph_iso ψ
    exact hno_red.false ψ_red
  · obtain ⟨ψ_sp⟩ := NormedSpace.spatialOrthoDigraph_iso_of_projectiveOrthoDigraph_iso_of_rclike ψ
    obtain ⟨ψ_red⟩ := NormedSpace.reducedOrthoDigraph_iso_of_spatialOrthoDigraph_iso ψ_sp
    exact hno_red.false ψ_red

end Corollary23

end Papers.arxiv_2407_21582
