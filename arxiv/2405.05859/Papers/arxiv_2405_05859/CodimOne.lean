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

public import Papers.arxiv_2405_05859.MaximalSubalgebras

/-!
# Codimension-One Abelian Subalgebras in Finite-Dimensional Poisson Algebras

Structure, ideal promotion, solvability, and maximal abelian ideal dimension (`alpha` vs. `beta`)
for finite-dimensional non-unital Poisson algebras admitting a codimension-one abelian subalgebra:
- Non-trivial Poisson algebras with a codimension-one abelian subalgebra `A` satisfy `IsIdeal B A`,
  `derivedSeries B 1 ≤ A`, `derivedSeries B 2 = ⊥`, and `IsSolvable B` over arbitrary fields.
- Over arbitrary fields, `alpha F B + 1 = finrank F P` implies `beta F B + 1 = finrank F P`
  (and `alpha = finrank - 1 → beta = finrank - 1`), with Lie analogues via `PoissonAlgebra.ZeroMul`.
- Over algebraically closed fields, any non-trivial Poisson algebra with an abelian maximal
  subalgebra is 2-step solvable.
- Sharpness counterexamples showing that both ideal promotion and solvability fail without
  non-triviality.

## Main declarations

- `PoissonAlgebra.mul_eq_zero_of_isAbelian_codim_one_of_not_isIdeal`,
  `PoissonAlgebra.isIdeal_of_isNonTrivial_of_isAbelian_codim_one`,
  `PoissonAlgebra.derivedSeries_one_le_of_isNonTrivial_of_isAbelian_codim_one`,
  `PoissonAlgebra.derivedSeries_two_eq_bot_of_isNonTrivial_of_isAbelian_codim_one`,
  `PoissonAlgebra.isSolvable_of_isNonTrivial_of_isAbelian_codim_one`,
  `PoissonAlgebra.beta_add_one_eq_of_alpha_add_one_eq`,
  `PoissonAlgebra.beta_eq_sub_one_of_alpha_eq_sub_one`
- `PoissonAlgebra.derivedSeries_one_le_of_isMaximalSubalgebra_of_isAbelian`,
  `PoissonAlgebra.derivedSeries_two_eq_bot_of_isMaximalSubalgebra_of_isAbelian`,
  `PoissonAlgebra.isSolvable_of_isMaximalSubalgebra_of_isAbelian`
- `PoissonAlgebra.ZeroMul`, `PoissonAlgebra.ZeroMul.toLinearEquiv`,
  `PoissonAlgebra.ZeroMul.finrank_eq`
- `LieAlgebra.bracketOnZeroMul`, `LieAlgebra.isPoissonBracket_bracketOnZeroMul`,
  `LieAlgebra.zeroMulEquiv`, `LieAlgebra.alpha_zeroMul_eq`, `LieAlgebra.beta_zeroMul_eq`,
  `LieAlgebra.isSolvable_zeroMul_iff`, `LieAlgebra.beta_add_one_eq_of_alpha_add_one_eq`,
  `LieAlgebra.beta_eq_sub_one_of_alpha_eq_sub_one`
- `PoissonAlgebra.exists_isTrivial_isMaximalSubalgebra_isAbelian_not_isSolvable`,
  `PoissonAlgebra.exists_isTrivial_isAbelian_codim_one_not_isIdeal`

## Source correspondence

- Corollary `\label{nilpcodim1cor}`:
  `PoissonAlgebra.derivedSeries_one_le_of_isMaximalSubalgebra_of_isAbelian`,
  `PoissonAlgebra.derivedSeries_two_eq_bot_of_isMaximalSubalgebra_of_isAbelian`,
  `PoissonAlgebra.isSolvable_of_isMaximalSubalgebra_of_isAbelian`.
- Remark `\label{nilpcodim1}`:
  `PoissonAlgebra.derivedSeries_one_le_of_isNonTrivial_of_isAbelian_codim_one`,
  `PoissonAlgebra.derivedSeries_two_eq_bot_of_isNonTrivial_of_isAbelian_codim_one`,
  `PoissonAlgebra.isSolvable_of_isNonTrivial_of_isAbelian_codim_one`,
  `PoissonAlgebra.exists_isTrivial_isMaximalSubalgebra_isAbelian_not_isSolvable`.
- Lemma `\label{lPACODIM1}`:
  `PoissonAlgebra.beta_add_one_eq_of_alpha_add_one_eq`,
  `PoissonAlgebra.beta_eq_sub_one_of_alpha_eq_sub_one`, and Lie analogues
  `LieAlgebra.beta_add_one_eq_of_alpha_add_one_eq`,
  `LieAlgebra.beta_eq_sub_one_of_alpha_eq_sub_one`.
- Theorem `\label{PACODIM1}` and following remark:
  `PoissonAlgebra.isIdeal_of_isNonTrivial_of_isAbelian_codim_one`,
  `PoissonAlgebra.exists_isTrivial_isAbelian_codim_one_not_isIdeal`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace PoissonAlgebra

section CodimOne

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]

private lemma exists_not_mem_bracket_of_not_isLieIdeal {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hA : IsLieAbelian B A)
    (hnotLieI : ¬ IsLieIdeal B A) :
    ∃ e₂ ∈ A, ∃ e₁ ∉ A, B e₁ e₂ ∉ A := by
  rw [isLieIdeal_iff_of_isPoissonBracket hB] at hnotLieI; push Not at hnotLieI
  obtain ⟨e₂, he₂, e₁, hBe₂e₁⟩ := hnotLieI
  have hBe₁e₂ : B e₁ e₂ ∉ A := fun h ↦ hBe₂e₁ (by rw [hB.skew e₂ e₁]; exact A.neg_mem h)
  exact ⟨e₂, he₂, e₁, fun h ↦ hBe₁e₂ ((hA e₁ h e₂ he₂) ▸ A.zero_mem), hBe₁e₂⟩

variable [IsScalarTower F P P] [FiniteDimensional F P]

/-- If an abelian subalgebra `A` of codimension one in a finite-dimensional Poisson algebra is not
a Poisson ideal, then the associative multiplication on `P` is identically zero. -/
theorem mul_eq_zero_of_isAbelian_codim_one_of_not_isIdeal {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 1 = Module.finrank F P) (hnotI : ¬ IsIdeal B A)
    (x y : P) : x * y = 0 := by
  have hAssocI : IsAssocIdeal A := isAssocIdeal_of_isAssocAbelian_codim_one hA.isAssocAbelian hcodim
  have hnotLieI : ¬ IsLieIdeal B A := fun hLieI ↦ hnotI <|
    (isIdeal_iff_of_isPoissonBracket hB).mpr fun a ha z ↦ ⟨hAssocI a ha z, (hLieI a ha z).1⟩
  obtain ⟨e₂, he₂, e₁, he₁, hBe₁e₂⟩ :=
    exists_not_mem_bracket_of_not_isLieIdeal hB hA.isLieAbelian hnotLieI
  let coord := codimOneCoord hcodim he₁
  let μ := coord (B e₁ e₂)
  let a₂ := B e₁ e₂ - μ • e₁
  have ha₂ : a₂ ∈ A := sub_codimOneCoord_smul_mem hcodim he₁ (B e₁ e₂)
  have hBe₁e₂_eq : B e₁ e₂ = a₂ + μ • e₁ := (sub_add_cancel (B e₁ e₂) (μ • e₁)).symm
  have hμ_ne : μ ≠ 0 := fun hμ0 ↦
    hBe₁e₂ (by rw [hμ0, zero_smul, add_zero] at hBe₁e₂_eq; exact hBe₁e₂_eq ▸ ha₂)
  have hae₁ : ∀ a ∈ A, a * e₁ = 0 := fun a ha ↦ by
    have h0 : B (a * e₁) e₂ = 0 := hA.isLieAbelian (a * e₁) (hAssocI a ha e₁) e₂ he₂
    rw [hB.leibniz_left a e₁ e₂, hA.isLieAbelian a ha e₂ he₂, zero_mul, zero_add, hBe₁e₂_eq,
      mul_add, hA.isAssocAbelian a ha a₂ ha₂, zero_add, mul_comm a (μ • e₁), smul_mul_assoc,
      mul_comm e₁ a] at h0
    exact (smul_eq_zero.mp h0).resolve_left hμ_ne
  have he₁e₁ : e₁ * e₁ = 0 := by
    have h0 : B (e₂ * e₁) e₁ = 0 := by rw [hae₁ e₂ he₂, map_zero, LinearMap.zero_apply]
    rw [hB.leibniz_left e₂ e₁ e₁, hB.apply_self e₁, mul_zero, add_zero, hB.skew e₂ e₁,
      hBe₁e₂_eq, neg_add, add_mul, neg_mul, hae₁ a₂ ha₂, neg_zero, zero_add, neg_mul,
      smul_mul_assoc, neg_eq_zero] at h0
    exact (smul_eq_zero.mp h0).resolve_left hμ_ne
  have htop := sup_span_eq_top_of_codim_one hcodim he₁
  exact isAssocAbelian_sup_span_of_zero hA.isAssocAbelian hae₁ he₁e₁
    x (htop ▸ Submodule.mem_top) y (htop ▸ Submodule.mem_top)

/-- In a non-trivial finite-dimensional Poisson algebra over an arbitrary field, every abelian
subalgebra of codimension one is an abelian Poisson ideal. -/
theorem isIdeal_of_isNonTrivial_of_isAbelian_codim_one {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnt : IsNonTrivial B) {A : Submodule F P} (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 1 = Module.finrank F P) :
    IsIdeal B A := by
  by_contra hnotI
  obtain ⟨⟨x, y, hxy⟩, -⟩ := hnt
  exact hxy (mul_eq_zero_of_isAbelian_codim_one_of_not_isIdeal hB hA hcodim hnotI x y)

/-- In a non-trivial finite-dimensional Poisson algebra over an arbitrary field, if `A` is an
abelian subalgebra of codimension one, then `derivedSeries B 1 ≤ A`. -/
theorem derivedSeries_one_le_of_isNonTrivial_of_isAbelian_codim_one {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnt : IsNonTrivial B) {A : Submodule F P} (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 1 = Module.finrank F P) :
    derivedSeries B 1 ≤ A := by
  have hI : IsIdeal B A := isIdeal_of_isNonTrivial_of_isAbelian_codim_one hB hnt hA hcodim
  have hA_ne_top : A ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hcodim; omega
  obtain ⟨x, -, hx_notA⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hA_ne_top)
  let coord := codimOneCoord hcodim hx_notA
  have hxx_mem : x * x ∈ A := by
    by_contra hxx_notA
    let lam := coord (x * x)
    let b₀ := x * x - lam • x
    have hb₀ : b₀ ∈ A := sub_codimOneCoord_smul_mem hcodim hx_notA (x * x)
    have hxx_eq : x * x = b₀ + lam • x := (sub_add_cancel (x * x) (lam • x)).symm
    have hlam_ne : lam ≠ 0 := fun h0 ↦
      hxx_notA (by rw [h0, zero_smul, add_zero] at hxx_eq; exact hxx_eq ▸ hb₀)
    have hx_eq : x = lam⁻¹ • (x * x - b₀) := by
      rw [hxx_eq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    obtain ⟨-, hB_ne⟩ := hnt
    have hex_uv : ∃ u v : P, B u v ≠ 0 := by
      by_contra hall0; push Not at hall0
      exact hB_ne (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ hall0 u v)
    obtain ⟨u, v, huv_ne⟩ := hex_uv
    let a₁ := u - coord u • x
    let a₂ := v - coord v • x
    have ha₁ : a₁ ∈ A := sub_codimOneCoord_smul_mem hcodim hx_notA u
    have ha₂ : a₂ ∈ A := sub_codimOneCoord_smul_mem hcodim hx_notA v
    let b := coord u • a₂ - coord v • a₁
    have hb : b ∈ A := A.sub_mem (A.smul_mem _ ha₂) (A.smul_mem _ ha₁)
    have hBxb_ne : B x b ≠ 0 := fun h0 ↦ huv_ne <| by
      calc B u v = B (a₁ + coord u • x) (a₂ + coord v • x) := by rw [sub_add_cancel, sub_add_cancel]
        _ = B x b := by
            simp only [b, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              hA.isLieAbelian a₁ ha₁ a₂ ha₂, hB.apply_self x, hB.skew a₁ x, smul_neg, smul_zero,
              zero_add, add_zero]
            abel
        _ = 0 := h0
    have hBxb_mem : B x b ∈ A := (hI b hb x).2.2.2
    have hBxx_b : B (x * x) b = (2 : F) • (x * B x b) := by
      rw [hB.leibniz_left x x b, mul_comm (B x b) x, two_smul]
    have hlinB : ∀ (c : F) (y₁ y₂ z : P), B (c • (y₁ - y₂)) z = c • (B y₁ z - B y₂ z) :=
      fun c y₁ y₂ z ↦ by rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply]
    have hBxb_eq : B x b = (2 * lam⁻¹) • (x * B x b) := by
      calc B x b = B (lam⁻¹ • (x * x - b₀)) b := congrArg (fun z ↦ B z b) hx_eq
        _ = lam⁻¹ • (B (x * x) b - B b₀ b) := hlinB lam⁻¹ (x * x) b₀ b
        _ = (2 * lam⁻¹) • (x * B x b) := by
            rw [hA.isLieAbelian b₀ hb₀ b hb, sub_zero, hBxx_b, smul_smul, mul_comm lam⁻¹ 2]
    by_cases h2 : (2 : F) = 0
    · rw [h2, zero_mul, zero_smul] at hBxb_eq; exact hBxb_ne hBxb_eq
    · have hxBxb : x * B x b = (lam * (2 : F)⁻¹) • B x b := by
        have hunit : (lam * (2 : F)⁻¹) * (2 * lam⁻¹) = 1 := by
          calc (lam * (2 : F)⁻¹) * (2 * lam⁻¹) = (lam * lam⁻¹) * ((2 : F)⁻¹ * 2) := by ring
            _ = 1 := by rw [mul_inv_cancel₀ hlam_ne, inv_mul_cancel₀ h2, mul_one]
        calc x * B x b = ((lam * (2 : F)⁻¹) * (2 * lam⁻¹)) • (x * B x b) := by rw [hunit, one_smul]
          _ = (lam * (2 : F)⁻¹) • B x b := by rw [← smul_smul, ← hBxb_eq]
      have hxBxb_double : x * B x b = (2 : F)⁻¹ • (x * B x b) := by
        calc x * B x b = (lam⁻¹ • (x * x - b₀)) * B x b := congrArg (· * B x b) hx_eq
          _ = lam⁻¹ • (x * (x * B x b)) := by
              rw [smul_mul_assoc, sub_mul, hA.isAssocAbelian b₀ hb₀ (B x b) hBxb_mem, sub_zero,
                mul_assoc]
          _ = lam⁻¹ • (x * ((lam * (2 : F)⁻¹) • B x b)) :=
              congrArg (fun w ↦ lam⁻¹ • (x * w)) hxBxb
          _ = (2 : F)⁻¹ • (x * B x b) := by
              rw [mul_comm x, smul_mul_assoc, mul_comm (B x b) x, smul_smul, ← mul_assoc,
                inv_mul_cancel₀ hlam_ne, one_mul]
      have htwo_eq : x * B x b + x * B x b = x * B x b := by
        rw [← two_smul F (x * B x b)]
        calc (2 : F) • (x * B x b) = (2 : F) • ((2 : F)⁻¹ • (x * B x b)) :=
              congrArg ((2 : F) • ·) hxBxb_double
          _ = x * B x b := by rw [smul_smul, mul_inv_cancel₀ h2, one_smul]
      have hxBxb_zero : x * B x b = 0 :=
        add_left_cancel (htwo_eq.trans (add_zero (x * B x b)).symm)
      rw [hxBxb_zero, smul_zero] at hBxb_eq; exact hBxb_ne hBxb_eq
  have htop := sup_span_eq_top_of_codim_one hcodim hx_notA
  rw [derivedSeries_succ, derivedSeries_zero]
  refine sup_le
    (Dialgebra.prodSubmodule_le_iff.mpr fun u _ v _ ↦
      bilin_sup_span_mem (mulBil F P) (fun a₁ ha₁ a₂ _ ↦ (hI a₁ ha₁ a₂).1)
        (fun a ha ↦ ⟨(hI a ha x).1, (hI a ha x).2.1⟩) hxx_mem
        (htop ▸ Submodule.mem_top) (htop ▸ Submodule.mem_top))
    (Dialgebra.prodSubmodule_le_iff.mpr fun u _ v _ ↦
      bilin_sup_span_mem B (fun a₁ ha₁ a₂ _ ↦ (hI a₁ ha₁ a₂).2.2.1)
        (fun a ha ↦ ⟨(hI a ha x).2.2.1, (hI a ha x).2.2.2⟩) ((hB.apply_self x) ▸ A.zero_mem)
        (htop ▸ Submodule.mem_top) (htop ▸ Submodule.mem_top))

/-- A non-trivial finite-dimensional Poisson algebra admitting an abelian subalgebra of codimension
one has trivial second derived subalgebra (`derivedSeries B 2 = ⊥`). -/
theorem derivedSeries_two_eq_bot_of_isNonTrivial_of_isAbelian_codim_one {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnt : IsNonTrivial B) {A : Submodule F P} (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 1 = Module.finrank F P) :
    derivedSeries B 2 = ⊥ := by
  have h1 := derivedSeries_one_le_of_isNonTrivial_of_isAbelian_codim_one hB hnt hA hcodim
  rw [eq_bot_iff, show (2 : ℕ) = 1 + 1 from rfl, derivedSeries_succ]
  refine le_trans (sup_le_sup (Dialgebra.prodSubmodule_mono h1 h1)
    (Dialgebra.prodSubmodule_mono h1 h1)) (sup_le
      (Dialgebra.prodSubmodule_le_iff.mpr fun u hu v hv ↦ by
        rw [mulBil_apply, hA.isAssocAbelian u hu v hv]; exact (⊥ : Submodule F P).zero_mem)
      (Dialgebra.prodSubmodule_le_iff.mpr fun u hu v hv ↦ by
        rw [hA.isLieAbelian u hu v hv]; exact (⊥ : Submodule F P).zero_mem))

/-- Every non-trivial finite-dimensional Poisson algebra admitting an abelian subalgebra of
codimension one is solvable. -/
theorem isSolvable_of_isNonTrivial_of_isAbelian_codim_one {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnt : IsNonTrivial B) {A : Submodule F P} (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 1 = Module.finrank F P) :
    IsSolvable B :=
  ⟨2, derivedSeries_two_eq_bot_of_isNonTrivial_of_isAbelian_codim_one hB hnt hA hcodim⟩

/-- In any finite-dimensional Poisson algebra over an arbitrary field, if `alpha F B + 1` equals
`Module.finrank F P`, then `beta F B + 1 = Module.finrank F P`. -/
theorem beta_add_one_eq_of_alpha_add_one_eq {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    (hα : alpha F B + 1 = Module.finrank F P) :
    beta F B + 1 = Module.finrank F P := by
  obtain ⟨A, hA, hA_dim⟩ := exists_isAbelian_finrank_eq_alpha F B
  have hcodim : Module.finrank F A + 1 = Module.finrank F P := by omega
  by_cases hI : IsIdeal B A
  · have hle₁ : alpha F B ≤ beta F B := hA_dim ▸ finrank_le_beta F hI hA
    have hle₂ : beta F B ≤ alpha F B := beta_le_alpha F B
    omega
  · have hmul : ∀ x y : P, x * y = 0 :=
      mul_eq_zero_of_isAbelian_codim_one_of_not_isIdeal hB hA hcodim hI
    have hnotLieI : ¬ IsLieIdeal B A := fun hLieI ↦ hI <|
      (isIdeal_iff_of_isPoissonBracket hB).mpr fun a ha z ↦
        ⟨(hmul a z) ▸ A.zero_mem, (hLieI a ha z).1⟩
    obtain ⟨e₂, he₂, e₁, he₁, hBe₁e₂⟩ :=
      exists_not_mem_bracket_of_not_isLieIdeal hB hA.isLieAbelian hnotLieI
    let coord := codimOneCoord hcodim he₁
    let μ := coord (B e₁ e₂)
    let a₂ := B e₁ e₂ - μ • e₁
    have ha₂ : a₂ ∈ A := sub_codimOneCoord_smul_mem hcodim he₁ (B e₁ e₂)
    have hBe₁e₂_eq : B e₁ e₂ = a₂ + μ • e₁ := (sub_add_cancel (B e₁ e₂) (μ • e₁)).symm
    have hμ_ne : μ ≠ 0 := fun hμ0 ↦
      hBe₁e₂ (by rw [hμ0, zero_smul, add_zero] at hBe₁e₂_eq; exact hBe₁e₂_eq ▸ ha₂)
    let φ : A →ₗ[F] F := (coord.comp (B e₁)).comp A.subtype
    let K : Submodule F P := Submodule.map A.subtype (LinearMap.ker φ)
    have hK_le_A : K ≤ A := Submodule.map_subtype_le A (LinearMap.ker φ)
    have hφ_range : LinearMap.range φ = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
      ⟨(r * μ⁻¹) • ⟨e₂, he₂⟩, by
        rw [map_smul, smul_eq_mul]; change (r * μ⁻¹) * μ = r
        rw [mul_assoc, inv_mul_cancel₀ hμ_ne, mul_one]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ_range, finrank_top, Module.finrank_self] at hrn
    have hK_dim : Module.finrank F K + 1 = Module.finrank F A := by
      have heqK : Module.finrank F K = Module.finrank F (LinearMap.ker φ) :=
        (Submodule.equivMapOfInjective A.subtype A.injective_subtype
          (LinearMap.ker φ)).symm.finrank_eq
      omega
    have hmem_K : ∀ k ∈ K, k ∈ A ∧ B e₁ k ∈ A := by
      rintro _ ⟨⟨k, hkA⟩, hk_ker, rfl⟩
      have hc0 : coord (B e₁ k) = 0 := LinearMap.mem_ker.mp hk_ker
      have hsub := sub_codimOneCoord_smul_mem hcodim he₁ (B e₁ k)
      rw [hc0, zero_smul, sub_zero] at hsub; exact ⟨hkA, hsub⟩
    have hA_decomp : ∀ a ∈ A, ∃ k ∈ K, ∃ c : F, a = k + c • e₂ := fun a ha ↦ by
      let c := coord (B e₁ a) * μ⁻¹
      have hkA : a - c • e₂ ∈ A := A.sub_mem ha (A.smul_mem c he₂)
      have hker : ⟨a - c • e₂, hkA⟩ ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker]; change coord (B e₁ (a - c • e₂)) = 0
        rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul,
          show c * coord (B e₁ e₂) = coord (B e₁ a) * (μ⁻¹ * μ) from mul_assoc _ _ _,
          inv_mul_cancel₀ hμ_ne, mul_one, sub_self]
      exact ⟨a - c • e₂, ⟨⟨a - c • e₂, hkA⟩, hker, rfl⟩, c, (sub_add_cancel a (c • e₂)).symm⟩
    have hBe₁_K : ∀ k ∈ K, B e₁ k = 0 := fun k hk ↦ by
      obtain ⟨hkA, hBe₁kA⟩ := hmem_K k hk
      have hjac := hB.leibniz_bracket e₁ e₂ k
      rw [hA.isLieAbelian e₂ he₂ k hkA, map_zero, hA.isLieAbelian e₂ he₂ (B e₁ k) hBe₁kA,
        add_zero] at hjac
      have h0 : B (B e₁ e₂) k = 0 := hjac.symm
      rw [hBe₁e₂_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hA.isLieAbelian a₂ ha₂ k hkA, zero_add] at h0
      exact (smul_eq_zero.mp h0).resolve_left hμ_ne
    have hcenter_K : ∀ k ∈ K, ∀ z : P, B k z = 0 := fun k hk z ↦ by
      obtain ⟨hkA, -⟩ := hmem_K k hk
      have hzA : z - coord z • e₁ ∈ A := sub_codimOneCoord_smul_mem hcodim he₁ z
      calc B k z = B k ((z - coord z • e₁) + coord z • e₁) := by rw [sub_add_cancel]
        _ = B k (z - coord z • e₁) + coord z • B k e₁ := by rw [map_add, map_smul]
        _ = 0 := by
            rw [hA.isLieAbelian k hkA _ hzA, hB.skew k e₁, hBe₁_K k hk, neg_zero, smul_zero,
              add_zero]
    let B' : Submodule F P := K ⊔ Submodule.span F {B e₁ e₂}
    have hBe₁e₂_ne : B e₁ e₂ ≠ 0 := fun h0 ↦ hBe₁e₂ (h0 ▸ A.zero_mem)
    have hdisj_B' : Disjoint K (Submodule.span F {B e₁ e₂}) :=
      Disjoint.mono_left hK_le_A (disjoint_span_of_notMem hBe₁e₂)
    have hB'_dim : Module.finrank F B' = Module.finrank F A := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span F {B e₁ e₂})
      rw [show K ⊔ Submodule.span F {B e₁ e₂} = B' from rfl, hdisj_B'.eq_bot, finrank_bot,
        add_zero, finrank_span_singleton hBe₁e₂_ne] at hgrass
      omega
    have hB'_ab : IsAbelian B B' := fun u hu v hv ↦
      ⟨hmul u v, (Submodule.mem_bot F).mp (bilin_sup_span_mem B (U := ⊥)
        (fun k₁ hk₁ k₂ _ ↦ (Submodule.mem_bot F).mpr (hcenter_K k₁ hk₁ k₂))
        (fun k hk ↦ ⟨(Submodule.mem_bot F).mpr (hcenter_K k hk _),
          (Submodule.mem_bot F).mpr (by rw [hB.skew, hcenter_K k hk _, neg_zero])⟩)
        ((Submodule.mem_bot F).mpr (hB.apply_self _)) hu hv)⟩
    have hB'_ideal : IsIdeal B B' := by
      rw [isIdeal_iff_of_isPoissonBracket hB]
      intro u hu z
      refine ⟨(hmul u z) ▸ B'.zero_mem, ?_⟩
      rcases Submodule.mem_sup.mp hu with ⟨k₁, hk₁, w₁, hw₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw₁ with ⟨r₁, rfl⟩
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hcenter_K k₁ hk₁ z,
        zero_add]
      refine B'.smul_mem r₁ ?_
      rw [hB.skew (B e₁ e₂) z]; refine B'.neg_mem ?_
      obtain ⟨kz, hkz, cz, hza_eq⟩ :=
        hA_decomp (z - coord z • e₁) (sub_codimOneCoord_smul_mem hcodim he₁ z)
      obtain ⟨k₂, hk₂, c₂, ha₂_eq⟩ := hA_decomp a₂ ha₂
      have hz_eq : z = kz + cz • e₂ + coord z • e₁ := by
        calc z = (z - coord z • e₁) + coord z • e₁ := (sub_add_cancel z _).symm
          _ = kz + cz • e₂ + coord z • e₁ := by rw [hza_eq]
      rw [hz_eq, map_add, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, hcenter_K kz hkz (B e₁ e₂), zero_add]
      have h_e₂ : B e₂ (B e₁ e₂) = (-μ) • B e₁ e₂ := by
        calc B e₂ (B e₁ e₂) = B e₂ (a₂ + μ • e₁) := congrArg (B e₂) hBe₁e₂_eq
          _ = B e₂ a₂ + μ • B e₂ e₁ := by rw [map_add, map_smul]
          _ = (-μ) • B e₁ e₂ := by
              rw [hA.isLieAbelian e₂ he₂ a₂ ha₂, zero_add, hB.skew e₂ e₁, smul_neg, neg_smul]
      have h_e₁ : B e₁ (B e₁ e₂) = c₂ • B e₁ e₂ := by
        calc B e₁ (B e₁ e₂) = B e₁ (a₂ + μ • e₁) := congrArg (B e₁) hBe₁e₂_eq
          _ = B e₁ (k₂ + c₂ • e₂) := by
              rw [map_add, map_smul, hB.apply_self e₁, smul_zero, add_zero, ha₂_eq]
          _ = c₂ • B e₁ e₂ := by rw [map_add, map_smul, hBe₁_K k₂ hk₂, zero_add]
      rw [h_e₂, h_e₁]
      exact B'.add_mem
        (B'.smul_mem cz (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨-μ, rfl⟩)))
        (B'.smul_mem (coord z)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c₂, rfl⟩)))
    have hle₁ : alpha F B ≤ beta F B := by
      rw [← hA_dim, ← hB'_dim]; exact finrank_le_beta F hB'_ideal hB'_ab
    have hle₂ : beta F B ≤ alpha F B := beta_le_alpha F B
    omega

/-- In any finite-dimensional Poisson algebra over an arbitrary field, if
`alpha F B = Module.finrank F P - 1`, then `beta F B = Module.finrank F P - 1`. -/
theorem beta_eq_sub_one_of_alpha_eq_sub_one {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    (hα : alpha F B = Module.finrank F P - 1) :
    beta F B = Module.finrank F P - 1 := by
  rcases Nat.eq_zero_or_pos (Module.finrank F P) with h0 | hpos
  · have hle := beta_le_finrank F B; omega
  · have hβ' := beta_add_one_eq_of_alpha_add_one_eq hB (by omega); omega

end CodimOne

section AlgClosedSolvableCor

variable {F P : Type*} [Field F] [IsAlgClosed F] [NonUnitalCommRing P] [Module F P]
  [IsScalarTower F P P] [FiniteDimensional F P]

/-- Over an algebraically closed field, if a non-trivial finite-dimensional Poisson algebra has a
maximal subalgebra `A` that is abelian, then `derivedSeries B 1 ≤ A`. -/
theorem derivedSeries_one_le_of_isMaximalSubalgebra_of_isAbelian {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnt : IsNonTrivial B) {A : Submodule F P}
    (hmax : IsMaximalSubalgebra B A) (hA : IsAbelian B A) :
    derivedSeries B 1 ≤ A :=
  derivedSeries_one_le_of_isNonTrivial_of_isAbelian_codim_one hB hnt hA
    (finrank_add_one_eq_of_isMaximalSubalgebra_of_isAbelian hB hmax hA)

/-- Over an algebraically closed field, if a non-trivial finite-dimensional Poisson algebra has a
maximal subalgebra `A` that is abelian, then `derivedSeries B 2 = ⊥`. -/
theorem derivedSeries_two_eq_bot_of_isMaximalSubalgebra_of_isAbelian {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnt : IsNonTrivial B) {A : Submodule F P}
    (hmax : IsMaximalSubalgebra B A) (hA : IsAbelian B A) :
    derivedSeries B 2 = ⊥ :=
  derivedSeries_two_eq_bot_of_isNonTrivial_of_isAbelian_codim_one hB hnt hA
    (finrank_add_one_eq_of_isMaximalSubalgebra_of_isAbelian hB hmax hA)

/-- Over an algebraically closed field, every non-trivial finite-dimensional Poisson algebra
admitting a maximal subalgebra that is abelian is solvable. -/
theorem isSolvable_of_isMaximalSubalgebra_of_isAbelian {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnt : IsNonTrivial B) {A : Submodule F P}
    (hmax : IsMaximalSubalgebra B A) (hA : IsAbelian B A) :
    IsSolvable B :=
  ⟨2, derivedSeries_two_eq_bot_of_isMaximalSubalgebra_of_isAbelian hB hnt hmax hA⟩

end AlgClosedSolvableCor

/-- Wrapper equipping an `R`-module `V` with the zero associative multiplication (`x * y = 0`),
used to view any Lie algebra as a Poisson algebra with trivial associative product. -/
@[ext]
structure ZeroMul (V : Type*) where
  /-- The underlying element of `V`. -/
  val : V

namespace ZeroMul

instance {V : Type*} [Zero V] : Zero (ZeroMul V) := ⟨⟨0⟩⟩
instance {V : Type*} [Add V] : Add (ZeroMul V) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance {V : Type*} [Neg V] : Neg (ZeroMul V) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance {V : Type*} [Sub V] : Sub (ZeroMul V) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance {V : Type*} [SMul ℕ V] : SMul ℕ (ZeroMul V) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance {V : Type*} [SMul ℤ V] : SMul ℤ (ZeroMul V) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance {R V : Type*} [SMul R V] : SMul R (ZeroMul V) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance {V : Type*} [Zero V] : Mul (ZeroMul V) := ⟨fun _ _ ↦ ⟨0⟩⟩

@[simp] lemma zero_val {V : Type*} [Zero V] : (0 : ZeroMul V).val = 0 := rfl
@[simp] lemma add_val {V : Type*} [Add V] (x y : ZeroMul V) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val {V : Type*} [Neg V] (x : ZeroMul V) : (-x).val = -x.val := rfl
@[simp] lemma sub_val {V : Type*} [Sub V] (x y : ZeroMul V) : (x - y).val = x.val - y.val := rfl
@[simp] lemma smul_val {R V : Type*} [SMul R V] (r : R) (x : ZeroMul V) :
    (r • x).val = r • x.val := rfl
@[simp] lemma mul_eq_zero {V : Type*} [Zero V] (x y : ZeroMul V) : x * y = 0 := rfl

/-- Additive group structure on `ZeroMul V` inherited from `V`. -/
instance {V : Type*} [AddCommGroup V] : AddCommGroup (ZeroMul V) :=
  Function.Injective.addCommGroup ZeroMul.val (fun _ _ ↦ ZeroMul.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital commutative ring structure on `ZeroMul V` with identically zero multiplication. -/
instance {V : Type*} [AddCommGroup V] : NonUnitalCommRing (ZeroMul V) :=
  { (inferInstance : AddCommGroup (ZeroMul V)) with
    mul := (· * ·)
    left_distrib := fun _ _ _ ↦ ZeroMul.ext (add_zero 0).symm
    right_distrib := fun _ _ _ ↦ ZeroMul.ext (add_zero 0).symm
    zero_mul := fun _ ↦ rfl, mul_zero := fun _ ↦ rfl
    mul_assoc := fun _ _ _ ↦ rfl, mul_comm := fun _ _ ↦ rfl }

/-- `R`-module structure on `ZeroMul V` inherited from `V`. -/
instance {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V] : Module R (ZeroMul V) :=
  Function.Injective.module R
    { toFun := ZeroMul.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ ZeroMul.ext) (fun _ _ ↦ rfl)

/-- Scalar tower compatibility on `ZeroMul V`. -/
instance {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V] :
    IsScalarTower R (ZeroMul V) (ZeroMul V) where
  smul_assoc _ _ _ := ZeroMul.ext (smul_zero _).symm

/-- Canonical `R`-linear equivalence between `ZeroMul V` and `V`. -/
def toLinearEquiv {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V] :
    ZeroMul V ≃ₗ[R] V where
  toFun := ZeroMul.val; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := ZeroMul.mk; left_inv _ := rfl; right_inv _ := rfl

@[simp] lemma toLinearEquiv_apply {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    (x : ZeroMul V) : (toLinearEquiv (R := R) (V := V)) x = x.val := rfl

@[simp] lemma toLinearEquiv_symm_apply {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    (v : V) : (toLinearEquiv (R := R) (V := V)).symm v = ⟨v⟩ := rfl

/-- `ZeroMul V` is finite-dimensional over `F` whenever `V` is. -/
instance instFiniteDimensional {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] : FiniteDimensional F (ZeroMul V) :=
  (toLinearEquiv (R := F) (V := V)).symm.finiteDimensional

/-- The dimension of `ZeroMul V` over `F` equals `Module.finrank F V`. -/
@[simp] theorem finrank_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V] :
    Module.finrank F (ZeroMul V) = Module.finrank F V :=
  (toLinearEquiv (R := F) (V := V)).finrank_eq

end ZeroMul

end PoissonAlgebra

namespace LieAlgebra

/-- Lie bracket on `PoissonAlgebra.ZeroMul L` induced from a Lie algebra `L` over `R`. -/
def bracketOnZeroMul (R : Type*) [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L] :
    PoissonAlgebra.ZeroMul L →ₗ[R] PoissonAlgebra.ZeroMul L →ₗ[R] PoissonAlgebra.ZeroMul L where
  toFun x :=
    { toFun := fun y ↦ ⟨⁅x.val, y.val⁆⟩
      map_add' := fun y z ↦ PoissonAlgebra.ZeroMul.ext (lie_add x.val y.val z.val)
      map_smul' := fun r y ↦ PoissonAlgebra.ZeroMul.ext (lie_smul r x.val y.val) }
  map_add' x y := LinearMap.ext fun z ↦ PoissonAlgebra.ZeroMul.ext (add_lie x.val y.val z.val)
  map_smul' r x := LinearMap.ext fun z ↦ PoissonAlgebra.ZeroMul.ext (smul_lie r x.val z.val)

@[simp] lemma bracketOnZeroMul_apply {R : Type*} [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] (x y : PoissonAlgebra.ZeroMul L) :
    bracketOnZeroMul R x y = ⟨⁅x.val, y.val⁆⟩ := rfl

/-- `bracketOnZeroMul R` is a Poisson bracket on `PoissonAlgebra.ZeroMul L`. -/
theorem isPoissonBracket_bracketOnZeroMul (R : Type*) [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] :
    PoissonAlgebra.IsPoissonBracket (bracketOnZeroMul R (L := L)) := by
  have hskew : ∀ a b : L, ⁅a, b⁆ = -⁅b, a⁆ := fun a b ↦ (lie_skew a b).symm
  rw [PoissonAlgebra.isPoissonBracket_iff]
  refine ⟨fun x ↦ PoissonAlgebra.ZeroMul.ext (lie_self x.val),
    fun x y z ↦ PoissonAlgebra.ZeroMul.ext ?_, fun x y z ↦ ?_⟩
  · simp only [PoissonAlgebra.ZeroMul.add_val, bracketOnZeroMul_apply,
      PoissonAlgebra.ZeroMul.zero_val]
    rw [leibniz_lie x.val y.val z.val, hskew z.val x.val, lie_neg, hskew z.val ⁅x.val, y.val⁆]
    abel
  · rw [PoissonAlgebra.ZeroMul.mul_eq_zero, map_zero, LinearMap.zero_apply,
      PoissonAlgebra.ZeroMul.mul_eq_zero, PoissonAlgebra.ZeroMul.mul_eq_zero, add_zero]

/-- Canonical Lie algebra equivalence between the Lie part of
`(PoissonAlgebra.ZeroMul L, bracketOnZeroMul R)` and `L`. -/
def zeroMulEquiv (R : Type*) [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L] :
    (isPoissonBracket_bracketOnZeroMul R (L := L)).LieAlg ≃ₗ⁅R⁆ L where
  toFun x := x.val.val
  invFun y := ⟨⟨y⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

@[simp] lemma zeroMulEquiv_apply {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
    (x : (isPoissonBracket_bracketOnZeroMul R (L := L)).LieAlg) :
    zeroMulEquiv R x = x.val.val := rfl

@[simp] lemma zeroMulEquiv_symm_apply {R : Type*} [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] (y : L) :
    (zeroMulEquiv R (L := L)).symm y = ⟨⟨y⟩⟩ := rfl

private lemma map_derivedSeries_bracketOnZeroMul (R : Type*) [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] (k : ℕ) :
    (PoissonAlgebra.derivedSeries (bracketOnZeroMul R (L := L)) k).map
        (PoissonAlgebra.ZeroMul.toLinearEquiv (R := R) (V := L)).toLinearMap =
      (LieAlgebra.derivedSeries R L k).toSubmodule := by
  let e : PoissonAlgebra.ZeroMul L ≃ₗ[R] L := PoissonAlgebra.ZeroMul.toLinearEquiv
  induction k with
  | zero =>
    rw [PoissonAlgebra.derivedSeries_zero, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.top_toSubmodule, Submodule.eq_top_iff']
    intro y; exact ⟨e.symm y, Submodule.mem_top, e.apply_symm_apply y⟩
  | succ k ih =>
    let S := PoissonAlgebra.derivedSeries (bracketOnZeroMul R (L := L)) k
    have hmul_bot :
        Dialgebra.prodSubmodule (PoissonAlgebra.mulBil R (PoissonAlgebra.ZeroMul L)) S S = ⊥ :=
      eq_bot_iff.mpr <| Dialgebra.prodSubmodule_le_iff.mpr fun u _ v _ ↦ by
        rw [PoissonAlgebra.mulBil_apply, PoissonAlgebra.ZeroMul.mul_eq_zero]
        exact Submodule.zero_mem _
    rw [PoissonAlgebra.derivedSeries_succ, hmul_bot, bot_sup_eq, Dialgebra.prodSubmodule_def,
      Submodule.map_span, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span']
    congr 1; ext z; constructor
    · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      have hx' : e x ∈ (LieAlgebra.derivedSeries R L k).toSubmodule :=
        ih ▸ Submodule.mem_map_of_mem hx
      have hy' : e y ∈ (LieAlgebra.derivedSeries R L k).toSubmodule :=
        ih ▸ Submodule.mem_map_of_mem hy
      exact ⟨e x, hx', e y, hy', rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      have ha' : a ∈ (LieAlgebra.derivedSeries R L k).toSubmodule := ha
      have hb' : b ∈ (LieAlgebra.derivedSeries R L k).toSubmodule := hb
      rw [← ih] at ha' hb'
      rcases Submodule.mem_map.mp ha' with ⟨x, hx, rfl⟩
      rcases Submodule.mem_map.mp hb' with ⟨y, hy, rfl⟩
      exact ⟨bracketOnZeroMul R x y, ⟨x, hx, y, hy, rfl⟩, rfl⟩

/-- `PoissonAlgebra.IsSolvable` on `(ZeroMul L, bracketOnZeroMul R)` is equivalent to
`LieAlgebra.IsSolvable L`. -/
theorem isSolvable_zeroMul_iff (R : Type*) [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L] :
    PoissonAlgebra.IsSolvable (bracketOnZeroMul R (L := L)) ↔ LieAlgebra.IsSolvable L := by
  let e : PoissonAlgebra.ZeroMul L ≃ₗ[R] L := PoissonAlgebra.ZeroMul.toLinearEquiv
  rw [LieAlgebra.isSolvable_iff R]
  constructor
  · rintro ⟨m, hm⟩
    change PoissonAlgebra.derivedSeries (bracketOnZeroMul R (L := L)) m = ⊥ at hm
    refine ⟨m, ?_⟩
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule,
      ← map_derivedSeries_bracketOnZeroMul R m, hm, Submodule.map_bot]
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hmap : (PoissonAlgebra.derivedSeries (bracketOnZeroMul R (L := L)) m).map e.toLinearMap =
        ⊥ := by
      rw [map_derivedSeries_bracketOnZeroMul R m, hm, LieSubmodule.bot_toSubmodule]
    exact eq_bot_iff.mpr fun x hx ↦
      e.injective ((Submodule.mem_bot R).mp (hmap ▸ Submodule.mem_map_of_mem hx) |>.trans
        (map_zero e).symm)

/-- Identification of `PoissonAlgebra.alpha` on `(ZeroMul L, bracketOnZeroMul F)` with
`LieAlgebra.alpha F L`. -/
theorem alpha_zeroMul_eq (F : Type*) [Field F] {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] :
    PoissonAlgebra.alpha F (bracketOnZeroMul F (L := L)) = alpha F L := by
  have hB := isPoissonBracket_bracketOnZeroMul F (L := L)
  have h1 : PoissonAlgebra.alpha F (bracketOnZeroMul F (L := L)) =
      PoissonAlgebra.alphaL F (bracketOnZeroMul F (L := L)) := by
    rw [PoissonAlgebra.alpha_def, PoissonAlgebra.alphaL_def]; congr 1; ext n
    exact ⟨fun ⟨S, hS, hn⟩ ↦ ⟨S, hS.isLieAbelian, hn⟩, fun ⟨S, hS, hn⟩ ↦
      ⟨S, PoissonAlgebra.isAbelian_iff.mpr fun x hx y hy ↦
        ⟨PoissonAlgebra.ZeroMul.mul_eq_zero x y, hS x hx y hy⟩, hn⟩⟩
  rw [h1, PoissonAlgebra.alphaL_eq_lieAlgebra_alpha F hB, alpha_congr F (zeroMulEquiv F)]

/-- Identification of `PoissonAlgebra.beta` on `(ZeroMul L, bracketOnZeroMul F)` with
`LieAlgebra.beta F L`. -/
theorem beta_zeroMul_eq (F : Type*) [Field F] {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] :
    PoissonAlgebra.beta F (bracketOnZeroMul F (L := L)) = beta F L := by
  have hB := isPoissonBracket_bracketOnZeroMul F (L := L)
  have h1 : PoissonAlgebra.beta F (bracketOnZeroMul F (L := L)) =
      PoissonAlgebra.betaL F (bracketOnZeroMul F (L := L)) := by
    rw [PoissonAlgebra.beta_def, PoissonAlgebra.betaL_def]; congr 1; ext n
    refine ⟨fun ⟨I, ⟨hI, hAb⟩, hn⟩ ↦ ⟨I, ⟨hI.isLieIdeal, hAb.isLieAbelian⟩, hn⟩,
      fun ⟨I, ⟨hI, hAb⟩, hn⟩ ↦ ⟨I, ⟨?_, PoissonAlgebra.isAbelian_iff.mpr fun x hx y hy ↦
        ⟨PoissonAlgebra.ZeroMul.mul_eq_zero x y, hAb x hx y hy⟩⟩, hn⟩⟩
    exact (PoissonAlgebra.isIdeal_iff_of_isPoissonBracket hB).mpr
      fun x hx y ↦ ⟨(PoissonAlgebra.ZeroMul.mul_eq_zero x y) ▸ I.zero_mem, (hI x hx y).1⟩
  rw [h1, PoissonAlgebra.betaL_eq_lieAlgebra_beta F hB, beta_congr F (zeroMulEquiv F)]

/-- In any finite-dimensional Lie algebra `L` over an arbitrary field `F`, if
`LieAlgebra.alpha F L + 1 = Module.finrank F L`, then
`LieAlgebra.beta F L + 1 = Module.finrank F L`. -/
theorem beta_add_one_eq_of_alpha_add_one_eq (F : Type*) [Field F] {L : Type*} [LieRing L]
    [LieAlgebra F L] [FiniteDimensional F L] (hα : alpha F L + 1 = Module.finrank F L) :
    beta F L + 1 = Module.finrank F L := by
  have hB := isPoissonBracket_bracketOnZeroMul F (L := L)
  have hα_P := alpha_zeroMul_eq F (L := L)
  have hβ_P := beta_zeroMul_eq F (L := L)
  have hβ' := PoissonAlgebra.beta_add_one_eq_of_alpha_add_one_eq hB
    (by rw [hα_P, PoissonAlgebra.ZeroMul.finrank_eq]; exact hα)
  rw [hβ_P, PoissonAlgebra.ZeroMul.finrank_eq] at hβ'
  exact hβ'

/-- In any finite-dimensional Lie algebra `L` over an arbitrary field `F`, if
`LieAlgebra.alpha F L = Module.finrank F L - 1`, then
`LieAlgebra.beta F L = Module.finrank F L - 1`. -/
theorem beta_eq_sub_one_of_alpha_eq_sub_one (F : Type*) [Field F] {L : Type*} [LieRing L]
    [LieAlgebra F L] [FiniteDimensional F L] (hα : alpha F L = Module.finrank F L - 1) :
    beta F L = Module.finrank F L - 1 := by
  rcases Nat.eq_zero_or_pos (Module.finrank F L) with h0 | hpos
  · have hle := beta_le_finrank F (L := L); omega
  · have hβ := beta_add_one_eq_of_alpha_add_one_eq F (L := L) (by omega); omega

end LieAlgebra

namespace PoissonAlgebra

universe u

/-- Over any field `F`, there exists a two-dimensional trivial Poisson algebra (`B = 0`, `e₁² = e₁`)
admitting a one-dimensional abelian maximal subalgebra `A = span {e₂}` while failing to be solvable
(`derivedSeries B m ≠ ⊥` for every `m : ℕ`). -/
theorem exists_isTrivial_isMaximalSubalgebra_isAbelian_not_isSolvable
    (F : Type u) [Field F] :
    ∃ (P : Type u) (_ : NonUnitalCommRing P) (_ : Module F P)
      (_ : IsScalarTower F P P) (_ : FiniteDimensional F P)
      (B : P →ₗ[F] P →ₗ[F] P) (A : Submodule F P),
      IsPoissonBracket B ∧ IsTrivial B ∧ Module.finrank F P = 2 ∧
      IsMaximalSubalgebra B A ∧ IsAbelian B A ∧ Module.finrank F A = 1 ∧
      (∀ m : ℕ, derivedSeries B m ≠ ⊥) ∧ ¬ IsSolvable B := by
  let P := F × ZeroMul F
  have hTower : IsScalarTower F P P :=
    ⟨fun r x y ↦ Prod.ext (mul_assoc r x.1 y.1) (ZeroMul.ext (smul_zero r).symm)⟩
  let eqv : P ≃ₗ[F] (F × F) := (LinearEquiv.refl F F).prodCongr ZeroMul.toLinearEquiv
  have hFD : FiniteDimensional F P := eqv.symm.finiteDimensional
  let B : P →ₗ[F] P →ₗ[F] P := 0
  let e₁ : P := (1, ⟨0⟩)
  let e₂ : P := (0, ⟨1⟩)
  let A : Submodule F P := Submodule.span F {e₂}
  have he₁_ne : e₁ ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have he₂_ne : e₂ ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun p : P ↦ p.2.val) h)
  have hdimP : Module.finrank F P = 2 := by
    rw [eqv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hAb : IsAbelian B A := isAbelian_iff.mpr fun x hx y hy ↦ by
    rcases Submodule.mem_span_singleton.mp hx with ⟨r₁, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨r₂, rfl⟩
    exact ⟨Prod.ext (by change (r₁ * 0) * (r₂ * 0) = 0; simp) (ZeroMul.mul_eq_zero _ _), rfl⟩
  have he₁_notA : e₁ ∉ A := fun h ↦ by
    rcases Submodule.mem_span_singleton.mp h with ⟨c, hc⟩
    have h1 := congrArg Prod.fst hc
    change c * 0 = 1 at h1; rw [mul_zero] at h1; exact one_ne_zero h1.symm
  have hmax : IsMaximalSubalgebra B A := by
    refine ⟨hAb.isSubalgebra, fun htop ↦ he₁_notA (htop ▸ Submodule.mem_top), fun S _ hAS ↦ ?_⟩
    by_cases hSA : S = A
    · exact Or.inl hSA
    · right
      obtain ⟨u, huS, hu_notA⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hAS (Ne.symm hSA))
      have hu_fst_ne : u.1 ≠ 0 := fun h0 ↦ hu_notA <| by
        have hu_eq : u = u.2.val • e₂ := Prod.ext
          (h0.trans (mul_zero u.2.val).symm) (ZeroMul.ext (mul_one u.2.val).symm)
        rw [hu_eq]; exact Submodule.mem_span_singleton.mpr ⟨u.2.val, rfl⟩
      have he₁_mem_S : e₁ ∈ S := by
        have hw : u - u.2.val • e₂ ∈ S :=
          S.sub_mem huS (hAS (Submodule.mem_span_singleton.mpr ⟨u.2.val, rfl⟩))
        have he₁_eq : e₁ = u.1⁻¹ • (u - u.2.val • e₂) := Prod.ext
          (by
            change 1 = u.1⁻¹ * (u.1 - u.2.val * 0)
            rw [mul_zero, sub_zero, inv_mul_cancel₀ hu_fst_ne])
          (ZeroMul.ext (by
            change 0 = u.1⁻¹ * (u.2.val - u.2.val * 1); rw [mul_one, sub_self, mul_zero]))
        rw [he₁_eq]; exact S.smul_mem _ hw
      refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
      have hz_eq : z = z.1 • e₁ + z.2.val • e₂ := Prod.ext
        (by change z.1 = z.1 * 1 + z.2.val * 0; simp)
        (ZeroMul.ext (by change z.2.val = z.1 * 0 + z.2.val * 1; simp))
      rw [hz_eq]
      exact S.add_mem (S.smul_mem _ he₁_mem_S)
        (hAS (Submodule.mem_span_singleton.mpr ⟨z.2.val, rfl⟩))
  have he₁_ds : ∀ m : ℕ, e₁ ∈ derivedSeries B m := fun m ↦ by
    induction m with
    | zero => exact Submodule.mem_top
    | succ m ih =>
      rw [derivedSeries_succ]
      have he₁_sq : e₁ * e₁ = e₁ := Prod.ext (one_mul 1) (ZeroMul.mul_eq_zero _ _)
      rw [← he₁_sq]
      exact Submodule.mem_sup_left (Dialgebra.mem_prodSubmodule_of_mem (f := mulBil F P) ih ih)
  have hds_ne_bot : ∀ m : ℕ, derivedSeries B m ≠ ⊥ := fun m hbot ↦
    he₁_ne ((Submodule.mem_bot F).mp (hbot ▸ he₁_ds m))
  exact ⟨P, inferInstance, inferInstance, hTower, hFD, B, A,
    isPoissonBracket_zero, Or.inr rfl, hdimP, hmax, hAb, finrank_span_singleton he₂_ne,
    hds_ne_bot, fun ⟨m, hm⟩ ↦ hds_ne_bot m hm⟩

/-- Over any field `F`, there exists a two-dimensional trivial Poisson algebra (`* = 0`,
`B e₁ e₂ = e₂`) admitting a codimension-one abelian subalgebra `A = span {e₁}` that is not an
ideal. -/
theorem exists_isTrivial_isAbelian_codim_one_not_isIdeal (F : Type u) [Field F] :
    ∃ (P : Type u) (_ : NonUnitalCommRing P) (_ : Module F P)
      (_ : IsScalarTower F P P) (_ : FiniteDimensional F P)
      (B : P →ₗ[F] P →ₗ[F] P) (A : Submodule F P),
      IsPoissonBracket B ∧ IsTrivial B ∧ Module.finrank F P = 2 ∧
      IsAbelian B A ∧ Module.finrank F A + 1 = Module.finrank F P ∧ ¬ IsIdeal B A := by
  let P := ZeroMul (F × F)
  let eqv : P ≃ₗ[F] (F × F) := ZeroMul.toLinearEquiv
  have hFD : FiniteDimensional F P := eqv.symm.finiteDimensional
  let B : P →ₗ[F] P →ₗ[F] P :=
    LinearMap.mk₂ F (fun x y : P ↦ (⟨(0, x.val.1 * y.val.2 - y.val.1 * x.val.2)⟩ : P))
      (fun x y z ↦ ZeroMul.ext <| Prod.ext (add_zero 0).symm (by
        change (x.val.1 + y.val.1) * z.val.2 - z.val.1 * (x.val.2 + y.val.2) =
          (x.val.1 * z.val.2 - z.val.1 * x.val.2) + (y.val.1 * z.val.2 - z.val.1 * y.val.2)
        ring))
      (fun r x z ↦ ZeroMul.ext <| Prod.ext (mul_zero r).symm (by
        change (r * x.val.1) * z.val.2 - z.val.1 * (r * x.val.2) =
          r * (x.val.1 * z.val.2 - z.val.1 * x.val.2)
        ring))
      (fun x y z ↦ ZeroMul.ext <| Prod.ext (add_zero 0).symm (by
        change x.val.1 * (y.val.2 + z.val.2) - (y.val.1 + z.val.1) * x.val.2 =
          (x.val.1 * y.val.2 - y.val.1 * x.val.2) + (x.val.1 * z.val.2 - z.val.1 * x.val.2)
        ring))
      (fun r x y ↦ ZeroMul.ext <| Prod.ext (mul_zero r).symm (by
        change x.val.1 * (r * y.val.2) - (r * y.val.1) * x.val.2 =
          r * (x.val.1 * y.val.2 - y.val.1 * x.val.2)
        ring))
  have hB : IsPoissonBracket B := by
    rw [isPoissonBracket_iff]
    refine ⟨fun x ↦ ZeroMul.ext <| Prod.ext rfl (sub_self _),
      fun x y z ↦ ZeroMul.ext <| Prod.ext (by change (0 : F) + 0 + 0 = 0; ring) (by
        change x.val.1 * (y.val.1 * z.val.2 - z.val.1 * y.val.2) - 0 * x.val.2 +
          (y.val.1 * (z.val.1 * x.val.2 - x.val.1 * z.val.2) - 0 * y.val.2) +
          (z.val.1 * (x.val.1 * y.val.2 - y.val.1 * x.val.2) - 0 * z.val.2) = 0
        ring),
      fun _ _ z ↦ ?_⟩
    rw [ZeroMul.mul_eq_zero, map_zero, LinearMap.zero_apply, ZeroMul.mul_eq_zero,
      ZeroMul.mul_eq_zero, add_zero]
  let e₁ : P := ⟨(1, 0)⟩
  let e₂ : P := ⟨(0, 1)⟩
  let A : Submodule F P := Submodule.span F {e₁}
  have he₁_ne : e₁ ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun p : P ↦ p.val.1) h)
  have hdimP : Module.finrank F P = 2 := by
    rw [eqv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hdimA : Module.finrank F A = 1 := finrank_span_singleton he₁_ne
  have hAb : IsAbelian B A := isAbelian_iff.mpr fun x hx y hy ↦ by
    rcases Submodule.mem_span_singleton.mp hx with ⟨r₁, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨r₂, rfl⟩
    exact ⟨ZeroMul.mul_eq_zero _ _,
      by simp only [map_smul, LinearMap.smul_apply, hB.apply_self e₁, smul_zero]⟩
  have hnotI : ¬ IsIdeal B A := fun hI ↦ by
    have hmem : B e₁ e₂ ∈ A :=
      (isIdeal_iff.mp hI e₁ (Submodule.mem_span_singleton_self e₁) e₂).2.2.1
    have hBe₁e₂ : B e₁ e₂ = e₂ := ZeroMul.ext <| Prod.ext rfl (by change 1 * 1 - 0 * 0 = 1; ring)
    rw [hBe₁e₂] at hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have h2 := congrArg (fun p : P ↦ p.val.2) hc
    change c * 0 = 1 at h2; rw [mul_zero] at h2; exact one_ne_zero h2.symm
  exact ⟨P, inferInstance, inferInstance, inferInstance, hFD, B, A,
    hB, Or.inl ZeroMul.mul_eq_zero, hdimP, hAb, by omega, hnotI⟩

end PoissonAlgebra

end Papers.arxiv_2405_05859
